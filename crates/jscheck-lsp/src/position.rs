//! UTF-16 LSP position <-> UTF-8 byte offset mapping, incremental text sync, and `file://` URI helpers.

use std::path::{Path, PathBuf};
use std::str::FromStr;

use jscheck_types::Span;
use lsp_types::{Position, Range, TextDocumentContentChangeEvent, Uri};

/// Line-offset table supporting exact LSP UTF-16 `Position` <-> UTF-8 byte offset conversion.
pub(crate) struct LineMap<'a> {
    source: &'a str,
    line_starts: Vec<usize>,
}

impl<'a> LineMap<'a> {
    pub(crate) fn new(source: &'a str) -> Self {
        let mut line_starts = vec![0];
        for (idx, b) in source.bytes().enumerate() {
            if b == b'\n' {
                line_starts.push(idx + 1);
            }
        }
        Self {
            source,
            line_starts,
        }
    }

    /// Convert a UTF-8 byte offset into an LSP UTF-16 `(line, character)` position.
    pub(crate) fn offset_to_position(&self, offset: u32) -> Position {
        let target = clamp_to_char_boundary(self.source, offset as usize);
        let line_idx = match self.line_starts.binary_search(&target) {
            Ok(i) => i,
            Err(i) => i.saturating_sub(1),
        };
        let line_start = self.line_starts[line_idx];
        let col_utf16: usize = self.source[line_start..target]
            .chars()
            .map(char::len_utf16)
            .sum();
        Position::new(
            u32::try_from(line_idx).unwrap_or(u32::MAX),
            u32::try_from(col_utf16).unwrap_or(u32::MAX),
        )
    }

    /// Convert an LSP UTF-16 `(line, character)` position into a UTF-8 byte offset.
    pub(crate) fn position_to_offset(&self, pos: Position) -> u32 {
        let line_idx = pos.line as usize;
        if line_idx >= self.line_starts.len() {
            return u32::try_from(self.source.len()).unwrap_or(u32::MAX);
        }
        let line_start = self.line_starts[line_idx];
        let line_end = self
            .line_starts
            .get(line_idx + 1)
            .copied()
            .unwrap_or(self.source.len());
        let line_str = self.source[line_start..line_end].trim_end_matches(['\r', '\n']);

        let target_utf16 = pos.character as usize;
        let mut acc_utf16 = 0usize;
        let mut byte_in_line = line_str.len();
        for (byte_idx, ch) in line_str.char_indices() {
            if acc_utf16 >= target_utf16 {
                byte_in_line = byte_idx;
                break;
            }
            acc_utf16 += ch.len_utf16();
        }
        u32::try_from(line_start + byte_in_line).unwrap_or(u32::MAX)
    }

    /// Convert a UTF-8 byte [`Span`] into an LSP UTF-16 [`Range`].
    pub(crate) fn span_to_range(&self, span: Span) -> Range {
        Range::new(
            self.offset_to_position(span.start),
            self.offset_to_position(span.end),
        )
    }
}

/// Apply either a full-document or incremental ranged `TextDocumentContentChangeEvent` in place.
pub(crate) fn apply_content_change(text: &mut String, change: &TextDocumentContentChangeEvent) {
    match change.range {
        None => {
            *text = change.text.clone();
        }
        Some(range) => {
            let map = LineMap::new(text);
            let start = clamp_to_char_boundary(text, map.position_to_offset(range.start) as usize);
            let end =
                clamp_to_char_boundary(text, map.position_to_offset(range.end) as usize).max(start);
            text.replace_range(start..end, &change.text);
        }
    }
}

/// Convert a `file://` [`Uri`] into a local filesystem [`PathBuf`].
pub(crate) fn uri_to_path(uri: &Uri) -> Option<PathBuf> {
    let raw = uri.as_str();
    let rest = raw.strip_prefix("file://")?;
    let path_part = if let Some(after_localhost) = rest.strip_prefix("localhost/") {
        format!("/{after_localhost}")
    } else {
        rest.to_string()
    };
    let decoded = percent_decode(&path_part);
    // Handle Windows drive URIs like `/C:/foo/bar` cleanly.
    let bytes = decoded.as_bytes();
    if bytes.len() >= 3 && bytes[0] == b'/' && bytes[1].is_ascii_alphabetic() && bytes[2] == b':' {
        return Some(PathBuf::from(&decoded[1..]));
    }
    Some(PathBuf::from(decoded))
}

/// Convert a local filesystem [`Path`] into a `file://` [`Uri`].
pub(crate) fn path_to_uri(path: &Path) -> Option<Uri> {
    let raw = path.to_string_lossy();
    let normalized = raw.replace('\\', "/");
    let encoded = percent_encode_path(&normalized);
    let uri_str = if encoded.starts_with('/') {
        format!("file://{encoded}")
    } else {
        format!("file:///{encoded}")
    };
    Uri::from_str(&uri_str).ok()
}

fn clamp_to_char_boundary(s: &str, idx: usize) -> usize {
    let mut i = idx.min(s.len());
    while i > 0 && !s.is_char_boundary(i) {
        i -= 1;
    }
    i
}

fn percent_decode(input: &str) -> String {
    let bytes = input.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%'
            && i + 2 < bytes.len()
            && let (Some(hi), Some(lo)) = (hex_val(bytes[i + 1]), hex_val(bytes[i + 2]))
        {
            out.push((hi << 4) | lo);
            i += 3;
            continue;
        }
        out.push(bytes[i]);
        i += 1;
    }
    String::from_utf8_lossy(&out).into_owned()
}

fn percent_encode_path(input: &str) -> String {
    let mut out = String::with_capacity(input.len());
    for b in input.bytes() {
        let keep =
            b.is_ascii_alphanumeric() || matches!(b, b'/' | b'-' | b'_' | b'.' | b'~' | b':');
        if keep {
            out.push(b as char);
        } else {
            out.push_str(&format!("%{b:02X}"));
        }
    }
    out
}

fn hex_val(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn converts_utf16_positions_including_surrogate_pair_emojis() {
        // `😀` is 4 UTF-8 bytes and 2 UTF-16 code units.
        let src = "const s = \"😀\";\nconst x = 1;\n";
        let map = LineMap::new(src);

        let x_off = src.find("x = 1").unwrap() as u32;
        let pos = map.offset_to_position(x_off);
        assert_eq!(pos, Position::new(1, 6));
        assert_eq!(map.position_to_offset(pos), x_off);

        let semi_off = src.find(';').unwrap() as u32;
        let semi_pos = map.offset_to_position(semi_off);
        // `const s = "` (11) + `😀` (2 UTF-16) + `"` (1) = 14
        assert_eq!(semi_pos, Position::new(0, 14));
        assert_eq!(map.position_to_offset(semi_pos), semi_off);
    }

    #[test]
    fn round_trips_file_uris_with_spaces() {
        let p = Path::new("/tmp/my project/index.html");
        let uri = path_to_uri(p).expect("uri");
        assert_eq!(uri.as_str(), "file:///tmp/my%20project/index.html");
        assert_eq!(uri_to_path(&uri).as_deref(), Some(p));
    }

    #[test]
    fn applies_incremental_text_edits_accurately() {
        let mut text = "const a = 1;\nconst b = 2;\n".to_string();
        apply_content_change(
            &mut text,
            &TextDocumentContentChangeEvent {
                range: Some(Range::new(Position::new(0, 10), Position::new(0, 11))),
                range_length: None,
                text: "\"hello\"".to_string(),
            },
        );
        assert_eq!(text, "const a = \"hello\";\nconst b = 2;\n");
    }
}
