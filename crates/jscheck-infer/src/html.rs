//! Fault-tolerant HTML `<script>` block extractor preserving exact host byte offsets.
//!
//! Follows the HTML Living Standard script element rules:
//! - Classic inline `<script>` (no `type`, empty `type`, or JavaScript MIME types)
//! - Module inline `<script type="module">`
//! - Ignores non-JS `<script type="...">` blocks (e.g. `application/json`, `importmap`)
//! - Ignores inline bodies of external `<script src="...">` elements
//! - Ignores `<script>` tags inside HTML comments (`<!-- ... -->`)

/// Execution mode of an extracted inline HTML `<script>` block.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum ScriptKind {
    /// Classic script sharing document global scope.
    Classic,
    /// ES module script with its own isolated module scope.
    Module,
}

/// An inline JavaScript block extracted from an HTML document.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct ExtractedScript<'a> {
    pub kind: ScriptKind,
    /// Exact byte offset in the host `.html` document where `content` starts.
    pub base_offset: u32,
    pub content: &'a str,
}

/// Returns `true` if `filename` should be treated as an HTML document.
pub fn is_html_filename(filename: &str) -> bool {
    let lower = filename.to_ascii_lowercase();
    lower.ends_with(".html") || lower.ends_with(".htm")
}

/// Extract all executable inline JavaScript `<script>` blocks from `html`, preserving
/// exact byte offsets into `html`.
pub fn extract_scripts(html: &str) -> Vec<ExtractedScript<'_>> {
    let bytes = html.as_bytes();
    let len = bytes.len();
    let mut i = 0;
    let mut scripts = Vec::new();

    while i < len {
        // Skip HTML comments (`<!-- ... -->`) so commented-out `<script>` tags are ignored.
        if bytes[i..].starts_with(b"<!--") {
            if let Some(end_rel) = find_bytes(&bytes[i + 4..], b"-->") {
                i = i + 4 + end_rel + 3;
            } else {
                break;
            }
            continue;
        }

        if bytes[i] == b'<' && starts_with_script_open_tag(bytes, i) {
            let tag_name_end = i + 7; // `<script`
            let Some((attrs_end, self_closing)) = find_tag_close(bytes, tag_name_end) else {
                break;
            };
            let attrs_str = &html[tag_name_end..attrs_end];
            let content_start = attrs_end + 1;

            if self_closing {
                i = content_start;
                continue;
            }

            let (content_end, next_pos) = find_script_close_tag(bytes, content_start);

            if let Some(kind) = classify_script_attributes(attrs_str) {
                let base_offset = u32::try_from(content_start).unwrap_or(u32::MAX);
                scripts.push(ExtractedScript {
                    kind,
                    base_offset,
                    content: &html[content_start..content_end],
                });
            }

            i = next_pos;
            continue;
        }

        i += 1;
    }

    scripts
}

fn starts_with_script_open_tag(bytes: &[u8], start: usize) -> bool {
    if start + 7 > bytes.len() {
        return false;
    }
    if !bytes[start..start + 7].eq_ignore_ascii_case(b"<script") {
        return false;
    }
    match bytes.get(start + 7) {
        Some(b) => b.is_ascii_whitespace() || *b == b'>' || *b == b'/',
        None => false,
    }
}

/// Find the closing `>` of an opening HTML tag, respecting single/double quoted attributes.
/// Returns `(gt_byte_index, is_self_closing)`.
fn find_tag_close(bytes: &[u8], mut i: usize) -> Option<(usize, bool)> {
    let mut quote: Option<u8> = None;
    while i < bytes.len() {
        let b = bytes[i];
        match quote {
            Some(q) => {
                if b == q {
                    quote = None;
                }
            }
            None => match b {
                b'"' | b'\'' => quote = Some(b),
                b'>' => {
                    let self_closing = i > 0 && bytes[i - 1] == b'/';
                    return Some((i, self_closing));
                }
                _ => {}
            },
        }
        i += 1;
    }
    None
}

/// Find the matching `</script ...>` closing tag (case-insensitive).
/// Returns `(content_end, next_index_after_close_tag)`.
fn find_script_close_tag(bytes: &[u8], mut i: usize) -> (usize, usize) {
    let len = bytes.len();
    while i < len {
        if bytes[i] == b'<'
            && i + 8 <= len
            && bytes[i..i + 8].eq_ignore_ascii_case(b"</script")
            && bytes
                .get(i + 8)
                .is_none_or(|b| b.is_ascii_whitespace() || *b == b'>' || *b == b'/')
        {
            let content_end = i;
            let mut j = i + 8;
            while j < len && bytes[j] != b'>' {
                j += 1;
            }
            let next_pos = if j < len { j + 1 } else { len };
            return (content_end, next_pos);
        }
        i += 1;
    }
    (len, len)
}

/// Inspect `<script ...>` attributes and decide whether its inline body should be analyzed.
fn classify_script_attributes(attrs: &str) -> Option<ScriptKind> {
    let parsed = parse_attributes(attrs);

    // Per HTML spec, an element with a `src` attribute loads an external script and ignores inline code.
    if parsed
        .iter()
        .any(|(name, _)| name.eq_ignore_ascii_case("src"))
    {
        return None;
    }

    let type_attr = parsed
        .iter()
        .find(|(name, _)| name.eq_ignore_ascii_case("type"))
        .and_then(|(_, val)| val.as_deref());

    match type_attr {
        None => Some(ScriptKind::Classic),
        Some(raw) => {
            let mime = raw
                .split(';')
                .next()
                .unwrap_or("")
                .trim()
                .to_ascii_lowercase();
            if mime.is_empty() || is_javascript_mime(&mime) {
                Some(ScriptKind::Classic)
            } else if mime == "module" {
                Some(ScriptKind::Module)
            } else {
                None
            }
        }
    }
}

fn is_javascript_mime(mime: &str) -> bool {
    matches!(
        mime,
        "text/javascript"
            | "application/javascript"
            | "text/ecmascript"
            | "application/ecmascript"
            | "text/x-javascript"
            | "application/x-javascript"
            | "text/javascript1.0"
            | "text/javascript1.1"
            | "text/javascript1.2"
            | "text/javascript1.3"
            | "text/javascript1.4"
            | "text/javascript1.5"
            | "text/jscript"
            | "text/livescript"
    )
}

fn parse_attributes(attrs: &str) -> Vec<(String, Option<String>)> {
    let bytes = attrs.as_bytes();
    let len = bytes.len();
    let mut i = 0;
    let mut result = Vec::new();

    while i < len {
        while i < len && (bytes[i].is_ascii_whitespace() || bytes[i] == b'/') {
            i += 1;
        }
        if i >= len {
            break;
        }

        let name_start = i;
        while i < len
            && !bytes[i].is_ascii_whitespace()
            && bytes[i] != b'='
            && bytes[i] != b'/'
            && bytes[i] != b'>'
        {
            i += 1;
        }
        if name_start == i {
            i += 1;
            continue;
        }
        let name = attrs[name_start..i].to_string();

        while i < len && bytes[i].is_ascii_whitespace() {
            i += 1;
        }

        let value = if i < len && bytes[i] == b'=' {
            i += 1;
            while i < len && bytes[i].is_ascii_whitespace() {
                i += 1;
            }
            if i < len && (bytes[i] == b'"' || bytes[i] == b'\'') {
                let q = bytes[i];
                i += 1;
                let val_start = i;
                while i < len && bytes[i] != q {
                    i += 1;
                }
                let val = attrs[val_start..i].to_string();
                if i < len {
                    i += 1;
                }
                Some(val)
            } else {
                let val_start = i;
                while i < len && !bytes[i].is_ascii_whitespace() && bytes[i] != b'>' {
                    i += 1;
                }
                Some(attrs[val_start..i].to_string())
            }
        } else {
            None
        };

        result.push((name, value));
    }

    result
}

fn find_bytes(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    haystack.windows(needle.len()).position(|w| w == needle)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn extracts_classic_and_module_scripts_with_exact_offsets() {
        let html = r#"<!doctype html>
<html>
  <head>
    <script type="application/json">{"ignored": true}</script>
    <script src="./external.js">ignored inline</script>
    <!-- <script>const commentedOut = 1;</script> -->
  </head>
  <body>
    <script>const a = 1;</script>
    <SCRIPT type="module">export const b = 2;</SCRIPT>
  </body>
</html>"#;

        let scripts = extract_scripts(html);
        assert_eq!(scripts.len(), 2);

        assert_eq!(scripts[0].kind, ScriptKind::Classic);
        assert_eq!(scripts[0].content, "const a = 1;");
        let start0 = scripts[0].base_offset as usize;
        assert_eq!(
            &html[start0..start0 + scripts[0].content.len()],
            "const a = 1;"
        );

        assert_eq!(scripts[1].kind, ScriptKind::Module);
        assert_eq!(scripts[1].content, "export const b = 2;");
        let start1 = scripts[1].base_offset as usize;
        assert_eq!(
            &html[start1..start1 + scripts[1].content.len()],
            "export const b = 2;"
        );
    }

    #[test]
    fn skips_importmap_and_non_js_script_types() {
        let html = r#"
<script type="importmap">{ "imports": {} }</script>
<script type="text/template"><div>hi</div></script>
<script type="text/javascript; charset=utf-8">const ok = 1;</script>
"#;
        let scripts = extract_scripts(html);
        assert_eq!(scripts.len(), 1);
        assert_eq!(scripts[0].kind, ScriptKind::Classic);
        assert_eq!(scripts[0].content, "const ok = 1;");
    }

    #[test]
    fn handles_quoted_gt_inside_script_attributes() {
        let html = r#"<script data-expr="a > b" type="module">const x = 1;</script>"#;
        let scripts = extract_scripts(html);
        assert_eq!(scripts.len(), 1);
        assert_eq!(scripts[0].kind, ScriptKind::Module);
        assert_eq!(scripts[0].content, "const x = 1;");
    }
}
