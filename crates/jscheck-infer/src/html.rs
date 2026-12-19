//! Fault-tolerant HTML `<script>` block extractor preserving exact host byte offsets.
//!
//! Follows the HTML Living Standard script element rules:
//! - Classic inline `<script>` and external `<script src="...">` (no `type`, empty `type`, or JS MIME)
//! - Module inline `<script type="module">` and external `<script type="module" src="...">`
//! - Extracts `"imports"` specifier mappings from `<script type="importmap">`
//! - Ignores non-JS `<script type="...">` blocks (e.g. `application/json`, `text/template`)
//! - Ignores inline bodies of external `<script src="...">` elements
//! - Ignores `<script>` tags inside HTML comments (`<!-- ... -->`)

use std::collections::BTreeMap;

use jscheck_types::Span;

/// Execution mode of an extracted HTML `<script>` element.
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

/// A JavaScript `<script>` element in HTML document order — either inline code or an
/// external `<script src="...">` reference.
#[derive(Clone, Eq, PartialEq, Debug)]
pub enum ScriptEntry<'a> {
    Inline(ExtractedScript<'a>),
    External {
        kind: ScriptKind,
        src: String,
        /// Exact span of the opening `<script ...>` tag in the host `.html` document.
        span: Span,
    },
}

/// Complete script structure extracted from an HTML document.
#[derive(Clone, Eq, PartialEq, Debug, Default)]
pub struct HtmlScripts<'a> {
    /// All executable classic and module `<script>` tags (inline + external `src`) in
    /// exact HTML document order.
    pub entries: Vec<ScriptEntry<'a>>,
    /// Specifier -> target mappings parsed from `<script type="importmap">` blocks.
    pub import_map: BTreeMap<String, String>,
}

/// Returns `true` if `filename` should be treated as an HTML document.
pub fn is_html_filename(filename: &str) -> bool {
    let lower = filename.to_ascii_lowercase();
    lower.ends_with(".html") || lower.ends_with(".htm")
}

/// Extract all executable inline JavaScript `<script>` blocks from `html`, preserving
/// exact byte offsets into `html`.
pub fn extract_scripts(html: &str) -> Vec<ExtractedScript<'_>> {
    extract_html_scripts(html)
        .entries
        .into_iter()
        .filter_map(|entry| match entry {
            ScriptEntry::Inline(script) => Some(script),
            ScriptEntry::External { .. } => None,
        })
        .collect()
}

/// Extract all executable inline and external `<script>` entries in exact HTML document order,
/// along with any `<script type="importmap">` specifier mappings.
pub fn extract_html_scripts(html: &str) -> HtmlScripts<'_> {
    let bytes = html.as_bytes();
    let len = bytes.len();
    let mut i = 0;
    let mut out = HtmlScripts::default();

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
            let tag_start = i;
            let tag_name_end = i + 7; // `<script`
            let Some((attrs_end, self_closing)) = find_tag_close(bytes, tag_name_end) else {
                break;
            };
            let attrs_str = &html[tag_name_end..attrs_end];
            let content_start = attrs_end + 1;
            let open_tag_span = Span::new(
                u32::try_from(tag_start).unwrap_or(u32::MAX),
                u32::try_from(content_start).unwrap_or(u32::MAX),
            );

            let (content_end, next_pos) = if self_closing {
                (content_start, content_start)
            } else {
                find_script_close_tag(bytes, content_start)
            };

            match classify_script_tag(attrs_str) {
                ScriptTagClass::Inline(kind) if !self_closing => {
                    let base_offset = u32::try_from(content_start).unwrap_or(u32::MAX);
                    out.entries.push(ScriptEntry::Inline(ExtractedScript {
                        kind,
                        base_offset,
                        content: &html[content_start..content_end],
                    }));
                }
                ScriptTagClass::External { kind, src } => {
                    out.entries.push(ScriptEntry::External {
                        kind,
                        src,
                        span: open_tag_span,
                    });
                }
                ScriptTagClass::ImportMap if !self_closing => {
                    parse_import_map_imports(
                        &html[content_start..content_end],
                        &mut out.import_map,
                    );
                }
                _ => {}
            }

            i = next_pos;
            continue;
        }

        i += 1;
    }

    out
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

enum ScriptTagClass {
    Inline(ScriptKind),
    External { kind: ScriptKind, src: String },
    ImportMap,
    Ignored,
}

/// Inspect `<script ...>` attributes and classify the tag.
fn classify_script_tag(attrs: &str) -> ScriptTagClass {
    let parsed = parse_attributes(attrs);

    let type_attr = parsed
        .iter()
        .find(|(name, _)| name.eq_ignore_ascii_case("type"))
        .and_then(|(_, val)| val.as_deref());

    let src_attr = parsed
        .iter()
        .find(|(name, _)| name.eq_ignore_ascii_case("src"))
        .and_then(|(_, val)| val.as_deref())
        .map(str::trim)
        .filter(|s| !s.is_empty());

    let kind = match type_attr {
        None => ScriptKind::Classic,
        Some(raw) => {
            let mime = raw
                .split(';')
                .next()
                .unwrap_or("")
                .trim()
                .to_ascii_lowercase();
            if mime.is_empty() || is_javascript_mime(&mime) {
                ScriptKind::Classic
            } else if mime == "module" {
                ScriptKind::Module
            } else if mime == "importmap" {
                return if src_attr.is_none() {
                    ScriptTagClass::ImportMap
                } else {
                    ScriptTagClass::Ignored
                };
            } else {
                return ScriptTagClass::Ignored;
            }
        }
    };

    match src_attr {
        Some(src) => ScriptTagClass::External {
            kind,
            src: src.to_string(),
        },
        None => ScriptTagClass::Inline(kind),
    }
}

/// Fault-tolerant extractor for the top-level `"imports": { "spec": "target", ... }` object
/// inside `<script type="importmap">` JSON without pulling in a full JSON parser dependency.
fn parse_import_map_imports(json: &str, out: &mut BTreeMap<String, String>) {
    let bytes = json.as_bytes();
    let mut i = 0;

    let skip_ws = |idx: &mut usize| {
        while *idx < bytes.len() && bytes[*idx].is_ascii_whitespace() {
            *idx += 1;
        }
    };

    let parse_str = |idx: &mut usize| -> Option<String> {
        skip_ws(idx);
        if *idx >= bytes.len() || bytes[*idx] != b'"' {
            return None;
        }
        *idx += 1;
        let mut s = String::new();
        while *idx < bytes.len() {
            let b = bytes[*idx];
            *idx += 1;
            match b {
                b'"' => return Some(s),
                b'\\' if *idx < bytes.len() => {
                    let esc = bytes[*idx];
                    *idx += 1;
                    match esc {
                        b'"' => s.push('"'),
                        b'\\' => s.push('\\'),
                        b'/' => s.push('/'),
                        b'n' => s.push('\n'),
                        b'r' => s.push('\r'),
                        b't' => s.push('\t'),
                        other => s.push(other as char),
                    }
                }
                other => s.push(other as char),
            }
        }
        None
    };

    // Locate `"imports"` key followed by `:` and `{`.
    while i < bytes.len() {
        skip_ws(&mut i);
        if i >= bytes.len() {
            break;
        }
        if bytes[i] == b'"' {
            if let Some(key) = parse_str(&mut i) {
                skip_ws(&mut i);
                if key == "imports" && i < bytes.len() && bytes[i] == b':' {
                    i += 1;
                    skip_ws(&mut i);
                    if i < bytes.len() && bytes[i] == b'{' {
                        i += 1;
                        while i < bytes.len() {
                            skip_ws(&mut i);
                            if i >= bytes.len() || bytes[i] == b'}' {
                                break;
                            }
                            if bytes[i] == b',' {
                                i += 1;
                                continue;
                            }
                            let Some(spec) = parse_str(&mut i) else {
                                break;
                            };
                            skip_ws(&mut i);
                            if i >= bytes.len() || bytes[i] != b':' {
                                break;
                            }
                            i += 1;
                            let Some(target) = parse_str(&mut i) else {
                                break;
                            };
                            out.insert(spec, target);
                        }
                        return;
                    }
                }
            } else {
                break;
            }
        } else {
            i += 1;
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

    #[test]
    fn extracts_external_scripts_and_importmap_in_document_order() {
        let html = r#"<!doctype html>
<html>
  <head>
    <script type="importmap">
      {
        "imports": {
          "utils": "./src/utils.js",
          "app/": "./src/app/"
        }
      }
    </script>
    <script src="./lib/utils.js"></script>
  </head>
  <body>
    <script>const a = 1;</script>
    <script type="module" src="./main.mjs"></script>
    <script type="module">import { x } from "utils";</script>
  </body>
</html>"#;

        let extracted = extract_html_scripts(html);
        assert_eq!(extracted.import_map.len(), 2);
        assert_eq!(
            extracted.import_map.get("utils").map(String::as_str),
            Some("./src/utils.js")
        );
        assert_eq!(
            extracted.import_map.get("app/").map(String::as_str),
            Some("./src/app/")
        );

        assert_eq!(extracted.entries.len(), 4);
        assert!(matches!(
            &extracted.entries[0],
            ScriptEntry::External {
                kind: ScriptKind::Classic,
                src,
                ..
            } if src == "./lib/utils.js"
        ));
        assert!(matches!(
            &extracted.entries[1],
            ScriptEntry::Inline(s) if s.kind == ScriptKind::Classic && s.content == "const a = 1;"
        ));
        assert!(matches!(
            &extracted.entries[2],
            ScriptEntry::External {
                kind: ScriptKind::Module,
                src,
                ..
            } if src == "./main.mjs"
        ));
        assert!(matches!(
            &extracted.entries[3],
            ScriptEntry::Inline(s) if s.kind == ScriptKind::Module
        ));
    }
}
