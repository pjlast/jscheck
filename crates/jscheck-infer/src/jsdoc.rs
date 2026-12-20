//! JSDoc comment extraction, prose formatting, and type-tag parsing.
//!
//! Parses leading `/** ... */` JSDoc blocks discovered by `oxc_parser` (`Program::comments`),
//! producing:
//! 1. Clean Markdown prose (`summary`, `@param`, `@returns`, `@deprecated`) for LSP hover & completion.
//! 2. Structured boundary type tags (`@type`, `@typedef`, `@property`, `@param`, `@returns`)
//!    whose `{TypeExpr}` payloads are lowered via `dts::lower_ts_type_str`.

use std::collections::BTreeMap;

use oxc_ast::ast::Comment;

/// A single `@param` or `@property` JSDoc tag.
#[derive(Clone, Eq, PartialEq, Debug, Default)]
pub struct JsdocParamTag {
    pub name: String,
    pub ty: Option<String>,
    pub optional: bool,
    pub description: String,
}

/// A `@typedef` JSDoc block with optional `@property` / `@prop` members.
#[derive(Clone, Eq, PartialEq, Debug, Default)]
pub struct JsdocTypedefTag {
    pub name: String,
    pub base_ty: Option<String>,
    pub properties: Vec<JsdocParamTag>,
}

/// Parsed representation of a single `/** ... */` JSDoc comment block.
#[derive(Clone, Eq, PartialEq, Debug, Default)]
pub struct JsdocBlock {
    /// Cleaned free-form summary prose appearing before any `@tag`.
    pub summary: String,
    /// Raw TypeScript/JSDoc type expression inside `@type {T}`, if present.
    pub type_tag: Option<String>,
    /// `@param` tags in source order.
    pub params: Vec<JsdocParamTag>,
    /// `@returns` / `@return` tag as `(Option<type_expr>, description)`.
    pub returns: Option<(Option<String>, String)>,
    /// `@typedef` declaration (optionally followed by `@property` / `@prop` tags).
    pub typedef: Option<JsdocTypedefTag>,
    /// `@deprecated` note if present (`Some("")` if no reason text was provided).
    pub deprecated: Option<String>,
}

impl JsdocBlock {
    /// Render human-readable Markdown documentation for LSP hover/completion,
    /// returning `None` if this JSDoc block contains only bare type tags with no prose.
    pub fn format_markdown(&self) -> Option<String> {
        let mut sections: Vec<String> = Vec::new();

        if !self.summary.is_empty() {
            sections.push(self.summary.clone());
        }

        if let Some(reason) = &self.deprecated {
            if reason.is_empty() {
                sections.push("*@deprecated*".to_string());
            } else {
                sections.push(format!("*@deprecated* — {reason}"));
            }
        }

        let mut tag_lines: Vec<String> = Vec::new();
        for p in &self.params {
            if !p.description.is_empty() {
                tag_lines.push(format!("- `@param` `{}` — {}", p.name, p.description));
            }
        }
        if let Some((_, desc)) = &self.returns
            && !desc.is_empty()
        {
            tag_lines.push(format!("- `@returns` — {desc}"));
        }
        if !tag_lines.is_empty() {
            sections.push(tag_lines.join("\n"));
        }

        if sections.is_empty() {
            None
        } else {
            Some(sections.join("\n\n"))
        }
    }
}

/// Index of all JSDoc comment blocks in a parsed source slice, keyed by the byte offset
/// (`Comment::attached_to`) of the following token/declaration.
#[derive(Clone, Debug, Default)]
pub struct JsdocIndex {
    by_attached_to: BTreeMap<u32, Vec<JsdocBlock>>,
    typedefs: Vec<JsdocTypedefTag>,
}

impl JsdocIndex {
    /// Build a [`JsdocIndex`] from the raw slice source text and `oxc_parser`'s comment list.
    pub fn from_comments(source: &str, comments: &[Comment]) -> Self {
        let mut by_attached_to: BTreeMap<u32, Vec<JsdocBlock>> = BTreeMap::new();
        let mut typedefs: Vec<JsdocTypedefTag> = Vec::new();

        for comment in comments {
            if !comment.is_jsdoc() {
                continue;
            }
            let cspan = comment.content_span();
            let start = cspan.start as usize;
            let end = cspan.end as usize;
            if start >= end || end > source.len() {
                continue;
            }
            let raw = &source[start..end];
            // Strip the single leading `*` that turns `/*` into `/**`.
            let inner = raw.strip_prefix('*').unwrap_or(raw);
            let block = parse_jsdoc_block(inner);
            if let Some(td) = &block.typedef {
                typedefs.push(td.clone());
            }
            by_attached_to
                .entry(comment.attached_to)
                .or_default()
                .push(block);
        }

        Self {
            by_attached_to,
            typedefs,
        }
    }

    /// Return the closest leading JSDoc block attached to token start offset `start`
    /// (excluding pure `@typedef`-only blocks when a following doc comment exists).
    pub fn block_at(&self, start: u32) -> Option<&JsdocBlock> {
        let list = self.by_attached_to.get(&start)?;
        list.iter()
            .rev()
            .find(|b| b.typedef.is_none())
            .or_else(|| list.last())
    }

    /// Return the formatted Markdown doc string attached to token start offset `start`, if any.
    pub fn markdown_at(&self, start: u32) -> Option<String> {
        self.block_at(start).and_then(JsdocBlock::format_markdown)
    }

    /// All `@typedef` declarations discovered anywhere in this source slice, in source order.
    pub fn typedefs(&self) -> &[JsdocTypedefTag] {
        &self.typedefs
    }

    /// Returns `true` if no JSDoc comments were found in this slice.
    pub fn is_empty(&self) -> bool {
        self.by_attached_to.is_empty()
    }
}

/// Parse the inner body of a `/** ... */` comment (with `/**` and `*/` already stripped).
pub fn parse_jsdoc_block(inner: &str) -> JsdocBlock {
    let lines: Vec<String> = inner.lines().map(clean_jsdoc_line).collect();

    let mut summary_lines: Vec<String> = Vec::new();
    let mut tag_chunks: Vec<(String, String)> = Vec::new();
    let mut in_tags = false;

    for line in lines {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix('@') {
            in_tags = true;
            let (tag_name, after_tag) = split_ident(rest);
            if !tag_name.is_empty() {
                tag_chunks.push((tag_name.to_string(), after_tag.trim().to_string()));
            }
        } else if !in_tags {
            summary_lines.push(line);
        } else if let Some((_, last_body)) = tag_chunks.last_mut()
            && !trimmed.is_empty()
        {
            if !last_body.is_empty() {
                last_body.push(' ');
            }
            last_body.push_str(trimmed);
        }
    }

    // Trim leading/trailing blank lines from summary prose.
    let summary = trim_blank_lines(&summary_lines).join("\n");

    let mut block = JsdocBlock {
        summary,
        ..JsdocBlock::default()
    };

    for (tag, body) in tag_chunks {
        match tag.as_str() {
            "type" => {
                if let Some((ty, _)) = extract_braced_type(&body) {
                    block.type_tag = Some(ty);
                } else if !body.is_empty() {
                    block.type_tag = Some(body);
                }
            }
            "param" | "arg" | "argument" => {
                if let Some(p) = parse_param_or_prop(&body) {
                    block.params.push(p);
                }
            }
            "returns" | "return" => {
                if let Some((ty, rest)) = extract_braced_type(&body) {
                    let desc = clean_desc(rest);
                    block.returns = Some((Some(ty), desc));
                } else {
                    block.returns = Some((None, clean_desc(&body)));
                }
            }
            "typedef" => {
                let (base_ty, rest) = match extract_braced_type(&body) {
                    Some((ty, r)) => (Some(ty), r.trim()),
                    None => (None, body.trim()),
                };
                let (name, _) = split_ident(rest);
                if !name.is_empty() {
                    block.typedef = Some(JsdocTypedefTag {
                        name: name.to_string(),
                        base_ty,
                        properties: Vec::new(),
                    });
                }
            }
            "property" | "prop" => {
                if let Some(prop) = parse_param_or_prop(&body)
                    && let Some(td) = &mut block.typedef
                {
                    td.properties.push(prop);
                }
            }
            "deprecated" => {
                block.deprecated = Some(clean_desc(&body));
            }
            _ => {}
        }
    }

    block
}

fn clean_jsdoc_line(line: &str) -> String {
    let trimmed = line.trim();
    if let Some(rest) = trimmed.strip_prefix('*') {
        rest.strip_prefix(' ').unwrap_or(rest).to_string()
    } else {
        trimmed.to_string()
    }
}

fn trim_blank_lines(lines: &[String]) -> &[String] {
    let start = lines
        .iter()
        .position(|l| !l.trim().is_empty())
        .unwrap_or(lines.len());
    let end = lines
        .iter()
        .rposition(|l| !l.trim().is_empty())
        .map(|i| i + 1)
        .unwrap_or(start);
    &lines[start..end]
}

fn split_ident(s: &str) -> (&str, &str) {
    let end = s
        .bytes()
        .position(|b| !(b.is_ascii_alphanumeric() || b == b'_' || b == b'$'))
        .unwrap_or(s.len());
    (&s[..end], &s[end..])
}

/// Extract a balanced `{ ... }` type payload from the start of `s`, returning `(inner, remainder)`.
fn extract_braced_type(s: &str) -> Option<(String, &str)> {
    let trimmed = s.trim_start();
    if !trimmed.starts_with('{') {
        return None;
    }
    let mut depth = 0usize;
    let mut end_idx = None;
    for (idx, ch) in trimmed.char_indices() {
        match ch {
            '{' => depth += 1,
            '}' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    end_idx = Some(idx);
                    break;
                }
            }
            _ => {}
        }
    }
    let end = end_idx?;
    let inner = trimmed[1..end].trim().to_string();
    let rest = &trimmed[end + 1..];
    Some((inner, rest))
}

fn parse_param_or_prop(body: &str) -> Option<JsdocParamTag> {
    let (ty, rest) = match extract_braced_type(body) {
        Some((t, r)) => (Some(t), r.trim_start()),
        None => (None, body.trim_start()),
    };

    if rest.is_empty() {
        return None;
    }

    let (name, optional, after_name) = if let Some(after_open) = rest.strip_prefix('[') {
        let close = after_open.find(']')?;
        let inside = after_open[..close].trim();
        let raw_name = inside.split('=').next().unwrap_or("").trim();
        (raw_name.to_string(), true, &after_open[close + 1..])
    } else {
        let end = rest
            .bytes()
            .position(|b| b.is_ascii_whitespace())
            .unwrap_or(rest.len());
        (rest[..end].to_string(), false, &rest[end..])
    };

    if name.is_empty() {
        return None;
    }

    Some(JsdocParamTag {
        name,
        ty,
        optional,
        description: clean_desc(after_name),
    })
}

fn clean_desc(s: &str) -> String {
    let trimmed = s.trim();
    let stripped = trimmed
        .strip_prefix('-')
        .or_else(|| trimmed.strip_prefix('—'))
        .unwrap_or(trimmed);
    stripped.trim().to_string()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_summary_params_returns_and_formats_markdown() {
        let raw = r#"
         * Computes the Euclidean distance between two points.
         *
         * @param {number} x - Horizontal delta
         * @param {number} [y=0] - Vertical delta
         * @returns {number} The distance
         "#;
        let block = parse_jsdoc_block(raw);
        assert_eq!(
            block.summary,
            "Computes the Euclidean distance between two points."
        );
        assert_eq!(block.params.len(), 2);
        assert_eq!(block.params[0].name, "x");
        assert_eq!(block.params[0].ty.as_deref(), Some("number"));
        assert!(!block.params[0].optional);
        assert_eq!(block.params[0].description, "Horizontal delta");
        assert_eq!(block.params[1].name, "y");
        assert!(block.params[1].optional);
        assert_eq!(
            block.returns,
            Some((Some("number".to_string()), "The distance".to_string()))
        );

        let md = block.format_markdown().expect("expected markdown");
        assert!(md.contains("Euclidean distance"));
        assert!(md.contains("`@param` `x` — Horizontal delta"));
        assert!(md.contains("`@returns` — The distance"));
    }

    #[test]
    fn parses_nested_braces_in_type_and_typedef_properties() {
        let type_block = parse_jsdoc_block(" @type {{ id: number, meta: { active: boolean } }} ");
        assert_eq!(
            type_block.type_tag.as_deref(),
            Some("{ id: number, meta: { active: boolean } }")
        );
        // Bare `@type` without prose should not emit empty markdown.
        assert_eq!(type_block.format_markdown(), None);

        let td_block = parse_jsdoc_block(
            r#"
             * @typedef {Object} User
             * @property {number} id - Unique identifier
             * @prop {string} [nick] - Optional nickname
             "#,
        );
        let td = td_block.typedef.expect("expected typedef");
        assert_eq!(td.name, "User");
        assert_eq!(td.base_ty.as_deref(), Some("Object"));
        assert_eq!(td.properties.len(), 2);
        assert_eq!(td.properties[0].name, "id");
        assert_eq!(td.properties[1].name, "nick");
        assert!(td.properties[1].optional);
    }
}
