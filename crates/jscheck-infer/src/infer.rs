//! AST constraint generation driving the `jscheck-types` Simple-sub solver.
//!
//! # Attribution
//! Constraint generation and level-based let-polymorphism follow Hindley–Milner
//! (Damas & Milner, POPL 1982) and Simple-sub (Parreaux, ICFP 2020).
//! See `docs/REFERENCES.md`.

use std::collections::HashMap;

use jscheck_types::{Polarity, Solver, Span, TypeId, TypeScheme, format_type_with_polarity};
use oxc_ast::ast::{
    BindingPattern, Declaration, Expression, Program, Statement, VariableDeclaration,
};
use oxc_semantic::{Scoping, SymbolId};
use oxc_span::GetSpan;

use crate::BindingInfo;

#[derive(Copy, Clone, Debug)]
enum BindingEntry {
    Mono(TypeId),
    #[allow(dead_code)]
    Poly(TypeScheme),
}

/// Result of running type inference over a parsed JS AST slice.
pub struct InferredSlice {
    pub bindings: Vec<BindingInfo>,
    pub hover_entries: Vec<(Span, String)>,
}

/// Infer types for all statements and bindings in `program`, shifting spans by `base_offset`.
pub fn infer_program(program: &Program<'_>, scoping: &Scoping, base_offset: u32) -> InferredSlice {
    let mut ctx = InferCtx {
        solver: Solver::new(),
        scoping,
        base_offset,
        level: 0,
        symbols: HashMap::new(),
        param_symbols: HashMap::new(),
        hover_types: Vec::new(),
    };

    ctx.infer_statements(&program.body);
    ctx.finish()
}

struct InferCtx<'a> {
    solver: Solver,
    scoping: &'a Scoping,
    base_offset: u32,
    level: u32,
    symbols: HashMap<SymbolId, BindingEntry>,
    param_symbols: HashMap<SymbolId, bool>,
    hover_types: Vec<(Span, TypeId, Polarity)>,
}

impl<'a> InferCtx<'a> {
    fn span_of<T: GetSpan>(&self, node: &T) -> Span {
        let raw = node.span();
        Span::new(
            raw.start.saturating_add(self.base_offset),
            raw.end.saturating_add(self.base_offset),
        )
    }

    fn shift_raw_span(&self, raw: oxc_span::Span) -> Span {
        Span::new(
            raw.start.saturating_add(self.base_offset),
            raw.end.saturating_add(self.base_offset),
        )
    }

    fn infer_statements(&mut self, stmts: &[Statement<'_>]) {
        for stmt in stmts {
            self.infer_statement(stmt);
        }
    }

    fn infer_statement(&mut self, stmt: &Statement<'_>) {
        match stmt {
            Statement::VariableDeclaration(decl) => self.infer_variable_declaration(decl),
            Statement::ExpressionStatement(expr_stmt) => {
                self.infer_expression(&expr_stmt.expression);
            }
            Statement::BlockStatement(block) => {
                self.infer_statements(&block.body);
            }
            Statement::ExportDeclaration(export) => {
                self.infer_declaration(&export.declaration);
            }
            Statement::ExportDefaultDeclaration(export) => {
                if let Some(expr) = export.declaration.as_expression() {
                    self.infer_expression(expr);
                }
            }
            _ => {}
        }
    }

    fn infer_declaration(&mut self, decl: &Declaration<'_>) {
        if let Declaration::VariableDeclaration(var_decl) = decl {
            self.infer_variable_declaration(var_decl);
        }
    }

    fn infer_variable_declaration(&mut self, decl: &VariableDeclaration<'_>) {
        for declarator in &decl.declarations {
            let init_ty = match &declarator.init {
                Some(expr) => self.infer_expression(expr),
                None => self.solver.arena.undefined(),
            };

            if let BindingPattern::BindingIdentifier(ident) = &declarator.id {
                let span = self.shift_raw_span(ident.span);
                if let Some(sym_id) = ident.symbol_id.get() {
                    self.symbols.insert(sym_id, BindingEntry::Mono(init_ty));
                }
                self.hover_types.push((span, init_ty, Polarity::Positive));
            }
        }
    }

    fn infer_expression(&mut self, expr: &Expression<'_>) -> TypeId {
        let span = self.span_of(expr);
        let ty = match expr {
            Expression::StringLiteral(_) | Expression::TemplateLiteral(_) => {
                self.solver.arena.string()
            }
            Expression::NumericLiteral(_) => self.solver.arena.number(),
            Expression::BooleanLiteral(_) => self.solver.arena.boolean(),
            Expression::NullLiteral(_) => self.solver.arena.null(),
            Expression::BigIntLiteral(_) => self.solver.arena.bigint(),
            Expression::ParenthesizedExpression(paren) => self.infer_expression(&paren.expression),
            Expression::Identifier(ident) => {
                let ref_id = ident.reference_id();
                if let Some(sym_id) = self.scoping.get_reference(ref_id).symbol_id() {
                    self.lookup_symbol(sym_id)
                } else if ident.name.as_str() == "undefined" {
                    self.solver.arena.undefined()
                } else {
                    self.solver.arena.unknown()
                }
            }
            _ => self.solver.arena.unknown(),
        };

        self.hover_types.push((span, ty, Polarity::Positive));
        ty
    }

    fn lookup_symbol(&mut self, sym_id: SymbolId) -> TypeId {
        match self.symbols.get(&sym_id).copied() {
            Some(BindingEntry::Mono(ty)) => ty,
            Some(BindingEntry::Poly(scheme)) => self.solver.instantiate(scheme, self.level),
            None => self.solver.arena.unknown(),
        }
    }

    fn finish(self) -> InferredSlice {
        let mut bindings = Vec::new();
        let mut hover_entries = Vec::new();

        for symbol_id in self.scoping.symbol_ids() {
            let name = self.scoping.symbol_name(symbol_id).to_string();
            let span = self.shift_raw_span(self.scoping.symbol_span(symbol_id));
            let scope_id = self.scoping.symbol_scope_id(symbol_id).index() as u32;
            let is_param = self.param_symbols.get(&symbol_id).copied().unwrap_or(false);
            let polarity = if is_param {
                Polarity::Negative
            } else {
                Polarity::Positive
            };

            let inferred_type = match self.symbols.get(&symbol_id).copied() {
                Some(BindingEntry::Mono(ty)) => {
                    format_type_with_polarity(&self.solver.arena, ty, polarity)
                }
                Some(BindingEntry::Poly(scheme)) => {
                    format_type_with_polarity(&self.solver.arena, scheme.body, Polarity::Positive)
                }
                None => "unknown".to_string(),
            };

            hover_entries.push((span, inferred_type.clone()));
            bindings.push(BindingInfo {
                name,
                span,
                scope_id,
                inferred_type,
            });
        }

        for (span, ty, pol) in self.hover_types {
            let rendered = format_type_with_polarity(&self.solver.arena, ty, pol);
            hover_entries.push((span, rendered));
        }

        InferredSlice {
            bindings,
            hover_entries,
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::test_harness::{assert_inline, assert_inline_html};

    #[test]
    fn infers_primitive_literals_and_bindings() {
        assert_inline(
            r#"
const s = "hello";
//    ^? string

const n = 42;
//    ^? number

const b = true;
//    ^? boolean

const z = null;
//    ^? null

const u = undefined;
//    ^? undefined

const big = 10n;
//    ^? bigint

const tpl = `hello ${s}`;
//    ^? string

let empty;
//  ^? undefined
"#,
        );
    }

    #[test]
    fn resolves_variable_references_and_block_shadowing() {
        assert_inline(
            r#"
const x = "outer";
const copy = x;
//    ^? string
//           ^? string
{
  const x = 123;
  const inner = x;
  //    ^? number
  //            ^? number
}
const after = x;
//    ^? string
"#,
        );
    }

    #[test]
    fn infers_primitives_inside_html_script_tags() {
        assert_inline_html(
            r#"<!doctype html>
<html>
  <body>
    <script>
      const greeting = "hello";
      //    ^? string
      const alias = greeting;
      //    ^? string
    </script>
    <script type="module">
      export const port = 8080;
      //           ^? number
    </script>
  </body>
</html>
"#,
        );
    }
}
