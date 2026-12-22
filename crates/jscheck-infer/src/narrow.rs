//! Control-flow type narrowing predicate extraction and type refinement.
//!
//! Supports `typeof x === "..."`, `x === null` / `x != null`, `x === undefined`,
//! truthiness (`if (x)` / `if (!x)`), compound `&&`/`||` guards (via De Morgan's law),
//! `"prop" in obj`, and `Array.isArray(x)`.

use std::collections::HashMap;

use jscheck_types::{ClassId, GuardKind, Prim, Solver, Span, TypeData, TypeId};
use oxc_ast::ast::{
    BinaryOperator, BindingPattern, Expression, FormalParameters, LogicalOperator, UnaryOperator,
};
use oxc_semantic::{Scoping, SymbolId};

/// Shared read-only context passed to exact branch-guard extraction.
pub(crate) struct GuardContext<'a> {
    pub(crate) scoping: &'a Scoping,
    pub(crate) class_ids: &'a HashMap<SymbolId, ClassId>,
    /// `const t = typeof o.prop` aliases mapping `t` -> `(base_sym, prop_path)`.
    pub(crate) typeof_aliases: &'a HashMap<SymbolId, (SymbolId, Vec<String>)>,
    /// Auto-inferred type-guard predicate functions mapping `fn_sym` -> `(param_idx, guard)`.
    pub(crate) fn_predicates: &'a HashMap<SymbolId, (usize, GuardKind)>,
}

/// A single flow-sensitive narrowing fact extracted from a branch condition.
#[derive(Clone, Eq, PartialEq, Debug)]
pub(crate) enum NarrowFact {
    Typeof {
        sym: SymbolId,
        tag: String,
        positive: bool,
    },
    NullCheck {
        sym: SymbolId,
        include_undefined: bool,
        positive: bool,
    },
    UndefinedCheck {
        sym: SymbolId,
        positive: bool,
    },
    Truthy {
        sym: SymbolId,
        positive: bool,
    },
    HasProp {
        sym: SymbolId,
        prop: String,
        positive: bool,
    },
    PropTruthy {
        sym: SymbolId,
        prop: String,
        positive: bool,
    },
    PropNullCheck {
        sym: SymbolId,
        prop: String,
        include_undefined: bool,
        positive: bool,
    },
    PropUndefinedCheck {
        sym: SymbolId,
        prop: String,
        positive: bool,
    },
    IsArray {
        sym: SymbolId,
        positive: bool,
    },
    PropEqualsStr {
        sym: SymbolId,
        prop: String,
        value: String,
        positive: bool,
    },
    InstanceOf {
        sym: SymbolId,
        class_sym: Option<SymbolId>,
        positive: bool,
    },
}

impl NarrowFact {
    pub(crate) fn symbol(&self) -> SymbolId {
        match self {
            Self::Typeof { sym, .. }
            | Self::NullCheck { sym, .. }
            | Self::UndefinedCheck { sym, .. }
            | Self::Truthy { sym, .. }
            | Self::HasProp { sym, .. }
            | Self::PropTruthy { sym, .. }
            | Self::PropNullCheck { sym, .. }
            | Self::PropUndefinedCheck { sym, .. }
            | Self::IsArray { sym, .. }
            | Self::PropEqualsStr { sym, .. }
            | Self::InstanceOf { sym, .. } => *sym,
        }
    }
}

/// Extract a static property path `sym.p1.p2...` (stripping outer parentheses, max depth 8).
pub(crate) fn extract_expr_path(
    expr: &Expression<'_>,
    scoping: &Scoping,
) -> Option<(SymbolId, Vec<String>)> {
    match expr {
        Expression::ParenthesizedExpression(p) => extract_expr_path(&p.expression, scoping),
        Expression::Identifier(id) => {
            let sym = scoping.get_reference(id.reference_id()).symbol_id()?;
            Some((sym, Vec::new()))
        }
        Expression::StaticMemberExpression(member) => {
            let (sym, mut path) = extract_expr_path(&member.object, scoping)?;
            if path.len() >= 8 {
                return None;
            }
            path.push(member.property.name.as_str().to_string());
            Some((sym, path))
        }
        _ => None,
    }
}

/// Extract an exact, pure single-scrutinee guard predicate from a branch condition `expr`.
///
/// Returns `Some((sym, guard))` **only** when the entire condition is captured faithfully by
/// `guard` on `sym` (no unmodeled side conditions dropped), so 3-valued evaluation
/// (`AlwaysTrue` / `AlwaysFalse` / `Either`) is sound for pruning dead polymorphic branches.
pub(crate) fn extract_branch_guard(
    expr: &Expression<'_>,
    ctx: &GuardContext<'_>,
) -> Option<(SymbolId, GuardKind)> {
    extract_branch_guard_depth(expr, ctx, 0)
}

fn extract_branch_guard_depth(
    expr: &Expression<'_>,
    ctx: &GuardContext<'_>,
    depth: u8,
) -> Option<(SymbolId, GuardKind)> {
    if depth >= 16 {
        return None;
    }
    let scoping = ctx.scoping;
    match expr {
        Expression::ParenthesizedExpression(paren) => {
            extract_branch_guard_depth(&paren.expression, ctx, depth + 1)
        }
        Expression::UnaryExpression(unary) if unary.operator == UnaryOperator::LogicalNot => {
            let (sym, inner) = extract_branch_guard_depth(&unary.argument, ctx, depth + 1)?;
            Some((sym, negate_guard(inner)))
        }
        Expression::LogicalExpression(logical) => {
            let (sym_l, g_l) = extract_branch_guard_depth(&logical.left, ctx, depth + 1)?;
            let (sym_r, g_r) = extract_branch_guard_depth(&logical.right, ctx, depth + 1)?;
            if sym_l != sym_r {
                return None;
            }
            match logical.operator {
                LogicalOperator::And => Some((sym_l, GuardKind::And(Box::new(g_l), Box::new(g_r)))),
                LogicalOperator::Or => {
                    // De Morgan: `a || b` <=> `!(!a && !b)`.
                    let neg_both =
                        GuardKind::And(Box::new(negate_guard(g_l)), Box::new(negate_guard(g_r)));
                    Some((sym_l, GuardKind::Not(Box::new(neg_both))))
                }
                _ => None,
            }
        }
        Expression::Identifier(_) | Expression::StaticMemberExpression(_) => {
            let (sym, path) = extract_expr_path(expr, scoping)?;
            Some((sym, GuardKind::prop_path(&path, GuardKind::Truthy)))
        }
        Expression::BinaryExpression(bin) => match bin.operator {
            BinaryOperator::StrictEquality
            | BinaryOperator::Equality
            | BinaryOperator::StrictInequality
            | BinaryOperator::Inequality => {
                let is_eq = matches!(
                    bin.operator,
                    BinaryOperator::StrictEquality | BinaryOperator::Equality
                );
                let is_loose = matches!(
                    bin.operator,
                    BinaryOperator::Equality | BinaryOperator::Inequality
                );
                if let Some((sym, path, tag)) =
                    extract_typeof_path_pair(&bin.left, &bin.right, scoping)
                        .or_else(|| extract_typeof_path_pair(&bin.right, &bin.left, scoping))
                {
                    return Some((
                        sym,
                        GuardKind::prop_path(
                            &path,
                            GuardKind::Typeof {
                                tag,
                                positive: is_eq,
                            },
                        ),
                    ));
                }
                // Stored `const t = typeof o.prop; if (t === "string") ...`
                if let Some((sym, path, tag)) =
                    extract_typeof_alias_pair(&bin.left, &bin.right, ctx)
                        .or_else(|| extract_typeof_alias_pair(&bin.right, &bin.left, ctx))
                {
                    return Some((
                        sym,
                        GuardKind::prop_path(
                            &path,
                            GuardKind::Typeof {
                                tag,
                                positive: is_eq,
                            },
                        ),
                    ));
                }
                if let Some((sym, path, null_guard)) =
                    extract_path_nullish_pair(&bin.left, &bin.right, scoping, is_loose, is_eq)
                        .or_else(|| {
                            extract_path_nullish_pair(
                                &bin.right, &bin.left, scoping, is_loose, is_eq,
                            )
                        })
                {
                    return Some((sym, GuardKind::prop_path(&path, null_guard)));
                }
                if let Some((sym, path, value)) =
                    extract_path_eq_str_pair(&bin.left, &bin.right, scoping)
                        .or_else(|| extract_path_eq_str_pair(&bin.right, &bin.left, scoping))
                {
                    return Some((
                        sym,
                        GuardKind::prop_path(
                            &path,
                            GuardKind::EqualsStr {
                                value,
                                positive: is_eq,
                            },
                        ),
                    ));
                }
                if let Some((sym, path, value)) =
                    extract_path_eq_bool_pair(&bin.left, &bin.right, scoping)
                        .or_else(|| extract_path_eq_bool_pair(&bin.right, &bin.left, scoping))
                {
                    return Some((
                        sym,
                        GuardKind::prop_path(
                            &path,
                            GuardKind::EqualsBool {
                                value,
                                positive: is_eq,
                            },
                        ),
                    ));
                }
                None
            }
            BinaryOperator::In => {
                let prop = string_literal_value(&bin.left)?;
                let (sym, path) = extract_expr_path(&bin.right, scoping)?;
                Some((sym, GuardKind::prop_path(&path, GuardKind::HasProp(prop))))
            }
            BinaryOperator::Instanceof => {
                let (sym, path) = extract_expr_path(&bin.left, scoping)?;
                let class_sym = ident_symbol(unwrap_parens(&bin.right), scoping)?;
                let &cid = ctx.class_ids.get(&class_sym)?;
                Some((sym, GuardKind::prop_path(&path, GuardKind::InstanceOf(cid))))
            }
            _ => None,
        },
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(member) = &call.callee
                && let Expression::Identifier(obj) = &member.object
                && obj.name.as_str() == "Array"
                && member.property.name.as_str() == "isArray"
                && let Some(arg) = call.arguments.first().and_then(|a| a.as_expression())
                && let Some((sym, path)) = extract_expr_path(arg, scoping)
            {
                return Some((sym, GuardKind::prop_path(&path, GuardKind::IsArray)));
            }
            // `Boolean(expr)` has identical truthiness to `expr`.
            if let Expression::Identifier(id) = unwrap_parens(&call.callee) {
                let callee_sym = scoping.get_reference(id.reference_id()).symbol_id();
                if id.name.as_str() == "Boolean"
                    && callee_sym.is_none()
                    && let Some(arg) = call.arguments.first().and_then(|a| a.as_expression())
                {
                    return extract_branch_guard_depth(arg, ctx, depth + 1);
                }
                // Auto-inferred type-guard predicate function call (`isString(o.prop)`).
                if let Some(sym) = callee_sym
                    && let Some((param_idx, pred_guard)) = ctx.fn_predicates.get(&sym)
                    && let Some(arg) = call
                        .arguments
                        .get(*param_idx)
                        .and_then(|a| a.as_expression())
                    && let Some((arg_sym, arg_path)) = extract_expr_path(arg, scoping)
                {
                    return Some((arg_sym, GuardKind::prop_path(&arg_path, pred_guard.clone())));
                }
            }
            None
        }
        _ => None,
    }
}

fn extract_typeof_alias_pair(
    alias_side: &Expression<'_>,
    lit_side: &Expression<'_>,
    ctx: &GuardContext<'_>,
) -> Option<(SymbolId, Vec<String>, String)> {
    let sym = ident_symbol(unwrap_parens(alias_side), ctx.scoping)?;
    let (base_sym, path) = ctx.typeof_aliases.get(&sym)?;
    let tag = string_literal_value(unwrap_parens(lit_side))?;
    Some((*base_sym, path.clone(), tag))
}

/// If `body_expr` is a pure guard predicate on one of `params`, return `(param_idx, guard)`
/// so callers of this helper function get automatic type narrowing with zero annotations.
pub(crate) fn extract_function_predicate(
    params: &FormalParameters<'_>,
    body_expr: &Expression<'_>,
    ctx: &GuardContext<'_>,
) -> Option<(usize, GuardKind)> {
    let (guard_sym, guard) = extract_branch_guard(body_expr, ctx)?;
    for (idx, item) in params.items.iter().enumerate() {
        if let BindingPattern::BindingIdentifier(id) = &item.pattern
            && id.symbol_id.get() == Some(guard_sym)
        {
            return Some((idx, guard));
        }
    }
    None
}

/// Extract a string literal value (unwrapping outer parentheses), if `expr` is a string literal.
pub(crate) fn extract_string_literal(expr: &Expression<'_>) -> Option<String> {
    string_literal_value(unwrap_parens(expr))
}

/// Combine multiple guards with logical OR (`g1 || g2 || ...`) via De Morgan's law.
pub(crate) fn or_guards(guards: Vec<GuardKind>) -> Option<GuardKind> {
    let mut iter = guards.into_iter();
    let first = iter.next()?;
    let mut acc = first;
    for g in iter {
        acc = GuardKind::Not(Box::new(GuardKind::And(
            Box::new(negate_guard(acc)),
            Box::new(negate_guard(g)),
        )));
    }
    Some(acc)
}

/// Combine multiple guards with logical AND (`g1 && g2 && ...`).
pub(crate) fn and_guards(guards: Vec<GuardKind>) -> Option<GuardKind> {
    let mut iter = guards.into_iter();
    let first = iter.next()?;
    let mut acc = first;
    for g in iter {
        acc = GuardKind::And(Box::new(acc), Box::new(g));
    }
    Some(acc)
}

fn extract_typeof_path_pair(
    lhs: &Expression<'_>,
    rhs: &Expression<'_>,
    scoping: &Scoping,
) -> Option<(SymbolId, Vec<String>, String)> {
    let lhs = unwrap_parens(lhs);
    let Expression::UnaryExpression(unary) = lhs else {
        return None;
    };
    if unary.operator != UnaryOperator::Typeof {
        return None;
    }
    let (sym, path) = extract_expr_path(&unary.argument, scoping)?;
    let tag = string_literal_value(unwrap_parens(rhs))?;
    Some((sym, path, tag))
}

fn extract_path_nullish_pair(
    path_side: &Expression<'_>,
    lit_side: &Expression<'_>,
    scoping: &Scoping,
    is_loose: bool,
    is_eq: bool,
) -> Option<(SymbolId, Vec<String>, GuardKind)> {
    let (sym, path) = extract_expr_path(path_side, scoping)?;
    let lit = unwrap_parens(lit_side);
    let non_null_guard = match lit {
        Expression::NullLiteral(_) => {
            if is_loose {
                GuardKind::NonNullish
            } else {
                GuardKind::NotNull
            }
        }
        Expression::Identifier(id)
            if id.name.as_str() == "undefined"
                && scoping
                    .get_reference(id.reference_id())
                    .symbol_id()
                    .is_none() =>
        {
            if is_loose {
                GuardKind::NonNullish
            } else {
                GuardKind::NotUndefined
            }
        }
        _ => return None,
    };
    let guard = if is_eq {
        GuardKind::Not(Box::new(non_null_guard))
    } else {
        non_null_guard
    };
    Some((sym, path, guard))
}

fn extract_path_eq_str_pair(
    path_side: &Expression<'_>,
    lit_side: &Expression<'_>,
    scoping: &Scoping,
) -> Option<(SymbolId, Vec<String>, String)> {
    let (sym, path) = extract_expr_path(path_side, scoping)?;
    let value = string_literal_value(unwrap_parens(lit_side))?;
    Some((sym, path, value))
}

fn extract_path_eq_bool_pair(
    path_side: &Expression<'_>,
    lit_side: &Expression<'_>,
    scoping: &Scoping,
) -> Option<(SymbolId, Vec<String>, bool)> {
    let (sym, path) = extract_expr_path(path_side, scoping)?;
    let Expression::BooleanLiteral(b) = unwrap_parens(lit_side) else {
        return None;
    };
    Some((sym, path, b.value))
}

pub(crate) fn unwrap_parens<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
    while let Expression::ParenthesizedExpression(p) = expr {
        expr = &p.expression;
    }
    expr
}

/// Extract property guards on `this.<prop>` that hold when `expr` evaluates to `truthy`
/// (e.g. `this.referenceNode ? this.referenceNode.mergeable : ...`, `if (this.x !== null)`).
pub(crate) fn extract_this_prop_guards(
    expr: &Expression<'_>,
    scoping: &Scoping,
    truthy: bool,
) -> Vec<(String, GuardKind)> {
    let mut out = Vec::new();
    extract_this_prop_guards_into(expr, scoping, truthy, &mut out);
    out
}

fn extract_this_prop_name(expr: &Expression<'_>) -> Option<String> {
    let Expression::StaticMemberExpression(member) = unwrap_parens(expr) else {
        return None;
    };
    if matches!(unwrap_parens(&member.object), Expression::ThisExpression(_)) {
        Some(member.property.name.as_str().to_string())
    } else {
        None
    }
}

fn extract_this_prop_guards_into(
    expr: &Expression<'_>,
    scoping: &Scoping,
    truthy: bool,
    out: &mut Vec<(String, GuardKind)>,
) {
    match unwrap_parens(expr) {
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            extract_this_prop_guards_into(&u.argument, scoping, !truthy, out);
        }
        Expression::LogicalExpression(logical) => match (logical.operator, truthy) {
            (LogicalOperator::And, true) => {
                extract_this_prop_guards_into(&logical.left, scoping, true, out);
                extract_this_prop_guards_into(&logical.right, scoping, true, out);
            }
            (LogicalOperator::Or, false) => {
                extract_this_prop_guards_into(&logical.left, scoping, false, out);
                extract_this_prop_guards_into(&logical.right, scoping, false, out);
            }
            _ => {}
        },
        Expression::StaticMemberExpression(_) => {
            if let Some(prop) = extract_this_prop_name(expr) {
                let guard = if truthy {
                    GuardKind::Truthy
                } else {
                    GuardKind::Falsy
                };
                out.push((prop, guard));
            }
        }
        Expression::BinaryExpression(bin) => match bin.operator {
            BinaryOperator::StrictEquality
            | BinaryOperator::Equality
            | BinaryOperator::StrictInequality
            | BinaryOperator::Inequality => {
                let is_eq = matches!(
                    bin.operator,
                    BinaryOperator::StrictEquality | BinaryOperator::Equality
                );
                let is_loose = matches!(
                    bin.operator,
                    BinaryOperator::Equality | BinaryOperator::Inequality
                );
                let effective_eq = if truthy { is_eq } else { !is_eq };

                // `this.prop === null` / `this.prop != null` / `this.prop !== undefined`
                let null_pair = |side: &Expression<'_>, lit: &Expression<'_>| {
                    let prop = extract_this_prop_name(side)?;
                    let non_null = match unwrap_parens(lit) {
                        Expression::NullLiteral(_) => {
                            if is_loose {
                                GuardKind::NonNullish
                            } else {
                                GuardKind::NotNull
                            }
                        }
                        Expression::Identifier(id)
                            if id.name.as_str() == "undefined"
                                && scoping
                                    .get_reference(id.reference_id())
                                    .symbol_id()
                                    .is_none() =>
                        {
                            if is_loose {
                                GuardKind::NonNullish
                            } else {
                                GuardKind::NotUndefined
                            }
                        }
                        _ => return None,
                    };
                    let g = if effective_eq {
                        GuardKind::Not(Box::new(non_null))
                    } else {
                        non_null
                    };
                    Some((prop, g))
                };
                if let Some(pair) =
                    null_pair(&bin.left, &bin.right).or_else(|| null_pair(&bin.right, &bin.left))
                {
                    out.push(pair);
                    return;
                }

                // `typeof this.prop === "string"`
                let typeof_pair = |side: &Expression<'_>, lit: &Expression<'_>| {
                    let Expression::UnaryExpression(u) = unwrap_parens(side) else {
                        return None;
                    };
                    if u.operator != UnaryOperator::Typeof {
                        return None;
                    }
                    let prop = extract_this_prop_name(&u.argument)?;
                    let tag = string_literal_value(unwrap_parens(lit))?;
                    Some((
                        prop,
                        GuardKind::Typeof {
                            tag,
                            positive: effective_eq,
                        },
                    ))
                };
                if let Some(pair) = typeof_pair(&bin.left, &bin.right)
                    .or_else(|| typeof_pair(&bin.right, &bin.left))
                {
                    out.push(pair);
                }
            }
            BinaryOperator::Instanceof if truthy => {
                if let Some(prop) = extract_this_prop_name(&bin.left) {
                    out.push((prop, GuardKind::NonNullish));
                }
            }
            _ => {}
        },
        _ => {}
    }
}

pub(crate) fn negate_guard(guard: GuardKind) -> GuardKind {
    match guard {
        GuardKind::Truthy => GuardKind::Falsy,
        GuardKind::Falsy => GuardKind::Truthy,
        GuardKind::Not(inner) => *inner,
        GuardKind::Typeof { tag, positive } => GuardKind::Typeof {
            tag,
            positive: !positive,
        },
        GuardKind::EqualsStr { value, positive } => GuardKind::EqualsStr {
            value,
            positive: !positive,
        },
        GuardKind::EqualsBool { value, positive } => GuardKind::EqualsBool {
            value,
            positive: !positive,
        },
        other => GuardKind::Not(Box::new(other)),
    }
}

/// Extract narrowing facts that hold when `expr` evaluates to `truthy` (`true` for then-branch,
/// `false` for else-branch).
pub(crate) fn extract_facts(
    expr: &Expression<'_>,
    scoping: &Scoping,
    truthy: bool,
) -> Vec<NarrowFact> {
    let mut facts = Vec::new();
    extract_facts_into(expr, scoping, truthy, &mut facts);
    facts
}

fn extract_facts_into(
    expr: &Expression<'_>,
    scoping: &Scoping,
    truthy: bool,
    out: &mut Vec<NarrowFact>,
) {
    match expr {
        Expression::ParenthesizedExpression(paren) => {
            extract_facts_into(&paren.expression, scoping, truthy, out);
        }
        Expression::UnaryExpression(unary) if unary.operator == UnaryOperator::LogicalNot => {
            extract_facts_into(&unary.argument, scoping, !truthy, out);
        }
        Expression::LogicalExpression(logical) => match (logical.operator, truthy) {
            // `a && b` is true => both `a` and `b` are true.
            (LogicalOperator::And, true) => {
                extract_facts_into(&logical.left, scoping, true, out);
                extract_facts_into(&logical.right, scoping, true, out);
            }
            // `a || b` is false => both `a` and `b` are false (De Morgan).
            (LogicalOperator::Or, false) => {
                extract_facts_into(&logical.left, scoping, false, out);
                extract_facts_into(&logical.right, scoping, false, out);
            }
            _ => {}
        },
        Expression::Identifier(ident) => {
            if let Some(sym) = scoping.get_reference(ident.reference_id()).symbol_id() {
                out.push(NarrowFact::Truthy {
                    sym,
                    positive: truthy,
                });
            }
        }
        Expression::StaticMemberExpression(member) => {
            if let Some(sym) = ident_symbol(&member.object, scoping) {
                out.push(NarrowFact::PropTruthy {
                    sym,
                    prop: member.property.name.as_str().to_string(),
                    positive: truthy,
                });
            }
        }
        Expression::BinaryExpression(bin) => {
            match bin.operator {
                BinaryOperator::StrictEquality
                | BinaryOperator::Equality
                | BinaryOperator::StrictInequality
                | BinaryOperator::Inequality => {
                    let is_eq = matches!(
                        bin.operator,
                        BinaryOperator::StrictEquality | BinaryOperator::Equality
                    );
                    let is_loose = matches!(
                        bin.operator,
                        BinaryOperator::Equality | BinaryOperator::Inequality
                    );
                    let positive = if is_eq { truthy } else { !truthy };

                    // Check `typeof x === "tag"` and `"tag" === typeof x`.
                    if let Some((sym, tag)) = extract_typeof_pair(&bin.left, &bin.right, scoping)
                        .or_else(|| extract_typeof_pair(&bin.right, &bin.left, scoping))
                    {
                        out.push(NarrowFact::Typeof { sym, tag, positive });
                        return;
                    }

                    // Check `x === null` / `x == null` / `x === undefined` (both sides).
                    if let Some(fact) =
                        extract_nullish_pair(&bin.left, &bin.right, scoping, is_loose, positive)
                            .or_else(|| {
                                extract_nullish_pair(
                                    &bin.right, &bin.left, scoping, is_loose, positive,
                                )
                            })
                    {
                        out.push(fact);
                        return;
                    }

                    // Check `obj.prop === null` / `obj.prop != null` / `obj.prop === undefined` (both sides).
                    if let Some(fact) = extract_prop_nullish_pair(
                        &bin.left, &bin.right, scoping, is_loose, positive,
                    )
                    .or_else(|| {
                        extract_prop_nullish_pair(
                            &bin.right, &bin.left, scoping, is_loose, positive,
                        )
                    }) {
                        out.push(fact);
                        return;
                    }

                    // Check discriminated property equality `obj.kind === "num"` (both sides).
                    if let Some(fact) = extract_prop_eq_str(
                        &bin.left, &bin.right, scoping, positive,
                    )
                    .or_else(|| extract_prop_eq_str(&bin.right, &bin.left, scoping, positive))
                    {
                        out.push(fact);
                    }
                }
                BinaryOperator::In => {
                    if let (Some(prop), Some(sym)) = (
                        string_literal_value(&bin.left),
                        ident_symbol(&bin.right, scoping),
                    ) {
                        out.push(NarrowFact::HasProp {
                            sym,
                            prop,
                            positive: truthy,
                        });
                    }
                }
                BinaryOperator::Instanceof => {
                    if let Some(sym) = ident_symbol(&bin.left, scoping) {
                        out.push(NarrowFact::InstanceOf {
                            sym,
                            class_sym: ident_symbol(&bin.right, scoping),
                            positive: truthy,
                        });
                    }
                }
                _ => {}
            }
        }
        Expression::CallExpression(call) => {
            // `Array.isArray(x)`
            if let Expression::StaticMemberExpression(member) = &call.callee
                && let Expression::Identifier(obj) = &member.object
                && obj.name.as_str() == "Array"
                && member.property.name.as_str() == "isArray"
                && let Some(arg) = call.arguments.first().and_then(|a| a.as_expression())
                && let Some(sym) = ident_symbol(arg, scoping)
            {
                out.push(NarrowFact::IsArray {
                    sym,
                    positive: truthy,
                });
            }
        }
        _ => {}
    }
}

fn extract_typeof_pair(
    lhs: &Expression<'_>,
    rhs: &Expression<'_>,
    scoping: &Scoping,
) -> Option<(SymbolId, String)> {
    let Expression::UnaryExpression(unary) = lhs else {
        return None;
    };
    if unary.operator != UnaryOperator::Typeof {
        return None;
    }
    let sym = ident_symbol(&unary.argument, scoping)?;
    let tag = string_literal_value(rhs)?;
    Some((sym, tag))
}

fn extract_nullish_pair(
    ident_side: &Expression<'_>,
    lit_side: &Expression<'_>,
    scoping: &Scoping,
    is_loose: bool,
    positive: bool,
) -> Option<NarrowFact> {
    let sym = ident_symbol(ident_side, scoping)?;
    match lit_side {
        Expression::NullLiteral(_) => Some(NarrowFact::NullCheck {
            sym,
            include_undefined: is_loose,
            positive,
        }),
        Expression::Identifier(id)
            if id.name.as_str() == "undefined"
                && scoping
                    .get_reference(id.reference_id())
                    .symbol_id()
                    .is_none() =>
        {
            if is_loose {
                Some(NarrowFact::NullCheck {
                    sym,
                    include_undefined: true,
                    positive,
                })
            } else {
                Some(NarrowFact::UndefinedCheck { sym, positive })
            }
        }
        _ => None,
    }
}

fn extract_prop_nullish_pair(
    member_side: &Expression<'_>,
    lit_side: &Expression<'_>,
    scoping: &Scoping,
    is_loose: bool,
    positive: bool,
) -> Option<NarrowFact> {
    let Expression::StaticMemberExpression(member) = member_side else {
        return None;
    };
    let sym = ident_symbol(&member.object, scoping)?;
    let prop = member.property.name.as_str().to_string();
    match lit_side {
        Expression::NullLiteral(_) => Some(NarrowFact::PropNullCheck {
            sym,
            prop,
            include_undefined: is_loose,
            positive,
        }),
        Expression::Identifier(id)
            if id.name.as_str() == "undefined"
                && scoping
                    .get_reference(id.reference_id())
                    .symbol_id()
                    .is_none() =>
        {
            if is_loose {
                Some(NarrowFact::PropNullCheck {
                    sym,
                    prop,
                    include_undefined: true,
                    positive,
                })
            } else {
                Some(NarrowFact::PropUndefinedCheck {
                    sym,
                    prop,
                    positive,
                })
            }
        }
        _ => None,
    }
}

fn extract_prop_eq_str(
    member_side: &Expression<'_>,
    lit_side: &Expression<'_>,
    scoping: &Scoping,
    positive: bool,
) -> Option<NarrowFact> {
    let Expression::StaticMemberExpression(member) = member_side else {
        return None;
    };
    let sym = ident_symbol(&member.object, scoping)?;
    let value = string_literal_value(lit_side)?;
    Some(NarrowFact::PropEqualsStr {
        sym,
        prop: member.property.name.as_str().to_string(),
        value,
        positive,
    })
}

fn ident_symbol(expr: &Expression<'_>, scoping: &Scoping) -> Option<SymbolId> {
    match expr {
        Expression::Identifier(ident) => scoping.get_reference(ident.reference_id()).symbol_id(),
        Expression::ParenthesizedExpression(p) => ident_symbol(&p.expression, scoping),
        _ => None,
    }
}

fn string_literal_value(expr: &Expression<'_>) -> Option<String> {
    match expr {
        Expression::StringLiteral(s) => s.value.as_str().map(str::to_string),
        Expression::ParenthesizedExpression(p) => string_literal_value(&p.expression),
        _ => None,
    }
}

/// Refine `ty` according to a single [`NarrowFact`], returning the narrowed [`TypeId`].
pub(crate) fn narrow_type(
    solver: &mut Solver,
    ty: TypeId,
    fact: &NarrowFact,
    class_ids: &HashMap<SymbolId, ClassId>,
    level: u32,
    span: Span,
) -> TypeId {
    let mut leaves = Vec::new();
    let mut visited = Vec::new();
    let has_unconstrained = collect_narrowable_leaves(solver, ty, &mut leaves, &mut visited);

    // If `ty` is purely an unconstrained type variable (e.g. a polymorphic function parameter),
    // narrow positive primitive guards directly OR attach a lazy `GuardFilter` so call-site
    // arguments that fail the runtime guard never reach branch-internal constraints.
    if leaves.is_empty() && has_unconstrained {
        return narrow_unconstrained(solver, ty, fact, class_ids, level, span);
    }

    if leaves.is_empty() {
        return ty;
    }

    // Property truthiness/nullish narrowing refines the specific field inside each `Object`
    // leaf (e.g. `if (obj.list !== null)` or `if (!obj.list) obj.list = [];`) and eliminates
    // any object variant whose refined property becomes `Never`!
    if matches!(
        fact,
        NarrowFact::PropTruthy { .. }
            | NarrowFact::PropNullCheck { .. }
            | NarrowFact::PropUndefinedCheck { .. }
    ) {
        let mut refined_leaves = Vec::new();
        for leaf in leaves {
            if let Some(refined) =
                refine_object_prop_leaf(solver, leaf, fact, class_ids, level, span)
            {
                refined_leaves.push(refined);
            }
        }
        if refined_leaves.is_empty() && has_unconstrained {
            return narrow_unconstrained(solver, ty, fact, class_ids, level, span);
        }
        return solver.arena.union(refined_leaves);
    }

    let kept: Vec<TypeId> = leaves
        .into_iter()
        .filter(|&leaf| leaf_matches_fact(solver, leaf, fact, class_ids))
        .collect();

    if has_unconstrained {
        if kept.is_empty() {
            return narrow_unconstrained(solver, ty, fact, class_ids, level, span);
        }
        // Preserve both already-known matching leaves and future call-site values flowing
        // through unconstrained `Var`s via a lazy `GuardFilter`.
        let guarded = narrow_unconstrained(solver, ty, fact, class_ids, level, span);
        if guarded != ty {
            return guarded;
        }
    }

    solver.arena.union(kept)
}

fn refine_object_prop_leaf(
    solver: &mut Solver,
    leaf: TypeId,
    fact: &NarrowFact,
    class_ids: &HashMap<SymbolId, ClassId>,
    level: u32,
    span: Span,
) -> Option<TypeId> {
    let (prop, prop_fact, positive) = match fact {
        NarrowFact::PropTruthy {
            sym,
            prop,
            positive,
        } => (
            prop.as_str(),
            NarrowFact::Truthy {
                sym: *sym,
                positive: *positive,
            },
            *positive,
        ),
        NarrowFact::PropNullCheck {
            sym,
            prop,
            include_undefined,
            positive,
        } => (
            prop.as_str(),
            NarrowFact::NullCheck {
                sym: *sym,
                include_undefined: *include_undefined,
                positive: *positive,
            },
            *positive,
        ),
        NarrowFact::PropUndefinedCheck {
            sym,
            prop,
            positive,
        } => (
            prop.as_str(),
            NarrowFact::UndefinedCheck {
                sym: *sym,
                positive: *positive,
            },
            *positive,
        ),
        _ => return Some(leaf),
    };

    let TypeData::Object {
        mut fields,
        open,
        class_id,
    } = solver.arena.get(leaf).clone()
    else {
        return (!positive).then_some(leaf);
    };

    let Some(&field_ty) = fields.get(prop) else {
        if open {
            return Some(leaf);
        }
        // On a closed object missing `prop`, `obj.prop` is guaranteed `undefined`.
        let undef = solver.arena.undefined();
        let refined = narrow_type(solver, undef, &prop_fact, class_ids, level, span);
        return if matches!(solver.arena.get(refined), TypeData::Never) {
            None
        } else {
            Some(leaf)
        };
    };

    let refined_field = narrow_type(solver, field_ty, &prop_fact, class_ids, level, span);
    if matches!(solver.arena.get(refined_field), TypeData::Never) {
        return None;
    }
    if refined_field == field_ty {
        return Some(leaf);
    }
    fields.insert(prop.to_string(), refined_field);
    Some(solver.arena.alloc(TypeData::Object {
        fields,
        open,
        class_id,
    }))
}

/// Collect concrete union/lower-bound leaves of `ty`. Returns `true` if an unconstrained
/// `Var` or `Unknown`/`Dynamic` was encountered.
fn collect_narrowable_leaves(
    solver: &Solver,
    ty: TypeId,
    out: &mut Vec<TypeId>,
    visited: &mut Vec<TypeId>,
) -> bool {
    if visited.contains(&ty) {
        return false;
    }
    visited.push(ty);
    match solver.arena.get(ty) {
        TypeData::Union(ms) => {
            let mut open = false;
            for &m in ms {
                open |= collect_narrowable_leaves(solver, m, out, visited);
            }
            open
        }
        TypeData::Var(v) => {
            let lowers = &solver.arena.var(*v).lower_bounds;
            if lowers.is_empty() {
                true
            } else {
                let mut open = false;
                for &lb in lowers {
                    open |= collect_narrowable_leaves(solver, lb, out, visited);
                }
                open
            }
        }
        TypeData::Unknown | TypeData::Dynamic => true,
        TypeData::Never => false,
        _ => {
            if !out.contains(&ty) {
                out.push(ty);
            }
            false
        }
    }
}

fn narrow_unconstrained(
    solver: &mut Solver,
    orig: TypeId,
    fact: &NarrowFact,
    class_ids: &HashMap<SymbolId, ClassId>,
    level: u32,
    span: Span,
) -> TypeId {
    match fact {
        NarrowFact::Typeof {
            tag,
            positive: true,
            ..
        } => match tag.as_str() {
            "string" => solver.arena.string(),
            "number" => solver.arena.number(),
            "boolean" => solver.arena.boolean(),
            "undefined" => solver.arena.undefined(),
            "bigint" => solver.arena.bigint(),
            "symbol" => solver.arena.symbol(),
            other => {
                let (_, filtered) = solver.arena.fresh_var(level, span);
                solver.add_deferred_guard_filter(
                    orig,
                    GuardKind::Typeof {
                        tag: other.to_string(),
                        positive: true,
                    },
                    filtered,
                    span,
                );
                filtered
            }
        },
        NarrowFact::Typeof {
            tag,
            positive: false,
            ..
        } => {
            let (_, filtered) = solver.arena.fresh_var(level, span);
            solver.add_deferred_guard_filter(
                orig,
                GuardKind::Typeof {
                    tag: tag.clone(),
                    positive: false,
                },
                filtered,
                span,
            );
            filtered
        }
        NarrowFact::NullCheck {
            include_undefined,
            positive: true,
            ..
        } => {
            if *include_undefined {
                let n = solver.arena.null();
                let u = solver.arena.undefined();
                solver.arena.union(vec![n, u])
            } else {
                solver.arena.null()
            }
        }
        NarrowFact::NullCheck {
            include_undefined,
            positive: false,
            ..
        } => {
            let (_, filtered) = solver.arena.fresh_var(level, span);
            let guard = if *include_undefined {
                GuardKind::NonNullish
            } else {
                GuardKind::NotNull
            };
            solver.add_deferred_guard_filter(orig, guard, filtered, span);
            filtered
        }
        NarrowFact::UndefinedCheck { positive: true, .. } => solver.arena.undefined(),
        NarrowFact::UndefinedCheck {
            positive: false, ..
        } => {
            let (_, filtered) = solver.arena.fresh_var(level, span);
            solver.add_deferred_guard_filter(orig, GuardKind::NotUndefined, filtered, span);
            filtered
        }
        NarrowFact::Truthy { positive, .. } => {
            let (_, filtered) = solver.arena.fresh_var(level, span);
            let guard = if *positive {
                GuardKind::Truthy
            } else {
                GuardKind::Falsy
            };
            solver.add_deferred_guard_filter(orig, guard, filtered, span);
            filtered
        }
        NarrowFact::IsArray { positive: true, .. } => {
            let u = solver.arena.unknown();
            solver.arena.array(u)
        }
        NarrowFact::IsArray {
            positive: false, ..
        } => {
            let (_, filtered) = solver.arena.fresh_var(level, span);
            solver.add_deferred_guard_filter(
                orig,
                GuardKind::Not(Box::new(GuardKind::IsArray)),
                filtered,
                span,
            );
            filtered
        }
        NarrowFact::HasProp {
            prop,
            positive: true,
            ..
        } => {
            let (_, filtered) = solver.arena.fresh_var(level, span);
            solver.add_deferred_guard_filter(
                orig,
                GuardKind::HasProp(prop.clone()),
                filtered,
                span,
            );
            filtered
        }
        NarrowFact::PropTruthy {
            prop,
            positive: true,
            ..
        } => {
            let (_, filtered) = solver.arena.fresh_var(level, span);
            solver.add_deferred_guard_filter(
                orig,
                GuardKind::prop(prop.clone(), GuardKind::Truthy),
                filtered,
                span,
            );
            filtered
        }
        NarrowFact::PropNullCheck {
            prop,
            include_undefined,
            positive: false,
            ..
        } => {
            let (_, filtered) = solver.arena.fresh_var(level, span);
            let inner = if *include_undefined {
                GuardKind::NonNullish
            } else {
                GuardKind::NotNull
            };
            solver.add_deferred_guard_filter(
                orig,
                GuardKind::prop(prop.clone(), inner),
                filtered,
                span,
            );
            filtered
        }
        NarrowFact::PropUndefinedCheck {
            prop,
            positive: false,
            ..
        } => {
            let (_, filtered) = solver.arena.fresh_var(level, span);
            solver.add_deferred_guard_filter(
                orig,
                GuardKind::prop(prop.clone(), GuardKind::NotUndefined),
                filtered,
                span,
            );
            filtered
        }
        NarrowFact::PropEqualsStr {
            prop,
            value,
            positive,
            ..
        } => {
            let (_, filtered) = solver.arena.fresh_var(level, span);
            solver.add_deferred_guard_filter(
                orig,
                GuardKind::prop(
                    prop.clone(),
                    GuardKind::EqualsStr {
                        value: value.clone(),
                        positive: *positive,
                    },
                ),
                filtered,
                span,
            );
            filtered
        }
        NarrowFact::InstanceOf {
            class_sym,
            positive,
            ..
        } => {
            if let Some(&cid) = class_sym.and_then(|s| class_ids.get(&s)) {
                let guard = if *positive {
                    GuardKind::InstanceOf(cid)
                } else {
                    GuardKind::Not(Box::new(GuardKind::InstanceOf(cid)))
                };
                let (_, filtered) = solver.arena.fresh_var(level, span);
                solver.add_deferred_guard_filter(orig, guard, filtered, span);
                filtered
            } else if *positive {
                // Even when the RHS constructor is an unresolved global (e.g. `HTMLVideoElement`
                // or `VideoFrame`), `x instanceof C` is always false for `null` and `undefined`.
                let (_, filtered) = solver.arena.fresh_var(level, span);
                solver.add_deferred_guard_filter(orig, GuardKind::NonNullish, filtered, span);
                filtered
            } else {
                orig
            }
        }
        _ => orig,
    }
}

fn leaf_matches_fact(
    solver: &Solver,
    leaf: TypeId,
    fact: &NarrowFact,
    class_ids: &HashMap<SymbolId, ClassId>,
) -> bool {
    let data = solver.arena.get(leaf);
    match fact {
        NarrowFact::Typeof { tag, positive, .. } => {
            let matches = matches!(
                (data, tag.as_str()),
                (
                    TypeData::Prim(Prim::String) | TypeData::LiteralStr(_),
                    "string"
                ) | (
                    TypeData::Prim(Prim::Number) | TypeData::LiteralNum(_),
                    "number"
                ) | (
                    TypeData::Prim(Prim::Boolean) | TypeData::LiteralBool(_),
                    "boolean"
                ) | (TypeData::Prim(Prim::Undefined), "undefined")
                    | (TypeData::Prim(Prim::BigInt), "bigint")
                    | (TypeData::Prim(Prim::Symbol), "symbol")
                    | (TypeData::Func { .. }, "function")
                    | (
                        TypeData::Prim(Prim::Null) | TypeData::Object { .. } | TypeData::Array(_),
                        "object"
                    )
            );
            if *positive { matches } else { !matches }
        }
        NarrowFact::NullCheck {
            include_undefined,
            positive,
            ..
        } => {
            let is_match = matches!(data, TypeData::Prim(Prim::Null))
                || (*include_undefined && matches!(data, TypeData::Prim(Prim::Undefined)));
            if *positive { is_match } else { !is_match }
        }
        NarrowFact::UndefinedCheck { positive, .. } => {
            let is_undef = matches!(data, TypeData::Prim(Prim::Undefined));
            if *positive { is_undef } else { !is_undef }
        }
        NarrowFact::Truthy { positive, .. } => {
            if *positive {
                // Truthy branch eliminates guaranteed-falsy null/undefined/false/""/0.
                !matches!(
                    data,
                    TypeData::Prim(Prim::Null | Prim::Undefined) | TypeData::LiteralBool(false)
                ) && !matches!(data, TypeData::LiteralStr(s) if s.is_empty())
                    && !matches!(data, TypeData::LiteralNum(bits) if f64::from_bits(*bits) == 0.0)
            } else {
                // Falsy branch eliminates guaranteed-truthy objects/arrays/functions/true/non-empty strings/non-zero numbers.
                !matches!(
                    data,
                    TypeData::Object { .. }
                        | TypeData::Array(_)
                        | TypeData::Func { .. }
                        | TypeData::LiteralBool(true)
                ) && !matches!(data, TypeData::LiteralStr(s) if !s.is_empty())
                    && !matches!(data, TypeData::LiteralNum(bits) if f64::from_bits(*bits) != 0.0)
            }
        }
        NarrowFact::HasProp { prop, positive, .. }
        | NarrowFact::PropTruthy { prop, positive, .. }
        | NarrowFact::PropNullCheck { prop, positive, .. }
        | NarrowFact::PropUndefinedCheck { prop, positive, .. } => match data {
            TypeData::Object { fields, open, .. } => {
                if fields.contains_key(prop) {
                    *positive
                } else if *open {
                    true
                } else {
                    !*positive
                }
            }
            _ => !*positive,
        },
        NarrowFact::IsArray { positive, .. } => {
            let is_arr = matches!(data, TypeData::Array(_));
            if *positive { is_arr } else { !is_arr }
        }
        NarrowFact::PropEqualsStr {
            prop,
            value,
            positive,
            ..
        } => match data {
            TypeData::Object { fields, open, .. } => match fields.get(prop) {
                Some(&field_ty) => {
                    let mut leaves = Vec::new();
                    let mut visited = Vec::new();
                    let is_open =
                        collect_narrowable_leaves(solver, field_ty, &mut leaves, &mut visited);
                    if leaves.is_empty() {
                        return true;
                    }
                    let mut saw_match = false;
                    let mut saw_non_match = false;
                    for leaf in leaves {
                        match solver.arena.get(leaf) {
                            TypeData::LiteralStr(lit) => {
                                if lit == value {
                                    saw_match = true;
                                } else {
                                    saw_non_match = true;
                                }
                            }
                            TypeData::Prim(Prim::String) => {
                                saw_match = true;
                                saw_non_match = true;
                            }
                            _ => saw_non_match = true,
                        }
                    }
                    if *positive {
                        saw_match || is_open
                    } else {
                        saw_non_match || is_open
                    }
                }
                None => *open || !*positive,
            },
            _ => !*positive,
        },
        NarrowFact::InstanceOf {
            class_sym,
            positive,
            ..
        } => {
            let Some(&target_cid) = class_sym.and_then(|s| class_ids.get(&s)) else {
                return if *positive {
                    !matches!(data, TypeData::Prim(Prim::Null | Prim::Undefined))
                } else {
                    true
                };
            };
            let is_inst = match data {
                TypeData::Object {
                    class_id: Some(cid),
                    ..
                } => solver.arena.is_subclass(*cid, target_cid),
                _ => false,
            };
            if *positive { is_inst } else { !is_inst }
        }
    }
}
