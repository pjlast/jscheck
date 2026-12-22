//! Polar type coalescing, simplification, and deterministic pretty-printing.
//!
//! # Attribution
//! Polar coalescing and single-polarity variable elimination follow **Simple-sub**
//! by Lionel Parreaux (*The Simple Essence of Algebraic Subtyping*, ICFP 2020, §4).
//! Recursive `μT` rendering follows Amadio & Cardelli (TOPLAS 1993).
//! See `docs/REFERENCES.md` for full citations and links.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use crate::{Polarity, Prim, TypeArena, TypeData, TypeId, VarId};

/// Simplified, normalized user-facing type AST ready for deterministic rendering.
#[derive(Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug)]
enum DisplayType {
    Prim(Prim),
    /// Numeric literal refinement, rendered as the literal value (`4`, `2.5`).
    /// Unlike string/boolean literals, numeric literals are preserved in
    /// user-facing output (see `docs/LITERAL_TYPES.md` §6).
    LiteralNum(u64),
    Var(u32),
    Array(Box<DisplayType>),
    Promise(Box<DisplayType>),
    Class(String),
    Object(BTreeMap<String, DisplayType>),
    Func {
        this_ty: Option<Box<DisplayType>>,
        params: Vec<DisplayType>,
        rest: Option<Box<DisplayType>>,
        ret: Box<DisplayType>,
    },
    Union(Vec<DisplayType>),
    Inter(Vec<DisplayType>),
    Rec {
        var: u32,
        body: Box<DisplayType>,
    },
    Unknown,
    Dynamic,
    Never,
    Error,
}

/// Kind of a structural member discovered on an inferred type for editor completion.
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Debug)]
pub enum MemberKind {
    Property,
    Method,
}

/// A known property or method available on a type (from positive producer shapes, built-in
/// prototypes, or negative usage requirements on uncalled function parameters).
#[derive(Clone, Eq, PartialEq, Ord, PartialOrd, Debug)]
pub struct TypeMember {
    pub name: String,
    pub detail: String,
    pub kind: MemberKind,
}

/// Collect all deterministically ordered properties and methods known for `ty`, traversing
/// both lower bounds (concrete shapes) and upper bounds (inferred requirements on parameters).
pub fn collect_type_members(arena: &TypeArena, ty: TypeId) -> Vec<TypeMember> {
    let mut members: BTreeMap<String, TypeMember> = BTreeMap::new();
    let mut visited: HashSet<TypeId> = HashSet::new();
    collect_members_rec(arena, ty, &mut members, &mut visited);
    members.into_values().collect()
}

fn collect_members_rec(
    arena: &TypeArena,
    ty: TypeId,
    out: &mut BTreeMap<String, TypeMember>,
    visited: &mut HashSet<TypeId>,
) {
    if !visited.insert(ty) {
        return;
    }

    match arena.get(ty) {
        TypeData::Var(v) => {
            let state = arena.var(*v);
            for &lb in &state.lower_bounds {
                collect_members_rec(arena, lb, out, visited);
            }
            for &ub in &state.upper_bounds {
                collect_members_rec(arena, ub, out, visited);
            }
        }
        TypeData::Object { fields, .. } => {
            for (name, &field_ty) in fields {
                let kind = if looks_callable(arena, field_ty) {
                    MemberKind::Method
                } else {
                    MemberKind::Property
                };
                let mut detail = format_type(arena, field_ty);
                if detail == "unknown" {
                    let neg = format_type_with_polarity(arena, field_ty, Polarity::Negative);
                    if neg != "unknown" {
                        detail = neg;
                    }
                }
                out.entry(name.clone()).or_insert(TypeMember {
                    name: name.clone(),
                    detail,
                    kind,
                });
            }
        }
        TypeData::Array(elem) => {
            let e = format_type(arena, *elem);
            let mut add = |name: &str, detail: String, kind: MemberKind| {
                out.entry(name.to_string()).or_insert(TypeMember {
                    name: name.to_string(),
                    detail,
                    kind,
                });
            };
            add("length", "number".to_string(), MemberKind::Property);
            add("push", format!("(...{e}[]) => number"), MemberKind::Method);
            add("pop", format!("() => {e} | undefined"), MemberKind::Method);
            add(
                "shift",
                format!("() => {e} | undefined"),
                MemberKind::Method,
            );
            add(
                "unshift",
                format!("(...{e}[]) => number"),
                MemberKind::Method,
            );
            add(
                "map",
                format!("<U>(({e}, number, {e}[]) => U) => U[]"),
                MemberKind::Method,
            );
            add(
                "filter",
                format!("(({e}, number, {e}[]) => unknown) => {e}[]"),
                MemberKind::Method,
            );
            add(
                "find",
                format!("(({e}, number, {e}[]) => unknown) => {e} | undefined"),
                MemberKind::Method,
            );
            add(
                "forEach",
                format!("(({e}, number, {e}[]) => unknown) => undefined"),
                MemberKind::Method,
            );
            add(
                "some",
                format!("(({e}, number, {e}[]) => unknown) => boolean"),
                MemberKind::Method,
            );
            add(
                "every",
                format!("(({e}, number, {e}[]) => unknown) => boolean"),
                MemberKind::Method,
            );
            add("includes", format!("({e}) => boolean"), MemberKind::Method);
            add("indexOf", format!("({e}) => number"), MemberKind::Method);
            add("join", "(string) => string".to_string(), MemberKind::Method);
            add(
                "slice",
                format!("(number, number) => {e}[]"),
                MemberKind::Method,
            );
            add(
                "concat",
                format!("(...unknown[]) => {e}[]"),
                MemberKind::Method,
            );
            add("reverse", format!("() => {e}[]"), MemberKind::Method);
            add(
                "sort",
                format!("(...unknown[]) => {e}[]"),
                MemberKind::Method,
            );
        }
        TypeData::Promise(inner) => {
            let t = format_type(arena, *inner);
            let mut add = |name: &str, detail: String| {
                out.entry(name.to_string()).or_insert(TypeMember {
                    name: name.to_string(),
                    detail,
                    kind: MemberKind::Method,
                });
            };
            add("then", format!("<U>(({t}) => U) => Promise<U>"));
            add("catch", format!("<U>((unknown) => U) => Promise<{t} | U>"));
            add("finally", format!("(() => unknown) => Promise<{t}>"));
        }
        TypeData::Prim(Prim::String) | TypeData::LiteralStr(_) => {
            let mut add = |name: &str, detail: &str, kind: MemberKind| {
                out.entry(name.to_string()).or_insert(TypeMember {
                    name: name.to_string(),
                    detail: detail.to_string(),
                    kind,
                });
            };
            add("length", "number", MemberKind::Property);
            for m in [
                "toUpperCase",
                "toLowerCase",
                "trim",
                "trimStart",
                "trimEnd",
                "toString",
                "valueOf",
            ] {
                add(m, "() => string", MemberKind::Method);
            }
            for m in [
                "slice",
                "substring",
                "replace",
                "replaceAll",
                "concat",
                "repeat",
                "padStart",
                "padEnd",
                "charAt",
            ] {
                add(m, "(...unknown[]) => string", MemberKind::Method);
            }
            add("split", "(...unknown[]) => string[]", MemberKind::Method);
            for m in ["includes", "startsWith", "endsWith"] {
                add(m, "(...unknown[]) => boolean", MemberKind::Method);
            }
            for m in [
                "indexOf",
                "lastIndexOf",
                "charCodeAt",
                "codePointAt",
                "localeCompare",
            ] {
                add(m, "(...unknown[]) => number", MemberKind::Method);
            }
        }
        TypeData::Prim(Prim::Number) | TypeData::LiteralNum(_) => {
            for m in [
                "toFixed",
                "toExponential",
                "toPrecision",
                "toString",
                "toLocaleString",
            ] {
                out.entry(m.to_string()).or_insert(TypeMember {
                    name: m.to_string(),
                    detail: "(...unknown[]) => string".to_string(),
                    kind: MemberKind::Method,
                });
            }
        }
        TypeData::Prim(Prim::Boolean) | TypeData::LiteralBool(_) => {
            out.entry("toString".to_string()).or_insert(TypeMember {
                name: "toString".to_string(),
                detail: "() => string".to_string(),
                kind: MemberKind::Method,
            });
            out.entry("valueOf".to_string()).or_insert(TypeMember {
                name: "valueOf".to_string(),
                detail: "() => boolean".to_string(),
                kind: MemberKind::Method,
            });
        }
        TypeData::Union(ms) | TypeData::Inter(ms) => {
            for &m in ms {
                collect_members_rec(arena, m, out, visited);
            }
        }
        TypeData::Func { .. }
        | TypeData::Prim(Prim::Null | Prim::Undefined | Prim::Symbol | Prim::BigInt)
        | TypeData::Unknown
        | TypeData::Dynamic
        | TypeData::Never
        | TypeData::Error => {}
    }
}

fn looks_callable(arena: &TypeArena, ty: TypeId) -> bool {
    let mut visited = Vec::new();
    looks_callable_rec(arena, ty, &mut visited)
}

fn looks_callable_rec(arena: &TypeArena, ty: TypeId, visited: &mut Vec<TypeId>) -> bool {
    if visited.contains(&ty) {
        return false;
    }
    visited.push(ty);
    match arena.get(ty) {
        TypeData::Func { .. } => true,
        TypeData::Var(v) => {
            let state = arena.var(*v);
            state
                .lower_bounds
                .iter()
                .chain(state.upper_bounds.iter())
                .any(|&b| looks_callable_rec(arena, b, visited))
        }
        TypeData::Union(ms) | TypeData::Inter(ms) => {
            ms.iter().any(|&m| looks_callable_rec(arena, m, visited))
        }
        _ => false,
    }
}

/// Format a type in default positive (value/producer) polarity into a clean,
/// deterministic human-readable string.
pub fn format_type(arena: &TypeArena, ty: TypeId) -> String {
    format_type_with_polarity(arena, ty, Polarity::Positive)
}

/// Format a type in the requested [`Polarity`] (use [`Polarity::Negative`] when
/// rendering a standalone parameter binding from its usage constraints).
pub fn format_type_with_polarity(arena: &TypeArena, ty: TypeId, polarity: Polarity) -> String {
    let mut polarities: HashMap<VarId, (bool, bool)> = HashMap::new();
    let mut scan_visited: HashSet<(TypeId, Polarity)> = HashSet::new();
    collect_polarities(arena, ty, polarity, &mut polarities, &mut scan_visited);

    let mut coalescer = Coalescer {
        arena,
        polarities,
        in_process: Vec::new(),
        rec_vars: HashMap::new(),
        next_rec_id: 1_000_000,
        steps: 0,
    };

    let raw = coalescer.coalesce(ty, polarity);
    let simplified = simplify(raw);
    render_top_level(&simplified)
}

fn collect_polarities(
    arena: &TypeArena,
    ty: TypeId,
    pol: Polarity,
    polarities: &mut HashMap<VarId, (bool, bool)>,
    visited: &mut HashSet<(TypeId, Polarity)>,
) {
    if !visited.insert((ty, pol)) {
        return;
    }

    match arena.get(ty) {
        TypeData::Var(v) => {
            let entry = polarities.entry(*v).or_insert((false, false));
            match pol {
                Polarity::Positive => {
                    entry.0 = true;
                    for &lb in &arena.var(*v).lower_bounds {
                        collect_polarities(arena, lb, pol, polarities, visited);
                    }
                }
                Polarity::Negative => {
                    entry.1 = true;
                    for &ub in &arena.var(*v).upper_bounds {
                        collect_polarities(arena, ub, pol, polarities, visited);
                    }
                }
            }
        }
        TypeData::Array(elem) | TypeData::Promise(elem) => {
            collect_polarities(arena, *elem, pol, polarities, visited);
        }
        TypeData::Object {
            fields, class_id, ..
        } => {
            if class_id.is_none() {
                for &field_ty in fields.values() {
                    collect_polarities(arena, field_ty, pol, polarities, visited);
                }
            }
        }
        TypeData::Func {
            this_ty,
            params,
            rest,
            ret,
        } => {
            if pol == Polarity::Positive
                && let Some(t) = this_ty
            {
                collect_polarities(arena, *t, pol.flip(), polarities, visited);
            }
            for &p in params {
                collect_polarities(arena, p, pol.flip(), polarities, visited);
            }
            if let Some(r) = rest {
                collect_polarities(arena, *r, pol.flip(), polarities, visited);
            }
            collect_polarities(arena, *ret, pol, polarities, visited);
        }
        TypeData::Union(ms) | TypeData::Inter(ms) => {
            for &m in ms {
                collect_polarities(arena, m, pol, polarities, visited);
            }
        }
        TypeData::Prim(_)
        | TypeData::LiteralStr(_)
        | TypeData::LiteralBool(_)
        | TypeData::LiteralNum(_)
        | TypeData::Unknown
        | TypeData::Dynamic
        | TypeData::Never
        | TypeData::Error => {}
    }
}

const MAX_COALESCE_STEPS: usize = 2_048;

struct Coalescer<'a> {
    arena: &'a TypeArena,
    /// Map from `VarId` to `(seen_positive, seen_negative)`.
    polarities: HashMap<VarId, (bool, bool)>,
    in_process: Vec<(VarId, Polarity)>,
    rec_vars: HashMap<(VarId, Polarity), u32>,
    next_rec_id: u32,
    steps: usize,
}

impl<'a> Coalescer<'a> {
    fn is_bipolar(&self, v: VarId) -> bool {
        self.polarities
            .get(&v)
            .is_some_and(|&(pos, neg)| pos && neg)
    }

    fn coalesce(&mut self, ty: TypeId, pol: Polarity) -> DisplayType {
        self.steps += 1;
        if self.steps > MAX_COALESCE_STEPS {
            return DisplayType::Unknown;
        }
        match self.arena.get(ty) {
            TypeData::Prim(p) => DisplayType::Prim(*p),
            // Widen string and boolean literal refinements in user-facing hover output.
            TypeData::LiteralStr(_) => DisplayType::Prim(Prim::String),
            TypeData::LiteralBool(_) => DisplayType::Prim(Prim::Boolean),
            TypeData::LiteralNum(bits) => DisplayType::LiteralNum(*bits),
            TypeData::Unknown => DisplayType::Unknown,
            TypeData::Dynamic => DisplayType::Dynamic,
            TypeData::Never => DisplayType::Never,
            TypeData::Error => DisplayType::Error,
            TypeData::Array(elem) => DisplayType::Array(Box::new(self.coalesce(*elem, pol))),
            TypeData::Promise(inner) => DisplayType::Promise(Box::new(self.coalesce(*inner, pol))),
            TypeData::Object {
                fields, class_id, ..
            } => {
                if let Some(cid) = class_id {
                    DisplayType::Class(self.arena.class_def(*cid).name.clone())
                } else {
                    let mut out = BTreeMap::new();
                    for (name, &field_ty) in fields {
                        out.insert(name.clone(), self.coalesce(field_ty, pol));
                    }
                    DisplayType::Object(out)
                }
            }
            TypeData::Func {
                this_ty,
                params,
                rest,
                ret,
            } => {
                // Only display `this:` on positive (producer) function definitions, hiding
                // call-site `this` arguments from negative (consumer) callback expectations.
                let c_this = if pol == Polarity::Positive {
                    this_ty.map(|t| Box::new(self.coalesce(t, pol.flip())))
                } else {
                    None
                };
                let c_params = params
                    .iter()
                    .map(|&p| self.coalesce(p, pol.flip()))
                    .collect();
                let c_rest = rest.map(|r| Box::new(self.coalesce(r, pol.flip())));
                let c_ret = self.coalesce(*ret, pol);
                DisplayType::Func {
                    this_ty: c_this,
                    params: c_params,
                    rest: c_rest,
                    ret: Box::new(c_ret),
                }
            }
            TypeData::Union(ms) => {
                let items = ms.iter().map(|&m| self.coalesce(m, pol)).collect();
                DisplayType::Union(items)
            }
            TypeData::Inter(ms) => {
                let items = ms.iter().map(|&m| self.coalesce(m, pol)).collect();
                DisplayType::Inter(items)
            }
            TypeData::Var(v) => self.coalesce_var(*v, pol),
        }
    }

    fn coalesce_var(&mut self, v: VarId, pol: Polarity) -> DisplayType {
        if self.in_process.contains(&(v, pol)) {
            let rec_id = *self.rec_vars.entry((v, pol)).or_insert_with(|| {
                let id = self.next_rec_id;
                self.next_rec_id += 1;
                id
            });
            return DisplayType::Var(rec_id);
        }

        let bounds = match pol {
            Polarity::Positive => &self.arena.var(v).lower_bounds,
            Polarity::Negative => &self.arena.var(v).upper_bounds,
        };
        let bipolar = self.is_bipolar(v);

        if bounds.is_empty() {
            return if bipolar {
                DisplayType::Var(v.0)
            } else {
                DisplayType::Unknown
            };
        }

        self.in_process.push((v, pol));
        let mut parts: Vec<DisplayType> = bounds.iter().map(|&b| self.coalesce(b, pol)).collect();
        self.in_process.pop();

        // If this variable is bipolar AND has concrete bounds, keep the variable linked
        // alongside its bounds so relationships across polarities stay visible.
        if bipolar {
            parts.push(DisplayType::Var(v.0));
        }

        let combined = match pol {
            Polarity::Positive => DisplayType::Union(parts),
            Polarity::Negative => DisplayType::Inter(parts),
        };

        if let Some(rec_id) = self.rec_vars.remove(&(v, pol)) {
            DisplayType::Rec {
                var: rec_id,
                body: Box::new(combined),
            }
        } else {
            combined
        }
    }
}

/// Normalize unions, intersections, object intersections, and redundant wrappers deterministically.
fn simplify(ty: DisplayType) -> DisplayType {
    match ty {
        DisplayType::Array(elem) => DisplayType::Array(Box::new(simplify(*elem))),
        DisplayType::Promise(inner) => DisplayType::Promise(Box::new(simplify(*inner))),
        DisplayType::Object(fields) => {
            let simplified = fields.into_iter().map(|(k, v)| (k, simplify(v))).collect();
            DisplayType::Object(simplified)
        }
        DisplayType::Func {
            this_ty,
            params,
            rest,
            ret,
        } => {
            // Omit unconstrained `this: unknown` so ordinary functions render cleanly.
            let simplified_this = this_ty.and_then(|t| {
                let s = simplify(*t);
                if s == DisplayType::Unknown {
                    None
                } else {
                    Some(Box::new(s))
                }
            });
            DisplayType::Func {
                this_ty: simplified_this,
                params: params.into_iter().map(simplify).collect(),
                rest: rest.map(|r| Box::new(simplify(*r))),
                ret: Box::new(simplify(*ret)),
            }
        }
        DisplayType::Rec { var, body } => {
            let body = simplify(*body);
            if !contains_var(&body, var) {
                body
            } else {
                DisplayType::Rec {
                    var,
                    body: Box::new(body),
                }
            }
        }
        DisplayType::Union(items) => {
            let mut set = BTreeSet::new();
            for item in items {
                flatten_union(simplify(item), &mut set);
            }
            set.remove(&DisplayType::Never);
            let mut vec: Vec<DisplayType> = set.into_iter().collect();
            match vec.len() {
                0 => DisplayType::Never,
                1 => vec.pop().unwrap(),
                _ => DisplayType::Union(vec),
            }
        }
        DisplayType::Inter(items) => {
            let mut flat = Vec::new();
            for item in items {
                flatten_inter(simplify(item), &mut flat);
            }

            // Merge structural object members in an intersection so `{ a: T } & { b: U }`
            // renders cleanly as `{ a: T, b: U }`.
            let mut merged_fields: Option<BTreeMap<String, Vec<DisplayType>>> = None;
            let mut others = BTreeSet::new();

            for item in flat {
                match item {
                    DisplayType::Unknown => {}
                    DisplayType::Object(fields) => {
                        let map = merged_fields.get_or_insert_with(BTreeMap::new);
                        for (k, v) in fields {
                            map.entry(k).or_default().push(v);
                        }
                    }
                    other => {
                        others.insert(other);
                    }
                }
            }

            if let Some(map) = merged_fields {
                let obj_fields = map
                    .into_iter()
                    .map(|(k, vs)| {
                        let merged = if vs.len() == 1 {
                            vs.into_iter().next().unwrap()
                        } else {
                            simplify(DisplayType::Inter(vs))
                        };
                        (k, merged)
                    })
                    .collect();
                others.insert(DisplayType::Object(obj_fields));
            }

            let mut vec: Vec<DisplayType> = others.into_iter().collect();
            match vec.len() {
                0 => DisplayType::Unknown,
                1 => vec.pop().unwrap(),
                _ => DisplayType::Inter(vec),
            }
        }
        leaf => leaf,
    }
}

fn flatten_union(ty: DisplayType, out: &mut BTreeSet<DisplayType>) {
    match ty {
        DisplayType::Union(items) => {
            for item in items {
                flatten_union(item, out);
            }
        }
        other => {
            out.insert(other);
        }
    }
}

fn flatten_inter(ty: DisplayType, out: &mut Vec<DisplayType>) {
    match ty {
        DisplayType::Inter(items) => {
            for item in items {
                flatten_inter(item, out);
            }
        }
        other => out.push(other),
    }
}

fn contains_var(ty: &DisplayType, target: u32) -> bool {
    match ty {
        DisplayType::Var(v) => *v == target,
        DisplayType::Array(elem) | DisplayType::Promise(elem) => contains_var(elem, target),
        DisplayType::Object(fields) => fields.values().any(|v| contains_var(v, target)),
        DisplayType::Func {
            this_ty,
            params,
            rest,
            ret,
        } => {
            this_ty.as_ref().is_some_and(|t| contains_var(t, target))
                || params.iter().any(|p| contains_var(p, target))
                || rest.as_ref().is_some_and(|r| contains_var(r, target))
                || contains_var(ret, target)
        }
        DisplayType::Union(ms) | DisplayType::Inter(ms) => {
            ms.iter().any(|m| contains_var(m, target))
        }
        DisplayType::Rec { var, body } => *var != target && contains_var(body, target),
        DisplayType::Prim(_)
        | DisplayType::LiteralNum(_)
        | DisplayType::Class(_)
        | DisplayType::Unknown
        | DisplayType::Dynamic
        | DisplayType::Never
        | DisplayType::Error => false,
    }
}

fn render_top_level(ty: &DisplayType) -> String {
    // Assign clean, deterministic names (`T`, `U`, `V`, `W`, `T1`, ...) in left-to-right order.
    let mut names = HashMap::new();
    let mut free_vars = Vec::new();
    let mut bound_rec = HashSet::new();
    assign_names(ty, &mut names, &mut free_vars, &mut bound_rec);

    if let DisplayType::Func { .. } = ty
        && !free_vars.is_empty()
    {
        let generics: Vec<&str> = free_vars
            .iter()
            .map(|id| names.get(id).map(String::as_str).unwrap_or("T"))
            .collect();
        return format!("<{}>{}", generics.join(", "), render(ty, &names, 0));
    }

    render(ty, &names, 0)
}

fn assign_names(
    ty: &DisplayType,
    names: &mut HashMap<u32, String>,
    free_vars: &mut Vec<u32>,
    bound_rec: &mut HashSet<u32>,
) {
    match ty {
        DisplayType::Var(v) => {
            if !names.contains_key(v) {
                let name = canonical_type_var_name(names.len());
                names.insert(*v, name);
                if !bound_rec.contains(v) {
                    free_vars.push(*v);
                }
            }
        }
        DisplayType::Rec { var, body } => {
            if !names.contains_key(var) {
                let name = canonical_type_var_name(names.len());
                names.insert(*var, name);
            }
            bound_rec.insert(*var);
            assign_names(body, names, free_vars, bound_rec);
            bound_rec.remove(var);
        }
        DisplayType::Array(elem) | DisplayType::Promise(elem) => {
            assign_names(elem, names, free_vars, bound_rec)
        }
        DisplayType::Object(fields) => {
            for v in fields.values() {
                assign_names(v, names, free_vars, bound_rec);
            }
        }
        DisplayType::Func {
            this_ty,
            params,
            rest,
            ret,
        } => {
            if let Some(t) = this_ty {
                assign_names(t, names, free_vars, bound_rec);
            }
            for p in params {
                assign_names(p, names, free_vars, bound_rec);
            }
            if let Some(r) = rest {
                assign_names(r, names, free_vars, bound_rec);
            }
            assign_names(ret, names, free_vars, bound_rec);
        }
        DisplayType::Union(ms) | DisplayType::Inter(ms) => {
            for m in ms {
                assign_names(m, names, free_vars, bound_rec);
            }
        }
        DisplayType::Prim(_)
        | DisplayType::LiteralNum(_)
        | DisplayType::Class(_)
        | DisplayType::Unknown
        | DisplayType::Dynamic
        | DisplayType::Never
        | DisplayType::Error => {}
    }
}

fn canonical_type_var_name(index: usize) -> String {
    match index {
        0 => "T".to_string(),
        1 => "U".to_string(),
        2 => "V".to_string(),
        3 => "W".to_string(),
        n => format!("T{}", n - 3),
    }
}

// Precedence levels:
// 0 = top-level / inside parens / function return
// 1 = union (`|`)
// 2 = intersection (`&`)
// 3 = postfix (`[]`)
fn render(ty: &DisplayType, names: &HashMap<u32, String>, min_prec: u8) -> String {
    match ty {
        DisplayType::Prim(p) => p.as_str().to_string(),
        DisplayType::LiteralNum(bits) => {
            let value = f64::from_bits(*bits);
            if value.is_nan() {
                "NaN".to_string()
            } else if value.is_infinite() {
                if value > 0.0 {
                    "Infinity".to_string()
                } else {
                    "-Infinity".to_string()
                }
            } else if value.fract() == 0.0 && value.abs() < 1e16 {
                format!("{}", value as i64)
            } else {
                format!("{value}")
            }
        }
        DisplayType::Class(name) => name.clone(),
        DisplayType::Unknown => "unknown".to_string(),
        DisplayType::Dynamic => "Dynamic".to_string(),
        DisplayType::Never => "never".to_string(),
        DisplayType::Error => "error".to_string(),
        DisplayType::Var(v) => names.get(v).cloned().unwrap_or_else(|| "T".to_string()),
        DisplayType::Array(elem) => {
            let inner = render(elem, names, 3);
            format!("{inner}[]")
        }
        DisplayType::Promise(inner) => {
            format!("Promise<{}>", render(inner, names, 0))
        }
        DisplayType::Object(fields) => {
            if fields.is_empty() {
                "{}".to_string()
            } else {
                let parts: Vec<String> = fields
                    .iter()
                    .map(|(k, v)| format!("{k}: {}", render(v, names, 0)))
                    .collect();
                format!("{{ {} }}", parts.join(", "))
            }
        }
        DisplayType::Func {
            this_ty,
            params,
            rest,
            ret,
        } => {
            let mut ps: Vec<String> = Vec::new();
            if let Some(t) = this_ty {
                ps.push(format!("this: {}", render(t, names, 0)));
            }
            ps.extend(params.iter().map(|p| render(p, names, 0)));
            if let Some(r) = rest {
                ps.push(format!("...{}[]", render(r, names, 3)));
            }
            let r = render(ret, names, 0);
            let s = format!("({}) => {r}", ps.join(", "));
            if min_prec > 0 { format!("({s})") } else { s }
        }
        DisplayType::Union(ms) => {
            let parts: Vec<String> = ms.iter().map(|m| render(m, names, 2)).collect();
            let s = parts.join(" | ");
            if min_prec > 1 { format!("({s})") } else { s }
        }
        DisplayType::Inter(ms) => {
            let parts: Vec<String> = ms.iter().map(|m| render(m, names, 3)).collect();
            let s = parts.join(" & ");
            if min_prec > 2 { format!("({s})") } else { s }
        }
        DisplayType::Rec { var, body } => {
            let name = names.get(var).map(String::as_str).unwrap_or("T");
            let s = format!("μ{name}. {}", render(body, names, 0));
            if min_prec > 0 { format!("({s})") } else { s }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Solver, Span, TypeScheme};

    #[test]
    fn renders_polymorphic_wrap_and_instantiations_cleanly() {
        let mut solver = Solver::new();
        let span = Span::default();

        // function wrap(x) { return [x]; }
        let (_, x_ty) = solver.arena.fresh_var(1, span);
        let arr_x = solver.arena.array(x_ty);
        let wrap_ty = solver.arena.func(vec![x_ty], arr_x);

        assert_eq!(format_type(&solver.arena, wrap_ty), "<T>(T) => T[]");

        let scheme = TypeScheme {
            level: 0,
            body: wrap_ty,
        };

        // wrap("hello")
        let inst_a = solver.instantiate(scheme, 0);
        let (_, ret_a) = solver.arena.fresh_var(0, span);
        let call_a = solver.arena.func(vec![solver.arena.string()], ret_a);
        solver.constrain(inst_a, call_a, span);

        // wrap(42)
        let inst_b = solver.instantiate(scheme, 0);
        let (_, ret_b) = solver.arena.fresh_var(0, span);
        let call_b = solver.arena.func(vec![solver.arena.number()], ret_b);
        solver.constrain(inst_b, call_b, span);

        assert_eq!(format_type(&solver.arena, ret_a), "string[]");
        assert_eq!(format_type(&solver.arena, ret_b), "number[]");
        // Original scheme remains unpolluted!
        assert_eq!(format_type(&solver.arena, wrap_ty), "<T>(T) => T[]");

        // Verify `collect_type_members` extracts upper-bound property requirements on uncalled params!
        let (_, user_ty) = solver.arena.fresh_var(1, span);
        let (_, name_ty) = solver.arena.fresh_var(1, span);
        let mut req = BTreeMap::new();
        req.insert("name".to_string(), name_ty);
        let req_obj = solver.arena.object(req, true);
        solver.constrain(user_ty, req_obj, span);

        let members = collect_type_members(&solver.arena, user_ty);
        assert!(members.iter().any(|m| m.name == "name"));
    }

    #[test]
    fn renders_uncalled_usage_constrained_function_and_parameter() {
        let mut solver = Solver::new();
        let span = Span::default();

        // export function greet(user) { return user.name.toUpperCase(); }
        let (_, user_ty) = solver.arena.fresh_var(1, span);
        let (_, name_ty) = solver.arena.fresh_var(1, span);
        let (_, method_ty) = solver.arena.fresh_var(1, span);
        let (_, ret_ty) = solver.arena.fresh_var(1, span);

        let mut req_user = BTreeMap::new();
        req_user.insert("name".to_string(), name_ty);
        let open_user = solver.arena.object(req_user, true);
        solver.constrain(user_ty, open_user, span);

        let mut req_name = BTreeMap::new();
        req_name.insert("toUpperCase".to_string(), method_ty);
        let open_name = solver.arena.object(req_name, true);
        solver.constrain(name_ty, open_name, span);

        let call_method = solver.arena.func(vec![], ret_ty);
        solver.constrain(method_ty, call_method, span);

        let greet_ty = solver.arena.func(vec![user_ty], ret_ty);
        assert_eq!(
            format_type(&solver.arena, greet_ty),
            "<T>({ name: { toUpperCase: () => T } }) => T"
        );
        assert_eq!(
            format_type_with_polarity(&solver.arena, user_ty, Polarity::Negative),
            "{ name: { toUpperCase: () => unknown } }"
        );
    }

    #[test]
    fn merges_object_intersections_and_normalizes_unions_deterministically() {
        let mut solver = Solver::new();
        let span = Span::default();

        // Multiple property accesses on same parameter `u` merge into one clean object shape.
        let (_, u_ty) = solver.arena.fresh_var(1, span);
        let (_, a_ty) = solver.arena.fresh_var(1, span);
        let (_, b_ty) = solver.arena.fresh_var(1, span);

        let mut f1 = BTreeMap::new();
        f1.insert("name".to_string(), a_ty);
        let req1 = solver.arena.object(f1, true);
        solver.constrain(u_ty, req1, span);

        let mut f2 = BTreeMap::new();
        f2.insert("age".to_string(), b_ty);
        let req2 = solver.arena.object(f2, true);
        solver.constrain(u_ty, req2, span);

        assert_eq!(
            format_type_with_polarity(&solver.arena, u_ty, Polarity::Negative),
            "{ age: unknown, name: unknown }"
        );

        // Union normalization: deduplicate, strip `never`, sort deterministically, parenthesize in array.
        let u1 = solver.arena.union(vec![
            solver.arena.string(),
            solver.arena.never(),
            solver.arena.number(),
            solver.arena.string(),
        ]);
        let arr = solver.arena.array(u1);
        assert_eq!(format_type(&solver.arena, arr), "(number | string)[]");
    }

    #[test]
    fn renders_cyclic_recursive_types_without_infinite_loop() {
        let mut solver = Solver::new();
        let span = Span::default();

        // Recursive array type: v0 :> number, v0 :> Array(v0)
        let (_, v0) = solver.arena.fresh_var(0, span);
        let arr_v0 = solver.arena.array(v0);
        solver.constrain(solver.arena.number(), v0, span);
        solver.constrain(arr_v0, v0, span);

        let rendered = format_type(&solver.arena, v0);
        assert_eq!(rendered, "μT. number | T[]");
    }
}
