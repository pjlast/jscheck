//! Arena-indexed type graph representation.
//!
//! Uses flat `Vec` arenas indexed by `Copy` integer IDs (`TypeId`, `VarId`) so cyclic
//! constraint graphs and recursive types require zero `Rc<RefCell<...>>` or lifetime plumbing.
//! See `docs/REFERENCES.md` (Arena / Index-Based Compiler IRs).

use std::collections::BTreeMap;

use crate::{Span, TypeId, VarId};

/// Arena index for a nominal JS class definition (used for `instanceof` and display).
#[derive(Copy, Clone, Eq, PartialEq, Hash, Ord, PartialOrd, Debug)]
pub struct ClassId(pub u32);

/// Nominal class metadata stored in [`TypeArena`].
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct ClassDef {
    pub name: String,
    pub parent: Option<ClassId>,
}

/// Primitive JavaScript value types.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Ord, PartialOrd, Debug)]
pub enum Prim {
    Number,
    String,
    Boolean,
    Null,
    Undefined,
    Symbol,
    BigInt,
}

impl Prim {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Number => "number",
            Self::String => "string",
            Self::Boolean => "boolean",
            Self::Null => "null",
            Self::Undefined => "undefined",
            Self::Symbol => "symbol",
            Self::BigInt => "bigint",
        }
    }
}

/// A structural type node stored in [`TypeArena`].
#[derive(Clone, Eq, PartialEq, Debug)]
pub enum TypeData {
    /// A primitive JavaScript type (`number`, `string`, `boolean`, etc.).
    Prim(Prim),
    /// A string literal refinement (`"num"`, `"str"`), subtype of `Prim(Prim::String)`,
    /// used internally for discriminated union narrowing and dynamic property dispatch.
    LiteralStr(String),
    /// A boolean literal refinement (`true`, `false`), subtype of `Prim(Prim::Boolean)`,
    /// used internally for discriminated Result-object narrowing (`{ ok: true, value }` vs
    /// `{ ok: false, error }`) while displaying cleanly as `boolean`.
    LiteralBool(bool),
    /// A numeric literal refinement (`4`, `2.5`), subtype of `Prim(Prim::Number)`,
    /// storing the value as `f64::to_bits()` so the enum keeps `Eq`/`Hash`.
    /// Non-finite values are never stored here (see [`TypeArena::literal_num`]).
    /// Literal/refinement types: see `docs/REFERENCES.md` and `docs/LITERAL_TYPES.md`.
    LiteralNum(u64),
    /// A polymorphic / constraint-bearing type variable.
    Var(VarId),
    /// A JavaScript array type (`T[]`).
    Array(TypeId),
    /// A JavaScript Promise type (`Promise<T>`).
    Promise(TypeId),
    /// A structural JavaScript object shape.
    ///
    /// - `open: false` represents a closed producer shape (e.g. an object literal `{ a: 1 }`).
    /// - `open: true` represents an open consumer requirement (e.g. `u => u.name`) or open object.
    Object {
        fields: BTreeMap<String, TypeId>,
        open: bool,
        class_id: Option<ClassId>,
    },
    /// A callable function type.
    Func {
        /// Hidden `this` parameter for non-arrow functions/methods (`None` for arrow functions).
        this_ty: Option<TypeId>,
        params: Vec<TypeId>,
        /// Element type of a rest parameter (`...args: T[]`), if present.
        rest: Option<TypeId>,
        ret: TypeId,
    },
    /// Algebraic union (`A | B`).
    Union(Vec<TypeId>),
    /// Algebraic intersection (`A & B`).
    Inter(Vec<TypeId>),
    /// Unconstrained / not yet observed (open polymorphism, top-like in constraints).
    Unknown,
    /// Explicitly opaque runtime boundary (`eval`, `Proxy`, `JSON.parse`).
    Dynamic,
    /// Unreachable / bottom type (post-`throw`, empty branch).
    Never,
    /// Recovered syntax/parser error (suppresses cascading diagnostics).
    Error,
}

impl TypeData {
    /// Decode a [`TypeData::LiteralNum`] payload back to its `f64` value.
    pub fn literal_num_value(&self) -> Option<f64> {
        match self {
            TypeData::LiteralNum(bits) => Some(f64::from_bits(*bits)),
            _ => None,
        }
    }
}

/// Mutable constraint state for a single type variable in the arena.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct VarState {
    /// Let-polymorphism generalization level (Simple-sub / Hindley–Milner).
    pub level: u32,
    /// Producer types flowing *into* this variable (`lower <: var`).
    pub lower_bounds: Vec<TypeId>,
    /// Source spans recording where each corresponding `lower_bounds[i]` originated.
    pub lower_origins: Vec<Span>,
    /// Consumer types expecting *from* this variable (`var <: upper`).
    pub upper_bounds: Vec<TypeId>,
    /// Source span where this variable originated for provenance/blame reporting.
    pub origin: Span,
}

/// Polymorphic type scheme quantifying over all type variables with `var.level > level`.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub struct TypeScheme {
    pub level: u32,
    pub body: TypeId,
}

/// Arena owning all [`TypeData`] nodes and [`VarState`] entries for an analysis unit.
#[derive(Clone, Debug)]
pub struct TypeArena {
    types: Vec<TypeData>,
    vars: Vec<VarState>,
    classes: Vec<ClassDef>,
    // Cached singleton IDs for common leaf types.
    t_number: TypeId,
    t_string: TypeId,
    t_boolean: TypeId,
    t_null: TypeId,
    t_undefined: TypeId,
    t_symbol: TypeId,
    t_bigint: TypeId,
    t_unknown: TypeId,
    t_dynamic: TypeId,
    t_never: TypeId,
    t_error: TypeId,
}

impl Default for TypeArena {
    fn default() -> Self {
        Self::new()
    }
}

impl TypeArena {
    pub fn new() -> Self {
        let mut types = Vec::with_capacity(64);
        let mut push = |data: TypeData| {
            let id = TypeId(types.len() as u32);
            types.push(data);
            id
        };

        let t_number = push(TypeData::Prim(Prim::Number));
        let t_string = push(TypeData::Prim(Prim::String));
        let t_boolean = push(TypeData::Prim(Prim::Boolean));
        let t_null = push(TypeData::Prim(Prim::Null));
        let t_undefined = push(TypeData::Prim(Prim::Undefined));
        let t_symbol = push(TypeData::Prim(Prim::Symbol));
        let t_bigint = push(TypeData::Prim(Prim::BigInt));
        let t_unknown = push(TypeData::Unknown);
        let t_dynamic = push(TypeData::Dynamic);
        let t_never = push(TypeData::Never);
        let t_error = push(TypeData::Error);

        Self {
            types,
            vars: Vec::with_capacity(32),
            classes: Vec::new(),
            t_number,
            t_string,
            t_boolean,
            t_null,
            t_undefined,
            t_symbol,
            t_bigint,
            t_unknown,
            t_dynamic,
            t_never,
            t_error,
        }
    }

    pub const fn prim(&self, prim: Prim) -> TypeId {
        match prim {
            Prim::Number => self.t_number,
            Prim::String => self.t_string,
            Prim::Boolean => self.t_boolean,
            Prim::Null => self.t_null,
            Prim::Undefined => self.t_undefined,
            Prim::Symbol => self.t_symbol,
            Prim::BigInt => self.t_bigint,
        }
    }

    pub const fn number(&self) -> TypeId {
        self.t_number
    }

    pub const fn string(&self) -> TypeId {
        self.t_string
    }

    pub const fn boolean(&self) -> TypeId {
        self.t_boolean
    }

    pub const fn null(&self) -> TypeId {
        self.t_null
    }

    pub const fn undefined(&self) -> TypeId {
        self.t_undefined
    }

    pub const fn symbol(&self) -> TypeId {
        self.t_symbol
    }

    pub const fn bigint(&self) -> TypeId {
        self.t_bigint
    }

    pub const fn unknown(&self) -> TypeId {
        self.t_unknown
    }

    pub const fn dynamic(&self) -> TypeId {
        self.t_dynamic
    }

    pub const fn never(&self) -> TypeId {
        self.t_never
    }

    pub const fn error(&self) -> TypeId {
        self.t_error
    }

    pub fn alloc(&mut self, data: TypeData) -> TypeId {
        let id = TypeId(u32::try_from(self.types.len()).expect("TypeArena overflow"));
        self.types.push(data);
        id
    }

    pub fn fresh_var(&mut self, level: u32, origin: Span) -> (VarId, TypeId) {
        let var_id = VarId(u32::try_from(self.vars.len()).expect("VarArena overflow"));
        self.vars.push(VarState {
            level,
            lower_bounds: Vec::new(),
            lower_origins: Vec::new(),
            upper_bounds: Vec::new(),
            origin,
        });
        let ty_id = self.alloc(TypeData::Var(var_id));
        (var_id, ty_id)
    }

    pub fn literal_str(&mut self, value: impl Into<String>) -> TypeId {
        self.alloc(TypeData::LiteralStr(value.into()))
    }

    pub fn literal_bool(&mut self, value: bool) -> TypeId {
        self.alloc(TypeData::LiteralBool(value))
    }

    /// Create a numeric literal refinement for any `f64`, including
    /// `NaN` and `±Infinity`. Preserving non-finite literals is deliberate:
    /// they are valid JS with defined semantics (so never a diagnostic,
    /// per Success Typing), but hovering `Infinity` instead of `number`
    /// surfaces an overflowing literal like `1e999` while editing.
    /// Normalization keeps bit equality sound as *type* identity: `-0.0`
    /// becomes `0.0` (JS `-0 === 0`) and every `NaN` bit pattern collapses
    /// to the canonical `f64::NAN` bits. Guard evaluation must still
    /// special-case `NaN` (`NaN !== NaN`, all comparisons false) — see
    /// `docs/LITERAL_TYPES.md` §4.3.
    pub fn literal_num(&mut self, value: f64) -> TypeId {
        let normalized = if value.is_nan() {
            f64::NAN
        } else if value == 0.0 {
            0.0
        } else {
            value
        };
        self.alloc(TypeData::LiteralNum(normalized.to_bits()))
    }

    pub fn array(&mut self, elem: TypeId) -> TypeId {
        self.alloc(TypeData::Array(elem))
    }

    pub fn promise(&mut self, inner: TypeId) -> TypeId {
        self.alloc(TypeData::Promise(inner))
    }

    pub fn alloc_class(&mut self, name: impl Into<String>, parent: Option<ClassId>) -> ClassId {
        let id = ClassId(u32::try_from(self.classes.len()).expect("ClassArena overflow"));
        self.classes.push(ClassDef {
            name: name.into(),
            parent,
        });
        id
    }

    pub fn class_def(&self, id: ClassId) -> &ClassDef {
        &self.classes[id.0 as usize]
    }

    /// Returns `true` if `sub` is equal to `sup` or inherits from `sup` (cycle-safe).
    pub fn is_subclass(&self, sub: ClassId, sup: ClassId) -> bool {
        let mut cur = Some(sub);
        let mut steps = 0;
        while let Some(cid) = cur {
            if cid == sup {
                return true;
            }
            steps += 1;
            if steps > self.classes.len() {
                break;
            }
            cur = self.class_def(cid).parent;
        }
        false
    }

    pub fn object(&mut self, fields: BTreeMap<String, TypeId>, open: bool) -> TypeId {
        self.alloc(TypeData::Object {
            fields,
            open,
            class_id: None,
        })
    }

    pub fn class_instance(
        &mut self,
        fields: BTreeMap<String, TypeId>,
        class_id: ClassId,
    ) -> TypeId {
        self.class_instance_open(fields, class_id, false)
    }

    pub fn class_instance_open(
        &mut self,
        fields: BTreeMap<String, TypeId>,
        class_id: ClassId,
        open: bool,
    ) -> TypeId {
        self.alloc(TypeData::Object {
            fields,
            open,
            class_id: Some(class_id),
        })
    }

    pub fn func(&mut self, params: Vec<TypeId>, ret: TypeId) -> TypeId {
        self.alloc(TypeData::Func {
            this_ty: None,
            params,
            rest: None,
            ret,
        })
    }

    pub fn func_with_rest(
        &mut self,
        params: Vec<TypeId>,
        rest: Option<TypeId>,
        ret: TypeId,
    ) -> TypeId {
        self.alloc(TypeData::Func {
            this_ty: None,
            params,
            rest,
            ret,
        })
    }

    pub fn func_full(
        &mut self,
        this_ty: Option<TypeId>,
        params: Vec<TypeId>,
        rest: Option<TypeId>,
        ret: TypeId,
    ) -> TypeId {
        self.alloc(TypeData::Func {
            this_ty,
            params,
            rest,
            ret,
        })
    }

    pub fn union(&mut self, members: Vec<TypeId>) -> TypeId {
        match members.len() {
            0 => self.t_never,
            1 => members[0],
            _ => self.alloc(TypeData::Union(members)),
        }
    }

    pub fn inter(&mut self, members: Vec<TypeId>) -> TypeId {
        match members.len() {
            0 => self.t_unknown,
            1 => members[0],
            _ => self.alloc(TypeData::Inter(members)),
        }
    }

    pub fn len(&self) -> usize {
        self.types.len()
    }

    pub fn is_empty(&self) -> bool {
        self.types.is_empty()
    }

    pub fn get(&self, id: TypeId) -> &TypeData {
        &self.types[id.0 as usize]
    }

    pub fn var(&self, id: VarId) -> &VarState {
        &self.vars[id.0 as usize]
    }

    pub fn var_mut(&mut self, id: VarId) -> &mut VarState {
        &mut self.vars[id.0 as usize]
    }

    /// Compute the maximum generalization level referenced by a type node (cycle-safe, O(V+E)).
    pub fn type_level(&self, id: TypeId) -> u32 {
        let mut visited = std::collections::HashSet::new();
        self.type_level_rec(id, &mut visited)
    }

    fn type_level_rec(&self, id: TypeId, visited: &mut std::collections::HashSet<TypeId>) -> u32 {
        if !visited.insert(id) {
            return 0;
        }
        match self.get(id) {
            TypeData::Var(v) => self.var(*v).level,
            TypeData::Array(elem) | TypeData::Promise(elem) => self.type_level_rec(*elem, visited),
            TypeData::Object { fields, .. } => fields
                .values()
                .map(|t| self.type_level_rec(*t, visited))
                .max()
                .unwrap_or(0),
            TypeData::Func {
                this_ty,
                params,
                rest,
                ret,
            } => {
                let this_max = this_ty.map_or(0, |t| self.type_level_rec(t, visited));
                let p_max = params
                    .iter()
                    .map(|t| self.type_level_rec(*t, visited))
                    .max()
                    .unwrap_or(0);
                let rest_max = rest.map_or(0, |r| self.type_level_rec(r, visited));
                this_max
                    .max(p_max)
                    .max(rest_max)
                    .max(self.type_level_rec(*ret, visited))
            }
            TypeData::Union(ms) | TypeData::Inter(ms) => ms
                .iter()
                .map(|t| self.type_level_rec(*t, visited))
                .max()
                .unwrap_or(0),
            TypeData::Prim(_)
            | TypeData::LiteralStr(_)
            | TypeData::LiteralBool(_)
            | TypeData::LiteralNum(_)
            | TypeData::Unknown
            | TypeData::Dynamic
            | TypeData::Never
            | TypeData::Error => 0,
        }
    }
}
