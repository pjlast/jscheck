//! Core arena-indexed type representation, polar subtyping solver,
//! type simplification, and deterministic pretty-printing.
//!
//! # Attribution
//! Built on Simple-sub (Parreaux, ICFP 2020), MLsub (Dolan & Mycroft, POPL 2017),
//! and coinductive recursive subtyping (Amadio & Cardelli, TOPLAS 1993).
//! See `docs/REFERENCES.md`.

mod arena;
mod pretty;
mod solver;

pub use arena::{ClassDef, ClassId, Prim, TypeArena, TypeData, TypeScheme, VarState};
pub use pretty::{
    MemberKind, TypeMember, collect_type_members, format_type, format_type_with_polarity,
};
pub use solver::{
    ConflictReason, DeferredConstraint, GraftMap, GuardKind, GuardOutcome, Polarity, Solver,
    TypeConflict,
};

/// Source span (byte offsets into a source file), decoupled from parser lifetimes.
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug, Default)]
pub struct Span {
    pub start: u32,
    pub end: u32,
}

impl Span {
    pub const fn new(start: u32, end: u32) -> Self {
        Self { start, end }
    }
}

/// Arena index for a type node.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Ord, PartialOrd, Debug)]
pub struct TypeId(pub u32);

/// Arena index for a polymorphic type variable.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Ord, PartialOrd, Debug)]
pub struct VarId(pub u32);

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn span_and_ids_are_copy_and_ordered() {
        let s = Span::new(1, 5);
        let s2 = s;
        assert_eq!(s, s2);
        assert!(TypeId(0) < TypeId(1));
        assert!(VarId(0) < VarId(1));
    }
}
