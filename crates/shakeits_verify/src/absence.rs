//! Nullish values. A declared type permits one kind of absence. Expressions
//! such as `p?.field` can have both, represented by nested presence flags.
use super::{Ty, Val, and2};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Absence {
    Undefined,
    Null,
}

impl Absence {
    pub(super) fn of(ty: &Ty) -> Option<Self> {
        match ty {
            Ty::Optional(_) => Some(Self::Undefined),
            Ty::Nullable(_) => Some(Self::Null),
            _ => None,
        }
    }

    pub(super) fn wrap(self, ty: Ty) -> Ty {
        match self {
            Self::Undefined => Ty::Optional(Box::new(ty)),
            Self::Null => Ty::Nullable(Box::new(ty)),
        }
    }

    pub(super) fn name(self) -> &'static str {
        match self {
            Self::Undefined => "undefined",
            Self::Null => "null",
        }
    }

    fn js_type(self) -> &'static str {
        match self {
            Self::Undefined => "undefined",
            Self::Null => "object",
        }
    }
}

/// Keep elementary tests legible in both the SMT and Lean exports.
fn test(some: &str, present: String, absent: bool) -> String {
    match (present.as_str(), absent) {
        ("true", true) | ("false", false) => present,
        ("true", false) => some.into(),
        ("false", true) => format!("(not {some})"),
        _ => format!("(ite {some} {present} {absent})"),
    }
}

impl Val {
    pub(super) fn optional(some: String, absent: Absence, value: Val) -> Self {
        match value {
            Self::Opt {
                some: inner,
                absent: kind,
                val,
            } if kind == absent => Self::Opt {
                some: and2(&some, &inner),
                absent,
                val,
            },
            v => Self::Opt {
                some,
                absent,
                val: Box::new(v),
            },
        }
    }

    /// `x === null` or `x === undefined`, or `x == null` for either.
    pub(super) fn is_absent(&self, kind: Option<Absence>) -> String {
        let matches = |k| kind.is_none_or(|expected| expected == k);
        match self {
            Self::Absent(k) => matches(*k).to_string(),
            Self::Opt { some, absent, val } => test(some, val.is_absent(kind), matches(*absent)),
            _ => "false".into(),
        }
    }

    pub(super) fn type_is(&self, name: &str) -> String {
        match self {
            Self::Opt { some, absent, val } => {
                test(some, val.type_is(name), absent.js_type() == name)
            }
            Self::Absent(k) => (k.js_type() == name).to_string(),
            Self::Num(_) | Self::Int(_) => (name == "number").to_string(),
            Self::Bool(_) => (name == "boolean").to_string(),
            Self::Str(_) => (name == "string").to_string(),
            Self::Obj(_) | Self::Arr { .. } | Self::Union { .. } => (name == "object").to_string(),
        }
    }

    /// The condition for continuing a chain or keeping the left side of `??`,
    /// and the value to use on that path. A bare nullish value never continues.
    pub(super) fn into_present(self) -> Option<(String, Self)> {
        match self {
            Self::Absent(_) => None,
            Self::Opt { some, val, .. } => {
                let (inner, payload) = val.into_present()?;
                Some((and2(&some, &inner), payload))
            }
            value => Some(("true".into(), value)),
        }
    }
}
