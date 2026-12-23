import FVM.Core.Memory.ErrKind

/-!
# Tests for `FVM.Core.Memory.ErrKind`

The module stands alone, and the memory interface imports it: the kinds that a triple by kind lets
a run end in are `trap` and `exhausted`, and no other (`ErrKind.allowed` computes). That an allowed
kind is neither `ub` nor `unsupported` (`ErrKind.ne_ub_of_allowed`,
`ErrKind.ne_unsupported_of_allowed`) is applied below to `trap`; `FVM.Tests.Core.Memory.Prog` and
`FVM.Tests.Core.Memory.ProgBare` apply the first to the error kinds of a triple.

The kinds that a termination claim lets a run end in are `trap` alone (`ErrKind.allowedTerm`
computes, and `ErrKind.allowedTerm_iff` says so): `exhausted` is allowed by a triple by kind and
not by a termination claim. A kind that a termination claim allows is allowed by a triple by kind
(`ErrKind.allowed_of_allowedTerm`) and is not `exhausted` (`ErrKind.ne_exhausted_of_allowedTerm`),
applied to `trap`; `FVM.Tests.Core.Memory.ProgTerm` applies `termQE_allowedTerm` and `no_badTerm`
to the error kinds of a triple.
-/

namespace FVM.Tests.Core.Memory.ErrKind

open FVM.Memory

/-- The allowed kinds, and no other. -/
example : ErrKind.trap.allowed ∧ ErrKind.exhausted.allowed ∧ ¬ ErrKind.ub.allowed ∧
    ¬ ErrKind.unsupported.allowed := by decide

/-- `ErrKind.ne_ub_of_allowed` and `ErrKind.ne_unsupported_of_allowed` apply to a concrete allowed
kind, `trap`, the hypothesis by `rfl`. -/
example : ErrKind.trap ≠ .ub ∧ ErrKind.trap ≠ .unsupported :=
  ⟨ErrKind.ne_ub_of_allowed rfl, ErrKind.ne_unsupported_of_allowed rfl⟩

/-- The kinds that a termination claim allows: `trap`, and no other; `exhausted` is allowed by a
triple by kind only. -/
example : ErrKind.trap.allowedTerm ∧ ¬ ErrKind.exhausted.allowedTerm ∧ ¬ ErrKind.ub.allowedTerm ∧
    ¬ ErrKind.unsupported.allowedTerm ∧ ErrKind.exhausted.allowed := by decide

/-- `ErrKind.allowedTerm_iff` at every kind, both ways. -/
example (k : ErrKind) : k.allowedTerm = true ↔ k = .trap := ErrKind.allowedTerm_iff

/-- `ErrKind.allowed_of_allowedTerm` and `ErrKind.ne_exhausted_of_allowedTerm` apply to `trap`. -/
example : ErrKind.trap.allowed ∧ ErrKind.trap ≠ .exhausted :=
  ⟨ErrKind.allowed_of_allowedTerm rfl, ErrKind.ne_exhausted_of_allowedTerm rfl⟩

end FVM.Tests.Core.Memory.ErrKind
