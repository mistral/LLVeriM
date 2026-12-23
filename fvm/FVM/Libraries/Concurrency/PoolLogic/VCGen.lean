import FVM.Core.Memory.VCGen
import FVM.Libraries.Concurrency.PoolLogic.Simple

/-!
# The symbolic executor on the pool's steps

A client of `PSpec` proves one local triple
`LTriple L (step i c) (withS L S (Inv i x P c)) (fun nx => withS L S (nxA … nx)) QE D` per
step. The executor `lvcgen` of the memory layer (`FVM.Memory.VCGen`) does the walk; this
module adds what the pool's steps need (docs: pool logic, "Symbolic execution of a step"):

* the pool's assertion formers are unfolded in every entailment (`@[lvcgen_unfold]`): `withS`,
  `nxA`, `wtA` (at the join permissions), `nxK`, `wtK`, `wtOf` (at any ghost component), and
  `PoolLogic.Simple`'s `nxS`, `MProp.lift`, `simpleWt`;
* the join permissions' updates at a thread (`Perms.add_ne`, `Perms.erase_ne`,
  `Perms.empty_apply`, `Perms.without_apply`), and the tactic `ghost_simp`, which evaluates them
  with the side conditions `t ≠ n` from the context.
-/

namespace FVM.Concurrency

open FVM FVM.Memory

attribute [lvcgen_unfold] withS nxA wtA nxK wtK wtOf nxS MProp.lift simpleWt joinGhost_fresh
  joinGhost_giftOk joinGhost_parent joinGhost_child joinGhost_joins joinGhost_joined

/-! ## Permissions -/

namespace Perms

variable {X : Type} {P Q : Perms X} {n t : Tid} {x : X}

/-- Adding the permission for `n` leaves the others. -/
theorem add_ne (h : t ≠ n) : P.add n x t = P t := by simp [add, h]

/-- Erasing the permission for `n` leaves the others. -/
theorem erase_ne (h : t ≠ n) : P.erase n t = P t := by simp [erase, h]

/-- No permission names any thread. -/
theorem empty_apply : (empty : Perms X) t = none := rfl

/-- What a spawn leaves the parent, at one thread. -/
theorem without_apply : P.without Q t = if (Q t).isSome then none else P t := rfl

end Perms

/-- Provisional: `ghost_simp at loc`, the permissions' updates (`Perms.add`, `erase`, `without`,
`empty`) evaluated at a thread, the side conditions `t ≠ n` from the context (either way round) or
by `decide`. -/
macro "ghost_simp" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp (disch := first | assumption | exact Ne.symm ‹_› | decide) only
    [Perms.add_self, Perms.erase_self, Perms.without_empty, Perms.empty_apply, Perms.add_ne,
      Perms.erase_ne, Perms.without_apply, Option.isSome_none, Option.isSome_some,
      Bool.false_eq_true, ↓reduceIte] $[$loc]?)

end FVM.Concurrency
