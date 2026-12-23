import Equiv.Whole.ArgvStrLow

/-!
# A machine step places new blocks low (`StrNewStmt`), the seam

`StrNewStmt` (`ArgvStrLow`) says that a continuing machine step from a `ReachL` configuration of
the `"todo"` run, at which F3 and F4 hold (`StrLockV`), adds only blocks that end at or below
`argvLow` (`NewLow`; a block of size `0` is exempt).

The proof is split by machine state at one seam:

- `malloc`: machine state `.exec (.env e) st`, `e.exit = none`, declaration named `malloc`; adds a
  block via `envStep` → `heapAlloc` → `Mem.malloc` (alignment `16`, answer at `ticks + 1`: F4's
  `StrPlace.malloc`) (`NewLowMallocStmt`).
- `alloca`: machine state `.exec (.fn fr) st` at an `alloca` head; adds a block via `allocaStep` →
  `Mem.alloca` (answer at `ticks`: F4's `StrPlace.alloca`) (`NewLowAllocaStmt`).
- the rest: every other machine state (`¬ Placing m x`); none: the block count is unchanged (no
  `byval` copy, no variadic area, F6's declarations are `puts`/`putchar`/`malloc`/`free`)
  (`NewLowRestStmt`).

`NewLowMallocStmt` is `StrNewStmt` with the extra premise that the step's machine state is an
acting `malloc` environment frame (any `e.started`; a started frame steps without touching the
memory). `NewLowAllocaStmt` adds a function frame at an `alloca` head (`headInst`), and
`NewLowRestStmt` adds `¬ Placing m x`, where `Placing` is the disjunction of the other two
machine-state premises. `strNewStmt_of` assembles `StrNewStmt` from the three arms by cases on
`Placing`, and `strNewStmt_iff_arms` shows the split loses nothing.

Nothing is assumed: no `axiom`, no `sorry`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Whole (ReachL mainIdx)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.F6 (oracleOf6 argvLow)

/-- **(c), the `malloc` arm**: `StrNewStmt` at a step from an environment frame acting
(`e.exit = none`) for a declaration named `malloc`. -/
def NewLowMallocStmt : Prop :=
  ∀ p m f fn l s1, StrCtx p m f fn l s1 →
    ∀ x x' l' e st dc, ReachL m f (argcArgsL "todo") (oracleOf6 p m "todo") x →
      StrLockV m (oracleOf6 p m "todo") s1.mem.blocks.size x →
      x.1 = .exec (.env e) st → e.exit = none → m.decls[e.decl]? = some dc → dc.name = "malloc" →
      machineT {} m (oracleOf6 p m "todo") x = .ret l' (.inl x') →
      NewLow x.2.mem x'.2.mem

/-- `StrNewStmt` gives its `malloc` arm (the seam is no stronger than the statement). -/
theorem newLowMalloc_of_strNew (h : StrNewStmt) : NewLowMallocStmt :=
  fun p m f fn l s1 hc x x' l' _ _ _ hx hV _ _ _ _ hm => h p m f fn l s1 hc x x' l' hx hV hm

end Equiv.Whole.ArgvStrEq

namespace Equiv.Whole.ArgvStrEq

open Equiv.Whole (ReachL mainIdx)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.F6 (oracleOf6 argvLow)

/-- **A placing configuration**: a function frame whose head instruction is an `alloca`
(`headInst`), or an environment frame acting (`e.exit = none`) for a declaration named `malloc`.
Every other machine step adds no block. -/
def Placing (m : Module) (x : MCfg) : Prop :=
  (∃ fr st t cw count al sd, x.1 = .exec (.fn fr) st ∧
      headInst m fr = some (.alloca t cw count al sd)) ∨
    (∃ e st dc, x.1 = .exec (.env e) st ∧ e.exit = none ∧ m.decls[e.decl]? = some dc ∧
      dc.name = "malloc")

/-- **(c), the `alloca` arm**: `StrNewStmt` at a step from a function frame at an `alloca`. -/
def NewLowAllocaStmt : Prop :=
  ∀ p m f fn l s1, StrCtx p m f fn l s1 →
    ∀ x x' l' fr st t cw count al sd, ReachL m f (argcArgsL "todo") (oracleOf6 p m "todo") x →
      StrLockV m (oracleOf6 p m "todo") s1.mem.blocks.size x →
      x.1 = .exec (.fn fr) st → headInst m fr = some (.alloca t cw count al sd) →
      machineT {} m (oracleOf6 p m "todo") x = .ret l' (.inl x') →
      NewLow x.2.mem x'.2.mem

/-- **(c), the rest**: `StrNewStmt` at a step from a configuration that is not `Placing`. -/
def NewLowRestStmt : Prop :=
  ∀ p m f fn l s1, StrCtx p m f fn l s1 →
    ∀ x x' l', ReachL m f (argcArgsL "todo") (oracleOf6 p m "todo") x →
      StrLockV m (oracleOf6 p m "todo") s1.mem.blocks.size x →
      ¬ Placing m x →
      machineT {} m (oracleOf6 p m "todo") x = .ret l' (.inl x') →
      NewLow x.2.mem x'.2.mem

/-- **The dispatcher**: the three arms give `StrNewStmt`. -/
theorem strNewStmt_of (hA : NewLowAllocaStmt) (hM : NewLowMallocStmt) (hR : NewLowRestStmt) :
    StrNewStmt := by
  intro p m f fn l s1 hc x x' l' hx hV hm
  by_cases hP : Placing m x
  · rcases hP with ⟨fr, st, t, cw, count, al, sd, hx1, hi⟩ | ⟨e, st, dc, hx1, he, hd, hn⟩
    · exact hA p m f fn l s1 hc x x' l' fr st t cw count al sd hx hV hx1 hi hm
    · exact hM p m f fn l s1 hc x x' l' e st dc hx hV hx1 he hd hn hm
  · exact hR p m f fn l s1 hc x x' l' hx hV hP hm

/-- Each arm is no stronger than `StrNewStmt`. -/
theorem newLowAlloca_of_strNew (h : StrNewStmt) : NewLowAllocaStmt :=
  fun p m f fn l s1 hc x x' l' _ _ _ _ _ _ _ hx hV _ _ hm => h p m f fn l s1 hc x x' l' hx hV hm

theorem newLowRest_of_strNew (h : StrNewStmt) : NewLowRestStmt :=
  fun p m f fn l s1 hc x x' l' hx hV _ hm => h p m f fn l s1 hc x x' l' hx hV hm

/-- **`StrNewStmt` is the conjunction of its three arms.** -/
theorem strNewStmt_iff_arms :
    StrNewStmt ↔ NewLowAllocaStmt ∧ NewLowMallocStmt ∧ NewLowRestStmt :=
  ⟨fun h => ⟨newLowAlloca_of_strNew h, newLowMalloc_of_strNew h, newLowRest_of_strNew h⟩,
    fun ⟨hA, hM, hR⟩ => strNewStmt_of hA hM hR⟩

end Equiv.Whole.ArgvStrEq
