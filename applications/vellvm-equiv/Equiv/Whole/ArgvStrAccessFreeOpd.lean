import Equiv.Whole.ArgvStrStepKitOpd
import Equiv.Ops.AccessFreeF4

/-!
# `AccessFreeStmt`: plain operands keep the fast path

A plain operand (`OpdPlain`: a register, or a constant without `gep`/`bin`/`blockaddr`) is
evaluated without touching the state (`ArgvStrStepKitOpd.MemFree`), so it keeps every projection,
`afProj` and `StG.nonHeap` included, and with them `accessFree` (`KeepsFree`). This is what
`FreeArms.fnStep`'s arms use for their operands: CorrP relates only plain operands
(`opdPlain_of_opdRel`), so `Const.eval`'s one writer of `tagged`, a `gep` with `inrange`, is never
reached at F6.
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Ops (KeepsFree)

/-- A computation that leaves the state as it is keeps every projection. -/
theorem fixes_of_memFree {α β : Type} {f : St → β} {x : M α} (h : MemFree x) : Fixes f x :=
  Fixes.of_run fun o s l r s' hr => by
    obtain ⟨r0, h1, -⟩ := h o s
    rw [h1] at hr
    cases hr
    rfl

theorem keepsFree_of_memFree {α : Type} {x : M α} (h : MemFree x) : KeepsFree x :=
  FixesFrom.of_fixes (fixes_of_memFree h)

variable [Who]

theorem keepsFree_constEval {c : Const} (hc : ConstPlain c) : KeepsFree (c.eval : M Val) :=
  keepsFree_of_memFree (MemFree.constEval c hc)

theorem keepsFree_constEvalList {cs : List Const} (hc : ∀ c ∈ cs, ConstPlain c) :
    KeepsFree (Const.evalList cs : M (List Val)) :=
  keepsFree_of_memFree (MemFree.constEvalList cs hc)

theorem keepsFree_opdEval (ρ : Env) {a : Opd} (h : OpdPlain a) : KeepsFree (a.eval ρ : M Val) :=
  keepsFree_of_memFree (MemFree.opdEval ρ h)

theorem keepsFree_opdEvalList (ρ : Env) {os : List Opd} (h : ∀ a ∈ os, OpdPlain a) :
    KeepsFree (Opd.evalList ρ os : M (List Val)) :=
  keepsFree_of_memFree (MemFree.opdEvalList ρ h)

theorem fixes_opdEval {β : Type} {f : St → β} (ρ : Env) {a : Opd} (h : OpdPlain a) :
    Fixes f (a.eval ρ : M Val) :=
  fixes_of_memFree (MemFree.opdEval ρ h)

theorem fixes_opdEvalList {β : Type} {f : St → β} (ρ : Env) {os : List Opd}
    (h : ∀ a ∈ os, OpdPlain a) : Fixes f (Opd.evalList ρ os : M (List Val)) :=
  fixes_of_memFree (MemFree.opdEvalList ρ h)

end Equiv.Whole.ArgvStrEq
