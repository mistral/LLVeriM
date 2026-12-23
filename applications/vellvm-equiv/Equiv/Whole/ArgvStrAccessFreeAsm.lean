import Equiv.Whole.ArgvStrAccessFreeInst
import Equiv.Whole.ArgvStrAccessFreeTerm
import Equiv.Whole.ArgvStrAccessFreeCall
import Equiv.Whole.ArgvStrAccessFreeEnv

/-!
# `AccessFreeStmt`: the assembly

The arms of `FreeArms` (`ArgvStrAccessFree`) are proved piece by piece in the `ArgvStrAccessFree*`
files. This file puts them together.

* `freeFnStep_of_ctxI`: `FreeArms.fnStep`, given the generic arm. It cases `fnStep` on the frame's function (a missing one
  throws), its block (likewise) and the instruction at `pc`:
  * `none`: the terminator (`freeFnStep_term`);
  * `call`: `freeFnStep_call`;
  * `alloca`: `freeFnStep_alloca`;
  * any other instruction: the generic arm (`FreeFnStepInst`, `freeFnStep_inst`).
* `freeArms_of_ctxI`: `FreeArms m` at `InF6 p ∧ CorrP p m`, given the generic arm. The other
  fields are `freeInit_of_ctx`, `freeArms_envStep_of_ctx`, `freeFnResume` and `freeEnvResume`.
* `accessFree_of_inst`: `AccessFreeStmt`, given the generic arm at every F6 module, via
  `accessFree_reach_of`.

* `freeArms_of_ctx` and `accessFree_stmt : AccessFreeStmt`: the same with the generic arm
  discharged by `freeFnStep_inst hp hc` (`ArgvStrAccessFreeInst`). Nothing is assumed.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Ops (KeepsFree)

/-- A missing function or block: `fnStep` throws before touching the state. -/
private theorem free_throw_bind {β : Type} (e : Outcome) (g : β → M StepRes) :
    (letI : Who := Who.main; KeepsFree ((throwThe Outcome e : M β) >>= g)) ∧
    (letI : Who := Who.main; Rets StepResOk ((throwThe Outcome e : M β) >>= g)) := by
  letI : Who := Who.main
  have h : ((throwThe Outcome e : M β) >>= g) = (throwThe Outcome e : M StepRes) := rfl
  rw [h]
  exact ⟨FixesFrom.of_fixes (Fixes.throwThe' _), Rets.throw _⟩

/-- **`FreeArms.fnStep` at an F6 module**, given the generic arm (`FreeFnStepInst`). -/
theorem freeFnStep_of_ctxI {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) (hI : FreeFnStepInst m) (fr : FnFrame) :
    (letI : Who := Who.main; KeepsFree (IR.fnStep (H := Mem) {} m fr : M StepRes)) ∧
    (letI : Who := Who.main; Rets StepResOk (IR.fnStep (H := Mem) {} m fr : M StepRes)) := by
  cases hfn : m.funcs[fr.fn]? with
  | none =>
    unfold fnStep Module.func?
    rw [hfn]
    exact free_throw_bind _ _
  | some fn =>
    cases hb : fn.blocks[fr.blk]? with
    | none =>
      unfold fnStep Module.func?
      rw [hfn]
      simp only [pure_bind, Func.block?, hb]
      exact free_throw_bind _ _
    | some b =>
      cases hi : b.insts[fr.pc]? with
      | none => exact freeFnStep_term hp hc hfn hb hi
      | some i =>
        by_cases hcall : ∃ c, i = .call c
        · obtain ⟨c, rfl⟩ := hcall
          exact freeFnStep_call hp hc hfn hb hi
        · by_cases hal : ∃ t cw count al sd, i = .alloca t cw count al sd
          · obtain ⟨t, cw, count, al, sd, rfl⟩ := hal
            exact freeFnStep_alloca hp hc hfn hb hi
          · exact hI hfn hb hi (fun c h => hcall ⟨c, h⟩)
              (fun t cw count al sd h => hal ⟨t, cw, count, al, sd, h⟩)

/-- **`FreeArms m` at an F6 module**, given the generic arm. -/
theorem freeArms_of_ctxI {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) (hI : FreeFnStepInst m) : FreeArms m where
  init := freeInit_of_ctx hp hc
  fnStep := freeFnStep_of_ctxI hp hc hI
  envStep := freeArms_envStep_of_ctx hp hc
  fnResume := freeFnResume m
  envResume := freeEnvResume

/-- **`AccessFreeStmt`, given the generic arm** at every F6 module in `CorrP`. -/
theorem accessFree_of_inst
    (hI : ∀ p m, Equiv.Fragment.InF6 p → Equiv.Corr.CorrP p m → FreeFnStepInst m) :
    AccessFreeStmt :=
  accessFree_reach_of fun p m hp hc => freeArms_of_ctxI hp hc (hI p m hp hc)

/-- **`FreeArms m` at an F6 module** (`freeArms_of_ctxI` with the generic arm `freeFnStep_inst`). -/
theorem freeArms_of_ctx {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) : FreeArms m :=
  freeArms_of_ctxI hp hc (freeFnStep_inst hp hc)

/-- **`AccessFreeStmt`**: every `ReachL` configuration of the `"todo"` run of an F6 program is on
the fast path.

**Scope.** `AccessFreeStmt` does not exclude a bad, double or dangling `free`. `accessFree` is the
fast-path flag (nothing tagged, every activation `readwrite`) and has no clause about frees; such a
run stops with UB, and every configuration before that is still access-free. `RunHypF6` excludes
those programs: a free of an interior pointer, or a double free, by `¬ BadFree` (`FnF4Defs.lean:113`,
the `FreeOk`/`BadFree` arm); a stale load after a free by `NoDanglingObs` (clause 5, `F6.lean`).
`free_interior` and `double_free` give
`bad_free 1`, and `stale_load` gives `dangle_access 1`, each firing only its own clause. -/
theorem accessFree_stmt : AccessFreeStmt :=
  accessFree_reach_of fun _ _ hp hc => freeArms_of_ctx hp hc

end Equiv.Whole.ArgvStrEq
