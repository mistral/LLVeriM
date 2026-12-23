import Equiv.Whole.ArgvStrStepCall
import Equiv.Whole.ArgvStrSimExamples

/-!
# Rule 6 for the `.call` piece

**Instance** (corpus `stage0/fidelity/mainargs.ll`, at `ArgvStrSimExamples.oM`, `oracleOf6`'s shape
there): the start configuration `(.call cA rootStack, sA)` of the `"todo"` run is reached
(`ReachL.start`), of kind `.call`, and meets the bundle `StrHypCall` at the string block
`s1M.mem.blocks.size` (`strHypCall_start`). Its step is `init`, which `SS.init` covers; `@main` has no
parameter attributes and is not variadic (`init_hyps_mainargs`), as `SS.init` asks.

**Mutation**: a memory whose frame owns the string block fails `FramesStr` (`not_framesStr_owner`),
so the bundle's `frames` field is not vacuous.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrStepCallExamples

open Equiv.Whole.ExamplesRunF1 (mainargsM)
open Equiv.Whole.ArgvStrEq
open Equiv.Whole.ArgvStrSimExamples (oM s1M init_mainargs lowOcc_s1M ticks_s1M fileOk_todo)
open Equiv.Whole (ReachL mainSetupG)
open Equiv.Whole.F6 (argvLow)
open Equiv.Whole.GlueF6Full (argcArgsL)

/-- The `"todo"` set-up's state on `mainargs.ll` at `oM` (`argvSetupL_high`'s closed form). -/
abbrev sA : St :=
  (HasTicks.bump (HasTicks.bump s1M .int) .int).setMem (setupMem s1M.mem "todo" argvLow (argvLow + 2 ^ 33))
/-- Its call target: `@main` on `argc = 1` and the array block's pointer. -/
abbrev cA : CallTarget := ⟨.fn 0, [.int 32 (.val 1), .ptr (.val ⟨s1M.mem.blocks.size + 1, 0, []⟩)], [], {}⟩

theorem setupA_eq : (mainSetupG mainargsM 0 (argcArgsL "todo")).run oM St.init = .ret [] (.ok cA, sA) := by
  letI : Who := Who.main
  have h0 : oM.int s1M.ticks.int = argvLow := by rw [ticks_s1M]; rfl
  have h1 : oM.int (s1M.ticks.int + 1) = argvLow + 2 ^ 33 := by rw [ticks_s1M]; rfl
  exact mainSetupL_run init_mainargs (argvSetupL_high "todo" oM s1M lowOcc_s1M fileOk_todo h0 h1)

/-- The start configuration is reached. -/
theorem reach_start : ReachL mainargsM 0 (argcArgsL "todo") oM (.call cA rootStack, sA) :=
  .start setupA_eq

/-- Its kind is `.call`. -/
theorem strKind_start : strKind mainargsM (.call cA rootStack) = .call := rfl

/-- No frame is pushed before `init`. -/
theorem frames_sA : sA.mem.frames = [] := by
  have : s1M.mem.frames = [] := by decide +kernel
  simp [sA, setupMem, pushG, StG.setMem, this]

/-- **Instance**: the bundle holds at the reached start configuration (a `.call` configuration,
whose other fields concern `.exec`/`.ret` configurations). -/
theorem strHypCall_start :
    StrHypCall mainargsM s1M.mem.blocks.size (.call cA rootStack, sA) where
  frames := by intro fr h; rw [frames_sA] at h; cases h
  putsArg := by intro _ _ _ _ h; cases h
  retVal := by intro _ _ _ h; cases h
  envDecl := by intro _ _ h; cases h
  noUnwind := by intro _ _ _ h; cases h

/-- `SS.init`'s premises on `mainargs.ll`: no parameter attributes, not variadic. -/
theorem init_hyps_mainargs :
    (∀ (g : FnId) (fn : Func), mainargsM.funcs[g]? = some fn → ∀ x ∈ fn.paramAttrs, x = {}) ∧
    (∀ (g : FnId) (fn : Func), mainargsM.funcs[g]? = some fn → fn.ty.varargs = false) := by
  have h1 : ∀ fn ∈ mainargsM.funcs.toList, fn.paramAttrs.all (· == {}) = true := by decide +kernel
  have h2 : ∀ fn ∈ mainargsM.funcs.toList, fn.ty.varargs = false := by decide +kernel
  refine ⟨fun g fn hg x hx => ?_, fun g fn hg => h2 fn ?_⟩
  · have := List.all_eq_true.1 (h1 fn (Array.mem_toList_iff.2 (Array.mem_of_getElem? hg))) x hx
    simpa using this
  · exact Array.mem_toList_iff.2 (Array.mem_of_getElem? hg)

/-- **Mutation**: a frame that owns the string block breaks `FramesStr`. -/
theorem not_framesStr_owner :
    ¬ FramesStr 3 { Mem.empty with frames := [{ blks := [3], usedAt := 0 }] } := by
  intro h
  exact h _ List.mem_cons_self 3 List.mem_cons_self rfl

end Equiv.Whole.ArgvStrStepCallExamples
