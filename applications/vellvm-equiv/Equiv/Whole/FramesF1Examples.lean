import Equiv.Whole.FramesF1
import Equiv.Whole.RelEntryExamples

/-!
# Instances of the frame lemmas: `recurse.ll`

`recurse.ll`'s `@main` calls `%r = call i32 @f(i32 1000)`; `@f` calls itself.

* **Call** (`recurse_call`): from any caller state in `FramesV`/`FramesF1` (as `@main`, function 1),
  `@f`'s entry with `i32 1000` has its entry block related (`BlockAt` at label `0`), and `FramesV`
  at `callSt`, `FramesF1 recurseM 0` at `enterSt`.
* **Return** (`recurse_return`): `@main` (empty scope before the call) gets `%r ↦ 1000` back from
  `@f` with LLVM2Lean's `i32 1000`: `FramesF1`, `FramesV` and `EnvRel` hold at `[some %r]`.
* **Mutations.** `FramesF1` needs the callee's activation: a state that is `FrameBack` of the
  caller's `s0` (one frame too far, `@f` not on `active`) is never `FramesF1 recurseM 0 s0`
  (`recurse_not_framesF1_popped`). The return binds the value: LLVM2Lean's `i32 999` against
  Vellvm's `1000` breaks `EnvRel` after the return (`recurse_not_return_999`).
-/

namespace Equiv.Whole.FramesF1Examples

open Equiv.Corr Equiv.Corr.Examples Equiv.Whole.Scope Equiv.Whole.FramesF1 Equiv.Whole.RelEntryExamples Equiv.Whole.Glue
open Equiv.Whole.RelF1 (FramesF1 FramesV)
open Equiv.Bridge (PtrMap TyRel ValRel)
open Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.InterpretationStack Equiv.Sim.VInstr Equiv.Sim.Instr

set_option autoImplicit false

attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **Instance (call).** `@f` entered with `i32 1000` from `@main` (function 1) in
`FramesV`/`FramesF1`. -/
theorem recurse_call [LLVM2Lean.IR.Who] (ι : PtrMap) {genv : Vellvm.Syntax.RawIdMaps.rmap dvalue}
    {s0 st1 : FusedS} {sL0 sL : LLVM2Lean.IR.St}
    (hFV : FramesV genv s0 st1) (hFL : FramesF1 recurseM 1 sL0 sL) :
    ∃ w, Equiv.Corr.FuncRel recurseM w fDef fFn ∧
      Equiv.Whole.RelInit.BlockAt ι w fDef fFn 0 fDef.df_instrs.init
        (locals (callSt st1 fDef argsV)) #[argW 1000] ∧
      FramesV genv st1 (callSt st1 fDef argsV) ∧
      FramesF1 recurseM 0 sL (LLVM2Lean.IR.enterSt {} 0 (fFn.attrs.meet {}) sL) := by
  obtain ⟨d, w, hd, -, hR, hW⟩ := of_corrWith corrWith_recurse fFn_get
  rw [fDef_get] at hd; cases hd
  exact ⟨w, hR, frames_call_entry ι hR hW hFV hFL fFn_get (argsRel_1000 ι)⟩

/-- `@main`'s `%r`. -/
def rId : instr_id := .IId (.Name (string.ofString "r"))

def v1000 : dvalue := DVALUE_Base (DVALUE_I 32 (Integers.repr 32 1000))

theorem valRel_1000 (ι : PtrMap) :
    ValRel ι (DTYPE_Base (DTYPE_I 32)) v1000 (argW 1000) := by
  have := Equiv.Bridge.ValRel.int (ι := ι) 32 (Integers.repr 32 1000)
  rw [Equiv.Bridge.Int.toBV_repr] at this
  exact this

/-- **Instance (return).** `@main`, with nothing in scope before the call, gets `%r ↦ 1000` back
(`c` is the call, returning `i32`). -/
theorem recurse_return (ι : PtrMap) {genv : Vellvm.Syntax.RawIdMaps.rmap dvalue}
    {s0 st1 st2 : FusedS} {sL0 s1 s2 : LLVM2Lean.IR.St}
    (fm : Vellvm.Semantics.Implementations.Memory.Frame)
    (c : LLVM2Lean.IR.Call) (hc : c.fty.ret = .int 32)
    (hFV : FramesV genv s0 st1) (hg : st2.2.2 = st1.2.2) (hFL : FramesF1 recurseM 1 sL0 s1)
    (hB : Equiv.Whole.GlueF1.FrameBack s1 s2) :
    FramesF1 recurseM 1 sL0 s2 ∧
      FramesV genv s0 (Equiv.Sim.Call.callWrite rId v1000 (retSt st1 st2 fm)) ∧
      EnvRel ι [some (.Name (string.ofString "r"))] ((#[] : LLVM2Lean.IR.Ctx).push c.fty.ret)
        (locals (Equiv.Sim.Call.callWrite rId v1000 (retSt st1 st2 fm))) ((#[] : LLVM2Lean.IR.Env).push (argW 1000)) := by
  have := frames_envRel_return (ι := ι) (sc := []) (Γ := #[]) (ρ := #[]) (fm := fm) (id := rId)
    (c := c) hFV hg hFL hB (EnvRel.nil ι _) (by simp) (by rw [hc]; exact TyRel.int 32) (valRel_1000 ι)
  simpa [rId, Equiv.Corr.slotOf] using this

/-- **Mutation.** `FramesF1` needs the callee's activation on top of the caller's: a state that is
`FrameBack` of the caller's `s0` itself (the callee popped, `@f` no longer on `active`) is never in
`FramesF1 recurseM 0 s0`. -/
theorem recurse_not_framesF1_popped {s0 s2 : LLVM2Lean.IR.St}
    (hB : Equiv.Whole.GlueF1.FrameBack s0 s2) : ¬ FramesF1 recurseM 0 s0 s2 := by
  rintro ⟨-, hac, -⟩
  rw [hB.1] at hac
  exact List.cons_ne_self _ _ hac.symm

/-- **Mutation.** LLVM2Lean's `i32 999` against Vellvm's `%r ↦ 1000`: no `EnvRel` after the
return. -/
theorem recurse_not_return_999 (ι : PtrMap) {st1 st2 : FusedS}
    (fm : Vellvm.Semantics.Implementations.Memory.Frame) (Γ : LLVM2Lean.IR.Ctx) :
    ¬ EnvRel ι [some (.Name (string.ofString "r"))] Γ
        (locals (Equiv.Sim.Call.callWrite rId v1000 (retSt st1 st2 fm))) ((#[] : LLVM2Lean.IR.Env).push (argW 999)) := by
  intro hE
  obtain ⟨dv, v, t, hl, hρ, -, dt, -, hv⟩ := hE.2.2 0 _ rfl
  rw [locals_callWrite_retSt] at hl
  simp only [rId, Equiv.Sim.RMLaw.lookup_add_eq, Option.some.injEq] at hl
  subst hl
  simp at hρ; subst hρ
  cases hv

end Equiv.Whole.FramesF1Examples
