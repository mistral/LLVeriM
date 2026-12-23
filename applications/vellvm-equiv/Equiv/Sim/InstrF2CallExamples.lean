import Equiv.Sim.InstrF2
import Equiv.Sim.CallExamples

/-! # InstrF2 (iii): a corpus instance and mutations of `call_sim2`

Non-vacuity of `Equiv.Sim.InstrF2.call_sim2` (rule 6) on `recurse.ll`'s call
`%r = call i32 @f(i32 1000)` in `@main` (as `Equiv.Sim.Call.Examples`). Every hypothesis
(`InstRel`, F2's `callOkD2`, `Inst.wf`, the module's attributes, `m.decls.size = 0`) is discharged
by the kernel, and the conclusion is used:

* `call_sim2_recurse`: the callee is LLVM2Lean's function `0` (`@f`), the argument is `i32 1000` on
  both sides (Vellvm's `atomVal2`, LLVM2Lean's `ws`, related by `ValRel`), and LLVM2Lean's block
  step of the call is the run of `@f` on `[1000]` followed by `kL`, which on the return `i32 0` is
  the rest of the block.
* **Mutations** (`callOkD2` rejects them, so `call_sim2` does not apply): a `musttail` call and a
  call with an argument attribute (`noundef`); and Vellvm's `tail` call against LLVM2Lean's
  untagged call is not `InstRel` (`Equiv.Sim.Call.Examples.not_instRel_tail`).
-/

open ITree Vellvm.Numeric Vellvm.Semantics.Handlers.Local
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open LLVM2Lean.IR (Module Func FnId Inst Who SemCfg St Label Val Env Ctx)
open Equiv.Bridge (TyRel ValRel)
open FVM (Orc blockStep)
open Equiv.Corr.Examples
open Equiv.Sim.Call.Examples

set_option autoImplicit false

namespace Equiv.Sim.InstrF2.CallExamples
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

theorem hF2 : Equiv.Corr.callOkD2 defsR mCall.1.1 mCall.1.2 = true := by decide +kernel

/-- **`call_sim2` on `recurse.ll`'s call of `@f`**: LLVM2Lean's block step is the run of `@f`
(function `0`) on `i32 1000`, then `kL`; on the return `i32 0`, `kL` is the rest of the block. -/
theorem call_sim2_recurse [Who] (cfg : SemCfg) (caller : Func) (lb : Label)
    (k : Val → LLVM2Lean.IR.BMl LLVM2Lean.IR.Ret) (o : Orc) (s₀ : St) :
    ∃ kL, (blockStep (LLVM2Lean.IR.stepI cfg recurseM (LLVM2Lean.IR.Module.call cfg recurseM) 1 caller lb
        #[] k mInst)).run o s₀ =
        Equiv.Sim.Call.thenK ((LLVM2Lean.IR.Module.call cfg recurseM
          ⟨.fn 0, [.int 32 (.val 1000#32)], [.int 32], {}⟩).run o s₀) kL ∧
      kL (.ret (.int 32 (.val 0#32))) = fun s₂ => (blockStep (k (.int 32 (.val 0#32)))).run o s₂ := by
  obtain ⟨s, g, fn, dvs, ws, post, -, -, hce, -, -, -, -, hdvs, -, hwl, -, -, -, hrel, -, -, hL, -⟩ :=
    call_sim2 (ι := Equiv.Bridge.PtrMap.empty) (l := Maps.empty) (Equiv.Sim.Instr.EnvRel.nil _ _)
      hI hF2 hw hM (by decide +kernel)
  have h0 : g = 0 := by
    have : (LLVM2Lean.IR.Callee.defined g) = .defined 0 := hce.symm.trans (by decide +kernel)
    cases this; rfl
  subst h0
  have hd : dvs = [.DVALUE_Base (.DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 1000))] :=
    (Option.some.inj (hdvs.symm.trans (by rfl))).symm ▸ rfl
  subst hd
  have hl1 : ws.length = 1 := hwl.trans (by decide +kernel)
  match ws, hl1 with
  | [w], _ =>
  have hv := (hrel 0 _ _ _ w rfl rfl rfl rfl).2
  have hw' : w = .int 32 (.val 1000#32) := by
    cases hv with
    | int _ x => rfl
  subst hw'
  obtain ⟨kL, h1, h2⟩ := hL (by decide +kernel) cfg (LLVM2Lean.IR.Module.call cfg recurseM) 1 caller lb k o s₀
  exact ⟨kL, h1.trans (by rfl),
    funext fun s₂ => h2 _ _ s₂ (Equiv.Bridge.ValRel.int 32 (Vellvm.Numeric.Integers.repr 32 0))⟩

/-! ## Mutations -/

/-- **Rejected:** a `musttail` call is outside F2 (`callOkD2`). -/
theorem not_callOk2_musttail :
    Equiv.Corr.callOkD2 defsR mCall.1.1 (withAnns [ANN_tail Musttail] mCall.1.2) = false := by
  decide +kernel

/-- **Rejected:** a call with an argument attribute is outside F2 (`callOkD2`). -/
theorem not_callOk2_argAttr : Equiv.Corr.callOkD2 defsR mCall.1.1 (withArgAttr mCall.1.2) = false := by
  decide +kernel

end Equiv.Sim.InstrF2.CallExamples
