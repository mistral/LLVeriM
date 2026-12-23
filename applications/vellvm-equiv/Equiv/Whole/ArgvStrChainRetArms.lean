import Equiv.Whole.ArgvStrChainRet
import Equiv.Whole.ArgvStrChainCaller

/-!
# Case 5 by link: `RetResumeF6` from its `fn` and `decl` arms

`RetResumeF6` (ArgvStrChainRet) is split by the top frame's link `lk`:

* `RetResumeAt K`: `RetResumeF6`'s text restricted to links satisfying `K`.
* `RetResumeFn`: a return from a defined function (`lk = fn st1 s1 dt'`), into the caller pinned by
  `CallerF6`'s `fn` arm (`CallSuspPin`, `CallResumeF6`).
* `RetResumeDecl`: a return from a declaration (`lk = decl c s0 sv sl dt fc`), into `fc`, whose
  resumed `MidF6R` `RetF6Decl` carries.
* `lk = base` needs no arm: no `CallerF6` sits above the entry function (`callerF6_base`).

`retResumeF6_of_arms : RetResumeFn → RetResumeDecl → RetResumeF6`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq.ChainRet

section Chain
open Equiv.Bridge (PtrMap MemMap)
open Equiv.Corr (CorrWith FnWit VDef VBlock)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.F6 (Reach6 VSteps6 VStep6 Rq6 Req6 OracleFrom6 RunHypF6 oracleOf6)
open Equiv.Whole (ReachL mainIdx mainSetupG)
open Equiv.Whole.GlueF6Full (argcArgsL)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **`RetResumeF6` at the links satisfying `K`**: its text with the premise `K lk` added. -/
def RetResumeAt (K : Link → Prop) : Prop :=
  ∀ p ws m F genv f fn l s1, ChainSetting p ws m F genv f fn l s1 →
    ∀ (μ : MemMap) (x xc : VPos) (lk lkc : Link) (r : Ret) (fr : FnFrame) (st : List CallFrame)
      (s : St) (y' : MCfg) (l' : List Event), K lk →
      ReachL m f (argcArgsL "todo") (oracleOf6 p m "todo") (.ret r (.fn fr :: st), s) →
      ChainCtx p ws m μ s1.mem.blocks.size →
      RetF6 p ws m F genv (oracleOf6 p m "todo") μ x lk r s →
      CallerF6 p ws m F genv (oracleOf6 p m "todo") μ x xc lk lkc fr →
      s.accessFree = true →
      machineT {} m (oracleOf6 p m "todo") (.ret r (.fn fr :: st), s) = .ret l' (.inl y') →
      ∃ (μ' : MemMap) (x' : VPos), μ.Le μ' ∧ VSteps6 (Equiv.Corr.lower p) F xc x' ∧
        x'.callers = xc.callers ∧ Equiv.Whole.RunHypF3.LogExt xc.log x'.log ∧
        ChainCtx p ws m μ' s1.mem.blocks.size ∧
        HeadF6 p ws m F genv (oracleOf6 p m "todo") μ' x' lkc y'

/-- **Case 5, return from a defined function** (`lk = fn st1 s1 dt'`). -/
def RetResumeFn : Prop := RetResumeAt fun lk => ∃ st1 s1 dt', lk = .fn st1 s1 dt'

/-- **Case 5, return from a declaration** (`lk = decl c s0 sv sl dt fc`). -/
def RetResumeDecl : Prop := RetResumeAt fun lk => ∃ c s0 sv sl dt fc, lk = .decl c s0 sv sl dt fc

/-- **`RetResumeF6` from its two arms**; the `base` link has no caller (`callerF6_base`). -/
theorem retResumeF6_of_arms (hF : RetResumeFn) (hD : RetResumeDecl) : RetResumeF6 := by
  intro p ws m F genv f fn l s1 hS μ x xc lk lkc r fr st s y' l' hR hctx hret hc hAF hT
  cases lk with
  | base => exact absurd hc callerF6_base
  | fn st1 s1' dt' =>
    exact hF p ws m F genv f fn l s1 hS μ x xc _ lkc r fr st s y' l' ⟨st1, s1', dt', rfl⟩ hR hctx hret hc
      hAF hT
  | decl c s0 sv sl dt fc =>
    exact hD p ws m F genv f fn l s1 hS μ x xc _ lkc r fr st s y' l' ⟨c, s0, sv, sl, dt, fc, rfl⟩ hR hctx
      hret hc hAF hT

end Chain

end Equiv.Whole.ArgvStrEq.ChainRet
