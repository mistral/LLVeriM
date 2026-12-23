import Equiv.Whole.ArgvStrSimAsm
import Equiv.Whole.ArgvStrAvoidStartExamples
import Equiv.Whole.RunHypF6Mainargs
import Equiv.Ops.InitModuleNoOom

/-!
# Consistency check for `ArgvStrSimAsm` at `mainargs.ll`

The fold's theorems are implications; their rule-6 instances are the reached instances of the
pieces they compose (listed in `ArgvStrSimAsm`'s docstring). This file checks that the fold's
setting is not vacuous and that every premise discharged *inside* the fold holds there:

* `strCtx_mainargs`: `StrCtx mainargsP mainargsM 0 fn l s1` at the **real** oracle
  `oracleOf6 mainargsP mainargsM "todo"`, for `@main : i32 (i32, ptr)`: `InF6`, `CorrP`,
  `RunHypF6` (`RunHypF6Mainargs.runHypF6_mainargs`), `mainIdx`, the function type, and the
  `initModule` run (`InitModuleNoOom.initModule_ret`, for any oracle). So `StepStrOn`'s binders,
  which every binder of `stepStrSim_of_open` quantifies over, are met by a real program.
* `asm_pieces_mainargs`: in that context, the facts the fold proves for its bundles hold:
  `AllocaPlainM` (`allocaPlainM_of_corrP`), `0 < s1.mem.blocks.size` (`StrCtx.sb_pos`), and the
  two binders `stepStrSim_of_link` discharges, `AccessFreeStmt` (`accessFree_stmt`) and
  `CallResumeShapeStmt` (`callResumeShape_of_shape strShape_reach`), instantiated at `mainargs.ll`'s
  `"todo"` run, together with the shape half `strShape_reach` that `stepStrSim_of_rows` uses.
-/

set_option autoImplicit false

open LLVM2Lean FVM LLVM2Lean.IR

namespace Equiv.Whole.ArgvStrSimAsmExamples

open Equiv.Whole.ExamplesRunF1 (mainargsM mainargsP corrP_mainargs)
open Equiv.Whole.MemPtrsEntryF6Examples (inF6_mainargs)
open Equiv.Whole.ArgvStrAvoidStartExamples (mainIdx_mainargs fn_mainargs)
open Equiv.Whole.RunHypF6Mainargs (runHypF6_mainargs)
open Equiv.Whole.ArgvStrEq
open Equiv.Whole (ReachL)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.F6 (oracleOf6)
open Equiv.Whole.UBFreeOracleIndepB (FrameF4)

/-- `initModule mainargsM` returns at every oracle, in particular at `oracleOf6`. -/
theorem init_mainargs_any (o : Orc) :
    ∃ s1, (letI : Who := Who.main; (IR.initModule mainargsM : M Unit)).run o St.init =
      .ret [] (.ok (), s1) :=
  have hg : mainargsM.globals.toList = [] := by decide +kernel
  Equiv.Ops.InitModuleNoOom.initModule_ret (by decide +kernel) (by simp [hg]) (by simp [hg])
    (by simp [hg]) (by decide +kernel) o

/-- **`StrCtx` holds at `mainargs.ll`** at the real oracle: the fold's setting is not empty. -/
theorem strCtx_mainargs : ∃ fn l s1, StrCtx mainargsP mainargsM 0 fn l s1 := by
  obtain ⟨fn, hf, hty⟩ := fn_mainargs
  obtain ⟨s1, hi⟩ := init_mainargs_any (oracleOf6 mainargsP mainargsM "todo")
  exact ⟨fn, [], s1, inF6_mainargs, corrP_mainargs, runHypF6_mainargs, mainIdx_mainargs, hf, hty, hi⟩

/-- **The fold's internal premises at `mainargs.ll`**: in the `StrCtx` above, `AllocaPlainM`,
`0 < sb`, and, at every reached configuration of the `"todo"` run, `accessFree` (the
`AccessFreeStmt` binder `stepStrSim_of_link` discharges), `StrShape` (`strShape_reach`) and the
resume shape (`CallResumeShapeStmt`, via `callResumeShape_of_shape`). -/
theorem asm_pieces_mainargs : ∃ fn l s1, StrCtx mainargsP mainargsM 0 fn l s1 ∧
    AllocaPlainM mainargsM ∧ 0 < s1.mem.blocks.size ∧
    ∀ x, ReachL mainargsM 0 (argcArgsL "todo") (oracleOf6 mainargsP mainargsM "todo") x →
      x.2.accessFree = true ∧ StrShape mainargsM x ∧
      ∀ (r : Ret) (fr : FnFrame) (st : List CallFrame), x.1 = .ret r (.fn fr :: st) → FrameF4 fr := by
  obtain ⟨fn, l, s1, hc⟩ := strCtx_mainargs
  refine ⟨fn, l, s1, hc, allocaPlainM_of_corrP corrP_mainargs, hc.sb_pos, fun x hx =>
    ⟨accessFree_stmt _ _ _ _ _ _ hc x hx, strShape_reach _ _ _ _ _ _ hc x hx, ?_⟩⟩
  obtain ⟨hp, hcp, hR, hmi, hf, hty, hi⟩ := hc
  exact callResumeShape_of_shape strShape_reach _ _ _ _ hp hcp hR hmi hf hty _ _ hi x hx

end Equiv.Whole.ArgvStrSimAsmExamples
