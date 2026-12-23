import Equiv.Whole.ArgvStrChainStartCall
import Equiv.Whole.ArgvStrChainCallStep
import Equiv.Whole.ArgvStrChainTerm
import Equiv.Whole.ArgvStrChainCaller
import Equiv.Whole.ArgvStrLowStartReached
import Equiv.Whole.ArgvStrAvoidReached
import Equiv.Whole.ArgvStrAccessFreeAsmExamples

/-!
# Rule 6 for the premise-free case 1 (`chainStart`)

On the corpus program `mainargs.ll` (`define i32 @main(i32 %argc, ptr %argv) { ret i32 %argc }`),
at the real oracle `oracleOf6 mainargsP mainargsM "todo"` and with no premise (`RunHypF6 mainargsP`
is `RunHypF6Mainargs.runHypF6_mainargs`):

* **Instance (reached `ChainF6` at the start)** `chainF6_start_mainargs`: `ChainSetting` holds
  (`chainSetting_of_strCtx` at `StartReached.strCtx_mainargs`), the `"todo"` set-up returns
  `main(1, pl)` at `s`, and `ChainF6` holds at `(.call c rootStack, s)` by `chainStart`.
* **Successor, case 4 then case 3** `chainStep3_at_mainargs`: the start call steps
  (`machineT_init_fn`, its side conditions read off `CallF6`'s `.fn` arm) to `@main`'s block-0 frame
  `y1`, which is reached, `ChainF6` (`chainStep4_enter`, case 4's entry arm), on the fast path
  (`AsmExamples.accessFree_mainargs`) and in `ChainCase3` (`@main` has no instruction,
  `ArgvStrAvoidReached.headInst_none`). So `ChainStep3` (`chainStep3_of_stackMove stackMove_todo`)
  applies at `y1`: every continuing step from `y1` is `ChainF6`. Case 2 has no reached instance on
  `mainargs.ll` (no instruction, so `ChainCase2` never holds; `not_chainCase2_mainargs`).
* **Mutations**:
  - `not_chainCtx_start_succ`: at the instance's map, `ChainCtx` fails one block above `initModule`'s
    count, so the string block `sb` of the conclusion is pinned.
  - `not_callF6_start_decl`: at the instance's `μ`/`x`, the start call is not `CallF6` at a
    `.decl` link (the `.fn` arm needs `LinkSeg lk`, `False` at `.decl`), so the link `.base` that
    `chainStart` chooses is load-bearing.
-/

namespace Equiv.Whole.ArgvStrChainStartCallExamples

open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Whole.ExamplesRunF1 (mainargsP mainargsM corrP_mainargs)
open Equiv.Whole.ArgvStrEq
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole (mainSetupG ReachL)
open Equiv.Whole.F6 (oracleOf6)

open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- `@main`'s blocks have no instruction. -/
theorem noInsts_mainargs : ArgvStrAvoidReached.noInstsB mainargsM = true := by decide +kernel

/-- **Instance**: a reached `ChainF6` at `mainargs.ll`'s start configuration, at `oracleOf6`. -/
theorem chainF6_start_mainargs :
    ∃ (ws : List Equiv.Corr.FnWit) (F : Vellvm.Utils.IntMaps.IntMap
        Vellvm.Semantics.Denotation.function_denotation)
      (genv : Vellvm.Syntax.RawIdMaps.rmap Vellvm.Semantics.DynamicValues.dvalue)
      (fn : Func) (s1 : St) (pl : Ptr) (s : St),
      ChainSetting mainargsP ws mainargsM F genv 0 fn [] s1 ∧
      (mainSetupG mainargsM 0 (argcArgsL "todo")).run (oracleOf6 mainargsP mainargsM "todo")
        St.init = .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s) ∧
      ReachL mainargsM 0 (argcArgsL "todo") (oracleOf6 mainargsP mainargsM "todo")
        (.call ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩ rootStack, s) ∧
      ChainF6 mainargsP ws mainargsM F genv (oracleOf6 mainargsP mainargsM "todo")
        s1.mem.blocks.size (.call ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩ rootStack, s) := by
  obtain ⟨ws, hcw⟩ := corrP_mainargs.1
  obtain ⟨fn, s1, hS⟩ := StartReached.strCtx_mainargs
  obtain ⟨F, genv, hSet⟩ := chainSetting_of_strCtx hS hcw
  obtain ⟨pl, s, hs⟩ := StartReached.setup_mainargs
  exact ⟨ws, F, genv, fn, s1, pl, s, hSet, hs, .start hs, chainStart _ _ _ _ _ _ _ _ _ hSet _ _ _ hs⟩

/-- **Successor (case 4, then case 3)**: the start call steps to a reached, `ChainF6`, fast-path
configuration `y1` in `ChainCase3`, at which `ChainStep3` applies: every continuing step from `y1`
is `ChainF6`. -/
theorem chainStep3_at_mainargs :
    ∃ (ws : List Equiv.Corr.FnWit) (F : Vellvm.Utils.IntMaps.IntMap
        Vellvm.Semantics.Denotation.function_denotation)
      (genv : Vellvm.Syntax.RawIdMaps.rmap Vellvm.Semantics.DynamicValues.dvalue)
      (s1 : St) (y0 y1 : MCfg),
      ReachL mainargsM 0 (argcArgsL "todo") (oracleOf6 mainargsP mainargsM "todo") y0 ∧
      machineT {} mainargsM (oracleOf6 mainargsP mainargsM "todo") y0 = .ret [] (.inl y1) ∧
      ReachL mainargsM 0 (argcArgsL "todo") (oracleOf6 mainargsP mainargsM "todo") y1 ∧
      ChainF6 mainargsP ws mainargsM F genv (oracleOf6 mainargsP mainargsM "todo")
        s1.mem.blocks.size y1 ∧
      y1.2.accessFree = true ∧ ChainCase3 mainargsM y1 ∧
      ∀ (y2 : MCfg) (l2 : List Event),
        machineT {} mainargsM (oracleOf6 mainargsP mainargsM "todo") y1 = .ret l2 (.inl y2) →
        ChainF6 mainargsP ws mainargsM F genv (oracleOf6 mainargsP mainargsM "todo")
          s1.mem.blocks.size y2 := by
  obtain ⟨ws, F, genv, fn, s1, pl, s, hSet, -, hR0, hC0⟩ := chainF6_start_mainargs
  obtain ⟨μ, x, lk, hCtx, hCall, hSt⟩ := hC0
  obtain ⟨-, fng, hg, hok, hrn, hA, hnr, -⟩ := (callF6_fn_iff rfl).1 hCall
  have hstep := machineT_init_fn (o := oracleOf6 mainargsP mainargsM "todo") (st := rootStack) (tys := []) hg hok
    hrn hA hnr
  have hR1 := ReachL.step hR0 hstep
  have hC1 := chainStep4_enter hCtx hCall hSt rfl hstep
  have hK : ChainCase3 mainargsM (.exec (.fn (runFr 0 0 0 [.int 32 (.val 1), .ptr (.val pl)].toArray))
      rootStack, (haveI : Who := Who.main; enterSt {} 0 (fng.attrs.meet {}) s)) := ⟨_, _, rfl, ArgvStrAvoidReached.headInst_none noInsts_mainargs _⟩
  have hAF := (AsmExamples.accessFree_mainargs _ _ hR1).2
  exact ⟨ws, F, genv, s1, _, _, hR0, hstep, hR1, hC1, hAF, hK, fun y2 l2 h2 =>
    chainStep3_of_stackMove stackMove_todo _ _ _ _ _ _ _ _ _ hSet _ _ _ hR1 hC1 hAF hK h2⟩

/-- `ChainCase2` never holds on `mainargs.ll` (no instruction): case 2's reached instance is on
another program. -/
theorem not_chainCase2_mainargs (y : MCfg) : ¬ ChainCase2 mainargsM y := by
  rintro ⟨fr, st, i, -, hh, -⟩
  rw [ArgvStrAvoidReached.headInst_none noInsts_mainargs] at hh
  cases hh

/-- **Mutation**: at the instance's map, `ChainCtx` fails one block above `initModule`'s count. -/
theorem not_chainCtx_start_succ :
    ∃ (ws : List Equiv.Corr.FnWit) (s1 : St) (μ : Equiv.Bridge.MemMap),
      ChainCtx mainargsP ws mainargsM μ s1.mem.blocks.size ∧
      ¬ ChainCtx mainargsP ws mainargsM μ (s1.mem.blocks.size + 1) := by
  obtain ⟨ws, -, -, -, s1, -, -, -, -, -, μ, -, -, hCtx, -⟩ := chainF6_start_mainargs
  exact ⟨ws, s1, μ, hCtx, fun h' => Nat.ne_of_lt (Nat.lt_succ_self _) (chainCtx_sb_unique hCtx h')⟩

/-- **Mutation**: the start call is `CallF6` at the link `chainStart` chooses, and not at a `.decl`
link (the `.fn` arm's `LinkSeg` is `False` there). -/
theorem not_callF6_start_decl :
    ∃ (ws : List Equiv.Corr.FnWit) (F : Vellvm.Utils.IntMaps.IntMap
        Vellvm.Semantics.Denotation.function_denotation)
      (genv : Vellvm.Syntax.RawIdMaps.rmap Vellvm.Semantics.DynamicValues.dvalue)
      (μ : Equiv.Bridge.MemMap) (x : Equiv.Whole.RunHypF3.VPos) (lk : Link) (c : CallTarget) (s : St),
      CallF6 mainargsP ws mainargsM F genv (oracleOf6 mainargsP mainargsM "todo") μ x lk c s ∧
      ∀ c0 s0 sv sl dt fc,
        ¬ CallF6 mainargsP ws mainargsM F genv (oracleOf6 mainargsP mainargsM "todo") μ x
          (.decl c0 s0 sv sl dt fc) c s := by
  obtain ⟨ws, F, genv, -, -, pl, s, -, -, -, μ, x, lk, -, hCall, -⟩ := chainF6_start_mainargs
  refine ⟨ws, F, genv, μ, x, lk, _, s, hCall, fun c0 s0 sv sl dt fc h => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, cv, cl, hL, -⟩ := (callF6_fn_iff rfl).1 h
  exact hL

end Equiv.Whole.ArgvStrChainStartCallExamples
