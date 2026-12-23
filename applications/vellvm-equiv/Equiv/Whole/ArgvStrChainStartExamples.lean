import Equiv.Whole.ArgvStrChainStart
import Equiv.Whole.RelF1ArgcExamples
import Equiv.Whole.MemPtrsEntryF6Examples
import Equiv.Whole.MemF6InitArgvHighExamples

/-!
# Rule 6 for ChainStep case 1

On the corpus program `mainargs.ll` (`stage0/fidelity/mainargs.ll`, `i32 @main(i32 %argc, ptr %argv)`,
`ret i32 %argc`; in F6 by `MemPtrsEntryF6Examples.inF6_mainargs`, `CorrP` by
`ExamplesRunF1.corrP_mainargs`):

* **Instance** `chainStart_mainargs`: under `RunHypF6 mainargsP`, `initModule` and the `"todo"`
  set-up both return at `oracleOf6`, `ChainCtx` holds at the returned start state at `initModule`'s
  block count (the `sb` of `ChainStart`'s conclusion), and Vellvm's entry is reached (`Reach6`). The
  set-up's return and `ChainCtx` are the parts of `ChainStart` that do not go through the opaque
  `CallF6`. `RunHypF6 mainargsP` is a premise here; it is discharged by
  `RunHypF6Mainargs.runHypF6_mainargs`.
* **Mutation** `not_chainCtx_mainargs_succ`: at the same map, `ChainCtx` fails one block above
  `initModule`'s count (that block holds `argv`'s array, id 1). So the `sb` of the conclusion is
  pinned, not free.
* **Mutation, oracle** (existing): `MemF6InitArgvHighExamples.not_argvBlocksHigh_mainargs_low`. With
  `argv`'s two reads answered low, the set-up still returns but `ArgvBlocksHigh` fails. The placement
  of id 2 at `sb` goes through `ext6Argc_high`, whose `ArgvHigh` needs `oracleOf6`'s `argv` answers.

`#print axioms`: propext, Classical.choice, Quot.sound.
-/

namespace Equiv.Whole.ArgvStrChainStartExamples

open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Whole.ExamplesRunF1 (mainargsP mainargsM corrP_mainargs)
open Equiv.Whole.ArgvStrEq
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole (mainSetupG mainIdx)

set_option autoImplicit false

theorem mainIdx_mainargs : mainIdx mainargsM = some 0 := by decide +kernel

theorem argcFn_ty : Equiv.Whole.RelF1ArgcExamples.argcFn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ := by
  decide +kernel

/-- **Instance**: the start of `mainargs.ll`'s `"todo"` run is reached and `ChainCtx` holds at
`initModule`'s block count. -/
theorem chainStart_mainargs (hrun : Equiv.Whole.F6.RunHypF6 mainargsP) :
    ∃ (ws : List Equiv.Corr.FnWit) (s1 : St) (pl : Ptr) (s : St) (μ0 : Equiv.Bridge.MemMap)
      (x0 : Equiv.Whole.RunHypF3.VPos),
      (letI : Who := Who.main; (IR.initModule mainargsM : M Unit)).run
        (Equiv.Whole.F6.oracleOf6 mainargsP mainargsM "todo") St.init = .ret [] (.ok (), s1) ∧
      (mainSetupG mainargsM 0 (argcArgsL "todo")).run
        (Equiv.Whole.F6.oracleOf6 mainargsP mainargsM "todo") St.init =
        .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s) ∧
      ChainCtx mainargsP ws mainargsM μ0 s1.mem.blocks.size ∧
      Equiv.Whole.F6.Reach6 mainargsP (F6EntryF0.F0 mainargsP) x0 := by
  obtain ⟨ws, hcw⟩ := corrP_mainargs.1
  obtain ⟨s1, pl, s, μ0, x0, h⟩ := chainStart_reached mainargsP mainargsM
    Equiv.Whole.MemPtrsEntryF6Examples.inF6_mainargs corrP_mainargs hrun hcw mainIdx_mainargs
    Equiv.Whole.RelF1ArgcExamples.argcFn_get argcFn_ty
  exact ⟨ws, s1, pl, s, μ0, x0, h⟩

/-- **Mutation**: one block above `initModule`'s count, `ChainCtx` fails at the instance's map. -/
theorem not_chainCtx_mainargs_succ (hrun : Equiv.Whole.F6.RunHypF6 mainargsP) :
    ∃ (ws : List Equiv.Corr.FnWit) (s1 : St) (μ0 : Equiv.Bridge.MemMap),
      ChainCtx mainargsP ws mainargsM μ0 s1.mem.blocks.size ∧
      ¬ ChainCtx mainargsP ws mainargsM μ0 (s1.mem.blocks.size + 1) := by
  obtain ⟨ws, s1, -, -, μ0, -, -, -, h, -⟩ := chainStart_mainargs hrun
  exact ⟨ws, s1, μ0, h, fun h' => Nat.ne_of_lt (Nat.lt_succ_self _) (chainCtx_sb_unique h h')⟩

end Equiv.Whole.ArgvStrChainStartExamples
