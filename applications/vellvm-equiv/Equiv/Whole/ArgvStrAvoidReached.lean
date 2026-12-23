import Equiv.Whole.ArgvStrAvoidAssembly
import Equiv.Whole.ArgvStrShape
import Equiv.Whole.ArgvStrAvoidAssemblyExamples
import Equiv.Whole.ArgvStrAvoidStartExamples
import Equiv.Whole.RunHypF6Mainargs
import Equiv.Ops.InitModuleNoOom

/-!
# The reached instance of the assembled L side

`ArgvStrAvoidAssembly.strLinkL_of_open (hLow : StrLowStmt) (hSh : StrShapeStmt) : StrLinkLStmt`
instantiated at `mainargs.ll` (`stage0/fidelity/mainargs.ll`, `i32 @main(i32 %argc, ptr %argv)
{ ret i32 %argc }`) at the **real** oracle `oracleOf6 mainargsP mainargsM "todo"`, in a real
`StrCtx` and a real `AvCtx`. `ArgvStrAvoidAssemblyExamples` checks the same conclusion at the
stand-in `ArgvStrSimExamples.oM`; this file is the instance at `oracleOf6` itself.

**What is discharged, and how**
* `strCtx_mainargs`: `StrCtx mainargsP mainargsM 0 fn l s1` at `oracleOf6`: `InF6`
  (`MemPtrsEntryF6Examples.inF6_mainargs`), `CorrP` (`ExamplesRunF1.corrP_mainargs`), `RunHypF6`
  (`RunHypF6Mainargs.runHypF6_mainargs`, carried from main), `mainIdx` and the type
  (`ArgvStrAvoidStartExamples`), and the `initModule` run (`InitModuleNoOom.initModule_ret`, which
  returns at every oracle: `mainargs.ll` has no global).
* `strLockV_mainargs`: the Vellvm half `StrLockV` (F3 `StrAcc`, F4 `StrPlace`) at **every**
  configuration, oracle and string block. `mainargs.ll`'s only block has no instruction, so no head
  is an access or an `alloca` (`headInst_none`), and the module declares no function, so no
  environment frame is `free`, `puts` or `malloc` (`strLockV_of_quiet`). So `StrLinkLStmt`'s
  premise and `AvCtx`'s `StrLockV` clause hold here with no hypothesis.
* `StrShape` is `ArgvStrShape.strShape_reach`.
* `StrLowStmt` (F5) **stays a named hypothesis** (`hLow`), as `strLinkL_of_open` takes it.

**Instances**
* `avCtx_mainargs hLow`: `AvCtx mainargsM 0 (oracleOf6 mainargsP mainargsM "todo") sb` at
  `sb = s1.mem.blocks.size`, in the `StrCtx` above.
* `strLinkL_mainargs hLow`: `strLinkL_of_open hLow strShape_reach`'s conclusion there:
  `StrLockL mainargsM sb x` at every `ReachL` configuration `x` of the `"todo"` run at `oracleOf6`,
  together with the induction invariant `StrAvAt mainargsM sb x` (`strAvAt_reach` from the proved
  cases, the same ones `strLinkL_of_open` passes).
* `reach_mainargs`: that run reaches a configuration (`mainSetupL_ret`, at every oracle), so the
  conclusion is not about an empty set.

**Mutations**
* `not_quiet_argvstore`, `not_strLockV_argvstore`: on `argc_argvstore.ll` (outside F6: it loads
  `argv[0]` and stores through it), the check behind `strLockV_mainargs` rejects the module, and
  `StrLockV` fails at a reached configuration (three steps in, at the `store`, the address is in the
  string block), at the stand-in oracle `LockEx.oW` with `oracleOf6`'s shape. Two steps in, `StrLockL`
  fails too (`ArgvStrAvoidAssemblyExamples.not_strRegs_argvload`), so neither half holds off F6.
* `not_strLow_zero`: F5 depends on the oracle's `argv` answers: at `Orc.zero` (what `oracleOf6` is
  when `p` has no entry, `F6Oracle.oracleOf6_none`), `StrLow` fails at the start of `mainargs.ll`'s
  run, while at `oM` (answers `argvLow`, `argvLow + 2^33`) it holds at every reached configuration
  (`ArgvStrAvoidAssemblyExamples.avAt_mainargs`). So `hLow` is not true of every oracle: it needs
  `oracleOf6`'s entry, which is why it stays a named hypothesis here.

Everything here depends on `propext`, `Classical.choice` and `Quot.sound` only.
-/

set_option autoImplicit false

open LLVM2Lean FVM LLVM2Lean.IR

namespace Equiv.Whole.ArgvStrAvoidReached

open Equiv.Whole.ExamplesRunF1 (mainargsM mainargsP corrP_mainargs)
open Equiv.Whole.MemPtrsEntryF6Examples (inF6_mainargs)
open Equiv.Whole.ArgvStrAvoidStartExamples (mainIdx_mainargs fn_mainargs)
open Equiv.Whole.RunHypF6Mainargs (runHypF6_mainargs)
open Equiv.Whole.ArgvStrEq
open Equiv.Whole (ReachL mainSetupG)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.F6 (oracleOf6)

/-! ## `StrLockV` on a module with no access, no `alloca` and no declaration -/

/-- Every block of every function of `m` is empty of instructions. -/
def noInstsB (m : Module) : Bool :=
  m.funcs.toList.all fun fn => fn.blocks.toList.all fun b => b.insts.isEmpty

/-- In a module whose blocks have no instruction, no function frame is at an instruction. -/
theorem headInst_none {m : Module} (h : noInstsB m = true) (fr : FnFrame) : headInst m fr = none := by
  unfold headInst
  cases hf : m.funcs[fr.fn]? with
  | none => rfl
  | some fn =>
    cases hb : fn.blocks[fr.blk]? with
    | none => simp [hb]
    | some b =>
      have hfm : fn ∈ m.funcs.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hf)
      have hbm : b ∈ fn.blocks.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb)
      have h1 := List.all_eq_true.mp h fn hfm
      have h2 := List.all_eq_true.mp h1 b hbm
      have he : b.insts = [] := List.isEmpty_iff.mp h2
      simp [hb, he]

/-- **A quiet module**: its blocks have no instruction and it declares no function. -/
def quietB (m : Module) : Bool := noInstsB m && m.decls.size == 0

/-- **`StrLockV` holds everywhere on a quiet module**: no head is an access or an `alloca`, and no
environment frame has a declaration, so both fields hold vacuously, at every oracle, string block
and configuration. -/
theorem strLockV_of_quiet {m : Module} (h : quietB m = true) (o : Orc) (sb : BlockId) (x : MCfg) :
    StrLockV m o sb x := by
  unfold quietB at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hI, hD⟩ := h
  have hd : ∀ i, m.decls[i]? = none := fun i => Array.getElem?_eq_none (by omega)
  refine ⟨⟨fun fr _ i _ hi => ?_, fun e _ dc _ _ hdc => ?_⟩, ⟨fun fr _ _ _ _ _ _ _ hi => ?_,
    fun e _ dc _ _ _ _ hdc => ?_⟩⟩
  · rw [headInst_none hI fr] at hi; cases hi
  · rw [hd] at hdc; cases hdc
  · rw [headInst_none hI fr] at hi; cases hi
  · rw [hd] at hdc; cases hdc

theorem quiet_mainargs : quietB mainargsM = true := by decide +kernel

/-- **F3 and F4 on `mainargs.ll`**, at every oracle, string block and configuration. -/
theorem strLockV_mainargs (o : Orc) (sb : BlockId) (x : MCfg) : StrLockV mainargsM o sb x :=
  strLockV_of_quiet quiet_mainargs o sb x

/-! ## The setting at `oracleOf6` -/

/-- `initModule mainargsM` returns at every oracle. -/
theorem init_mainargs_any (o : Orc) :
    ∃ s1, (letI : Who := Who.main; (IR.initModule mainargsM : M Unit)).run o St.init =
      .ret [] (.ok (), s1) :=
  have hg : mainargsM.globals.toList = [] := by decide +kernel
  Equiv.Ops.InitModuleNoOom.initModule_ret (by decide +kernel) (by simp [hg]) (by simp [hg])
    (by simp [hg]) (by decide +kernel) o

/-- **`StrCtx` at `mainargs.ll`** at the real oracle `oracleOf6 mainargsP mainargsM "todo"`. -/
theorem strCtx_mainargs : ∃ fn l s1, StrCtx mainargsP mainargsM 0 fn l s1 := by
  obtain ⟨fn, hf, hty⟩ := fn_mainargs
  obtain ⟨s1, hi⟩ := init_mainargs_any (oracleOf6 mainargsP mainargsM "todo")
  exact ⟨fn, [], s1, inF6_mainargs, corrP_mainargs, runHypF6_mainargs, mainIdx_mainargs, hf, hty, hi⟩

/-- **A real `AvCtx`** at `mainargs.ll`, at `oracleOf6` and `initModule`'s block count, from F5
(`hLow`) alone: `StrLockV` is `strLockV_mainargs` and `StrShape` is `strShape_reach`. -/
theorem avCtx_mainargs (hLow : StrLowStmt) :
    ∃ fn l s1, StrCtx mainargsP mainargsM 0 fn l s1 ∧
      AvCtx mainargsM 0 (oracleOf6 mainargsP mainargsM "todo") s1.mem.blocks.size := by
  obtain ⟨fn, l, s1, hc⟩ := strCtx_mainargs
  exact ⟨fn, l, s1, hc, mainargsP, fn, l, s1, hc, rfl, rfl, fun y hy =>
    ⟨strLockV_mainargs _ _ _, strShape_reach _ _ _ _ _ _ hc y hy,
      hLow _ _ _ _ _ _ hc (fun z _ => strLockV_mainargs _ _ _) y hy⟩⟩

/-! ## The instance -/

/-- **`strLinkL_of_open`'s conclusion at `mainargs.ll` and `oracleOf6`**, from
F5 (`hLow`): in the real `StrCtx`, at every `ReachL` configuration of the `"todo"` run at
`oracleOf6 mainargsP mainargsM "todo"`, `StrLockL` (through `strLinkL_of_open hLow strShape_reach`,
its `StrLockV` premise discharged by `strLockV_mainargs`) and the invariant `StrAvAt` (through
`strAvAt_reach` from the proved cases in the real `AvCtx`). -/
theorem strLinkL_mainargs (hLow : StrLowStmt) :
    ∃ fn l s1, StrCtx mainargsP mainargsM 0 fn l s1 ∧
      AvCtx mainargsM 0 (oracleOf6 mainargsP mainargsM "todo") s1.mem.blocks.size ∧
      ∀ x, ReachL mainargsM 0 (argcArgsL "todo") (oracleOf6 mainargsP mainargsM "todo") x →
        StrLockL mainargsM s1.mem.blocks.size x ∧ StrAvAt mainargsM s1.mem.blocks.size x := by
  obtain ⟨fn, l, s1, hc, hA⟩ := avCtx_mainargs hLow
  refine ⟨fn, l, s1, hc, hA, fun x hx => ⟨?_, ?_⟩⟩
  · exact strLinkL_of_open hLow strShape_reach _ _ _ _ _ _ hc (fun y _ => strLockV_mainargs _ _ _) x hx
  · exact strAvAt_reach startCase
      (stepAt_all initCase (fnStepAt_of callCase allocaCase loadCase storeCase opCase termCase)
        envStepCase (fnResumeCase_of resumeShape) envResumeCase) hA hx

/-- **The run is not empty**: `mainargs.ll`'s `"todo"` set-up returns at `oracleOf6` (at every
oracle: `InitModuleNoOom.mainSetupL_ret`), so `strLinkL_mainargs` speaks of a reached
configuration. -/
theorem reach_mainargs :
    ∃ x, ReachL mainargsM 0 (argcArgsL "todo") (oracleOf6 mainargsP mainargsM "todo") x := by
  have hg : mainargsM.globals.toList = [] := by decide +kernel
  obtain ⟨pl, s, h⟩ := Equiv.Ops.InitModuleNoOom.mainSetupL_ret (m := mainargsM) 0 "todo"
    (by decide +kernel) (by intro g hgm; rw [hg] at hgm; cases hgm)
    (by intro g hgm; rw [hg] at hgm; cases hgm) (by intro g hgm; rw [hg] at hgm; cases hgm)
    (by simp only [Equiv.Ops.InitModuleNoOom.gsum, hg]; decide +kernel) (oracleOf6 mainargsP mainargsM "todo")
  exact ⟨_, .start h⟩

/-! ## Mutations -/

open Equiv.Whole.ArgvStrEq.LockEx (wM oW at? reach_at accFailB not_strAcc_of start? reach_start)
open Equiv.Whole.F6 (argvLow)

/-- **Mutation, the quiet check**: `argc_argvstore.ll` (outside F6: a `load` of `argv[0]` and a
`store` through it) is not quiet, so `strLockV_of_quiet` does not apply to it. -/
theorem not_quiet_argvstore : quietB wM = false := by decide +kernel

/-- **Mutation, F3 off F6**: three steps into `argc_argvstore.ll`'s `"todo"` run (at `LockEx.oW`,
`oracleOf6`'s shape), the head is `store i8 65, ptr %p` with `%p` in the string block `sb = 3`
(`s1W.mem.blocks.size`): `StrLockV` fails there. -/
theorem not_strLockV_argvstore :
    ∃ x, ReachL wM 0 (argcArgsL "todo") oW x ∧ ¬ StrLockV wM oW 3 x := by
  have h : (match at? wM "todo" oW 3 with
      | some x => accFailB wM oW 3 x
      | none => false) = true := by decide +kernel
  split at h
  · rename_i x hx
    exact ⟨x, reach_at hx, fun hV => not_strAcc_of h hV.acc⟩
  · cases h

/-- **Mutation, F5 needs the oracle's `argv` answers**: at `Orc.zero`, `mainargs.ll`'s `"todo"`
set-up returns, and `StrLow` fails at the start at the string block `3` (the block count after
`initModule`, as at `oM`): the string is not at `argvLow`. -/
theorem not_strLow_zero :
    ∃ x, ReachL mainargsM 0 (argcArgsL "todo") Orc.zero x ∧ ¬ StrLow 3 x.2.mem := by
  have h : (match start? mainargsM "todo" Orc.zero with
      | some x => match x.2.mem.meta? 3 with
        | some k => k.addr.toNat != argvLow
        | none => true
      | none => false) = true := by decide +kernel
  split at h
  · rename_i x hx
    refine ⟨x, reach_start hx, fun hL => ?_⟩
    obtain ⟨k, hk, ha⟩ := hL.sbAddr
    rw [hk] at h
    simp [ha] at h
  · cases h

end Equiv.Whole.ArgvStrAvoidReached
