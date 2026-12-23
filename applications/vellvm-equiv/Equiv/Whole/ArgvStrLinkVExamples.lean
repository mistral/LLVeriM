import Equiv.Whole.ArgvStrLinkV
import Equiv.Whole.ArgvStrLockExamples
import Equiv.Whole.RunHypF6Mainargs
import Equiv.Whole.MemPtrsEntryF6Examples
import Equiv.Ops.InitModuleNoOom

/-!
# Rule 6 for `ArgvStrLinkV`

`strLinkV_of_chain` is an implication between named statements (`ChainStmt` and
`MallocCallSiteStmt` to `StrLinkVStmt`; `strLinkV_of_chain_env` also takes `StrAccEnvStmt`). These examples check that its setting is met by a real
program, that its conclusion is not a consequence of the shapes alone, and that the two equalities
`MallocCallSiteStmt` carries are needed by the `malloc` transfer.

**Instances**

* `strCtx_mainargs`, `chainSetting_mainargs`: `StrCtx mainargsP mainargsM 0 fn l s1` at the **real**
  oracle `oracleOf6 mainargsP mainargsM "todo"` (`InF6`, `CorrP`, `RunHypF6` from
  `RunHypF6Mainargs.runHypF6_mainargs`, `mainIdx`, `@main : i32 (i32, ptr)`, and `initModule`'s run
  from `InitModuleNoOom.initModule_ret`), and `chainSetting_of_ctx` turns it into `ChainSetting`.
  So the binders of `ChainStmt`, `StrAccEnvStmt`, `MallocCallSiteStmt` and `StrLinkVStmt` are met by
  a corpus program. `ArgvStrSimAsmExamples.strCtx_mainargs` proves the same fact in its own namespace.
* `strLockV_mainargs_reach`: `StrLinkVStmt`'s conclusion at that `StrCtx`, at every `ReachL`
  configuration of `mainargs.ll`'s `"todo"` run. `mainargs.ll` has no instruction and no
  declaration, so every field is vacuous there (`strLockV_mainargs`, at any oracle).
* `strLockV_store`: a reached **access head** where the conclusion is not vacuous. One step into
  the `"todo"` run of `argc_store.ll` (F6 by its text; stand-in oracle `LockEx.oG` of
  `oracleOf6`'s shape), the head is `store i32 %argc, ptr @g`, and `StrLockV` holds there
  (`LockEx.lockFacts_store`, a closed list of the run's configurations).

**Mutations**

* `not_strLockV_argvstore`: **F3 fails** at a reached configuration of `argc_argvstore.ll`
  (outside F6: a store through `argv[0]` into the string block, `LockEx.not_strAcc_argvstore`), so
  `StrLockV` is no consequence of the configuration's shape; the premises (`StrCtx`, through
  `ChainStmt`'s `InF6`) are what exclude it.
* `placeAt_occupied_matters`: **the occupied equality is needed** by the `malloc` transfer
  (`placeAt_congr_occupied`): the same answer `16` is `PlaceAt` over `argc_argvstore.ll`'s initial
  memory and not over `argc_store.ll`'s, whose occupied ranges differ (`@g`'s 4 bytes at 16).
* `placeAt_tick_matters`: **the tick equality is needed**: over the same memory, the answers at two
  ticks of one oracle differ in `PlaceAt` (`64`, and `argvLow`, which is never `PlaceAt`,
  `LockEx.not_placeAt_high`).

The concrete facts are kernel evaluations (`decide +kernel`). Nothing here is assumed by a proof.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrLinkVExamples

open Equiv.Whole.ExamplesRunF1 (mainargsM mainargsP corrP_mainargs)
open Equiv.Whole.MemPtrsEntryF6Examples (inF6_mainargs)
open Equiv.Whole.RunHypF6Mainargs (runHypF6_mainargs)
open Equiv.Whole.ArgvStrEq
open Equiv.Whole.ArgvStrEq.LockEx (gM oG s1G wM oW s1W storeGlobB)
open Equiv.Whole (ReachL)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.F6 (oracleOf6 argvLow)

/-! ## The setting at `mainargs.ll` -/

theorem mainIdx_mainargs : Equiv.Whole.mainIdx mainargsM = some 0 := by decide +kernel

theorem fn_mainargs : ∃ fn, mainargsM.funcs[0]? = some fn ∧
    fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ := by
  have h : (mainargsM.funcs[0]?.map (·.ty)) = some ⟨[.int 32, .ptr], .int 32, false⟩ := by
    decide +kernel
  revert h
  cases mainargsM.funcs[0]? with
  | none => intro h; cases h
  | some fn => intro h; exact ⟨fn, rfl, Option.some.inj h⟩

/-- `initModule mainargsM` returns at every oracle. -/
theorem init_mainargs_any (o : Orc) :
    ∃ s1, (letI : Who := Who.main; (IR.initModule mainargsM : M Unit)).run o St.init =
      .ret [] (.ok (), s1) :=
  have hg : mainargsM.globals.toList = [] := by decide +kernel
  Equiv.Ops.InitModuleNoOom.initModule_ret (by decide +kernel) (by simp [hg]) (by simp [hg])
    (by simp [hg]) (by decide +kernel) o

/-- **`StrCtx` at `mainargs.ll`**, at the real oracle `oracleOf6 mainargsP mainargsM "todo"`. -/
theorem strCtx_mainargs : ∃ fn l s1, StrCtx mainargsP mainargsM 0 fn l s1 := by
  obtain ⟨fn, hf, hty⟩ := fn_mainargs
  obtain ⟨s1, hi⟩ := init_mainargs_any (oracleOf6 mainargsP mainargsM "todo")
  exact ⟨fn, [], s1, inF6_mainargs, corrP_mainargs, runHypF6_mainargs, mainIdx_mainargs, hf, hty, hi⟩

/-- **`ChainSetting` at `mainargs.ll`** (`chainSetting_of_ctx`): the setting `ChainStmt` quantifies
over, and that `strLinkV_of_chain` instantiates, is met by a corpus program. -/
theorem chainSetting_mainargs : ∃ fn l s1 ws F genv,
    ChainSetting mainargsP ws mainargsM F genv 0 fn l s1 := by
  obtain ⟨fn, l, s1, hS⟩ := strCtx_mainargs
  obtain ⟨ws, F, genv, h⟩ := chainSetting_of_ctx hS
  exact ⟨fn, l, s1, ws, F, genv, h⟩

/-! ## The conclusion at `mainargs.ll` (vacuous fields) -/

theorem decls_mainargs : mainargsM.decls = #[] := by decide +kernel

theorem insts_mainargs : ∀ fn ∈ mainargsM.funcs.toList, ∀ b ∈ fn.blocks.toList, b.insts = [] := by
  decide +kernel

/-- `mainargs.ll`'s one block has no instruction, so no frame has a head. -/
theorem headInst_mainargs (fr : FnFrame) : headInst mainargsM fr = none := by
  cases h : headInst mainargsM fr with
  | none => rfl
  | some i =>
    exfalso
    unfold headInst at h
    cases hf : mainargsM.funcs[fr.fn]? with
    | none => simp [hf] at h
    | some fn =>
      cases hb : fn.blocks[fr.blk]? with
      | none => simp [hf, hb] at h
      | some b =>
        have hfm : fn ∈ mainargsM.funcs.toList := by
          rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hf
        have hbm : b ∈ fn.blocks.toList := by
          rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hb
        simp [hf, hb, insts_mainargs fn hfm b hbm] at h

/-- `StrLockV` at every configuration of `mainargs.ll`, at any oracle and string block: all four
fields are vacuous (no head, no declaration). -/
theorem strLockV_mainargs (o : Orc) (sb : BlockId) (x : MCfg) : StrLockV mainargsM o sb x := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro fr st i _ hi; rw [headInst_mainargs] at hi; cases hi
  · intro e st dc _ _ hdc; simp [decls_mainargs] at hdc
  · intro fr st t cw count al sd _ hi; rw [headInst_mainargs] at hi; cases hi
  · intro e st dc k _ _ _ hdc; simp [decls_mainargs] at hdc

/-- **`StrLinkVStmt`'s conclusion at `strCtx_mainargs`**: at every `ReachL` configuration of the
`"todo"` run of `mainargs.ll` at the real oracle. -/
theorem strLockV_mainargs_reach : ∃ fn l s1, StrCtx mainargsP mainargsM 0 fn l s1 ∧
    ∀ x, ReachL mainargsM 0 (argcArgsL "todo") (oracleOf6 mainargsP mainargsM "todo") x →
      StrLockV mainargsM (oracleOf6 mainargsP mainargsM "todo") s1.mem.blocks.size x := by
  obtain ⟨fn, l, s1, hS⟩ := strCtx_mainargs
  exact ⟨fn, l, s1, hS, fun x _ => strLockV_mainargs _ _ x⟩

/-! ## A reached access head -/

/-- **`StrLockV` at a reached access head**: one step into the `"todo"` run of `argc_store.ll`
(stand-in oracle `oG`), the head is a store to a global, and `StrLockV` holds there. -/
theorem strLockV_store : ∃ x, ReachL gM 0 (argcArgsL "todo") oG x ∧ storeGlobB gM x = true ∧
    StrLockV gM oG s1G.mem.blocks.size x := by
  obtain ⟨x, -, -, -, -, hx, -, -, -, -, -, hst, -⟩ := LockEx.stepStr_store
  exact ⟨x, hx, hst, (LockEx.lockFacts_store x hx).v⟩

/-! ## Mutations -/

/-- **F3 fails outside F6**: at a reached configuration of `argc_argvstore.ll`, `StrLockV` fails. -/
theorem not_strLockV_argvstore : ∃ x, ReachL wM 0 (argcArgsL "todo") oW x ∧
    ¬ StrLockV wM oW s1W.mem.blocks.size x := by
  obtain ⟨x, -, hx, -, -, hA, -⟩ := LockEx.not_strAcc_argvstore
  exact ⟨x, hx, fun h => hA h.acc⟩

/-- **The occupied equality matters** for `placeAt_congr_occupied`: the answer `16` (size 4,
`malloc`'s alignment 16) is `PlaceAt` over `s1W.mem` and not over `s1G.mem`, whose occupied ranges
differ. -/
theorem placeAt_occupied_matters : s1W.mem.occupied ≠ s1G.mem.occupied ∧
    PlaceAt s1W.mem 4 16 16 ∧ ¬ PlaceAt s1G.mem 4 16 16 := by
  refine ⟨by decide +kernel, ?_, ?_⟩ <;> unfold PlaceAt <;> decide +kernel

/-- An oracle whose answer moves with the tick: `64` at tick 0, `argvLow` after. -/
def oT : Orc := ⟨fun n => if n = 0 then 64 else argvLow, fun _ => 0⟩

/-- **The tick equality matters**: over one memory, the answers of `oT` at ticks 0 and 1 differ
in `PlaceAt` (the second is `argvLow`, `LockEx.not_placeAt_high`). -/
theorem placeAt_tick_matters :
    PlaceAt s1W.mem 4 16 (oT.int 0) ∧ ¬ PlaceAt s1W.mem 4 16 (oT.int 1) := by
  refine ⟨by unfold PlaceAt; decide +kernel, ?_⟩
  exact LockEx.not_placeAt_high _ (Nat.le_add_right _ _)

end Equiv.Whole.ArgvStrLinkVExamples
