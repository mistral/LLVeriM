import Equiv.Whole.ArgvStrSim
import Equiv.Whole.ArgvStrEntry
import Equiv.Whole.ExamplesRunF1
import Equiv.Whole.E3Examples

/-!
# Rule 6 for the L–L simulation's statements

Show on a real argc program that the relations and statements of
`ArgvStrSim` are not vacuous, and that they fail where they should.

`oM` has `oracleOf6`'s shape at `mainargs.ll`: `initModule`'s two answers (`initTicks mainargsM =
2`: `@main`'s address and its one `addrCount` slot), then `argv`'s two answers, `argvLow` and
`argvLow + 2^33`, at ticks 2 and 3. It answers `0` where `oracleOf6` answers Vellvm's address of
`@main`; `argv`'s answers, the ones the relation depends on, are `oracleOf6`'s (`initAns6`'s last
two). Every fact below about a run is evaluated in the kernel (`decide +kernel`).

**Instances** (corpus `stage0/fidelity/mainargs.ll`, `@main(i32 %argc, ptr %argv)`, `ret i32 %argc`,
in F6: `MemPtrsEntryF6Examples.inF6_mainargs`):
* `entry_mainargs`: `EntryStrStmt`'s conclusion at `oM` (an instance of
  `ArgvStrEntry.entryStr_of_low`, the lemma `entryStrStmt` is proved by), for **every** `FileOk` name against
  `"todo"`. The two set-ups emit the same events, return the same call, and give `MCfgStrEq` start
  configurations at the string block `s1.mem.blocks.size` (`StrBound` included). The names may have
  different lengths: the string block's size is the only record that differs.
* `obsStrEq_mainargs`: `ObsStrEqStmt`'s equation at `oM` for the names `"x"` and `"todo"` (lengths 1
  and 4): both runs return `i32 1` with no output.

**Mutations**:
* `not_obsStrEq_argv0`: `argv0.ll` (`ret argv[0][0]`, **not** in F6: `argvUnused` fails,
  `GlueF6FullArgc.not_inF6_argv0`) at the same oracle returns `120` on `"x"` and `116` on
  `"todo"`. A program that reads the string block breaks `ObsL` equality, so `ObsStrEqStmt`'s `InF6`
  premise is load-bearing.
* `not_ans_zero`: `Orc.zero`'s answer after `initModule` is not `argvLow`, so `entryStr_of_low`'s
  answer premise fails there.
* `not_memStrEq_zero`: at `Orc.zero` (answers not in the reserved region), the array block's
  address follows the string's length (`"x"`: 64; `"twenty-character-nm"`: 80), so the two entry
  memories are not `MemStrEq` at the string block. The relation needs `oracleOf6`'s `argv` answers,
  which is why `StepStrSimStmt` and `EntryStrStmt` fix the oracle.
* `not_memStrEq_arr`: at the array block (`sb + 1`, the wrong block) the entry memories of `oM` are
  not `MemStrEq`: the string block's record differs and is no longer exempt.
* `not_strBound`: a string block of size `2^32 + 1` fails `StrBound`.

`StepStrSim` itself quantifies over configurations. Its reached instance is a step at a name other
than `"todo"` that writes off `sb`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrSimExamples

open Equiv.Whole.ExamplesRunF1 (mainargsM)
open Equiv.Whole.ArgvStrEq
open Equiv.Whole.MemF6InitArgvHigh (LowOcc LowOccAt)
open Equiv.Whole.F6 (argvLow)
open Equiv (ObsL)
open Equiv.Whole (runL FileOk mainSetupG)
open Equiv.Whole.GlueF6Full (argcArgsL)

/-- `oracleOf6`'s shape at `mainargs.ll`: `initModule`'s two answers `0`, then `argv`'s two. -/
def oM : Orc := ⟨fun n => if n = 2 then argvLow else if n = 3 then argvLow + 2^33 else 0, fun _ => 0⟩
/-- A quiet successful run of `initModule`. -/
def retOk : FVM.T Event (Except Outcome Unit × St) → Bool
  | .ret [] (.ok (), _) => true
  | _ => false
/-- The state of a returned run. -/
def stOf : FVM.T Event (Except Outcome Unit × St) → St
  | .ret _ (_, s) => s
  | _ => St.init
theorem eq_of_retOk {x : FVM.T Event (Except Outcome Unit × St)} (h : retOk x = true) : x = .ret [] (.ok (), stOf x) := by
  rcases x with ⟨_ | ⟨_, _⟩, ⟨_ | ⟨⟩, _⟩⟩ | _ <;> first | rfl | simp [retOk] at h
/-- `initModule mainargsM`'s state at `oM`. -/
abbrev s1M : St := stOf ((letI : Who := Who.main; (IR.initModule mainargsM : M Unit)).run oM St.init)
theorem init_mainargs : (letI : Who := Who.main; (IR.initModule mainargsM : M Unit)).run oM St.init = .ret [] (.ok (), s1M) :=
  eq_of_retOk (by decide +kernel)
theorem lowOcc_s1M : LowOcc s1M.mem := by
  show ∀ r ∈ s1M.mem.occupied, _
  decide +kernel
theorem ticks_s1M : s1M.ticks.int = 2 := by decide +kernel
theorem size_s1M : s1M.mem.blocks.size = 3 := by decide +kernel
theorem fileOk_x : FileOk "x" := by unfold FileOk; decide +kernel
theorem fileOk_todo : FileOk "todo" := by unfold FileOk; decide +kernel

/-- **Instance**: `EntryStrStmt`'s conclusion on `mainargs.ll` at `oM`, any `FileOk` name. -/
theorem entry_mainargs (file : String) (hF : FileOk file) :
    ∃ (c : CallTarget) (sA sB : St),
      (mainSetupG mainargsM 0 (argcArgsL "todo")).run oM St.init = .ret [] (.ok c, sA) ∧
      (mainSetupG mainargsM 0 (argcArgsL file)).run oM St.init = .ret [] (.ok c, sB) ∧
      MCfgStrEq s1M.mem.blocks.size (.call c rootStack, sA) (.call c rootStack, sB) :=
  entryStr_of_low init_mainargs lowOcc_s1M (by rw [ticks_s1M]; rfl) (by rw [ticks_s1M]; rfl) file hF

/-- **Mutation** of `entryStr_of_low`'s answer premise: `Orc.zero`'s answer after `initModule` is
not `argvLow`, so the lemma does not apply there, and indeed `not_memStrEq_zero` below. -/
theorem not_ans_zero : Orc.zero.int s1M.ticks.int ≠ argvLow := by decide +kernel

set_option maxRecDepth 100000 in
theorem run_mainargs_x : Equiv.Whole.E3Examples.quietRet (Exec.run {} mainargsM (Equiv.Sim.L.mainSetupL mainargsM 0 "x") oM
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 1)) := by decide +kernel
set_option maxRecDepth 100000 in
theorem run_mainargs_todo : Equiv.Whole.E3Examples.quietRet (Exec.run {} mainargsM (Equiv.Sim.L.mainSetupL mainargsM 0 "todo") oM
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 1)) := by decide +kernel

/-- A quiet run of an argc `@main` as an observation. -/
theorem obsL_of_quietRet {m : Module} {f : FnId} {file : String} {o : Orc} {fuel : Nat} {v : Val}
    (h : Equiv.Whole.E3Examples.quietRet (Exec.run {} m (Equiv.Sim.L.mainSetupL m f file) o (fun _ _ _ => ()) fuel ()) = some v) :
    ObsL (runL m f (argcArgsL file) o) = .fin {} (.ret v) := by
  obtain ⟨s, hr⟩ := Equiv.Whole.E3Examples.quietRet_some h
  rw [Equiv.Whole.Glue.runL_argv]
  unfold Equiv.Sim.L.runMainL
  rw [Exec.run_done {} m _ o _ fuel () () #[] _ hr]
  rfl

/-- **Instance**: `ObsStrEqStmt`'s equation on `mainargs.ll` at `oM`, names `"x"` and `"todo"`. -/
theorem obsStrEq_mainargs :
    ObsL (runL mainargsM 0 (argcArgsL "x") oM) = ObsL (runL mainargsM 0 (argcArgsL "todo") oM) := by
  rw [obsL_of_quietRet run_mainargs_x, obsL_of_quietRet run_mainargs_todo]

/-- `argv0.ll` (H13): returns `argv[0][0]`; outside F6. -/
def argv0M : LLVM2Lean.IR.Module := ll_file% "fixtures/control-flow/argv0.ll"
set_option maxRecDepth 100000 in
theorem run_argv0_x : Equiv.Whole.E3Examples.quietRet (Exec.run {} argv0M (Equiv.Sim.L.mainSetupL argv0M 0 "x") oM
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 120)) := by decide +kernel
set_option maxRecDepth 100000 in
theorem run_argv0_todo : Equiv.Whole.E3Examples.quietRet (Exec.run {} argv0M (Equiv.Sim.L.mainSetupL argv0M 0 "todo") oM
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 116)) := by decide +kernel
/-- **Mutation**: reading the string block (outside F6) breaks `ObsL` equality. -/
theorem not_obsStrEq_argv0 :
    ObsL (runL argv0M 0 (argcArgsL "x") oM) ≠ ObsL (runL argv0M 0 (argcArgsL "todo") oM) := by
  rw [obsL_of_quietRet run_argv0_x, obsL_of_quietRet run_argv0_todo]
  intro h
  have := congrArg (fun o => match o with
    | .fin _ (.ret v) => some v | _ => none) h
  simp at this

/-- **Mutation**: at the array block (the wrong block) the two entry memories are not `MemStrEq`. -/
theorem not_memStrEq_arr :
    ¬ MemStrEq (s1M.mem.blocks.size + 1) (setupMem s1M.mem "todo" argvLow (argvLow + 2 ^ 33))
      (setupMem s1M.mem "x" argvLow (argvLow + 2 ^ 33)) := by
  intro h
  have := h.meta_ne s1M.mem.blocks.size (Nat.ne_of_lt (Nat.lt_succ_self _))
  simp [setupMem, pushG, Mem.meta?, Array.getElem?_push, Mem.blocks_writeBytes, gMeta] at this
  exact absurd this (by decide +kernel)

/-- **Mutation**: a string block of size `2^32 + 1` is not `StrBound`. -/
theorem not_strBound :
    ¬ StrBound 0 { Mem.empty with blocks := #[gMeta (2 ^ 32 + 1) 8 false argvLow] } := by
  rintro ⟨k, hk, hs⟩
  simp [Mem.meta?, gMeta] at hk
  subst hk; simp at hs

/-- The state of a returned set-up. -/
def stOfC : FVM.T Event (Except Outcome CallTarget × St) → St
  | .ret _ (_, s) => s
  | _ => St.init
/-- The state after `mainSetupL` at `Orc.zero`. -/
abbrev stZ (file : String) : St :=
  stOfC ((Equiv.Sim.L.mainSetupL (H := Mem) mainargsM 0 file : M CallTarget).run Orc.zero St.init)

/-- At `Orc.zero` the array block (4) is placed after the string, so it moves with its length. -/
theorem meta4_ne : (stZ "twenty-character-nm").mem.meta? 4 ≠ (stZ "x").mem.meta? 4 := by decide +kernel
theorem size_stZ : (stZ "x").mem.blocks.size = 5 := by decide +kernel
/-- **Mutation**: off `oracleOf6`'s `argv` answers the entry memories are not `MemStrEq`. -/
theorem not_memStrEq_zero : ¬ MemStrEq 3 (stZ "x").mem (stZ "twenty-character-nm").mem :=
  fun h => meta4_ne (h.meta_ne 4 (by decide))

end Equiv.Whole.ArgvStrSimExamples
