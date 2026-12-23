import Equiv.Whole.ArgvStrStepOpsRec
import Equiv.Whole.ArgvStrSimExamples
import Equiv.Whole.UBFreeOracleIndepANoFragReachedExamples
import Equiv.Differences.Vellvm.D0051

/-!
# Rule 6 for the record-reading `.ops` arms

`mainargs.ll` (`@main(i32 %argc, ptr %argv)`, `ret i32 %argc`) runs no `.ops` instruction, so a
step of the `gep` arm is evaluated at its entry memories instead: `ArgvStrSimExamples`' oracle `oM`
(`oracleOf6`'s `argv` answers), the state `s1M` after `initModule` with the memory `setupMem` gives
for the name `file`. The string block is `sb = s1M.mem.blocks.size = 3` and the array block `4`;
the two memories for `"x"` and `"todo"` are `MemStrEq 3` (`memE_strEq`). Every run below is
evaluated in the kernel (`decide +kernel`).

**Instance** (`gep_arr_eq`): `gep inbounds i8, argv, 8` off the array block (`argv`'s own block, `4 ≠
3`, so `PPtrOffSb 3`) gives the same pointer at both names, as `SS.gep` proves in general.

**Mutation** (`gep_str_ne`): the same `gep` by `4` off the **string** block (an operand that reads
the argv string's address, `¬ PPtrOffSb 3`) is in bounds of `"todo"`'s 5-byte block and out of
bounds of `"x"`'s 2-byte one: poison on one side, a pointer on the other. `SS.gep`'s premise
`PPtrOffSb sb base`, and through it `OpsStrHyp`'s `env`, is load-bearing.

**Reached instance** (`gep_reached`). The program is `gep_oneidx.ll`
(`fixtures/gep-no-indices/`, the D-0051 control, `@main(i32 %argc, ptr %argv)`: `alloca
i32`, `store`, `getelementptr i32, ptr %p, i64 0`, `load`, `ret`). `inF6_gepOne` applies, and
the two front ends agree on it (`corrP_gepOne`, from D-0051's `lower_d51c`). Its `initModule` takes
two answers, as `mainargs.ll`'s does, so `oM` gives `argv` `oracleOf6`'s answers here too, and the
string block is again `3`. The set-up with `argcArgsL "todo"` followed by three machine steps reaches
`@main`'s frame at pc 2, the `gep` (`reachedB`, kernel evaluation; `reachL_stepsL`). It is an `.ops`
configuration, and `OpsStrHyp 3` holds there: the registers are `i32 1`, `argv` (block 4), the
alloca's pointer (block 5) and `unit`, and the module's addresses are off block 3. `opsGepArm` then
applies at that frame. `OpsStrOfStmt` needs `oracleOf6` itself; the instance is at `oM`, which agrees
with it on the `argv` answers, the only ones the relation reads.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrStepOpsExamples

open Equiv.Whole.ArgvStrSimExamples (oM s1M size_s1M fileOk_x fileOk_todo)
open Equiv.Whole.ArgvStrEq
open Equiv.Whole.F6 (argvLow)

/-- The entry memory of `mainargs.ll` at `oM` for the name `file`. -/
abbrev memE (file : String) : Mem := setupMem s1M.mem file argvLow (argvLow + 2 ^ 33)

/-- The two entry memories differ only at the string block, `3`. -/
theorem memE_strEq : MemStrEq 3 (memE "todo") (memE "x") := by
  have := setupMem_strEq s1M.mem "todo" "x" fileOk_todo fileOk_x
  rwa [size_s1M] at this

/-- The result of `gep inbounds i8, p, k` at the entry state of `mainargs.ll` for `file`. -/
def gepAt (file : String) (p : Ptr) (k : Nat) : Option PPtr :=
  match (letI : Who := Who.main;
      (IR.gep { inbounds := true } (.int 8) (.val p) [⟨64, .val (BitVec.ofNat 64 k)⟩] 0 : M PPtr)).run
      oM (s1M.setMem (memE file)) with
  | .ret _ (.ok q, _) => some q
  | _ => none

/-- `argv`'s array block is off the string block. -/
theorem pptrOffSb_arr : PPtrOffSb 3 (.val ⟨4, 0, []⟩) := by simp [PPtrOffSb]

/-- **Instance**: `gep inbounds` off the array block is the same at both names. -/
theorem gep_arr_eq :
    gepAt "x" ⟨4, 0, []⟩ 8 = some (.val ⟨4, 8, []⟩) ∧ gepAt "todo" ⟨4, 0, []⟩ 8 = some (.val ⟨4, 8, []⟩) := by
  decide +kernel

/-- A pointer into the string block is not off it. -/
theorem not_pptrOffSb_str : ¬ PPtrOffSb 3 (.val ⟨3, 0, []⟩) := by simp [PPtrOffSb]

/-- **Mutation**: `gep inbounds` off the string block depends on the name's length. -/
theorem gep_str_ne :
    gepAt "x" ⟨3, 0, []⟩ 4 = some .poison ∧ gepAt "todo" ⟨3, 0, []⟩ 4 = some (.val ⟨3, 4, []⟩) := by
  decide +kernel

/-! ## A reached `.ops` configuration -/

open Equiv.Differences.Vellvm.D0051 (d51cP lower_d51c)
open Equiv.Whole.UBFreeOracleIndepANoFragReachedExamples (stepsL reachL_stepsL)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.ArgvStrSimExamples (oM)
open Equiv.Whole (mainSetupG ReachL)

/-- `gep_oneidx.ll`, LLVM2Lean's front end (Vellvm's parse is D-0051's `d51cP`). -/
def gepOneM : Module := ll_file% "fixtures/gep-no-indices/gep_oneidx.ll"

theorem inF6_gepOne : Equiv.Fragment.InF6 d51cP := by decide +kernel

theorem corrP_gepOne : Equiv.Corr.CorrP d51cP gepOneM :=
  ⟨lower_d51c ▸ Equiv.Corr.corr?_sound' (by decide +kernel),
    Equiv.Corr.protoRel?_sound (by decide +kernel)⟩

/-- A register value whose pointer leaves are off `sb`, for the shapes of this run. -/
def vOffB (sb : BlockId) : Val → Bool
  | .int .. => true
  | .unit => true
  | .ptr (.val q) => q.blk != sb
  | _ => false

theorem valOffSb_of_vOffB {sb : BlockId} {v : Val} (h : vOffB sb v = true) : ValOffSb sb v := by
  cases v with
  | int w v => exact .int w v
  | unit => exact .unit
  | ptr p =>
    cases p with
    | val q => exact .ptr _ (by simpa [vOffB, PPtrOffSb] using h)
    | _ => cases h
  | _ => cases h

/-- `AddrsOffSb`, as a `Bool`. -/
def addrsOffB (sb : BlockId) (a : Addrs) : Bool :=
  a.globals.toList.all (·.blk != sb) && a.funcs.toList.all (·.blk != sb) &&
    a.decls.toList.all (·.blk != sb) && a.blocks.all (·.2.blk != sb)

theorem addrsOffSb_of_addrsOffB {sb : BlockId} {a : Addrs} (h : addrsOffB sb a = true) :
    AddrsOffSb sb a := by
  simp only [addrsOffB, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- The decidable form of `reached`: `initModule` gives a string block `3`; the set-up and three
machine steps reach `@main`'s frame at pc 2, an `.ops` configuration whose registers and addresses
are off block `3`. -/
def reachedB : Bool :=
  match (letI : Who := Who.main; (IR.initModule gepOneM : M Unit)).run oM St.init with
  | .ret _ (.ok (), s1) =>
    match (mainSetupG gepOneM 0 (argcArgsL "todo")).run oM St.init with
    | .ret _ (.ok c, s0) =>
      match stepsL gepOneM oM 3 (.call c rootStack, s0) with
      | some (.exec (.fn fr) st, s) =>
        s1.mem.blocks.size == 3 && fr.fn == 0 && fr.blk == 0 && fr.pc == 2 &&
          fr.env.toList.all (vOffB 3) && addrsOffB 3 s.addrs &&
          decide (strKind gepOneM (.exec (.fn fr) st) = .ops)
      | _ => false
    | _ => false
  | _ => false

set_option maxRecDepth 100000 in
theorem reachedB_true : reachedB = true := by decide +kernel

/-- `@main`'s function and block. -/
def fn0 : Func := gepOneM.funcs[0]'(by decide +kernel)
theorem fn0_get : gepOneM.funcs[0]? = some fn0 := Array.getElem?_eq_getElem _
def b0 : Block := fn0.blocks[0]'(by decide +kernel)
theorem b0_get : fn0.blocks[0]? = some b0 := Array.getElem?_eq_getElem _

/-- Whether an instruction is a `gep`. -/
def isGepB : Option Inst → Bool
  | some (.gep ..) => true
  | _ => false

/-- The instruction at pc 2 is the `gep`. -/
theorem inst2 : ∃ fl t base idxs as, b0.insts[2]? = some (.gep fl t base idxs as) := by
  have h : isGepB b0.insts[2]? = true := by decide +kernel
  revert h
  cases b0.insts[2]? with
  | none => simp [isGepB]
  | some i => cases i <;> simp [isGepB]

/-- **The reached configuration** (kernel evaluation of `reachedB`): `ReachL` from the `"todo"`
set-up at `oM`, at `@main`'s `gep`, an `.ops` configuration where `OpsStrHyp 3` holds, with `3` the
string block `initModule` leaves. -/
theorem reached : ∃ (l1 : List Event) (s1 : St) (fr : FnFrame) (st : List CallFrame) (s : St),
    (letI : Who := Who.main; (IR.initModule gepOneM : M Unit)).run oM St.init = .ret l1 (.ok (), s1) ∧
    s1.mem.blocks.size = 3 ∧
    ReachL gepOneM 0 (argcArgsL "todo") oM (.exec (.fn fr) st, s) ∧
    strKind gepOneM (.exec (.fn fr) st) = .ops ∧
    fr.fn = 0 ∧ fr.blk = 0 ∧ fr.pc = 2 ∧ OpsStrHyp 3 (.exec (.fn fr) st, s) := by
  have h := reachedB_true
  unfold reachedB at h
  split at h
  · rename_i l1 s1 hi
    split at h
    · rename_i l0 c s0 hs
      split at h
      · rename_i fr st s h3
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨⟨⟨hsz, hfn⟩, hblk⟩, hpc⟩, henv⟩, had⟩, hk⟩ := h
        refine ⟨l1, s1, fr, st, s, hi, hsz, reachL_stepsL 3 (ReachL.start hs) h3, hk, hfn, hblk,
          hpc, ⟨fun fr' st' he v hv => ?_, addrsOffSb_of_addrsOffB had⟩⟩
        cases he
        exact valOffSb_of_vOffB (List.all_eq_true.mp henv v hv)
      · simp at h
    · simp at h
  · simp at h

/-- **Reached instance of the `gep` arm**: at the reached `.ops` configuration of `gep_oneidx.ll`,
`OpsStrHyp 3` holds and `opsGepArm` gives the step's `SS` at the string block. -/
theorem gep_reached : ∃ (fr : FnFrame) (st : List CallFrame) (s : St),
    ReachL gepOneM 0 (argcArgsL "todo") oM (.exec (.fn fr) st, s) ∧
    strKind gepOneM (.exec (.fn fr) st) = .ops ∧ OpsStrHyp 3 (.exec (.fn fr) st, s) ∧
    SS 3 oM (fun s => AddrsOffSb 3 s.addrs) Eq (haveI : Who := Who.main;
        (mstep (sem {} gepOneM) (.exec (.fn fr) st) : M (MState CallTarget CallFrame Ret ⊕ Ret)))
      (haveI : Who := Who.main;
        (mstep (sem {} gepOneM) (.exec (.fn fr) st) : M (MState CallTarget CallFrame Ret ⊕ Ret))) := by
  obtain ⟨-, -, fr, st, s, -, -, hR, hk, hfn, hblk, hpc, hH⟩ := reached
  obtain ⟨fl, t, base, idxs, as, hi⟩ := inst2
  exact ⟨fr, st, s, hR, hk, hH, opsGepArm d51cP gepOneM 3 oM corrP_gepOne (by decide) fr st fn0 b0 _
    (hfn ▸ fn0_get) (hblk ▸ b0_get) (hpc ▸ hi) ⟨_, _, _, _, _, rfl⟩ (hH.env fr st rfl)⟩

end Equiv.Whole.ArgvStrStepOpsExamples
