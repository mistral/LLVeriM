import Equiv.Whole.ArgvStrStepMemOf
import Equiv.Whole.ArgvStrSimExamples
import Equiv.Whole.UBFreeOracleIndepANoFragReachedExamples
import Equiv.Differences.Vellvm.D0051

/-!
# Rule 6 for the `.mem` dispatcher

`mainargs.ll` runs no `load` or `store`, so the reached instances are on `gep_oneidx.ll`
(the D-0051 control, `@main(i32 %argc, ptr %argv)`:
`alloca i32`, `store i32 7`, `getelementptr`, `load`, `ret`). With `inF6_gepOne`, the
two front ends agree on it (`corrP_gepOne`). `initModule` takes two answers there, as on
`mainargs.ll`, so `ArgvStrSimExamples.oM` gives `argv` `oracleOf6`'s answers, and the string block is
`3` (`argv`'s array block `4`, the `alloca` block `5`). Every run below is evaluated in the kernel
(`decide +kernel`). (`gepOneM`, `inF6_gepOne` and `corrP_gepOne` are the same as
`ArgvStrStepOpsExamples`'.)

**Instances** (`store_reached`, `load_reached`): the `"todo"` set-up and 2 (4) machine steps reach
`@main`'s `store` (`load`) through the `alloca`'s pointer (block `5`, alive, so `SbAbove 3`). That is a
`.mem` configuration where both `MemStrHyp 3` fields hold (`acc`: the pointer operand is off block
`3`; `free`: `accessFree`), and `ss_mem_at`, the dispatcher's body, gives the step's `SS … Eq` at the
string block. It is not a memory intrinsic, so `MemIntrArmStmt` is not used.

**Mutation** (`not_writeStr_sb`): a write into the string block. At the configurations the same
two steps reach from the `"todo"` and `"x"` set-ups, `store i8 0` at offset `4` of block `3` succeeds
on `"todo"`'s 5-byte string and fails on `"x"`'s 2-byte one, so it is not `WriteStr 3`, the premise
`SS.memWrite_mem` needs; `MemStrHyp.acc` excludes this operand (`r.blk ≠ sb`).
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrStepMemOfExamples

open Equiv.Whole.ArgvStrEq
open Equiv.Whole.ArgvStrSimExamples (oM)
open Equiv.Differences.Vellvm.D0051 (d51cP lower_d51c)
open Equiv.Whole.UBFreeOracleIndepANoFragReachedExamples (stepsL reachL_stepsL)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole (mainSetupG ReachL)

/-- `gep_oneidx.ll`, LLVM2Lean's front end (Vellvm's parse is D-0051's `d51cP`). -/
def gepOneM : Module := ll_file% "fixtures/gep-no-indices/gep_oneidx.ll"

theorem inF6_gepOne : Equiv.Fragment.InF6 d51cP := by decide +kernel

theorem corrP_gepOne : Equiv.Corr.CorrP d51cP gepOneM :=
  ⟨lower_d51c ▸ Equiv.Corr.corr?_sound' (by decide +kernel),
    Equiv.Corr.protoRel?_sound (by decide +kernel)⟩

/-- An alive block. -/
def aliveB (m : Mem) (b : BlockId) : Bool :=
  match m.meta? b with
  | some k => k.live == .alive
  | none => false

/-- An alive block satisfies `SbAbove` (its premise asks for a dead one). -/
theorem sbAbove_of_aliveB {sb : BlockId} {m : Mem} {b : BlockId} (h : aliveB m b = true) :
    SbAbove sb m b := by
  unfold SbAbove
  intro k _ hk
  intros
  simp_all [aliveB]

/-- An access operand that evaluates to a pointer into an alive block other than `sb`. -/
def accB (sb : BlockId) (o : Orc) (s : St) (ρ : Env) (op : Opd) : Bool :=
  match (letI : Who := Who.main; (Opd.eval ρ op : M Val)).run o s with
  | .ret _ (.ok (.ptr (.val r)), _) => r.blk != sb && aliveB s.mem r.blk
  | _ => false

theorem acc_of_accB {sb : BlockId} {o : Orc} {s : St} {ρ : Env} {op : Opd}
    (h : accB sb o s ρ op = true) (v : Val) (hv : OpdVal o s ρ op v) :
    (∃ r : Ptr, v = .ptr (.val r) ∧ r.blk ≠ sb ∧ SbAbove sb s.mem r.blk) ∨ v = .ptr .poison := by
  obtain ⟨l, s', hr⟩ := hv
  unfold accB at h
  split at h
  · rename_i l0 r s0 heq
    rw [hr] at heq
    cases heq
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    exact .inl ⟨r, rfl, h.1, sbAbove_of_aliveB h.2⟩
  · cases h

/-- Both `MemStrHyp` fields at a function frame, as a `Bool`. -/
def memHypB (m : Module) (sb : BlockId) (o : Orc) (fr : FnFrame) (s : St) : Bool :=
  (match headInst m fr with
    | some i => (accOpds i).all (accB sb o s fr.env)
    | none => true) && s.accessFree

theorem memStrHyp_of_B {m : Module} {sb : BlockId} {o : Orc} {fr : FnFrame} {st : List CallFrame}
    {s : St} (h : memHypB m sb o fr s = true) : MemStrHyp m sb o (.exec (.fn fr) st, s) := by
  simp only [memHypB, Bool.and_eq_true] at h
  refine ⟨fun fr' st' i hx hi op hop v hv => ?_, h.2⟩
  cases hx
  rw [hi] at h
  exact acc_of_accB (List.all_eq_true.mp h.1 op hop) v hv

/-- The head instruction is not a call. -/
def notCallB : Option Inst → Bool
  | some (.call _) => false
  | _ => true

theorem not_memIntrG {m : Module} {fr : FnFrame} {st : List CallFrame}
    (h : notCallB (headInst m fr) = true) : ¬ MemIntrG m (.exec (.fn fr) st) := by
  rintro ⟨fn, b, c, hf, hb, hi, -⟩
  simp [headInst, hf, hb, hi, notCallB] at h

/-- The decidable form of a reached `.mem` configuration: `initModule` gives the string block
`3`; the `"todo"` set-up and `n` machine steps reach a function frame whose head instruction
satisfies `want`, of kind `.mem`, where both `MemStrHyp 3` fields hold. -/
def reachedB (n : Nat) (want : Option Inst → Bool) : Bool :=
  match (letI : Who := Who.main; (IR.initModule gepOneM : M Unit)).run oM St.init with
  | .ret _ (.ok (), s1) =>
    match (mainSetupG gepOneM 0 (argcArgsL "todo")).run oM St.init with
    | .ret _ (.ok c, s0) =>
      match stepsL gepOneM oM n (.call c rootStack, s0) with
      | some (.exec (.fn fr) st, s) =>
        s1.mem.blocks.size == 3 && want (headInst gepOneM fr) &&
          notCallB (headInst gepOneM fr) &&
          decide (strKind gepOneM (.exec (.fn fr) st) = .mem) && memHypB gepOneM 3 oM fr s
      | _ => false
    | _ => false
  | _ => false

theorem reached_of_B {n : Nat} {want : Option Inst → Bool} (h : reachedB n want = true) :
    ∃ (l1 : List Event) (s1 : St) (fr : FnFrame) (st : List CallFrame) (s : St),
      (letI : Who := Who.main; (IR.initModule gepOneM : M Unit)).run oM St.init =
        .ret l1 (.ok (), s1) ∧ s1.mem.blocks.size = 3 ∧
      ReachL gepOneM 0 (argcArgsL "todo") oM (.exec (.fn fr) st, s) ∧
      want (headInst gepOneM fr) = true ∧ ¬ MemIntrG gepOneM (.exec (.fn fr) st) ∧
      strKind gepOneM (.exec (.fn fr) st) = .mem ∧ MemStrHyp gepOneM 3 oM (.exec (.fn fr) st, s) := by
  unfold reachedB at h
  split at h
  · rename_i l1 s1 hi
    split at h
    · rename_i l0 c s0 hs
      split at h
      · rename_i fr st s h3
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨hsz, hw⟩, hnc⟩, hk⟩, hm⟩ := h
        exact ⟨l1, s1, fr, st, s, hi, hsz, reachL_stepsL n (ReachL.start hs) h3, hw,
          not_memIntrG hnc, hk, memStrHyp_of_B hm⟩
      · simp at h
    · simp at h
  · simp at h

/-- A `store` head. -/
def isStoreB : Option Inst → Bool
  | some (.store ..) => true
  | _ => false

/-- A `load` head. -/
def isLoadB : Option Inst → Bool
  | some (.load ..) => true
  | _ => false

set_option maxRecDepth 100000 in
theorem reachedB_store : reachedB 2 isStoreB = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem reachedB_load : reachedB 4 isLoadB = true := by decide +kernel

/-- **A reached `.mem` step** of `gep_oneidx.ll` at a head satisfying `want`: `ReachL` from the
`"todo"` set-up at `oM`, of kind `.mem`, both `MemStrHyp 3` fields, and the step's `SS … Eq` at the
string block `3`. -/
def MemReached (want : Option Inst → Bool) : Prop :=
  ∃ (fr : FnFrame) (st : List CallFrame) (s : St),
    ReachL gepOneM 0 (argcArgsL "todo") oM (.exec (.fn fr) st, s) ∧
    want (headInst gepOneM fr) = true ∧
    strKind gepOneM (.exec (.fn fr) st) = .mem ∧ MemStrHyp gepOneM 3 oM (.exec (.fn fr) st, s) ∧
    SS 3 oM (· = s) Eq (haveI : Who := Who.main;
        (mstep (sem {} gepOneM) (.exec (.fn fr) st) : M (MState CallTarget CallFrame Ret ⊕ Ret)))
      (haveI : Who := Who.main;
        (mstep (sem {} gepOneM) (.exec (.fn fr) st) : M (MState CallTarget CallFrame Ret ⊕ Ret)))

/-- The step at a reached `.mem` configuration, by the dispatcher's body `ss_mem_at` (the head is
not a call, so the intrinsics' arm is not used). -/
theorem memReached_of_B {n : Nat} {want : Option Inst → Bool} (h : reachedB n want = true) :
    MemReached want := by
  obtain ⟨-, -, fr, st, s, -, -, hR, hw, hnI, hk, hH⟩ := reached_of_B h
  exact ⟨fr, st, s, hR, hw, hk, hH, ss_mem_at corrP_gepOne hk hH fun hI => absurd hI hnI⟩

/-- **Reached instance, `store`**: `@main`'s `store i32 7, ptr %p` on `gep_oneidx.ll`. -/
theorem store_reached : MemReached isStoreB := memReached_of_B reachedB_store

/-- **Reached instance, `load`**: `@main`'s `load i32, ptr %q` on `gep_oneidx.ll`. -/
theorem load_reached : MemReached isLoadB := memReached_of_B reachedB_load

/-! ## Mutation: a write into the string block -/

/-- The memory `n` steps reach from the set-up with `file`. -/
def memAt (file : String) (n : Nat) : Option Mem :=
  match (mainSetupG gepOneM 0 (argcArgsL file)).run oM St.init with
  | .ret _ (.ok c, s0) => (stepsL gepOneM oM n (.call c rootStack, s0)).map (·.2.mem)
  | _ => none

/-- `store i8 0` at offset `4` of the string block `3`. -/
def strWrite (m : Mem) : Except Outcome Mem := m.store (.int 8) (.val ⟨3, 4, []⟩) (.int 8 (.val 0)) 1

/-- Whether a write succeeds. -/
def okB : Except Outcome Mem → Bool
  | .ok _ => true
  | .error _ => false

/-- The decidable form: the reached memories exist, and the write succeeds on `"todo"`'s and fails
on `"x"`'s. -/
def mutB : Bool :=
  match memAt "todo" 2, memAt "x" 2 with
  | some mT, some mX => okB (strWrite mT) && !okB (strWrite mX)
  | _, _ => false

set_option maxRecDepth 100000 in
theorem mutB_true : mutB = true := by decide +kernel

/-- **Mutation**: at the memories the `store`'s configuration has for the names `"todo"` and `"x"`,
a write into the string block is not `WriteStr 3`. -/
theorem not_writeStr_sb : ∃ mT mX, memAt "todo" 2 = some mT ∧ memAt "x" 2 = some mX ∧
    ¬ WriteStr 3 strWrite mT mX := by
  have h := mutB_true
  unfold mutB at h
  split at h
  · rename_i mT mX hT hX
    refine ⟨mT, mX, hT, hX, fun hW => ?_⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h1, h2⟩ := h
    revert h1 h2
    cases hw : strWrite mT with
    | error e => simp [okB]
    | ok m1 =>
      intro _ h2
      obtain ⟨m1', h', -⟩ := hW.1 m1 hw
      rw [h'] at h2
      cases h2
  · simp at h

end Equiv.Whole.ArgvStrStepMemOfExamples
