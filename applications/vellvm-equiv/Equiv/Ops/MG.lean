import LLVM2Lean.IR.Sem.Float

/-!
# Running LLVM2Lean's monad at a fixed oracle

LLVM2Lean's instructions run in `MG H = SemM Outcome (StG H) Event`
(`LLVM2Lean/IR/Sem/State.lean:834`), a reader of the oracles `FVM.Orc` over exceptions, state and
traces. A statement about one operation compares Vellvm's result with LLVM2Lean's result **at every
oracle** (section 2.1: LLVM2Lean's nondeterminism is its oracle). This file gives:

* `runMG o m s`: the result of `m` run at oracle `o` from state `s`, as an `Except Outcome α`
  (a run with no result, which none of the operations here has, is a no-claim `unsupported`);
* `pick` (the one internal choice of a floating-point result, `LLVM2Lean/IR/Sem/Float.lean:92`) run
  at any oracle: `decCand cs` at an index read from the oracle or `0` (`pick_run`); its result is in
  the candidates, or poison for none (`PickRes`, `runMG_pick_mem`), and every candidate is the
  result at some oracle (`runMG_pick_reach`). This is generic in the continuation (`runMG_pick_bind`),
  so `fbinVal`, `fnegVal`, `fcastVal` reuse it;
* the entry operations on scalar operands: `fbinVal` (`fadd` … `frem`), `fnegVal`, `fcastVal`
  (`fptrunc`/`fpext`) are `pick` of their candidate lists (`*_run`), so their results are exactly
  the candidates over all oracles (`*_mem`, `*_reach`); `fcmpVal` reads no oracle (`fcmpVal_run`);
  on `x86_fp80` `fbinVal` is `unsupported` (`fbinVal_unsupported`).

Nothing here is about Vellvm: this is the LLVM2Lean side that the float operations
(`Equiv/Ops/Float.lean`) and D-0011 (`Equiv/Differences/D0011.lean`) quantify over.
-/

namespace Equiv.Ops

open LLVM2Lean.IR (MG StG Outcome Val PVal FpCfg FpReads FBinOp FFlags FTy FCmpPred FCastOp
  HeapView LHeap decCand decCand_nil decCand_surj pick fbinVal fbinCands fnegVal fnegCands fcmpVal fcastVal
  fpcastCands Ty)

/-! ## The run at a fixed oracle and state -/

section Run
variable {H : Type} [HeapView H] {α β : Type}

/-- **The result of `m` at oracle `o` from state `s`**: the value or the outcome thrown; a run
with no result (`T.div`) is the no-claim `unsupported "no result"`.
Only for terminating operations (the float entry ops): do not reuse it for whole-program or loop
statements, where divergence is an observation (`Obs`). -/
def runMG (o : FVM.Orc) (m : MG H α) (s : StG H) : Except Outcome α :=
  match m.run o s with
  | .ret _ (r, _) => r
  | .div _ => .error (.unsupported "no result")

@[simp] theorem runMG_pure (o : FVM.Orc) (a : α) (s : StG H) :
    runMG o (pure a : MG H α) s = .ok a := rfl

@[simp] theorem runMG_throw (o : FVM.Orc) (e : Outcome) (s : StG H) :
    runMG o (throw e : MG H α) s = .error e := rfl

@[simp] theorem runMG_liftExcept (o : FVM.Orc) (r : Except Outcome α) (s : StG H) :
    runMG o (LLVM2Lean.IR.liftExcept r : MG H α) s = r := by
  cases r <;> rfl

end Run

/-! ## `pick` at any oracle -/

section Pick
variable {H : Type} [LHeap H] {w : Nat}

/-- Whether `pick fp cs` reads the internal oracle (`LLVM2Lean/IR/Sem/Float.lean:92`). -/
def pickReads (fp : FpCfg) (cs : List (BitVec w)) : Bool :=
  fp.reads == .always || 2 ≤ cs.length

/-- The index `pick fp cs` decodes at oracle `o` from state `s`. -/
def pickIdx (fp : FpCfg) (cs : List (BitVec w)) (o : FVM.Orc) (s : StG H) : Nat :=
  if pickReads fp cs then o.int (FVM.HasTicks.tick s .int) else 0

/-- The state after `pick fp cs` from `s`: the internal counter advanced iff it reads. -/
def pickSt (fp : FpCfg) (cs : List (BitVec w)) (s : StG H) : StG H :=
  if pickReads fp cs then FVM.HasTicks.bump s .int else s

/-- **`pick` run**: no event, the candidate at `pickIdx`, the state `pickSt`. -/
theorem pick_run (fp : FpCfg) (cs : List (BitVec w)) (o : FVM.Orc) (s : StG H) :
    (pick (H := H) fp cs).run o s
      = .ret [] (.ok (decCand cs (pickIdx fp cs o s)), pickSt fp cs s) := by
  unfold pick pickIdx pickSt pickReads
  split <;> rfl

/-- **The results a candidate list allows**: poison for no candidate, otherwise a candidate. -/
def PickRes (cs : List (BitVec w)) (p : PVal w) : Prop :=
  (cs = [] ∧ p = .poison) ∨ ∃ x ∈ cs, p = .val x

theorem decCand_pickRes (cs : List (BitVec w)) (n : Nat) : PickRes cs (decCand cs n) := by
  cases cs with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons d ds => exact .inr ⟨_, FVM.decList_mem d ds n, rfl⟩

/-- **A continuation after `pick`**: the run of `pick fp cs >>= k` is `k` at the picked candidate,
from the state `pickSt`. -/
theorem runMG_pick_bind {α : Type} (fp : FpCfg) (cs : List (BitVec w)) (k : PVal w → MG H α)
    (o : FVM.Orc) (s : StG H) :
    runMG o (pick fp cs >>= k) s = runMG o (k (decCand cs (pickIdx fp cs o s))) (pickSt fp cs s) := by
  unfold runMG
  rw [FVM.SemM.run_bind, pick_run]
  simp only [FVM.T.ret_bind, FVM.T.prepend_nil]

/-- **Soundness of `pick`**: at every oracle its result is allowed by the candidates. -/
theorem runMG_pick_mem (fp : FpCfg) (cs : List (BitVec w)) (o : FVM.Orc) (s : StG H) :
    ∃ p, runMG o (pick fp cs) s = .ok p ∧ PickRes cs p := by
  refine ⟨_, ?_, decCand_pickRes cs (pickIdx fp cs o s)⟩
  unfold runMG; rw [pick_run]

/-- **Completeness of `pick`**: every allowed result is `pick`'s at some oracle (from any state). -/
theorem runMG_pick_reach (fp : FpCfg) (cs : List (BitVec w)) (s : StG H) {p : PVal w}
    (hp : PickRes cs p) : ∃ o, runMG o (pick fp cs) s = .ok p := by
  have key : ∀ o, runMG o (pick fp cs) s = .ok (decCand cs (pickIdx fp cs o s)) := by
    intro o; unfold runMG; rw [pick_run]
  rcases hp with ⟨rfl, rfl⟩ | ⟨x, hx, rfl⟩
  · exact ⟨FVM.Orc.zero, by rw [key, decCand_nil]⟩
  · obtain ⟨n, hn⟩ := decCand_surj hx
    by_cases hr : pickReads fp cs = true
    · refine ⟨⟨fun _ => n, fun _ => 0⟩, ?_⟩
      rw [key]; simp only [pickIdx, hr, ite_true]; exact congrArg _ hn
    · refine ⟨FVM.Orc.zero, ?_⟩
      rw [key]; simp only [pickIdx, hr]
      have hl : cs.length < 2 := by
        simp only [pickReads, Bool.or_eq_true, decide_eq_true_eq, not_or] at hr; omega
      match cs, hl, hx with
      | [c], _, hx => simp at hx; subst hx; rfl

/-- `pick` at oracle `o`: the candidate at `pickIdx`. -/
theorem runMG_pick (fp : FpCfg) (cs : List (BitVec w)) (o : FVM.Orc) (s : StG H) :
    runMG o (pick fp cs) s = .ok (decCand cs (pickIdx fp cs o s)) := by
  unfold runMG; rw [pick_run]

/-- A function of `pick`'s result (the entry operations wrap it in `Val.int`). -/
theorem runMG_map_pick {β : Type} (g : PVal w → β) (fp : FpCfg) (cs : List (BitVec w))
    (o : FVM.Orc) (s : StG H) :
    runMG o (g <$> pick fp cs) s = .ok (g (decCand cs (pickIdx fp cs o s))) := by
  rw [map_eq_pure_bind, runMG_pick_bind, runMG_pure]

theorem runMG_map_pick_mem {β : Type} (g : PVal w → β) (fp : FpCfg) (cs : List (BitVec w))
    (o : FVM.Orc) (s : StG H) :
    ∃ p, runMG o (g <$> pick fp cs) s = .ok (g p) ∧ PickRes cs p :=
  ⟨_, runMG_map_pick g fp cs o s, decCand_pickRes cs _⟩

theorem runMG_map_pick_reach {β : Type} (g : PVal w → β) (fp : FpCfg) (cs : List (BitVec w))
    (s : StG H) {p : PVal w} (hp : PickRes cs p) :
    ∃ o, runMG o (g <$> pick fp cs) s = .ok (g p) := by
  obtain ⟨o, ho⟩ := runMG_pick_reach (H := H) fp cs s hp
  refine ⟨o, ?_⟩
  rw [runMG_map_pick]; rw [runMG_pick] at ho; cases ho; rfl

/-- At the zero oracle, `pick` is the default candidate (index 0). -/
theorem runMG_pick_zero (fp : FpCfg) (cs : List (BitVec w)) (s : StG H) :
    runMG FVM.Orc.zero (pick fp cs) s = .ok (decCand cs 0) := by
  unfold runMG; rw [pick_run]
  simp only [pickIdx]; split <;> rfl

end Pick

/-! ## The floating-point entry operations on scalar operands -/

section Ops
variable {H : Type} [LHeap H]

/-- The candidates of `fbinVal` on (possibly poison) operands: none for a poison operand. -/
def fbinCandsP (fp : FpCfg) (op : FBinOp) (fl : FFlags) (f : FTy) :
    PVal f.width → PVal f.width → List (BitVec f.width)
  | .val x, .val y => fbinCands fp.nan op fl f x y
  | _, _ => []

/-- **`fadd` … `frem` run** (`LLVM2Lean/IR/Sem/Float.lean:227`), on operands of the format's width:
`pick` of the candidates. -/
theorem fbinVal_run (fp : FpCfg) (op : FBinOp) (fl : FFlags) (f : FTy) (hf : f.arith = true)
    (x y : PVal f.width) (o : FVM.Orc) (s : StG H) :
    runMG o (fbinVal fp op fl f (.int f.width x) (.int f.width y)) s
      = runMG o (Val.int f.width <$> pick fp (fbinCandsP fp op fl f x y)) s := by
  have hf' : (!f.arith) = false := by simp [hf]
  simp only [fbinVal, hf', Val.asInt_int, Bool.false_eq_true, ite_false, pure_bind,
    map_eq_pure_bind]
  cases x <;> cases y <;> rfl

theorem fbinVal_unsupported (fp : FpCfg) (op : FBinOp) (fl : FFlags) (f : FTy)
    (hf : f.arith = false) (a b : Val) (o : FVM.Orc) (s : StG H) :
    ∃ why, runMG o (fbinVal fp op fl f a b) s = .error (.unsupported why) := by
  have hf' : (!f.arith) = true := by simp [hf]
  exact ⟨_, by simp only [fbinVal, hf']; rfl⟩

/-- **Soundness**: at every oracle, `fbinVal` returns an allowed candidate (poison for none). -/
theorem fbinVal_mem (fp : FpCfg) (op : FBinOp) (fl : FFlags) (f : FTy) (hf : f.arith = true)
    (x y : PVal f.width) (o : FVM.Orc) (s : StG H) :
    ∃ p, runMG o (fbinVal fp op fl f (.int f.width x) (.int f.width y)) s = .ok (.int f.width p) ∧
      PickRes (fbinCandsP fp op fl f x y) p := by
  rw [fbinVal_run fp op fl f hf]; exact runMG_map_pick_mem _ _ _ o s

/-- **Completeness**: every allowed candidate is `fbinVal`'s result at some oracle. -/
theorem fbinVal_reach (fp : FpCfg) (op : FBinOp) (fl : FFlags) (f : FTy) (hf : f.arith = true)
    (x y : PVal f.width) (s : StG H) {p : PVal f.width}
    (hp : PickRes (fbinCandsP fp op fl f x y) p) :
    ∃ o, runMG o (fbinVal fp op fl f (.int f.width x) (.int f.width y)) s = .ok (.int f.width p) := by
  obtain ⟨o, ho⟩ := runMG_map_pick_reach (H := H) (Val.int f.width) fp _ s hp
  exact ⟨o, by rw [fbinVal_run fp op fl f hf]; exact ho⟩

/-- The candidates of `fnegVal` on a (possibly poison) operand. -/
def fnegCandsP (fl : FFlags) (f : FTy) : PVal f.width → List (BitVec f.width)
  | .val x => fnegCands fl f x
  | .poison => []

/-- **`fneg` run** (`LLVM2Lean/IR/Sem/Float.lean:237`) on a format with arithmetic. -/
theorem fnegVal_run (fp : FpCfg) (fl : FFlags) (f : FTy) (hf : f.arith = true) (x : PVal f.width)
    (o : FVM.Orc) (s : StG H) :
    runMG o (fnegVal fp fl f (.int f.width x)) s
      = runMG o (Val.int f.width <$> pick fp (fnegCandsP fl f x)) s := by
  have hf' : (!f.arith && (fl.nnan || fl.ninf || fl.nsz)) = false := by simp [hf]
  simp only [fnegVal, hf', Val.asInt_int, Bool.false_eq_true, ite_false, pure_bind,
    map_eq_pure_bind]
  cases x <;> rfl

theorem fnegVal_mem (fp : FpCfg) (fl : FFlags) (f : FTy) (hf : f.arith = true) (x : PVal f.width)
    (o : FVM.Orc) (s : StG H) :
    ∃ p, runMG o (fnegVal fp fl f (.int f.width x)) s = .ok (.int f.width p) ∧
      PickRes (fnegCandsP fl f x) p := by
  rw [fnegVal_run fp fl f hf]; exact runMG_map_pick_mem _ _ _ o s

theorem fnegVal_reach (fp : FpCfg) (fl : FFlags) (f : FTy) (hf : f.arith = true) (x : PVal f.width)
    (s : StG H) {p : PVal f.width} (hp : PickRes (fnegCandsP fl f x) p) :
    ∃ o, runMG o (fnegVal fp fl f (.int f.width x)) s = .ok (.int f.width p) := by
  obtain ⟨o, ho⟩ := runMG_map_pick_reach (H := H) (Val.int f.width) fp _ s hp
  exact ⟨o, by rw [fnegVal_run fp fl f hf]; exact ho⟩

/-- The `i1` result of `fcmpVal` (`LLVM2Lean/IR/Sem/Float.lean:247`) on (possibly poison) operands. -/
def fcmpRes (p : FCmpPred) (fl : FFlags) (f : FTy) : PVal f.width → PVal f.width → PVal 1
  | .val x, .val y =>
    if fl.nnan && (LLVM2Lean.IR.FP.isNaN f x || LLVM2Lean.IR.FP.isNaN f y) ||
        fl.ninf && (LLVM2Lean.IR.FP.isInf f x || LLVM2Lean.IR.FP.isInf f y)
    then .poison
    else .val (BitVec.ofBool (p.bits f x y))
  | _, _ => .poison

/-- **`fcmp` run**: deterministic, at every oracle. -/
theorem fcmpVal_run (p : FCmpPred) (fl : FFlags) (f : FTy) (hf : f.arith = true)
    (x y : PVal f.width) (o : FVM.Orc) (s : StG H) :
    runMG o (fcmpVal p fl f (.int f.width x) (.int f.width y)) s = .ok (.int 1 (fcmpRes p fl f x y)) := by
  have hf' : (!f.arith) = false := by simp [hf]
  simp only [fcmpVal, hf', Val.asInt_int, Bool.false_eq_true, ite_false, pure_bind]
  cases x <;> cases y <;> rfl

/-- The candidates of `fptrunc`/`fpext` from `src` to `dst` on a (possibly poison) operand. -/
def fpcastCandsP (fp : FpCfg) (fl : FFlags) (src dst : FTy) : PVal src.width → List (BitVec dst.width)
  | .val x => fpcastCands fp.nan fl src dst x
  | .poison => []

/-- **`fptrunc`/`fpext` run** (`LLVM2Lean/IR/Sem/Float.lean:259`) between formats with arithmetic. -/
theorem fcastVal_fp_run (fp : FpCfg) (op : FCastOp) (hop : op = .fptrunc ∨ op = .fpext)
    (fl : FFlags) (nneg : Bool) (src dst : FTy) (hs : src.arith = true) (hd : dst.arith = true)
    (x : PVal src.width) (o : FVM.Orc) (s : StG H) :
    runMG o (fcastVal fp op fl nneg (.fp src) (.fp dst) (.int src.width x)) s
      = runMG o (Val.int dst.width <$> pick fp (fpcastCandsP fp fl src dst x)) s := by
  have hf' : (!src.arith || !dst.arith) = false := by simp [hs, hd]
  rcases hop with rfl | rfl <;>
  · simp only [fcastVal, hf', Val.asInt_int, Bool.false_eq_true, ite_false, pure_bind,
      map_eq_pure_bind]
    cases x <;> rfl

theorem fcastVal_fp_mem (fp : FpCfg) (op : FCastOp) (hop : op = .fptrunc ∨ op = .fpext)
    (fl : FFlags) (nneg : Bool) (src dst : FTy) (hs : src.arith = true) (hd : dst.arith = true)
    (x : PVal src.width) (o : FVM.Orc) (s : StG H) :
    ∃ p, runMG o (fcastVal fp op fl nneg (.fp src) (.fp dst) (.int src.width x)) s
        = .ok (.int dst.width p) ∧ PickRes (fpcastCandsP fp fl src dst x) p := by
  rw [fcastVal_fp_run fp op hop fl nneg src dst hs hd]; exact runMG_map_pick_mem _ _ _ o s

theorem fcastVal_fp_reach (fp : FpCfg) (op : FCastOp) (hop : op = .fptrunc ∨ op = .fpext)
    (fl : FFlags) (nneg : Bool) (src dst : FTy) (hs : src.arith = true) (hd : dst.arith = true)
    (x : PVal src.width) (s : StG H) {p : PVal dst.width}
    (hp : PickRes (fpcastCandsP fp fl src dst x) p) :
    ∃ o, runMG o (fcastVal fp op fl nneg (.fp src) (.fp dst) (.int src.width x)) s
        = .ok (.int dst.width p) := by
  obtain ⟨o, ho⟩ := runMG_map_pick_reach (H := H) (Val.int dst.width) fp _ s hp
  exact ⟨o, by rw [fcastVal_fp_run fp op hop fl nneg src dst hs hd]; exact ho⟩

end Ops

/-! ## Examples (rule 6)

Non-vacuity: with two candidates (two NaN results, as an operation whose NaN result may take
either operand's payload offers), each is reached at some oracle and the zero oracle gives the
first. Mutation: a value outside the candidates is not an allowed result,
and an empty list allows only poison. -/

section Examples
variable {H : Type} [LHeap H]

/-- The quiet NaN `0x7FF8000000000000` and the NaN `0x7FF8000000000001`, two `double` candidates. -/
private def twoNaNs : List (BitVec 64) := [0x7FF8000000000000#64, 0x7FF8000000000001#64]

example (s : StG H) : runMG FVM.Orc.zero (pick {} twoNaNs) s = .ok (.val 0x7FF8000000000000#64) :=
  runMG_pick_zero _ _ _

example (s : StG H) : ∃ o, runMG o (pick {} twoNaNs) s = .ok (.val 0x7FF8000000000001#64) :=
  runMG_pick_reach _ _ s (.inr ⟨_, by decide, rfl⟩)

/-- Mutation: a third NaN is not allowed. -/
example : ¬ PickRes twoNaNs (.val 0x7FF8000000000002#64) := by
  rintro (⟨h, _⟩ | ⟨x, hx, hx'⟩)
  · cases h
  · cases hx'; revert hx; decide

/-- Mutation: with no candidate the only result is poison. -/
example : ¬ PickRes ([] : List (BitVec 64)) (.val 0#64) := by
  rintro (⟨_, h⟩ | ⟨x, hx, _⟩)
  · cases h
  · cases hx

end Examples

end Equiv.Ops
