import Equiv.Ops.MG

/-!
# Read counts and answers by position

For an in-fragment program, **some** oracle makes LLVM2Lean's run agree with Vellvm's. The oracle is
built from Vellvm's run by position: LLVM2Lean's `chooseInt` reads are answered in the order the run
makes them, and the answer at a floating-point read is an index of Vellvm's result among LLVM2Lean's
candidates. This file is the per-step layer of that construction.

* **(a) Read counts.** `pick fp cs` (`LLVM2Lean/IR/Sem/Float.lean:92`) reads the internal oracle
  once when `pickReads fp cs` (two candidates or more, or `FpReads.always`), and not at all
  otherwise; it never reads `env` (`pickN`, `pick_ticks`). `fbinVal`, `fnegVal` and `fcastVal`
  (`fptrunc`/`fpext`) on operands of their format are one `pick` of `fbinCandsP`/`fnegCandsP`/
  `fpcastCandsP` (`Equiv/Ops/MG.lean`), so they read as many as their `pick` does, a function of
  the operands only (`*_ticks`).
* **(b) Answers that avoid 1.** `decCand` is cyclic (`decList`: index `n % len`). So every
  candidate `x ∈ cs` is decoded from an answer `≠ 1` (`pickAns`): its index `i`, or `i + len` when
  `i = 1` (then `len ≥ 2`). NaN answers so never meet LibOk's `chooseInt ≠ 1` test
  (`allocSucceeds`), whatever the order of the reads.
* **(c) The invariant.** `OracleAt o s as`: the internal oracle `o`, read from `s`'s internal
  counter on, starts with the answers `as`. A `pick` step from `s` with `OracleAt o s as` gives
  the candidate that the answers' head selects (when it reads), and leaves `OracleAt o s' as.tail`
  (when it reads) or `OracleAt o s' as` (when it does not) (`pick_oracleAt`). The whole-program
  oracle is `Orc.ofList L []` with `L` the list of answers of Vellvm's run, and
  `OracleAt (Orc.ofList L []) s₀ L` holds at zero counters (`oracleAt_ofList`).

**Coverage of the reads.** Every internal read an `opF5` instruction makes is one of the `pick`s above:
* `fadd` … `frem`: no contraction (`opF5` requires `fm.isEmpty`, and `contract` is a fast-math flag),
  so the contraction list is empty and `fbinCVal` is `fbinVal` (`fbinVal_run_pick`);
* `fneg` (`fnegVal_run_pick`), `fpext`/`fptrunc` (`fcastVal_fp_run_pick`);
* `fcmp` and `fptoui`/`fptosi` never read;
* `uitofp`/`sitofp` read only under `nsz`, and `Corr.ExpInstRel.itofp` fixes `fl = {}`;
* `bitcast` is a `cast` and never reads.
The `either` and `pickAlt` reads of `fbinCVal` with contractions (`Float.lean:266`) and of
`fmuladdVal` are excluded syntactically by `opF5`, so they are not covered here (D-0040).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Equiv.Ops.FOracle

open LLVM2Lean.IR (MG StG LHeap Val PVal FpCfg FFlags FTy FBinOp FCastOp decCand pick fbinVal
  fnegVal fcastVal)
open Equiv.Ops (runMG pickReads pickIdx pickSt fbinCandsP fnegCandsP fpcastCandsP)

variable {H : Type} [LHeap H] {w : Nat}

/-! ## (a) Read counts -/

/-- How many internal reads `pick fp cs` makes: 1 when it reads, else 0. -/
def pickN (fp : FpCfg) (cs : List (BitVec w)) : Nat := if pickReads fp cs then 1 else 0

omit [LHeap H] in
/-- **`pick`'s counters**: the internal counter advances by `pickN`, the `env` counter not at all,
and nothing else in the state changes. -/
theorem pick_ticks (fp : FpCfg) (cs : List (BitVec w)) (s : StG H) :
    FVM.HasTicks.tick (pickSt fp cs s) .int = FVM.HasTicks.tick s .int + pickN fp cs ∧
    FVM.HasTicks.tick (pickSt fp cs s) .env = FVM.HasTicks.tick s .env ∧
    pickSt fp cs s = FVM.HasTicks.setTicks s (FVM.HasTicks.ticks (pickSt fp cs s)) := by
  unfold pickSt pickN
  cases pickReads fp cs <;> simp [FVM.HasTicks.tick, FVM.HasTicks.bump,
    FVM.HasTicks.ticks_setTicks, FVM.HasTicks.setTicks_ticks]

/-- **`fadd` … `frem` without contraction**: the run is `pick` of `fbinCandsP` from `s`, so it
returns from `pickSt` and reads `pickN` (a function of the operands, flags and format). -/
theorem fbinVal_run_pick (fp : FpCfg) (op : FBinOp) (fl : FFlags) (f : FTy) (hf : f.arith = true)
    (x y : PVal f.width) (o : FVM.Orc) (s : StG H) :
    (fbinVal fp op fl f (.int f.width x) (.int f.width y) : MG H Val).run o s =
      .ret [] (.ok (.int f.width (decCand (fbinCandsP fp op fl f x y)
        (pickIdx fp (fbinCandsP fp op fl f x y) o s))), pickSt fp (fbinCandsP fp op fl f x y) s) := by
  have hf' : (!f.arith) = false := by simp [hf]
  have e : (fbinVal fp op fl f (.int f.width x) (.int f.width y) : MG H Val) =
      (fun p => Val.int f.width p) <$> pick fp (fbinCandsP fp op fl f x y) := by
    simp only [fbinVal, hf', LLVM2Lean.IR.Val.asInt_int, Bool.false_eq_true, ite_false, pure_bind,
      map_eq_pure_bind]
    cases x <;> cases y <;> rfl
  rw [e, map_eq_pure_bind, FVM.SemM.run_bind, Equiv.Ops.pick_run]
  rfl

/-- **`fneg`**: the same, with `fnegCandsP`. -/
theorem fnegVal_run_pick (fp : FpCfg) (fl : FFlags) (f : FTy) (hf : f.arith = true)
    (x : PVal f.width) (o : FVM.Orc) (s : StG H) :
    (fnegVal fp fl f (.int f.width x) : MG H Val).run o s =
      .ret [] (.ok (.int f.width (decCand (fnegCandsP fl f x) (pickIdx fp (fnegCandsP fl f x) o s))),
        pickSt fp (fnegCandsP fl f x) s) := by
  have hf' : (!f.arith && (fl.nnan || fl.ninf || fl.nsz)) = false := by simp [hf]
  have e : (fnegVal fp fl f (.int f.width x) : MG H Val) =
      (fun p => Val.int f.width p) <$> pick fp (fnegCandsP fl f x) := by
    simp only [fnegVal, hf', LLVM2Lean.IR.Val.asInt_int, Bool.false_eq_true, ite_false, pure_bind,
      map_eq_pure_bind]
    cases x <;> rfl
  rw [e, map_eq_pure_bind, FVM.SemM.run_bind, Equiv.Ops.pick_run]
  rfl

/-- **`fptrunc`/`fpext`**: the same, with `fpcastCandsP`. -/
theorem fcastVal_fp_run_pick (fp : FpCfg) (op : FCastOp) (hop : op = .fptrunc ∨ op = .fpext)
    (fl : FFlags) (nneg : Bool) (src dst : FTy) (hs : src.arith = true) (hd : dst.arith = true)
    (x : PVal src.width) (o : FVM.Orc) (s : StG H) :
    (fcastVal fp op fl nneg (.fp src) (.fp dst) (.int src.width x) : MG H Val).run o s =
      .ret [] (.ok (.int dst.width (decCand (fpcastCandsP fp fl src dst x)
        (pickIdx fp (fpcastCandsP fp fl src dst x) o s))), pickSt fp (fpcastCandsP fp fl src dst x) s) := by
  have hf' : (!src.arith || !dst.arith) = false := by simp [hs, hd]
  have e : (fcastVal fp op fl nneg (.fp src) (.fp dst) (.int src.width x) : MG H Val) =
      (fun p => Val.int dst.width p) <$> pick fp (fpcastCandsP fp fl src dst x) := by
    rcases hop with rfl | rfl <;>
    · simp only [fcastVal, hf', LLVM2Lean.IR.Val.asInt_int, Bool.false_eq_true, ite_false, pure_bind,
        map_eq_pure_bind]
      cases x <;> rfl
  rw [e, map_eq_pure_bind, FVM.SemM.run_bind, Equiv.Ops.pick_run]
  rfl

/-! ## (b) Answers that avoid 1 -/

/-- The answer that selects candidate index `i` of `cs`, avoiding 1: `i`, or `i + cs.length` when
`i = 1`. -/
def pickAns (cs : List (BitVec w)) (i : Nat) : Nat := if i = 1 then i + cs.length else i

theorem pickAns_ne_one (cs : List (BitVec w)) {i : Nat} (hi : i < cs.length) : pickAns cs i ≠ 1 := by
  unfold pickAns; split <;> omega

/-- **Every candidate is decoded from an answer `≠ 1`**: the answer `pickAns cs i` of its index. -/
theorem decCand_pickAns {cs : List (BitVec w)} {i : Nat} (hi : i < cs.length) :
    decCand cs (pickAns cs i) = .val cs[i] := by
  match cs, hi with
  | d :: ds, hi =>
    simp only [decCand, FVM.decList, List.length_cons] at hi ⊢
    congr 1
    have : pickAns (d :: ds) i % (ds.length + 1) = i := by
      unfold pickAns; simp only [List.length_cons]
      split
      · subst_vars; rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      · exact Nat.mod_eq_of_lt hi
    simp only [this]

/-- The same, from membership. -/
theorem exists_ans_ne_one {cs : List (BitVec w)} {x : BitVec w} (hx : x ∈ cs) :
    ∃ n, n ≠ 1 ∧ decCand cs n = .val x := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact ⟨_, pickAns_ne_one cs hi, decCand_pickAns hi⟩

/-! ## (c) The invariant -/

/-- **`OracleAt o s as`**: from `s`'s internal counter on, the internal oracle of `o` answers
`as`. -/
def OracleAt (o : FVM.Orc) (s : StG H) (as : List Nat) : Prop :=
  ∀ j (hj : j < as.length), o.int (FVM.HasTicks.tick s .int + j) = as[j]

omit [LHeap H] in
/-- At zero counters, `Orc.ofList L env` answers `L`. -/
theorem oracleAt_ofList (L env : List Nat) (s : StG H) (h : FVM.HasTicks.tick s .int = 0) :
    OracleAt (FVM.Orc.ofList L env) s L := by
  intro j hj
  simp only [h, Nat.zero_add, FVM.Orc.ofList, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
    Option.getD_some]

omit [LHeap H] in
/-- **`pick` keeps the invariant.** When `pick fp cs` reads and the next answer is `n`, it returns
`decCand cs n` and the rest of the answers remain; when it does not read, it returns the only
candidate (or poison) and all the answers remain. -/
theorem pick_oracleAt (fp : FpCfg) (cs : List (BitVec w)) {o : FVM.Orc} {s : StG H}
    {as : List Nat} (h : OracleAt o s as) :
    (pickReads fp cs = true → ∀ n rest, as = n :: rest →
      pickIdx fp cs o s = n ∧ OracleAt o (pickSt fp cs s) rest) ∧
    (pickReads fp cs = false → pickIdx fp cs o s = 0 ∧ OracleAt o (pickSt fp cs s) as) := by
  have tk := (pick_ticks (H := H) fp cs s).1
  constructor
  · intro hr n rest has
    subst has
    refine ⟨?_, fun j hj => ?_⟩
    · have := h 0 (by simp); simp only [Nat.add_zero, List.getElem_cons_zero] at this
      simp only [pickIdx, hr, ite_true, this]
    · rw [tk]; simp only [pickN, hr, ite_true]
      have := h (j + 1) (by simp; omega)
      rw [show FVM.HasTicks.tick s .int + 1 + j = FVM.HasTicks.tick s .int + (j + 1) by omega, this]
      simp
  · intro hr
    refine ⟨by simp [pickIdx, hr], fun j hj => ?_⟩
    rw [tk]; simp only [pickN, hr]; exact h j hj

/-- **E3 for one `pick`, by position**: a reading `pick` whose next answer is `pickAns cs i`
returns Vellvm's candidate `cs[i]`, by an answer `≠ 1`, and leaves the rest. -/
theorem pick_oracleAt_ans (fp : FpCfg) (cs : List (BitVec w)) (hr : pickReads fp cs = true)
    {i : Nat} (hi : i < cs.length) {o : FVM.Orc} {s : StG H} {rest : List Nat}
    (h : OracleAt o s (pickAns cs i :: rest)) :
    runMG o (pick fp cs) s = .ok (.val cs[i]) ∧ pickAns cs i ≠ 1 ∧
      OracleAt o (pickSt fp cs s) rest := by
  obtain ⟨hi1, hi2⟩ := (pick_oracleAt fp cs h).1 hr _ rest rfl
  refine ⟨?_, pickAns_ne_one cs hi, hi2⟩
  rw [Equiv.Ops.runMG_pick, hi1, decCand_pickAns hi]

/-! ## Rule 6: instance and mutations -/

namespace Examples

/-- Two NaN candidates (`float`): the preferred quiet NaN and its negation. -/
def cs : List (BitVec 32) := [0x7fc00000, 0xffc00000]

/-- **Instance**: Vellvm's candidate index 1 is answered `3` (`1 + 2`), which is `≠ 1`. -/
theorem pickAns_cs : pickAns cs 1 = 3 := by decide

theorem pickAns_cs_ne_one : pickAns cs 1 ≠ 1 := pickAns_ne_one cs (by decide)

/-- The answer `3` decodes Vellvm's candidate `cs[1]`. -/
theorem decCand_cs_3 : decCand cs 3 = .val cs[1] := by decide

/-- `Orc.ofList [3, 0] []` answers `3` first: the oracle the run reads at a zero counter. -/
theorem ofList_first : (FVM.Orc.ofList [3, 0] []).int 0 = 3 := by decide

/-- **Instance of `OracleAt`** at any state with internal counter 0. -/
theorem oracleAt_cs {H : Type} (s : StG H) (h : FVM.HasTicks.tick s .int = 0) :
    OracleAt (FVM.Orc.ofList [3, 0] []) s [3, 0] := oracleAt_ofList _ _ s h

/-- **Mutation (decoder)**: the answer `1` decodes the same candidate. Avoiding `1` comes from
`pickAns`'s `+ len`, not from the decoder. -/
theorem decCand_cs_1 : decCand cs 1 = .val cs[1] := by decide

/-- **Mutation (`hi` needed)**: on one candidate, `pickAns [x] 1 = 2` decodes `x` itself, not a
second candidate: index `1` is out of range, so `pickAns_ne_one`/`decCand_pickAns` need `hi`. -/
theorem pickAns_one_oob : pickAns [(0x7fc00000 : BitVec 32)] 1 = 2 ∧
    decCand [(0x7fc00000 : BitVec 32)] 2 = .val 0x7fc00000 := by decide

end Examples

end Equiv.Ops.FOracle
