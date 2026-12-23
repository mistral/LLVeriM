import Equiv.Ops.FloatOracle
import Equiv.Whole.Defs

/-!
# F5's oracle list: answers by position for a whole run (layer 2)

`Equiv.Ops.FOracle` (layer 1) answers one `pick` by position. This file assembles the answers of
a whole run (the "cheaper alternative" glued with
`Orc.ofList`).

* **Requests.** LLVM2Lean's run makes its `chooseInt` reads in order. Each one is a `Req`: a NaN
  `pick` among candidates `cs` where Vellvm's result is `cs[i]` (`Req.nan`), or any other read
  (placements, `allocSucceeds`, `freeze`'s per-leaf reads) that F4 answers `0` (`Req.free`). A
  non-NaN `pick` does not read at `runL`'s configuration (`runSetup {}`, `FpCfg`'s default
  `reads := .several`, vendor `Value/Float/Cfg.lean:50`): there `pick` reads only on two or more
  candidates, and with `opF5`'s empty fast-math flags those come only from a NaN. (Under
  `FpReads.always` a one-candidate `pick` would read, as `Req.nan cs 0`, answered `0`; the
  statements are generic in `cs` and cover it.) `ansList rs` is the answer list: `pickAns cs i` for a NaN read, `0`
  otherwise. Every answer is `≠ 1` (`ansList_ne_one`).
* **The oracle.** `oracleOf rs := Orc.ofList (ansList rs) []`. It is a `LibOk` oracle
  (`libOk_oracleOf`): F4's lock (`hLO : ∀ n, o.int n ≠ 1`) applies to it unchanged, past the
  list's end too (`Orc.ofList` answers `0` there), and its `env` answers are `0`. At zero counters
  it is `OracleAt` its own list (`oracleAt_oracleOf`).
* **Preservation.** `OracleAt o s as` depends on `s` only through its internal counter
  (`oracleAt_congr_tick`). So a step that reads nothing (`F4`'s non-allocating steps, `fcmp`,
  `itofp`/`fptoi`, `bitcast`, a non-reading `pick`) keeps it with the same list, and a step that
  reads `k` times keeps it with the list's first `k` answers dropped (`oracleAt_advance`). Both
  are counter facts only: no F4 step's result changes, since every answer is `≠ 1` and F4's steps
  are proved for every such oracle.
* **The two kinds of read.** A `Req.free` read at `OracleAt o s (ansList (.free :: rs))` is answered
  `0` and leaves `ansList rs` after one tick (`oracleAt_free`). A `Req.nan cs i` read by a reading
  `pick fp cs` returns Vellvm's `cs[i]` and leaves `ansList rs` (`oracleAt_nan`).
* **The run lemma.** Together (`oracleOf_run`): along a run whose reads are `rs`, in order, with
  `OracleAt` threaded through, every NaN `pick` returns Vellvm's candidate and the oracle is
  `LibOk`. The list `rs` itself is read off LLVM2Lean's run at `oracleOf rs` (each read's request
  depends only on the answers before it, `reads_congr`); that fixed point, over `R_F4`, is the
  next layer (`RelF5 = R_F4 + OracleAt`).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Equiv.Ops.FOracle

open LLVM2Lean.IR (StG LHeap FpCfg decCand pick)
open Equiv.Ops (runMG pickReads pickIdx pickSt)

/-- One internal read of LLVM2Lean's run, as the oracle must answer it. -/
inductive Req where
  /-- A NaN `pick` among `cs` where Vellvm's result is `cs[i]`. -/
  | nan {w : Nat} (cs : List (BitVec w)) (i : Nat)
  /-- Any other internal read: placements, `allocSucceeds`, and `freeze`'s per-leaf `chooseInts`
  reads (vendor `Sem/Inst.lean:208-222`, made by F5's `_fr` variant, e.g. `freeze` of `double`).
  Answered `0`, as by `Orc.zero`: F4fr's convention for Vellvm's `handle_draw`
  (`GlueF4fr.lean:26`). -/
  | free

/-- The answer to one read. -/
def Req.ans : Req → Nat
  | .nan cs i => pickAns cs i
  | .free => 0

/-- A request is well formed when Vellvm's index is one of the candidates. -/
def Req.Ok : Req → Prop
  | .nan cs i => i < cs.length
  | .free => True

/-- The answers of a run's reads, in order. -/
def ansList (rs : List Req) : List Nat := rs.map Req.ans

/-- **The oracle of a run's reads**: `ansList rs` for the internal choices, `0` past its end and
for every environment answer. -/
def oracleOf (rs : List Req) : FVM.Orc := FVM.Orc.ofList (ansList rs) []

/-- **Every answer avoids 1.** -/
theorem ansList_ne_one {rs : List Req} (h : ∀ r ∈ rs, r.Ok) : ∀ a ∈ ansList rs, a ≠ 1 := by
  intro a ha
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha
  cases r with
  | nan cs i => exact pickAns_ne_one cs (h _ hr)
  | free => simp [Req.ans]

/-- **`oracleOf rs` is a `LibOk` oracle**, for any module and file: so F4's lock applies to it. -/
theorem libOk_oracleOf (m : LLVM2Lean.IR.Module) (file : String) {rs : List Req}
    (h : ∀ r ∈ rs, r.Ok) : Equiv.Whole.LibOk m file (oracleOf rs) := by
  refine ⟨fun n => ?_, fun n => by simp [oracleOf]⟩
  simp only [oracleOf, FVM.Orc.ofList_int, List.getD_eq_getElem?_getD]
  cases hn : (ansList rs)[n]? with
  | none => simp
  | some a => simpa using ansList_ne_one h a (List.mem_of_getElem? hn)

variable {H : Type} [LHeap H]

omit [LHeap H] in
/-- At zero counters, `oracleOf rs` answers `ansList rs`. -/
theorem oracleAt_oracleOf (rs : List Req) (s : StG H) (h : FVM.HasTicks.tick s .int = 0) :
    OracleAt (oracleOf rs) s (ansList rs) := by
  exact oracleAt_ofList _ _ s h

omit [LHeap H] in
/-- **`OracleAt` reads only the internal counter**: a step that reads nothing keeps it. -/
theorem oracleAt_congr_tick {o : FVM.Orc} {s s' : StG H} {as : List Nat}
    (ht : FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int) (h : OracleAt o s as) :
    OracleAt o s' as := by
  intro j hj; rw [ht]; exact h j hj

omit [LHeap H] in
/-- **A step that reads `k` times** keeps `OracleAt` with the first `k` answers dropped. -/
theorem oracleAt_advance {o : FVM.Orc} {s s' : StG H} {as : List Nat} (k : Nat)
    (ht : FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int + k) (h : OracleAt o s as) :
    OracleAt o s' (as.drop k) := by
  intro j hj
  rw [ht, List.getElem_drop]
  have := h (k + j) (by simp at hj; omega)
  rw [← this]; congr 1; omega

omit [LHeap H] in
/-- **A free read** is answered `0` and leaves the rest after one tick. -/
theorem oracleAt_free {o : FVM.Orc} {s s' : StG H} {rs : List Req}
    (ht : FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int + 1)
    (h : OracleAt o s (ansList (.free :: rs))) :
    o.int (FVM.HasTicks.tick s .int) = 0 ∧ OracleAt o s' (ansList rs) := by
  have h0 := h 0 (by simp [ansList])
  simp only [Nat.add_zero] at h0
  refine ⟨by simpa [ansList, Req.ans] using h0, ?_⟩
  have := oracleAt_advance (as := ansList (.free :: rs)) 1 ht h
  simpa [ansList] using this

/-- **A NaN read**: a reading `pick fp cs` at `OracleAt o s (ansList (.nan cs i :: rs))` returns
Vellvm's candidate `cs[i]` by an answer `≠ 1` and leaves `ansList rs`. -/
theorem oracleAt_nan {w : Nat} (fp : FpCfg) (cs : List (BitVec w)) (hr : pickReads fp cs = true)
    {i : Nat} (hi : i < cs.length) {o : FVM.Orc} {s : StG H} {rs : List Req}
    (h : OracleAt o s (ansList (.nan cs i :: rs))) :
    runMG o (pick fp cs) s = .ok (.val cs[i]) ∧ o.int (FVM.HasTicks.tick s .int) ≠ 1 ∧
      OracleAt o (pickSt fp cs s) (ansList rs) := by
  have h' : OracleAt o s (pickAns cs i :: ansList rs) := by simpa [ansList, Req.ans] using h
  obtain ⟨h1, h2, h3⟩ := pick_oracleAt_ans fp cs hr hi h'
  refine ⟨h1, ?_, h3⟩
  have := h' 0 (by simp); simp only [Nat.add_zero, List.getElem_cons_zero] at this
  rw [this]; exact h2

/-- **The run lemma**: for well-formed requests `rs`, `oracleOf rs` is `LibOk`, holds `OracleAt`
its list at zero counters, and answers the `j`-th read of the run (at counter `j`) with
`rs[j].ans`; at a NaN read, a reading `pick` then returns Vellvm's candidate. -/
theorem oracleOf_run (m : LLVM2Lean.IR.Module) (file : String) {rs : List Req}
    (h : ∀ r ∈ rs, r.Ok) :
    Equiv.Whole.LibOk m file (oracleOf rs) ∧
    (∀ s : StG H, FVM.HasTicks.tick s .int = 0 → OracleAt (oracleOf rs) s (ansList rs)) ∧
    (∀ {w : Nat} (fp : FpCfg) (cs : List (BitVec w)) (i : Nat) (s : StG H) (rest : List Req),
      pickReads fp cs = true → (hi : i < cs.length) →
      OracleAt (oracleOf rs) s (ansList (.nan cs i :: rest)) →
      runMG (oracleOf rs) (pick fp cs) s = .ok (.val cs[i]) ∧
        OracleAt (oracleOf rs) (pickSt fp cs s) (ansList rest)) := by
  refine ⟨libOk_oracleOf m file h, fun s hs => oracleAt_oracleOf rs s hs, ?_⟩
  intro w fp cs i s rest hr hi ho
  obtain ⟨h1, -, h3⟩ := oracleAt_nan fp cs hr hi ho
  exact ⟨h1, h3⟩

/-! ## Rule 6: instance and mutations -/

namespace Examples

/-- Two candidates (an 8-bit stand-in for a NaN's sign choice): Vellvm's is index 1. -/
def cs2 : List (BitVec 8) := [0x7f, 0xff]

/-- A run that first makes a placement read, then a NaN `pick` wanting index 1. -/
def rs2 : List Req := [.free, .nan cs2 1]

/-- **Instance**: the oracle answers `[0, 3]` (index 1 avoided as `1 + 2`), is `LibOk`, and its
second answer decodes to Vellvm's candidate. -/
theorem ansList_rs2 : ansList rs2 = [0, 3] := by decide

theorem rs2_ok : ∀ r ∈ rs2, r.Ok := by
  intro r hr; simp only [rs2, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl <;> simp [Req.Ok, cs2]

theorem libOk_rs2 (m : LLVM2Lean.IR.Module) (file : String) :
    Equiv.Whole.LibOk m file (oracleOf rs2) := libOk_oracleOf m file rs2_ok

theorem decode_rs2 : decCand cs2 ((oracleOf rs2).int 1) = .val 0xff := by decide

/-- **Mutation (no `pickAns`)**: answering Vellvm's raw index `1` decodes the same candidate but
breaks `LibOk`, so F4's lock would not apply. -/
theorem not_libOk_raw (m : LLVM2Lean.IR.Module) (file : String) :
    decCand cs2 1 = .val 0xff ∧ ¬ Equiv.Whole.LibOk m file (FVM.Orc.ofList [0, 1] []) := by
  refine ⟨by decide, fun h => h.1 1 (by decide)⟩

/-- **Mutation (no tick)**: a step that reads once but is treated as reading nothing loses
`OracleAt`: from counter 1 the answers are `[3]`, not `[0, 3]`. -/
theorem not_oracleAt_stale : ¬ ∀ j (hj : j < (ansList rs2).length),
    (oracleOf rs2).int (1 + j) = (ansList rs2)[j] := by
  intro h; have := h 0 (by decide); revert this; decide

/-- **Instance of the threading lemmas along a run**: from a state at
counter 0, the free read is answered `0` (`oracleAt_free`), the next state (one tick later) is
`OracleAt` the rest, and there the reading `pick {} cs2` returns Vellvm's candidate `0xff`
(`oracleOf_run`'s third conjunct, `rest := []`). So the hypotheses of `oracleAt_oracleOf`,
`oracleAt_free` and `oracleOf_run` are met together, at `runL`'s `FpCfg` (`{}`). -/
theorem run_rs2 {H : Type} [LHeap H] (m : LLVM2Lean.IR.Module) (file : String) (s : StG H)
    (h0 : FVM.HasTicks.tick s .int = 0) :
    (oracleOf rs2).int (FVM.HasTicks.tick s .int) = 0 ∧
      runMG (oracleOf rs2) (pick {} cs2) (FVM.HasTicks.bump s .int) = .ok (.val 0xff) := by
  obtain ⟨-, hat, hrun⟩ := oracleOf_run (H := H) m file rs2_ok
  have ht : FVM.HasTicks.tick (FVM.HasTicks.bump s .int) .int = FVM.HasTicks.tick s .int + 1 := by
    simp [FVM.HasTicks.tick, FVM.HasTicks.bump]
  obtain ⟨hfree, hnext⟩ := oracleAt_free (rs := [.nan cs2 1]) ht (hat s h0)
  refine ⟨hfree, ?_⟩
  have hr : pickReads ({} : FpCfg) cs2 = true := by decide
  exact (hrun {} cs2 1 (FVM.HasTicks.bump s .int) [] hr (by decide) hnext).1

end Examples

end Equiv.Ops.FOracle
