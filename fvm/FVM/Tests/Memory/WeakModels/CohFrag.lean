import FVM.Libraries.Memory.WeakModels.CohFrag
import FVM.Tests.Memory.WeakModels.Coh

/-!
# Tests of `FVM.Libraries.Memory.WeakModels.CohFrag`

The coincidence fragment, decided on graphs from lists (`fragB_iff`), at the tests' modes (`Mo`):

* **Load buffering is outside it** (`GLB`): consistent under coherence-only, with a `po ∪ rf` cycle;
  so by `Coh.porf_acyclic_of_frag` it is not in the fragment, and the decision agrees.
* **Message passing with spawn, join and fences is inside it** (`G0`): every reads-from edge is in
  happens-before (`Graph.CohFrag.of_rf_hb`), and coherence-only and RC11 agree on it.
* **A relaxed read whose thread then writes nothing that is read** (`GLB1`, load buffering with one
  of its reads-from edges removed): the reads-from edge into it is outside happens-before, but the
  graph is in the fragment, so its coherence-only consistency gives its RC11 consistency.
* **The condition is sufficient, not necessary** (`GOut`): a relaxed read followed by a write that
  another thread reads is outside the fragment, with no `po ∪ rf` cycle; RC11 accepts it.
-/

open FVM.Memory.WeakModels

namespace FVM.Tests.Memory.WeakModels

open FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model
open FVM.Concurrency.Check

section Frag
variable {Md X V O : Type} [DecidableEq X]

/-- **The coincidence fragment over `hb`, decided** on a graph from lists, over its events, with
`hb` and program order by their rows. -/
def fragB (thr : List (List (Lab Md X V O))) (rfL coL : List (Eid × Eid)) (hb : RE Md X V O) :
    Bool :=
  let G := mkG thr rfL coL
  let evs := G.events
  let H := ev G G (coOf coL) evs hb
  let P := ev G G (coOf coL) evs RE.po
  allBelow evs.length fun i => allBelow evs.length fun j =>
    !(decide (G.rf (evAt evs j) = some (evAt evs i))) || bget H i j ||
      allBelow evs.length fun k => !(decide (evAt evs k = evAt evs j) || bget P j k) ||
        allBelow evs.length fun m => !(decide (G.rf (evAt evs m) = some (evAt evs k)))

/-- **The decision is exact** when the closures of `hb` and of program order check. -/
theorem fragB_iff {thr : List (List (Lab Md X V O))} {rfL coL : List (Eid × Eid)}
    {hb : RE Md X V O} (hw : wfB thr rfL coL = true)
    (hok : (evOk (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL) (mkG thr rfL coL).events hb &&
      evOk (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL) (mkG thr rfL coL).events RE.po) = true) :
    fragB thr rfL coL hb = true ↔ (mkG thr rfL coL).CohFrag hb := by
  simp only [Bool.and_eq_true] at hok
  have hW := wfB_iff.mp hw
  have spec := ev_spec rfl hW (coOf_iff (rfL := rfL)) (fun e he => (mem_events e).mpr he)
  have sH := spec hb hok.1
  have sP := spec RE.po hok.2
  have idx : ∀ {x : Eid}, (mkG thr rfL coL).mem x → ∃ k < (mkG thr rfL coL).events.length,
      evAt (mkG thr rfL coL).events k = x := fun hx => exists_evAt ((mem_events _).mpr hx)
  constructor
  · intro h w r hrf hn e b he hrf'
    obtain ⟨hr, hw', -⟩ := hW.rf_dom r w hrf
    obtain ⟨hb', he', -⟩ := hW.rf_dom b e hrf'
    obtain ⟨i, hi, rfl⟩ := idx (mem_of_has hw')
    obtain ⟨j, hj, rfl⟩ := idx (mem_of_has hr)
    obtain ⟨k, hk, rfl⟩ := idx (mem_of_has he')
    obtain ⟨m, hm, rfl⟩ := idx (mem_of_has hb')
    have h2 := allBelow_iff.mp (allBelow_iff.mp h i hi) j hj
    simp only [Bool.or_eq_true] at h2
    rcases h2 with (hA | hB) | hC
    · simp [hrf] at hA
    · exact hn ((sH i j hi hj).mp hB)
    · have h3 := allBelow_iff.mp hC k hk
      simp only [Bool.or_eq_true] at h3
      rcases h3 with hC | hD
      · simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at hC
        rcases he with he | he
        · exact hC.1 he
        · rw [(sP j k hj hk).mpr (RE.den_po ▸ he)] at hC; exact absurd hC.2 (by simp)
      · have h4 := allBelow_iff.mp hD m hm
        simp [hrf'] at h4
  · intro h
    refine allBelow_iff.mpr fun i hi => allBelow_iff.mpr fun j hj => ?_
    simp only [Bool.or_eq_true]
    by_cases hrf : (mkG thr rfL coL).rf (evAt (mkG thr rfL coL).events j) =
      some (evAt (mkG thr rfL coL).events i)
    · by_cases hhb : hb.den (mkG thr rfL coL) (evAt (mkG thr rfL coL).events i)
        (evAt (mkG thr rfL coL).events j)
      · exact .inl (.inr ((sH i j hi hj).mpr hhb))
      · refine .inr (allBelow_iff.mpr fun k hk => ?_)
        simp only [Bool.or_eq_true]
        by_cases hk' : evAt (mkG thr rfL coL).events k = evAt (mkG thr rfL coL).events j ∨
            bget (ev (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL) (mkG thr rfL coL).events
              RE.po) j k = true
        · refine .inr (allBelow_iff.mpr fun m hm => ?_)
          have he : evAt (mkG thr rfL coL).events k = evAt (mkG thr rfL coL).events j ∨
              (mkG thr rfL coL).po (evAt (mkG thr rfL coL).events j)
                (evAt (mkG thr rfL coL).events k) :=
            hk'.imp_right fun h => RE.den_po ▸ (sP j k hj hk).mp h
          simpa using h _ _ hrf hhb _ (evAt (mkG thr rfL coL).events m) he
        · refine .inl ?_
          simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]
          exact ⟨fun h => hk' (.inl h), by simpa using fun h => hk' (.inr h)⟩
    · exact .inl (.inl (by simp [hrf]))

/-- The fragment on a graph from lists, by the decision. -/
theorem frag_of_check {thr : List (List (Lab Md X V O))} {rfL coL : List (Eid × Eid)}
    {hb : RE Md X V O} (hw : wfB thr rfL coL = true)
    (h : (evOk (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL) (mkG thr rfL coL).events hb &&
      evOk (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL) (mkG thr rfL coL).events RE.po &&
      fragB thr rfL coL hb) = true) :
    (mkG thr rfL coL).CohFrag hb := by
  simp only [Bool.and_eq_true] at h
  exact (fragB_iff hw (by simp [h.1.1, h.1.2])).mp h.2

/-- Outside the fragment, by the decision. -/
theorem not_frag_of_check {thr : List (List (Lab Md X V O))} {rfL coL : List (Eid × Eid)}
    {hb : RE Md X V O} (hw : wfB thr rfL coL = true)
    (h : (evOk (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL) (mkG thr rfL coL).events hb &&
      evOk (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL) (mkG thr rfL coL).events RE.po &&
      !fragB thr rfL coL hb) = true) :
    ¬ (mkG thr rfL coL).CohFrag hb := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  intro hf
  have := (fragB_iff hw (by simp [h.1.1, h.1.2])).mpr hf
  rw [h.2] at this; cases this

/-- A relation fails between two events of a graph from lists, by the rows. -/
theorem not_den_of_check {thr : List (List (Lab Md X V O))} {rfL coL : List (Eid × Eid)}
    {e : RE Md X V O} (i j : Nat) {a b : Eid} (hw : wfB thr rfL coL = true)
    (h : (evOk (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL) (mkG thr rfL coL).events e &&
      decide (i < (mkG thr rfL coL).events.length) &&
      decide (j < (mkG thr rfL coL).events.length) &&
      decide (evAt (mkG thr rfL coL).events i = a) &&
      decide (evAt (mkG thr rfL coL).events j = b) &&
      !bget (ev (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL) (mkG thr rfL coL).events e) i j) =
        true) :
    ¬ e.den (mkG thr rfL coL) a b := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨hok, hi⟩, hj⟩, rfl⟩, rfl⟩, hbit⟩ := h
  intro hd
  have := (ev_spec rfl (wfB_iff.mp hw) (coOf_iff (rfL := rfL))
    (fun e he => (mem_events e).mpr he) e hok i j hi hj).mpr hd
  rw [hbit] at this; cases this

end Frag

/-- RC11's happens-before with the release sequence `rs11`, at the tests' labels. -/
abbrev hb11N : RE Mo Nat Nat Empty := RC11.hb RC11.rs11

theorem porf_den {G : Gr} : (RE.union RE.po RE.rf : RE Mo Nat Nat Empty).den G = G.porf := by
  funext a b
  show (RE.po.den G a b ∨ G.rfE a b) = (G.po a b ∨ G.rfE a b)
  rw [RE.den_po]

/-! ## Load buffering is outside the fragment -/

/-- **By the theorem**: coherence-only accepts `GLB`, which has a `po ∪ rf` cycle. -/
example : ¬ GLB.CohFrag hb11N := fun h =>
  GLB_cycle (porf_den ▸ Coh.porf_acyclic_of_frag GLB_wf GLB_coh h)

/-- **And by the decision.** -/
example : ¬ GLB.CohFrag hb11N := not_frag_of_check (by decide +kernel) (by decide +kernel)

/-! ## Message passing is inside it -/

example : G0.CohFrag hb11N := frag_of_check (by decide +kernel) (by decide +kernel)

/-- On it, coherence-only and RC11 agree. -/
example : rc11.cons .forbidden G0 ↔ coh.cons .forbidden G0 :=
  Coh.rc11_iff_of_frag G0_wf (frag_of_check (by decide +kernel) (by decide +kernel))

/-! ## A relaxed read whose thread writes nothing read afterwards -/

/-- Load buffering where thread `2` reads `y`'s initial value: thread `1`'s relaxed read of
`x := 1` is outside happens-before, and its write `y := 1` is read by nobody. -/
abbrev GLB1 : Gr := mkG [init 2, [.rd .rlx 0 1, .wr .rlx 1 1], [.rd .rlx 1 0, .wr .rlx 0 1]]
  [(⟨1, 0⟩, ⟨2, 1⟩), (⟨2, 0⟩, ⟨0, 1⟩)] [(⟨0, 0⟩, ⟨2, 1⟩), (⟨0, 1⟩, ⟨1, 1⟩)]

theorem GLB1_wf : GLB1.Wf := wfB_iff.mp (by decide +kernel)
theorem GLB1_coh : coh.cons .forbidden GLB1 := cons_of_check (by decide +kernel) (by decide +kernel)

/-- Its reads-from edge into thread `1` is outside happens-before ... -/
example : GLB1.rf ⟨1, 0⟩ = some ⟨2, 1⟩ ∧ ¬ hb11N.den GLB1 ⟨2, 1⟩ ⟨1, 0⟩ :=
  ⟨rfl, not_den_of_check (GLB1.events.idxOf ⟨2, 1⟩) (GLB1.events.idxOf ⟨1, 0⟩)
    (by decide +kernel) (by decide +kernel)⟩

/-- ... and the graph is in the fragment, so RC11 accepts it, by the theorem. -/
example : rc11.cons .forbidden GLB1 :=
  Coh.rc11_of_frag GLB1_wf GLB1_coh (frag_of_check (by decide +kernel) (by decide +kernel))

/-! ## The condition is sufficient, not necessary -/

/-- Thread `1` reads `x := 1` of thread `2` relaxed, then writes `y := 1`, which thread `3` reads:
outside the fragment, with no `po ∪ rf` cycle. -/
abbrev GOut : Gr := mkG [init 3, [.rd .rlx 0 1, .wr .rlx 1 1], [.wr .rlx 0 1], [.rd .rlx 1 1]]
  [(⟨1, 0⟩, ⟨2, 0⟩), (⟨3, 0⟩, ⟨1, 1⟩)] [(⟨0, 0⟩, ⟨2, 0⟩), (⟨0, 1⟩, ⟨1, 1⟩)]

example : ¬ GOut.CohFrag hb11N := not_frag_of_check (by decide +kernel) (by decide +kernel)
example : rc11.cons .forbidden GOut := cons_of_check (by decide +kernel) (by decide +kernel)

/-! ## Revaluations of a racy graph

A rule that gives racing reads some source judges a revaluation of the logged graph, not the
logged graph itself. In plain load buffering both reads race, so a revaluation may choose the
cycle: coherence-only accepts it (`GLBna`), outside the fragment, with no atomic access at all.
Another revaluation, both reads reading the initial writes, is acyclic and RC11-consistent
(`GLBna0`), so such a rule over RC11 accepts the log through it. -/

/-- Plain load buffering, each read reading the other thread's later write. -/
abbrev GLBna : Gr := mkG [init 2, [.rd .na 0 1, .wr .na 1 1], [.rd .na 1 1, .wr .na 0 1]]
  [(⟨1, 0⟩, ⟨2, 1⟩), (⟨2, 0⟩, ⟨1, 1⟩)] [(⟨0, 0⟩, ⟨2, 1⟩), (⟨0, 1⟩, ⟨1, 1⟩)]

theorem GLBna_wf : GLBna.Wf := wfB_iff.mp (by decide +kernel)
theorem GLBna_coh : coh.cons .forbidden GLBna :=
  cons_of_check (by decide +kernel) (by decide +kernel)

/-- **Coherence-only accepts the cyclic revaluation**, which is outside the fragment. -/
example : ¬ GLBna.CohFrag hb11N := fun h => by
  have hc := Coh.porf_acyclic_of_frag GLBna_wf GLBna_coh h
  rw [porf_den] at hc
  have s1 : GLBna.porf ⟨1, 0⟩ ⟨1, 1⟩ := .inl (.single
      (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, by decide⟩)))
  have s2 : GLBna.porf ⟨1, 1⟩ ⟨2, 0⟩ := .inr (by decide)
  have s3 : GLBna.porf ⟨2, 0⟩ ⟨2, 1⟩ := .inl (.single
      (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, by decide⟩)))
  have s4 : GLBna.porf ⟨2, 1⟩ ⟨1, 0⟩ := .inr (by decide)
  exact hc _ (.tail (.tail (.tail (.single s1) s2) s3) s4)

/-- The revaluation where both reads read the initial writes. -/
abbrev GLBna0 : Gr := mkG [init 2, [.rd .na 0 0, .wr .na 1 1], [.rd .na 1 0, .wr .na 0 1]]
  [(⟨1, 0⟩, ⟨0, 0⟩), (⟨2, 0⟩, ⟨0, 1⟩)] [(⟨0, 0⟩, ⟨2, 1⟩), (⟨0, 1⟩, ⟨1, 1⟩)]

/-- **RC11 accepts it.** -/
example : rc11.cons .forbidden GLBna0 := cons_of_check (by decide +kernel) (by decide +kernel)

end FVM.Tests.Memory.WeakModels
