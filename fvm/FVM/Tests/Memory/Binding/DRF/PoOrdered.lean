import FVM.Libraries.Memory.Binding.DRF.PoOrdered
import FVM.Tests.Memory.WeakModels.Support

/-!
# Tests of race freedom by program order (`DRF.PoOrdered`)

* `poOrderedChk`: race freedom by program order on a graph from lists, decided with program order
  read off the rows of `RE.po` (`poOrdered_iff_check`), a test helper.
* **Message passing through a join** (`GMP`): thread `0` writes `x := 0`, spawns thread `1`, joins
  it and reads `x`; thread `1` writes `x := 1`. Every conflicting pair is ordered by program order
  (`GMP_po`), so coherence-only in its SC-per-location formulation keeps communication along
  program order (`GMP_commPo`), the graph is SC (`GMP_sc`), and every well-formed graph of its
  shape that the model accepts gives the read the same source (`GMP_rf_fixed`); SC, RC11
  (`GMP_rc11`) and coherence-only in its happens-before formulation keep communication along
  program order too, and race freedom by program order is race freedom under the measure of
  program order (`RaceRule.po`).
* **Message passing through a barrier's phase** (`GBar`): thread `0` writes `x := 1` and arrives;
  thread `1` arrives, leaves and reads `x`. The barrier edge orders the pair (`GBar_po`), and the
  read's source is fixed by the shape (`GBar_rf_fixed`).
* **Two unordered writes before a read** (`GWW₁`, `GWW₂`): threads `1` and `2` write `x := 1` and
  `x := 2`, and thread `0` joins both and reads `x`. The writes race (`GWW_racy`), and the model
  accepts two graphs of one shape (`forgetRead_same`: labels that agree but for the values read)
  whose read has different sources and values (`GWW_sources`): without race freedom by program
  order neither the source nor the value is fixed by the event set.
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

namespace FVM.Tests.Memory.Binding.DRF.PoOrdered

open FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model FVM.Tests.Memory.WeakModels
open FVM.Concurrency.Check

/-! ## Race freedom by program order, decided -/

def poRows (thr : Thr) (rfL coL : List (Eid × Eid)) : List Nat :=
  ev (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL) (mkG thr rfL coL).events RE.po

def conflictB (G : Gr) (a b : Eid) : Bool :=
  decide (a ≠ b) && sameLocB G a b && (isWB G a || isWB G b)

/-- the closure check of program order and the check of race freedom by it, on a graph from lists -/
def poOrderedChk (thr : Thr) (rfL coL : List (Eid × Eid)) : Bool × Bool :=
  let G := mkG thr rfL coL
  let evs := G.events
  (evOk G G (coOf coL) evs RE.po,
    allBelow evs.length fun i => allBelow evs.length fun j =>
      !conflictB G (evAt evs i) (evAt evs j) || bget (poRows thr rfL coL) i j ||
        bget (poRows thr rfL coL) j i)

theorem mem_of_sameLoc {G : Gr} {a b : Eid} (h : G.sameLoc a b) : G.mem a ∧ G.mem b := by
  obtain ⟨x, ha, hb⟩ := h
  constructor
  · cases hl : G.lab a with
    | none => simp [Graph.loc?, hl] at ha
    | some l => simp [Graph.mem, hl]
  · cases hl : G.lab b with
    | none => simp [Graph.loc?, hl] at hb
    | some l => simp [Graph.mem, hl]

theorem poOrdered_iff_check {thr : Thr} {rfL coL : List (Eid × Eid)} (hw : wfB thr rfL coL = true)
    (hok : (poOrderedChk thr rfL coL).1 = true) :
    (poOrderedChk thr rfL coL).2 = true ↔ (mkG thr rfL coL).PoOrdered := by
  have spec := ev_spec rfl (wfB_iff.mp hw) (coOf_iff (rfL := rfL))
    (fun e he => (mem_events e).mpr he) RE.po hok
  have spec' : ∀ i j, i < (mkG thr rfL coL).events.length → j < (mkG thr rfL coL).events.length →
      (bget (poRows thr rfL coL) i j = true ↔
        (mkG thr rfL coL).po (evAt (mkG thr rfL coL).events i)
          (evAt (mkG thr rfL coL).events j)) := fun i j hi hj => by
    rw [← RE.den_po]; exact spec i j hi hj
  simp only [poOrderedChk]
  constructor
  · intro h a b hne hl hw'
    obtain ⟨ma, mb⟩ := mem_of_sameLoc hl
    obtain ⟨i, hi, rfl⟩ := exists_evAt ((mem_events _).mpr ma)
    obtain ⟨j, hj, rfl⟩ := exists_evAt ((mem_events _).mpr mb)
    have hij := allBelow_iff.mp (allBelow_iff.mp h i hi) j hj
    have hc : conflictB (mkG thr rfL coL) (evAt (mkG thr rfL coL).events i)
        (evAt (mkG thr rfL coL).events j) = true := by
      rcases hw' with hw' | hw' <;> simp [conflictB, hne, sameLocB_iff.mpr hl, isWB_iff.mpr hw']
    rw [hc] at hij
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at hij
    rcases hij with h | h
    · exact .inl ((spec' i j hi hj).mp h)
    · exact .inr ((spec' j i hj hi).mp h)
  · intro h
    refine allBelow_iff.mpr fun i hi => allBelow_iff.mpr fun j hj => ?_
    cases hc : conflictB (mkG thr rfL coL) (evAt (mkG thr rfL coL).events i)
        (evAt (mkG thr rfL coL).events j)
    · simp
    · simp only [conflictB, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, sameLocB_iff,
        isWB_iff] at hc
      obtain ⟨⟨hne, hl⟩, hw'⟩ := hc
      rcases h _ _ hne hl hw' with h | h
      · simp [(spec' i j hi hj).mpr h]
      · simp [(spec' j i hj hi).mpr h]

theorem poOrdered_of_check {thr : Thr} {rfL coL : List (Eid × Eid)} (hw : wfB thr rfL coL = true)
    (h : poOrderedChk thr rfL coL = (true, true)) : (mkG thr rfL coL).PoOrdered := by
  simp only [Prod.ext_iff] at h
  exact (poOrdered_iff_check hw h.1).mp h.2

theorem not_poOrdered_of_check {thr : Thr} {rfL coL : List (Eid × Eid)}
    (hw : wfB thr rfL coL = true) (h : poOrderedChk thr rfL coL = (true, false)) :
    ¬ (mkG thr rfL coL).PoOrdered := fun hp => by
  simp only [Prod.ext_iff] at h
  have := (poOrdered_iff_check hw h.1).mpr hp
  rw [h.2] at this; cases this

theorem acyclic_po_of_check {thr : Thr} {rfL coL : List (Eid × Eid)} (hw : wfB thr rfL coL = true)
    (h : ((axS (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL) (mkG thr rfL coL).events
      (.acyclic RE.po)).2 && (axS (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL)
        (mkG thr rfL coL).events (.acyclic RE.po)).1) = true) :
    Acyclic (mkG thr rfL coL).po := by
  have := holds_of_check hw h
  rwa [Ax.holds, RE.den_po] at this

/-! ## Message passing through a join -/

def mpThr : Thr := [[.wr .na 0 0, .spawn 1, .join 1, .rd .na 0 1], [.wr .na 0 1]]
def mpRf : List (Eid × Eid) := [(⟨0, 3⟩, ⟨1, 0⟩)]
def mpCo : List (Eid × Eid) := [(⟨0, 0⟩, ⟨1, 0⟩)]

abbrev GMP : Gr := mkG mpThr mpRf mpCo

#guard poOrderedChk mpThr mpRf mpCo == (true, true)

theorem GMP_wf : GMP.Wf := wfB_iff.mp (by decide +kernel)
theorem GMP_coh : cohLoc.cons .forbidden GMP :=
  cons_of_check (by decide +kernel) (by decide +kernel)
theorem GMP_po : GMP.PoOrdered := poOrdered_of_check (by decide +kernel) (by decide +kernel)
theorem GMP_acyclic : Acyclic GMP.po := acyclic_po_of_check (by decide +kernel) (by decide +kernel)

theorem GMP_commPo : GMP.CommPo := CommPo.of_locCat GMP_wf GMP_coh GMP_po

/-- The graph is SC, from the model's consistency, its causal axiom and acyclic program order. -/
theorem GMP_sc : sc.cons .forbidden GMP :=
  GMP_commPo.sc_cons_iff.mpr ⟨GMP_coh.1, GMP_coh.2.1, GMP_acyclic,
    GMP_coh.2.2 Cat.causalAx (by simp [Coh.locCat])⟩

/-- SC keeps communication along program order on it too. -/
example : GMP.CommPo := CommPo.of_sc GMP_wf GMP_sc GMP_po

theorem GMP_rc11 : rc11.cons .forbidden GMP :=
  cons_of_check (by decide +kernel) (by decide +kernel)

/-- RC11 keeps communication along program order on it, and so does coherence-only in its
happens-before formulation, which RC11's consistency implies. -/
example : GMP.CommPo := CommPo.of_rc11 GMP_wf GMP_rc11 GMP_po
example : GMP.CommPo := CommPo.of_cohHb GMP_wf (Coh.rc11_iff.mp GMP_rc11).1 GMP_po

/-- **The read's source is fixed by the event set**: every well-formed graph of `GMP`'s shape with
its reads that the model accepts reads `x := 1` from thread `1`. -/
theorem GMP_rf_fixed {H : Gr} (hW : H.Wf) (hc : cohLoc.cons .forbidden H) (hs : GMP.SameShape H)
    (hR : ∀ e, GMP.isR e ↔ H.isR e) : H.rf ⟨0, 3⟩ = some ⟨1, 0⟩ := by
  have hcp : H.CommPo := CommPo.of_locCat hW hc (PoOrdered.of_shape hs GMP_po)
  rw [← rf_eq_of_shape GMP_wf GMP_commPo hW hcp hs hR GMP_acyclic]
  rfl

example : GMP.RaceFreeR RaceRule.po := raceFreeR_po_iff.mpr GMP_po

/-! ## Message passing through a barrier's phase -/

/-- thread `0` spawns thread `1`, writes `x := 1` and arrives at phase `0` of barrier `0`;
thread `1` arrives, leaves the phase and reads `x`: the write and the read are ordered by the
barrier edge from thread `0`'s arrival to thread `1`'s leave -/
def barThr : Thr := [[.spawn 1, .wr .na 0 1, .arrive 0 0], [.arrive 0 0, .leave 0 0 (some 0), .rd .na 0 1]]
def barRf : List (Eid × Eid) := [(⟨1, 2⟩, ⟨0, 1⟩)]

abbrev GBar : Gr := mkG barThr barRf []

#guard poOrderedChk barThr barRf [] == (true, true)

theorem GBar_wf : GBar.Wf := wfB_iff.mp (by decide +kernel)
theorem GBar_coh : cohLoc.cons .forbidden GBar :=
  cons_of_check (by decide +kernel) (by decide +kernel)
theorem GBar_po : GBar.PoOrdered := poOrdered_of_check (by decide +kernel) (by decide +kernel)
theorem GBar_acyclic : Acyclic GBar.po :=
  acyclic_po_of_check (by decide +kernel) (by decide +kernel)
theorem GBar_commPo : GBar.CommPo := CommPo.of_locCat GBar_wf GBar_coh GBar_po

/-- **The read's source is fixed by the event set** through the barrier too. -/
theorem GBar_rf_fixed {H : Gr} (hW : H.Wf) (hc : cohLoc.cons .forbidden H) (hs : GBar.SameShape H)
    (hR : ∀ e, GBar.isR e ↔ H.isR e) : H.rf ⟨1, 2⟩ = some ⟨0, 1⟩ := by
  have hcp : H.CommPo := CommPo.of_locCat hW hc (PoOrdered.of_shape hs GBar_po)
  rw [← rf_eq_of_shape GBar_wf GBar_commPo hW hcp hs hR GBar_acyclic]
  rfl

/-- It is SC. -/
example : sc.cons .forbidden GBar :=
  GBar_commPo.sc_cons_iff.mpr ⟨GBar_coh.1, GBar_coh.2.1, GBar_acyclic,
    GBar_coh.2.2 Cat.causalAx (by simp [Coh.locCat])⟩

/-! ## Two unordered writes before a read -/

/-- thread `0` spawns and joins threads `1` and `2`, which write `x := 1` and `x := 2`, then reads
`x`, reading `v` -/
def wwThr (v : Nat) : Thr :=
  [[.spawn 1, .spawn 2, .join 1, .join 2, .rd .na 0 v], [.wr .na 0 1], [.wr .na 0 2]]

/-- the read reads thread `2`'s write, last in coherence -/
abbrev GWW₁ : Gr := mkG (wwThr 2) [(⟨0, 4⟩, ⟨2, 0⟩)] [(⟨1, 0⟩, ⟨2, 0⟩)]
/-- the read reads thread `1`'s write, last in coherence -/
abbrev GWW₂ : Gr := mkG (wwThr 1) [(⟨0, 4⟩, ⟨1, 0⟩)] [(⟨2, 0⟩, ⟨1, 0⟩)]

#guard poOrderedChk (wwThr 2) [(⟨0, 4⟩, ⟨2, 0⟩)] [(⟨1, 0⟩, ⟨2, 0⟩)] == (true, false)

/-- a label with the value it reads forgotten: two graphs whose labels agree up to it have one
shape and the same reads -/
def forgetRead : L → L
  | .rd m x _ => .rd m x 0
  | l => l

theorem poEdge_forgetRead (a b : Eid) (la lb : L) :
    Lab.poEdge a (forgetRead la) b (forgetRead lb) ↔ Lab.poEdge a la b lb := by
  cases la <;> cases lb <;> simp [forgetRead, Lab.poEdge]

theorem forgetRead_same {G H : Gr}
    (h : ∀ e, (G.lab e).map forgetRead = (H.lab e).map forgetRead) :
    G.SameShape H ∧ ∀ e, G.isR e ↔ H.isR e := by
  have hl : ∀ e l, G.lab e = some l → ∃ l', H.lab e = some l' ∧ forgetRead l = forgetRead l' :=
    fun e l he => by
      have := h e; rw [he] at this
      cases hH : H.lab e with
      | none => simp [hH] at this
      | some l' => exact ⟨l', rfl, by simpa [hH] using this⟩
  have hl' : ∀ e l, H.lab e = some l → ∃ l', G.lab e = some l' ∧ forgetRead l = forgetRead l' :=
    fun e l he => by
      have := h e; rw [he] at this
      cases hG : G.lab e with
      | none => simp [hG] at this
      | some l' => exact ⟨l', rfl, by simpa [hG] using this.symm⟩
  have step : ∀ {G H : Gr}, (∀ e l, G.lab e = some l → ∃ l', H.lab e = some l' ∧
      forgetRead l = forgetRead l') → Rel.Sub G.poStep H.poStep := by
    intro G H hl a b ⟨la, lb, ha, hb, he⟩
    obtain ⟨la', ha', hfa⟩ := hl a la ha
    obtain ⟨lb', hb', hfb⟩ := hl b lb hb
    exact ⟨la', lb', ha', hb', (poEdge_forgetRead a b la' lb').mp
      (hfa ▸ hfb ▸ (poEdge_forgetRead a b la lb).mpr he)⟩
  have has : ∀ (p : L → Bool), (∀ l, p (forgetRead l) = p l) → ∀ e, G.has p e ↔ H.has p e :=
    fun p hp e => ⟨fun ⟨l, he, hl₀⟩ => let ⟨l', h', hf⟩ := hl e l he
      ⟨l', h', by rw [← hp l', ← hf, hp]; exact hl₀⟩,
      fun ⟨l, he, hl₀⟩ => let ⟨l', h', hf⟩ := hl' e l he
      ⟨l', h', by rw [← hp l', ← hf, hp]; exact hl₀⟩⟩
  refine ⟨⟨fun a b => ⟨transGen_mono (step hl), transGen_mono (step hl')⟩,
    has _ (fun l => by cases l <;> rfl), fun e => ?_⟩, has _ (fun l => by cases l <;> rfl)⟩
  have hloc : ∀ l : L, (forgetRead l).loc? = l.loc? := fun l => by cases l <;> rfl
  have := congrArg (Option.bind · Lab.loc?) (h e)
  simpa [Graph.loc?, Option.bind_map, Function.comp_def, hloc] using this

theorem lab_forgetRead {thr thr' : Thr} {rfL coL rfL' coL' : List (Eid × Eid)}
    (h : thr.map (·.map forgetRead) = thr'.map (·.map forgetRead)) (e : Eid) :
    ((mkG thr rfL coL).lab e).map forgetRead = ((mkG thr' rfL' coL').lab e).map forgetRead := by
  have := congrArg (fun t : List (List L) => (t[e.tid]?).bind (·[e.idx]?)) h
  simpa [Graph.lab, mkG, List.getElem?_map, Option.map_bind, Option.bind_map,
    Function.comp_def] using this

theorem GWW_racy : ¬ GWW₁.PoOrdered :=
  not_poOrdered_of_check (by decide +kernel) (by decide +kernel)

/-- **Without race freedom by program order the source is not fixed**: the model accepts both
graphs, of one shape and with the same reads, and their read has different sources and reads
different values. -/
theorem GWW_sources : GWW₁.Wf ∧ cohLoc.cons .forbidden GWW₁ ∧ GWW₂.Wf ∧
    cohLoc.cons .forbidden GWW₂ ∧ GWW₁.SameShape GWW₂ ∧ (∀ e, GWW₁.isR e ↔ GWW₂.isR e) ∧
    GWW₁.rf ⟨0, 4⟩ ≠ GWW₂.rf ⟨0, 4⟩ ∧ GWW₁.lab ⟨0, 4⟩ ≠ GWW₂.lab ⟨0, 4⟩ :=
  have hs := forgetRead_same (lab_forgetRead (by decide))
  ⟨wfB_iff.mp (by decide +kernel), cons_of_check (by decide +kernel) (by decide +kernel),
    wfB_iff.mp (by decide +kernel), cons_of_check (by decide +kernel) (by decide +kernel),
    hs.1, hs.2, by decide, by decide⟩

end FVM.Tests.Memory.Binding.DRF.PoOrdered
