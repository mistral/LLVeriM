import FVM.Libraries.Memory.Binding.DRF.Binding

/-!
# The graph of an interleaving is sequentially consistent

A rank on a graph's events, one number per event, orders them as an interleaving would perform
them (docs: bindings, "Time-stamped executions"). When program order and the causal edges go
forward in the rank, the graph in which every read takes the latest write to its location before
it in the rank, and coherence is the rank on the writes to each location, is sequentially
consistent: every edge of `po ∪ rf ∪ co ∪ fr` and of the causal order goes forward in the rank.

* **The latest write** (`Graph.IsLatest`, `Graph.latestW`): the write to a read's location before
  it in the rank with no such write between them; there is one as soon as some write to the
  location comes before the read (`Graph.exists_isLatest`), and only one when the rank is
  injective on the graph's events (`Graph.IsLatest.unique`).
* **A rank gives SC** (`Graph.scCons_of_rank`): a graph whose coherence is the rank, whose reads
  with a source take the latest write and whose sourceless reads have none, with its values, is
  well formed and SC-consistent.
* **The interleaving's graph** (`Graph.interleave`): the graph's events with every read reading
  its latest write and the value it writes; it is SC-consistent (`Graph.interleave_sc`).
-/

namespace FVM.Concurrency.Graph

variable {Md X V O : Type} (G : Graph Md X V O) (τ : Eid → Nat)

/-- **`w` is the latest write before `g` in the rank `τ`**: a write to `g`'s location ranked below
`g`, with no write to that location ranked between them. -/
def IsLatest (g w : Eid) : Prop :=
  G.isW w ∧ G.sameLoc g w ∧ τ w < τ g ∧
    ∀ w', G.isW w' → G.sameLoc g w' → τ w < τ w' → ¬ τ w' < τ g

open Classical in
/-- **The latest write before `g`** in the rank `τ`, if there is one. -/
noncomputable def latestW (g : Eid) : Option Eid :=
  if h : ∃ w, G.IsLatest τ g w then some h.choose else none

/-- **The value the latest write before `g` writes**, if there is one. -/
noncomputable def latestVal (g : Eid) : Option V :=
  (G.latestW τ g).bind fun w => (G.lab w).bind Lab.wval?

/-- **The coherence of the rank**: two writes to one location, in the rank's order. -/
def rankCo (a b : Eid) : Prop := G.isW a ∧ G.isW b ∧ G.sameLoc a b ∧ τ a < τ b

/-- **The graph of the interleaving in the rank `τ`**: `G`'s events, each read taking the latest
write before it and the value it writes, coherence the rank. -/
noncomputable def interleave : Graph Md X V O where
  thr := G.thr.mapIdx fun t ls => ls.mapIdx fun i l =>
    match G.latestVal τ ⟨t, i⟩ with
    | some v => l.setRval v
    | none => l
  rf e := if G.isR e then G.latestW τ e else none
  co := G.rankCo τ

variable {G τ}

theorem exists_isLatest_aux (g : Eid) (n : Nat) : ∀ w, τ g - τ w ≤ n → G.isW w →
    G.sameLoc g w → τ w < τ g → ∃ m, G.IsLatest τ g m := by
  induction n with
  | zero => intro w hn _ _ h; omega
  | succ n ih =>
    intro w hn hw hl h
    by_cases hm : ∃ w', G.isW w' ∧ G.sameLoc g w' ∧ τ w < τ w' ∧ τ w' < τ g
    · obtain ⟨w', h1, h2, h3, h4⟩ := hm
      exact ih w' (by omega) h1 h2 h4
    · exact ⟨w, hw, hl, h, fun w' h1 h2 h3 h4 => hm ⟨w', h1, h2, h3, h4⟩⟩

/-- **A write before `g` in the rank gives a latest one.** -/
theorem exists_isLatest {g w : Eid} (hw : G.isW w) (hl : G.sameLoc g w) (h : τ w < τ g) :
    ∃ m, G.IsLatest τ g m :=
  exists_isLatest_aux g _ w (Nat.le_refl _) hw hl h

/-- **The latest write is unique** when the rank is injective on the graph's events. -/
theorem IsLatest.unique (hinj : ∀ a b, G.mem a → G.mem b → τ a = τ b → a = b) {g w w' : Eid}
    (h : G.IsLatest τ g w) (h' : G.IsLatest τ g w') : w = w' := by
  obtain ⟨hw, hl, h1, h2⟩ := h
  obtain ⟨hw', hl', h1', h2'⟩ := h'
  rcases Nat.lt_trichotomy (τ w) (τ w') with hlt | heq | hgt
  · exact absurd h1' (h2 w' hw' hl' hlt)
  · exact hinj _ _ (mem_of_has hw) (mem_of_has hw') heq
  · exact absurd h1 (h2' w hw hl hgt)

theorem latestW_some {g w : Eid} (h : G.latestW τ g = some w) : G.IsLatest τ g w := by
  unfold latestW at h
  split at h
  · rename_i hex; cases h; exact hex.choose_spec
  · cases h

theorem latestW_none {g : Eid} (h : G.latestW τ g = none) :
    ∀ w, G.isW w → G.sameLoc g w → ¬ τ w < τ g := by
  intro w hw hl hlt
  unfold latestW at h
  split at h
  · cases h
  · rename_i hn; exact hn (exists_isLatest hw hl hlt)

theorem latestW_eq (hinj : ∀ a b, G.mem a → G.mem b → τ a = τ b → a = b) {g w : Eid}
    (h : G.IsLatest τ g w) : G.latestW τ g = some w := by
  cases hl : G.latestW τ g with
  | none => exact absurd h.2.2.1 (latestW_none hl w h.1 h.2.1)
  | some m => rw [IsLatest.unique hinj (latestW_some hl) h]

/-- The latest write is the same in a graph with the same events up to read values. -/
theorem IsLatest.of_same {G' : Graph Md X V O} (hs : G.SameButRval G') {g w : Eid} :
    G'.IsLatest τ g w ↔ G.IsLatest τ g w := by
  unfold IsLatest
  simp only [hs.isW_iff, hs.sameLoc_iff]

/-! ## A rank gives SC -/

/-- **A graph whose coherence is the rank and whose sources are latest writes is well formed**,
when the rank is injective on its events. -/
theorem wf_of_rank (hinj : ∀ a b, G.mem a → G.mem b → τ a = τ b → a = b)
    (hco : ∀ a b, G.co a b ↔ G.rankCo τ a b)
    (hrf : ∀ r w, G.rf r = some w → G.isR r ∧ G.IsLatest τ r w) : G.Wf where
  rf_dom r w h := let ⟨hr, hw, hl, _⟩ := hrf r w h; ⟨hr, hw, hl⟩
  co_dom a b h := let ⟨ha, hb, hl, _⟩ := (hco a b).1 h; ⟨ha, hb, hl⟩
  co_irrefl a h := by have := ((hco a a).1 h).2.2.2; omega
  co_trans a b c h1 h2 := by
    obtain ⟨ha, -, hab, h1⟩ := (hco a b).1 h1
    obtain ⟨-, hc, hbc, h2⟩ := (hco b c).1 h2
    exact (hco a c).2 ⟨ha, hc, sameLoc_trans hab hbc, by omega⟩
  co_total a b ha hb hl hne := by
    rcases Nat.lt_trichotomy (τ a) (τ b) with h | h | h
    · exact .inl ((hco a b).2 ⟨ha, hb, hl, h⟩)
    · exact absurd (hinj a b (mem_of_has ha) (mem_of_has hb) h) hne
    · exact .inr ((hco b a).2 ⟨hb, ha, sameLoc_symm hl, h⟩)

/-- **A rank gives SC**: a graph whose coherence is the rank, whose reads with a source take the
latest write before them, whose sourceless reads have no write to their location before them,
whose program order and causal edges go forward in the rank, with its values and the rule for
sourceless reads, is well formed and SC-consistent. -/
theorem scCons_of_rank {src : Sourceless}
    (hinj : ∀ a b, G.mem a → G.mem b → τ a = τ b → a = b)
    (hpo : ∀ a b, G.po a b → τ a < τ b) (hcau : ∀ a b, G.cau a b → τ a < τ b)
    (hco : ∀ a b, G.co a b ↔ G.rankCo τ a b)
    (hrf : ∀ r w, G.rf r = some w → G.isR r ∧ G.IsLatest τ r w)
    (hnone : ∀ r, G.isR r → G.rf r = none → ∀ w, G.isW w → G.sameLoc r w → ¬ τ w < τ r)
    (hval : G.ValOk) (hsrc : src.ok G) : G.Wf ∧ (SC.cat : Cat Md X V O).cons src G := by
  -- every from-read goes forward: a write ranked between a read and its source would be later
  have hfr : ∀ a b, (RE.frAll : RE Md X V O).den G a b → τ a < τ b := by
    have fwd : ∀ a b, a ≠ b → G.isR a → G.isW b → ¬ τ b < τ a → τ a < τ b := by
      intro a b hne ha hb h
      rcases Nat.lt_trichotomy (τ a) (τ b) with h' | h' | h'
      · exact h'
      · exact absurd (hinj a b (mem_of_has ha) (mem_of_has hb) h') hne
      · exact absurd h' h
    rintro a b (⟨hne, w0, hrf0, hco0⟩ | ⟨hne, hnone', hR, hW, hl⟩)
    · obtain ⟨hR, -, hl0, -, hmax⟩ := hrf a w0 hrf0
      obtain ⟨-, hW, hl0b, hlt⟩ := (hco w0 b).1 hco0
      exact fwd a b hne hR hW (hmax b hW (sameLoc_trans hl0 hl0b) hlt)
    · exact fwd a b hne hR hW (hnone a hR hnone' b hW hl)
  have hord : ∀ a b, (SC.ord : RE Md X V O).den G a b → τ a < τ b := by
    rintro a b (h | h | h | h)
    · rw [RE.den_po] at h; exact hpo a b h
    · exact (hrf b a h).2.2.2.1
    · exact ((hco a b).1 h).2.2.2
    · exact hfr a b h
  have hporfc : ∀ a b, Relation.TransGen G.porfc a b → τ a < τ b := by
    intro a b h
    induction h with
    | single h =>
      rcases h with (h | h) | h
      · exact hpo _ _ h
      · exact (hrf _ _ h).2.2.2.1
      · exact hcau _ _ h
    | tail _ h ih =>
      refine Nat.lt_trans ih ?_
      rcases h with (h | h) | h
      · exact hpo _ _ h
      · exact (hrf _ _ h).2.2.2.1
      · exact hcau _ _ h
  refine ⟨wf_of_rank hinj hco hrf, hval, hsrc, fun ax hax => ?_⟩
  simp only [SC.cat, List.mem_cons, List.mem_nil_iff, or_false] at hax
  rcases hax with rfl | rfl | rfl
  · exact acyclic_of_rank τ hord
  · rintro a ⟨b, hf, c, h1, h2⟩
    obtain ⟨rfl, -⟩ := RE.den_filt.mp hf
    have := hfr a c h1
    have := ((hco c a).1 h2).2.2.2
    omega
  · refine causalAx_iff.mpr fun a b hab hba => ?_
    have := hcau a b hab
    rcases hba with rfl | h
    · omega
    · have := hporfc _ _ h; omega

/-! ## The interleaving's graph -/

theorem interleave_lab (e : Eid) : (G.interleave τ).lab e = (G.lab e).map fun l =>
    match G.latestVal τ e with
    | some v => l.setRval v
    | none => l := by
  obtain ⟨t, i⟩ := e
  simp only [Graph.lab, interleave, List.getElem?_mapIdx]
  cases G.thr[t]? <;> simp [List.getElem?_mapIdx]

/-- **The interleaving's graph has `G`'s events**, up to the values reads return. -/
theorem interleave_same : G.SameButRval (G.interleave τ) := by
  intro e
  rw [interleave_lab]
  cases G.latestVal τ e with
  | some v => exact .inr ⟨v, rfl⟩
  | none => exact .inl (by cases G.lab e <;> rfl)

theorem wval_of_isW {w : Eid} (hw : G.isW w) : ∃ v, (G.lab w).bind Lab.wval? = some v := by
  obtain ⟨l, hl, hW⟩ := hw
  rw [hl]
  cases l <;> simp_all [Lab.isW, Lab.wval?]

/-- **The interleaving's graph is SC-consistent**: when the rank is injective on `G`'s events,
program order and the causal edges go forward in it, and, under `Sourceless.forbidden`, every read
has a write to its location before it. -/
theorem interleave_sc {src : Sourceless} (hinj : ∀ a b, G.mem a → G.mem b → τ a = τ b → a = b)
    (hpo : ∀ a b, G.po a b → τ a < τ b) (hcau : ∀ a b, G.cau a b → τ a < τ b)
    (hsrc : src = .anyValue ∨ ∀ g, G.isR g → ∃ w, G.isW w ∧ G.sameLoc g w ∧ τ w < τ g) :
    (G.interleave τ).Wf ∧ (SC.cat : Cat Md X V O).cons src (G.interleave τ) := by
  have hs := (interleave_same (G := G) (τ := τ))
  have hrf : ∀ r w, (G.interleave τ).rf r = some w →
      (G.interleave τ).isR r ∧ (G.interleave τ).IsLatest τ r w := by
    intro r w h
    simp only [interleave] at h
    split at h
    · rename_i hr; exact ⟨(hs.isR_iff r).2 hr, IsLatest.of_same hs |>.2 (latestW_some h)⟩
    · cases h
  refine scCons_of_rank (fun a b ha hb => hinj a b ((hs.mem_iff a).1 ha) ((hs.mem_iff b).1 hb))
    (fun a b h => hpo a b (hs.po_eq ▸ h)) (fun a b h => hcau a b (hs.cau_eq ▸ h))
    (fun a b => by
      show G.rankCo τ a b ↔ _
      simp only [rankCo, hs.isW_iff, hs.sameLoc_iff]) hrf ?_ ?_ ?_
  · intro r hr hn w hw hl hlt
    have hr' := (hs.isR_iff r).1 hr
    simp only [interleave, hr', ite_true] at hn
    exact latestW_none hn w ((hs.isW_iff w).1 hw) ((hs.sameLoc_iff r w).1 hl) hlt
  · intro r w h
    obtain ⟨hr, hw, -⟩ := hrf r w h
    have hr' := (hs.isR_iff r).1 hr
    have hlw : G.latestW τ r = some w := by
      simp only [interleave, hr', ite_true] at h; exact h
    obtain ⟨v, hv⟩ := wval_of_isW ((hs.isW_iff w).1 hw)
    have hval : G.latestVal τ r = some v := by simp only [latestVal, hlw, Option.bind_some, hv]
    rw [hs.bind_wval w, hv, interleave_lab, hval]
    obtain ⟨l, hl, hR⟩ := hr'
    rw [hl]
    exact Lab.rval_setRval hR v
  · rcases hsrc with rfl | hall
    · trivial
    · cases src with
      | anyValue => trivial
      | forbidden =>
        intro r hr
        have hr' := (hs.isR_iff r).1 hr
        obtain ⟨w, hw, hl, hlt⟩ := hall r hr'
        obtain ⟨m, hm⟩ := exists_isLatest hw hl hlt
        simp only [interleave, hr', ite_true]
        cases hlm : G.latestW τ r with
        | none => exact absurd hm.2.2.1 (latestW_none hlm m hm.1 hm.2.1)
        | some _ => rfl

end FVM.Concurrency.Graph
