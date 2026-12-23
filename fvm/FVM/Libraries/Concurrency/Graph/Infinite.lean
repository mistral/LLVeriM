import FVM.Core.Trace.Classify
import FVM.Libraries.Concurrency.Graph.Prefix

/-!
# Partial and infinite execution graphs

A run that does not end produces an infinite graph; a run cut at some point produces a partial one.
Both are limits, and consistency must survive the limit (docs: graphs and models, "Infinite
graphs").

**Partial graphs** (`PG N := Nat → Str N`): each thread gets a partial stream of nodes in program
order, index `n` known (`some x`) or not yet produced (`none`). The order is the pointwise order of
`Str`, so `PG` is a CCPO with no new proof: a chain's supremum knows an event iff some element of
the chain does (`PG.csup_apply`), with the same node. On graphs without gaps per thread
(`PG.GapFree`) and closed under the references nodes carry (`PG.Closed`, `Refs`), the pointwise
order **is** prefix extension (`PG.prefix_of_le`). Both properties are admissible (`PG.adm_gapFree`,
`PG.adm_closed`), so the least fixpoint of a step that builds closed graphs without gaps is one,
infinite or not. A sequence is a one-thread graph (`PG.ofStr`).

**Possibly infinite graphs** (`IG Md X V O`): per-thread partial label streams, reads-from and
coherence, both only between known events. The order (`IG.Le`) is pointwise extension: labels grow
pointwise, and reads-from and coherence among the known events do not change; new coherence edges
may point from a new write to an old one. It is a CCPO (`IG.instCCPO`): the supremum of a chain is
the union of its elements.

**Program order and well-formedness** carry over (`IG.porfStep`, `IG.Wf`): the immediate
`po ∪ rf` edges, with program order's edges read off the names and labels of known events as in
`Graph.porfStep` (`Lab.poEdge`), grow with the graph (`IG.porfStep_mono`), and well-formedness is
admissible (`IG.adm_wf`).

**Finite graphs are compact.** A finite graph is an element (`IG.ofGraph`); a closed prefix of it
(`Graph.PorfClosed`) is a **closed finite prefix** of it (`PrefixOf`: below it and closed under its
`po ∪ rf` edges; `IG.ofGraph_restrict_prefix`), and conversely (`PrefixOf.porfClosed`); one below a
chain's supremum is below an element of the chain (`compact`). Hence **consistency read off
well-formed closed finite prefixes is admissible** (`adm_consistentInfWf`, `adm_consistentInf`), for
a model that accepts the well-formed graphs with no event: if every graph of a chain is
consistent, so is the chain's supremum. On a finite graph it is the model itself, for a
prefix-closed model that reads only events (`consistentInf_ofGraph`). A liveness axiom (eventual
visibility of a write) is not of this form.

Three choices make that agreement hold. The prefixes are closed under program order, not only
reads-from: a prefix that keeps a thread's events but drops its `spawn` is not one of the graph's
closed prefixes, and a prefix-closed model need not accept it. The quantifier is over well-formed
graphs: `IG.ofGraph` forgets reads-from and coherence outside the members, so an event-free graph
with a reads-from self-loop (`junk`) lies below every graph (`IG.ofGraph_junk_le`), and a model that
rejects it would otherwise reject every graph. And consistency (`ConsistentInf`) asks the graph
itself to be well-formed: an event with an ill-formed reads-from lies in no well-formed finite
prefix, so the model alone would never check it.
-/

open Lean.Order

namespace FVM.Concurrency

/-- What a node refers to: events that were in the graph when the node was added (a reads-from
source, coherence neighbours, …). Supplied by the language. -/
class Refs (N : Type) where
  /-- the events a node refers to -/
  refs : N → List Eid

/-- A partial graph: for each thread, the partial stream of its nodes in program order. -/
abbrev PG (N : Type) := Nat → Str N

namespace PG

variable {N : Type}

/-- The event `e` is in the graph. -/
def Known (G : PG N) (e : Eid) : Prop := ∃ x, G e.tid e.idx = some x

/-- The empty graph: no event. The bottom. -/
def empty : PG N := fun _ => Str.empty

/-- The order, position-wise: every known event keeps its node. -/
theorem le_iff {G H : PG N} : G ⊑ H ↔ ∀ t n x, G t n = some x → H t n = some x :=
  ⟨fun h t => Str.le_iff.mp (h t), fun h t => Str.le_iff.mpr (h t)⟩

theorem empty_le (G : PG N) : (empty : PG N) ⊑ G := fun t => Str.empty_le (G t)

theorem Known.mono {G H : PG N} (h : G ⊑ H) {e : Eid} (he : G.Known e) : H.Known e := by
  obtain ⟨x, hx⟩ := he
  exact ⟨x, le_iff.mp h _ _ _ hx⟩

/-- **The chain supremum:** it knows an event iff some element of the chain does, with the same
node. -/
theorem csup_apply {c : PG N → Prop} (hc : chain c) {t : Nat} {n : Nat} {x : N} :
    CCPO.csup hc t n = some x ↔ ∃ G, c G ∧ G t n = some x := by
  constructor
  · intro h
    rw [← fun_csup_eq] at h
    obtain ⟨s, ⟨G, hG, rfl⟩, hs⟩ := Str.csup_eq_some (chain_apply hc t) h
    exact ⟨G, hG, hs⟩
  · rintro ⟨G, hG, hx⟩
    exact le_iff.mp (le_csup hc hG) t n x hx

/-! ## Closed graphs without gaps -/

/-- Per thread, no gaps: the known events of a thread are an initial segment of its program
order. -/
def GapFree (G : PG N) : Prop := ∀ t, Str.GapFree (G t)

/-- Closed under references: a known node refers only to known events. -/
def Closed [Refs N] (G : PG N) : Prop :=
  ∀ t n x, G t n = some x → ∀ e ∈ Refs.refs x, G.Known e

theorem adm_gapFree : admissible (GapFree : PG N → Prop) :=
  admissible_pi_apply (β := fun _ : Nat => Str N) (fun _ s => s.GapFree)
    fun _ => Str.adm_gapFree

theorem adm_closed [Refs N] : admissible (Closed : PG N → Prop) := by
  intro c hc hall t n x hx e he
  obtain ⟨G, hG, hGx⟩ := (csup_apply hc).mp hx
  exact Known.mono (le_csup hc hG) (hall G hG t n x hGx e he)

/-- **Pointwise order is prefix extension** on closed graphs without gaps: below a known event of
`G`, every program-order predecessor and every referenced event of `H` is in `G`, with the same
node. -/
theorem prefix_of_le [Refs N] {G H : PG N} (hh : G.GapFree) (hc : G.Closed) (h : G ⊑ H)
    {t : Nat} {n : Nat} {x : N} (hx : G t n = some x) :
    H t n = some x ∧
    (∀ m, m < n → ∃ y, G t m = some y ∧ H t m = some y) ∧
    (∀ e ∈ Refs.refs x, ∃ y, G e.tid e.idx = some y ∧ H e.tid e.idx = some y) := by
  refine ⟨le_iff.mp h _ _ _ hx, fun m hm => ?_, fun e he => ?_⟩
  · obtain ⟨y, hy⟩ := (hh t).known_lt hm hx
    exact ⟨y, hy, le_iff.mp h _ _ _ hy⟩
  · obtain ⟨y, hy⟩ := hc t n x hx e he
    exact ⟨y, hy, le_iff.mp h _ _ _ hy⟩

/-! ## A sequence is a one-thread graph -/

/-- The graph with the stream `s` at thread `t` and nothing elsewhere. -/
def ofStr (t : Nat) (s : Str N) : PG N := fun u => if u = t then s else Str.empty

@[simp] theorem ofStr_self (t : Nat) (s : Str N) : ofStr t s t = s := by simp [ofStr]

theorem ofStr_ne {t u : Nat} (h : u ≠ t) (s : Str N) : ofStr t s u = Str.empty := by
  simp [ofStr, h]

end PG

/-! ## Possibly infinite graphs -/

variable {Md X V O : Type}

/-- The event `e` has a label. -/
def KnownAt (lab : PG (Lab Md X V O)) (e : Eid) : Prop :=
  ∃ l, lab e.tid e.idx = some l

theorem KnownAt.mono {lab lab' : PG (Lab Md X V O)} (h : lab ⊑ lab') {e : Eid}
    (he : KnownAt lab e) : KnownAt lab' e :=
  let ⟨l, hl⟩ := he; ⟨l, PG.le_iff.mp h _ _ _ hl⟩

/-- A possibly infinite execution graph. -/
structure IG (Md X V O : Type) where
  /-- each thread's labels, a partial stream in program order -/
  lab : PG (Lab Md X V O)
  /-- `rf r = some w`: `r` reads from `w`; `none`: `r` has no source write -/
  rf : Eid → Option Eid
  /-- coherence -/
  co : Rel
  /-- reads-from relates labelled events only -/
  rf_dom : ∀ r w, rf r = some w → KnownAt lab r ∧ KnownAt lab w
  /-- coherence relates labelled events only -/
  co_dom : ∀ a b, co a b → KnownAt lab a ∧ KnownAt lab b

namespace IG

/-- Prefix extension. -/
structure Le (G H : IG Md X V O) : Prop where
  /-- each thread of `H` extends the same thread of `G` -/
  lab : G.lab ⊑ H.lab
  /-- `H` keeps the sources of `G`'s events -/
  rf : ∀ r, KnownAt G.lab r → G.rf r = H.rf r
  /-- `H` keeps the coherence between `G`'s events -/
  co : ∀ a b, KnownAt G.lab a → KnownAt G.lab b → (G.co a b ↔ H.co a b)

theorem ext' {G H : IG Md X V O} (hl : G.lab = H.lab) (hr : G.rf = H.rf) (hc : G.co = H.co) :
    G = H := by
  cases G; cases H; cases hl; cases hr; cases hc; rfl

theorem rf_none {G : IG Md X V O} {r : Eid} (h : ¬ KnownAt G.lab r) : G.rf r = none := by
  cases hr : G.rf r with
  | none => rfl
  | some w => exact absurd (G.rf_dom r w hr).1 h

instance instPartialOrder : PartialOrder (IG Md X V O) where
  rel := Le
  rel_refl := ⟨PartialOrder.rel_refl, fun _ _ => rfl, fun _ _ _ _ => Iff.rfl⟩
  rel_trans h₁ h₂ := ⟨PartialOrder.rel_trans h₁.lab h₂.lab,
    fun r hr => (h₁.rf r hr).trans (h₂.rf r (hr.mono h₁.lab)),
    fun a b ha hb => (h₁.co a b ha hb).trans (h₂.co a b (ha.mono h₁.lab) (hb.mono h₁.lab))⟩
  rel_antisymm {G H} h₁ h₂ := by
    have hl : G.lab = H.lab := PartialOrder.rel_antisymm h₁.lab h₂.lab
    refine ext' hl (funext fun r => ?_) (funext fun a => funext fun b => propext ?_)
    · by_cases hr : KnownAt G.lab r
      · exact h₁.rf r hr
      · rw [rf_none hr, rf_none (by rw [← hl]; exact hr)]
    · by_cases hab : KnownAt G.lab a ∧ KnownAt G.lab b
      · exact h₁.co a b hab.1 hab.2
      · constructor
        · intro h; exact absurd (G.co_dom a b h) hab
        · intro h; exact absurd (by rw [hl]; exact H.co_dom a b h) hab

theorem le_def {G H : IG Md X V O} : G ⊑ H ↔ Le G H := Iff.rfl

/-! ## Chain suprema -/

variable {c : IG Md X V O → Prop}

theorem chain_lab (hc : chain c) : chain (fun l => ∃ G, c G ∧ G.lab = l) := by
  rintro _ _ ⟨G, hG, rfl⟩ ⟨H, hH, rfl⟩
  rcases hc G H hG hH with h | h
  · exact .inl h.lab
  · exact .inr h.lab

theorem known_csup (hc : chain c) {e : Eid} :
    KnownAt (CCPO.csup (chain_lab hc)) e ↔ ∃ G, c G ∧ KnownAt G.lab e := by
  constructor
  · rintro ⟨l, hl⟩
    obtain ⟨_, ⟨G, hG, rfl⟩, hGl⟩ := (PG.csup_apply _).mp hl
    exact ⟨G, hG, l, hGl⟩
  · rintro ⟨G, hG, l, hl⟩
    exact ⟨l, (PG.csup_apply _).mpr ⟨G.lab, ⟨G, hG, rfl⟩, hl⟩⟩

theorem rf_agree (hc : chain c) {G H : IG Md X V O} (hG : c G) (hH : c H) {r : Eid}
    (hrG : KnownAt G.lab r) (hrH : KnownAt H.lab r) : G.rf r = H.rf r := by
  rcases hc G H hG hH with h | h
  · exact h.rf r hrG
  · exact (h.rf r hrH).symm

theorem co_agree (hc : chain c) {G H : IG Md X V O} (hG : c G) (hH : c H) {a b : Eid}
    (haG : KnownAt G.lab a) (hbG : KnownAt G.lab b) (haH : KnownAt H.lab a)
    (hbH : KnownAt H.lab b) : G.co a b ↔ H.co a b := by
  rcases hc G H hG hH with h | h
  · exact h.co a b haG hbG
  · exact (h.co a b haH hbH).symm

/-- Two events known somewhere in a chain are known together in one element. -/
theorem known_both (hc : chain c) {G H : IG Md X V O} (hG : c G) (hH : c H) {a b : Eid}
    (ha : KnownAt G.lab a) (hb : KnownAt H.lab b) :
    ∃ K, c K ∧ KnownAt K.lab a ∧ KnownAt K.lab b := by
  rcases hc G H hG hH with h | h
  · exact ⟨H, hH, ha.mono h.lab, hb⟩
  · exact ⟨G, hG, ha, hb.mono h.lab⟩

open Classical in
/-- Reads-from of the supremum: as in any element that knows the read. -/
noncomputable def supRf (c : IG Md X V O → Prop) (r : Eid) : Option Eid :=
  if h : ∃ G, c G ∧ KnownAt G.lab r then (Classical.choose h).rf r else none

theorem supRf_eq (hc : chain c) {G : IG Md X V O} (hG : c G) {r : Eid}
    (hr : KnownAt G.lab r) : supRf c r = G.rf r := by
  have h : ∃ G, c G ∧ KnownAt G.lab r := ⟨G, hG, hr⟩
  unfold supRf
  split
  · next h' => exact rf_agree hc (Classical.choose_spec h').1 hG (Classical.choose_spec h').2 hr
  · next hn => exact absurd h hn

/-- The supremum of a chain: the union of its elements. -/
noncomputable def sup (c : IG Md X V O → Prop) (hc : chain c) : IG Md X V O where
  lab := CCPO.csup (chain_lab hc)
  rf := supRf c
  co a b := ∃ G, c G ∧ KnownAt G.lab a ∧ KnownAt G.lab b ∧ G.co a b
  rf_dom r w h := by
    have hex : ∃ G, c G ∧ KnownAt G.lab r := by
      refine Classical.byContradiction fun hn => ?_
      unfold supRf at h
      split at h
      · next h' => exact hn h'
      · cases h
    obtain ⟨G, hG, hr⟩ := hex
    rw [supRf_eq hc hG hr] at h
    have := G.rf_dom r w h
    exact ⟨(known_csup hc).mpr ⟨G, hG, this.1⟩, (known_csup hc).mpr ⟨G, hG, this.2⟩⟩
  co_dom a b := fun ⟨G, hG, ha, hb, _⟩ =>
    ⟨(known_csup hc).mpr ⟨G, hG, ha⟩, (known_csup hc).mpr ⟨G, hG, hb⟩⟩

theorem le_sup (hc : chain c) {G : IG Md X V O} (hG : c G) : G ⊑ sup c hc :=
  ⟨le_csup (chain_lab hc) ⟨G, hG, rfl⟩, fun _ hr => (supRf_eq hc hG hr).symm,
    fun _ _ ha hb => ⟨fun h => ⟨G, hG, ha, hb, h⟩,
      fun ⟨_, hH, ha', hb', h⟩ => (co_agree hc hH hG ha' hb' ha hb).mp h⟩⟩

theorem sup_le (hc : chain c) {U : IG Md X V O} (hall : ∀ G, c G → G ⊑ U) : sup c hc ⊑ U := by
  refine ⟨csup_le (chain_lab hc) ?_, fun r hr => ?_, fun a b ha hb => ?_⟩
  · rintro _ ⟨G, hG, rfl⟩; exact (hall G hG).lab
  · obtain ⟨G, hG, hrG⟩ := (known_csup hc).mp hr
    show supRf c r = U.rf r
    rw [supRf_eq hc hG hrG]; exact (hall G hG).rf r hrG
  · obtain ⟨G₁, hG₁, ha₁⟩ := (known_csup hc).mp ha
    obtain ⟨G₂, hG₂, hb₂⟩ := (known_csup hc).mp hb
    obtain ⟨K, hK, haK, hbK⟩ := known_both hc hG₁ hG₂ ha₁ hb₂
    constructor
    · rintro ⟨H, hH, haH, hbH, h⟩; exact ((hall H hH).co a b haH hbH).mp h
    · intro h; exact ⟨K, hK, haK, hbK, ((hall K hK).co a b haK hbK).mpr h⟩

instance instCCPO : CCPO (IG Md X V O) where
  has_csup hc := ⟨sup _ hc, fun _ => ⟨fun h _ hG => PartialOrder.rel_trans (le_sup hc hG) h,
    fun h => sup_le hc h⟩⟩

theorem csup_eq (hc : chain c) : CCPO.csup hc = sup c hc :=
  is_sup_unique (CCPO.csup_spec hc) fun _ => ⟨fun h _ hG => PartialOrder.rel_trans (le_sup hc hG) h,
    fun h => sup_le hc h⟩

end IG

/-! ## Finite graphs inside infinite ones -/

open Classical in
/-- A finite graph as a possibly infinite one. -/
noncomputable def IG.ofGraph (H : Graph Md X V O) : IG Md X V O where
  lab t i := H.lab ⟨t, i⟩
  rf r := if H.mem r ∧ ∃ w, H.rf r = some w ∧ H.mem w then H.rf r else none
  co a b := H.co a b ∧ H.mem a ∧ H.mem b
  rf_dom r w h := by
    split at h
    · next hc =>
      obtain ⟨hr, w', hw', hmw⟩ := hc
      rw [hw'] at h; cases h
      exact ⟨Option.isSome_iff_exists.mp hr, Option.isSome_iff_exists.mp hmw⟩
    · cases h
  co_dom a b h := ⟨Option.isSome_iff_exists.mp h.2.1, Option.isSome_iff_exists.mp h.2.2⟩

theorem known_ofGraph {H : Graph Md X V O} {e : Eid} :
    KnownAt (IG.ofGraph H).lab e ↔ H.mem e :=
  ⟨fun ⟨l, hl⟩ => by
    show (H.lab e).isSome = true
    rw [show H.lab e = some l from hl]; rfl,
   fun h => Option.isSome_iff_exists.mp h⟩

/-- **A restriction closed under reads-from lies below the graph.** It is a closed finite prefix
when the restriction is also closed under program order (`IG.ofGraph_restrict_prefix`). -/
theorem IG.ofGraph_restrict_le (H : Graph Md X V O) (n : Nat → Nat)
    (hcl : ∀ r w, H.rf r = some w → r.idx < n r.tid → w.idx < n w.tid) :
    IG.ofGraph (H.restrict n) ⊑ IG.ofGraph H := by
  refine ⟨?_, fun r hr => ?_, fun a b ha hb => ?_⟩
  · rw [PG.le_iff]
    intro t i l hl
    change (H.restrict n).lab ⟨t, i⟩ = some l at hl
    rw [Graph.lab_restrict] at hl
    split at hl
    · exact hl
    · cases hl
  · rw [known_ofGraph, Graph.mem_restrict] at hr
    obtain ⟨hmr, hrn⟩ := hr
    have hmr' : (H.restrict n).mem r := (Graph.mem_restrict n r).mpr ⟨hmr, hrn⟩
    have hrf : (H.restrict n).rf r = H.rf r := by simp [Graph.restrict, hrn]
    simp only [IG.ofGraph]
    rw [hrf]
    cases hw : H.rf r with
    | none => simp
    | some w =>
      by_cases hmw : H.mem w
      · have hmw' : (H.restrict n).mem w :=
          (Graph.mem_restrict n w).mpr ⟨hmw, hcl r w hw hrn⟩
        simp [hmr', hmw', hmr, hmw]
      · have hmw' : ¬ (H.restrict n).mem w := fun h => hmw ((Graph.mem_restrict n w).mp h).1
        simp [hmr', hmw', hmr, hmw]
  · rw [known_ofGraph, Graph.mem_restrict] at ha hb
    show ((H.restrict n).co a b ∧ (H.restrict n).mem a ∧ (H.restrict n).mem b) ↔
      (H.co a b ∧ H.mem a ∧ H.mem b)
    rw [Graph.mem_restrict, Graph.mem_restrict]
    show ((H.co a b ∧ a.idx < n a.tid ∧ b.idx < n b.tid) ∧ _ ∧ _) ↔ _
    exact ⟨fun ⟨⟨h, _⟩, _⟩ => ⟨h, ha.1, hb.1⟩, fun ⟨h, _⟩ => ⟨⟨h, ha.2, hb.2⟩, ha, hb⟩⟩

/-! ## Compactness -/

/-- Finitely many events known in a chain's supremum are known together in one element. -/
theorem known_list {c : IG Md X V O → Prop} (hc : chain c) (hne : ∃ G, c G) :
    ∀ (L : List Eid), (∀ e ∈ L, KnownAt (IG.sup c hc).lab e) →
      ∃ G, c G ∧ ∀ e ∈ L, KnownAt G.lab e
  | [], _ => let ⟨G, hG⟩ := hne; ⟨G, hG, fun _ h => by cases h⟩
  | e :: L, h => by
    obtain ⟨G₁, hG₁, hL⟩ := known_list hc hne L fun e' he' => h e' (by simp [he'])
    obtain ⟨G₂, hG₂, he⟩ := (IG.known_csup hc).mp (h e (by simp))
    rcases hc G₁ G₂ hG₁ hG₂ with hle | hle
    · refine ⟨G₂, hG₂, fun e' he' => ?_⟩
      rcases List.mem_cons.mp he' with rfl | he'
      · exact he
      · exact (hL e' he').mono hle.lab
    · refine ⟨G₁, hG₁, fun e' he' => ?_⟩
      rcases List.mem_cons.mp he' with rfl | he'
      · exact he.mono hle.lab
      · exact hL e' he'

/-- **Finite graphs are compact**: one below a chain's supremum is below an element. -/
theorem compact (H : Graph Md X V O) {c : IG Md X V O → Prop} (hc : chain c)
    (hne : ∃ G, c G) (h : IG.ofGraph H ⊑ IG.sup c hc) : ∃ G, c G ∧ IG.ofGraph H ⊑ G := by
  obtain ⟨G, hG, hall⟩ := known_list hc hne H.events fun e he =>
    (known_ofGraph.mpr ((Graph.mem_events e).mp he)).mono h.lab
  have hknown : ∀ e, KnownAt (IG.ofGraph H).lab e → KnownAt G.lab e := fun e he =>
    hall e ((Graph.mem_events e).mpr (known_ofGraph.mp he))
  have hGs := IG.le_sup hc hG
  refine ⟨G, hG, ⟨?_, fun r hr => ?_, fun a b ha hb => ?_⟩⟩
  · rw [PG.le_iff]
    intro t i l hl
    obtain ⟨l', hl'⟩ := hknown ⟨t, i⟩ ⟨l, hl⟩
    have h1 := PG.le_iff.mp h.lab t i l hl
    have h2 := PG.le_iff.mp hGs.lab t i l' hl'
    rw [h1] at h2; cases h2; exact hl'
  · rw [h.rf r hr]; exact (hGs.rf r (hknown r hr)).symm
  · rw [h.co a b ha hb]; exact (hGs.co a b (hknown a ha) (hknown b hb)).symm

/-! ## Program order, reads-from and well-formedness of possibly infinite graphs -/

namespace IG

/-- The immediate `po ∪ rf` edges, as `Graph.porfStep`: program order's immediate edges between two
known events, read off their names and labels (`Lab.poEdge`), and reads-from. -/
def porfStep (G : IG Md X V O) : Rel := fun a b =>
  (∃ la lb, G.lab a.tid a.idx = some la ∧ G.lab b.tid b.idx = some lb ∧ Lab.poEdge a la b lb) ∨
    G.rf b = some a

/-- **The edges grow with the graph**: an edge of `G` is an edge of every graph above it. -/
theorem porfStep_mono {G H : IG Md X V O} (h : G ⊑ H) {a b : Eid} (hab : G.porfStep a b) :
    H.porfStep a b := by
  have hl := fun {t i l} (hx : G.lab t i = some l) => PG.le_iff.mp h.lab t i l hx
  rcases hab with ⟨la, lb, ha, hb, he⟩ | hr
  · exact .inl ⟨la, lb, hl ha, hl hb, he⟩
  · exact .inr ((h.rf b (G.rf_dom b a hr).1).symm.trans hr)

/-- `e` is known with a label that passes `p`. -/
def Has (G : IG Md X V O) (p : Lab Md X V O → Bool) (e : Eid) : Prop :=
  ∃ l, G.lab e.tid e.idx = some l ∧ p l = true

/-- `a` and `b` access the same location. -/
def SameLoc (G : IG Md X V O) (a b : Eid) : Prop :=
  ∃ x, (G.lab a.tid a.idx).bind Lab.loc? = some x ∧ (G.lab b.tid b.idx).bind Lab.loc? = some x

/-- **Well-formedness**, as `Graph.Wf`: reads-from goes from a write to a read of its location,
and coherence is, per location, a strict total order on the known writes. Without it an event
with an ill-formed reads-from or coherence lies in no well-formed finite prefix, so
`ConsistentInfWf` would never check it (`ConsistentInf`). -/
structure Wf (G : IG Md X V O) : Prop where
  /-- a read reads from a write to its location -/
  rf_dom : ∀ r w, G.rf r = some w → G.Has Lab.isR r ∧ G.Has Lab.isW w ∧ G.SameLoc r w
  /-- coherence orders writes to one location only -/
  co_dom : ∀ a b, G.co a b → G.Has Lab.isW a ∧ G.Has Lab.isW b ∧ G.SameLoc a b
  /-- coherence is irreflexive -/
  co_irrefl : ∀ a, ¬ G.co a a
  /-- coherence is transitive -/
  co_trans : ∀ a b c, G.co a b → G.co b c → G.co a c
  /-- coherence orders any two known writes to one location -/
  co_total : ∀ a b, G.Has Lab.isW a → G.Has Lab.isW b → G.SameLoc a b → a ≠ b →
    G.co a b ∨ G.co b a

theorem Has.known {G : IG Md X V O} {p : Lab Md X V O → Bool} {e : Eid} (h : G.Has p e) :
    KnownAt G.lab e :=
  let ⟨l, hl, _⟩ := h; ⟨l, hl⟩

theorem Has.mono {G H : IG Md X V O} (h : G ⊑ H) {p : Lab Md X V O → Bool} {e : Eid}
    (he : G.Has p e) : H.Has p e :=
  let ⟨l, hl, hp⟩ := he; ⟨l, PG.le_iff.mp h.lab _ _ _ hl, hp⟩

/-- Below a graph, a known event has the graph's label. -/
theorem lab_eq_of_le {G H : IG Md X V O} (h : G ⊑ H) {e : Eid} (he : KnownAt G.lab e) :
    G.lab e.tid e.idx = H.lab e.tid e.idx :=
  let ⟨_, hl⟩ := he; hl.trans (PG.le_iff.mp h.lab _ _ _ hl).symm

theorem Has.of_le {G H : IG Md X V O} (h : G ⊑ H) {p : Lab Md X V O → Bool} {e : Eid}
    (hk : KnownAt G.lab e) (he : H.Has p e) : G.Has p e := by
  obtain ⟨l, hl, hp⟩ := he
  exact ⟨l, (lab_eq_of_le h hk).trans hl, hp⟩

theorem SameLoc.mono {G H : IG Md X V O} (h : G ⊑ H) {a b : Eid} (ha : KnownAt G.lab a)
    (hb : KnownAt G.lab b) : G.SameLoc a b ↔ H.SameLoc a b := by
  unfold SameLoc; rw [lab_eq_of_le h ha, lab_eq_of_le h hb]

/-- **Well-formedness is admissible**: the union of a chain of well-formed graphs is one. -/
theorem adm_wf : admissible (Wf : IG Md X V O → Prop) := by
  intro c hc hall
  rw [csup_eq]
  have up {G : IG Md X V O} (hG : c G) := le_sup hc hG
  -- two events known in the supremum are known together in an element of the chain
  have two {a b : Eid} (ha : KnownAt (sup c hc).lab a) (hb : KnownAt (sup c hc).lab b) :
      ∃ K, c K ∧ KnownAt K.lab a ∧ KnownAt K.lab b :=
    let ⟨_, hG, ha⟩ := (known_csup hc).mp ha
    let ⟨_, hH, hb⟩ := (known_csup hc).mp hb
    known_both hc hG hH ha hb
  refine ⟨fun r w h => ?_, fun a b h => ?_, fun a h => ?_, fun a b d h₁ h₂ => ?_,
    fun a b ha hb hab hne => ?_⟩
  · obtain ⟨G, hG, hr⟩ : ∃ G, c G ∧ KnownAt G.lab r := by
      refine Classical.byContradiction fun hn => ?_
      change supRf c r = some w at h
      unfold supRf at h; split at h
      · next h' => exact hn h'
      · cases h
    have h' : G.rf r = some w := (supRf_eq hc hG hr).symm.trans h
    obtain ⟨h1, h2, h3⟩ := (hall G hG).rf_dom r w h'
    exact ⟨h1.mono (up hG), h2.mono (up hG), (SameLoc.mono (up hG) h1.known h2.known).mp h3⟩
  · obtain ⟨G, hG, -, -, h⟩ := h
    obtain ⟨h1, h2, h3⟩ := (hall G hG).co_dom a b h
    exact ⟨h1.mono (up hG), h2.mono (up hG), (SameLoc.mono (up hG) h1.known h2.known).mp h3⟩
  · obtain ⟨G, hG, -, -, h⟩ := h
    exact (hall G hG).co_irrefl a h
  · obtain ⟨G₁, hG₁, ha₁, hb₁, h₁⟩ := h₁
    obtain ⟨G₂, hG₂, hb₂, hd₂, h₂⟩ := h₂
    -- both edges hold in the larger of the two elements
    have key : ∀ {K L : IG Md X V O}, c K → c L → K ⊑ L → KnownAt K.lab a → KnownAt K.lab b →
        K.co a b → KnownAt L.lab b → KnownAt L.lab d → L.co b d → (sup c hc).co a d :=
      fun hK hL hKL ha hb h₁ _ hd h₂ =>
        ⟨_, hL, ha.mono hKL.lab, hd, (hall _ hL).co_trans a b d ((hKL.co a b ha hb).mp h₁) h₂⟩
    rcases hc G₁ G₂ hG₁ hG₂ with hle | hle
    · exact key hG₁ hG₂ hle ha₁ hb₁ h₁ hb₂ hd₂ h₂
    · exact ⟨G₁, hG₁, ha₁, hd₂.mono hle.lab,
        (hall G₁ hG₁).co_trans a b d h₁ ((hle.co b d hb₂ hd₂).mp h₂)⟩
  · obtain ⟨K, hK, haK, hbK⟩ := two ha.known hb.known
    have hK' := up hK
    rcases (hall K hK).co_total a b (ha.of_le hK' haK) (hb.of_le hK' hbK)
        ((SameLoc.mono hK' haK hbK).mpr hab) hne with h | h
    · exact .inl ⟨K, hK, haK, hbK, h⟩
    · exact .inr ⟨K, hK, hbK, haK, h⟩

end IG

/-- The edges of a finite graph as a possibly infinite one are edges of the finite graph … -/
theorem porfStep_of_ofGraph {H : Graph Md X V O} {a b : Eid} (h : (IG.ofGraph H).porfStep a b) :
    H.porfStep a b :=
  h.imp Graph.poStep_iff_poEdge.mpr fun hr => by
    simp only [IG.ofGraph] at hr
    split at hr
    · exact hr
    · cases hr

/-- … and, for a well-formed one, conversely. -/
theorem IG.ofGraph_porfStep {H : Graph Md X V O} (hW : H.Wf) {a b : Eid} (h : H.porfStep a b) :
    (IG.ofGraph H).porfStep a b :=
  h.imp Graph.poStep_iff_poEdge.mp fun hr => by
    show (if H.mem b ∧ ∃ w, H.rf b = some w ∧ H.mem w then H.rf b else none) = some a
    have hm := Graph.mem_of_rf hW hr
    split
    · exact hr
    · next hn => exact absurd ⟨hm.1, a, hr, hm.2⟩ hn

/-- A well-formed finite graph is a well-formed possibly infinite one. -/
theorem IG.ofGraph_wf {H : Graph Md X V O} (hW : H.Wf) : (IG.ofGraph H).Wf := by
  have has : ∀ {p e}, H.has p e → (IG.ofGraph H).Has p e := fun h => h
  have hrf : ∀ {r w}, (IG.ofGraph H).rf r = some w → H.rf r = some w := fun {r w} h => by
    simp only [IG.ofGraph] at h; split at h
    · exact h
    · cases h
  refine ⟨fun r w h => ?_, fun a b h => ?_, fun a h => hW.co_irrefl a h.1,
    fun a b d h₁ h₂ => ⟨hW.co_trans a b d h₁.1 h₂.1, h₁.2.1, h₂.2.2⟩,
    fun a b ha hb hab hne => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hW.rf_dom r w (hrf h)
    exact ⟨has h1, has h2, h3⟩
  · obtain ⟨h1, h2, h3⟩ := hW.co_dom a b h.1
    exact ⟨has h1, has h2, h3⟩
  · have hm : ∀ {e}, (IG.ofGraph H).Has Lab.isW e → H.mem e := fun h =>
      Graph.mem_of_has (p := Lab.isW) h
    rcases hW.co_total a b ha hb hab hne with h | h
    · exact .inl ⟨h, hm ha, hm hb⟩
    · exact .inr ⟨h, hm hb, hm ha⟩

/-! ## Closed finite prefixes -/

/-- **`H` is a closed finite prefix of `G`**: it lies below `G`, and keeps, with every event it
keeps, that event's immediate `po ∪ rf` predecessors in `G`: the reads' sources, the synchronising
`spawn` of every thread it has an event of, the synchronising `spawn` and every event of a thread it
has a `join` of, the source of every failed-join edge into an event it has, and every synchronising
arrival and drop of a barrier phase it has a leave of.
On a finite graph these are its closed prefixes (`Graph.PorfClosed`; `IG.ofGraph_restrict_prefix`,
`PrefixOf.porfClosed`). Closure under reads-from alone is not enough: cross-thread program order
exists only through labels (synchronising `spawn`s, `join`s, failed joins, a barrier's synchronising
arrivals and drops and its leaves), so a prefix keeping a thread's events but not its `spawn` would
lose them. -/
structure PrefixOf (H : Graph Md X V O) (G : IG Md X V O) : Prop where
  /-- `H` lies below `G` -/
  le : IG.ofGraph H ⊑ G
  /-- an immediate `po ∪ rf` predecessor in `G` of an event of `H` is in `H` -/
  closed : ∀ a b, G.porfStep a b → H.mem b → H.mem a

/-- A closed prefix of a graph is a closed prefix of every graph between it and that graph. -/
theorem PrefixOf.of_le {H : Graph Md X V O} {G G' : IG Md X V O} (h : PrefixOf H G')
    (hle : IG.ofGraph H ⊑ G) (hG : G ⊑ G') : PrefixOf H G :=
  ⟨hle, fun a b hab hb => h.closed a b (IG.porfStep_mono hG hab) hb⟩

/-- **A closed prefix of a finite graph is below it**, as a possibly infinite graph. -/
theorem IG.ofGraph_restrict_prefix {H : Graph Md X V O} (hW : H.Wf) {n : Nat → Nat}
    (hn : H.PorfClosed n) : PrefixOf (H.restrict n) (IG.ofGraph H) := by
  refine ⟨IG.ofGraph_restrict_le H n hn.rfClosed, fun a b h hb => ?_⟩
  have h' := porfStep_of_ofGraph h
  rw [Graph.mem_restrict] at hb ⊢
  exact ⟨(Graph.mem_of_porfStep hW h').1, hn a b h' hb.2⟩

/-- **Conversely, a well-formed closed finite prefix of a well-formed finite graph is the closed
prefix with its thread lengths**: same labels, reads-from and coherence. -/
theorem PrefixOf.porfClosed {G H : Graph Md X V O} (hG : G.Wf) (hW : H.Wf)
    (h : PrefixOf H (IG.ofGraph G)) :
    G.PorfClosed H.len ∧ H.lab = (G.restrict H.len).lab ∧ H.rf = (G.restrict H.len).rf ∧
      H.co = (G.restrict H.len).co := by
  have hlab : ∀ {e}, H.mem e → G.lab e = H.lab e := fun {e} he => by
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp he
    exact (PG.le_iff.mp h.le.lab e.tid e.idx l hl).trans hl.symm
  have hmem : ∀ {e}, H.mem e → G.mem e := fun he => by
    unfold Graph.mem; rw [hlab he]; exact he
  have hrfG : ∀ r, G.mem r → (IG.ofGraph G).rf r = G.rf r := fun r hr => by
    simp only [IG.ofGraph]; split
    · rfl
    · next hn =>
      cases hw : G.rf r with
      | none => rfl
      | some w => exact absurd ⟨hr, w, hw, (Graph.mem_of_rf hG hw).2⟩ hn
  have hrfH : ∀ r, H.mem r → (IG.ofGraph H).rf r = H.rf r := fun r hr => by
    simp only [IG.ofGraph]; split
    · rfl
    · next hn =>
      cases hw : H.rf r with
      | none => rfl
      | some w => exact absurd ⟨hr, w, hw, (Graph.mem_of_rf hW hw).2⟩ hn
  have hlt : ∀ {e}, H.mem e ↔ e.idx < H.len e.tid := Graph.mem_iff _
  refine ⟨fun a b hab hb => hlt.mp (h.closed a b (IG.ofGraph_porfStep hG hab) (hlt.mpr hb)),
    funext fun e => ?_, funext fun r => ?_, funext fun a => funext fun b => propext ?_⟩
  · rw [Graph.lab_restrict]
    split
    · next he => exact (hlab (hlt.mpr he)).symm
    · next he =>
      cases hl : H.lab e with
      | none => rfl
      | some l => exact absurd (hlt.mp (Graph.mem_of_lab hl)) he
  · rw [Graph.rf_restrict]
    split
    · next hr =>
      have hr' := hlt.mpr hr
      rw [← hrfH r hr', h.le.rf r (known_ofGraph.mpr hr'), hrfG r (hmem hr')]
    · next hr =>
      cases hw : H.rf r with
      | none => rfl
      | some w => exact absurd (hlt.mp (Graph.mem_of_rf hW hw).1) hr
  · show H.co a b ↔ G.co a b ∧ a.idx < H.len a.tid ∧ b.idx < H.len b.tid
    constructor
    · intro hab
      have ha := Graph.mem_of_has (hW.co_dom a b hab).1
      have hb := Graph.mem_of_has (hW.co_dom a b hab).2.1
      have := (h.le.co a b (known_ofGraph.mpr ha) (known_ofGraph.mpr hb)).mp ⟨hab, ha, hb⟩
      exact ⟨this.1, hlt.mp ha, hlt.mp hb⟩
    · rintro ⟨hab, ha, hb⟩
      have ha := hlt.mpr ha; have hb := hlt.mpr hb
      exact ((h.le.co a b (known_ofGraph.mpr ha) (known_ofGraph.mpr hb)).mpr
        ⟨hab, hmem ha, hmem hb⟩).1

/-! ## Consistency of possibly infinite graphs -/

/-- Every well-formed closed finite prefix of `G` satisfies the model. -/
def ConsistentInfWf (Mdl : Graph Md X V O → Prop) (G : IG Md X V O) : Prop :=
  ∀ H, H.Wf → PrefixOf H G → Mdl H

/-- **Consistency of a possibly infinite graph**: it is well-formed, and the model accepts each
of its well-formed closed finite prefixes. The model checks every event that lies in some finite
closed prefix. An event outside all of them (after the `join` of a thread with infinitely many
events, or with infinitely many `spawn`s of its thread) is checked only by `IG.Wf`; an event of a
run comes after finitely many events, so the graph of a run has none. -/
def ConsistentInf (Mdl : Graph Md X V O → Prop) (G : IG Md X V O) : Prop :=
  G.Wf ∧ ConsistentInfWf Mdl G

/-- **Consistency read off well-formed closed finite prefixes is admissible**, for a model that
accepts the well-formed graphs with no event (`h0`). -/
theorem adm_consistentInfWf (Mdl : Graph Md X V O → Prop)
    (h0 : ∀ H : Graph Md X V O, H.Wf → (∀ e, ¬ H.mem e) → Mdl H) :
    admissible (ConsistentInfWf Mdl) := by
  intro c hc hall H hW hH
  rw [IG.csup_eq] at hH
  by_cases hne : ∃ G, c G
  · obtain ⟨G, hG, hle⟩ := compact H hc hne hH.le
    exact hall G hG H hW (hH.of_le hle (IG.le_sup hc hG))
  · refine h0 H hW fun e he => hne ?_
    obtain ⟨G, hG, _⟩ := (IG.known_csup hc).mp ((known_ofGraph.mpr he).mono hH.le.lab)
    exact ⟨G, hG⟩

/-- **Consistency of possibly infinite graphs is admissible**, for a model that accepts the
well-formed graphs with no event (`h0`): if every graph of a chain is consistent, so is the chain's
supremum. -/
theorem adm_consistentInf (Mdl : Graph Md X V O → Prop)
    (h0 : ∀ H : Graph Md X V O, H.Wf → (∀ e, ¬ H.mem e) → Mdl H) :
    admissible (ConsistentInf Mdl) :=
  fun c hc hall => ⟨IG.adm_wf c hc fun G hG => (hall G hG).1,
    adm_consistentInfWf Mdl h0 c hc fun G hG => (hall G hG).2⟩

/-- The model reads a graph only through its labels, reads-from and coherence: not through how
`thr` lists the threads (with or without threads of no event at its end). A model defined by
relations over events has it. -/
def ReadsEvents (Mdl : Graph Md X V O → Prop) : Prop :=
  ∀ G H : Graph Md X V O, G.lab = H.lab → G.rf = H.rf → G.co = H.co → Mdl G → Mdl H

/-- **On a well-formed finite graph, `ConsistentInfWf` is the model itself** when the model is
prefix-closed (the closed prefixes of a consistent graph are consistent, as
`GraphModel.PrefixClosed`) and reads only events. -/
theorem consistentInfWf_ofGraph (Mdl : Graph Md X V O → Prop)
    (hpc : ∀ (G : Graph Md X V O) (n : Nat → Nat), G.Wf → G.PorfClosed n → Mdl G →
      Mdl (G.restrict n))
    (hext : ReadsEvents Mdl) (G : Graph Md X V O) (hW : G.Wf) :
    ConsistentInfWf Mdl (IG.ofGraph G) ↔ Mdl G := by
  refine ⟨fun h => h G hW ⟨PartialOrder.rel_refl, fun a b hab _ =>
      (Graph.mem_of_porfStep hW (porfStep_of_ofGraph hab)).1⟩, fun h H hH hP => ?_⟩
  obtain ⟨hn, hl, hr, hc⟩ := hP.porfClosed hW hH
  exact hext _ H hl.symm hr.symm hc.symm (hpc G _ hW hn h)

/-- **On a well-formed finite graph, `ConsistentInf` is the model itself**, under the same
hypotheses. -/
theorem consistentInf_ofGraph (Mdl : Graph Md X V O → Prop)
    (hpc : ∀ (G : Graph Md X V O) (n : Nat → Nat), G.Wf → G.PorfClosed n → Mdl G →
      Mdl (G.restrict n))
    (hext : ReadsEvents Mdl) (G : Graph Md X V O) (hW : G.Wf) :
    ConsistentInf Mdl (IG.ofGraph G) ↔ Mdl G :=
  ⟨fun h => (consistentInfWf_ofGraph Mdl hpc hext G hW).mp h.2,
   fun h => ⟨IG.ofGraph_wf hW, (consistentInfWf_ofGraph Mdl hpc hext G hW).mpr h⟩⟩

/-! ### Why the quantifier is over well-formed graphs -/

/-- An event-free finite graph whose reads-from has a self-loop outside the members. -/
def Graph.junk : Graph Md X V O := ⟨[], fun r => some r, fun _ _ => False⟩

theorem junk_no_mem (e : Eid) : ¬ (Graph.junk : Graph Md X V O).mem e := by
  simp [Graph.mem, Graph.lab, Graph.junk]

/-- The junk graph lies below every graph: `IG.ofGraph` forgets everything outside the members. -/
theorem IG.ofGraph_junk_le (G : IG Md X V O) : IG.ofGraph (Graph.junk : Graph Md X V O) ⊑ G := by
  refine ⟨?_, ?_, ?_⟩
  · rw [PG.le_iff]; intro t i l hl
    simp [IG.ofGraph, Graph.lab, Graph.junk] at hl
  · intro r hr; exact absurd (known_ofGraph.mp hr) (junk_no_mem r)
  · intro a b ha _; exact absurd (known_ofGraph.mp ha) (junk_no_mem a)

end FVM.Concurrency
