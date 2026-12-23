import FVM.Libraries.Memory.Binding.DRF.Stamped
import FVM.Libraries.Memory.Binding.RaceRule

/-!
# Time-stamped executions on a graph: their races among the race rule's

A time-stamped execution (`FVM.Memory.Binding.StampedExec`) and a graph under a race rule speak of the
same accesses when a map sends each access of the execution to an event of the graph (docs:
bindings, "Time-stamped executions"). The map takes the location with the event, `ev e x`: an event
of the execution may access several locations under one time stamp, where a graph event accesses
one.

* **The execution on the graph** (`StampedExec.OnGraph`): the map is injective on the accesses to
  each location and onto the graph's accesses, and keeps the location, reading, writing, and
  synchronising, which is the rule's acting together. Happens-before is not part of it: each
  theorem takes the inclusion it needs, between two accesses to one location.
* **Races and racing reads, both ways.** When the rule's order has no edge between two accesses to
  one location that the execution's happens-before lacks, the execution's races and racing reads
  are among the graph's: a data race of the execution is a race of the graph
  (`StampedExec.OnGraph.raceR`), and a read racing in the execution is racing in the graph
  (`StampedExec.OnGraph.racyReadR`). With the converse inclusion, the converses hold
  (`StampedExec.OnGraph.dataRace`, `StampedExec.OnGraph.racy`); with both, the racing reads are the
  same (`StampedExec.OnGraph.racy_iff`).
* **DRF-SC through the graph** (`StampedExec.OnGraph.drf_sc_except`): a valid execution whose
  graph has every race at an exempt location, under a rule with no order happens-before lacks at
  the locations it does not exempt, is sequentially consistent at every other location. This is
  the direction in which a race-free run of a binding, whose rule builds its order from the run,
  makes a race-free execution.
* **Acting together is transitive** on the accesses to one location, since synchronising is: a
  rule whose acting together is not cannot have an execution on its graphs.
-/

namespace FVM.Memory.Binding

open FVM.Concurrency

namespace StampedExec

variable {E X Md V O : Type} (T : StampedExec E X)

/-- **The execution `T` on the graph `G` under the rule `r`** through `ev` (`ev e x`: the graph
event of `e`'s access to `x`): `ev` is injective on the accesses to each location and onto the
graph's accesses, and keeps the location, reading, writing, and synchronising, which for two
accesses to one location is acting together under `r`. -/
structure OnGraph (ev : E → X → Eid) (G : Graph Md X V O) (r : RaceRule Md X V O) : Prop where
  /-- two accesses to one location are two graph events -/
  inj : ∀ a b x, T.Acc a x → T.Acc b x → ev a x = ev b x → a = b
  /-- every access of the graph is one of the execution -/
  onto : ∀ g x, G.loc? g = some x → ∃ e, T.Acc e x ∧ ev e x = g
  /-- an access to `x` is a graph event that accesses `x` -/
  loc : ∀ e x, T.Acc e x → G.loc? (ev e x) = some x
  /-- it writes in the graph when it writes in the execution -/
  wr : ∀ e x, T.Acc e x → (T.wr e x ↔ G.isW (ev e x))
  /-- it reads in the graph when it reads in the execution -/
  rd : ∀ e x, T.Acc e x → (T.rd e x ↔ G.isR (ev e x))
  /-- two accesses to one location synchronise when they act together under `r` -/
  sync : ∀ a b x la lb, T.Acc a x → T.Acc b x → G.lab (ev a x) = some la →
    G.lab (ev b x) = some lb → (T.sync a b ↔ r.together (ev a x).tid la (ev b x).tid lb = true)

namespace OnGraph

variable {T} {ev : E → X → Eid} {G : Graph Md X V O} {r : RaceRule Md X V O}

theorem lab_of_acc (h : T.OnGraph ev G r) {e : E} {x : X} (he : T.Acc e x) :
    ∃ l, G.lab (ev e x) = some l :=
  let ⟨l, hl, _⟩ := Option.bind_eq_some_iff.mp (h.loc e x he)
  ⟨l, hl⟩

/-- **A write the read may see is one the graph's read may see**, when the rule's order has no
edge between accesses to one location that happens-before lacks. -/
theorem maySee (h : T.OnGraph ev G r)
    (hsub : ∀ a b x, T.Acc a x → T.Acc b x → r.hb G (ev a x) (ev b x) → T.hb a b) {x : X}
    {e w : E} (he : T.Acc e x) (hs : T.MaySee x e w) : G.MaySee (r.hb G) (ev e x) (ev w x) := by
  obtain ⟨hw, hnr, hhid⟩ := hs
  have hwa : T.Acc w x := .inr hw
  refine ⟨(h.wr w x hwa).1 hw, ⟨x, h.loc e x he, h.loc w x hwa⟩,
    fun hh => hnr (hsub _ _ _ he hwa hh), ?_⟩
  intro g hg ⟨y, hy1, hy2⟩ h1 h2
  have hgx : G.loc? g = some x := by rw [hy2, ← hy1]; exact h.loc e x he
  obtain ⟨e', he', rfl⟩ := h.onto g x hgx
  exact hhid ⟨e', (h.wr e' x he').2 hg, hsub _ _ _ hwa he' h1, hsub _ _ _ he' he h2⟩

/-- **A write the graph's read may see is one the read may see**, when happens-before has no edge
between accesses to one location that the rule's order lacks. -/
theorem exists_maySee (h : T.OnGraph ev G r)
    (hsup : ∀ a b x, T.Acc a x → T.Acc b x → T.hb a b → r.hb G (ev a x) (ev b x)) {x : X}
    {e : E} {g : Eid} (he : T.Acc e x) (hs : G.MaySee (r.hb G) (ev e x) g) :
    ∃ w, T.MaySee x e w ∧ ev w x = g := by
  obtain ⟨hgw, ⟨y, hy1, hy2⟩, hnr, hhid⟩ := hs
  have hgx : G.loc? g = some x := by rw [hy2, ← hy1]; exact h.loc e x he
  obtain ⟨w, hw, rfl⟩ := h.onto g x hgx
  refine ⟨w, ⟨(h.wr w x hw).2 hgw, fun hh => hnr (hsup _ _ _ he hw hh), ?_⟩, rfl⟩
  rintro ⟨w', hw', h1, h2⟩
  have hw'a : T.Acc w' x := .inr hw'
  exact hhid (ev w' x) ((h.wr w' x hw'a).1 hw') ⟨x, h.loc e x he, h.loc w' x hw'a⟩
    (hsup _ _ _ hw hw'a h1) (hsup _ _ _ hw'a he h2)

/-- **A data race of the execution at `x` is a race of the graph**, when the rule's order has no
edge between accesses to `x` that happens-before lacks. -/
theorem raceR (h : T.OnGraph ev G r) {x : X}
    (hsub : ∀ a b, T.Acc a x → T.Acc b x → r.hb G (ev a x) (ev b x) → T.hb a b)
    {a b : E} (hr : T.DataRace x a b) : G.RaceR r (ev a x) (ev b x) := by
  obtain ⟨hne, ha, hb, hw, hab, hba, hs⟩ := hr
  obtain ⟨la, hla⟩ := h.lab_of_acc ha
  obtain ⟨lb, hlb⟩ := h.lab_of_acc hb
  refine ⟨fun he => hne (h.inj a b x ha hb he), ⟨x, h.loc a x ha, h.loc b x hb⟩,
    hw.imp (h.wr a x ha).1 (h.wr b x hb).1, ⟨la, lb, hla, hlb, ?_⟩,
    fun hh => hab (hsub _ _ ha hb hh), fun hh => hba (hsub _ _ hb ha hh)⟩
  cases ht : r.together (ev a x).tid la (ev b x).tid lb
  · rfl
  · exact absurd ((h.sync a b x la lb ha hb hla hlb).2 ht) hs

/-- **A race of the graph between two accesses to `x` is a data race of the execution**, when
happens-before has no edge between accesses to one location that the rule's order lacks. -/
theorem dataRace (h : T.OnGraph ev G r)
    (hsup : ∀ a b x, T.Acc a x → T.Acc b x → T.hb a b → r.hb G (ev a x) (ev b x)) {x : X}
    {a b : E} (ha : T.Acc a x) (hb : T.Acc b x) (hr : G.RaceR r (ev a x) (ev b x)) :
    T.DataRace x a b := by
  obtain ⟨hne, -, hw, ⟨la, lb, hla, hlb, ht⟩, hab, hba⟩ := hr
  refine ⟨fun he => hne (by rw [he]), ha, hb, hw.imp (h.wr a x ha).2 (h.wr b x hb).2,
    fun hh => hab (hsup _ _ _ ha hb hh), fun hh => hba (hsup _ _ _ hb ha hh), fun hs => ?_⟩
  rw [(h.sync a b x la lb ha hb hla hlb).1 hs] at ht
  cases ht

/-- **A read racing in the execution is racing in the graph**, when the rule's order has no edge
between accesses to one location that happens-before lacks. -/
theorem racyReadR (h : T.OnGraph ev G r)
    (hsub : ∀ a b x, T.Acc a x → T.Acc b x → r.hb G (ev a x) (ev b x) → T.hb a b) {x : X}
    {e : E} (hr : T.rd e x) (hy : T.Racy x e) : G.RacyReadR r (ev e x) := by
  have he : T.Acc e x := .inl hr
  obtain ⟨a, b, ha, hb, hab⟩ := hy
  exact ⟨(h.rd e x he).1 hr, ev a x, ev b x,
    ha.imp (fun hae => by rw [hae]) (h.maySee hsub he),
    hb.imp (fun hbe => by rw [hbe]) (h.maySee hsub he), h.raceR (hsub · · x) hab⟩

/-- **A read racing in the graph is racing in the execution**, when happens-before has no edge
between accesses to one location that the rule's order lacks. -/
theorem racy (h : T.OnGraph ev G r)
    (hsup : ∀ a b x, T.Acc a x → T.Acc b x → T.hb a b → r.hb G (ev a x) (ev b x)) {x : X}
    {e : E} (he : T.Acc e x) (hy : G.RacyReadR r (ev e x)) : T.Racy x e := by
  obtain ⟨-, a', b', ha', hb', hab⟩ := hy
  have pull : ∀ c', (c' = ev e x ∨ G.MaySee (r.hb G) (ev e x) c') →
      ∃ c, T.Acc c x ∧ (c = e ∨ T.MaySee x e c) ∧ ev c x = c' := by
    rintro c' (rfl | hc)
    · exact ⟨e, he, .inl rfl, rfl⟩
    · obtain ⟨w, hw, rfl⟩ := h.exists_maySee hsup he hc
      exact ⟨w, .inr hw.1, .inr hw, rfl⟩
  obtain ⟨a, haa, ha, rfl⟩ := pull a' ha'
  obtain ⟨b, hba, hb, rfl⟩ := pull b' hb'
  exact ⟨a, b, ha, hb, h.dataRace hsup haa hba hab⟩

/-- **The racing reads are the race rule's**: when the rule's order and happens-before agree
between accesses to one location, a read of the execution is racing exactly when its graph event
is a racing read under the rule (`Graph.RacyReadR`). -/
theorem racy_iff (h : T.OnGraph ev G r)
    (hhb : ∀ a b x, T.Acc a x → T.Acc b x → (r.hb G (ev a x) (ev b x) ↔ T.hb a b)) {x : X}
    {e : E} (hr : T.rd e x) : T.Racy x e ↔ G.RacyReadR r (ev e x) :=
  ⟨h.racyReadR (fun a b x ha hb => (hhb a b x ha hb).1) hr,
    h.racy (fun a b x ha hb => (hhb a b x ha hb).2) (.inl hr)⟩

/-- **DRF-SC with exempt locations, through the graph** (docs: bindings, "Time-stamped
executions"): if, at every location `ex` does not exempt, the rule's order has no edge between two
accesses that happens-before lacks, and every race of the graph is at a location `ex` exempts,
every read of a valid execution at any other location takes the latest write to it before the read
in `tot`. -/
theorem drf_sc_except (h : T.OnGraph ev G r) (ex : X → Prop)
    (hsub : ∀ a b x, ¬ ex x → T.Acc a x → T.Acc b x → r.hb G (ev a x) (ev b x) → T.hb a b)
    (hv : T.Valid) (hrace : ∀ a b x, G.RaceR r a b → G.loc? a = some x → ex x)
    (x : X) (hx : ¬ ex x) : T.ScAt x :=
  T.drf_sc_except ex hv (fun y _ _ hab => Classical.byContradiction fun hy =>
    hy (hrace _ _ y (h.raceR (hsub · · y hy) hab) (h.loc _ y hab.2.1))) x hx

/-- **DRF-SC through the graph**: a valid execution whose graph has no race under a rule with no
more order is sequentially consistent at every location (`drf_sc_except` with nothing exempt). -/
theorem drf_sc (h : T.OnGraph ev G r)
    (hsub : ∀ a b x, T.Acc a x → T.Acc b x → r.hb G (ev a x) (ev b x) → T.hb a b)
    (hv : T.Valid) (hrace : ∀ a b, ¬ G.RaceR r a b) (x : X) : T.ScAt x :=
  h.drf_sc_except (fun _ => False) (fun a b x _ => hsub a b x) hv
    (fun a b _ hab _ => hrace a b hab) x id

end OnGraph

end StampedExec

end FVM.Memory.Binding
