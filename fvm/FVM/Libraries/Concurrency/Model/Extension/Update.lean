import FVM.Libraries.Concurrency.Model.Extension.Extend

/-!
# Extending a graph by a read-modify-write or a fence

`ExtOk` (`Model.Extension.Extend`) admits an update and a label with no location (docs: graphs and
models, "Extension by a sink"). An update reading
the coherence-maximal write of its location (or, when the location has no write, its initial
value; `ExtOk.update`), appended to a thread no event joins, becomes the new coherence-maximal
write (`Graph.snoc` makes every writing event coherence-last); a fence or an observable event
reads and writes nothing (`ExtOk.fence`, `ExtOk.obs`). The new event is a sink of the base
relations (`newSink_snoc`; from-reads relates no event to itself, so an update's from-reads would
lead to a coherence successor of its source, and there is none) and of program order
(`poSink_snoc`), so SC's axioms survive (`Cat.cons_of_sink`): `snoc_pre` extends by an update or a
fence as by a read or a write.

**An update appended after a write that is not coherence-maximal is never consistent**
(`not_pre_snoc_upd`): the update reads `w`, `w` has a coherence successor
`w'`, so the update from-reads `w'`, and `w'` is coherence-before the update; the update's
`atomicity` (`[U] ; (fr ∪ frNone) ; co`, `Model.Cat`) relates it to itself, and SC requires it
irreflexive (`snoc_upd_atomicity`). The same holds for an update with no source at a location that
has a write (`snoc_upd_atomicity_none`).

This is about the shape `Graph.snoc` builds, the update **coherence-last**. An update reading `w`
and placed in coherence right after `w`, before `w'`, can be consistent under SC
(`FVM.Tests.Concurrency.Model.Extension.Update`, `between`): the order in which a pool logs
events need not be the coherence order. So a decoder that names writes by coherence keys needs: keys
above every key, for its extension (every request has an answer: the coherence-last update or
write); keys **between** two keys and **below** every key, for its completeness (every consistent
graph is reached), since labels carry the value an update reads: a consistent update reading an
older write, or the initial value, has its key between or below. Under a model that accepts the
graph `lbUpd` (SC does not), this is not an artefact of one interleaving: its update is
coherence-before a write that every order of `po ∪ rf` puts before it
(`FVM.Tests.Concurrency.Model.Extension.Update`, `lbUpd`), so no schedule reaches it with keys
appended above. A plain write needs no such key, since its label does not depend on its place in
coherence. The key order with all three
is `Rat` (`DenseKeys`); `Nat` has keys above only (`nat_not_denseKeys`).
-/

namespace FVM.Concurrency

open Graph RE

variable {Md X V O : Type}

/-! ## Updates and fences -/

/-- **A fence extends every graph**: it reads nothing and writes nothing. -/
theorem ExtOk.fence {init : X → V} {G : Graph Md X V O} (m : Md) (x : X) :
    ExtOk init G (.fence m) x none where
  loc := .inl rfl
  not_spawn _ h := by cases h
  not_join _ h := by cases h
  not_bad _ := ⟨fun h => (by cases h), fun h => (by cases h)⟩
  not_bar _ _ := ⟨fun h => (by cases h), fun _ h => (by cases h)⟩
  src_some _ h := by cases h
  src_none _ h := by cases h

/-- **So does an observable event.** -/
theorem ExtOk.obs {init : X → V} {G : Graph Md X V O} (o : O) (x : X) :
    ExtOk init G (.obs o) x none where
  loc := .inl rfl
  not_spawn _ h := by cases h
  not_join _ h := by cases h
  not_bad _ := ⟨fun h => (by cases h), fun h => (by cases h)⟩
  not_bar _ _ := ⟨fun h => (by cases h), fun _ h => (by cases h)⟩
  src_some _ h := by cases h
  src_none _ h := by cases h

/-- **An update reading from a source**: a coherence-maximal write of the value it reads, or none
and the initial value when its location has no write. -/
theorem ExtOk.update {init : X → V} {G : Graph Md X V O} {m : Md} {x : X} {vr vw : V}
    {src : Option Eid} (h : ReadSrc init G x vr src) : ExtOk init G (.upd m x vr vw) x src where
  loc := .inr rfl
  not_spawn _ h := by cases h
  not_join _ h := by cases h
  not_bad _ := ⟨fun h => (by cases h), fun h => (by cases h)⟩
  not_bar _ _ := ⟨fun h => (by cases h), fun _ h => (by cases h)⟩
  src_some w hw := by
    rcases h with ⟨w', rfl, h1, h2, h3, h4⟩ | ⟨rfl, _⟩
    · cases hw; exact ⟨rfl, h1, h2, h3, h4⟩
    · cases hw
  src_none hs _ := by
    rcases h with ⟨w', rfl, _⟩ | ⟨_, h1, h2⟩
    · cases hs
    · exact ⟨h1, by rw [h2]; rfl⟩

/-! ## An update after a write that is not coherence-maximal -/

section NotMax

variable {G : Graph Md X V O} {t : Nat} {m : Md} {x : X} {vr vw : V}

/-- **An update appended reading a write that has a coherence successor breaks `atomicity`**: it
from-reads the successor, which is coherence-before it. -/
theorem snoc_upd_atomicity (hw : G.Wf) {w w' : Eid} (hx : G.loc? w = some x) (hco : G.co w w') :
    (atomicity : RE Md X V O).den (G.snoc t (.upd m x vr vw) (some w)) (G.next t) (G.next t) := by
  obtain ⟨_, hW', y, hy1, hy2⟩ := hw.co_dom w w' hco
  rw [hx] at hy1; cases hy1
  have hn' := ne_next (t := t) (mem_of_isW hW')
  refine SC.atomicity_den.mpr ⟨_, lab_snoc_next, rfl, w', .inl ⟨hn'.symm, w, rf_snoc_next, ?_⟩,
    .inr ⟨rfl, rfl, hW', hy2⟩⟩
  exact .inl hco

/-- **An update appended with no source at a location that has a write breaks `atomicity`**: it
reads before that write, which is coherence-before it. -/
theorem snoc_upd_atomicity_none {w : Eid} (hW : G.isW w) (hx : G.loc? w = some x) :
    (atomicity : RE Md X V O).den (G.snoc t (.upd m x vr vw) none) (G.next t) (G.next t) := by
  have hn := ne_next (t := t) (mem_of_isW hW)
  refine SC.atomicity_den.mpr ⟨_, lab_snoc_next, rfl, w, .inr ⟨hn.symm, rf_snoc_next,
    has_snoc_next.mpr rfl, (has_snoc_ne hn).mpr hW, x, loc_snoc_next, ?_⟩,
    .inr ⟨rfl, rfl, hW, hx⟩⟩
  rw [loc_snoc_ne hn, hx]

/-- A cat model with irreflexive `atomicity` rejects a graph where `atomicity` has a loop. -/
theorem Cat.not_cons_of_atomicity {src : Sourceless} {c : Cat Md X V O} {G' : Graph Md X V O}
    (hm : Ax.irrefl atomicity ∈ c.axs) {e : Eid} (he : (atomicity : RE Md X V O).den G' e e) :
    ¬ c.cons src G' :=
  fun h => h.2.2 _ hm e he

/-- **SC rejects an update appended after a write that is not coherence-maximal**. -/
theorem not_pre_snoc_upd {init : X → V} (hw : G.Wf) {w w' : Eid} (hx : G.loc? w = some x)
    (hco : G.co w w') :
    ¬ (SC.splitInit init : SplitModel Md X V O).pre (G.snoc t (.upd m x vr vw) (some w)) :=
  fun h => Cat.not_cons_of_atomicity (by simp [SC.cat]) (snoc_upd_atomicity hw hx hco) h.1

end NotMax

/-! ## Keys -/

/-- **A key order a decoder can always place a new write in**: a key above any key (a write or an
update made coherence-last, a decoder's extension), below any key (an update reading
the initial value of a location that has writes), and between any two (an update made
coherence-after an older write and before its successor); the last two are what the completeness
of a decoder whose updates read older writes needs. `Nat` has only
the first. -/
class DenseKeys (K : Type) [LT K] : Prop where
  /-- a key above every key -/
  above : ∀ a : K, ∃ b, a < b
  /-- a key below every key -/
  below : ∀ a : K, ∃ b, b < a
  /-- a key between any two ordered keys -/
  between : ∀ a b : K, a < b → ∃ c, a < c ∧ c < b

/-- Between two rational keys there is one: their mean. -/
theorem exists_key_between {a b : Rat} (h : a < b) : ∃ c, a < c ∧ c < b :=
  ⟨(a + b) / 2, by grind, by grind⟩

/-- Above every rational key there is one. -/
theorem exists_key_above (a : Rat) : ∃ c, a < c := ⟨a + 1, by grind⟩

/-- Below every rational key there is one. -/
theorem exists_key_below (a : Rat) : ∃ c, c < a := ⟨a - 1, by grind⟩

/-- **The rationals are dense keys.** -/
instance : DenseKeys Rat := ⟨exists_key_above, exists_key_below, fun _ _ => exists_key_between⟩

/-- **A rational key above every key of a finite list**, for a write made coherence-last. -/
theorem exists_key_above_all (ks : List Rat) : ∃ c, ∀ k ∈ ks, k < c := by
  induction ks with
  | nil => exact ⟨0, by simp⟩
  | cons k ks ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨if k < c then c else k + 1, fun k' hk' => ?_⟩
    rcases List.mem_cons.mp hk' with rfl | hk'
    · split <;> grind
    · have := hc k' hk'; split <;> grind

/-- `Nat` keys have nothing below `0`. -/
theorem nat_not_denseKeys : ¬ DenseKeys Nat := fun h =>
  let ⟨_, hb⟩ := h.below 0; Nat.not_lt_zero _ hb

end FVM.Concurrency
