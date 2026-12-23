import FVM.Libraries.Memory.Binding.DRF.Graph
import FVM.Libraries.Memory.WeakModels.Extension.Update
import FVM.Libraries.Memory.Binding.RaceVal

/-!
# The first race of a racy graph has an SC witness

A racy graph that a model accepts has a closed prefix whose race an SC-consistent graph shows too,
with the prefix's labels or with them but for one plain read that returns another value
(`PrefixLaws.exists_witness`, `WitnessOf`). This is the step from one graph to a program in the
DRF-SC theorem of Lahav, Vafeiadis, Kang, Hur and Dreyer (PLDI 2017) and of Boehm and Adve (PLDI
2008): the first race of an execution is a race of an SC execution of the same program. The route
is proved once, for any model and race measure that meet its laws (`PrefixLaws`), and gives the
prefix route's property of the model (`PrefixWitness`, through `PrefixLaws.prefixWitness`, both in
`FVM.Libraries.Memory.Binding.DRF.Lift`). RC11 under a rule of C11's shape meets the laws
(`RaceRule.C11.prefixLaws`), which gives RC11's forms: with races of either kind in the general
fragment (`exists_witnessA`), with data races in the narrow one (`exists_witness`). SC meets them
too (`FVM.Tests.Memory.Binding.DRF.PrefixSc`, `scLaws`).

**The laws** (`PrefixLaws`, thirteen), of a model `cons`, a measure `r` (a `RaceRule`, read through
its order `hb` and its `together`) and the class `plain` of accesses the route may move:
* the model's graphs take their sources' values and meet the sourceless rule; the model accepts
  closed prefixes, forbids `po ∪ rf` cycles, makes `hb ; eco?` irreflexive and keeps updates
  atomic;
* the measure is exact on prefixes (`RaceRule.PrefixExact`), contains program order, is
  transitive, orders nothing after a new sink of program order, ends with program order into a
  plain access that is not a fence (in a well-formed graph), and contains reads-from in a
  race-free graph of the model; a read given another value stays plain and acts together with the
  same accesses;
* graph-level DRF-SC holds, a race between two maximal events that are not plain allowed.

**The minimal racy prefix** (`exists_minFail`). Drop maximal events (no `po ∪ rf` successor) of a
racy graph while a race survives; what remains is racy, and each maximal event's removal leaves no
race. Its proper closed prefixes are then SC-consistent by the last law, and every race involves
every maximal event (`PrefixLaws.maximal_mem`): there are at most two maximal events, and a race
between them or between the only one and an earlier event. Races of a closed prefix are races of
the graph, because the measure is exact on prefixes (`raceR_restrict_iff`). RC11's minimal prefixes
(`MinRacyA` with races of either kind, `MinRacy` with data races) are the same.

**The witness** (`PrefixLaws.witness`), in three cases.
* **A maximal plain access `m` races** (with `c`). Remove `m` and append it again at the end of
  its thread (`Graph.snoc`), reading from the coherence-last write to its location and, if it
  writes, coherence-last itself (`ExtOk`). The new event is a sink of SC's relations, so the
  graph stays SC-consistent (`Cat.cons_of_sink`), and the race survives
  (`PrefixLaws.snoc_witness`): the measure orders nothing after the new sink, and the measure into
  a plain access ends with program order, which the new event shares with `m`. A write keeps its
  label; a read (or an update) reads another value, so the witness has the labels of the prefix
  but for that read, for every label the program may give it (`Lab.Recv`).
* **Otherwise no maximal event is plain; when `m` is the only one**, every other event is a
  `po ∪ rf` ancestor of it (`exists_maximal_above`), so the measure orders it before `m` or before
  `m`'s source (`PrefixLaws.hb_of_porf`, the rest of the graph being race-free), and coherence
  forces `m` to read from the coherence-last write and to be coherence-last: a later write `w`
  would be ordered before `m` or before its source, and `hb ; eco` would close a cycle. So `m` is
  a sink of SC's relations and the prefix itself is SC-consistent.
* **Two maximal events, neither plain**: every race is between them, and the last law makes the
  prefix itself SC-consistent. Under RC11 such a race is an apart race between two atomic accesses
  (message passing through a flag read at another extent, say): the prefix has no data race, and no
  reads-from edge is an apart race (a maximal event is no source), so the graph-level theorem
  (`sc_of_rc11A`) gives the law. Under a measure by which two accesses that are not plain always
  act together there is no such race, and the law is graph-level DRF-SC.

With no two atomic accesses to one location apart, the witness's race of either kind is a data
race, since its atomic labels are the prefix's (`exists_witness`).

What the program must allow (that the witness is one of its graphs) is in
`FVM.Libraries.Memory.Binding.DRF.Program`: closed prefixes of its graphs are its graphs, and a last
plain read of a thread may return any value.
-/

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type}

/-! ## Prefixes of prefixes -/

namespace Graph
variable {G : Graph Md X V O}

/-- **A closed prefix of a closed prefix is a prefix**, with the smaller lengths. -/
theorem restrict_restrict (G : Graph Md X V O) (n n' : Nat → Nat) :
    (G.restrict n).restrict n' = G.restrict (fun t => min (n t) (n' t)) := by
  simp only [restrict, Graph.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.mapIdx_mapIdx]
    congr 1; funext t l
    simp [Function.comp, List.take_take, Nat.min_comm]
  · funext r
    by_cases h1 : r.idx < n r.tid <;> by_cases h2 : r.idx < n' r.tid <;> simp [h1, h2, Nat.lt_min]
  · funext a b
    simp only [Nat.lt_min]
    apply propext
    constructor
    · rintro ⟨⟨h, ha, hb⟩, ha', hb'⟩; exact ⟨h, ⟨ha, ha'⟩, hb, hb'⟩
    · rintro ⟨h, ⟨ha, ha'⟩, hb, hb'⟩; exact ⟨⟨h, ha, hb⟩, ha', hb'⟩

/-- A well-formed graph is its prefix with all its events. -/
theorem restrict_len (hG : G.Wf) : G.restrict G.len = G := by
  have hrf : ∀ r, ¬ r.idx < G.len r.tid → G.rf r = none := fun r hr => by
    cases h : G.rf r with
    | none => rfl
    | some w => exact absurd ((mem_iff r).mp (mem_of_rf hG h).1) hr
  have hco : ∀ a b, G.co a b → a.idx < G.len a.tid ∧ b.idx < G.len b.tid := fun a b h =>
    ⟨(mem_iff a).mp (mem_of_has (hG.co_dom a b h).1),
      (mem_iff b).mp (mem_of_has (hG.co_dom a b h).2.1)⟩
  obtain ⟨thr, rf, co⟩ := G
  simp only [restrict, Graph.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_mapIdx]
    apply List.take_of_length_le
    simp [len, List.getElem?_eq_getElem h2]
  · funext r
    split
    · rfl
    · next h => exact (hrf r h).symm
  · funext a b
    exact propext ⟨fun h => h.1, fun h => ⟨h, hco a b h⟩⟩

/-- A well-formed graph is a closed prefix of itself. -/
theorem porfClosed_len (hG : G.Wf) : G.PorfClosed G.len := fun a _ h _ =>
  (mem_iff a).mp (mem_of_porfStep hG h).1

/-- A closed prefix of a closed prefix is a closed prefix. -/
theorem PorfClosed.trans (hG : G.Wf) {n n' : Nat → Nat} (hn : G.PorfClosed n)
    (hn' : (G.restrict n).PorfClosed n') : G.PorfClosed (fun t => min (n t) (n' t)) := by
  intro a b h hb
  rw [Nat.lt_min] at hb ⊢
  have ha1 := hn a b h hb.1
  have hm := mem_of_porfStep hG h
  exact ⟨ha1, hn' a b (porfStep_of_kept h ⟨hm.1, ha1⟩ ⟨hm.2, hb.1⟩) hb.2⟩

/-- `e` is **maximal**: an event with no immediate `po ∪ rf` successor. -/
def Maximal (G : Graph Md X V O) (e : Eid) : Prop := G.mem e ∧ ∀ b, ¬ G.porfStep e b

/-- A maximal event is the last of its thread. -/
theorem Maximal.last {e : Eid} (h : G.Maximal e) : e = G.lastOf e.tid := by
  have hlt := (mem_iff e).mp h.1
  have : ¬ e.idx + 1 < G.len e.tid := fun h' =>
    h.2 ⟨e.tid, e.idx + 1⟩ (.inl (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by simp, (mem_iff _).mpr h'⟩)))
  cases e; simp [lastOf] at *; omega

/-- Dropping a maximal event leaves a closed prefix. -/
theorem Maximal.porfClosed (hG : G.Wf) {e : Eid} (h : G.Maximal e) :
    G.PorfClosed (G.lensDrop e.tid) := fun _ b hab _ =>
  lt_lensDrop (mem_of_porfStep hG hab).1 fun ha => h.2 b (h.last ▸ ha ▸ hab)

theorem Maximal.lab_succ {e : Eid} (h : G.Maximal e) : G.lab ⟨e.tid, e.idx + 1⟩ = none := by
  cases hl : G.lab ⟨e.tid, e.idx + 1⟩ with
  | none => rfl
  | some l =>
    exact (h.2 ⟨e.tid, e.idx + 1⟩ (.inl (Graph.poStep_iff_union.mpr (.inl ⟨rfl, Nat.lt_succ_self _, mem_of_lab hl⟩)))).elim

/-- An event that reads and writes is an update. -/
theorem has_isU {e : Eid} (hR : G.isR e) (hW : G.isW e) : G.has Lab.isU e := by
  obtain ⟨l, hl, hr⟩ := hR
  obtain ⟨l', hl', hw⟩ := hW
  rw [hl] at hl'; cases hl'
  exact ⟨l, hl, by cases l <;> simp_all [Lab.isR, Lab.isW, Lab.isU]⟩

/-- No event joins the thread of a maximal event. -/
theorem Maximal.not_joined {e : Eid} (h : G.Maximal e) (a : Eid) :
    G.lab a ≠ some (.join e.tid) := fun ha => h.2 a (.inl (Graph.poStep_iff_union.mpr (.inr (.inr (.inl ⟨ha, h.1⟩)))))

theorem lab_dropLast_ne {t : Nat} {e : Eid} (he : e ≠ G.lastOf t) :
    (G.dropLast t).lab e = G.lab e := by
  unfold dropLast; rw [lab_restrict]
  split
  · rfl
  · next h =>
    by_cases hm : G.mem e
    · exact absurd (lt_lensDrop hm he) h
    · simp only [mem, Option.not_isSome_iff_eq_none] at hm; exact hm.symm

theorem next_dropLast {t : Nat} (h : 0 < G.len t) : (G.dropLast t).next t = G.lastOf t := by
  simp only [next, lastOf, dropLast, len_restrict, lensDrop, ↓reduceIte, Eid.mk.injEq, true_and]
  omega

/-- **Every event lies below a maximal one**, in a finite graph with no `po ∪ rf` cycle. The route
through the first racy prefix asks the model to forbid such cycles (`PrefixLaws.porf`), to find a
maximal event at all and, when there is only one, to place every other event below it; a model
that allows them (load buffering, as an instruction set's ordering model may) leaves the route
there, with no proper closed prefix around a race. The minimal failing prefix (`exists_minFail`)
needs no model at all. -/
theorem exists_maximal_above (hG : G.Wf) (hac : Acyclic G.porfStep) {y : Eid} (hy : G.mem y) :
    ∃ e, G.Maximal e ∧ (y = e ∨ Relation.TransGen G.porfStep y e) := by
  classical
  let S := G.events.filter fun z => decide (y = z ∨ Relation.TransGen G.porfStep y z)
  have hmemS : ∀ z, z ∈ S ↔ G.mem z ∧ (y = z ∨ Relation.TransGen G.porfStep y z) := fun z => by
    simp [S, mem_events]
  let r : Rel := fun a b => G.porfStep a b ∧ a ∈ S
  have hS : ∀ a b, r a b → b ∈ S := fun a b ⟨hab, ha⟩ => by
    obtain ⟨-, ha⟩ := (hmemS a).mp ha
    refine (hmemS b).mpr ⟨(mem_of_porfStep hG hab).2, .inr ?_⟩
    rcases ha with rfl | ha
    · exact .single hab
    · exact .tail ha hab
  obtain ⟨e, he, hmax⟩ := exists_maximal r S hS (Acyclic.mono (fun _ _ h => h.1) hac) y
    ((hmemS y).mpr ⟨hy, .inl rfl⟩)
  obtain ⟨hem, hye⟩ := (hmemS e).mp he
  exact ⟨e, ⟨hem, fun b hb => hmax b ⟨hb, he⟩⟩, hye⟩

/-- A path of immediate `po ∪ rf` edges is a `po ∪ rf` path. -/
theorem porf_plus_of_step {a b : Eid} (h : Relation.TransGen G.porfStep a b) :
    Rel.plus G.porf a b :=
  transGen_mono (fun _ _ h => h.elim (fun h => .inl (.single h)) .inr) h

/-- **Program order of a graph whose spawns and joins another graph has.** -/
theorem poStep_of_lab {H : Graph Md X V O} (hmem : ∀ e, H.mem e → G.mem e)
    (hsj : ∀ e l, H.lab e = some l → l.syncs = true → G.lab e = some l) :
    Rel.Sub H.poStep G.poStep := by
  intro a b h
  refine Graph.poStep_iff_union.mpr ?_
  rcases Graph.poStep_iff_union.mp h with (⟨ht, hi, hb⟩ | ⟨ha, hb⟩ | ⟨hb, ha⟩ | ⟨u, ha, hb⟩ |
    (⟨u, ha, hb⟩ | ⟨u, ha, hb⟩) |
    ⟨β, n, ⟨ha, d, hb⟩ | ⟨ha, m, k, hb, hk, hm⟩⟩)
  · exact .inl ⟨ht, hi, hmem b hb⟩
  · exact .inr (.inl ⟨hsj a _ ha rfl, hmem b hb⟩)
  · exact .inr (.inr (.inl ⟨hsj b _ hb rfl, hmem a ha⟩))
  · exact .inr (.inr (.inr (.inl ⟨u, hsj a _ ha rfl, hsj b _ hb rfl⟩)))
  · exact .inr (.inr (.inr (.inr (.inl (.inl ⟨u, hsj a _ ha rfl, hsj b _ hb rfl⟩)))))
  · exact .inr (.inr (.inr (.inr (.inl (.inr ⟨u, hsj a _ ha rfl, hsj b _ hb rfl⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr
      ⟨β, n, .inl ⟨hsj a _ ha rfl, d, hsj b _ hb rfl⟩⟩))))
  · exact .inr (.inr (.inr (.inr (.inr
      ⟨β, n, .inr ⟨hsj a _ ha rfl, m, k, hsj b _ hb rfl, hk, hm⟩⟩))))

end Graph

/-- A sourceless-read rule survives appending an event that has a source when it must. -/
theorem Sourceless.ok_snoc {src : Sourceless} {G : Graph Md X V O} {t : Nat} {l : Lab Md X V O}
    {w : Option Eid} (h : src.ok G) (hw : src = .forbidden → l.isR = true → w.isSome = true) :
    src.ok (G.snoc t l w) := by
  cases src with
  | forbidden =>
    intro r hr
    by_cases hrn : r = G.next t
    · subst hrn; rw [rf_snoc_next]; exact hw rfl (has_snoc_next.mp hr)
    · rw [rf_snoc_ne hrn]; exact h r ((has_snoc_ne hrn).mp hr)
  | anyValue => trivial

/-! ## Races of closed prefixes -/

section Races
variable [ModeClass Md] {G : Graph Md X V O} {rs : RE Md X V O}

/-- The events of a race are events of the graph. -/
theorem Graph.Race.mem {hb : Rel} {a b : Eid} (h : G.Race hb a b) : G.mem a ∧ G.mem b :=
  let ⟨_, ⟨_, ha, hb⟩, _⟩ := h; ⟨mem_of_loc? ha, mem_of_loc? hb⟩

end Races

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type}

section Races
variable [ModeClass Md] {G : Graph Md X V O} {rs : RE Md X V O}

/-- **A closed prefix has the races of the graph between its events.** -/
theorem race_restrict_iff (hrs : rs.Back) {n : Nat → Nat} (hn : G.PorfClosed n) {a b : Eid}
    (ha : a.idx < n a.tid) (hb : b.idx < n b.tid) :
    (G.restrict n).Race ((RC11.hb rs).den (G.restrict n)) a b ↔
      G.Race ((RC11.hb rs).den G) a b := by
  simp only [Graph.Race, sameLoc_restrict ha hb, Graph.isW, Graph.IsAtomic, has_restrict, ha, hb,
    and_true, hb_restrict_iff hrs hn ha hb, hb_restrict_iff hrs hn hb ha]

/-- **An apart race between events of a closed prefix is one of the graph**: the prefix keeps
their labels, locations and happens-before. -/
theorem apartRace_restrict_iff (hrs : rs.Back) {n : Nat → Nat} (hn : G.PorfClosed n) {a b : Eid}
    (ha : a.idx < n a.tid) (hb : b.idx < n b.tid) :
    (G.restrict n).ApartRace ((RC11.hb rs).den (G.restrict n)) a b ↔
      G.ApartRace ((RC11.hb rs).den G) a b := by
  simp only [Graph.ApartRace, Graph.Apart, sameLoc_restrict ha hb, Graph.isW, has_restrict, ha, hb,
    and_true, lab_restrict_of_lt ha, lab_restrict_of_lt hb, hb_restrict_iff hrs hn ha hb,
    hb_restrict_iff hrs hn hb ha]

/-- **A closed prefix has the races of either kind of the graph between its events.** -/
theorem raceA_restrict_iff (hrs : rs.Back) {n : Nat → Nat} (hn : G.PorfClosed n) {a b : Eid}
    (ha : a.idx < n a.tid) (hb : b.idx < n b.tid) :
    (G.restrict n).RaceA ((RC11.hb rs).den (G.restrict n)) a b ↔
      G.RaceA ((RC11.hb rs).den G) a b := by
  unfold Graph.RaceA
  rw [race_restrict_iff hrs hn ha hb]
  simp only [Graph.ApartRace, Graph.Apart, sameLoc_restrict ha hb, Graph.isW, has_restrict, ha, hb,
    and_true, lab_restrict_of_lt ha, lab_restrict_of_lt hb, hb_restrict_iff hrs hn ha hb,
    hb_restrict_iff hrs hn hb ha]

end Races

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type}

section Races
variable [ModeClass Md] {G : Graph Md X V O} {rs : RE Md X V O}

/-- A prefix of a graph of the general fragment is in it. -/
theorem Graph.ScModes.restrict (h : G.ScModes) (n : Nat → Nat) : (G.restrict n).ScModes :=
  fun e l hl hs => h e l (lab_of_restrict hl).2 hs

/-- A prefix of a graph of the fragment is in the fragment. -/
theorem Graph.ScSync.restrict (h : G.ScSync) (n : Nat → Nat) : (G.restrict n).ScSync :=
  ⟨fun e l hl hs => h.sc e l (lab_of_restrict hl).2 hs, fun a b la lb x ha hb =>
    h.nap a b la lb x (lab_of_restrict ha).2 (lab_of_restrict hb).2⟩

end Races

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type}

section Races
variable [ModeClass Md] {G : Graph Md X V O} {rs : RE Md X V O}

/-- **A minimal racy graph**: it has a race (under RC11's happens-before with `rs`), and dropping
any of its maximal events leaves no race. -/
def MinRacy (rs : RE Md X V O) (G : Graph Md X V O) : Prop :=
  ¬ G.RaceFree rs ∧ ∀ e, G.Maximal e → (G.dropLast e.tid).RaceFree rs

/-- **Every race of a minimal racy graph involves every maximal event**, so there are at most two
maximal events. -/
theorem MinRacy.maximal_mem (hrs : rs.Back) (hG : G.Wf) (h : MinRacy rs G) {e a b : Eid}
    (he : G.Maximal e) (hab : G.Race ((RC11.hb rs).den G) a b) : a = e ∨ b = e := by
  refine Classical.byContradiction fun hne => h.2 e he ⟨a, b, ?_⟩
  have hne' : a ≠ G.lastOf e.tid ∧ b ≠ G.lastOf e.tid :=
    ⟨fun h' => hne (.inl (he.last ▸ h')), fun h' => hne (.inr (he.last ▸ h'))⟩
  exact (race_restrict_iff hrs (he.porfClosed hG) (lt_lensDrop hab.mem.1 hne'.1)
    (lt_lensDrop hab.mem.2 hne'.2)).mpr hab

/-- **A minimal racy graph has at most two maximal events**: those of any of its races. -/
theorem MinRacy.maximal_two (hrs : rs.Back) (hG : G.Wf) (h : MinRacy rs G) :
    ∃ a b, ∀ e, G.Maximal e → e = a ∨ e = b := by
  obtain ⟨a, b, hab⟩ := Classical.not_not.mp h.1
  exact ⟨a, b, fun e he => (h.maximal_mem hrs hG he hab).imp Eq.symm Eq.symm⟩

/-- **A minimal graph without the property `F`**: `F` fails, and dropping any maximal event
restores it. -/
def MinFail (F : Graph Md X V O → Prop) (G : Graph Md X V O) : Prop :=
  ¬ F G ∧ ∀ e, G.Maximal e → F (G.dropLast e.tid)

omit [ModeClass Md] in
/-- **Every graph without the property `F` has a minimal closed prefix without it**: drop maximal
events while `F` keeps failing. -/
theorem exists_minFail (F : Graph Md X V O → Prop) :
    ∀ (k : Nat) (G : Graph Md X V O), G.size ≤ k → G.Wf → ¬ F G →
      ∃ n, G.PorfClosed n ∧ MinFail F (G.restrict n) := by
  intro k
  induction k with
  | zero =>
    intro G hs hG hr
    refine ⟨G.len, porfClosed_len hG, ?_⟩
    rw [restrict_len hG]
    exact ⟨hr, fun e he => absurd he.1 (size_eq_zero (Nat.le_zero.mp hs) e)⟩
  | succ k ih =>
    intro G hs hG hr
    by_cases hmin : MinFail F G
    · exact ⟨G.len, porfClosed_len hG, by rw [restrict_len hG]; exact hmin⟩
    · obtain ⟨e, he, hre⟩ : ∃ e, G.Maximal e ∧ ¬ F (G.dropLast e.tid) :=
        Classical.byContradiction fun hno => hmin ⟨hr, fun e he =>
          Classical.byContradiction fun h => hno ⟨e, he, h⟩⟩
      have hcl := he.porfClosed hG
      have hsz := size_dropLast (G := G) (t := e.tid) (by have := (mem_iff e).mp he.1; omega)
      obtain ⟨n, hn, hm⟩ := ih (G.dropLast e.tid) (by omega) (hG.restrict hcl.rfClosed) hre
      exact ⟨_, hcl.trans hG hn, by rw [← restrict_restrict]; exact hm⟩

/-- **Every racy graph has a minimal racy closed prefix.** -/
theorem exists_minRacy (k : Nat) (G : Graph Md X V O) (hs : G.size ≤ k) (hG : G.Wf)
    (hr : ¬ G.RaceFree rs) : ∃ n, G.PorfClosed n ∧ MinRacy rs (G.restrict n) :=
  exists_minFail (·.RaceFree rs) k G hs hG hr

/-- **A minimal graph with a race of either kind**: it has a data race or an apart race (under
RC11's happens-before with `rs`), and dropping any of its maximal events leaves neither. -/
def MinRacyA (rs : RE Md X V O) (G : Graph Md X V O) : Prop := MinFail (·.RaceFreeA rs) G

/-- **Every race of either kind of a minimal graph with one involves every maximal event**, so
there are at most two maximal events. -/
theorem MinRacyA.maximal_mem (hrs : rs.Back) (hG : G.Wf) (h : MinRacyA rs G) {e a b : Eid}
    (he : G.Maximal e) (hab : G.RaceA ((RC11.hb rs).den G) a b) : a = e ∨ b = e := by
  refine Classical.byContradiction fun hne => h.2 e he a b ?_
  have hne' : a ≠ G.lastOf e.tid ∧ b ≠ G.lastOf e.tid :=
    ⟨fun h' => hne (.inl (he.last ▸ h')), fun h' => hne (.inr (he.last ▸ h'))⟩
  exact (raceA_restrict_iff hrs (he.porfClosed hG) (lt_lensDrop hab.mem.1 hne'.1)
    (lt_lensDrop hab.mem.2 hne'.2)).mpr hab

/-- **Every graph with a race of either kind has a minimal closed prefix with one.** -/
theorem exists_minRacyA (G : Graph Md X V O) (hG : G.Wf) (hr : ¬ G.RaceFreeA rs) :
    ∃ n, G.PorfClosed n ∧ MinRacyA rs (G.restrict n) :=
  exists_minFail (·.RaceFreeA rs) _ G (Nat.le_refl _) hG hr

end Races

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type}

/-! ## The witness -/

/-- `G`'s labels, with `m`'s replaced by `l`. -/
def Graph.labWith (G : Graph Md X V O) (m : Eid) (l : Lab Md X V O) :
    Eid → Option (Lab Md X V O) :=
  fun e => if e = m then some l else G.lab e

/-- **`l'` is the read `l` returning `v`**: a read or an update of the same mode and location as
`l`, of the same kind, reading `v`; an update's written value is free (it may depend on the value
read). -/
def Lab.Recv (l l' : Lab Md X V O) (v : V) : Prop :=
  match l, l' with
  | .rd m x _, .rd m' x' v' => m' = m ∧ x' = x ∧ v' = v
  | .upd m x _ _, .upd m' x' v' _ => m' = m ∧ x' = x ∧ v' = v
  | _, _ => False

theorem Lab.rval?_of_isR {l : Lab Md X V O} (h : l.isR = true) : ∃ v, l.rval? = some v := by
  cases l <;> simp [Lab.isR, Lab.rval?] at h ⊢

theorem Lab.Recv.loc {l l' : Lab Md X V O} {v : V} (h : l.Recv l' v) : l'.loc? = l.loc? := by
  cases l <;> cases l' <;> simp_all [Lab.Recv, Lab.loc?]

theorem Lab.Recv.md [ModeClass Md] {l l' : Lab Md X V O} {v : V} (h : l.Recv l' v) (p : Md → Bool) :
    l'.md p = l.md p := by
  cases l <;> cases l' <;> simp_all [Lab.Recv, Lab.md, Lab.mode?]

theorem Lab.Recv.isW {l l' : Lab Md X V O} {v : V} (h : l.Recv l' v) : l'.isW = l.isW := by
  cases l <;> cases l' <;> simp_all [Lab.Recv, Lab.isW]

theorem Lab.Recv.isF {l l' : Lab Md X V O} {v : V} (h : l.Recv l' v) : l'.isF = false := by
  cases l <;> cases l' <;> simp_all [Lab.Recv, Lab.isF]

theorem Lab.Recv.mode {l l' : Lab Md X V O} {v : V} (h : l.Recv l' v) : l'.mode? = l.mode? := by
  cases l <;> cases l' <;> simp_all [Lab.Recv, Lab.mode?]

/-- The read `l` returning `v` from a coherence-last write of `v` (or as the initial value)
extends a graph. -/
theorem Lab.Recv.extOk {init : X → V} {G : Graph Md X V O} {l l' : Lab Md X V O} {v : V} {x : X}
    {w : Option Eid} (h : l.Recv l' v) (hx : l.loc? = some x) (hs : ReadSrc init G x v w) :
    ExtOk init G l' x w := by
  cases l <;> cases l' <;> simp only [Lab.Recv] at h
  · obtain ⟨rfl, rfl, rfl⟩ := h; simp only [Lab.loc?, Option.some.injEq] at hx; subst hx
    exact ExtOk.read hs
  · obtain ⟨rfl, rfl, rfl⟩ := h; simp only [Lab.loc?, Option.some.injEq] at hx; subst hx
    exact ExtOk.update hs

/-- The label of an extension orders no threads. -/
theorem ExtOk.sj {init : X → V} {G : Graph Md X V O} {l : Lab Md X V O} {x : X} {w : Option Eid}
    (h : ExtOk init G l x w) : l.syncs = false := by
  cases l with
  | spawn u k => cases k with
    | sync => exact absurd rfl (h.not_spawn u)
    | unsync => rfl
  | join u => exact absurd rfl (h.not_join u)
  | early u => exact absurd rfl (h.not_bad u).1
  | rejoin u => exact absurd rfl (h.not_bad u).2
  | arrive β n k => cases k with
    | sync => exact absurd rfl (h.not_bar β n).1
    | unsync => rfl
  | leave β n d => exact absurd rfl ((h.not_bar β n).2 d)
  | drop β n k => cases k with
    | sync => exact absurd rfl (h.not_drop β n)
    | unsync => rfl
  | _ => rfl

section Witness
variable [ModeClass Md]

/-- An atomic label of `L` with `m`'s label replaced by one that is not atomic is `L`'s. -/
theorem Lab.lab_of_replace {L : Eid → Option (Lab Md X V O)} {m e : Eid} {l' l : Lab Md X V O}
    (hna : l'.md ModeClass.atomic = false) (h : (if e = m then some l' else L e) = some l)
    (hA : l.md ModeClass.atomic = true) : L e = some l := by
  split at h
  · rw [Option.some.injEq] at h
    rw [← h, hna] at hA; cases hA
  · exact h

end Witness

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type}

section Witness
variable [ModeClass Md]

/-- **A racy SC witness for the labels `L`**, a graph being racy when `racy` holds of it: an
SC-consistent well-formed racy graph with the labels `L`; or a last read `m` of its thread, in a
thread no event joins, whose label `rcv` selects, such that for every label the read may take when
it returns `v` (`Lab.Recv`), an SC-consistent well-formed racy graph has `L`'s labels but that one
at `m`. `Witness` and `WitnessA` are its forms for RC11's races, and the prefix route's
`RaceWitnessAt` its form for a measure's (`FVM.Libraries.Memory.Binding.DRF.Lift`). -/
def WitnessOf (racy : Graph Md X V O → Prop) (src : Sourceless) (rcv : Lab Md X V O → Prop)
    (L : Eid → Option (Lab Md X V O)) : Prop :=
  (∃ H : Graph Md X V O, H.lab = L ∧ H.Wf ∧ (SC.cat : Cat Md X V O).cons src H ∧ racy H) ∨
  (∃ m l v, L m = some l ∧ L ⟨m.tid, m.idx + 1⟩ = none ∧ (∀ e, L e ≠ some (.join m.tid)) ∧
    l.isR = true ∧ rcv l ∧
    ∀ l', l.Recv l' v → ∃ H : Graph Md X V O,
      H.lab = (fun e => if e = m then some l' else L e) ∧ H.Wf ∧
      (SC.cat : Cat Md X V O).cons src H ∧ racy H)

/-- **A racy SC witness for the labels `L`** (`WitnessOf`): an SC-consistent well-formed graph with
a data race and the labels `L`; or a last plain read `m` of its thread, in a thread no event joins,
such that for every label the read may take when it returns `v` (`Lab.Recv`), an SC-consistent
well-formed graph with a data race has `L`'s labels but that one at `m`. -/
abbrev Witness (rs : RE Md X V O) (src : Sourceless) (L : Eid → Option (Lab Md X V O)) : Prop :=
  WitnessOf (fun H => ¬ H.RaceFree rs) src (fun l => l.md ModeClass.atomic = false) L

variable {rs : RE Md X V O} {src : Sourceless} {R : Graph Md X V O}

/-- **A racy SC witness for the labels `L`, races of either kind counted**: `Witness` with
`RaceFreeA` for `RaceFree`. -/
abbrev WitnessA (rs : RE Md X V O) (src : Sourceless) (L : Eid → Option (Lab Md X V O)) : Prop :=
  WitnessOf (fun H => ¬ H.RaceFreeA rs) src (fun l => l.md ModeClass.atomic = false) L

end Witness

section Route
variable {src : Sourceless} {R : Graph Md X V O}

/-- **A witness for a weaker notion of racy is one for a stronger.** -/
theorem WitnessOf.mono {racy racy' : Graph Md X V O → Prop} {rcv : Lab Md X V O → Prop}
    {L : Eid → Option (Lab Md X V O)} (h : ∀ H, racy H → racy' H) (hw : WitnessOf racy src rcv L) :
    WitnessOf racy' src rcv L := by
  rcases hw with ⟨H, hl, hW, hsc, hr⟩ | ⟨m, l, v, hlm, hnone, hlive, hR, hrc, hall⟩
  · exact .inl ⟨H, hl, hW, hsc, h H hr⟩
  · refine .inr ⟨m, l, v, hlm, hnone, hlive, hR, hrc, fun l' hrecv => ?_⟩
    obtain ⟨H, hl, hW, hsc, hr⟩ := hall l' hrecv
    exact ⟨H, hl, hW, hsc, h H hr⟩

/-- **The measure `r` is exact on prefixes**: a prefix orders no pair of events the graph does
not, and a closed prefix orders every pair of its events the graph orders. -/
structure RaceRule.PrefixExact (r : RaceRule Md X V O) : Prop where
  /-- a prefix orders no pair the graph does not -/
  sub : ∀ (G : Graph Md X V O) n a b, r.hb (G.restrict n) a b → r.hb G a b
  /-- a closed prefix orders every pair of its events the graph orders -/
  closed : ∀ (G : Graph Md X V O) n, G.PorfClosed n → ∀ a b, a.idx < n a.tid → b.idx < n b.tid →
    r.hb G a b → r.hb (G.restrict n) a b

/-- The events of a race under a measure are events of the graph. -/
theorem _root_.FVM.Concurrency.Graph.RaceR.mem {G : Graph Md X V O} {r : RaceRule Md X V O}
    {a b : Eid} (h : G.RaceR r a b) : G.mem a ∧ G.mem b :=
  let ⟨_, ⟨_, ha, hb⟩, _⟩ := h; ⟨mem_of_loc? ha, mem_of_loc? hb⟩

/-- **A closed prefix has the races of the graph between its events**, under a measure exact on
prefixes: the prefix keeps their labels, locations and order. -/
theorem raceR_restrict_iff {r : RaceRule Md X V O} (hr : r.PrefixExact) {G : Graph Md X V O}
    {n : Nat → Nat} (hn : G.PorfClosed n) {a b : Eid} (ha : a.idx < n a.tid)
    (hb : b.idx < n b.tid) : (G.restrict n).RaceR r a b ↔ G.RaceR r a b := by
  have hab : r.hb (G.restrict n) a b ↔ r.hb G a b :=
    ⟨hr.sub G n a b, hr.closed G n hn a b ha hb⟩
  have hba : r.hb (G.restrict n) b a ↔ r.hb G b a :=
    ⟨hr.sub G n b a, hr.closed G n hn b a hb ha⟩
  simp only [Graph.RaceR, sameLoc_restrict ha hb, Graph.isW, has_restrict, ha, hb, and_true,
    lab_restrict_of_lt ha, lab_restrict_of_lt hb, hab, hba]

/-- **What the prefix route needs of a model and a measure**: of the model `cons`, that its graphs
take their sources' values, that it accepts closed prefixes, forbids `po ∪ rf` cycles, orders
coherence after the measure and keeps updates atomic; of the measure `r`, that it is exact on
prefixes, contains program order, is transitive, leaves a new sink, ends with program order into a
`plain` access, and contains reads-from in a race-free graph; of the two, graph-level DRF-SC up to a
race between two last accesses that are not plain. `plain` names the accesses the route appends
again at the end of their thread, a read among them given another value. -/
structure PrefixLaws (cons : Graph Md X V O → Prop) (r : RaceRule Md X V O) (src : Sourceless)
    (plain : Lab Md X V O → Prop) : Prop where
  /-- the model's graphs take their sources' values and meet the sourceless rule -/
  valOk : ∀ G : Graph Md X V O, G.Wf → cons G → G.ValOk ∧ src.ok G
  /-- the model accepts the closed prefixes of its graphs -/
  restrict : ∀ (G : Graph Md X V O) n, G.Wf → G.PorfClosed n → cons G → cons (G.restrict n)
  /-- the model forbids `po ∪ rf` cycles -/
  porf : ∀ G : Graph Md X V O, G.Wf → cons G → Acyclic G.porfStep
  /-- the measure is exact on prefixes -/
  exact : r.PrefixExact
  /-- the measure contains program order -/
  po_sub : ∀ (G : Graph Md X V O) a b, G.po a b → r.hb G a b
  /-- the measure is transitive -/
  trans : ∀ (G : Graph Md X V O) a b c, r.hb G a b → r.hb G b c → r.hb G a c
  /-- the measure leaves a new sink of program order: it orders nothing after it, and nothing
  between the other events that the graph without it does not -/
  sink : ∀ (G G' : Graph Md X V O) e, NewSink G G' e → PoSink G' e →
    Rel.SubOff (r.hb G') (r.hb G) e ∧ ∀ c, ¬ r.hb G' e c
  /-- the measure into a plain access that is not a fence ends with program order, in a
  well-formed graph -/
  into : ∀ (G : Graph Md X V O) a b l, G.Wf → G.lab b = some l → plain l → l.isF = false →
    r.hb G a b → ∃ c, (c = a ∨ r.hb G a c) ∧ G.po c b
  /-- a plain read given another value stays plain, and acts together with the same accesses -/
  recv : ∀ (l l' : Lab Md X V O) v, l.Recv l' v → (plain l → plain l') ∧
    ∀ t t' k, r.together t l' t' k = r.together t l t' k ∧
      r.together t' k t l' = r.together t' k t l
  /-- in a graph of the model with no race, reads-from is in the measure -/
  rf_sub : ∀ G : Graph Md X V O, G.Wf → cons G → (∀ a b, ¬ G.RaceR r a b) →
    ∀ w rd, G.rf rd = some w → r.hb G w rd
  /-- coherence: no path of the measure is closed by `eco?` -/
  coh : ∀ G : Graph Md X V O, G.Wf → cons G →
    Irrefl (Rel.seq (r.hb G) ((opt eco : RE Md X V O).den G))
  /-- an update reads the write coherence-just-before its own -/
  atom : ∀ G : Graph Md X V O, G.Wf → cons G →
    Irrefl ((seq (filt Lab.isU) eco : RE Md X V O).den G)
  /-- graph-level DRF-SC, up to a race between two maximal events that are not plain -/
  sc : ∀ G : Graph Md X V O, G.Wf → cons G →
    (∀ a b, G.RaceR r a b → G.Maximal a ∧ G.Maximal b ∧ (∀ l, G.lab a = some l → ¬ plain l) ∧
      (∀ l, G.lab b = some l → ¬ plain l)) → (SC.cat : Cat Md X V O).cons src G

namespace PrefixLaws

variable {cons : Graph Md X V O → Prop} {r : RaceRule Md X V O} {plain : Lab Md X V O → Prop}
variable (law : PrefixLaws cons r src plain)
include law

/-- **Every race of a minimal racy graph involves every maximal event**, so there are at most two
maximal events. -/
theorem maximal_mem (hG : R.Wf) (h : MinFail (fun G => ∀ a b, ¬ G.RaceR r a b) R) {e a b : Eid}
    (he : R.Maximal e) (hab : R.RaceR r a b) : a = e ∨ b = e := by
  refine Classical.byContradiction fun hne => h.2 e he a b ?_
  have hne' : a ≠ R.lastOf e.tid ∧ b ≠ R.lastOf e.tid :=
    ⟨fun h' => hne (.inl (he.last ▸ h')), fun h' => hne (.inr (he.last ▸ h'))⟩
  exact (raceR_restrict_iff law.exact (he.porfClosed hG) (lt_lensDrop hab.mem.1 hne'.1)
    (lt_lensDrop hab.mem.2 hne'.2)).mpr hab

/-- **In a race-free graph of the model, a `po ∪ rf` path is in the measure.** -/
theorem hb_of_porf {G : Graph Md X V O} (hG : G.Wf) (hc : cons G)
    (hfree : ∀ a b, ¬ G.RaceR r a b) {a b : Eid} (h : Rel.plus G.porf a b) : r.hb G a b := by
  have hstep : ∀ x y, G.porf x y → r.hb G x y := fun x y h =>
    h.elim (fun h => law.po_sub G x y h) fun h => law.rf_sub G hG hc hfree x y h
  induction h with
  | single h1 => exact hstep _ _ h1
  | tail _ h2 ih => exact law.trans G _ _ _ ih (hstep _ _ h2)

/-- **Appending a racing plain access again keeps its race and makes the graph SC**: `m` is a
maximal access of `R` racing with `c`, the rest of `R` is SC-consistent, and `l'` (a plain label at
`m`'s location, acting together with the same accesses as `m`'s, of no other kind) is appended
where `m` was, reading from a coherence-last write (`ExtOk`). -/
theorem snoc_witness (hG : R.Wf) {m c : Eid} (hm : R.Maximal m) {l l' : Lab Md X V O}
    (hl : R.lab m = some l) (hrace : R.RaceR r m c ∨ R.RaceR r c m)
    (hsc0 : (SC.cat : Cat Md X V O).cons src (R.dropLast m.tid))
    {init : X → V} {x : X} {w : Option Eid} (hext : ExtOk init (R.dropLast m.tid) l' x w)
    (hloc : l'.loc? = l.loc?) (hpl : plain l') (hF : l'.isF = false)
    (hW : l.isW = true → l'.isW = true)
    (ht : ∀ t k, r.together m.tid l' t k = r.together m.tid l t k ∧
      r.together t k m.tid l' = r.together t k m.tid l)
    (hsrc : src = .forbidden → l'.isR = true → w.isSome = true) :
    let H := (R.dropLast m.tid).snoc m.tid l' w
    H.lab = R.labWith m l' ∧ H.Wf ∧ (SC.cat : Cat Md X V O).cons src H ∧
      ¬ ∀ a b, ¬ H.RaceR r a b := by
  intro H
  have hcl := hm.porfClosed hG
  have hW0 : (R.dropLast m.tid).Wf := hG.restrict hcl.rfClosed
  have hlast := hm.last
  have hnext : (R.dropLast m.tid).next m.tid = m :=
    (next_dropLast (by have := (mem_iff m).mp hm.1; omega)).trans hlast.symm
  have hlive : ∀ a, (R.dropLast m.tid).lab a ≠ some (.join m.tid) := fun a ha =>
    hm.not_joined a (lab_of_restrict ha).2
  have hs0 := newSink_snoc (t := m.tid) hW0 hext
  have hpo0 := poSink_snoc hlive hext
  have hlabH : ∀ e, e ≠ m → H.lab e = R.lab e := fun e he =>
    (lab_snoc_ne (hnext ▸ he)).trans (lab_dropLast_ne (hlast ▸ he))
  have hlabm : H.lab m = some l' := hnext ▸ lab_snoc_next
  have hl'sj := hext.sj
  have hlab : H.lab = R.labWith m l' := funext fun e => by
    unfold labWith; split
    · next he => subst he; exact hlabm
    · next he => exact hlabH e he
  refine ⟨hlab, wf_snoc hW0 hext, Cat.cons_of_sink hs0 (SC.axs_leaves hpo0)
    (valOk_snoc hW0 hsc0.1 hext) (Sourceless.ok_snoc hsc0.2.1 hsrc) hsc0, fun hfree => ?_⟩
  rw [hnext] at hs0 hpo0
  obtain ⟨hsub, hout⟩ := law.sink _ _ _ hs0 hpo0
  have hpoout := (Leaves.sound hs0 hpo0.po).2
  -- the measure orders an event before `m` in `H` only if it does in `R`
  have hin : ∀ c, c ≠ m → r.hb H c m → r.hb R c m := by
    intro c hne h
    obtain ⟨d, hd, hdm⟩ := law.into H c m l' (wf_snoc hW0 hext) hlabm hpl hF h
    have hdm' : d ≠ m := by rintro rfl; exact hpoout d (den_po ▸ hdm)
    have hpoR : R.po d m := by
      refine transGen_mono (poStep_of_lab (fun e he => ?_) fun e l0 h0 hsj => ?_) hdm
      · by_cases hem : e = m
        · exact hem ▸ hm.1
        · unfold mem at he ⊢; rwa [← hlabH e hem]
      · by_cases hem : e = m
        · subst hem; rw [hlabm] at h0; cases h0; rw [hl'sj] at hsj; cases hsj
        · rw [← hlabH e hem]; exact h0
    rcases hd with rfl | hd
    · exact law.po_sub R _ _ hpoR
    · exact law.trans R _ _ _ (law.exact.sub R _ _ _ (hsub _ _ hne hdm' hd)) (law.po_sub R _ _ hpoR)
  have hlocm : ∀ y, R.loc? m = some y → H.loc? m = some y := fun y hy => by
    simp only [Graph.loc?, hlabm, Option.bind_some, hloc]
    simpa [Graph.loc?, hl] using hy
  have hlocc : ∀ c, c ≠ m → H.loc? c = R.loc? c := fun c hne => by
    rw [Graph.loc?, hlabH c hne]; rfl
  have hWm : R.isW m → H.isW m := fun ⟨l0, h0, hw0⟩ => by
    rw [hl] at h0; cases h0; exact ⟨l', hlabm, hW hw0⟩
  have hWc : ∀ c, c ≠ m → R.isW c → H.isW c := fun c hne ⟨l0, h0, hw0⟩ =>
    ⟨l0, (hlabH c hne).trans h0, hw0⟩
  rcases hrace with ⟨hne, ⟨y, hy1, hy2⟩, hw, ⟨la, lc, hla, hlc, ht0⟩, -, hcm⟩ |
    ⟨hne, ⟨y, hy1, hy2⟩, hw, ⟨lc, la, hlc, hla, ht0⟩, hcm, -⟩
  · rw [hl] at hla; cases hla
    refine hfree m c ⟨hne, ⟨y, hlocm y hy1, (hlocc c (Ne.symm hne)).trans hy2⟩,
      hw.imp hWm (hWc c (Ne.symm hne)), ⟨l', lc, hlabm, (hlabH c (Ne.symm hne)).trans hlc,
        (ht c.tid lc).1.trans ht0⟩, hout c, fun h => hcm (hin c (Ne.symm hne) h)⟩
  · rw [hl] at hla; cases hla
    refine hfree c m ⟨hne, ⟨y, (hlocc c hne).trans hy1, hlocm y hy2⟩,
      hw.imp (hWc c hne) hWm, ⟨lc, l', (hlabH c hne).trans hlc, hlabm,
        (ht c.tid lc).2.trans ht0⟩, fun h => hcm (hin c hne h), hout c⟩

/-- **A minimal racy graph of the model has a racy SC witness**, in three cases.
* A maximal plain access races: it is appended again where it was (`snoc_witness`).
* Otherwise, when one maximal event `m0` is the only one, every other event is a `po ∪ rf`
  ancestor of it or of its source, so it is ordered before `m0` or before its source by the
  measure, the rest of the graph being race-free (`hb_of_porf`); coherence makes `m0` read from the
  coherence-last write and be coherence-last, so it is a sink of SC's relations and the graph
  itself is SC-consistent.
* Otherwise there are two maximal events, neither plain, and every race is between them; the last
  law (`PrefixLaws.sc`) makes the graph itself SC-consistent. -/
theorem witness (hG : R.Wf) (hc : cons R) (hmin : MinFail (fun G => ∀ a b, ¬ G.RaceR r a b) R) :
    WitnessOf (fun H => ¬ ∀ a b, ¬ H.RaceR r a b) src plain R.lab := by
  have hporf : Acyclic R.porfStep := law.porf R hG hc
  have hpre : ∀ e, R.Maximal e → (R.dropLast e.tid).Wf ∧ cons (R.dropLast e.tid)
      ∧ (SC.cat : Cat Md X V O).cons src (R.dropLast e.tid) := fun e he => by
    have hcl := he.porfClosed hG
    have hW0 := hG.restrict hcl.rfClosed
    have hc0 := law.restrict R _ hG hcl hc
    exact ⟨hW0, hc0, law.sc _ hW0 hc0 fun a b hab => absurd hab (hmin.2 e he a b)⟩
  obtain ⟨a, b, hab⟩ : ∃ a b, R.RaceR r a b :=
    Classical.byContradiction fun hno => hmin.1 fun a b hab => hno ⟨a, b, hab⟩
  obtain ⟨m0, hm0, hmax0⟩ := exists_maximal R.porfStep R.events
    (fun _ b h => (mem_events b).mpr (mem_of_porfStep hG h).2) hporf a
    ((mem_events a).mpr hab.mem.1)
  have hM0 : R.Maximal m0 := ⟨(mem_events m0).mp hm0, hmax0⟩
  have hmaxRace : ∀ e, R.Maximal e → ∃ c, R.RaceR r e c ∨ R.RaceR r c e := fun e he => by
    rcases law.maximal_mem hG hmin he hab with h | h
    · exact ⟨b, .inl (h ▸ hab)⟩
    · exact ⟨a, .inr (h ▸ hab)⟩
  by_cases h1 : ∃ m c l, R.Maximal m ∧ (R.RaceR r m c ∨ R.RaceR r c m) ∧ R.lab m = some l ∧ plain l
  · -- a maximal plain access races: append it again
    obtain ⟨m, c, l, hm, hrace, hl, hpl⟩ := h1
    obtain ⟨hW0, -, hsc0⟩ := hpre m hm
    obtain ⟨x, hx⟩ : ∃ x, l.loc? = some x := by
      obtain ⟨x, h1, -⟩ : R.sameLoc m c := hrace.elim (fun h => h.2.1) fun h => sameLoc_symm h.2.1
      exact ⟨x, by simpa [Graph.loc?, hl] using h1⟩
    have hlast := hm.last
    by_cases hR : l.isR = true
    · obtain ⟨v0, -⟩ := Lab.rval?_of_isR hR
      obtain ⟨v, w, hsrc⟩ := exists_readSrc (fun _ => v0) hW0 x
      refine .inr ⟨m, l, v, hl, hm.lab_succ, hm.not_joined, hR, hpl, fun l' hrecv => ?_⟩
      have hsrcw : src = .forbidden → l'.isR = true → w.isSome = true := fun hf _ => by
        rcases hsrc with ⟨w', rfl, -⟩ | ⟨rfl, hno, -⟩
        · rfl
        · exfalso
          have hok := (law.valOk R hG hc).2
          subst hf
          obtain ⟨w0, hw0⟩ := Option.isSome_iff_exists.mp (hok m ⟨l, hl, hR⟩)
          have hne : w0 ≠ m := fun h => hporf m (.single (.inr (h ▸ hw0)))
          obtain ⟨-, hW0', y, hy1, hy2⟩ := hG.rf_dom m w0 hw0
          have hk : w0.idx < R.lensDrop m.tid w0.tid :=
            lt_lensDrop (mem_of_has hW0') fun h => hne (h.trans hlast.symm)
          have hyx : y = x := by
            simp only [Graph.loc?, hl, Option.bind_some, hx, Option.some.injEq] at hy1
            exact hy1.symm
          subst hyx
          exact hno w0 ((has_restrict _ _ _).mpr ⟨hW0', hk⟩) (by
            rw [Graph.dropLast, loc?_restrict]; simp only [hk, ↓reduceIte]; exact hy2)
      have hrv := law.recv l l' v hrecv
      obtain ⟨hlab, hWf, hsc, hracy⟩ := law.snoc_witness hG hm hl hrace hsc0
        (hrecv.extOk hx hsrc) hrecv.loc (hrv.1 hpl) hrecv.isF
        (fun h => by rw [hrecv.isW]; exact h) (fun t k => hrv.2 m.tid t k) hsrcw
      exact ⟨_, hlab, hWf, hsc, hracy⟩
    · cases l with
      | wr md x' v =>
        simp only [Lab.loc?, Option.some.injEq] at hx; subst hx
        obtain ⟨hlab, hWf, hsc, hracy⟩ := law.snoc_witness hG hm hl hrace hsc0
          (ExtOk.write (init := fun _ => v) md x' v) rfl hpl rfl id (fun _ _ => ⟨rfl, rfl⟩)
          (fun _ h => by cases h)
        refine .inl ⟨_, ?_, hWf, hsc, hracy⟩
        rw [hlab]; funext e; unfold labWith; split
        · next he => subst he; exact hl.symm
        · rfl
      | rd => exact absurd rfl hR
      | upd => exact absurd rfl hR
      | _ => simp [Lab.loc?] at hx
  -- no maximal event is plain
  have hmaxNp : ∀ e, R.Maximal e → ∀ l, R.lab e = some l → ¬ plain l := fun e he l hl hpl => by
    obtain ⟨c, hc'⟩ := hmaxRace e he
    exact h1 ⟨e, c, l, he, hc', hl, hpl⟩
  by_cases huniq : ∀ e, R.Maximal e → e = m0
  · -- the only maximal event is a sink of SC's relations: the graph itself is SC-consistent
    obtain ⟨y0, hy0⟩ : ∃ y, R.loc? m0 = some y := by
      obtain ⟨c, hc'⟩ := hmaxRace m0 hM0
      rcases hc' with h | h
      · obtain ⟨y, hy, -⟩ := h.2.1; exact ⟨y, hy⟩
      · obtain ⟨y, -, hy⟩ := h.2.1; exact ⟨y, hy⟩
    obtain ⟨hW0, hc0, hsc0⟩ := hpre m0 hM0
    have hlast := hM0.last
    have hkept : ∀ e, R.mem e → e ≠ m0 → e.idx < R.lensDrop m0.tid e.tid := fun e he hne =>
      lt_lensDrop he fun h => hne (h.trans hlast.symm)
    -- a path that avoids `m0` is in the measure
    have hpath : ∀ {y p}, Relation.TransGen R.porfStep y p → p ≠ m0 → r.hb R y p := fun h hp => by
      have h' := transGen_avoid hM0.2 h hp
      have h'' : Relation.TransGen (R.dropLast m0.tid).porfStep _ _ :=
        transGen_mono (fun x z ⟨hxz, hx, hz⟩ => porfStep_of_kept hxz
          ⟨(mem_of_porfStep hG hxz).1, hkept x (mem_of_porfStep hG hxz).1 hx⟩
          ⟨(mem_of_porfStep hG hxz).2, hkept z (mem_of_porfStep hG hxz).2 hz⟩) h'
      exact law.exact.sub R _ _ _ (law.hb_of_porf hW0 hc0 (hmin.2 m0 hM0) (porf_plus_of_step h''))
    -- every other event is ordered before `m0` or before its source
    have hbelow : ∀ y, R.mem y → y ≠ m0 → r.hb R y m0 ∨
        ∃ w1, R.rf m0 = some w1 ∧ (y = w1 ∨ r.hb R y w1) := by
      intro y hy hne
      obtain ⟨e, he, hye⟩ := exists_maximal_above hG hporf hy
      have := huniq e he; subst this
      rcases hye with rfl | hye
      · exact absurd rfl hne
      cases hye with
      | single h =>
        exact h.elim (fun h => .inl (law.po_sub R _ _ (.single h))) fun h => .inr ⟨y, h, .inl rfl⟩
      | @tail p _ hyp hpm =>
        have hp : p ≠ e := fun h => hM0.2 _ (h ▸ hpm)
        have hyp' := hpath hyp hp
        exact hpm.elim (fun h => .inl (law.trans R _ _ _ hyp' (law.po_sub R _ _ (.single h))))
          fun h => .inr ⟨p, h, .inr hyp'⟩
    have hirr := law.coh R hG hc
    have hUeco := law.atom R hG hc
    have hco_out : ∀ w, ¬ R.co m0 w := by
      intro w hco
      have hwm : w ≠ m0 := fun e => hG.co_irrefl m0 (e ▸ hco)
      rcases hbelow w (mem_of_has (hG.co_dom _ _ hco).2.1) hwm with h | ⟨w1, hrf, hw1⟩
      · exact hirr w ⟨m0, h, .inr (.single (.inr (.inl hco)))⟩
      · have hR := (hG.rf_dom m0 w1 hrf).1
        have hWm := (hG.co_dom _ _ hco).1
        have hco1 : R.co w1 m0 := by
          have hne1 : w1 ≠ m0 := fun e => hporf m0 (.single (.inr (e ▸ hrf)))
          rcases hG.co_total w1 m0 (hG.rf_dom m0 w1 hrf).2.1 hWm
            (sameLoc_symm (hG.rf_dom m0 w1 hrf).2.2) hne1 with h | h
          · exact h
          · exact absurd ⟨m0, den_filt.mpr ⟨rfl, has_isU hR hWm⟩,
              Relation.TransGen.tail (.single (.inr (.inl h))) (.inl hrf)⟩ (hUeco m0)
        have hco2 := hG.co_trans _ _ _ hco1 hco
        rcases hw1 with rfl | h
        · exact hG.co_irrefl _ hco2
        · exact hirr w ⟨w1, h, .inr (.single (.inr (.inl hco2)))⟩
    have hfr_out : ∀ w, ¬ R.fr m0 w := by
      rintro w ⟨hne, w0, hrf, hco⟩
      rcases hbelow w (mem_of_has (hG.co_dom _ _ hco).2.1) (Ne.symm hne) with h | ⟨w1, hrf1, hw1⟩
      · exact hirr w ⟨m0, h, .inr (.single (.inr (.inr (.inl ⟨hne, w0, hrf, hco⟩))))⟩
      · rw [hrf] at hrf1; cases hrf1
        rcases hw1 with rfl | h
        · exact hG.co_irrefl _ hco
        · exact hirr w ⟨_, h, .inr (.single (.inr (.inl hco)))⟩
    have hfrN_out : ∀ w, ¬ R.frNone m0 w := by
      rintro w ⟨hne, hnone, hR, hW, hl⟩
      rcases hbelow w (mem_of_has hW) (Ne.symm hne) with h | ⟨w1, hrf1, -⟩
      · exact hirr w ⟨m0, h, .inr (.single (.inr (.inr (.inr ⟨hne, hnone, hR, hW, hl⟩))))⟩
      · rw [hnone] at hrf1; cases hrf1
    have hrf0 : ∀ {r}, r.idx < R.lensDrop m0.tid r.tid → (R.dropLast m0.tid).rf r = R.rf r :=
      fun hk => by rw [Graph.dropLast, rf_restrict]; simp only [hk, ↓reduceIte]
    have hs : NewSink (R.dropLast m0.tid) R m0 :=
      { lab := fun e he => (lab_dropLast_ne fun h => he (h.trans hlast.symm)).symm
        rf := fun x y _ hy h => by
          show (R.dropLast m0.tid).rf y = some x
          rw [hrf0 (hkept y (mem_of_rf hG h).1 hy)]; exact h
        co := fun x y hx hy h => ⟨h, hkept x (mem_of_has (hG.co_dom x y h).1) hx,
          hkept y (mem_of_has (hG.co_dom x y h).2.1) hy⟩
        fr := fun x y hx hy ⟨hne, w0, hrf, hco⟩ => by
          have hw0 : w0 ≠ m0 := fun e => hM0.2 x (.inr (e ▸ hrf))
          refine ⟨hne, w0, ?_, hco, hkept w0 (mem_of_has (hG.co_dom _ _ hco).1) hw0,
            hkept y (mem_of_has (hG.co_dom _ _ hco).2.1) hy⟩
          rw [hrf0 (hkept x (mem_of_rf hG hrf).1 hx)]; exact hrf
        frNone := fun x y hx hy ⟨hne, hnone, hR, hW, hl⟩ => by
          have kx := hkept x (mem_of_has hR) hx
          have ky := hkept y (mem_of_has hW) hy
          refine ⟨hne, ?_, (has_restrict _ _ _).mpr ⟨hR, kx⟩, (has_restrict _ _ _).mpr ⟨hW, ky⟩,
            (sameLoc_restrict kx ky).mpr hl⟩
          rw [hrf0 kx]; exact hnone
        rf_out := fun b h => hM0.2 b (.inr h)
        co_out := hco_out
        fr_out := hfr_out
        frNone_out := hfrN_out }
    have hpo : PoSink R m0 :=
      { last := fun b hb ht => by
          have h1 := (mem_iff b).mp hb
          have h2 := congrArg Eid.idx hlast
          simp only [lastOf] at h2
          rw [ht] at h1; omega
        not_spawn := fun u h => by simp [Graph.loc?, h, Lab.loc?] at hy0
        not_joined := hM0.not_joined
        not_bad := fun b hb => by
          rcases hb with ⟨u, h, -⟩ | ⟨u, h, -⟩ <;> simp [Graph.loc?, h, Lab.loc?] at hy0
        not_bar := fun b hb => by
          obtain ⟨β, n, ⟨h, -⟩ | ⟨h, -⟩⟩ := hb <;> simp [Graph.loc?, h, Lab.loc?] at hy0
        not_cau := Graph.not_cau_of_loc hy0 }
    have hok := law.valOk R hG hc
    exact .inl ⟨R, rfl, hG, Cat.cons_of_sink hs (SC.axs_leaves hpo) hok.1 hok.2 hsc0,
      fun hf => hf a b hab⟩
  · -- two maximal events, neither plain: every race is between them
    obtain ⟨e, he, hne⟩ : ∃ e, R.Maximal e ∧ e ≠ m0 :=
      Classical.byContradiction fun h => huniq fun e he =>
        Classical.byContradiction fun h' => h ⟨e, he, h'⟩
    have hpair : ∀ x y, R.RaceR r x y → (x = m0 ∧ y = e) ∨ (x = e ∧ y = m0) :=
      fun x y hxy => by
        rcases law.maximal_mem hG hmin hM0 hxy with h0 | h0 <;>
          rcases law.maximal_mem hG hmin he hxy with h2 | h2
        · exact absurd (h2.symm.trans h0) hne
        · exact .inl ⟨h0, h2⟩
        · exact .inr ⟨h2, h0⟩
        · exact absurd (h2.symm.trans h0) hne
    refine .inl ⟨R, rfl, hG, law.sc R hG hc fun x y hxy => ?_, fun hf => hf a b hab⟩
    rcases hpair x y hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hM0, he, hmaxNp _ hM0, hmaxNp _ he⟩
    · exact ⟨he, hM0, hmaxNp _ he, hmaxNp _ hM0⟩

/-- **The first race of a graph of the model has an SC witness**: a racy graph of the model has a
closed prefix whose labels have a racy SC witness, giving another value only to a plain read. -/
theorem exists_witness {G : Graph Md X V O} (hG : G.Wf) (hc : cons G)
    (hr : ¬ ∀ a b, ¬ G.RaceR r a b) :
    ∃ n, G.PorfClosed n ∧
      WitnessOf (fun H => ¬ ∀ a b, ¬ H.RaceR r a b) src plain (G.restrict n).lab := by
  obtain ⟨n, hn, hmin⟩ := exists_minFail (fun G => ∀ a b, ¬ G.RaceR r a b) _ G (Nat.le_refl _) hG hr
  exact ⟨n, hn, law.witness (hG.restrict hn.rfClosed) (law.restrict G n hG hn hc) hmin⟩

end PrefixLaws

end Route

/-! ## C11's instance -/

section C11
variable [ModeClass Md] {rs : RE Md X V O} {src : Sourceless} {R : Graph Md X V O}

/-- **RC11 and a measure of C11's shape meet the prefix route's laws**, among the graphs whose
synchronising events are SC, with the accesses that are not atomic as the plain ones. -/
theorem RaceRule.C11.prefixLaws [ScLaws Md] [DecidableEq X] {r : RaceRule Md X V O}
    (hrs : RsOk rs) (h : r.C11 rs) :
    PrefixLaws (fun G => (RC11.cat rs).cons src G ∧ G.ScModes) r src
      (fun l => l.md ModeClass.atomic = false) where
  valOk _ _ hc := ⟨hc.1.1, hc.1.2.1⟩
  restrict G n hG hn hc := ⟨(Cat.prefixClosed src _).restrict G n hG hn hc.1, hc.2.restrict n⟩
  porf G hG hc := acyclic_porf_iff.mp ((RC11.porfAcyclic src rs).porf G hG hc.1)
  exact := ⟨fun G n a b hab => by rw [h.hb] at hab ⊢; exact den_restrict G n _ a b hab,
    fun G n hn a b ha hb hab => by
      rw [h.hb] at hab ⊢; exact (hb_back hrs.back).restrict G n hn a b ha hb hab⟩
  po_sub G := by rw [h.hb]; exact RC11.po_sub_hb rs
  trans G _ _ _ := by rw [h.hb]; exact Relation.TransGen.trans
  sink G G' e hs hpo := by
    rw [h.hb]; exact Leaves.sound hs (RC11.hb_leaves hpo (hrs.leaves G' e hpo))
  into G a b l _ hl hpl hF := by
    rw [h.hb]; intro hab
    exact hb_into_plain hab
      (fun ⟨l0, h0, ha⟩ => by rw [hl] at h0; cases h0; rw [hpl] at ha; cases ha)
      (fun ⟨l0, h0, ha⟩ => by rw [hl] at h0; cases h0; rw [hF] at ha; cases ha)
  recv l l' v hr := ⟨fun hpl => by rw [hr.md]; exact hpl, fun t t' k => by
    simp [h.together, hr.md, Lab.apart, hr.mode]⟩
  rf_sub G hG hc hfree w rd hrf := by
    have hA : G.RaceFreeA rs := fun a b hab => hfree a b (h.raceR_iff.mpr hab)
    rw [h.hb]; exact rf_sub_hbA hrs hG hc.1 hc.2 hA.raceFree hA.rfApartFree hrf
  coh G _ hc := by rw [h.hb]; exact RC11.irrefl_hb_eco hc.1
  atom G _ hc := hc.1.2.2 (.irrefl _) (by simp [RC11.cat, RC11.cohAxs])
  sc G hG hc hr := by
    refine sc_of_rc11A hrs hG hc.1 hc.2 (fun ⟨a, b, hab⟩ => ?_) fun w rd hrf hap =>
      (hr w rd (h.raceR_iff.mpr (.inr hap))).1.2 rd (.inr hrf)
    obtain ⟨-, -, hna, hnb⟩ := hr a b (h.raceR_iff.mpr (.inl hab))
    obtain ⟨-, ⟨x, hxa, hxb⟩, -, hat, -⟩ := hab
    obtain ⟨la, hla, -⟩ := Option.bind_eq_some_iff.mp hxa
    obtain ⟨lb, hlb, -⟩ := Option.bind_eq_some_iff.mp hxb
    exact hat ⟨⟨la, hla, by simpa using hna la hla⟩, ⟨lb, hlb, by simpa using hnb lb hlb⟩⟩

/-- **A minimal graph of the general fragment with a race of either kind has a racy SC witness**:
the route's witness (`PrefixLaws.witness`) under the rule of C11's shape, whose races are the data
races and the apart races (`RaceRule.C11.raceR_iff`). -/
theorem MinRacyA.witness [ScLaws Md] [DecidableEq X] (hrs : RsOk rs) (hG : R.Wf)
    (hc : (RC11.cat rs).cons src R) (hsync : R.ScModes) (hmin : MinRacyA rs R) :
    WitnessA rs src R.lab := by
  have h := RaceRule.c11_c11 rs .model (fun _ _ => none)
  have hiff : ∀ G : Graph Md X V O,
      (∀ a b, ¬ G.RaceR (RaceRule.c11 rs .model fun _ _ => none) a b) ↔ G.RaceFreeA rs :=
    fun _ => forall_congr' fun _ => forall_congr' fun _ => not_congr h.raceR_iff
  exact ((h.prefixLaws (src := src) hrs).witness hG ⟨hc, hsync⟩
    ⟨fun hf => hmin.1 ((hiff R).mp hf), fun e he => (hiff _).mpr (hmin.2 e he)⟩).mono
    fun H hr hf => hr ((hiff H).mpr hf)

/-- **The first race of either kind of a graph has an SC witness**: an RC11-consistent graph of the
general fragment with a race of either kind has a closed prefix whose labels have an SC witness
with a race of either kind. -/
theorem exists_witnessA [ScLaws Md] [DecidableEq X] (hrs : RsOk rs) {G : Graph Md X V O}
    (hG : G.Wf) (hc : (RC11.cat rs).cons src G) (hsync : G.ScModes) (hr : ¬ G.RaceFreeA rs) :
    ∃ n, G.PorfClosed n ∧ WitnessA rs src (G.restrict n).lab := by
  obtain ⟨n, hn, hmin⟩ := exists_minRacyA G hG hr
  exact ⟨n, hn, hmin.witness hrs (hG.restrict hn.rfClosed)
    ((Cat.prefixClosed src _).restrict G n hG hn hc) (hsync.restrict n)⟩

/-- **The first race of a racy graph has an SC witness**: a racy RC11-consistent graph of the
fragment has a closed prefix whose labels have a racy SC witness. With no two atomic accesses to
one location apart, the witness's race of either kind (`exists_witnessA`) is a data race, since
the witness's atomic labels are the graph's. -/
theorem exists_witness [ScLaws Md] [DecidableEq X] (hrs : RsOk rs) {G : Graph Md X V O}
    (hG : G.Wf) (hc : (RC11.cat rs).cons src G) (hsync : G.ScSync) (hr : ¬ G.RaceFree rs) :
    ∃ n, G.PorfClosed n ∧ Witness rs src (G.restrict n).lab := by
  obtain ⟨n, hn, hw⟩ := exists_witnessA hrs hG hc hsync.scModes fun h => hr h.raceFree
  have hnap := (hsync.restrict n).nap
  refine ⟨n, hn, ?_⟩
  rcases hw with ⟨H, hl, hW, hsc, hr'⟩ | ⟨m, l, v, hlm, hnone, hlive, hR, hna, hall⟩
  · exact .inl ⟨H, hl, hW, hsc, fun hf => hr' (hf.raceFreeA (hnap.of_lab fun e l' h _ => hl ▸ h))⟩
  · refine .inr ⟨m, l, v, hlm, hnone, hlive, hR, hna, fun l' hrecv => ?_⟩
    obtain ⟨H, hl, hW, hsc, hr'⟩ := hall l' hrecv
    have hna' : l'.md ModeClass.atomic = false := by rw [hrecv.md]; exact hna
    exact ⟨H, hl, hW, hsc, fun hf => hr' (hf.raceFreeA (hnap.of_lab fun e l0 h hA =>
      Lab.lab_of_replace hna' (by rw [hl] at h; exact h) hA))⟩

end C11

end FVM.Memory.Binding
