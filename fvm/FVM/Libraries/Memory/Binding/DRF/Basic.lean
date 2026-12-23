import FVM.Libraries.Memory.Binding.Behave
import FVM.Libraries.Memory.WeakModels.CohFrag
import FVM.Libraries.Memory.WeakModels.Sink

/-!
# Data-race freedom with SC synchronisation: the fragment and race-freedom

The **DRF-SC theorem** (Adve and Hill's "data-race-free-0", proved for C++11 by Boehm and Adve, PLDI
2008, mechanised in HOL4 by Batty, Owens, Sarkar, Sewell and Weber, POPL 2011, and for RC11 by
Lahav, Vafeiadis, Kang, Hur and Dreyer, PLDI 2017, §8, Theorem 4): a program whose sequentially
consistent executions have no data race has only sequentially consistent executions. This module
sets up its fragment and its race notion; the theorems are in
`FVM.Libraries.Memory.Binding.DRF.Graph`, `FVM.Libraries.Memory.Binding.DRF.Prefix` and
`FVM.Libraries.Memory.Binding.DRF.Program`.

* **The fragments.** The general one (`Graph.ScModes`): every event whose mode synchronises (atomic,
  releasing or acquiring, `ModeClass.syncs`) is sequentially consistent; every other access is
  non-atomic, and sequentially consistent fences are allowed. Atomic accesses to one location may
  have apart modes (`ModeClass.apart`, accesses of different extents, say): they do not synchronise,
  and the general theorem counts them as racing unless happens-before orders them (**races of either
  kind**, `Graph.RaceA`: a data race `Graph.Race` or an apart race `Graph.ApartRace`;
  `Graph.RaceFreeA`). The narrow one (`Graph.ScSync`) adds that no two atomic accesses to one
  location have apart modes (`Graph.NoApartAtomics`); there the two race notions agree
  (`RaceFree.raceFreeA`). The theorem is false outside the general fragment: relaxed atomic accesses
  never race and allow store buffering (`FVM.Tests.Memory.Binding.DRF.Graph`, `sbRlx`); a release
  write read by an acquire read is race-free and weaker than SC
  (`FVM.Libraries.Memory.Binding.DRF.Graph`'s counterexample). Reads-from between two SC accesses
  with apart modes does not synchronise (`RE.rfS`), so message passing through such a flag has no
  data race and is RC11-consistent and not SC (`FVM.Tests.Memory.Binding.DRF.Basic`, `mpMixedSc`):
  it has an apart race, so the general theorem makes no claim on it, and it is outside the narrow
  fragment. `NoApartAtomics` reads labels only, so a program's text can discharge it; an instance
  with no apart modes meets it on every graph (`noApartAtomics_of`).
* **The laws** (`ScLaws`): a sequentially consistent mode is atomic, releasing and acquiring. C11's
  `seq_cst` and an instance's sequentially consistent orderings have them; the models read modes
  only through `ModeClass`, so the laws are hypotheses on the instance, not definitions.
* **Under the race rule** a race-free graph has no racing read once it has no apart race either
  (`Graph.ApartFree`, `RaceFree.not_racyRead_of`). The rule's general theorems count races of either
  kind and conclude it (`Graph.RaceFreeA`: the `A` forms of
  `FVM.Libraries.Memory.Binding.DRF.Binding` and of the lock theorems); in the narrow fragment
  race-freedom gives it (`RaceFree.apartFree`), and an instance with no apart modes has it of every
  graph (`Graph.apartFree_of`).
* **Race-freedom** (`Graph.RaceFree rs`) is measured with **RC11's** happens-before (program
  order and synchronisation), not with the model's: SC's happens-before `(po ∪ rf)⁺` orders a
  write and the read that reads from it, so every graph would look race-free to it on that pair.
  Write-write races count (`Graph.Race`).
* **K** (`rf_sub_hbA`): in an RC11-consistent graph of the general fragment with no data race and
  no reads-from edge that is an apart race (`Graph.RfApartFree`), reads-from is happens-before. A
  pair of atomic accesses whose modes are not apart synchronises (both are SC, so release and
  acquire); any other pair would race, or race apart, unless happens-before orders it, and
  coherence (`irrefl (hb ; eco?)`) rules out the read happening before its source. `rf_sub_hb` is
  the narrow fragment's case.

The release sequence is a parameter (`RC11.cat rs`); the facts needed of it (`RsOk`) hold for both
of RC11's (`rs11_ok`, `rs20_ok`).
-/

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type}

/-! ## Paths of `po ∪ rf` -/
namespace Graph
variable {G : Graph Md X V O}

/-- A loop-or-path followed by a loop-or-path is one. -/
theorem star_trans {r : Rel} {a b c : Eid} (h1 : a = b ∨ Rel.plus r a b)
    (h2 : b = c ∨ Rel.plus r b c) : a = c ∨ Rel.plus r a c := by
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact .inr h1
    · exact .inr (h1.trans h2)

/-- A loop-or-path followed by a path is a path. -/
theorem star_plus {r : Rel} {a b c : Eid} (h1 : a = b ∨ Rel.plus r a b) (h2 : Rel.plus r b c) :
    Rel.plus r a c := by
  rcases h1 with rfl | h1
  · exact h2
  · exact h1.trans h2

/-- A path followed by a loop-or-path is a path. -/
theorem plus_star {r : Rel} {a b c : Eid} (h1 : Rel.plus r a b) (h2 : b = c ∨ Rel.plus r b c) :
    Rel.plus r a c := by
  rcases h2 with rfl | h2
  · exact h1
  · exact h1.trans h2

/-- A `po ∪ rf` path is a path of its immediate edges. -/
theorem porf_plus_step {a b : Eid} (h : Rel.plus G.porf a b) : Relation.TransGen G.porfStep a b :=
  transGen_flatten (transGen_mono (fun _ _ h => h.elim (transGen_mono fun _ _ => .inl)
    fun h => .single (.inr h)) h)

/-- A closed prefix keeps the `po ∪ rf` ancestors of its events. -/
theorem PorfClosed.of_star {n : Nat → Nat} (hn : G.PorfClosed n) {a b : Eid}
    (h : a = b ∨ Rel.plus G.porf a b) (hb : b.idx < n b.tid) : a.idx < n a.tid := by
  rcases h with rfl | h
  · exact hb
  · exact hn.of_transGen (porf_plus_step h) hb

/-- A write accesses a location. -/
theorem sameLoc_self_of_isW {e : Eid} (h : G.isW e) : G.sameLoc e e := by
  obtain ⟨l, hl, hW⟩ := h
  cases l <;> simp_all [Lab.isW, sameLoc, loc?, Lab.loc?]

end Graph

/-! ## Expressions that stay inside closed prefixes -/

namespace RE

/-- **`e` stays inside closed prefixes**: each of its edges is a loop or a `po ∪ rf` path, and a
closed prefix keeps every edge between two of its events. Program order, reads-from, the order
within a thread, filters, and unions, sequences and closures of these have it; coherence and
from-reads do not (they lead to later writes). Happens-before has it (`hb_back`), so a closed
prefix computes the happens-before of its events exactly (`hb_restrict_iff`). -/
structure Back (e : RE Md X V O) : Prop where
  /-- an edge is a loop or a `po ∪ rf` path -/
  porf : ∀ (G : Graph Md X V O) a b, e.den G a b → a = b ∨ Rel.plus G.porf a b
  /-- a closed prefix keeps the edges between its events -/
  restrict : ∀ (G : Graph Md X V O) (n : Nat → Nat), G.PorfClosed n → ∀ a b, a.idx < n a.tid →
    b.idx < n b.tid → e.den G a b → e.den (G.restrict n) a b

/-- A prefix keeps a static relation between its events. -/
theorem stat_restrict {s : Eid → Lab Md X V O → Eid → Lab Md X V O → Bool} {G : Graph Md X V O}
    {n : Nat → Nat} {a b : Eid} (ha : a.idx < n a.tid) (hb : b.idx < n b.tid)
    (h : (stat s).den G a b) : (stat s).den (G.restrict n) a b := by
  obtain ⟨la, lb, h1, h2, h3⟩ := h
  exact ⟨la, lb, by rw [lab_restrict_of_lt ha]; exact h1, by rw [lab_restrict_of_lt hb]; exact h2,
    h3⟩

namespace Back

theorem stat {s : Eid → Lab Md X V O → Eid → Lab Md X V O → Bool}
    (h : ∀ (G : Graph Md X V O) a b, (RE.stat s).den G a b → a = b ∨ Rel.plus G.porf a b) :
    (RE.stat s).Back :=
  ⟨h, fun _ _ _ _ _ ha hb => stat_restrict ha hb⟩

theorem rf : (RE.rf : RE Md X V O).Back :=
  ⟨fun _ _ _ h => .inr (.single (.inr h)), fun G n _ a b _ hb h => by
    show (G.restrict n).rf b = some a
    rw [rf_restrict]; simp only [hb, ↓reduceIte]; exact h⟩

theorem union {a b : RE Md X V O} (ha : a.Back) (hb : b.Back) : (RE.union a b).Back :=
  ⟨fun G x y h => h.elim (ha.porf G x y) (hb.porf G x y),
    fun G n hn x y hx hy h => h.imp (ha.restrict G n hn x y hx hy) (hb.restrict G n hn x y hx hy)⟩

theorem seq {a b : RE Md X V O} (ha : a.Back) (hb : b.Back) : (RE.seq a b).Back :=
  ⟨fun G x y ⟨c, h1, h2⟩ => star_trans (ha.porf G x c h1) (hb.porf G c y h2),
    fun G n hn x y hx hy ⟨c, h1, h2⟩ =>
      have hc := hn.of_star (hb.porf G c y h2) hy
      ⟨c, ha.restrict G n hn x c hx hc h1, hb.restrict G n hn c y hc hy h2⟩⟩

theorem plus {a : RE Md X V O} (ha : a.Back) : (RE.plus a).Back := by
  refine ⟨fun G x y h => ?_, fun G n hn x y hx hy h => ?_⟩
  · induction h with
    | single h1 => exact ha.porf G _ _ h1
    | tail _ h2 ih => exact star_trans ih (ha.porf G _ _ h2)
  · induction h with
    | single h1 => exact .single (ha.restrict G n hn _ _ hx hy h1)
    | tail _ h2 ih =>
      have hc := hn.of_star (ha.porf G _ _ h2) hy
      exact .tail (ih hc) (ha.restrict G n hn _ _ hc hy h2)

theorem interStat {a : RE Md X V O} (ha : a.Back)
    (s : Eid → Lab Md X V O → Eid → Lab Md X V O → Bool) : (RE.inter a (RE.stat s)).Back :=
  ⟨fun G x y h => ha.porf G x y h.1,
    fun G n hn x y hx hy h => ⟨ha.restrict G n hn x y hx hy h.1, stat_restrict hx hy h.2⟩⟩

theorem filt (p : Lab Md X V O → Bool) : (RE.filt p).Back :=
  stat fun _ _ _ h => .inl (den_filt.mp h).1

theorem id : (RE.id : RE Md X V O).Back := stat fun _ _ _ h => .inl (den_id.mp h).1

theorem opt {a : RE Md X V O} (ha : a.Back) : (RE.opt a).Back := union id ha

theorem star {a : RE Md X V O} (ha : a.Back) : (RE.star a).Back := opt (plus ha)

theorem sb : (RE.sb : RE Md X V O).Back :=
  stat fun G _ _ h => .inr (.single (.inl (.single (Graph.poStep_iff_union.mpr (.inl (by rw [← den_sb]; exact h))))))

theorem poStep : (RE.poStep : RE Md X V O).Back :=
  stat fun G _ _ h => .inr (.single (.inl (.single (by rw [← den_poStep]; exact h))))

theorem po : (RE.po : RE Md X V O).Back := plus poStep

theorem sbLoc [DecidableEq X] : (RE.sbLoc : RE Md X V O).Back := interStat sb _

/-- Synchronising reads-from, as reads-from, stays inside closed prefixes. -/
theorem rfS [ModeClass Md] : (RE.rfS : RE Md X V O).Back := interStat rf _

end Back
end RE

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type}

/-! ## The fragment -/

section Fragment
variable [ModeClass Md]

/-- **The laws of a sequentially consistent mode**: it is atomic, it releases and it acquires.
The DRF-SC theorem needs them to make two SC accesses synchronise. -/
class ScLaws (Md : Type) [ModeClass Md] : Prop where
  /-- an SC mode is atomic -/
  sc_atomic : ∀ m : Md, ModeClass.sc m = true → ModeClass.atomic m = true
  /-- an SC mode releases -/
  sc_rel : ∀ m : Md, ModeClass.sc m = true → ModeClass.rel m = true
  /-- an SC mode acquires -/
  sc_acq : ∀ m : Md, ModeClass.sc m = true → ModeClass.acq m = true

end Fragment

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type}

section Fragment
variable [ModeClass Md]

/-- the mode takes part in synchronisation: atomic, releasing or acquiring -/
def ModeClass.syncs (m : Md) : Bool := ModeClass.atomic m || ModeClass.rel m || ModeClass.acq m

namespace Graph

/-- **No two atomic accesses to one location have apart modes** (`ModeClass.apart`): reads-from
between two atomic accesses is then synchronising reads-from (`RE.rfS`). A condition on the labels
only, which an instance with no apart modes meets on every graph (`noApartAtomics_of`). -/
def NoApartAtomics (G : Graph Md X V O) : Prop :=
  ∀ a b la lb x, G.lab a = some la → G.lab b = some lb → la.loc? = some x → lb.loc? = some x →
    la.md ModeClass.atomic = true → lb.md ModeClass.atomic = true → la.apart lb = false

/-- **The fragment of the general DRF-SC theorem**: every synchronising event is sequentially
consistent (an access or fence whose mode is atomic, releasing or acquiring has an SC mode). Two
SC accesses with apart modes do not synchronise; the general theorem counts them as a race
(`Graph.RaceA`) instead of excluding them. -/
def ScModes (G : Graph Md X V O) : Prop :=
  ∀ e l, G.lab e = some l → l.md ModeClass.syncs = true → l.md ModeClass.sc = true

/-- **The fragment of the DRF-SC theorem with data races only**: every synchronising event is
sequentially consistent (`ScModes`), and no two atomic accesses to one location have apart modes,
so that two SC accesses synchronise. -/
structure ScSync (G : Graph Md X V O) : Prop where
  /-- every synchronising event is SC -/
  sc : ∀ e l, G.lab e = some l → l.md ModeClass.syncs = true → l.md ModeClass.sc = true
  /-- no two atomic accesses to one location have apart modes -/
  nap : G.NoApartAtomics

/-- The fragment with data races only is in the general fragment. -/
theorem ScSync.scModes {G : Graph Md X V O} (h : G.ScSync) : G.ScModes := h.sc

/-- **No two atomic accesses to one location of the labels `L` have apart modes**: the labels'
`NoApartAtomics` (`noApartAtomics_iff`), for a program's label functions. -/
def LabNoApartAtomics (L : Eid → Option (Lab Md X V O)) : Prop :=
  ∀ a b la lb x, L a = some la → L b = some lb → la.loc? = some x → lb.loc? = some x →
    la.md ModeClass.atomic = true → lb.md ModeClass.atomic = true → la.apart lb = false

theorem noApartAtomics_iff {G : Graph Md X V O} : G.NoApartAtomics ↔ LabNoApartAtomics G.lab :=
  Iff.rfl

/-- Labels of one mode are apart from the same labels. -/
theorem _root_.FVM.Concurrency.Lab.apart_congr {la la' lb lb' : Lab Md X V O}
    (ha : la.mode? = la'.mode?) (hb : lb.mode? = lb'.mode?) : la.apart lb = la'.apart lb' := by
  unfold Lab.apart; rw [ha, hb]

omit [ModeClass Md] in
/-- Labels of one mode pass the same mode filters. -/
theorem _root_.FVM.Concurrency.Lab.md_congr {l l' : Lab Md X V O} (h : l.mode? = l'.mode?)
    (p : Md → Bool) : l.md p = l'.md p := by
  unfold Lab.md; rw [h]

/-- **Replacing a label by one of the same location and mode keeps `LabNoApartAtomics`.** -/
theorem LabNoApartAtomics.replace {L : Eid → Option (Lab Md X V O)} {m : Eid}
    {l l' : Lab Md X V O} (h : LabNoApartAtomics L) (hl : L m = some l) (hloc : l'.loc? = l.loc?)
    (hmode : l'.mode? = l.mode?) : LabNoApartAtomics (fun e => if e = m then some l' else L e) := by
  have orig : ∀ e le, (if e = m then some l' else L e) = some le →
      ∃ le0, L e = some le0 ∧ le.loc? = le0.loc? ∧ le.mode? = le0.mode? := fun e le he => by
    split at he
    · next hem => subst hem; cases he; exact ⟨l, hl, hloc, hmode⟩
    · exact ⟨le, he, rfl, rfl⟩
  intro a b la lb x ha hb hxa hxb hA hB
  obtain ⟨la0, ha0, hla, hma⟩ := orig a la ha
  obtain ⟨lb0, hb0, hlb, hmb⟩ := orig b lb hb
  rw [Lab.apart_congr hma hmb]
  exact h a b la0 lb0 x ha0 hb0 (hla ▸ hxa) (hlb ▸ hxb) (Lab.md_congr hma _ ▸ hA)
    (Lab.md_congr hmb _ ▸ hB)

/-- With no apart modes, no two atomic accesses are apart. -/
theorem noApartAtomics_of {G : Graph Md X V O} (h : ∀ m m' : Md, ModeClass.apart m m' = false) :
    G.NoApartAtomics :=
  fun _ _ la lb _ _ _ _ _ _ _ => Lab.apart_of_noApart h la lb

/-- Two atomic accesses to one location of a graph with `NoApartAtomics` are not apart. -/
theorem NoApartAtomics.of_sameLoc {G : Graph Md X V O} (h : G.NoApartAtomics) {a b : Eid}
    {la lb : Lab Md X V O} (ha : G.lab a = some la) (hb : G.lab b = some lb)
    (hl : G.sameLoc a b) (hA : la.md ModeClass.atomic = true) (hB : lb.md ModeClass.atomic = true) :
    la.apart lb = false := by
  obtain ⟨x, hxa, hxb⟩ := hl
  simp only [Graph.loc?, ha, hb, Option.bind_some] at hxa hxb
  exact h a b la lb x ha hb hxa hxb hA hB

/-- A graph whose atomic labels are those of a graph with no apart atomics has none. -/
theorem NoApartAtomics.of_lab {G H : Graph Md X V O} (h : G.NoApartAtomics)
    (hl : ∀ e l, H.lab e = some l → l.md ModeClass.atomic = true → G.lab e = some l) :
    H.NoApartAtomics :=
  fun a b la lb x ha hb hxa hxb hA hB => h a b la lb x (hl a la ha hA) (hl b lb hb hB) hxa hxb hA hB

/-- In a well-formed graph with no apart atomics, reads-from between two atomic accesses is
synchronising reads-from. -/
theorem NoApartAtomics.rfS {G : Graph Md X V O} (h : G.NoApartAtomics) (hG : G.Wf) {w r : Eid}
    (hrf : G.rf r = some w) (hw : G.IsAtomic w) (hr : G.IsAtomic r) :
    (RE.rfS : RE Md X V O).den G w r := by
  obtain ⟨lw, hlw, hA⟩ := hw
  obtain ⟨lr, hlr, hB⟩ := hr
  exact RE.rfS_of hrf hlw hlr (h.of_sameLoc hlw hlr (sameLoc_symm (hG.rf_dom r w hrf).2.2) hA hB)

/-- **No data race under the happens-before `hb`**, by default RC11's with the release sequence
`rs`. A model with its own happens-before (a scoped one) supplies it; the DRF-SC theorems are stated
at RC11's. -/
def RaceFree (rs : RE Md X V O) (G : Graph Md X V O) (hb : Rel := (RC11.hb rs).den G) : Prop :=
  ¬ G.Racy hb

/-- **A race-free graph with no apart atomics has no apart race**: of two accesses with apart
modes, unordered by happens-before, one is not atomic, so they race (`Graph.Race`). This
gives the apart-freedom the narrow race-rule theorems obtain from the fragment's `nap`. -/
theorem RaceFree.apartFree {rs : RE Md X V O} {G : Graph Md X V O} (hfree : G.RaceFree rs)
    (hnap : G.NoApartAtomics) : G.ApartFree ((RC11.hb rs).den G) := by
  rintro a b ⟨hne, hl, hw, ⟨la, lb, ha, hb, hap⟩, hab, hba⟩
  refine hfree ⟨a, b, hne, hl, hw, fun ⟨⟨la', ha', hA⟩, ⟨lb', hb', hB⟩⟩ => ?_, hab, hba⟩
  rw [ha] at ha'; cases ha'; rw [hb] at hb'; cases hb'
  rw [hnap.of_sameLoc ha hb hl hA hB] at hap; exact Bool.false_ne_true hap

/-- **A race of either kind** under `hb`: a data race (`Race`) or an apart race (`ApartRace`).
The general DRF-SC theorem counts both: two atomic accesses to one location with apart modes do
not act atomically together, so happens-before must order them as it orders a data race. -/
def RaceA (G : Graph Md X V O) (hb : Rel) (a b : Eid) : Prop := G.Race hb a b ∨ G.ApartRace hb a b

/-- **No race of either kind under the happens-before `hb`**, by default RC11's with the release
sequence `rs`: no data race (`RaceFree`) and no apart race (`raceFreeA_iff`). -/
def RaceFreeA (rs : RE Md X V O) (G : Graph Md X V O) (hb : Rel := (RC11.hb rs).den G) : Prop :=
  ∀ a b, ¬ G.RaceA hb a b

/-- **No reads-from edge is an apart race**: a read and its source whose modes are apart are
ordered by RC11's happens-before. What the graph-level DRF-SC theorem asks besides `RaceFree` in
the general fragment (`sc_of_rc11A`): a graph with no race of either kind has it
(`RaceFreeA.rfApartFree`), and so does a race-free graph of the narrow fragment
(`RaceFree.rfApartFree`). -/
def RfApartFree (rs : RE Md X V O) (G : Graph Md X V O) : Prop :=
  ∀ w r, G.rf r = some w → ¬ G.ApartRace ((RC11.hb rs).den G) w r

section RaceA
variable {G : Graph Md X V O} {rs : RE Md X V O} {hb : Rel} {a b : Eid}

/-- The events of a race of either kind are events of the graph. -/
theorem RaceA.mem (h : G.RaceA hb a b) : G.mem a ∧ G.mem b := by
  rcases h with ⟨_, ⟨_, ha, hb⟩, _⟩ | ⟨_, ⟨_, ha, hb⟩, _⟩ <;>
    exact ⟨mem_of_loc? ha, mem_of_loc? hb⟩

/-- A race of either kind joins two events at one location. -/
theorem RaceA.sameLoc (h : G.RaceA hb a b) : G.sameLoc a b := by
  rcases h with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> exact h

/-- A race of either kind joins two distinct events. -/
theorem RaceA.ne (h : G.RaceA hb a b) : a ≠ b := by
  rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h

/-- Happens-before orders the events of a race of either kind neither way. -/
theorem RaceA.not_hb (h : G.RaceA hb a b) : ¬ hb a b ∧ ¬ hb b a := by
  rcases h with ⟨_, _, _, _, h1, h2⟩ | ⟨_, _, _, _, h1, h2⟩ <;> exact ⟨h1, h2⟩

/-- **A race of either kind with an end that is not atomic is a data race.** -/
theorem RaceA.race_of_left (h : G.RaceA hb a b) (hna : ¬ G.IsAtomic a) : G.Race hb a b := by
  rcases h with h | ⟨hne, hl, hw, -, hab, hba⟩
  · exact h
  · exact ⟨hne, hl, hw, fun h => hna h.1, hab, hba⟩

/-- A race of either kind with an end that is not atomic is a data race. -/
theorem RaceA.race_of_right (h : G.RaceA hb a b) (hna : ¬ G.IsAtomic b) : G.Race hb a b := by
  rcases h with h | ⟨hne, hl, hw, -, hab, hba⟩
  · exact h
  · exact ⟨hne, hl, hw, fun h => hna h.2, hab, hba⟩

/-- No race of either kind: no data race and no apart race. -/
theorem raceFreeA_iff : G.RaceFreeA rs ↔ G.RaceFree rs ∧ G.ApartFree ((RC11.hb rs).den G) :=
  ⟨fun h => ⟨fun ⟨a, b, hab⟩ => h a b (.inl hab), fun a b hab => h a b (.inr hab)⟩,
    fun ⟨h1, h2⟩ a b hab => hab.elim (fun h => h1 ⟨a, b, h⟩) (h2 a b)⟩

theorem RaceFreeA.raceFree (h : G.RaceFreeA rs) : G.RaceFree rs := (raceFreeA_iff.mp h).1

theorem RaceFreeA.apartFree (h : G.RaceFreeA rs) : G.ApartFree ((RC11.hb rs).den G) :=
  (raceFreeA_iff.mp h).2

/-- With no race of either kind, no reads-from edge is an apart race. -/
theorem RaceFreeA.rfApartFree (h : G.RaceFreeA rs) : G.RfApartFree rs :=
  fun w r _ hap => h w r (.inr hap)

/-- A graph with races of either kind has one. -/
theorem exists_raceA (h : ¬ G.RaceFreeA rs) : ∃ a b, G.RaceA ((RC11.hb rs).den G) a b :=
  Classical.byContradiction fun hno => h fun a b hab => hno ⟨a, b, hab⟩

/-- **A race-free graph with no apart atomics has no race of either kind** (`RaceFree.apartFree`):
in the narrow fragment the two race notions agree. -/
theorem RaceFree.raceFreeA (hfree : G.RaceFree rs) (hnap : G.NoApartAtomics) : G.RaceFreeA rs :=
  raceFreeA_iff.mpr ⟨hfree, hfree.apartFree hnap⟩

/-- A race-free graph with no apart atomics has no reads-from edge that is an apart race. -/
theorem RaceFree.rfApartFree (hfree : G.RaceFree rs) (hnap : G.NoApartAtomics) :
    G.RfApartFree rs :=
  (hfree.raceFreeA hnap).rfApartFree

end RaceA

end Graph

end Fragment

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type}

/-! ## Happens-before follows `po ∪ rf` and is exact on closed prefixes -/

section Seq
variable [ModeClass Md]

/-- **What the DRF-SC theorem needs of a release sequence**: it starts at every atomic write, it
stays at one location, it follows `po ∪ rf` and stays inside closed prefixes (`RE.Back`), and it
only loops at a new event that program order leaves (`FVM.Libraries.Memory.WeakModels.Sink`), so
that happens-before does not leave such an event. Both of RC11's have it (`rs11_ok`, `rs20_ok`). -/
structure RsOk (rs : RE Md X V O) : Prop where
  /-- the sequence starts at every atomic write -/
  refl : ∀ (G : Graph Md X V O) w l, G.lab w = some l →
    (l.isW && l.md ModeClass.atomic) = true → rs.den G w w
  /-- the sequence stays at one location -/
  loc : ∀ (G : Graph Md X V O), G.Wf → ∀ a b, rs.den G a b → G.sameLoc a b
  /-- the sequence follows `po ∪ rf` and stays inside closed prefixes -/
  back : rs.Back
  /-- the sequence only loops at a new event that program order leaves -/
  leaves : ∀ (G' : Graph Md X V O) e, PoSink G' e → rs.Leaves G' e .loop

/-- A chain of updates, each reading from the previous write, stays at one location. -/
theorem sameLoc_of_updChain {G : Graph Md X V O} (hG : G.Wf) {a b : Eid} (ha : G.sameLoc a a)
    (h : (star (seq rfS (filt Lab.isU)) : RE Md X V O).den G a b) : G.sameLoc a b := by
  rcases h with h | h
  · obtain ⟨rfl, -⟩ := den_id.mp h; exact ha
  · induction h with
    | single h1 =>
      obtain ⟨c, h1, h2⟩ := h1
      obtain ⟨rfl, -⟩ := den_filt.mp h2
      exact sameLoc_symm (hG.rf_dom _ _ h1.1).2.2
    | tail _ h2 ih =>
      obtain ⟨c, h1, h2⟩ := h2
      obtain ⟨rfl, -⟩ := den_filt.mp h2
      exact sameLoc_trans ih (sameLoc_symm (hG.rf_dom _ _ h1.1).2.2)

/-- The C++20 release sequence has what the DRF-SC theorem needs. -/
theorem rs20_ok : RsOk (RC11.rs20 : RE Md X V O) where
  refl _ _ _ hl hW := RC11.rs20_refl hl hW
  loc G hG a b := fun ⟨c, h1, h2⟩ => by
    obtain ⟨rfl, l, hl, hW⟩ := den_filt.mp h1
    exact sameLoc_of_updChain hG (sameLoc_self_of_isW ⟨l, hl, (Bool.and_eq_true _ _).mp hW |>.1⟩) h2
  back := .seq (.filt _) (.star (.seq .rfS (.filt _)))
  leaves _ _ _ := RC11.rs20_leaves

/-- The C++11 release sequence has what the DRF-SC theorem needs. -/
theorem rs11_ok [DecidableEq X] : RsOk (RC11.rs11 : RE Md X V O) where
  refl _ _ _ hl hW := RC11.rs11_refl hl hW
  loc G hG a b := fun ⟨c1, h1, c2, h2, c3, h3, h4⟩ => by
    obtain ⟨rfl, l, hl, hW⟩ := den_filt.mp h1
    obtain ⟨rfl, -⟩ := den_filt.mp h3
    have haa : G.sameLoc a a := sameLoc_self_of_isW ⟨l, hl, hW⟩
    have hac : G.sameLoc a c2 := by
      rcases h2 with h2 | ⟨-, h2⟩
      · obtain ⟨rfl, -⟩ := den_id.mp h2; exact haa
      · exact den_loc.mp h2
    exact sameLoc_trans hac (sameLoc_of_updChain hG (sameLoc_trans (sameLoc_symm hac) hac) h4)
  back := .seq (.filt _) (.seq (.opt .sbLoc) (.seq (.filt _) (.star (.seq .rfS (.filt _)))))
  leaves _ _ h := RC11.rs11_leaves h

section HB
variable {rs : RE Md X V O} {G : Graph Md X V O}

/-- Synchronises-with stays inside closed prefixes. -/
theorem sw_back (hrs : rs.Back) : (RC11.sw rs).Back :=
  .seq (.filt _) (.seq (.opt (.seq (.filt _) .sb)) (.seq hrs (.seq .rfS (.seq (.filt _)
    (.seq (.opt (.seq .sb (.filt _))) (.filt _))))))

/-- **Happens-before stays inside closed prefixes.** -/
theorem hb_back (hrs : rs.Back) : (RC11.hb rs).Back := .plus (.union .po (sw_back hrs))

/-- **A closed prefix computes happens-before between its events exactly.** -/
theorem hb_restrict_iff (hrs : rs.Back) {n : Nat → Nat} (hn : G.PorfClosed n) {a b : Eid}
    (ha : a.idx < n a.tid) (hb : b.idx < n b.tid) :
    (RC11.hb rs).den (G.restrict n) a b ↔ (RC11.hb rs).den G a b :=
  ⟨den_restrict G n _ a b, (hb_back hrs).restrict G n hn a b ha hb⟩

/-- Synchronises-with is a `po ∪ rf` path: it passes through a reads-from edge. -/
theorem sw_porf (hrs : rs.Back) {a b : Eid} (h : (RC11.sw rs).den G a b) :
    Rel.plus G.porf a b := by
  obtain ⟨c1, h1, c2, h2, c3, h3, c4, h4, h5⟩ := h
  have hpre := (RE.Back.seq (.filt _) (.seq (.opt (.seq (.filt _) .sb)) hrs)).porf G a c3
    ⟨c1, h1, c2, h2, h3⟩
  have hpost := (RE.Back.seq (.filt _) (.seq (.opt (.seq .sb (.filt _))) (.filt _))).porf G c4 b h5
  exact plus_star (star_plus hpre (.single (.inr h4.1))) hpost

/-- **Happens-before is a `po ∪ rf` path.** -/
theorem hb_porf (hrs : rs.Back) {a b : Eid} (h : (RC11.hb rs).den G a b) : Rel.plus G.porf a b :=
  transGen_flatten (transGen_mono (fun _ _ h => h.elim (fun h => .single (.inl (den_po ▸ h)))
    (sw_porf hrs)) h)

/-- Synchronises-with ends at an atomic read or a fence. -/
theorem sw_end {a b : Eid} (h : (RC11.sw rs).den G a b) :
    G.has (fun l => l.isR && l.md ModeClass.atomic) b ∨ G.has Lab.isF b := by
  obtain ⟨-, -, -, -, -, -, c4, -, c5, h5, c6, h6, h7⟩ := h
  obtain ⟨rfl, -⟩ := den_filt.mp h7
  obtain ⟨rfl, hR⟩ := den_filt.mp h5
  rcases h6 with h6 | ⟨d, -, hF⟩
  · obtain ⟨rfl, -⟩ := den_id.mp h6; exact .inl hR
  · obtain ⟨rfl, hF'⟩ := den_filt.mp hF; exact .inr hF'

/-- **Happens-before into an access that is not atomic ends with program order**: synchronisation
ends at an atomic read or a fence. -/
theorem hb_into_plain {a b : Eid} (h : (RC11.hb rs).den G a b) (hna : ¬ G.IsAtomic b)
    (hnf : ¬ G.has Lab.isF b) : ∃ c, (c = a ∨ (RC11.hb rs).den G a c) ∧ G.po c b := by
  have hsw : ∀ c, ¬ (RC11.sw rs).den G c b := fun c hs => by
    rcases sw_end hs with ⟨l, hl, hp⟩ | hF
    · exact hna ⟨l, hl, ((Bool.and_eq_true _ _).mp hp).2⟩
    · exact hnf hF
  cases h with
  | single h1 => exact ⟨a, .inl rfl, h1.elim (fun h => den_po ▸ h) fun h => (hsw a h).elim⟩
  | tail h1 h2 => exact ⟨_, .inr h1, h2.elim (fun h => den_po ▸ h) fun h => (hsw _ h).elim⟩

/-- Happens-before is irreflexive under coherence-only's coherence axiom, RC11's. -/
theorem hb_irrefl_coh [DecidableEq X] {src : Sourceless} (hrs : rs.Back) (hG : G.Wf)
    (hc : (Coh.cat rs).cons src G) (a : Eid) : ¬ (RC11.hb rs).den G a a := fun h =>
  Coh.irrefl_hb_eco hc a ⟨a, h, .inl (den_id.mpr ⟨rfl, (mem_of_porf hG
    (transGen_head (hb_porf hrs h)).choose_spec).1⟩)⟩

/-- Happens-before is irreflexive under RC11's coherence axiom. -/
theorem hb_irrefl [DecidableEq X] {src : Sourceless} (hrs : rs.Back) (hG : G.Wf)
    (hc : (RC11.cat rs).cons src G) (a : Eid) : ¬ (RC11.hb rs).den G a a :=
  hb_irrefl_coh hrs hG (Coh.of_rc11 hc) a

end HB

end Seq

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type}

section Seq
variable [ModeClass Md]

/-! ## Reads-from is happens-before (K) -/

theorem Graph.ScModes.sc_of_atomic {G : Graph Md X V O} (h : G.ScModes) {e : Eid}
    {l : Lab Md X V O} (hl : G.lab e = some l) (ha : l.md ModeClass.atomic = true) :
    l.md ModeClass.sc = true :=
  h e l hl (Lab.md_mono (fun m hm => by simp [ModeClass.syncs, hm]) l ha)

theorem Graph.ScSync.sc_of_atomic {G : Graph Md X V O} (h : G.ScSync) {e : Eid}
    {l : Lab Md X V O} (hl : G.lab e = some l) (ha : l.md ModeClass.atomic = true) :
    l.md ModeClass.sc = true :=
  h.scModes.sc_of_atomic hl ha

end Seq

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type}

section Seq
variable [ModeClass Md]

section K
variable [ScLaws Md] {G : Graph Md X V O}

/-- **K in the general fragment: reads-from is happens-before** in a coherence-only consistent
graph whose synchronising events are SC, with no data race and no reads-from edge that is an apart
race. Two atomic accesses whose modes are not apart synchronise; with apart modes, happens-before
orders them since they do not race, and not backwards by coherence; no event reads from itself
(`Coh.rf_irrefl`). -/
theorem rf_sub_hbA_coh [DecidableEq X] {rs : RE Md X V O} {src : Sourceless} (hrs : RsOk rs)
    (hG : G.Wf) (hc : (Coh.cat rs).cons src G) (hsync : G.ScModes) (hfree : G.RaceFree rs)
    (hrfa : G.RfApartFree rs) {w r : Eid} (hrf : G.rf r = some w) : (RC11.hb rs).den G w r := by
  obtain ⟨hr, hw, hl⟩ := hG.rf_dom r w hrf
  have hne : w ≠ r := by
    rintro rfl
    exact Coh.rf_irrefl hG hc w hrf
  have hrw : ¬ (RC11.hb rs).den G r w :=
    fun hrw => Coh.irrefl_hb_eco hc r ⟨w, hrw, .inr (.single (.inl hrf))⟩
  by_cases hat : G.IsAtomic w ∧ G.IsAtomic r
  · obtain ⟨⟨lw, hlw, haw⟩, ⟨lr, hlr, har⟩⟩ := hat
    obtain ⟨_, hlw', hW⟩ := hw
    obtain ⟨_, hlr', hR⟩ := hr
    rw [hlw] at hlw'; cases hlw'
    rw [hlr] at hlr'; cases hlr'
    cases hap : lw.apart lr
    · exact .single (.inr (RC11.sw_of_rf (hrs.refl G w lw hlw (by simp [hW, haw])) hlw
        (Lab.md_mono (fun m => ScLaws.sc_rel m) lw (hsync.sc_of_atomic hlw haw)) hlr
        (by simp [hR, har]) (Lab.md_mono (fun m => ScLaws.sc_acq m) lr (hsync.sc_of_atomic hlr har))
        hrf hap))
    · exact Classical.byContradiction fun hnot => hrfa w r hrf
        ⟨hne, sameLoc_symm hl, .inl ⟨lw, hlw, hW⟩, ⟨lw, lr, hlw, hlr, hap⟩, hnot, hrw⟩
  · refine Classical.byContradiction fun hnot => hfree ?_
    exact ⟨w, r, hne, sameLoc_symm hl, .inl hw, hat, hnot, hrw⟩

/-- **K in the general fragment, for RC11** (`rf_sub_hbA_coh`). -/
theorem rf_sub_hbA [DecidableEq X] {rs : RE Md X V O} {src : Sourceless} (hrs : RsOk rs)
    (hG : G.Wf) (hc : (RC11.cat rs).cons src G) (hsync : G.ScModes) (hfree : G.RaceFree rs)
    (hrfa : G.RfApartFree rs) {w r : Eid} (hrf : G.rf r = some w) : (RC11.hb rs).den G w r :=
  rf_sub_hbA_coh hrs hG (Coh.of_rc11 hc) hsync hfree hrfa hrf

/-- **K: reads-from is happens-before** in a race-free coherence-only consistent graph whose
synchronising events are SC and whose atomic accesses to one location are not apart
(`rf_sub_hbA_coh`). -/
theorem rf_sub_hb_coh [DecidableEq X] {rs : RE Md X V O} {src : Sourceless} (hrs : RsOk rs)
    (hG : G.Wf) (hc : (Coh.cat rs).cons src G) (hsync : G.ScSync) (hfree : G.RaceFree rs)
    {w r : Eid} (hrf : G.rf r = some w) : (RC11.hb rs).den G w r :=
  rf_sub_hbA_coh hrs hG hc hsync.scModes hfree (hfree.rfApartFree hsync.nap) hrf

/-- **K: reads-from is happens-before** in a race-free RC11-consistent graph whose synchronising
events are SC and whose atomic accesses to one location are not apart (`rf_sub_hbA`). -/
theorem rf_sub_hb [DecidableEq X] {rs : RE Md X V O} {src : Sourceless} (hrs : RsOk rs)
    (hG : G.Wf) (hc : (RC11.cat rs).cons src G) (hsync : G.ScSync) (hfree : G.RaceFree rs)
    {w r : Eid} (hrf : G.rf r = some w) : (RC11.hb rs).den G w r :=
  rf_sub_hbA hrs hG hc hsync.scModes hfree (hfree.rfApartFree hsync.nap) hrf

end K

end Seq

end FVM.Memory.Binding
