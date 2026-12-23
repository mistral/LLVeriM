import FVM.Libraries.Concurrency.Model.NoTear
import FVM.Libraries.Concurrency.Model.Init
import FVM.Tests.Concurrency.Model.Support

/-!
# Tests of `FVM.Libraries.Concurrency.Model.NoTear`

Labels over two locations `x` (`0`) and `y` (`1`), the modes the tests' memory orders paired with
the group of the access and the event's position in it (`GM`, `grp`, `gpos`): the events one access
logs share its group, and an access is its group, its thread and its first event (`Graph.aacc`).

* **A torn read** (`torn`): thread `0` writes `x, y := 1` as the relaxed group `1`, thread `1`
  writes `x, y := 2` as the relaxed group `2`, coherence-after; thread `2` reads `x = 1` and
  `y = 2` as the relaxed group `3`. Per location, SC accepts it (`torn_sc`);
  no tearing rejects it (`torn_not`), and so does SC with no tearing.
* **A whole read** (`whole`): thread `2` reads `x = 2` and `y = 2`, both from group `2`: no
  tearing holds (`whole_noTear`), and survives the restriction to any prefix.
* **Groups numbered per thread** (`tornPer`): threads `0` and `1` each write `x` and `y` as their
  group `0`, as a language that numbers its groups from `0` on every thread logs them, and thread
  `2` reads `x` from the first write and `y` from the second. The two sources share a bare group
  (`tornPer_grp`), so comparing the sources' groups would accept this torn read; no tearing compares
  their accesses and rejects it (`tornPer_not`), and so does no tearing among joint sources
  (`tornPer_not'`). Reading both locations from one of the writes meets both (`wholePer_noTear`,
  `wholePer_noTearJ`).
* **Plain reads are not constrained** (`plainTorn`): the torn read with non-atomic reads is kept,
  the modes leaving the untorn ones at the default, the atomic ones. With every mode untorn
  (`allUntorn`, as for a language whose plain accesses do not tear), it is rejected; and so it is
  by default at modes whose classifier names every mode untorn (`UM`, `plainTornU`).
* SC with initial values and no tearing is truncation-exact (`TruncExact.withNoTear`).
* **Joint sources read apartness from the write** (`OM`, one-sided modes): a high read's source
  write at the low level has no joint access, the low mode being apart from the high one; a low
  read's source at the high level has one. At every mode type, a source with a joint access is one
  whose mode is not apart from the reader's, as synchronising reads-from asks.

The helpers (`noTear_of_events`, `mem_of_aacc`, `live_of_events`) decide the predicates on a
graph's events; the group tests use them (`FVM.Tests.Concurrency.Model.Extension.Group`).
-/

namespace FVM.Tests.Concurrency.Model.NoTear

open FVM.Concurrency Graph FVM.Tests.Concurrency.Model
open FVM.Concurrency.Check

/-- The tests' memory orders, with the group of the access and the event's position in it. -/
abbrev GM := Mo × Nat × Nat

instance : ModeClass GM where
  atomic m := ModeClass.atomic m.1
  rel m := ModeClass.rel m.1
  acq m := ModeClass.acq m.1
  sc m := ModeClass.sc m.1

/-- the group of an access: the second component of its mode -/
def grp (m : GM) : Option Nat := some m.2.1

/-- the position in the access: the third component of its mode -/
def gpos (m : GM) : Nat := m.2.2

/-- labels with grouped modes, over natural-number locations and values -/
abbrev GL := Lab GM Nat Nat Empty
/-- graphs of such labels -/
abbrev GG := Graph GM Nat Nat Empty

/-! ## Deciding the predicates on a graph's events -/

/-- No event of a graph joins thread `t`, checked on its events. -/
theorem live_of_events {Md X V O : Type} {G : Graph Md X V O} {t : Nat}
    (h : ∀ e ∈ G.events, G.lab e ≠ some (.join t)) : ∀ a, G.lab a ≠ some (.join t) :=
  fun a ha => h a ((mem_events a).mpr (mem_of_lab ha)) ha

/-- An event that belongs to an untorn access is an event of the graph. -/
theorem mem_of_aacc {G : GG} {e : Eid} {a : Nat × Nat × Int} (h : G.aacc grp gpos e = some a) :
    e ∈ G.events := by
  simp only [Graph.aacc, Option.bind_eq_some_iff] at h
  obtain ⟨l, hl, -⟩ := h
  exact (mem_events e).mpr (mem_of_lab hl)

/-- No tearing, checked on a graph's events as a boolean: two events of one access whose sources
belong to untorn accesses read from one access. (As a proposition over the events, its decision
instance outgrows the default bound of instance synthesis.) -/
theorem noTear_of_events {G : GG}
    (h : (G.events.all fun r => G.events.all fun r' =>
      (G.aacc grp gpos r).isNone || G.aacc grp gpos r != G.aacc grp gpos r' ||
      (G.srcAcc grp gpos r).isNone || (G.srcAcc grp gpos r').isNone ||
      G.srcAcc grp gpos r == G.srcAcc grp gpos r') = true) :
    G.NoTear grp gpos := by
  intro r r' a h₁ h₂ hr hr' hs hs'
  have := List.all_eq_true.mp (List.all_eq_true.mp h r (mem_of_aacc hr)) r' (mem_of_aacc hr')
  simpa [hr, hr', hs, hs'] using this

/-! ## A torn read -/

/-- Two relaxed write groups to `x` and `y`, the second coherence-after the first, and a relaxed
read group reading `x` from the first and `y` from the second. -/
abbrev torn : GG :=
  mkG [[.wr (.rlx, 1, 0) 0 1, .wr (.rlx, 1, 1) 1 1], [.wr (.rlx, 2, 0) 0 2, .wr (.rlx, 2, 1) 1 2],
      [.rd (.rlx, 3, 0) 0 1, .rd (.rlx, 3, 1) 1 2]]
    [(⟨2, 0⟩, ⟨0, 0⟩), (⟨2, 1⟩, ⟨1, 1⟩)] [(⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨1, 1⟩)]

theorem torn_wf : torn.Wf := wfB_iff.mp (by decide +kernel)

/-- **Per location, SC accepts the torn read**: thread `2` reads `x` between the two groups and `y`
after both. -/
theorem torn_sc : (SC.cat : Cat GM Nat Nat Empty).cons .forbidden torn :=
  cons_of_check (by decide +kernel) (by decide +kernel)

/-- **No tearing rejects it**: the access of group `3` reads from the accesses of groups `1` and
`2`. -/
theorem torn_not : ¬ torn.NoTear grp gpos := fun h =>
  absurd (h ⟨2, 0⟩ ⟨2, 1⟩ (3, 2, 0) (1, 0, 0) (2, 1, 0) (by decide) (by decide) (by decide)
    (by decide)) (by decide)

/-- **SC with no tearing rejects the torn read.** -/
example :
    ¬ ((SC.splitInit (fun _ => 0) : SplitModel GM Nat Nat Empty).withNoTear grp gpos).pre torn :=
  fun h => torn_not h.2

/-! ## A whole read -/

/-- The read group reads `x` and `y` from the second write group. -/
abbrev whole : GG :=
  mkG [[.wr (.rlx, 1, 0) 0 1, .wr (.rlx, 1, 1) 1 1], [.wr (.rlx, 2, 0) 0 2, .wr (.rlx, 2, 1) 1 2],
      [.rd (.rlx, 3, 0) 0 2, .rd (.rlx, 3, 1) 1 2]]
    [(⟨2, 0⟩, ⟨1, 0⟩), (⟨2, 1⟩, ⟨1, 1⟩)] [(⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨1, 1⟩)]

theorem whole_noTear : whole.NoTear grp gpos := noTear_of_events (by decide)

/-- **SC with no tearing accepts the whole read.** -/
example :
    ((SC.splitInit (fun _ => 0) : SplitModel GM Nat Nat Empty).withNoTear grp gpos).pre whole :=
  ⟨SC.pre_of_forbidden (cons_of_check (by decide +kernel) (by decide +kernel)), whole_noTear⟩

/-- **No tearing survives the restriction** to thread `2`'s first read. -/
example : (whole.restrict fun t => if t = 2 then 1 else 2).NoTear grp gpos :=
  whole_noTear.restrict _

/-! ## Groups numbered per thread

A language may number its groups from `0` on every thread, so that two threads' accesses share a
group number. No tearing compares the accesses of a read's sources (`Graph.srcAcc`), which carry
the thread and the first event; comparing their bare groups would accept the torn read below. -/

/-- Threads `0` and `1` each write `x` and `y` as their group `0`, thread `1`'s write
coherence-after; thread `2` reads `x = 1` from thread `0`'s write and `y = 2` from thread `1`'s, as
its group `0`. -/
abbrev tornPer : GG :=
  mkG [[.wr (.rlx, 0, 0) 0 1, .wr (.rlx, 0, 1) 1 1], [.wr (.rlx, 0, 0) 0 2, .wr (.rlx, 0, 1) 1 2],
      [.rd (.rlx, 0, 0) 0 1, .rd (.rlx, 0, 1) 1 2]]
    [(⟨2, 0⟩, ⟨0, 0⟩), (⟨2, 1⟩, ⟨1, 1⟩)] [(⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨1, 1⟩)]

/-- **Per location, SC accepts it**, as it accepts `torn`. -/
theorem tornPer_sc : (SC.cat : Cat GM Nat Nat Empty).cons .forbidden tornPer :=
  cons_of_check (by decide +kernel) (by decide +kernel)

/-- **The two sources share a bare group**: both writes name group `0`, so no tearing that compared
the sources' groups alone would accept this torn read. -/
theorem tornPer_grp : (tornPer.srcAcc grp gpos ⟨2, 0⟩).map (·.1) =
    (tornPer.srcAcc grp gpos ⟨2, 1⟩).map (·.1) := by decide

/-- **No tearing rejects it**: the read access `(0, 2, 0)` (group, thread, first event) reads from
the write accesses `(0, 0, 0)` and `(0, 1, 0)`. -/
theorem tornPer_not : ¬ tornPer.NoTear grp gpos := fun h =>
  absurd (h ⟨2, 0⟩ ⟨2, 1⟩ (0, 2, 0) (0, 0, 0) (0, 1, 0) (by decide) (by decide) (by decide)
    (by decide)) (by decide)

/-- **So does no tearing among joint sources**: no two modes are apart here, so both sources are
joint. -/
theorem tornPer_not' : ¬ tornPer.NoTearJ grp gpos := fun h =>
  absurd (h ⟨2, 0⟩ ⟨2, 1⟩ (0, 2, 0) (0, 0, 0) (0, 1, 0) (by decide) (by decide) (by decide)
    (by decide)) (by decide)

/-- The same writes; thread `2` reads `x = 2` and `y = 2`, both from thread `1`'s write. -/
abbrev wholePer : GG :=
  mkG [[.wr (.rlx, 0, 0) 0 1, .wr (.rlx, 0, 1) 1 1], [.wr (.rlx, 0, 0) 0 2, .wr (.rlx, 0, 1) 1 2],
      [.rd (.rlx, 0, 0) 0 2, .rd (.rlx, 0, 1) 1 2]]
    [(⟨2, 0⟩, ⟨1, 0⟩), (⟨2, 1⟩, ⟨1, 1⟩)] [(⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨1, 1⟩)]

/-- **A read from one write access meets no tearing**, though another thread's write names the same
group. -/
theorem wholePer_noTear : wholePer.NoTear grp gpos := noTear_of_events (by decide)

/-- **It meets no tearing among joint sources too** (`Graph.NoTear.noTearJ`). -/
theorem wholePer_noTearJ : wholePer.NoTearJ grp gpos := wholePer_noTear.noTearJ

/-! ## Plain reads -/

/-- The torn read with non-atomic reads. -/
abbrev plainTorn : GG :=
  mkG [[.wr (.rlx, 1, 0) 0 1, .wr (.rlx, 1, 1) 1 1], [.wr (.rlx, 2, 0) 0 2, .wr (.rlx, 2, 1) 1 2],
      [.rd (.na, 3, 0) 0 1, .rd (.na, 3, 1) 1 2]]
    [(⟨2, 0⟩, ⟨0, 0⟩), (⟨2, 1⟩, ⟨1, 1⟩)] [(⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨1, 1⟩)]

/-- **Non-atomic reads are not constrained** by default: they belong to no untorn group. -/
example : plainTorn.NoTear grp gpos := noTear_of_events (by decide)

/-- Every mode untorn, as a language whose plain accesses do not tear names them. -/
def allUntorn : GM → Bool := fun _ => true

/-- **With plain accesses untorn, the plain torn read is rejected**: the access of group `3` reads
from the accesses of groups `1` and `2`. -/
example : ¬ plainTorn.NoTear grp gpos allUntorn := fun h =>
  absurd (h ⟨2, 0⟩ ⟨2, 1⟩ (3, 2, 0) (1, 0, 0) (2, 1, 0) (by decide) (by decide) (by decide)
    (by decide)) (by decide)

/-- **The default is the language's choice, here the atomic one**: these modes leave
`ModeClass.untorn` at its default, so no tearing with the atomic modes named is the default's. -/
example : plainTorn.NoTear grp gpos ModeClass.atomic ↔ plainTorn.NoTear grp gpos := Iff.rfl

/-- The tests' memory orders with a group and a position, for a language whose plain accesses do not
tear either: its classifier names every mode untorn. -/
structure UM where
  order : Mo
  g : Nat
  p : Nat
  deriving DecidableEq

instance : ModeClass UM where
  atomic m := ModeClass.atomic m.order
  rel m := ModeClass.rel m.order
  acq m := ModeClass.acq m.order
  sc m := ModeClass.sc m.order
  untorn _ := true

/-- the group of an access -/
def ugrp (m : UM) : Option Nat := some m.g

/-- the position in the access -/
def upos (m : UM) : Nat := m.p

/-- The torn read with non-atomic reads, at these modes. -/
abbrev plainTornU : Graph UM Nat Nat Empty :=
  mkG [[.wr ⟨.rlx, 1, 0⟩ 0 1, .wr ⟨.rlx, 1, 1⟩ 1 1], [.wr ⟨.rlx, 2, 0⟩ 0 2, .wr ⟨.rlx, 2, 1⟩ 1 2],
      [.rd ⟨.na, 3, 0⟩ 0 1, .rd ⟨.na, 3, 1⟩ 1 2]]
    [(⟨2, 0⟩, ⟨0, 0⟩), (⟨2, 1⟩, ⟨1, 1⟩)] [(⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨1, 1⟩)]

/-- **No tearing reads the language's untorn modes by default**: at these modes the plain torn read
is rejected, the access of group `3` reading from the accesses of groups `1` and `2`. -/
example : ¬ plainTornU.NoTear ugrp upos := fun h =>
  absurd (h ⟨2, 0⟩ ⟨2, 1⟩ (3, 2, 0) (1, 0, 0) (2, 1, 0) (by decide) (by decide) (by decide)
    (by decide)) (by decide)

/-- **Over the atomic modes it is kept**: the reads, plain, belong to no untorn group then, and the
writes read nothing. -/
example : plainTornU.NoTear ugrp upos ModeClass.atomic := by
  intro r _ _ _ _ hr _ hs _
  have hm : r ∈ plainTornU.events := by
    simp only [Graph.aacc, Option.bind_eq_some_iff] at hr
    obtain ⟨l, hl, -⟩ := hr
    exact (mem_events r).mpr (mem_of_lab hl)
  have hev : ∀ e ∈ plainTornU.events, plainTornU.aacc ugrp upos e ModeClass.atomic = none ∨
      plainTornU.srcAcc ugrp upos e ModeClass.atomic = none := by decide
  rcases hev r hm with h | h
  · rw [h] at hr; cases hr
  · rw [h] at hs; cases hs

/-! ## Truncation-exactness -/

/-- **SC with initial values and no tearing is truncation-exact.** -/
example :
    ((SC.splitInit (fun _ => 0) : SplitModel GM Nat Nat Empty).withNoTear grp gpos).TruncExact :=
  (SC.truncExact_init _).withNoTear

/-! ## Joint sources read apartness from the write -/

/-- every one-sided mode in group `0` -/
def ogrp : OM → Option Nat := fun _ => some 0

#guard ((Lab.rd (OM.high .rlx) 0 1 : OL).jacc ogrp (fun _ => 0) ⟨0, 0⟩
  (.wr (OM.low .rlx) 0 1)).isNone
#guard (Lab.rd (OM.low .rlx) 0 1 : OL).jacc ogrp (fun _ => 0) ⟨0, 0⟩ (.wr (OM.high .rlx) 0 1) ==
  some (0, 0, 0)

/-- **A source with a joint access is one whose reads-from synchronises**: its mode is not apart
from the reader's, the write's mode first, at every mode type. -/
example {Md X V O γ : Type} [ModeClass Md] (grp : Md → Option γ) (pos : Md → Nat)
    (l lw : Lab Md X V O) (w : Eid) (h : (l.jacc grp pos w lw).isSome) : lw.apart l = false := by
  unfold Lab.jacc at h
  split at h
  · cases h
  · rename_i hap
    simpa using hap

/-! ## Positions, and the former comparison of groups

No tearing reads each event's access off the graph through `pos` (`Lab.aacc`); an earlier release
compared the bare untorn groups of the reading events and of their sources
(`OldNoTear`). A `pos` that splits an access lets torn reads pass (`noTear_pos_zero`: at
`fun _ => 0` every graph meets no tearing, `tornPer` included, which no tearing at the positions of
the log rejects). Where two events of one untorn group are of one access (`UniqueAcc`, as for a
language whose groups are unique and whose positions are those of the log), the two forms agree in
both directions (`old_iff_new`): no tearing neither weakens nor strengthens for such a language. -/

section Positions

variable {Md X V O γ : Type} [ModeClass Md] (gr : Md → Option γ) (ps : Md → Nat)

/-- **A position that ignores the access makes every event an access of its own**, so no tearing
holds of every graph. -/
theorem noTear_pos_zero (G : Graph Md X V O) (untorn : Md → Bool) :
    G.NoTear gr (fun _ => 0) untorn := by
  intro r r' a h h' hr hr' hs hs'
  have hrr : r = r' := by
    simp only [Graph.aacc, Lab.aacc, Lab.apos, Option.bind_eq_some_iff,
      Option.map_eq_some_iff] at hr hr'
    obtain ⟨l, hl, g, hg, rfl⟩ := hr
    obtain ⟨l', hl', g', hg', he⟩ := hr'
    obtain ⟨t, i⟩ := r
    obtain ⟨t', i'⟩ := r'
    have h0 : ∀ o : Option Md, (o.map fun _ => (0 : Nat)).getD 0 = 0 := by
      intro o; cases o <;> rfl
    simp only [h0, Prod.mk.injEq] at he
    simp only [Eid.mk.injEq]
    omega
  subst hrr
  rw [hs] at hs'
  exact Option.some.inj hs'

/-- **No tearing as an earlier release had it**: two events of one untorn group (`Graph.agrp`)
whose sources have an untorn group read from one group. It compares bare groups and reads no
position. -/
def OldNoTear (G : Graph Md X V O) (untorn : Md → Bool) : Prop :=
  ∀ r r' g h h', G.agrp gr r untorn = some g → G.agrp gr r' untorn = some g →
    ((G.rf r).bind fun w => G.agrp gr w untorn) = some h →
    ((G.rf r').bind fun w => G.agrp gr w untorn) = some h' → h = h'

/-- **Unique groups at the positions of the log**: two events of one untorn group are of one
access (`Graph.aacc`). -/
def UniqueAcc (G : Graph Md X V O) (untorn : Md → Bool) : Prop :=
  ∀ e e' g, G.agrp gr e untorn = some g → G.agrp gr e' untorn = some g →
    G.aacc gr ps e untorn = G.aacc gr ps e' untorn

variable {gr} {ps}

/-- **An event of an untorn group belongs to an access of that group.** -/
theorem aacc_of_agrp {G : Graph Md X V O} {untorn : Md → Bool} {e : Eid} {g : γ}
    (h : G.agrp gr e untorn = some g) : ∃ a, G.aacc gr ps e untorn = some a ∧ a.1 = g := by
  unfold Graph.agrp at h
  unfold Graph.aacc Lab.aacc
  cases hl : G.lab e with
  | none => simp [hl] at h
  | some l =>
    simp only [hl, Option.bind_some] at h ⊢
    exact ⟨_, by rw [h]; rfl, rfl⟩

/-- **Where two events of one untorn group are of one access, no tearing is the former comparison
of groups**, in both directions: no weakening, no strengthening. -/
theorem old_iff_new {G : Graph Md X V O} {untorn : Md → Bool} (hu : UniqueAcc gr ps G untorn) :
    OldNoTear gr G untorn ↔ G.NoTear gr ps untorn := by
  constructor
  · intro hold r r' a h h' hr hr' hs hs'
    have gr₁ := Graph.agrp_of_aacc hr
    have gr₂ := Graph.agrp_of_aacc hr'
    simp only [Graph.srcAcc, Option.bind_eq_some_iff] at hs hs'
    obtain ⟨w, hw, hwa⟩ := hs
    obtain ⟨w', hw', hwa'⟩ := hs'
    have he := hold r r' a.1 h.1 h'.1 gr₁ gr₂
      (by simp only [hw, Option.bind_some]; exact Graph.agrp_of_aacc hwa)
      (by simp only [hw', Option.bind_some]; exact Graph.agrp_of_aacc hwa')
    have hu' := hu w w' h.1 (Graph.agrp_of_aacc hwa) (he ▸ Graph.agrp_of_aacc hwa')
    rw [hwa, hwa'] at hu'
    exact Option.some.inj hu'
  · intro hnew r r' g h h' hr hr' hs hs'
    have hu1 := hu r r' g hr hr'
    obtain ⟨a, ha, -⟩ := aacc_of_agrp (ps := ps) hr
    simp only [Option.bind_eq_some_iff] at hs hs'
    obtain ⟨w, hw, hwg⟩ := hs
    obtain ⟨w', hw', hwg'⟩ := hs'
    obtain ⟨b, hb, rfl⟩ := aacc_of_agrp (ps := ps) hwg
    obtain ⟨b', hb', rfl⟩ := aacc_of_agrp (ps := ps) hwg'
    have := hnew r r' a b b' ha (hu1.symm.trans ha) (by simp [Graph.srcAcc, hw, hb])
      (by simp [Graph.srcAcc, hw', hb'])
    rw [this]

end Positions

/-- **At position `0` everywhere, the per-thread torn read passes no tearing**, which rejects it at
the positions of the log (`tornPer_not`). -/
example : tornPer.NoTear grp (fun _ => 0) := noTear_pos_zero _ _ _

end FVM.Tests.Concurrency.Model.NoTear
