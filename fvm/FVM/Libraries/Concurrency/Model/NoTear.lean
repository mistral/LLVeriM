import FVM.Libraries.Concurrency.Model.Modes
import FVM.Libraries.Concurrency.Model.Split

/-!
# No tearing: an untorn access reads one write

A language whose locations are smaller than its accesses (bytes of a multi-byte access) logs one
event per location, and the per-location models judge each event alone: SC accepts an
atomic read whose events read from two different atomic writes, one location from each (a *torn*
read; `FVM.Tests.Concurrency.Model.NoTear`, `torn`). No tearing forbids it (docs: graphs and
models, "Accesses wider than a location").

**Groups and accesses.** The mode of an event names its **group** (`grp : Md → Option γ`, an
argument): the events one access logs share a group. **Which accesses do not tear** is the
language's, a classifier of its modes (`ModeClass.untorn`, by default the atomic modes): a language
whose plain accesses of some sizes and alignments are single-copy atomic names their modes untorn as
well. Every form below reads it through an argument (`untorn`) that defaults to it, so that a
statement may name another set. An event's **untorn group** (`Lab.agrp`) is its group when its mode
is untorn, none otherwise. An event's **access** (`Lab.aacc`) is FVM's, read off the graph: its
untorn group, its thread, and the index of the access's first event (its own index less its
position in the access, `pos`, an argument). So the language owes no numbering of groups: it may
number them per thread, from zero on every thread, or name one group again for a later access of a
thread. It owes the positions instead: the events of one access share its group and are logged one
after the other, the event at position `k` coming `k` events after the access's first, as `pos`
names. A `pos` that splits an access lets torn reads pass: at `pos := fun _ => 0` every event is an
access of its own, and `NoTear` holds of every graph (`FVM.Tests.Concurrency.Model.NoTear`,
`noTear_pos_zero`). Where groups are unique, so that two events of one untorn group are of one
access, `NoTear` is the former comparison of bare groups, in both directions (`old_iff_new`, in the
same tests). The predicate (`Graph.NoTear`): two events of one access whose sources
belong to untorn accesses read from one access (`Graph.srcAcc`), on the reading and on the writing
side alike. Events reading from a write of no untorn group (a plain write, by default) or from no
write (the initial value) are not constrained: a torn read between an untorn write and a plain
write or the initial value is kept, which over-approximates the language's runs instead of dropping
some. Only untorn reads are constrained, so a plain multi-byte read after two smaller atomic writes
is consistent. An untorn read whose events read from untorn writes of different extents (mixed
sizes) is rejected; a language either reports such accesses before they are logged, or accepts that
those runs are dropped.

**No tearing among joint sources** (`Graph.NoTearJ`). Two accesses of different extents that
overlap do not act atomically together even when both are untorn: their modes are apart
(`ModeClass.apart`), and the language may give a read among them a value of its own (an undefined
one, say). `NoTearJ` constrains only the sources whose mode is not apart from the reading event's
(`Lab.jacc`, the **joint** sources): an untorn read whose bytes read from untorn writes of its own
extent reads them from one write access, while a byte read from an apart write is not constrained.
So two untorn writes of different extents followed by an untorn read spanning them keep a
consistent extension, which `NoTear` lacks. `NoTear` implies `NoTearJ` (`Graph.NoTear.noTearJ`).

**No tearing in coherence** (`Graph.NoTearC`). `NoTearJ` leaves alone a byte read from a source
that is not joint (a plain write, an initial write, an atomic write of another extent), so an
untorn read may take one byte from such a write and another from an untorn write coherence-after it
at the first byte. `NoTearC` constrains every source by coherence instead of by group: for two
events `r`, `r'` of one untorn access reading `s` and `s'`, no write at `r`'s location of the write
access of `s'` (`Lab.aacc` over every mode) is coherence-after `s`. It reads labels, reads-from and
coherence (`Graph.NoTearC.of_lab_rf_co`); reading the coherence-latest write at every byte meets it
(`noTearC_snocs`, `Model.Extension.Group`), without comparing the sources' groups. A byte read
from no write (the initial value) is not constrained, and plain readers are left out: coherence
already constrains a plain read that does not race. Like the others it survives every restriction
(`Graph.NoTearC.restrict`, `SplitModel.withNoTearC`, `TruncExact.withNoTearC`,
`SplitModel.cons_restrict_withNoTearC`).

`NoTear` survives every restriction (`Graph.NoTear.restrict`): it only looks at labels and
reads-from, which a restriction keeps or removes. So it can join the step-checked part of a split
model (`SplitModel.withNoTear`, `pre ∧ NoTear`) and keeps truncation-exactness
(`TruncExact.withNoTear`). Its extension by an access whose sources are one write access is
`Model.Extension.Group` (`noTear_snoc`, `noTear_snocs`). The same holds of `NoTearJ`
(`Graph.NoTearJ.restrict`, `SplitModel.withNoTearJ`, `TruncExact.withNoTearJ`; its extension by an
access whose joint sources are one write access, `noTearJ_snocs`). Every statement holds for every
choice of untorn modes.

**Without truncation-exactness.** A split model judged on whole runs (one that is not
truncation-exact) asks instead that its consistency read only events and survive closed
prefixes (`Model.Extension.Fit`); no tearing keeps both, since it reads only labels and
reads-from (`SplitModel.readsEvents_withNoTear`) and survives every restriction
(`SplitModel.cons_restrict_withNoTear`), and so does no tearing among joint sources (their `NoTearJ`
forms).

**Credits.** Accesses that cover several locations, whose reads may take their locations from
several writes, are the mixed-size accesses of S. Flur et al., "Mixed-size Concurrency: ARM, POWER,
C/C++11, and SC", POPL 2017 (docs: credits, "Graphs and models").
-/

namespace FVM.Concurrency

open Graph

variable {Md X V O γ : Type} [ModeClass Md] (grp : Md → Option γ) (pos : Md → Nat)

/-- **The untorn group of a label**: the group its mode names, when the mode is untorn (`untorn`,
by default the language's, `ModeClass.untorn`); none for a label without a mode or with one that may
tear. -/
def Lab.agrp (l : Lab Md X V O) (untorn : Md → Bool := ModeClass.untorn) : Option γ :=
  if l.md untorn then l.mode?.bind grp else none

/-- **The position of a label in its access**: its mode's (`pos`); `0` for a label without a
mode. -/
def Lab.apos (l : Lab Md X V O) : Nat := (l.mode?.map pos).getD 0

/-- **The access of the event `e` with label `l`**: its untorn group (`Lab.agrp`), its thread, and
the index of the access's first event (`e`'s index less its position in the access, `Lab.apos`);
none when `l` belongs to no untorn group. Accesses that share a group but not a thread or a first
event are distinct, so a language may name one group for several accesses. The language owes `pos`
instead: each event's position in its access as logged, the event at position `k` coming `k`
events after the access's first. A `pos` that splits an access lets torn reads pass (at
`pos := fun _ => 0` every event is an access of its own). -/
def Lab.aacc (e : Eid) (l : Lab Md X V O) (untorn : Md → Bool := ModeClass.untorn) :
    Option (γ × Nat × Int) :=
  (l.agrp grp untorn).map fun g => (g, e.tid, (e.idx : Int) - l.apos pos)

namespace Graph

variable (G : Graph Md X V O)

/-- The untorn group of an event of `G`; none for an absent event. -/
def agrp (e : Eid) (untorn : Md → Bool := ModeClass.untorn) : Option γ :=
  (G.lab e).bind fun l => l.agrp grp untorn

/-- The access of an event of `G` (`Lab.aacc`); none for an absent event. -/
def aacc (e : Eid) (untorn : Md → Bool := ModeClass.untorn) : Option (γ × Nat × Int) :=
  (G.lab e).bind fun l => l.aacc grp pos e untorn

/-- **The access of the write an event reads from** (`aacc`); none when it reads from no write or
from a write of no untorn group. -/
def srcAcc (r : Eid) (untorn : Md → Bool := ModeClass.untorn) : Option (γ × Nat × Int) :=
  (G.rf r).bind fun w => G.aacc grp pos w untorn

/-- **No tearing**: two events of one access (`aacc`) whose sources belong to untorn accesses
(`srcAcc`) read from one access. It reads `pos` on both sides, and rests on `pos` giving each
event its position in its access as logged (`Lab.aacc`): a `pos` that splits an access lets torn
reads pass, and at `pos := fun _ => 0` it holds of every graph. -/
def NoTear (untorn : Md → Bool := ModeClass.untorn) : Prop :=
  ∀ r r' a h h', G.aacc grp pos r untorn = some a → G.aacc grp pos r' untorn = some a →
    G.srcAcc grp pos r untorn = some h → G.srcAcc grp pos r' untorn = some h' → h = h'

variable {G} {grp} {pos} {untorn : Md → Bool}

theorem agrp_restrict {n : Nat → Nat} {e : Eid} {g : γ}
    (h : (G.restrict n).agrp grp e untorn = some g) : G.agrp grp e untorn = some g := by
  unfold agrp at h
  rw [lab_restrict] at h
  split at h
  · exact h
  · cases h

theorem aacc_restrict {n : Nat → Nat} {e : Eid} {a : γ × Nat × Int}
    (h : (G.restrict n).aacc grp pos e untorn = some a) : G.aacc grp pos e untorn = some a := by
  simp only [aacc, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨l, hl, ha⟩ := h
  exact ⟨l, (lab_of_restrict hl).2, ha⟩

theorem srcAcc_restrict {n : Nat → Nat} {r : Eid} {h : γ × Nat × Int}
    (hr : (G.restrict n).srcAcc grp pos r untorn = some h) :
    G.srcAcc grp pos r untorn = some h := by
  simp only [srcAcc, Option.bind_eq_some_iff] at hr ⊢
  obtain ⟨w, hw, ha⟩ := hr
  exact ⟨w, (rf_restrict_some hw).2, aacc_restrict ha⟩

/-- **No tearing survives every restriction.** -/
theorem NoTear.restrict (hG : G.NoTear grp pos untorn) (n : Nat → Nat) :
    (G.restrict n).NoTear grp pos untorn :=
  fun r r' a h h' hr hr' hs hs' =>
    hG r r' a h h' (aacc_restrict hr) (aacc_restrict hr') (srcAcc_restrict hs)
      (srcAcc_restrict hs')

theorem agrp_of_aacc {e : Eid} {a : γ × Nat × Int} (h : G.aacc grp pos e untorn = some a) :
    G.agrp grp e untorn = some a.1 := by
  simp only [aacc, Lab.aacc, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨l, hl, g, hg, rfl⟩ := h
  simp [agrp, hl, hg]

/-- A graph with no event has no tearing. -/
theorem noTear_of_not_mem (h : ∀ e, ¬ G.mem e) : G.NoTear grp pos untorn := by
  intro r _ a _ _ hr
  simp only [aacc, Option.bind_eq_some_iff] at hr
  obtain ⟨l, hl, -⟩ := hr
  exact absurd (mem_of_lab hl) (h r)

/-- **No tearing reads only labels and reads-from.** -/
theorem NoTear.of_lab_rf {G' : Graph Md X V O} (hl : G.lab = G'.lab) (hr : G.rf = G'.rf)
    (h : G.NoTear grp pos untorn) : G'.NoTear grp pos untorn := by
  unfold NoTear srcAcc aacc at *
  rw [← hl, ← hr]
  exact h

end Graph

/-! ## No tearing in a split model -/

/-- **A split model that also forbids tearing**: `pre ∧ NoTear`. -/
def SplitModel.withNoTear (s : SplitModel Md X V O) (untorn : Md → Bool := ModeClass.untorn) :
    SplitModel Md X V O where
  pre G := s.pre G ∧ G.NoTear grp pos untorn
  fin := s.fin
  hb := s.hb
  pre_restrict G n hw hn h := ⟨s.pre_restrict G n hw hn h.1, h.2.restrict n⟩

variable {grp} {pos}

/-- **No tearing keeps truncation-exactness**: it strengthens `pre`, which stays porf-acyclic, and
leaves `fin` alone. -/
theorem SplitModel.TruncExact.withNoTear {s : SplitModel Md X V O} {untorn : Md → Bool}
    (h : s.TruncExact) : (s.withNoTear grp pos untorn).TruncExact where
  porf := ⟨fun G hw hc => h.porf.porfc G hw hc.1⟩
  fin_restrict := h.fin_restrict

/-- **No tearing survives closed prefixes**: a model whose consistency does keeps it with no
tearing (`Graph.NoTear.restrict`). -/
theorem SplitModel.cons_restrict_withNoTear {s : SplitModel Md X V O} {untorn : Md → Bool}
    (h : ∀ (G : Graph Md X V O) (k : Nat → Nat), G.Wf → G.PorfClosed k → s.cons G →
      s.cons (G.restrict k))
    (G : Graph Md X V O) (k : Nat → Nat) (hW : G.Wf) (hk : G.PorfClosed k)
    (hc : (s.withNoTear grp pos untorn).cons G) :
    (s.withNoTear grp pos untorn).cons (G.restrict k) :=
  have h' := h G k hW hk ⟨hc.1.1, hc.2⟩
  ⟨⟨h'.1, hc.1.2.restrict k⟩, h'.2⟩

variable (grp) (pos)

/-! ## No tearing among joint sources -/

section Joint

/-- **The joint access of a source**: the access of the write `w`, labelled `lw`, that `l` reads
from (`Lab.aacc`), when the write's mode is not apart from `l`'s (`Lab.apart`, the write's mode
first, as synchronising reads-from reads it); none when it is. -/
def Lab.jacc (l : Lab Md X V O) (w : Eid) (lw : Lab Md X V O)
    (untorn : Md → Bool := ModeClass.untorn) : Option (γ × Nat × Int) :=
  if lw.apart l then none else lw.aacc grp pos w untorn

namespace Graph

variable (G : Graph Md X V O)

/-- **The joint access of an event's source** (`Lab.jacc`): none when it reads from no write, from
a write of no untorn group, or from a write whose mode is apart from its own. -/
def jsrc (r : Eid) (untorn : Md → Bool := ModeClass.untorn) : Option (γ × Nat × Int) :=
  (G.rf r).bind fun w => (G.lab r).bind fun l => (G.lab w).bind fun lw => l.jacc grp pos w lw untorn

/-- **No tearing among joint sources**: two events of one access (`aacc`) whose joint sources
belong to untorn accesses (`jsrc`) read from one access. Like `NoTear`, it reads `pos` on both
sides, and rests on `pos` giving each event its position in its access as logged (`Lab.aacc`): a
`pos` that splits an access lets torn reads pass. -/
def NoTearJ (untorn : Md → Bool := ModeClass.untorn) : Prop :=
  ∀ r r' a h h', G.aacc grp pos r untorn = some a → G.aacc grp pos r' untorn = some a →
    G.jsrc grp pos r untorn = some h → G.jsrc grp pos r' untorn = some h' → h = h'

variable {G} {grp} {pos} {untorn : Md → Bool}

theorem jsrc_restrict {n : Nat → Nat} {r : Eid} {h : γ × Nat × Int}
    (hr : (G.restrict n).jsrc grp pos r untorn = some h) : G.jsrc grp pos r untorn = some h := by
  simp only [jsrc, Option.bind_eq_some_iff] at hr ⊢
  obtain ⟨w, hw, l, hl, lw, hlw, hj⟩ := hr
  exact ⟨w, (rf_restrict_some hw).2, l, (lab_of_restrict hl).2, lw, (lab_of_restrict hlw).2, hj⟩

/-- **No tearing among joint sources survives every restriction.** -/
theorem NoTearJ.restrict (hG : G.NoTearJ grp pos untorn) (n : Nat → Nat) :
    (G.restrict n).NoTearJ grp pos untorn :=
  fun r r' a h h' hr hr' hs hs' =>
    hG r r' a h h' (aacc_restrict hr) (aacc_restrict hr') (jsrc_restrict hs) (jsrc_restrict hs')

theorem srcAcc_of_jsrc {r : Eid} {h : γ × Nat × Int} (hr : G.jsrc grp pos r untorn = some h) :
    G.srcAcc grp pos r untorn = some h := by
  simp only [jsrc, Option.bind_eq_some_iff] at hr
  obtain ⟨w, hw, l, -, lw, hlw, hj⟩ := hr
  unfold Lab.jacc at hj
  split at hj
  · cases hj
  · simp [srcAcc, hw, aacc, hlw, hj]

/-- A graph with no event has no tearing among joint sources. -/
theorem noTearJ_of_not_mem (h : ∀ e, ¬ G.mem e) : G.NoTearJ grp pos untorn := by
  intro r _ a _ _ hr
  simp only [aacc, Option.bind_eq_some_iff] at hr
  obtain ⟨l, hl, -⟩ := hr
  exact absurd (mem_of_lab hl) (h r)

/-- **No tearing among joint sources reads only labels and reads-from.** -/
theorem NoTearJ.of_lab_rf {G' : Graph Md X V O} (hl : G.lab = G'.lab) (hr : G.rf = G'.rf)
    (h : G.NoTearJ grp pos untorn) : G'.NoTearJ grp pos untorn := by
  unfold NoTearJ aacc jsrc at *
  rw [← hl, ← hr]
  exact h

/-- **No tearing implies no tearing among joint sources**: the latter constrains fewer pairs. -/
theorem NoTear.noTearJ (hG : G.NoTear grp pos untorn) : G.NoTearJ grp pos untorn :=
  fun r r' a h h' hr hr' hs hs' =>
    hG r r' a h h' hr hr' (srcAcc_of_jsrc hs) (srcAcc_of_jsrc hs')

end Graph

/-- **A split model that also forbids tearing among joint sources**: `pre ∧ NoTearJ`. -/
def SplitModel.withNoTearJ (s : SplitModel Md X V O) (untorn : Md → Bool := ModeClass.untorn) :
    SplitModel Md X V O where
  pre G := s.pre G ∧ G.NoTearJ grp pos untorn
  fin := s.fin
  hb := s.hb
  pre_restrict G n hw hn h := ⟨s.pre_restrict G n hw hn h.1, h.2.restrict n⟩

variable {grp} {pos}

/-- **No tearing among joint sources keeps truncation-exactness**, as `NoTear` does. -/
theorem SplitModel.TruncExact.withNoTearJ {s : SplitModel Md X V O} {untorn : Md → Bool}
    (h : s.TruncExact) : (s.withNoTearJ grp pos untorn).TruncExact where
  porf := ⟨fun G hw hc => h.porf.porfc G hw hc.1⟩
  fin_restrict := h.fin_restrict

/-- **No tearing among joint sources survives closed prefixes** (`Graph.NoTearJ.restrict`). -/
theorem SplitModel.cons_restrict_withNoTearJ {s : SplitModel Md X V O} {untorn : Md → Bool}
    (h : ∀ (G : Graph Md X V O) (k : Nat → Nat), G.Wf → G.PorfClosed k → s.cons G →
      s.cons (G.restrict k))
    (G : Graph Md X V O) (k : Nat → Nat) (hW : G.Wf) (hk : G.PorfClosed k)
    (hc : (s.withNoTearJ grp pos untorn).cons G) :
    (s.withNoTearJ grp pos untorn).cons (G.restrict k) :=
  have h' := h G k hW hk ⟨hc.1.1, hc.2⟩
  ⟨⟨h'.1, hc.1.2.restrict k⟩, h'.2⟩

end Joint

/-! ## No tearing in coherence -/

section Coh

namespace Graph

variable (G : Graph Md X V O)

/-- **No tearing in coherence**: an untorn read access never takes a byte from a write that is
coherence-before the write, at that byte, of the access a byte of it reads elsewhere. For two
events `r`, `r'` of one untorn access (`aacc`) reading `s` and `s'`, no write `w` at `r`'s
location of the write access of `s'` (`aacc` over every mode) is coherence-after `s`. It
constrains every source of the reader (plain, of another extent, or the initial write), and
reading the coherence-latest write at every byte meets it. Like `NoTear`, it reads `pos` on both
sides, and rests on `pos` giving each event its position in its access as logged (`Lab.aacc`): a
`pos` that splits an access lets torn reads pass. -/
def NoTearC (untorn : Md → Bool := ModeClass.untorn) : Prop :=
  ∀ r r' a s s' w, G.aacc grp pos r untorn = some a → G.aacc grp pos r' untorn = some a →
    G.rf r = some s → G.rf r' = some s' → G.isW w → G.sameLoc w r →
    G.aacc grp pos w (fun _ => true) = G.aacc grp pos s' (fun _ => true) →
    (G.aacc grp pos s' (fun _ => true)).isSome → ¬ G.co s w

variable {G} {grp} {pos} {untorn : Md → Bool}

/-- **An event of an untorn access belongs to that access among all modes.** -/
theorem aacc_any_of_aacc {e : Eid} {a : γ × Nat × Int} (h : G.aacc grp pos e untorn = some a) :
    G.aacc grp pos e (fun _ => true) = some a := by
  simp only [aacc, Lab.aacc, Lab.agrp, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
  obtain ⟨l, hl, g, hg, rfl⟩ := h
  refine ⟨l, hl, g, ?_, rfl⟩
  split at hg
  · rename_i hu
    have hm : l.md (fun _ => true) = true := by
      unfold Lab.md at hu ⊢; cases hmd : l.mode? <;> simp_all
    simpa [hm] using hg
  · cases hg

/-- **No tearing in coherence survives every restriction**: a restriction keeps or removes
labels, sources and coherence edges. -/
theorem NoTearC.restrict (hG : G.NoTearC grp pos untorn) (n : Nat → Nat) :
    (G.restrict n).NoTearC grp pos untorn := by
  intro r r' a s s' w hr hr' hs hs' hw hl hww hsome hco
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hsome
  have hs'G : G.aacc grp pos s' (fun _ => true) = some b := aacc_restrict hb
  have hwG : G.aacc grp pos w (fun _ => true) = some b := aacc_restrict (hww.trans hb)
  exact hG r r' a s s' w (aacc_restrict hr) (aacc_restrict hr') (rf_restrict_some hs).2
    (rf_restrict_some hs').2 ((has_restrict n _ w).mp hw).1 (sameLoc_of_restrict hl)
    (hwG.trans hs'G.symm) (by rw [hs'G]; rfl) hco.1

/-- A graph with no event has no tearing in coherence. -/
theorem noTearC_of_not_mem (h : ∀ e, ¬ G.mem e) : G.NoTearC grp pos untorn := by
  intro r _ a _ _ _ hr
  simp only [aacc, Option.bind_eq_some_iff] at hr
  obtain ⟨l, hl, -⟩ := hr
  exact absurd (mem_of_lab hl) (h r)

/-- **No tearing in coherence reads only labels, reads-from and coherence.** -/
theorem NoTearC.of_lab_rf_co {G' : Graph Md X V O} (hl : G.lab = G'.lab) (hr : G.rf = G'.rf)
    (hc : G.co = G'.co) (h : G.NoTearC grp pos untorn) : G'.NoTearC grp pos untorn := by
  unfold NoTearC aacc isW has sameLoc loc? at *
  rw [← hl, ← hr, ← hc]
  exact h

end Graph

/-- **A split model that also forbids tearing in coherence**: `pre ∧ NoTearC`. -/
def SplitModel.withNoTearC (s : SplitModel Md X V O) (untorn : Md → Bool := ModeClass.untorn) :
    SplitModel Md X V O where
  pre G := s.pre G ∧ G.NoTearC grp pos untorn
  fin := s.fin
  hb := s.hb
  pre_restrict G n hw hn h := ⟨s.pre_restrict G n hw hn h.1, h.2.restrict n⟩

variable {grp} {pos}

/-- **No tearing in coherence keeps truncation-exactness**, as `NoTearJ` does. -/
theorem SplitModel.TruncExact.withNoTearC {s : SplitModel Md X V O} {untorn : Md → Bool}
    (h : s.TruncExact) : (s.withNoTearC grp pos untorn).TruncExact where
  porf := ⟨fun G hw hc => h.porf.porfc G hw hc.1⟩
  fin_restrict := h.fin_restrict

/-- **No tearing in coherence survives closed prefixes** (`Graph.NoTearC.restrict`). -/
theorem SplitModel.cons_restrict_withNoTearC {s : SplitModel Md X V O} {untorn : Md → Bool}
    (h : ∀ (G : Graph Md X V O) (k : Nat → Nat), G.Wf → G.PorfClosed k → s.cons G →
      s.cons (G.restrict k))
    (G : Graph Md X V O) (k : Nat → Nat) (hW : G.Wf) (hk : G.PorfClosed k)
    (hc : (s.withNoTearC grp pos untorn).cons G) :
    (s.withNoTearC grp pos untorn).cons (G.restrict k) :=
  have h' := h G k hW hk ⟨hc.1.1, hc.2⟩
  ⟨⟨h'.1, hc.1.2.restrict k⟩, h'.2⟩

end Coh

end FVM.Concurrency
