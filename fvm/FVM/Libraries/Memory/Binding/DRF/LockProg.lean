import FVM.Libraries.Memory.Binding.DRF.Lock
import FVM.Libraries.Memory.Binding.DRF.Program

/-!
# DRF-SC with locks for programs: the order transfers from SC executions

**If no SC execution of a program has a conflict, no RC11 execution of it in the fragment of locks
has one, and it is SC** (`drf_sc_lockProg`). A conflict (`Graph.Conflict`) is a data race, or two
accesses to an ordered location, one a write, that happens-before does not order; a graph with no
conflict (`Graph.LockFree`) is race-free and ordered (`Graph.lockFree_iff`). Without gate reads
(`Graph.LockSync ord (fun _ => False)`).

**The program** (`LockProg`) is a set of label functions closed under closed prefixes (P1, as in
`GraphProg`), and receptive at the last read of a thread that does not acquire (P2 widened): a
plain read, or an atomic read whose mode does not acquire (a relaxed or releasing read of an
ordered location), may return any value. An acquiring read is never given another value.

**The proof** is the prefix route of `FVM.Libraries.Memory.Binding.DRF.Prefix`, with conflicts for
races. A graph with a conflict has a minimal closed prefix with one (`exists_minBad`); its proper
closed prefixes have none, so they are SC (`drf_sc_lock_nogate`), and every conflict of it involves
every maximal event (`MinBadA.maximal_mem`). The witness (`MinBadA.witness`), in three cases:
* **a maximal event `m` of a conflict does not acquire** (it is not an atomic read whose mode
  acquires): remove it and append it again, reading the coherence-last write
  (`snoc_conflict`). Happens-before into an event that does not acquire ends with program order
  (`hb_into_noAcq`), so the conflict survives. A read may read another value: P2.
* **one maximal event**: every other event is below it, by happens-before paths since the proper
  prefixes have no conflict (`hb_of_porf_lock`), so it reads the coherence-last write and is
  coherence-last; the graph itself is SC (`sc_of_unique`).
* **two maximal events, both acquiring reads**: both atomic, so their conflict is at an ordered
  location; the one that writes is coherence-last (a later write would be in a conflict with it
  that misses the other maximal event) and reads the write before it (update atomicity), so it is
  a sink and the graph itself is SC (`sc_of_writer`).

`peekPre` (`FVM.Tests.Memory.Binding.DRF.LockOut`) is the second case: the acquiring read of
the lock word reads the take, which does not release.
-/

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type} [ModeClass Md]

/-- **An acquiring read**: an atomic read whose mode acquires, where a synchronisation edge may end
(`sw_end_acq`). -/
def Lab.AcqR (l : Lab Md X V O) : Bool :=
  l.isR && l.md ModeClass.atomic && l.md ModeClass.acq

namespace Graph

/-- **A conflict** under `hb`: two accesses to one location, one a write, that `hb` orders neither
way, and that race (not both atomic) or access an ordered location. -/
def Conflict (ord : X → Bool) (hb : Rel) (G : Graph Md X V O) (a b : Eid) : Prop :=
  a ≠ b ∧ G.sameLoc a b ∧ (G.isW a ∨ G.isW b) ∧
    (¬ (G.IsAtomic a ∧ G.IsAtomic b) ∨ G.OrdAcc ord a) ∧ ¬ hb a b ∧ ¬ hb b a

/-- **No conflict** under RC11's happens-before over `rs`: race-free, and ordered at the ordered
locations (`lockFree_iff`). -/
def LockFree (rs : RE Md X V O) (ord : X → Bool) (G : Graph Md X V O) : Prop :=
  ∀ a b, ¬ G.Conflict ord ((RC11.hb rs).den G) a b

variable {G : Graph Md X V O} {ord : X → Bool}

theorem Conflict.symm {hb : Rel} {a b : Eid} (h : G.Conflict ord hb a b) :
    G.Conflict ord hb b a :=
  let ⟨h1, ⟨x, h2, h3⟩, h4, h5, h6, h7⟩ := h
  ⟨Ne.symm h1, ⟨x, h3, h2⟩, h4.symm,
    h5.imp (fun h ⟨h8, h9⟩ => h ⟨h9, h8⟩) fun ho => ho.of_sameLoc ⟨x, h2, h3⟩, h7, h6⟩

theorem Conflict.mem {hb : Rel} {a b : Eid} (h : G.Conflict ord hb a b) : G.mem a ∧ G.mem b :=
  let ⟨_, ⟨_, ha, hb⟩, _⟩ := h; ⟨mem_of_loc? ha, mem_of_loc? hb⟩

/-- **No conflict is no race and the order**, with no gate read. -/
theorem lockFree_iff {rs : RE Md X V O} :
    G.LockFree rs ord ↔ G.RaceFree rs ∧ G.OrdFree rs ord (fun _ => False) := by
  constructor
  · intro h
    refine ⟨fun ⟨a, b, hne, hl, hw, hk, hab, hba⟩ => h a b ⟨hne, hl, hw, .inl hk, hab, hba⟩,
      fun a b hne hl hw ho _ _ => Classical.byContradiction fun hn =>
        h a b ⟨hne, hl, hw, .inr ho, fun h => hn (.inl h), fun h => hn (.inr h)⟩⟩
  · rintro ⟨hr, ho⟩ a b ⟨hne, hl, hw, hk | hk, hab, hba⟩
    · exact hr ⟨a, b, hne, hl, hw, hk, hab, hba⟩
    · rcases ho a b hne hl hw hk (fun h => h) (fun h => h) with h | h
      · exact hab h
      · exact hba h

theorem LockFree.raceFree {rs : RE Md X V O} (h : G.LockFree rs ord) : G.RaceFree rs :=
  (lockFree_iff.mp h).1

theorem LockFree.ordFree {rs : RE Md X V O} (h : G.LockFree rs ord) :
    G.OrdFree rs ord (fun _ => False) :=
  (lockFree_iff.mp h).2

/-- **A conflict of either kind** under `hb`: a conflict, or an apart race (`Graph.ApartRace`), two
accesses to one location, one a write, with apart modes, that `hb` orders neither way, in either
order (apartness need not be symmetric). -/
def ConflictA (ord : X → Bool) (hb : Rel) (G : Graph Md X V O) (a b : Eid) : Prop :=
  G.Conflict ord hb a b ∨ G.ApartRace hb a b ∨ G.ApartRace hb b a

/-- **No conflict of either kind** under RC11's happens-before over `rs`: no conflict and no apart
race (`lockFreeA_iff`). -/
def LockFreeA (rs : RE Md X V O) (ord : X → Bool) (G : Graph Md X V O) : Prop :=
  ∀ a b, ¬ G.ConflictA ord ((RC11.hb rs).den G) a b

section ConflictA
variable {rs : RE Md X V O} {hb : Rel} {a b : Eid}

theorem ConflictA.symm (h : G.ConflictA ord hb a b) : G.ConflictA ord hb b a := by
  rcases h with h | h | h
  · exact .inl h.symm
  · exact .inr (.inr h)
  · exact .inr (.inl h)

theorem ConflictA.mem (h : G.ConflictA ord hb a b) : G.mem a ∧ G.mem b := by
  rcases h with h | ⟨_, ⟨_, ha, hb⟩, _⟩ | ⟨_, ⟨_, hb, ha⟩, _⟩
  · exact h.mem
  · exact ⟨mem_of_loc? ha, mem_of_loc? hb⟩
  · exact ⟨mem_of_loc? ha, mem_of_loc? hb⟩

theorem ConflictA.ne (h : G.ConflictA ord hb a b) : a ≠ b := by
  rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · exact h
  · exact h
  · exact Ne.symm h

theorem ConflictA.sameLoc (h : G.ConflictA ord hb a b) : G.sameLoc a b := by
  rcases h with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
  · exact h
  · exact h
  · exact sameLoc_symm h

theorem ConflictA.isW (h : G.ConflictA ord hb a b) : G.isW a ∨ G.isW b := by
  rcases h with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩
  · exact h
  · exact h
  · exact h.symm

theorem ConflictA.not_hb (h : G.ConflictA ord hb a b) : ¬ hb a b ∧ ¬ hb b a := by
  rcases h with ⟨_, _, _, _, h1, h2⟩ | ⟨_, _, _, _, h1, h2⟩ | ⟨_, _, _, _, h1, h2⟩
  · exact ⟨h1, h2⟩
  · exact ⟨h1, h2⟩
  · exact ⟨h2, h1⟩

/-- No conflict of either kind: no conflict and no apart race. -/
theorem lockFreeA_iff :
    G.LockFreeA rs ord ↔ G.LockFree rs ord ∧ G.ApartFree ((RC11.hb rs).den G) :=
  ⟨fun h => ⟨fun a b hab => h a b (.inl hab), fun a b hab => h a b (.inr (.inl hab))⟩,
    fun ⟨h1, h2⟩ a b hab => hab.elim (h1 a b) fun h => h.elim (h2 a b) (h2 b a)⟩

theorem LockFreeA.lockFree (h : G.LockFreeA rs ord) : G.LockFree rs ord := (lockFreeA_iff.mp h).1

theorem LockFreeA.raceFree (h : G.LockFreeA rs ord) : G.RaceFree rs := h.lockFree.raceFree

theorem LockFreeA.ordFree (h : G.LockFreeA rs ord) : G.OrdFree rs ord (fun _ => False) :=
  h.lockFree.ordFree

/-- With no conflict of either kind, no reads-from edge is an apart race. -/
theorem LockFreeA.rfApartFree (h : G.LockFreeA rs ord) : G.RfApartFree rs :=
  fun w r _ hap => h w r (.inr (.inl hap))

/-- **With no two atomic accesses to one location apart, no conflict is no conflict of either
kind**: an apart race has an end that is not atomic, so it is a race. -/
theorem LockFree.lockFreeA (h : G.LockFree rs ord) (hnap : G.NoApartAtomics) :
    G.LockFreeA rs ord :=
  lockFreeA_iff.mpr ⟨h, h.raceFree.apartFree hnap⟩

end ConflictA

omit [ModeClass Md] in
theorem ordAcc_restrict {n : Nat → Nat} {e : Eid} (he : e.idx < n e.tid) :
    (G.restrict n).OrdAcc ord e ↔ G.OrdAcc ord e := by
  simp only [OrdAcc, loc?_restrict, he, ↓reduceIte]

/-- A closed prefix of a graph of the general fragment, with no gate read, is in it. -/
theorem LockModes.restrict (h : G.LockModes ord (fun _ => False)) (n : Nat → Nat) :
    (G.restrict n).LockModes ord (fun _ => False) where
  sync e l hl hs := by
    obtain ⟨he, hl⟩ := lab_of_restrict hl
    exact (h.sync e l hl hs).imp id (ordAcc_restrict he).mpr
  gate _ h := h.elim

/-- **A closed prefix has the conflicts of the graph between its events.** -/
theorem conflict_restrict_iff {rs : RE Md X V O} (hrs : rs.Back) {n : Nat → Nat}
    (hn : G.PorfClosed n) {a b : Eid} (ha : a.idx < n a.tid) (hb : b.idx < n b.tid) :
    (G.restrict n).Conflict ord ((RC11.hb rs).den (G.restrict n)) a b ↔
      G.Conflict ord ((RC11.hb rs).den G) a b := by
  simp only [Graph.Conflict, sameLoc_restrict ha hb, Graph.isW, Graph.IsAtomic, has_restrict, ha,
    hb, and_true, hb_restrict_iff hrs hn ha hb, hb_restrict_iff hrs hn hb ha, ordAcc_restrict ha]

/-- **A closed prefix has the conflicts of either kind of the graph between its events.** -/
theorem conflictA_restrict_iff {rs : RE Md X V O} (hrs : rs.Back) {n : Nat → Nat}
    (hn : G.PorfClosed n) {a b : Eid} (ha : a.idx < n a.tid) (hb : b.idx < n b.tid) :
    (G.restrict n).ConflictA ord ((RC11.hb rs).den (G.restrict n)) a b ↔
      G.ConflictA ord ((RC11.hb rs).den G) a b := by
  unfold ConflictA
  rw [conflict_restrict_iff hrs hn ha hb, apartRace_restrict_iff hrs hn ha hb,
    apartRace_restrict_iff hrs hn hb ha]

/-- A maximal event happens before nothing. -/
theorem Maximal.not_hb {rs : RE Md X V O} (hrs : rs.Back) {e : Eid} (h : G.Maximal e) (b : Eid) :
    ¬ (RC11.hb rs).den G e b := fun hb =>
  let ⟨_, hc⟩ := transGen_head (porf_plus_step (hb_porf hrs hb)); h.2 _ hc

theorem has_acqR {e : Eid} (h : G.has Lab.AcqR e) : G.IsAtomic e ∧ G.isR e := by
  obtain ⟨l, hl, h⟩ := h
  simp only [Lab.AcqR, Bool.and_eq_true] at h
  exact ⟨⟨l, hl, h.1.2⟩, ⟨l, hl, h.1.1⟩⟩

end Graph

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type} [ModeClass Md]

/-- **The end of a synchronisation edge acquires**: an acquiring read, or a fence. -/
theorem sw_end_acq {G : Graph Md X V O} {rs : RE Md X V O} {a b : Eid}
    (h : (RC11.sw rs).den G a b) : G.has Lab.AcqR b ∨ G.has Lab.isF b := by
  obtain ⟨-, -, -, -, -, -, c4, -, c5, h5, c6, h6, h7⟩ := h
  obtain ⟨rfl, hacq⟩ := den_filt.mp h7
  obtain ⟨rfl, hR⟩ := den_filt.mp h5
  rcases h6 with h6 | ⟨d, -, hF⟩
  · obtain ⟨rfl, -⟩ := den_id.mp h6
    obtain ⟨l, hl, h1⟩ := hR
    obtain ⟨l', hl', h2⟩ := hacq
    rw [hl] at hl'; cases hl'
    exact .inl ⟨l, hl, by simp only [Lab.AcqR, h1, h2, Bool.and_self]⟩
  · obtain ⟨rfl, hF'⟩ := den_filt.mp hF; exact .inr hF'

/-- **Happens-before into an event that does not acquire ends with program order**:
synchronisation ends at an acquiring read or a fence. -/
theorem hb_into_noAcq {G : Graph Md X V O} {rs : RE Md X V O} {a b : Eid}
    (h : (RC11.hb rs).den G a b) (hna : ¬ G.has Lab.AcqR b) (hnf : ¬ G.has Lab.isF b) :
    ∃ c, (c = a ∨ (RC11.hb rs).den G a c) ∧ G.po c b := by
  have hsw : ∀ c, ¬ (RC11.sw rs).den G c b := fun _ hs => (sw_end_acq hs).elim hna hnf
  cases h with
  | single h1 => exact ⟨a, .inl rfl, h1.elim (fun h => den_po ▸ h) fun h => (hsw a h).elim⟩
  | tail h1 h2 => exact ⟨_, .inr h1, h2.elim (fun h => den_po ▸ h) fun h => (hsw _ h).elim⟩

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type} [ModeClass Md]

theorem Lab.Recv.acqR {l l' : Lab Md X V O} {v : V} (h : l.Recv l' v) : l'.AcqR = l.AcqR := by
  cases l <;> cases l' <;> simp_all [Lab.Recv, Lab.AcqR, Lab.isR, Lab.md, Lab.mode?]

omit [ModeClass Md] in
theorem Lab.Recv.isR_eq {l l' : Lab Md X V O} {v : V} (h : l.Recv l' v) : l'.isR = l.isR := by
  cases l <;> cases l' <;> simp_all [Lab.Recv, Lab.isR]

omit [ModeClass Md] in
/-- An access is no fence and orders no threads. -/
theorem Lab.access_facts {l : Lab Md X V O} {x : X} (h : l.loc? = some x) :
    l.isF = false ∧ l.syncs = false := by
  cases l <;> simp_all [Lab.loc?, Lab.isF, Lab.syncs]

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type} [ModeClass Md]

/-! ## Graphs that extend a graph, and graphs that keep its accesses and happens-before -/

omit [ModeClass Md] in
/-- **An extension has the relations of the graph it extends**: a graph with the events of `G`,
their labels and sources, and at least `G`'s coherence. -/
theorem den_mono_ext {G G' : Graph Md X V O} (hG : G.Wf)
    (hlab : ∀ e, G.mem e → G'.lab e = G.lab e) (hrf : ∀ e, G.mem e → G'.rf e = G.rf e)
    (hco : ∀ a b, G.co a b → G'.co a b) (r : RE Md X V O) :
    ∀ {a b : Eid}, r.den G a b → r.den G' a b := by
  have hhas : ∀ {p : Lab Md X V O → Bool} {e : Eid}, G.has p e → G'.has p e :=
    fun ⟨l, hl, hp⟩ => ⟨l, (hlab _ (mem_of_lab hl)).trans hl, hp⟩
  have hloc : ∀ {e : Eid} {x : X}, G.loc? e = some x → G'.loc? e = some x := fun {e x} h => by
    simp only [Graph.loc?, hlab e (mem_of_loc? h)]; exact h
  induction r with
  | stat s => exact fun ⟨la, lb, ha, hb, h⟩ =>
      ⟨la, lb, (hlab _ (mem_of_lab ha)).trans ha, (hlab _ (mem_of_lab hb)).trans hb, h⟩
  | rf =>
    intro a b (h : G.rf b = some a)
    show G'.rf b = some a
    rw [hrf b (mem_of_rf hG h).1]; exact h
  | co => exact fun h => hco _ _ h
  | fr => exact fun ⟨hne, w0, hr, hc⟩ => ⟨hne, w0, by rw [hrf _ (mem_of_rf hG hr).1]; exact hr,
      hco _ _ hc⟩
  | frNone => exact fun ⟨hne, hn, hR, hW, ⟨x, h1, h2⟩⟩ =>
      ⟨hne, by rw [hrf _ (mem_of_has hR)]; exact hn, hhas hR, hhas hW, ⟨x, hloc h1, hloc h2⟩⟩
  | union r1 r2 ih1 ih2 => exact fun h => h.imp ih1 ih2
  | inter r1 r2 ih1 ih2 => exact fun ⟨h1, h2⟩ => ⟨ih1 h1, ih2 h2⟩
  | seq r1 r2 ih1 ih2 => exact fun ⟨c, h1, h2⟩ => ⟨c, ih1 h1, ih2 h2⟩
  | plus r ih => exact fun h => transGen_mono (fun _ _ h => ih h) h
  | inv r ih => exact fun h => ih h

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type} [ModeClass Md]

/-- **`H` keeps `R`'s accesses and happens-before**: the same reads, writes, locations and atomic
accesses, and at least `R`'s happens-before, so that a race or a racing read of `H` is one of
`R` (`FVM.Libraries.Memory.Binding.DRF.LockRule`). -/
structure Graph.Keeps (rs : RE Md X V O) (R H : Graph Md X V O) : Prop where
  /-- the same reads -/
  isR : ∀ e, H.isR e ↔ R.isR e
  /-- the same writes -/
  isW : ∀ e, H.isW e ↔ R.isW e
  /-- the same locations -/
  loc : ∀ e, H.loc? e = R.loc? e
  /-- the same atomic accesses -/
  atomic : ∀ e, H.IsAtomic e ↔ R.IsAtomic e
  /-- at least `R`'s happens-before -/
  hb : ∀ a b, (RC11.hb rs).den R a b → (RC11.hb rs).den H a b
  /-- the same pairs of accesses with apart modes -/
  apart : ∀ a b, H.Apart a b ↔ R.Apart a b

theorem Graph.Keeps.refl (rs : RE Md X V O) (R : Graph Md X V O) : R.Keeps rs R :=
  ⟨fun _ => .rfl, fun _ => .rfl, fun _ => rfl, fun _ => .rfl, fun _ _ h => h, fun _ _ => .rfl⟩

/-- **Two graphs whose labels have the same modes have the same apart pairs.** -/
theorem Graph.apart_iff_of_mode {G H : Graph Md X V O}
    (h : ∀ e, (H.lab e).map Lab.mode? = (G.lab e).map Lab.mode?) (a b : Eid) :
    H.Apart a b ↔ G.Apart a b := by
  have key : ∀ {G₁ G₂ : Graph Md X V O},
      (∀ e, (G₁.lab e).map Lab.mode? = (G₂.lab e).map Lab.mode?) →
      G₁.Apart a b → G₂.Apart a b := by
    intro G₁ G₂ h ⟨la, lb, ha, hb, hap⟩
    have ha' := h a; have hb' := h b
    rw [ha] at ha'; rw [hb] at hb'
    cases hga : G₂.lab a with
    | none => rw [hga] at ha'; cases ha'
    | some la' =>
      cases hgb : G₂.lab b with
      | none => rw [hgb] at hb'; cases hb'
      | some lb' =>
        rw [hga] at ha'; rw [hgb] at hb'
        exact ⟨la', lb', hga, hgb, by
          rw [← Lab.apart_congr (Option.some.inj ha') (Option.some.inj hb')]; exact hap⟩
  exact ⟨key h, key fun e => (h e).symm⟩

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type} [ModeClass Md]

/-! ## Minimal graphs with a conflict -/

section Min
variable {G : Graph Md X V O} {rs : RE Md X V O} {ord : X → Bool}

/-- **A minimal graph with a conflict**: it has one (under RC11's happens-before with `rs`), and
dropping any of its maximal events leaves none. -/
def MinBad (rs : RE Md X V O) (ord : X → Bool) (G : Graph Md X V O) : Prop :=
  ¬ G.LockFree rs ord ∧ ∀ e, G.Maximal e → (G.dropLast e.tid).LockFree rs ord

/-- **Every graph with a conflict has a minimal closed prefix with one.** -/
theorem exists_minBad :
    ∀ (k : Nat) (G : Graph Md X V O), G.size ≤ k → G.Wf → ¬ G.LockFree rs ord →
      ∃ n, G.PorfClosed n ∧ MinBad rs ord (G.restrict n) := by
  intro k
  induction k with
  | zero =>
    intro G hs _ hr
    obtain ⟨a, b, hab⟩ : ∃ a b, G.Conflict ord ((RC11.hb rs).den G) a b :=
      Classical.byContradiction fun h => hr fun a b hab => h ⟨a, b, hab⟩
    exact absurd hab.mem.1 (size_eq_zero (Nat.le_zero.mp hs) a)
  | succ k ih =>
    intro G hs hG hr
    by_cases hmin : MinBad rs ord G
    · exact ⟨G.len, porfClosed_len hG, by rw [restrict_len hG]; exact hmin⟩
    · obtain ⟨e, he, hre⟩ : ∃ e, G.Maximal e ∧ ¬ (G.dropLast e.tid).LockFree rs ord :=
        Classical.byContradiction fun hno => hmin ⟨hr, fun e he =>
          Classical.byContradiction fun h => hno ⟨e, he, h⟩⟩
      have hcl := he.porfClosed hG
      have hsz := size_dropLast (G := G) (t := e.tid) (by have := (mem_iff e).mp he.1; omega)
      obtain ⟨n, hn, hm⟩ := ih (G.dropLast e.tid) (by omega) (hG.restrict hcl.rfClosed) hre
      exact ⟨_, hcl.trans hG hn, by rw [← restrict_restrict]; exact hm⟩

/-- **A minimal graph with a conflict of either kind**: it has one, and dropping any of its maximal
events leaves none (`MinFail`). -/
def MinBadA (rs : RE Md X V O) (ord : X → Bool) (G : Graph Md X V O) : Prop :=
  MinFail (·.LockFreeA rs ord) G

/-- **Every conflict of either kind of a minimal graph with one involves every maximal event.** -/
theorem MinBadA.maximal_mem (hrs : rs.Back) (hG : G.Wf) (h : MinBadA rs ord G) {e a b : Eid}
    (he : G.Maximal e) (hab : G.ConflictA ord ((RC11.hb rs).den G) a b) : a = e ∨ b = e := by
  refine Classical.byContradiction fun hne => h.2 e he a b ?_
  have hne' : a ≠ G.lastOf e.tid ∧ b ≠ G.lastOf e.tid :=
    ⟨fun h' => hne (.inl (he.last ▸ h')), fun h' => hne (.inr (he.last ▸ h'))⟩
  exact (conflictA_restrict_iff hrs (he.porfClosed hG) (lt_lensDrop hab.mem.1 hne'.1)
    (lt_lensDrop hab.mem.2 hne'.2)).mpr hab

end Min

/-! ## The witness -/

section Witness
variable [DecidableEq X] {rs : RE Md X V O} {src : Sourceless} {ord : X → Bool}
  {R : Graph Md X V O}

/-- **A conflicting SC witness, conflicts of either kind counted** (`LockFreeA` failing). -/
def LWitnessA (rs : RE Md X V O) (ord : X → Bool) (src : Sourceless) (Q : Graph Md X V O → Prop)
    (L : Eid → Option (Lab Md X V O)) : Prop :=
  (∃ H : Graph Md X V O, H.lab = L ∧ H.Wf ∧ (SC.cat : Cat Md X V O).cons src H ∧
    ¬ H.LockFreeA rs ord ∧ Q H) ∨
  (∃ m l v, L m = some l ∧ L ⟨m.tid, m.idx + 1⟩ = none ∧ (∀ e, L e ≠ some (.join m.tid)) ∧
    l.isR = true ∧ l.AcqR = false ∧
    ∀ l', l.Recv l' v → ∃ H : Graph Md X V O,
      H.lab = (fun e => if e = m then some l' else L e) ∧ H.Wf ∧
      (SC.cat : Cat Md X V O).cons src H ∧ ¬ H.LockFreeA rs ord ∧ Q H)

omit [DecidableEq X] in
/-- **Appending a conflicting access that does not acquire keeps its conflict and makes the graph
SC**: `m` is a maximal access of `R` in a conflict of either kind with `c`, the rest of `R` is
SC-consistent, and `l'` (a label at `m`'s location and mode, not acquiring, of `m`'s kind) is
appended where `m` was, reading from a coherence-last write (`ExtOk`). The new graph keeps `R`'s
accesses, apart pairs and happens-before (`Graph.Keeps`), since `m` does not acquire either. -/
theorem snoc_conflict (hrs : RsOk rs) (hG : R.Wf) {m c : Eid} (hm : R.Maximal m)
    {l l' : Lab Md X V O} (hl : R.lab m = some l) (hla : l.AcqR = false)
    (hcf : R.ConflictA ord ((RC11.hb rs).den R) m c)
    (hsc0 : (SC.cat : Cat Md X V O).cons src (R.dropLast m.tid))
    {init : X → V} {x : X} {w : Option Eid} (hext : ExtOk init (R.dropLast m.tid) l' x w)
    (hloc : l'.loc? = l.loc?) (hmd : l'.mode? = l.mode?)
    (hacq : l'.AcqR = false) (hF : l'.isF = false) (hR : l'.isR = l.isR) (hW : l'.isW = l.isW)
    (hsrc : src = .forbidden → l'.isR = true → w.isSome = true) :
    let H := (R.dropLast m.tid).snoc m.tid l' w
    H.lab = R.labWith m l' ∧ H.Wf ∧ (SC.cat : Cat Md X V O).cons src H ∧
      H.ConflictA ord ((RC11.hb rs).den H) m c ∧ R.Keeps rs H := by
  intro H
  have hat : l'.md ModeClass.atomic = l.md ModeClass.atomic := Lab.md_congr hmd _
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
    (valOk_snoc hW0 hsc0.1 hext) (Sourceless.ok_snoc hsc0.2.1 hsrc) hsc0, ?_⟩
  rw [hnext] at hs0 hpo0
  obtain ⟨hsub, hout⟩ := Leaves.sound hs0 (RC11.hb_leaves hpo0 (hrs.leaves H m hpo0))
  have hpoout := (Leaves.sound hs0 hpo0.po).2
  have hne := hcf.ne
  obtain ⟨y, hy1, hy2⟩ := hcf.sameLoc
  have hw := hcf.isW
  have hcm := hcf.not_hb.2
  have hcm' : ¬ (RC11.hb rs).den H c m := by
    intro h
    obtain ⟨d, hd, hdm⟩ := hb_into_noAcq h (fun ⟨l0, h0, ha⟩ => by
        rw [hlabm] at h0; cases h0; rw [hacq] at ha; cases ha)
      (fun ⟨l0, h0, ha⟩ => by rw [hlabm] at h0; cases h0; rw [hF] at ha; cases ha)
    have hdm' : d ≠ m := by rintro rfl; exact hpoout d (den_po ▸ hdm)
    have hpoR : R.po d m := by
      refine transGen_mono (poStep_of_lab (fun e he => ?_) fun e l0 h0 hsj => ?_) hdm
      · by_cases hem : e = m
        · exact hem ▸ hm.1
        · unfold mem at he ⊢; rwa [← hlabH e hem]
      · by_cases hem : e = m
        · subst hem; rw [hlabm] at h0; cases h0; rw [hl'sj] at hsj; cases hsj
        · rw [← hlabH e hem]; exact h0
    apply hcm
    rcases hd with rfl | hd
    · exact RC11.po_sub_hb rs _ _ hpoR
    · exact .tail (den_restrict R _ _ _ _ (hsub _ _ (Ne.symm hne) hdm' hd)) (.inl (den_po ▸ hpoR))
  have hlx : l.loc? = some y := by simpa [Graph.loc?, hl] using hy1
  -- `H` keeps `R`'s accesses and happens-before
  have hhas : ∀ (p : Lab Md X V O → Bool), p l' = p l → ∀ e, H.has p e ↔ R.has p e := by
    intro p hp e
    by_cases he : e = m
    · subst he; simp only [Graph.has, hlabm, hl, Option.some.injEq, exists_eq_left', hp]
    · simp only [Graph.has, hlabH e he]
  have hmodes : ∀ e, (H.lab e).map Lab.mode? = (R.lab e).map Lab.mode? := fun e => by
    by_cases he : e = m
    · subst he; simp only [hlabm, hl, Option.map_some, hmd]
    · rw [hlabH e he]
  have hkeep : R.Keeps rs H := by
    refine ⟨hhas _ hR, hhas _ hW, fun e => ?_, hhas _ hat, ?_, Graph.apart_iff_of_mode hmodes⟩
    · by_cases he : e = m
      · subst he; simp only [Graph.loc?, hlabm, hl, Option.bind_some, hloc]
      · simp only [Graph.loc?, hlabH e he]
    have hext' := den_mono_ext (G' := H) hW0 (fun e he => lab_snoc_of_mem he)
      (fun e he => rf_snoc_ne fun h => by
        have := (mem_iff e).mp he; rw [h] at this; simp [Graph.next] at this)
      (fun a b h => .inl h)
    have hold : ∀ {a b}, a ≠ m → b ≠ m → (RC11.hb rs).den R a b → (RC11.hb rs).den H a b := by
      intro a b ha hb h
      have hmab := hb_porf hrs.back h
      have hma : R.mem a := (mem_of_porf hG (transGen_head hmab).choose_spec).1
      have hmb : R.mem b := by
        cases hmab with
        | single h1 => exact (mem_of_porf hG h1).2
        | tail _ h1 => exact (mem_of_porf hG h1).2
      exact hext' _ ((hb_restrict_iff hrs.back hcl (lt_lensDrop hma (hlast ▸ ha))
        (lt_lensDrop hmb (hlast ▸ hb))).mpr h)
    intro a b h
    by_cases ha : a = m
    · exact absurd (ha ▸ h) (hm.not_hb hrs.back b)
    by_cases hb : b = m
    · rw [hb] at h ⊢
      obtain ⟨d, hd, hdm⟩ := hb_into_noAcq h
        (fun ⟨l0, h0, h1⟩ => by rw [hl] at h0; cases h0; rw [hla] at h1; cases h1)
        (fun ⟨l0, h0, h1⟩ => by
          rw [hl] at h0; cases h0; rw [(Lab.access_facts hlx).1] at h1; cases h1)
      have hdm' : d ≠ m := by
        rintro rfl
        obtain ⟨_, h1⟩ := transGen_head hdm
        exact hm.2 _ (.inl h1)
      have hpoH : H.po d m := by
        refine transGen_mono (poStep_of_lab (fun e he => ?_) fun e l0 h0 hsj => ?_) hdm
        · by_cases hem : e = m
          · subst hem; exact mem_of_lab hlabm
          · unfold mem at he ⊢; rwa [hlabH e hem]
        · by_cases hem : e = m
          · subst hem; rw [hl] at h0; cases h0; rw [(Lab.access_facts hlx).2] at hsj; cases hsj
          · rw [hlabH e hem]; exact h0
      rcases hd with rfl | hd
      · exact RC11.po_sub_hb rs _ _ hpoH
      · exact Relation.TransGen.trans (hold ha hdm' hd) (RC11.po_sub_hb rs _ _ hpoH)
    · exact hold ha hb h
  have hlocH : H.sameLoc m c := ⟨y, by
      simp only [Graph.loc?, hlabm, Option.bind_some, hloc]
      exact hlx, by rw [Graph.loc?, hlabH c (Ne.symm hne)]; exact hy2⟩
  have hwH : H.isW m ∨ H.isW c := by
    rcases hw with ⟨l0, h0, hw0⟩ | ⟨l0, h0, hw0⟩
    · rw [hl] at h0; cases h0; exact .inl ⟨l', hlabm, hW ▸ hw0⟩
    · exact .inr ⟨l0, (hlabH c (Ne.symm hne)).trans h0, hw0⟩
  rcases hcf with ⟨-, -, -, hk, -, -⟩ | ⟨-, -, -, hapR, -, -⟩ | ⟨-, -, -, hapR, -, -⟩
  · refine ⟨.inl ⟨hne, hlocH, hwH, ?_, hout c, hcm'⟩, hkeep⟩
    rcases hk with hk | ⟨x0, hx0, ho⟩
    · left
      rintro ⟨⟨l0, h0, ha⟩, ⟨l1, h1, ha1⟩⟩
      rw [hlabm] at h0; cases h0
      exact hk ⟨⟨l, hl, by rw [← hat]; exact ha⟩,
        ⟨l1, (hlabH c (Ne.symm hne)).symm.trans h1, ha1⟩⟩
    · refine .inr ⟨x0, ?_, ho⟩
      simp only [Graph.loc?, hlabm, Option.bind_some, hloc]
      simpa [Graph.loc?, hl] using hx0
  · exact ⟨.inr (.inl ⟨hne, hlocH, hwH, (hkeep.apart m c).mpr hapR, hout c, hcm'⟩), hkeep⟩
  · exact ⟨.inr (.inr ⟨Ne.symm hne, sameLoc_symm hlocH, hwH.symm, (hkeep.apart c m).mpr hapR,
      hcm', hout c⟩), hkeep⟩

/-- **A maximal access that no coherence or from-reads edge leaves makes the graph SC**, when
the graph without it is. -/
theorem sc_of_maximal_sink (hG : R.Wf) (hc : (RC11.cat rs).cons src R) {m : Eid}
    (hm : R.Maximal m) (hloc : ∃ x, R.loc? m = some x)
    (hsc0 : (SC.cat : Cat Md X V O).cons src (R.dropLast m.tid))
    (hco : ∀ w, ¬ R.co m w) (hfr : ∀ w, ¬ R.fr m w) (hfrN : ∀ w, ¬ R.frNone m w) :
    (SC.cat : Cat Md X V O).cons src R := by
  have hlast := hm.last
  have hkept : ∀ e, R.mem e → e ≠ m → e.idx < R.lensDrop m.tid e.tid := fun e he hne =>
    lt_lensDrop he fun h => hne (h.trans hlast.symm)
  have hrf0 : ∀ {r}, r.idx < R.lensDrop m.tid r.tid → (R.dropLast m.tid).rf r = R.rf r :=
    fun hk => by rw [Graph.dropLast, rf_restrict]; simp only [hk, ↓reduceIte]
  have hs : NewSink (R.dropLast m.tid) R m :=
    { lab := fun e he => (lab_dropLast_ne fun h => he (h.trans hlast.symm)).symm
      rf := fun x y _ hy h => by
        show (R.dropLast m.tid).rf y = some x
        rw [hrf0 (hkept y (mem_of_rf hG h).1 hy)]; exact h
      co := fun x y hx hy h => ⟨h, hkept x (mem_of_has (hG.co_dom x y h).1) hx,
        hkept y (mem_of_has (hG.co_dom x y h).2.1) hy⟩
      fr := fun x y hx hy ⟨hne, w0, hrf, hco⟩ => by
        have hw0 : w0 ≠ m := fun e => hm.2 x (.inr (e ▸ hrf))
        refine ⟨hne, w0, ?_, hco, hkept w0 (mem_of_has (hG.co_dom _ _ hco).1) hw0,
          hkept y (mem_of_has (hG.co_dom _ _ hco).2.1) hy⟩
        rw [hrf0 (hkept x (mem_of_rf hG hrf).1 hx)]; exact hrf
      frNone := fun x y hx hy ⟨hne, hnone, hR, hW, hl⟩ => by
        have kx := hkept x (mem_of_has hR) hx
        have ky := hkept y (mem_of_has hW) hy
        refine ⟨hne, ?_, (has_restrict _ _ _).mpr ⟨hR, kx⟩, (has_restrict _ _ _).mpr ⟨hW, ky⟩,
          (sameLoc_restrict kx ky).mpr hl⟩
        rw [hrf0 kx]; exact hnone
      rf_out := fun b h => hm.2 b (.inr h)
      co_out := hco
      fr_out := hfr
      frNone_out := hfrN }
  obtain ⟨y, hy⟩ := hloc
  have hpo : PoSink R m :=
    { last := fun b hb ht => by
        have h1 := (mem_iff b).mp hb
        have h2 := congrArg Eid.idx hlast
        simp only [lastOf] at h2
        rw [ht] at h1; omega
      not_spawn := fun u h => by simp [Graph.loc?, h, Lab.loc?] at hy
      not_joined := hm.not_joined
      not_bad := fun b hb => by
        rcases hb with ⟨u, h, -⟩ | ⟨u, h, -⟩ <;> simp [Graph.loc?, h, Lab.loc?] at hy
      not_bar := fun b hb => by
        obtain ⟨β, n, ⟨h, -⟩ | ⟨h, -⟩⟩ := hb <;> simp [Graph.loc?, h, Lab.loc?] at hy
      not_cau := Graph.not_cau_of_loc hy }
  exact Cat.cons_of_sink hs (SC.axs_leaves hpo) hc.1 hc.2.1 hsc0

/-- **Two maximal atomic accesses in a conflict: the one that writes and reads is a sink**, so
the graph is SC when the graph without it is. A write coherence-after it would be in a conflict
with it (the location is ordered), hence the other maximal event, an update that reads before
it and writes after it; update atomicity rules out its source and the write before it. -/
theorem sc_of_writer (hrs : RsOk rs) (hG : R.Wf) (hc : (RC11.cat rs).cons src R)
    (hmin : MinBadA rs ord R) {a b : Eid} (ha : R.Maximal a) (hb : R.Maximal b)
    (hab : R.Conflict ord ((RC11.hb rs).den R) a b) (hWa : R.isW a) (hRa : R.isR a)
    (hRb : R.isR b) (hat : R.IsAtomic a ∧ R.IsAtomic b)
    (hsc0 : (SC.cat : Cat Md X V O).cons src (R.dropLast a.tid)) :
    (SC.cat : Cat Md X V O).cons src R := by
  have hporf : Acyclic R.porfStep :=
    acyclic_porf_iff.mp ((RC11.porfAcyclic src rs).porf R hG hc)
  have hirr := RC11.irrefl_hb_eco hc
  have hUeco : Irrefl ((seq (filt Lab.isU) eco : RE Md X V O).den R) :=
    hc.2.2 (.irrefl _) (by simp [RC11.cat, RC11.cohAxs])
  have hUa : R.has Lab.isU a := has_isU hRa hWa
  have hoa : R.OrdAcc ord a := hab.2.2.2.1.resolve_left fun h => h hat
  have hab' : a ≠ b := hab.1
  -- a write coherence-after `a` is in a conflict with it
  have hcf : ∀ w, R.co a w → R.Conflict ord ((RC11.hb rs).den R) a w := fun w hco =>
    ⟨fun e => hG.co_irrefl a (e ▸ hco), (hG.co_dom a w hco).2.2, .inl hWa, .inr hoa,
      ha.not_hb hrs.back w, fun h => hirr w ⟨a, h, .inr (.single (.inr (.inl hco)))⟩⟩
  have hco_out : ∀ w, ¬ R.co a w := by
    intro w hco
    have hwb : w = b :=
      (hmin.maximal_mem hrs.back hG hb (.inl (hcf w hco))).resolve_left fun h => hab' h
    rw [hwb] at hco
    have hWb := (hG.co_dom a b hco).2.1
    have hUb : R.has Lab.isU b := has_isU hRb hWb
    have hlab := (hG.co_dom a b hco).2.2
    cases hrfb : R.rf b with
    | some wb =>
      have hwba : wb ≠ a := fun e => ha.2 b (.inr (e ▸ hrfb))
      obtain ⟨-, hWwb, hlwb⟩ := hG.rf_dom b wb hrfb
      rcases hG.co_total wb a hWwb hWa (sameLoc_trans (sameLoc_symm hlwb) (sameLoc_symm hlab))
        hwba with h | h
      · exact hUeco b ⟨b, den_filt.mpr ⟨rfl, hUb⟩, Relation.TransGen.tail
          (.single (.inr (.inr (.inl ⟨Ne.symm hab', wb, hrfb, h⟩)))) (.inr (.inl hco))⟩
      · have hwb' : wb = b :=
          (hmin.maximal_mem hrs.back hG hb (.inl (hcf wb h))).resolve_left fun h => hab' h
        rw [hwb'] at hrfb
        exact hporf b (.single (.inr hrfb))
    | none =>
      exact hUeco b ⟨b, den_filt.mpr ⟨rfl, hUb⟩, Relation.TransGen.tail
        (.single (.inr (.inr (.inr ⟨Ne.symm hab', hrfb, hRb, hWa, sameLoc_symm hlab⟩))))
        (.inr (.inl hco))⟩
  have hfr_out : ∀ w, ¬ R.fr a w := by
    rintro w ⟨hne, w0, hrf, hco⟩
    rcases hG.co_total a w hWa (hG.co_dom _ _ hco).2.1
      (sameLoc_trans (hG.rf_dom a w0 hrf).2.2 (hG.co_dom _ _ hco).2.2) hne with h | h
    · exact hco_out w h
    · exact hUeco a ⟨a, den_filt.mpr ⟨rfl, hUa⟩, Relation.TransGen.tail
        (.single (.inr (.inr (.inl ⟨hne, w0, hrf, hco⟩)))) (.inr (.inl h))⟩
  have hfrN_out : ∀ w, ¬ R.frNone a w := by
    rintro w ⟨hne, hnone, hR, hW, hl⟩
    rcases hG.co_total a w hWa hW hl hne with h | h
    · exact hco_out w h
    · exact hUeco a ⟨a, den_filt.mpr ⟨rfl, hUa⟩, Relation.TransGen.tail
        (.single (.inr (.inr (.inr ⟨hne, hnone, hR, hW, hl⟩)))) (.inr (.inl h))⟩
  obtain ⟨-, ⟨x, hx, -⟩, -⟩ := hab
  exact sc_of_maximal_sink hG hc ha ⟨x, hx⟩ hsc0 hco_out hfr_out hfrN_out

variable [ScLaws Md]

/-- **In a graph of the general fragment with no conflict of either kind, a `po ∪ rf` path is
happens-before.** -/
theorem hb_of_porf_lock (hrs : RsOk rs) (hG : R.Wf) (hc : (RC11.cat rs).cons src R)
    (hsync : R.LockModes ord (fun _ => False)) (hlf : R.LockFreeA rs ord) {a b : Eid}
    (h : Rel.plus R.porf a b) : (RC11.hb rs).den R a b := by
  have hstep : ∀ x y, R.porf x y → (RC11.hb rs).den R x y := fun x y h =>
    h.elim (fun h => RC11.po_sub_hb rs _ _ h) fun h =>
      rf_hb_lock hrs hG (Coh.of_rc11 hc) hsync hlf.ordFree hlf.raceFree hlf.rfApartFree h fun h => h
  induction h with
  | single h1 => exact hstep _ _ h1
  | tail _ h2 ih => exact Relation.TransGen.trans ih (hstep _ _ h2)

/-- **The only maximal event of a graph whose prefix without it has no conflict is a sink**, so
the graph is SC when that prefix is: every other event happens before it or before its source,
and coherence (`irrefl (hb ; eco?)`, update atomicity) makes it read the coherence-last write
and be coherence-last. -/
theorem sc_of_unique (hrs : RsLock rs) (hG : R.Wf) (hc : (RC11.cat rs).cons src R)
    (hsync : R.LockModes ord (fun _ => False)) {m0 : Eid} (hM0 : R.Maximal m0)
    (huniq : ∀ e, R.Maximal e → e = m0) (hgood : (R.dropLast m0.tid).LockFreeA rs ord)
    (hloc : ∃ x, R.loc? m0 = some x)
    (hsc0 : (SC.cat : Cat Md X V O).cons src (R.dropLast m0.tid)) :
    (SC.cat : Cat Md X V O).cons src R := by
  have hporf : Acyclic R.porfStep :=
    acyclic_porf_iff.mp ((RC11.porfAcyclic src rs).porf R hG hc)
  have hcl := hM0.porfClosed hG
  have hW0 := hG.restrict hcl.rfClosed
  have hc0 : (RC11.cat rs).cons src (R.dropLast m0.tid) :=
    (Cat.prefixClosed src (RC11.cat rs)).restrict R _ hG hcl hc
  have hlast := hM0.last
  have hkept : ∀ e, R.mem e → e ≠ m0 → e.idx < R.lensDrop m0.tid e.tid := fun e he hne =>
    lt_lensDrop he fun h => hne (h.trans hlast.symm)
  -- a path that avoids `m0` is happens-before
  have hpath : ∀ {y p}, Relation.TransGen R.porfStep y p → p ≠ m0 →
      (RC11.hb rs).den R y p := fun h hp => by
    have h' := transGen_avoid hM0.2 h hp
    have h'' : Relation.TransGen (R.dropLast m0.tid).porfStep _ _ :=
      transGen_mono (fun x z ⟨hxz, hx, hz⟩ => porfStep_of_kept hxz
        ⟨(mem_of_porfStep hG hxz).1, hkept x (mem_of_porfStep hG hxz).1 hx⟩
        ⟨(mem_of_porfStep hG hxz).2, hkept z (mem_of_porfStep hG hxz).2 hz⟩) h'
    exact den_restrict R _ _ _ _ (hb_of_porf_lock hrs.toRsOk hW0 hc0 (hsync.restrict _) hgood
      (porf_plus_of_step h''))
  -- every other event happens before `m0` or before its source
  have hbelow : ∀ y, R.mem y → y ≠ m0 → (RC11.hb rs).den R y m0 ∨
      ∃ w1, R.rf m0 = some w1 ∧ (y = w1 ∨ (RC11.hb rs).den R y w1) := by
    intro y hy hne
    obtain ⟨e, he, hye⟩ := exists_maximal_above hG hporf hy
    have := huniq e he; subst this
    rcases hye with rfl | hye
    · exact absurd rfl hne
    cases hye with
    | single h =>
      exact h.elim (fun h => .inl (RC11.po_sub_hb rs _ _ (.single h)))
        fun h => .inr ⟨y, h, .inl rfl⟩
    | @tail p _ hyp hpm =>
      have hp : p ≠ e := fun h => hM0.2 _ (h ▸ hpm)
      have hyp' := hpath hyp hp
      exact hpm.elim (fun h => .inl (hyp'.tail (.inl (den_po ▸ Relation.TransGen.single h))))
        fun h => .inr ⟨p, h, .inr hyp'⟩
  have hirr := RC11.irrefl_hb_eco hc
  have hUeco : Irrefl ((seq (filt Lab.isU) eco : RE Md X V O).den R) :=
    hc.2.2 (.irrefl _) (by simp [RC11.cat, RC11.cohAxs])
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
  exact sc_of_maximal_sink hG hc hM0 hloc hsc0 hco_out hfr_out hfrN_out

/-- **A minimal graph with a conflict of either kind, of the general fragment with no gate read,
has a conflicting SC witness**: a maximal event of a conflict that does not acquire is appended
again where it was (`snoc_conflict`); otherwise the graph itself is SC: with one maximal event
(`sc_of_unique`); with two, both acquiring reads, in a conflict at an ordered location
(`sc_of_writer`); with two in an apart race only, the graph has no conflict and no reads-from
edge that is an apart race (`drf_sc_lock_nogateA`). -/
theorem MinBadA.witness (hrs : RsLock rs) (hG : R.Wf) (hc : (RC11.cat rs).cons src R)
    (hsync : R.LockModes ord (fun _ => False)) (hmin : MinBadA rs ord R) :
    LWitnessA rs ord src (R.Keeps rs) R.lab := by
  have hporf : Acyclic R.porfStep :=
    acyclic_porf_iff.mp ((RC11.porfAcyclic src rs).porf R hG hc)
  have hpre : ∀ e, R.Maximal e → (R.dropLast e.tid).Wf ∧
      (SC.cat : Cat Md X V O).cons src (R.dropLast e.tid) := fun e he => by
    have hcl := he.porfClosed hG
    have hW0 := hG.restrict hcl.rfClosed
    have hc0 : (RC11.cat rs).cons src (R.dropLast e.tid) :=
      (Cat.prefixClosed src (RC11.cat rs)).restrict R _ hG hcl hc
    exact ⟨hW0, drf_sc_lock_nogateA hrs hW0 hc0 (hsync.restrict _) (hmin.2 e he).ordFree
      (hmin.2 e he).raceFree (hmin.2 e he).rfApartFree fun _ h => h⟩
  obtain ⟨a, b, hab⟩ : ∃ a b, R.ConflictA ord ((RC11.hb rs).den R) a b :=
    Classical.byContradiction fun h => hmin.1 fun a b hab => h ⟨a, b, hab⟩
  obtain ⟨m0, hm0, hmax0⟩ := exists_maximal R.porfStep R.events
    (fun _ b h => (mem_events b).mpr (mem_of_porfStep hG h).2) hporf a
    ((mem_events a).mpr hab.mem.1)
  have hM0 : R.Maximal m0 := ⟨(mem_events m0).mp hm0, hmax0⟩
  have hcf0 : ∃ c, R.ConflictA ord ((RC11.hb rs).den R) m0 c := by
    rcases hmin.maximal_mem hrs.back hG hM0 hab with h | h
    · exact ⟨b, h ▸ hab⟩
    · exact ⟨a, h ▸ hab.symm⟩
  by_cases h1 : ∃ m c, R.Maximal m ∧ R.ConflictA ord ((RC11.hb rs).den R) m c ∧
      ¬ R.has Lab.AcqR m
  · -- a maximal event of a conflict does not acquire: append it again
    obtain ⟨m, c, hm, hcf, hna⟩ := h1
    obtain ⟨hW0, hsc0⟩ := hpre m hm
    obtain ⟨l, hl⟩ : ∃ l, R.lab m = some l := Option.isSome_iff_exists.mp hm.1
    have hnal : l.AcqR = false := by
      cases h : l.AcqR
      · rfl
      · exact absurd ⟨l, hl, h⟩ hna
    obtain ⟨x, hx⟩ : ∃ x, l.loc? = some x := by
      obtain ⟨x, h1, _⟩ := hcf.sameLoc; exact ⟨x, by simpa [Graph.loc?, hl] using h1⟩
    have hlast := hm.last
    by_cases hR : l.isR = true
    · obtain ⟨v0, -⟩ := Lab.rval?_of_isR hR
      obtain ⟨v, w, hsrc⟩ := exists_readSrc (fun _ => v0) hW0 x
      refine .inr ⟨m, l, v, hl, hm.lab_succ, hm.not_joined, hR, hnal, fun l' hrecv => ?_⟩
      have hsrcw : src = .forbidden → l'.isR = true → w.isSome = true := fun hf _ => by
        rcases hsrc with ⟨w', rfl, -⟩ | ⟨rfl, hno, -⟩
        · rfl
        · exfalso
          subst hf
          obtain ⟨w0, hw0⟩ := Option.isSome_iff_exists.mp (hc.2.1 m ⟨l, hl, hR⟩)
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
      obtain ⟨hlab, hWf, hsc, hcf', hkeep⟩ := snoc_conflict hrs.toRsOk hG hm hl hnal hcf hsc0
        (hrecv.extOk hx hsrc) hrecv.loc hrecv.mode (by rw [hrecv.acqR]; exact hnal) hrecv.isF
        hrecv.isR_eq hrecv.isW hsrcw
      exact ⟨_, hlab, hWf, hsc, fun hf => hf m c hcf', hkeep⟩
    · cases l with
      | wr md x' v =>
        simp only [Lab.loc?, Option.some.injEq] at hx; subst hx
        obtain ⟨hlab, hWf, hsc, hcf', hkeep⟩ := snoc_conflict hrs.toRsOk hG hm hl rfl hcf hsc0
          (ExtOk.write (init := fun _ => v) md x' v) rfl rfl rfl rfl rfl rfl (fun _ h => by cases h)
        refine .inl ⟨_, ?_, hWf, hsc, fun hf => hf m c hcf', hkeep⟩
        rw [hlab]; funext e; unfold labWith; split
        · next he => subst he; exact hl.symm
        · rfl
      | rd => exact absurd rfl hR
      | upd => exact absurd rfl hR
      | _ => simp [Lab.loc?] at hx
  · -- every maximal event of a conflict is an acquiring read: the graph itself is SC
    have hacq : ∀ m c, R.Maximal m → R.ConflictA ord ((RC11.hb rs).den R) m c →
        R.has Lab.AcqR m := fun m c hm hcf =>
      Classical.byContradiction fun h => h1 ⟨m, c, hm, hcf, h⟩
    obtain ⟨c, hcf⟩ := hcf0
    by_cases h2 : ∃ e, R.Maximal e ∧ e ≠ m0
    · obtain ⟨e, he, hne⟩ := h2
      have hce : c = e := by
        rcases hmin.maximal_mem hrs.back hG he hcf with h | h
        · exact absurd h.symm hne
        · exact h
      have hcf' : R.ConflictA ord ((RC11.hb rs).den R) m0 e := hce ▸ hcf
      by_cases hC : R.Conflict ord ((RC11.hb rs).den R) m0 e
      · -- a conflict at an ordered location: the writer is a sink
        have hA0 := has_acqR (hacq _ _ hM0 hcf')
        have hAe := has_acqR (hacq _ _ he hcf'.symm)
        refine .inl ⟨R, rfl, hG, ?_, fun hf => hf _ _ hcf', Graph.Keeps.refl rs R⟩
        rcases hC.2.2.1 with hW | hW
        · exact sc_of_writer hrs.toRsOk hG hc hmin hM0 he hC hW hA0.2 hAe.2 ⟨hA0.1, hAe.1⟩
            (hpre m0 hM0).2
        · exact sc_of_writer hrs.toRsOk hG hc hmin he hM0 hC.symm hW hAe.2 hA0.2
            ⟨hAe.1, hA0.1⟩ (hpre e he).2
      · -- an apart race only: no conflict, and no reads-from edge is an apart race
        have hpair : ∀ x y, R.ConflictA ord ((RC11.hb rs).den R) x y →
            (x = m0 ∧ y = e) ∨ (x = e ∧ y = m0) := fun x y hxy => by
          rcases hmin.maximal_mem hrs.back hG hM0 hxy with h0 | h0 <;>
            rcases hmin.maximal_mem hrs.back hG he hxy with h3 | h3
          · exact absurd (h3.symm.trans h0) hne
          · exact .inl ⟨h0, h3⟩
          · exact .inr ⟨h3, h0⟩
          · exact absurd (h3.symm.trans h0) hne
        have hlf : R.LockFree rs ord := fun x y hxy => by
          rcases hpair x y (.inl hxy) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hC hxy
          · exact hC hxy.symm
        have hrfa : R.RfApartFree rs := fun w r hrf hap => by
          rcases hpair w r (.inr (.inl hap)) with ⟨rfl, -⟩ | ⟨rfl, -⟩
          · exact hM0.2 r (.inr hrf)
          · exact he.2 r (.inr hrf)
        exact .inl ⟨R, rfl, hG, drf_sc_lock_nogateA hrs hG hc hsync hlf.ordFree hlf.raceFree hrfa
          (fun _ h => h), fun hf => hf _ _ hcf', Graph.Keeps.refl rs R⟩
    · have huniq : ∀ e, R.Maximal e → e = m0 := fun e he =>
        Classical.byContradiction fun h => h2 ⟨e, he, h⟩
      have hloc0 : ∃ x, R.loc? m0 = some x := let ⟨x, h, _⟩ := hcf.sameLoc; ⟨x, h⟩
      exact .inl ⟨R, rfl, hG, sc_of_unique hrs hG hc hsync hM0 huniq (hmin.2 m0 hM0) hloc0
        (hpre m0 hM0).2, fun hf => hf _ _ hcf, Graph.Keeps.refl rs R⟩

/-- **The first conflict of either kind of a graph has an SC witness**: an RC11-consistent graph
of the general fragment, with no gate read and a conflict of either kind, has a closed prefix
whose labels have a conflicting SC witness. -/
theorem exists_lwitnessA (hrs : RsLock rs) {G : Graph Md X V O} (hG : G.Wf)
    (hc : (RC11.cat rs).cons src G) (hsync : G.LockModes ord (fun _ => False))
    (hr : ¬ G.LockFreeA rs ord) :
    ∃ n, G.PorfClosed n ∧ LWitnessA rs ord src ((G.restrict n).Keeps rs) (G.restrict n).lab := by
  obtain ⟨n, hn, hmin⟩ := exists_minFail (·.LockFreeA rs ord) _ G (Nat.le_refl _) hG hr
  exact ⟨n, hn, MinBadA.witness hrs (hG.restrict hn.rfClosed)
    ((Cat.prefixClosed src _).restrict G n hG hn hc) (hsync.restrict n) hmin⟩

end Witness

/-! ## Programs -/

/-- **A program of DRF-SC with locks**: the label functions of its graphs, closed under closed
prefixes (P1), and receptive at the last read of a thread that does not acquire (P2): a plain read,
or an atomic read whose mode does not acquire. -/
structure LockProg (Md X V O : Type) [ModeClass Md] where
  /-- the label functions of the program's graphs -/
  runs : (Eid → Option (Lab Md X V O)) → Prop
  /-- P1: the labels of a closed prefix of a well-formed graph of the program are the program's -/
  closed : ∀ G : Graph Md X V O, G.Wf → runs G.lab → ∀ n, G.PorfClosed n →
    runs (G.restrict n).lab
  /-- P2: the last read of a thread that no event joins, if it does not acquire, may return any
  value -/
  recv : ∀ (L : Eid → Option (Lab Md X V O)) (m : Eid) (l : Lab Md X V O), runs L →
    L m = some l → L ⟨m.tid, m.idx + 1⟩ = none → (∀ e, L e ≠ some (.join m.tid)) →
    l.isR = true → l.AcqR = false →
    ∀ v, ∃ l', l.Recv l' v ∧ runs (fun e => if e = m then some l' else L e)

section DRF
variable [ScLaws Md] [DecidableEq X] {rs : RE Md X V O} {src : Sourceless} {ord : X → Bool}

/-- **A program's SC graphs have no conflict** (under RC11's happens-before with `rs`). -/
def LockProg.ScLockFree (P : LockProg Md X V O) (rs : RE Md X V O) (ord : X → Bool)
    (src : Sourceless) : Prop :=
  ∀ H : Graph Md X V O, P.runs H.lab → H.Wf → (SC.cat : Cat Md X V O).cons src H →
    H.LockFree rs ord

/-- **A program's SC graphs have no conflict of either kind**: no conflict and no apart race. -/
def LockProg.ScLockFreeA (P : LockProg Md X V O) (rs : RE Md X V O) (ord : X → Bool)
    (src : Sourceless) : Prop :=
  ∀ H : Graph Md X V O, P.runs H.lab → H.Wf → (SC.cat : Cat Md X V O).cons src H →
    H.LockFreeA rs ord

/-- **DRF-SC with locks for a program, conflicts of either kind counted**: if the SC graphs of a
program have no conflict and no apart race, an RC11-consistent graph of it in the general fragment
of locks (atomic accesses to one location possibly apart), with no gate read, has neither and is
SC-consistent. -/
theorem drf_sc_lockProgA (P : LockProg Md X V O) (hrs : RsLock rs)
    (hdrf : P.ScLockFreeA rs ord src) {G : Graph Md X V O} (hP : P.runs G.lab) (hG : G.Wf)
    (hc : (RC11.cat rs).cons src G) (hsync : G.LockModes ord (fun _ => False)) :
    G.LockFreeA rs ord ∧ (SC.cat : Cat Md X V O).cons src G := by
  have hfree : G.LockFreeA rs ord := by
    refine Classical.byContradiction fun hr => ?_
    obtain ⟨n, hn, hw⟩ := exists_lwitnessA hrs hG hc hsync hr
    have hPn := P.closed G hG hP n hn
    rcases hw with ⟨H, hl, hW, hsc, hr', -⟩ | ⟨m, l, v, hlm, hnone, hlive, hR, hna, hall⟩
    · exact hr' (hdrf H (hl ▸ hPn) hW hsc)
    · obtain ⟨l', hrecv, hP'⟩ := P.recv _ m l hPn hlm hnone hlive hR hna v
      obtain ⟨H, hl, hW, hsc, hr', -⟩ := hall l' hrecv
      exact hr' (hdrf H (hl ▸ hP') hW hsc)
  exact ⟨hfree, drf_sc_lock_nogateA hrs hG hc hsync hfree.ordFree hfree.raceFree
    hfree.rfApartFree fun _ h => h⟩

/-- **The graphs of a lock program with no two atomic accesses to one location apart**: a lock
program, since a closed prefix keeps a subset of the labels and a receptive read keeps its mode
and location. -/
def LockProg.noApart (P : LockProg Md X V O) : LockProg Md X V O where
  runs L := P.runs L ∧ LabNoApartAtomics L
  closed G hG hr n hn := ⟨P.closed G hG hr.1 n hn, fun a b la lb x ha hb =>
    hr.2 a b la lb x (lab_of_restrict ha).2 (lab_of_restrict hb).2⟩
  recv L m l hr hlm hnone hlive hR hna v := by
    obtain ⟨l', hrecv, hr'⟩ := P.recv L m l hr.1 hlm hnone hlive hR hna v
    exact ⟨l', hrecv, hr', hr.2.replace hlm hrecv.loc hrecv.mode⟩

omit [ScLaws Md] [DecidableEq X] in
theorem LockProg.noApart_runs {P : LockProg Md X V O} {L : Eid → Option (Lab Md X V O)} :
    P.noApart.runs L ↔ P.runs L ∧ LabNoApartAtomics L :=
  Iff.rfl

/-- **DRF-SC with locks for a program**: if the SC graphs of a program have no conflict (no race,
and the accesses to its ordered locations ordered), an RC11-consistent graph of it in the fragment
of locks, with no gate read, has no conflict and is SC-consistent. The case of `drf_sc_lockProgA`
for the program's graphs with no apart atomics (`LockProg.noApart`), where the two conflict
notions agree (`LockFree.lockFreeA`). -/
theorem drf_sc_lockProg (P : LockProg Md X V O) (hrs : RsLock rs) (hdrf : P.ScLockFree rs ord src)
    {G : Graph Md X V O} (hP : P.runs G.lab) (hG : G.Wf) (hc : (RC11.cat rs).cons src G)
    (hsync : G.LockSync ord (fun _ => False)) :
    G.LockFree rs ord ∧ (SC.cat : Cat Md X V O).cons src G :=
  have h := drf_sc_lockProgA P.noApart hrs (fun H hr hW hsc =>
      (hdrf H (LockProg.noApart_runs.mp hr).1 hW hsc).lockFreeA (LockProg.noApart_runs.mp hr).2)
    (LockProg.noApart_runs.mpr ⟨hP, hsync.nap⟩) hG hc hsync.toLockModes
  ⟨h.1.lockFree, h.2⟩

end DRF

end FVM.Memory.Binding
