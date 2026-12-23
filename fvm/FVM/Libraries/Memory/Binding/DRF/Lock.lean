import FVM.Libraries.Memory.Binding.DRF.Graph

/-!
# DRF-SC with locks: ordered locations and gate reads

The fragment of `FVM.Libraries.Memory.Binding.DRF.Graph` asks every synchronising event to be SC
(`Graph.ScSync`). A lock built from atomic accesses is not: taking it is a read-modify-write that
acquires, releasing it one that releases. This module widens the fragment so that race-free
lock-based graphs are SC.

* **Ordered locations** (`ord : X → Bool`): the accesses to a location of `ord` may have any mode
  (SC, atomic, releasing, acquiring or none). What makes them safe is not their mode
  but an order: **two of its accesses, one a write, are ordered by happens-before**
  (`Graph.OrdFree`), as if they were plain accesses that may not race. A lock word whose every
  successful take reads the release that freed it has this order: each take synchronises with the
  release before it, and each release follows its take in program order.
* **Gate reads** (`gate : Eid → Prop`): reads of ordered locations, not writes, exempt from the
  order and removed from the conclusion. They are the reads whose only effect is to decide whether
  the thread retries: a failed attempt to take a lock reads the word, finds it taken, and tries
  again; its value is not used otherwise. That is a condition on the **program**, not the graph:
  removing such a read from its thread's events leaves a sequence the thread can also produce
  (the attempt it gates comes next either way). The graph-level theorem holds for any set of
  reads of ordered locations; what makes the removal sound is the program's.
* **The fragment** (`Graph.LockSync ord gate`): every synchronising event is SC or an access to an
  ordered location; gate events are reads, not writes, of ordered locations.

**The theorem** (`drf_sc_lock`): a race-free RC11-consistent graph in the fragment, whose ordered
locations are ordered, is **SC-consistent once its gate reads are removed** (`Graph.ScOn`: values,
sourceless reads, `po ∪ com` acyclic between the other events, update atomicity, the causal
axiom). Without gate reads it is SC-consistent (`drf_sc_lock_nogate`). The fragment of
`FVM.Libraries.Memory.Binding.DRF.Graph` is the case with no ordered location
(`Graph.ScSync.lockSync`).

**The proof** follows `sc_of_rc11`. Every edge of `po ∪ com` between two kept events is
happens-before or a partial-SC edge between **cut points**, SC events that access no ordered
location (`Graph.Cut`):
* at an ordered location, the order and coherence make every communication edge happens-before
  (`hb_of_ord`): the backward order would contradict `irrefl (hb ; eco?)`;
* at another location, a pair of atomic accesses is a pair of cut points (the fragment), so it
  synchronises or is in `psc`; a pair that is not would race (`rf_hb_lock`, `lock_sc_or_hb`).
Happens-before between two cut points is still a partial-SC path (`psc_of_hb_lock`), although a
synchronisation edge may now start or end at an ordered access: the stretch between two
consecutive cut points of a happens-before path either is one synchronisation edge between cut
points, or leaves the first in program order towards an ordered access (an access to another
location, so `sb|≠loc`) and reaches the second in program order from one, or starts or ends at
an SC fence; each shape is one of `psc`'s (`Pend`, `Pend.close`). An SC access to an ordered
location is not a cut point: the stretch goes through it as through any ordered access.

**Removing gate reads is needed**: a failed attempt may read a stale value of the lock word (one
coherence-before the last release), and then no SC order explains it, while the graph without it is
SC (`FVM.Tests.Memory.Binding.DRF.Lock`, `retry`: no coherence order makes it SC, and its
values fix its reads-from).

**Removing the gate reads** (`Graph.Erased`, `Graph.ScOn.erased`): a graph with the kept events
of `G`, their labels and sources, and no program order or coherence between them that `G` lacks,
is SC-consistent when `G` is SC on its kept events and every write is kept. Program order of `G`
between kept events may be dropped (the renaming may move kept events of one thread to several);
coherence may not be, since a well-formed graph orders its writes to one location. **For a
program** (`drf_sc_lock_prog`) the removal is sound when the program's executions are closed under
it: removing the gate reads of an execution leaves an execution. Then an RC11 execution of it in
the fragment, race-free and ordered, has an SC execution of the program with the same kept
events, so the same observations.

**Outside the fragment the theorem fails** (`FVM.Tests.Memory.Binding.DRF.LockOut`):
* an acquire read of a lock word that is kept (not a gate read) and sees the lock taken without
  being ordered with the take, then reads data (`peek`): RC11-consistent, race-free, all
  synchronising events SC or ordered, not SC; the order (`OrdFree`) is what fails;
* a take of the lock in one thread released by an exchange in another that reads it (`steal`);
* two concurrent increments, each releasing, of one counter (`counterL`).
An SC access to an ordered location is in the fragment: an SC update of the lock word that makes a
cycle with SC accesses elsewhere (`scOrd`) is in the fragment, race-free and ordered, and not SC,
so RC11 rejects it, as the theorem predicts (its `sb|≠loc ; hb ; sb|≠loc` orders the SC accesses
around the update).

**The order is a condition on the RC11 execution here.** It does not follow from the order of the
program's SC executions by the execution itself with another coherence order (the route of
`FVM.Libraries.Memory.Binding.DRF.Binding` for races): no coherence order makes `peek` SC. Its
witness is a closed prefix (`peekPre`, `FVM.Tests.Memory.Binding.DRF.LockOut`): the program-level
statement is the prefix route (`FVM.Libraries.Memory.Binding.DRF.LockProg`), with a read that does
not acquire allowed to change its value. Under the race rule
(`FVM.Libraries.Memory.Binding.DRF.LockRule`, `FVM.Libraries.Memory.Binding.DRF.Rule`), and for
locks built from updates and locations written once the order holds of every execution
(`FVM.Libraries.Memory.Binding.DRF.LockChain`).
-/

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type} [ModeClass Md] {G : Graph Md X V O} {rs : RE Md X V O}

/-! ## The fragment -/

namespace Graph

/-- `e` accesses a location of `ord`. -/
def OrdAcc (ord : X → Bool) (G : Graph Md X V O) (e : Eid) : Prop :=
  ∃ x, G.loc? e = some x ∧ ord x = true

/-- **The general fragment of DRF-SC with locks.** Every synchronising event (atomic, releasing
or acquiring mode) is SC or an access to an ordered location; a gate event is a read, not a write,
of an ordered location. Atomic accesses to one location may have apart modes: the general
theorems (`drf_sc_lockA`, `drf_sc_lockProgA`) ask happens-before to order them, as a race. -/
structure LockModes (ord : X → Bool) (gate : Eid → Prop) (G : Graph Md X V O) : Prop where
  /-- a synchronising event is SC or an access to an ordered location -/
  sync : ∀ e l, G.lab e = some l → l.md ModeClass.syncs = true →
    l.md ModeClass.sc = true ∨ G.OrdAcc ord e
  /-- a gate event is a read, not a write, of an ordered location -/
  gate : ∀ e, gate e → G.isR e ∧ ¬ G.isW e ∧ G.OrdAcc ord e

/-- **The fragment of DRF-SC with locks**: the general one (`LockModes`), and no two atomic
accesses to one location have apart modes. -/
structure LockSync (ord : X → Bool) (gate : Eid → Prop) (G : Graph Md X V O) : Prop
    extends LockModes ord gate G where
  /-- no two atomic accesses to one location have apart modes -/
  nap : G.NoApartAtomics

/-- **A cut point**: an SC event that accesses no ordered location (an SC access to another
location, or an SC fence). Happens-before between two of them is a partial-SC path
(`psc_of_hb_lock`). -/
def Cut (ord : X → Bool) (G : Graph Md X V O) (e : Eid) : Prop := G.IsSc e ∧ ¬ G.OrdAcc ord e

/-- **The ordered locations are ordered**: two accesses to an ordered location, one a write,
neither a gate read, are ordered by RC11's happens-before with the release sequence `rs`, as
plain accesses that do not race are. -/
def OrdFree (rs : RE Md X V O) (ord : X → Bool) (gate : Eid → Prop) (G : Graph Md X V O) : Prop :=
  ∀ a b, a ≠ b → G.sameLoc a b → (G.isW a ∨ G.isW b) → G.OrdAcc ord a → ¬ gate a → ¬ gate b →
    (RC11.hb rs).den G a b ∨ (RC11.hb rs).den G b a

/-- **The atomic accesses to the ordered locations are ordered**: two atomic accesses to an
ordered location, one a write, neither a gate read, are ordered by happens-before. A pair with a
plain access is a data race unless ordered, so with race freedom this is the order
(`OrdFreeAtomic.ordFree`). Under the race rule the order is asked of the atomic pairs only: a
plain access may race at an ordered location as at any other, and the rule judges it. -/
def OrdFreeAtomic (rs : RE Md X V O) (ord : X → Bool) (gate : Eid → Prop) (G : Graph Md X V O) :
    Prop :=
  ∀ a b, a ≠ b → G.sameLoc a b → (G.isW a ∨ G.isW b) → G.OrdAcc ord a → ¬ gate a → ¬ gate b →
    G.IsAtomic a → G.IsAtomic b → (RC11.hb rs).den G a b ∨ (RC11.hb rs).den G b a

/-- **SC-consistent on the events `keep` holds of**: values along reads-from, the rule for
sourceless reads, `po ∪ com` acyclic between kept events, update atomicity, the causal axiom. When
`keep` misses only reads that are not writes, this is SC-consistency of the graph with those reads
removed: no edge of `com` between kept events passes through them, program order between kept
events is the program order of the graph without them, and a read starts or ends no causal edge. -/
def ScOn (src : Sourceless) (keep : Eid → Prop) (G : Graph Md X V O) : Prop :=
  G.ValOk ∧ src.ok G ∧
    Acyclic (fun a b => keep a ∧ keep b ∧ (SC.ord : RE Md X V O).den G a b) ∧
    Irrefl ((atomicity : RE Md X V O).den G) ∧ (Cat.causalAx : Ax Md X V O).holds G

/-- **SC-consistent on the kept events but for the causal axiom**: `ScOn` without its last
conjunct. Under the race rule the hypothesis over SC executions asks it of the revaluation of the
racing reads, and the causal axiom of the execution itself, whose racing reads take no write
(`FVM.Memory.Binding.ScRuleGateFree`). -/
def ScOnO (src : Sourceless) (keep : Eid → Prop) (G : Graph Md X V O) : Prop :=
  G.ValOk ∧ src.ok G ∧
    Acyclic (fun a b => keep a ∧ keep b ∧ (SC.ord : RE Md X V O).den G a b) ∧
    Irrefl ((atomicity : RE Md X V O).den G)

omit [ModeClass Md] in
/-- SC on the kept events is SC on them but for the causal axiom, with the axiom. -/
theorem scOn_iff {src : Sourceless} {keep : Eid → Prop} {G : Graph Md X V O} :
    G.ScOn src keep ↔ G.ScOnO src keep ∧ (Cat.causalAx : Ax Md X V O).holds G :=
  ⟨fun h => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2⟩,
    fun h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2, h.2⟩⟩

end Graph

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type} [ModeClass Md] {G : Graph Md X V O} {rs : RE Md X V O}

/-- **What DRF-SC with locks needs of a release sequence** besides `RsOk`: its reads-from steps
end at writes (a chain of updates), so that gate reads, which are not writes, are not on it. -/
structure RsLock (rs : RE Md X V O) : Prop extends RsOk rs where
  /-- the sequence is a path of program order and of reads-from edges into writes -/
  upd : ∀ (G : Graph Md X V O) a b, rs.den G a b →
    a = b ∨ Rel.plus (fun x y => G.po x y ∨ (G.rf y = some x ∧ G.isW y)) a b

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type} [ModeClass Md] {G : Graph Md X V O} {rs : RE Md X V O}

/-! ## Facts of the fragment -/

namespace Graph

variable {ord : X → Bool} {gate : Eid → Prop}

omit [ModeClass Md] in
theorem OrdAcc.of_sameLoc {a b : Eid} (h : G.OrdAcc ord a) (hl : G.sameLoc a b) :
    G.OrdAcc ord b := by
  obtain ⟨x, hx, ho⟩ := h
  obtain ⟨y, h1, h2⟩ := hl
  rw [hx] at h1; cases h1
  exact ⟨x, h2, ho⟩

omit [ModeClass Md] in
/-- An access to an ordered location is an event. -/
theorem OrdAcc.mem {e : Eid} (h : G.OrdAcc ord e) : G.mem e := mem_of_loc? h.choose_spec.1

omit [ModeClass Md] in
/-- A fence accesses no location. -/
theorem OrdAcc.not_fence {e : Eid} (h : G.OrdAcc ord e) : ¬ G.has Lab.isF e := by
  rintro ⟨l, hl, hF⟩
  obtain ⟨x, hx, -⟩ := h
  simp only [Graph.loc?, hl, Option.bind_some] at hx
  cases l <;> simp_all [Lab.isF, Lab.loc?]

omit [ModeClass Md] in
/-- Two events that do not access one location are `nloc`-related. -/
theorem nloc_of [DecidableEq X] {a b : Eid} (ha : G.mem a) (hb : G.mem b) (h : ¬ G.sameLoc a b) :
    (nloc : RE Md X V O).den G a b := by
  obtain ⟨la, hla⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨lb, hlb⟩ := Option.isSome_iff_exists.mp hb
  refine ⟨la, lb, hla, hlb, ?_⟩
  cases hl : locB la lb
  · simp [hl]
  · obtain ⟨x, h1, h2⟩ := locB_iff.mp hl
    exact absurd ⟨x, by simp [Graph.loc?, hla, h1], by simp [Graph.loc?, hlb, h2]⟩ h

omit [ModeClass Md] in
/-- An access to an ordered location and one to another location are `nloc`-related, both ways. -/
theorem nloc_of_ord [DecidableEq X] {a b : Eid} (ha : G.mem a) (hb : G.mem b)
    (hoa : ¬ G.OrdAcc ord a) (hob : G.OrdAcc ord b) :
    (nloc : RE Md X V O).den G a b ∧ (nloc : RE Md X V O).den G b a :=
  ⟨nloc_of ha hb fun hl => hoa (hob.of_sameLoc (sameLoc_symm hl)),
    nloc_of hb ha fun hl => hoa (hob.of_sameLoc hl)⟩

namespace LockModes
variable (h : G.LockModes ord gate)
include h

/-- An event whose mode passes a synchronising test is SC or an access to an ordered location. -/
theorem sc_or_ord {p : Md → Bool} (hp : ∀ m, p m = true → ModeClass.syncs m = true) {e : Eid}
    (he : G.has (Lab.md p) e) : G.IsSc e ∨ G.OrdAcc ord e := by
  obtain ⟨l, hl, hm⟩ := he
  exact (h.sync e l hl (Lab.md_mono hp l hm)).imp (fun hs => ⟨l, hl, hs⟩) id

/-- An atomic access to another location than the ordered ones is SC. -/
theorem isSc_of_atomic {e : Eid} (he : G.IsAtomic e) (ho : ¬ G.OrdAcc ord e) : G.IsSc e :=
  (h.sc_or_ord (fun m hm => by simp [ModeClass.syncs, hm]) he).resolve_right ho

/-- A releasing event is SC or an access to an ordered location. -/
theorem sc_or_ord_rel {e : Eid} (he : G.has (Lab.md ModeClass.rel) e) :
    G.IsSc e ∨ G.OrdAcc ord e :=
  h.sc_or_ord (fun m hm => by simp [ModeClass.syncs, hm]) he

/-- An acquiring event is SC or an access to an ordered location. -/
theorem sc_or_ord_acq {e : Eid} (he : G.has (Lab.md ModeClass.acq) e) :
    G.IsSc e ∨ G.OrdAcc ord e :=
  h.sc_or_ord (fun m hm => by simp [ModeClass.syncs, hm]) he

/-- A write is never a gate read. -/
theorem keep_of_isW {e : Eid} (he : G.isW e) : ¬ gate e := fun hg => (h.gate e hg).2.1 he

end LockModes

/-- **The fragment of `FVM.Libraries.Memory.Binding.DRF.Graph` is the case with no ordered
location**: every synchronising event is SC, and there is no gate read. -/
theorem ScSync.lockSync (h : G.ScSync) : G.LockSync (fun _ => false) (fun _ => False) where
  sync e l hl hs := .inl (h.sc e l hl hs)
  gate _ h := h.elim
  nap := h.nap

/-- **The general fragment of `FVM.Libraries.Memory.Binding.DRF.Graph` is the case with no ordered
location**: every synchronising event is SC, and there is no gate read. -/
theorem ScModes.lockModes (h : G.ScModes) : G.LockModes (fun _ => false) (fun _ => False) where
  sync e l hl hs := .inl (h e l hl hs)
  gate _ h := h.elim

/-- With no ordered location, the order holds. -/
theorem ordFree_none (rs : RE Md X V O) : G.OrdFree rs (fun _ => false) (fun _ => False) :=
  fun _ _ _ _ _ ho => by obtain ⟨_, _, h⟩ := ho; cases h

/-- The order of the ordered locations orders their atomic accesses. -/
theorem OrdFree.atomic {rs : RE Md X V O} {ord : X → Bool} {gate : Eid → Prop}
    (h : G.OrdFree rs ord gate) : G.OrdFreeAtomic rs ord gate :=
  fun a b hne hl hw ho ka kb _ _ => h a b hne hl hw ho ka kb

/-- **With race freedom, the order of the atomic accesses is the order**: a pair with a plain
access, unordered, would be a data race. -/
theorem OrdFreeAtomic.ordFree {rs : RE Md X V O} {ord : X → Bool} {gate : Eid → Prop}
    (h : G.OrdFreeAtomic rs ord gate) (hfree : G.RaceFree rs) : G.OrdFree rs ord gate := by
  intro a b hne hl hw ho ka kb
  by_cases hat : G.IsAtomic a ∧ G.IsAtomic b
  · exact h a b hne hl hw ho ka kb hat.1 hat.2
  · refine Classical.byContradiction fun hn => hfree ⟨a, b, hne, hl, hw, hat, ?_, ?_⟩
    · exact fun hab => hn (.inl hab)
    · exact fun hba => hn (.inr hba)

omit [ModeClass Md] in
/-- SC on every event is SC-consistency. -/
theorem ScOn.cons {src : Sourceless} {keep : Eid → Prop} (h : G.ScOn src keep)
    (hk : ∀ e, keep e) : (SC.cat : Cat Md X V O).cons src G := by
  refine ⟨h.1, h.2.1, fun ax hm => ?_⟩
  simp only [SC.cat, List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact Acyclic.mono (fun a b hab => ⟨hk a, hk b, hab⟩) h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2

end Graph

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type} [ModeClass Md] {G : Graph Md X V O} {rs : RE Md X V O}

/-! ## Release sequences made of updates -/

/-- A chain of updates, each reading from the previous write, is a path of reads-from edges into
writes. -/
theorem updChain_path {a b : Eid} (h : (star (seq rfS (filt Lab.isU)) : RE Md X V O).den G a b) :
    a = b ∨ Rel.plus (fun x y => G.po x y ∨ (G.rf y = some x ∧ G.isW y)) a b := by
  rcases h with h | h
  · exact .inl (den_id.mp h).1
  · refine .inr (transGen_mono (fun _ _ ⟨d, h1, h2⟩ => ?_) h)
    obtain ⟨rfl, l, hl, hU⟩ := den_filt.mp h2
    exact .inr ⟨h1.1, l, hl, by cases l <;> simp_all [Lab.isU, Lab.isW]⟩

/-- The C++20 release sequence has what DRF-SC with locks needs. -/
theorem rs20_lock : RsLock (RC11.rs20 : RE Md X V O) :=
  { rs20_ok with
    upd := fun _ _ _ ⟨_, h1, h2⟩ => by
      obtain ⟨rfl, -⟩ := den_filt.mp h1
      exact updChain_path h2 }

/-- The C++11 release sequence has what DRF-SC with locks needs. -/
theorem rs11_lock [DecidableEq X] : RsLock (RC11.rs11 : RE Md X V O) :=
  { rs11_ok with
    upd := fun G a b ⟨c1, h1, c2, h2, c3, h3, h4⟩ => by
      obtain ⟨rfl, -⟩ := den_filt.mp h1
      obtain ⟨rfl, -⟩ := den_filt.mp h3
      refine star_trans ?_ (updChain_path h4)
      rcases h2 with h2 | ⟨h2, -⟩
      · exact .inl (den_id.mp h2).1
      · exact .inr (.single (.inl (sb_po (den_sb ▸ h2)))) }

/-! ## Communication between kept events is ordered -/

section Comm
variable [ScLaws Md] [DecidableEq X] {src : Sourceless} {ord : X → Bool} {gate : Eid → Prop}

omit [ScLaws Md] in
/-- **At an ordered location, extended coherence between two kept accesses, one a write, is
happens-before**: the order relates them, and coherence (`irrefl (hb ; eco?)`) rules out the
backward direction. -/
theorem hb_of_ord (hc : (Coh.cat rs).cons src G) (hord : G.OrdFree rs ord gate) {a b : Eid}
    (hne : a ≠ b) (hl : G.sameLoc a b) (hw : G.isW a ∨ G.isW b) (ho : G.OrdAcc ord a)
    (ka : ¬ gate a) (kb : ¬ gate b) (heco : (eco : RE Md X V O).den G a b) :
    (RC11.hb rs).den G a b :=
  (hord a b hne hl hw ho ka kb).resolve_right fun hba => Coh.irrefl_hb_eco hc b ⟨a, hba, .inr heco⟩

/-- **Reads-from into a kept event is happens-before** in a race-free coherence-only consistent
graph of the general fragment of locks whose ordered locations are ordered and no reads-from edge
of which is an apart race (K, `rf_sub_hbA_coh`, with locks). -/
theorem rf_hb_lock (hrs : RsOk rs) (hG : G.Wf) (hc : (Coh.cat rs).cons src G)
    (hsync : G.LockModes ord gate) (hord : G.OrdFree rs ord gate) (hfree : G.RaceFree rs)
    (hrfa : G.RfApartFree rs) {w r : Eid} (hrf : G.rf r = some w) (kr : ¬ gate r) :
    (RC11.hb rs).den G w r := by
  obtain ⟨hr, hw, hl⟩ := hG.rf_dom r w hrf
  have hne : w ≠ r := by
    rintro rfl
    exact Coh.rf_irrefl hG hc w hrf
  have hrw : ¬ (RC11.hb rs).den G r w :=
    fun hrw => Coh.irrefl_hb_eco hc r ⟨w, hrw, .inr (.single (.inl hrf))⟩
  by_cases ho : G.OrdAcc ord r
  · exact hb_of_ord hc hord hne (sameLoc_symm hl) (.inl hw) (ho.of_sameLoc hl)
      (hsync.keep_of_isW hw) kr (.single (.inl hrf))
  have how : ¬ G.OrdAcc ord w := fun h => ho (h.of_sameLoc (sameLoc_symm hl))
  by_cases hat : G.IsAtomic w ∧ G.IsAtomic r
  · have ⟨lw, hlw, hsw⟩ := hsync.isSc_of_atomic hat.1 how
    have ⟨lr, hlr, hsr⟩ := hsync.isSc_of_atomic hat.2 ho
    have hw0 := hw
    obtain ⟨_, hlw', hW⟩ := hw
    obtain ⟨_, hlr', hR⟩ := hr
    rw [hlw] at hlw'; cases hlw'
    rw [hlr] at hlr'; cases hlr'
    cases hap : lw.apart lr
    · exact .single (.inr (RC11.sw_of_rf (hrs.refl G w lw hlw
        (by simp [hW, Lab.md_mono (fun m => ScLaws.sc_atomic m) lw hsw])) hlw
        (Lab.md_mono (fun m => ScLaws.sc_rel m) lw hsw) hlr
        (by simp [hR, Lab.md_mono (fun m => ScLaws.sc_atomic m) lr hsr])
        (Lab.md_mono (fun m => ScLaws.sc_acq m) lr hsr) hrf hap))
    · exact Classical.byContradiction fun hnot => hrfa w r hrf
        ⟨hne, sameLoc_symm hl, .inl hw0, ⟨lw, lr, hlw, hlr, hap⟩, hnot, hrw⟩
  · refine Classical.byContradiction fun hnot => hfree ?_
    exact ⟨w, r, hne, sameLoc_symm hl, .inl hw, hat, hnot, hrw⟩

omit [ScLaws Md] in
/-- **A coherence-ordered pair of kept accesses is a pair of cut points or happens-before
ordered**: at an ordered location by the order; elsewhere both are atomic, hence SC, or they
would race. -/
theorem lock_sc_or_hb (hc : (Coh.cat rs).cons src G) (hsync : G.LockModes ord gate)
    (hord : G.OrdFree rs ord gate) (hfree : G.RaceFree rs) {a b : Eid} (hne : a ≠ b)
    (hl : G.sameLoc a b) (hw : G.isW a ∨ G.isW b) (ka : ¬ gate a) (kb : ¬ gate b)
    (heco : (eco : RE Md X V O).den G a b) :
    (G.Cut ord a ∧ G.Cut ord b) ∨ (RC11.hb rs).den G a b := by
  by_cases ho : G.OrdAcc ord a
  · exact .inr (hb_of_ord hc hord hne hl hw ho ka kb heco)
  · rcases atomic_or_hb hc hfree hne hl hw heco with ⟨ha, hb⟩ | h
    · have hob : ¬ G.OrdAcc ord b := fun h => ho (h.of_sameLoc (sameLoc_symm hl))
      exact .inl ⟨⟨hsync.isSc_of_atomic ha ho, ho⟩, ⟨hsync.isSc_of_atomic hb hob, hob⟩⟩
    · exact .inr h

/-- A release sequence ends at a write that its head is or happens before, in the fragment. -/
theorem rs_hb_lock (hrs : RsLock rs) (hG : G.Wf) (hc : (Coh.cat rs).cons src G)
    (hsync : G.LockModes ord gate) (hord : G.OrdFree rs ord gate) (hfree : G.RaceFree rs)
    (hrfa : G.RfApartFree rs) {c w : Eid} (h : rs.den G c w) : c = w ∨ (RC11.hb rs).den G c w :=
  (hrs.upd G c w h).imp id fun h => transGen_flatten (transGen_mono (fun _ _ h => h.elim
    (fun h => .single (.inl (den_po ▸ h)))
    fun ⟨hrf, hW⟩ => rf_hb_lock hrs.toRsOk hG hc hsync hord hfree hrfa hrf
      (hsync.keep_of_isW hW)) h)

end Comm

/-! ## Happens-before between SC events is a partial-SC path -/

section Psc
variable [DecidableEq X] {ord : X → Bool} {gate : Eid → Prop}

/-- **A synchronisation edge between two SC events is a partial-SC edge**, given its parts: the
release sequence from `c` to `w` within happens-before, and `w`'s reader `r` after it. -/
theorem psc_of_parts (hrs : RsOk rs) (hG : G.Wf) {a b c w r : Eid}
    (hhb : (RC11.hb rs).den G a b) (hpre : c = a ∨ (G.has Lab.isF a ∧ G.sb a c))
    (hcw : rs.den G c w) (hcw' : c = w ∨ (RC11.hb rs).den G c w) (hrf : G.rf r = some w)
    (hwr : (RC11.hb rs).den G w r) (hpost : b = r ∨ (G.sb r b ∧ G.has Lab.isF b))
    (hsa : G.IsSc a) (hsb : G.IsSc b) : (RC11.psc rs).den G a b := by
  have hlcr : G.sameLoc c r := sameLoc_trans (hrs.loc G hG c w hcw)
    (sameLoc_symm (hG.rf_dom r w hrf).2.2)
  have hcr : (RC11.hb rs).den G c r := star_plus hcw' hwr
  have hlwr : G.sameLoc w r := sameLoc_symm (hG.rf_dom r w hrf).2.2
  rcases hpre with hca | ⟨hFa, hsbac⟩ <;> rcases hpost with hbr | ⟨hsbrb, hFb⟩
  · subst hca hbr
    exact psc_of_scb hsa hsb (.inr (.inr (.inl ⟨hhb, den_loc.mpr hlcr⟩)))
  · subst hca
    exact .inl ⟨_, .inl (den_filt.mpr ⟨rfl, hsa⟩), _, .inr (.inr (.inl ⟨hcr, den_loc.mpr hlcr⟩)),
      .inr ⟨_, .inr (RC11.po_sub_hb rs _ _ (sb_po hsbrb)), den_filt.mpr ⟨rfl, fsc_of hFb hsb⟩⟩⟩
  · subst hbr
    have haw : (RC11.hb rs).den G a w := plus_star (RC11.po_sub_hb rs _ _ (sb_po hsbac)) hcw'
    exact .inl ⟨_, .inr ⟨_, den_filt.mpr ⟨rfl, fsc_of hFa hsa⟩, .inr haw⟩, _,
      .inr (.inr (.inl ⟨hwr, den_loc.mpr hlwr⟩)), .inl (den_filt.mpr ⟨rfl, hsb⟩)⟩
  · exact .inr ⟨a, den_filt.mpr ⟨rfl, fsc_of hFa hsa⟩, b, .inl hhb,
      den_filt.mpr ⟨rfl, fsc_of hFb hsb⟩⟩

/-- **A synchronisation edge between two cut points whose reader accesses an ordered location is a
partial-SC edge**: both ends are then SC fences (`[Fsc] ; hb ; [Fsc]`), since an access at either
end would be at the reader's location. -/
theorem sw_cut_ord (hrs : RsOk rs) (hG : G.Wf) {a b : Eid} (h : (RC11.sw rs).den G a b)
    (ha : G.Cut ord a) (hb : G.Cut ord b) {c w r : Eid}
    (hpre : c = a ∨ (G.has Lab.isF a ∧ G.sb a c)) (hcw : rs.den G c w) (hrf : G.rf r = some w)
    (hpost : b = r ∨ (G.sb r b ∧ G.has Lab.isF b)) (ho : G.OrdAcc ord r) :
    (RC11.psc rs).den G a b := by
  have hlr : G.sameLoc c r :=
    sameLoc_trans (hrs.loc G hG c w hcw) (sameLoc_symm (hG.rf_dom r w hrf).2.2)
  have hFa : G.has Lab.isF a := hpre.elim
    (fun e => (ha.2 (e ▸ ho.of_sameLoc (sameLoc_symm hlr))).elim) And.left
  have hFb : G.has Lab.isF b := hpost.elim (fun e => (hb.2 (e ▸ ho)).elim) And.right
  exact .inr ⟨a, den_filt.mpr ⟨rfl, fsc_of hFa ha.1⟩, b, .inl (.single (.inr h)),
    den_filt.mpr ⟨rfl, fsc_of hFb hb.1⟩⟩

/-- **A synchronisation edge between two cut points is a partial-SC edge** in a race-free graph of
the fragment whose ordered locations are ordered: at an ordered location both ends are fences
(`sw_cut_ord`); elsewhere the release sequence and the read are happens-before
(`psc_of_parts`). -/
theorem sw_cut_psc_free [ScLaws Md] {src : Sourceless} (hrs : RsLock rs) (hG : G.Wf)
    (hc : (Coh.cat rs).cons src G) (hsync : G.LockModes ord gate) (hord : G.OrdFree rs ord gate)
    (hfree : G.RaceFree rs) (hrfa : G.RfApartFree rs) {a b : Eid} (h : (RC11.sw rs).den G a b)
    (ha : G.Cut ord a) (hb : G.Cut ord b) : (RC11.psc rs).den G a b := by
  obtain ⟨cs, w, r, hpre, hcw, hrfS, -, hpost, -, -⟩ := sw_parts h
  have hrf : G.rf r = some w := hrfS.1
  by_cases ho : G.OrdAcc ord r
  · exact sw_cut_ord hrs.toRsOk hG h ha hb hpre hcw hrf hpost ho
  · have hwr := rf_hb_lock hrs.toRsOk hG hc hsync hord hfree hrfa hrf
      fun hg => ho (hsync.gate r hg).2.2
    exact psc_of_parts hrs.toRsOk hG (.single (.inr h)) hpre hcw
      (rs_hb_lock hrs hG hc hsync hord hfree hrfa hcw) hrf hwr hpost ha.1 hb.1

/-- **A pending stretch of happens-before** from the cut point `c` to `x`, of one of the shapes
that close into a partial-SC edge once `x` is a cut point (`Pend.close`):
* `c` itself, or program order from `c`;
* `c` an SC fence, or program order from `c` to an access `y` to an ordered location, then
  happens-before from `y` to `x`, an access to an ordered location or an SC fence;
* the same start, happens-before (or nothing) from `y` to an access `z` to an ordered location,
  then program order from `z` to `x`. -/
def Pend (ord : X → Bool) (rs : RE Md X V O) (G : Graph Md X V O) (c x : Eid) : Prop :=
  c = x ∨ G.po c x ∨
    (∃ y, ((c = y ∧ G.has Lab.isF c) ∨ (G.po c y ∧ G.OrdAcc ord y)) ∧
      (RC11.hb rs).den G y x ∧ (G.OrdAcc ord x ∨ (G.has Lab.isF x ∧ G.IsSc x))) ∨
    (∃ y z, ((c = y ∧ G.has Lab.isF c) ∨ (G.po c y ∧ G.OrdAcc ord y)) ∧
      (y = z ∨ (RC11.hb rs).den G y z) ∧ G.OrdAcc ord z ∧ G.po z x)

/-- **A pending stretch between two cut points is a partial-SC edge**: program order (`po`); a
fence at both ends (`[Fsc] ; hb ; [Fsc]`); program order from `c` to an access, then
happens-before to a fence (`[Esc] ; po ; hb? ; [Fsc]`); a fence, then happens-before to an access,
then program order (`[Fsc] ; hb? ; po ; [Esc]`); or program order to an access to an ordered
location, happens-before, program order from one (`sb|≠loc ; hb ; sb|≠loc`, since `c` and `x`
access no ordered location). -/
theorem Pend.close {c x : Eid} (hsc : G.Cut ord c) (hsx : G.Cut ord x)
    (h : Pend ord rs G c x) : c = x ∨ (RC11.psc rs).den G c x := by
  obtain ⟨hsc, hnc⟩ := hsc
  obtain ⟨hsx, hnx⟩ := hsx
  have hmc : G.mem c := mem_of_has hsc
  have hmx : G.mem x := mem_of_has hsx
  rcases h with h | h | ⟨y, hcy, hyx, hx⟩ | ⟨y, z, hcy, hyz, hz, hzx⟩
  · exact .inl h
  · exact .inr (psc_of_po hsc hsx h)
  · have hFx : G.has Lab.isF x := (hx.resolve_left hnx).1
    right
    rcases hcy with ⟨rfl, hFc⟩ | ⟨hpo, -⟩
    · exact .inr ⟨c, den_filt.mpr ⟨rfl, fsc_of hFc hsc⟩, x, .inl hyx,
        den_filt.mpr ⟨rfl, fsc_of hFx hsx⟩⟩
    · exact .inl ⟨c, .inl (den_filt.mpr ⟨rfl, hsc⟩), y, .inl (den_po ▸ hpo),
        .inr ⟨x, .inr hyx, den_filt.mpr ⟨rfl, fsc_of hFx hsx⟩⟩⟩
  · right
    have hzx' : (RC11.hb rs).den G z x := RC11.po_sub_hb rs _ _ hzx
    rcases hcy with ⟨rfl, hFc⟩ | ⟨hpo, hy⟩
    · exact .inl ⟨z, .inr ⟨c, den_filt.mpr ⟨rfl, fsc_of hFc hsc⟩,
        hyz.elim (fun e => .inl (den_id.mpr ⟨e, hmc⟩)) .inr⟩, x, .inl (den_po ▸ hzx),
        .inl (den_filt.mpr ⟨rfl, hsx⟩)⟩
    · rcases hyz with rfl | hyz
      · exact psc_of_po hsc hsx (hpo.trans hzx)
      · have hmy : G.mem y := hy.mem
        exact psc_of_scb hsc hsx (.inr (.inl ⟨y, ⟨den_po ▸ hpo, (nloc_of_ord hmc hmy hnc hy).1⟩,
          z, hyz, ⟨den_po ▸ hzx, (nloc_of_ord hmx hz.mem hnx hz).2⟩⟩))

/-- **A step of happens-before keeps a pending stretch**, after closing it into a partial-SC edge
when the step is a synchronisation between cut points. A synchronisation edge that starts at an
event that is not a cut point starts at an ordered access (the fragment), so its release sequence
and its reader are at an ordered location, and the stretch goes on through it; one that starts at
a cut point `c` (the stretch is empty) is a partial-SC edge when its location is not ordered
(`psc_of_parts`), and starts a stretch at the fence `c` otherwise. -/
theorem Pend.step (hrs : RsOk rs) (hG : G.Wf) (hsync : G.LockModes ord gate)
    (hcut : ∀ a b, (RC11.sw rs).den G a b → G.Cut ord a → G.Cut ord b → (RC11.psc rs).den G a b)
    {c x x' : Eid} (hsc : G.Cut ord c) (h : Pend ord rs G c x)
    (hx : c = x ∨ ¬ G.Cut ord x) (hstep : Rel.union (RE.po.den G) ((RC11.sw rs).den G) x x') :
    ∃ c', G.Cut ord c' ∧ (c = c' ∨ (RC11.psc rs).den G c c') ∧ Pend ord rs G c' x' := by
  rcases hstep with hpo | hsw
  · -- program order
    have hpo : G.po x x' := den_po ▸ hpo
    refine ⟨c, hsc, .inl rfl, ?_⟩
    rcases hx with rfl | hnx
    · exact .inr (.inl hpo)
    rcases h with rfl | h | ⟨y, hcy, hyx, hox⟩ | ⟨y, z, hcy, hyz, hz, hzx⟩
    · exact absurd hsc hnx
    · exact .inr (.inl (h.trans hpo))
    · exact .inr (.inr (.inr ⟨y, x, hcy, .inr hyx,
        hox.resolve_right fun h => hnx ⟨h.2, fun ho => ho.not_fence h.1⟩, hpo⟩))
    · exact .inr (.inr (.inr ⟨y, z, hcy, hyz, hz, hzx.trans hpo⟩))
  · -- synchronisation
    have hhb : (RC11.hb rs).den G x x' := .single (.inr hsw)
    obtain ⟨cs, w, r, hpre, hcw, hrfS, hR, hpost, hrel, hacq⟩ := sw_parts hsw
    have hrf : G.rf r = some w := hrfS.1
    have hlr : G.sameLoc cs r := sameLoc_trans (hrs.loc G hG cs w hcw)
      (sameLoc_symm (hG.rf_dom r w hrf).2.2)
    have hRa : G.IsAtomic r := let ⟨l, hl, hp⟩ := hR; ⟨l, hl, ((Bool.and_eq_true _ _).mp hp).2⟩
    -- the end of the edge: the reader, or an SC fence after it
    have hend : (G.OrdAcc ord r → G.OrdAcc ord x' ∨ (G.has Lab.isF x' ∧ G.IsSc x')) ∧
        (¬ G.OrdAcc ord r → G.Cut ord x') := by
      rcases hpost with rfl | ⟨-, hF⟩
      · exact ⟨.inl, fun ho => ⟨hsync.isSc_of_atomic hRa ho, ho⟩⟩
      · have hs := (hsync.sc_or_ord_acq hacq).resolve_right fun h => h.not_fence hF
        exact ⟨fun _ => .inr ⟨hF, hs⟩, fun _ => ⟨hs, fun h => h.not_fence hF⟩⟩
    rcases hx with rfl | hnx
    · -- the stretch is empty: `x = c` is a cut point
      by_cases ho : G.OrdAcc ord r
      · have hFc : G.has Lab.isF c := hpre.elim (fun e => absurd ((e ▸ ho.of_sameLoc
          (sameLoc_symm hlr))) hsc.2) And.left
        exact ⟨c, hsc, .inl rfl, .inr (.inr (.inl ⟨c, .inl ⟨rfl, hFc⟩, hhb, hend.1 ho⟩))⟩
      · exact ⟨x', hend.2 ho, .inr (hcut _ _ hsw hsc (hend.2 ho)), .inl rfl⟩
    · -- `x` is not a cut point, so it is an ordered access, the head of the release sequence
      have hox : G.OrdAcc ord x := (hsync.sc_or_ord_rel hrel).elim
        (fun hs => Classical.byContradiction fun ho => hnx ⟨hs, ho⟩) id
      have hcs : cs = x := hpre.resolve_right fun h => hox.not_fence h.1
      subst hcs
      have hor : G.OrdAcc ord r := hox.of_sameLoc hlr
      have hx' := hend.1 hor
      refine ⟨c, hsc, .inl rfl, .inr (.inr (.inl ?_))⟩
      rcases h with rfl | h | ⟨y, hcy, hyx, -⟩ | ⟨y, z, hcy, hyz, -, hzx⟩
      · exact absurd hsc hnx
      · exact ⟨cs, .inr ⟨h, hox⟩, hhb, hx'⟩
      · exact ⟨y, hcy, hyx.trans hhb, hx'⟩
      · exact ⟨y, hcy, (star_plus hyz (RC11.po_sub_hb rs _ _ hzx)).trans hhb, hx'⟩

/-- **Happens-before between cut points is a partial-SC path** (or a loop), in a graph of the
fragment of locks whose synchronisation edges between cut points are partial-SC edges (`hcut`).
Along a happens-before path, the stretch since the last cut point reached is pending (`Pend`); a
step keeps it (`Pend.step`), and at each cut point it closes into a partial-SC edge
(`Pend.close`). -/
theorem psc_of_hb_cut (hrs : RsOk rs) (hG : G.Wf) (hsync : G.LockModes ord gate)
    (hcut : ∀ a b, (RC11.sw rs).den G a b → G.Cut ord a → G.Cut ord b → (RC11.psc rs).den G a b)
    {a b : Eid} (ha : G.Cut ord a) (hb : G.Cut ord b)
    (h : (RC11.hb rs).den G a b) : a = b ∨ Rel.plus ((RC11.psc rs).den G) a b := by
  have norm : ∀ c x, G.Cut ord c → (a = c ∨ Rel.plus ((RC11.psc rs).den G) a c) →
      Pend ord rs G c x → ∃ c', G.Cut ord c' ∧ (a = c' ∨ Rel.plus ((RC11.psc rs).den G) a c') ∧
        Pend ord rs G c' x ∧ (c' = x ∨ ¬ G.Cut ord x) := by
    intro c x hc' hac hp
    by_cases hx : G.Cut ord x
    · rcases Pend.close hc' hx hp with rfl | h
      · exact ⟨c, hc', hac, hp, .inl rfl⟩
      · exact ⟨x, hx, .inr (star_plus hac (.single h)), .inl rfl, .inl rfl⟩
    · exact ⟨c, hc', hac, hp, .inr hx⟩
  have key : ∀ x, Relation.TransGen (Rel.union (RE.po.den G) ((RC11.sw rs).den G)) a x →
      ∃ c, G.Cut ord c ∧ (a = c ∨ Rel.plus ((RC11.psc rs).den G) a c) ∧ Pend ord rs G c x ∧
        (c = x ∨ ¬ G.Cut ord x) := by
    intro x hx
    induction hx with
    | single h1 =>
      obtain ⟨c', hc', hcc', hp⟩ := Pend.step hrs hG hsync hcut ha (.inl rfl) (.inl rfl) h1
      exact norm c' _ hc' (hcc'.imp id .single) hp
    | tail _ h2 ih =>
      obtain ⟨c, hc', hac, hp, hx⟩ := ih
      obtain ⟨c', hc'', hcc', hp'⟩ := Pend.step hrs hG hsync hcut hc' hp hx h2
      exact norm c' _ hc'' (hcc'.elim (fun e => e ▸ hac) fun h => .inr (star_plus hac (.single h)))
        hp'
  obtain ⟨c, -, hac, -, hcb⟩ := key b h
  rcases hcb with rfl | hcb
  · exact hac
  · exact absurd hb hcb

/-- **Happens-before between cut points is a partial-SC path** (or a loop), in a race-free graph of
the fragment of locks whose ordered locations are ordered (`psc_of_hb_cut`, `sw_cut_psc_free`). -/
theorem psc_of_hb_lock [ScLaws Md] {src : Sourceless} (hrs : RsLock rs) (hG : G.Wf)
    (hc : (Coh.cat rs).cons src G) (hsync : G.LockModes ord gate) (hord : G.OrdFree rs ord gate)
    (hfree : G.RaceFree rs) (hrfa : G.RfApartFree rs) {a b : Eid} (ha : G.Cut ord a)
    (hb : G.Cut ord b) (h : (RC11.hb rs).den G a b) : a = b ∨ Rel.plus ((RC11.psc rs).den G) a b :=
  psc_of_hb_cut hrs.toRsOk hG hsync (fun _ _ h ha hb => sw_cut_psc_free hrs hG hc hsync hord hfree
    hrfa h ha hb) ha hb h

end Psc

/-! ## DRF-SC with locks -/

section Main
variable [ScLaws Md] [DecidableEq X] {src : Sourceless} {ord : X → Bool} {gate : Eid → Prop}

/-- **DRF-SC with locks, on one graph, in the general fragment**: a race-free coherence-only
consistent graph (RC11's, `Coh.of_rc11`) in the general fragment of locks, whose ordered locations
are ordered and no reads-from edge of which is an apart race, is SC-consistent once its gate reads
are removed. -/
theorem drf_sc_lockA (hrs : RsLock rs) (hG : G.Wf) (hc : (Coh.cat rs).cons src G)
    (hsync : G.LockModes ord gate) (hord : G.OrdFree rs ord gate) (hfree : G.RaceFree rs)
    (hrfa : G.RfApartFree rs) : G.ScOn src (fun e => ¬ gate e) := by
  have hpsc : Acyclic ((RC11.psc rs).den G) :=
    hc.2.2 (.acyclic (RC11.psc rs)) (by simp [Coh.cat, RC11.cohAxs])
  have hirr := hb_irrefl_coh hrs.back hG hc
  have hpscHb := fun {a b} => psc_of_hb_lock (a := a) (b := b) hrs hG hc hsync hord hfree hrfa
  -- happens-before, or a `psc` path between cut points with happens-before (or nothing) at both
  -- ends
  let U : Rel := fun a b => (RC11.hb rs).den G a b ∨ ∃ s t, G.Cut ord s ∧ G.Cut ord t ∧
    (s = a ∨ (RC11.hb rs).den G a s) ∧ Rel.plus ((RC11.psc rs).den G) s t ∧
    (t = b ∨ (RC11.hb rs).den G t b)
  have hstar : ∀ {a b c}, (a = b ∨ (RC11.hb rs).den G a b) → (b = c ∨ (RC11.hb rs).den G b c) →
      a = c ∨ (RC11.hb rs).den G a c := fun h1 h2 => star_trans h1 h2
  have mid : ∀ {t s}, G.Cut ord s → G.Cut ord t → Rel.plus ((RC11.psc rs).den G) s t →
      (t = s ∨ (RC11.hb rs).den G t s) → Rel.plus ((RC11.psc rs).den G) s s := fun cs ct hst h =>
    plus_star hst (h.elim .inl (hpscHb ct cs))
  have htrans : ∀ a b c, U a b → U b c → U a c := by
    rintro a b c (hab | ⟨s, t, cs, ct, hs, hst, ht⟩) (hbc | ⟨s', t', cs', ct', hs', hst', ht'⟩)
    · exact .inl (Relation.TransGen.trans hab hbc)
    · exact .inr ⟨s', t', cs', ct', .inr (plus_star hab (hs'.imp Eq.symm id)), hst', ht'⟩
    · exact .inr ⟨s, t, cs, ct, hs, hst, .inr (star_plus ht hbc)⟩
    · have hts : t = s' ∨ (RC11.hb rs).den G t s' := hstar ht (hs'.imp Eq.symm id)
      have hts' : t = s' ∨ Rel.plus ((RC11.psc rs).den G) t s' :=
        hts.elim .inl (hpscHb ct cs')
      exact .inr ⟨s, t', cs, ct', hs, (plus_star hst hts').trans hst', ht'⟩
  have hirrU : ∀ a, ¬ U a a := by
    rintro a (h | ⟨s, t, cs, ct, hs, hst, ht⟩)
    · exact hirr a h
    · exact hpsc s (mid cs ct hst (hstar ht (hs.imp Eq.symm id)))
  have hsub : ∀ a b, ¬ gate a → ¬ gate b → (SC.ord : RE Md X V O).den G a b → U a b := by
    intro a b ka kb h
    rcases h with h | h | h | h
    · exact .inl (RC11.po_sub_hb rs _ _ (den_po ▸ h))
    · exact .inl (rf_hb_lock hrs.toRsOk hG hc hsync hord hfree hrfa h kb)
    all_goals
      have hf : a ≠ b ∧ G.sameLoc a b ∧ G.isW b := by
        first
          | exact ⟨fun e => hG.co_irrefl a (e ▸ h), (hG.co_dom a b h).2.2, (hG.co_dom a b h).2.1⟩
          | exact frAll_facts hG h
      have hscb : (RC11.scb rs).den G a b ∧ (eco : RE Md X V O).den G a b := by
        first
          | exact ⟨.inr (.inr (.inr (.inl h))), .single (.inr (.inl h))⟩
          | exact ⟨.inr (.inr (.inr (.inr h))), .single (.inr (.inr h))⟩
      rcases lock_sc_or_hb hc hsync hord hfree hf.1 hf.2.1 (.inr hf.2.2) ka kb hscb.2 with
        ⟨ha, hb⟩ | hab
      · exact .inr ⟨a, b, ha, hb, .inl rfl, .single (psc_of_scb ha.1 hb.1 hscb.1), .inl rfl⟩
      · exact .inl hab
  refine ⟨hc.1, hc.2.1, fun a ha => ?_,
    hc.2.2 (.irrefl atomicity) (by simp [Coh.cat, RC11.cohAxs]),
    hc.2.2 Cat.causalAx (by simp [Coh.cat])⟩
  have hU : ∀ x y, Relation.TransGen (fun a b => ¬ gate a ∧ ¬ gate b ∧
      (SC.ord : RE Md X V O).den G a b) x y → U x y := by
    intro x y h
    induction h with
    | single h1 => exact hsub _ _ h1.1 h1.2.1 h1.2.2
    | tail _ h2 ih => exact htrans _ _ _ ih (hsub _ _ h2.1 h2.2.1 h2.2.2)
  exact hirrU a (hU a a ha)

/-- **DRF-SC with locks, on one graph**: a race-free RC11-consistent graph in the fragment of
locks, whose ordered locations are ordered, is SC-consistent once its gate reads are removed
(`drf_sc_lockA`; with no two atomic accesses to one location apart, no reads-from edge is an apart
race). -/
theorem drf_sc_lock (hrs : RsLock rs) (hG : G.Wf) (hc : (RC11.cat rs).cons src G)
    (hsync : G.LockSync ord gate) (hord : G.OrdFree rs ord gate) (hfree : G.RaceFree rs) :
    G.ScOn src (fun e => ¬ gate e) :=
  drf_sc_lockA hrs hG (Coh.of_rc11 hc) hsync.toLockModes hord hfree (hfree.rfApartFree hsync.nap)

/-- **DRF-SC with locks and no gate read, in the general fragment**: the graph is
SC-consistent. -/
theorem drf_sc_lock_nogateA (hrs : RsLock rs) (hG : G.Wf) (hc : (RC11.cat rs).cons src G)
    (hsync : G.LockModes ord gate) (hord : G.OrdFree rs ord gate) (hfree : G.RaceFree rs)
    (hrfa : G.RfApartFree rs) (hng : ∀ e, ¬ gate e) : (SC.cat : Cat Md X V O).cons src G :=
  (drf_sc_lockA hrs hG (Coh.of_rc11 hc) hsync hord hfree hrfa).cons hng

/-- **DRF-SC with locks and no gate read**: the graph is SC-consistent. -/
theorem drf_sc_lock_nogate (hrs : RsLock rs) (hG : G.Wf) (hc : (RC11.cat rs).cons src G)
    (hsync : G.LockSync ord gate) (hord : G.OrdFree rs ord gate) (hfree : G.RaceFree rs)
    (hng : ∀ e, ¬ gate e) : (SC.cat : Cat Md X V O).cons src G :=
  (drf_sc_lock hrs hG hc hsync hord hfree).cons hng

end Main

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type} [ModeClass Md] {G : Graph Md X V O} {rs : RE Md X V O}

/-! ## Removing the gate reads: an SC execution of the program -/

namespace Graph

/-- **`G'` is `G` with the events outside `keep` removed**, its events renamed by `f`: every event
of `G'` is a kept event of `G`, one only; kept events keep their labels and their sources; `G'` has
no program order, coherence or causal edge between kept events that `G` lacks. It may lack some of
`G`'s program order (`f` may move kept events of one thread to several), not its coherence on a
well-formed `G'`, which orders the writes to each location. A causal edge into every event of a
thread is read off thread names, which `f` may change, so the renaming must not add one. -/
structure Erased (keep : Eid → Prop) (G G' : Graph Md X V O) (f : Eid → Eid) : Prop where
  /-- every event of `G'` is a kept event of `G` -/
  onto : ∀ e', G'.mem e' → ∃ e, keep e ∧ G.mem e ∧ f e = e'
  /-- two kept events have two names -/
  inj : ∀ a b, keep a → keep b → G.mem a → G.mem b → f a = f b → a = b
  /-- a kept event keeps its label -/
  lab : ∀ e, keep e → G'.lab (f e) = G.lab e
  /-- a kept read keeps its source -/
  rf : ∀ r, keep r → G'.rf (f r) = (G.rf r).map f
  /-- program order between kept events is some of `G`'s -/
  po : ∀ a b, keep a → keep b → G'.po (f a) (f b) → G.po a b
  /-- coherence between kept events is some of `G`'s (all of it, on a well-formed `G'`) -/
  co : ∀ a b, keep a → keep b → G'.co (f a) (f b) → G.co a b
  /-- the causal edges between kept events are some of `G`'s -/
  cau : ∀ a b, keep a → keep b → G'.cau (f a) (f b) → G.cau a b

namespace Erased
variable {keep : Eid → Prop} {G' : Graph Md X V O} {f : Eid → Eid}
  (he : G.Erased keep G' f) (hG : G.Wf) (hkW : ∀ e, G.isW e → keep e)
include he

omit [ModeClass Md] in
theorem has {p : Lab Md X V O → Bool} {e : Eid} (ke : keep e) : G'.has p (f e) ↔ G.has p e := by
  rw [Graph.has, Graph.has, he.lab e ke]

include hG hkW

omit [ModeClass Md] in
/-- A kept read's source in `G'` is the name of its source in `G`, a kept event. -/
theorem src {r w' : Eid} (kr : keep r) (h : G'.rf (f r) = some w') :
    ∃ w, G.rf r = some w ∧ f w = w' ∧ keep w ∧ G.mem w := by
  rw [he.rf r kr] at h
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
  have hW := (hG.rf_dom r w hw).2.1
  exact ⟨w, hw, rfl, hkW w hW, mem_of_has hW⟩

omit [ModeClass Md] in
/-- From-reads between the names of two kept events is from-reads in `G`. -/
theorem frAll [DecidableEq X] {a b : Eid} (ka : keep a) (kb : keep b)
    (h : (RE.frAll : RE Md X V O).den G' (f a) (f b)) : (RE.frAll : RE Md X V O).den G a b := by
  rcases h with ⟨hne, w0', hrf, hco⟩ | ⟨hne, hnone, hr, hW, hl⟩
  · obtain ⟨w, hw, rfl, kw, -⟩ := he.src hG hkW ka hrf
    exact .inl ⟨fun e => hne (e ▸ rfl), w, hw, he.co w b kw kb hco⟩
  · rw [he.rf a ka, Option.map_eq_none_iff] at hnone
    refine .inr ⟨fun e => hne (e ▸ rfl), hnone, (he.has ka).mp hr, (he.has kb).mp hW, ?_⟩
    simpa only [Graph.sameLoc, Graph.loc?, he.lab _ ka, he.lab _ kb] using hl

omit [ModeClass Md] in
/-- An edge of SC's order between the names of two kept events is one in `G`. -/
theorem ord [DecidableEq X] {a b : Eid} (ka : keep a) (kb : keep b) (ma : G.mem a)
    (h : (SC.ord : RE Md X V O).den G' (f a) (f b)) : (SC.ord : RE Md X V O).den G a b := by
  rcases h with h | h | h | h
  · exact .inl (den_po ▸ he.po a b ka kb (den_po ▸ h))
  · obtain ⟨w, hw, hfw, kw, mw⟩ := he.src hG hkW kb h
    exact .inr (.inl (he.inj w a kw ka mw ma hfw ▸ hw))
  · exact .inr (.inr (.inl (he.co a b ka kb h)))
  · exact .inr (.inr (.inr (he.frAll hG hkW ka kb h)))

omit [ModeClass Md] in
/-- An edge of `po ∪ rf ∪ cau` between the names of two kept events is one in `G`. -/
theorem porfc {a b : Eid} (ka : keep a) (kb : keep b) (ma : G.mem a)
    (h : G'.porfc (f a) (f b)) : G.porfc a b := by
  rcases h with (h | h) | h
  · exact .inl (.inl (he.po a b ka kb h))
  · obtain ⟨w, hw, hfw, kw, mw⟩ := he.src hG hkW kb h
    exact .inl (.inr (he.inj w a kw ka mw ma hfw ▸ hw))
  · exact .inr (he.cau a b ka kb h)

end Erased

omit [ModeClass Md] in
/-- **The causal axiom of `G` gives that of `G'`**, when `G'` is `G` with the other events removed
and every write is kept: a cycle of `G'` through a causal edge is one of kept events of `G`. -/
theorem Erased.causalAx {keep : Eid → Prop} {G' : Graph Md X V O} {f : Eid → Eid}
    (hG : G.Wf) (hW' : G'.Wf) (hkW : ∀ e, G.isW e → keep e) (he : G.Erased keep G' f)
    (h : (Cat.causalAx : Ax Md X V O).holds G) : (Cat.causalAx : Ax Md X V O).holds G' := by
  refine causalAx_iff.mpr fun a' b' hab hba => ?_
  obtain ⟨a, ka, ma, rfl⟩ := he.onto a' (mem_of_cau hab).1
  obtain ⟨b, kb, mb, rfl⟩ := he.onto b' (mem_of_cau hab).2
  have key : ∀ y', Relation.TransGen G'.porfc (f b) y' →
      ∃ y, keep y ∧ G.mem y ∧ f y = y' ∧ Relation.TransGen G.porfc b y := by
    intro y' hy
    induction hy with
    | single h1 =>
      obtain ⟨y, ky, my, rfl⟩ := he.onto _ (mem_of_porfc hW' h1).2
      exact ⟨y, ky, my, rfl, .single (he.porfc hG hkW kb ky mb h1)⟩
    | tail _ h2 ih =>
      obtain ⟨y, ky, my, rfl, hp⟩ := ih
      obtain ⟨z, kz, mz, rfl⟩ := he.onto _ (mem_of_porfc hW' h2).2
      exact ⟨z, kz, mz, rfl, .tail hp (he.porfc hG hkW ky kz my h2)⟩
  refine causalAx_iff.mp h a b (he.cau a b ka kb hab) ?_
  rcases hba with hba | hba
  · exact .inl (he.inj b a kb ka mb ma hba)
  · obtain ⟨y, ky, my, hfy, hp⟩ := key _ hba
    exact .inr (he.inj y a ky ka my ma hfy ▸ hp)

omit [ModeClass Md] in
/-- **SC on the kept events of `G` but for the causal axiom makes `G'` SC on every event but for
the axiom**, when `G'` is `G` with the other events removed and every write is kept: a cycle of
`G'` is one of kept events of `G`, and so is a violation of update atomicity. -/
theorem ScOnO.erased [DecidableEq X] {src : Sourceless} {keep : Eid → Prop} {G' : Graph Md X V O}
    {f : Eid → Eid} (h : G.ScOnO src keep) (hG : G.Wf) (hW' : G'.Wf)
    (hkW : ∀ e, G.isW e → keep e) (he : G.Erased keep G' f) :
    G'.ScOnO src (fun _ => True) := by
  have hmem : ∀ x' y', (SC.ord : RE Md X V O).den G' x' y' → G'.mem x' ∧ G'.mem y' := by
    intro x' y' hxy
    rcases hxy with hxy | hxy | hxy | ⟨-, w0, hrf, hco⟩ | ⟨-, -, hr, hw, -⟩
    · exact mem_of_po (den_po ▸ hxy)
    · exact ⟨mem_of_has (hW'.rf_dom _ _ hxy).2.1, mem_of_has (hW'.rf_dom _ _ hxy).1⟩
    · exact ⟨mem_of_has (hW'.co_dom _ _ hxy).1, mem_of_has (hW'.co_dom _ _ hxy).2.1⟩
    · exact ⟨mem_of_has (hW'.rf_dom _ _ hrf).1, mem_of_has (hW'.co_dom _ _ hco).2.1⟩
    · exact ⟨mem_of_has hr, mem_of_has hw⟩
  refine ⟨fun r' w' hrw => ?_, ?_, ?_, ?_⟩
  · obtain ⟨r, kr, -, rfl⟩ := he.onto r' (mem_of_has (hW'.rf_dom _ _ hrw).1)
    obtain ⟨w, hw, rfl, kw, -⟩ := he.src hG hkW kr hrw
    rw [he.lab r kr, he.lab w kw]; exact h.1 r w hw
  · cases src with
    | forbidden =>
      intro r' hr'
      obtain ⟨r, kr, -, rfl⟩ := he.onto r' (mem_of_has hr')
      rw [he.rf r kr]
      simpa using h.2.1 r ((he.has kr).mp hr')
    | anyValue => trivial
  · refine Acyclic.mono (fun _ _ h => h.2.2) fun a' ha' => ?_
    obtain ⟨a, ka, ma, rfl⟩ := he.onto a' (hmem _ _ (transGen_head ha').choose_spec).1
    have key : ∀ y', Relation.TransGen ((SC.ord : RE Md X V O).den G') (f a) y' →
        ∃ y, keep y ∧ G.mem y ∧ f y = y' ∧ Relation.TransGen
          (fun a b => keep a ∧ keep b ∧ (SC.ord : RE Md X V O).den G a b) a y := by
      intro y' hy
      induction hy with
      | single h1 =>
        obtain ⟨y, ky, my, rfl⟩ := he.onto _ (hmem _ _ h1).2
        exact ⟨y, ky, my, rfl, .single ⟨ka, ky, he.ord hG hkW ka ky ma h1⟩⟩
      | tail _ h2 ih =>
        obtain ⟨y, ky, my, rfl, hp⟩ := ih
        obtain ⟨z, kz, mz, rfl⟩ := he.onto _ (hmem _ _ h2).2
        exact ⟨z, kz, mz, rfl, .tail hp ⟨ky, kz, he.ord hG hkW ky kz my h2⟩⟩
    obtain ⟨y, ky, my, hfy, hp⟩ := key _ ha'
    exact h.2.2.1 a (he.inj y a ky ka my ma hfy ▸ hp)
  · rintro u' ⟨_, hU, w', hfr, hco⟩
    obtain ⟨rfl, hU'⟩ := den_filt.mp hU
    obtain ⟨u, ku, -, rfl⟩ := he.onto _ (mem_of_has hU')
    obtain ⟨w, kw, -, rfl⟩ := he.onto _ (mem_of_has (hW'.co_dom _ _ hco).1)
    exact h.2.2.2 u ⟨u, den_filt.mpr ⟨rfl, (he.has ku).mp hU'⟩, w, he.frAll hG hkW ku kw hfr,
      he.co w u kw ku hco⟩

omit [ModeClass Md] in
/-- **SC on the kept events of `G` makes `G'` SC-consistent**, when `G'` is `G` with the other
events removed and every write is kept (`ScOnO.erased`, `Erased.causalAx`). -/
theorem ScOn.erased [DecidableEq X] {src : Sourceless} {keep : Eid → Prop} {G' : Graph Md X V O}
    {f : Eid → Eid} (h : G.ScOn src keep) (hG : G.Wf) (hW' : G'.Wf)
    (hkW : ∀ e, G.isW e → keep e) (he : G.Erased keep G' f) :
    (SC.cat : Cat Md X V O).cons src G' := by
  obtain ⟨hv, hs, hac, hat⟩ := ScOnO.erased (scOn_iff.mp h).1 hG hW' hkW he
  refine ⟨hv, hs, fun ax hm => ?_⟩
  simp only [SC.cat, List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact Acyclic.mono (fun _ _ h => ⟨trivial, trivial, h⟩) hac
  · exact hat
  · exact Erased.causalAx hG hW' hkW he (scOn_iff.mp h).2

end Graph

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type} [ModeClass Md] {G : Graph Md X V O} {rs : RE Md X V O}

section Prog
variable [ScLaws Md] [DecidableEq X] {src : Sourceless} {ord : X → Bool}

/-- **DRF-SC with locks for a program whose gate reads only decide whether to retry.** The
program's executions are the graphs `P`; `gate G` are the gate reads of `G`. The condition on the
program (`hP`): removing the gate reads of one of its executions leaves one of its executions, a
well-formed graph with the other events, labels and sources, and no program order or coherence
the execution lacks (`Graph.Erased`). A thread whose read of a lock word only decides whether it
blocks and tries again has it: without the read, the attempt it gates comes next. Then an
execution of the program that RC11 accepts, in the fragment, race-free and ordered, has an
execution of the program that SC accepts with its other events: the same labels, so the same
observations, and the same sources; its program order is the one `hP` gives, which `Erased` only
bounds by the execution's. -/
theorem drf_sc_lock_prog (P : Graph Md X V O → Prop) (gate : Graph Md X V O → Eid → Prop)
    (hP : ∀ G, P G → ∃ G' f, P G' ∧ G'.Wf ∧ G.Erased (fun e => ¬ gate G e) G' f)
    (hrs : RsLock rs) (hG : G.Wf) (hp : P G) (hc : (RC11.cat rs).cons src G)
    (hsync : G.LockSync ord (gate G)) (hord : G.OrdFree rs ord (gate G))
    (hfree : G.RaceFree rs) :
    ∃ G' f, P G' ∧ G.Erased (fun e => ¬ gate G e) G' f ∧ (SC.cat : Cat Md X V O).cons src G' := by
  obtain ⟨G', f, hp', hW', he⟩ := hP G hp
  exact ⟨G', f, hp', he, (drf_sc_lock hrs hG hc hsync hord hfree).erased hG hW'
    (fun _ hw => hsync.keep_of_isW hw) he⟩

/-- **The same in the general fragment of locks** (`drf_sc_lockA`): the execution's reads-from
edges are no apart race. -/
theorem drf_sc_lock_progA (P : Graph Md X V O → Prop) (gate : Graph Md X V O → Eid → Prop)
    (hP : ∀ G, P G → ∃ G' f, P G' ∧ G'.Wf ∧ G.Erased (fun e => ¬ gate G e) G' f)
    (hrs : RsLock rs) (hG : G.Wf) (hp : P G) (hc : (RC11.cat rs).cons src G)
    (hsync : G.LockModes ord (gate G)) (hord : G.OrdFree rs ord (gate G))
    (hfree : G.RaceFree rs) (hrfa : G.RfApartFree rs) :
    ∃ G' f, P G' ∧ G.Erased (fun e => ¬ gate G e) G' f ∧ (SC.cat : Cat Md X V O).cons src G' := by
  obtain ⟨G', f, hp', hW', he⟩ := hP G hp
  exact ⟨G', f, hp', he,
    (drf_sc_lockA hrs hG (Coh.of_rc11 hc) hsync hord hfree hrfa).erased hG hW'
    (fun _ hw => hsync.keep_of_isW hw) he⟩

end Prog

end FVM.Memory.Binding
