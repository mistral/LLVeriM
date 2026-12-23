import FVM.Libraries.Memory.Binding.Liveness

/-!
# The allocator's synchronisation: C's and C++'s rule for reusing heap storage

The library `Memory.Binding` judges address reuse on the graph of every prefix of a run
(`FVM/Libraries/Memory/Binding/Liveness.lean`; docs: bindings, "Block liveness"): an order keeps
any two overlapping blocks apart, except two blocks that the reuse rule supplied beside the view
manages (`ReuseRule.managed`), whose reuse the rule judges instead. This module is the rule of C
and C++, whose managed blocks are the storage of the allocation functions, the heap blocks the
instance names (`heap`):

* C11 7.22.3p2: a deallocation "synchronizes with any allocation call that allocates all or part
  of the region";
* C++20 [new.delete.dataraces]/1: each deallocation of a unit of storage "shall happen before
  [...] the next allocation (if any)" of it.

**The rule** (`AllocatorSync`): of two heap blocks whose ranges overlap, one's end, written gone, is
read by the other's allocation, before its marker in its thread (`ReusedBy`). Whether the read
synchronises is the model's, by its mode; the rule judges that the reuse is justified by a read of
the end. On a prefix that keeps the sources of its reads, as every prefix of a log in which each
read follows its source does, the rule follows from the rule on the whole graph
(`AllocatorSync.restrict`): the reusing allocation's read precedes its marker in its thread, so the
prefix keeps it, and its source with it. A prefix that holds both blocks' markers but not the end
that the reusing allocation's read takes fails it. The rule reads a graph through its labels and
reads-from only (`allocatorSync_congr`), and is decidable on a finite graph (`decAllocatorSync`).
Bundled, it is a reuse rule (`allocatorRule`), which manages the heap blocks and only them, so the
order exempts exactly the pairs this rule judges.

The rule is the C and C++ runtime's, beside this library's POSIX and C++ ABI objects, so any
language whose heap is C's reuses it; a language whose runtime reuses storage under another
protocol supplies its own rule.

**Credits.** The rule is C's (C11 7.22.3p2) and C++'s (C++20 [new.delete.dataraces]/1) (docs:
credits, "Synchronisation objects").
-/

namespace FVM.SyncObjects

open FVM.Concurrency FVM.Memory.Binding

variable {Md X V O B : Type} (lv : LiveView Md X V O B) (heap : B → Bool) (G : Graph Md X V O)

/-- **Block `b`'s end, written gone, is read before the event `m` in `m`'s thread.** -/
def ReusedBy (b : B) (m : Eid) : Prop :=
  ∃ r w, G.sb r m ∧ G.rf r = some w ∧ G.liveWrite lv w = some (b, .ending, false)

/-- **The allocator's synchronisation** (module doc): of two heap blocks whose ranges overlap,
one's end, written gone, is read by the other's allocation, before its marker in its thread. -/
def AllocatorSync : Prop :=
  ∀ m₁ m₂ b₁ b₂, G.markOf lv m₁ = some b₁ → G.markOf lv m₂ = some b₂ → b₁ ≠ b₂ →
    heap b₁ = true → heap b₂ = true → (lv.span b₁).Overlap (lv.span b₂) →
    ReusedBy lv G b₁ m₂ ∨ ReusedBy lv G b₂ m₁

variable {lv heap G}

/-- **The rule survives a prefix that keeps the sources of its reads.** -/
theorem AllocatorSync.restrict (h : AllocatorSync lv heap G) {c : Nat → Nat} (hrf : G.RfClosed c) :
    AllocatorSync lv heap (G.restrict c) := by
  have hl : ∀ e, e.idx < c e.tid → (G.restrict c).lab e = G.lab e := fun e he =>
    Graph.lab_restrict_of_lt he
  have keep : ∀ {bb : B} {m : Eid}, m.idx < c m.tid → (G.restrict c).mem m →
      ReusedBy lv G bb m → ReusedBy lv (G.restrict c) bb m := by
    rintro bb m hm hmm ⟨rr, w, ⟨ht, hi, -⟩, hrw, hw⟩
    have hrr : rr.idx < c rr.tid := by rw [ht]; omega
    have hw' : w.idx < c w.tid := hrf rr w hrw hrr
    exact ⟨rr, w, ⟨ht, hi, hmm⟩, by rw [Graph.rf_restrict, ite_eq_left hrr]; exact hrw,
      by rw [Graph.liveWrite_congr (hl _ hw')]; exact hw⟩
  intro m₁ m₂ b₁ b₂ h₁ h₂ hne hc₁ hc₂ hov
  have hm₁ := Graph.mem_of_markOf h₁
  have hm₂ := Graph.mem_of_markOf h₂
  have k₁ := ((Graph.mem_restrict c m₁).mp hm₁).2
  have k₂ := ((Graph.mem_restrict c m₂).mp hm₂).2
  rw [Graph.markOf_congr (hl _ k₁)] at h₁
  rw [Graph.markOf_congr (hl _ k₂)] at h₂
  rcases h m₁ m₂ b₁ b₂ h₁ h₂ hne hc₁ hc₂ hov with h' | h'
  · exact .inl (keep k₂ hm₂ h')
  · exact .inr (keep k₁ hm₁ h')

/-- **The rule reads the labels and reads-from only.** -/
theorem allocatorSync_congr {G' : Graph Md X V O} (hlab : G'.lab = G.lab) (hrf : G'.rf = G.rf) :
    AllocatorSync lv heap G' ↔ AllocatorSync lv heap G := by
  simp only [AllocatorSync, ReusedBy, Graph.markOf, Graph.liveWrite, Graph.sb, Graph.mem, hlab, hrf]

variable (lv heap)

/-- **The allocator's synchronisation as a reuse rule**: it manages the heap blocks, so the order
exempts two heap blocks and no other pair, and judges their reuse by `AllocatorSync`. -/
def allocatorRule : ReuseRule Md X V O B where
  managed := heap
  holds := AllocatorSync lv heap
  restrict h hrf := AllocatorSync.restrict h hrf
  congr hlab hrf _ := allocatorSync_congr hlab hrf

@[simp] theorem allocatorRule_managed :
    (allocatorRule lv heap : ReuseRule Md X V O B).managed = heap :=
  rfl

@[simp] theorem allocatorRule_holds : (allocatorRule lv heap).holds G = AllocatorSync lv heap G :=
  rfl

/-! ## Decidability on a finite graph -/

section Dec

variable (G) [DecidableEq B] [DecidableEq Md] [DecidableEq X] [DecidableEq V] [DecidableEq O]

omit [DecidableEq B] [DecidableEq Md] [DecidableEq X] [DecidableEq V] [DecidableEq O] in
/-- The rule's read, through positions of the marker's thread. -/
theorem reusedBy_iff (b : B) (m : Eid) :
    ReusedBy lv G b m ↔ G.mem m ∧ ∃ i, i < m.idx ∧
      ∃ w ∈ (G.rf ⟨m.tid, i⟩).toList, G.liveWrite lv w = some (b, .ending, false) := by
  constructor
  · rintro ⟨⟨rt, ri⟩, w, ⟨ht, hi, hm⟩, hrw, hw⟩
    obtain rfl : rt = m.tid := ht
    exact ⟨hm, ri, hi, w, by simp [hrw], hw⟩
  · rintro ⟨hm, i, hi, w, hw, hl⟩
    exact ⟨⟨m.tid, i⟩, w, ⟨rfl, hi, hm⟩, by simpa using hw, hl⟩

omit [DecidableEq B] [DecidableEq Md] [DecidableEq X] [DecidableEq V] [DecidableEq O] in
/-- The rule, over the events of the graph. -/
theorem allocatorSync_iff :
    AllocatorSync lv heap G ↔ ∀ m₁ ∈ G.events, ∀ m₂ ∈ G.events, ∀ b₁ ∈ (G.markOf lv m₁).toList,
      ∀ b₂ ∈ (G.markOf lv m₂).toList, b₁ ≠ b₂ → heap b₁ = true → heap b₂ = true →
        (lv.span b₁).Overlap (lv.span b₂) → ReusedBy lv G b₁ m₂ ∨ ReusedBy lv G b₂ m₁ := by
  constructor
  · intro h m₁ _ m₂ _ b₁ hb₁ b₂ hb₂
    exact h m₁ m₂ b₁ b₂ (by simpa using hb₁) (by simpa using hb₂)
  · intro h m₁ m₂ b₁ b₂ hb₁ hb₂
    exact h m₁ ((Graph.mem_events _).mpr (Graph.mem_of_markOf hb₁)) m₂
      ((Graph.mem_events _).mpr (Graph.mem_of_markOf hb₂)) b₁ (by simp [hb₁]) b₂ (by simp [hb₂])

/-- **The rule is decidable on a finite graph.** -/
def decAllocatorSync : Decidable (AllocatorSync lv heap G) :=
  have : ∀ b m, Decidable (ReusedBy lv G b m) := fun b m =>
    decidable_of_iff _ (reusedBy_iff lv G b m).symm
  decidable_of_iff _ (allocatorSync_iff lv heap G).symm

end Dec

end FVM.SyncObjects
