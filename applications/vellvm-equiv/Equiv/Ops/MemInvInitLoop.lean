import Equiv.Ops.MemInitStore

/-!
# The allocation loop of module initialisation

Vellvm's `build_global_environment` (TopLevel.lean:280-285) allocates the declarations (and the
definitions' prototypes), then the block addresses, then the globals, each with `alloca` into the
globals' frame. LLVM2Lean's `initModule` (Sem/Run.lean:93-114) allocates the globals, then the
definitions' and declarations' code blocks, then the block addresses. The two orders differ, so
the allocations cannot be paired step by step (`MemInvInitExamples`: on gep2.ll Vellvm allocates
`@main`'s slot first, LLVM2Lean `@tmp`). This file composes them as a whole:

* `MemInv.allocStack_global`: one pairing step for an arbitrary allocation id and address (not
  only the next ones), against an `alloc` of a frameless `.global`/`.const`/`.func` block.
* `VState.allocStacks`: a list of allocations `(aid, addr, n)` of `n` poison bytes, in order.
  `allocStacks_perm`: on pairwise disjoint ranges, the order does not matter for anything
  `MemInv` reads (`MemInv.congr_singleton`: the bytes, the members of the globals' frame, the heap
  map and the provenance counter).
* `VAllocs`: Vellvm's `alloca` runs from a state, in order. `VAllocs.spec` derives from the runs
  themselves that the ids are fresh and distinct and the ranges free and disjoint.
* `GAllocs`: LLVM2Lean's allocations, in its order, each paired with one of Vellvm's.
* **`memInv_allocs`**: `MemInv` across both sequences, when LLVM2Lean's list is a permutation of
  Vellvm's: the map grows by one entry per pair.
-/
namespace Equiv.Ops
open Equiv.Bridge
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory (initial_state)
open Vellvm.Semantics.MemoryBytes (memory_byte poison_memory_byte)
open LLVM2Lean.IR (Mem Live BlockId BlockMeta Ptr Kind)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- **One pairing step at a given id and address**: Vellvm adds `n` poison bytes at `addr` under
`aid` to its only frame, the globals'; LLVM2Lean allocates a frameless alive block of kind
`.global`, `.const` or `.func`. The id must be unmapped, within the provenance counter and own no
byte; the range must be free. -/
theorem MemInv.allocStack_global (μ : MemMap) (s : VState) (m : Mem) (h : MemInv μ s m)
    {g : List VPtr} (hst : Memory_stack_frame_stack (state_memory_stack s) = .Singleton g)
    (aid : N) (haid : μ.ι.blockOf aid = none) (hvo : μ.vo aid = false)
    (hpv : aid.toNat ≤ s.state_provenance.toNat)
    (hnew : ∀ a mb, read_byte_raw_mem (memV s) a ≠ some (mb, some aid))
    (addr : Z) (n : Nat)
    (hfree : ∀ i < n, read_byte_raw_mem (memV s) (Z.ofInt (addr.toInt + i)) = none)
    {size al c : Nat} {kind : Kind} {u l : Bool} {sp r} {q : Ptr} {m' : Mem}
    (hL : m.alloc size al kind .alive c u l sp r false = .ok (q, m'))
    (hkind : kind = .global ∨ kind = .const ∨ kind = .func) (hsize : n ≤ size ∨ kind = .func) :
    MemInv (μ.extend aid q.blk addr n) (s.allocStack aid addr (List.replicate n poison_memory_byte)) m' := by
  have hpois : ∀ mb ∈ List.replicate n poison_memory_byte, mb = poison_memory_byte :=
    fun mb hmb => (List.mem_replicate.mp hmb).2
  have hfree' : ∀ i < (List.replicate n poison_memory_byte).length,
      read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) (Z.ofInt (addr.toInt + i)) =
        none := fun i hi => hfree i (by simpa using hi)
  have hsz : (List.replicate n poison_memory_byte).length ≤ size ∨ kind = .func := by
    rw [List.length_replicate]; exact hsize
  have hR := MemRel.alloc_global h.rel h.wf hst aid haid hvo addr _ hpois hfree' hL hkind hsz
  rw [List.length_replicate] at hR
  refine ⟨hR, ?_, ?_, ?_, h.wf.alloc hL, h.heapNotDead.alloc_notHeap hL ?_, ?_,
    h.copyStack.alloc hL⟩
  · refine ⟨fun x e hx => ?_, fun x hx => h.prov.2 x hx⟩
    show x.toNat ≤ s.state_provenance.toNat
    by_cases hxa : x = aid
    · subst hxa; exact hpv
    · have : μ.ι.blockOf x = some e := by simpa [MemMap.extend, hxa] using hx
      exact h.prov.1 x e this
  · exact VFrameBytes.alloc_singleton h.vframes aid hst addr _ hfree'
  · exact VHeapBytes.allocStack h.vheap aid addr _ hfree' hnew
  · intro fam he; rcases hkind with e | e | e <;> rw [e] at he <;> cases he
  · intro fs g' hfg r ps hl p hp q' hq'
    rw [allocStack_frames_singleton s aid addr _ hst] at hfg
    rw [show heapV (s.allocStack aid addr (List.replicate n poison_memory_byte)) = heapV s from
      allocStack_heap s aid addr _] at hl
    have hfg' : fs = [] ∧ g' = (allocPtrs aid addr n).reverse ++ g := by
      cases fs with
      | nil => simp [framesV] at hfg; exact ⟨rfl, hfg.symm⟩
      | cons _ fs => simp [framesV] at hfg
    obtain ⟨rfl, rfl⟩ := hfg'
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨i, -, rfl⟩ := mem_allocPtrs.1 (List.mem_reverse.1 hp)
      obtain ⟨aid', mb, ha, hb⟩ := h.vheap.bytes r ps hl q' hq'
      rw [ha]
      intro he; cases he
      exact hnew _ _ hb
    · exact h.globs [] g (by rw [hst]; rfl) r ps hl p hp q' hq'

/-! ## Transfer between states that `MemInv` cannot tell apart -/

/-- **`MemInv` transfers** to a Vellvm state with the same bytes, a single frame with the same
members, the same heap map and the same provenance counter. -/
theorem MemInv.congr_singleton {μ : MemMap} {s s' : VState} {m : Mem} (h : MemInv μ s m)
    (hread : ∀ a, read_byte_raw_mem (memV s') a = read_byte_raw_mem (memV s) a)
    {g g' : List VPtr} (hst : Memory_stack_frame_stack (state_memory_stack s) = .Singleton g)
    (hst' : Memory_stack_frame_stack (state_memory_stack s') = .Singleton g')
    (hg : ∀ p, p ∈ g' ↔ p ∈ g) (hheap : heapV s' = heapV s)
    (hpv : s'.state_provenance = s.state_provenance) : MemInv μ s' m := by
  obtain ⟨⟨h1, h2, h3, h4, h5, ⟨fs, g0, h6a, h6b, h6c⟩, h7⟩, hp, hvf, hvh, hw, hnd, hgl, hcs⟩ := h
  rw [hst] at h6a
  have hfs : fs = [] ∧ g0 = g := by
    cases fs with
    | nil => simp [framesV] at h6a; exact ⟨rfl, h6a.symm⟩
    | cons _ fs => simp [framesV] at h6a
  obtain ⟨rfl, hg0⟩ := hfs
  subst g0
  have hmem : Memory_stack_heap (state_memory_stack s') = Memory_stack_heap (state_memory_stack s) := hheap
  refine ⟨⟨h1, h2, fun a mb aid' ha => h3 a mb aid' (by rw [← hread]; exact ha),
    fun x b base k o hx hk hl ho => ?_, h5, ⟨[], g', by rw [hst']; rfl, h6b,
      fun p hp => h6c p ((hg p).1 hp)⟩, by rw [hmem]; exact h7⟩, ?_, ?_, ?_, hw, hnd, ?_, hcs⟩
  · obtain ⟨mb, hmb⟩ := h4 x b base k o hx hk hl ho
    exact ⟨mb, (hread _).trans hmb⟩
  · exact ⟨fun x e hx => by rw [hpv]; exact hp.1 x e hx, fun x hx => by rw [hpv]; exact hp.2 x hx⟩
  · refine ⟨fun f hf p hpf => ?_, by rw [hst']; simp [framesV]⟩
    rw [hst'] at hf; simp only [framesV, List.mem_singleton] at hf; subst hf
    obtain ⟨aid, mb, ha, hb⟩ := hvf.bytes g (by rw [hst]; simp [framesV]) p ((hg p).1 hpf)
    exact ⟨aid, mb, ha, (hread _).trans hb⟩
  · refine ⟨fun r ps hl => hvh.nonempty r ps (by rw [← hheap]; exact hl),
      fun r ps hl p hp => ?_, fun r ps hl p hp aid ha a mb hb => ?_⟩
    · obtain ⟨aid, mb, ha, hb⟩ := hvh.bytes r ps (by rw [← hheap]; exact hl) p hp
      exact ⟨aid, mb, ha, (hread _).trans hb⟩
    · exact hvh.cover r ps (by rw [← hheap]; exact hl) p hp aid ha a mb
        ((hread _).symm.trans hb)
  · intro fs1 g1 hfg r ps hl p hp q hq
    rw [hst'] at hfg
    have : fs1 = [] ∧ g1 = g' := by
      cases fs1 with
      | nil => simp [framesV] at hfg; exact ⟨rfl, hfg.symm⟩
      | cons _ fs => simp [framesV] at hfg
    obtain ⟨rfl, rfl⟩ := this
    exact hgl [] g (by rw [hst]; rfl) r ps (by rw [← hheap]; exact hl) p ((hg p).1 hp) q hq

/-- **A larger provenance counter keeps `MemInv`**: only `ProvBound` reads it. -/
theorem MemInv.bump_prov {μ : MemMap} {s : VState} {m : Mem} (h : MemInv μ s m) (P : N)
    (hP : s.state_provenance.toNat ≤ P.toNat) :
    MemInv μ { state_memory_stack := s.state_memory_stack, state_provenance := P } m :=
  ⟨MemRel.of_memory_stack (s := s) rfl h.rel, ⟨fun x e hx => Nat.le_trans (h.prov.1 x e hx) hP,
    fun x hx => Nat.le_trans (h.prov.2 x hx) hP⟩,
    ⟨h.vframes.bytes, h.vframes.disj⟩, ⟨h.vheap.nonempty, h.vheap.bytes, h.vheap.cover⟩, h.wf,
    h.heapNotDead, h.globs, h.copyStack⟩

/-! ## Vellvm's allocations in any order -/

/-- One allocation of the loop: id, address and number of poison bytes. -/
abbrev AllocE := N × Z × Nat

/-- The addresses of an allocation. -/
def AllocE.In (x : AllocE) (a : Z) : Prop := ∃ i < x.2.2, a = Z.ofInt (x.2.1.toInt + i)

/-- Two allocations with disjoint ranges. -/
def AllocE.Disj (x y : AllocE) : Prop := ∀ a, x.In a → ¬ y.In a

theorem AllocE.Disj.symm {x y : AllocE} (h : x.Disj y) : y.Disj x := fun a hy hx => h a hx hy

/-- Vellvm's state after the allocations `l`, in order, each of poison bytes (`allocStack`). -/
def _root_.Equiv.Bridge.VState.allocStacks (s : VState) : List AllocE → VState
  | [] => s
  | x :: l => Equiv.Bridge.VState.allocStacks
      (s.allocStack x.1 x.2.1 (List.replicate x.2.2 poison_memory_byte)) l

theorem read_allocStack_poison (s : VState) (x : AllocE) (a : Z) :
    (x.In a ∧ read_byte_raw_mem (memV (s.allocStack x.1 x.2.1
        (List.replicate x.2.2 poison_memory_byte))) a = some (poison_memory_byte, some x.1)) ∨
    (¬ x.In a ∧ read_byte_raw_mem (memV (s.allocStack x.1 x.2.1
        (List.replicate x.2.2 poison_memory_byte))) a = read_byte_raw_mem (memV s) a) := by
  by_cases hin : x.In a
  · obtain ⟨i, hi, rfl⟩ := hin
    refine .inl ⟨⟨i, hi, rfl⟩, ?_⟩
    have := read_allocStack_in s x.1 x.2.1 (List.replicate x.2.2 poison_memory_byte) i
      (by simpa using hi)
    rw [this]; simp
  · refine .inr ⟨hin, read_allocStack_out s _ _ _ a fun j hj he => hin ⟨j, by simpa using hj, he⟩⟩

/-- **Two Vellvm states `MemInv` cannot tell apart** (`MemInv.congr_singleton`): the same bytes, a
single frame with the same members, the same heap map and the same provenance counter. -/
structure VSame (s s' : VState) : Prop where
  read : ∀ a, read_byte_raw_mem (memV s) a = read_byte_raw_mem (memV s') a
  frame : ∃ g g', Memory_stack_frame_stack (state_memory_stack s) = .Singleton g ∧
    Memory_stack_frame_stack (state_memory_stack s') = .Singleton g' ∧ ∀ p, p ∈ g ↔ p ∈ g'
  heap : heapV s = heapV s'
  prov : s.state_provenance = s'.state_provenance

theorem VSame.refl {s : VState} {g} (h : Memory_stack_frame_stack (state_memory_stack s) = .Singleton g) :
    VSame s s := ⟨fun _ => rfl, ⟨g, g, h, h, fun _ => Iff.rfl⟩, rfl, rfl⟩

theorem VSame.symm {s s' : VState} (h : VSame s s') : VSame s' s := by
  obtain ⟨g, g', h1, h2, h3⟩ := h.frame
  exact ⟨fun a => (h.read a).symm, ⟨g', g, h2, h1, fun p => (h3 p).symm⟩, h.heap.symm, h.prov.symm⟩

theorem VSame.trans {s s' s'' : VState} (h : VSame s s') (h' : VSame s' s'') : VSame s s'' := by
  obtain ⟨g, g', h1, h2, h3⟩ := h.frame
  obtain ⟨g2, g'', h1', h2', h3'⟩ := h'.frame
  rw [h2] at h1'; cases h1'
  exact ⟨fun a => (h.read a).trans (h'.read a), ⟨g, g'', h1, h2', fun p => (h3 p).trans (h3' p)⟩,
    h.heap.trans h'.heap, h.prov.trans h'.prov⟩

theorem VSame.singleton {s s' : VState} (h : VSame s s') :
    ∃ g', Memory_stack_frame_stack (state_memory_stack s') = .Singleton g' := by
  obtain ⟨_, g', _, h2, _⟩ := h.frame; exact ⟨g', h2⟩

/-- `allocStack` of the same allocation keeps `VSame`. -/
theorem VSame.allocStack {s s' : VState} (h : VSame s s') (x : AllocE) :
    VSame (s.allocStack x.1 x.2.1 (List.replicate x.2.2 poison_memory_byte))
      (s'.allocStack x.1 x.2.1 (List.replicate x.2.2 poison_memory_byte)) := by
  obtain ⟨g, g', h1, h2, h3⟩ := h.frame
  refine ⟨fun a => ?_, ⟨_, _, allocStack_frames_singleton s _ _ _ h1,
    allocStack_frames_singleton s' _ _ _ h2, fun p => ?_⟩, ?_, h.prov⟩
  · rcases read_allocStack_poison s x a with ⟨hi, e⟩ | ⟨hi, e⟩ <;>
      rcases read_allocStack_poison s' x a with ⟨hi', e'⟩ | ⟨hi', e'⟩
    · rw [e, e']
    · exact absurd hi hi'
    · exact absurd hi' hi
    · rw [e, e', h.read a]
  · simp only [List.mem_append, h3 p]
  · show Memory_stack_heap _ = Memory_stack_heap _
    rw [allocStack_heap, allocStack_heap]; exact h.heap

theorem VSame.allocStacks {s s' : VState} (h : VSame s s') (l : List AllocE) :
    VSame (s.allocStacks l) (s'.allocStacks l) := by
  induction l generalizing s s' with
  | nil => exact h
  | cons x l ih => exact ih (h.allocStack x)

/-- Two allocations with disjoint ranges commute. -/
theorem VSame.allocStack_swap {s : VState} {g}
    (hst : Memory_stack_frame_stack (state_memory_stack s) = .Singleton g) {x y : AllocE}
    (hxy : x.Disj y) :
    VSame ((s.allocStack x.1 x.2.1 (List.replicate x.2.2 poison_memory_byte)).allocStack
        y.1 y.2.1 (List.replicate y.2.2 poison_memory_byte))
      ((s.allocStack y.1 y.2.1 (List.replicate y.2.2 poison_memory_byte)).allocStack
        x.1 x.2.1 (List.replicate x.2.2 poison_memory_byte)) := by
  have hx := allocStack_frames_singleton s x.1 x.2.1 (List.replicate x.2.2 poison_memory_byte) hst
  have hy := allocStack_frames_singleton s y.1 y.2.1 (List.replicate y.2.2 poison_memory_byte) hst
  refine ⟨fun a => ?_, ⟨_, _, allocStack_frames_singleton _ _ _ _ hx,
    allocStack_frames_singleton _ _ _ _ hy, fun p => ?_⟩, ?_, rfl⟩
  · rcases read_allocStack_poison (s.allocStack x.1 x.2.1 (List.replicate x.2.2 poison_memory_byte))
        y a with ⟨hiy, e⟩ | ⟨hiy, e⟩ <;>
      rcases read_allocStack_poison (s.allocStack y.1 y.2.1 (List.replicate y.2.2 poison_memory_byte))
        x a with ⟨hix, e'⟩ | ⟨hix, e'⟩
    · exact absurd hiy (hxy a hix)
    · rw [e, e']
      rcases read_allocStack_poison s y a with ⟨_, e''⟩ | ⟨h'', _⟩
      · exact e''.symm
      · exact absurd hiy h''
    · rw [e, e']
      rcases read_allocStack_poison s x a with ⟨_, e''⟩ | ⟨h'', _⟩
      · exact e''
      · exact absurd hix h''
    · rw [e, e']
      rcases read_allocStack_poison s x a with ⟨h'', _⟩ | ⟨_, e1⟩
      · exact absurd h'' hix
      rcases read_allocStack_poison s y a with ⟨h'', _⟩ | ⟨_, e2⟩
      · exact absurd h'' hiy
      rw [e1, e2]
  · simp only [List.mem_append, List.length_replicate]; constructor
    · rintro (h | h | h)
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h)
    · rintro (h | h | h)
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h)
  · show Memory_stack_heap _ = Memory_stack_heap _
    rw [allocStack_heap, allocStack_heap, allocStack_heap, allocStack_heap]

theorem allocStacks_singleton {s : VState} {g}
    (hst : Memory_stack_frame_stack (state_memory_stack s) = .Singleton g) (l : List AllocE) :
    ∃ g', Memory_stack_frame_stack (state_memory_stack (s.allocStacks l)) = .Singleton g' := by
  induction l generalizing s g with
  | nil => exact ⟨g, hst⟩
  | cons x l ih => exact ih (allocStack_frames_singleton s _ _ _ hst)

/-- **The order of pairwise disjoint allocations does not matter** for `MemInv`. -/
theorem VSame.allocStacks_perm {l l' : List AllocE} (hp : l.Perm l')
    (hd : l.Pairwise AllocE.Disj) {s : VState} {g}
    (hst : Memory_stack_frame_stack (state_memory_stack s) = .Singleton g) :
    VSame (s.allocStacks l) (s.allocStacks l') := by
  induction hp generalizing s g with
  | nil => exact VSame.refl hst
  | cons x _ ih =>
    exact ih (List.pairwise_cons.1 hd).2 (allocStack_frames_singleton s _ _ _ hst)
  | swap x y l =>
    -- `l₁ = y :: x :: l`
    have hyx : y.Disj x := (List.pairwise_cons.1 hd).1 x (List.mem_cons_self ..)
    exact (VSame.allocStack_swap hst hyx).allocStacks l
  | trans h12 _ ih1 ih2 =>
    exact (ih1 hd hst).trans (ih2 (h12.pairwise hd fun h => AllocE.Disj.symm h) hst)

/-- **`MemInv` across a reordering** of pairwise disjoint allocations. -/
theorem MemInv.allocStacks_perm {μ : MemMap} {s : VState} {m : Mem} {l l' : List AllocE}
    (h : MemInv μ (s.allocStacks l) m) (hp : l.Perm l') (hd : l.Pairwise AllocE.Disj) {g}
    (hst : Memory_stack_frame_stack (state_memory_stack s) = .Singleton g) :
    MemInv μ (s.allocStacks l') m := by
  have hs := VSame.allocStacks_perm hp hd hst
  obtain ⟨g1, g2, h1, h2, h3⟩ := hs.frame
  exact h.congr_singleton (fun a => (hs.read a).symm) h1 h2 (fun p => (h3 p).symm) hs.heap.symm
    hs.prov.symm

/-! ## LLVM2Lean's allocations, paired one by one -/

/-- **LLVM2Lean's allocation loop**, each step paired with one Vellvm allocation `(aid, addr, n)`:
an `alloc` of a frameless alive block of kind `.global`, `.const` or `.func`, at least `n` bytes
unless it is a code block. The blocks returned are listed in order. -/
inductive GAllocs : Mem → List AllocE → List BlockId → Mem → Prop
  | nil (m : Mem) : GAllocs m [] [] m
  | cons {m m1 m' : Mem} (x : AllocE) {xs bs} {size al c : Nat} {kind : Kind} {u l : Bool} {sp r}
      {q : Ptr} (hL : m.alloc size al kind .alive c u l sp r false = .ok (q, m1))
      (hkind : kind = .global ∨ kind = .const ∨ kind = .func) (hsize : x.2.2 ≤ size ∨ kind = .func)
      (rest : GAllocs m1 xs bs m') : GAllocs m (x :: xs) (q.blk :: bs) m'

/-- The map extended by each pair, in order. -/
def _root_.Equiv.Bridge.MemMap.extendAll (μ : MemMap) : List AllocE → List BlockId → MemMap
  | x :: xs, b :: bs => Equiv.Bridge.MemMap.extendAll (μ.extend x.1 b x.2.1 x.2.2) xs bs
  | _, _ => μ

theorem MemMap.extendAll_blockOf_none {μ : MemMap} {xs : List AllocE} {bs : List BlockId} {aid : N}
    (h : μ.ι.blockOf aid = none) (hn : ∀ x ∈ xs, x.1 ≠ aid) :
    (μ.extendAll xs bs).ι.blockOf aid = none := by
  induction xs generalizing μ bs with
  | nil => cases bs <;> exact h
  | cons x xs ih =>
    cases bs with
    | nil => exact h
    | cons b bs =>
      refine ih ?_ fun y hy => hn y (List.mem_cons_of_mem _ hy)
      have : aid ≠ x.1 := fun e => hn x (List.mem_cons_self ..) e.symm
      simp [MemMap.extend, this, h]

theorem MemMap.le_extendAll {μ : MemMap} {xs : List AllocE} {bs : List BlockId}
    (h : ∀ x ∈ xs, μ.ι.blockOf x.1 = none) (hv : ∀ x ∈ xs, μ.vo x.1 = false)
    (hnd : (xs.map (·.1)).Nodup) :
    μ.Le (μ.extendAll xs bs) := by
  induction xs generalizing μ bs with
  | nil => cases bs <;> exact MemMap.Le.refl _
  | cons x xs ih =>
    cases bs with
    | nil => exact MemMap.Le.refl _
    | cons b bs =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      refine (MemMap.le_extend (h x (List.mem_cons_self ..)) (hv x (List.mem_cons_self ..))
        b x.2.1 x.2.2).trans (ih (fun y hy => ?_) (fun y hy => hv y (List.mem_cons_of_mem _ hy)) hnd.2)
      have : y.1 ≠ x.1 := fun e => hnd.1 ⟨y, hy, e⟩
      simp [MemMap.extend, this, h y (List.mem_cons_of_mem _ hy)]

/-- **`MemInv` across the paired loops, in LLVM2Lean's order**: Vellvm adds the allocations `xs` in
the same order (`allocStacks`). Their ids must be distinct, unmapped, within the provenance
counter and own no byte; their ranges free and pairwise disjoint. -/
theorem MemInv.gallocs {μ : MemMap} {s : VState} {m m' : Mem} {xs : List AllocE} {bs : List BlockId}
    (h : MemInv μ s m) {g} (hst : Memory_stack_frame_stack (state_memory_stack s) = .Singleton g)
    (hL : GAllocs m xs bs m')
    (hnd : (xs.map (·.1)).Nodup) (hun : ∀ x ∈ xs, μ.ι.blockOf x.1 = none)
    (hvo : ∀ x ∈ xs, μ.vo x.1 = false)
    (hpv : ∀ x ∈ xs, x.1.toNat ≤ s.state_provenance.toNat)
    (hnew : ∀ x ∈ xs, ∀ a mb, read_byte_raw_mem (memV s) a ≠ some (mb, some x.1))
    (hfree : ∀ x ∈ xs, ∀ a, x.In a → read_byte_raw_mem (memV s) a = none)
    (hdisj : xs.Pairwise AllocE.Disj) :
    MemInv (μ.extendAll xs bs) (s.allocStacks xs) m' := by
  induction hL generalizing μ s g with
  | nil => exact h
  | @cons m m1 m' x xs bs size al c kind u l sp r q hLx hkind hsize rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    have hx := List.mem_cons_self (a := x) (l := xs)
    have h1 := MemInv.allocStack_global μ s m h hst x.1 (hun x hx) (hvo x hx) (hpv x hx) (hnew x hx) x.2.1 x.2.2
      (fun i hi => hfree x hx _ ⟨i, hi, rfl⟩) hLx hkind hsize
    have hne : ∀ y ∈ xs, y.1 ≠ x.1 := fun y hy e => hnd.1 ⟨y, hy, e⟩
    refine ih h1 (allocStack_frames_singleton s _ _ _ hst) hnd.2 (fun y hy => ?_)
      (fun y hy => hvo y (List.mem_cons_of_mem _ hy)) (fun y hy => hpv y
      (List.mem_cons_of_mem _ hy)) (fun y hy a mb hb => ?_) (fun y hy a ha => ?_)
      (List.pairwise_cons.1 hdisj).2
    · simp [MemMap.extend, hne y hy, hun y (List.mem_cons_of_mem _ hy)]
    · rcases read_allocStack_poison s x a with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] at hb
      · injection hb with hb; injection hb with _ hb; injection hb with hb
        exact hne y hy hb.symm
      · exact hnew y (List.mem_cons_of_mem _ hy) a mb hb
    · rcases read_allocStack_poison s x a with ⟨hi, _⟩ | ⟨_, e⟩
      · exact absurd ha ((List.pairwise_cons.1 hdisj).1 y hy a hi)
      · rw [e]; exact hfree y (List.mem_cons_of_mem _ hy) a ha

/-- **`MemInv` across the paired loops, in both orders**: LLVM2Lean allocates `xs` (its order),
Vellvm the same allocations in its order `ys`, a permutation of `xs`. -/
theorem memInv_allocs {μ : MemMap} {s : VState} {m m' : Mem} {xs ys : List AllocE}
    {bs : List BlockId} (h : MemInv μ s m) {g}
    (hst : Memory_stack_frame_stack (state_memory_stack s) = .Singleton g)
    (hL : GAllocs m xs bs m') (hperm : xs.Perm ys)
    (hnd : (xs.map (·.1)).Nodup) (hun : ∀ x ∈ xs, μ.ι.blockOf x.1 = none)
    (hvo : ∀ x ∈ xs, μ.vo x.1 = false)
    (hpv : ∀ x ∈ xs, x.1.toNat ≤ s.state_provenance.toNat)
    (hnew : ∀ x ∈ xs, ∀ a mb, read_byte_raw_mem (memV s) a ≠ some (mb, some x.1))
    (hfree : ∀ x ∈ xs, ∀ a, x.In a → read_byte_raw_mem (memV s) a = none)
    (hdisj : xs.Pairwise AllocE.Disj) :
    μ.Le (μ.extendAll xs bs) ∧ MemInv (μ.extendAll xs bs) (s.allocStacks ys) m' :=
  ⟨MemMap.le_extendAll hun hvo hnd,
    (MemInv.gallocs h hst hL hnd hun hvo hpv hnew hfree hdisj).allocStacks_perm hperm hdisj hst⟩

/-! ## Vellvm's allocation loop -/

/-- The allocation Vellvm's `alloca dt n align` makes from `s` (`AllocaAux.alloca_run`): the next
provenance, the next aligned free address, and `n` times `dt`'s store size poison bytes. -/
def allocE (s : VState) (dt : Vellvm.Syntax.DynamicTypes.dtyp) (n : N) (align : Option N) : AllocE :=
  (Vellvm.Semantics.Interfaces.Provenance.next_provenance s.state_provenance,
   Vellvm.Semantics.Handlers.Memory.next_key_with_alignment s.state_memory_stack.Memory_stack_memory
     (match align with
      | none => (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment dt).preferred_alignment
      | some a => a),
   n.toNat * (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat)

/-- **Vellvm's allocation loop**: successive runs of `alloca`, each returning. The list records
each run's allocation (`allocE`). -/
inductive VAllocs : VState → List AllocE → VState → Prop
  | nil (s : VState) : VAllocs s [] s
  | cons {s s1 s' : VState} {v} (dt : Vellvm.Syntax.DynamicTypes.dtyp) (n : N) (align : Option N)
      (hv : Vellvm.Syntax.DynamicTypes.dtyp_eqb dt (.DTYPE_Base .DTYPE_Void) = false) {ys}
      (hrun : runMemE (handle_memoryM (Vellvm.Semantics.LLVMEvents.Alloca dt n align)) s =
        .raise_ret (s1, v))
      (rest : VAllocs s1 ys s') : VAllocs s (allocE s dt n align :: ys) s'

theorem allocStack_sms {s t : VState} (h : state_memory_stack s = state_memory_stack t) (aid addr bytes) :
    state_memory_stack (s.allocStack aid addr bytes) = state_memory_stack (t.allocStack aid addr bytes) := by
  simp only [VState.allocStack, h]

theorem allocStacks_sms {s t : VState} (h : state_memory_stack s = state_memory_stack t) (l : List AllocE) :
    state_memory_stack (s.allocStacks l) = state_memory_stack (t.allocStacks l) := by
  induction l generalizing s t with
  | nil => exact h
  | cons x l ih => exact ih (allocStack_sms h _ _ _)

/-- **What Vellvm's runs guarantee**: the ids are distinct, above the start's provenance counter
and within the end's; the ranges are free at the start and pairwise disjoint; the end's memory
stack is the start's with the allocations added in order. -/
theorem VAllocs.spec {s ys s'} (h : VAllocs s ys s') :
    (∀ y ∈ ys, s.state_provenance.toNat < y.1.toNat ∧ y.1.toNat ≤ s'.state_provenance.toNat) ∧
    s.state_provenance.toNat ≤ s'.state_provenance.toNat ∧
    (ys.map (·.1)).Nodup ∧ (∀ y ∈ ys, ∀ a, y.In a → read_byte_raw_mem (memV s) a = none) ∧
    ys.Pairwise AllocE.Disj ∧ state_memory_stack s' = state_memory_stack (s.allocStacks ys) := by
  induction h with
  | nil s => exact ⟨by simp, Nat.le_refl _, List.nodup_nil, by simp, List.Pairwise.nil, rfl⟩
  | @cons s s1 s' v dt n align hv ys hrun rest ih =>
    obtain ⟨ih1, ih2, ih3, ih4, ih5, ih6⟩ := ih
    let s0 : VState := { state_memory_stack := s.state_memory_stack, state_provenance := Vellvm.Semantics.Interfaces.Provenance.next_provenance s.state_provenance }
    have hs1 : s1 = s0.allocStack (allocE s dt n align).1 (allocE s dt n align).2.1
        (List.replicate (allocE s dt n align).2.2 poison_memory_byte) := by
      rw [AllocaAux.alloca_run dt n align s hv, AllocaAux.bytes_eq] at hrun
      injection hrun with hrun; injection hrun with hs1; exact hs1.symm
    subst hs1
    have hnx : (allocE s dt n align).1.toNat = s.state_provenance.toNat + 1 :=
      Equiv.Bridge.Num.N_succ_toNat s.state_provenance
    have hp0 : s0.state_provenance.toNat = s.state_provenance.toNat + 1 := hnx
    have hx0 : ∀ a, (allocE s dt n align).In a → read_byte_raw_mem (memV s) a = none := by
      rintro a ⟨i, -, rfl⟩; exact AllocaAux.next_key_fresh _ _ i
    have hread : ∀ a, (allocE s dt n align).In a → read_byte_raw_mem (memV (s0.allocStack
        (allocE s dt n align).1 (allocE s dt n align).2.1
        (List.replicate (allocE s dt n align).2.2 poison_memory_byte))) a ≠ none := by
      intro a ha
      rcases read_allocStack_poison s0 (allocE s dt n align) a with ⟨_, e⟩ | ⟨hn, _⟩
      · rw [e]; simp
      · exact absurd ha hn
    have hp1 : (s0.allocStack (allocE s dt n align).1 (allocE s dt n align).2.1
        (List.replicate (allocE s dt n align).2.2 poison_memory_byte)).state_provenance.toNat =
        s.state_provenance.toNat + 1 := hnx
    rw [hp1] at ih1 ih2
    refine ⟨?_, by omega, ?_, ?_, ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨by omega, by omega⟩
      · have := ih1 y hy; omega
    · refine List.nodup_cons.2 ⟨fun hm => ?_, ih3⟩
      obtain ⟨y, hy, he⟩ := List.mem_map.1 hm
      have := (ih1 y hy).1
      have he' : y.1.toNat = (allocE s dt n align).1.toNat := congrArg N.toNat he
      omega
    · intro y hy a ha
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hx0 a ha
      · have := ih4 y hy a ha
        rcases read_allocStack_poison s0 (allocE s dt n align) a with ⟨_, e⟩ | ⟨_, e⟩
        · rw [e] at this; cases this
        · rw [e] at this; exact this
    · refine List.Pairwise.cons (fun y hy a hx hya => ?_) ih5
      exact hread a hx (ih4 y hy a hya)
    · rw [ih6]
      exact allocStacks_sms (allocStack_sms (s := s0) (t := s) rfl _ _ _) ys

/-- **`MemInv` at the end of the two allocation loops**: from a state where
Vellvm's only frame is the globals', Vellvm runs its `alloca`s (`VAllocs`, its order `ys`), and
LLVM2Lean allocates the same allocations in its own order `xs` (`GAllocs`), a permutation of `ys`.
Every side condition of `memInv_allocs` comes from Vellvm's runs (`VAllocs.spec`) and `MemInv` at
the start. The map grows by one entry per pair. -/
theorem memInv_loops {μ : MemMap} {s s' : VState} {m m' : Mem} {xs ys : List AllocE}
    {bs : List BlockId} (h : MemInv μ s m) {g}
    (hst : Memory_stack_frame_stack (state_memory_stack s) = .Singleton g)
    (hV : VAllocs s ys s') (hL : GAllocs m xs bs m') (hperm : xs.Perm ys) :
    μ.Le (μ.extendAll xs bs) ∧ MemInv (μ.extendAll xs bs) s' m' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hV.spec
  have hmem : ∀ y ∈ xs, y ∈ ys := fun y hy => hperm.subset hy
  let sP : VState := { state_memory_stack := s.state_memory_stack, state_provenance := s'.state_provenance }
  have hP : MemInv μ sP m := h.bump_prov s'.state_provenance h2
  have hst' : Memory_stack_frame_stack (state_memory_stack sP) = .Singleton g := hst
  have hun : ∀ y ∈ xs, μ.ι.blockOf y.1 = none := by
    intro y hy
    cases he : μ.ι.blockOf y.1 with
    | none => rfl
    | some e => have := h.prov.1 _ e he; have := (h1 y (hmem y hy)).1; omega
  have hvo : ∀ y ∈ xs, μ.vo y.1 = false := by
    intro y hy
    cases he : μ.vo y.1 with
    | false => rfl
    | true => have := h.prov.2 _ he; have := (h1 y (hmem y hy)).1; omega
  have hnew : ∀ y ∈ xs, ∀ a mb, read_byte_raw_mem (memV sP) a ≠ some (mb, some y.1) := by
    intro y hy a mb hb
    rcases h.rel.bytesV a mb _ hb with ⟨aid, e1, hvo1⟩ | ⟨aid, b, base, k, e1, e2, -⟩
    · cases e1
      have := h.prov.2 _ hvo1.1; have := (h1 y (hmem y hy)).1; omega
    · cases e1
      have := h.prov.1 _ _ e2; have := (h1 y (hmem y hy)).1; omega
  have hA := memInv_allocs hP hst' hL hperm ((hperm.map (·.1)).nodup_iff.2 h3) hun hvo
    (fun y hy => (h1 y (hmem y hy)).2) hnew (fun y hy a ha => h4 y (hmem y hy) a ha)
    ((hperm.pairwise_iff (fun h => AllocE.Disj.symm h)).2 h5)
  refine ⟨hA.1, ?_⟩
  have hp : ∀ (t : VState) (l : List AllocE), (t.allocStacks l).state_provenance = t.state_provenance := by
    intro t l; induction l generalizing t with
    | nil => rfl
    | cons y l ih => exact ih _
  have e : s' = sP.allocStacks ys := by
    have hs : state_memory_stack s' = state_memory_stack (sP.allocStacks ys) :=
      h6.trans (allocStacks_sms (s := s) (t := sP) rfl ys)
    have hq : s'.state_provenance = (sP.allocStacks ys).state_provenance := (hp sP ys).symm
    cases s'; cases hs': sP.allocStacks ys; simp_all
  rw [e]; exact hA.2

end Equiv.Ops
