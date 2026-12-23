import Equiv.Bridge.Mem
import LLVM2Lean.IR.Memory.Wf
import LLVM2Lean.IR.Memory.Laws
import LLVM2Lean.Kit.MemOps.Alloca

/-!
# Structural lemmas of `MemRel μ`

`MemRel μ s m` (`Equiv/Bridge/Mem.lean`) is preserved by the state changes the memory operations
are built from, stated on the two states directly, so that the per-operation lemmas
(`Equiv/Ops/Mem.lean`) and the call layer compose them:

* **`MemMap.extend`** adds one allocation to `μ`; `MemMap.le_extend` is an extension
  (`MemMap.Le`, which already has `refl`/`trans` and keeps `PadOf`).
* **`MemRel.mono_ι`**: every byte and pointer relation survives an extension of `ι`.
* **`MemRel.push`**: a function entry, Vellvm's `Mempush` (an empty frame `Snoc fs []`) against
  LLVM2Lean's `Mem.pushFrame` (an empty frame).
* **`MemRel.pop`**: a function exit, Vellvm's `Mempop` (drop the innermost frame, delete the bytes
  at its addresses, `free_frame_memory`) against LLVM2Lean's `Mem.popFrame` (end the innermost
  frame's blocks, `endAll`: dead, bytes kept). After the pop, Vellvm has no byte of the frame's
  allocations and LLVM2Lean's blocks are dead stack blocks, whose bytes `MemRel` leaves
  unconstrained; every other block keeps its bytes on both sides.
* **`MemRel.alloc_fresh`**: a stack allocation, Vellvm's `add_block_to_stack` of `n` poison bytes
  at a fresh address range and a fresh allocation id against LLVM2Lean's `Mem.alloca` of
  `size ≥ n` bytes (D-0026: Vellvm's size is the store size, LLVM2Lean's the alloc size).
* **`MemRel.update_range`**: a write of `lbs` at offsets `[o, o + lbs.length)` of one alive
  allocation, Vellvm's bytes at those addresses replaced (same allocation id, each related by
  `CellRel` to the written LLVM2Lean byte) against `Mem.writeBytes`; every other address, the
  frames and the heap unchanged. This is the core of `store` (and `memset`/`memcpy`).
* A call is `push`, the callee's allocations (`alloc_fresh`, extending `μ`), its stores, then
  `pop` at the extended `μ`: the callee's frame is ended on both sides and `μ` keeps its entries,
  which only dead blocks and absent Vellvm bytes now witness (`MemRel` allows both).

## Side invariants

Two hypotheses are not part of `MemRel`, one per side, each an invariant of the semantics alone:

* **`m.Wf`** (LLVM2Lean's memory invariant, `IR/Memory/Wf.lean`): frame blocks are stack blocks
  (so ending them keeps `bytesV`'s "dead blocks are `.stack`" and touches no heap block), and a
  fresh block has no bytes and is not block 0. Preserved by every operation (`Mem.Wf.*`).
* **`VFrameBytes s`** (Vellvm): the address of every pointer of a frame holds a byte of the
  pointer's own allocation, and no allocation is in two frames. Vellvm's frames list the byte
  addresses of their allocations (`get_consecutive_ptrs`), allocation ids and addresses are fresh
  (`next_provenance`, `next_key_with_alignment`), a write keeps the byte's allocation
  (`Write_byte`), and only a pop deletes stack bytes (`Free` deletes heap blocks only), so this
  holds on reachable states. It is what makes `free_frame_memory` delete only the popped frame's
  bytes. `VFrameBytes.push`, `.pop` and
  `.alloc` preserve it here; the store lemma preserves it with `MemRel`.

All proofs are complete.
-/

namespace Equiv.Bridge

open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.MemoryBytes (memory_byte poison_memory_byte)
open Vellvm.Semantics.Implementations.Memory (State Framestack Frame
  read_byte_raw_mem state_memory_stack Memory_stack_memory Memory_stack_frame_stack
  Memory_stack_heap free_frame_memory add_all_to_frame memory_bytes_to_bytes mkMemoryStack)
open _root_.LLVM2Lean.IR (BlockMeta Mem BlockId Ptr ListRel)

attribute [local instance] IPZ IPZTheory

/-! ## Extending the map -/

/-- `μ` with allocation `aid` mapped to block `b` at Vellvm address `base`, of Vellvm size `n`.
The padding does not change. -/
def MemMap.extend (μ : MemMap) (aid : N) (b : BlockId) (base : Z) (n : Nat) : MemMap where
  ι := ⟨fun x => if x = aid then some (b, base) else μ.ι.blockOf x⟩
  size := fun x => if x = aid then n else μ.size x
  pad := μ.pad
  vo := μ.vo

/-- Adding a fresh allocation (neither mapped nor Vellvm-only) is an extension. -/
theorem MemMap.le_extend {μ : MemMap} {aid : N} (h : μ.ι.blockOf aid = none) (hvo : μ.vo aid = false)
    (b : BlockId) (base : Z) (n : Nat) : μ.Le (μ.extend aid b base n) := by
  refine ⟨fun x e hx => ?_, fun x e hx => ?_, rfl, fun x hx => ?_⟩
  · by_cases hxa : x = aid
    · subst hxa; rw [h] at hx; cases hx
    · simp [MemMap.extend, hxa, hx]
  · by_cases hxa : x = aid
    · subst hxa; rw [h] at hx; cases hx
    · simp [MemMap.extend, hxa]
  · by_cases hxa : x = aid
    · subst hxa; exact absurd hx.1 (by simp [hvo])
    · exact ⟨hx.1, by simp [MemMap.extend, hxa, hx.2]⟩

/-- The byte relation survives an extension of the pointer map. -/
theorem ByteRel.mono {ι ι' : PtrMap} (h : ∀ aid e, ι.blockOf aid = some e → ι'.blockOf aid = some e)
    {mb : memory_byte} {lb : LLVM2Lean.IR.Byte} : ByteRel ι mb lb → ByteRel ι' mb lb := by
  have hp : ∀ {p q}, PtrRel ι p q → PtrRel ι' p q := by
    intro p q hp
    cases hp with
    | alloc a aid b base hb => exact .alloc a aid b base (h _ _ hb)
    | nullBlock a => exact .nullBlock a
    | noprovNil a r s st => exact .noprovNil a r s st
    | noprovWild a r s st => exact .noprovWild a r s st
    | nullBlockWild a => exact .nullBlockWild a
  intro hb
  cases hb with
  | int x => exact .int x
  | frag p q i hi hr => exact .frag p q i hi (hp hr)
  | noprov p a r s i hi hr => exact .noprov p a r s i hi (hp hr)
  | mixed bits v pm hl hb => exact .mixed bits v pm hl hb

/-- The cell relation survives an extension of the map. -/
theorem CellRel.mono {μ μ' : MemMap} (h : μ.Le μ') {b : BlockId} {k : BlockMeta} {o : Nat}
    {mb : memory_byte} {lb : LLVM2Lean.IR.Byte} : CellRel μ b k o mb lb → CellRel μ' b k o mb lb := by
  rintro (hb | ⟨hpad, hk, hpo, hl⟩)
  · exact .inl (ByteRel.mono h.ι hb)
  · exact .inr ⟨h.pad ▸ hpad, hk, ByteRel.mono h.ι hpo, hl⟩

/-! ## Vellvm's state changes -/

section VState

/-- Vellvm's state after `Mempush`: an empty innermost frame. -/
def VState.push (s : VState) : VState :=
  { state_memory_stack :=
      { Memory_stack_memory := Memory_stack_memory (state_memory_stack s)
        Memory_stack_frame_stack := .Snoc (Memory_stack_frame_stack (state_memory_stack s)) []
        Memory_stack_heap := Memory_stack_heap (state_memory_stack s) }
    state_provenance := s.state_provenance }

/-- Vellvm's state after a successful `Mempop`: the innermost frame dropped and the bytes at its
addresses deleted (`free_frame_memory`); `none` on the last frame (Vellvm's error). -/
def VState.pop (s : VState) : Option VState :=
  match Memory_stack_frame_stack (state_memory_stack s) with
  | .Singleton _ => none
  | .Snoc fs f => some
    { state_memory_stack :=
        { Memory_stack_memory := free_frame_memory f (Memory_stack_memory (state_memory_stack s))
          Memory_stack_frame_stack := fs
          Memory_stack_heap := Memory_stack_heap (state_memory_stack s) }
      state_provenance := s.state_provenance }

/-- The pointers of the bytes of an allocation `aid` of `n` bytes at `addr`
(`get_consecutive_ptrs` of `int_to_ptr addr (allocation_id_to_prov (some aid))`). -/
def allocPtrs (aid : N) (addr : Z) (n : Nat) : List VPtr :=
  (List.range n).map fun i : Nat => (Z.ofInt (addr.toInt + (i : Int)), some [aid])

/-- Vellvm's state after `add_block_to_stack (some aid)` of the bytes `bytes` at `addr`: the bytes
written at `addr, addr + 1, …` with allocation `aid`, their addresses added to the innermost frame.
The provenance counter is left as it is; `MemRel` does not read it. -/
def VState.allocStack (s : VState) (aid : N) (addr : Z) (bytes : List memory_byte) : VState :=
  let ms := state_memory_stack s
  let ms' := add_all_to_frame (allocPtrs aid addr bytes.length)
    { Memory_stack_memory := Vellvm.Utils.IntMaps.add_all_index_acc
        (memory_bytes_to_bytes (some aid) bytes) addr (Memory_stack_memory ms)
      Memory_stack_frame_stack := Memory_stack_frame_stack ms
      Memory_stack_heap := Memory_stack_heap ms }
  { state_memory_stack := ms', state_provenance := s.state_provenance }

/-- Reading after `free_frame_memory`: the frame's addresses have no byte. -/
private theorem find_remove {α} (k a : Z) (M : Vellvm.Utils.IntMaps.IM.t α) :
    Vellvm.Utils.IntMaps.IM.find a (Vellvm.Utils.IntMaps.IM.remove k M) =
      if k = a then none else Vellvm.Utils.IntMaps.IM.find a M := by
  have (M : Std.TreeMap Vellvm.Utils.IntMaps.IM.key α Vellvm.Utils.IntMaps.IM.cmp) :
      (M.erase k).get? a = if k = a then none else M.get? a := by
    rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase, Std.TreeMap.get?_eq_getElem?]
    simp only [Std.LawfulEqCmp.compare_eq_iff_eq]
  exact this M

theorem read_free_frame_memory (f : List VPtr) (M) (a : Z) :
    read_byte_raw_mem (free_frame_memory f M) a =
      if ∃ p ∈ f, p.1 = a then none else read_byte_raw_mem M a := by
  induction f generalizing M with
  | nil => simp [free_frame_memory]
  | cons p f ih =>
    show read_byte_raw_mem (free_frame_memory f (Vellvm.Utils.IntMaps.delete p.1 M)) a = _
    rw [ih]
    have : read_byte_raw_mem (Vellvm.Utils.IntMaps.delete p.1 M) a =
        if p.1 = a then none else read_byte_raw_mem M a := find_remove _ _ _
    rw [this]
    by_cases h : p.1 = a
    · simp [h]
    · simp only [h, ite_false, List.mem_cons, exists_eq_or_imp, false_or]

/-- **Vellvm's frame invariant** (module docstring): every frame pointer belongs to an allocation
whose byte is at its address, and two frames share no allocation. -/
structure VFrameBytes (s : VState) : Prop where
  bytes : ∀ f ∈ framesV (Memory_stack_frame_stack (state_memory_stack s)), ∀ p ∈ f,
    ∃ aid mb, VPtr.aid? p = some aid ∧
      read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) p.1 = some (mb, some aid)
  disj : (framesV (Memory_stack_frame_stack (state_memory_stack s))).Pairwise
    fun f f' => ∀ p ∈ f, ∀ p' ∈ f', VPtr.aid? p ≠ VPtr.aid? p'

theorem VFrameBytes.push {s : VState} (h : VFrameBytes s) : VFrameBytes s.push := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · intro f hf p hp
    simp only [VState.push, framesV, List.mem_cons] at hf
    rcases hf with rfl | hf
    · simp at hp
    · exact h1 f hf p hp
  · simp only [VState.push, framesV]
    exact List.Pairwise.cons (by simp) h2

theorem VFrameBytes.pop {s s' : VState} (h : VFrameBytes s) (hp : s.pop = some s') :
    VFrameBytes s' := by
  obtain ⟨h1, h2⟩ := h
  unfold VState.pop at hp
  split at hp
  · cases hp
  rename_i fs f hst
  cases hp
  rw [hst] at h1 h2
  simp only [framesV, List.pairwise_cons] at h1 h2
  refine ⟨fun g hg p hp => ?_, h2.2⟩
  obtain ⟨aid, mb, ha, hr⟩ := h1 g (.tail _ hg) p hp
  refine ⟨aid, mb, ha, ?_⟩
  show read_byte_raw_mem (free_frame_memory f _) p.1 = _
  rw [read_free_frame_memory]
  split
  · rename_i hex; obtain ⟨q, hq, hqa⟩ := hex
    obtain ⟨aid', mb', ha', hr'⟩ := h1 f (.head _) q hq
    rw [hqa, hr] at hr'; cases hr'
    exact absurd (ha.trans ha'.symm) (h2.1 g hg q hq p hp).symm
  · exact hr

/-- A fresh allocation (in no frame) at fresh addresses (no byte at `addr + i`,
`i < bytes.length`). -/
private theorem find_add {α} (k a : Z) (v : α) (M : Vellvm.Utils.IntMaps.IM.t α) :
    Vellvm.Utils.IntMaps.IM.find a (Vellvm.Utils.IntMaps.IM.add k v M) =
      if k = a then some v else Vellvm.Utils.IntMaps.IM.find a M := by
  have (M : Std.TreeMap Vellvm.Utils.IntMaps.IM.key α Vellvm.Utils.IntMaps.IM.cmp) :
      (M.insert k v).get? a = if k = a then some v else M.get? a := by
    rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, Std.TreeMap.get?_eq_getElem?]
    simp only [Std.LawfulEqCmp.compare_eq_iff_eq]
  exact this M

private theorem map_acc_go_eq {A B} (f : A → B) (l : List A) (acc : List B) :
    Vellvm.Utils.ListUtil.map_acc_go f l acc = acc.reverse ++ l.map f := by
  induction l generalizing acc with
  | nil => simp [Vellvm.Utils.ListUtil.map_acc_go]
  | cons a l ih => simp [Vellvm.Utils.ListUtil.map_acc_go, ih]

theorem memory_bytes_to_bytes_eq (aid) (bytes : List memory_byte) :
    memory_bytes_to_bytes aid bytes = bytes.map fun b => (b, aid) := by
  simp [memory_bytes_to_bytes, Vellvm.Utils.ListUtil.map_acc, map_acc_go_eq]

private theorem toInt_add_one (i : Z) : (Z.add i (Zpos xH)).toInt = i.toInt + 1 := by
  rw [Z.toInt_add]; rfl

theorem find_add_all_index_acc_out {α} (vs : List α) (i : Z) (M) (a : Z)
    (ha : ∀ j < vs.length, a ≠ Z.ofInt (i.toInt + j)) :
    Vellvm.Utils.IntMaps.IM.find a (Vellvm.Utils.IntMaps.add_all_index_acc vs i M) =
      Vellvm.Utils.IntMaps.IM.find a M := by
  induction vs generalizing i M with
  | nil => rfl
  | cons v tl ih =>
    show Vellvm.Utils.IntMaps.IM.find a (Vellvm.Utils.IntMaps.add_all_index_acc tl _ _) = _
    have hia : ¬ i = a := by
      intro h; apply ha 0 (by simp); subst h; exact Z.toInt_inj (by rw [Z.toInt_ofInt]; simp)
    rw [ih]
    · show Vellvm.Utils.IntMaps.IM.find a (Vellvm.Utils.IntMaps.IM.add i v M) = _
      rw [find_add]; simp only [hia, ite_false]
    · intro j hj h; apply ha (j + 1) (by simp; omega)
      rw [h, toInt_add_one]; congr 1; push_cast; omega

theorem find_add_all_index_acc_in {α} (vs : List α) (i : Z) (M) (j : Nat) (hj : j < vs.length) :
    Vellvm.Utils.IntMaps.IM.find (Z.ofInt (i.toInt + j))
      (Vellvm.Utils.IntMaps.add_all_index_acc vs i M) = some vs[j] := by
  induction vs generalizing i M j with
  | nil => simp at hj
  | cons v tl ih =>
    show Vellvm.Utils.IntMaps.IM.find _ (Vellvm.Utils.IntMaps.add_all_index_acc tl _ _) = _
    cases j with
    | zero =>
      rw [find_add_all_index_acc_out]
      · show Vellvm.Utils.IntMaps.IM.find _ (Vellvm.Utils.IntMaps.IM.add i v M) = _
        have hi : i = Z.ofInt (i.toInt + ((0 : Nat) : Int)) := Z.toInt_inj (by rw [Z.toInt_ofInt]; simp)
        rw [find_add, ← hi]; simp
      · intro j' hj' h
        have := congrArg Z.toInt h
        rw [Z.toInt_ofInt, Z.toInt_ofInt, toInt_add_one] at this; omega
    | succ j =>
      have := ih (Z.add i (Zpos xH)) (Vellvm.Utils.IntMaps.IM.add i v M) j (by simpa using hj)
      rw [toInt_add_one] at this
      simp only [List.getElem_cons_succ]
      rw [← this]; congr 2; push_cast; omega

theorem add_all_to_frame_snoc (ks : List VPtr) (M fs f H) :
    add_all_to_frame ks (mkMemoryStack M (.Snoc fs f) H) =
      mkMemoryStack M (.Snoc fs (ks.reverse ++ f)) H := by
  revert f
  induction ks with
  | nil => intro f; rfl
  | cons k ks ih =>
    intro f
    show add_all_to_frame ks (mkMemoryStack M (.Snoc fs (k :: f)) H) = _
    rw [ih]; simp

theorem add_all_to_frame_mem (ks : List VPtr) (ms) :
    Memory_stack_memory (add_all_to_frame ks ms) = Memory_stack_memory ms ∧
    Memory_stack_heap (add_all_to_frame ks ms) = Memory_stack_heap ms := by
  induction ks generalizing ms with
  | nil => exact ⟨rfl, rfl⟩
  | cons k ks ih =>
    obtain ⟨h1, h2⟩ := ih (Vellvm.Semantics.Implementations.Memory.add_to_frame ms k)
    refine ⟨h1.trans ?_, h2.trans ?_⟩ <;>
    · obtain ⟨M, st, H⟩ := ms; cases st <;> rfl

theorem allocStack_mem (s : VState) (aid addr bytes) :
    Memory_stack_memory (state_memory_stack (s.allocStack aid addr bytes)) =
      Vellvm.Utils.IntMaps.add_all_index_acc (memory_bytes_to_bytes (some aid) bytes) addr
        (Memory_stack_memory (state_memory_stack s)) :=
  (add_all_to_frame_mem _ _).1

theorem allocStack_heap (s : VState) (aid addr bytes) :
    Memory_stack_heap (state_memory_stack (s.allocStack aid addr bytes)) =
      Memory_stack_heap (state_memory_stack s) :=
  (add_all_to_frame_mem _ _).2

theorem allocStack_frames (s : VState) (aid addr bytes) {fs f}
    (h : Memory_stack_frame_stack (state_memory_stack s) = .Snoc fs f) :
    framesV (Memory_stack_frame_stack (state_memory_stack (s.allocStack aid addr bytes))) =
      ((allocPtrs aid addr bytes.length).reverse ++ f) :: framesV fs := by
  unfold VState.allocStack
  simp only
  rw [h]
  rw [show ({ Memory_stack_memory := _, Memory_stack_frame_stack := .Snoc fs f, Memory_stack_heap := _ } :
    Vellvm.Semantics.Implementations.Memory.Memory_stack) = mkMemoryStack _ (.Snoc fs f) _ from rfl,
    add_all_to_frame_snoc]
  rfl

/-- Reading after `allocStack`: the new range holds the bytes with allocation `aid`. -/
theorem read_allocStack_in (s : VState) (aid addr bytes) (j : Nat) (hj : j < bytes.length) :
    read_byte_raw_mem (Memory_stack_memory (state_memory_stack (s.allocStack aid addr bytes)))
      (Z.ofInt (addr.toInt + j)) = some (bytes[j], some aid) := by
  rw [allocStack_mem]
  have := find_add_all_index_acc_in (memory_bytes_to_bytes (some aid) bytes) addr
    (Memory_stack_memory (state_memory_stack s)) j (by simpa [memory_bytes_to_bytes_eq] using hj)
  refine this.trans ?_
  simp [memory_bytes_to_bytes_eq]

theorem read_allocStack_out (s : VState) (aid addr bytes) (a : Z)
    (ha : ∀ j : Nat, j < bytes.length → a ≠ Z.ofInt (addr.toInt + j)) :
    read_byte_raw_mem (Memory_stack_memory (state_memory_stack (s.allocStack aid addr bytes))) a =
      read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) a := by
  rw [allocStack_mem]
  exact find_add_all_index_acc_out _ _ _ _ (by simpa [memory_bytes_to_bytes_eq] using ha)

theorem mem_allocPtrs {aid addr n} {p : VPtr} :
    p ∈ allocPtrs aid addr n ↔ ∃ i < n, p = (Z.ofInt (addr.toInt + i), some [aid]) := by
  simp [allocPtrs, eq_comm]

theorem VFrameBytes.alloc {s : VState} (h : VFrameBytes s) (aid : N)
    (haid : ∀ f ∈ framesV (Memory_stack_frame_stack (state_memory_stack s)), ∀ p ∈ f,
      VPtr.aid? p ≠ some aid)
    (hfr : ∃ fs f, Memory_stack_frame_stack (state_memory_stack s) = .Snoc fs f) (addr : Z)
    (bytes : List memory_byte)
    (hfree : ∀ i < bytes.length,
      read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) (Z.ofInt (addr.toInt + i)) =
        none) :
    VFrameBytes (s.allocStack aid addr bytes) := by
  obtain ⟨fs, f, hst⟩ := hfr
  obtain ⟨h1, h2⟩ := h
  rw [hst] at h1 h2 haid
  have hold : ∀ g ∈ framesV (.Snoc fs f), ∀ p ∈ g, ∃ aid' mb, VPtr.aid? p = some aid' ∧
      read_byte_raw_mem (Memory_stack_memory (state_memory_stack (s.allocStack aid addr bytes))) p.1
        = some (mb, some aid') := by
    intro g hg p hp
    obtain ⟨aid', mb, ha, hr⟩ := h1 g hg p hp
    refine ⟨aid', mb, ha, ?_⟩
    rw [read_allocStack_out]; · exact hr
    intro j hj he; rw [he, hfree j hj] at hr; cases hr
  refine ⟨?_, ?_⟩
  · rw [allocStack_frames s aid addr bytes hst]
    intro g hg p hp
    simp only [List.mem_cons] at hg
    rcases hg with rfl | hg
    · rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨i, hi, rfl⟩ := mem_allocPtrs.1 (List.mem_reverse.1 hp)
        exact ⟨aid, bytes[i], rfl, read_allocStack_in s aid addr bytes i hi⟩
      · exact hold f (by simp [framesV]) p hp
    · exact hold g (by simp [framesV, hg]) p hp
  · rw [allocStack_frames s aid addr bytes hst]
    simp only [framesV, List.pairwise_cons] at h2 ⊢
    refine ⟨fun g hg p hp q hq => ?_, h2.2⟩
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨i, hi, rfl⟩ := mem_allocPtrs.1 (List.mem_reverse.1 hp)
      exact fun he => haid g (by simp [framesV, hg]) q hq he.symm
    · exact h2.1 g hg p hp q hq

end VState

/-! ## `MemRel` across the state changes -/

/-- The frame and heap relations only read the block records. -/
theorem FrameRel.congr {ι : PtrMap} {vo : N → Bool} {m m' : Mem} (hm : ∀ b, m'.meta? b = m.meta? b) {f fr fr'}
    (h : FrameRel ι vo m f fr) (hb : fr'.blks = fr.blks) : FrameRel ι vo m' f fr' := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun p hp => ?_, fun b hb' hs => ?_⟩
  · rcases h1 p hp with h | ⟨aid, b, base, a, c, d⟩
    · exact .inl h
    · exact .inr ⟨aid, b, base, a, c, hb ▸ d⟩
  · obtain ⟨k, hk, hs⟩ := hs
    exact h2 b (hb ▸ hb') ⟨k, (hm b) ▸ hk, hs⟩

theorem ListRel_frames_congr {ι : PtrMap} {vo : N → Bool} {m m' : Mem} (hm : ∀ b, m'.meta? b = m.meta? b) :
    ∀ {fs : List (List VPtr)} {l l' : List LLVM2Lean.IR.Frame}, LLVM2Lean.IR.ListRel (FrameRel ι vo m) fs l →
    l'.map (·.blks) = l.map (·.blks) → LLVM2Lean.IR.ListRel (FrameRel ι vo m') fs l'
  | _, _, [], .nil, _ => .nil
  | _, _, _ :: _, .nil, h => by simp at h
  | _, _, [], .cons _ _, h => by simp at h
  | _, _, _ :: _, .cons hr hrs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact .cons (hr.congr hm h.1) (ListRel_frames_congr hm hrs h.2)

theorem HeapRel.congr {ι : PtrMap} {m m' : Mem} (hm : ∀ b, m'.meta? b = m.meta? b) {h}
    (hh : HeapRel ι h m) : HeapRel ι h m' := by
  obtain ⟨h1, h2⟩ := hh
  refine ⟨fun r ps hr p hp => ?_, fun b k fam hk => h2 b k fam ((hm b) ▸ hk)⟩
  obtain ⟨aid, b, k, fam, a, c, d, e⟩ := h1 r ps hr p hp
  exact ⟨aid, b, k, fam, a, c, (hm b).trans d, e⟩


theorem FrameRel.congr2 {ι : PtrMap} {vo : N → Bool} {m m' : Mem} (hs : ∀ b, memSized m' b → memSized m b) {f fr fr'}
    (h : FrameRel ι vo m f fr) (hb : fr'.blks = fr.blks) : FrameRel ι vo m' f fr' := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun p hp => ?_, fun b hb' hsz => h2 b (hb ▸ hb') (hs b hsz)⟩
  rcases h1 p hp with h | ⟨aid, b, base, a, c, d⟩
  · exact .inl h
  · exact .inr ⟨aid, b, base, a, c, hb ▸ d⟩

theorem ListRel_frames_congr2 {ι : PtrMap} {vo : N → Bool} {m m' : Mem} (hs : ∀ b, memSized m' b → memSized m b) :
    ∀ {fs : List (List VPtr)} {l l' : List LLVM2Lean.IR.Frame}, LLVM2Lean.IR.ListRel (FrameRel ι vo m) fs l →
    l'.map (·.blks) = l.map (·.blks) → LLVM2Lean.IR.ListRel (FrameRel ι vo m') fs l'
  | _, _, [], .nil, _ => .nil
  | _, _, _ :: _, .nil, h => by simp at h
  | _, _, [], .cons _ _, h => by simp at h
  | _, _, _ :: _, .cons hr hrs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact .cons (hr.congr2 hs h.1) (ListRel_frames_congr2 hs hrs h.2)

theorem framesV_snoc {st : @Framestack Vellvm.Semantics.Implementations.ParamsV.ParamsV}
    {f : List VPtr} {rest : List (List VPtr)} (h : framesV st = f :: rest) (hr : rest ≠ []) :
    ∃ st', st = .Snoc st' f ∧ framesV st' = rest := by
  cases st with
  | Singleton f' => simp [framesV] at h; exact absurd h.2.symm (Ne.symm hr)
  | Snoc st' f' => simp [framesV] at h; exact ⟨st', by rw [h.1], h.2⟩

/-- `MemRel` only reads the memory stack, not Vellvm's provenance counter. -/
theorem MemRel.of_memory_stack {μ : MemMap} {s s' : VState} {m : Mem}
    (h : state_memory_stack s' = state_memory_stack s) (hmem : MemRel μ s m) : MemRel μ s' m := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hmem
  exact ⟨h1, h2, by rw [h]; exact h3, by rw [h]; exact h4, h5, by rw [h]; exact h6, by rw [h]; exact h7⟩

/-- `MemRel` only reads LLVM2Lean's blocks, contents and the blocks of its frames (not the stack
budget, `used`/`usedAt`, which `Mem.charge` and `pushFrameB` change). -/
theorem MemRel.congr_L {μ : MemMap} {s : VState} {m m' : Mem} (hmem : MemRel μ s m)
    (hb : m'.blocks = m.blocks) (hc : m'.contents = m.contents)
    (hf : m'.frames.map (·.blks) = m.frames.map (·.blks)) : MemRel μ s m' := by
  have hm : ∀ b, m'.meta? b = m.meta? b := fun b => by simp [Mem.meta?, hb]
  have hby : ∀ b o, m'.byteAt b o = m.byteAt b o := fun b o => by simp [Mem.byteAt, hc]
  obtain ⟨h1, h2, h3, h4, h5, ⟨fs, g, h6a, h6b, h6c⟩, h7⟩ := hmem
  refine ⟨h1, fun aid b base h => (hm b) ▸ h2 aid b base h, fun a mb aid' h => ?_,
    fun aid b base k o h hk => h4 aid b base k o h ((hm b) ▸ hk),
    fun b k hb0 hk => h5 b k hb0 ((hm b) ▸ hk), ⟨fs, g, h6a, ListRel_frames_congr hm h6b hf, h6c⟩,
    h7.congr hm⟩
  rcases h3 a mb aid' h with hvo | ⟨aid, b, base, k, e1, e2, e3, rest⟩
  · exact .inl hvo
  refine .inr ⟨aid, b, base, k, e1, e2, (hm b).trans e3, ?_⟩
  simpa only [hby] using rest

/-- **Function entry**: both sides push an empty frame. -/
theorem MemRel.push {μ : MemMap} {s : VState} {m : Mem} (hmem : MemRel μ s m) :
    MemRel μ s.push m.pushFrame := by
  obtain ⟨h1, h2, h3, h4, h5, ⟨fs, g, h6a, h6b, h6c⟩, h7⟩ := hmem
  exact ⟨h1, h2, h3, h4, h5, ⟨[] :: fs, g, by simp [VState.push, framesV, h6a],
    .cons ⟨by simp, by simp [Mem.pushFrame]⟩ (ListRel_frames_congr (m := m) (m' := m.pushFrame) (fun _ => rfl) h6b rfl), h6c⟩,
    HeapRel.congr (m := m) (m' := m.pushFrame) (fun _ => rfl) h7⟩

/-- **Function exit**: when LLVM2Lean pops a frame, so does Vellvm (the frames correspond), and
the states after the pop are related by the same `μ`. -/
theorem MemRel.pop {μ : MemMap} {s : VState} {m m' : Mem} (hmem : MemRel μ s m) (hw : m.Wf)
    (hv : VFrameBytes s) (hL : m.popFrame = .ok m') :
    ∃ s', s.pop = some s' ∧ MemRel μ s' m' := by
  obtain ⟨fr, frs, hf, hf', -, -, hc, -⟩ := Mem.popFrame_eq_ok hL
  have hmeta := Mem.meta?_popFrame hf hL
  have hby : ∀ b o, m'.byteAt b o = m.byteAt b o := fun b o => by simp [Mem.byteAt, hc]
  obtain ⟨h1, h2, h3, h4, h5, ⟨fs, g, h6a, h6b, h6c⟩, h7⟩ := hmem
  rw [hf] at h6b
  cases h6b with
  | @cons f _ fs' _ hfr hrest =>
  obtain ⟨st', hst, hst'⟩ := framesV_snoc (rest := fs' ++ [g]) h6a (by simp)
  -- `pop` keeps the blocks outside `fr` and ends the ones inside
  have hout : ∀ b, b ∉ fr.blks → m'.meta? b = m.meta? b := fun b hb => by
    rw [hmeta]; cases m.meta? b <;> simp [hb]
  have hin : ∀ b k, b ∈ fr.blks → m.meta? b = some k → m'.meta? b = some { k with live := .dead } :=
    fun b k hb hk => by rw [hmeta, hk]; simp [hb]
  have halive : ∀ b k', m'.meta? b = some k' → k'.live = .alive → b ∉ fr.blks ∧ m.meta? b = some k' := by
    intro b k' hk' hl
    by_cases hb : b ∈ fr.blks
    · rw [hmeta] at hk'
      cases hm : m.meta? b <;> rw [hm] at hk' <;> simp [hb] at hk'
      subst hk'; cases hl
    · exact ⟨hb, (hout b hb).symm.trans hk'⟩
  refine ⟨_, by unfold VState.pop; rw [hst], ?_⟩
  refine ⟨h1, fun aid b base h => ?_, fun a mb aid' h => ?_, fun aid b base k o h hk hl ho => ?_,
    fun b k hb0 hk hl => ?_, ⟨fs', g, hst', ?_, h6c⟩, ?_⟩
  · obtain ⟨k, hk⟩ := h2 aid b base h
    rw [hmeta, hk]; exact ⟨_, rfl⟩
  · simp only [read_free_frame_memory] at h
    split at h
    · cases h
    rcases h3 a mb aid' h with hvo | ⟨aid, b, base, k, e1, e2, e3, e4, e5, e6, e7, e8⟩
    · exact .inl hvo
    by_cases hb : b ∈ fr.blks
    · obtain ⟨k0, hk0, hst0, -, -⟩ := hw.owned fr (by simp [hf]) b hb
      rw [hk0] at e3; cases e3
      exact .inr ⟨aid, b, base, _, e1, e2, hin b _ hb hk0, e4, e5, (fun h => by cases h),
        (fun _ => hst0), (by simp)⟩
    · refine .inr ⟨aid, b, base, k, e1, e2, (hout b hb).trans e3, e4, e5, ?_, e7, e8⟩
      simpa only [hby] using e6
  · obtain ⟨hb, hk0⟩ := halive b k hk hl
    obtain ⟨mb, hmb⟩ := h4 aid b base k o h hk0 hl ho
    refine ⟨mb, ?_⟩
    simp only [read_free_frame_memory]
    split
    rotate_left; · exact hmb
    rename_i hex; obtain ⟨p, hp, hpa⟩ := hex
    exfalso
    obtain ⟨aid₀, mb₀, ha₀, hr₀⟩ := hv.bytes f (by rw [h6a]; simp) p hp
    rw [hpa, hmb] at hr₀
    cases hr₀
    rcases hfr.toL p hp with ⟨aid₁, ha₁, hvo⟩ | ⟨aid₁, b₁, base₁, ha₁, hι₁, hb₁⟩
    · rw [ha₀] at ha₁; cases ha₁; rw [hvo.2] at h; cases h
    rw [ha₀] at ha₁; cases ha₁
    rw [h] at hι₁; cases hι₁
    exact absurd hb₁ hb
  · obtain ⟨-, hk0⟩ := halive b k hk hl
    exact h5 b k hb0 hk0 hl
  · refine ListRel_frames_congr2 (fun b ⟨k', hk', hsz⟩ => ?_) hrest (by rw [hf'])
    rw [hmeta] at hk'
    cases hm : m.meta? b <;> rw [hm] at hk' <;> simp at hk'
    refine ⟨_, hm, ?_⟩
    split at hk' <;> (subst hk'; exact hsz)
  · obtain ⟨t1, t2⟩ := h7
    refine ⟨fun r ps hr p hp => ?_, fun b k fam hk hkind hl hsz => ?_⟩
    · obtain ⟨aid, b, k, fam, a1, a2, a3, a4, a5⟩ := t1 r ps hr p hp
      have hb : b ∉ fr.blks := fun hb => by
        obtain ⟨k0, hk0, hst0, -⟩ := hw.owned fr (by simp [hf]) b hb
        rw [hk0] at a3; cases a3; rw [hst0] at a4; cases a4
      exact ⟨aid, b, k, fam, a1, a2, (hout b hb).trans a3, a4, a5⟩
    · obtain ⟨-, hk0⟩ := halive b k hk hl
      exact t2 b k fam hk0 hkind hl hsz

/-- When LLVM2Lean has no frame to pop (`illFormed`), neither has Vellvm (its error). -/
theorem MemRel.pop_none {μ : MemMap} {s : VState} {m : Mem} (hmem : MemRel μ s m)
    (hL : m.frames = []) : s.pop = none := by
  obtain ⟨-, -, -, -, -, ⟨fs, g, h6a, h6b, -⟩, -⟩ := hmem
  rw [hL] at h6b
  cases h6b
  unfold VState.pop
  split
  · rfl
  · rename_i fs' f h; rw [h] at h6a
    simp [framesV] at h6a
    cases fs' <;> simp [framesV] at h6a

theorem FrameRel.mono {ι ι' : PtrMap} {vo vo' : N → Bool} {m m' : Mem}
    (hι : ∀ aid e, ι.blockOf aid = some e → ι'.blockOf aid = some e)
    (hvo : ∀ aid, VOnly ι vo aid → VOnly ι' vo' aid) {f fr}
    (hs : ∀ b ∈ fr.blks, memSized m' b → memSized m b)
    (h : FrameRel ι vo m f fr) : FrameRel ι' vo' m' f fr := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun p hp => ?_, fun b hb hsz => ?_⟩
  · rcases h1 p hp with ⟨aid, a, v⟩ | ⟨aid, b, base, a, c, d⟩
    · exact .inl ⟨aid, a, hvo _ v⟩
    · exact .inr ⟨aid, b, base, a, hι _ _ c, d⟩
  · obtain ⟨p, hp, aid, base, a, c⟩ := h2 b hb (hs b hb hsz)
    exact ⟨p, hp, aid, base, a, hι _ _ c⟩

theorem ListRel_frames_mono {ι ι' : PtrMap} {vo vo' : N → Bool} {m m' : Mem}
    (hι : ∀ aid e, ι.blockOf aid = some e → ι'.blockOf aid = some e)
    (hvo : ∀ aid, VOnly ι vo aid → VOnly ι' vo' aid) :
    ∀ {fs : List (List VPtr)} {l : List LLVM2Lean.IR.Frame},
    (∀ fr ∈ l, ∀ b ∈ fr.blks, memSized m' b → memSized m b) →
    ListRel (FrameRel ι vo m) fs l → ListRel (FrameRel ι' vo' m') fs l
  | _, _, _, .nil => .nil
  | _, _, hs, .cons hr hrs =>
    .cons (hr.mono hι hvo (hs _ (.head _))) (ListRel_frames_mono hι hvo (fun fr h => hs fr (.tail _ h)) hrs)

/-- `GlobalFrame` along an extension. -/
theorem GlobalFrame.mono {ι ι' : PtrMap} {vo vo' : N → Bool}
    (hι : ∀ aid e, ι.blockOf aid = some e → ι'.blockOf aid = some e)
    (hvo : ∀ aid, VOnly ι vo aid → VOnly ι' vo' aid) {g : List VPtr}
    (h : GlobalFrame ι vo g) : GlobalFrame ι' vo' g := fun p hp => by
  rcases h p hp with ⟨aid, a, v⟩ | ⟨aid, b, base, a, c⟩
  · exact .inl ⟨aid, a, hvo _ v⟩
  · exact .inr ⟨aid, b, base, a, hι _ _ c⟩

/-- **A stack allocation**: Vellvm adds `bytes` (poison, `n = bytes.length` of them) at a fresh
address range `addr …` under a fresh allocation id `aid`, LLVM2Lean allocates an alive stack
block of `size ≥ n` bytes (D-0026), not empty when Vellvm's is not (and conversely); the map
extended by `aid ↦ (q.blk, addr)` of size `n` relates the new states. -/
theorem MemRel.alloc_fresh {μ : MemMap} {s : VState} {m m' : Mem} (hmem : MemRel μ s m)
    (hw : m.Wf) (aid : N) (haid : μ.ι.blockOf aid = none) (hvo : μ.vo aid = false) (addr : Z)
    (bytes : List memory_byte) (hpois : ∀ mb ∈ bytes, mb = poison_memory_byte)
    (hfree : ∀ i < bytes.length,
      read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) (Z.ofInt (addr.toInt + i)) =
        none)
    {size align c : Nat} {q : Ptr} (hL : m.alloca size align false c = .ok (q, m'))
    (hsize : bytes.length ≤ size) (hpos : 0 < size → 0 < bytes.length) :
    MemRel (μ.extend aid q.blk addr bytes.length) (s.allocStack aid addr bytes) m' := by
  -- LLVM2Lean's side
  obtain ⟨hq, -, kq, hkq, hks, -, hkk, hkl, -, -⟩ := LLVMKit.MemOps.alloca_new hL
  simp only [Bool.false_eq_true, ite_false] at hkl
  have hfq : m.meta? q.blk = none := (Mem.alloca_fresh hL).2.1
  have hq0 : q.blk ≠ 0 := by rw [hq]; exact Nat.ne_of_gt hw.nonnull
  have hmo : ∀ b, b ≠ q.blk → m'.meta? b = m.meta? b := fun b hb => Mem.meta?_alloca hL hb
  have hne : ∀ b k, m.meta? b = some k → b ≠ q.blk := fun b k hk he => by
    rw [he, hfq] at hk; cases hk
  have hby : ∀ b o, m'.byteAt b o = m.byteAt b o := LLVMKit.MemOps.byteAt_alloca hL
  obtain ⟨fr, frs, x, hfr, -, -, -, hm'⟩ := Mem.alloca_eq_ok hL
  have hframes : m'.frames = { fr with blks := m.blocks.size :: fr.blks } :: frs := by rw [hm']
  have hqb : q.blk = m.blocks.size := by rw [hq]
  rw [← hqb] at hframes
  -- the map
  have hle := MemMap.le_extend haid hvo q.blk addr bytes.length
  have hιx : ∀ x, x ≠ aid → (μ.extend aid q.blk addr bytes.length).ι.blockOf x = μ.ι.blockOf x := fun x hx => by
    simp [MemMap.extend, hx]
  have hsx : ∀ x, x ≠ aid → (μ.extend aid q.blk addr bytes.length).size x = μ.size x := fun x hx => by
    simp [MemMap.extend, hx]
  have hιa : (μ.extend aid q.blk addr bytes.length).ι.blockOf aid = some (q.blk, addr) := by simp [MemMap.extend]
  have hsa : (μ.extend aid q.blk addr bytes.length).size aid = bytes.length := by simp [MemMap.extend]
  have hxa : ∀ x e, μ.ι.blockOf x = some e → x ≠ aid := fun x e hx he => by
    rw [he, haid] at hx; cases hx
  have hoff : ∀ j : Nat, (Z.ofInt (addr.toInt + j)).toInt - addr.toInt = j := fun j => by
    rw [Z.toInt_ofInt]; omega
  obtain ⟨h1, h2, h3, h4, h5, ⟨fs, g, h6a, h6b, h6c⟩, h7⟩ := hmem
  refine ⟨⟨fun x b base hx => ?_, fun x x' b base base' hx hx' => ?_⟩, fun x b base hx => ?_,
    fun a mb aid' ha => ?_, fun x b base k o hx hk hl ho => ?_, fun b k hb0 hk hl hsz hcp => ?_,
    ?_, ?_⟩
  · -- inj: not the null block
    by_cases hxa' : x = aid
    · subst hxa'; rw [hιa] at hx; cases hx; exact hq0
    · rw [hιx x hxa'] at hx; exact h1.1 x b base hx
  · -- inj: injective
    by_cases e1 : x = aid <;> by_cases e2 : x' = aid
    · rw [e1, e2]
    · subst e1; rw [hιa] at hx; cases hx; rw [hιx x' e2] at hx'
      obtain ⟨k, hk⟩ := h2 x' _ _ hx'; rw [hfq] at hk; cases hk
    · subst e2; rw [hιa] at hx'; cases hx'; rw [hιx x e1] at hx
      obtain ⟨k, hk⟩ := h2 x _ _ hx; rw [hfq] at hk; cases hk
    · rw [hιx x e1] at hx; rw [hιx x' e2] at hx'; exact h1.2 x x' b base base' hx hx'
  · -- mapped
    by_cases hxa' : x = aid
    · subst hxa'; rw [hιa] at hx; cases hx; exact ⟨kq, hkq⟩
    · rw [hιx x hxa'] at hx; obtain ⟨k, hk⟩ := h2 x b base hx
      exact ⟨k, (hmo b (hne b k hk)).trans hk⟩
  · -- bytesV
    by_cases hin : ∃ j : Nat, j < bytes.length ∧ a = Z.ofInt (addr.toInt + j)
    · obtain ⟨j, hj, rfl⟩ := hin
      rw [read_allocStack_in s aid addr bytes j hj] at ha
      cases ha
      refine .inr ⟨aid, q.blk, addr, kq, rfl, hιa, hkq, ?_, ?_, fun _ => ?_, (fun h => by rw [hkl] at h; cases h),
        (by rw [hkl]; simp)⟩
      · rw [Z.toInt_ofInt]; omega
      · rw [hoff, hsa]; simpa using hj
      · rw [hoff]; simp only [Int.toNat_natCast]
        rw [ite_eq_left_of_eq_true _ _ (eq_true (by rw [hks]; omega))]
        left
        rw [hpois _ (List.getElem_mem hj), LLVMKit.MemOps.byteAt_alloca_self hw hL]
        exact ByteRel.poison _ 0
    · have hout : ∀ j : Nat, j < bytes.length → a ≠ Z.ofInt (addr.toInt + j) := fun j hj he => hin ⟨j, hj, he⟩
      rw [read_allocStack_out s aid addr bytes a hout] at ha
      rcases h3 a mb aid' ha with ⟨x, e1, hvx⟩ | ⟨x, b, base, k, e1, e2, e3, e4, e5, e6, e7, e8⟩
      · exact .inl ⟨x, e1, hle.vo x hvx⟩
      have hx := hxa x _ e2
      have hb := hne b k e3
      refine .inr ⟨x, b, base, k, e1, (hιx x hx).trans e2, (hmo b hb).trans e3, e4, (by rw [hsx x hx]; exact e5),
        fun hl => ?_, e7, e8⟩
      have := e6 hl
      rw [hby]
      split at this
      · rename_i hc; rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]; exact CellRel.mono hle this
      · rename_i hc; rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]; exact this
  · -- bytesL
    by_cases hxa' : x = aid
    · subst hxa'; rw [hιa] at hx; cases hx; rw [hsa] at ho
      exact ⟨_, read_allocStack_in s x addr bytes o ho⟩
    · rw [hιx x hxa'] at hx; rw [hsx x hxa'] at ho
      obtain ⟨k0, hk0⟩ := h2 x b base hx
      have hb := hne b k0 hk0
      rw [hmo b hb] at hk
      obtain ⟨mb, hmb⟩ := h4 x b base k o hx hk hl ho
      refine ⟨mb, ?_⟩
      rw [read_allocStack_out]; · exact hmb
      intro j hj he; rw [he, hfree j hj] at hmb; cases hmb
  · -- alive
    by_cases hb : b = q.blk
    · subst hb; exact ⟨aid, addr, hιa⟩
    · rw [hmo b hb] at hk
      obtain ⟨x, base, hx⟩ := h5 b k hb0 hk hl hsz hcp
      exact ⟨x, base, hle.ι x _ hx⟩
  · -- frames
    rw [hfr] at h6b
    cases h6b with
    | @cons f0 _ fs' _ hf0 hrest =>
    obtain ⟨st, hst, hst'⟩ := framesV_snoc (rest := fs' ++ [g]) h6a (by simp)
    refine ⟨((allocPtrs aid addr bytes.length).reverse ++ f0) :: fs', g, ?_, ?_, ?_⟩
    · rw [allocStack_frames s aid addr bytes hst, hst']; rfl
    · rw [hframes]
      refine .cons ⟨fun p hp => ?_, fun b hb hsz => ?_⟩ ?_
      · rcases List.mem_append.1 hp with hp | hp
        · obtain ⟨i, -, rfl⟩ := mem_allocPtrs.1 (List.mem_reverse.1 hp)
          exact .inr ⟨aid, q.blk, addr, rfl, hιa, .head _⟩
        · rcases hf0.toL p hp with ⟨x, a1, v⟩ | ⟨x, b, base, a1, a2, a3⟩
          · exact .inl ⟨x, a1, hle.vo x v⟩
          · exact .inr ⟨x, b, base, a1, hle.ι _ _ a2, .tail _ a3⟩
      · rcases List.mem_cons.1 hb with rfl | hb
        · obtain ⟨k, hk, hsz⟩ := hsz
          rw [hkq] at hk; cases hk
          have := hpos (hks ▸ hsz)
          refine ⟨(Z.ofInt (addr.toInt + ((0 : Nat) : Int)), some [aid]), ?_, aid, addr, rfl, hιa⟩
          exact List.mem_append_left _ (List.mem_reverse.2 (mem_allocPtrs.2 ⟨0, this, rfl⟩))
        · obtain ⟨k, hk, hsz⟩ := hsz
          obtain ⟨k0, hk0, -⟩ := hw.owned fr (by simp [hfr]) b hb
          rw [hmo b (hne b k0 hk0)] at hk
          obtain ⟨p, hp, x, base, a1, a2⟩ := hf0.toV b hb ⟨k, hk, hsz⟩
          exact ⟨p, List.mem_append_right _ hp, x, base, a1, hle.ι _ _ a2⟩
      · refine ListRel_frames_mono hle.ι hle.vo (fun fr' hfr' b hb ⟨k, hk, hsz⟩ => ?_) hrest
        obtain ⟨k0, hk0, -⟩ := hw.owned fr' (by simp [hfr, hfr']) b hb
        rw [hmo b (hne b k0 hk0)] at hk
        exact ⟨k, hk, hsz⟩
    · exact GlobalFrame.mono hle.ι hle.vo h6c
  · -- heap
    rw [allocStack_heap]
    obtain ⟨t1, t2⟩ := h7
    refine ⟨fun r ps hr p hp => ?_, fun b k fam hk hkind hl hsz => ?_⟩
    · obtain ⟨x, b, k, fam, a1, a2, a3, a4, a5⟩ := t1 r ps hr p hp
      exact ⟨x, b, k, fam, a1, hle.ι _ _ a2, (hmo b (hne b k a3)).trans a3, a4, a5⟩
    · by_cases hb : b = q.blk
      · subst hb; rw [hkq] at hk; cases hk; rw [hkk] at hkind; cases hkind
      · rw [hmo b hb] at hk
        obtain ⟨x, r, ps, a1, a2, a3⟩ := t2 b k fam hk hkind hl hsz
        exact ⟨x, r, ps, hle.ι _ _ a1, a2, a3⟩

/-- The pointer to the new allocation is related to LLVM2Lean's (offset 0). -/
theorem MemRel.alloc_fresh_ptr (μ : MemMap) (aid : N) (b : BlockId) (addr : Z) (n : Nat) :
    PtrRel (μ.extend aid b addr n).ι (addr, some [aid]) (.val ⟨b, 0, []⟩) := by
  have := PtrRel.alloc (ι := (μ.extend aid b addr n).ι) addr aid b addr (by simp [MemMap.extend])
  simpa using this

/-! ## Writing a range of one allocation -/

/-- **A write of `lbs.length` bytes at offset `o` of one alive allocation** (store, `memset`,
`memcpy`'s destination): Vellvm's state `s'` differs from `s` only in the bytes at addresses
`[base + o, base + o + lbs.length)`, bytes of allocation `aid` before (`hpre`, the check of
Vellvm's `Write_byte`) and after (`hin`, which keeps the byte's allocation), whose new bytes
are related by `CellRel` to the bytes `lbs` LLVM2Lean writes at offset `o` of block `b`
(`Mem.writeBytes`). The range is inside Vellvm's allocation (`μ.size aid`) and LLVM2Lean's block.
Frames and heap roots do not change. `μ` does not change. -/
theorem MemRel.update_range {μ : MemMap} {s s' : VState} {m : Mem} (hmem : MemRel μ s m)
    {aid : N} {b : BlockId} {base : Z} (hι : μ.ι.blockOf aid = some (b, base))
    {k : BlockMeta} (hk : m.meta? b = some k) (hal : k.live = .alive)
    (o : Nat) (lbs : List LLVM2Lean.IR.Byte)
    (hsz : o + lbs.length ≤ μ.size aid) (hksz : o + lbs.length ≤ k.size)
    (hin : ∀ a : Z, base.toInt + o ≤ a.toInt → a.toInt < base.toInt + o + lbs.length →
      ∃ mb, read_byte_raw_mem (Memory_stack_memory (state_memory_stack s')) a = some (mb, some aid) ∧
        CellRel μ b k (a.toInt - base.toInt).toNat mb
          (lbs.getD ((a.toInt - base.toInt).toNat - o) LLVM2Lean.IR.Byte.poison))
    (hpre : ∀ a : Z, base.toInt + o ≤ a.toInt → a.toInt < base.toInt + o + lbs.length →
      ∃ mb, read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) a = some (mb, some aid))
    (hout : ∀ a : Z, a.toInt < base.toInt + o ∨ base.toInt + o + lbs.length ≤ a.toInt →
      read_byte_raw_mem (Memory_stack_memory (state_memory_stack s')) a =
        read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) a)
    (hfs : Memory_stack_frame_stack (state_memory_stack s') =
      Memory_stack_frame_stack (state_memory_stack s))
    (hheap : Memory_stack_heap (state_memory_stack s') = Memory_stack_heap (state_memory_stack s)) :
    MemRel μ s' (m.writeBytes b o lbs) := by
  have hm : ∀ b', (m.writeBytes b o lbs).meta? b' = m.meta? b' := fun _ => rfl
  obtain ⟨h1, h2, h3, h4, h5, ⟨fs, g, h6a, h6b, h6c⟩, h7⟩ := hmem
  refine ⟨h1, h2, fun a mb aid' hr => ?_, fun aid0 b0 base0 k0 o' hι0 hk0 hl0 ho' => ?_, h5,
    ⟨fs, g, by rw [hfs]; exact h6a, ListRel_frames_congr hm h6b rfl, h6c⟩,
    by rw [hheap]; exact h7.congr hm⟩
  · by_cases hr' : base.toInt + o ≤ a.toInt ∧ a.toInt < base.toInt + o + lbs.length
    · obtain ⟨mb', hrd, hc⟩ := hin a hr'.1 hr'.2
      rw [hrd] at hr; cases hr
      refine .inr ⟨aid, b, base, k, rfl, hι, hk, by omega, by omega, fun _ => ?_, by simp [hal],
        by simp [hal]⟩
      rw [ite_cond_eq_true _ _ (eq_true (by omega))]
      have hidx : (a.toInt - base.toInt).toNat - o < lbs.length := by omega
      rw [LLVM2Lean.IR.Mem.byteAt_writeBytes, dif_pos ⟨rfl, by omega, by omega⟩]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some] at hc
      exact hc
    · have hr0 := hr
      rw [hout a (by omega)] at hr0
      rcases h3 a mb aid' hr0 with hv | ⟨aid0, b0, base0, k0, e1, e2, e3, e4, e5, e6, e7, e8⟩
      · exact .inl hv
      refine .inr ⟨aid0, b0, base0, k0, e1, e2, e3, e4, e5, fun hl => ?_, e7, e8⟩
      have := e6 hl
      split at this
      · rw [ite_cond_eq_true _ _ (eq_true (by assumption))]
        rw [LLVM2Lean.IR.Mem.byteAt_writeBytes, dif_neg]
        · exact this
        · rintro ⟨rfl, ha1, ha2⟩
          have : aid0 = aid := h1.2 _ _ _ _ _ e2 hι
          subst this
          rw [hι] at e2; cases e2
          omega
      · rw [ite_cond_eq_false _ _ (eq_false (by assumption))]; exact this
  · rw [hm] at hk0
    by_cases hr' : base0.toInt + o' < base.toInt + o ∨ base.toInt + o + lbs.length ≤ base0.toInt + o'
    · rw [hout _ (by rw [Z.toInt_ofInt]; exact hr')]
      exact h4 aid0 b0 base0 k0 o' hι0 hk0 hl0 ho'
    · have ha1 : base.toInt + o ≤ (Z.ofInt (base0.toInt + o')).toInt := by rw [Z.toInt_ofInt]; omega
      have ha2 : (Z.ofInt (base0.toInt + o')).toInt < base.toInt + o + lbs.length := by
        rw [Z.toInt_ofInt]; omega
      obtain ⟨mb', hrd, -⟩ := hin _ ha1 ha2
      -- the address held a byte of `aid` before the write (`hpre`) and one of `aid0` (`bytesL`)
      obtain ⟨mb0, hr0⟩ := h4 aid0 b0 base0 k0 o' hι0 hk0 hl0 ho'
      obtain ⟨mb1, hr1⟩ := hpre _ ha1 ha2
      rw [hr0] at hr1; cases hr1
      exact ⟨mb', hrd⟩

end Equiv.Bridge
