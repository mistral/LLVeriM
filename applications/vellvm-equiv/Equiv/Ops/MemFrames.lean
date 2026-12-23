import Equiv.Ops.MemHeap

/-!
# Vellvm's frame invariant `VFrameBytes` under the memory operations

`MemRel.pop` (`Equiv/Bridge/MemLemmas.lean`) needs Vellvm's side invariant `VFrameBytes s`: every
frame pointer's address holds a byte of its allocation, and frames share no allocation.
`VFrameBytes.push`, `.pop` and `.alloc` keep it across a call's frame and an `alloca`. This file
keeps it across the other operations a function body runs between them:

* a write (`store`, `memset`, `memcpy`), in the form `runMemE_write_bytes` gives:
  `VFrameBytes.setMem_setRange`. Every written byte was already the writing allocation's, so
  each address keeps its owner (`VFrameBytes.setMem`, for any memory that keeps owners);
* `malloc` (`VState.allocHeap`, at fresh addresses): `VFrameBytes.allocHeap`;
* `free` (`VState.freeHeap`) of a heap root whose pointers all belong to an allocation that no
  frame holds: `VFrameBytes.freeHeap`. `MemRel.frame_aid_ne_heap` derives that condition for
  every frame above the globals' from `MemRel` and `m.Wf`: a frame's allocations are LLVM2Lean
  stack blocks, a heap root's are heap blocks.

The frame stack is unchanged by these operations, so `disj` carries over and only `bytes` needs
an argument.
-/

namespace Equiv.Ops

open Equiv.Bridge
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.MemoryBytes (memory_byte)
open LLVM2Lean.IR (Mem)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- **A memory that keeps every byte's owner keeps `VFrameBytes`**: the frames are unchanged and
each frame pointer's address still holds a byte of its allocation. -/
theorem _root_.Equiv.Bridge.VFrameBytes.setMem {s : VState} (h : VFrameBytes s) (M : @memory ParamsV)
    (hkeep : ∀ a mb aid, read_byte_raw_mem (memV s) a = some (mb, some aid) →
      ∃ mb', read_byte_raw_mem M a = some (mb', some aid)) :
    VFrameBytes (VState.setMem s M) := by
  refine ⟨fun f hf p hp => ?_, h.disj⟩
  obtain ⟨aid, mb, ha, hb⟩ := h.bytes f hf p hp
  obtain ⟨mb', hb'⟩ := hkeep _ _ _ hb
  exact ⟨aid, mb', ha, hb'⟩

/-- **A write keeps `VFrameBytes`**: `setRange M aid a bs`, under `runMemE_write_bytes`'s
hypothesis that every written address holds a byte of `aid`, keeps each address's owner. -/
theorem _root_.Equiv.Bridge.VFrameBytes.setMem_setRange {s : VState} (h : VFrameBytes s) (aid : N) (a : Z)
    (bs : List memory_byte)
    (hown : ∀ i < bs.length, ∃ mb, read_byte_raw_mem (memV s) (Z.ofInt (a.toInt + i)) = some (mb, some aid)) :
    VFrameBytes (VState.setMem s (setRange (memV s) aid a.toInt bs)) := by
  refine h.setMem _ fun z mb aid' hz => ?_
  rw [find_setRange]
  split
  · rename_i hr
    obtain ⟨mb0, h0⟩ := hown (z.toInt - a.toInt).toNat (by omega)
    have hz' : Z.ofInt (a.toInt + ((z.toInt - a.toInt).toNat : Nat)) = z := by
      rw [show a.toInt + ((z.toInt - a.toInt).toNat : Nat) = z.toInt by omega]
      exact Equiv.Bridge.Num.Z_ofInt_toInt z
    rw [hz', hz] at h0
    cases h0
    exact ⟨_, rfl⟩
  · exact ⟨mb, hz⟩

/-- **`malloc` keeps `VFrameBytes`**: its bytes go to fresh addresses, and the frames are
unchanged (`allocHeap_eq`). -/
theorem _root_.Equiv.Bridge.VFrameBytes.allocHeap {s : VState} (h : VFrameBytes s) (aid : N) (addr : Z)
    (bytes : List memory_byte)
    (hfree : ∀ i < bytes.length,
      read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) (Z.ofInt (addr.toInt + i)) = none) :
    VFrameBytes (s.allocHeap aid addr bytes) := by
  obtain ⟨hM, hF, -⟩ := allocHeap_eq s aid addr bytes
  refine ⟨fun f hf p hp => ?_, by rw [hF]; exact h.disj⟩
  rw [hF] at hf
  obtain ⟨aid', mb, ha, hb⟩ := h.bytes f hf p hp
  refine ⟨aid', mb, ha, ?_⟩
  rw [read_allocHeap_out s aid addr bytes p.1 fun j hj he => ?_]
  · exact hb
  · rw [he, hfree j hj] at hb; cases hb

theorem read_free_block_memory (blk : List VPtr) (M : @memory ParamsV) (a : Z) :
    read_byte_raw_mem (free_block_memory blk M) a =
      if ∃ p ∈ blk, p.1 = a then none else read_byte_raw_mem M a :=
  read_free_frame_memory blk M a

/-- **`free` keeps `VFrameBytes`** when the freed root's pointers (`hroot`) all belong to an
allocation `aid` that no frame holds (`haid`): by `VHeapBytes`, each freed address holds a byte
of `aid`, so it is no frame pointer's address. -/
theorem _root_.Equiv.Bridge.VFrameBytes.freeHeap {s : VState} (h : VFrameBytes s) (hvh : VHeapBytes s) {aid : N}
    {r : Z} {ps : List VPtr} (hl : Vellvm.Utils.IntMaps.lookup r (heapV s) = some ps)
    (hroot : ∀ p ∈ ps, VPtr.aid? p = some aid)
    (haid : ∀ f ∈ framesV (Memory_stack_frame_stack (state_memory_stack s)), ∀ p ∈ f,
      VPtr.aid? p ≠ some aid) :
    VFrameBytes (VState.freeHeap s r ps) := by
  refine ⟨fun f hf p hp => ?_, h.disj⟩
  obtain ⟨aid', mb, ha, hb⟩ := h.bytes f hf p hp
  refine ⟨aid', mb, ha, ?_⟩
  show read_byte_raw_mem (free_block_memory ps _) p.1 = _
  rw [read_free_block_memory]
  split
  · rename_i hex
    obtain ⟨q, hq, hqa⟩ := hex
    obtain ⟨aq, mq, haq, hbq⟩ := hvh.bytes r ps hl q hq
    rw [hroot q hq] at haq; cases haq
    rw [hqa, hb] at hbq; cases hbq
    exact absurd ha (haid f hf p hp)
  · exact hb

/-- **A frame above the globals' holds no heap allocation**: under `MemRel` and `m.Wf`, an
allocation of a frame of `fs` (the frames `ListRel`-paired with LLVM2Lean's) maps to a block of
an LLVM2Lean frame, a stack block (`Wf.owned`), and a heap root's allocation to a heap block
(`HeapRel.toL`). The globals' frame `g` is not covered: `GlobalFrame` does not fix its blocks'
kind. -/
theorem _root_.Equiv.Bridge.MemRel.frame_aid_ne_heap {μ : MemMap} {s : VState} {m : Mem} (hw : m.Wf)
    {fs : List (List VPtr)} (hfs : LLVM2Lean.IR.ListRel (FrameRel μ.ι μ.vo m) fs m.frames)
    {r : Z} {ps : List VPtr} (hh : HeapRel μ.ι (Memory_stack_heap (state_memory_stack s)) m)
    (hl : Vellvm.Utils.IntMaps.lookup r (Memory_stack_heap (state_memory_stack s)) = some ps)
    {q : VPtr} (hq : q ∈ ps) : ∀ f ∈ fs, ∀ p ∈ f, VPtr.aid? p ≠ VPtr.aid? q := by
  obtain ⟨aq, bq, kq, fam, haq, hbq, hkq, hkind, -⟩ := hh.toL r ps hl q hq
  suffices H : ∀ {fs frs}, LLVM2Lean.IR.ListRel (FrameRel μ.ι μ.vo m) fs frs → (∀ fr ∈ frs, fr ∈ m.frames) →
      ∀ f ∈ fs, ∀ p ∈ f, VPtr.aid? p ≠ some aq by
    rw [haq]; exact H hfs (fun _ h => h)
  intro fs frs hr hsub
  induction hr with
  | nil => intro f hf; cases hf
  | @cons f0 fr0 _ _ hrel _ ih =>
    intro f hf p hp hpa
    rcases List.mem_cons.mp hf with rfl | hf
    · rcases hrel.toL p hp with ⟨aid, ha, hv⟩ | ⟨aid, b, base, ha, hb, hbl⟩
      · rw [hpa] at ha; cases ha; exact VOnly.not_mapped hbq hv
      rw [hpa] at ha; cases ha
      rw [hbq] at hb; cases hb
      obtain ⟨k, hk, hks, -, -⟩ := hw.owned fr0 (hsub _ (List.mem_cons_self ..)) bq hbl
      rw [hkq] at hk; cases hk
      rw [hkind] at hks; cases hks
    · exact ih (fun fr h => hsub fr (List.mem_cons_of_mem _ h)) f hf p hp hpa

end Equiv.Ops

namespace Equiv.Ops

open Equiv.Bridge
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- **The checker of `VFrameBytes`**, for kernel-decided instances. -/
def vFrameBytes? (s : VState) : Bool :=
  let fs := framesV (Memory_stack_frame_stack (state_memory_stack s))
  let M := Memory_stack_memory (state_memory_stack s)
  fs.all (fun f => f.all fun p => match VPtr.aid? p with
    | some aid => (match read_byte_raw_mem M p.1 with
        | some (_, al) => decide (@Eq (Option N) al (some aid))
        | none => false)
    | none => false) &&
  decide (fs.Pairwise fun f f' => ∀ p ∈ f, ∀ p' ∈ f', VPtr.aid? p ≠ VPtr.aid? p')

theorem vFrameBytes?_sound {s : VState} (h : vFrameBytes? s = true) : VFrameBytes s := by
  simp only [vFrameBytes?, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨fun f hf p hp => ?_, h.2⟩
  have := h.1 f hf p hp
  revert this
  cases ha : VPtr.aid? p with
  | none => simp
  | some aid =>
    cases hr : read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) p.1 with
    | none => simp
    | some bt =>
      obtain ⟨mb, al⟩ := bt
      intro h3
      simp only [decide_eq_true_eq] at h3
      subst h3
      exact ⟨aid, mb, rfl, rfl⟩

end Equiv.Ops
