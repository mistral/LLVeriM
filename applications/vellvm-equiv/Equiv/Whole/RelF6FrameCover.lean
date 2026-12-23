import Equiv.Ops.MemInv
import Equiv.Whole.RelF6Defs

/-!
# Vellvm's frame cover `VFrameCover`

`VFrameCover s` (defined in `RelF6Defs`, a field of `MemF6`): every byte of an allocation that a frame holds sits at an address that this frame
lists. It is the frame analogue of `VHeapBytes.cover` (`Equiv/Ops/MemHeap.lean`). `VFrameBytes`
gives the converse direction only (each listed address holds a byte of its allocation).

LiveAgree after a function return (`TermStepF6.liveAgree_pop`, hypothesis `PopKeep6`)
needs it: Vellvm's `Mempop` deletes exactly the frame's listed addresses (`free_frame_memory`), so
without the cover a popped allocation could keep an unlisted byte, stay `VLiveAid` on Vellvm's side,
and break `LiveAgree` against LLVM2Lean's dead block. It is a
`MemF6` field; this file proves that every memory operation of a function body keeps it:

* `VFrameCover.push`: `Mempush` (an empty frame, memory unchanged);
* `VFrameCover.pop`: `Mempop` (`VState.pop`; it only deletes bytes);
* `VFrameCover.setMem` / `.setMem_setRange`: a write (`store`, `memset`, `memcpy`, `memmove`) in
  the form `runMemE_write_bytes` gives; each written address already held a byte of the writer;
* `VFrameCover.alloc`: `alloca` (`VState.allocStack` at a fresh range under a fresh id; the new
  top frame lists every new address);
* `VFrameCover.allocHeap`: `malloc` (fresh range, frames unchanged);
* `VFrameCover.freeHeap`: `free` (`VState.freeHeap`; it only deletes bytes, frames unchanged).

A load leaves the state unchanged (`RelF4Walk.load_keeps`). The rule-6 pair is in
`RelF6LiveExamples.lean`.
-/

namespace Equiv.Whole.RelF6

open Equiv.Ops

open Equiv.Bridge
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.MemoryBytes (memory_byte)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- **`Mempush` keeps the cover**: the new frame is empty and the memory unchanged. -/
theorem VFrameCover.push {s : VState} (h : VFrameCover s) : VFrameCover s.push := by
  intro f hf p hp
  simp only [VState.push, framesV, List.mem_cons] at hf
  rcases hf with rfl | hf
  · simp at hp
  · exact h f hf p hp

/-- **`Mempop` keeps the cover**: the remaining frames are the old ones, and the memory only lost
bytes (`read_free_frame_memory`). -/
theorem VFrameCover.pop {s s' : VState} (h : VFrameCover s) (hp : s.pop = some s') :
    VFrameCover s' := by
  unfold VState.pop at hp
  split at hp
  · cases hp
  rename_i fs f hst
  cases hp
  intro g hg p hpg aid ha a mb hr
  have hr' : read_byte_raw_mem (free_frame_memory f
      (Memory_stack_memory (state_memory_stack s))) a = some (mb, some aid) := hr
  rw [read_free_frame_memory] at hr'
  split at hr'
  · cases hr'
  refine h g ?_ p hpg aid ha a mb hr'
  rw [hst]; exact List.mem_cons_of_mem _ hg

/-- **A memory whose every byte was already there with the same owner keeps the cover**: the
frames are unchanged (`VState.setMem`). -/
theorem VFrameCover.setMem {s : VState} (h : VFrameCover s) (M : @memory ParamsV)
    (hback : ∀ a mb aid, read_byte_raw_mem M a = some (mb, some aid) →
      ∃ mb', read_byte_raw_mem (memV s) a = some (mb', some aid)) :
    VFrameCover (VState.setMem s M) := by
  intro f hf p hp aid ha a mb hr
  obtain ⟨mb', hr'⟩ := hback a mb aid hr
  exact h f hf p hp aid ha a mb' hr'

/-- **A write keeps the cover**: `setRange M aid a bs`, under `runMemE_write_bytes`'s hypothesis
that every written address holds a byte of `aid`, puts a byte of `aid` only where one was. -/
theorem VFrameCover.setMem_setRange {s : VState} (h : VFrameCover s) (aid : N) (a : Z)
    (bs : List memory_byte)
    (hown : ∀ i < bs.length, ∃ mb, read_byte_raw_mem (memV s) (Z.ofInt (a.toInt + i)) = some (mb, some aid)) :
    VFrameCover (VState.setMem s (setRange (memV s) aid a.toInt bs)) := by
  refine h.setMem _ fun z mb aid' hz => ?_
  rw [find_setRange] at hz
  split at hz
  · rename_i hr
    cases hz
    obtain ⟨mb0, h0⟩ := hown (z.toInt - a.toInt).toNat (by omega)
    have hz' : Z.ofInt (a.toInt + ((z.toInt - a.toInt).toNat : Nat)) = z := by
      rw [show a.toInt + ((z.toInt - a.toInt).toNat : Nat) = z.toInt by omega]
      exact Equiv.Bridge.Num.Z_ofInt_toInt z
    rw [hz'] at h0
    exact ⟨mb0, h0⟩
  · exact ⟨mb, hz⟩

/-- **`alloca` keeps the cover**: `VState.allocStack` under an allocation id that no frame holds
(`haid`) and that owns no byte yet (`hnew`); `fresh_owns_no_byte` and `frames_not_fresh` give
both for Vellvm's next id. The new top frame
lists every new address; every other byte is an old one at an unchanged address. -/
theorem VFrameCover.alloc {s : VState} (h : VFrameCover s) (aid : N)
    (haid : ∀ f ∈ framesV (Memory_stack_frame_stack (state_memory_stack s)), ∀ p ∈ f,
      VPtr.aid? p ≠ some aid)
    (hnew : ∀ a mb, read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) a ≠
      some (mb, some aid))
    {fs f} (hst : Memory_stack_frame_stack (state_memory_stack s) = .Snoc fs f) (addr : Z)
    (bytes : List memory_byte) :
    VFrameCover (s.allocStack aid addr bytes) := by
  classical
  -- A byte of an old allocation `aid' ≠ aid` in the new memory is an old byte.
  have hold : ∀ aid' a mb, aid' ≠ aid →
      read_byte_raw_mem (Memory_stack_memory (state_memory_stack (s.allocStack aid addr bytes))) a
        = some (mb, some aid') →
      read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) a = some (mb, some aid') := by
    intro aid' a mb hne hr
    by_cases hin : ∃ j, j < bytes.length ∧ a = Z.ofInt (addr.toInt + j)
    · obtain ⟨j, hj, rfl⟩ := hin
      rw [read_allocStack_in s aid addr bytes j hj] at hr
      cases hr; exact absurd rfl hne
    · rw [read_allocStack_out s aid addr bytes a fun j hj he => hin ⟨j, hj, he⟩] at hr
      exact hr
  have hframes := allocStack_frames s aid addr bytes hst
  have hf_old : ∀ g ∈ framesV (Memory_stack_frame_stack (state_memory_stack s)), ∀ p ∈ g, ∀ aid',
      VPtr.aid? p = some aid' → ∀ a mb,
      read_byte_raw_mem (Memory_stack_memory (state_memory_stack (s.allocStack aid addr bytes))) a
        = some (mb, some aid') → ∃ p' ∈ g, p'.1 = a := by
    intro g hg p hp aid' ha a mb hr
    have hne : aid' ≠ aid := fun e => haid g hg p hp (e ▸ ha)
    exact h g hg p hp aid' ha a mb (hold aid' a mb hne hr)
  rw [hst] at hf_old haid
  intro g hg p hp aid' ha a mb hr
  rw [hframes] at hg
  simp only [List.mem_cons] at hg
  rcases hg with rfl | hg
  · rcases List.mem_append.1 hp with hp' | hp'
    · -- `p` is a new pointer, so `aid' = aid`; the byte is a new one, listed by `allocPtrs`.
      obtain ⟨i, hi, rfl⟩ := mem_allocPtrs.1 (List.mem_reverse.1 hp')
      cases ha
      by_cases hin : ∃ j, j < bytes.length ∧ a = Z.ofInt (addr.toInt + j)
      · obtain ⟨j, hj, rfl⟩ := hin
        exact ⟨(Z.ofInt (addr.toInt + j), some [aid]),
          List.mem_append_left _ (List.mem_reverse.2 (mem_allocPtrs.2 ⟨j, hj, rfl⟩)), rfl⟩
      · rw [read_allocStack_out s aid addr bytes a fun j hj he => hin ⟨j, hj, he⟩] at hr
        exact absurd hr (hnew a mb)
    · obtain ⟨p', hp'', he⟩ := hf_old f (by simp [framesV]) p hp' aid' ha a mb hr
      exact ⟨p', List.mem_append_right _ hp'', he⟩
  · exact hf_old g (by simp [framesV, hg]) p hp aid' ha a mb hr

/-- **Vellvm's next allocation id owns no byte** (under `MemRel` and `ProvBound`): `bytesV` maps
every byte's owner to a `VOnly` id or a block of `μ`, and the next id is neither. -/
theorem fresh_owns_no_byte {μ : MemMap} {s : VState} {m : LLVM2Lean.IR.Mem} (hmem : MemRel μ s m)
    (hprov : ProvBound μ s) (a : Z) (mb : memory_byte) :
    read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) a ≠
      some (mb, some (Vellvm.Semantics.Interfaces.Provenance.next_provenance s.state_provenance)) := by
  intro hb
  rcases hmem.bytesV a mb _ hb with ⟨aid, e1, hv⟩ | ⟨aid, b, base, k, e1, e2, -⟩
  · cases e1; exact hprov.fresh_not_vonly hv
  cases e1
  rw [hprov.fresh] at e2; cases e2

/-- **`alloca` at Vellvm's next id keeps the cover**: `VFrameCover.alloc` with its two freshness
premises discharged from `MemRel`, `ProvBound` and `VFrameBytes`. -/
theorem VFrameCover.alloc_next {μ : MemMap} {s : VState} {m : LLVM2Lean.IR.Mem} (h : VFrameCover s)
    (hmem : MemRel μ s m) (hprov : ProvBound μ s) (hv : VFrameBytes s)
    {fs f} (hst : Memory_stack_frame_stack (state_memory_stack s) = .Snoc fs f) (addr : Z)
    (bytes : List memory_byte) :
    VFrameCover (s.allocStack
      (Vellvm.Semantics.Interfaces.Provenance.next_provenance s.state_provenance) addr bytes) :=
  h.alloc _ (frames_not_fresh hmem hprov hv) (fresh_owns_no_byte hmem hprov) hst addr bytes

/-- **`malloc` keeps the cover**: `VState.allocHeap` writes only bytes of `aid`, which no frame
holds (`haid`), and leaves the frames unchanged. -/
theorem VFrameCover.allocHeap {s : VState} (h : VFrameCover s) (aid : N)
    (haid : ∀ f ∈ framesV (Memory_stack_frame_stack (state_memory_stack s)), ∀ p ∈ f,
      VPtr.aid? p ≠ some aid)
    (addr : Z) (bytes : List memory_byte) :
    VFrameCover (s.allocHeap aid addr bytes) := by
  classical
  obtain ⟨-, hF, -⟩ := allocHeap_eq s aid addr bytes
  intro f hf p hp aid' ha a mb hr
  rw [hF] at hf
  have hne : aid' ≠ aid := fun e => haid f hf p hp (e ▸ ha)
  by_cases hin : ∃ j, j < bytes.length ∧ a = Z.ofInt (addr.toInt + j)
  · obtain ⟨j, hj, rfl⟩ := hin
    rw [read_allocHeap_in s aid addr bytes j hj] at hr
    cases hr; exact absurd rfl hne
  · rw [read_allocHeap_out s aid addr bytes a fun j hj he => hin ⟨j, hj, he⟩] at hr
    exact h f hf p hp aid' ha a mb hr

/-- **`free` keeps the cover**: `VState.freeHeap` only deletes bytes and keeps the frames. -/
theorem VFrameCover.freeHeap {s : VState} (h : VFrameCover s) (r : Z) (ps : List VPtr) :
    VFrameCover (VState.freeHeap s r ps) := by
  intro f hf p hp aid ha a mb hr
  have hr' : read_byte_raw_mem (free_block_memory ps
      (Memory_stack_memory (state_memory_stack s))) a = some (mb, some aid) := hr
  rw [read_free_block_memory] at hr'
  split at hr'
  · cases hr'
  exact h f hf p hp aid ha a mb hr'

/-- **The checker of `VFrameCover`**, over the bindings of the memory map (`IM.elements`), for
kernel-decided instances (`RelF6FrameCoverExamples`). -/
def vFrameCover? (s : VState) : Bool :=
  let M := Memory_stack_memory (state_memory_stack s)
  (framesV (Memory_stack_frame_stack (state_memory_stack s))).all fun f =>
    f.all fun p => match VPtr.aid? p with
      | some aid => (Vellvm.Utils.IntMaps.IM.elements M).all fun (a, (_, al)) =>
          !decide (@Eq (Option N) al (some aid)) || f.any (fun p' => decide (@Eq Z p'.1 a))
      | none => true

theorem vFrameCover?_sound {s : VState} (h : vFrameCover? s = true) : VFrameCover s := by
  intro f hf p hp aid ha a mb hb
  simp only [vFrameCover?, List.all_eq_true] at h
  have h2 := h f hf p hp
  rw [ha] at h2
  simp only [List.all_eq_true] at h2
  have h3 := h2 _ (IM_mem_elements hb)
  simp only [decide_true, Bool.not_true, Bool.false_or, List.any_eq_true, decide_eq_true_eq] at h3
  exact h3

end Equiv.Whole.RelF6
