import Equiv.Ops.MemFrames
import Equiv.Ops.VHeapPres
import Equiv.Ops.HeapNotDead

/-!
# The heap invariants at the initial state, across `alloca` and across frame pop

`free_agree` (`Equiv/Ops/MemHeap.lean`) takes Vellvm's `VHeapBytes s` and LLVM2Lean's
`HeapNotDead m`. `VHeapPres.lean` and `HeapNotDead.lean` prove that the heap operations keep them;
this file closes the remaining cases:

* `VHeapBytes.allocStack` / `VHeapBytes.alloca`: an `alloca` adds bytes at fresh addresses for a
  fresh allocation id (`ProvBound.fresh`), and does not touch the heap map;
* `VHeapBytes.pop` / `VHeapBytes.pop_memRel`: a frame pop deletes the bytes at the popped frame's
  addresses. No heap pointer is at one of them: a frame pointer's address holds a byte of its own
  allocation (`VFrameBytes`), and a frame's allocations are never a heap root's
  (`MemRel.frame_aid_ne_heap`);
* `VHeapBytes.of_heap_empty`: the initial state. `build_global_environment` only allocates on the
  stack (`alloca`), so the heap map is `heap_empty`;
* LLVM2Lean: `HeapNotDead.alloca` and `HeapNotDead.popFrame` are in `HeapNotDead.lean`;
  `HeapNotDeadInit.lean` gives it at the initial state (`heapNotDead_initModule_run`): no block is
  a heap block (`NoHeap`), which `initModule` keeps (its allocations are globals and functions).
-/

namespace Equiv.Ops
open Equiv.Bridge
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.MemoryBytes (memory_byte)
open LLVM2Lean.IR (Mem)
open Vellvm.Semantics.LLVMEvents (Alloca)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

namespace VHeapBytes

/-- `VHeapBytes` reads only the memory stack (not the provenance counter). -/
theorem of_memory_stack {s s' : VState} (h : VHeapBytes s)
    (e : state_memory_stack s' = state_memory_stack s) : VHeapBytes s' := by
  obtain ⟨ms, pv⟩ := s
  obtain ⟨ms', pv'⟩ := s'
  cases e
  exact ⟨h.nonempty, h.bytes, h.cover⟩

/-- **The initial state**: with an empty heap map there is no root to check. -/
theorem of_heap_empty {s : VState}
    (h : ∀ r, Vellvm.Utils.IntMaps.lookup r (heapV s) = none) : VHeapBytes s := by
  refine ⟨fun r ps hl => ?_, fun r ps hl => ?_, fun r ps hl => ?_⟩ <;> (rw [h r] at hl; cases hl)

/-- **A stack allocation keeps `VHeapBytes`**: `allocStack` of bytes at addresses without a byte,
for an id that owns no byte; the heap map is unchanged and its pointers keep their bytes. -/
theorem allocStack {s : VState} (h : VHeapBytes s) (aid : N) (addr : Z) (bytes : List memory_byte)
    (hfree : ∀ i < bytes.length, read_byte_raw_mem (memV s) (Z.ofInt (addr.toInt + i)) = none)
    (hnew : ∀ a mb, read_byte_raw_mem (memV s) a ≠ some (mb, some aid)) :
    VHeapBytes (s.allocStack aid addr bytes) := by
  have hH : heapV (s.allocStack aid addr bytes) = heapV s := allocStack_heap s aid addr bytes
  have hin := read_allocStack_in s aid addr bytes
  have hout := read_allocStack_out s aid addr bytes
  have hold : ∀ a x, read_byte_raw_mem (memV s) a = some x →
      ∀ j : Nat, j < bytes.length → a ≠ Z.ofInt (addr.toInt + j) := fun a x hx j hj he => by
    rw [he, hfree j hj] at hx; cases hx
  refine ⟨fun r ps hl => ?_, fun r ps hl p hp => ?_, fun r ps hl p hp aid' ha a mb hb => ?_⟩
  · rw [hH] at hl; exact h.nonempty r ps hl
  · rw [hH] at hl
    obtain ⟨aid', mb, ha, hr⟩ := h.bytes r ps hl p hp
    exact ⟨aid', mb, ha, by rw [hout _ (hold _ _ hr)]; exact hr⟩
  · rw [hH] at hl
    by_cases hj : ∃ j, j < bytes.length ∧ a = Z.ofInt (addr.toInt + j)
    · obtain ⟨j, hj, rfl⟩ := hj
      rw [hin j hj] at hb
      cases hb
      obtain ⟨a', mb', ha', hr'⟩ := h.bytes r ps hl p hp
      rw [ha] at ha'; cases ha'
      exact absurd hr' (hnew _ _)
    · have hj' : ∀ j : Nat, j < bytes.length → a ≠ Z.ofInt (addr.toInt + j) :=
        fun j h1 h2 => hj ⟨j, h1, h2⟩
      rw [hout a hj'] at hb
      exact h.cover r ps hl p hp aid' ha a mb hb

/-- **`alloca` keeps `VHeapBytes`** (`handle_memoryM (Alloca dt n align)`, non-void `dt`): the
fresh id `next_provenance` owns no byte (`ProvBound.fresh`, `MemRel.bytesV`), and the addresses
above `next_key_with_alignment` hold none (`AllocaAux.next_key_fresh`). -/
theorem alloca {μ : MemMap} {s : VState} {m : Mem} (hmem : MemRel μ s m) (hprov : ProvBound μ s)
    (h : VHeapBytes s) (dt : Vellvm.Syntax.DynamicTypes.dtyp) (n : N) (align : Option N)
    (hv : Vellvm.Syntax.DynamicTypes.dtyp_eqb dt (.DTYPE_Base .DTYPE_Void) = false)
    {s' : VState} {v}
    (hr : runMemE (handle_memoryM (Alloca dt n align)) s = .raise_ret (s', v)) : VHeapBytes s' := by
  rw [AllocaAux.alloca_run dt n align s hv] at hr
  cases hr
  have h' : VHeapBytes { state_memory_stack := s.state_memory_stack, state_provenance :=
      Vellvm.Semantics.Interfaces.Provenance.next_provenance s.state_provenance } :=
    h.of_memory_stack rfl
  refine allocStack h' _ _ _ (fun i _ => ?_) (fun a mb hb => ?_)
  · exact AllocaAux.next_key_fresh _ _ i
  · rcases hmem.bytesV a mb _ hb with ⟨aid, e1, hv⟩ | ⟨aid, b, base, k, e1, e2, -⟩
    · cases e1; exact hprov.fresh_not_vonly hv
    cases e1
    rw [hprov.fresh] at e2; cases e2

/-- **A frame pop keeps `VHeapBytes`**, when no pointer of the popped frame `f` shares an
allocation with a heap root's pointer: the deleted bytes are the frame's addresses, and each holds a
byte of the frame pointer's own allocation (`VFrameBytes`), so no heap pointer is at one of them. -/
theorem pop {s s' : VState} (h : VHeapBytes s) (hv : VFrameBytes s) (hp : s.pop = some s')
    (hdisj : ∀ fs f, Memory_stack_frame_stack (state_memory_stack s) = .Snoc fs f →
      ∀ r ps, Vellvm.Utils.IntMaps.lookup r (heapV s) = some ps → ∀ p ∈ ps, ∀ q ∈ f,
        VPtr.aid? q ≠ VPtr.aid? p) :
    VHeapBytes s' := by
  unfold VState.pop at hp
  split at hp
  · cases hp
  rename_i fs f hst
  cases hp
  have hfr : ∀ q ∈ f, ∃ aid mb, VPtr.aid? q = some aid ∧
      read_byte_raw_mem (memV s) q.1 = some (mb, some aid) :=
    fun q hq => hv.bytes f (by rw [hst]; exact List.mem_cons_self ..) q hq
  refine ⟨fun r ps hl => h.nonempty r ps hl, fun r ps hl p hp => ?_,
    fun r ps hl p hp aid' ha a mb hb => ?_⟩
  · obtain ⟨aid, mb, ha, hr⟩ := h.bytes r ps hl p hp
    refine ⟨aid, mb, ha, ?_⟩
    show read_byte_raw_mem (free_frame_memory f _) p.1 = _
    rw [read_free_frame_memory]
    split
    · rename_i hex; obtain ⟨q, hq, hqa⟩ := hex
      obtain ⟨aq, mq, haq, hrq⟩ := hfr q hq
      rw [hqa, hr] at hrq; cases hrq
      exact absurd (haq.trans ha.symm) (hdisj fs f hst r ps hl p hp q hq)
    · exact hr
  · change read_byte_raw_mem (free_frame_memory f _) a = _ at hb
    rw [read_free_frame_memory] at hb
    split at hb
    · cases hb
    exact h.cover r ps hl p hp aid' ha a mb hb

/-- **A frame pop keeps `VHeapBytes`, under `MemRel` and `m.Wf`**: the popped frame is LLVM2Lean's
innermost frame (`MemRel.frames`), whose allocations are stack blocks, never a heap root's
(`MemRel.frame_aid_ne_heap`). -/
theorem pop_memRel {μ : MemMap} {s s' : VState} {m : Mem} (hmem : MemRel μ s m) (hw : m.Wf)
    (h : VHeapBytes s) (hv : VFrameBytes s) (hp : s.pop = some s') : VHeapBytes s' := by
  refine pop h hv hp fun fs f hst r ps hl p hp q hq => ?_
  obtain ⟨fs0, g, h6a, h6b, -⟩ := hmem.frames
  rw [hst] at h6a
  have hne : framesV fs ≠ [] := by cases fs <;> simp [framesV]
  cases fs0 with
  | nil =>
    simp only [framesV, List.nil_append, List.cons.injEq] at h6a
    exact absurd h6a.2 hne
  | cons f0 fs0 =>
    simp only [framesV, List.cons_append, List.cons.injEq] at h6a
    obtain ⟨rfl, -⟩ := h6a
    exact MemRel.frame_aid_ne_heap hw h6b hmem.heap hl hp f (List.mem_cons_self ..) q hq

end VHeapBytes

end Equiv.Ops
