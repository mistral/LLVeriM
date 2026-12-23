import Equiv.Whole.RelF6LiveAgreePres
import Equiv.Ops.MemInvInit

/-!
# `LiveAgree` preservation: instances and mutations (rule 6)

From the program's start (Vellvm's `initial_state`, LLVM2Lean's `Mem.empty`, the empty map), a
function entry (`Mempush` / `pushFrame`) and a 4-byte `alloca` at Vellvm address 8 (allocation 1):

* instance `liveAgree_alloca`: `LiveAgree.push` then `LiveAgree.allocStack` give `LiveAgree` at the
  extended map, for the block `alloca` actually returns (`alloca_ok`: it returns one);
* instance `liveAgree_free_root`: then a `free` whose root lists the 4 addresses
  (`LiveAgree.freeHeap`) keeps it;
* mutation `not_liveAgree_startsDead`: the same `alloca` with `startsDead = true` (a
  `lifetime.start` use, which F6 has none of) gives a dead block for a live Vellvm allocation, so
  `allocStack`'s `d = false` is needed;
* mutation `not_liveAgree_free_nocover`: a `free` whose root lists no address of the allocation
  (so `freeHeap`'s cover premise fails) leaves Vellvm's bytes in place while LLVM2Lean's block is
  freed: `LiveAgree` fails.

`liveAgree_run` and `not_liveAgree_dead_run` state them at the `alloca`s that actually run
(`alloca_runs`, `allocaDead_runs`, by `decide +kernel`).
-/

namespace Equiv.Whole.RelF6.LiveAgreeExamples

open Equiv.Bridge (PtrMap MemMap VState VPtr)
open Equiv.Ops (memV)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory (initial_state)
open Vellvm.Semantics.MemoryBytes (memory_byte poison_memory_byte)
open LLVM2Lean.IR (Mem Ptr)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

set_option autoImplicit false

/-- Four poison bytes (an `alloca i32`). -/
def bytes4 : List memory_byte := List.replicate 4 poison_memory_byte

/-- Vellvm after `Mempush`. -/
def σ0 : VState := Equiv.Bridge.VState.push initial_state

/-- Vellvm after `Mempush` and the `alloca` of allocation 1 at address 8. -/
def σ1 : VState := σ0.allocStack 1 (Z.ofInt 8) bytes4

/-- The map after the `alloca`. -/
def μ1 (b : LLVM2Lean.IR.BlockId) : MemMap := (Equiv.Ops.MemMap.empty).extend 1 b (Z.ofInt 8) 4

theorem liveAgree_empty : LiveAgree (Equiv.Ops.MemMap.empty).ι initial_state Mem.empty :=
  fun _ _ _ h => nomatch h

theorem alloca_ok : (Mem.empty.pushFrame.alloca 4 4 false 4096).toOption.isSome = true := by
  decide +kernel

/-- **Instance**: `LiveAgree` after `push` and `alloca`. -/
theorem liveAgree_alloca {q : Ptr} {m' : Mem}
    (hA : Mem.empty.pushFrame.alloca 4 4 false 4096 = .ok (q, m')) :
    LiveAgree (μ1 q.blk).ι σ1 m' :=
  liveAgree_empty.push.allocStack (fun _ _ _ h => nomatch h) 1 (Z.ofInt 8) bytes4 (by decide)
    (fun i _ => Equiv.Ops.initial_mem_find _) hA 4

/-- The root of allocation 1: its four addresses. -/
def root1 : List VPtr := Equiv.Bridge.allocPtrs 1 (Z.ofInt 8) 4

/-- **Instance**: a `free` whose root covers allocation 1 keeps `LiveAgree`. -/
theorem liveAgree_free_root {q : Ptr} {m' : Mem}
    (hA : Mem.empty.pushFrame.alloca 4 4 false 4096 = .ok (q, m')) :
    LiveAgree (μ1 q.blk).ι (Equiv.Ops.VState.freeHeap σ1 (Z.ofInt 8) root1) (m'.setLive q.blk .freed) := by
  have hq0 : q.blk ≠ 0 := by
    obtain ⟨hq, -⟩ := LLVMKit.MemOps.alloca_new hA
    rw [hq]; decide
  refine (liveAgree_alloca hA).freeHeap ⟨fun x b base h => ?_, fun x x' b base base' h h' => ?_⟩
    (aidF := 1) (baseF := Z.ofInt 8) (by simp [μ1, MemMap.extend]) _ _ (fun p hp => ?_) (fun a mb hr => ?_)
  · simp only [μ1, MemMap.extend, Equiv.Ops.MemMap.empty, PtrMap.empty] at h
    split at h
    · cases h; exact hq0
    · cases h
  · simp only [μ1, MemMap.extend, Equiv.Ops.MemMap.empty, PtrMap.empty] at h h'
    split at h <;> split at h'
    · subst_vars; rfl
    · cases h'
    · cases h
    · cases h
  · obtain ⟨i, hi, rfl⟩ := Equiv.Bridge.mem_allocPtrs.1 hp
    exact ⟨_, Equiv.Bridge.read_allocStack_in σ0 1 (Z.ofInt 8) bytes4 i (by simpa [bytes4] using hi)⟩
  · by_cases hin : ∃ j, j < bytes4.length ∧ a = Z.ofInt ((Z.ofInt 8).toInt + j)
    · obtain ⟨j, hj, rfl⟩ := hin
      exact ⟨_, Equiv.Bridge.mem_allocPtrs.2 ⟨j, by simpa [bytes4] using hj, rfl⟩, rfl⟩
    · have hr2 : read_byte_raw_mem (memV σ1) a = some (mb, some 1) := hr
      unfold σ1 at hr2
      rw [Equiv.Bridge.read_allocStack_out _ 1 _ bytes4 a fun j hj he => hin ⟨j, hj, he⟩] at hr2
      have h0 : read_byte_raw_mem (Memory_stack_memory (state_memory_stack σ0)) a = none :=
        Equiv.Ops.initial_mem_find a
      rw [h0] at hr2; cases hr2

/-- Allocation 1 is live in Vellvm after the `alloca`. -/
theorem vlive1 : F6.VLiveAid σ1 1 :=
  ⟨_, _, Equiv.Bridge.read_allocStack_in σ0 1 (Z.ofInt 8) bytes4 0 (by decide)⟩

/-- **Mutation**: the `alloca` starts dead (`startsDead = true`); `LiveAgree` fails. -/
theorem not_liveAgree_startsDead {q : Ptr} {m' : Mem}
    (hA : Mem.empty.pushFrame.alloca 4 4 true 4096 = .ok (q, m')) :
    ¬ LiveAgree (μ1 q.blk).ι σ1 m' := fun h => by
  obtain ⟨-, -, k, hk, -, -, -, hl, -⟩ := LLVMKit.MemOps.alloca_new hA
  obtain ⟨k', hk', hl'⟩ := (h 1 q.blk (Z.ofInt 8) (by simp [μ1, MemMap.extend])).1 vlive1
  rw [hk] at hk'; cases hk'
  rw [hl] at hl'; cases hl'

/-- **Mutation**: a `free` whose root lists none of allocation 1's addresses. -/
theorem not_liveAgree_free_nocover {q : Ptr} {m' : Mem}
    (_hA : Mem.empty.pushFrame.alloca 4 4 false 4096 = .ok (q, m')) :
    ¬ LiveAgree (μ1 q.blk).ι (Equiv.Ops.VState.freeHeap σ1 (Z.ofInt 8) []) (m'.setLive q.blk .freed) :=
  fun h => by
  obtain ⟨k', hk', hl'⟩ := (h 1 q.blk (Z.ofInt 8) (by simp [μ1, MemMap.extend])).1 (by
    obtain ⟨a, mb, hr⟩ := vlive1
    refine ⟨a, mb, ?_⟩
    show read_byte_raw_mem (memV (Equiv.Ops.VState.freeHeap σ1 (Z.ofInt 8) [])) a = _
    rw [show memV (Equiv.Ops.VState.freeHeap σ1 (Z.ofInt 8) []) = memV σ1 from rfl]
    exact hr)
  rw [Mem.setLive, Mem.meta?_modifyMeta_self] at hk'
  cases hk0 : m'.meta? q.blk with
  | none => rw [hk0] at hk'; cases hk'
  | some k0 => rw [hk0] at hk'; cases hk'; cases hl'

/-- The `alloca` of the instances runs. -/
theorem alloca_runs : ∃ q m', Mem.empty.pushFrame.alloca 4 4 false 4096 = .ok (q, m') := by
  cases h : Mem.empty.pushFrame.alloca 4 4 false 4096 with
  | ok r => exact ⟨r.1, r.2, rfl⟩
  | error e => have := alloca_ok; rw [h] at this; cases this

/-- The `startsDead` `alloca` of the mutation runs. -/
theorem allocaDead_runs : ∃ q m', Mem.empty.pushFrame.alloca 4 4 true 4096 = .ok (q, m') := by
  cases h : Mem.empty.pushFrame.alloca 4 4 true 4096 with
  | ok r => exact ⟨r.1, r.2, rfl⟩
  | error e =>
    have : (Mem.empty.pushFrame.alloca 4 4 true 4096).toOption.isSome = true := by decide +kernel
    rw [h] at this; cases this

/-- **The instances on the real run**: after `alloca` and after the covering `free`. -/
theorem liveAgree_run : ∃ q m', Mem.empty.pushFrame.alloca 4 4 false 4096 = .ok (q, m') ∧
    LiveAgree (μ1 q.blk).ι σ1 m' ∧
    LiveAgree (μ1 q.blk).ι (Equiv.Ops.VState.freeHeap σ1 (Z.ofInt 8) root1) (m'.setLive q.blk .freed) := by
  obtain ⟨q, m', hA⟩ := alloca_runs
  exact ⟨q, m', hA, liveAgree_alloca hA, liveAgree_free_root hA⟩

/-- **The `startsDead` mutation on the real run**. -/
theorem not_liveAgree_dead_run : ∃ q m', Mem.empty.pushFrame.alloca 4 4 true 4096 = .ok (q, m') ∧
    ¬ LiveAgree (μ1 q.blk).ι σ1 m' := by
  obtain ⟨q, m', hA⟩ := allocaDead_runs
  exact ⟨q, m', hA, not_liveAgree_startsDead hA⟩

end Equiv.Whole.RelF6.LiveAgreeExamples
