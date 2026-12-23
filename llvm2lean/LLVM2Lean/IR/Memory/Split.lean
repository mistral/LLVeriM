import LLVM2Lean.IR.Memory.Wf
import FVM.Core.Memory.Lowering
import FVM.Core.Choice.Partial
import FVM.Core.Trace.Step

/-!
# The memory split into a heap and a stack

(docs: what LLVM2Lean takes from FVM, "A stack per thread beside the shared part")

`Mem` (`Memory/Mem.lean`) holds two kinds of state. The **heap**, the blocks and their contents,
is shared: another thread may reach any block, a stack block included, through an escaped pointer.
The **stack**, the frames with the stack use, its peak and the pending calls' `byval` copies
(`frames`, `used`, `peak`, `copies`), is the running thread's own. The split puts the stack in
the thread's state, behind a lens disjoint
from the memory lens (`FVM/Core/Memory/Thread.lean`), and the heap in the instance's memory state.
Kept in the memory state, the stack would be overwritten by the memory lens of another thread; kept
in the memory state but outside its global part, it would break read determinism, since `popFrame`,
`alloca` and `lifetime` read it. (`freeCopy`'s guard reads the copy's record, `Fixed.copy`,
not the stack.)

This module names the two parts; `Mem` and the semantics are unchanged.

1. `Heap` (`blocks`, `contents`, the address `mark`, the condition variables' `queues`, the joins in
   progress `joins`) and
   `Stack` (`frames`, `used`, `peak`, `copies`), the projections
   `Mem.heap`, `Mem.stack` and their inverse `Heap.toMem`: `Mem` is `Heap × Stack`
   (`toMem_heap_stack`, `heap_toMem`, `stack_toMem`), the Core's split `Mem.split`
   (`FVM/Core/Memory/Lowering.lean`), whose thread part's lens is the stack lens `Mem.stackL`.
2. **`Mem.Wf` split.** `Mem.HWf`, the heap clauses of `Mem.Wf` (`nonnull`, `contents`, `placed`),
   which read only the heap (`HWf.congr`, `hwf_toMem_iff`), so they hold of a heap whatever stack
   runs on it (`Heap.Wf`); `Mem.FWf`, the frame clauses (`owned`, `unique`), which join the heap
   and the stack. `Mem.Wf` is their conjunction (`wf_iff`).

The lenses onto the two parts of the semantic state are `IR/Spec/MemModel/Split.lean`.
-/

namespace LLVM2Lean.IR
open FVM

open Std

/-- The shared part of the memory: the block records, the stored bytes, the address mark
(`Mem.mark`), the condition variables' wait queues (`Mem.queues`) and the joins in progress
(`Mem.joins`). -/
structure Heap where
  blocks : Array BlockMeta
  contents : Mem.Contents
  mark : Nat := 2 ^ 64
  queues : CondQueues := {}
  joins : List (List Nat × List Nat) := []

/-- A thread's stack: its function frames, innermost first, the stack bytes charged and their
high-water mark (docs: memory, "The stack budget"). -/
structure Stack where
  frames : List Frame := []
  used : Nat := 0
  peak : Nat := 0
  /-- The `byval` copies of the pending calls, each with the depth of the frame that made it
  (`Mem.copies`). -/
  copies : List (Nat × BlockId) := []

/-- A memory made of a heap and a stack. -/
def Heap.toMem (h : Heap) (k : Stack) : Mem :=
  ⟨h.blocks, h.contents, k.frames, k.used, k.peak, h.mark, k.copies, h.queues, h.joins⟩

/-- The blocks the frames of a stack own (`Mem.owned`). -/
def Stack.owned (k : Stack) : List BlockId := k.frames.flatMap (·.blks)

/-- The `byval` copies of a stack's pending calls (`Stack.copies`), newest first. -/
def Stack.copyBlks (k : Stack) : List BlockId := k.copies.map (·.2)

/-- The `byval` copies made by the frame at depth `d` (the frame count when each was made). -/
def Stack.copiesAt (k : Stack) (d : Nat) : List BlockId :=
  (k.copies.filter (·.1 == d)).map (·.2)

/-- **Note a `byval` copy** `b` on the stack, with the frame that made it: the innermost, the
caller, whose depth is the frame count (`makeCopies`, after `allocCopy`). -/
def Stack.noteCopy (b : BlockId) (k : Stack) : Except Outcome Stack :=
  .ok { k with copies := (k.frames.length, b) :: k.copies }

/-- The block a pointer with provenance points into (`none` for another value): a `byval` copy's
(`Stack.dropCopy`). -/
def Val.copyBlk? : Val → Option BlockId
  | .ptr (.val p) => some p.blk
  | _ => none

/-- **Forget the `byval` copy** `v` when its call ends (`IR.freeCopy`, after `Mem.freeCopy`):
its block leaves the stack's list. Unchanged for a value that is not a pointer with provenance. -/
def Stack.dropCopy (v : Val) (k : Stack) : Except Outcome Stack :=
  .ok { k with copies := k.copies.filter fun c => v.copyBlk? != some c.2 }

/-- **Forget the copies made by the frame at depth `d`** (`Stack.copiesAt`), once ended
(`freeThreadStack`). -/
def Stack.dropCopiesAt (d : Nat) (k : Stack) : Except Outcome Stack :=
  .ok { k with copies := k.copies.filter (·.1 != d) }

namespace Mem

/-- The heap of a memory. -/
def heap (m : Mem) : Heap := ⟨m.blocks, m.contents, m.mark, m.queues, m.joins⟩

/-- The stack of a memory. -/
def stack (m : Mem) : Stack := ⟨m.frames, m.used, m.peak, m.copies⟩

@[simp] theorem toMem_heap_stack (m : Mem) : m.heap.toMem m.stack = m := rfl

@[simp] theorem heap_toMem (h : Heap) (k : Stack) : (h.toMem k).heap = h := rfl

@[simp] theorem stack_toMem (h : Heap) (k : Stack) : (h.toMem k).stack = k := rfl

theorem owned_toMem (h : Heap) (k : Stack) : (h.toMem k).owned = k.owned := rfl

/-- **`Mem` is a heap and a stack**: the Core's split of a state into a shared part and a thread
part (`FVM/Core/Memory/Lowering.lean`). -/
def split : FVM.Memory.MemSplit Mem Heap Stack where
  join := Heap.toMem
  shared := heap
  thread := stack
  join_shared_thread := toMem_heap_stack
  shared_join := heap_toMem
  thread_join := stack_toMem

/-- Two memories with the same heap and the same stack are equal. -/
theorem ext_heap_stack {m m' : Mem} (hh : m.heap = m'.heap) (hk : m.stack = m'.stack) : m = m' := by
  rw [← toMem_heap_stack m, ← toMem_heap_stack m', hh, hk]

/-! ## The heap clauses and the frame clauses of `Wf` -/

/-- **The heap clauses of `Wf`**: the null block exists, every stored byte lies inside a block, and
the layout invariant. They read only the heap (`HWf.congr`). -/
structure HWf (m : Mem) : Prop where
  nonnull : 0 < m.blocks.size
  contents : ∀ b o, (b, o) ∈ m.contents → ∃ k, m.meta? b = some k ∧ o < k.size
  placed : m.Placed

/-- **The frame clauses of `Wf`**: every block a frame owns exists, is a stack block, is not
freed and is no `byval` copy, and no block is owned twice. They join the heap (the records) and the
stack (the frames). -/
structure FWf (m : Mem) : Prop where
  owned : ∀ fr ∈ m.frames, ∀ b ∈ fr.blks,
    ∃ k, m.meta? b = some k ∧ k.kind = .stack ∧ k.live ≠ .freed ∧ k.copy = false
  unique : m.owned.Nodup

theorem Wf.toHWf {m : Mem} (hw : m.Wf) : m.HWf := ⟨hw.nonnull, hw.contents, hw.placed⟩

theorem Wf.toFWf {m : Mem} (hw : m.Wf) : m.FWf := ⟨hw.owned, hw.unique⟩

theorem wf_iff {m : Mem} : m.Wf ↔ m.HWf ∧ m.FWf :=
  ⟨fun hw => ⟨hw.toHWf, hw.toFWf⟩, fun ⟨h, f⟩ => ⟨h.nonnull, h.contents, f.owned, f.unique, h.placed⟩⟩

/-- The heap clauses read only the blocks, the contents and the mark. -/
theorem HWf.congr {m m' : Mem} (hw : m.HWf) (hb : m'.blocks = m.blocks)
    (hc : m'.contents = m.contents) (hk : m'.mark = m.mark := by rfl) : m'.HWf where
  nonnull := hb ▸ hw.nonnull
  contents b o h := by
    rw [hc] at h
    obtain ⟨k, hk, ho⟩ := hw.contents b o h
    exact ⟨k, by rw [meta?, hb]; exact hk, ho⟩
  placed := hw.placed.of_blocks hb hk

/-- With no frames, the frame clauses hold: the heap clauses are the whole invariant. -/
theorem FWf.nil {m : Mem} (hf : m.frames = []) : m.FWf where
  owned fr h := by rw [hf] at h; cases h
  unique := by simp [Mem.owned, hf]

/-- A block marked as a `byval` copy is owned by no frame (`Wf.not_owned_of_copy`). -/
theorem FWf.not_owned_of_copy {m : Mem} (hf : m.FWf) {b : BlockId} (hc : m.copyAt b = true) :
    b ∉ m.owned :=
  fun ho => by
    obtain ⟨fr, hfr, hb⟩ := Mem.mem_owned.mp ho
    obtain ⟨k, hk, -, -, hk'⟩ := hf.owned fr hfr b hb
    simp [copyAt, hk, hk'] at hc

end Mem

/-- **The heap invariant**: the heap clauses of `Mem.Wf`, which hold whatever stack runs on the
heap (`hwf_toMem_iff`). -/
def Heap.Wf (h : Heap) : Prop := (h.toMem {}).HWf

theorem hwf_toMem_iff {h : Heap} {k : Stack} : (h.toMem k).HWf ↔ h.Wf :=
  ⟨fun hw => hw.congr rfl rfl, fun hw => hw.congr rfl rfl⟩

theorem Mem.hwf_iff_heap {m : Mem} : m.HWf ↔ m.heap.Wf :=
  ⟨fun hw => hw.congr rfl rfl, fun hw => hw.congr rfl rfl⟩

/-- The empty heap (only the null block) satisfies the heap invariant. -/
theorem Heap.wf_empty : (Mem.empty.heap).Wf := Mem.hwf_iff_heap.mp Mem.Wf.empty.toHWf

end LLVM2Lean.IR
