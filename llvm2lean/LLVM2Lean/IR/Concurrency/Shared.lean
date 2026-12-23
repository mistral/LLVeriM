import LLVM2Lean.IR.Sem.HeapClass
import LLVM2Lean.IR.Spec.MemModel.Split
import LLVM2Lean.IR.Gpu.Region

/-!
# The heaps the threads share

(docs: threads and GPU launches, "The machine as a pool program"; memory model and atomic orderings,
"The heaps the semantics runs over")

`LShared H`: what the pool of threads needs of a heap `H` beyond the semantics' (`LHeap`,
`IR/Sem/HeapClass.lean`), so that the LLVM machine runs as a pool program over it
(`tprogG`, `IR/Concurrency/Thread.lean`):

* the part the threads share (`Sh`), where it sits in the heap (`shL`), and so in a thread's state
  (`shLens`): the pool keeps one copy of it, each thread the rest of its heap (its stack);
* the heap a spawned thread starts with (`child`): the shared part, with its own empty stack;
* the shared part seen as a concrete heap (`shHeap`), which the blocked threads' wake-up conditions
  read (`syncWordAt`, and the condition variables' wait queues, `Heap.queues`): a scheduling
  condition, not an access, so it reads no content request;
* the condition variables' wait queues replaced in the shared part (`setQueues`), which a part
  that holds none (the guessing heap's) ignores;
* the joins in progress, which `pthread_join` reads and notes (`joins?`, `setJoins`,
  `joinNote`): a part that keeps none (the guessing heap's, whose steps read nothing shared beside
  the log) answers `none` and ignores the update, and FVM's pool judges simultaneous joins then
  (`JoinFail.pending`);
* the memory events a step appends, read off the shared part before and after it (`ext`, of type
  `Ev`): the pool's hook for a heap that logs its accesses.

`Mem` is the first instance: the shared part is its `Heap` (`Mem.heap`, the blocks and their
contents; the frames are the thread's), `shLens` is the heap lens `heapL` (`shLens_mem`), a child
starts on an empty stack, the joins in progress are the heap's (`Heap.joins`), and no event is
logged.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.Memory

/-- **A heap the threads share**: the shared part and its lens, a child's heap, the shared part as
a concrete heap for wake-up conditions, and the events a step logs. -/
class LShared (H : Type) extends LHeap H where
  /-- The part of the heap the threads share. -/
  Sh : Type
  /-- Where the shared part sits in the heap. -/
  shL : Lens H Sh
  /-- The heap a thread spawned from a thread with heap `h` starts with: the shared part, with an
  empty stack of its own. -/
  child : H → H
  /-- The shared part as a concrete heap: what a blocked thread's wake-up condition reads, the
  condition variables' wait queues (`Heap.queues`) among it. -/
  shHeap : Sh → Heap
  /-- **The condition variables' wait queues replaced** in the shared part (`FVM.SyncObjects.QueueOps.set`,
  `syncQueues`), read back through `shHeap`; a shared part that holds no queues leaves them
  empty. -/
  setQueues : CondQueues → Sh → Sh
  /-- **The joins in progress** in the shared part (`Heap.joins`): each a joining thread and the
  thread it joins, from the step that blocks the join to the step that returns from it
  (`joinNote`, `joinDone`, `IR/Concurrency/ThreadLib.lean`); `none` for a shared part that keeps
  none, whose steps then judge no simultaneous joins: FVM's pool faults them
  (`JoinFail.pending`). -/
  joins? : Sh → Option (List (List Nat × List Nat))
  /-- **The joins in progress replaced** in the shared part, read back through `joins?`; a shared
  part that keeps none leaves it unchanged. -/
  setJoins : List (List Nat × List Nat) → Sh → Sh
  /-- The memory events a step logs. -/
  Ev : Type
  /-- The events a step logged, read off the shared part before and after it. -/
  ext : Sh → Sh → List Ev
  /-- **The thread's stack and the shared part are disjoint** (`LensDisjoint`,
  `FVM/Core/Memory/ProgUnknown.lean`): writing either leaves what the other reads. -/
  stack_sh : LensDisjoint HeapView.stackL shL

/-- The heap of a memory, as a lens: the blocks and their contents, the frames left in place. -/
def memHeapL : Lens Mem Heap where
  get m := m.heap
  set h m := h.toMem m.stack
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- **The whole memory is a shared heap**: its `Heap` is shared, a child starts on an empty stack,
the wake-up conditions read the heap itself, and nothing is logged. The default instance, as
`instLHeapMem`. -/
@[default_instance, reducible] instance instLSharedMem : LShared Mem :=
  { instLHeapMem with
    Sh := Heap
    shL := memHeapL
    child := fun m => m.heap.toMem {}
    shHeap := fun h => h
    setQueues := fun q h => { h with queues := q }
    joins? := fun h => some h.joins
    setJoins := fun j h => { h with joins := j }
    Ev := Empty
    ext := fun _ _ => []
    stack_sh := ⟨fun _ _ => rfl, fun _ _ => rfl⟩ }

/-- **The shared part of a thread's state** (`shL` through the state's heap field): the lens the
pool shares the heap through (`Prog.L`). -/
def shLens {H : Type} [LShared H] : Lens (StG H) (LShared.Sh H) where
  get s := LShared.shL.get s.mem
  set x s := s.setMem (LShared.shL.set x s.mem)
  get_set _ _ := LShared.shL.get_set _ _
  set_get s := by
    show s.setMem (LShared.shL.set (LShared.shL.get s.mem) s.mem) = s
    rw [LShared.shL.set_get]; rfl
  set_set x y s := by
    show (s.setMem (LShared.shL.set x s.mem)).setMem (LShared.shL.set y (LShared.shL.set x s.mem))
      = s.setMem (LShared.shL.set y s.mem)
    rw [LShared.shL.set_set]; rfl

/-- **The thread's stack in its state** (`HeapView.stackL` through the state's heap field). -/
def stackLens {H : Type} [HeapView H] : Lens (StG H) Stack where
  get s := s.stack
  set k s := s.setStack k
  get_set _ _ := HeapView.stackL.get_set _ _
  set_get s := by
    show s.setMem (HeapView.stackL.set (HeapView.stackL.get s.mem) s.mem) = s
    rw [HeapView.stackL.set_get]; rfl
  set_set k k' s := by
    show (s.setMem (HeapView.stackL.set k s.mem)).setMem
        (HeapView.stackL.set k' (HeapView.stackL.set k s.mem)) = s.setMem (HeapView.stackL.set k' s.mem)
    rw [HeapView.stackL.set_set]; rfl

/-- **The stack lens and the shared lens are disjoint**, from the heap's law
(`LShared.stack_sh`): a thread's stack operations leave the shared part alone, and the other
threads' writes to the shared part leave the thread's stack alone. -/
theorem stackLens_shLens {H : Type} [LShared H] : LensDisjoint (stackLens (H := H)) shLens where
  get_setT t s := LShared.stack_sh.get_setT t s.mem
  getT_set k s := LShared.stack_sh.getT_set k s.mem

/-- At `Mem` the shared part of a state is the heap lens's (`IR/Spec/MemModel/Split.lean`). -/
theorem shLens_mem : (shLens : Lens St Heap) = MemInst.heapL := rfl

@[simp] theorem shHeap_mem (h : Heap) : LShared.shHeap (H := Mem) h = h := rfl

@[simp] theorem child_mem (m : Mem) : LShared.child m = m.heap.toMem {} := rfl

section
variable {H : Type}

/-- **The launch's heap shares what its inner heap shares**: the shared part, its lens, a child's
heap, the wake-up view and the events are `H`'s; only the requests differ (the launch's guard on
every request, the region check on the content requests, `Regioned`). -/
instance instLSharedRegioned [LShared H] [HeapMem H] : LShared (Regioned H) :=
  { (inferInstance : LHeap (Regioned H)) with
    Sh := LShared.Sh H
    shL := LShared.shL (H := H)
    child := LShared.child (H := H)
    shHeap := LShared.shHeap (H := H)
    setQueues := LShared.setQueues (H := H)
    joins? := LShared.joins? (H := H)
    setJoins := LShared.setJoins (H := H)
    Ev := LShared.Ev H
    ext := LShared.ext (H := H)
    stack_sh := LShared.stack_sh (H := H) }

end

end LLVM2Lean.IR
