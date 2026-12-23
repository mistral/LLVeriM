import FVM.Core.Memory.Thread
import LLVM2Lean.IR.Spec.MemModel.Lens
import LLVM2Lean.IR.Memory.Split
import LLVM2Lean.IR.Memory.Model.HeapPlain
import LLVM2Lean.IR.Memory.Model.HeapLaws
import FVM.Core.Choice.Partial
import FVM.Core.Trace.Step

/-!
# The two lenses onto the semantic state's memory: the heap and the thread's stack

The instance's memory is the heap, shared by the threads; the stack is the running
thread's own state, behind a lens disjoint from the memory lens (`FVM/Core/Memory/Thread.lean`;
docs: what LLVM2Lean takes from FVM, "A stack per thread beside the shared part"). The semantics
keeps `StG.mem : Mem` (`IR/Memory/Split.lean`: `Mem` is a heap and a stack), and the two lenses
write disjoint fields of it:

* `heapL : Lens St Heap` (the blocks and contents of `St.mem`) and `stackL : Lens St Stack`
  (its frames, `used`, `peak` and `copies`), each with the three lens laws;
* they are disjoint (`heapL_stackL_disjoint`) and their writes commute (`heapL_stackL_comm`), what
  `ViaRun.memOpT` and `LTriple.memOpT` ask of a memory lens and a thread lens;
* the whole memory is the heap put back on the stack (`stL_get_split`), and writing both parts is
  writing the memory (`stL_set_split`).

**The semantics' memory steps through the two lenses.** A memory step of the semantics that is an
operation of the instance (`IR/Spec/MemModel/Coverage.lean`) is that operation through `stL`
(`liftMem_run_eq`, `IR/Spec/MemModel/Lens.lean`, and the per-site lemmas of
`IR/Spec/MemModel/Ops.lean`). Over the heap (`IR/Memory/Model/Heap.lean`):

* a plain operation is the heap operation through `heapL` (`memOpL_stL_plain`), since it neither
  reads nor writes the stack (`stackFree`); a threaded one is the heap operation's family through
  `memOpT heapL stackL` (`memOpL_stL_thr`): the thread's stack read, passed, and the new one
  written back;
* so each per-site lemma at `stL` gives the step over the heap by one rewrite; `liftMem_heap` and
  `liftMem_thr` state the general forms for `liftMem`.
-/

namespace LLVM2Lean.IR.MemInst

open LLVM2Lean FVM LLVM2Lean.IR FVM.Memory

/-- **The heap lens**: the shared part of the semantic state's memory. -/
def heapL : Lens St Heap where
  get s := s.mem.heap
  set h s := s.setMem (h.toMem s.mem.stack)
  get_set _ _ := rfl
  set_get s := by cases s; rfl
  set_set _ _ _ := rfl

/-- **The stack lens**: the running thread's frames and stack accounting. -/
def stackL : Lens St Stack where
  get s := s.mem.stack
  set k s := s.setMem (s.mem.heap.toMem k)
  get_set _ _ := rfl
  set_get s := by cases s; rfl
  set_set _ _ _ := rfl

/-- The heap and the stack are disjoint parts of the state. -/
theorem heapL_stackL_disjoint : LensDisjoint heapL stackL :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- Writing the heap and writing the stack commute (two fields of `Mem`). -/
theorem heapL_stackL_comm (h : Heap) (k : Stack) (s : St) :
    stackL.set k (heapL.set h s) = heapL.set h (stackL.set k s) := rfl

/-- The memory is the heap put back on the stack. -/
theorem stL_get_split (s : St) : stL.get s = (heapL.get s).toMem (stackL.get s) := rfl

/-- Writing a memory is writing its heap and its stack. -/
theorem stL_set_split (m : Mem) (s : St) : stL.set m s = heapL.set m.heap (stackL.set m.stack s) :=
  rfl

/-- Writing the heap keeps everything but the memory's heap: the stack and the other fields. -/
theorem heapL_set_stack (h : Heap) (s : St) : stackL.get (heapL.set h s) = stackL.get s := rfl

/-- The oracle counters lie outside the heap (what `LTriple.decode` needs). -/
theorem heapL_setTicks (s : St) (t : Ticks) : heapL.get (HasTicks.setTicks s t) = heapL.get s := rfl

/-! ## The semantics' memory steps over the heap -/

open FVM.SemM in
/-- **A plain operation's step is the heap operation through the heap lens**: the operation run
through `stL` on the semantic state is its lowering through `heapL` (the thread's stack untouched),
for an operation that neither reads nor writes the stack. -/
theorem memOpL_stL_plain {β : Type} (o : Op β) (ho : HOp β) (hl : ho.low = .plain {} o)
    (hsf : StackFree o) : (memOp stL id o : M β) = memOp heapL id ho := by
  apply SemM.ext
  intro orc s
  rw [run_memOp, run_memOp]
  have e₁ : MemModel.run (μ := Mem) o (stL.get s) =
      mapStk s.mem.stack (MemInst.run o (s.mem.heap.toMem {})) :=
    hsf s.mem.stack (s.mem.heap.toMem {})
  have e₂ : MemModel.run (μ := Heap) ho (heapL.get s) =
      (Low.plain {} o).run Mem.split (heapL.get s) := by
    show ho.low.run Mem.split _ = _
    rw [hl]
  rw [e₁, e₂, lowRun_eq]
  dsimp only [Low.plain, heapL]
  cases MemInst.run o (s.mem.heap.toMem {}) with
  | error e => rfl
  | ok r => rfl

open FVM.SemM in
/-- **A threaded operation's step is the heap operation's family through the two lenses**: the
operation run through `stL` is `memOpT heapL stackL` of the family that lowers to it at each
stack, which reads the thread's stack, runs on the heap put on it and writes the new stack back. -/
theorem memOpL_stL_thr {β : Type} (o : Op β) (f : Stack → HOp (β × Stack))
    (hl : ∀ k, (f k).low = .thr k o) : (memOp stL id o : M β) = memOpT heapL stackL id f := by
  apply SemM.ext
  intro orc s
  unfold memOpT
  rw [run_bind_ok (show (getT stackL : M Stack).run orc s = .ret [] (.ok s.mem.stack, s) from rfl),
    T.prepend_nil]
  have e : MemModel.run (μ := Heap) (f s.mem.stack) (heapL.get s) =
      (Low.thr s.mem.stack o).run Mem.split (heapL.get s) := by
    show (f s.mem.stack).low.run Mem.split _ = _
    rw [hl]
  have hrun : MemInst.run o (s.mem.heap.toMem s.mem.stack) = MemInst.run o s.mem := rfl
  rw [run_memOp]
  cases hr : MemInst.run o s.mem with
  | ok r =>
    obtain ⟨v, m⟩ := r
    have hm : (memOp heapL id (f s.mem.stack) : M (β × Stack)).run orc s =
        .ret [] (.ok (v, m.stack), heapL.set m.heap s) := by
      rw [run_memOp, e, lowRun_eq]
      dsimp only [Low.thr, heapL]
      rw [hrun, hr]
    rw [run_bind_ok hm, T.prepend_nil,
      run_bind_ok (show (setT stackL m.stack : M Unit).run orc (heapL.set m.heap s) =
        .ret [] (.ok (), stackL.set m.stack (heapL.set m.heap s)) from rfl),
      T.prepend_nil, run_pure]
    have hr' : MemModel.run (μ := Mem) o (stL.get s) = .ok (v, m) := hr
    rw [hr']
    rfl
  | error e₀ =>
    have hm : (memOp heapL id (f s.mem.stack) : M (β × Stack)).run orc s =
        .ret [] (.error e₀, s) := by
      rw [run_memOp, e, lowRun_eq]
      dsimp only [Low.thr, heapL]
      rw [hrun, hr]
      rfl
    rw [run_bind_error hm]
    have hr' : MemModel.run (μ := Mem) o (stL.get s) = .error e₀ := hr
    rw [hr']
    rfl

/-- `liftMem` of a plain operation is the heap operation through the heap lens. -/
theorem liftMem_heap {β : Type} (o : Op β) (ho : HOp β) (hl : ho.low = .plain {} o)
    (hsf : StackFree o) : (liftMem (MemInst.run o) : M β) = memOp heapL id ho :=
  (SemM.ext (liftMem_run_eq o)).trans (memOpL_stL_plain o ho hl hsf)

/-- `liftMem` of a threaded operation is its family through the two lenses. -/
theorem liftMem_thr {β : Type} (o : Op β) (f : Stack → HOp (β × Stack))
    (hl : ∀ k, (f k).low = .thr k o) : (liftMem (MemInst.run o) : M β) = memOpT heapL stackL id f :=
  (SemM.ext (liftMem_run_eq o)).trans (memOpL_stL_thr o f hl)

end LLVM2Lean.IR.MemInst
