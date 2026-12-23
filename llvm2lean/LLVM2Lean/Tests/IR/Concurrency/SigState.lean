import LLVM2Lean.IR.Concurrency.ThreadLib
import LLVM2Lean.IR.Sem.Exec

/-!
# Tests of the thread's own signal state (`StG.sig`, `StG.child`, `StG.nonHeap`)

A thread that `pthread_create` starts keeps its creator's mask and nothing else: its handler
contexts, its forced delivery, its saved mask and its alternate signal stack start empty. A heap
step's frame (`StG.nonHeap`) names the field, so a step that writes it is not a heap step.
-/

namespace LLVM2Lean.Tests.IR.Concurrency.SigState

open LLVM2Lean FVM LLVM2Lean.IR

/-- A handler's context. -/
def ctx : SigCtx :=
  { kind := .async, signal := 10, info := { signo := 10, uid := 0 }, saved := 6,
    hiddenActive := [0], blocks := [3], errnoAtEntry := some (.int 32 (.val 4)) }

/-- A signal state with every part set. -/
def full : OS.ThreadSignals SigCtx :=
  { mask := 5, contexts := [ctx], forced := true, saved := some 7,
    alternateStack := some (1, 2, 3) }

/-- A state with `full`. -/
def withFull : St := St.init.setSig full

-- The new field is the setter's value, and starts empty.
#guard withFull.sig == full
#guard St.init.sig == {}

-- A child keeps the mask and nothing else.
#guard withFull.child.sig == { mask := 5 }
#guard withFull.child.sig.mask == withFull.sig.mask
#guard withFull.child.sig.contexts.isEmpty
#guard !withFull.child.sig.forced
#guard withFull.child.sig.saved.isNone
#guard withFull.child.sig.alternateStack.isNone

-- A child's mask is its parent's whatever the rest holds.
example (s : St) : s.child.sig = { mask := s.sig.mask } := rfl

-- `nonHeap` sees the field: it reads the thread's signal state, and states that differ there
-- differ outside their heaps.
#guard withFull.nonHeap.sig == full
example (s : St) (g : OS.ThreadSignals SigCtx) : (s.setSig g).nonHeap.sig = g := rfl
#guard withFull.nonHeap.sig != St.init.nonHeap.sig

end LLVM2Lean.Tests.IR.Concurrency.SigState
