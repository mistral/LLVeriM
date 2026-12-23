import LLVM2Lean.IR.Sem.Harness
import LLVM2Lean.IR.Sem.Sys.Gate

/-!
# Tests of the OS entries' main-thread gate (`IR/Sem/Sys/Gate.lean`)

The main thread of a sequential run passes the gate; another thread, or a thread of a GPU launch,
gets `unsupported`.
-/

namespace LLVM2Lean.Tests.IR.Sem.Sys.Gate

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.Harness

/-- An OS entry that reads the OS state's process id, run at thread `w`. -/
def pidAt (w : Who) : M Nat :=
  haveI : Who := w
  Sys.onMain do return (← LHeap.osReq w .get).pid

#guard value? (pidAt Who.main) == some 0
#guard isUnsupported (pidAt (Who.ofTid [0]))
#guard isUnsupported (pidAt (Who.launched .root default))

example : Sys.mainOnly Who.main = true := rfl
example : Sys.mainOnly (Who.ofTid [1, 0]) = false := rfl
example : Sys.mainOnly (Who.launched .root default) = false := rfl

/-- The gate writes nothing of its own. -/
example (x : M Nat) (h : Fixes StG.atexit x) :
    Fixes StG.atexit (haveI : Who := Who.ofTid [0]; Sys.onMain x) :=
  @Sys.fixes_onMain Mem Nat _ _ (Who.ofTid [0]) _ _ h

end LLVM2Lean.Tests.IR.Sem.Sys.Gate
