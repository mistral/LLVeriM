import LLVM2Lean.Tests.IR.Concurrency.Thread

/-!
# Tests of the shared heap at `Mem` (`IR/Concurrency/Shared.lean`) and of `tprogG`

At `Mem` the shared part is the heap lens's, a child starts on an empty stack, nothing is logged,
and the pool program over the heap (`tprogG`) runs a threaded program as `tprog` does.
-/

namespace LLVM2Lean.Tests.IR.Concurrency.Shared

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races
open LLVM2Lean.Tests.IR.Concurrency.Thread (porc createJoin)

-- A child's heap keeps the blocks and drops the frames.
#guard (LShared.child (Mem.empty.pushFrame)).frames.length == 0
#guard (Mem.empty.pushFrame).frames.length == 1

example (s : St) : shLens.get s = s.mem.heap := rfl
example (h h' : Heap) : LShared.ext (H := Mem) h h' = [] := rfl

/-- The end of a run of `tprogG` at `Mem`: the exit status, or another end. -/
def describeG (r : Except (Tid × Fault Outcome) Unit) : String :=
  match r with
  | .error (_, .err (.exit c)) => s!"exit {c.toNat}"
  | .error (i, .err _) => s!"error in {i.enc}"
  | .error (i, .join t _) => s!"join fault {i.enc} {t.enc}"
  | .error (i, .bar b _) => s!"barrier fault {i.enc} {b.enc}"
  | .ok () => "stop"

/-- Run `main` of `src` with `tprogG` at `Mem` under `sched`. -/
def runPoolG (src : String) (sched : Nat → Nat := fun _ => 0) : String :=
  match (do
    let m ← elaborateText src
    m.wf
    let some f := m.funcs.findIdx? (·.name == "main") | throw "no main"
    pure (m, f) : Except String (Module × FnId)) with
  | .error e => s!"error: {e}"
  | .ok (m, f) =>
    match Concurrency.run (tprogG (H := Mem) {} m) (porc sched) (threadsInit (entrySetup m f []))
    with
    | .ret _ (r, _) => describeG r
    | .div _ => "diverges"

-- The same ends as `tprog`'s (`LLVM2Lean/Tests/IR/Concurrency/Thread.lean`).
#guard runPoolG createJoin == "exit 42"
#guard runPoolG createJoin (fun n => n) == "exit 42"
#guard runPoolG createJoin (fun _ => 1) == "exit 42"

/-- `tprogG` at `Mem` steps as `tprog` (`tprogG_mem_step`) on a literal program. -/
example (m : Module) : (tprogG (H := Mem) {} m).step = (tprog {} m).step :=
  tprogG_mem_step {} m

end LLVM2Lean.Tests.IR.Concurrency.Shared
