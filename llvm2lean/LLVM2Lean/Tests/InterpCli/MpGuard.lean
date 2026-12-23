import Interp
import LLVM2Lean.Tests.IR.Progress.Detect

/-!
# The guard on the `mustprogress` detector's second search (`Interp.mpUndecided`)

After a `timeout` whose cycle `Exec.mpAfter` does not judge `ub`, the interpreter searches again
at the reading with more UB (`Exec.mpAfterU`) only in a module where the readings may differ
(`Interp.mpReadingsMayDiffer`: an atomic access or a fence, a call of a built-in that may
synchronise without `allockind` (`Decl.countsAs`), or a loop whose latches disagree on its loop
identifier). `Interp.mpAfterU_eq_mpAfter` proves the guard changes no verdict; here:

* the progress tests' programs (`LLVM2Lean/Tests/IR/Progress/Detect.lean`) get the same verdict with the
  guard as without it, and the guard is off exactly on those without atomics, synchronising
  built-ins and open loops;
* `runFile`, which runs the guarded search, still answers `unsupported` on the spins only some
  readings judge (a `monotonic` access, a fence, an open loop) and `ub` or `timeout` elsewhere.
-/

namespace LLVM2Lean.Tests.InterpCli.MpGuard

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend LLVM2Lean.Interp
open LLVM2Lean.Tests.IR.Progress.Detect

/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-- `Detect.verdict` with the interpreter's guard on the second search (`mpReadingsMayDiffer`). -/
def guarded (src : String) (fuel cfuel : Nat) : String :=
  match elaborateText src with
  | .error e => s!"error: {e}"
  | .ok m =>
    match m.wf with
    | .error e => s!"wf: {e}"
    | .ok () =>
      match m.funcs.findIdx? (·.name == "main") with
      | none => "no main"
      | some f =>
        let h :=
          (Exec.run {} m (Exec.callSetup m f []) Orc.zero (fun (_ : Unit) _ _ => ()) fuel ()).1
        match h with
        | .done .. => "ret"
        | .stuck .. => "stuck"
        | .outOfFuel .. =>
          if (Exec.mpAfter {} m Orc.zero cfuel h).isSome then "ub"
          else if mpReadingsMayDiffer m && (Exec.mpAfterU {} m Orc.zero cfuel h).isSome then
            "unsupported"
          else "timeout"

/-- Whether the guard lets the second search run on `src`'s module. -/
def guardOn (src : String) : Option Bool :=
  match elaborateText src with
  | .ok m => some (mpReadingsMayDiffer m)
  | .error _ => none

/-- The module whose loop has two latches, only one flagged (`Module.mpOpen`). -/
def openTwoLatch : String := twoLatch.replace "b:\n  br label %h, !llvm.loop !0" "b:\n  br label %h"

/-- The progress tests' programs with their fuel and the detector's, and whether the guard is on. -/
def progressCases : List (String × Nat × Nat × Bool) := [
  (infloop, 1000, 1000, false), (mustprogress, 1000, 1000, false),
  (putsLoop, 1000, 1000, true), (counter 8, 1000, 4000, false), (counter 64, 1000, 4000, false),
  (mpCallee, 1000, 1000, false), (carveout, 1000, 1000, false), (chain, 1000, 1000, false),
  (csMP, 1000, 1000, false), (willretCarve, 1000, 1000, false), (loopSpin, 1000, 1000, false),
  (staleFlag, 1000, 1000, false), (c11Assume, 1000, 1000, false), (outerSpin, 1000, 1000, false),
  (sharedLatch, 1000, 1000, false), (loopCallee, 1000, 1000, false),
  (loopCarveout, 1000, 1000, false), (twoLatch, 1000, 1000, false),
  (openTwoLatch, 1000, 1000, true),
  (atomicSpin "  %v = load atomic i32, ptr @flag acquire, align 4", 1000, 1000, true),
  (atomicSpin "  %v = load atomic i32, ptr @flag seq_cst, align 4", 1000, 1000, true),
  (atomicSpin "  store atomic i32 0, ptr @flag release, align 4", 1000, 1000, true),
  (atomicSpin "  %v = atomicrmw add ptr @flag, i32 0 acq_rel, align 4", 1000, 1000, true),
  (atomicSpin "  %v = cmpxchg ptr @flag, i32 1, i32 1 seq_cst seq_cst, align 4", 1000, 1000, true),
  (atomicSpin "  %v = load atomic i32, ptr @flag monotonic, align 4", 1000, 1000, true),
  (atomicSpin "  %v = load atomic i32, ptr @flag unordered, align 4", 1000, 1000, true),
  (atomicSpin "  fence seq_cst", 1000, 1000, true),
  (atomicSpin "  %v = load atomic i32, ptr @flag syncscope(\"singlethread\") seq_cst, align 4",
    1000, 1000, true),
  (atomicSpin "  %v = cmpxchg ptr @flag, i32 1, i32 1 seq_cst monotonic, align 4", 1000, 1000,
    true),
  (atomicSpin "  %v = load i32, ptr @flag, align 4", 1000, 1000, false),
  (atomicSpin "  %v = load atomic i32, ptr @flag monotonic, align 4
  %w = load atomic i32, ptr @flag acquire, align 4", 1000, 1000, true),
  (atomicLoopSpin "  %v = load atomic i32, ptr @flag acquire, align 4", 1000, 1000, true),
  (atomicLoopSpin "  %v = load atomic i32, ptr @flag monotonic, align 4", 1000, 1000, true),
  (atomicLoopSpin "  %v = load i32, ptr @flag, align 4", 1000, 1000, false)]

-- The guard changes no verdict on the progress tests.
#guard progressCases.all fun (s, f, c, _) => guarded s f c == verdict s f c
-- It is off exactly where no atomic access, fence, synchronising built-in (`putsLoop`'s `puts`) or
-- open loop is.
#guard progressCases.all fun (s, _, _, on) => guardOn s == some on
-- Every verdict occurs: the comparison covers each branch.
#guard ["ub", "timeout", "unsupported"].all fun v =>
  progressCases.any fun (s, f, c, _) => verdict s f c == v

/-! ## `runFile` runs the guarded search -/

/-- The verdict of `runFile` on `src` with 1000 steps of fuel. -/
def cliVerdict (src : String) : String := (runFile 1000 "f.ll" src.toUTF8).verdict

#guard cliVerdict (atomicSpin "  %v = load atomic i32, ptr @flag monotonic, align 4") ==
  "unsupported"
#guard cliVerdict (atomicSpin "  fence seq_cst") == "unsupported"
#guard cliVerdict (atomicLoopSpin "  %v = load atomic i32, ptr @flag monotonic, align 4") ==
  "unsupported"
#guard cliVerdict openTwoLatch == "unsupported"
#guard cliVerdict (atomicSpin "  %v = load atomic i32, ptr @flag acquire, align 4") == "timeout"
#guard cliVerdict (atomicSpin "  %v = load i32, ptr @flag, align 4") == "ub"
#guard cliVerdict twoLatch == "ub"
#guard cliVerdict infloop == "timeout"
#guard cliVerdict (counter 64) == "timeout"

end LLVM2Lean.Tests.InterpCli.MpGuard
