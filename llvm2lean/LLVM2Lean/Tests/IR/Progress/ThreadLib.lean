import LLVM2Lean.Tests.IR.Progress.Detect
import LLVM2Lean.IR.Concurrency.ThreadExec

/-!
# Thread-library calls and `mustprogress`

(docs: termination and progress, "What counts as progress"; readings of LangRef, "Progress through
atomics and built-ins")

A call to a thread-library function (`ThreadFn`: the mutex, condition-variable and guard calls,
`pthread_self`, ...) never runs as a step of the sequential machine `sem`, the one `MPViol`,
`HasUB` and the detector read: there it is an external call to a standard-library name without
built-in semantics, `unsupported` after its boundary checks (`Decl.envRefusal?`). So a run that
reaches one halts, and has no `mustprogress` violation (one needs a run that never ends):
`SafeCallAt` excludes it as a bad end, and `HasUB` does not hold of it. A module that declares one
runs in the pool instead (`Module.threaded`), whose safety judgement asks for no progress duty
(`Module.noProgressDuties`) and whose interpreter run has no detector: a spin on
`pthread_mutex_trylock` in a `mustprogress` function ends in `timeout`, not `ub`. So `progAt`, the
sequential judgement's steps that count as progress, has nothing to count there: reading a
thread-library step as progress belongs to a progress judgement over the pool's runs (docs: limits,
"No progress judgement for threads").

The tests pin it: the sequential machine refuses the first thread-library call; the pool spins until
its fuel runs out, on a call that may synchronise (`trylock`) and on one that cannot
(`pthread_self`) alike; a spin on a built-in that cannot synchronise, in a module without the thread
library, is still `mustprogress` UB.
-/

namespace LLVM2Lean.Tests.IR.Progress.ThreadLib

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races
open LLVM2Lean.Tests.IR.Progress.Detect (verdict)

/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-- How the sequential machine's run of `main` of `src` ends within `fuel` steps: `ret`, the
error outcome's kind, or `timeout`. -/
def seqEnd (src : String) (fuel : Nat := 1000) : String :=
  match elaborateText src with
  | .error e => s!"error: {e}"
  | .ok m =>
    match m.funcs.findIdx? (·.name == "main") with
    | none => "no main"
    | some f =>
      match (Exec.run {} m (Exec.callSetup m f []) Orc.zero (fun (_ : Unit) _ _ => ()) fuel ()).1 with
      | .done _ (.ok _, _) => "ret"
      | .done _ (.error (.ub _), _) => "ub"
      | .done _ (.error (.unsupported _), _) => "unsupported"
      | .done _ (.error _, _) => "other"
      | .outOfFuel .. => "timeout"
      | .stuck .. => "stuck"

/-- How the pool's run of `main` of `src` (over the registry, as the interpreter runs a threaded
module, `Prepared.runPool`) ends within `fuel` pool steps, at the zero oracles and the first
ready thread: `done` or `timeout`. -/
def poolEnd (src : String) (fuel : Nat := 400) : String :=
  match elaborateText src with
  | .error e => s!"error: {e}"
  | .ok m =>
    match m.funcs.findIdx? (·.name == "main") with
    | none => "no main"
    | some f =>
      match runPoolRN {} m { thr := fun _ => Orc.zero, sched := fun _ => 0 } fuel
          (threadsInitR (entrySetup m f []) m.spawns) with
      | .done .. => "done"
      | .outOfFuel .. => "timeout"
      | .stuck .. => "stuck"

/-- A `mustprogress` `main` that takes a mutex, then spins on `pthread_mutex_trylock` of it, which
fails (`EBUSY`) at every round: each round is a `cmpxchg` `acquire` of the lock word (the mutex's
protocol; docs: threads and GPU launches, "Mutexes, condition variables and one-time
initialisation"), an access that may synchronise. -/
def trySpin : String := "
declare i32 @pthread_mutex_lock(ptr)
declare i32 @pthread_mutex_trylock(ptr)
@m = global [40 x i8] zeroinitializer, align 8
define i32 @main() mustprogress {
entry:
  %a = call i32 @pthread_mutex_lock(ptr @m)
  br label %h
h:
  %r = call i32 @pthread_mutex_trylock(ptr @m)
  %c = icmp eq i32 %r, 0
  br i1 %c, label %done, label %h
done:
  ret i32 0
}"

/-- A `mustprogress` `main` that spins on `pthread_self`, which accesses no memory and cannot
synchronise. -/
def selfSpin : String := "
declare i64 @pthread_self()
define i32 @main() mustprogress {
entry:
  br label %h
h:
  %r = call i64 @pthread_self()
  %c = icmp eq i64 %r, 0
  br i1 %c, label %done, label %h
done:
  ret i32 0
}"

/-- A `mustprogress` `main` that spins on `strlen` of a constant, a built-in that cannot
synchronise (`Libc.Fn.maySync`), in a module that declares no thread-library function. -/
def strlenSpin : String := "
declare i64 @strlen(ptr)
@s = constant [3 x i8] c\"ab\\00\"
define i32 @main() mustprogress {
entry:
  br label %h
h:
  %n = call i64 @strlen(ptr @s)
  %c = icmp eq i64 %n, 0
  br i1 %c, label %done, label %h
done:
  ret i32 0
}"

-- The sequential machine refuses the first thread-library call: its run halts, so it violates
-- no `mustprogress` obligation.
#guard seqEnd trySpin == "unsupported"
#guard seqEnd selfSpin == "unsupported"
-- The pool spins until the fuel runs out, whether the call may synchronise or not: nothing judges
-- a threaded module's progress, so neither is UB.
#guard poolEnd trySpin == "timeout"
#guard poolEnd selfSpin == "timeout"
-- Control: a silent spin on a built-in that cannot synchronise is UB.
#guard verdict strlenSpin 1000 1000 == "ub"

end LLVM2Lean.Tests.IR.Progress.ThreadLib
