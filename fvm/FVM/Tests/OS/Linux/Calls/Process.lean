import FVM.Tests.OS.Linux.Toy
import FVM.Libraries.OS.Linux.Calls.Process

/-!
# Tests of `FVM.Libraries.OS.Linux.Calls.Process`

The start, `getpid`, `gettid` and `getppid` run on the toy instance: the start asks the
environment once and installs its answer, and asks nothing once the state is started; `getpid`
returns the process id, and so does `gettid`, the id the start records for the main thread;
`getppid` asks the environment each time and keeps its answer, which two calls need not share
(reading K15).
-/

namespace FVM.Tests.OS.Linux

open FVM.OS FVM.OS.Linux

-- The start on a state not started: asked once, installed with thread `[]` as the starting one.
#guard match runSection (Process.start (P := Nat) [])
    (State.init ({ answers := [.start (startWith standardDescriptors)] } : Toy)) with
  | some (r, s) => r == some () && s.started && s.pid == 42 && s.slotAt 1 == .open 1 false &&
      s.kernelTids == [([], 42)] && s.extension.asked == [.start]
  | none => false

-- On a started state, the start asks nothing and changes nothing.
#guard match runSection (Process.start (P := Nat) [1, 0]) (t0) with
  | some (r, s) => r == some () && s.extension.asked == [] && s.slots == (t0).slots &&
      s.kernelTids == (t0).kernelTids
  | none => false

-- `getpid` returns the process id, asking nothing.
#guard (runSection (Process.getpid (P := Nat) (C := Unit)) (t0)).map (·.1) ==
  some (some (.done (.value 42)))

-- `gettid` returns the id the start records for the main thread, the process id, asking nothing.
#guard (t0).kernelTids.lookup [] == some 42
#guard match runSection (Process.gettid (P := Nat) (C := Unit)) (t0) with
  | some (r, s) => r == some (.done (.value 42)) && s.extension.asked == []
  | none => false

-- `getppid` asks the environment, returns its answer and keeps it.
#guard match runSection (Process.getppid (P := Nat) (C := Unit)) (t0 [.number 7]) with
  | some (r, s) => r == some (.done (.value 7)) && s.ppid == 7 && s.extension.asked == [.ppid] &&
      s.extension.log == []
  | none => false

-- Two calls need not agree: the parent of the start, `1`, then `7`, then `1` again, each the
-- environment's answer.
#guard match runSection (Process.getppid (P := Nat) (C := Unit)) (t0 [.number 7]) with
  | some (_, s) => (t0).ppid == 1 &&
      (runSection (Process.getppid (P := Nat) (C := Unit))
        { s with extension := { s.extension with answers := [.number 1] } }).map
        (fun (r, s') => (r, s'.ppid)) == some (some (.done (.value 1)), 1)
  | none => false

end FVM.Tests.OS.Linux
