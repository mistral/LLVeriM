import FVM.Tests.OS.Linux.Toy
import FVM.Libraries.OS.Linux.Calls.Exit

/-!
# Tests of `FVM.Libraries.OS.Linux.Calls.Exit`

`exit_group`, `exit` and a thread's start run on the toy instance: the status is the low byte of
the argument (reading K11); the first group exit's status wins (reading K16), under the signal
lock; `exit` drops the thread's share of the table, and a thread's start takes one.
-/

namespace FVM.Tests.OS.Linux

open FVM.OS FVM.OS.Linux FVM.Memory.WeakModels

/-- An `exit_group` with argument `n`, from state `s`. -/
def exitGroupOn (n : Nat) (s : State Toy) : Option (Option (Next Unit) × State Toy) :=
  runSection (Exit.exit_group (P := Nat) (C := Unit) n) s

-- Reading K11: `0x1234` gives 52, `256` gives 0; the status recorded under the signal lock.
#guard match exitGroupOn 0x1234 (t0) with
  | some (r, s) => r == some (.exitGroup 52) && s.signals.exit == some 52 &&
      s.extension.log == [(.signalLock, .lock), (.signalLock, .lock)] &&
      s.version .signalLock == 1
  | none => false
#guard (exitGroupOn 256 (t0)).map (·.1) == some (some (.exitGroup 0))
#guard (exitGroupOn 0 (t0)).map (·.1) == some (some (.exitGroup 0))

-- Reading K16: a second group exit finds the first's status, which wins.
#guard match exitGroupOn 3 (t0) with
  | some (_, s) => (exitGroupOn 5 s).map (·.1) == some (some (.exitGroup 3))
  | none => false

-- `exit` with `0x1ff` ends the thread with 255, its share of the table dropped, fully ordered.
#guard match runSection (Exit.exit (P := Nat) (C := Unit) 0x1ff) (shared (t0)) with
  | some (r, s) => r == some (.exitThread 255) && s.counterAt .tableSharers == 1 &&
      s.extension.log == [(.tableSharers, .update .relaxed true)]
  | none => false

-- A thread's start takes a share of the table, relaxed.
#guard match runSection (Exit.spawn (P := Nat)) (t0) with
  | some (r, s) => r == some () && s.counterAt .tableSharers == 2 &&
      s.extension.log == [(.tableSharers, .update .relaxed false)]
  | none => false

end FVM.Tests.OS.Linux
