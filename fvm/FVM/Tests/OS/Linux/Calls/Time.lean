import FVM.Tests.OS.Linux.Toy
import FVM.Libraries.OS.Linux.Calls.Time

/-!
# Tests of `FVM.Libraries.OS.Linux.Calls.Time`

`clock_gettime` run on the toy instance: an answered clock writes its reading at the buffer as a
`__kernel_timespec` record and returns `0`; a clock that never goes back asks for a reading no
earlier than its last, the wall clock for any; the ids of reading K09 answered, invalid or not
modelled; and no kernel location touched.
-/

namespace FVM.Tests.OS.Linux

open FVM.OS FVM.OS.Linux FVM.OS.Linux.X86_64

/-- A `clock_gettime` of clock `c` into address `8`, from state `s`. -/
def clockOn (c : Int) (s : State Toy) : Option (Option (Next Unit) × State Toy) :=
  runSection (Time.clock_gettime (C := Unit) c 8) s

/-- The state `s` with the oracle to answer `answers`, its questions forgotten. -/
def clockAnswering (s : State Toy) (answers : List Answer) : State Toy :=
  { s with extension := { s.extension with answers, asked := [] } }

-- `CLOCK_MONOTONIC` at 1.5 s: the record's bytes at address 8, the reading kept, nothing touched.
#guard match clockOn 1 (t0 [.time 1500000000]) with
  | some (r, s) =>
    r == some (.done (.value 0)) &&
    (s.extension.memory.drop 8).take 16 ==
      [1, 0, 0, 0, 0, 0, 0, 0, 0x00, 0x65, 0xCD, 0x1D, 0, 0, 0, 0] &&
    s.clocks == [(1, 1500000000)] && s.extension.asked == [.clock 1 0] && s.extension.log == []
  | none => false

-- A second reading of `CLOCK_MONOTONIC` asks for one no earlier than the first.
#guard match clockOn 1 (t0 [.time 1500000000]) with
  | some (_, s) => match clockOn 1 (clockAnswering s [.time 2000000000]) with
    | some (r, s') => r == some (.done (.value 0)) &&
        s'.extension.asked == [.clock 1 1500000000] && s'.clocks == [(1, 2000000000)]
    | none => false
  | none => false

-- `CLOCK_REALTIME` may go back: each reading may be any, and none is kept.
#guard match clockOn 0 (t0 [.time 9]) with
  | some (_, s) => match clockOn 0 (clockAnswering s [.time 3]) with
    | some (r, s') => r == some (.done (.value 0)) && s'.extension.asked == [.clock 0 0] &&
        s'.clocks == []
    | none => false
  | none => false

-- Reading K09: ids 0 to 7 and 11 answered.
#guard [0, 1, 2, 3, 4, 5, 6, 7, 11].all fun c =>
  (clockOn c (t0 [.time 5])).map (·.1) == some (some (.done (.value 0)))

-- Ids 10, 12 to 15 and 24 on fail with `EINVAL`.
#guard [10, 12, 13, 14, 15, 24, 100].all fun c =>
  (clockOn c (t0)).map (·.1) == some (some (Next.fail ErrorNumber.EINVAL))

-- The alarm clocks, the auxiliary clocks and the negative ids are not modelled.
#guard [8, 9, 16, 23, -1, -6].all fun c => (clockOn c (t0)).map (·.1) == some (some .unsupported)

/-- `clock_gettime` touches no kernel location. -/
example (c : Int) : (Time.clock_gettime (X := Toy) (C := Unit) c (8 : Nat)).TouchesOk :=
  Time.clock_gettime_touchesOk c 8

end FVM.Tests.OS.Linux
