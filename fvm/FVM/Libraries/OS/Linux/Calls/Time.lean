import FVM.Libraries.OS.Linux.Calls.Basic

/-!
# `clock_gettime`

Provisional: a release may change it without an alias (CONTRIBUTING, "Stability tiers").

`clock_gettime` reads a clock and writes its reading to the caller's memory as a
`__kernel_timespec` record, in one section that touches no kernel location: the clock's value is
the environment's answer (`Ask.clock`) (`kernel/time/posix-timers.c:1147-1163`, Linux v6.18.66)
(docs: operating system, "Calls of their own"). Which ids name a clock is reading K09:

* **Answered**: ids 0 to 7 and 11. A clock that never goes back (`monotone`) answers no earlier
  than its last reading, which the state keeps (`State.clocks`); the wall clocks, which an
  administrator may set back, and the calling thread's processor time answer any reading (docs:
  operating system, "Known wrong answers of this release").
* **Invalid**: ids 10, 12 to 15, and 24 or more, which no configuration fills, fail with `EINVAL`.
* **Not modelled**: the alarm clocks 8 and 9, the auxiliary clocks 16 to 23 and the negative ids
  (processor-time clocks of other threads and processes, descriptor clocks), whose answers depend
  on the kernel's configuration and devices.
-/

namespace FVM.OS.Linux.Time

open X86_64

variable {X P C : Type}

/-- **Whether a clock id is answered**: ids 0 to 7 and 11 (reading K09). -/
def answered (c : Int) : Bool := (0 ≤ c && c ≤ 7) || c == 11

/-- **Whether a clock id fails with `EINVAL`** in every configuration: 10, 12 to 15, and 24 or
more (reading K09). -/
def invalid (c : Int) : Bool := c == 10 || (12 ≤ c && c ≤ 15) || 24 ≤ c

/-- **Whether the model keeps a clock from going back**: `CLOCK_MONOTONIC`,
`CLOCK_PROCESS_CPUTIME_ID`, `CLOCK_MONOTONIC_RAW`, `CLOCK_MONOTONIC_COARSE`, `CLOCK_BOOTTIME`. The
wall clocks (`CLOCK_REALTIME`, `CLOCK_REALTIME_COARSE`, `CLOCK_TAI`) may be set back. The two
processor-time clocks are drawn apart: `CLOCK_THREAD_CPUTIME_ID` answers any reading, so it may go
back, even on one thread, and `CLOCK_PROCESS_CPUTIME_ID` is bounded by its own last reading only,
so it may read below an earlier reading of a thread's clock; Linux shows neither. And the process's
clock never goes back here, though Linux's may (docs: operating system, "Known wrong answers of
this release"). -/
def monotone (c : Nat) : Bool :=
  c == Clock.CLOCK_MONOTONIC || c == Clock.CLOCK_PROCESS_CPUTIME_ID ||
    c == Clock.CLOCK_MONOTONIC_RAW || c == Clock.CLOCK_MONOTONIC_COARSE ||
    c == Clock.CLOCK_BOOTTIME

/-- The earliest reading clock `c` may answer: its last reading when it never goes back, `0`
otherwise. -/
def earliest (s : State X) (c : Nat) : Nat :=
  if monotone c then (s.clocks.lookup c).getD 0 else 0

/-- Reading `t` of clock `c` recorded, when the clock never goes back. -/
def record (s : State X) (c t : Nat) : State X :=
  if monotone c then { s with clocks := setEntry s.clocks c t } else s

/-- **A reading in nanoseconds as a `__kernel_timespec` record**: the seconds, then the
nanoseconds below a second, each eight bytes, least significant first. -/
def timespecBytes (t : Nat) : List UInt8 :=
  timespec.encode fun
    | "tv_sec" => t / 10 ^ 9
    | "tv_nsec" => t % 10 ^ 9
    | _ => 0

/-- **`clock_gettime`** of clock `clock` into the record at `buf`
(`kernel/time/posix-timers.c:1147-1163`): an answered id asks the environment for a reading no
earlier than `earliest`, records it, writes it at `buf` and returns `0`; an invalid id fails with
`EINVAL`; any other id is not modelled. -/
def clock_gettime (clock : Int) (buf : P) : Spec X Unit P (Next C) where
  ask _ s _ := if answered clock then .clock clock.toNat (earliest s clock.toNat) else .none
  step _ ans _ s :=
    if answered clock then
      match ans with
      | .time t =>
        (record s clock.toNat t,
          { result := .done (.value 0), copyOut := some (buf, timespecBytes t) })
      | _ => give s .unsupported
    else if invalid clock then give s (.fail ErrorNumber.EINVAL)
    else give s .unsupported

/-- **`clock_gettime` touches no kernel location.** -/
theorem clock_gettime_touchesOk (clock : Int) (buf : P) :
    (clock_gettime (X := X) (C := C) clock buf).TouchesOk :=
  .of_quiet (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ _ _ _ => by
    simp only [clock_gettime]
    repeat' split
    all_goals rfl

end FVM.OS.Linux.Time
