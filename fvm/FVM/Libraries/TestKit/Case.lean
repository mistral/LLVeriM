/-!
# Test cases

Provisional: the kit may change in any release, without a deprecated alias.

A *case* is a check that a compiled test runner runs: the place of the check in its source file and
a Boolean computed only when called, so that a runner computes only the cases it runs and times
each one (docs: test kit, "Cases and the driver").
-/

namespace FVM.TestKit

/-- **A test case**: a check that a compiled runner runs, at its place in a source file. -/
structure Case where
  /-- the source file of the check, relative to its package's folder, as `FVM/Tests/X.lean` -/
  file : String
  /-- the line of the check in `file`, from 1 -/
  line : Nat
  /-- the check, computed only when called: a value of type `Bool` would be computed when the
  runner starts, every case at once and untimed -/
  check : Unit → Bool

/-- The place of case `c`, `file:line`, as Lean's messages print a place. -/
def Case.place (c : Case) : String :=
  s!"{c.file}:{c.line}"

/-- Whether a runner's argument `arg` selects case `c`: `arg` is the case's file or its place.
The match is exact, so `X.lean:12` does not select the case at `X.lean:120`. -/
def Case.selectedBy (c : Case) (arg : String) : Bool :=
  arg == c.file || arg == c.place

/-- The cases of `cases` that `args` select, in their order: every case when `args` is empty, else
each case that one of `args` selects. -/
def select (cases : List Case) (args : List String) : List Case :=
  if args.isEmpty then cases else cases.filter fun c => args.any c.selectedBy

/-- The arguments of `args` that select no case of `cases`: a mistyped place, which a runner
refuses rather than run fewer cases than asked. -/
def unmatched (cases : List Case) (args : List String) : List String :=
  args.filter fun a => !cases.any (·.selectedBy a)

/-- Runs case `c` once: its verdict, and the time it took, in nanoseconds. `IO.lazyPure` computes
the check when the action runs, between the two readings of the clock. -/
def Case.run (c : Case) : IO (Bool × Nat) := do
  let t0 ← IO.monoNanosNow
  let ok ← IO.lazyPure c.check
  let t1 ← IO.monoNanosNow
  return (ok, t1 - t0)

end FVM.TestKit
