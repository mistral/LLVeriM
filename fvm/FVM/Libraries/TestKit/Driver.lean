import FVM.Libraries.TestKit.Case

/-!
# The driver

Provisional: the kit may change in any release, without a deprecated alias.

The `main` of a test runner calls `FVM.TestKit.driver` with its cases and its arguments (docs: test
kit, "Cases and the driver").
-/

namespace FVM.TestKit

/-- `ns` nanoseconds as milliseconds with one decimal, `1234.5 ms`. -/
def formatMs (ns : Nat) : String :=
  s!"{ns / 1000000}.{ns / 100000 % 10} ms"

/-- The line that reports a case: its verdict, its time and its place. -/
def reportLine (ok : Bool) (ns : Nat) (c : Case) : String :=
  s!"{if ok then "ok    " else "FAILED"} {formatMs ns}  {c.place}"

/-- **The driver of a test runner**, which the runner's `main` calls with its cases and its
command-line arguments.

- No argument runs every case; `--list` prints the place of each case and runs none; otherwise each
  argument is a file or a place (`Case.selectedBy`), and the runner runs the cases they select.
- It prints one line per case it runs, with its verdict and time (`reportLine`), then a summary.
- Its exit code is 0 when every case it ran holds, 1 when one fails, and 2 when it has no case or
  an argument selects none, so that a runner whose imports lost their cases, or a mistyped place,
  fails rather than passing on nothing. -/
def driver (cases : List Case) (args : List String) : IO UInt32 := do
  if cases.isEmpty then
    IO.eprintln "no case: the runner's imports declare none"
    return 2
  if args == ["--list"] then
    for c in cases do IO.println c.place
    return 0
  let bad := unmatched cases args
  unless bad.isEmpty do
    IO.eprintln s!"no case at {", ".intercalate bad}"
    return 2
  let chosen := select cases args
  let mut failed := 0
  let mut total := 0
  for c in chosen do
    let (ok, ns) ← c.run
    total := total + ns
    unless ok do failed := failed + 1
    IO.println (reportLine ok ns c)
  IO.println s!"{chosen.length} cases, {failed} failed, {formatMs total}"
  return if failed == 0 then 0 else 1

end FVM.TestKit
