import FVM.Libraries.TestKit.GuardCase

/-! Tests of `FVM.Libraries.TestKit.GuardCase`: the cases that `#guard_case` declares, which the
runner `fvm-cases` runs (`AllCases.lean`), and what `guard_cases%` collects. -/

namespace FVM.Tests.TestKit.GuardCase

open FVM.TestKit

/-- The sum of `0, …, n - 1`, by a loop, so that a case with a large `n` takes a measurable time. -/
def sumBelow (n : Nat) : Nat :=
  (List.range n).foldl (· + ·) 0

#guard_case sumBelow 10 == 45
#guard_case sumBelow 2000000 = 1999999000000
#guard_case (List.range 100).reverse.head? == some 99

-- Each `#guard_case` is a private declaration `guardCase_<line>` of the namespace, `Unit → Bool`.
#guard guardCase_14 () && guardCase_15 () && guardCase_16 ()
-- The module's own cases, with their places, in the order of their lines.
#guard (guard_cases% : List Case).map (·.place) ==
  ["FVM/Tests/TestKit/GuardCase.lean:14", "FVM/Tests/TestKit/GuardCase.lean:15",
    "FVM/Tests/TestKit/GuardCase.lean:16"]
#guard moduleFile `FVM.Tests.TestKit.GuardCase == "FVM/Tests/TestKit/GuardCase.lean"

end FVM.Tests.TestKit.GuardCase
