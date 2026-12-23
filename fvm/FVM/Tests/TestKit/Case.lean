import FVM.Libraries.TestKit.Driver

/-! Tests of `FVM.Libraries.TestKit.Case` and `FVM.Libraries.TestKit.Driver`: places, the
selection of cases by a runner's arguments, and the report's format. -/

namespace FVM.Tests.TestKit.Case

open FVM.TestKit

/-- Three cases in two files; the second fails. -/
def cases : List Case :=
  [⟨"A.lean", 12, fun _ => true⟩, ⟨"A.lean", 120, fun _ => false⟩, ⟨"B.lean", 3, fun _ => true⟩]

#guard (cases.map (·.place)) == ["A.lean:12", "A.lean:120", "B.lean:3"]
-- No argument selects every case; a file, each of its cases; a place, its case only.
#guard (select cases []).length == 3
#guard (select cases ["A.lean"]).map (·.line) == [12, 120]
#guard (select cases ["A.lean:12"]).map (·.line) == [12]
#guard (select cases ["B.lean", "A.lean:120"]).map (·.line) == [120, 3]
-- A prefix of a place is not a place.
#guard unmatched cases ["A.lean:1", "A.lean", "C.lean"] == ["A.lean:1", "C.lean"]
#guard (cases.map fun c => c.check ()) == [true, false, true]
#guard formatMs 1234567890 == "1234.5 ms"
#guard formatMs 99999 == "0.0 ms"
#guard reportLine false 2500000 ⟨"A.lean", 120, fun _ => false⟩ == "FAILED 2.5 ms  A.lean:120"

-- The driver's exit codes: 1 when a case fails, 0 when every case it runs holds, 2 when an
-- argument selects no case or there is no case. Its lines carry measured times: dropped.
/-- `driver cases args` exits with `code`, or the check fails. -/
def exitsWith (cases : List Case) (args : List String) (code : UInt32) : IO Unit := do
  let got ← driver cases args
  unless got == code do throw (IO.userError s!"driver exited {got}, not {code}")

#guard_msgs (drop info) in
#eval exitsWith cases [] 1
#guard_msgs (drop info) in
#eval exitsWith cases ["A.lean:12", "B.lean"] 0
#guard_msgs (drop info) in
#eval exitsWith cases ["A.lean:12", "C.lean"] 2
#guard_msgs (drop info) in
#eval exitsWith [] [] 2
-- `--list` prints the places and runs nothing.
/--
info: A.lean:12
A.lean:120
B.lean:3
-/
#guard_msgs in
#eval exitsWith cases ["--list"] 0

end FVM.Tests.TestKit.Case
