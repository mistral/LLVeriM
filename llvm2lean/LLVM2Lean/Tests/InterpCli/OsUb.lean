import Interp

/-!
# The POSIX entry's preconditions on `corpus/os-ub/` (`IR/Sem/Sys/Posix.lean`)

Each program of `corpus/os-ub/programs.tsv`, at `-O0` and `-O2`, runs at the zero oracle
(`runFile`, mode `det`) and gives the row's outcome: `ub` with a message naming the row's rule
(R2: a buffer valid for the length the call declares, `Sys.checkBuffer`); `ret N` with value `N`
(a return or an exit with status `N`, `_exit` skipping the exit handlers) and the row's standard
output; or `unsupported` (a system call outside the main thread, `Sys.onMain`). Each UB program
has a defined twin that differs only by the broken precondition. The corpus files are read when
this file is elaborated, from the package root.
-/

namespace LLVM2Lean.Tests.InterpCli.OsUb

open LLVM2Lean LLVM2Lean.Interp

/-- A record's value as text, for the messages: a number, a string, or `?`. -/
def valueText : JVal → String
  | .num n => toString n
  | .str s => s
  | _ => "?"

/-- A cell of `programs.tsv` with `\n` written for a newline, and `-` for none. -/
def unesc (s : String) : String :=
  if s == "-" then "" else s.replace "\\n" "\n"

/-- **What is wrong with the run of row `id` at level `lvl`**, if anything: the verdict, the UB
message's rule, the value and the standard output against the row's `expect`, `rule` and
`stdout`. -/
def checkRow (id rule expect sout lvl : String) : IO (Option String) := do
  let file := s!"corpus/os-ub/ll/{id}.{lvl}.ll"
  let r := runFile 1000000 file (← IO.FS.readBinFile file)
  let got := s!"{r.verdict} {valueText r.value} {repr r.stdout} {r.ubMessage.getD ""}"
  match expect.splitOn " " with
  | ["ub"] =>
    if r.verdict == "ub" && (rule == "-" || (r.ubMessage.getD "").contains rule) then
      return none
    return some s!"{id}.{lvl}: expected ub naming {rule}, got {got}"
  | ["unsupported"] =>
    if r.verdict == "unsupported" then return none
    return some s!"{id}.{lvl}: expected unsupported, got {got}"
  | ["ret", n] =>
    if r.verdict == "ret" && valueText r.value == n && r.stdout == unesc sout then return none
    return some s!"{id}.{lvl}: expected ret {n} with {repr (unesc sout)}, got {got}"
  | _ => return some s!"{id}: bad expectation {expect}"

-- Every row, at both levels.
#eval show IO Unit from do
  let rows := ((← IO.FS.readFile "corpus/os-ub/programs.tsv").splitOn "\n").drop 1
  let mut bad : Array String := #[]
  let mut n := 0
  for row in rows do
    if row.isEmpty then continue
    match row.splitOn "\t" with
    | [id, _kind, _twin, rule, expect, sout, _note] =>
      for lvl in ["O0", "O2"] do
        n := n + 1
        if let some why ← checkRow id rule expect sout lvl then bad := bad.push why
    | _ => bad := bad.push s!"programs.tsv: a row without seven cells: {row}"
  unless bad.isEmpty do throw (IO.userError (String.intercalate "\n" bad.toList))
  unless n = 86 do throw (IO.userError s!"programs.tsv: {n} runs, expected 86")

end LLVM2Lean.Tests.InterpCli.OsUb
