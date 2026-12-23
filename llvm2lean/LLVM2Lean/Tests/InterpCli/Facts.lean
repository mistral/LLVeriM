import Interp

/-!
# Tests of `llvm2lean-run`'s opt-in target facts (`Interp.lean`)

`--ctype-signed-char` turns on the opt-in target fact `ctype-signed-char` (ledger row L13): glibc's
extent of the `<ctype.h>` tables, `[-128, 255]`. Off by default, a call on `-2` is UB; with the
flag it is defined, both for a call of the function (`SemCfg.ctypeSignedChar`, `Opts.cfg`) and for
glibc's inline read of the table through `__ctype_b_loc`'s cell, whose extent the start link sets
(`prepare`). Both runs, the default exact one and the relaxed one, take it; and the command line
parses it.
-/

namespace LLVM2Lean.Tests.InterpCli.Facts

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Interp

/-- The default, exact run of `src` as file `t.ll`, with the fact `sc`. -/
def run (src : String) (sc : Bool := false) : Record :=
  runFileExact 100000 "t.ll" src.toUTF8 (signedChar := sc)

/-- The relaxed run of `src` as file `t.ll`, with the fact `sc`. -/
def runR (src : String) (sc : Bool := false) : Record :=
  runFile 100000 "t.ll" src.toUTF8 (signedChar := sc)

/-- A record's verdict and value. -/
def outc (r : Record) : String × String := (r.verdict, r.value.render)

/-- `main` returns `toupper(-2)`: UB by C17 7.4p1, `254` in glibc's table. -/
def callSrc : String := "
declare i32 @toupper(i32)
define i32 @main() {
  %r = call i32 @toupper(i32 -2)
  ret i32 %r
}
"

/-- glibc's inline `isalpha(-2)` (`ctype/ctype.h:89`, `__isctype`): the class entry at index `-2`
through `__ctype_b_loc`'s cell, masked with `_ISalpha`; `0` in glibc's table. -/
def inlineSrc : String := "
declare ptr @__ctype_b_loc() #0
define i32 @main() {
  %p = call ptr @__ctype_b_loc()
  %t = load ptr, ptr %p
  %e = getelementptr inbounds i16, ptr %t, i64 -2
  %v = load i16, ptr %e
  %m = and i16 %v, 1024
  %r = zext i16 %m to i32
  ret i32 %r
}
attributes #0 = { nounwind willreturn memory(none) }
"

-- Off by default: UB, in both runs.
#guard (run callSrc).verdict == "ub"
#guard (runR callSrc).verdict == "ub"
#guard (run inlineSrc).verdict == "ub"
-- With the fact: glibc's values.
#guard outc (run callSrc true) == ("ret", "254")
#guard outc (runR callSrc true) == ("ret", "254")
#guard outc (run inlineSrc true) == ("ret", "0")
#guard outc (runR inlineSrc true) == ("ret", "0")

/-! ## The command line -/

#guard (parseArgs {} ["a.ll"]).toOption.map (·.ctypeSignedChar) == some false
#guard (parseArgs {} ["--ctype-signed-char", "a.ll"]).toOption.map
  (fun c => (c.ctypeSignedChar, c.files.toList)) == some (true, ["a.ll"])
#guard (parseArgs {} ["a.ll", "--ctype-signed-char", "--relaxed"]).toOption.map
  (fun c => (c.ctypeSignedChar, c.exact)) == some (true, false)
-- `--help` names it.
#guard (usage.splitOn "--ctype-signed-char").length == 2

end LLVM2Lean.Tests.InterpCli.Facts
