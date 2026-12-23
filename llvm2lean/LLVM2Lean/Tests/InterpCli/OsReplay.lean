import Interp

/-!
# Tests of `--os-replay` and `--stdin` (`Interp.lean`, *A recorded run*, *Output and input*)

A native run's record (`corpus/os-replay/rec/`, recorded by `corpus/os-replay/gen.sh`) replayed
through the interpreter gives the native run's standard output; an edited record answers
`unsupported` with the record's line; `--stdin`'s bytes answer `read(0, ...)`, `min(n, rest)` at a
time; the options `--os-replay` excludes are refused.
-/

namespace LLVM2Lean.Tests.InterpCli.OsReplay

open LLVM2Lean LLVM2Lean.IR LLVM2Lean.Interp

/-- The run of module `src` in the default mode under the record `rec`'s start and calls. -/
def replay (src rec : String) : Except String Record := do
  let (start, calls) ← osReplayOf rec
  return runFile 10000000 "t.ll" src.toUTF8 (osStart := some start) (osSource := .replay calls)

-- Each corpus case replays to the native run's standard output, at -O0 and -O2.
#eval show IO Unit from do
  for lvl in ["O0", "O2"] do
    let src ← IO.FS.readFile s!"corpus/os-replay/ll/echo.{lvl}.ll"
    let rec_ ← IO.FS.readFile s!"corpus/os-replay/rec/echo.{lvl}.rec"
    let out ← IO.FS.readFile s!"corpus/os-replay/rec/echo.{lvl}.stdout"
    let r ← match replay src rec_ with
      | .ok r => pure r
      | .error e => throw (IO.userError s!"echo.{lvl}: {e}")
    unless r.verdict == "ret" && r.stdout == out do
      throw (IO.userError s!"echo.{lvl}: {r.verdict} {r.detail} {r.stdout.quote}")
    -- One byte of a read changed: the echo writes it, which the record's write refuses.
    let bad := rec_.replace "out 68656c6c6f" "out 68656c6c70"
    let r ← match replay src bad with
      | .ok r => pure r
      | .error e => throw (IO.userError s!"echo.{lvl}: {e}")
    unless r.verdict == "unsupported" &&
        (r.detail.getD "").startsWith "os-replay: line 5: the semantics writes 68656c6c70" do
      throw (IO.userError s!"echo.{lvl} edited: {r.verdict} {r.detail}")

/-- A module whose `main` reads up to 3 bytes from descriptor 0 four times, writes what each
read gave to descriptor 1, and returns the last read's count. -/
def catSrc : String := "
target triple = \"x86_64-unknown-linux-gnu\"
declare i64 @read(i32, ptr, i64)
declare i64 @write(i32, ptr, i64)
define i32 @main() {
  %b = alloca [3 x i8]
  %n1 = call i64 @read(i32 0, ptr %b, i64 3)
  %w1 = call i64 @write(i32 1, ptr %b, i64 %n1)
  %n2 = call i64 @read(i32 0, ptr %b, i64 3)
  %w2 = call i64 @write(i32 1, ptr %b, i64 %n2)
  %n3 = call i64 @read(i32 0, ptr %b, i64 3)
  %w3 = call i64 @write(i32 1, ptr %b, i64 %n3)
  %n4 = call i64 @read(i32 0, ptr %b, i64 3)
  %r = trunc i64 %n4 to i32
  ret i32 %r
}"

-- `--stdin`: reads of 3, 3, 3, 3 on 7 bytes take 3, 3, 1, then 0 at the end.
#guard let r := runFile 1000000 "t.ll" catSrc.toUTF8 (osSource := .stdin "abcdefg".toUTF8.toList)
  r.verdict == "ret" && r.value matches .num 0 && r.stdout == "abcdefg"
-- Without it, standard input gives nothing at the zero oracle.
#guard let r := runFile 1000000 "t.ll" catSrc.toUTF8
  r.verdict == "ret" && r.value matches .num 0 && r.stdout == ""

-- The record of `catSrc` on "abcdefg" through a pipe: replayed, the same output.
#guard match replay catSrc "llvm2lean-os-replay 1\nstart stdin read stdout write pid 7\n\
    call t0 read 0 * 3 = 3 out 616263\ncall t0 write 1 * 3 = 3 in 616263\n\
    call t0 read 0 * 3 = 3 out 646566\ncall t0 write 1 * 3 = 3 in 646566\n\
    call t0 read 0 * 3 = 1 out 67\ncall t0 write 1 * 1 = 1 in 67\n\
    call t0 read 0 * 3 = 0 out -\nexit 0\n" with
  | .ok r => r.verdict == "ret" && r.value matches .num 0 && r.stdout == "abcdefg"
  | .error _ => false
-- A record whose second call is not the program's: `unsupported`, naming its line.
#guard match replay catSrc "llvm2lean-os-replay 1\nstart stdin read\n\
    call t0 read 0 * 3 = 3 out 616263\ncall t0 read 0 * 3 = 3 out 646566\nexit 0\n" with
  | .ok r => r.verdict == "unsupported" && r.detail == some
      "os-replay: line 4: the semantics calls write(1, *, 3); the record has read(0, *, 3)"
  | .error _ => false
-- A record that ends before the program does.
#guard match replay catSrc "llvm2lean-os-replay 1\nstart stdin read\n\
    call t0 read 0 * 3 = 3 out 616263\nexit 0\n" with
  | .ok r => r.verdict == "unsupported" && r.detail == some
      "os-replay: the semantics calls write(1, *, 3) after the record's last call (line 3)"
  | .error _ => false
-- A result that differs: the record's write took 2 of 3 bytes.
#guard match replay catSrc "llvm2lean-os-replay 1\nstart stdin read\n\
    call t0 read 0 * 3 = 3 out 616263\ncall t0 write 1 * 3 = 3 in 6162\nexit 0\n" with
  | .ok r => r.verdict == "unsupported" &&
      (r.detail.getD "").startsWith "os-replay: line 4: "
  | .error _ => false
-- The start line's keys are `--os-config`'s; an unknown one is refused.
#guard (osReplayOf "llvm2lean-os-replay 1\nstart fd3 read\nexit 0\n").toOption.isNone

-- `--os-replay` excludes `--os-config`, `--stdin`, `--env-list` and `--launch`.
#guard ((parseArgs {} ["--os-replay", "r", "--os-config", "c", "t.ll"]).toOption.bind
  (·.replayConflict)).isSome
#guard ((parseArgs {} ["--os-replay", "r", "--stdin", "s", "t.ll"]).toOption.bind
  (·.replayConflict)).isSome
#guard ((parseArgs {} ["--os-replay", "r", "--env-list", "1,2", "t.ll"]).toOption.bind
  (·.replayConflict)).isSome
#guard ((parseArgs {} ["--os-replay", "r", "t.ll"]).toOption.bind (·.replayConflict)).isNone
#guard ((parseArgs {} ["--os-replay", "r", "--oracle-seed", "3", "t.ll"]).toOption.bind
  (·.replayConflict)).isNone

end LLVM2Lean.Tests.InterpCli.OsReplay
