import LLVM2Lean.IR.Sem.Sys.Replay

/-!
# Tests of a recorded run's format and of the numbers that draw an answer (`IR/Sem/Sys/Replay.lean`)

The numbers `Sys.encode` gives draw back the answer for each question, and none for an answer
the reference draw never gives; a record's text is read into its calls and printed back the same;
a malformed record is refused with its line; the corpus's native records
(`corpus/os-replay/rec/`) parse and give the input they read. What a source says at each point of
a call (`Sys.sourceStep`): `--stdin`'s reads of `min(n, rest)` bytes, a record's calls checked at
their start, question, output and result, and each mismatch's message with its line.
-/

namespace LLVM2Lean.Tests.IR.Sem.Sys.Replay

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.Sys LLVM2Lean.IR.Sys.Replay

/-! ## The numbers that draw an answer -/

/-- The answer the reference draw decodes from `encode`'s numbers, when it reads them all. -/
def back (q : OS.Ask) (a : OS.Answer) : Option OS.Answer :=
  match encode q a with
  | some (c :: ns) => if need q c = ns.length then some (answerOf q c ns) else none
  | _ => none

#guard encode (.input 0 5) (.bytes [104, 105]) == some [4, 104, 105]
#guard back (.input 0 5) (.bytes [104, 105]) == some (.bytes [104, 105])
#guard back (.input 0 5) (.bytes []) == some (.bytes [])
#guard back (.input 0 1) (.bytes [104, 105]) == none
#guard encode (.output 1 6) (.number 4) == some [4]
#guard back (.output 1 6) (.number 4) == some (.number 4)
#guard back (.output 1 6) (.number 7) == none
#guard encode (.output 1 6) (.fail ⟨9⟩) == some [17]
#guard back (.output 1 6) (.fail ⟨9⟩) == some (.fail ⟨9⟩)
#guard back (.output 1 6) (.fail ⟨4095⟩) == some (.fail ⟨4095⟩)
#guard back (.output 1 6) (.fail ⟨0⟩) == none
#guard back (.output 1 6) (.fail ⟨4096⟩) == none
#guard back (.close 3) .none == some .none
#guard back (.close 3) (.fail ⟨5⟩) == some (.fail ⟨5⟩)
#guard back (.clock 1 100) (.time 250) == some (.time 250)
#guard back (.clock 1 100) (.time 50) == none
#guard back (.clock 1 100) (.fail ⟨4⟩) == none
#guard back (.random 4) (.bytes [1, 2, 3]) == some (.bytes [1, 2, 3])
#guard back .ppid (.number 4200) == some (.number 4200)
#guard back .ppid (.fail ⟨1⟩) == none
#guard back (.stat (.stream 0)) (.stat ⟨1, 2, 8592, 1, 1000, 5, 34816, 0, 1024, 0, 7, 8, 9⟩) ==
  some (.stat ⟨1, 2, 8592, 1, 1000, 5, 34816, 0, 1024, 0, 7, 8, 9⟩)
#guard back (.fileRead 2 0 8) (.bytes [7, 7]) == some (.bytes [7, 7])
#guard back (.fileWrite 2 0 8) (.number 3) == some (.number 3)
#guard back (.resolve 0 [97] 0) (.node (.pipeWrite 7)) == some (.node (.pipeWrite 7))
#guard back (.input 0 5) (.number 1) == none
#guard encode .start (.number 0) == none
#guard encode .none .none == some []
#guard encode .none (.number 0) == none

/-! ## A record's text -/

/-- The design note's example: a program that reads standard input, reads a clock and echoes. -/
def echo : String :=
  "llvm2lean-os-replay 1\n" ++
  "start stdin read stdout write pid 4242 ppid 4200 uid 1000 gid 1000 umask 022\n" ++
  "call t0 read 0 * 4096 = 6 out 68656c6c6f0a\n" ++
  "call t0 clock_gettime 1 * = 0 time 81234 567000000\n" ++
  "call t0 write 1 * 6 = 6 in 68656c6c6f0a\n" ++
  "call t0 read 0 * 4096 = 0 out -\n" ++
  "exit 0\n"

#guard (parse echo).toOption.map (·.entries.length) == some 4
#guard (parse echo).toOption.map (·.stop) == some (.exit 0)
#guard (parse echo).toOption.map (·.start.take 2) == some [("stdin", "read"), ("stdout", "write")]
#guard (parse echo).toOption.bind (·.entries.head?) ==
  some { line := 3, name := "read", args := [.int 0, .ptr, .int 4096], result := 6,
         data := .gave [104, 101, 108, 108, 111, 10] }
#guard (parse echo).toOption.bind (·.entries[1]?) ==
  some { line := 4, name := "clock_gettime", args := [.int 1, .ptr], result := 0,
         data := .time 81234 567000000 }
#guard (parse echo).toOption.bind (·.entries[3]?) ==
  some { line := 6, name := "read", args := [.int 0, .ptr, .int 4096], result := 0,
         data := .gave [] }
-- Printed back, the same text.
#guard (parse echo).toOption.map Record.text == some echo

-- Comments, blank lines, a thread's creation path, a negative result, `stat` and a signal.
#guard (parse ("llvm2lean-os-replay 1  # version 1\n\n# the start\nstart\n" ++
    "call t0.2 getpid = 77\ncall t0 write 1 * 6 = -9\n" ++
    "call t0 fstat 0 * = 0 stat 1 2 8592 1 1000 5 34816 0 1024 0 7 8 9\nsignal 6\n")).toOption ==
  some { start := [], stop := .signal 6, entries := [
    { line := 5, thread := [0, 2], name := "getpid", result := 77 },
    { line := 6, name := "write", args := [.int 1, .ptr, .int 6], result := -9 },
    { line := 7, name := "fstat", args := [.int 0, .ptr], result := 0,
      data := .stat [1, 2, 8592, 1, 1000, 5, 34816, 0, 1024, 0, 7, 8, 9] }] }

/-! ## The answers a recorded call gives -/

/-- The note's example's calls. -/
def echoCalls : List Entry := ((parse echo).toOption.map (·.entries)).getD []

#guard echoCalls.map (fun e => (e.numbers (.input 0 4096)).toOption) ==
  [some [12, 104, 101, 108, 108, 111, 10], none, none, some [0]]
#guard (echoCalls[1]!.numbers (.clock 1 0)).toOption == some [81234567000000]
/-- The message of a mismatch, if any. -/
def errOf {α : Type} : Except String α → Option String
  | .error e => some e
  | .ok _ => none

#guard errOf (echoCalls[1]!.numbers (.clock 1 81234567000001)) ==
  some ("os-replay: line 4: the record's answer (clock_gettime = 0) does not fit the question " ++
    "(a reading of clock 1 no earlier than 81234567000001 ns)")
#guard (echoCalls[2]!.numbers (.output 1 6)).toOption == some [0]
#guard (echoCalls[2]!.numbers (.output 1 4)).toOption == none
#guard errOf (echoCalls[2]!.numbers (.input 0 4096)) ==
  some ("os-replay: line 5: the semantics asks for at most 4096 bytes of input on stream 0; " ++
    "the record's call (write) answers none")
#guard ({ name := "write", result := -9 } : Entry).answer (.output 1 6) == some (.fail ⟨9⟩)
#guard ({ name := "close", result := 0 } : Entry).answer (.close 1) == some .none
#guard ({ name := "getppid", result := 4200 } : Entry).answer .ppid == some (.number 4200)
#guard ({ name := "getrandom", result := 2, data := .gave [7, 8] } : Entry).answer (.random 4) ==
  some (.bytes [7, 8])
#guard ({ name := "read", result := 3, data := .gave [7, 8] } : Entry).answer (.input 0 4) == none

/-! ## Malformed records, refused with their line -/

/-- The error a text gives, if any. -/
def err (s : String) : Option String := match parse s with
  | .error e => some e
  | .ok _ => none

#guard err "llvm2lean-os-replay 2\nstart\nexit 0\n" ==
  some "line 1: expected `llvm2lean-os-replay 1`"
#guard err "llvm2lean-os-replay 1\nexit 0\n" == some "line 2: expected the `start` line"
#guard err "llvm2lean-os-replay 1\n" ==
  some "a record needs its first line, its `start` line and its end line"
#guard err "llvm2lean-os-replay 1\nstart\n" ==
  some "the record has no end line (`exit` or `signal`)"
#guard err "llvm2lean-os-replay 1\nstart pid\nexit 0\n" ==
  some "line 2: the start's keys and values come in pairs"
#guard err "llvm2lean-os-replay 1\nstart\ncall t0 read 0 * 4 = 2 out 6869z0\nexit 0\n" ==
  some "line 3: bad data"
#guard err "llvm2lean-os-replay 1\nstart\ncall t0 read 0 * 4 = 2 out 686\nexit 0\n" ==
  some "line 3: bad data"
#guard err "llvm2lean-os-replay 1\nstart\ncall x0 getpid = 1\nexit 0\n" ==
  some "line 3: bad thread `x0`"
#guard err "llvm2lean-os-replay 1\nstart\ncall t0 getpid 1\nexit 0\n" ==
  some "line 3: no `= RESULT`"
#guard err "llvm2lean-os-replay 1\nstart\ncall t0 fstat 0 * = 0 stat 1 2\nexit 0\n" ==
  some "line 3: bad data"
#guard err "llvm2lean-os-replay 1\nstart\nexit 0\ncall t0 getpid = 1\n" ==
  some "line 4: expected the end line (`exit` or `signal`)"
#guard err "llvm2lean-os-replay 1\nstart\nexit 0\nexit 0\n" ==
  some "line 3: expected a `call` line"

/-! ## What a source says at each point of a call (`Sys.sourceStep`) -/

/-- The bytes each read of standard input takes, for reads of counts `ns` on the file `bs`. -/
def stdinTakes (bs : List UInt8) (ns : List Nat) : List Nat :=
  (ns.foldl (fun (x, acc) n =>
    match sourceStep (.stdin bs) x (.ask (.input 0 n)) with
    | .ok (some (c :: _), x') => (x', acc ++ [c / 2])
    | _ => (x, acc ++ [999])) (({} : PosixExt), ([] : List Nat))).2

#guard stdinTakes [1, 2, 3, 4, 5, 6, 7] [3, 3, 3, 3] == [3, 3, 1, 0]
#guard stdinTakes [] [4] == [0]
-- Standard input's bytes, after the count: the numbers that draw them.
#guard (sourceStep (.stdin [104, 105, 106]) {} (.ask (.input 0 2))).toOption ==
  some (some [4, 104, 105], { stdinTaken := 2 })
-- Another stream, another question, and every other point stay the oracle's.
#guard (sourceStep (.stdin [104]) {} (.ask (.input 1 2))).toOption == some (none, {})
#guard (sourceStep (.stdin [104]) {} (.ask (.clock 1 0))).toOption == some (none, {})
#guard (sourceStep (.stdin [104]) {} (.start 0 [0, 1, 2])).toOption == some (none, {})
#guard (sourceStep .oracle {} (.ask (.input 0 2))).toOption == some (none, {})

/-- The record of the note's example: a read, a clock, a write, a read at the end. -/
def calls : List Entry :=
  match parse "llvm2lean-os-replay 1\nstart stdin read\n\
    call t0 read 0 * 4096 = 6 out 68656c6c6f0a\n\
    call t0 clock_gettime 1 * = 0 time 81234 567000000\n\
    call t0 write 1 * 6 = 6 in 68656c6c6f0a\n\
    call t0 read 0 * 4096 = 0 out -\nexit 0\n" with
  | .ok r => r.entries
  | .error _ => []

/-- What the record says at point `p`, with `k` of its calls started. -/
def at_ (k : Nat) (p : Point) : Except String (Option (List Nat) × PosixExt) :=
  sourceStep (.replay calls) { replayNext := k } p

/-- The message of a mismatch, if any. -/
def msg (k : Nat) (p : Point) : Option String :=
  match at_ k p with
  | .error m => some m
  | .ok _ => none

-- A call starts with its record: same name, same integer arguments; the cursor moves.
#guard (at_ 0 (.start 0 [0, 1, 4096])).toOption == some (none, { replayNext := 1 })
-- 32-bit parameters compare at 32 bits: descriptor -1 is the word 2^32 - 1.
#guard argsMatch [.int 32, .ptr, .int 64] [4294967295, 1, 5] [.int (-1), .ptr, .int 5]
#guard !argsMatch [.int 32, .ptr, .int 64] [0, 1, 6] [.int 0, .ptr, .int 5]
#guard !argsMatch [.int 32, .ptr, .int 64] [0, 1, 5] [.int 0, .ptr]
#guard msg 0 (.start 1 [1, 1, 5]) == some
  "os-replay: line 3: the semantics calls write(1, *, 5); the record has read(0, *, 4096)"
#guard msg 0 (.start 0 [0, 1, 10]) == some
  "os-replay: line 3: the semantics calls read(0, *, 10); the record has read(0, *, 4096)"
#guard msg 4 (.start 0 [0, 1, 10]) == some
  "os-replay: the semantics calls read(0, *, 10) after the record's last call (line 6)"
-- `exit_group` has no record: the end line is the process's end.
#guard (at_ 4 (.start 231 [0])).toOption == some (none, { replayNext := 4 })
-- The question takes the current call's answer, as the numbers that draw it.
#guard (at_ 1 (.ask (.input 0 4096))).toOption ==
  some (some [12, 104, 101, 108, 108, 111, 10], { replayNext := 1 })
#guard (at_ 2 (.ask (.clock 1 0))).toOption == some (some [81234567000000], { replayNext := 2 })
#guard msg 2 (.ask (.clock 1 90000000000000)) == some
  "os-replay: line 4: the record's answer (clock_gettime = 0) does not fit the question (a \
  reading of clock 1 no earlier than 90000000000000 ns)"
#guard msg 1 (.ask (.output 1 6)) == some
  "os-replay: line 3: the semantics asks for how many of 6 bytes stream 1 takes; the record's \
  call (read) answers none"
#guard msg 0 (.ask (.input 0 1)) == some
  "os-replay: a question or a result before the record's first call"
-- The bytes written are the record's.
#guard (at_ 3 (.out (.output 1 [104, 101, 108, 108, 111, 10]))).toOption ==
  some (none, { replayNext := 3 })
#guard msg 3 (.out (.output 1 [104, 101, 108, 108, 112, 10])) == some
  "os-replay: line 5: the semantics writes 68656c6c700a; the native call wrote 68656c6c6f0a"
#guard (at_ 1 (.out (.input 0 [104]))).toOption == some (none, { replayNext := 1 })
-- The result is the record's.
#guard (at_ 3 (.ret (.done (.value 6)))).toOption == some (none, { replayNext := 3 })
#guard msg 3 (.ret (.done (.error ⟨9⟩))) == some
  "os-replay: line 5: the semantics returns -9; the native call returned 6"
#guard (at_ 3 (.ret (.exitGroup 0))).toOption == some (none, { replayNext := 3 })

/-! ## The corpus's native records (`corpus/os-replay/rec/`, from `corpus/os-replay/gen.sh`) -/

-- Each native record parses and prints back as its file; its reads give the input file and its
-- writes echo it; every read answers input on stream 0; stdio's own write is not in it; the
-- process exited with status 0.
#eval show IO Unit from do
  let input := (← IO.FS.readFile "corpus/os-replay/stdin.txt").toUTF8.toList
  for lvl in ["O0", "O2"] do
    let file := s!"corpus/os-replay/rec/echo.{lvl}.rec"
    let text ← IO.FS.readFile file
    let r ← match parse text with
      | .ok r => pure r
      | .error e => throw (IO.userError s!"{file}: {e}")
    let fail (why : String) : IO Unit := throw (IO.userError s!"{file}: {why}")
    unless r.text == text do fail "printed back differently"
    unless r.stop == .exit 0 do fail "not exit 0"
    unless r.entries.map (·.name) == ["clock_gettime", "read", "write", "read", "write", "read",
        "write", "read", "clock_gettime"] do fail "other calls"
    let moved (n : String) : List UInt8 := r.entries.flatMap fun e =>
      match e.name == n, e.data with
      | true, .gave b | true, .took b => b
      | _, _ => []
    unless moved "read" == input && moved "write" == input do fail "other bytes"
    unless (r.entries.filter (·.name == "read")).all (fun e => (e.numbers (.input 0 5)).isOk) do
      fail "a read does not answer input"

end LLVM2Lean.Tests.IR.Sem.Sys.Replay
