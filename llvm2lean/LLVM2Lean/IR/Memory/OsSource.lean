/-!
# Where the OS entries' answers come from (`--os-replay`, `--stdin`)

A parameter of the semantics, not state: whether the environment oracle answers the OS entries'
questions (the reference run), a file's bytes answer standard input (`--stdin`), or a native run's
recorded system calls answer every question and check every call (`--os-replay`). The memory's
configuration (`SemCfg.osSource`, `IR/Memory/Budget.lean`) carries it, below the semantics, so the
recorded call is declared here; the record's file, its parser and what a source answers are in
`IR/Sem/Sys/Replay.lean`.
-/

namespace LLVM2Lean.IR

namespace Sys.Replay

/-- **An argument of a recorded call**: an integer, or a pointer, never compared. -/
inductive Arg where
  /-- an integer -/
  | int (v : Int)
  /-- a pointer (`*`) -/
  | ptr
  deriving DecidableEq, Repr, Inhabited

/-- **What a recorded call moved.** -/
inductive Data where
  /-- nothing -/
  | none
  /-- the bytes a write took (`in`) -/
  | took (b : List UInt8)
  /-- the bytes a read or `getrandom` stored (`out`) -/
  | gave (b : List UInt8)
  /-- a clock's reading, in seconds and nanoseconds (`time`) -/
  | time (s ns : Nat)
  /-- a file's metadata, as `statNums` gives it (`stat`) -/
  | stat (ns : List Nat)
  deriving DecidableEq, Repr, Inhabited

/-- **One recorded system call**, at line `line` of its file. -/
structure Entry where
  /-- the line it was read from; `0` when it was built -/
  line : Nat := 0
  /-- its thread, by creation path: `[0]` the main thread, `[0, 2]` its second thread created -/
  thread : List Nat := [0]
  /-- the row of the kernel's table, as the kernel names it -/
  name : String
  /-- its arguments -/
  args : List Arg := []
  /-- the kernel's result: `-4095` to `-1` is minus an error number -/
  result : Int
  /-- what it moved -/
  data : Data := .none
  deriving DecidableEq, Repr, Inhabited

end Sys.Replay

/-- **Where the OS entries' answers come from.** -/
inductive OsSource where
  /-- the environment oracle answers every question (the reference run) -/
  | oracle
  /-- standard input's reads take the next bytes of `bytes`; the oracle answers the rest
  (`--stdin`) -/
  | stdin (bytes : List UInt8)
  /-- the main thread's recorded calls, in order, answer every question, and each call is checked
  against its record (`--os-replay`) -/
  | replay (calls : List Sys.Replay.Entry)
  deriving DecidableEq, Repr, Inhabited

end LLVM2Lean.IR
