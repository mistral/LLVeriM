import LLVM2Lean.IR.Sem.Sys.Gate
import LLVM2Lean.IR.Sem.Sys.Start
import LLVM2Lean.IR.Sem.Havoc
import FVM.Libraries.OS.Ops
import FVM.Libraries.OS.Linux.Table

/-!
# What the OS entries share below the C library

The parts of the LLVM instance of FVM's OS library (`Sys.osOps`, `IR/Sem/Sys/Ops.lean`) that read
no memory of the caller's, so that an entry below the C library's modules (the raw entry,
`IR/Sem/Sys/Raw.lean`, which the intrinsics run) shares them:

* **The environment's answers** (`Sys.draw`): read from the environment oracle (`chooseEnv`), and
  fitting their question by construction (`Sys.answerOf_fits`). A call the environment may fail
  fails when the first answer is odd, with an error number from 1 to `MAX_ERRNO` (any error);
  otherwise the first answer chooses how many bytes come or go. The zero oracle succeeds, takes
  every byte written, gives no input, and gives zero bytes, times and ids.
* **Events**: an outside stream's bytes are the trace's `Event.inp` and `Event.out`, numbered by
  the stream (`Sys.event`), which is the start descriptor's number under R8 (`Sys.startOf`).
* **The start** at the first OS entry (`Sys.ensureStarted`), and what a call does after a
  section (`Sys.Ret`).
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

namespace Sys

/-! ## The environment's answers -/

/-- **An error number the environment may answer**, from `k`: `1` to `MAX_ERRNO`, the range a
system call's result reports as an error. -/
def errnoOf (k : Nat) : OS.Errno := ⟨k % OS.Linux.X86_64.ErrorNumber.MAX_ERRNO + 1⟩

/-- The `k` bytes the answers `ns` give, each modulo 256; a missing answer reads as zero. -/
def bytesOf (k : Nat) (ns : List Nat) : List UInt8 :=
  (List.range k).map fun i => (ns.getD i 0).toUInt8

/-- **A file's metadata** from the answers `ns`, field by field in `FVM.OS.Stat`'s order. -/
def statOf (ns : List Nat) : OS.Stat :=
  let at_ (i : Nat) := ns.getD i 0
  { dev := at_ 0, ino := at_ 1, mode := at_ 2, nlink := at_ 3, uid := at_ 4, gid := at_ 5,
    rdev := at_ 6, size := at_ 7, blksize := at_ 8, blocks := at_ 9, atime := at_ 10,
    mtime := at_ 11, ctime := at_ 12 }

/-- **What a path names**, from answer `k`: by `k mod 5`, an outside stream, a regular file, a
directory or a pipe's end, numbered `k / 5`. -/
def targetOf (k : Nat) : OS.Target :=
  match k % 5 with
  | 0 => .stream (k / 5)
  | 1 => .file (k / 5)
  | 2 => .directory (k / 5)
  | 3 => .pipeRead (k / 5)
  | _ => .pipeWrite (k / 5)

/-- How many bytes of at most `n` an answer `c` that succeeds gives (input, a file's contents):
`(c / 2) mod (n + 1)`, none at the zero oracle. -/
def given (n c : Nat) : Nat := c / 2 % (n + 1)

/-- How many bytes of `n` an answer `c` that succeeds takes (output) or gives (random bytes):
`n - (c / 2) mod (n + 1)`, all of them at the zero oracle. -/
def taken (n c : Nat) : Nat := n - c / 2 % (n + 1)

/-- **How many answers past the first, `c`, a question reads** (`draw`): the bytes given, the
start's (`startNeed`), a file's metadata's 13 numbers, a path's one. None after a failure. -/
def need : OS.Ask → Nat → Nat
  | .start, _ => startNeed
  | .input _ n, c => if c % 2 = 1 then 0 else given n c
  | .fileRead _ _ n, c => if c % 2 = 1 then 0 else given n c
  | .random n, c => if c % 2 = 1 then 0 else taken n c
  | .stat _, c => if c % 2 = 1 then 0 else 13
  | .resolve .., c => if c % 2 = 1 then 0 else 1
  | _, _ => 0

/-- **The answer to question `q`** from the environment's numbers: the first `c`, and `ns` after
it. A question the environment may fail (`Ask.mayFail`) fails for an odd `c`, with error
`errnoOf (c / 2)`; otherwise input gives `given n c` bytes and output takes `taken n c`, random
bytes are `taken n c` many, a clock reads `c` nanoseconds after its last reading, the parent's id
is `c`, and the start is `startOf c ns` (R8). -/
def answerOf : OS.Ask → Nat → List Nat → OS.Answer
  | .none, _, _ => .none
  | .start, c, ns => .start (startOf c ns)
  | .clock _ t, c, _ => .time (t + c)
  | .ppid, c, _ => .number c
  | .input _ n, c, ns =>
    if c % 2 = 1 then .fail (errnoOf (c / 2)) else .bytes (bytesOf (given n c) ns)
  | .output _ n, c, _ => if c % 2 = 1 then .fail (errnoOf (c / 2)) else .number (taken n c)
  | .close _, c, _ => if c % 2 = 1 then .fail (errnoOf (c / 2)) else .none
  | .random n, c, ns =>
    if c % 2 = 1 then .fail (errnoOf (c / 2)) else .bytes (bytesOf (taken n c) ns)
  | .stat _, c, ns => if c % 2 = 1 then .fail (errnoOf (c / 2)) else .stat (statOf ns)
  | .fileRead _ _ n, c, ns =>
    if c % 2 = 1 then .fail (errnoOf (c / 2)) else .bytes (bytesOf (given n c) ns)
  | .fileWrite _ _ n, c, _ => if c % 2 = 1 then .fail (errnoOf (c / 2)) else .number (taken n c)
  | .resolve .., c, ns =>
    if c % 2 = 1 then .fail (errnoOf (c / 2)) else .node (targetOf (ns.getD 0 0))

/-- **Every answer the instance draws fits its question** (`FVM.OS.Answer.fits`), as the library
asks of an instance: no more bytes than asked, a count no larger, a clock no earlier than its last
reading, a failure only where the environment may fail. -/
theorem answerOf_fits (q : OS.Ask) (c : Nat) (ns : List Nat) :
    OS.Answer.fits q (answerOf q c ns) = true := by
  have hg : ∀ n, given n c ≤ n := fun n => Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos n))
  have ht : ∀ n, taken n c ≤ n := fun n => Nat.sub_le _ _
  cases q <;> simp only [answerOf] <;> (try split) <;>
    simp [OS.Answer.fits, OS.Ask.mayFail, bytesOf, hg, ht]

variable {H : Type} [LHeap H] [Who]

/-- **The environment's answer to question `q`** (`OSOps.ask`): none for `Ask.none`; otherwise the
first answer `c`, the `need q c` answers after it, and the answer they give (`answerOf`). -/
def draw (q : OS.Ask) : MG H OS.Answer :=
  match q with
  | .none => return .none
  | q => do
    let c ← chooseEnv
    let ns ← chooseEnvs (need q c)
    return answerOf q c ns

/-- **A stream's bytes as a trace event**: input is `Event.inp`, output `Event.out`, numbered by
the outside stream. -/
def event : OS.StreamEvent → Event
  | .input e b => .inp e b
  | .output e b => .out e b

/-- **The start's answers**: from the configuration (`SemCfg.osStart`, the interpreter's
`--os-config`), or drawn from the environment oracle, the first and the `startNeed` after it. -/
def startAnswers (cfg : SemCfg) : MG H (List Nat) :=
  match cfg.osStart with
  | some as => pure as
  | none => do
    let c ← chooseEnv
    let ns ← chooseEnvs (need .start c)
    return c :: ns

/-- **The start installed at the first OS entry**: when the OS state has not started, the
start's answers (`startAnswers`) give the start (`startOf`), which the main thread installs
(`FVM.OS.State.start`). Later entries find the state started and read nothing. -/
def ensureStarted (cfg : SemCfg) : MG H Unit := do
  let o ← LHeap.osReq ‹Who› .get
  unless o.started do
    let as ← startAnswers cfg
    LHeap.osReq ‹Who› (.set (o.start .root (startOf (as.headD 0) as.tail)))

/-- **What a call of the kernel's table does after a section**: it returns a result, goes on with
the section of a phase in a later step, or ends its thread or the process with a status. -/
inductive Ret where
  /-- the call returns `r` -/
  | done (r : OS.Result)
  /-- the call goes on with the section of phase `c`, in a later step (`Sys.resume`) -/
  | next (c : OS.Linux.Call Val)
  /-- the calling thread ends, with status `status` -/
  | exitThread (status : Nat)
  /-- the process ends, with status `status` -/
  | exitGroup (status : Nat)
  deriving DecidableEq, Repr

/-- Why a section that cannot run yet is `unsupported`. -/
def blockedMsg : String :=
  "a system call that would wait for another thread (OS calls run on the main thread alone)"

/-- Why a case the library does not model is `unsupported`. -/
def unmodelledMsg : String := "a system call in a case the OS library does not model"

end Sys

end LLVM2Lean.IR
