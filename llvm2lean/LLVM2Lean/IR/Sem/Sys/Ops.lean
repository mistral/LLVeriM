import LLVM2Lean.IR.Sem.Sys.Replay
import LLVM2Lean.IR.Sem.Libc.StrRead
import LLVM2Lean.IR.Sem.Libc.StrWrite

/-!
# The LLVM instance of FVM's OS library, and a call of the kernel's table

FVM's OS library runs the kernel's table through what an instance supplies (`FVM.OS.OSOps`); this
module is the LLVM instance's (`Sys.osOps`), and the instance's runner of one system call of the
table (`Sys.exec`), which the system-call entries call.

* **The OS state** is `StG.os`, read, replaced and touched through the heap's OS requests
  (`LHeap.osReq`). The touches log nothing while OS calls run on the main thread alone (the
  default, `osReqPlain`); `stateAt`, the state as blocked calls see it, reads the same field.
* **The caller's memory** (`copy_from_user`, `copy_to_user`): the C library's byte reads and
  stores under their access checks (`Libc.readArea`, `Libc.cArea`, `Libc.storeBytes`), so that a
  buffer the call may not read or write is UB or `unsupported` as a library call's is. Copying no
  byte touches nothing, as the kernel's copies of no byte do. Pointers are the semantics' values.
* **The environment's answers** (`Sys.draw`): read from the environment oracle (`chooseEnv`), and
  fitting their question by construction (`Sys.answerOf_fits`). A call the environment may fail
  fails when the first answer is odd, with an error number from 1 to `MAX_ERRNO` (any error);
  otherwise the first answer chooses how many bytes come or go. The zero oracle succeeds, takes
  every byte written, gives no input, and gives zero bytes, times and ids.
* **Events**: an outside stream's bytes are the trace's `Event.inp` and `Event.out`, numbered by
  the stream (`Sys.event`), which is the start descriptor's number under R8 (`Sys.startOf`).

**One section per step.** The library runs a call as one kernel critical section per step of its
thread (`FVM.OS.Linux.Table`), and so does the instance: the entry's step starts the call and runs
its first section (`Sys.exec`), and a call that goes on (`Ret.next`) runs its next section in a
later step of the same thread (`Sys.resume`). So a step's accesses stay one group, its reads before
its writes, as the logging heaps' walks need: two sections in one step could copy the caller's bytes
in after copying others out. A section that cannot run yet would wait for another thread, which
cannot come while OS calls run on the main thread alone (`Sys.onMain`): `unsupported`.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

namespace Sys

variable {H : Type} [LHeap H] [Who]

/-! ## The instance -/

/-- The call that copies, for the messages of the access checks. -/
def copyWhat : String := "a system call's copy of the caller's bytes"

/-- **The caller's `n` bytes at `p`** (`copy_from_user`): the C library's read of an array under
its access checks (`Libc.readArea`); no access for no byte. -/
def copyIn (cfg : SemCfg) (p : Val) (n : Nat) : MG H (List UInt8) := do
  if n = 0 then return []
  return (← Libc.readArea cfg copyWhat p n).2

/-- **The bytes `bs` stored at `p`** (`copy_to_user`): the C library's write checks on the area
(`Libc.cArea`), the interpreter's cap, one store of the bytes; no access for no byte. -/
def copyOut (cfg : SemCfg) (p : Val) (bs : List UInt8) : MG H Unit := do
  if bs.isEmpty then return
  let (q, _, _) ← Libc.cArea p bs.length .write
  Libc.bulkGuard cfg copyWhat bs.length
  Libc.storeBytes (.val q) bs

/-- **The LLVM instance of FVM's OS library** under configuration `cfg`, at the running thread:
the OS state and its touches through the heap's OS requests (`LHeap.osReq`), the caller's memory
through the C library's checked byte reads and stores, the environment's answers from the
environment oracle (`draw`), and the streams' bytes as trace events (`event`). -/
def osOps (cfg : SemCfg) : OS.OSOps Outcome (StG H) Event (StG H) Val PosixExt where
  get := LHeap.osReq ‹Who› .get
  set o := LHeap.osReq ‹Who› (.set o)
  stateAt := StG.os
  lock w := LHeap.osReq ‹Who› (.lock w)
  unlock w := LHeap.osReq ‹Who› (.unlock w)
  peek w o := LHeap.osReq ‹Who› (.peek w o)
  put w o v := LHeap.osReq ‹Who› (.put w o v)
  update w o f g := LHeap.osReq ‹Who› (.update w o f g)
  copyIn := copyIn cfg
  copyOut := copyOut cfg
  ask := answer cfg
  emit e := do
    let _ ← src cfg (.out e)
    SemM.emit (event e)

/-! ## One call -/

/-- **The section of phase `c`** (`OSOps.run` over `Table.spec`), in one step: what the call does
next; `unsupported` for a section that would wait or a case the library does not model. -/
def runSection (cfg : SemCfg) (c : OS.Linux.Call Val) : MG H Ret := do
  let r : Option (OS.Linux.Next (OS.Linux.Call Val)) ←
    (osOps cfg).run (OS.Linux.Table.spec (X := PosixExt)) c
  match r with
  | none => unsupported blockedMsg
  | some (.done r) => return .done r
  | some (.step c') => return .next c'
  | some (.exitThread n) => return .exitThread n
  | some (.exitGroup n) => return .exitGroup n
  | some .unsupported => unsupported unmodelledMsg

/-- **System call `n` with argument words `args`**, started in the entry's step through the kernel's
table (`Table.call`), whose pointer words become values by `pointer`: on the main thread only
(`onMain`), after the start (`ensureStarted`), its first section (`runSection`); a number or form
outside the table is `unsupported`. -/
def exec (cfg : SemCfg) (pointer : Nat → Val) (n : Nat) (args : List Nat) : MG H Ret :=
  onMain do
    ensureStarted cfg
    match OS.Linux.Table.call pointer n args with
    | none => unsupported s!"system call {n}: outside the kernel's table"
    | some c => do
      let _ ← src cfg (.start n args)
      let r ← runSection cfg c
      let _ ← src cfg (.ret r)
      return r

/-- **A call that goes on** (`Ret.next c`), in a later step of its thread: the section of phase
`c`, on the main thread only (`onMain`). -/
def resume (cfg : SemCfg) (c : OS.Linux.Call Val) : MG H Ret :=
  onMain do
    let r ← runSection cfg c
    let _ ← src cfg (.ret r)
    return r

/-! ## Under the oracle -/

/-- **Under the oracle a call is the reference one** (`src_oracle`): the start, then its first
section. -/
theorem exec_oracle {cfg : SemCfg} (h : cfg.osSource = .oracle) (pointer : Nat → Val) (n : Nat)
    (args : List Nat) :
    (exec cfg pointer n args : MG H Ret) =
      onMain (do
        ensureStarted cfg
        match OS.Linux.Table.call pointer n args with
        | none => unsupported s!"system call {n}: outside the kernel's table"
        | some c => runSection cfg c) := by
  unfold exec
  simp only [src, h, pure_bind, bind_pure]

/-- **Under the oracle a call that goes on runs its next section** (`src_oracle`). -/
theorem resume_oracle {cfg : SemCfg} (h : cfg.osSource = .oracle) (c : OS.Linux.Call Val) :
    (resume cfg c : MG H Ret) = onMain (runSection cfg c) := by
  unfold resume
  simp only [src, h, pure_bind, bind_pure]

end Sys

end LLVM2Lean.IR
