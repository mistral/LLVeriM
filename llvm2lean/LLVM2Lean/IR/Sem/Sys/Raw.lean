import LLVM2Lean.IR.Sem.Sys.Replay

/-!
# The raw entry: a system call by number

The raw entry runs system call `n` on argument words, as x86-64's `syscall` instruction does: the
intrinsic `Intrinsic.syscall` (`IR.Intrinsic.exec`), which inline assembly recognised by the front
end gives, and the C library's `syscall()`. It decodes the call through the kernel's table
(`FVM.OS.Linux.Table.call`) and runs it through the LLVM instance of FVM's OS library at the raw
entry (`Sys.rawOps`): the C library's instance (`Sys.osOps`) but for the copies of the caller's
bytes, which follow the memory intrinsics' rules rather than the C library's.

* **The registers** are `i64` words: a poison one is UB, whether or not the call reads it
  (`rawWords`).
* **An address word** is a pointer as `inttoptr` makes it (`rawPointer`): without provenance,
  with what the cast would see of the state at the call (`PPtr.stampIn`); each copy resolves it
  to the block that holds the bytes it copies (`PPtr.resolveP`), as an access through the cast
  does. So Linux's `EFAULT` for an address no block holds is never answered: the access is UB or
  `unsupported`, as the cast's would be (R2).
* **The copies** (`rawCopyIn`, `rawCopyOut`) are accesses of the caller's, as `llvm.memcpy`'s
  are: checked against the activations' `memory(...)` (`checkRead`, `checkEffect`), no access for
  no byte, a poison byte read UB (the kernel would copy bits the semantics does not give), and over
  the interpreter's cap `unsupported` after the dereference's UB.
* **The `~{memory}` clobber** (`mem`): without it the compiler may keep the bytes a call reads or
  writes in registers across the call, so a call whose row reads or writes a buffer is UB
  (`Call.buffered`). The C library's `syscall()` is a call, which needs no clobber.
* **The result** is the kernel's register: the value, or the error number negated (`rawWord`).

**A call's sections** (fvm docs: operating system, "Kernel critical sections"). The entries through
a call frame run one section per step (`Sys.exec`, `Sys.resume`; `rawSection`, `rawResume` here). An
intrinsic runs within its caller's step (`beginCall`), so `raw` runs the whole call in that step
(`rawWhole`), its sections in order. Its copies in come before its copies out, as one step's reads
before its writes: the sections that copy nothing run first, with copies refused (`quietOps`); a
section that only copies in may follow (`inOps`), then quiet sections; then one section with both
copies (`rawOps`), then quiet sections to the end. The kernel's table has no other order for the
tier-1 calls; a call that would copy out of order, or run more than `rawFuel` sections, is
`unsupported`. Running the sections in one step is exact while OS calls run on the main thread alone
(`Sys.onMain`): the sections touch the OS state, which no other thread touches, and the caller's
bytes only in the copying sections, so no other thread's step between two sections could see a
difference. -/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

namespace Sys

/-! ## Decoding a call -/

/-- **A call's row reads or writes a buffer** of the caller's (`copy_from_user`, `copy_to_user`):
`read`, `write`, `fstat`, `newfstatat`, `clock_gettime`, `getrandom`. `lseek`, `close`, `getpid`,
`getppid`, `gettid`, `exit` and `exit_group` touch no byte of the caller's. Read off the call's
first phase (`FVM.OS.Linux.Table.call`). -/
def buffered {P : Type} : OS.Linux.Call P → Bool
  | .descriptor (.lookup _ (.lseek ..)) => false
  | .descriptor _ => true
  | .emptyPath .. | .clock_gettime .. | .getrandom .. => true
  | .close _ | .getpid | .getppid | .gettid | .exit _ | .exit_group _ => false

/-- **A phase whose section may copy the caller's bytes**: the operation on a description, the
read of a path's first byte, a clock's reading, random bytes. -/
def copies {P : Type} : OS.Linux.Call P → Bool
  | .descriptor (.operate ..) | .emptyPath .. | .clock_gettime .. | .getrandom .. => true
  | _ => false

/-- **An address word as a pointer** (`inttoptr`, `PVal.toPtr`;
docs: pointers, "inttoptr: an address without provenance"): the word's address without
provenance, with what a cast at state `s` sees (`PPtr.stampIn`). -/
def rawPointer {H : Type} [HeapReg H] (s : StG H) (w : Nat) : Val :=
  .ptr ((PPtr.noprov (BitVec.ofNat 64 w)).stampIn s)

/-- Why a poison register is UB. -/
def poisonRegMsg : String := "a system call's register is poison (R7)"

/-- Why a buffer without the `~{memory}` clobber is UB. -/
def noClobberMsg : String :=
  "a system call that reads or writes a buffer, from inline assembly without the ~{memory} \
  clobber (D9)"

/-- Why a call that runs too long, or copies out of order, within one step is `unsupported`. -/
def rawLongMsg : String :=
  "a system call whose sections do not fit one step of the raw entry (too many, or a copy in \
  after a copy out)"

/-- Why `exit` through the raw entry is `unsupported`. -/
def rawExitMsg : String := "exit (60) through the raw entry: the end of one thread"

variable {H : Type} [LHeap H] [Who]

/-- **The registers' words**: each an `i64`; a poison one is UB. -/
def rawWords : List Val → MG H (List Nat)
  | [] => pure []
  | v :: vs => do
    let x ← PVal.getDefined poisonRegMsg (← v.asInt 64)
    return x.toNat :: (← rawWords vs)

/-- **System call `num` on the registers `args`, decoded** through the kernel's table: the
registers' words (`rawWords`, UB on poison), the call's first phase with its address words as
pointers made at this state (`rawPointer`); a number or form outside the table is `unsupported`,
and without the `~{memory}` clobber (`mem`) a row that reads or writes a buffer is UB. -/
def rawDecode (mem : Bool) (num : Val) (args : List Val) : MG H (OS.Linux.Call Val) := do
  let n ← rawWords [num]
  let ws ← rawWords args
  let s ← get
  match OS.Linux.Table.call (rawPointer s) (n.headD 0) ws with
  | none => unsupported s!"system call {n.headD 0}: outside the kernel's table"
  | some c =>
    if !mem && buffered c then ub noClobberMsg
    return c

/-- **How many argument words system call `n` reads** (its row in `FVM.OS.Linux.Table.rows`):
the C library's `syscall()` reads that many of its variable arguments, where both C libraries read
six whatever the number (a deviation: six reads of a shorter list would be UB here). `none` for a
number outside the table. -/
def rawArity (n : Nat) : Option Nat :=
  open OS.Linux.X86_64.SystemCall in
  [(read, 3), (write, 3), (close, 1), (fstat, 2), (lseek, 3), (getpid, 0), (exit, 1),
    (getppid, 0), (gettid, 0), (clock_gettime, 2), (exit_group, 1), (newfstatat, 4),
    (getrandom, 3)].lookup n

/-! ## The instance at the raw entry -/

/-- The `[n x i8]` value of the bytes `bs`. -/
def rawBytesVal (bs : List UInt8) : Val :=
  .agg (bs.map fun b => .int 8 (.val (BitVec.ofNat 8 b.toNat)))

/-- The bytes an `[n x i8]` load answered; `none` if one is poison. -/
def rawBytesOf : Val → Option (List UInt8)
  | .agg vs => vs.mapM fun
    | .int 8 (.val b) => some b.toNat.toUInt8
    | _ => none
  | _ => none

/-- Why a copy over the interpreter's cap is `unsupported`. -/
def rawCapMsg (n : Nat) : String :=
  s!"a system call's copy of {n} bytes: too large for the interpreter"

/-- **The caller's `n` bytes at `p`** (`copy_from_user`), as `llvm.memcpy` reads its source: the
pointer resolved (`PPtr.resolveP`), the read checked against the activations' limits
(`checkRead`), one `[n x i8]` load, then the deferred UB of a read only a right `none` forbids
(`poisonInits`); a poison byte is UB. No access for no byte; over the interpreter's cap `bulk`,
`unsupported` after the dereference's UB. -/
def rawCopyIn (bulk : Option Nat) (p : Val) (n : Nat) : MG H (List UInt8) := do
  if n = 0 then return []
  let q ← (← p.asPtr).resolveP n
  let (ur, pz) ← checkRead q n
  if bulk.any (· < n) then
    discard <| liftExcept (Mem.deref q n 1)
    unsupported (rawCapMsg n)
  let v ← LHeap.access ‹Who› (.load {} (.arr n (.int 8)) q 1 ur none)
  poisonInits pz
  match rawBytesOf v with
  | some bs => return bs
  | none => ub "a system call reads a poison or uninitialised byte of the caller's"

/-- **The bytes `bs` stored at `p`** (`copy_to_user`), as `llvm.memcpy` writes its destination:
the pointer resolved, the write checked against the activations' limits (`checkEffect`), one
`[n x i8]` store. No access for no byte; over the interpreter's cap `bulk`, `unsupported` after
the dereference's UB. -/
def rawCopyOut (bulk : Option Nat) (p : Val) (bs : List UInt8) : MG H Unit := do
  if bs.isEmpty then return
  let q ← (← p.asPtr).resolveP bs.length
  discard <| checkEffect q bs.length true
  if bulk.any (· < bs.length) then
    discard <| liftExcept (Mem.deref q bs.length 1)
    unsupported (rawCapMsg bs.length)
  LHeap.access ‹Who› (.store {} (.arr bs.length (.int 8)) q (rawBytesVal bs) 1 none)

/-- **The LLVM instance at the raw entry**: the OS state and its touches through the heap's OS
requests (`LHeap.osReq`), the caller's memory through the intrinsics' checked copies
(`rawCopyIn`, `rawCopyOut`), the environment's answers from the environment oracle (`draw`), and
the streams' bytes as trace events (`event`). -/
def rawOps (cfg : SemCfg) : OS.OSOps Outcome (StG H) Event (StG H) Val PosixExt where
  get := LHeap.osReq ‹Who› .get
  set o := LHeap.osReq ‹Who› (.set o)
  stateAt := StG.os
  lock w := LHeap.osReq ‹Who› (.lock w)
  unlock w := LHeap.osReq ‹Who› (.unlock w)
  peek w o := LHeap.osReq ‹Who› (.peek w o)
  put w o v := LHeap.osReq ‹Who› (.put w o v)
  update w o f g := LHeap.osReq ‹Who› (.update w o f g)
  copyIn := rawCopyIn cfg.bulkLimit
  copyOut := rawCopyOut cfg.bulkLimit
  ask := answer cfg
  emit e := do
    let _ ← src cfg (.out e)
    SemM.emit (event e)

/-- **The instance for a section that copies nothing**: `rawOps` with every copy `unsupported`. -/
def quietOps (cfg : SemCfg) : OS.OSOps Outcome (StG H) Event (StG H) Val PosixExt :=
  { rawOps cfg with
    copyIn := fun _ _ => unsupported rawLongMsg
    copyOut := fun _ _ => unsupported rawLongMsg }

/-- **The instance for a section that only copies in**: `rawOps` with copies out `unsupported`. -/
def inOps (cfg : SemCfg) : OS.OSOps Outcome (StG H) Event (StG H) Val PosixExt :=
  { rawOps cfg with copyOut := fun _ _ => unsupported rawLongMsg }

/-- **What a section's run gives** (`OSOps.run`): what the call does next; `unsupported` for a
section that would wait or a case the library does not model, as the C library's entry answers
(`Sys.runSection`). -/
def retOf : Option (OS.Linux.Next (OS.Linux.Call Val)) → MG H Ret
  | none => unsupported blockedMsg
  | some (.done r) => return .done r
  | some (.step c') => return .next c'
  | some (.exitThread n) => return .exitThread n
  | some (.exitGroup n) => return .exitGroup n
  | some .unsupported => unsupported unmodelledMsg

/-- **The section of phase `c` at the raw entry** (`rawOps`). -/
def rawSection (cfg : SemCfg) (c : OS.Linux.Call Val) : MG H Ret := do
  retOf (← (rawOps cfg).run (OS.Linux.Table.spec (X := PosixExt)) c)

/-- **The section of phase `c`, copying nothing** (`quietOps`). -/
def quietSection (cfg : SemCfg) (c : OS.Linux.Call Val) : MG H Ret := do
  retOf (← (quietOps cfg).run (OS.Linux.Table.spec (X := PosixExt)) c)

/-- **The section of phase `c`, copying in only** (`inOps`). -/
def inSection (cfg : SemCfg) (c : OS.Linux.Call Val) : MG H Ret := do
  retOf (← (inOps cfg).run (OS.Linux.Table.spec (X := PosixExt)) c)

/-! ## A whole call in one step -/

/-- The most sections a call runs within one step (`rawWhole`): a call on a shared descriptor
table, its lookup retried, stays below it. -/
def rawFuel : Nat := 16

/-- **The sections that copy nothing**, from phase `c`, at most `k`: up to the call's end, or to
a phase that copies (`copies`), which is returned as `Ret.next`. -/
def rawQuiet (cfg : SemCfg) : Nat → OS.Linux.Call Val → MG H Ret
  | 0, _ => unsupported rawLongMsg
  | k + 1, c =>
    if copies c then return .next c
    else do
      match ← quietSection cfg c with
      | .next c' => rawQuiet cfg k c'
      | r => return r

/-- **A call's sections after its first copying phase `c`**: a copy in alone (`inSection`, the
read of a path's first byte) and the quiet sections after it, then one section with both copies
(`rawSection`), then the quiet sections to the end. A phase that still goes on at the end is a
copy out of order: `Ret.next`, which the caller refuses. -/
def rawCopying (cfg : SemCfg) (c : OS.Linux.Call Val) : MG H Ret := do
  let r ← (if c matches .emptyPath .. then do
      match ← inSection cfg c with
      | .next c' => rawQuiet cfg rawFuel c'
      | r => pure r
    else pure (.next c) : MG H Ret)
  match r with
  | .next c' =>
    match ← rawSection cfg c' with
    | .next c'' => rawQuiet cfg rawFuel c''
    | r => return r
  | r => return r

/-- **The whole call from phase `c`, in one step** (module docstring): the quiet sections, then
the copying ones (`rawCopying`). `Ret.next` only for a call the step cannot hold. -/
def rawWhole (cfg : SemCfg) (c : OS.Linux.Call Val) : MG H Ret := do
  match ← rawQuiet cfg rawFuel c with
  | .next c' => rawCopying cfg c'
  | r => return r

/-! ## The entries -/

/-- **System call `num` on registers `args` through the raw entry, whole in this step**: decoded
(`rawDecode`), then on the main thread only (`onMain`), after the start (`ensureStarted`), every
section (`rawWhole`). -/
def raw (cfg : SemCfg) (mem : Bool) (num : Val) (args : List Val) : MG H Ret := do
  let c ← rawDecode mem num args
  onMain do
    ensureStarted cfg
    let _ ← src cfg (.start (valWord num) (args.map valWord))
    let r ← rawWhole cfg c
    let _ ← src cfg (.ret r)
    return r

/-- **A raw call that goes on** (`Ret.next c`), in a later step of its thread (after a section's `Ret.next c`). -/
def rawResume (cfg : SemCfg) (c : OS.Linux.Call Val) : MG H Ret :=
  onMain do
    let r ← rawSection cfg c
    let _ ← src cfg (.ret r)
    return r

/-! ## Under the oracle -/

/-- **Under the oracle the raw entry is the reference one** (`src_oracle`): the decoding, the
start, every section. -/
theorem raw_oracle {cfg : SemCfg} (h : cfg.osSource = .oracle) (mem : Bool) (num : Val)
    (args : List Val) :
    (raw cfg mem num args : MG H Ret) = (do
      let c ← rawDecode mem num args
      onMain do
        ensureStarted cfg
        rawWhole cfg c) := by
  unfold raw
  simp only [src, h, pure_bind, bind_pure]

/-- **Under the oracle a raw call that goes on runs its next section** (`src_oracle`). -/
theorem rawResume_oracle {cfg : SemCfg} (h : cfg.osSource = .oracle) (c : OS.Linux.Call Val) :
    (rawResume cfg c : MG H Ret) = onMain (rawSection cfg c) := by
  unfold rawResume
  simp only [src, h, pure_bind, bind_pure]

end Sys

/-- **A result as the kernel's register** (`FVM.OS.Result.raw`): the value, or the error number
negated, as an `i64`. -/
def Sys.rawWord (r : OS.Result) : BitVec 64 := BitVec.ofInt 64 r.raw

end LLVM2Lean.IR
