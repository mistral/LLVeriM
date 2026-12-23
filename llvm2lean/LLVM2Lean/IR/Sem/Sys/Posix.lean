import LLVM2Lean.IR.Sem.Sys.Ops
import LLVM2Lean.IR.Sem.Sys.Raw

/-!
# The POSIX entry: the C library's wrappers of the tier-1 system calls

(docs: library functions, "Built-in C library functions")

`read`, `write`, `close`, `lseek`, `fstat`, `clock_gettime`, `getrandom`, `getpid`, `getppid`
and `_exit` (with `_Exit`) are built-ins (`Libc.PosixFn`, `IR/Syntax/Builtin.lean`): a call
runs the system call its C library makes through the kernel's table of FVM's OS library
(`Sys.exec`), not an environment frame's answer. glibc's and musl's wrappers of these calls make
the call and convert its result, and nothing else.

* **The call** is the table's row of the wrapper's number (`PosixFn.number`), its argument words
  the arguments' bits, which the row reads at the kernel's types. A pointer argument keeps its
  provenance: its word is its position among the arguments, which the table's pointer function
  maps back to the argument (`posixPointer`). `fstat` runs the table's `fstat` row, which musl
  calls and which glibc's `newfstatat` with `AT_EMPTY_PATH` runs alike; `_exit` runs
  `exit_group`.
* **R2, a buffer valid for its full length** (`checkBuffer`): before the call, a buffer argument
  must point into a live object valid for every byte its length declares, writable when the call
  writes it: `read`'s `count`, `write`'s `count`, `getrandom`'s `buflen`, `fstat`'s 144 bytes of
  `struct stat`, `clock_gettime`'s 16 of `struct timespec` (POSIX's arguments read with C17
  7.1.4p1's array clause). Linux copies only the bytes moved and answers `EFAULT` for an unmapped
  page, so R2 adds UB where Linux may succeed: sound for the C program, and each message names R2.
  A buffer of no byte is not checked.
* **A call spans steps.** The table runs one kernel critical section per step of the calling
  thread (`Sys.exec`, `Sys.resume`). A call that goes on returns `Libc.Res.next c`, which its
  environment frame keeps (`EnvFrame.sys`) and resumes at its next step (`envStep`). The checks of
  the call's arguments and its limits (`Libc.prelude`, `withLimits`) run at every step; R2 at the
  first only.
* **The result.** A call that succeeds returns the table's value at the C type; one that fails
  returns `-1` and stores the error number into `errno` (`Libc.errnoSet`, which judges the write
  against `memory(...)` first; nothing on success, the named assumption `errno-on-failure-only`).
  `_exit` ends the process with the status the table records, without the exit handlers
  (C17 7.22.4.5p2): `Outcome.exit`.
* **On the main thread only**: on another thread, or in a GPU launch, the call is `unsupported`
  after R2 (`Sys.onMain`).

**`syscall()`** (`Libc.Fn.syscall`, `execSyscall`), `long syscall(long number, ...)`, is glibc's
and musl's system call by number (glibc's `sysdeps/unix/sysv/linux/x86_64/syscall.S:29-40`, musl's
`src/misc/syscall.c:13-18`). It runs through the raw entry (`IR/Sem/Sys/Raw.lean`), one section per
step as a POSIX entry does.
* **The arguments.** The built-in reads as many variable arguments as the number's row has
  parameters (`syscallRows`, `Sys.rawArity`): both libraries read six whatever the number, which
  would be UB here on a shorter list (the arity row of the readings, a deviation). A call that
  passes fewer is UB (C17 7.16.1.1p2: `va_arg` with no actual next argument). Each one read is
  the register the kernel reads for its parameter, by the call site's type (`syscallReg`): a
  `long` is its word; a pointer keeps its provenance, as the POSIX entry's do (`syscallPointer`);
  an `int`, which Clang passes as an `i32` without extension, fills only a parameter the kernel
  reads at 32 bits, since the x86-64 psABI leaves the register's upper half unspecified. Any other
  pairing (an `int` for a 64-bit parameter or a pointer, a pointer for an integer, a
  floating-point value) is `unsupported`, as is a number outside the table. musl reads each one
  with `va_arg(ap, long)`, which C17 7.16.1.1p2 leaves undefined for an `int` or a pointer; the
  semantics reads the registers, as glibc's `syscall.S` and musl's code on x86-64 do.
* **The call** is the raw entry's first section and `rawResume`'s later ones: a call, which needs
  no `~{memory}` clobber; a `long` for a pointer parameter is an address without provenance
  (`Sys.rawPointer`).
* **The result** is the kernel's word (`Sys.rawWord`). A word in `[-4095, -1]` reports an error:
  its negation is stored into `errno` (`Libc.errnoSet`) and the call returns `-1`, as both
  libraries do (glibc's `syscall.S`, musl's `__syscall_ret`). `exit_group` ends the process
  without the exit handlers, as `_exit` does (UB under `willreturn`); `exit`, the end of one
  thread, is `unsupported` (`Sys.rawExitMsg`).
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

namespace Sys

/-- **The system call a POSIX entry makes**, by its x86-64 number: its own for each wrapper, the
table's `fstat` for `fstat`, `exit_group` for `_exit` (glibc's `_exit.c:28-36`, musl's
`src/exit/_Exit.c:6-7`). -/
def posixNumber : Libc.PosixFn → Nat
  | .read => OS.Linux.X86_64.SystemCall.read
  | .write => OS.Linux.X86_64.SystemCall.write
  | .close => OS.Linux.X86_64.SystemCall.close
  | .lseek => OS.Linux.X86_64.SystemCall.lseek
  | .fstat => OS.Linux.X86_64.SystemCall.fstat
  | .clock_gettime => OS.Linux.X86_64.SystemCall.clock_gettime
  | .getrandom => OS.Linux.X86_64.SystemCall.getrandom
  | .getpid => OS.Linux.X86_64.SystemCall.getpid
  | .getppid => OS.Linux.X86_64.SystemCall.getppid
  | .exit => OS.Linux.X86_64.SystemCall.exit_group

/-- **The pointer a word names**, for the POSIX entry: the call's argument at that position. -/
def posixPointer (args : List Val) (w : Nat) : Val := args.getD w default

/-- The message of a UB R2 finds, from the memory's own message `w`. -/
def r2Why (dc : Decl) (w : String) : String :=
  s!"@{dc.name}: a buffer not valid for the length the call declares (R2: POSIX with C17 \
    7.1.4p1): {w}"

/-- A check's UB, its message naming R2 (`r2Why`); its other outcomes as they are. -/
def r2Tag {α : Type} (dc : Decl) : Except Outcome α → Except Outcome α
  | .error (.ub w) => .error (.ub (r2Why dc w))
  | x => x

variable {H : Type} [LHeap H] [Who]

/-- **Argument `i` as an unsigned number**, at the parameter's width `w`. -/
def posixNat (args : List Val) (w i : Nat) : MG H Nat := Libc.natArg w (args.getD i default)

/-- **The argument words** of the call: an integer argument's bits, a pointer argument's position
(`posixPointer` maps it back). -/
def posixWords (op : Libc.PosixFn) (args : List Val) : MG H (List Nat) :=
  (List.range op.ty.params.length).mapM fun i =>
    match (op.ty.params[i]? : Option Ty) with
    | some (.int w) => posixNat args w i
    | _ => pure i

/-- **R2**: the buffer argument of `op`, if it has one, points into a live object valid for every
byte its length declares, for a write when the call writes it (`Mem.checkRecC`, as the C library's
areas, `Libc.cArea`, without their effect checks: the copies run them on the bytes they move).
Nothing for a length of `0`. -/
def checkBuffer (op : Libc.PosixFn) (dc : Decl) (args : List Val) : MG H Unit := do
  match op.buffer? with
  | none => pure ()
  | some (i, w, len) =>
    let n ← (match len with
      | .inl j => posixNat args 64 j
      | .inr n => pure n : MG H Nat)
    if n = 0 then return
    let p ← liftExcept (r2Tag dc (Libc.ptrVal (args.getD i default)))
    let q ← liftExcept (r2Tag dc (Mem.deref p n 1))
    let fx ← LHeap.access ‹Who› (.fixedOf q.blk)
    let l ← LHeap.access ‹Who› (.liveOf q.blk)
    -- A block a `tail` call hides belongs to a torn-down frame, as a dead one (`Libc.cArea`).
    let l : Mem.Liveness :=
      if l.hidden ∧ l.live ≠ .freed then ⟨.dead, false, false, false⟩
      else { l with reused := false }
    let k ← liftExcept (r2Tag dc (Mem.checkRecC fx l q n 1 (if w then .write else .read)))
    if k.2.live == .dead then ub (r2Why dc "the object's lifetime has ended (C17 6.2.4p2)")

/-- **The C result of a POSIX entry**: `v` at the return type, nothing for `void`. -/
def posixVal (op : Libc.PosixFn) (v : Int) : Val :=
  match op.ty.ret with
  | .int w => .int w (.val (BitVec.ofInt w v))
  | _ => .unit

/-- **What the entry does after a section** (`Ret`): goes on (`Libc.Res.next`); returns the
table's value; fails, storing the error number into `errno` (`Libc.errnoSet`) and returning `-1`;
ends the process with the table's status, without the exit handlers (`_exit`). A thread's own
end is the raw `exit`'s, which no POSIX entry makes. -/
def posixFinish (op : Libc.PosixFn) (e : EnvFrame) (dc : Decl) : Ret → MG H Libc.Res
  | .next c => return .next c
  | .done (.value v) => return .ret (posixVal op v)
  | .done (.error er) => do
    Libc.errnoSet e dc true (some er.code)
    return .ret (posixVal op (-1))
  | .exitGroup n => throw (.exit (BitVec.ofNat 32 n))
  | .exitThread _ => unsupported "a POSIX entry that ends its thread alone"

/-- **A POSIX entry** (`Libc.PosixFn`), on the arguments `Libc.prelude` checked, in environment
frame `e`: at the call's first step R2 (`checkBuffer`), then the table's call of the wrapper's
number (`Sys.exec`); at a later step the section of the phase the frame keeps (`EnvFrame.sys`,
`Sys.resume`); then what the section gives (`posixFinish`). -/
def execPosix (cfg : SemCfg) (op : Libc.PosixFn) (e : EnvFrame) (dc : Decl) (args : List Val) :
    MG H Libc.Res := do
  let r ← (match e.sys with
    | some c => resume cfg c
    | none => do
      checkBuffer op dc args
      exec cfg (posixPointer args) (posixNumber op) (← posixWords op args) : MG H Ret)
  posixFinish op e dc r

/-! ## `syscall()` -/

/-- Why a call of `syscall()` with fewer variable arguments than its number reads is UB. -/
def syscallFewMsg (n k m : Nat) : String :=
  s!"syscall({n}): system call {n} reads {k} variable arguments, the call passes {m} \
    (C17 7.16.1.1p2: va_arg with no actual next argument)"

omit [Who] in
/-- **Each row has the arity the raw entry reads** (`rawArity`). -/
theorem syscallRows_arity (n : Nat) : (syscallRows.lookup n).map List.length = rawArity n := by
  simp only [syscallRows, rawArity, List.lookup]
  repeat' split
  all_goals rfl

/-- How a call-site type reads in a message. -/
def tyText : Ty → String
  | .int w => s!"i{w}"
  | .ptr _ => "ptr"
  | .fp _ => "a floating-point value"
  | _ => "an aggregate or a vector"

/-- How a parameter reads in a message. -/
def SysParam.text : SysParam → String
  | .ptr => "a pointer"
  | .int w => s!"a {w}-bit integer"

/-- Why variable argument `i` (from 0) of `syscall({n})`, of type `t`, is `unsupported` for its
parameter `k`. -/
def syscallKindMsg (n i : Nat) (k : SysParam) (t : Ty) : String :=
  s!"syscall({n}): variable argument {i + 1} is {tyText t} where the kernel reads {k.text} (an \
    int's upper half of the register is not specified; a pointer is no integer)"

/-- Why a number, or a form of a call, outside the kernel's table is `unsupported`. -/
def syscallOutMsg (n : Nat) : String :=
  s!"syscall({n}): system call {n}, or this form of it, is outside the kernel's table"

/-- **The register the kernel reads for variable argument `i` of `syscall({n})`**, of call-site type
`t`, for parameter `k` of the number's row: the word, and the pointer the word names. A `long` fills
any parameter, as its bits; for a pointer parameter, the address's pointer `mk` gives (`rawPointer`
at the call's state: without provenance, as `inttoptr`). An `int` fills a 32-bit parameter, as its
32 bits: the upper half, which the x86-64 psABI leaves unspecified, is taken as zero, and the kernel
reads the low half only. A pointer fills a pointer parameter and keeps its provenance. The word of a
pointer is `0` for a null one (`newfstatat` tests it), its position plus one otherwise
(`syscallPointer`). A poison argument is UB; any other pairing `unsupported`
(`syscallKindMsg`). -/
def syscallReg (mk : Nat → Val) (n i : Nat) :
    SysParam → Ty × Val → Except Outcome (Nat × Val)
  | _, (_, .int _ .poison) | _, (_, .ptr .poison) => .error (.ub poisonRegMsg)
  | .ptr, (.int 64, .int 64 (.val x)) => .ok (if x = 0 then 0 else i + 1, mk x.toNat)
  | .int _, (.int 64, .int 64 (.val x)) => .ok (x.toNat, default)
  | .int 32, (.int 32, .int 32 (.val x)) => .ok (x.toNat, default)
  | .ptr, (.ptr 0, .ptr p) => .ok (if Libc.isNullArg p then 0 else i + 1, .ptr p)
  | k, (t, _) => .error (.unsupported (syscallKindMsg n i k t))

/-- **The registers of `syscall({n})`** from position `i`: each parameter with its argument and
call-site type (`syscallReg`), in order. -/
def syscallRegs (mk : Nat → Val) (n : Nat) :
    Nat → List SysParam → List (Ty × Val) → Except Outcome (List (Nat × Val))
  | i, k :: ks, a :: as => do
    return (← syscallReg mk n i k a) :: (← syscallRegs mk n (i + 1) ks as)
  | _, _, _ => .ok []

/-- **The pointer a word names**, for `syscall()`: the pointer of the register at position `w - 1`
(`syscallReg`); for `0`, address 0's pointer `mk` gives. -/
def syscallPointer (mk : Nat → Val) (rs : List (Nat × Val)) (w : Nat) : Val :=
  if w = 0 then mk 0 else (rs.getD (w - 1) (0, default)).2

/-- **The error number a kernel's word reports**, as both C libraries read it: the negation of a
word in `[-4095, -1]` (glibc's `cmpq $-4095, %rax` in `syscall.S`, musl's `__syscall_ret`), `none`
for any other word. -/
def syscallErr? (w : BitVec 64) : Option Nat :=
  if -4096 < w.toInt ∧ w.toInt < 0 then some w.toInt.natAbs else none

/-- **`syscall()`'s first step**, on its arguments `num :: rest` of call-site types `tys`: the
number's row (`syscallRows`; a number outside the table is `unsupported`), UB when the call passes
fewer variable arguments than the row has parameters (C17 7.16.1.1p2), the registers
(`syscallRegs`); then the call's first phase through the kernel's table and its first section at
the raw entry (`rawSection`, as a call: no clobber to ask for), on the main thread only, after the
start. -/
def syscallStart (cfg : SemCfg) (tys : List Ty) : List Val → MG H Ret
  | num :: rest => do
    let n ← Libc.natArg 64 num
    match syscallRows.lookup n with
    | none => unsupported (syscallOutMsg n)
    | some ps =>
      if rest.length < ps.length then ub (syscallFewMsg n ps.length rest.length)
      unless tys.length = rest.length + 1 do
        throwIllFormed "syscall: the call site's argument types are missing"
      -- The state reaches the decoding only through `rawPointer`, as in `rawDecode`.
      let s ← get
      let rs ← liftExcept (syscallRegs (rawPointer s) n 0 ps ((tys.drop 1).zip rest))
      match OS.Linux.Table.call (syscallPointer (rawPointer s) rs) n (rs.map (·.1)) with
      | none => unsupported (syscallOutMsg n)
      | some c =>
        onMain do
          ensureStarted cfg
          let _ ← src cfg (.start n (rs.map (·.1)))
          let r ← rawSection cfg c
          let _ ← src cfg (.ret r)
          return r
  | [] => throwIllFormed "library call: arguments do not match the prototype"

/-- **What `syscall()` does after a section** (`Ret`): goes on (`Libc.Res.next`); returns the
kernel's word (`rawWord`), or for a word that reports an error (`syscallErr?`) stores the error
number into `errno` (`Libc.errnoSet`) and returns `-1`; ends the process with the table's status,
without the exit handlers, as `_exit` does (`posixFinish`), UB under `willreturn`; the end of one
thread is `unsupported` (`rawExitMsg`). -/
def syscallFinish (e : EnvFrame) (dc : Decl) : Ret → MG H Libc.Res
  | .next c => return .next c
  | .done r =>
    match syscallErr? (rawWord r) with
    | some k => do
      Libc.errnoSet e dc true (some k)
      return .ret (.int 64 (.val (BitVec.ofInt 64 (-1))))
    | none => return .ret (.int 64 (.val (rawWord r)))
  | .exitGroup n => do
    if e.attrs.willreturn then ub s!"@{dc.name}: willreturn, but it ends the program"
    throw (.exit (BitVec.ofNat 32 n))
  | .exitThread _ => unsupported rawExitMsg

/-- **`syscall()`** (`Libc.Fn.syscall`), on the arguments `Libc.prelude` checked, in environment
frame `e`: at the call's first step `syscallStart` on the call site's types; at a later step the
section of the phase the frame keeps (`EnvFrame.sys`, `rawResume`); then what the section gives
(`syscallFinish`). -/
def execSyscall (cfg : SemCfg) (e : EnvFrame) (dc : Decl) (args : List Val) : MG H Libc.Res := do
  let r ← (match e.sys with
    | some c => rawResume cfg c
    | none => syscallStart cfg e.argTys args : MG H Ret)
  syscallFinish e dc r

end Sys

end LLVM2Lean.IR
