import LLVM2Lean.IR.Sem.Harness
import LLVM2Lean.IR.Sem.Intrinsic
import LLVM2Lean.IR.Syntax.Wf

/-!
# Tests of the raw entry (`IR/Sem/Sys/Raw.lean`) through the intrinsic `syscall`

Calls of `Intrinsic.syscall` at the zero oracle and at listed answers: the kernel's register for
a result and for an error, a buffer named by an exposed block's address word (output, input, a
clock; a block whose exposure does not stand is `unsupported`), the end of the process, the
run's configuration (`--os-config`'s start: its process id and its descriptors' modes), and the
entry's UB and refusals: a poison register, a buffer without the `~{memory}` clobber, a
number outside the kernel's table, a call off the main thread.
-/

namespace LLVM2Lean.Tests.IR.Sem.Sys.Raw

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.Harness
open FVM.OS.Linux.X86_64

/-- An `i64` register holding `k` (two's complement for a negative `k`). -/
def reg (k : Int) : Val := .int 64 (.val (BitVec.ofInt 64 k))

/-- The signature of a system call with `n` argument registers. -/
def sig (n : Nat) : FnTy := { params := List.replicate (n + 1) (.int 64), ret := .int 64 }

/-- **System call `n` on the registers `ws`** through the intrinsic, on the main thread, with the
`~{memory}` clobber when `mem`, under the configuration `cfg`. -/
def sys (n : Nat) (ws : List Int) (mem : Bool := true) (cfg : SemCfg := {}) : M Val :=
  haveI : Who := Who.main
  Intrinsic.exec (.syscall ws.length mem) (reg n :: ws.map reg) (sig ws.length) cfg

/-- **System call `n` on a stack buffer of `k` bytes holding `bs`**, exposed (`exposeR`), whose
address is the argument register at position `i` of `ws`; the register, and the buffer's bytes
after the call. The module is read as one whose definitions are all `optnone`, where an exposed
stack block's address resolves to it (`StG.exposureStands`). The call runs under `cfg`. -/
def onBuf (n : Nat) (bs : List UInt8) (k : Nat) (i : Nat) (ws : List Int) (mem : Bool := true)
    (cfg : SemCfg := {}) : M (Val × List UInt8) :=
  haveI : Who := Who.main
  do
    modify fun s => { s with addrs := { s.addrs with allOptnone := true } }
    let p ← LHeap.access Who.main (.alloca k 1 false 0)
    let init := Sys.rawBytesVal (bs ++ List.replicate (k - bs.length) 0)
    LHeap.access Who.main (.store {} (.arr k (.int 8)) (.val p) init 1 none)
    exposeR p
    let some fx ← LHeap.access Who.main (.fixedOf p.blk) | throwIllFormed "test: no record"
    let a : Int := (fx.addr + p.off).toNat
    let v ← Intrinsic.exec (.syscall ws.length mem) (reg n :: (ws.set i a).map reg)
      (sig ws.length) cfg
    let after ← Sys.rawCopyIn none (.ptr (.val p)) k
    return (v, after)

/-- The environment's answers: the start's fifteen zeros, then `l`. -/
def afterStart (l : List Nat) : Orc := Orc.ofList [] (List.replicate 15 0 ++ l)

/-! ## Results and errors as the kernel's register -/

#guard value? (sys SystemCall.getpid []) == some (reg 1)
-- The table's calls run on the main thread, whose id is the process id.
#guard value? (sys SystemCall.gettid []) == some (reg 1)
#guard value? (sys SystemCall.getppid []) (Orc.ofList [] (List.replicate 15 0 ++ [7])) ==
  some (reg 7)
-- No descriptor 5: `-EBADF`.
#guard value? (sys SystemCall.close [5]) == some (reg (-(ErrorNumber.EBADF : Int)))
-- A stream has no offset: `-ESPIPE`, through a call of two sections in one step.
#guard value? (sys SystemCall.lseek [1, 0, 0]) == some (reg (-(ErrorNumber.ESPIPE : Int)))
-- Unused registers above the call's arity are read, not used.
#guard value? (sys SystemCall.getpid [9, 9, 9, 9, 9, 9]) == some (reg 1)

/-! ## Buffers named by address words -/

-- Output on descriptor 1, all taken at the zero oracle: the trace's `out 1`.
#guard (runAt (onBuf SystemCall.write [104, 105] 2 1 [1, 0, 2])).map (·.1) ==
  some [.out 1 [104, 105]]
#guard (value? (onBuf SystemCall.write [104, 105] 2 1 [1, 0, 2])).map (·.1) == some (reg 2)
-- The environment fails the write with error 2.
#guard (value? (onBuf SystemCall.write [104, 105] 2 1 [1, 0, 2]) (afterStart [3])).map (·.1) ==
  some (reg (-2))
-- Input on descriptor 0, two bytes copied out and traced.
#guard value? (onBuf SystemCall.read [] 4 1 [0, 0, 4]) (afterStart [4, 65, 66]) ==
  some (reg 2, [65, 66, 0, 0])
-- A clock's reading: sixteen bytes written.
#guard (value? (onBuf SystemCall.clock_gettime [9] 16 1 [Clock.CLOCK_MONOTONIC, 0])).map (·.1) ==
  some (reg 0)
#guard (value? (onBuf SystemCall.clock_gettime [9] 16 1 [Clock.CLOCK_MONOTONIC, 0])).map (·.2) ==
  some (List.replicate 16 0)
-- An exposed stack block of a module not all `optnone`: the passes may move the cast, so the
-- word resolves to no block, `unsupported` (docs: pointers, "inttoptr: an address without
-- provenance").
#guard isUnsupported (haveI : Who := Who.main; do
    let p ← LHeap.access Who.main (.alloca 2 1 false 0)
    exposeR p
    let some fx ← LHeap.access Who.main (.fixedOf p.blk) | throwIllFormed "test: no record"
    Intrinsic.exec (.syscall 3 true)
      [reg SystemCall.write, reg 1, reg (fx.addr + p.off).toNat, reg 2] (sig 3) : M Val)
-- No byte: no access, whatever the word.
#guard value? (sys SystemCall.write [1, 12345, 0]) == some (reg 0)

/-! ## The end of the process -/

/-- The run ended the process with status `c`. -/
def exits (x : M Val) (c : BitVec 32) : Bool :=
  match res x with
  | some (.error (.exit c')) => c' == c
  | _ => false

#guard exits (sys SystemCall.exit_group [3]) 3
#guard exits (sys SystemCall.exit_group [0x1234]) 0x34
#guard isUnsupported (sys SystemCall.exit [3])

/-! ## The run's configuration

The start the interpreter's `--os-config` gives (`SemCfg.osStart`) is the one the raw entry's
first call installs, as a POSIX entry's does, and it draws nothing from the environment oracle. -/

/-- **The configuration of a start `g`**, as `--os-config` makes it: its answers. -/
def started (g : Sys.StartConfig) : SemCfg := { osStart := some g.answers }

-- The configured process id.
#guard value? (sys SystemCall.getpid [] (cfg := started { pid := 42 })) == some (reg 42)
-- The start draws nothing: the environment's first answer is the parent's id `getppid` asks.
#guard value? (sys SystemCall.getppid [] (cfg := started { pid := 42 })) (Orc.ofList [] [7]) ==
  some (reg 7)
-- Standard output read-only: a write on descriptor 1 fails with `EBADF`, and nothing is traced.
#guard (value? (onBuf SystemCall.write [104, 105] 2 1 [1, 0, 2]
    (cfg := started { modes := (.read, .read, .write) }))).map (·.1) ==
  some (reg (-(ErrorNumber.EBADF : Int)))
#guard (runAt (onBuf SystemCall.write [104, 105] 2 1 [1, 0, 2]
    (cfg := started { modes := (.read, .read, .write) }))).map (·.1) == some []
-- Standard input read-write: a write on descriptor 0 is taken; read-only, the zero oracle's, not.
#guard (value? (onBuf SystemCall.write [104, 105] 2 1 [0, 0, 2]
    (cfg := started { modes := (.readWrite, .write, .write) }))).map (·.1) == some (reg 2)
#guard (value? (onBuf SystemCall.write [104, 105] 2 1 [0, 0, 2])).map (·.1) ==
  some (reg (-(ErrorNumber.EBADF : Int)))

/-! ## UB and refusals -/

-- A poison register, even one the call does not read.
#guard isUB (haveI : Who := Who.main
  Intrinsic.exec (.syscall 1 true) [reg SystemCall.getpid, .int 64 .poison] (sig 1) : M Val)
#guard isUB (haveI : Who := Who.main
  Intrinsic.exec (.syscall 0 true) [.int 64 .poison] (sig 0) : M Val)
-- A buffer without the `~{memory}` clobber, even of no byte; a call without one is defined.
#guard isUB (sys SystemCall.write [1, 0, 0] false)
#guard isUB (onBuf SystemCall.write [104] 1 1 [1, 0, 1] false)
#guard value? (sys SystemCall.getpid [] false) == some (reg 1)
#guard value? (sys SystemCall.close [5] false) == some (reg (-(ErrorNumber.EBADF : Int)))
-- A number outside the kernel's table.
#guard isUnsupported (sys 9999 [])
-- Off the main thread.
#guard isUnsupported (haveI : Who := Who.ofTid (.child .root 0)
  Intrinsic.exec (.syscall 0 true) [reg SystemCall.getpid] (sig 0) : M Val)

/-! ## The signature -/

#guard Intrinsic.sigOk (.syscall 3 true) (sig 3)
#guard Intrinsic.sigOk (.syscall 6 false) (sig 6)
#guard !Intrinsic.sigOk (.syscall 7 true) (sig 7)
#guard !Intrinsic.sigOk (.syscall 2 true) (sig 3)
#guard !Intrinsic.sigOk (.syscall 0 true) { params := [.int 32], ret := .int 64 }

/-! ## The arity the C library's `syscall()` reads -/

#guard Sys.rawArity SystemCall.write == some 3
#guard Sys.rawArity SystemCall.getpid == some 0
#guard Sys.rawArity SystemCall.gettid == some 0
#guard Sys.rawArity SystemCall.newfstatat == some 4
#guard Sys.rawArity 9999 == none

end LLVM2Lean.Tests.IR.Sem.Sys.Raw
