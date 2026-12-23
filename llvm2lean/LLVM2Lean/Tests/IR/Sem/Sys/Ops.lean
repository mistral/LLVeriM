import LLVM2Lean.IR.Sem.Harness
import LLVM2Lean.IR.Sem.Sys.Ops

/-!
# Tests of the LLVM instance of FVM's OS library (`IR/Sem/Sys/Ops.lean`, `IR/Sem/Sys/Start.lean`)

Calls of the kernel's table run through the instance at the zero oracle and at listed answers:
the start drawn once at the first call (R8's descriptors 0, 1 and 2 on outside streams), output
and input as trace events and the caller's bytes, failures the environment answers, the table's
own errors, the end of the process, the configured start, and the main-thread gate.
-/

namespace LLVM2Lean.Tests.IR.Sem.Sys.Ops

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.Harness
open FVM.OS.Linux.X86_64

/-- **A call run to its end**: its later sections (`Sys.resume`), one per step of the main
thread, at most `k` of them. -/
def drive (cfg : SemCfg) : Nat → Sys.Ret → M Sys.Ret
  | k + 1, .next c => do drive cfg k (← (haveI : Who := Who.main; Sys.resume cfg c : M Sys.Ret))
  | _, r => pure r

/-- A pointer word's value when the call reads no pointer. -/
def noPtr : Nat → Val := fun _ => .ptr (.val Ptr.null)

/-- System call `n` with words `args` on the main thread, under configuration `cfg`. -/
def sys (n : Nat) (args : List Nat) (cfg : SemCfg := {}) : M Sys.Ret :=
  haveI : Who := Who.main
  do drive cfg 8 (← Sys.exec cfg noPtr n args)

/-- System call `n` on a stack buffer of `k` bytes holding `bs`; its pointer words name the
buffer; the result, and the buffer's bytes after the call. -/
def onBuf (n : Nat) (bs : List UInt8) (k : Nat) (args : List Nat) (cfg : SemCfg := {}) :
    M (Sys.Ret × List UInt8) :=
  haveI : Who := Who.main
  do
    let p ← LHeap.access Who.main (.alloca k 1 false 0)
    Libc.storeBytes (.val p) (bs ++ List.replicate (k - bs.length) 0)
    let r ← drive cfg 8 (← Sys.exec cfg (fun _ => .ptr (.val p)) n args)
    let (_, after) ← Libc.readArea cfg "test" (.ptr (.val p)) k
    return (r, after)

/-- The environment's answers: the start's fifteen zeros, then `l`. -/
def afterStart (l : List Nat) : Orc := Orc.ofList [] (List.replicate 15 0 ++ l)

/-! ## The answers -/

#guard Sys.answerOf (.output 1 5) 0 [] == .number 5
#guard Sys.answerOf (.output 1 5) 4 [] == .number 3
#guard Sys.answerOf (.input 0 5) 0 [] == .bytes []
#guard Sys.answerOf (.input 0 5) 4 [65, 66, 67] == .bytes [65, 66]
#guard Sys.answerOf (.close 3) 3 [] == .fail ⟨2⟩
#guard Sys.answerOf (.clock 1 7) 5 [] == .time 12
#guard Sys.answerOf (.random 3) 0 [] == .bytes [0, 0, 0]
#guard Sys.answerOf .none 9 [] == .none

/-- Every drawn answer fits its question. -/
example (q : FVM.OS.Ask) (c : Nat) (ns : List Nat) :
    FVM.OS.Answer.fits q (Sys.answerOf q c ns) = true :=
  Sys.answerOf_fits q c ns

/-! ## The start -/

-- The zero oracle's start: process 1, parent 0.
#guard value? (sys SystemCall.getpid []) == some (.done (.value 1))
#guard value? (sys SystemCall.getppid []) == some (.done (.value 0))
-- Drawn once: the first call installs it.
#guard (runAt (sys SystemCall.getpid [])).map (·.2.2.os.started) == some true
#guard value? (do let _ ← sys SystemCall.getpid []; sys SystemCall.getpid [])
    (afterStart (List.replicate 15 7)) == some (.done (.value 1))
#guard value? (sys SystemCall.getpid []) (Orc.ofList [] [0, 0, 0, 41]) == some (.done (.value 42))
-- A configured start: process 42, read from the configuration, not the oracle.
#guard value? (sys SystemCall.getpid [] { osStart := some [0, 0, 0, 41] }) ==
  some (.done (.value 42))

/-! ## Calls on descriptors -/

-- Output on descriptor 1 is the trace's `out 1`, all of it taken at the zero oracle.
#guard (runAt (onBuf SystemCall.write [104, 105] 2 [1, 0, 2])).map (·.1) ==
  some [.out 1 [104, 105]]
#guard (value? (onBuf SystemCall.write [104, 105] 2 [1, 0, 2])).map (·.1) ==
  some (.done (.value 2))
-- The environment takes one byte, or fails the write with error 2.
#guard (value? (onBuf SystemCall.write [104, 105] 2 [1, 0, 2]) (afterStart [2])).map (·.1) ==
  some (.done (.value 1))
#guard (value? (onBuf SystemCall.write [104, 105] 2 [1, 0, 2]) (afterStart [3])).map (·.1) ==
  some (.done (.error ⟨2⟩))
-- Descriptor 0 starts read-only at the zero oracle: a write is `EBADF`.
#guard (value? (onBuf SystemCall.write [104] 1 [0, 0, 1])).map (·.1) ==
  some (.done (.error ⟨ErrorNumber.EBADF⟩))
-- Input on descriptor 0: none at the zero oracle; two bytes copied out and traced.
#guard (value? (onBuf SystemCall.read [] 4 [0, 0, 4])).map (·.1) == some (.done (.value 0))
#guard value? (onBuf SystemCall.read [] 4 [0, 0, 4]) (afterStart [4, 65, 66]) ==
  some (.done (.value 2), [65, 66, 0, 0])
#guard (runAt (onBuf SystemCall.read [] 4 [0, 0, 4]) (afterStart [4, 65, 66])).map (·.1) ==
  some [.inp 0 [65, 66]]
-- No descriptor 5; a stream has no offset.
#guard value? (sys SystemCall.close [5]) == some (.done (.error ⟨ErrorNumber.EBADF⟩))
#guard value? (sys SystemCall.lseek [1, 0, 0]) == some (.done (.error ⟨ErrorNumber.ESPIPE⟩))
-- Closed, descriptor 1 takes no more output.
#guard (value? (do
    let _ ← sys SystemCall.close [1]
    onBuf SystemCall.write [104] 1 [1, 0, 1])).map (·.1) ==
  some (.done (.error ⟨ErrorNumber.EBADF⟩))

/-! ## Other calls, and the gate -/

#guard value? (sys SystemCall.exit_group [3]) == some (.exitGroup 3)
#guard (value? (onBuf SystemCall.clock_gettime [] 16 [Clock.CLOCK_MONOTONIC, 0])).map (·.1) ==
  some (.done (.value 0))
-- A call on a descriptor goes on after its first section, the descriptor's lookup.
#guard match value? (haveI : Who := Who.main; Sys.exec {} noPtr SystemCall.close [1] : M _) with
  | some (.next _) => true
  | _ => false
-- A number outside the table.
#guard isUnsupported (sys 1000 [])
-- Another thread, or a launch's thread, reaches no OS call.
#guard isUnsupported (haveI : Who := Who.ofTid [0]; Sys.exec {} noPtr SystemCall.getpid [] : M _)
#guard isUnsupported
  (haveI : Who := Who.launched .root default; Sys.exec {} noPtr SystemCall.getpid [] : M _)

end LLVM2Lean.Tests.IR.Sem.Sys.Ops
