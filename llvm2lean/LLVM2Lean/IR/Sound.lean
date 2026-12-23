import LLVM2Lean.IR.Sound.Logic
import LLVM2Lean.IR.Sound.Invariant
import LLVM2Lean.IR.Sound.Gaps
import LLVM2Lean.IR.Sound.Value
import LLVM2Lean.IR.Sound.Mem
import LLVM2Lean.IR.Sound.Frame
import LLVM2Lean.IR.Sound.Operand
import LLVM2Lean.IR.Sound.Call
import LLVM2Lean.IR.Sound.Init
import LLVM2Lean.IR.Sound.Jump
import LLVM2Lean.IR.Sound.Callee
import LLVM2Lean.IR.Sound.BeginCall
import LLVM2Lean.IR.Sound.Step
import LLVM2Lean.IR.Sound.Resume
import LLVM2Lean.IR.Sound.Env
import LLVM2Lean.IR.Sound.Ops
import LLVM2Lean.IR.Sound.Float
import LLVM2Lean.IR.Sound.Atomic
import LLVM2Lean.IR.Sound.Inst
import LLVM2Lean.IR.Sound.Const
import LLVM2Lean.IR.Sound.Intrinsic
import LLVM2Lean.IR.Sound.Eh
import LLVM2Lean.IR.Sound.EnvStep
import LLVM2Lean.IR.Sound.EhExec
import LLVM2Lean.IR.Sound.Main
import LLVM2Lean.IR.Sound.Run

/-!
# Checker soundness, dynamic half

(docs: reading a module, "The checker is sound"; limits, "The trusted base")

A module the checker accepts (`Module.wf`) never reaches an `illFormed` outcome, under two
hypotheses on the environment (`LibcExecOk`, `EnvActOk`), proved for a module without declarations
(`*.of_decls_empty`); `LibcExecOk` is false for a module that declares a built-in that can set
`errno`, since the invariant leaves `errno`'s address free:

* a call (`Sound/Main.lean`): `Module.call_noIll`, the frame-invariant contract of a call from a
  state satisfying `Inv`, and `Module.call_not_illFormed`, at every oracle, on the big step and on
  the machine from the empty stack;
* the whole-program run (`Sound/Run.lean`): `ST.initModule` (initialisation establishes `Inv m 0`),
  `ST.runM_rootStack` (the machine above the start frame, including the exit handlers run after
  the entry function returns), `ST.runModule` and `Module.run_not_illFormed` (the reference run
  `runAt` at every oracle).

| module | content |
|---|---|
| `Logic` | the state logic `ST`: triples with exception postcondition `noIll` |
| `Invariant`, `Frame` | `St.Ok`, `Inv`, `FrameOk`, `Susp`, `Pre`, `Post` |
| `Gaps` | facts the checker implies, read by the step lemmas (`derefOnPtrs_func`, `gepSigned_block`, …) |
| `Value`, `Ops`, `Mem` | typed values; value operations; memory operations (`NoIll`, frame depth) |
| `Operand`, `Const` | operands and constants (`constOk`; `ConstInv`, the assertions constants keep) |
| `Call`, `BeginCall`, `Callee` | boundary attributes, arguments, results, callees, `beginCall` |
| `Init`, `Jump`, `Step`, `Resume` | `init`/`initFn`, `takeJump`/`leave`, `fnStep`, `fnResume` |
| `Inst`, `Intrinsic`, `Eh` | the plain instructions (`instOk`), intrinsics (`intrinsicOk`), C++ payload checks (`ehOk`) |
| `Env`, `EnvStep` | `EnvFrame.resume`; `envStep` from the leaves `LibcExecOk`, `EhExecOk`, `EnvActOk`; exit processing (`ST.exitStep_of`) |
| `EhExec` | the C++ runtime functions (`ehExecOk`) |
| `Main` | the `FrameInv` instance and the call theorems |
| `Run` | module initialisation, the start frame, the whole-program theorems |
-/
