import LLVM2Lean.IR.CallKept.Defs
import LLVM2Lean.IR.CallKept.Main
import LLVM2Lean.IR.CallKept.Mem
import LLVM2Lean.IR.CallKept.Keeps
import LLVM2Lean.IR.CallKept.Tail
import LLVM2Lean.IR.CallKept.Ops
import LLVM2Lean.IR.CallKept.Float
import LLVM2Lean.IR.CallKept.Attrs
import LLVM2Lean.IR.CallKept.Init
import LLVM2Lean.IR.CallKept.Resume
import LLVM2Lean.IR.CallKept.Inst
import LLVM2Lean.IR.CallKept.Intrinsic
import LLVM2Lean.IR.CallKept.Step
import LLVM2Lean.IR.CallKept.Libc
import LLVM2Lean.IR.CallKept.EnvAct
import LLVM2Lean.IR.CallKept.EnvStep
import LLVM2Lean.IR.CallKept.Steps
import LLVM2Lean.IR.CallKept.Logic
import LLVM2Lean.IR.CallKept.Owned
import LLVM2Lean.IR.CallKept.Layer
import LLVM2Lean.IR.CallKept.Heap
import LLVM2Lean.IR.CallKept.Local
import LLVM2Lean.IR.CallKept.WfInst
import LLVM2Lean.IR.CallKept.WfIntrinsic
import LLVM2Lean.IR.CallKept.WfStep
import LLVM2Lean.IR.CallKept.WfCall

/-!
# What a whole call keeps of the memory's global part

A call gives back the frames, `used` and the visible blocks it started with, and moves the rest of
the global part within `GRel` (`MemInst.CallKept`), so the access guard `AccessOK` and `alloca`'s
guard `frames ≠ []`, which `GRel` alone does not keep, hold after a call if they held before it.
Proved once for the semantics, by a frame invariant whose ghost is the global part at the call's
start (`FrameInvLink`, `FVM/Core/Machine/InvariantLink.lean`), from five primitive obligations
(`KeepSteps`), all proved (`keepSteps`). In the local triple through `stL`, a fact these keep
crosses a framed call (`Module.call_rule`).

| module | content |
|---|---|
| `Defs` | `CallKept` and its stability lemmas (`accessOK`, `frames_ne_nil`); the frame assertions `FnKept`, `SuspKept`, `FrameA`, `Link`, `StepA`, `ResumeA`, and their composition with a callee's `CallKept`; `grel_across_call` (`freeCopy`'s guard across a call) |
| `Main` | `KT` (every outcome allowed); the obligations `KeepSteps`; `keepInv`; `Module.call_kept_of`, `Module.runM_call_kept_of`, `Module.call_accessOK_of`, `Module.call_frames_ne_nil_of` (given `KeepSteps`) |
| `Mem` | the memory functions that keep `CallKept`: bytes, liveness and escape, fresh blocks, the environment's escape and havoc (`callKept_envCall`), a global's initialiser (`callKept_initGlobal`); the steps that move the innermost frame, on `FnKept` (`fnKept_pushFrameB`, `callKept_popFrame`, `fnKept_charge`, `fnKept_alloca`, `fnKept_stacksave`, `fnKept_stackrestore`); `OwnedLt` (every frame-owned block exists, a clause of `Mem.Wf`: `ownedLt_of_wf`, `OwnedLt.callKept`) |
| `Keeps` | `KT`'s state rules (through Sound's `ST` where no throw is involved) and combinators (`KT.and`, `KT.map_same`); `Keeps x` (a computation keeps `CallKept`), its rules, the primitives and the `ck_keeps` tactic; `KeepsR` (with a fact about the result); `KeepsSince`, `KeepsFrom` (a memory installed wholesale) |
| `Tail` | a `tail` call's hide (`suspKept_hideFrame`) and reveal (`fnKept_hideFrame_reveal`), a memory intrinsic between them (`fnKept_hidden_bind`, `fnKept_hidden_run`) |
| `Ops` | values, constants, operands, jumps (`kt_takeJump`), attribute lookups, a call's callee, the value operations of instructions keep `CallKept` |
| `Attrs` | boundary checks, the arguments of a call and of a built-in, `byval` copies, the ends of arguments and parameters, call results |
| `Init` | the `init` obligation (`init_kept`) |
| `Resume` | the `envResume` and `fnResume` obligations (`envResume_kept`, `fnResume_kept`) |
| `Inst` | a non-call, non-`alloca` instruction and its effect check (`inst_exec_keeps`, `checkInstEffect_keeps`) |
| `Intrinsic` | an intrinsic keeps a running frame's assertion (`intrinsic_fnKept`); a memory intrinsic keeps `CallKept` (`intrinsic_keeps_of_mem`) |
| `Step` | the `fnStep` obligation (`fnStep_kept`): `alloca` (`fnKept_allocaStep`), `beginCall` (`fnKept_beginCall`), a call's suspension, the terminators (`kt_leave`); `freeCopy`'s guard at its sites (`kt_fnStep_copies`, `argAtExit_freeCopy_eq`) |
| `Libc` | the built-in C library keeps `CallKept`: `libc_prelude_keeps`, `libc_exec_keeps`, `withLimits_keeps` |
| `EnvAct` | the environment's action keeps `CallKept` and returns an environment frame's result (`keepsR_envFrameStep`): its checks, its memory effect, fresh environment blocks |
| `EnvStep` | the `envStep` obligation (`envStep_kept`): exit processing, the built-ins, the C++ runtime |
| `Steps` | the obligations together (`keepSteps`), so every call keeps `CallKept` with no hypothesis (`Module.call_kept`, `Module.call_accessOK`, `Module.call_frames_ne_nil`); a call of a function or a declaration as its caller sees it, a `tail` call's hide and reveal included (`callInst_kept`; an intrinsic call is not covered); `freeCopy` at the call's end through the layer, given `OwnedLt` at the call instruction's start (`callInst_freeCopy`, `fnResume_eq_layer`; `Owned` gives `OwnedLt` at every configuration of the reference run) |
| `Logic` | the call rule of the local triple through `stL`: a `CallKept`-stable fact (`CallStable`) crosses a framed call (`Module.call_rule`, `Module.call_rule_accessOK`, `Module.call_rule_frames_ne_nil`) |
| `Owned` | every step keeps `OwnedLt` (every frame-owned block exists): a frame invariant (`ownedInv`, `Module.call_ownedLt`) and a machine invariant (`runM_ownedLt`, `machine_reach_ownedLt`); the reference run, from the empty memory through module initialisation, is in `OwnedLt` at every configuration it reaches (`runAt_reach_ownedLt`), so `freeCopy`'s guard holds at every call instruction of it with no hypothesis (`runAt_callInst_freeCopy`), and at every call instruction of a machine run from a configuration in `OwnedLt` (`machine_callInst_freeCopy`) |
| `Layer` | the layer semantics `semL` (`sem` with `fnResume` replaced by `fnResumeL`): from `OwnedLt`, a call and the whole-program run are run for run `semL`'s (`Module.call_eq_layer`, `Module.run_eq_layer`), and the reference run equals `runL`'s with no hypothesis (`runAt_eq_layer`); three order lemmas on runs, proposed for the core |
| `Heap` | over the heap and the thread's stack (docs: what LLVM2Lean takes from FVM, "A stack per thread beside the shared part"): `CallKept` is `CallKeptH` of the split (`callKept_iff`); the call rule through `heapL` (`Module.call_rule_heap`, `Module.call_rule_heap_accessOK`, `Module.call_rule_heap_frames_ne_nil`) |

-/
