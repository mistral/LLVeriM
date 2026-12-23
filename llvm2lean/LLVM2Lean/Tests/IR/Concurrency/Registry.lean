import LLVM2Lean.Tests.IR.Concurrency.Registry.Ops
import LLVM2Lean.Tests.IR.Concurrency.Registry.Hooks
import LLVM2Lean.Tests.IR.Concurrency.Registry.Run
import LLVM2Lean.Tests.IR.Concurrency.Registry.Hb
import LLVM2Lean.Tests.IR.Concurrency.Registry.LogRun
import LLVM2Lean.Tests.IR.Concurrency.Registry.OwnAlloca

/-!
# Tests of the registry of live rooted activations in the checks

(docs: threads and GPU launches, "Activations across threads")

`Registry/Hooks.lean`: the hooks of the heap with the registry (`WithReg`,
`IR/Concurrency/WithReg.lean`) in the effect, free, frame-pop and environment checks.
`Registry/Run.lean`: the thread program over it (`tstepR`): a thread's end drops its entries, a run
without roots is the run without the registry. `Registry/Hb.lean`: the call's bounds in
happens-before (`Reg.hb`), at LangRef's verdicts.
`Registry/LogRun.lean`: the same over the logging heap, whose log the race judgement reads.
`Registry/OwnAlloca.lean`: `memory(...)`'s exemption at the heaps the threads share covers the
running thread's `alloca`s, not another thread's made during the call.
`Registry/Ops.lean`: the registry's pure operations.
-/
