import FVM.Tests.Memory.WeakModels.LitmusBase.Iriw
import FVM.Tests.Memory.WeakModels.LitmusBase.ScOrder
import FVM.Tests.Memory.WeakModels.LitmusBase.Coherence

/-!
# The litmus suite: the tests the mutants reuse

`iriwF`, `scbPol` and `uFuture`, with their verdicts under the coherence-only model and RC11. Each
is the test that tells RC11 from one of its mutants, and
`FVM.Tests.Memory.WeakModels.LitmusSync.Mutants` reuses these verdicts; their verdicts under the
other models are in `FVM.Tests.Memory.WeakModels.LitmusCo`. One part per test: `Iriw`, `ScOrder`,
`Coherence`. Sources and conventions as in `FVM.Tests.Memory.WeakModels.Litmus`. None of the three
has a Dat3M run among the suite's tests; their verdicts are derived by hand.

**Credits.** The verdicts derived by hand read the memory model of the C++ standard, working draft
N5054 (the `cplusplus/draft` repository at `n5054`): its single total order `S` on the sequentially
consistent operations, with its cases for fences; strongly happens before; and the read of an atomic
read-modify-write, which reads the value last before its own write in the modification order (docs:
credits, "Weak memory models").
-/
