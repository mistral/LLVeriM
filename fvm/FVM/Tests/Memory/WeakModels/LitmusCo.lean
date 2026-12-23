import FVM.Tests.Memory.WeakModels.LitmusCo.Iriw0
import FVM.Tests.Memory.WeakModels.LitmusCo.Iriw1
import FVM.Tests.Memory.WeakModels.LitmusCo.ScOrder0
import FVM.Tests.Memory.WeakModels.LitmusCo.ScOrder1
import FVM.Tests.Memory.WeakModels.LitmusCo.Coherence
import FVM.Tests.Memory.WeakModels.LitmusCo.WriteToReadCausality

/-!
# The litmus suite, continued: IRIW, the SC order, coherence, write-to-read causality

Sources and conventions as in `FVM.Tests.Memory.WeakModels.Litmus`. `iriwF`, `scbPol` and `uFuture`
have no Dat3M run among the suite's tests; their verdicts are derived by hand, and each is the test
that tells RC11 from one of its mutants (`FVM.Tests.Memory.WeakModels.LitmusSync.Mutants`). The
three are defined in `FVM.Tests.Memory.WeakModels.LitmusBase`, with their verdicts under the
coherence-only model and RC11, which the mutants reuse.

Its parts: `Iriw0`–`1`, `ScOrder0`–`1`, `Coherence`, `WriteToReadCausality`.

**Credits.** The verdicts derived by hand read the memory model of the C++ standard, working draft
N5054 (the `cplusplus/draft` repository at `n5054`): its single total order `S` on the sequentially
consistent operations, with its cases for fences; strongly happens before; and the read of an atomic
read-modify-write, which reads the value last before its own write in the modification order (docs:
credits, "Weak memory models").
-/
