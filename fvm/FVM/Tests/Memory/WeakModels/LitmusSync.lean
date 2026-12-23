import FVM.Tests.Memory.WeakModels.LitmusSync.ReleaseSequences0
import FVM.Tests.Memory.WeakModels.LitmusSync.ReleaseSequences1
import FVM.Tests.Memory.WeakModels.LitmusSync.ThreadCreation0
import FVM.Tests.Memory.WeakModels.LitmusSync.ThreadCreation1
import FVM.Tests.Memory.WeakModels.LitmusSync.ThreadCreation2
import FVM.Tests.Memory.WeakModels.LitmusSync.SourcelessReads0
import FVM.Tests.Memory.WeakModels.LitmusSync.SourcelessReads1
import FVM.Tests.Memory.WeakModels.LitmusSync.Mutants

/-!
# The litmus suite, continued: release sequences, thread creation and joins, sourceless reads

Sources and conventions as in `FVM.Tests.Memory.WeakModels.Litmus`. The tests across thread creation
and joins have no Dat3M run (its litmus format has no thread creation); their verdicts are derived
by hand, as in `FVM.Tests.Memory.WeakModels.LitmusCo`. `Mutants` checks that the suite tells RC11
from its mutants.

Its parts: `ReleaseSequences0`–`1`, `ThreadCreation0`–`2` (with SC accesses and no-thin-air across
thread creation and joins in `1` and `2`), `SourcelessReads0`–`1`, `Mutants`.

**Credits.** The verdicts derived by hand read the memory model of the C++ standard, working draft
N5054 (the `cplusplus/draft` repository at `n5054`): the creation of a thread synchronises with its
start, and its completion with the return of its join (docs: credits, "Weak memory models").
-/
