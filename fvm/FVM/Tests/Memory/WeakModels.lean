import FVM.Tests.Memory.WeakModels.Support
import FVM.Tests.Memory.WeakModels.C11Ord
import FVM.Tests.Memory.WeakModels.RC11
import FVM.Tests.Memory.WeakModels.Coh
import FVM.Tests.Memory.WeakModels.CohFrag
import FVM.Tests.Memory.WeakModels.Infinite
import FVM.Tests.Memory.WeakModels.Sink
import FVM.Tests.Memory.WeakModels.Barrier
import FVM.Tests.Memory.WeakModels.RvwmoSupport
import FVM.Tests.Memory.WeakModels.Rvwmo
import FVM.Tests.Memory.WeakModels.RvwmoLitmus
import FVM.Tests.Memory.WeakModels.Tso
import FVM.Tests.Memory.WeakModels.LitmusBase
import FVM.Tests.Memory.WeakModels.Litmus
import FVM.Tests.Memory.WeakModels.LitmusCo
import FVM.Tests.Memory.WeakModels.LitmusSync
import FVM.Tests.Memory.WeakModels.Extension.RC11
import FVM.Tests.Memory.WeakModels.Extension.Update
import FVM.Tests.Memory.WeakModels.Extension.Group
import FVM.Tests.Memory.WeakModels.Extension.JointUpd

/-!
# Tests of `Memory.WeakModels`

One module per library module (`FVM.Libraries.Memory.WeakModels.X` is tested in
`FVM.Tests.Memory.WeakModels.X`), over the `Concurrency.Model` tests' modes, graphs and litmus
verdicts (`FVM.Tests.Concurrency.Model.Support`, `FVM.Tests.Concurrency.Model.Check`) and its
decision procedure (`FVM.Libraries.Concurrency.Model.Check`), with
`Support` the models at the tests' labels. `Litmus`, `LitmusCo` and `LitmusSync` run the litmus
suite on every model by hand, and `RvwmoLitmus` the rest of RVWMO's litmus suite. Their proofs are
kernel decisions, which run one after another within a module, so these modules, with `Rvwmo` and
`LitmusBase`, import parts named by their group of tests. The parts import support modules
(`Support`, `RvwmoSupport`, the parts of `LitmusBase`) rather than one another, but for
`LitmusSync.Mutants` and `Rvwmo.ModeMap`, so that they build side by side. `Support` also holds what
the three litmus modules share, `LitmusBase` the three tests whose verdicts the mutants of
`LitmusSync` reuse, and `RvwmoSupport` the modes, threads and litmus shapes of `Rvwmo` and
`RvwmoLitmus`. Everything is in the namespace `FVM.Tests.Memory.WeakModels`. The generated litmus
suites, against two independent tools, are an experiment: the library's validation,
`FVM.Validations.Memory.WeakModels`.
-/
