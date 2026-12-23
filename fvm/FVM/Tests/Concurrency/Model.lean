import FVM.Tests.Concurrency.Model.Check
import FVM.Tests.Concurrency.Model.Litmus
import FVM.Tests.Concurrency.Model.Support
import FVM.Tests.Concurrency.Model.Modes
import FVM.Tests.Concurrency.Model.Cat
import FVM.Tests.Concurrency.Model.Split
import FVM.Tests.Concurrency.Model.SC
import FVM.Tests.Concurrency.Model.Infinite
import FVM.Tests.Concurrency.Model.Init
import FVM.Tests.Concurrency.Model.Sink
import FVM.Tests.Concurrency.Model.NoTear
import FVM.Tests.Concurrency.Model.Lift
import FVM.Tests.Concurrency.Model.Extension
import FVM.Tests.Concurrency.Model.Barrier
import FVM.Tests.Concurrency.Model.Kinds
import FVM.Tests.Concurrency.Model.Coherent
import FVM.Tests.Concurrency.Model.Scope
import FVM.Tests.Concurrency.Graph

/-!
# Tests of `FVM.Libraries.Concurrency.Model`

`Check` and `Litmus` test the decision procedure for cat models on finite graphs and for litmus
verdicts (the checkers and verdicts are the library's, `FVM.Concurrency.Check`, which the tests
open); `Support` the modes and graphs the tests share, and
verdicts from the checker (`allowed`, `forbidden`); one file per module of `Model`; `Extension`
the tests of the extension lemmas. The models beyond SC and the litmus suite are tested with the
weak memory models library. As the library's root `FVM.Libraries.Concurrency.Model` imports the
library `Concurrency.Graph`, this umbrella also imports the graphs' tests,
`FVM.Tests.Concurrency.Graph`.
-/
