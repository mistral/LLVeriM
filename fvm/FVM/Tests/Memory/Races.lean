import FVM.Tests.Memory.Races.Hb
import FVM.Tests.Memory.Races.Clock
import FVM.Tests.Memory.Races.HbModel
import FVM.Tests.Memory.Races.HbEveryRun

/-!
# Tests of `Memory.Races`

One module per library module (`FVM.Libraries.Memory.Races.X` is tested in
`FVM.Tests.Memory.Races.X`), and `FVM.Tests.Memory.Races.HbModel`, which checks the clock pass
against RC11's happens-before on a family of small runs, over the `Concurrency.Model` tests' modes
(`FVM.Tests.Concurrency.Model.Support`), and `FVM.Tests.Memory.Races.HbEveryRun`, which runs the
pass over every interleaving of a pool program where a drop meets a named count. Everything is in
the namespace `FVM.Tests.Memory.Races`.
-/
