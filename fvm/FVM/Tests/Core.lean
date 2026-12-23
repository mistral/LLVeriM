import FVM.Tests.Core.IterMorph
import FVM.Tests.Core.Iteration
import FVM.Tests.Core.Logic
import FVM.Tests.Core.Machine
import FVM.Tests.Core.Trace
import FVM.Tests.Core.Effects
import FVM.Tests.Core.Choice
import FVM.Tests.Core.Memory

/-!
# Tests of FVM

One module per library module by default: `FVM.Tests.Core.X` tests `FVM.Core.X` with executable
checks (`#guard`) and `example`s that instantiate its theorems. A module whose definitions and
theorems another test module already exercises has none of its own: `FVM.Tests.Core.Iteration.Laws`
covers `FVM.Core.Order` and `FVM.Core.Iter`, and a module split out of another is tested with it. A
test imports only its layer and lower layers (`scripts/layers.py`).
-/
