import FVM.Tests.Memory.Binding.CohRC11.Basic
import FVM.Tests.Memory.Binding.CohRC11.B1
import FVM.Tests.Memory.Binding.CohRC11.B1Enum
import FVM.Tests.Memory.Binding.CohRC11.B1Keys
import FVM.Tests.Memory.Binding.CohRC11.CE1D
import FVM.Tests.Memory.Binding.CohRC11.RmwSa
import FVM.Tests.Memory.Binding.CohRC11.ALit

/-!
# Where coherence-only and RC11 part under the race rule, at the graph level

The race rule judges a log through a revaluation of its racing reads (`Graph.RaceValOk`), and the
rule over RC11 accepts a log exactly when the rule over coherence-only accepts it through an
acyclic revaluation (`Binding.raceVal_wcons_iff_acyclic`, `FVM.Libraries.Memory.Binding.CohFrag`).
These tests pin the graphs on which the two part, through updates read in two parts (`Coh.catJ`,
`RC11.catJ`), in the harness of `FVM.Tests.Memory.WeakModels.Extension.JointUpd` (`cohJ`,
`rcJ`, `cohA1`, `rcA1`, `not_cons_of_check`). Each judges graphs (`Cat.cons`), not the race rule:
the revaluations are written out, and sourceless reads are judged with `.anyValue`. One module per
graph family, so that one slow encoding does not hide the others' results; `B1Enum` and `B1Keys`
import parts, one per source of the racing update `u_x`:

* `B1`, `B1Enum`, `B1Keys`: **CE-B1**, a program whose UB coherence-only reaches and no RC11 run
  does, though every atomic write releases and every atomic read acquires (`Graph.RelAcq`): the
  rules over the two differ on what a program reports, not only on its logs. These modules check the
  graphs; the step from the program's runs to them is a paper argument
  (`FVM.Tests.Memory.Binding.CohRC11.B1`'s claim).
* `CE1D`: **CE-1**, two failing trylocks through two lock words, coherence-only accepts and RC11
  rejects, with `RelAcq` failing (a failing trylock's read is monotonic); **CE-D1**, **CE-D2**,
  load buffering through acquire-only and release-only updates.
* `RmwSa`: **`GRmwSa`**, `GRmwS` (`FVM.Tests.Memory.WeakModels.Extension.JointUpd`) with every
  location accessed atomically, at the byte modes of a byte-addressed language: coherence-only
  accepts only the cyclic revaluation.
* `ALit`: `GRmwL`, plain racing loads, where an acyclic revaluation exists; `GSBf0`, `GSBf1`, a
  `seq_cst` fence before each racing read.
-/
