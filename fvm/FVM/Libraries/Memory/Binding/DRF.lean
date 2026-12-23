import FVM.Libraries.Memory.Binding.DRF.Program
import FVM.Libraries.Memory.Binding.DRF.Binding
import FVM.Libraries.Memory.Binding.DRF.Lock
import FVM.Libraries.Memory.Binding.DRF.LockProg
import FVM.Libraries.Memory.Binding.DRF.LockRule
import FVM.Libraries.Memory.Binding.DRF.LockChain
import FVM.Libraries.Memory.Binding.DRF.LockRv
import FVM.Libraries.Memory.Binding.DRF.FreeRead
import FVM.Libraries.Memory.Binding.DRF.LockErase
import FVM.Libraries.Memory.Binding.DRF.Rule
import FVM.Libraries.Memory.Binding.DRF.GraphJ
import FVM.Libraries.Memory.Binding.DRF.Laws
import FVM.Libraries.Memory.Binding.DRF.Lift
import FVM.Libraries.Memory.Binding.DRF.Rvwmo
import FVM.Libraries.Memory.Binding.DRF.Tso
import FVM.Libraries.Memory.Binding.DRF.Stamped
import FVM.Libraries.Memory.Binding.DRF.Stamped.Graph
import FVM.Libraries.Memory.Binding.DRF.Stamped.Interleave
import FVM.Libraries.Memory.Binding.DRF.Stamped.Accept
import FVM.Libraries.Memory.Binding.DRF.Stamped.Whole
import FVM.Libraries.Memory.Binding.DRF.GraphAny
import FVM.Libraries.Memory.Binding.DRF.Check
import FVM.Libraries.Memory.Binding.DRF.Agreed
import FVM.Libraries.Memory.Binding.DRF.PoOrdered
import FVM.Libraries.Memory.Binding.DRF.PoOrderedLogs

/-!
# The DRF theorems

The DRF-SC theorem for programs whose synchronising accesses are sequentially consistent, with
races defined and under the race rule, and for locks whose words are ordered by happens-before, for
programs and under the race rule, with failed lock attempts and free reads, and for locations
written once by a releasing write and read with acquire (the race rule's theorem in
`FVM.Libraries.Memory.Binding.DRF.Rule`), part of the bindings (`FVM.Memory.Binding.Binding`).

A program says which of its reads may return any value, plain reads at least
(`FVM.Libraries.Memory.Binding.DRF.Receptive`). Over any race measure a language supplies, DRF-SC on
one graph from five laws of the measure (`FVM.Libraries.Memory.Binding.DRF.Laws`), and its lift to
programs over a graph-level theorem and a race witness, of which RC11 under C11's measure, among the
graphs whose synchronising events are SC, is an instance (`FVM.Libraries.Memory.Binding.DRF.Lift`).
For executions judged through time stamps rather than coherence, a read that is not racing reads the
latest write, and DRF-SC holds with exempt locations (`FVM.Libraries.Memory.Binding.DRF.Stamped`).
With every source joint, under the rule for updates that read no write
(`FVM.Libraries.Memory.Binding.UpdNone`), one-graph DRF-SC needs no convexity hypothesis
(`FVM.Libraries.Memory.Binding.DRF.GraphAny`). On a finite graph, races, the fragment and the
convexity of accesses are decided by evaluation (`FVM.Libraries.Memory.Binding.DRF.Check`).
For a program whose conflicting accesses are ordered by program order, under a model that keeps
communication along it, every graph is SC with one source per read
(`FVM.Libraries.Memory.Binding.DRF.PoOrdered`), and DRF-SC holds over a binding's logs
(`FVM.Libraries.Memory.Binding.DRF.PoOrderedLogs`).
-/
