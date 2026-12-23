import FVM.Libraries.Memory.Binding.RaceRule
import FVM.Libraries.Memory.Binding.Basic
import FVM.Libraries.Memory.Binding.Pool
import FVM.Libraries.Memory.Binding.Check
import FVM.Libraries.Memory.Binding.Behave
import FVM.Libraries.Memory.Binding.Reorder
import FVM.Libraries.Memory.Binding.ArbMoves
import FVM.Libraries.Memory.Binding.Whole
import FVM.Libraries.Memory.Binding.RaceVal
import FVM.Libraries.Memory.Binding.UpdNone
import FVM.Libraries.Memory.Binding.Bridge
import FVM.Libraries.Memory.Binding.GroupBridge
import FVM.Libraries.Memory.Binding.BarShape
import FVM.Libraries.Memory.Binding.RunPo
import FVM.Libraries.Memory.Binding.BarAcyclic
import FVM.Libraries.Memory.Binding.Liveness
import FVM.Libraries.Memory.Binding.Sim
import FVM.Libraries.Memory.Binding.Safe
import FVM.Libraries.Memory.Binding.Chain
import FVM.Libraries.Memory.Binding.Transfer
import FVM.Libraries.Memory.Binding.Post
import FVM.Libraries.Memory.Binding.Judged
import FVM.Libraries.Memory.Binding.CohFrag
import FVM.Libraries.Memory.Binding.PlainRaces
import FVM.Libraries.Memory.Binding.LogicRace
import FVM.Libraries.Memory.Binding.LogicRaceSync
import FVM.Libraries.Memory.Binding.LogicRaceK
import FVM.Libraries.Memory.Binding.LogicRaceHold
import FVM.Libraries.Memory.Binding.LogicRaceAt
import FVM.Libraries.Memory.Binding.SyncHold
import FVM.Libraries.Memory.Binding.LogicRacePo
import FVM.Libraries.Memory.Binding.LogSteps
import FVM.Libraries.Memory.Binding.DRF
import FVM.Libraries.Memory.Binding.Bytes
import FVM.Libraries.Memory.Binding.Request

/-!
# Bindings

What a race does, a binding's race rule (`RaceRule`: the order races are measured with, which
accesses act together, what a racing read reads and the error a race ends the run in; no races,
`RaceRule.none`; the model under a rule; errors from a model's raised flags), in `RaceRule`; what
ties a consistency model to a language instance, the judgement of its runs through the pool
graph, and its obligations (`Basic`); the consistency of a run's graph decided through the lists of
its reads-from and coherence pairs, and racing reads and the sources of updates decided on graphs
and logs (`Check`); what a binding asks of its model, extensibility by a
sink and the latest write seen on one thread, is in `Model.Extension` (SC, RC11 and coherence-only
meet it);
programs over requests run by the pool over a binding's guessing memory (`Pool`), whose runs with a
`ub` fault are closed under common-thread re-orderings when the guessing state is trivial
(`Reorder`); the whole-run judgement, with arbitrary continuation and the obligations without
truncation-exactness (`Whole`); a program's behaviours under a binding, with its faults, races and
raised flags (`Behave`); rules of C11's shape and the race rule that gives a racing read the
instance's value (poison, for an instance with it), on whole runs, races measured with RC11's
happens-before, with their bridge to the race notion of DRF-SC (`RaceVal`); under update atomicity
with every source joint, the rule for an update that reads no write and does not race: no other
write to its location happens before it once it reads its coherence-immediate predecessor, judged on
whole runs and not closed under prefixes (`UpdNone`); the bridge from the whole-run judgement
to the in-order one for truncation-exact models, for logs whose labelled entries about a common
thread are in program order (`Bridge`), over whole steps with one update group each when the graph
is acyclic up to the groups (`GroupBridge`); when the log order that the bridge for runs with
barriers keeps has no cycle with program order and reads-from (`BarAcyclic`); from a proof in the
pool's logic to DRF-SC, through
runs that realize the SC graphs in SC order (`Sim`); block liveness judged on the graph, address
reuse checked on every prefix of a run through a liveness view of labels and a rule that names the
managed blocks and judges their reuse, both the instance's (`Liveness`); the safety judgement
(`Safe`: no UB reported letter-first, the events of the faulting moves judged optionally, and no
error a run's graph raises of a kind not allowed) and its
transfer from another program by a simulation, and the chain from a proof of a sequential program to
it, its links named hypotheses (`Chain`); DRF-SC carried along a compilation mapping from a model
that has it to one that does not, with the mapping's soundness obligations (`Transfer`); the same links carrying what the
sequential program's runs that end satisfy to the consistent runs that end (`Post`); a judged
run's graph with the pool graph's program order and causal edges, acyclic together (`Judged`); where coherence-only and RC11 agree under the race rule
(`CohFrag`), and on every log with no `po ∪ rf` cycle whose racing reads are plain reads with no
sequentially consistent fence happening before them, when the joint reading classifies updates alike
(`PlainRaces`, Theorem B). A proof in the pool's logic gives race freedom: no two threads about to
make conflicting accesses (`PSpec.race_free`); under the guard discipline (`PSpec.Guarded`), no race
in the run's graph for RC11's or SC's happens-before (`PSpec.race_free_graph`, `LogicRace`), which
gives the hypothesis of DRF-SC for the SC graphs the runs realize (`Sim`); and at a component that
holds resources, whose held resource splits into holders (`HoldSplit`), with the run-level order's
barrier and rendezvous edges (`RunHBS`), the same
(`PSpec.race_free_graph_modesK`, `PSpec.scRaceFreeA_modesK`; `LogicRaceSync`, `LogicRaceK`,
`LogicRaceHold`, `LogicRaceAt`); at the barriers' and rendezvous' component, through its holders
(`syncHoldSplitAll`, `SyncPSpec.race_free_graph_modes'`, `SyncPSpec.scRaceFreeA_modes'`; `SyncHold`); and, for a
program whose steps make no atomic access to a cell, race freedom by program order, the hypothesis
of DRF-SC by program order (`SyncPSpec.poOrdered_graph`, `SyncPSpec.scPoOrdered`,
`SyncPSpec.drfSc_of_shape`; `LogicRacePo`). A program whose memory keeps no record of its accesses logs them step by step
(`Prog.withLog`: the memory with a log beside it, `WithLog`; each step's accesses appended as a
function of the thread, control, memories and result gives them), its proof carried over
(`PSpec.withLog`, `PInv.withLog_init`), the race conditions read on its steps (`Prog.withLog_step`,
`PrePart.of_withLog`, `nxA_withLog_iff`; `LogSteps`). Arbitrary continuation with no arbitrary move
is letter-first (`noArbMoveUB_iff`), and what arbitrary continuation reports beyond letter-first
needs an arbitrary move (`arb_extra_needs_move`; `ArbMoves`). The DRF theorems are `DRF`. The
binding of the models to an instance whose accesses read and write memory byte by byte, generic in
its modes, blocks and bytes, is `Bytes`. A binding over generic requests (reads, writes, updates,
fences with a bookkeeping write), generic in locations, values and modes, lawful on whole runs for
every split model fit for the labels a language admits (`SplitModel.FitWOn`), is `Request`. Toy languages bound to SC and to RC11 (both release
sequences), lawful on many threads, and to coherence-only, lawful under the whole-run judgement with
load buffering as a behaviour, are tests: one toy language generic over its modes and model
(`FVM.Tests.Memory.Binding.ToyLang`), bound to each (`FVM.Tests.Memory.Binding.Toy`,
`FVM.Tests.Memory.Binding.RC11`, `FVM.Tests.Memory.Binding.Coh`).

Everything is in the namespace `FVM.Memory.Binding`, except the declarations that extend a type of
the Concurrency libraries or of the core and are called with dot notation, which keep that
type's namespace (`FVM.Concurrency.Graph.RaceValOk`, `FVM.Concurrency.PSpec.race_free`)
(docs: bindings, "Reference").
-/
