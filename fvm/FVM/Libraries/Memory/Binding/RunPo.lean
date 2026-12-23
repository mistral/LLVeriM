import FVM.Libraries.Memory.Binding.GroupBridge
import FVM.Libraries.Concurrency.Pool.Shape
import FVM.Libraries.Concurrency.Pool.Shape.Barrier
import FVM.Libraries.Concurrency.Pool.Reinterleave
import FVM.Libraries.Concurrency.Pool.Facets.Blind
import FVM.Libraries.Concurrency.Pool.Facets.Keyed
import FVM.Libraries.Memory.Binding.BarShape
import FVM.Libraries.Memory.Binding.Reorder
import FVM.Libraries.Memory.Binding.Liveness

/-!
# The program order of a run's graph between events about a common thread

The bridge (`FVM.Libraries.Memory.Binding.Bridge`) asks of a log that its labelled entries about a
common thread be in the graph's program order (`CommonPo`) and its unlabelled entries be about their
own thread only (`UnlabOwn`). This module reads both off the shape of the pool's logs
(`FVM.Libraries.Concurrency.Pool.Shape`: every event is what the log before it allows).

**The unlabelled entries.** The graph of a pool run labels every event that names another thread or
an object, a barrier or a rendezvous, but a barrier's creation, a barrier fault, a test that found
its phase open, a free, a rendezvous's creation, a quit and a failed join for another join of its
thread pending (`PoolEv.labVia`): a spawn and an arrival of either kind, a leave, a drop, a join, a
detach, the other failed joins or detaches, a meeting's arrival and leave (labelled as a
barrier's), and a test that found its phase completed (labelled as the leave of that phase). So the
unlabelled entries of a log with the pool's shape, none of the first six and no global event are a
thread's unobservable events and its self-joins, about itself only (`unlabOwn_of_labBar`,
`unlabOwn_of_shape`). A global event, which reads every thread (`PoolEv.global`), is a fault, so it
ends a run that ends at its first fault (`global_last`): the bridges keep it last and ask
`UnlabOwn` of the log before it (`prefixReachable_whole_dep_last`,
`prefixReachable_wholeB_dep_last`, `stopMoves_commonPo_of`). A creation is about its object too,
so a log that creates a barrier or a rendezvous has no `UnlabOwn`; the creations of a run are fresh
instead (`FreshUnlab`, `stopMoves_freshUnlab`), which the bridges for such runs ask in place of
`UnlabOwn`, with the log order across each creation kept (section *Barriers created in the log*).
A quit is about its rendezvous and is no creation: those bridges ask the run to quit none
(`NoQuit`); likewise a test that found its phase open and a free, about their barrier
(`NoOpenTest`, `NoFree`).

**The pairs the graph orders.** Two labelled entries about a common thread `t` are in program order
when the graph orders their kinds (`commonPoNK_of_shape`): within a thread by its order; a
synchronising `spawn t` before `t`'s events and before a `join t`, and `t`'s events before a
`join t` (thread creation and join). The shape rules out the other orders of such pairs: an event of
`t` after a `join t` or before its `spawn t`, two `spawn t`, two `join t`. A barrier or rendezvous
event beside an entry that is not one is about its own thread only, when no entry of the log is the
object's own and no other event names it (`BarApart`), and is then ordered as that thread's events
are.

**The pairs it need not order.** Some events order nothing across threads, and the graph gives them
no edge of their own (`Lab.poEdge`): a spawn that orders nothing, with no edge to the child's
events, and a detach, with no edge to the events of the thread it detaches, before or after it in
the log; other edges may still order them with those events, through other events. A failed join or
detach of `t` has an edge of its own only to the creation or from the join it fails against
(`Lab.early`, `Lab.rejoin`), so none when that creation orders nothing or when the failure follows a
detach; and two failed joins of `t` for one reason by two threads have no edge between them. Two
barrier events of one barrier need not be ordered either: no edge joins two arrivals at a phase. A
common-thread re-ordering (`SameCommon`) keeps the common-thread order, every pair of events about a
common thread in log order, so `CommonPo` can fail for a log that pairs such an event with a
labelled event about the thread or barrier it names (`FVM.Tests.Memory.Binding.RunPo`,
`not_commonPo_logAg`, `not_commonPo_logDt`, `not_commonPo_logA`).

**The bridges that ask `CommonPo`** therefore ask for a log with none of these pairs
(`commonPo_of_shape`): no barrier event (`NoBar`), no detach and no failed join of a detached thread
(`NoDetach`), no spawn that orders nothing (`SyncSpawns`), and no two failed joins of one thread for
one reason by two threads (`FailOnce`); a failed join is then ordered through the creation or the
join it fails against. Their theorems need these hypotheses, not only their proofs: an event that
the run orders and the graph does not gives a run that the whole-run judgement accepts and no
interleaving gives. Thread `m` reads `x`, then starts thread `t` with a spawn that orders nothing,
then faults when it read `1`; `t` writes `1` to `x`. Every run puts the read before the spawn and
the spawn before `t`'s write, so no run consistent in order reads `1`, and the in-order judgement
reports no fault. The graph of the run in which the read takes its value from `t`'s write,
`m: [rd x 1, spawn t]` and `t: [wr x 1]`, has no `po ∪ rf` cycle, since no edge leaves the spawn,
and SC accepts it: the whole-run judgement reports the fault. A detach gives the same: thread `v`
reads `y`, then spawns `t`; thread `j` detaches `t`, then writes `1` to `y`; `v` faults when it
read `1`. The detach succeeds only after the spawn, so every run puts the read before the write,
while the graph, with no edge from the spawn to the detach, accepts the read of `1`. In both runs
an order that the run imposes is not in `po ∪ rf`.

**The bridges along the causal edges** cover them (section *Facets and the causal edges*). The
graph's causal edges (`Graph.cau`) are those orders: a spawn that orders nothing before its child's
events, a spawn before a detach of its thread, a detach before a failed join that found the thread
detached. A model with the causal axiom keeps `po ∪ rf ∪ cau` acyclic and rejects both graphs
above. A detach of `t` and `t`'s own events are in no order, and need none: the re-ordering keeps
each facet's order (`SameFacets`, `aboutF`), not each thread's, and a detach of `t` by another
thread is about `t`'s claim only. A failed join is the last entry of a run that ends at its first
fault (`PostUB.FaultRun.stop_failLast`) and a sink of `po ∪ rf ∪ cau` (`failJoin_sink`), so it is ordered
after every event along edges into it (`IntoFail`). The entries about a common facet of such a run
are then joined along these edges (`commonPoF_of_shape`, `stop_commonPoF_of`), and the whole-run
judgement reports what the in-order one does for every program that never requests a barrier
(`reports_stop_whole_iff_of`).

**The bridges that keep a log order** cover these events (section *The kept log order*). They take
the order of the pairs the graph may leave unordered from the log (`KeptLog`: two barrier events,
or a pair with a detach, a failed join or detach, or a spawn that orders nothing,
`PoolEv.logKept`), ask program order of the other pairs only (`CommonPoNK`, which the shape gives
with `BarApart` alone), and ask of the run that `po ∪ rf ∪ KeptLog` be acyclic. On the two runs
above that hypothesis fails: in the first, `m`'s read precedes the spawn in program order, the
spawn precedes `t`'s write in the kept order, and the write precedes the read in reads-from
(`not_acyclic_logAg`). Along facets they keep the barrier pairs only (`KeptBar`; section *Barriers
along facets*): the other pairs are causal edges, about no common facet, or edges into the last
failed join (`commonPoFB_of_shape`), so `po ∪ rf ∪ cau ∪ KeptBar` asks nothing of the detaches,
failed joins and spawns of the run (`Binding.acyclic_keptBar`), and on the two runs above the cycle
is one of `po ∪ rf ∪ cau`, which the causal axiom rejects (`stopMoves_prefixReachable_barF`).

Every run that ends at its first fault, of a program that never requests a barrier or a detach
(`Prog.NoDetachReq`) and whose spawns all order (`Prog.SyncSpawns`), is a log with none of the
pairs `CommonPo` cannot have (`stop_commonPo_of`): every failed join is a fault, so the run has at
most one failed join (`PostUB.FaultRun.stop_failOnce`), it has no barrier event (`PostUB.FaultRun.stop_noBar`),
no detach (`PostUB.FaultRun.stop_noDetach`) and no spawn that orders nothing
(`PostUB.FaultRun.stop_syncSpawns`). Without the last two, the run's entries about a common facet are
joined along the causal edges (`stop_commonPoF_of`), and under truncation the whole-run judgement
reports the undefined behaviour the in-order one does for every program that never requests a
barrier and whose runs with a `ub` fault are closed under re-orderings keeping each facet's order
(`reports_stop_whole_iff_of`; the converse, a report in order is one as a whole, holds of every
program, `reports_whole_of_runModel`). A program over requests on a trivial guessing state whose
operations log at most one access never requests a barrier (`prog_noBarReq`), has the closure
under a binding whose join faults are `ub` (`reinterleaveClosed_sameFacets`), and its graphs have
no causal edge, so the judgements agree on every one (`reports_stop_whole_iff`).

**Steps that log several accesses** (`reports_stop_whole_iff_blocks_of`,
`reports_stop_whole_iff_blocks`): the bridge over whole steps along facets
(`prefixReachable_wholeB_dep`) re-orders the moves of a run whole, keeping each facet's order of the
moves touching it (`SameFacetBlocks`), and the runs that end at their first fault are closed under
such re-orderings for a blind program, whatever it logs (`stopBlockClosedF`); what is left is that
the moves of each such run consistent as a whole are acyclic along `po ∪ rf ∪ cau`
(`BlockStepVia`), a hypothesis on the moves of these runs only (`StopMoves`). The edges into the
run's last failed join add no cycle of moves: a failed join of another thread is alone in its move,
a wake-up (`FailsAlone`, `failsAlone_of_stopMoves`), and no step leaves it
(`blockAcyclic_intoFail`). A program over requests has no causal edge (`stop_cau_empty`), so for it
the hypothesis is acyclicity along `po ∪ rf` (`BlockAcyclic`). Moves of one event each have it
(`blockAcyclic_of_one`), and so do moves whose labels read before they write (`Lab.ReadsFirst`,
`blockAcyclic_of_readsFirst`; along `po ∪ rf ∪ cau`, `blockAcyclicC_of_readsFirst`), which a
program gives when every step does, as the pool answers it (`Prog.EmitsOk`,
`stopMoves_blockAcyclic`): no label that may leave a step along an edge to another thread (a write,
a creation, a join, an arrival, a drop, a detach) comes before one at which such an edge may enter
(a read, a creation, a join, a leave, a detach). A program over requests has the shape when its
operations' accesses do (`prog_readsFirst`), an operation then logging its reads, then its writes,
at most one read-modify-write between them.

**What an instance's steps must satisfy** (`Prog.EmitsOk` with `Lab.ReadsFirst` on the labels of
each step's events): a step that only reads, only writes, or makes one read-modify-write passes,
whatever the number of its events; a step that copies passes when it makes all its reads before
all its writes; a step that creates a thread passes when it writes nothing before the creation
(the creation is one at which an edge from a join attempted before it enters), the pool putting
the creation last among the step's events; a join, a detach and a barrier event come alone in
their moves (a wake-up). A step that writes, then reads, the store-buffering shape, does not pass,
and a run of such steps may have no whole-step re-ordering consistent in order
(`FVM.Tests.Memory.Binding.Bridge`, `msSB`).

**Steps with one update group** (`reports_stop_whole_iff_grpReadsFirst`): a step may also make one
read-modify-write over several locations, its updates between its reads and its writes
(`Lab.GrpReadsFirst`). Its moves are then acyclic along `po ∪ rf` when the graph of each run
consistent as a whole is acyclic up to the moves' update groups (`Graph.GrpAcyclic` with `BlkUpd`,
`blockAcyclic_of_grpReadsFirst_blk`), a hypothesis on the graphs of these runs that the shape of the
steps does not give: a model accepts two updates of two locations, each entered at its second
location and left at its first, around a cycle of steps (`FVM.Tests.Memory.Binding.GroupBridge`,
`cross`). Steps that read before they write are the case of at most one update per step, for which a
consistent graph of a truncation-exact model gives the hypothesis
(`grpAcyclic_blkUpd_of_readsFirst`, `FVM.Libraries.Memory.Binding.GroupBridge`), so the group form
covers them.

**The faulting move kept last** (`prefixReachable_wholeB_last`, `hM_of_faultSink`): the keyed
closures of the pool (`PostUB.Reports.of_relabelOn`, and along facets `PostUB.Reports.of_relabelOnF`) replay the
faulting move last, so they ask the re-ordering of the moves before it only. The bridge over whole
steps keeps the faulting move last when no `po ∪ rf` step leads from it to another move
(`FaultSink`), which holds of a faulting move that writes nothing (`faultSink_of_noWrite`), hence of
one judged with its writes dropped (`faultSink_filter_notWrite`, the judgement
`ReportsJ (Judge.keep notWrite)`). With no keys (`K := Empty`) the keyed re-orderings are the
bridge's (`sameBlocks_iff_keyTouch_empty`), and the hypothesis `hM` of the keyed closures follows
from the bridge's. Along facets (`hM_of_faultSink`, for every program that never requests a
barrier, detaches and spawns of either kind included) the bridge keeps each facet's order
(`prefixReachable_wholeB_last_dep`), the moves acyclic and the faulting move a sink along
`po ∪ rf ∪ cau` (`FaultSinkVia`); the edges into the last failed join leave it a sink
(`faultSinkVia_intoFail`), and with no keys the keyed facet re-orderings are the facet ones
(`sameFacetBlocks_iff_keyTouchF_empty`). Like the bridge, these take a
truncation-exact model, which a binding judged under the race rule is not, for two reasons
(`SplitModel.raceVal`, `FVM.Libraries.Memory.Binding.RaceVal`). Its split model accepts every graph
in order, so it does not keep `po ∪ rf` acyclic in order; a porf-acyclic in-order part would fix
that only over a model that forbids load buffering, since over coherence-only it would reject that
model's load-buffering graphs. And its whole-run part, the rule, is not closed under closed
prefixes, even on acyclic graphs: a read that races only with another thread's write names no
source, and in the closed prefix without that write it does not race, so the underlying model judges
it as it is and rejects it when a write happens before it. No in-order part fixes that, so these
bridges cover only bindings judged without the rule.

Under arbitrary continuation the runs with a fault are outside the bridge. After its fault a thread
may create a barrier (`PostUB.Reach.arb_newBar`) or spawn threads that repeat its failed join, so no
class defined by the absence of such pairs holds a program with a reachable fault: a hypothesis
asking `UnlabOwn` of every run with a `ub` fault under arbitrary continuation, or of the moves of
every such run, holds of none (`FVM.Tests.Memory.Binding.RunPo`, `not_hP`, `not_hP_blocks`). From a
whole-run report under arbitrary continuation (the semantics' own, `Binding.reportsW_iff`) to one
under truncation is open: the log consistent as a whole may use the events after the fault.
-/

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
/-! ## Program-order edges -/

namespace Graph

variable {Md X V O : Type} {G : Graph Md X V O}

/-- Within a thread, an earlier event before a later one. -/
theorem po_sbE {a c : Eid} (ht : a.tid = c.tid) (hi : a.idx < c.idx) (hm : G.mem c) : G.po a c :=
  .single (Graph.poStep_iff_union.mpr (.inl ⟨ht, hi, hm⟩))

/-- A `spawn t` before every event of `t`. -/
theorem po_spawnE {a c : Eid} {t : Nat} (ha : G.lab a = some (.spawn t)) (ht : c.tid = t)
    (hm : G.mem c) : G.po a c :=
  .single (Graph.poStep_iff_union.mpr (.inr (.inl ⟨by rw [ha, ht], hm⟩)))

/-- Every event of `t` before a `join t`. -/
theorem po_joinE {a c : Eid} {t : Nat} (hc : G.lab c = some (.join t)) (ht : a.tid = t)
    (hm : G.mem a) : G.po a c :=
  .single (Graph.poStep_iff_union.mpr (.inr (.inr (.inl ⟨by rw [hc, ht], hm⟩))))

/-- A `spawn u` before a `join u`. -/
theorem po_sjE {a c : Eid} {u : Nat} (ha : G.lab a = some (.spawn u))
    (hc : G.lab c = some (.join u)) : G.po a c :=
  .single (Graph.poStep_iff_union.mpr (.inr (.inr (.inr (.inl ⟨u, ha, hc⟩)))))

/-- A join of `u` attempted before `u` was created, before the `spawn u`. -/
theorem po_earlyE {a c : Eid} {u : Nat} (ha : G.lab a = some (.early u))
    (hc : G.lab c = some (.spawn u)) : G.po a c :=
  .single (Graph.poStep_iff_union.mpr (.inr (.inr (.inr (.inr (.inl (.inl ⟨u, ha, hc⟩)))))))

/-- A `join u` before a join of `u` attempted after it. -/
theorem po_rejoinE {a c : Eid} {u : Nat} (ha : G.lab a = some (.join u))
    (hc : G.lab c = some (.rejoin u)) : G.po a c :=
  .single (Graph.poStep_iff_union.mpr (.inr (.inr (.inr (.inr (.inl (.inr ⟨u, ha, hc⟩)))))))

/-! ## Local happens-before -/

/-- **A relation of the model language that stays inside closed prefixes and is a `po ∪ rf` path is
a local happens-before** (`HbLocal`): a closed part's relation is its restriction's
(`RE.den_congr`), which keeps the edges between its events (`RE.Back.restrict`) and adds none
(`RE.den_restrict`). -/
theorem hbLocal_of_back {e : RE Md X V O} (he : e.Back)
    (hs : ∀ (G : Graph Md X V O) a c, e.den G a c → Relation.TransGen G.porfStep a c) :
    HbLocal e.den := by
  refine ⟨hs, fun G G' _ ⟨n, hpc, hlab, hrf, hco⟩ a c ha hc => ?_⟩
  have hidx : ∀ x, G'.mem x → x.idx < n x.tid := fun x hx => by
    have hm : (G.restrict n).mem x := by unfold Graph.mem; rw [← hlab]; exact hx
    exact ((Graph.mem_restrict n x).mp hm).2
  show e.den G' a c ↔ e.den G a c
  rw [RE.den_congr hlab hrf hco e]
  exact ⟨RE.den_restrict G n e a c, he.restrict G n hpc a c (hidx a ha) (hidx c hc)⟩

/-- **A `po ∪ rf` path is one of single steps.** -/
theorem porf_plus_transGen {a c : Eid} (h : Rel.plus G.porf a c) :
    Relation.TransGen G.porfStep a c :=
  transGen_flatten (transGen_mono (fun _ _ h => h.elim
    (fun h => transGen_mono (fun _ _ h => .inl h) h) (fun h => .single (.inr h))) h)

/-- **RC11's happens-before over a release sequence that stays inside closed prefixes is local**
(`hb_back`, `hb_porf`). -/
theorem hbLocal_rc11 [ModeClass Md] {rs : RE Md X V O} (hrs : rs.Back) :
    HbLocal (RC11.hb rs).den :=
  hbLocal_of_back (hb_back hrs) fun _ _ _ h => porf_plus_transGen (hb_porf hrs h)

/-- **SC's happens-before, `(po ∪ rf)⁺`, is local.** -/
theorem hbLocal_sc [ModeClass Md] : HbLocal (SC.cat : Cat Md X V O).hb.den :=
  hbLocal_of_back (.plus (.union .po .rf)) fun _ _ _ h => porf_plus_transGen (transGen_mono
    (fun _ _ h => h.elim (fun h => .inl (RE.den_po ▸ h)) (fun h => .inr h)) h)

end Graph

/-- **Whether the bridges that keep a log order take an entry's order from the log**
(`Binding.KeptLog`): a detach, a failed join or detach, and a spawn that orders nothing. The graph
orders a detach and a spawn that orders nothing with no event of another thread, and a failed join
only through the creation or the join it fails against, while a common-thread re-ordering keeps
every event about the thread they name in log order. -/
def PoolEv.logKept {E M : Type} : PoolEv E M → Bool
  | .detach _ | .badJoin _ _ | .spawn _ .unsync => true
  | _ => false

/-- **An event that is neither a barrier event nor a failed join is not global**: the global
events are the fault of a stuck pool and a failed join for another join of its thread pending. -/
theorem PoolEv.global_eq_false {E M : Type} {q : PoolEv E M} (hb : q.isBarOrRdv = false)
    (hj : q.isBadJoin = false) : q.global = false := by
  cases q <;> simp_all [PoolEv.global, PoolEv.isBarOrRdv, PoolEv.isBadJoin]

/-- **With no keys, a keyed facet re-ordering of moves is a facet re-ordering**
(`sameBlocks_iff_keyTouch_empty` with facets). -/
theorem sameFacetBlocks_iff_keyTouchF_empty {E M : Type} {ekey : E → Empty → Bool}
    {mkey : M → Empty → Bool} {ms ms' : List (Tid × List (Ev E M))} :
    SameFacetBlocks ms ms' ↔ SameProj (keyTouchF ekey mkey) ms ms' :=
  ⟨fun h x => match x with
    | .inl s => h s
    | .inr κ => κ.elim, fun h s => h (.inl s)⟩

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
namespace Binding

variable {Q : Type → Type} {Err E Md X V O : Type} [DecidableEq X] {b : Binding Q Err E Md X V O}

/-! ## Events of entries -/

omit [DecidableEq X] in
/-- The model thread of an entry of the log is below the log's number of model threads. -/
theorem thr_lt_nthr {L : List (Ev E (Access X V b.AMd))} {x : Ev E (Access X V b.AMd)}
    (h : x ∈ L) : b.thr x.1 < numThr (b.mlog L) :=
  lt_nthr (q := (b.thr x.1, x.2)) (List.mem_map.mpr ⟨x, h, rfl⟩)

/-- **A labelled entry of the log has an event of the graph**, with the entry's label, at its model
thread. -/
theorem exists_ev {L : List (Ev E (Access X V b.AMd))} {x : Ev E (Access X V b.AMd)} (h : x ∈ L)
    (hx : (b.lab x).isSome) : ∃ a, (b.graph L).lab a = b.lab x ∧ (b.graph L).mem a ∧
      a.tid = b.thr x.1 := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem h
  have htag : ∀ q ∈ b.mlog (A ++ x :: B), q.1 < numThr (b.mlog (A ++ x :: B)) := fun q hq => lt_nthr hq
  exact ⟨b.evAfter A x, lab_evAfter (thr_lt_nthr h) hx, mem_evAfter htag hx, rfl⟩

/-! ## The labels of the pool's events -/

omit [DecidableEq X] in
@[simp] theorem lab_spawn (j u : Tid) :
    b.lab ((j, .spawn u) : Ev E (Access X V b.AMd)) = some (.spawn (b.thr u)) := rfl

omit [DecidableEq X] in
/-- A spawn that orders nothing is labelled with its kind. -/
@[simp] theorem lab_spawn_unsync (j u : Tid) :
    b.lab ((j, .spawn u .unsync) : Ev E (Access X V b.AMd)) = some (.spawn (b.thr u) .unsync) :=
  rfl

omit [DecidableEq X] in
@[simp] theorem lab_join (j u : Tid) :
    b.lab ((j, .join u) : Ev E (Access X V b.AMd)) = some (.join (b.thr u)) := rfl

omit [DecidableEq X] in
@[simp] theorem lab_absent (j u : Tid) :
    b.lab ((j, .badJoin u .absent) : Ev E (Access X V b.AMd)) = some (.early (b.thr u)) := rfl

omit [DecidableEq X] in
@[simp] theorem lab_joined (j u : Tid) :
    b.lab ((j, .badJoin u .joined) : Ev E (Access X V b.AMd)) = some (.rejoin (b.thr u)) := rfl

omit [DecidableEq X] in
@[simp] theorem lab_self (j u : Tid) :
    b.lab ((j, .badJoin u .self) : Ev E (Access X V b.AMd)) = none := rfl

omit [DecidableEq X] in
/-- A failed join for another join of its thread pending is unlabelled: no event shows why. -/
@[simp] theorem lab_pending (j u : Tid) :
    b.lab ((j, .badJoin u .pending) : Ev E (Access X V b.AMd)) = none := rfl

omit [DecidableEq X] in
/-- A failed join or detach of a detached thread is labelled as one attempted after a join. -/
@[simp] theorem lab_detached (j u : Tid) :
    b.lab ((j, .badJoin u .detached) : Ev E (Access X V b.AMd)) = some (.rejoin (b.thr u)) := rfl

omit [DecidableEq X] in
/-- A detach is labelled by itself. -/
@[simp] theorem lab_detach (j u : Tid) :
    b.lab ((j, .detach u) : Ev E (Access X V b.AMd)) = some (.detach (b.thr u)) := rfl

omit [DecidableEq X] in
/-- An arrival that synchronises with nothing is labelled with its kind. -/
@[simp] theorem lab_arrive_unsync (j c : Tid) (n : Nat) (a : BarArr) :
    b.lab ((j, .arrive c n .unsync a) : Ev E (Access X V b.AMd)) =
      some (.arrive (b.thr c) n .unsync) := rfl

omit [DecidableEq X] in
/-- **A labelled entry is not global**: the global events, the fault of a stuck pool and a failed
join for another join of its thread pending (`PoolEv.global`), are unlabelled. -/
theorem global_of_lab {x : Ev E (Access X V b.AMd)} (h : (b.lab x).isSome) :
    x.2.global = false := by
  obtain ⟨j, pe⟩ := x
  cases pe with
  | badBar c why => simp [Binding.lab, plab, PoolEv.labVia] at h
  | badJoin u why => cases why <;> first | rfl | simp at h
  | _ => rfl

/-! ## The order -/

section Order

variable {μ σ C R : Type} {k₀ : Cfg σ μ E C R}

omit [DecidableEq X] in
/-- **A `join t` of the log is preceded by `t`'s creation**, when `t` is not the start's. -/
theorem spawn_of_join {L : List (Ev E (Access X V b.AMd))} (hS : LogShape k₀ L) {u t : Tid}
    (hm : (u, PoolEv.join t) ∈ L) (hk : k₀.has t = false) :
    ∃ v kd, (v, PoolEv.spawn t kd) ∈ L := by
  obtain ⟨A₁, A₂, hA⟩ := List.append_of_mem hm
  obtain ⟨-, -, hc, -⟩ := hS A₁ _ A₂ hA
  rcases hc with hc | ⟨v, kd, hv⟩
  · simp [hk] at hc
  · exact ⟨v, kd, by rw [hA]; exact List.mem_append_left _ hv⟩

omit [DecidableEq X] in
/-- **A `join t` of a prefix of the log is preceded there by `t`'s creation**, or `t` is the
start's. -/
theorem LogShape.join_has {L P Q : List (Ev E (Access X V b.AMd))} (hS : LogShape k₀ L)
    (hLP : L = P ++ Q) {u t : Tid} (hm : (u, PoolEv.join t) ∈ P) :
    k₀.has t = true ∨ ∃ v kd, (v, PoolEv.spawn t kd) ∈ P := by
  obtain ⟨A₁, A₂, rfl⟩ := List.append_of_mem hm
  obtain ⟨⟨-, -⟩, -, hc, -⟩ := hS A₁ (u, PoolEv.join t) (A₂ ++ Q) (by rw [hLP]; simp)
  exact hc.imp id fun ⟨v, kd, hv⟩ => ⟨v, kd, by simp [hv]⟩

omit [DecidableEq X] in
/-- **What a labelled entry about `t` is, beside another entry about `t`, not global, when not both
are barrier events**, in a log whose barriers and rendezvous no entry acts as (`BarApart`): an
event of `t`, a spawn of it, a join of it, a failed join or detach of it, or a detach of it. A
labelled barrier event, or a labelled meeting event, names its object only, which the other entry,
neither a barrier or rendezvous event nor global, cannot be about; a labelled entry is not global
(`global_of_lab`). -/
theorem about_tag {L : List (Ev E (Access X V b.AMd))} (hB : BarApart L)
    {x y : Ev E (Access X V b.AMd)} (hx : x ∈ L) (hy : y ∈ L) (hxl : (b.lab x).isSome)
    (hxy : ¬ (x.2.isBarOrRdv = true ∧ y.2.isBarOrRdv = true)) (hyg : y.2.global = false) {t : Tid}
    (htx : about t x = true) (hty : about t y = true) :
    x.1 = t ∨ (∃ kd, x.2 = .spawn t kd) ∨ x.2 = .join t ∨ (∃ why, x.2 = .badJoin t why) ∨
      x.2 = .detach t := by
  cases hxb : x.2.isBarOrRdv with
  | false => exact about_cases (t := t) (j := x.1) hxb (global_of_lab hxl) htx
  | true =>
    have hyb : y.2.isBarOrRdv = false := by
      cases h : y.2.isBarOrRdv
      · rfl
      · exact absurd ⟨hxb, h⟩ hxy
    obtain ⟨j, pe⟩ := x
    simp only [about, Bool.or_eq_true, beq_iff_eq] at htx
    rcases htx with h | h
    · exact .inl h
    · exfalso
      have hn : pe.objOk? = some t := by
        cases pe <;> simp_all [PoolEv.names, PoolEv.objOk?, PoolEv.isBarOrRdv, Binding.lab, plab,
          PoolEv.labVia]
      obtain ⟨h1, h2⟩ := hB _ hx t hn y hy
      simp only [about, Bool.or_eq_true, beq_iff_eq] at hty
      rcases hty with h' | h'
      · exact h1 h'
      · rw [h2 hyb hyg] at h'; cases h'

omit [DecidableEq X] in
/-- **What a labelled entry about `t` is, beside another entry about `t`, not global, when the graph
orders the kinds of the pair**: not both barrier events, and not an entry whose order the bridges
that keep a log order take from the log (`PoolEv.logKept`): an event of `t`, a synchronising spawn
of it or a join of it (`about_tag`). -/
theorem about_tag_nk {L : List (Ev E (Access X V b.AMd))} (hB : BarApart L)
    {x y : Ev E (Access X V b.AMd)} (hx : x ∈ L) (hy : y ∈ L) (hxl : (b.lab x).isSome)
    (hxy : ¬ (x.2.isBarOrRdv = true ∧ y.2.isBarOrRdv = true)) (hxk : x.2.logKept = false)
    (hyg : y.2.global = false) {t : Tid} (htx : about t x = true) (hty : about t y = true) :
    x.1 = t ∨ x.2 = .spawn t ∨ x.2 = .join t := by
  rcases about_tag hB hx hy hxl hxy hyg htx hty with h | ⟨kd, h⟩ | h | ⟨why, h⟩ | h
  · exact .inl h
  · cases kd
    · exact .inr (.inl h)
    · simp [h, PoolEv.logKept] at hxk
  · exact .inr (.inr h)
  · simp [h, PoolEv.logKept] at hxk
  · simp [h, PoolEv.logKept] at hxk

variable (b) in
/-- **`CommonPo` for the pairs whose kinds the graph orders**: neither both barrier events nor with
an entry whose order the bridges that keep a log order take from the log (`PoolEv.logKept`). The
part of `CommonPo` a log with barriers, detaches, failed joins or spawns that order nothing can
have. -/
def CommonPoNK (L : List (Ev E (Access X V b.AMd))) (n : Nat) : Prop :=
  ∀ A d B e C, L = A ++ d :: B ++ e :: C → dep d e = true →
    ¬ (d.2.isBarOrRdv = true ∧ e.2.isBarOrRdv = true) → d.2.logKept = false → e.2.logKept = false →
      (b.lab d).isSome → (b.lab e).isSome →
        (b.graphN L n).po (b.evAfter A d) (b.evAfter (A ++ d :: B) e)

/-- `CommonPo` gives it. -/
theorem CommonPoN.nk {L : List (Ev E (Access X V b.AMd))} {n : Nat} (h : b.CommonPoN L n) :
    b.CommonPoNK L n :=
  fun A d B e C hL hdep _ _ _ hd he => h A d B e C hL hdep hd he

/-- **The labelled entries of a log with the pool's shape, about a common thread, are in program
order when the graph orders their kinds** (`CommonPoNK`), when the log's barriers are no thread
(`BarApart`): such a pair is of a thread's own events, a synchronising spawn of it and joins of it
(`about_tag_nk`), ordered within a thread by its order and across threads through the edges of
thread creation and join. A barrier event paired with an entry that is not one is about the
barrier's thread only, so it is ordered as its thread's events are. -/
theorem commonPoNK_of_shape {L : List (Ev E (Access X V b.AMd))} (hS : LogShape k₀ L)
    (hB : BarApart L) : b.CommonPoNK L (numThr (b.mlog L)) := by
  intro A d B e C hL hdep hnb hdk hek hd he
  have hA' : L = (A ++ d :: B) ++ e :: C := by rw [hL]
  have hdL : d ∈ L := by simp [hL]
  have heL : e ∈ L := by simp [hL]
  have htag : ∀ q ∈ b.mlog L, q.1 < numThr (b.mlog L) := fun q hq => lt_nthr hq
  have hLA : L = A ++ d :: (B ++ e :: C) := by rw [hL]; simp
  -- the two events
  have hlabd : (b.graphN L (numThr (b.mlog L))).lab (b.evAfter A d) = b.lab d := by
    have h := lab_evAfter (A := A) (B := B ++ e :: C) (n := numThr (b.mlog L)) (thr_lt_nthr hdL) hd
    rwa [← hLA] at h
  have hlabe : (b.graphN L (numThr (b.mlog L))).lab (b.evAfter (A ++ d :: B) e) = b.lab e := by
    have h := lab_evAfter (A := A ++ d :: B) (B := C) (n := numThr (b.mlog L)) (thr_lt_nthr heL) he
    rwa [← hA'] at h
  have hmemd : (b.graphN L (numThr (b.mlog L))).mem (b.evAfter A d) := by
    have h := mem_evAfter (A := A) (B := B ++ e :: C) (n := numThr (b.mlog L))
      (by rw [← hLA]; exact htag) hd
    rwa [← hLA] at h
  have hmeme : (b.graphN L (numThr (b.mlog L))).mem (b.evAfter (A ++ d :: B) e) := by
    have h := mem_evAfter (A := A ++ d :: B) (B := C) (n := numThr (b.mlog L))
      (by rw [← hA']; exact htag) he
    rwa [← hA'] at h
  have htd : (b.evAfter A d).tid = b.thr d.1 := rfl
  have hte : (b.evAfter (A ++ d :: B) e).tid = b.thr e.1 := rfl
  -- what the log before each says
  obtain ⟨⟨hdc, hdj⟩, hdp⟩ := hS A d (B ++ e :: C) hLA
  obtain ⟨⟨hec, hej⟩, hep⟩ := hS (A ++ d :: B) e C hA'
  have hsub : ∀ y ∈ A, y ∈ A ++ d :: B := fun y hy => List.mem_append_left _ hy
  by_cases hde : d.1 = e.1
  · -- within a thread
    refine Graph.po_sbE (by rw [htd, hte, hde]) ?_ hmeme
    simp only [evAfter, hde]
    have h1 : labCount b.plab (b.mlog [d]) (b.thr e.1) = 1 := by
      rw [labCount_mlog_single]; simp [hde, hd]
    rw [show A ++ d :: B = A ++ [d] ++ B by simp, labCount_mlog_append, labCount_mlog_append, h1]
    omega
  obtain ⟨t, htd', hte'⟩ := dep_iff.mp hdep
  have cd := about_tag_nk hB hdL heL hd hnb hdk (global_of_lab he) htd' hte'
  have ce := about_tag_nk hB heL hdL he (fun h => hnb ⟨h.2, h.1⟩) hek (global_of_lab hd) hte' htd'
  obtain ⟨j, pd⟩ := d
  obtain ⟨k, pe⟩ := e
  simp only at hde htd hte hdc hdj hec hej hdp hep cd ce
  rcases cd with rfl | rfl | rfl
  · -- `d` is an event of `t`
    rcases ce with rfl | rfl | rfl
    · exact absurd rfl hde
    · exact absurd (hdc.imp id fun ⟨u, kd, hu⟩ => ⟨u, kd, hsub _ hu⟩) hep
    · exact Graph.po_joinE (t := b.thr j) (by rw [hlabe]; rfl) htd hmemd
  · -- `d` spawns `t`, synchronising
    rcases ce with rfl | rfl | rfl
    · exact Graph.po_spawnE (t := b.thr k) (by rw [hlabd]; rfl) hte hmeme
    · exact absurd (Or.inr ⟨j, .sync, by simp⟩) hep
    · exact Graph.po_sjE (u := b.thr t) (by rw [hlabd]; rfl) (by rw [hlabe]; rfl)
  · -- `d` joins `t`
    rcases ce with rfl | rfl | rfl
    · exact absurd (Or.inr ⟨j, by simp⟩) hej
    · exact absurd (hdp.2.1.imp id fun ⟨u, kd, hu⟩ => ⟨u, kd, hsub _ hu⟩) hep
    · exact absurd (Or.inr ⟨j, by simp⟩) hep.2.2.1

/-- **The labelled entries of a log with the pool's shape, no barrier event, no detach and every
spawn synchronising, about a common thread, are in program order**, but for two failed joins of one
thread for one reason by two threads: within a thread by its order, and across threads through the
edges of thread creation, join and failed joins (a join of `t` attempted before `t` was created
before the `spawn t`, `Lab.early`; a `join t` before a join attempted after it, `Lab.rejoin`). The
shape rules out the other orders: an event of `t` after a `join t` or before its `spawn t`, two
`spawn t`, two `join t`, a `spawn t` after a join that found `t` absent. A detach or a spawn that
orders nothing would pair with an event of the thread it names that the graph does not order
(module doc); the pairs without a failed join are `commonPoNK_of_shape`'s. -/
theorem commonPo_of_shape (hj0 : ∀ t, k₀.joinedB t = false)
    {L : List (Ev E (Access X V b.AMd))} (hS : LogShape k₀ L) (h1 : FailOnce L) (hb : NoBar L)
    (hsy : SyncSpawns L) (hnd : NoDetach L) : b.CommonPo L := by
  intro A d B e C hL hdep hd he
  have hB : BarApart L := barApart_of_noBar hb
  have hnb : ¬ (d.2.isBarOrRdv = true ∧ e.2.isBarOrRdv = true) := fun h => by
    rw [hb d (by simp [hL])] at h; exact Bool.false_ne_true h.1
  have hA' : L = (A ++ d :: B) ++ e :: C := by rw [hL]
  have hdL : d ∈ L := by simp [hL]
  have heL : e ∈ L := by simp [hL]
  have htag : ∀ q ∈ b.mlog L, q.1 < numThr (b.mlog L) := fun q hq => lt_nthr hq
  have hLA : L = A ++ d :: (B ++ e :: C) := by rw [hL]; simp
  -- the two events
  have hlabd : (b.graphN L (numThr (b.mlog L))).lab (b.evAfter A d) = b.lab d := by
    have h := lab_evAfter (A := A) (B := B ++ e :: C) (n := numThr (b.mlog L)) (thr_lt_nthr hdL) hd
    rwa [← hLA] at h
  have hlabe : (b.graphN L (numThr (b.mlog L))).lab (b.evAfter (A ++ d :: B) e) = b.lab e := by
    have h := lab_evAfter (A := A ++ d :: B) (B := C) (n := numThr (b.mlog L)) (thr_lt_nthr heL) he
    rwa [← hA'] at h
  have hmemd : (b.graphN L (numThr (b.mlog L))).mem (b.evAfter A d) := by
    have h := mem_evAfter (A := A) (B := B ++ e :: C) (n := numThr (b.mlog L))
      (by rw [← hLA]; exact htag) hd
    rwa [← hLA] at h
  have hmeme : (b.graphN L (numThr (b.mlog L))).mem (b.evAfter (A ++ d :: B) e) := by
    have h := mem_evAfter (A := A ++ d :: B) (B := C) (n := numThr (b.mlog L))
      (by rw [← hA']; exact htag) he
    rwa [← hA'] at h
  have htd : (b.evAfter A d).tid = b.thr d.1 := rfl
  have hte : (b.evAfter (A ++ d :: B) e).tid = b.thr e.1 := rfl
  -- every labelled entry of the log has an event
  have ev : ∀ x ∈ L, (b.lab x).isSome → ∃ a, (b.graphN L (numThr (b.mlog L))).lab a = b.lab x ∧
      (b.graphN L (numThr (b.mlog L))).mem a ∧ a.tid = b.thr x.1 :=
    fun x hx hxl => exists_ev hx hxl
  -- what the log before each says
  obtain ⟨⟨hdc, hdj⟩, hdp⟩ := hS A d (B ++ e :: C) hLA
  obtain ⟨⟨hec, hej⟩, hep⟩ := hS (A ++ d :: B) e C hA'
  have hsub : ∀ y ∈ A, y ∈ A ++ d :: B := fun y hy => List.mem_append_left _ hy
  have hmemA : ∀ y ∈ A ++ d :: B, y ∈ L := fun y hy => by rw [hA']; exact List.mem_append_left _ hy
  by_cases hde : d.1 = e.1
  · -- within a thread
    refine Graph.po_sbE (by rw [htd, hte, hde]) ?_ hmeme
    simp only [evAfter, hde]
    have h1 : labCount b.plab (b.mlog [d]) (b.thr e.1) = 1 := by
      rw [labCount_mlog_single]; simp [hde, hd]
    rw [show A ++ d :: B = A ++ [d] ++ B by simp, labCount_mlog_append, labCount_mlog_append, h1]
    omega
  obtain ⟨t, htd', hte'⟩ := dep_iff.mp hdep
  -- no spawn that orders nothing, no detach
  have norm : ∀ x ∈ L, (x.1 = t ∨ (∃ kd, x.2 = .spawn t kd) ∨ x.2 = .join t ∨
      (∃ why, x.2 = .badJoin t why) ∨ x.2 = .detach t) →
      x.1 = t ∨ x.2 = .spawn t ∨ x.2 = .join t ∨ ∃ why, x.2 = .badJoin t why := by
    intro x hx h
    rcases h with h | ⟨kd, h⟩ | h | h | h
    · exact .inl h
    · obtain rfl := hsy.sync (show (x.1, PoolEv.spawn t kd) ∈ L by rw [← h]; exact hx)
      exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    · exact absurd h (hnd x hx t).1
  have cd := norm _ hdL (about_tag hB hdL heL hd hnb (global_of_lab he) htd' hte')
  have ce := norm _ heL (about_tag hB heL hdL he (fun h => hnb ⟨h.2, h.1⟩) (global_of_lab hd)
    hte' htd')
  obtain ⟨j, pd⟩ := d
  obtain ⟨k, pe⟩ := e
  simp only at hde htd hte hdc hdj hec hej hdp hep cd ce
  rcases cd with rfl | rfl | rfl | ⟨wd, rfl⟩
  · -- `d` is an event of `t`
    rcases ce with rfl | rfl | rfl | ⟨we, rfl⟩
    · exact absurd rfl hde
    · exact absurd (hdc.imp id fun ⟨u, kd, hu⟩ => ⟨u, kd, hsub _ hu⟩) hep
    · exact Graph.po_joinE (t := b.thr j) (by rw [hlabe]; rfl) htd hmemd
    · cases we with
      | self | pending => simp at he
      | detached => exact absurd rfl (hnd _ heL _).2
      | absent => exact absurd (hdc.imp id fun ⟨u, kd, hu⟩ => ⟨u, kd, hsub _ hu⟩) hep
      | joined =>
        obtain ⟨u, hu⟩ := hep.resolve_left (by simp [hj0])
        obtain ⟨m, hml, -, -⟩ := ev _ (hmemA _ hu) (by simp)
        exact (Graph.po_joinE (t := b.thr j) (by rw [hml]; rfl) htd hmemd).trans
          (Graph.po_rejoinE (u := b.thr j) (by rw [hml]; rfl) (by rw [hlabe]; rfl))
  · -- `d` spawns `t`
    rcases ce with rfl | rfl | rfl | ⟨we, rfl⟩
    · exact Graph.po_spawnE (t := b.thr k) (by rw [hlabd]; rfl) hte hmeme
    · exact absurd (Or.inr ⟨j, .sync, by simp⟩) hep
    · exact Graph.po_sjE (u := b.thr t) (by rw [hlabd]; rfl) (by rw [hlabe]; rfl)
    · cases we with
      | self | pending => simp at he
      | detached => exact absurd rfl (hnd _ heL _).2
      | absent => exact absurd (Or.inr ⟨j, .sync, by simp⟩) hep
      | joined =>
        obtain ⟨u, hu⟩ := hep.resolve_left (by simp [hj0])
        obtain ⟨m, hml, -, -⟩ := ev _ (hmemA _ hu) (by simp)
        exact (Graph.po_sjE (u := b.thr t) (by rw [hlabd]; rfl) (by rw [hml]; rfl)).trans
          (Graph.po_rejoinE (u := b.thr t) (by rw [hml]; rfl) (by rw [hlabe]; rfl))
  · -- `d` joins `t`
    rcases ce with rfl | rfl | rfl | ⟨we, rfl⟩
    · exact absurd (Or.inr ⟨j, by simp⟩) hej
    · exact absurd (hdp.2.1.imp id fun ⟨u, kd, hu⟩ => ⟨u, kd, hsub _ hu⟩) hep
    · exact absurd (Or.inr ⟨j, by simp⟩) hep.2.2.1
    · cases we with
      | self | pending => simp at he
      | absent => exact absurd (hdp.2.1.imp id fun ⟨u, kd, hu⟩ => ⟨u, kd, hsub _ hu⟩) hep
      | joined => exact Graph.po_rejoinE (u := b.thr t) (by rw [hlabd]; rfl) (by rw [hlabe]; rfl)
      | detached => exact absurd rfl (hnd _ heL _).2
  · -- `d` is a failed join of `t`
    cases wd with
    | self | pending => simp at hd
    | detached => exact absurd rfl (hnd _ hdL _).2
    | absent =>
      have hnt : k₀.has t = false := by
        cases h : k₀.has t with
        | false => rfl
        | true => exact absurd (.inl h) hdp
      rcases ce with rfl | rfl | rfl | ⟨we, rfl⟩
      · obtain ⟨u, kd, hu⟩ := hec.resolve_left (by simp [hnt])
        obtain rfl := hsy.sync (hmemA _ hu)
        obtain ⟨m, hml, -, -⟩ := ev _ (hmemA _ hu) (by simp)
        exact (Graph.po_earlyE (u := b.thr k) (by rw [hlabd]; rfl) (by rw [hml]; rfl)).trans
          (Graph.po_spawnE (t := b.thr k) (by rw [hml]; rfl) hte hmeme)
      · exact Graph.po_earlyE (u := b.thr t) (by rw [hlabd]; rfl) (by rw [hlabe]; rfl)
      · obtain ⟨u, kd, hu⟩ := hep.2.1.resolve_left (by simp [hnt])
        obtain rfl := hsy.sync (hmemA _ hu)
        obtain ⟨m, hml, -, -⟩ := ev _ (hmemA _ hu) (by simp)
        exact (Graph.po_earlyE (u := b.thr t) (by rw [hlabd]; rfl) (by rw [hml]; rfl)).trans
          (Graph.po_sjE (u := b.thr t) (by rw [hml]; rfl) (by rw [hlabe]; rfl))
      · cases we with
        | self | pending => simp at he
        | detached => exact absurd rfl (hnd _ heL _).2
        | absent => exact absurd (h1 A _ B _ C t .absent hL rfl rfl (by decide)) hde
        | joined =>
          obtain ⟨u, hu⟩ := hep.resolve_left (by simp [hj0])
          obtain ⟨v, kd, hv⟩ := spawn_of_join hS (hmemA _ hu) hnt
          obtain rfl := hsy.sync hv
          obtain ⟨m₁, hm1, -, -⟩ := ev _ (hmemA _ hu) (by simp)
          obtain ⟨m₂, hm2, -, -⟩ := ev _ hv (by simp)
          exact ((Graph.po_earlyE (u := b.thr t) (by rw [hlabd]; rfl) (by rw [hm2]; rfl)).trans
            (Graph.po_sjE (u := b.thr t) (by rw [hm2]; rfl) (by rw [hm1]; rfl))).trans
            (Graph.po_rejoinE (u := b.thr t) (by rw [hm1]; rfl) (by rw [hlabe]; rfl))
    | joined =>
      obtain ⟨u, hu⟩ := hdp.resolve_left (by simp [hj0])
      have hjb := LogShape.join_has hS hLA hu
      rcases ce with rfl | rfl | rfl | ⟨we, rfl⟩
      · exact absurd (Or.inr ⟨u, hsub _ hu⟩) hej
      · exact absurd (hjb.imp id fun ⟨v, kd, hv⟩ => ⟨v, kd, hsub _ hv⟩) hep
      · exact absurd (Or.inr ⟨u, hsub _ hu⟩) hep.2.2.1
      · cases we with
        | self | pending => simp at he
        | absent => exact absurd (hjb.imp id fun ⟨v, kd, hv⟩ => ⟨v, kd, hsub _ hv⟩) hep
        | joined => exact absurd (h1 A _ B _ C t .joined hL rfl rfl (by decide)) hde
        | detached => exact absurd rfl (hnd _ heL _).2

/-- **The labelled entries of a log with the pool's shape, no barrier event and no detach, about a
common thread, are joined along a relation `r` that contains `po ∪ rf` and the edges of a spawn
that orders nothing**, but for two failed joins of one thread for one reason by two threads:
`commonPo_of_shape` with spawns of either kind. A spawn that orders nothing of `u` reaches `u`'s
events and a `join u` along `r` (`hc₁`, `hc₂`), and a join of `u` attempted before `u` was
created reaches its creation (`hc₃`), where the synchronising spawn has program order. -/
theorem commonPoVia_of_shape (hj0 : ∀ t, k₀.joinedB t = false)
    {L : List (Ev E (Access X V b.AMd))} (hS : LogShape k₀ L) (h1 : FailOnce L) (hb : NoBar L)
    (hnd : NoDetach L) {r : Rel} (hr : Rel.Sub (b.graphN L (numThr (b.mlog L))).porfStep r)
    (hc₁ : ∀ a c u, (b.graphN L (numThr (b.mlog L))).lab a = some (.spawn u .unsync) → c.tid = u →
      (b.graphN L (numThr (b.mlog L))).mem c → r a c)
    (hc₂ : ∀ a c u, (b.graphN L (numThr (b.mlog L))).lab a = some (.spawn u .unsync) →
      (b.graphN L (numThr (b.mlog L))).lab c = some (.join u) → r a c)
    (hc₃ : ∀ a c u, (b.graphN L (numThr (b.mlog L))).lab a = some (.early u) →
      (b.graphN L (numThr (b.mlog L))).lab c = some (.spawn u .unsync) → r a c) :
    b.CommonPoVia r L (numThr (b.mlog L)) := by
  obtain ⟨G, hG⟩ : ∃ G, G = b.graphN L (numThr (b.mlog L)) := ⟨_, rfl⟩
  rw [← hG] at hr hc₁ hc₂ hc₃
  -- the steps of a path along `r`
  have P : ∀ a c, G.po a c → Relation.TransGen (fun x y => r x y ∧ G.mem x ∧ G.mem y) a c :=
    fun a c h => transGen_mono (fun x y h => ⟨hr x y (.inl h), (Graph.mem_of_poStep h).1,
      (Graph.mem_of_poStep h).2⟩) h
  have K : ∀ a c, r a c → G.mem a → G.mem c →
      Relation.TransGen (fun x y => r x y ∧ G.mem x ∧ G.mem y) a c :=
    fun a c h ha hc => .single ⟨h, ha, hc⟩
  have spawnEv : ∀ a c u kd, G.lab a = some (.spawn u kd) → c.tid = u → G.mem c →
      Relation.TransGen (fun x y => r x y ∧ G.mem x ∧ G.mem y) a c := by
    intro a c u kd ha hc hm
    cases kd with
    | sync => exact P _ _ (Graph.po_spawnE ha hc hm)
    | unsync => exact K _ _ (hc₁ a c u ha hc hm) (Graph.mem_of_lab ha) hm
  have spawnJoin : ∀ a c u kd, G.lab a = some (.spawn u kd) → G.lab c = some (.join u) →
      Relation.TransGen (fun x y => r x y ∧ G.mem x ∧ G.mem y) a c := by
    intro a c u kd ha hc
    cases kd with
    | sync => exact P _ _ (Graph.po_sjE ha hc)
    | unsync => exact K _ _ (hc₂ a c u ha hc) (Graph.mem_of_lab ha) (Graph.mem_of_lab hc)
  have earlySpawn : ∀ a c u kd, G.lab a = some (.early u) → G.lab c = some (.spawn u kd) →
      Relation.TransGen (fun x y => r x y ∧ G.mem x ∧ G.mem y) a c := by
    intro a c u kd ha hc
    cases kd with
    | sync => exact P _ _ (Graph.po_earlyE ha hc)
    | unsync => exact K _ _ (hc₃ a c u ha hc) (Graph.mem_of_lab ha) (Graph.mem_of_lab hc)
  have labSp : ∀ (j u : Tid) (kd : DropKind),
      b.lab ((j, .spawn u kd) : Ev E (Access X V b.AMd)) = some (.spawn (b.thr u) kd) := by
    intro j u kd; cases kd <;> rfl
  intro A d B e C hL hdep hd he
  rw [← hG]
  have hB : BarApart L := barApart_of_noBar hb
  have hnb : ¬ (d.2.isBarOrRdv = true ∧ e.2.isBarOrRdv = true) := fun h => by
    rw [hb d (by simp [hL])] at h; exact Bool.false_ne_true h.1
  have hA' : L = (A ++ d :: B) ++ e :: C := by rw [hL]
  have hdL : d ∈ L := by simp [hL]
  have heL : e ∈ L := by simp [hL]
  have htag : ∀ q ∈ b.mlog L, q.1 < numThr (b.mlog L) := fun q hq => lt_nthr hq
  have hLA : L = A ++ d :: (B ++ e :: C) := by rw [hL]; simp
  -- the two events
  have hlabd : G.lab (b.evAfter A d) = b.lab d := by
    have h := lab_evAfter (A := A) (B := B ++ e :: C) (n := numThr (b.mlog L)) (thr_lt_nthr hdL) hd
    rwa [← hLA, ← hG] at h
  have hlabe : G.lab (b.evAfter (A ++ d :: B) e) = b.lab e := by
    have h := lab_evAfter (A := A ++ d :: B) (B := C) (n := numThr (b.mlog L)) (thr_lt_nthr heL) he
    rwa [← hA', ← hG] at h
  have hmemd : G.mem (b.evAfter A d) :=
    Graph.mem_of_lab (l := (b.lab d).get hd) (by rw [hlabd]; simp)
  have hmeme : G.mem (b.evAfter (A ++ d :: B) e) :=
    Graph.mem_of_lab (l := (b.lab e).get he) (by rw [hlabe]; simp)
  have htd : (b.evAfter A d).tid = b.thr d.1 := rfl
  have hte : (b.evAfter (A ++ d :: B) e).tid = b.thr e.1 := rfl
  -- every labelled entry of the log has an event
  have ev : ∀ x ∈ L, (b.lab x).isSome → ∃ a, G.lab a = b.lab x ∧ G.mem a ∧ a.tid = b.thr x.1 :=
    fun x hx hxl => hG ▸ exists_ev hx hxl
  -- what the log before each says
  obtain ⟨⟨hdc, hdj⟩, hdp⟩ := hS A d (B ++ e :: C) hLA
  obtain ⟨⟨hec, hej⟩, hep⟩ := hS (A ++ d :: B) e C hA'
  have hsub : ∀ y ∈ A, y ∈ A ++ d :: B := fun y hy => List.mem_append_left _ hy
  have hmemA : ∀ y ∈ A ++ d :: B, y ∈ L := fun y hy => by rw [hA']; exact List.mem_append_left _ hy
  by_cases hde : d.1 = e.1
  · -- within a thread
    refine P _ _ (Graph.po_sbE (by rw [htd, hte, hde]) ?_ hmeme)
    simp only [evAfter, hde]
    have h1 : labCount b.plab (b.mlog [d]) (b.thr e.1) = 1 := by
      rw [labCount_mlog_single]; simp [hde, hd]
    rw [show A ++ d :: B = A ++ [d] ++ B by simp, labCount_mlog_append, labCount_mlog_append, h1]
    omega
  obtain ⟨t, htd', hte'⟩ := dep_iff.mp hdep
  -- no detach
  have norm : ∀ x ∈ L, (x.1 = t ∨ (∃ kd, x.2 = .spawn t kd) ∨ x.2 = .join t ∨
      (∃ why, x.2 = .badJoin t why) ∨ x.2 = .detach t) →
      x.1 = t ∨ (∃ kd, x.2 = .spawn t kd) ∨ x.2 = .join t ∨ ∃ why, x.2 = .badJoin t why := by
    intro x hx h
    rcases h with h | h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    · exact absurd h (hnd x hx t).1
  have cd := norm _ hdL (about_tag hB hdL heL hd hnb (global_of_lab he) htd' hte')
  have ce := norm _ heL (about_tag hB heL hdL he (fun h => hnb ⟨h.2, h.1⟩) (global_of_lab hd)
    hte' htd')
  obtain ⟨j, pd⟩ := d
  obtain ⟨k, pe⟩ := e
  simp only at hde htd hte hdc hdj hec hej hdp hep cd ce
  rcases cd with rfl | ⟨kd, rfl⟩ | rfl | ⟨wd, rfl⟩
  · -- `d` is an event of `t`
    rcases ce with rfl | ⟨kd', rfl⟩ | rfl | ⟨we, rfl⟩
    · exact absurd rfl hde
    · exact absurd (hdc.imp id fun ⟨u, kd, hu⟩ => ⟨u, kd, hsub _ hu⟩) hep
    · exact P _ _ (Graph.po_joinE (t := b.thr j) (by rw [hlabe]; rfl) htd hmemd)
    · cases we with
      | self | pending => simp at he
      | detached => exact absurd rfl (hnd _ heL _).2
      | absent => exact absurd (hdc.imp id fun ⟨u, kd, hu⟩ => ⟨u, kd, hsub _ hu⟩) hep
      | joined =>
        obtain ⟨u, hu⟩ := hep.resolve_left (by simp [hj0])
        obtain ⟨m, hml, -, -⟩ := ev _ (hmemA _ hu) (by simp)
        exact P _ _ ((Graph.po_joinE (t := b.thr j) (by rw [hml]; rfl) htd hmemd).trans
          (Graph.po_rejoinE (u := b.thr j) (by rw [hml]; rfl) (by rw [hlabe]; rfl)))
  · -- `d` spawns `t`
    have hsd : G.lab (b.evAfter A (j, .spawn t kd)) = some (.spawn (b.thr t) kd) := by
      rw [hlabd, labSp]
    rcases ce with rfl | ⟨kd', rfl⟩ | rfl | ⟨we, rfl⟩
    · exact spawnEv _ _ _ kd hsd hte hmeme
    · exact absurd (Or.inr ⟨j, kd, by simp⟩) hep
    · exact spawnJoin _ _ _ kd hsd (by rw [hlabe]; rfl)
    · cases we with
      | self | pending => simp at he
      | detached => exact absurd rfl (hnd _ heL _).2
      | absent => exact absurd (Or.inr ⟨j, kd, by simp⟩) hep
      | joined =>
        obtain ⟨u, hu⟩ := hep.resolve_left (by simp [hj0])
        obtain ⟨m, hml, -, -⟩ := ev _ (hmemA _ hu) (by simp)
        exact (spawnJoin _ _ _ kd hsd (by rw [hml]; rfl)).trans
          (P _ _ (Graph.po_rejoinE (u := b.thr t) (by rw [hml]; rfl) (by rw [hlabe]; rfl)))
  · -- `d` joins `t`
    rcases ce with rfl | ⟨kd', rfl⟩ | rfl | ⟨we, rfl⟩
    · exact absurd (Or.inr ⟨j, by simp⟩) hej
    · exact absurd (hdp.2.1.imp id fun ⟨u, kd, hu⟩ => ⟨u, kd, hsub _ hu⟩) hep
    · exact absurd (Or.inr ⟨j, by simp⟩) hep.2.2.1
    · cases we with
      | self | pending => simp at he
      | absent => exact absurd (hdp.2.1.imp id fun ⟨u, kd, hu⟩ => ⟨u, kd, hsub _ hu⟩) hep
      | joined =>
        exact P _ _ (Graph.po_rejoinE (u := b.thr t) (by rw [hlabd]; rfl) (by rw [hlabe]; rfl))
      | detached => exact absurd rfl (hnd _ heL _).2
  · -- `d` is a failed join of `t`
    cases wd with
    | self | pending => simp at hd
    | detached => exact absurd rfl (hnd _ hdL _).2
    | absent =>
      have hnt : k₀.has t = false := by
        cases h : k₀.has t with
        | false => rfl
        | true => exact absurd (.inl h) hdp
      have hed : G.lab (b.evAfter A (j, .badJoin t .absent)) = some (.early (b.thr t)) := by
        rw [hlabd]; rfl
      rcases ce with rfl | ⟨kd', rfl⟩ | rfl | ⟨we, rfl⟩
      · obtain ⟨u, kd, hu⟩ := hec.resolve_left (by simp [hnt])
        obtain ⟨m, hml, -, -⟩ := ev _ (hmemA _ hu) (by simp [labSp])
        rw [labSp] at hml
        exact (earlySpawn _ _ _ kd hed hml).trans (spawnEv _ _ _ kd hml hte hmeme)
      · exact earlySpawn _ _ _ kd' hed (by rw [hlabe, labSp])
      · obtain ⟨u, kd, hu⟩ := hep.2.1.resolve_left (by simp [hnt])
        obtain ⟨m, hml, -, -⟩ := ev _ (hmemA _ hu) (by simp [labSp])
        rw [labSp] at hml
        exact (earlySpawn _ _ _ kd hed hml).trans (spawnJoin _ _ _ kd hml (by rw [hlabe]; rfl))
      · cases we with
        | self | pending => simp at he
        | detached => exact absurd rfl (hnd _ heL _).2
        | absent => exact absurd (h1 A _ B _ C t .absent hL rfl rfl (by decide)) hde
        | joined =>
          obtain ⟨u, hu⟩ := hep.resolve_left (by simp [hj0])
          obtain ⟨v, kd, hv⟩ := spawn_of_join hS (hmemA _ hu) hnt
          obtain ⟨m₁, hm1, -, -⟩ := ev _ (hmemA _ hu) (by simp)
          obtain ⟨m₂, hm2, -, -⟩ := ev _ hv (by simp [labSp])
          rw [labSp] at hm2
          exact ((earlySpawn _ _ _ kd hed hm2).trans
            (spawnJoin _ _ _ kd hm2 (by rw [hm1]; rfl))).trans
            (P _ _ (Graph.po_rejoinE (u := b.thr t) (by rw [hm1]; rfl) (by rw [hlabe]; rfl)))
    | joined =>
      obtain ⟨u, hu⟩ := hdp.resolve_left (by simp [hj0])
      have hjb := LogShape.join_has hS hLA hu
      rcases ce with rfl | ⟨kd', rfl⟩ | rfl | ⟨we, rfl⟩
      · exact absurd (Or.inr ⟨u, hsub _ hu⟩) hej
      · exact absurd (hjb.imp id fun ⟨v, kd, hv⟩ => ⟨v, kd, hsub _ hv⟩) hep
      · exact absurd (Or.inr ⟨u, hsub _ hu⟩) hep.2.2.1
      · cases we with
        | self | pending => simp at he
        | absent => exact absurd (hjb.imp id fun ⟨v, kd, hv⟩ => ⟨v, kd, hsub _ hv⟩) hep
        | joined => exact absurd (h1 A _ B _ C t .joined hL rfl rfl (by decide)) hde
        | detached => exact absurd rfl (hnd _ heL _).2

/-- **The labelled entries of a log with the pool's shape, no barrier event and no detach, about a
common thread, are joined along `po ∪ rf ∪ cau`** (`Graph.porfcStep`), but for two failed joins of
one thread for one reason by two threads: `commonPoVia_of_shape`, whose edges of a spawn that orders
nothing are causal edges (`Lab.cauEdge`, its first three cases). -/
theorem commonPoCau_of_shape (hj0 : ∀ t, k₀.joinedB t = false)
    {L : List (Ev E (Access X V b.AMd))} (hS : LogShape k₀ L) (h1 : FailOnce L) (hb : NoBar L)
    (hnd : NoDetach L) : b.CommonPoVia (b.graph L).porfcStep L (numThr (b.mlog L)) :=
  commonPoVia_of_shape hj0 hS h1 hb hnd (fun _ _ h => .inl h)
    (fun a c u ha hc hm => by
      obtain ⟨lc, hlc⟩ := Option.isSome_iff_exists.mp hm
      exact .inr ⟨_, lc, ha, hlc, .inl ⟨u, rfl, hc⟩⟩)
    (fun _ _ u ha hc => .inr ⟨_, _, ha, hc, .inr (.inl ⟨u, rfl, rfl⟩)⟩)
    (fun _ _ u ha hc => .inr ⟨_, _, ha, hc, .inr (.inr (.inl ⟨u, rfl, rfl⟩))⟩)

/-! ### Facets and the causal edges

The graph's causal edges (`Graph.cau`) go forward in a log with the pool's shape (`cau_forward`).
Two labelled entries about a common facet (`aboutF`) are joined along `po ∪ rf ∪ cau`, but for a
pair ending at a failed join, which, the last entry of a run that ends at its first fault and a
sink of `po ∪ rf ∪ cau` (`failJoin_sink`), the edges into it (`IntoFail`) join
(`commonPoF_of_shape`). -/

omit [DecidableEq X] in
/-- An entry labelled as a spawn is one. -/
theorem lab_eq_spawn {x : Ev E (Access X V b.AMd)} {u : Nat} {kd : DropKind}
    (h : b.lab x = some (.spawn u kd)) : ∃ u', x.2 = .spawn u' kd ∧ b.thr u' = u := by
  obtain ⟨j, pe⟩ := x
  cases pe with
  | spawn t kd' =>
    simp [Binding.lab, Binding.plab, PoolEv.labVia] at h
    exact ⟨t, by rw [h.2], h.1⟩
  | mem a =>
    cases a <;> simp [Binding.lab, Binding.plab, PoolEv.labVia, Binding.alab, Access.lab,
      Lab.mapMd] at h
  | badJoin t why => cases why <;> simp [Binding.lab, Binding.plab, PoolEv.labVia] at h
  | ev e => cases h' : b.obs e <;> simp [Binding.lab, Binding.plab, PoolEv.labVia, h'] at h
  | rdv r e => cases e <;> simp [Binding.lab, Binding.plab, PoolEv.labVia] at h
  | test _ _ m => cases m <;> simp [Binding.lab, Binding.plab, PoolEv.labVia] at h
  | _ => simp [Binding.lab, Binding.plab, PoolEv.labVia] at h

omit [DecidableEq X] in
/-- An entry labelled as a join is one. -/
theorem lab_eq_join {x : Ev E (Access X V b.AMd)} {u : Nat} (h : b.lab x = some (.join u)) :
    ∃ u', x.2 = .join u' ∧ b.thr u' = u := by
  obtain ⟨j, pe⟩ := x
  cases pe with
  | join t =>
    simp [Binding.lab, Binding.plab, PoolEv.labVia] at h
    exact ⟨t, rfl, h⟩
  | mem a =>
    cases a <;> simp [Binding.lab, Binding.plab, PoolEv.labVia, Binding.alab, Access.lab,
      Lab.mapMd] at h
  | badJoin t why => cases why <;> simp [Binding.lab, Binding.plab, PoolEv.labVia] at h
  | ev e => cases h' : b.obs e <;> simp [Binding.lab, Binding.plab, PoolEv.labVia, h'] at h
  | spawn t kd => cases kd <;> simp [Binding.lab, Binding.plab, PoolEv.labVia] at h
  | arrive t m kd => cases kd <;> simp [Binding.lab, Binding.plab, PoolEv.labVia] at h
  | drop t m kd => cases kd <;> simp [Binding.lab, Binding.plab, PoolEv.labVia] at h
  | rdv r e => cases e <;> simp [Binding.lab, Binding.plab, PoolEv.labVia] at h
  | test _ _ m => cases m <;> simp [Binding.lab, Binding.plab, PoolEv.labVia] at h
  | _ => simp [Binding.lab, Binding.plab, PoolEv.labVia] at h

omit [DecidableEq X] in
/-- An entry labelled as a join attempted before a creation is a failed join that found its
thread absent. -/
theorem lab_eq_early {x : Ev E (Access X V b.AMd)} {u : Nat} (h : b.lab x = some (.early u)) :
    ∃ u', x.2 = .badJoin u' .absent ∧ b.thr u' = u := by
  obtain ⟨j, pe⟩ := x
  cases pe with
  | badJoin t why =>
    cases why <;> simp [Binding.lab, Binding.plab, PoolEv.labVia] at h
    exact ⟨t, rfl, h⟩
  | mem a =>
    cases a <;> simp [Binding.lab, Binding.plab, PoolEv.labVia, Binding.alab, Access.lab,
      Lab.mapMd] at h
  | ev e => cases h' : b.obs e <;> simp [Binding.lab, Binding.plab, PoolEv.labVia, h'] at h
  | spawn t kd => cases kd <;> simp [Binding.lab, Binding.plab, PoolEv.labVia] at h
  | arrive t m kd => cases kd <;> simp [Binding.lab, Binding.plab, PoolEv.labVia] at h
  | drop t m kd => cases kd <;> simp [Binding.lab, Binding.plab, PoolEv.labVia] at h
  | rdv r e => cases e <;> simp [Binding.lab, Binding.plab, PoolEv.labVia] at h
  | test _ _ m => cases m <;> simp [Binding.lab, Binding.plab, PoolEv.labVia] at h
  | _ => simp [Binding.lab, Binding.plab, PoolEv.labVia] at h

omit [DecidableEq X] in
/-- An entry labelled as a detach is one. -/
theorem lab_eq_detach {x : Ev E (Access X V b.AMd)} {u : Nat} (h : b.lab x = some (.detach u)) :
    ∃ u', x.2 = .detach u' ∧ b.thr u' = u := by
  obtain ⟨j, pe⟩ := x
  cases pe with
  | detach t =>
    simp [Binding.lab, Binding.plab, PoolEv.labVia] at h
    exact ⟨t, rfl, h⟩
  | mem a =>
    cases a <;> simp [Binding.lab, Binding.plab, PoolEv.labVia, Binding.alab, Access.lab,
      Lab.mapMd] at h
  | badJoin t why => cases why <;> simp [Binding.lab, Binding.plab, PoolEv.labVia] at h
  | ev e => cases h' : b.obs e <;> simp [Binding.lab, Binding.plab, PoolEv.labVia, h'] at h
  | spawn t kd => cases kd <;> simp [Binding.lab, Binding.plab, PoolEv.labVia] at h
  | arrive t m kd => cases kd <;> simp [Binding.lab, Binding.plab, PoolEv.labVia] at h
  | drop t m kd => cases kd <;> simp [Binding.lab, Binding.plab, PoolEv.labVia] at h
  | rdv r e => cases e <;> simp [Binding.lab, Binding.plab, PoolEv.labVia] at h
  | test _ _ m => cases m <;> simp [Binding.lab, Binding.plab, PoolEv.labVia] at h
  | _ => simp [Binding.lab, Binding.plab, PoolEv.labVia] at h

omit [DecidableEq X] in
/-- An entry labelled as a join attempted after a join is a failed join that found its thread
joined or detached. -/
theorem lab_eq_rejoin {x : Ev E (Access X V b.AMd)} {u : Nat} (h : b.lab x = some (.rejoin u)) :
    ∃ u', (x.2 = .badJoin u' .joined ∨ x.2 = .badJoin u' .detached) ∧ b.thr u' = u := by
  obtain ⟨j, pe⟩ := x
  cases pe with
  | badJoin t why =>
    cases why <;> simp [Binding.lab, Binding.plab, PoolEv.labVia] at h
    · exact ⟨t, .inl rfl, h⟩
    · exact ⟨t, .inr rfl, h⟩
  | mem a =>
    cases a <;> simp [Binding.lab, Binding.plab, PoolEv.labVia, Binding.alab, Access.lab,
      Lab.mapMd] at h
  | ev e => cases h' : b.obs e <;> simp [Binding.lab, Binding.plab, PoolEv.labVia, h'] at h
  | spawn t kd => cases kd <;> simp [Binding.lab, Binding.plab, PoolEv.labVia] at h
  | arrive t m kd => cases kd <;> simp [Binding.lab, Binding.plab, PoolEv.labVia] at h
  | drop t m kd => cases kd <;> simp [Binding.lab, Binding.plab, PoolEv.labVia] at h
  | rdv r e => cases e <;> simp [Binding.lab, Binding.plab, PoolEv.labVia] at h
  | test _ _ m => cases m <;> simp [Binding.lab, Binding.plab, PoolEv.labVia] at h
  | _ => simp [Binding.lab, Binding.plab, PoolEv.labVia] at h

omit [DecidableEq X] in
/-- An entry labelled as an arrival or a drop is a barrier event: a barrier's arrival or drop, or
a rendezvous's arrival at a meeting. -/
theorem isBar_of_lab_arrive_drop {x : Ev E (Access X V b.AMd)} {β m : Nat} {kd : DropKind}
    (h : b.lab x = some (.arrive β m kd) ∨ b.lab x = some (.drop β m kd)) : x.2.isBarOrRdv = true := by
  obtain ⟨j, pe⟩ := x
  cases pe with
  | arrive => rfl
  | drop => rfl
  | rdv => rfl
  | mem a =>
    cases a <;> simp [Binding.lab, Binding.plab, PoolEv.labVia, Binding.alab, Access.lab,
      Lab.mapMd] at h
  | badJoin t why => cases why <;> simp [Binding.lab, Binding.plab, PoolEv.labVia] at h
  | ev e => cases h' : b.obs e <;> simp [Binding.lab, Binding.plab, PoolEv.labVia, h'] at h
  | spawn t kd => cases kd <;> simp [Binding.lab, Binding.plab, PoolEv.labVia] at h
  | test _ _ m => cases m <;> simp [Binding.lab, Binding.plab, PoolEv.labVia] at h
  | _ => simp [Binding.lab, Binding.plab, PoolEv.labVia] at h

/-- **A causal edge of a log's graph goes forward in the log** (`poolRunGraph_cau_lt` for a
binding's graph, its labels `Binding.plab`), for a log with the pool's shape and with no barrier
event: of the events of two labelled entries, the edge goes from the earlier entry to the later. A
thread's events and a join of it come after its spawn, a join that found it absent before its
spawn, a detach of it after its spawn, a failed join that found it joined or detached before a
detach of it, which needs it neither. -/
theorem cau_forward (hthr : Function.Injective b.thr) {L : List (Ev E (Access X V b.AMd))}
    (hS : LogShape k₀ L) (hb : NoBar L) {n : Nat}
    {A B A' B' : List (Ev E (Access X V b.AMd))} {x y : Ev E (Access X V b.AMd)}
    (hx : L = A ++ x :: B) (hy : L = A' ++ y :: B') (hxl : (b.lab x).isSome)
    (hyl : (b.lab y).isSome) (htx : b.thr x.1 < n) (hty : b.thr y.1 < n)
    (h : (b.graphN L n).cau (b.evAfter A x) (b.evAfter A' y)) : A.length < A'.length := by
  obtain ⟨la, lb, hla, hlb, hc⟩ := h
  have hla' : b.lab x = some la := by
    rw [← hla, hx]; exact (lab_evAfter (A := A) (B := B) htx hxl).symm
  have hlb' : b.lab y = some lb := by
    rw [← hlb, hy]; exact (lab_evAfter (A := A') (B := B') hty hyl).symm
  refine Nat.lt_of_not_le fun hle => ?_
  -- `y` is `x` or before it: the log before `x` covers the log before `y`
  obtain ⟨hsub, hyA⟩ : (∀ z ∈ A', z ∈ A) ∧ (y = x ∨ y ∈ A) := by
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · obtain ⟨M, hA, -⟩ := split_two (hy.symm.trans hx) hlt
      exact ⟨fun z hz => by rw [hA]; exact List.mem_append_left _ hz, .inr (by rw [hA]; simp)⟩
    · obtain ⟨hA, hxy, -⟩ := split_same (hy.symm.trans hx) heq
      exact ⟨fun z hz => hA ▸ hz, .inl hxy⟩
  have hxL : x ∈ L := by rw [hx]; simp
  obtain ⟨⟨-, -⟩, hxp⟩ := hS A x B hx
  obtain ⟨⟨hyc, -⟩, hyp⟩ := hS A' y B' hy
  -- an entry before `x`, not `x` itself, when the two labels differ
  have before : ∀ (hne : la ≠ lb), y ∈ A := fun hne => hyA.resolve_left fun he => by
    rw [he, hla'] at hlb'; exact hne (Option.some.inj hlb')
  rcases hc with ⟨u, rfl, hu⟩ | ⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩ | ⟨u, kd, rfl, rfl⟩ | ⟨u, rfl, rfl⟩ |
    ⟨β, m, ⟨hab, -⟩ | ⟨hab, -⟩⟩
  · -- a spawn that orders nothing before every event of its child
    obtain ⟨u', hx2, rfl⟩ := lab_eq_spawn hla'
    have hk : y.1 = u' := hthr (by simpa [evAfter] using hu)
    rw [hx2] at hxp
    exact hxp (hk ▸ hyc.imp id fun ⟨v, kd, hv⟩ => ⟨v, kd, hsub _ hv⟩)
  · -- a spawn that orders nothing before a join of its child
    obtain ⟨u', hx2, rfl⟩ := lab_eq_spawn hla'
    obtain ⟨u'', hy2, hu''⟩ := lab_eq_join hlb'
    obtain rfl := hthr hu''
    have hyA' := before (by simp)
    rw [hx2] at hxp
    rw [hy2] at hyp
    exact hxp (hyp.2.1.imp id fun ⟨v, kd, hv⟩ => ⟨v, kd, hsub _ hv⟩)
  · -- a join that found its thread absent before the thread's spawn
    obtain ⟨u', hx2, rfl⟩ := lab_eq_early hla'
    obtain ⟨u'', hy2, hu''⟩ := lab_eq_spawn hlb'
    obtain rfl := hthr hu''
    have hyA' := before (by simp)
    rw [hx2] at hxp
    exact hxp (.inr ⟨y.1, .unsync, by rw [← hy2]; exact hyA'⟩)
  · -- a spawn before a detach of its thread
    obtain ⟨u', hx2, rfl⟩ := lab_eq_spawn hla'
    obtain ⟨u'', hy2, hu''⟩ := lab_eq_detach hlb'
    obtain rfl := hthr hu''
    have hyA' := before (by simp)
    rw [hx2] at hxp
    rw [hy2] at hyp
    exact hxp (hyp.1.imp id fun ⟨v, kd, hv⟩ => ⟨v, kd, hsub _ hv⟩)
  · -- a detach before a failed join that found its thread joined or detached
    obtain ⟨u', hx2, rfl⟩ := lab_eq_detach hla'
    obtain ⟨u'', hy2, hu''⟩ := lab_eq_rejoin hlb'
    obtain rfl := hthr hu''
    rw [hx2] at hxp
    rcases hy2 with hy2 | hy2 <;> rw [hy2] at hyp
    · exact hxp.2.1 (hyp.imp id fun ⟨v, hv⟩ => ⟨v, hsub _ hv⟩)
    · exact hxp.2.2 (hyp.imp id fun ⟨v, hv⟩ => ⟨v, hsub _ hv⟩)
  all_goals
    -- an arrival or a drop: a barrier event, which the log has none of
    have := hb _ hxL
    rw [isBar_of_lab_arrive_drop (by rw [hla', hab]; first | exact .inl rfl | exact .inr rfl)] at this
    cases this

/-- **A labelled event of a log's graph is the event of an entry with its label.** -/
theorem lab_entry {L : List (Ev E (Access X V b.AMd))} {n : Nat}
    (htag : ∀ q ∈ b.mlog L, q.1 < n) {c : Eid} {l : Lab Md X V O}
    (h : (b.graphN L n).lab c = some l) :
    ∃ A y B, L = A ++ y :: B ∧ b.lab y = some l ∧ b.evAfter A y = c := by
  have hm : (b.graphN L n).mem c := Graph.mem_of_lab h
  have hc : c.idx < labCount b.plab (b.mlog L) c.tid := by
    rw [← len_graphN htag]; exact (Graph.mem_iff c).mp hm
  obtain ⟨A, y, B, rfl, hy, hyt, hyc⟩ := exists_entry hc
  have hev : b.evAfter A y = c := by
    obtain ⟨ct, ci⟩ := c
    simp only at hyt hyc
    simp only [evAfter, hyt, hyc]
  refine ⟨A, y, B, rfl, ?_, hev⟩
  have hty : b.thr y.1 < n := htag (b.thr y.1, y.2) (List.mem_map.mpr ⟨y, by simp, rfl⟩)
  have := lab_evAfter (A := A) (B := B) (n := n) hty hy
  rw [hev, h] at this
  exact this.symm

variable (b) in
/-- **The edges into a log's last failed join**: from every other event to the event of the last
entry, when that entry is a failed join. Under truncation a failed join ends the run
(`PostUB.FaultRun.stop_failLast`) and its event is a sink of `po ∪ rf ∪ cau` (`failJoin_sink`), so these
edges close no cycle (`acyclic_intoFail`); they order the failed join after every event, which
the graph does not do for the events of a thread that a failed join found detached. -/
def IntoFail (L : List (Ev E (Access X V b.AMd))) : Rel := fun a c =>
  a ≠ c ∧ ∃ A x, L = A ++ [x] ∧ x.2.isBadJoin = true ∧ c = b.evAfter A x

/-- **The event of a log's last entry, a failed join, is a sink of `po ∪ rf ∪ cau`**, for a log
with the pool's shape and no barrier event: it is the last event of its thread and writes nothing,
and the edges a failed join's label may start, to a creation of the thread it found absent or from
a join of its own thread, would need such a creation or join before it, which its shape excludes. -/
theorem failJoin_sink (hthr : Function.Injective b.thr) {L A : List (Ev E (Access X V b.AMd))}
    {x : Ev E (Access X V b.AMd)} (hL : L = A ++ [x]) (hx : x.2.isBadJoin = true)
    (hS : LogShape k₀ L) (hW : (b.graph L).Wf) (c : Eid) :
    ¬ (b.graph L).porfcStep (b.evAfter A x) c := by
  intro h
  replace h : ((b.graph L).poStep (b.evAfter A x) c ∨ (b.graph L).rfE (b.evAfter A x) c) ∨
      (b.graph L).cau (b.evAfter A x) c := h
  have htag : ∀ q ∈ b.mlog L, q.1 < numThr (b.mlog L) := fun q hq => lt_nthr hq
  have hxL : x ∈ L := by rw [hL]; simp
  -- the event's label is the entry's
  obtain ⟨la, hla⟩ : ∃ la, (b.graph L).lab (b.evAfter A x) = some la := by
    rcases h with h | ⟨la, -, hla, -⟩
    · exact Option.isSome_iff_exists.mp (Graph.mem_of_porfStep hW (b := c) h).1
    · exact ⟨la, hla⟩
  have hlen : (b.graph L).len (b.thr x.1) = labCount b.plab (b.mlog A) (b.thr x.1) +
      labCount b.plab (b.mlog [x]) (b.thr x.1) := by
    rw [show (b.graph L).len (b.thr x.1) = (b.graphN L (numThr (b.mlog L))).len (b.thr x.1) from rfl,
      len_graphN htag, hL, labCount_mlog_append]
  have hxl : (b.lab x).isSome := by
    refine Classical.byContradiction fun hn => ?_
    have h0 : b.lab x = none := by simpa using hn
    have hm := (Graph.mem_iff _).mp (Graph.mem_of_lab hla)
    rw [labCount_mlog_single_zero (.inr h0)] at hlen
    simp only [evAfter] at hm
    omega
  have hla' : b.lab x = some la := by
    have := lab_evAfter (A := A) (B := []) (n := numThr (b.mlog L)) (thr_lt_nthr hxL) hxl
    rw [← hL] at this
    rw [← this]; exact hla
  have hx1 : labCount b.plab (b.mlog [x]) (b.thr x.1) = 1 := by
    rw [labCount_mlog_single]; simp [hxl]
  -- an entry with another label than `x`'s is before `x`
  have entry : ∀ {c : Eid} {l : Lab Md X V O}, (b.graph L).lab c = some l → l ≠ la →
      ∃ y ∈ A, b.lab y = some l := by
    intro c l hc hne
    obtain ⟨A₁, y, B₁, hL₁, hy, -⟩ := lab_entry htag hc
    have hyL : y ∈ A ++ [x] := by rw [← hL, hL₁]; simp
    rcases List.mem_append.mp hyL with hyA | hyx
    · exact ⟨y, hyA, hy⟩
    · rw [List.mem_singleton.mp hyx, hla'] at hy
      exact absurd (Option.some.inj hy).symm hne
  obtain ⟨⟨-, hxj⟩, hxp⟩ := hS A x [] hL
  obtain ⟨j, pe⟩ := x
  cases pe with
  | badJoin u why =>
    simp only at hxj hxp hla' hlen hx1 entry
    -- the label: a join attempted before a creation, or after a join or a detach
    have hlab : (why = .absent ∧ la = .early (b.thr u)) ∨ la = .rejoin (b.thr u) := by
      cases why <;> simp [Binding.lab, Binding.plab, PoolEv.labVia] at hla' hxl
      · exact .inl ⟨rfl, hla'.symm⟩
      · exact .inr hla'.symm
      · exact .inr hla'.symm
    -- a creation of the thread found absent, before it
    have noSpawn : ∀ c kd, why = .absent → la = .early (b.thr u) →
        (b.graph L).lab c ≠ some (.spawn (b.thr u) kd) := by
      intro c kd hw hle hc
      subst hw
      obtain ⟨y, hyA, hy⟩ := entry hc (by rw [hle]; simp)
      obtain ⟨u', hy2, hu'⟩ := lab_eq_spawn hy
      obtain rfl := hthr hu'
      exact hxp (.inr ⟨y.1, kd, by rw [← hy2]; exact hyA⟩)
    rcases h with (h | h) | ⟨la', lb, ha, hb', hc⟩
    · -- program order
      obtain ⟨la', lb, ha, hb', he⟩ := h
      rw [hla] at ha
      obtain rfl := Option.some.inj ha
      rcases he with ⟨ht, hi⟩ | h2 | h3 | ⟨v, h4, -⟩ | ⟨v, h5, h5'⟩ | ⟨v, h6, -⟩ |
        ⟨β, m, ⟨h7, -⟩ | ⟨h7, -⟩⟩
      · have hm := (Graph.mem_iff c).mp (Graph.mem_of_lab hb')
        rw [← ht] at hm
        simp only [evAfter] at ht hi hm
        rw [hlen, hx1] at hm
        omega
      · rcases hlab with ⟨-, h⟩ | h <;> rw [h] at h2 <;> cases h2
      · obtain ⟨y, hyA, hy⟩ := entry hb'
          (by rw [h3]; rcases hlab with ⟨-, h⟩ | h <;> rw [h] <;> simp)
        obtain ⟨u', hy2, hu'⟩ := lab_eq_join (by rw [hy, h3])
        have hj : u' = j := hthr (by rw [hu']; rfl)
        subst hj
        exact hxj (.inr ⟨y.1, by rw [← hy2]; exact hyA⟩)
      · rcases hlab with ⟨-, h⟩ | h <;> rw [h] at h4 <;> cases h4
      · rcases hlab with ⟨hw, h⟩ | h <;> rw [h] at h5
        · obtain rfl : v = b.thr u := by cases h5; rfl
          exact noSpawn c .sync hw h (by rw [hb', h5'])
        · cases h5
      · rcases hlab with ⟨-, h⟩ | h <;> rw [h] at h6 <;> cases h6
      · rcases hlab with ⟨-, h⟩ | h <;> rw [h] at h7 <;> cases h7
      · rcases hlab with ⟨-, h⟩ | h <;> rw [h] at h7 <;> cases h7
    · -- reads-from: the event writes nothing
      obtain ⟨l, hl, hw⟩ := (hW.rf_dom c _ h).2.1
      rw [hla] at hl
      obtain rfl := Option.some.inj hl
      rcases hlab with ⟨-, h⟩ | h <;> rw [h] at hw <;> cases hw
    · -- a causal edge
      rw [hla] at ha
      obtain rfl := Option.some.inj ha
      rcases hc with ⟨v, h1, -⟩ | ⟨v, h2, -⟩ | ⟨v, h3, h3'⟩ | ⟨v, k, h4, -⟩ | ⟨v, h5, -⟩ |
        ⟨β, m, ⟨h6, -⟩ | ⟨h6, -⟩⟩
      · rcases hlab with ⟨-, h⟩ | h <;> rw [h] at h1 <;> cases h1
      · rcases hlab with ⟨-, h⟩ | h <;> rw [h] at h2 <;> cases h2
      · rcases hlab with ⟨hw, h⟩ | h <;> rw [h] at h3
        · obtain rfl : v = b.thr u := by cases h3; rfl
          exact noSpawn c .unsync hw h (by rw [hb', h3'])
        · cases h3
      · rcases hlab with ⟨-, h⟩ | h <;> rw [h] at h4 <;> cases h4
      · rcases hlab with ⟨-, h⟩ | h <;> rw [h] at h5 <;> cases h5
      all_goals rcases hlab with ⟨-, h⟩ | h <;> rw [h] at h6 <;> cases h6
  | _ => simp [PoolEv.isBadJoin] at hx

/-- **The edges into a log's last failed join close no cycle**: a log with the pool's shape whose
graph has `po ∪ rf ∪ cau` acyclic keeps it so with them (`failJoin_sink`, `acyclic_union_sink`). -/
theorem acyclic_intoFail (hthr : Function.Injective b.thr) {L : List (Ev E (Access X V b.AMd))}
    (hS : LogShape k₀ L) (hW : (b.graph L).Wf)
    (hac : Acyclic (fun a c => (b.graph L).porfcStep a c ∧ (b.graph L).mem a ∧
      (b.graph L).mem c)) :
    Acyclic (fun a c => ((b.graph L).porfcStep a c ∨ b.IntoFail L a c) ∧ (b.graph L).mem a ∧
      (b.graph L).mem c) := by
  by_cases hf : ∃ A x, L = A ++ [x] ∧ x.2.isBadJoin = true
  · obtain ⟨A, x, hL, hx⟩ := hf
    refine Acyclic.mono (fun a c h => ⟨h.1.imp id fun ⟨hne, A', x', hL', _, hc⟩ => ?_, h.2⟩)
      (acyclic_union_sink (G := b.graph L) (f := b.evAfter A x) hac
        fun c _ h => failJoin_sink hthr hL hx hS hW c h)
    obtain ⟨rfl, h2⟩ := List.append_inj' (hL'.symm.trans hL) rfl
    obtain rfl : x' = x := by simpa using h2
    exact ⟨hc, hc ▸ hne⟩
  · refine Acyclic.mono (fun a c h => ⟨h.1.resolve_right ?_, h.2⟩) hac
    rintro ⟨-, A, x, hL, hx, -⟩
    exact hf ⟨A, x, hL, hx⟩

variable (b) in
/-- **Every labelled or global failed join is alone in its move**: the moves of a run have it
(`failsAlone_of_stopMoves`), a failed join of another thread, or one for another join of its
thread pending, being the whole of a wake-up's answer. -/
def FailsAlone (ms : List (Tid × List (Ev E (Access X V b.AMd)))) : Prop :=
  ∀ mv ∈ ms, ∀ x ∈ mv.2, x.2.isBadJoin = true → ((b.lab x).isSome ∨ x.2.global = true) →
    mv.2 = [x]

omit [DecidableEq X] in
/-- **An entry whose event is a log's last failed join's is that entry**: an earlier labelled entry
of the same model thread has an earlier event. -/
theorem last_of_evAfter {L U W A : List (Ev E (Access X V b.AMd))} {e x : Ev E (Access X V b.AMd)}
    (hL : L = U ++ e :: W) (hA : L = A ++ [x]) (he : (b.lab e).isSome)
    (hev : b.evAfter U e = b.evAfter A x) : W = [] ∧ U = A ∧ e = x := by
  have ht := congrArg Eid.tid hev
  have hi := congrArg Eid.idx hev
  simp only [evAfter] at ht hi
  rcases List.eq_nil_or_concat W with rfl | ⟨W', y, rfl⟩
  · obtain ⟨h1, h2⟩ := List.append_inj' (hL.symm.trans hA) rfl
    exact ⟨rfl, h1, by simpa using h2⟩
  · exfalso
    have h1 : U ++ e :: W' ++ [y] = A ++ [x] := by rw [← hA, hL]; simp
    obtain ⟨hA', -⟩ := List.append_inj' h1 rfl
    have := labCount_lt_append (b := b) (A := U) (B := e :: W') (List.mem_cons_self ..) rfl he
    rw [show U ++ e :: W' = A from hA'] at this
    rw [ht] at this hi
    omega

/-- **A step between blocks along `po ∪ rf ∪ cau` and the edges into the log's last failed join is
one along `po ∪ rf ∪ cau`, or ends at a block that ends the log and that no such step leaves**, for
a log with the pool's shape whose labelled failed joins are alone in their blocks (`FailsAlone`):
the edges into the failed join end at its block, `[x]`, whose event is a sink of `po ∪ rf ∪ cau`
(`failJoin_sink`) and from which no edge into it starts. -/
theorem blockStepVia_intoFail (hthr : Function.Injective b.thr)
    {ms : List (Tid × List (Ev E (Access X V b.AMd)))} (hS : LogShape k₀ (logOf ms))
    (hW : (b.graph (logOf ms)).Wf) (hal : b.FailsAlone ms) {k₁ k₂ : Nat}
    (h : b.BlockStepVia (fun a c => (b.graph (logOf ms)).porfcStep a c ∨ b.IntoFail (logOf ms) a c)
      ms k₁ k₂) :
    b.BlockStepVia (b.graph (logOf ms)).porfcStep ms k₁ k₂ ∨
      ((∀ k, ¬ b.BlockStepVia (fun a c => (b.graph (logOf ms)).porfcStep a c ∨
          b.IntoFail (logOf ms) a c) ms k₂ k) ∧
        ∀ P β Q, ms = P ++ β :: Q → P.length = k₂ → logOf Q = []) := by
  obtain ⟨P₁, β₁, Q₁, P₂, β₂, Q₂, A₁, d, B₁, A₂, e, B₂, h₁, h₂, hk₁, hk₂, hne, hd₁, he₂, hd, he,
    hr⟩ := h
  rcases hr with hr | ⟨-, A, x, hL, hx, hc⟩
  · exact .inl ⟨P₁, β₁, Q₁, P₂, β₂, Q₂, A₁, d, B₁, A₂, e, B₂, h₁, h₂, hk₁, hk₂, hne, hd₁, he₂, hd,
      he, hr⟩
  right
  -- the step ends at the log's last entry, the failed join, alone in its block
  have hL₂ : logOf ms = (logOf P₂ ++ A₂) ++ e :: (B₂ ++ logOf Q₂) := by rw [h₂]; simp [he₂]
  obtain ⟨hV, hU, hex⟩ := last_of_evAfter hL₂ hL he hc
  subst hex
  obtain ⟨hB₂, hQ₂⟩ := List.append_eq_nil_iff.mp hV
  have hβ₂ : β₂.2 = [e] :=
    hal β₂ (by rw [h₂]; simp) e (by rw [he₂]; simp) hx (.inl he)
  have hA₂ : A₂ = [] := by
    rw [he₂] at hβ₂
    cases A₂ with
    | nil => rfl
    | cons _ _ => simp at hβ₂
  subst hA₂
  refine ⟨fun k hst => ?_, fun P β Q hms hP => ?_⟩
  · obtain ⟨P₁', β₁', Q₁', P₂', β₂', Q₂', A₁', d', B₁', A₂', e', B₂', h₁', -, hk₁', -, -, hd₁',
      -, -, -, hr'⟩ := hst
    obtain ⟨hPP, hββ, -⟩ := split_same (h₁'.symm.trans h₂) (hk₁'.trans hk₂.symm)
    rw [hββ, hβ₂] at hd₁'
    have hA₁' : A₁' = [] := by
      cases A₁' with
      | nil => rfl
      | cons _ _ => simp at hd₁'
    have hd' : d' = e := by
      subst hA₁'
      simp only [List.nil_append, List.cons.injEq] at hd₁'
      exact hd₁'.1.symm
    have hsrc : b.evAfter (logOf P₁' ++ A₁') d' = b.evAfter A e := by rw [hA₁', hd', hPP, ← hU]
    rcases hr' with hr' | ⟨hne', A', x', hL', -, hc'⟩
    · exact failJoin_sink hthr hL hx hS hW _ (by rw [← hsrc]; exact hr')
    · obtain ⟨hAA, h2⟩ := List.append_inj' (hL'.symm.trans hL) rfl
      have hxx : x' = e := by simpa using h2
      rw [hAA, hxx] at hc'
      exact hne' (hsrc.trans hc'.symm)
  · obtain ⟨-, -, hQQ⟩ := split_same (hms.symm.trans h₂) (hP.trans hk₂.symm)
    rw [hQQ]
    exact hQ₂

/-- **Blocks acyclic along `po ∪ rf ∪ cau` stay acyclic with the edges into the log's last failed
join**, for a log with the pool's shape whose labelled failed joins are alone in their blocks:
such an edge ends at a block that no step leaves (`blockStepVia_intoFail`), so it lies on no
cycle. -/
theorem blockAcyclic_intoFail (hthr : Function.Injective b.thr)
    {ms : List (Tid × List (Ev E (Access X V b.AMd)))} (hS : LogShape k₀ (logOf ms))
    (hW : (b.graph (logOf ms)).Wf) (hal : b.FailsAlone ms)
    (hA : ∀ k, ¬ Relation.TransGen (b.BlockStepVia (b.graph (logOf ms)).porfcStep ms) k k) :
    ∀ k, ¬ Relation.TransGen (b.BlockStepVia (fun a c => (b.graph (logOf ms)).porfcStep a c ∨
      b.IntoFail (logOf ms) a c) ms) k k := by
  have key : ∀ a c, Relation.TransGen (b.BlockStepVia (fun a c =>
      (b.graph (logOf ms)).porfcStep a c ∨ b.IntoFail (logOf ms) a c) ms) a c →
      Relation.TransGen (b.BlockStepVia (b.graph (logOf ms)).porfcStep ms) a c ∨
        ∀ k, ¬ b.BlockStepVia (fun a c => (b.graph (logOf ms)).porfcStep a c ∨
          b.IntoFail (logOf ms) a c) ms c k := by
    intro a c h
    induction h with
    | single h => exact (blockStepVia_intoFail hthr hS hW hal h).imp .single fun h => h.1
    | tail _ h ih =>
      rcases ih with ih | ih
      · exact (blockStepVia_intoFail hthr hS hW hal h).imp (fun h' => .tail ih h') fun h => h.1
      · exact absurd h (ih _)
  have first : ∀ a c, Relation.TransGen (b.BlockStepVia (fun a c =>
      (b.graph (logOf ms)).porfcStep a c ∨ b.IntoFail (logOf ms) a c) ms) a c →
      ∃ d, b.BlockStepVia (fun a c => (b.graph (logOf ms)).porfcStep a c ∨
        b.IntoFail (logOf ms) a c) ms a d := by
    intro a c h
    induction h with
    | single h => exact ⟨_, h⟩
    | tail _ _ ih => exact ih
  intro k hk
  rcases key k k hk with h | h
  · exact hA k h
  · obtain ⟨c, hc⟩ := first k k hk
    exact h c hc

variable (b) in
/-- **The barrier pairs of the log order**: the event of a labelled barrier entry before the event
of a later labelled barrier entry that depends on it (about a common thread or barrier). The part
of the kept log order (`KeptLog`) that the bridges along facets keep: the other pairs it keeps, with
a detach, a failed join or a spawn that orders nothing, are causal edges, about no common facet, or
edges into the log's last failed join (`commonPoFB_of_shape`). -/
def KeptBar (L : List (Ev E (Access X V b.AMd))) : Rel := fun a c =>
  ∃ A d B e C, L = A ++ d :: B ++ e :: C ∧ d.2.isBarOrRdv = true ∧ e.2.isBarOrRdv = true ∧
    dep d e = true ∧ (b.lab d).isSome ∧ (b.lab e).isSome ∧ a = b.evAfter A d ∧
    c = b.evAfter (A ++ d :: B) e

/-- **The labelled entries of a log with the pool's shape whose barriers are no thread, about a
common facet, are joined along `po ∪ rf ∪ cau`, the edges into the log's last failed join and the
barrier pairs of the log order** (`KeptBar`), when every failed join is the log's last entry
(`FailLast`, which truncation gives): no `NoDetach`, no `SyncSpawns`, no `hK`. Two barrier events
about a common facet are a step of `KeptBar`. Otherwise two entries about `t`'s own facet are of
`t`, its spawn or a join of it (a detach of `t` by another thread is not about it; a barrier event
about its barrier's own facet has no partner that is not a barrier event, `BarApart`), ordered by
program order and the spawn's causal edges as in `commonPoVia_of_shape`; two entries about `t`'s
claim are its spawn, joins or detaches of it, ordered by `sjE` or its causal counterpart and the
spawn's causal edge to a detach, the shape excluding the other orders. A failed join is the last
entry, reached along the edges into it. -/
theorem commonPoFB_of_shape {L : List (Ev E (Access X V b.AMd))} (hS : LogShape k₀ L)
    (hB : BarApart L) (hfl : FailLast L) :
    b.CommonPoDep aboutF (fun a c => (b.graph L).porfcStep a c ∨ b.IntoFail L a c ∨
      b.KeptBar L a c) L (numThr (b.mlog L)) := by
  obtain ⟨G, hG⟩ : ∃ G, G = b.graphN L (numThr (b.mlog L)) := ⟨_, rfl⟩
  have hGg : b.graph L = G := hG.symm
  -- the steps of a path
  have P : ∀ a c, G.po a c → Relation.TransGen (fun x y =>
      (G.porfcStep x y ∨ b.IntoFail L x y ∨ b.KeptBar L x y) ∧ G.mem x ∧ G.mem y) a c :=
    fun a c h => transGen_mono (fun x y h => ⟨.inl (.inl (.inl h)), (Graph.mem_of_poStep h).1,
      (Graph.mem_of_poStep h).2⟩) h
  have K : ∀ a c, G.cau a c → Relation.TransGen (fun x y =>
      (G.porfcStep x y ∨ b.IntoFail L x y ∨ b.KeptBar L x y) ∧ G.mem x ∧ G.mem y) a c :=
    fun a c h => .single ⟨.inl (.inr h), (Graph.mem_of_cau h).1, (Graph.mem_of_cau h).2⟩
  have spawnEv : ∀ a c u kd, G.lab a = some (.spawn u kd) → c.tid = u → G.mem c →
      Relation.TransGen (fun x y =>
        (G.porfcStep x y ∨ b.IntoFail L x y ∨ b.KeptBar L x y) ∧ G.mem x ∧ G.mem y) a c := by
    intro a c u kd ha hc hm
    cases kd with
    | sync => exact P _ _ (Graph.po_spawnE ha hc hm)
    | unsync =>
      obtain ⟨lc, hlc⟩ := Option.isSome_iff_exists.mp hm
      exact K _ _ ⟨_, lc, ha, hlc, .inl ⟨u, rfl, hc⟩⟩
  have spawnJoin : ∀ a c u kd, G.lab a = some (.spawn u kd) → G.lab c = some (.join u) →
      Relation.TransGen (fun x y =>
        (G.porfcStep x y ∨ b.IntoFail L x y ∨ b.KeptBar L x y) ∧ G.mem x ∧ G.mem y) a c := by
    intro a c u kd ha hc
    cases kd with
    | sync => exact P _ _ (Graph.po_sjE ha hc)
    | unsync => exact K _ _ ⟨_, _, ha, hc, .inr (.inl ⟨u, rfl, rfl⟩)⟩
  have labSp : ∀ (j u : Tid) (kd : DropKind),
      b.lab ((j, .spawn u kd) : Ev E (Access X V b.AMd)) = some (.spawn (b.thr u) kd) := by
    intro j u kd; cases kd <;> rfl
  intro A d B e C hL hdep hd he
  rw [hGg, ← hG]
  have hA' : L = (A ++ d :: B) ++ e :: C := by rw [hL]
  have hdL : d ∈ L := by simp [hL]
  have heL : e ∈ L := by simp [hL]
  have hLA : L = A ++ d :: (B ++ e :: C) := by rw [hL]; simp
  have hlabd : G.lab (b.evAfter A d) = b.lab d := by
    have h := lab_evAfter (A := A) (B := B ++ e :: C) (n := numThr (b.mlog L)) (thr_lt_nthr hdL) hd
    rwa [← hLA, ← hG] at h
  have hlabe : G.lab (b.evAfter (A ++ d :: B) e) = b.lab e := by
    have h := lab_evAfter (A := A ++ d :: B) (B := C) (n := numThr (b.mlog L)) (thr_lt_nthr heL) he
    rwa [← hA', ← hG] at h
  have hmemd : G.mem (b.evAfter A d) :=
    Graph.mem_of_lab (l := (b.lab d).get hd) (by rw [hlabd]; simp)
  have hmeme : G.mem (b.evAfter (A ++ d :: B) e) :=
    Graph.mem_of_lab (l := (b.lab e).get he) (by rw [hlabe]; simp)
  have htd : (b.evAfter A d).tid = b.thr d.1 := rfl
  have hte : (b.evAfter (A ++ d :: B) e).tid = b.thr e.1 := rfl
  -- a failed join is last: the edge into it
  by_cases hef : e.2.isBadJoin = true
  · obtain rfl : C = [] := hfl (A ++ d :: B) e C hA' hef
    refine .single ⟨.inr (.inl ⟨fun h => ?_, A ++ d :: B, e, hA', hef, rfl⟩), hmemd, hmeme⟩
    have ht := congrArg Eid.tid h
    have hi := congrArg Eid.idx h
    simp only [evAfter] at ht hi
    rw [ht] at hi
    have := labCount_lt_append (b := b) (A := A) (B := d :: B) (List.mem_cons_self ..)
      ht hd
    omega
  by_cases hdf : d.2.isBadJoin = true
  · exact absurd (hfl A d (B ++ e :: C) hLA hdf) (by simp)
  obtain ⟨⟨hdc, hdj⟩, hdp⟩ := hS A d (B ++ e :: C) hLA
  obtain ⟨⟨hec, hej⟩, hep⟩ := hS (A ++ d :: B) e C hA'
  have hsub : ∀ y ∈ A, y ∈ A ++ d :: B := fun y hy => List.mem_append_left _ hy
  by_cases hde : d.1 = e.1
  · -- within a thread
    refine P _ _ (Graph.po_sbE (by rw [htd, hte, hde]) ?_ hmeme)
    simp only [evAfter, hde]
    have h1 : labCount b.plab (b.mlog [d]) (b.thr e.1) = 1 := by
      rw [labCount_mlog_single]; simp [hde, hd]
    rw [show A ++ d :: B = A ++ [d] ++ B by simp, labCount_mlog_append, labCount_mlog_append, h1]
    omega
  obtain ⟨s, hds, hes⟩ : ∃ s, aboutF s d = true ∧ aboutF s e = true := exists_of_not_apart hdep
  -- two barrier events: a step of the barrier pairs of the log order
  by_cases hbb : d.2.isBarOrRdv = true ∧ e.2.isBarOrRdv = true
  · exact .single ⟨.inr (.inr ⟨A, d, B, e, C, hL, hbb.1, hbb.2,
      dep_iff.mpr ⟨s.tid, about_of_aboutF hds, about_of_aboutF hes⟩, hd, he, rfl, rfl⟩),
      hmemd, hmeme⟩
  -- a barrier or meeting event about a thread's own facet with an entry that is no barrier event
  -- is the thread's: its object is no thread and is named by no other event (`BarApart`)
  have barOwn : ∀ x ∈ L, ∀ y ∈ L, x.2.isBarOrRdv = true → (b.lab x).isSome → y.2.isBarOrRdv = false →
      y.2.global = false → ∀ t, aboutF (.own t) x = true → aboutF (.own t) y = true → x.1 = t := by
    intro x hx y hy hxb hxl hyb hyg t htx hty
    have hax := about_of_aboutF (s := .own t) htx
    have hay := about_of_aboutF (s := .own t) hty
    simp only [Facet.tid] at hax hay
    obtain ⟨i, q⟩ := x
    cases q with
    | arrive c n kd | leave c n | drop c n kd | rdv c e =>
      simp only [about, PoolEv.names, Bool.or_eq_true, beq_iff_eq] at hax
      refine hax.resolve_right fun hct => ?_
      subst hct
      obtain ⟨h1, h2⟩ := hB _ hx c rfl y hy
      have h3 := h2 hyb hyg
      simp [about, h1, h3] at hay
    | test c n m =>
      cases m with
      | none => simp [Binding.lab, Binding.plab, PoolEv.labVia] at hxl
      | some m =>
        simp only [about, PoolEv.names, Bool.or_eq_true, beq_iff_eq] at hax
        refine hax.resolve_right fun hct => ?_
        subst hct
        obtain ⟨h1, h2⟩ := hB _ hx c rfl y hy
        have h3 := h2 hyb hyg
        simp [about, h1, h3] at hay
    | newBar c | badBar c why | free c =>
      simp [Binding.lab, Binding.plab, PoolEv.labVia] at hxl
    | _ => simp [PoolEv.isBarOrRdv] at hxb
  have hnb : ∀ {p q : Bool}, ¬ (p = true ∧ q = true) → p = true → q = false := by
    intro p q h hp; cases q
    · rfl
    · exact absurd ⟨hp, rfl⟩ h
  have hdb : d.2.isBarOrRdv = true → d.1 = s.tid ∨ ∃ t, s = .claim t := fun h => by
    cases s with
    | own t => exact .inl (barOwn d hdL e heL h hd (hnb hbb h) (global_of_lab he) t hds hes)
    | claim t => exact .inr ⟨t, rfl⟩
  have heb : e.2.isBarOrRdv = true → e.1 = s.tid ∨ ∃ t, s = .claim t := fun h => by
    cases s with
    | own t =>
      exact .inl (barOwn e heL d hdL h he (hnb (fun h' => hbb ⟨h'.2, h'.1⟩) h) (global_of_lab hd) t
        hes hds)
    | claim t => exact .inr ⟨t, rfl⟩
  obtain ⟨j, pd⟩ := d
  obtain ⟨k, pe⟩ := e
  simp only at hde htd hte hdc hdj hec hej hdp hep hdb heb hdf hef
  cases s with
  | own t =>
    -- an entry of `t`, its spawn or a join of it
    have own : ∀ (i : Tid) (q : PoolEv E (Access X V b.AMd)), (q.isBarOrRdv = true → i = t) →
        q.isBadJoin = false → aboutF (.own t) (i, q) = true →
        i = t ∨ (∃ kd, q = .spawn t kd) ∨ q = .join t := by
      intro i q hqb hj h
      cases hq : q.isBarOrRdv
      case true => exact .inl (hqb hq)
      simp only [aboutF, Bool.and_eq_true, Bool.not_eq_true'] at h
      rcases about_cases hq (PoolEv.global_eq_false hq hj) h.1 with h' | h' | h' | ⟨why, h'⟩ | h'
      · exact .inl h'
      · exact .inr (.inl h')
      · exact .inr (.inr h')
      · rw [h'] at hj; cases hj
      · by_cases hi : i = t
        · exact .inl hi
        · rw [h'] at h; simp [PoolEv.detaches, hi] at h
    rcases own j pd (fun h => (hdb h).resolve_right (by simp)) (by simpa using hdf) hds with
      rfl | ⟨kd, rfl⟩ | rfl <;>
      rcases own k pe (fun h => (heb h).resolve_right (by simp)) (by simpa using hef) hes with
        rfl | ⟨kd', rfl⟩ | rfl
    · exact absurd rfl hde
    · exact absurd (hdc.imp id fun ⟨u, kd, hu⟩ => ⟨u, kd, hsub _ hu⟩) hep
    · exact P _ _ (Graph.po_joinE (t := b.thr j) (by rw [hlabe]; rfl) htd hmemd)
    · exact spawnEv _ _ _ kd (by rw [hlabd, labSp]) hte hmeme
    · exact absurd (Or.inr ⟨j, kd, by simp⟩) hep
    · exact spawnJoin _ _ _ kd (by rw [hlabd, labSp]) (by rw [hlabe]; rfl)
    · exact absurd (Or.inr ⟨j, by simp⟩) hej
    · exact absurd (hdp.2.1.imp id fun ⟨u, kd, hu⟩ => ⟨u, kd, hsub _ hu⟩) hep
    · exact absurd (Or.inr ⟨j, by simp⟩) hep.2.2.1
  | claim t =>
    -- its spawn, a join or a detach of it
    have claim : ∀ (i : Tid) (q : PoolEv E (Access X V b.AMd)), (b.lab (i, q)).isSome →
        q.isBadJoin = false → aboutF (.claim t) (i, q) = true →
        (∃ kd, q = .spawn t kd) ∨ q = .join t ∨ q = .detach t := by
      intro i q hq hj h
      cases q with
      | spawn u kd =>
        simp [aboutF, PoolEv.claims, PoolEv.global] at h
        exact .inl ⟨kd, by rw [h]⟩
      | join u =>
        simp [aboutF, PoolEv.claims, PoolEv.global] at h
        exact .inr (.inl (by rw [h]))
      | detach u =>
        simp [aboutF, PoolEv.claims, PoolEv.global] at h
        exact .inr (.inr (by rw [h]))
      | badJoin u why => simp [PoolEv.isBadJoin] at hj
      | badBar c why => simp [Binding.lab, Binding.plab, PoolEv.labVia] at hq
      | _ => simp [aboutF, PoolEv.claims, PoolEv.global] at h
    rcases claim j pd hd (by simpa using hdf) hds with ⟨kd, rfl⟩ | rfl | rfl <;>
      rcases claim k pe he (by simpa using hef) hes with ⟨kd', rfl⟩ | rfl | rfl
    · exact absurd (Or.inr ⟨j, kd, by simp⟩) hep
    · exact spawnJoin _ _ _ kd (by rw [hlabd, labSp]) (by rw [hlabe]; rfl)
    · exact K _ _ ⟨_, _, by rw [hlabd, labSp], by rw [hlabe]; rfl,
        .inr (.inr (.inr (.inl ⟨_, kd, rfl, rfl⟩)))⟩
    · exact absurd (hdp.2.1.imp id fun ⟨u, kd, hu⟩ => ⟨u, kd, hsub _ hu⟩) hep
    · exact absurd (Or.inr ⟨j, by simp⟩) hep.2.2.1
    · exact absurd (Or.inr ⟨j, by simp⟩) hep.2.1
    · exact absurd (hdp.1.imp id fun ⟨u, kd, hu⟩ => ⟨u, kd, hsub _ hu⟩) hep
    · exact absurd (Or.inr ⟨j, by simp⟩) hep.2.2.2
    · exact absurd (Or.inr ⟨j, by simp⟩) hep.2.2

/-- **The labelled entries of a log with the pool's shape and no barrier event, about a common
facet, are joined along `po ∪ rf ∪ cau` and the edges into the log's last failed join**
(`commonPoFB_of_shape`, with no barrier pair). -/
theorem commonPoF_of_shape {L : List (Ev E (Access X V b.AMd))} (hS : LogShape k₀ L)
    (hb : NoBar L) (hfl : FailLast L) :
    b.CommonPoDep aboutF (fun a c => (b.graph L).porfcStep a c ∨ b.IntoFail L a c) L
      (numThr (b.mlog L)) :=
  (commonPoFB_of_shape hS (barApart_of_noBar hb) hfl).mono fun a c h =>
    h.imp id fun h => h.resolve_right fun ⟨_, d, _, _, _, hL, hd, _⟩ => by
      rw [hb d (by rw [hL]; simp)] at hd; cases hd

omit [DecidableEq X] in
/-- **The unlabelled entries of a log with the pool's shape whose barrier events are all labelled
and with no global event are about their own thread only**: a thread's unobservable events and its
self-joins. Every other event that names a thread is labelled, a spawn and an arrival of either
kind, a detach and a failed join or detach included, but a failed join for another join of its
thread pending, which is global (`PoolEv.global`). The barrier events left out, a barrier's
creation, a barrier fault, a test that found its phase open, a free, a rendezvous's creation and a
quit (`PoolEv.isBarOrRdv` counts rendezvous events), are unlabelled and about their object
(`FVM.Tests.Memory.Binding.RunPo`, `not_unlabOwn_logA`); a global event is unlabelled and about
every thread. -/
theorem unlabOwn_of_labBar {L : List (Ev E (Access X V b.AMd))} (hS : LogShape k₀ L)
    (hb : ∀ e ∈ L, e.2.isBarOrRdv = true → (b.lab e).isSome) (hg : ∀ e ∈ L, e.2.global = false) :
    b.UnlabOwn L := by
  intro x hx hl t ht
  obtain ⟨A, B, hL⟩ := List.append_of_mem hx
  have hsx := hS A x B hL
  have hxb : x.2.isBarOrRdv = false := by
    cases h : x.2.isBarOrRdv
    · rfl
    · have := hb x hx h; rw [hl] at this; cases this
  obtain ⟨j, pe⟩ := x
  rcases about_cases hxb (hg _ hx) ht with h | ⟨kd, rfl⟩ | rfl | ⟨why, rfl⟩ | rfl
  · exact h.symm
  · cases kd <;> simp at hl
  · simp at hl
  · cases why with
    | self => exact hsx.2
    | pending => exact absurd (hg _ hx) (by simp [PoolEv.global, JoinFail.global])
    | _ => simp at hl
  · simp at hl

omit [DecidableEq X] in
/-- **The unlabelled entries of a log with the pool's shape, no barrier event and no global event
are about their own thread only** (`unlabOwn_of_labBar`). -/
theorem unlabOwn_of_shape {L : List (Ev E (Access X V b.AMd))} (hS : LogShape k₀ L)
    (hb : NoBar L) (hg : ∀ e ∈ L, e.2.global = false) : b.UnlabOwn L :=
  unlabOwn_of_labBar hS (fun e he h => by rw [hb e he] at h; cases h) hg

omit [DecidableEq X] in
/-- **The unlabelled entries of a log with the pool's shape, no barrier event and no global event
are about their thread's own facet only**: a thread's unobservable events, and its self-joins,
which read nothing of its claim (`PoolEv.claims`). -/
theorem unlabOwnF_of_shape {L : List (Ev E (Access X V b.AMd))} (hS : LogShape k₀ L)
    (hb : NoBar L) (hg : ∀ e ∈ L, e.2.global = false) : b.UnlabOwnBy Facet.own aboutF L := by
  intro x hx hl s hs
  have hU := unlabOwn_of_shape hS hb hg x hx hl
  cases s with
  | own t => exact congrArg Facet.own (hU t (about_of_aboutF hs))
  | claim t =>
    obtain ⟨j, pe⟩ := x
    have hxb := hb _ hx
    have hxg := hg _ hx
    cases pe with
    | badJoin u why =>
      cases why <;> simp_all [aboutF, PoolEv.claims, PoolEv.global, JoinFail.global, Binding.lab,
        Binding.plab, PoolEv.labVia]
    | spawn u kd => cases kd <;> simp [Binding.lab, Binding.plab, PoolEv.labVia] at hl
    | _ => simp_all [aboutF, PoolEv.claims, PoolEv.global, PoolEv.isBarOrRdv]

end Order

/-! ## The two judgements on the pool's runs -/

variable {C R : Type}

omit [DecidableEq X] in
/-- **A program over requests never requests a detach**: its steps end in a request's answer, an
end, a spawn or a join. -/
theorem prog_noDetachReq (p : RProg Q C R) (pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q) :
    (b.prog p pick).NoDetachReq := by
  intro i c o s l nx s' h t c' hq
  subst hq
  have h2 : T.ret [] (b.stepRes pick o s (p.step i c)) =
      T.ret l (.ok (.block (.detach t c')), s') := h
  injection h2 with _ h4
  cases hact : p.step i c with
  | req q' kk => rw [hact] at h4; simp only [stepRes] at h4; split at h4 <;> simp at h4
  | done r => rw [hact] at h4; simp [stepRes] at h4
  | spawn c₀ kk => rw [hact] at h4; simp [stepRes] at h4
  | join t kk => rw [hact] at h4; simp [stepRes] at h4
  | await q' r kk => rw [hact] at h4; simp [stepRes] at h4

omit [DecidableEq X] in
/-- **The spawns of a program over requests all order**: its steps' spawns are of kind `sync`. -/
theorem prog_syncSpawns (p : RProg Q C R) (pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q) :
    (b.prog p pick).SyncSpawns := by
  intro i c o s l c₀ s₀ k s' h
  have h2 : T.ret [] (b.stepRes pick o s (p.step i c)) =
      T.ret l (.ok (.spawn c₀ s₀ k .unsync), s') := h
  injection h2 with _ h4
  cases hact : p.step i c with
  | req q' kk => rw [hact] at h4; simp only [stepRes] at h4; split at h4 <;> simp at h4
  | done r => rw [hact] at h4; simp [stepRes] at h4
  | spawn c₀ kk => rw [hact] at h4; simp [stepRes] at h4
  | join t kk => rw [hact] at h4; simp [stepRes] at h4
  | await q' r kk => rw [hact] at h4; simp [stepRes] at h4

omit [DecidableEq X] in
/-- **The answer to a step emits no labelled failed join**: its own and memory events are no
failed join, and the fault it may end in is a join of the thread itself (`Fault.evs`), whose event
is unlabelled. -/
theorem answer_badJoin {σ μ ε : Type} {p : Prog σ μ ε E C R (Access X V b.AMd)}
    {k k' : Cfg σ μ E C R} {l : List (Ev E (Access X V b.AMd))} {i : Tid} {th : Thr σ μ E C R}
    {l₀ : List E} {r : Except ε (Next σ μ C R)} {s' : σ} {res : Except (Fault ε) Unit}
    (ha : k.answer p i th l₀ (r, s') = .ret l (res, k')) :
    ∀ x ∈ l, x.2.isBadJoin = true → b.lab x = none := by
  have h1 := ownEvs_tag (M := Access X V b.AMd) p i l₀ k.mem (p.L.get s')
  have own : ∀ x ∈ tagEv i l₀ ++ tagMem p i k.mem (p.L.get s'), x.2.isBadJoin = false :=
    fun x hx => by
      rcases (h1 x hx).2 with ⟨y, hy⟩ | ⟨a, hy⟩ <;> simp [hy, PoolEv.isBadJoin]
  intro x hx hj
  cases r with
  | error e =>
    simp only [Cfg.answer, T.ret.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, -, -⟩ := ha
    rw [own x hx] at hj; cases hj
  | ok nx =>
    simp only [Cfg.answer] at ha
    split at ha
    · rename_i f _
      simp only [T.ret.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, -, -⟩ := ha
      rcases List.mem_append.mp hx with hx | hx
      · rw [own x hx] at hj; cases hj
      · cases f with
        | join t =>
          simp only [Fault.evs, List.mem_singleton] at hx
          subst hx
          rfl
        | _ => simp [Fault.evs] at hx
    · simp only [T.ret.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, -, -⟩ := ha
      rcases List.mem_append.mp hx with hx | hx
      · rw [own x hx] at hj; cases hj
      · cases nx with
        | spawn c₀ s₀ k kd =>
          simp only [Next.evs, List.mem_singleton] at hx
          subst hx
          simp [PoolEv.isBadJoin] at hj
        | _ => simp [Next.evs] at hx

omit [DecidableEq X] in
/-- **The answer to a step emits no global event**: its own and memory events, a spawn's event and
the failed join of the thread itself that a join fault adds (`Fault.evs`) are about the thread or
the one it names only. -/
theorem answer_global {σ μ ε : Type} {p : Prog σ μ ε E C R (Access X V b.AMd)}
    {k k' : Cfg σ μ E C R} {l : List (Ev E (Access X V b.AMd))} {i : Tid} {th : Thr σ μ E C R}
    {l₀ : List E} {r : Except ε (Next σ μ C R)} {s' : σ} {res : Except (Fault ε) Unit}
    (ha : k.answer p i th l₀ (r, s') = .ret l (res, k')) :
    ∀ x ∈ l, x.2.global = false := by
  have h1 := ownEvs_tag (M := Access X V b.AMd) p i l₀ k.mem (p.L.get s')
  have own : ∀ x ∈ tagEv i l₀ ++ tagMem p i k.mem (p.L.get s'), x.2.global = false :=
    fun x hx => by
      rcases (h1 x hx).2 with ⟨y, hy⟩ | ⟨a, hy⟩ <;> simp [hy, PoolEv.global]
  intro x hx
  cases r with
  | error e =>
    simp only [Cfg.answer, T.ret.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, -, -⟩ := ha
    exact own x hx
  | ok nx =>
    simp only [Cfg.answer] at ha
    split at ha
    · rename_i f _
      simp only [T.ret.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, -, -⟩ := ha
      rcases List.mem_append.mp hx with hx | hx
      · exact own x hx
      · cases f with
        | join t =>
          simp only [Fault.evs, List.mem_singleton] at hx
          subst hx
          rfl
        | _ => simp [Fault.evs] at hx
    · simp only [T.ret.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, -, -⟩ := ha
      rcases List.mem_append.mp hx with hx | hx
      · exact own x hx
      · cases nx with
        | spawn c₀ s₀ k kd =>
          simp only [Next.evs, List.mem_singleton] at hx
          subst hx
          rfl
        | _ => simp [Next.evs] at hx

omit [DecidableEq X] in
/-- **A move's labelled or global failed join is the whole of its events**: a step's answer emits
none (`answer_badJoin`, `answer_global`), and a wake-up emits at most one event
(`Cfg.resume_length`). -/
theorem move_failsAlone {σ μ ε : Type} {p : Prog σ μ ε E C R (Access X V b.AMd)} {po : POrc}
    {k k' : Cfg σ μ E C R} {l : List (Ev E (Access X V b.AMd))} {i : Tid}
    {res : Except (Fault ε) Unit} (hm : move p po k i = some (.ret l (res, k'))) :
    ∀ x ∈ l, x.2.isBadJoin = true → ((b.lab x).isSome ∨ x.2.global = true) → l = [x] := by
  intro x hx hj hl
  unfold move at hm
  cases hth : k.get i with
  | none => simp [hth] at hm
  | some th =>
    simp only [hth] at hm
    cases hst : th.status with
    | done r => simp [hst] at hm
    | run c =>
      simp only [hst, Option.some.injEq] at hm
      cases hr : (p.step i c).run (po.thr i) (k.stateOf p th) with
      | div s => rw [hr] at hm; cases hm
      | ret l₁ q =>
        rw [hr] at hm
        obtain ⟨r, s'⟩ := q
        rcases hl with hl | hl
        · rw [answer_badJoin (b := b) hm x hx hj] at hl
          cases hl
        · rw [answer_global (b := b) hm x hx] at hl
          cases hl
    | blocked w =>
      simp only [hst] at hm
      have h1 := Cfg.resume_length hm
      match l, hx, h1 with
      | [y], hx, _ => rw [List.mem_singleton.mp hx]

omit [DecidableEq X] in
/-- **The moves of a run that ends at its first fault have their labelled or global failed joins
alone in their moves** (`move_failsAlone`). -/
theorem failsAlone_of_stopMoves {σ μ ε : Type} {p : Prog σ μ ε E C R (Access X V b.AMd)} {po : POrc}
    {k₀ : Cfg σ μ E C R} {ms : List (Tid × List (Ev E (Access X V b.AMd)))}
    (h : StopMoves (ε := ε) p po k₀ ms) : b.FailsAlone ms := fun mv hmv =>
  let ⟨_, _, _, hm⟩ := h.moves mv hmv
  move_failsAlone (b := b) hm

omit [DecidableEq X] in
/-- **The moves before the fault of a run that ends at its first fault have no global event**:
the fault of a stuck pool and a failed join for another join of its thread pending are faults,
every barrier event of a run without a fault is one that does not fault (`Reach.barOk_of_isBar`),
and such a run has no failed join (`Reach.badJoins`). -/
theorem stopMoves_noGlobal {σ μ ε : Type} {p : Prog σ μ ε E C R (Access X V b.AMd)} {po : POrc}
    {k₀ : Cfg σ μ E C R} {ms : List (Tid × List (Ev E (Access X V b.AMd)))}
    {mv : Tid × List (Ev E (Access X V b.AMd))} (hms : StopMoves (ε := ε) p po k₀ (ms ++ [mv])) :
    ∀ x ∈ logOf ms, x.2.global = false := by
  obtain ⟨ms₀, k, k', i, l, f, hr, -, -, he⟩ := hms
  obtain ⟨rfl, -⟩ := List.append_inj' he (by simp)
  intro x hx
  cases hg : x.2.global
  · rfl
  · exfalso
    obtain ⟨j, q⟩ := x
    cases q with
    | badBar c why =>
      rcases hr.reach.barOk_of_isBar _ hx rfl with ⟨c', hc'⟩ | ⟨r, e, he⟩
      · simp [PoolEv.barOk?] at hc'
      · cases he
    | badJoin u why => exact List.countP_eq_zero.mp hr.reach.badJoins _ hx rfl
    | _ => simp [PoolEv.global] at hg

omit [DecidableEq X] in
/-- **A log with no barrier event and its failed join last has its global entry, if any, last**:
a global entry is then a failed join for another join of its thread pending (`PoolEv.global`),
unlabelled, and no entry before it is global. A run that ends at its first fault, of a program that
never requests a barrier, is such a log (`PostUB.FaultRun.stop_noBar`,
`PostUB.FaultRun.stop_failLast`). -/
theorem global_last {L : List (Ev E (Access X V b.AMd))} (hnb : NoBar L) (hfl : FailLast L) :
    (∀ x ∈ L, x.2.global = false) ∨ ∃ L₀ x, L = L₀ ++ [x] ∧ b.lab x = none ∧
      x.2.isBadJoin = true ∧ x.2.global = true ∧ ∀ y ∈ L₀, y.2.global = false := by
  have hbj : ∀ x ∈ L, x.2.global = true → x.2.isBadJoin = true := fun x hx hg => by
    obtain ⟨j, q⟩ := x
    have hb := hnb _ hx
    cases q <;> simp_all [PoolEv.global, PoolEv.isBarOrRdv, PoolEv.isBadJoin]
  rcases Classical.em (∃ x ∈ L, x.2.global = true) with ⟨x, hx, hg⟩ | h
  · right
    obtain ⟨A, B, rfl⟩ := List.append_of_mem hx
    have hB := hfl A x B rfl (hbj x hx hg)
    subst hB
    refine ⟨A, x, rfl, ?_, hbj x hx hg, hg, fun y hy => ?_⟩
    · cases hl : b.lab x with
      | none => rfl
      | some l =>
        have := global_of_lab (b := b) (x := x) (by simp [hl])
        rw [this] at hg; cases hg
    · cases hy' : y.2.global
      · rfl
      · obtain ⟨A₁, A₂, rfl⟩ := List.append_of_mem hy
        have := hfl A₁ y (A₂ ++ [x]) (by simp) (hbj y (by simp) hy')
        simp at this
  · left
    intro x hx
    cases hx' : x.2.global
    · rfl
    · exact absurd ⟨x, hx, hx'⟩ h

omit [DecidableEq X] in
/-- **A run that ends at its first fault, with no barrier event, has a global entry only if its
fault is a failed join for another join of its thread pending**: its moves before the fault emit
no failed join (`Reach.badJoins`); a thread's error emits its step's events (`answer_global`), a
barrier fault its barrier event only, and a join fault its failed join, of the fault's reason
(`MoveFault.join`, `MoveFault.join_why`). So a caller that knows the run's fault discharges the
hypothesis of `stop_commonPo_of` and `stop_commonPoF_of` through `stop_noGlobal_of`. -/
theorem stop_noGlobal {σ μ ε : Type} {p : Prog σ μ ε E C R (Access X V b.AMd)} {po : POrc}
    {k₀ : Cfg σ μ E C R} {L : List (Ev E (Access X V b.AMd))} {i : Tid} {f : Fault ε}
    (h : PostUB.FaultRun .stop p po k₀ L i f) (hnb : NoBar L) (hf : ∀ t, f ≠ .join t .pending) :
    ∀ x ∈ L, x.2.global = false := by
  obtain ⟨l, k, l', k', hr, he, rfl⟩ := h
  intro x hx
  have hxb := hnb x hx
  obtain ⟨j, q⟩ := x
  cases hg : q.global
  · rfl
  exfalso
  have hj : q.isBadJoin = true := by
    cases q <;> simp_all [PoolEv.global, PoolEv.isBarOrRdv, PoolEv.isBadJoin]
  rcases List.mem_append.mp hx with hl | hl'
  · have h0 := hr.badJoins
    unfold badJoins at h0
    exact List.countP_eq_zero.mp h0 _ hl hj
  · cases f with
    | err e =>
      obtain ⟨th, c, l₁, s', hth, hst, hrun⟩ := he.err
      have ha : k.answer p i th l₁ (.error e, s') = .ret l' (.error (.err e), k') := by
        have h2 := he
        simp only [MoveFault, move, hth, hst, hrun, Cfg.answerT, Option.some.injEq] at h2
        exact h2
      have h3 : q.global = false := answer_global ha _ hl'
      rw [hg] at h3
      cases h3
    | bar c why =>
      obtain ⟨-, -, -, -, -, rfl, -⟩ := he.bar
      simp only [List.mem_singleton, Prod.mk.injEq] at hl'
      obtain ⟨-, rfl⟩ := hl'
      simp [PoolEv.isBadJoin] at hj
    | join t why =>
      have hlast := he.join_why
      rcases he.join with ⟨th, c, l₁, s', g, -, -, -, -, rfl, -⟩ | ⟨th, -, -, hw, -⟩
      · simp only [List.mem_append, tagEv, tagMem, tagAccs, List.mem_map,
          List.mem_singleton] at hl'
        rcases hl' with (⟨_, _, h⟩ | ⟨_, _, h⟩) | h
        · cases h; simp [PoolEv.isBadJoin] at hj
        · cases h; simp [PoolEv.isBadJoin] at hj
        · cases h; simp [PoolEv.global, JoinFail.global] at hg
      · have hs : ∃ w, l' = [(i, .badJoin t w)] := by
          rcases hw with ⟨-, rfl⟩ | ⟨_, -, -, rfl⟩ | ⟨_, -, -, rfl⟩ | ⟨_, -, -, -, -, rfl⟩ <;>
            exact ⟨_, rfl⟩
        obtain ⟨w, rfl⟩ := hs
        simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq,
          PoolEv.badJoin.injEq] at hlast
        obtain ⟨-, -, rfl⟩ := hlast
        simp only [List.mem_singleton, Prod.mk.injEq] at hl'
        obtain ⟨-, rfl⟩ := hl'
        have hw' : w = .pending := by cases w <;> simp_all [PoolEv.global, JoinFail.global]
        exact hf t (by rw [hw'])

omit [DecidableEq X] in
/-- **A run from one thread that ends at its first fault, of a program that never requests a
barrier, has no global entry unless its fault is a failed join for another join of its thread
pending** (`stop_noGlobal`, with no barrier event, `PostUB.FaultRun.stop_noBar`). -/
theorem stop_noGlobal_of {σ μ ε : Type} {p : Prog σ μ ε E C R (Access X V b.AMd)}
    (hp : p.NoBarReq) {po : POrc} {m : μ} {s₀ : σ} {c₀ : C} {L : List (Ev E (Access X V b.AMd))}
    {i : Tid} {f : Fault ε} (h : PostUB.FaultRun .stop p po (Cfg.init m s₀ c₀) L i f)
    (hf : ∀ t, f ≠ .join t .pending) : ∀ x ∈ L, x.2.global = false :=
  stop_noGlobal h (h.stop_noBar hp (Cfg.init_noBarWait _ _ _)) hf

/-- **The bridge's hypotheses hold of every run that ends at its first fault with no global
entry**, for every program whose steps never request a barrier or a detach and whose spawns all
order (`Prog.SyncSpawns`), started with one thread: such a run has at most one failed join (every
failed join is a fault, `PostUB.FaultRun.stop_failOnce`), no barrier event
(`PostUB.FaultRun.stop_noBar`), no detach (`PostUB.FaultRun.stop_noDetach`) and no spawn that
orders nothing (`PostUB.FaultRun.stop_syncSpawns`), and has the pool's shape. A run that ends at a
failed join for another join of its thread pending has a global entry, that failed join, which is
unlabelled and about every thread (`PoolEv.global`), so no `UnlabOwn`; its entries before it have
it (`global_last`, `unlabOwn_of_shape`). -/
theorem stop_commonPo_of {σ μ ε : Type} {p : Prog σ μ ε E C R (Access X V b.AMd)}
    (hp : p.NoBarReq) (hd : p.NoDetachReq) (hsp : p.SyncSpawns) {po : POrc} {m : μ} {s₀ : σ}
    {c₀ : C} {L : List (Ev E (Access X V b.AMd))} {i : Tid} {f : Fault ε}
    (h : PostUB.FaultRun .stop p po (Cfg.init m s₀ c₀) L i f)
    (hg : ∀ x ∈ L, x.2.global = false) : b.CommonPo L ∧ b.UnlabOwn L := by
  have hS : LogShape (Cfg.init (R := R) m s₀ c₀) L := PostUB.FaultRun.shape_init h
  have hnb : NoBar L := h.stop_noBar hp (Cfg.init_noBarWait _ _ _)
  exact ⟨commonPo_of_shape (Cfg.init_joinedB _ _ _) hS h.stop_failOnce hnb
    (h.stop_syncSpawns hsp) (h.stop_noDetach hd (Cfg.init_noDetach _ _ _)),
    unlabOwn_of_shape hS hnb hg⟩

/-- **The bridge's hypotheses hold of every run of a program over requests that ends at its first
fault with no global entry** (`stop_commonPo_of`: a program over requests never requests a barrier
or a detach, and its spawns all order). -/
theorem stop_commonPo {p : RProg Q C R} {pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q}
    {po : POrc} {c₀ : C} {L : List (Ev E (Access X V b.AMd))} {i : Tid} {f : Fault Err}
    (h : PostUB.FaultRun .stop (b.prog p pick) po (b.initCfg c₀) L i f)
    (hg : ∀ x ∈ L, x.2.global = false) : b.CommonPo L ∧ b.UnlabOwn L :=
  stop_commonPo_of (prog_noBarReq p pick) (prog_noDetachReq p pick) (prog_syncSpawns p pick) h hg

/-- **The bridge's hypotheses on the moves of every run that ends at its first fault**, for every
program whose steps never request a barrier or a detach and whose spawns all order, started with
one thread: the labelled entries of its log about a common thread are in program order
(`CommonPo`, as in `stop_commonPo_of`), and the unlabelled entries of its moves before the fault
are about their own thread (`UnlabOwn`), those moves having no global event
(`stopMoves_noGlobal`). The faulting move, which the bridges keep last
(`prefixReachable_wholeB_last_via`, `hM_of_faultSink_addrOk`), may be a failed join for another
join of its thread pending, about every thread. -/
theorem stopMoves_commonPo_of {σ μ ε : Type} {p : Prog σ μ ε E C R (Access X V b.AMd)}
    (hp : p.NoBarReq) (hd : p.NoDetachReq) (hsp : p.SyncSpawns) {po : POrc} {m : μ} {s₀ : σ}
    {c₀ : C} {ms : List (Tid × List (Ev E (Access X V b.AMd)))}
    {mv : Tid × List (Ev E (Access X V b.AMd))}
    (hms : StopMoves (ε := ε) p po (Cfg.init m s₀ c₀) (ms ++ [mv])) :
    b.CommonPo (logOf (ms ++ [mv])) ∧ b.UnlabOwn (logOf ms) := by
  obtain ⟨i, f, -, h⟩ := hms.faultRun
  have hS : LogShape (Cfg.init (R := R) m s₀ c₀) (logOf (ms ++ [mv])) :=
    PostUB.FaultRun.shape_init h
  have hnb : NoBar (logOf (ms ++ [mv])) := h.stop_noBar hp (Cfg.init_noBarWait _ _ _)
  refine ⟨commonPo_of_shape (Cfg.init_joinedB _ _ _) hS h.stop_failOnce hnb
    (h.stop_syncSpawns hsp) (h.stop_noDetach hd (Cfg.init_noDetach _ _ _)), ?_⟩
  have h' := hS
  rw [logOf_append] at h'
  exact unlabOwn_of_shape h'.of_append
    (fun e he => hnb e (by simp only [logOf_append]; exact List.mem_append_left _ he))
    (stopMoves_noGlobal hms)

/-- **The bridge's hypotheses along facets hold of every run that ends at its first fault with no
global entry**, for every program whose steps never request a barrier, started with one thread:
spawns of either kind and detaches included, its labelled entries about a common facet are joined
along `po ∪ rf ∪ cau` and the edges into its last failed join (`commonPoF_of_shape`: it has the
pool's shape, no barrier event, `PostUB.FaultRun.stop_noBar`, and its failed join last,
`PostUB.FaultRun.stop_failLast`), and its unlabelled entries are about their thread's own facet
only (`unlabOwnF_of_shape`). A run that ends at a failed join for another join of its thread
pending has that global entry last (`global_last`); the bridges below keep it last. -/
theorem stop_commonPoF_of {σ μ ε : Type} {p : Prog σ μ ε E C R (Access X V b.AMd)}
    (hp : p.NoBarReq) {po : POrc} {m : μ} {s₀ : σ} {c₀ : C} {L : List (Ev E (Access X V b.AMd))}
    {i : Tid} {f : Fault ε} (h : PostUB.FaultRun .stop p po (Cfg.init m s₀ c₀) L i f)
    (hg : ∀ x ∈ L, x.2.global = false) :
    b.CommonPoDep aboutF (fun a c => (b.graph L).porfcStep a c ∨ b.IntoFail L a c) L
        (numThr (b.mlog L)) ∧ b.UnlabOwnBy Facet.own aboutF L := by
  have hS : LogShape (Cfg.init (R := R) m s₀ c₀) L := PostUB.FaultRun.shape_init h
  have hnb : NoBar L := h.stop_noBar hp (Cfg.init_noBarWait _ _ _)
  exact ⟨commonPoF_of_shape hS hnb h.stop_failLast, unlabOwnF_of_shape hS hnb hg⟩

/-- **A report in order is a report as a whole under truncation**, for every program and start:
arbitrary continuation reports in order what truncation does (`rules_coincide`), and a log
consistent in order is consistent as a whole (`Cons.whole`). -/
theorem reports_whole_of_runModel {σ μ ε : Type} {p : Prog σ μ ε E C R (Access X V b.AMd)}
    {po : POrc} {k₀ : Cfg σ μ E C R} (h : PostUB.Reports (ε := ε) .arb b.runModel p po k₀) :
    PostUB.Reports (ε := ε) .stop b.wholeModel p po k₀ := by
  obtain ⟨L, i, f, hk, hr, hm⟩ := (b.rules_coincide p po k₀).mpr h
  exact ⟨L, i, f, hk, hr, Cons.whole hm⟩

/-- **The bridge along a dependency and a relation, the log's last entry unlabelled**: a log
consistent as a whole whose last entry is unlabelled, about whatever indices, whose other unlabelled
entries are about their thread's own index only and whose labelled entries about a common index
are joined along `r` (`CommonPoDep`) has a re-ordering keeping each index's order consistent in
order: the entries before the last re-ordered (`reorder_whole_dep`, an unlabelled entry not
changing the graph, `graphN_erase_unlab`), the last kept last. A failed join for another join of
its thread pending, unlabelled and about every thread (`PoolEv.global`), ends a run so
(`global_last`). -/
theorem prefixReachable_whole_dep_last (hte : b.model.TruncExact)
    (hext : ReadsEvents b.model.cons) (hthr : Function.Injective b.thr) {ι : Type}
    {own : Tid → ι} {ab : ι → Ev E (Access X V b.AMd) → Bool}
    (hown : ∀ e, ab (own e.1) e = true) (r : Rel) {L : List (Ev E (Access X V b.AMd))}
    {x : Ev E (Access X V b.AMd)} (hx : b.lab x = none) (hU : b.UnlabOwnBy own ab L)
    (hC : b.CommonPoDep ab r (L ++ [x]) (numThr (b.mlog (L ++ [x]))))
    (hr : Rel.Sub (b.graph (L ++ [x])).porfStep r)
    (hac : Acyclic (fun a c => r a c ∧ (b.graph (L ++ [x])).mem a ∧ (b.graph (L ++ [x])).mem c))
    (hw : b.WCons (L ++ [x])) : ∃ L', SameProj ab (L ++ [x]) L' ∧ b.Cons L' := by
  obtain ⟨hW, hc⟩ := hw
  have hG : ∀ (A : List (Ev E (Access X V b.AMd))) (N : Nat),
      b.graphN (A ++ [x]) N = b.graphN A N := fun A N => by
    rw [graphN_erase_unlab (A := A) (B := []) hx N, List.append_nil]
  have htag : ∀ q ∈ b.mlog L, q.1 < numThr (b.mlog (L ++ [x])) := fun q hq =>
    lt_nthr (by unfold Binding.mlog at hq ⊢; rw [List.map_append]; exact List.mem_append_left _ hq)
  have hC₀ : b.CommonPoDep ab r L (numThr (b.mlog (L ++ [x]))) := by
    intro A d B e C hL hde hd he
    have h := hC A d B e (C ++ [x]) (by rw [hL]; simp) hde hd he
    rwa [hG] at h
  obtain ⟨L₀', hs, hcons⟩ := reorder_whole_dep hte hthr hown (numThr (b.mlog (L ++ [x]))) r
    L.length L rfl htag hU hC₀ (by rw [← hG]; exact hr) (by rw [← hG]; exact hac)
    (by rw [← hG]; exact hW) (by rw [← hG]; exact hc)
  have hsx : SameProj ab (L ++ [x]) (L₀' ++ [x]) := hs.append [x]
  refine ⟨L₀' ++ [x], hsx, fun m => ?_⟩
  have hfull : (b.graphN ((L₀' ++ [x]).take m) (numThr (b.mlog (L ++ [x])))).Wf ∧
      b.model.cons (b.graphN ((L₀' ++ [x]).take m) (numThr (b.mlog (L ++ [x])))) := by
    by_cases hm : m ≤ L₀'.length
    · rw [List.take_append_of_le_length hm]; exact hcons m
    · rw [List.take_of_length_le (by simp; omega), hG]
      have h := hcons L₀'.length
      rwa [List.take_length] at h
  have hmem : ∀ y ∈ (L₀' ++ [x]).take m, y ∈ L ++ [x] := fun y hy =>
    mem_of_sameThreads (sameThreads_of_sameProj hown hsx) (List.mem_of_mem_take hy)
  have htag' : ∀ q ∈ b.mlog ((L₀' ++ [x]).take m),
      q.1 < numThr (b.mlog ((L₀' ++ [x]).take m)) := fun q hq => lt_nthr hq
  have hle : numThr (b.mlog ((L₀' ++ [x]).take m)) ≤ numThr (b.mlog (L ++ [x])) :=
    nthr_le_of fun q hq => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
      exact lt_nthr (List.mem_map.mpr ⟨y, hmem y hy, rfl⟩)
  exact graphN_shrink hext hle htag' hfull.1 hfull.2

/-- **Under truncation the whole-run judgement reports the undefined behaviour the in-order one
does**, for every program whose steps never request a barrier and whose runs with a `ub` fault are
closed under re-orderings that keep each facet's order (`ReinterleaveClosed SameFacets`), started
with one thread, under a truncation-exact model that reads only events, which keeps
`po ∪ rf ∪ cau` acyclic on its consistent graphs (`SplitModel.TruncExact.porfc_acyclic`), and model
threads that are the pool's. Spawns of either
kind and detaches included: the order such events impose on a run is in `po ∪ rf ∪ cau`, which the
model sees. A run with a `ub` fault consistent as a whole has a re-ordering keeping each facet's
order consistent in order (the bridge along `po ∪ rf ∪ cau` and the edges into the run's last
failed join, `prefixReachable_whole_dep`, whose hypotheses hold of the runs that end at their
first fault, `stop_commonPoF_of`, and `prefixReachable_whole_dep_last` for a run that ends at a
failed join for another join of its thread pending, global, kept last), which is a run with a `ub`
fault by the closure; conversely `reports_whole_of_runModel`.

The closure is the program's: a program over requests on a trivial guessing state whose operations
log at most one access has it under a binding whose join faults are `ub`
(`reinterleaveClosed_sameFacets`, so `reports_stop_whole_iff`). -/
theorem reports_stop_whole_iff_of [ModeClass Md] {σ μ ε : Type}
    {p : Prog σ μ ε E C R (Access X V b.AMd)} {po : POrc} {m : μ} {s₀ : σ} {c₀ : C}
    (hp : p.NoBarReq) (hcl : ReinterleaveClosed (ε := ε) SameFacets p po (Cfg.init m s₀ c₀))
    (hte : b.model.TruncExact) (hext : ReadsEvents b.model.cons) (hthr : Function.Injective b.thr) :
    PostUB.Reports (ε := ε) .stop b.wholeModel p po (Cfg.init m s₀ c₀) ↔
      PostUB.Reports (ε := ε) .arb b.runModel p po (Cfg.init m s₀ c₀) := by
  refine ⟨fun ⟨L, i, f, hk, hf, hm⟩ => ?_, reports_whole_of_runModel⟩
  have hS : LogShape (Cfg.init (R := R) m s₀ c₀) L := PostUB.FaultRun.shape_init hf
  have hnb : NoBar L := hf.stop_noBar hp (Cfg.init_noBarWait _ _ _)
  have hC := commonPoF_of_shape (b := b) hS hnb hf.stop_failLast
  have hac := acyclic_intoFail hthr hS hm.1
    (Acyclic.mono (fun _ _ h => h.1) (Graph.acyclic_porfc_iff.mp (hte.porfc_acyclic hm.1 hm.2.1)))
  obtain ⟨L', hs, hc⟩ : ∃ L', SameFacets L L' ∧ b.Cons L' := by
    rcases global_last (b := b) hnb hf.stop_failLast with hg | ⟨L₀, x, rfl, hx, -, -, hg⟩
    · exact prefixReachable_whole_dep hte hext hthr aboutF_own_tag _
        (unlabOwnF_of_shape hS hnb hg) hC (fun _ _ h => .inl (.inl h)) hac hm
    · -- the failed join for another join of its thread pending, global, kept last
      exact prefixReachable_whole_dep_last hte hext hthr aboutF_own_tag _ hx
        (unlabOwnF_of_shape hS.of_append (fun e he => hnb e (List.mem_append_left _ he)) hg) hC
        (fun _ _ h => .inl (.inl h)) hac hm
  obtain ⟨i', f', hk', hf'⟩ := hcl L L' i f hk (stop_arb hf) hs
  exact ⟨L', i', f', hk', hf', hc⟩

/-- **The graph of a log with no spawn that orders nothing, no detach and no barrier event has no
causal edge's end** (`Lab.isCausal`), so its `po ∪ rf ∪ cau` is its `po ∪ rf`
(`Graph.porfc_eq_porf_of`). -/
theorem not_has_isCausal {L : List (Ev E (Access X V b.AMd))} (hsy : SyncSpawns L)
    (hnd : NoDetach L) (hb : NoBar L) (e : Eid) : ¬ (b.graph L).has Lab.isCausal e := by
  rintro ⟨l, hl, hc⟩
  obtain ⟨A, y, B, rfl, hy, -⟩ := lab_entry (fun q hq => lt_nthr hq) hl
  have hyL : y ∈ A ++ y :: B := by simp
  cases l with
  | spawn u kd =>
    cases kd with
    | sync => simp [Lab.isCausal] at hc
    | unsync =>
      obtain ⟨u', hy2, -⟩ := lab_eq_spawn hy
      exact hsy y hyL u' hy2
  | detach u =>
    obtain ⟨u', hy2, -⟩ := lab_eq_detach hy
    exact (hnd y hyL u').1 hy2
  | arrive β n kd =>
    have := hb y hyL
    rw [isBar_of_lab_arrive_drop (.inl hy)] at this
    cases this
  | drop β n kd =>
    have := hb y hyL
    rw [isBar_of_lab_arrive_drop (.inr hy)] at this
    cases this
  | _ => simp [Lab.isCausal] at hc

omit [DecidableEq X] in
/-- **A program over requests on a trivial guessing state whose operations log at most one
access, under a binding whose join faults are `ub`, has its runs with a `ub` fault closed under
re-orderings that keep each facet's order** (`reinterleaveClosed_sameFacets`); it requests no
barrier, so none of its threads that has not faulted faults on a barrier. -/
theorem reinterleaveClosedF (hμ : ∀ m m' : b.μ, m = m')
    (hacc : ∀ {β : Type} (o : b.Op β) m v m', (b.acc o m v m').length ≤ 1)
    (hj : ∀ why, b.poolKinds.join why = .ub)
    (p : RProg Q C R) (pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q) (po : POrc) (c₀ : C) :
    ReinterleaveClosed (ε := Err) SameFacets (b.prog p pick) po (b.initCfg c₀) :=
  reinterleaveClosed_sameFacets (prog_blind hμ p pick) (prog_extFree p pick)
    (prog_oneEvent hacc p pick) (prog_quietEnds p pick) (Cfg.init_waitsOk _ _ _ _)
    (NoPoolEndAfterUB.of_noBarReq (prog_noBarReq p pick) hj (Cfg.init_noBarWait _ _ _))

/-- **Under truncation, the whole-run judgement reports the undefined behaviour the in-order one
does**, for every program over requests, under a truncation-exact model that reads only events, a
trivial guessing state, operations that log at most one access, join faults of kind `ub`, and model
threads that are the pool's. A run with a `ub` fault consistent as a whole has a re-ordering keeping
each facet's order consistent in order (the bridge along the causal edges,
`prefixReachable_whole_dep`, whose hypotheses hold of the runs that end at their first fault,
`stop_commonPoF_of`, with no causal edge in the graphs of a program over requests), which is a run
with a `ub` fault under arbitrary continuation (`reinterleaveClosed_sameFacets`); conversely a
report in order is one under truncation (`rules_coincide`), and a log consistent in order is
consistent as a whole.

What decides whether a program reports UB is the run up to its first fault: under arbitrary
continuation the whole-run judgement may also use the events after a fault, which this theorem
leaves out (`PostUB.Reach.arb_newBar`: a faulted thread may then create barriers, which the bridge
does not handle). -/
theorem reports_stop_whole_iff [ModeClass Md] {p : RProg Q C R}
    {pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q} {po : POrc} {c₀ : C}
    (hμ : ∀ m m' : b.μ, m = m')
    (hacc : ∀ {β : Type} (o : b.Op β) m v m', (b.acc o m v m').length ≤ 1)
    (hj : ∀ why, b.poolKinds.join why = .ub)
    (hte : b.model.TruncExact) (hext : ReadsEvents b.model.cons) (hthr : Function.Injective b.thr) :
    PostUB.Reports (ε := Err) .stop b.wholeModel (b.prog p pick) po (b.initCfg c₀) ↔
      PostUB.Reports (ε := Err) .arb b.runModel (b.prog p pick) po (b.initCfg c₀) :=
  reports_stop_whole_iff_of (prog_noBarReq p pick) (reinterleaveClosedF hμ hacc hj p pick po c₀)
    hte hext hthr

/-- **Under truncation the two judgements report the same undefined behaviour**, for every program
over requests (`reports_stop_whole_iff`, and `rules_coincide` on the in-order judgement). -/
theorem reports_stop_iff [ModeClass Md] {p : RProg Q C R}
    {pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q} {po : POrc} {c₀ : C}
    (hμ : ∀ m m' : b.μ, m = m')
    (hacc : ∀ {β : Type} (o : b.Op β) m v m', (b.acc o m v m').length ≤ 1)
    (hj : ∀ why, b.poolKinds.join why = .ub)
    (hte : b.model.TruncExact) (hext : ReadsEvents b.model.cons) (hthr : Function.Injective b.thr) :
    PostUB.Reports (ε := Err) .stop b.wholeModel (b.prog p pick) po (b.initCfg c₀) ↔
      PostUB.Reports (ε := Err) .stop b.runModel (b.prog p pick) po (b.initCfg c₀) :=
  (reports_stop_whole_iff hμ hacc hj hte hext hthr).trans
    (b.rules_coincide _ _ _).symm

/-! ## The bridge over whole steps, under truncation -/

omit [DecidableEq X] in
/-- **A step between two blocks of a log of moves is one between the same blocks with moves
appended.** -/
theorem BlockStepVia.append_right {r : Rel} {ms : List (Tid × List (Ev E (Access X V b.AMd)))}
    (Q : List (Tid × List (Ev E (Access X V b.AMd)))) {k₁ k₂ : Nat}
    (h : b.BlockStepVia r ms k₁ k₂) : b.BlockStepVia r (ms ++ Q) k₁ k₂ := by
  obtain ⟨P₁, β₁, Q₁, P₂, β₂, Q₂, A₁, d, B₁, A₂, e, B₂, h₁, h₂, h₃⟩ := h
  exact ⟨P₁, β₁, Q₁ ++ Q, P₂, β₂, Q₂ ++ Q, A₁, d, B₁, A₂, e, B₂, by rw [h₁]; simp,
    by rw [h₂]; simp, h₃⟩

/-- **The bridge over whole steps along a dependency and a relation, last moves unlabelled**: a log
of moves consistent as a whole whose last moves `N` hold unlabelled entries only, about whatever
indices, whose other unlabelled entries are about their thread's own index only and whose labelled
entries about a common index are joined along `r` (`CommonPoDep`) has a re-ordering of the moves
before `N`, keeping each index's order of the moves, `N` kept last, consistent in order:
`reorder_wholeB_dep` over the moves before `N`, whose entries do not change the graph
(`graphN_erase_unlab`). A run that ends at a failed join for another join of its thread pending,
global, alone in its move (`FailsAlone`), ends so. -/
theorem prefixReachable_wholeB_dep_last (hte : b.model.TruncExact)
    (hext : ReadsEvents b.model.cons) (hthr : Function.Injective b.thr) {ι : Type} [DecidableEq ι]
    {own : Tid → ι} {ab : ι → Ev E (Access X V b.AMd) → Bool} (hown : ∀ e, ab (own e.1) e = true)
    (r : Rel) {ms : List (Tid × List (Ev E (Access X V b.AMd)))}
    (N : List (Tid × List (Ev E (Access X V b.AMd)))) (hN : ∀ y ∈ logOf N, b.lab y = none)
    (htg : Tagged ms) (hU : b.UnlabOwnBy own ab (logOf ms))
    (hC : b.CommonPoDep ab r (logOf (ms ++ N)) (numThr (b.mlog (logOf (ms ++ N)))))
    (hr : Rel.Sub (b.graph (logOf (ms ++ N))).porfStep r)
    (hac : Acyclic (fun a c => r a c ∧ (b.graph (logOf (ms ++ N))).mem a ∧
      (b.graph (logOf (ms ++ N))).mem c))
    (hA : ∀ k, ¬ Relation.TransGen (b.BlockStepVia r (ms ++ N)) k k)
    (hw : b.WCons (logOf (ms ++ N))) :
    ∃ ms', SameProj (blockAboutBy ab own) (ms ++ N) ms' ∧ b.Cons (logOf ms') := by
  obtain ⟨hW, hc⟩ := hw
  have hG : ∀ (A M : List (Ev E (Access X V b.AMd))) (n : Nat), (∀ y ∈ M, b.lab y = none) →
      b.graphN (A ++ M) n = b.graphN A n := by
    intro A M n hM
    induction M with
    | nil => rw [List.append_nil]
    | cons y M ih =>
      rw [graphN_erase_unlab (A := A) (B := M) (hM y (List.mem_cons_self ..)) n]
      exact ih fun z hz => hM z (List.mem_cons_of_mem _ hz)
  have hlog : logOf (ms ++ N) = logOf ms ++ logOf N := logOf_append ms N
  have hGN : ∀ n, b.graphN (logOf (ms ++ N)) n = b.graphN (logOf ms) n := fun n => by
    rw [hlog]; exact hG _ _ n hN
  have htag : ∀ q ∈ b.mlog (logOf ms), q.1 < numThr (b.mlog (logOf (ms ++ N))) := fun q hq =>
    lt_nthr (by
      unfold Binding.mlog at hq ⊢
      rw [hlog, List.map_append]
      exact List.mem_append_left _ hq)
  have hC₀ : b.CommonPoDep ab r (logOf ms) (numThr (b.mlog (logOf (ms ++ N)))) := by
    intro A d B e C hL hde hd he
    have h := hC A d B e (C ++ logOf N) (by rw [hlog, hL]; simp) hde hd he
    rwa [hGN] at h
  have hlift : ∀ a c, Relation.TransGen (b.BlockStepVia r ms) a c →
      Relation.TransGen (b.BlockStepVia r (ms ++ N)) a c := by
    intro a c h
    induction h with
    | single h => exact .single (BlockStepVia.append_right N h)
    | tail _ h ih => exact .tail ih (BlockStepVia.append_right N h)
  obtain ⟨ms', hs, hcons, -⟩ := reorder_wholeB_dep hte hthr hown
    (numThr (b.mlog (logOf (ms ++ N)))) r ms.length ms rfl htg htag
    (FreshUnlabBy.of_unlabOwnBy hU) (hC₀.toU hU) (by rw [← hGN]; exact hr)
    (by rw [← hGN]; exact hac)
    (fun k hk => hA k (hlift k k hk))
    (by rw [← hGN]; exact hW) (by rw [← hGN]; exact hc)
  have hsN : SameProj (blockAboutBy ab own) (ms ++ N) (ms' ++ N) := SameProj.append hs N
  refine ⟨ms' ++ N, hsN, fun m => ?_⟩
  have hfull : (b.graphN ((logOf (ms' ++ N)).take m) (numThr (b.mlog (logOf (ms ++ N))))).Wf ∧
      b.model.cons (b.graphN ((logOf (ms' ++ N)).take m) (numThr (b.mlog (logOf (ms ++ N))))) := by
    rw [logOf_append ms' N, List.take_append,
      hG ((logOf ms').take m) ((logOf N).take (m - (logOf ms').length)) _
        (fun y hy => hN y (List.mem_of_mem_take hy))]
    exact hcons m
  have hmem : ∀ y ∈ (logOf (ms' ++ N)).take m, y ∈ logOf (ms ++ N) := fun y hy =>
    mem_of_sameThreads (sameThreads_of_sameProj hown (SameProj.logOf_blockAboutBy hsN))
      (List.mem_of_mem_take hy)
  have htag' : ∀ q ∈ b.mlog ((logOf (ms' ++ N)).take m),
      q.1 < numThr (b.mlog ((logOf (ms' ++ N)).take m)) := fun q hq => lt_nthr hq
  have hle : numThr (b.mlog ((logOf (ms' ++ N)).take m)) ≤ numThr (b.mlog (logOf (ms ++ N))) :=
    nthr_le_of fun q hq => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
      exact lt_nthr (List.mem_map.mpr ⟨y, hmem y hy, rfl⟩)
  exact graphN_shrink hext hle htag' hfull.1 hfull.2

/-- **Under truncation the whole-run judgement reports the undefined behaviour the in-order one
does, re-ordering whole steps**, for every program whose steps never request a barrier and whose
runs that end at their first fault, a `ub` one, are closed under re-orderings of their moves that
keep each facet's order (`StopBlockClosedBy SameFacetBlocks good`, the moves tagged by their
thread, their labelled or global failed joins alone in their moves, `FailsAlone`), started with one
thread,
under a truncation-exact model that reads only events, which keeps `po ∪ rf ∪ cau` acyclic on its
consistent graphs (`SplitModel.TruncExact.porfc_acyclic`), and model threads that are the pool's,
when the moves of each such run whose log is consistent as a whole are acyclic along `po ∪ rf ∪ cau`
(`BlockStepVia`). Spawns of either kind and detaches included. A run with a `ub` fault consistent
as a whole has its labelled entries about a common facet joined along `po ∪ rf ∪ cau` and the
edges into its last failed join (`stop_commonPoF_of`), along which its moves stay acyclic
(`blockAcyclic_intoFail`), so a re-ordering of its moves keeping each facet's order consistent in
order (the bridge over whole steps along facets, `prefixReachable_wholeB_dep`; a run that ends at
a failed join for another join of its thread pending, global, has it alone in the last move with an
event, kept last, `prefixReachable_wholeB_dep_last`), which is a run with a `ub` fault by the
closure; conversely `reports_whole_of_runModel`. A step may log several accesses. -/
theorem reports_stop_whole_iff_blocks_of [ModeClass Md] {σ μ ε : Type}
    {p : Prog σ μ ε E C R (Access X V b.AMd)} {po : POrc} {m : μ} {s₀ : σ} {c₀ : C}
    {good : List (Tid × List (Ev E (Access X V b.AMd))) → Prop} (hp : p.NoBarReq)
    (hcl : StopBlockClosedBy (ε := ε) SameFacetBlocks good p po (Cfg.init m s₀ c₀))
    (hg : ∀ ms, good ms → Tagged ms) (hal : ∀ ms, good ms → b.FailsAlone ms)
    (hte : b.model.TruncExact) (hext : ReadsEvents b.model.cons) (hthr : Function.Injective b.thr)
    (hA : ∀ ms, good ms → b.WCons (logOf ms) →
      ∀ k, ¬ Relation.TransGen (b.BlockStepVia (b.graph (logOf ms)).porfcStep ms) k k) :
    PostUB.Reports (ε := ε) .stop b.wholeModel p po (Cfg.init m s₀ c₀) ↔
      PostUB.Reports (ε := ε) .arb b.runModel p po (Cfg.init m s₀ c₀) := by
  refine ⟨fun ⟨L, i, f, hk, hr, hm⟩ => ?_, reports_whole_of_runModel⟩
  have hS : LogShape (Cfg.init (R := R) m s₀ c₀) L := PostUB.FaultRun.shape_init hr
  have hnb : NoBar L := hr.stop_noBar hp (Cfg.init_noBarWait _ _ _)
  have hfl := hr.stop_failLast
  have hac := hte.porfc_acyclic hm.1 hm.2.1
  obtain ⟨ms, rfl, hgood, hcl'⟩ := hcl L i f hk hr
  have hC := commonPoF_of_shape (b := b) hS hnb hfl
  have hacI := acyclic_intoFail hthr hS hm.1 (Acyclic.mono (fun _ _ h => h.1)
    (Graph.acyclic_porfc_iff.mp hac))
  have hAI := blockAcyclic_intoFail hthr hS hm.1 (hal ms hgood) (hA ms hgood hm)
  obtain ⟨ms', hs, hc⟩ : ∃ ms', SameFacetBlocks ms ms' ∧ b.Cons (logOf ms') := by
    rcases global_last (b := b) hnb hfl with hng | ⟨L₀, x, hL, hx, hxj, hxg, hng⟩
    · have hU := unlabOwnF_of_shape hS hnb hng
      exact prefixReachable_wholeB_dep hte hext hthr aboutF_own_tag _ (hg ms hgood)
        (FreshUnlabBy.of_unlabOwnBy hU) (hC.toU hU) (fun _ _ h => .inl (.inl h)) hacI hAI hm
    · -- the failed join for another join of its thread pending, global, is alone in its move
      -- (`FailsAlone`), after which only moves with no event come: the moves before it are
      -- re-ordered, it and those kept last (`prefixReachable_wholeB_dep_last`)
      obtain ⟨β, hβ, hxβ⟩ := List.mem_flatMap.mp (show x ∈ logOf ms by rw [hL]; simp)
      have hβx : β.2 = [x] := hal ms hgood β hβ x hxβ hxj (.inr hxg)
      obtain ⟨P, Q, rfl⟩ := List.append_of_mem hβ
      have hPQ : logOf Q = [] ∧ logOf P = L₀ := by
        have h1 : L₀ ++ [x] = logOf P ++ x :: logOf Q := by rw [← hL]; simp [hβx]
        rcases List.eq_nil_or_concat (logOf Q) with h | ⟨Q', z, h⟩
        · rw [h] at h1
          exact ⟨h, (List.append_inj' h1 rfl).1.symm⟩
        · exfalso
          rw [h] at h1
          obtain ⟨h3, -⟩ := List.append_inj'
            (h1.trans (by simp) : L₀ ++ [x] = (logOf P ++ x :: Q') ++ [z]) rfl
          have := hng x (by rw [h3]; simp)
          rw [hxg] at this; cases this
      obtain ⟨hQ, rfl⟩ := hPQ
      have hS₀ : LogShape (Cfg.init (R := R) m s₀ c₀) (logOf P) := by
        have h := hS
        rw [logOf_append, logOf_cons] at h
        exact h.of_append
      have hU₀ := unlabOwnF_of_shape hS₀ (fun e he => hnb e (by simp [he])) hng
      exact prefixReachable_wholeB_dep_last hte hext hthr aboutF_own_tag _ (β :: Q)
        (fun y hy => by simp [hβx, hQ] at hy; rw [hy]; exact hx)
        (fun mv hmv => hg _ hgood mv (List.mem_append_left _ hmv)) hU₀ hC
        (fun _ _ h => .inl (.inl h)) hacI hAI hm
  obtain ⟨i', f', hk', hr'⟩ := hcl' ms' hs
  exact ⟨_, i', f', hk', hr', hc⟩

omit [DecidableEq X] in
/-- **A program over requests on a trivial guessing state has its runs that end at their first
fault, a `ub` one, closed under re-orderings of their moves** (`StopBlockClosed`), whatever the
number of accesses an operation logs (`stopBlockClosed`). -/
theorem stopBlockClosed_prog (hμ : ∀ m m' : b.μ, m = m') (p : RProg Q C R)
    (pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q) (po : POrc) (c₀ : C) :
    StopBlockClosed (ε := Err) (StopMoves (b.prog p pick) po (b.initCfg c₀)) (b.prog p pick) po
      (b.initCfg c₀) :=
  stopBlockClosed (prog_blind hμ p pick) (prog_extFree p pick) (Cfg.init_waitsOk _ _ _ _)

/-- **The graph of a run of a program over requests that ends at its first fault has no causal
edge** (`not_has_isCausal`). -/
theorem stop_cau_empty {p : RProg Q C R} {pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q}
    {po : POrc} {c₀ : C} {L : List (Ev E (Access X V b.AMd))} {i : Tid} {f : Fault Err}
    (h : PostUB.FaultRun .stop (b.prog p pick) po (b.initCfg c₀) L i f) (a c : Eid) :
    ¬ (b.graph L).cau a c := by
  rw [Graph.cau_eq_empty_of (not_has_isCausal (h.stop_syncSpawns (prog_syncSpawns p pick))
    (h.stop_noDetach (prog_noDetachReq p pick) (Cfg.init_noDetach _ _ _))
    (h.stop_noBar (prog_noBarReq p pick) (Cfg.init_noBarWait _ _ _)))]
  exact id

/-- **Under truncation, the whole-run judgement reports the undefined behaviour the in-order one
does, for every program over requests on a trivial guessing state whose operations may log several
accesses**, under a truncation-exact model that reads only events and model threads that are the
pool's, when the moves of each run that ends at its first fault, a `ub` one, whose log is
consistent as a whole are acyclic along `po ∪ rf` (`BlockAcyclic`): `reports_stop_whole_iff`
without its bound of one access per operation (`reports_stop_whole_iff_blocks_of`, with the
closure `stopBlockClosedF`). The hypothesis ranges over the moves of the runs that end at their
first fault (`StopMoves`), none of which is an arbitrary move after a fault; their graphs have no
causal edge (`stop_cau_empty`), so `po ∪ rf ∪ cau` is `po ∪ rf` on them. -/
theorem reports_stop_whole_iff_blocks [ModeClass Md] {p : RProg Q C R}
    {pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q} {po : POrc} {c₀ : C}
    (hμ : ∀ m m' : b.μ, m = m') (hte : b.model.TruncExact) (hext : ReadsEvents b.model.cons)
    (hthr : Function.Injective b.thr)
    (hA : ∀ ms, StopMoves (b.prog p pick) po (b.initCfg c₀) ms → b.WCons (logOf ms) →
      b.BlockAcyclic ms (numThr (b.mlog (logOf ms)))) :
    PostUB.Reports (ε := Err) .stop b.wholeModel (b.prog p pick) po (b.initCfg c₀) ↔
      PostUB.Reports (ε := Err) .arb b.runModel (b.prog p pick) po (b.initCfg c₀) :=
  reports_stop_whole_iff_blocks_of (prog_noBarReq p pick)
    (stopBlockClosedF (prog_blind hμ p pick) (prog_extFree p pick) (Cfg.init_waitsOk _ _ _ _))
    (fun _ h => h.tagged) (fun _ h => failsAlone_of_stopMoves h) hte hext hthr
    fun ms hms hm => by
      obtain ⟨i, f, -, hf⟩ := hms.faultRun
      exact blockStepVia_acyclic_mono (fun a c h => h.elim id fun h' =>
        absurd h' (stop_cau_empty hf a c)) (hA ms hms hm)

/-! ## Steps that read before they write

The last hypothesis of the bridge over whole steps (`BlockAcyclic`) follows from the shape of a
program's steps: a step whose labels read before they write (`Lab.ReadsFirst`) leaves no cycle of
steps along `po ∪ rf` in a consistent graph (`blockAcyclic_of_readsFirst`). A program over requests
emits per step its operation's accesses or at most one event (`prog_emitsOk`), so its steps have the
shape when its operations' accesses do (`prog_readsFirst`). -/

omit [DecidableEq X] in
/-- The labelled entries of a thread's accesses are the accesses' labels. -/
theorem filterMap_lab_evs (i : Tid) {β : Type} (o : b.Op β) (m : b.μ) (v : β) (m' : b.μ) :
    (b.evs i o m v m').filterMap b.lab = (b.acc o m v m').map b.alab := by
  show (tagAccs i (b.acc o m v m')).filterMap b.lab = _
  generalize b.acc o m v m' = as
  induction as with
  | nil => rfl
  | cons a as ih =>
    show List.filterMap b.lab ((i, PoolEv.mem a) :: tagAccs i as) = b.alab a :: as.map b.alab
    rw [List.filterMap_cons_some (f := b.lab) (a := (i, PoolEv.mem a)) (b := b.alab a) rfl, ih]

omit [DecidableEq X] in
/-- **What a program over requests emits per step**, as the pool answers it: its operation's
accesses for a request answered (`Binding.evs`), at most one event otherwise (a spawn, a failed
self-join, nothing). A condition on event lists that holds of both holds of every step. -/
theorem prog_emitsOk {ok : List (Ev E (Access X V b.AMd)) → Prop}
    (h1 : ∀ l : List (Ev E (Access X V b.AMd)), l.length ≤ 1 → ok l)
    (hreq : ∀ (i : Tid) {β : Type} (o : b.Op β) m v m', ok (b.evs i o m v m'))
    (p : RProg Q C R) (pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q) :
    (b.prog p pick).EmitsOk ok := by
  intro k i th c o l r s₁ l' res k' hrun ha
  rw [prog_run] at hrun
  simp only [T.ret.injEq] at hrun
  obtain ⟨rfl, hrun⟩ := hrun
  cases hp : p.step i c with
  | req q kk =>
    rw [hp] at hrun
    simp only [stepRes, Cfg.stateOf, prog, lens, lrun] at hrun
    split at hrun
    · rename_i v μ' hr
      split at hr
      · rename_i v₀ m₀ hr₀
        simp only [Except.ok.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        simp only [Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        simp only [Cfg.answer, Next.fault, Next.evs, T.ret.injEq, Prod.mk.injEq] at ha
        obtain ⟨rfl, -, -⟩ := ha
        simpa [tagEv, tagMem, prog, lens, Logged.delta_append, evs] using hreq i _ _ _ _
      · cases hr
    · simp only [Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      simp only [Cfg.answer, T.ret.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, -, -⟩ := ha
      exact h1 _ (by simp [tagEv, tagMem, tagAccs, prog, lens, Logged.delta_self])
  | done r₀ =>
    rw [hp] at hrun
    simp only [stepRes, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    simp only [Cfg.answer, Next.fault, Next.evs, T.ret.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, -, -⟩ := ha
    exact h1 _ (by simp [tagEv, tagMem, tagAccs, prog, lens, Cfg.stateOf, Logged.delta_self])
  | spawn c₀ kk =>
    rw [hp] at hrun
    simp only [stepRes, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    simp only [Cfg.answer, Next.fault, Next.evs, T.ret.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, -, -⟩ := ha
    exact h1 _ (by simp [tagEv, tagMem, tagAccs, prog, lens, Cfg.stateOf, Logged.delta_self])
  | join t kk =>
    rw [hp] at hrun
    simp only [stepRes, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    simp only [Cfg.answer, Next.fault] at ha
    split at ha
    · rename_i f hf
      simp only [T.ret.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, -, -⟩ := ha
      exact h1 _ (by
        cases f <;> simp [tagEv, tagMem, tagAccs, prog, lens, Cfg.stateOf, Logged.delta_self,
          Fault.evs])
    · simp only [T.ret.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, -, -⟩ := ha
      exact h1 _ (by
        simp [tagEv, tagMem, tagAccs, prog, lens, Cfg.stateOf, Logged.delta_self, Next.evs])
  | await q r kk =>
    rw [hp] at hrun
    simp only [stepRes, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    simp only [Cfg.answer, Next.fault, Next.evs, T.ret.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, -, -⟩ := ha
    exact h1 _ (by simp [tagEv, tagMem, tagAccs, prog, lens, Cfg.stateOf, Logged.delta_self])

omit [DecidableEq X] in
/-- A list of at most one entry reads before it writes. -/
theorem readsFirst_of_length {l : List (Ev E (Access X V b.AMd))} (h : l.length ≤ 1) :
    Lab.ReadsFirst (l.filterMap b.lab) :=
  Lab.readsFirst_of_length (Nat.le_trans (List.length_filterMap_le ..) h)

omit [DecidableEq X] in
/-- **A program over requests whose operations' accesses read before they write has steps that
do** (`Lab.ReadsFirst`, as the pool answers them; `prog_emitsOk`). -/
theorem prog_readsFirst
    (hacc : ∀ {β : Type} (o : b.Op β) m v m', Lab.ReadsFirst ((b.acc o m v m').map b.alab))
    (p : RProg Q C R) (pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q) :
    (b.prog p pick).EmitsOk fun l => Lab.ReadsFirst (l.filterMap b.lab) :=
  prog_emitsOk (fun _ h => readsFirst_of_length h)
    (fun i _ o m v m' => by rw [filterMap_lab_evs]; exact hacc o m v m') p pick

/-- **The moves of a run that ends at its first fault are acyclic along `po ∪ rf` when the steps
read before they write**, and the log is consistent as a whole, for every program under a
truncation-exact model (`blockAcyclic_of_readsFirst`): the last hypothesis of
`reports_stop_whole_iff_blocks_of`, from the shape of the program's steps. -/
theorem stopMoves_blockAcyclic {σ μ ε : Type} {p : Prog σ μ ε E C R (Access X V b.AMd)}
    (hR : p.EmitsOk fun l => Lab.ReadsFirst (l.filterMap b.lab))
    (hte : b.model.TruncExact) {po : POrc} {k₀ : Cfg σ μ E C R}
    {ms : List (Tid × List (Ev E (Access X V b.AMd)))} (hms : StopMoves p po k₀ ms)
    (hw : b.WCons (logOf ms)) : b.BlockAcyclic ms (numThr (b.mlog (logOf ms))) :=
  blockAcyclic_of_readsFirst hte hms.tagged
    (hms.emitsOk hR fun _ h => readsFirst_of_length h) (fun _ hq => lt_nthr hq) hw.1 hw.2

/-! ## Steps with one update group

A step may make one read-modify-write over several locations, logged as several updates between its
reads and its writes (`Lab.GrpReadsFirst`). Its moves are acyclic along `po ∪ rf` when the graph is
acyclic up to the moves' update groups (`blockAcyclic_of_grpReadsFirst_blk`), which the model must
give: the shape of the steps alone does not. -/

omit [DecidableEq X] in
/-- A list of at most one entry reads before it writes, but for one update group. -/
theorem grpReadsFirst_of_length {l : List (Ev E (Access X V b.AMd))} (h : l.length ≤ 1) :
    Lab.GrpReadsFirst (l.filterMap b.lab) :=
  (readsFirst_of_length h).grpReadsFirst

omit [DecidableEq X] in
/-- **A program over requests whose operations' accesses read before they write but for one update
group has steps that do** (`Lab.GrpReadsFirst`, as the pool answers them; `prog_emitsOk`). -/
theorem prog_grpReadsFirst
    (hacc : ∀ {β : Type} (o : b.Op β) m v m', Lab.GrpReadsFirst ((b.acc o m v m').map b.alab))
    (p : RProg Q C R) (pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q) :
    (b.prog p pick).EmitsOk fun l => Lab.GrpReadsFirst (l.filterMap b.lab) :=
  prog_emitsOk (fun _ h => grpReadsFirst_of_length h)
    (fun i _ o m v m' => by rw [filterMap_lab_evs]; exact hacc o m v m') p pick

/-- **The moves of a run that ends at its first fault are acyclic along `po ∪ rf` when the steps
read before they write but for one update group**, the log is consistent as a whole, and its graph
is acyclic up to the moves' update groups (`blockAcyclic_of_grpReadsFirst_blk`): the last
hypothesis of `reports_stop_whole_iff_blocks_of`, from the shape of the steps and the groups. -/
theorem stopMoves_blockAcyclic_grp {σ μ ε : Type} {p : Prog σ μ ε E C R (Access X V b.AMd)}
    (hR : p.EmitsOk fun l => Lab.GrpReadsFirst (l.filterMap b.lab)) {po : POrc}
    {k₀ : Cfg σ μ E C R} {ms : List (Tid × List (Ev E (Access X V b.AMd)))}
    (hms : StopMoves p po k₀ ms) (hw : b.WCons (logOf ms))
    (hga : (b.graphN (logOf ms) (numThr (b.mlog (logOf ms)))).GrpAcyclic (b.BlkUpd ms)) :
    b.BlockAcyclic ms (numThr (b.mlog (logOf ms))) :=
  blockAcyclic_of_grpReadsFirst_blk hms.tagged
    (hms.emitsOk hR fun _ h => grpReadsFirst_of_length h) (fun _ hq => lt_nthr hq) hw.1 hga

/-- **Under truncation the whole-run judgement reports the undefined behaviour the in-order one
does, re-ordering whole steps with one update group each**, for every program over requests on a
trivial guessing state whose operations' accesses read before they write but for one update group
(`prog_grpReadsFirst`), when the graphs of its runs that end at their first fault and are
consistent as a whole are acyclic up to the moves' update groups (`GrpAcyclic`), under a
truncation-exact model that reads only events and model threads that are the pool's:
`reports_stop_whole_iff_blocks` with `BlockAcyclic` from the groups (`stopMoves_blockAcyclic_grp`).
Operations whose accesses read before they write have the shape (`Lab.ReadsFirst.grpReadsFirst`),
and the graphs of their runs the acyclicity (`grpAcyclic_blkUpd_of_readsFirst`). -/
theorem reports_stop_whole_iff_grpReadsFirst [ModeClass Md] {p : RProg Q C R}
    {pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q} {po : POrc} {c₀ : C}
    (hμ : ∀ m m' : b.μ, m = m') (hte : b.model.TruncExact) (hext : ReadsEvents b.model.cons)
    (hthr : Function.Injective b.thr)
    (hacc : ∀ {β : Type} (o : b.Op β) m v m', Lab.GrpReadsFirst ((b.acc o m v m').map b.alab))
    (hga : ∀ ms, StopMoves (b.prog p pick) po (b.initCfg c₀) ms → b.WCons (logOf ms) →
      (b.graphN (logOf ms) (numThr (b.mlog (logOf ms)))).GrpAcyclic (b.BlkUpd ms)) :
    PostUB.Reports (ε := Err) .stop b.wholeModel (b.prog p pick) po (b.initCfg c₀) ↔
      PostUB.Reports (ε := Err) .arb b.runModel (b.prog p pick) po (b.initCfg c₀) :=
  reports_stop_whole_iff_blocks hμ hte hext hthr fun _ hms hw =>
    stopMoves_blockAcyclic_grp (prog_grpReadsFirst hacc p pick) hms hw (hga _ hms hw)

/-! ## The faulting move kept last

The keyed closures (`PostUB.Reports.of_relabelOn`, `FVM.Libraries.Concurrency.Pool.Keyed`) replay the
faulting move last: of each accepted log of the moves of a run that ends at its first fault,
`ms ++ [mv]`, they ask a re-ordering of the moves before the fault, `mv` last, that the other model
accepts (their `hM`). The bridge over whole steps (`prefixReachable_wholeB`) may move `mv` earlier.
It keeps it last when no `po ∪ rf` step leads from it to another move (`FaultSink`): its events are
then the tail of its model thread with their successors (`tailClosed_of_faultSink`), and the moves
before it are re-ordered alone (`reorder_wholeB_last`, `prefixReachable_wholeB_last`). With no keys
this is the `hM` of the keyed closures (`hM_of_faultSink`, through `sameBlocks_iff_keyTouch_empty`).

**Which faulting moves are sinks.** A program-order edge between the events of two labelled entries
makes them depend (`dep_of_poStep`), so in a log whose entries about a common thread are in program
order (`CommonPoN`) an edge of program order from the last move back to an earlier one closes a
cycle; only a reads-from edge can leave the last move. A last move none of whose labels writes is
therefore a sink (`faultSink_of_noWrite`), and so is a faulting move judged with its writes dropped
(`notWrite`, `lab_isW_of_notWrite`): the judgement that drops a faulting move's writes
(`ReportsJ (Judge.keep notWrite)`) meets the condition by construction. A move that writes and then
fails (a check after a write) may have its writes read by an earlier entry of a log consistent as a
whole, which the condition excludes. -/

variable (b) in
/-- **No `po ∪ rf` step leads from the last move to another** (`BlockStep` from its position), over
`n` model threads: no read of the run takes a write of the faulting move `mv`, and no other edge
leaves it. -/
def FaultSink (ms : List (Tid × List (Ev E (Access X V b.AMd))))
    (mv : Tid × List (Ev E (Access X V b.AMd))) (n : Nat) : Prop :=
  ∀ k, ¬ b.BlockStep (ms ++ [mv]) n ms.length k

variable (b) in
/-- **No step of the relation `r` leads from the last move to another** (`BlockStepVia` from its
position): `FaultSink` along a relation on events other than `po ∪ rf`. -/
def FaultSinkVia (r : Rel) (ms : List (Tid × List (Ev E (Access X V b.AMd))))
    (mv : Tid × List (Ev E (Access X V b.AMd))) : Prop :=
  ∀ k, ¬ b.BlockStepVia r (ms ++ [mv]) ms.length k

/-- **A last move that is a sink along `po ∪ rf ∪ cau` is one with the edges into the log's last
failed join**, for a log with the pool's shape whose labelled failed joins are alone in their
blocks: such an edge from the last move would end at a block that ends the log, before it
(`blockStepVia_intoFail`). -/
theorem faultSinkVia_intoFail {μ σ : Type} {k₀ : Cfg σ μ E C R} (hthr : Function.Injective b.thr)
    {ms : List (Tid × List (Ev E (Access X V b.AMd)))} {mv : Tid × List (Ev E (Access X V b.AMd))}
    (hS : LogShape k₀ (logOf (ms ++ [mv]))) (hW : (b.graph (logOf (ms ++ [mv]))).Wf)
    (hal : b.FailsAlone (ms ++ [mv]))
    (hF : b.FaultSinkVia (b.graph (logOf (ms ++ [mv]))).porfcStep ms mv) :
    b.FaultSinkVia (fun a c => (b.graph (logOf (ms ++ [mv]))).porfcStep a c ∨
      b.IntoFail (logOf (ms ++ [mv])) a c) ms mv := by
  intro k hk
  rcases blockStepVia_intoFail hthr hS hW hal hk with h | ⟨-, hQ⟩
  · exact hF k h
  · obtain ⟨P₁, β₁, Q₁, P₂, β₂, Q₂, A₁, d, B₁, -, -, -, h₁, h₂, hk₁, hk₂, hne, hd₁, -⟩ := hk
    obtain ⟨-, hβmv, -⟩ :=
      split_same (h₁.symm.trans (show ms ++ [mv] = ms ++ mv :: [] from rfl)) hk₁
    have hlt : P₂.length < ms.length := by
      have := congrArg List.length h₂
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      omega
    obtain ⟨M, -, hQ₂⟩ := split_two (h₂.symm.trans (show ms ++ [mv] = ms ++ mv :: [] from rfl)) hlt
    have hQe := hQ P₂ β₂ Q₂ h₂ hk₂
    rw [hQ₂] at hQe
    have hmv : mv.2 = [] := by simp [logOf_append] at hQe; exact hQe.2
    rw [hβmv, hmv] at hd₁
    simp at hd₁

/-- `FaultSink` is `FaultSinkVia` along `po ∪ rf`. -/
theorem faultSink_iff_via {ms : List (Tid × List (Ev E (Access X V b.AMd)))}
    {mv : Tid × List (Ev E (Access X V b.AMd))} {n : Nat} :
    b.FaultSink ms mv n ↔ b.FaultSinkVia (b.graphN (logOf (ms ++ [mv])) n).porfStep ms mv :=
  Iff.rfl

/-- An entry at a position of `L ++ M` is in `M` after `L`, or in `L`. -/
theorem split_mem_append {α : Type} {L M A B : List α} {y : α} (h : L ++ M = A ++ y :: B) :
    (∃ A', A = L ++ A' ∧ M = A' ++ y :: B) ∨ ∃ C, L = A ++ y :: C := by
  rcases List.append_eq_append_iff.mp h with ⟨a', hA, hB⟩ | ⟨c', hL, hc⟩
  · exact .inl ⟨a', hA, hB⟩
  · cases c' with
    | nil => exact .inl ⟨[], by simp [hL], by simpa using hc.symm⟩
    | cons w c'' =>
      simp only [List.cons_append, List.cons.injEq] at hc
      obtain ⟨rfl, -⟩ := hc
      exact .inr ⟨c'', hL⟩

/-- **A last move that is a sink along `r` ends its model thread with its successors along `r`**:
the tail of its model thread from its first event keeps its successors along `r` among the graph's
events. -/
theorem tailClosedVia_of_faultSink {r : Rel} {ms : List (Tid × List (Ev E (Access X V b.AMd)))}
    {mv : Tid × List (Ev E (Access X V b.AMd))} {n : Nat} (htg : Tagged (ms ++ [mv]))
    (htag : ∀ q ∈ b.mlog (logOf (ms ++ [mv])), q.1 < n) (hS : b.FaultSinkVia r ms mv) :
    TailClosedVia (b.graphN (logOf (ms ++ [mv])) n) r (b.thr mv.1)
      (labCount b.plab (b.mlog (logOf ms)) (b.thr mv.1)) := by
  have hl2 : logOf (ms ++ [mv]) = logOf ms ++ mv.2 := by simp
  have hmv : ∀ x ∈ mv.2, x.1 = mv.1 := htg mv (by simp)
  intro a d had hma hmd hat hca
  -- `a`'s entry is in `mv`
  have ha' : a.idx < labCount b.plab (b.mlog (logOf (ms ++ [mv]))) a.tid := by
    rw [← len_graphN htag]; exact (Graph.mem_iff a).mp hma
  obtain ⟨A₀, y, B₀, hL, hy, hyt, hyc⟩ := exists_entry ha'
  rw [hl2] at hL
  obtain ⟨A', rfl, hβy⟩ : ∃ A', A₀ = logOf ms ++ A' ∧ mv.2 = A' ++ y :: B₀ := by
    rcases split_mem_append hL with h | ⟨C, hC⟩
    · exact h
    · exfalso
      have := labCount_lt_append (b := b) (A := A₀) (B := y :: C) (List.mem_cons_self ..) hyt hy
      rw [← hC, hyc, hat] at this
      omega
  -- `d`'s entry
  have hd' : d.idx < labCount b.plab (b.mlog (logOf (ms ++ [mv]))) d.tid := by
    rw [← len_graphN htag]; exact (Graph.mem_iff d).mp hmd
  obtain ⟨A₁, z, B₁, hL', hz, hzt, hzc⟩ := exists_entry hd'
  rw [hl2] at hL'
  rcases split_mem_append hL' with ⟨A'', rfl, hβz⟩ | ⟨C, hC⟩
  · -- in `mv`: in the tail
    have hzmv : z.1 = mv.1 := hmv z (by rw [hβz]; simp)
    have htd : d.tid = b.thr mv.1 := by rw [← hzt, hzmv]
    refine ⟨htd, ?_⟩
    rw [← hzc, labCount_mlog_append, htd]
    omega
  · -- before `mv`: a step of `r` from `mv` to an earlier move
    exfalso
    obtain ⟨P₂, β₂, Q₂, A₂, B₂, hms₂, hβ₂, hA₂⟩ := exists_block hC
    apply hS P₂.length
    have hlen : P₂.length < ms.length := by
      rw [hms₂, List.length_append, List.length_cons]; omega
    refine ⟨ms, mv, [], P₂, β₂, Q₂ ++ [mv], A', y, B₀, A₂, z, B₂, rfl, by rw [hms₂]; simp, rfl,
      rfl, by omega, hβy, hβ₂, hy, hz, ?_⟩
    have e1 : b.evAfter (logOf ms ++ A') y = a := by simp only [evAfter, hyt, hyc]
    have e2 : b.evAfter (logOf P₂ ++ A₂) z = d := by rw [← hA₂]; simp only [evAfter, hzt, hzc]
    rw [e1, e2]; exact had

/-- **A last move that is a sink ends its model thread with its successors**: the tail of its model
thread from its first event keeps its `po ∪ rf` successors (`tailClosedVia_of_faultSink`). -/
theorem tailClosed_of_faultSink {ms : List (Tid × List (Ev E (Access X V b.AMd)))}
    {mv : Tid × List (Ev E (Access X V b.AMd))} {n : Nat} (htg : Tagged (ms ++ [mv]))
    (htag : ∀ q ∈ b.mlog (logOf (ms ++ [mv])), q.1 < n) (hW : (b.graphN (logOf (ms ++ [mv])) n).Wf)
    (hS : b.FaultSink ms mv n) :
    TailClosed (b.graphN (logOf (ms ++ [mv])) n) (b.thr mv.1)
      (labCount b.plab (b.mlog (logOf ms)) (b.thr mv.1)) :=
  (tailClosedVia_of_faultSink htg htag hS).tailClosed (fun _ _ h => h) hW

omit [DecidableEq X] in
/-- `UnlabOwn` of a log of moves gives it of the moves before the last. -/
theorem UnlabOwn.left {ms : List (Tid × List (Ev E (Access X V b.AMd)))}
    {mv : Tid × List (Ev E (Access X V b.AMd))} (h : b.UnlabOwn (logOf (ms ++ [mv]))) :
    b.UnlabOwn (logOf ms) :=
  fun y hy => h y (by simp only [logOf_append]; exact List.mem_append_left _ hy)

/-- **Through an unlabelled entry about its own thread only, the order along `r` is that of
`CommonPoVia`**: of the moves before the last, with their unlabelled entries about their own
thread only, two labelled entries with an unlabelled one between them that depends on both are
about its thread, and the whole log orders them along `r`. -/
theorem thruVia_of_unlabOwn {r : Rel} {ms : List (Tid × List (Ev E (Access X V b.AMd)))}
    {mv : Tid × List (Ev E (Access X V b.AMd))} {n : Nat} (hU : b.UnlabOwn (logOf ms))
    (hC : b.CommonPoVia r (logOf (ms ++ [mv])) n) :
    b.ThruVia r (b.graphN (logOf (ms ++ [mv])) n) (logOf ms) := by
  intro A d B e C hL ⟨x, hx, hxl, hdx, hxe⟩ hd he
  have hxL : x ∈ logOf ms := by rw [hL]; simp [hx]
  obtain ⟨t, htd, htx⟩ := dep_iff.mp hdx
  obtain ⟨u, hux, hue⟩ := dep_iff.mp hxe
  have h1 := hU x hxL hxl t htx
  have h2 := hU x hxL hxl u hux
  exact hC A d B e (C ++ mv.2) (by rw [logOf_append, hL]; simp)
    (dep_iff.mpr ⟨t, htd, by rw [h1, ← h2]; exact hue⟩) hd he

/-- **Through an unlabelled entry about its thread's own index only, the order along `r` is that
of `CommonPoDep`**: of the moves before the last, with their unlabelled entries about their
thread's own index only, two labelled entries with an unlabelled one between them about an index
in common with each are about its thread's own index, and the whole log orders them along `r`
(`thruVia_of_unlabOwn` for any dependency). -/
theorem thruDep_of_unlabOwnBy {ι : Type} {own : Tid → ι} {ab : ι → Ev E (Access X V b.AMd) → Bool}
    {r : Rel} {ms : List (Tid × List (Ev E (Access X V b.AMd)))}
    {mv : Tid × List (Ev E (Access X V b.AMd))} {n : Nat} (hU : b.UnlabOwnBy own ab (logOf ms))
    (hC : b.CommonPoDep ab r (logOf (ms ++ [mv])) n) :
    b.ThruDep ab r (b.graphN (logOf (ms ++ [mv])) n) (logOf ms) := by
  intro A d B e C hL ⟨x, hx, hxl, hdx, hxe⟩ hd he
  have hxL : x ∈ logOf ms := by rw [hL]; simp [hx]
  obtain ⟨i, hid, hix⟩ := exists_of_not_apart hdx
  obtain ⟨j, hjx, hje⟩ := exists_of_not_apart hxe
  have h1 := hU x hxL hxl i hix
  have h2 := hU x hxL hxl j hjx
  subst h1 h2
  exact hC A d B e (C ++ mv.2) (by rw [logOf_append, hL]; simp) (not_apart_of hid hje) hd he

/-- **Lemma 1 with lemma 3 along a dependency, unlabelled entries about another index fresh: a log
of moves consistent as a whole over `n` model threads, its last move a sink along `r`, has a
re-ordering of the moves before the last keeping each index's order, the last kept last, each
prefix of which is consistent over `n` threads and closed along `r`**, under a truncation-exact
model, for a dependency `ab` each entry being about its thread's own index `own`, when the log's
labelled entries about a common index are joined by a path of `r` (`CommonPoDep`), the unlabelled
entries of the moves before the last about another index than their thread's own are fresh
(`FreshUnlabBy`: a barrier's or a rendezvous's creation) and the labelled entries of those moves
joined through one are joined by a path of `r` too (`ThruDep`), `r` contains `po ∪ rf` and is
acyclic among the graph's events, and the moves are acyclic along the steps of `r` between them
(`BlockStepVia`): `reorder_wholeB_dep` with the last move chosen as the one to move last. -/
theorem reorder_wholeB_last_dep (hte : b.model.TruncExact) (hthr : Function.Injective b.thr)
    {ι : Type} [DecidableEq ι] {own : Tid → ι} {ab : ι → Ev E (Access X V b.AMd) → Bool}
    (hown : ∀ e, ab (own e.1) e = true)
    (n : Nat) (r : Rel) {ms : List (Tid × List (Ev E (Access X V b.AMd)))}
    {mv : Tid × List (Ev E (Access X V b.AMd))}
    (htg : Tagged (ms ++ [mv])) (htag : ∀ q ∈ b.mlog (logOf (ms ++ [mv])), q.1 < n)
    (hF : b.FreshUnlabBy own ab ms) (hC : b.CommonPoDep ab r (logOf (ms ++ [mv])) n)
    (hTh : b.ThruDep ab r (b.graphN (logOf (ms ++ [mv])) n) (logOf ms))
    (hr : Rel.Sub (b.graphN (logOf (ms ++ [mv])) n).porfStep r)
    (hac : Acyclic (fun a c => r a c ∧ (b.graphN (logOf (ms ++ [mv])) n).mem a ∧
      (b.graphN (logOf (ms ++ [mv])) n).mem c))
    (hA : ∀ k, ¬ Relation.TransGen (b.BlockStepVia r (ms ++ [mv])) k k)
    (hW : (b.graphN (logOf (ms ++ [mv])) n).Wf)
    (hc : b.model.cons (b.graphN (logOf (ms ++ [mv])) n)) (hS : b.FaultSinkVia r ms mv) :
    ∃ ms', SameProj (blockAboutBy ab own) ms ms' ∧
      (∀ m, (b.graphN ((logOf (ms' ++ [mv])).take m) n).Wf ∧
        b.model.cons (b.graphN ((logOf (ms' ++ [mv])).take m) n)) ∧
      ∀ m a c, r a c → (b.graphN (logOf (ms ++ [mv])) n).mem a →
        c.idx < labCount b.plab (b.mlog ((logOf (ms' ++ [mv])).take m)) c.tid →
        a.idx < labCount b.plab (b.mlog ((logOf (ms' ++ [mv])).take m)) a.tid := by
  have hT := tailClosedVia_of_faultSink (n := n) htg htag hS
  have hβm : mv ∈ ms ++ [mv] := by simp
  have hl2 : logOf (ms ++ [mv]) = logOf ms ++ mv.2 := by simp
  have htgβ : ∀ e ∈ mv.2.reverse, e.1 = mv.1 := fun e he => htg mv hβm e (List.mem_reverse.mp he)
  have hlog : logOf (ms ++ [mv]) = logOf ms ++ mv.2.reverse.reverse ++ [] := by simp
  obtain ⟨hW₀, hc₀, hs₀⟩ := erase_block hte hthr (Pl := logOf ms) (Ql := []) (i := mv.1)
    mv.2.reverse htgβ (fun _ _ _ hd => absurd hd List.not_mem_nil) (by rw [← hlog]; exact htag)
    (by rw [← hlog]; exact hW) (by rw [← hlog]; exact hc)
    (fun _ => by rw [← hlog]; exact hT.tailClosed hr hW)
  simp only [List.append_nil, List.reverse_reverse] at hW₀ hc₀ hs₀
  have hsub : ∀ y ∈ logOf ms, y ∈ logOf (ms ++ [mv]) := fun y hy => by
    rw [hl2]; exact List.mem_append_left _ hy
  have htag₀ : ∀ q ∈ b.mlog (logOf ms), q.1 < n := fun q hq => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
    exact htag _ (List.mem_map.mpr ⟨y, hsub y hy, rfl⟩)
  have hcount : ∀ u, labCount b.plab (b.mlog (logOf (ms ++ [mv]))) u =
      labCount b.plab (b.mlog (logOf ms)) u + labCount b.plab (b.mlog mv.2) u := fun u => by
    rw [hl2, labCount_mlog_append]
  have hβ0 : ∀ u, u ≠ b.thr mv.1 → labCount b.plab (b.mlog mv.2) u = 0 := fun u hu =>
    labCount_mlog_zero fun d hd hdt => hu (by rw [← hdt.1, htg mv hβm d (by simp [hd])])
  have hmem₀ : ∀ e, (b.graphN (logOf ms) n).mem e → (b.graphN (logOf (ms ++ [mv])) n).mem e := by
    intro e he
    rw [Graph.mem_iff, len_graphN htag₀] at he
    rw [Graph.mem_iff, len_graphN htag, hcount]
    omega
  -- `CommonPo` along `r` without `mv`: a path between events of the moves before it avoids
  -- `mv`'s, which keep their successors along `r`
  have hCv₀ : b.CommonPoDepU ab r (logOf ms) n := by
    have hβev : ∀ e, (b.graphN (logOf (ms ++ [mv])) n).mem e →
        ¬ (b.graphN (logOf ms) n).mem e →
        e.tid = b.thr mv.1 ∧ labCount b.plab (b.mlog (logOf ms)) (b.thr mv.1) ≤ e.idx := by
      intro e he he₀
      rw [Graph.mem_iff, len_graphN htag, hcount] at he
      rw [Graph.mem_iff, len_graphN htag₀] at he₀
      by_cases het : e.tid = b.thr mv.1
      · rw [het] at he₀
        exact ⟨het, by omega⟩
      · rw [hβ0 _ het] at he
        omega
    have havoid : ∀ a, (b.graphN (logOf ms) n).mem a → ∀ c, Relation.TransGen
        (fun x y => r x y ∧ (b.graphN (logOf (ms ++ [mv])) n).mem x ∧
          (b.graphN (logOf (ms ++ [mv])) n).mem y) a c →
        (b.graphN (logOf ms) n).mem c → Relation.TransGen
          (fun x y => r x y ∧ (b.graphN (logOf ms) n).mem x ∧
            (b.graphN (logOf ms) n).mem y) a c := by
      intro a ha₀ c hp
      induction hp with
      | single h' => exact fun hc₀ => .single ⟨h'.1, ha₀, hc₀⟩
      | tail _ h' ih =>
        rename_i y c' _
        intro hc₀
        by_cases hy₀ : (b.graphN (logOf ms) n).mem y
        · exact .tail (ih hy₀) ⟨h'.1, hy₀, hc₀⟩
        · exfalso
          obtain ⟨hyt, hyc⟩ := hβev y h'.2.1 hy₀
          obtain ⟨hct, hcc⟩ := hT y c' h'.1 h'.2.1 h'.2.2 hyt hyc
          rw [Graph.mem_iff, len_graphN htag₀, hct] at hc₀
          omega
    intro A d B e C hL hdep hd he
    have hL' : logOf (ms ++ [mv]) = A ++ d :: B ++ e :: (C ++ mv.2) := by rw [hl2, hL]; simp
    have hp := hdep.elim (fun h => hC A d B e (C ++ mv.2) hL' h hd he)
      (fun h => hTh A d B e C hL h hd he)
    have hLd : logOf ms = A ++ d :: (B ++ e :: C) := by rw [hL]; simp
    have hmd : (b.graphN (logOf ms) n).mem (b.evAfter A d) := by
      have h := mem_evAfter (A := A) (B := B ++ e :: C) (n := n) (by rw [← hLd]; exact htag₀) hd
      rwa [← hLd] at h
    have hme : (b.graphN (logOf ms) n).mem (b.evAfter (A ++ d :: B) e) := by
      have h := mem_evAfter (A := A ++ d :: B) (B := C) (n := n) (by rw [← hL]; exact htag₀) he
      rwa [← hL] at h
    exact havoid _ hmd _ hp hme
  have hA₀ : ∀ k, ¬ Relation.TransGen (b.BlockStepVia r ms) k k := by
    have := blockAcyclic_erase_via hthr (r := r) (P := ms) (β := mv) htg
      (fun _ h => absurd h List.not_mem_nil) hA
    rwa [List.append_nil] at this
  obtain ⟨ms₀', hs, hcons, hclos⟩ := reorder_wholeB_dep hte hthr hown n r ms.length ms rfl
    (fun γ hγ => htg γ (List.mem_append_left _ hγ)) htag₀
    hF hCv₀
    (fun a c h => hr a c (hl2 ▸ hs₀ a c h))
    (Acyclic.mono (fun a c h => ⟨h.1, hmem₀ a h.2.1, hmem₀ c h.2.2⟩) hac) hA₀ hW₀ hc₀
  have hsb : SameProj (blockAboutBy ab own) (ms ++ [mv]) (ms₀' ++ [mv]) := SameProj.append hs [mv]
  have hl' : logOf (ms₀' ++ [mv]) = logOf ms₀' ++ mv.2 := by simp
  have hsc : SameProj ab (logOf (ms ++ [mv])) (logOf ms₀' ++ mv.2) :=
    hl' ▸ SameProj.logOf_blockAboutBy hsb
  have hms₀ : ∀ u, labCount b.plab (b.mlog (logOf ms₀')) u =
      labCount b.plab (b.mlog (logOf ms)) u :=
    fun u => (labCount_sameProj hthr hown (SameProj.logOf_blockAboutBy hs) u).symm
  refine ⟨ms₀', hs, fun m => ?_, fun m a c hrac hma hcm => ?_⟩
  rotate_left
  · -- closed along `r`
    rw [hl'] at hcm ⊢
    have hmaL : a.idx < labCount b.plab (b.mlog (logOf (ms ++ [mv]))) a.tid := by
      rw [← len_graphN htag]; exact (Graph.mem_iff a).mp hma
    by_cases hβa : a.tid = b.thr mv.1 ∧ labCount b.plab (b.mlog (logOf ms)) (b.thr mv.1) ≤ a.idx
    · -- `a` is an event of `mv`: so is `c`, after `a`, or `r` closes a cycle
      have hcL : c.idx < labCount b.plab (b.mlog (logOf (ms ++ [mv]))) c.tid := by
        have h1 := labCount_mlog_append ((logOf ms₀' ++ mv.2).take m)
          ((logOf ms₀' ++ mv.2).drop m) c.tid
        rw [List.take_append_drop] at h1
        rw [labCount_sameProj hthr hown hsc c.tid]
        omega
      have hmc : (b.graphN (logOf (ms ++ [mv])) n).mem c :=
        (Graph.mem_iff c).mpr (by rw [len_graphN htag]; exact hcL)
      obtain ⟨hct, -⟩ := hT a c hrac hma hmc hβa.1 hβa.2
      by_cases hle : a.idx ≤ c.idx
      · rw [hβa.1]; rw [hct] at hcm; omega
      · exfalso
        have hsb' : (b.graphN (logOf (ms ++ [mv])) n).porfStep c a :=
          .inl (Graph.poStep_iff_union.mpr (.inl ⟨hct.trans hβa.1.symm, by omega, hma⟩))
        exact hac a (.tail (.single ⟨hrac, hma, hmc⟩) ⟨hr c a hsb', hmc, hma⟩)
    · -- `a` is an event of the moves before `mv`
      have hma₀ : (b.graphN (logOf ms) n).mem a := by
        rw [Graph.mem_iff, len_graphN htag₀]
        rw [hcount] at hmaL
        by_cases hat : a.tid = b.thr mv.1
        · have := not_and.mp hβa hat
          rw [hat] at hmaL ⊢
          omega
        · rw [hβ0 a.tid hat] at hmaL
          omega
      by_cases hm : m ≤ (logOf ms₀').length
      · rw [List.take_append_of_le_length hm] at hcm ⊢
        exact hclos m a c hrac hma₀ hcm
      · rw [List.take_append, List.take_of_length_le (show (logOf ms₀').length ≤ m by omega),
          labCount_mlog_append]
        have := (Graph.mem_iff a).mp hma₀
        rw [len_graphN htag₀, ← hms₀] at this
        omega
  rw [hl']
  by_cases hm : m ≤ (logOf ms₀').length
  · rw [List.take_append_of_le_length hm]; exact hcons m
  · -- inside `mv`: drop the rest of `mv` from the whole re-ordered log
    have h1 : (logOf ms₀').take m = logOf ms₀' := List.take_of_length_le (by omega)
    rw [List.take_append, h1]
    have hG := graphN_sameProj hthr hown hsc n
    have hW' : (b.graphN (logOf ms₀' ++ mv.2) n).Wf := hG ▸ hW
    have hc' : b.model.cons (b.graphN (logOf ms₀' ++ mv.2) n) := hG ▸ hc
    have hj : logOf ms₀' ++ mv.2 = logOf ms₀' ++ mv.2.take (m - (logOf ms₀').length) ++
        (mv.2.drop (m - (logOf ms₀').length)).reverse.reverse ++ [] := by simp
    obtain ⟨hWj, hcj, -⟩ := erase_block hte hthr
      (Pl := logOf ms₀' ++ mv.2.take (m - (logOf ms₀').length)) (Ql := []) (i := mv.1)
      (mv.2.drop (m - (logOf ms₀').length)).reverse
      (fun e he => htg mv hβm e (List.mem_of_mem_drop (List.mem_reverse.mp he)))
      (fun _ _ d hd => absurd hd List.not_mem_nil)
      (by
        rw [← hj]
        intro q hq
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
        exact htag _ (List.mem_map.mpr
          ⟨y, mem_of_sameThreads (sameThreads_of_sameProj hown hsc) hy, rfl⟩))
      (by rw [← hj]; exact hW') (by rw [← hj]; exact hc')
      (fun _ => by
        rw [← hj]
        have hT' := hT.tailClosed hr hW
        rw [hG] at hT'
        refine hT'.mono (porf_acyclic_of_cons hte hW' hc') hW' ?_
        rw [labCount_mlog_append,
          ← labCount_sameProj hthr hown (SameProj.logOf_blockAboutBy hs)]
        omega)
    rw [List.append_nil] at hWj hcj
    exact ⟨hWj, hcj⟩

/-- **Lemma 1 with lemma 3, unlabelled entries about another thread fresh**:
`reorder_wholeB_last_dep` for the threads, the re-ordering keeping each thread's moves in order
(`SameBlocks`), when the log's labelled entries about a common thread are joined by a path of `r`
(`CommonPoVia`), the unlabelled entries of the moves before the last about another thread than
their own are fresh (`FreshUnlab`) and the labelled entries of those moves joined through one are
joined by a path of `r` (`ThruVia`). -/
theorem reorder_wholeB_last_fresh (hte : b.model.TruncExact) (hthr : Function.Injective b.thr)
    (n : Nat) (r : Rel) {ms : List (Tid × List (Ev E (Access X V b.AMd)))}
    {mv : Tid × List (Ev E (Access X V b.AMd))}
    (htg : Tagged (ms ++ [mv])) (htag : ∀ q ∈ b.mlog (logOf (ms ++ [mv])), q.1 < n)
    (hF : b.FreshUnlab ms) (hC : b.CommonPoVia r (logOf (ms ++ [mv])) n)
    (hTh : b.ThruVia r (b.graphN (logOf (ms ++ [mv])) n) (logOf ms))
    (hr : Rel.Sub (b.graphN (logOf (ms ++ [mv])) n).porfStep r)
    (hac : Acyclic (fun a c => r a c ∧ (b.graphN (logOf (ms ++ [mv])) n).mem a ∧
      (b.graphN (logOf (ms ++ [mv])) n).mem c))
    (hA : ∀ k, ¬ Relation.TransGen (b.BlockStepVia r (ms ++ [mv])) k k)
    (hW : (b.graphN (logOf (ms ++ [mv])) n).Wf)
    (hc : b.model.cons (b.graphN (logOf (ms ++ [mv])) n)) (hS : b.FaultSinkVia r ms mv) :
    ∃ ms', SameBlocks ms ms' ∧
      (∀ m, (b.graphN ((logOf (ms' ++ [mv])).take m) n).Wf ∧
        b.model.cons (b.graphN ((logOf (ms' ++ [mv])).take m) n)) ∧
      ∀ m a c, r a c → (b.graphN (logOf (ms ++ [mv])) n).mem a →
        c.idx < labCount b.plab (b.mlog ((logOf (ms' ++ [mv])).take m)) c.tid →
        a.idx < labCount b.plab (b.mlog ((logOf (ms' ++ [mv])).take m)) a.tid := by
  obtain ⟨ms', hs, h⟩ := reorder_wholeB_last_dep hte hthr (own := id) (ab := about)
    (fun _ => about_of_tag rfl) n r htg htag hF.dep (commonPoDep_about_iff.mpr hC) hTh.dep hr hac
    hA hW hc hS
  exact ⟨ms', show SameProj blockAbout ms ms' by rw [← blockAboutBy_about]; exact hs, h⟩

/-- **Lemma 1 with lemma 3: a log of moves consistent as a whole over `n` model threads, its last
move a sink along `r`, has a re-ordering of the moves before the last, the last kept last, each
prefix of which is consistent over `n` threads and closed along `r`**, under a truncation-exact
model, when its labelled entries about a common thread are joined by a path of `r`
(`CommonPoVia`; program order gives it, `CommonPoN.via`), the unlabelled entries of the moves
before the last are about their own thread only (`UnlabOwn`, the last move kept last whatever it
is about), `r` contains `po ∪ rf` and is acyclic among the graph's events, and the
moves are acyclic along the steps of `r` between them (`BlockStepVia`): `reorder_wholeB_last_fresh`
with no unlabelled entry about another thread before the last move (`FreshUnlab.of_unlabOwn`,
`thruVia_of_unlabOwn`). -/
theorem reorder_wholeB_last_via (hte : b.model.TruncExact) (hthr : Function.Injective b.thr)
    (n : Nat) (r : Rel) {ms : List (Tid × List (Ev E (Access X V b.AMd)))}
    {mv : Tid × List (Ev E (Access X V b.AMd))}
    (htg : Tagged (ms ++ [mv])) (htag : ∀ q ∈ b.mlog (logOf (ms ++ [mv])), q.1 < n)
    (hU : b.UnlabOwn (logOf ms)) (hC : b.CommonPoVia r (logOf (ms ++ [mv])) n)
    (hr : Rel.Sub (b.graphN (logOf (ms ++ [mv])) n).porfStep r)
    (hac : Acyclic (fun a c => r a c ∧ (b.graphN (logOf (ms ++ [mv])) n).mem a ∧
      (b.graphN (logOf (ms ++ [mv])) n).mem c))
    (hA : ∀ k, ¬ Relation.TransGen (b.BlockStepVia r (ms ++ [mv])) k k)
    (hW : (b.graphN (logOf (ms ++ [mv])) n).Wf)
    (hc : b.model.cons (b.graphN (logOf (ms ++ [mv])) n)) (hS : b.FaultSinkVia r ms mv) :
    ∃ ms', SameBlocks ms ms' ∧
      (∀ m, (b.graphN ((logOf (ms' ++ [mv])).take m) n).Wf ∧
        b.model.cons (b.graphN ((logOf (ms' ++ [mv])).take m) n)) ∧
      ∀ m a c, r a c → (b.graphN (logOf (ms ++ [mv])) n).mem a →
        c.idx < labCount b.plab (b.mlog ((logOf (ms' ++ [mv])).take m)) c.tid →
        a.idx < labCount b.plab (b.mlog ((logOf (ms' ++ [mv])).take m)) a.tid :=
  reorder_wholeB_last_fresh hte hthr n r htg htag (.of_unlabOwn hU) hC (thruVia_of_unlabOwn hU hC)
    hr
    hac hA hW hc hS

/-- **A log of moves consistent as a whole over `n` model threads, its last move a sink, has a
re-ordering of the moves before the last, the last kept last, each prefix of which is consistent
over `n` threads**, under a truncation-exact model, when its labelled entries about a common thread
are in program order (`CommonPoN`), the unlabelled entries of the moves before the last are about
their own thread only (`UnlabOwn`; the last move, kept last, may be about every thread, a failed
join for another join of its thread pending, `stopMoves_commonPo_of`), and its moves are acyclic
along `po ∪ rf` (`BlockAcyclic`): `reorder_wholeB_last_via` along `po ∪ rf`. -/
theorem reorder_wholeB_last (hte : b.model.TruncExact) (hthr : Function.Injective b.thr) (n : Nat)
    {ms : List (Tid × List (Ev E (Access X V b.AMd)))} {mv : Tid × List (Ev E (Access X V b.AMd))}
    (htg : Tagged (ms ++ [mv])) (htag : ∀ q ∈ b.mlog (logOf (ms ++ [mv])), q.1 < n)
    (hU : b.UnlabOwn (logOf ms)) (hC : b.CommonPoN (logOf (ms ++ [mv])) n)
    (hA : b.BlockAcyclic (ms ++ [mv]) n) (hW : (b.graphN (logOf (ms ++ [mv])) n).Wf)
    (hc : b.model.cons (b.graphN (logOf (ms ++ [mv])) n)) (hS : b.FaultSink ms mv n) :
    ∃ ms', SameBlocks ms ms' ∧ ∀ m, (b.graphN ((logOf (ms' ++ [mv])).take m) n).Wf ∧
      b.model.cons (b.graphN ((logOf (ms' ++ [mv])).take m) n) := by
  obtain ⟨ms', hs, hcons, -⟩ := reorder_wholeB_last_via hte hthr n
    (b.graphN (logOf (ms ++ [mv])) n).porfStep htg htag hU (hC.via fun _ _ h => h)
    (fun _ _ h => h)
    (Acyclic.mono (fun _ _ h => h.1) (porf_acyclic_of_cons hte hW hc)) hA hW hc hS
  exact ⟨ms', hs, hcons⟩

/-- **Lemma 1 with lemma 3, consistent in order, unlabelled entries about another thread fresh**:
`reorder_wholeB_last_fresh` over the log's own model threads, so the re-ordered log is consistent
in order (`Cons`), its prefixes closed along `r` (`r` a relation on the events of the whole log's
graph). It asks `FreshUnlab` and `ThruVia` of the moves before the last only. -/
theorem prefixReachable_wholeB_last_fresh (hte : b.model.TruncExact)
    (hext : ReadsEvents b.model.cons) (hthr : Function.Injective b.thr) (r : Rel)
    {ms : List (Tid × List (Ev E (Access X V b.AMd)))} {mv : Tid × List (Ev E (Access X V b.AMd))}
    (htg : Tagged (ms ++ [mv])) (hF : b.FreshUnlab ms)
    (hC : b.CommonPoVia r (logOf (ms ++ [mv])) (numThr (b.mlog (logOf (ms ++ [mv])))))
    (hT : b.ThruVia r (b.graph (logOf (ms ++ [mv]))) (logOf ms))
    (hr : Rel.Sub (b.graph (logOf (ms ++ [mv]))).porfStep r)
    (hac : Acyclic (fun a c => r a c ∧ (b.graph (logOf (ms ++ [mv]))).mem a ∧
      (b.graph (logOf (ms ++ [mv]))).mem c))
    (hA : ∀ k, ¬ Relation.TransGen (b.BlockStepVia r (ms ++ [mv])) k k)
    (hS : b.FaultSinkVia r ms mv) (hw : b.WCons (logOf (ms ++ [mv]))) :
    ∃ ms', SameBlocks ms ms' ∧ b.Cons (logOf (ms' ++ [mv])) ∧
      ∀ m a c, r a c → (b.graph (logOf (ms ++ [mv]))).mem a →
        c.idx < labCount b.plab (b.mlog ((logOf (ms' ++ [mv])).take m)) c.tid →
        a.idx < labCount b.plab (b.mlog ((logOf (ms' ++ [mv])).take m)) a.tid := by
  obtain ⟨hW, hc⟩ := hw
  have htag : ∀ q ∈ b.mlog (logOf (ms ++ [mv])), q.1 < numThr (b.mlog (logOf (ms ++ [mv]))) :=
    fun q hq => lt_nthr hq
  obtain ⟨ms', hs, hcons, hclos⟩ :=
    reorder_wholeB_last_fresh hte hthr _ r htg htag hF hC hT hr hac hA hW hc hS
  refine ⟨ms', hs, fun m => ?_, hclos⟩
  have hsb : SameBlocks (ms ++ [mv]) (ms' ++ [mv]) := SameProj.append hs [mv]
  have hmem : ∀ y ∈ (logOf (ms' ++ [mv])).take m, y ∈ logOf (ms ++ [mv]) := fun y hy =>
    mem_of_sameCommon hsb.sameCommon (List.mem_of_mem_take hy)
  have htag' : ∀ q ∈ b.mlog ((logOf (ms' ++ [mv])).take m),
      q.1 < numThr (b.mlog ((logOf (ms' ++ [mv])).take m)) := fun q hq => lt_nthr hq
  have hle : numThr (b.mlog ((logOf (ms' ++ [mv])).take m)) ≤ numThr (b.mlog (logOf (ms ++ [mv]))) :=
    nthr_le_of fun q hq => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
      exact htag _ (List.mem_map.mpr ⟨y, hmem y hy, rfl⟩)
  exact graphN_shrink hext hle htag' (hcons m).1 (hcons m).2

/-- **Lemma 1 with lemma 3 along a dependency, consistent in order**: `reorder_wholeB_last_dep`
over the log's own model threads, so the re-ordered log is consistent in order (`Cons`), its
prefixes closed along `r` (`r` a relation on the events of the whole log's graph). It asks
`FreshUnlabBy` and `ThruDep` of the moves before the last only. -/
theorem prefixReachable_wholeB_last_dep (hte : b.model.TruncExact)
    (hext : ReadsEvents b.model.cons) (hthr : Function.Injective b.thr) {ι : Type} [DecidableEq ι]
    {own : Tid → ι} {ab : ι → Ev E (Access X V b.AMd) → Bool} (hown : ∀ e, ab (own e.1) e = true)
    (r : Rel) {ms : List (Tid × List (Ev E (Access X V b.AMd)))}
    {mv : Tid × List (Ev E (Access X V b.AMd))}
    (htg : Tagged (ms ++ [mv])) (hF : b.FreshUnlabBy own ab ms)
    (hC : b.CommonPoDep ab r (logOf (ms ++ [mv])) (numThr (b.mlog (logOf (ms ++ [mv])))))
    (hT : b.ThruDep ab r (b.graph (logOf (ms ++ [mv]))) (logOf ms))
    (hr : Rel.Sub (b.graph (logOf (ms ++ [mv]))).porfStep r)
    (hac : Acyclic (fun a c => r a c ∧ (b.graph (logOf (ms ++ [mv]))).mem a ∧
      (b.graph (logOf (ms ++ [mv]))).mem c))
    (hA : ∀ k, ¬ Relation.TransGen (b.BlockStepVia r (ms ++ [mv])) k k)
    (hS : b.FaultSinkVia r ms mv) (hw : b.WCons (logOf (ms ++ [mv]))) :
    ∃ ms', SameProj (blockAboutBy ab own) ms ms' ∧ b.Cons (logOf (ms' ++ [mv])) ∧
      ∀ m a c, r a c → (b.graph (logOf (ms ++ [mv]))).mem a →
        c.idx < labCount b.plab (b.mlog ((logOf (ms' ++ [mv])).take m)) c.tid →
        a.idx < labCount b.plab (b.mlog ((logOf (ms' ++ [mv])).take m)) a.tid := by
  obtain ⟨hW, hc⟩ := hw
  have htag : ∀ q ∈ b.mlog (logOf (ms ++ [mv])), q.1 < numThr (b.mlog (logOf (ms ++ [mv]))) :=
    fun q hq => lt_nthr hq
  obtain ⟨ms', hs, hcons, hclos⟩ :=
    reorder_wholeB_last_dep hte hthr hown _ r htg htag hF hC hT hr hac hA hW hc hS
  refine ⟨ms', hs, fun m => ?_, hclos⟩
  have hsb : SameProj (blockAboutBy ab own) (ms ++ [mv]) (ms' ++ [mv]) := SameProj.append hs [mv]
  have hmem : ∀ y ∈ (logOf (ms' ++ [mv])).take m, y ∈ logOf (ms ++ [mv]) := fun y hy =>
    mem_of_sameThreads (sameThreads_of_sameProj hown (SameProj.logOf_blockAboutBy hsb))
      (List.mem_of_mem_take hy)
  have htag' : ∀ q ∈ b.mlog ((logOf (ms' ++ [mv])).take m),
      q.1 < numThr (b.mlog ((logOf (ms' ++ [mv])).take m)) := fun q hq => lt_nthr hq
  have hle : numThr (b.mlog ((logOf (ms' ++ [mv])).take m)) ≤ numThr (b.mlog (logOf (ms ++ [mv]))) :=
    nthr_le_of fun q hq => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
      exact htag _ (List.mem_map.mpr ⟨y, hmem y hy, rfl⟩)
  exact graphN_shrink hext hle htag' (hcons m).1 (hcons m).2

/-- **Lemma 1 with lemma 3, consistent in order, labelled entries about a common thread joined
along `r`**: `reorder_wholeB_last_via` over the log's own model threads, so the re-ordered log is
consistent in order (`Cons`), its prefixes closed along `r` (`r` a relation on the events of the
whole log's graph). It asks `UnlabOwn` of the moves before the last only:
`prefixReachable_wholeB_last_fresh` with no unlabelled entry about another thread before the last
move. -/
theorem prefixReachable_wholeB_last_path (hte : b.model.TruncExact)
    (hext : ReadsEvents b.model.cons) (hthr : Function.Injective b.thr) (r : Rel)
    {ms : List (Tid × List (Ev E (Access X V b.AMd)))} {mv : Tid × List (Ev E (Access X V b.AMd))}
    (htg : Tagged (ms ++ [mv])) (hU : b.UnlabOwn (logOf ms))
    (hC : b.CommonPoVia r (logOf (ms ++ [mv])) (numThr (b.mlog (logOf (ms ++ [mv])))))
    (hr : Rel.Sub (b.graph (logOf (ms ++ [mv]))).porfStep r)
    (hac : Acyclic (fun a c => r a c ∧ (b.graph (logOf (ms ++ [mv]))).mem a ∧
      (b.graph (logOf (ms ++ [mv]))).mem c))
    (hA : ∀ k, ¬ Relation.TransGen (b.BlockStepVia r (ms ++ [mv])) k k)
    (hS : b.FaultSinkVia r ms mv) (hw : b.WCons (logOf (ms ++ [mv]))) :
    ∃ ms', SameBlocks ms ms' ∧ b.Cons (logOf (ms' ++ [mv])) ∧
      ∀ m a c, r a c → (b.graph (logOf (ms ++ [mv]))).mem a →
        c.idx < labCount b.plab (b.mlog ((logOf (ms' ++ [mv])).take m)) c.tid →
        a.idx < labCount b.plab (b.mlog ((logOf (ms' ++ [mv])).take m)) a.tid :=
  prefixReachable_wholeB_last_fresh hte hext hthr r htg (.of_unlabOwn hU) hC
    (thruVia_of_unlabOwn hU hC) hr hac hA hS hw

/-- **Lemma 1 with lemma 3, consistent in order**: `prefixReachable_wholeB_last_path` with the
labelled entries about a common thread in program order (`CommonPo`). It asks `UnlabOwn` of the
moves before the last only, as the path form does: the last move, kept last, may be about every
thread (`stopMoves_commonPo_of`). -/
theorem prefixReachable_wholeB_last_via (hte : b.model.TruncExact)
    (hext : ReadsEvents b.model.cons) (hthr : Function.Injective b.thr) (r : Rel)
    {ms : List (Tid × List (Ev E (Access X V b.AMd)))} {mv : Tid × List (Ev E (Access X V b.AMd))}
    (htg : Tagged (ms ++ [mv])) (hU : b.UnlabOwn (logOf ms))
    (hC : b.CommonPo (logOf (ms ++ [mv]))) (hr : Rel.Sub (b.graph (logOf (ms ++ [mv]))).porfStep r)
    (hac : Acyclic (fun a c => r a c ∧ (b.graph (logOf (ms ++ [mv]))).mem a ∧
      (b.graph (logOf (ms ++ [mv]))).mem c))
    (hA : ∀ k, ¬ Relation.TransGen (b.BlockStepVia r (ms ++ [mv])) k k)
    (hS : b.FaultSinkVia r ms mv) (hw : b.WCons (logOf (ms ++ [mv]))) :
    ∃ ms', SameBlocks ms ms' ∧ b.Cons (logOf (ms' ++ [mv])) ∧
      ∀ m a c, r a c → (b.graph (logOf (ms ++ [mv]))).mem a →
        c.idx < labCount b.plab (b.mlog ((logOf (ms' ++ [mv])).take m)) c.tid →
        a.idx < labCount b.plab (b.mlog ((logOf (ms' ++ [mv])).take m)) a.tid :=
  prefixReachable_wholeB_last_path hte hext hthr r htg hU (CommonPoN.via hC hr) hr hac hA hS
    hw

/-- **Lemma 1 of the bridge: a log of moves consistent as a whole, its last move a sink, has a
re-ordering of the moves before the last, the last kept last, consistent in order**, under a
truncation-exact model that reads only events, for a binding whose model threads are the pool's,
when its labelled entries about a common thread are in program order (`CommonPo`), the unlabelled
entries of the moves before the last are about their own thread only (`UnlabOwn`) and its moves are
acyclic along `po ∪ rf` (`BlockAcyclic`): `prefixReachable_wholeB` with the faulting move kept last
(`prefixReachable_wholeB_last_via` along `po ∪ rf`). -/
theorem prefixReachable_wholeB_last (hte : b.model.TruncExact) (hext : ReadsEvents b.model.cons)
    (hthr : Function.Injective b.thr) {ms : List (Tid × List (Ev E (Access X V b.AMd)))}
    {mv : Tid × List (Ev E (Access X V b.AMd))} (htg : Tagged (ms ++ [mv]))
    (hU : b.UnlabOwn (logOf ms)) (hC : b.CommonPo (logOf (ms ++ [mv])))
    (hA : b.BlockAcyclic (ms ++ [mv]) (numThr (b.mlog (logOf (ms ++ [mv])))))
    (hS : b.FaultSink ms mv (numThr (b.mlog (logOf (ms ++ [mv])))))
    (hw : b.WCons (logOf (ms ++ [mv]))) :
    ∃ ms', SameBlocks ms ms' ∧ b.Cons (logOf (ms' ++ [mv])) := by
  obtain ⟨ms', hs, hcons, -⟩ := prefixReachable_wholeB_last_via hte hext hthr
    (b.graph (logOf (ms ++ [mv]))).porfStep htg hU hC (fun _ _ h => h)
    (Acyclic.mono (fun _ _ h => h.1) (porf_acyclic_of_cons hte hw.1 hw.2)) hA hS hw
  exact ⟨ms', hs, hcons⟩

/-- **The `hM` of the keyed closures with no keys, from the bridge with the faulting move kept
last, along facets**: for a program whose steps never request a barrier, started with one thread,
under a truncation-exact model that reads only events, which keeps `po ∪ rf ∪ cau` acyclic on its
consistent graphs (`SplitModel.TruncExact.porfc_acyclic`), and model threads that are the pool's, every log of the moves of such a run that is consistent as a whole has a
re-ordering of the moves before the fault, keeping each facet's order (and each key's, with no
keys: `keyTouchF`, consumed by `PostUB.Reports.of_relabelOnF`), the fault last, consistent in order, when
the moves of every such log are acyclic along `po ∪ rf ∪ cau` and its faulting move is a sink along
it. Spawns of either kind and detaches included: the labelled entries about a common facet are
joined along `po ∪ rf ∪ cau` and the edges into the run's last failed join
(`commonPoF_of_shape`), which leave the moves acyclic and the faulting move a sink
(`blockAcyclic_intoFail`, `faultSinkVia_intoFail`), and the moves before the fault have no global
event (`stopMoves_noGlobal`), the faulting move, kept last, may. -/
theorem hM_of_faultSink {σ μ ε : Type} {p : Prog σ μ ε E C R (Access X V b.AMd)}
    (hp : p.NoBarReq) {po : POrc} {m : μ} {s₀ : σ} {c₀ : C} {ekey : E → Empty → Bool}
    {mkey : Access X V b.AMd → Empty → Bool} (hte : b.model.TruncExact)
    (hext : ReadsEvents b.model.cons) (hthr : Function.Injective b.thr)
    (hA : ∀ ms mv, StopMoves p po (Cfg.init m s₀ c₀) (ms ++ [mv]) → b.WCons (logOf (ms ++ [mv])) →
      (∀ k, ¬ Relation.TransGen
        (b.BlockStepVia (b.graph (logOf (ms ++ [mv]))).porfcStep (ms ++ [mv])) k k) ∧
        b.FaultSinkVia (b.graph (logOf (ms ++ [mv]))).porfcStep ms mv) :
    ∀ ms mv, StopMoves p po (Cfg.init m s₀ c₀) (ms ++ [mv]) →
      b.wholeModel (.fin (logOf (ms ++ [mv]))) →
      ∃ ms', SameProj (keyTouchF ekey mkey) ms ms' ∧
        b.runModel (.fin (logOf (ms' ++ [mv]))) := by
  intro ms mv hms hw
  have hw' : b.WCons (logOf (ms ++ [mv])) := hw
  obtain ⟨i, f, -, hf⟩ := hms.faultRun
  have hS : LogShape (Cfg.init (R := R) m s₀ c₀) (logOf (ms ++ [mv])) :=
    PostUB.FaultRun.shape_init hf
  have hnb : NoBar (logOf (ms ++ [mv])) := hf.stop_noBar hp (Cfg.init_noBarWait _ _ _)
  have hC := commonPoF_of_shape (b := b) hS hnb hf.stop_failLast
  have hal : b.FailsAlone (ms ++ [mv]) := failsAlone_of_stopMoves hms
  obtain ⟨hA', hS'⟩ := hA ms mv hms hw'
  -- the moves before the fault have no global event (`stopMoves_noGlobal`); the faulting move
  -- may be one, kept last
  have hU₀ : b.UnlabOwnBy Facet.own aboutF (logOf ms) := by
    have h := hS
    rw [logOf_append] at h
    exact unlabOwnF_of_shape h.of_append
      (fun e he => hnb e (by simp only [logOf_append]; exact List.mem_append_left _ he))
      (stopMoves_noGlobal hms)
  obtain ⟨ms', hs, hc, -⟩ := prefixReachable_wholeB_last_dep hte hext hthr aboutF_own_tag _
    hms.tagged (FreshUnlabBy.of_unlabOwnBy hU₀) hC (thruDep_of_unlabOwnBy hU₀ hC)
    (fun _ _ h => .inl (.inl h))
    (acyclic_intoFail hthr hS hw'.1 (Acyclic.mono (fun _ _ h => h.1)
      (Graph.acyclic_porfc_iff.mp (hte.porfc_acyclic hw'.1 hw'.2.1))))
    (blockAcyclic_intoFail hthr hS hw'.1 hal hA') (faultSinkVia_intoFail hthr hS hw'.1 hal hS') hw'
  exact ⟨ms', sameFacetBlocks_iff_keyTouchF_empty.mp hs, hc⟩

variable (b) in
/-- **Every prefix of the log `L'` is closed in the graph of the log `L` along `po ∪ rf`**: an event
of `L`'s graph one `po ∪ rf` step before an event a prefix of `L'` holds is held by that prefix. The
re-ordering of lemma 1 has it (`prefixReachable_wholeB_last_via`); a judgement checked on every
prefix that keeps holding along such re-orderings carries over to the re-ordered log
(`hM_of_faultSink_good`). -/
def PrefixesClosed (L L' : List (Ev E (Access X V b.AMd))) : Prop :=
  ∀ k a c, (b.graph L).porfStep a c → (b.graph L).mem a →
    c.idx < labCount b.plab (b.mlog (L'.take k)) c.tid →
    a.idx < labCount b.plab (b.mlog (L'.take k)) a.tid

/-- **The `hM` of the keyed closures with no keys, over the logs a move predicate admits, with a
judgement intersected**: under a truncation-exact model that reads only events and model threads
that are the pool's, every log of moves `good` admits that is consistent as a whole and accepted
by the judgement `J` has a re-ordering of the moves before the last, keeping each thread's order
(and each key's, with no keys), the last kept last, consistent in order and accepted by `J`, given
that such logs are tagged, their labelled entries about a common thread in program order
(`CommonPo`) and the unlabelled entries of their moves before the last about their own thread
(`UnlabOwn`, `stopMoves_commonPo_of`), that their moves are
acyclic along `po ∪ rf` and their last move a sink, and that `J` holds of a re-ordering of a log it
accepts whose every prefix is closed along `po ∪ rf` (`PrefixesClosed`). Lemma 1
(`prefixReachable_wholeB_last_via` along `po ∪ rf`); the moves of a run that ends at its first
fault are one such predicate (`hM_of_faultSink`, with `J` true). -/
theorem hM_of_faultSink_good {good : List (Tid × List (Ev E (Access X V b.AMd))) → Prop}
    {ekey : E → Empty → Bool} {mkey : Access X V b.AMd → Empty → Bool}
    (hte : b.model.TruncExact) (hext : ReadsEvents b.model.cons) (hthr : Function.Injective b.thr)
    {J : RunModel (Ev E (Access X V b.AMd))}
    (hg : ∀ ms mv, good (ms ++ [mv]) → Tagged (ms ++ [mv]) ∧ b.CommonPo (logOf (ms ++ [mv])) ∧
      b.UnlabOwn (logOf ms))
    (hA : ∀ ms mv, good (ms ++ [mv]) → b.WCons (logOf (ms ++ [mv])) →
      b.BlockAcyclic (ms ++ [mv]) (numThr (b.mlog (logOf (ms ++ [mv])))) ∧
        b.FaultSink ms mv (numThr (b.mlog (logOf (ms ++ [mv])))))
    (hJ : ∀ ms ms' mv, SameBlocks ms ms' →
      b.PrefixesClosed (logOf (ms ++ [mv])) (logOf (ms' ++ [mv])) →
      J (.fin (logOf (ms ++ [mv]))) → J (.fin (logOf (ms' ++ [mv])))) :
    ∀ ms mv, good (ms ++ [mv]) → b.wholeModel (.fin (logOf (ms ++ [mv]))) →
      J (.fin (logOf (ms ++ [mv]))) →
      ∃ ms', SameProj (keyTouch ekey mkey) ms ms' ∧ b.runModel (.fin (logOf (ms' ++ [mv]))) ∧
        J (.fin (logOf (ms' ++ [mv]))) := by
  intro ms mv hgd hw hj
  obtain ⟨htg, hC, hU⟩ := hg ms mv hgd
  obtain ⟨hA', hS⟩ := hA ms mv hgd hw
  obtain ⟨ms', hs, hcons, hclos⟩ := prefixReachable_wholeB_last_via hte hext hthr
    (b.graph (logOf (ms ++ [mv]))).porfStep htg hU hC (fun _ _ h => h)
    (Acyclic.mono (fun _ _ h => h.1) (porf_acyclic_of_cons hte hw.1 hw.2)) hA' hS hw
  exact ⟨ms', sameBlocks_iff_keyTouch_empty.mp hs, hcons, hJ ms ms' mv hs hclos hj⟩

/-! ### Judgements carried by the re-ordering

The re-ordering of lemma 1 along a relation `r` (`prefixReachable_wholeB_last_via`) keeps every
prefix of the re-ordered log closed along `r` in the graph of the log (`PrefixesClosedVia`). A
judgement checked on every prefix carries over when what it reads of a prefix is what the log's
graph has on a closed part: a property of graphs kept by closed parts along `po ∪ rf`
(`everyPrefix_of_prefixesClosed`), and address reuse along `po ∪ rf` with the order its blocks are
kept apart along (`addrOk_of_prefixesClosedVia`), which a re-ordering along `po ∪ rf` alone does
not keep: two overlapping stack blocks of two threads, one ended before the other's marker in the
log, with no `po ∪ rf` path between the end and the marker, can be re-ordered with the marker
first. -/

variable (b) in
/-- **Every prefix of the log `L'` is closed in the graph of the log `L` along the relation `r`**:
an event of `L`'s graph one `r` step before an event a prefix of `L'` holds is held by that prefix
(`prefixReachable_wholeB_last_via`). `PrefixesClosed` is the case `r = po ∪ rf`. -/
def PrefixesClosedVia (r : Rel) (L L' : List (Ev E (Access X V b.AMd))) : Prop :=
  ∀ k a c, r a c → (b.graph L).mem a →
    c.idx < labCount b.plab (b.mlog (L'.take k)) c.tid →
    a.idx < labCount b.plab (b.mlog (L'.take k)) a.tid

/-- Closed along a relation holding `po ∪ rf` is closed along `po ∪ rf`. -/
theorem PrefixesClosedVia.porf {r : Rel} {L L' : List (Ev E (Access X V b.AMd))}
    (hr : Rel.Sub (b.graph L).porfStep r) (h : b.PrefixesClosedVia r L L') :
    b.PrefixesClosed L L' :=
  fun k a c hac ha hc => h k a c (hr _ _ hac) ha hc

/-- **The graph of a prefix of a re-ordering closed along `po ∪ rf`, over the log's model threads,
is a restriction of the log's graph** to a part closed along `po ∪ rf` (`poolGraph_take`). -/
theorem graphN_take_eq_restrict (hthr : Function.Injective b.thr)
    {L L' : List (Ev E (Access X V b.AMd))} (hs : SameCommon L L') (hW : (b.graph L).Wf)
    (hcl : b.PrefixesClosed L L') (m : Nat) :
    (b.graph L).PorfClosed (labCount b.plab (b.mlog (L'.take m))) ∧
      b.graphN (L'.take m) (numThr (b.mlog L)) =
        (b.graph L).restrict (labCount b.plab (b.mlog (L'.take m))) := by
  have hG := graphN_sameCommon hthr hs (numThr (b.mlog L))
  have hmt : b.mlog (L'.take m) = (b.mlog L').take m := by simp [Binding.mlog]
  have hpc : (b.graph L).PorfClosed (labCount b.plab (b.mlog (L'.take m))) :=
    fun a c hac hc => hcl m a c hac (Graph.mem_of_porfStep hW hac).1 hc
  refine ⟨hpc, ?_⟩
  have hrf : (b.graph L).RfClosed (labCount b.plab (b.mlog (L'.take m))) :=
    fun rr w hrw hr => hpc w rr (.inr hrw) hr
  have hW' : (b.graphN L' (numThr (b.mlog L))).Wf := hG ▸ hW
  have hrf' : (b.graphN L' (numThr (b.mlog L))).RfClosed
      (labCount b.plab (b.mlog (L'.take m))) := hG ▸ hrf
  have h := poolGraph_take b.plab (src := PoolEv.src b.rsrc) (key := PoolEv.key b.wkey)
    (L := b.mlog L') (n := numThr (b.mlog L)) m hW' (by rw [← hmt]; exact hrf')
  rw [← hmt] at h
  show _ = (b.graphN L (numThr (b.mlog L))).restrict _
  rw [hG]
  exact h

/-- **The graph of a prefix of a re-ordering closed along `po ∪ rf` is a closed part of the log's
graph**, over its own model threads (`graphN_take_eq_restrict`, `graphN_shrink_eq`). -/
theorem closedPart_of_prefixesClosed (hthr : Function.Injective b.thr)
    {L L' : List (Ev E (Access X V b.AMd))} (hs : SameCommon L L') (hW : (b.graph L).Wf)
    (hcl : b.PrefixesClosed L L') (m : Nat) : (b.graph (L'.take m)).ClosedPart (b.graph L) := by
  obtain ⟨hpc, heq⟩ := graphN_take_eq_restrict hthr hs hW hcl m
  have hrf : (b.graph L).RfClosed (labCount b.plab (b.mlog (L'.take m))) :=
    fun rr w hrw hr => hpc w rr (.inr hrw) hr
  have hWbig : (b.graphN (L'.take m) (numThr (b.mlog L))).Wf := by rw [heq]; exact hW.restrict hrf
  have hle : numThr (b.mlog (L'.take m)) ≤ numThr (b.mlog L) :=
    nthr_le_of fun q hq => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
      exact lt_nthr (List.mem_map.mpr
        ⟨y, mem_of_sameCommon hs (List.mem_of_mem_take hy), rfl⟩)
  obtain ⟨hlab, hrfe, hco⟩ := graphN_shrink_eq hle (fun q hq => lt_nthr hq) hWbig
  refine ⟨_, hpc, ?_, ?_, ?_⟩
  · rw [← heq]; exact hlab.symm
  · rw [← heq]; exact hrfe.symm
  · rw [← heq]; exact hco.symm

/-- **A graph property kept by closed parts holds on every prefix of a re-ordering whose prefixes
are closed along `po ∪ rf`** when it holds of the log's graph (`closedPart_of_prefixesClosed`). -/
theorem everyPrefix_of_prefixesClosed (hthr : Function.Injective b.thr)
    {P : Graph Md X V O → Prop}
    (hP : ∀ G G' : Graph Md X V O, G.Wf → G'.ClosedPart G → P G → P G')
    {L L' : List (Ev E (Access X V b.AMd))} (hs : SameCommon L L') (hW : (b.graph L).Wf)
    (hcl : b.PrefixesClosed L L') (hp : P (b.graph L)) : b.everyPrefix P (.fin L') :=
  fun m => hP _ _ hW (closedPart_of_prefixesClosed hthr hs hW hcl m) hp

/-- **Address reuse holds on every prefix of a re-ordering closed along `po ∪ rf` and an order of
`AddrOkBy`** when the log's graph keeps the blocks apart along that order and meets the reuse rule,
the re-ordered log is consistent in order and the model's happens-before is within `(po ∪ rf)⁺`:
each prefix's graph is a restriction of the log's closed along the order, so its liveness events
are an initial segment of it (`Graph.AddrOkBy.restrict_closed`), the rule survives a part
that keeps its reads' sources (`ReuseRule.restrict`), and on each prefix the order of `R⁺` is
one of the judgement's (`AddrOkByC.of_addrOkBy`). -/
theorem addrOk_of_prefixesClosedVia {B : Type} [DecidableEq B] (hthr : Function.Injective b.thr)
    {lv : LiveView Md X V O B} {rr : ReuseRule Md X V O B}
    (hhb : ∀ G a c, b.model.hb G a c → Relation.TransGen G.porfStep a c)
    {L L' : List (Ev E (Access X V b.AMd))} {l : List Eid} (hs : SameCommon L L')
    (hW : (b.graph L).Wf) (hl : (b.graph L).AddrOkBy lv rr l) (hsync : rr.holds (b.graph L))
    (hcons : b.Cons L')
    (hcl : b.PrefixesClosedVia (fun a c => (b.graph L).porfStep a c ∨ Graph.Before l a c) L L') :
    b.addrOk lv rr (.fin L') := by
  intro m
  show (b.graph (L'.take m)).LiveOk lv rr (b.model.hb (b.graph (L'.take m)))
  have hcl' : b.PrefixesClosed L L' := hcl.porf fun _ _ h => .inl h
  obtain ⟨hpc, heq⟩ := graphN_take_eq_restrict hthr hs hW hcl' m
  have hrf : (b.graph L).RfClosed (labCount b.plab (b.mlog (L'.take m))) :=
    fun rr w hrw hr => hpc w rr (.inr hrw) hr
  -- over the log's model threads
  have hbig : (b.graphN (L'.take m) (numThr (b.mlog L))).AddrOkR lv rr ∧
      rr.holds (b.graphN (L'.take m) (numThr (b.mlog L))) := by
    rw [heq]
    exact ⟨hl.restrict_closed _ fun a d hb hd =>
      hcl m a d (.inr hb) ((hl.mem_iff a).mp (Graph.mem_of_before_left hb)).1 hd,
      rr.restrict hsync hrf⟩
  -- over the prefix's own
  have hWbig : (b.graphN (L'.take m) (numThr (b.mlog L))).Wf := by rw [heq]; exact hW.restrict hrf
  have hle : numThr (b.mlog (L'.take m)) ≤ numThr (b.mlog L) :=
    nthr_le_of fun q hq => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
      exact lt_nthr (List.mem_map.mpr
        ⟨y, mem_of_sameCommon hs (List.mem_of_mem_take hy), rfl⟩)
  obtain ⟨hlab, hrfe, hco⟩ := graphN_shrink_eq hle (fun q hq => lt_nthr hq) hWbig
  obtain ⟨l', hl'⟩ := (exists_congr fun _ => Graph.addrOkBy_congr hlab hrfe hco).mp hbig.1
  exact ⟨⟨l', Graph.AddrOkByC.of_addrOkBy hl' (Graph.hb_sub_liveStep (hcons m).1 (hhb _))⟩,
    (rr.congr hlab hrfe hco).mp hbig.2⟩

/-- **The `hM` of the keyed closures with no keys, along a relation chosen per log, with a
judgement intersected**: as `hM_of_faultSink_good`, the re-ordering taken along a relation `r`
holding `po ∪ rf` and acyclic among the log's events, chosen for each log `good` admits that is
consistent as a whole and that `J` accepts, along which the moves are acyclic, the last move is a
sink, and `J` holds of a re-ordering consistent in order whose every prefix is closed along `r`
(`PrefixesClosedVia`). Lemma 1 along `r` (`prefixReachable_wholeB_last_via`). -/
theorem hM_of_faultSink_via {good : List (Tid × List (Ev E (Access X V b.AMd))) → Prop}
    {ekey : E → Empty → Bool} {mkey : Access X V b.AMd → Empty → Bool}
    (hte : b.model.TruncExact) (hext : ReadsEvents b.model.cons) (hthr : Function.Injective b.thr)
    {J : RunModel (Ev E (Access X V b.AMd))}
    (hg : ∀ ms mv, good (ms ++ [mv]) → Tagged (ms ++ [mv]) ∧ b.CommonPo (logOf (ms ++ [mv])) ∧
      b.UnlabOwn (logOf ms))
    (hA : ∀ ms mv, good (ms ++ [mv]) → b.WCons (logOf (ms ++ [mv])) →
      J (.fin (logOf (ms ++ [mv]))) →
      ∃ r : Rel, Rel.Sub (b.graph (logOf (ms ++ [mv]))).porfStep r ∧
        Acyclic (fun a c => r a c ∧ (b.graph (logOf (ms ++ [mv]))).mem a ∧
          (b.graph (logOf (ms ++ [mv]))).mem c) ∧
        (∀ k, ¬ Relation.TransGen (b.BlockStepVia r (ms ++ [mv])) k k) ∧
        b.FaultSinkVia r ms mv ∧
        ∀ ms', SameBlocks ms ms' → b.Cons (logOf (ms' ++ [mv])) →
          b.PrefixesClosedVia r (logOf (ms ++ [mv])) (logOf (ms' ++ [mv])) →
          J (.fin (logOf (ms' ++ [mv])))) :
    ∀ ms mv, good (ms ++ [mv]) → b.wholeModel (.fin (logOf (ms ++ [mv]))) →
      J (.fin (logOf (ms ++ [mv]))) →
      ∃ ms', SameProj (keyTouch ekey mkey) ms ms' ∧ b.runModel (.fin (logOf (ms' ++ [mv]))) ∧
        J (.fin (logOf (ms' ++ [mv]))) := by
  intro ms mv hgd hw hj
  obtain ⟨htg, hC, hU⟩ := hg ms mv hgd
  obtain ⟨r, hr, hac, hA', hS, hJ⟩ := hA ms mv hgd hw hj
  obtain ⟨ms', hs, hcons, hclos⟩ :=
    prefixReachable_wholeB_last_via hte hext hthr r htg hU hC hr hac hA' hS hw
  exact ⟨ms', sameBlocks_iff_keyTouch_empty.mp hs, hcons, hJ ms' hs hcons hclos⟩

variable (b) in
/-- **The moves of a log are acyclic, the last a sink, along `po ∪ rf` and an order its blocks are
kept apart along**: the log's graph has no cycle of `R = po ∪ rf ∪ co_L ∪ fr_L` through a liveness
event (`Graph.NoLiveCycle`, decidable), and some order of `Graph.AddrOkByC`, with the model's
happens-before, extends `po ∪ rf` to a relation along which the moves are acyclic (`BlockStepVia`)
and no step leaves the last move (`FaultSinkVia`). It is the `hA` of the bridge with address reuse
intersected (`hM_of_faultSink_addrOk`); with no liveness event the order is empty and it is
`BlockAcyclic ∧ FaultSink` (`blockAcyclicLive_of_noLive`).

**Where `NoLiveCycle` holds** [inferred]. Of every graph consistent under SC, whose `po ∪ rf ∪ co ∪
fr` is acyclic. Of every graph consistent under RC11 in which every two conflicting accesses of a
liveness byte are ordered by happens-before: coherence (`irrefl (hb ; eco?)`) then orders each
`co_L` and `fr_L` step by happens-before, which lies in `(po ∪ rf)⁺`, and RC11 makes `po ∪ rf`
acyclic. Not of every graph consistent under RC11: a message passed through relaxed accesses that
orders a write of a liveness byte before a read of that byte which does not see it (a race on the
byte, which a race rule may judge as a read of an undefined value rather than a fault) closes a
cycle `w → po → rf → po → r → fr → w` through the write, while address reuse may accept the graph.
For a program with such a run, this is a hypothesis that fails, and the bridge says nothing of it.
-/
def BlockAcyclicLive {B : Type} [DecidableEq B] (lv : LiveView Md X V O B)
    (rr : ReuseRule Md X V O B) (ms : List (Tid × List (Ev E (Access X V b.AMd)))) (mv : Tid × List (Ev E (Access X V b.AMd))) :
    Prop :=
  (b.graph (logOf (ms ++ [mv]))).NoLiveCycle lv ∧
    ∃ l, (b.graph (logOf (ms ++ [mv]))).AddrOkByC lv rr
        (b.model.hb (b.graph (logOf (ms ++ [mv])))) l ∧
      (∀ k, ¬ Relation.TransGen (b.BlockStepVia
        (fun a c => (b.graph (logOf (ms ++ [mv]))).porfStep a c ∨ Graph.Before l a c)
        (ms ++ [mv])) k k) ∧
      b.FaultSinkVia
        (fun a c => (b.graph (logOf (ms ++ [mv]))).porfStep a c ∨ Graph.Before l a c) ms mv

/-- **With no liveness event, `BlockAcyclicLive` is `BlockAcyclic ∧ FaultSink`**: the order is
empty, so the relation is `po ∪ rf`. Over logs that carry no liveness event the bridge with address
reuse asks what the bridge alone asks. -/
theorem blockAcyclicLive_of_noLive {B : Type} [DecidableEq B] {lv : LiveView Md X V O B}
    {rr : ReuseRule Md X V O B} {ms : List (Tid × List (Ev E (Access X V b.AMd)))} {mv : Tid × List (Ev E (Access X V b.AMd))}
    (hno : ∀ e, ¬ (b.graph (logOf (ms ++ [mv]))).IsLive lv e)
    (hA : b.BlockAcyclic (ms ++ [mv]) (numThr (b.mlog (logOf (ms ++ [mv])))))
    (hS : b.FaultSink ms mv (numThr (b.mlog (logOf (ms ++ [mv]))))) :
    b.BlockAcyclicLive lv rr ms mv := by
  have hnb : ∀ a c, ¬ Graph.Before [] a c := fun _ _ ⟨_, _, _, h, _⟩ => by simp at h
  have hsub : Rel.Sub (fun a c => (b.graph (logOf (ms ++ [mv]))).porfStep a c ∨ Graph.Before [] a c)
      (b.graph (logOf (ms ++ [mv]))).porfStep := fun a c h => h.elim id fun h' => (hnb a c h').elim
  have hmono : ∀ x y, b.BlockStepVia
      (fun a c => (b.graph (logOf (ms ++ [mv]))).porfStep a c ∨ Graph.Before [] a c)
      (ms ++ [mv]) x y → b.BlockStep (ms ++ [mv]) (numThr (b.mlog (logOf (ms ++ [mv])))) x y :=
    fun _ _ h => BlockStepVia.mono hsub h
  have hlift : ∀ x y, Relation.TransGen (b.BlockStepVia
      (fun a c => (b.graph (logOf (ms ++ [mv]))).porfStep a c ∨ Graph.Before [] a c)
      (ms ++ [mv])) x y →
      Relation.TransGen (b.BlockStep (ms ++ [mv]) (numThr (b.mlog (logOf (ms ++ [mv]))))) x y := by
    intro x y h
    induction h with
    | single h => exact .single (hmono _ _ h)
    | tail _ h ih => exact .tail ih (hmono _ _ h)
  refine ⟨fun e he => (hno e he).elim, [], ⟨List.nodup_nil,
    fun e => ⟨fun h => by simp at h, fun h => (hno e h).elim⟩,
    fun _ _ ha => by simp at ha, fun _ _ ha => by simp at ha, fun i hi => by simp at hi⟩,
    fun k hk => hA k (hlift k k hk), fun k hk => hS k (hmono _ _ hk)⟩

/-- **The `hM` of the keyed closures with no keys, address reuse and a judgement kept by closed
parts intersected**: under a truncation-exact model that reads only events, whose happens-before
is within `(po ∪ rf)⁺`, with model threads that are the pool's, every log of moves `good` admits
that is consistent as a whole, accepted by address reuse on every prefix (`Binding.addrOk`) and
with `P` on every prefix (`Binding.everyPrefix`; the proof reads `P` of the whole graph only), with
`P` kept by closed parts (`Graph.ClosedPart`), has a re-ordering of the
moves before the last, keeping each thread's order, the last kept last, consistent in order,
accepted by address reuse on every prefix and with `P` on every prefix; given that such logs are
tagged, in program order (`CommonPo`) with the unlabelled entries of their moves before the last
about their own thread (`UnlabOwn`), and that their moves are acyclic with the last a sink along
`po ∪ rf` and an order of
address reuse (`BlockAcyclicLive`). The re-ordering is lemma 1 along that relation
(`hM_of_faultSink_via`); address reuse carries over along it (`addrOk_of_prefixesClosedVia`), `P`
along `po ∪ rf` (`everyPrefix_of_prefixesClosed`). -/
theorem hM_of_faultSink_addrOk {B : Type} [DecidableEq B] {lv : LiveView Md X V O B}
    {rr : ReuseRule Md X V O B}
    {good : List (Tid × List (Ev E (Access X V b.AMd))) → Prop}
    {ekey : E → Empty → Bool} {mkey : Access X V b.AMd → Empty → Bool}
    (hte : b.model.TruncExact) (hext : ReadsEvents b.model.cons) (hthr : Function.Injective b.thr)
    (hhb : ∀ G a c, b.model.hb G a c → Relation.TransGen G.porfStep a c)
    {P : Graph Md X V O → Prop}
    (hP : ∀ G G' : Graph Md X V O, G.Wf → G'.ClosedPart G → P G → P G')
    (hg : ∀ ms mv, good (ms ++ [mv]) → Tagged (ms ++ [mv]) ∧ b.CommonPo (logOf (ms ++ [mv])) ∧
      b.UnlabOwn (logOf ms))
    (hA : ∀ ms mv, good (ms ++ [mv]) → b.WCons (logOf (ms ++ [mv])) →
      b.addrOk lv rr (.fin (logOf (ms ++ [mv]))) → b.BlockAcyclicLive lv rr ms mv) :
    ∀ ms mv, good (ms ++ [mv]) → b.wholeModel (.fin (logOf (ms ++ [mv]))) →
      b.addrOk lv rr (.fin (logOf (ms ++ [mv]))) ∧ b.everyPrefix P (.fin (logOf (ms ++ [mv]))) →
      ∃ ms', SameProj (keyTouch ekey mkey) ms ms' ∧ b.runModel (.fin (logOf (ms' ++ [mv]))) ∧
        (b.addrOk lv rr (.fin (logOf (ms' ++ [mv]))) ∧
          b.everyPrefix P (.fin (logOf (ms' ++ [mv])))) := by
  refine hM_of_faultSink_via (J := fun ρ => b.addrOk lv rr ρ ∧ b.everyPrefix P ρ) hte hext hthr hg
    fun ms mv hgd hw hj => ?_
  obtain ⟨hnc, l, hl, hA', hS⟩ := hA ms mv hgd hw hj.1
  have hlR : (b.graph (logOf (ms ++ [mv]))).AddrOkBy lv rr l :=
    (Graph.addrOkByC_iff_of_noCycle hnc (Graph.not_dangles_of_wf hw.1)
      (Graph.hb_sub_liveStep hw.1 (hhb _))).mp hl
  have hfull : ∀ Q : Graph Md X V O → Prop, b.everyPrefix Q (.fin (logOf (ms ++ [mv]))) →
      Q (b.graph (logOf (ms ++ [mv]))) := fun Q h => by
    have := h (logOf (ms ++ [mv])).length
    rwa [List.take_length] at this
  refine ⟨_, fun _ _ h => .inl h,
    Graph.acyclic_porf_before hlR (porf_acyclic_of_cons hte hw.1 hw.2), hA', hS,
    fun ms' hs hcons hcl => ⟨?_, ?_⟩⟩
  · exact addrOk_of_prefixesClosedVia hthr hhb (show SameBlocks (ms ++ [mv]) (ms' ++ [mv]) from SameProj.append hs [mv]).sameCommon hw.1 hlR
      (hfull _ hj.1).2 hcons hcl
  · exact everyPrefix_of_prefixesClosed hthr hP (show SameBlocks (ms ++ [mv]) (ms' ++ [mv]) from SameProj.append hs [mv]).sameCommon hw.1
      (hcl.porf fun _ _ h => .inl h) (hfull _ hj.2)

/-! ### Which faulting moves are sinks -/

/-- The thread or object a label names: a creation, a join, a failed join, a detach, an arrival,
a leave, a drop, of either kind (a meeting's arrival and leave name their rendezvous). -/
def labNamed : Lab Md X V O → Option Nat
  | .spawn u _ | .join u | .early u | .rejoin u | .detach u | .arrive u _ _ | .leave u _ _
  | .drop u _ _ => some u
  | _ => none

omit [DecidableEq X] in
/-- **A label names, through the model's threads, a thread or object its pool event names.** -/
theorem plab_named {q : PoolEv E (Access X V b.AMd)} {l : Lab Md X V O} (h : b.plab q = some l)
    {u : Nat} (hu : labNamed l = some u) : ∃ t, b.thr t = u ∧ q.names t = true := by
  cases q with
  | ev e =>
    simp only [Binding.plab, PoolEv.labVia, Option.map_eq_some_iff] at h
    obtain ⟨o, -, rfl⟩ := h
    simp [labNamed] at hu
  | mem acc =>
    simp only [Binding.plab, PoolEv.labVia, Option.some.injEq] at h
    subst h
    cases acc <;> simp [Binding.alab, Access.lab, Lab.mapMd, labNamed] at hu
  | spawn t _ | join t | leave t _ | drop t _ _ | detach t | arrive t _ _ =>
    simp only [Binding.plab, PoolEv.labVia, Option.some.injEq] at h
    subst h
    simp only [labNamed, Option.some.injEq] at hu
    exact ⟨t, hu, by simp [PoolEv.names]⟩
  | badJoin t why =>
    cases why <;> simp only [Binding.plab, PoolEv.labVia, Option.some.injEq, reduceCtorEq] at h <;>
      subst h <;> simp only [labNamed, Option.some.injEq] at hu <;>
      exact ⟨t, hu, by simp [PoolEv.names]⟩
  | rdv t e =>
    cases e with
    | meet n kd | gathered n =>
      simp only [Binding.plab, PoolEv.labVia, Option.some.injEq] at h
      subst h
      simp only [labNamed, Option.some.injEq] at hu
      exact ⟨t, hu, by simp [PoolEv.names]⟩
    | new | quit _ => simp [Binding.plab, PoolEv.labVia] at h
  | test t _ m =>
    cases m with
    | none => simp [Binding.plab, PoolEv.labVia] at h
    | some m =>
      simp only [Binding.plab, PoolEv.labVia, Option.some.injEq] at h
      subst h
      simp only [labNamed, Option.some.injEq] at hu
      exact ⟨t, hu, by simp [PoolEv.names]⟩
  | newBar _ | badBar _ _ | free _ => simp [Binding.plab, PoolEv.labVia] at h

omit [DecidableEq X] in
/-- **A program-order edge between the events of two labelled entries makes them depend**: within
a model thread they are of one pool thread; across threads the labels at the edge's ends name a
common thread or barrier (a creation and the created thread's events, a join and the joined
thread's, the two ends of a spawn-join, failed-join or barrier edge). -/
theorem dep_of_poStep (hthr : Function.Injective b.thr) {G : Graph Md X V O} {a c : Eid}
    {x y : Ev E (Access X V b.AMd)} (hx : G.lab a = b.lab x) (hy : G.lab c = b.lab y)
    (hxt : a.tid = b.thr x.1) (hyt : c.tid = b.thr y.1) (h : G.poStep a c) : dep x y = true := by
  have names : ∀ {z : Ev E (Access X V b.AMd)} {l : Lab Md X V O} {u : Nat},
      b.lab z = some l → labNamed l = some u → ∃ t, b.thr t = u ∧ about t z = true :=
    fun hz hu => let ⟨t, ht, hn⟩ := plab_named hz hu; ⟨t, ht, by simp [about, hn]⟩
  rcases Graph.poStep_iff_union.mp h with ⟨ht, -, -⟩ | ⟨ha, -⟩ | ⟨hc, -⟩ | ⟨u, ha, hc⟩ |
    (⟨u, ha, hc⟩ | ⟨u, ha, hc⟩) | ⟨bb, k, ⟨ha, _, hc⟩ | ⟨ha, _, _, hc, -⟩⟩
  · have e : x.1 = y.1 := hthr (hxt.symm.trans (ht.trans hyt))
    exact dep_iff.mpr ⟨x.1, about_of_tag rfl, about_of_tag e.symm⟩
  · obtain ⟨t, ht, hxa⟩ := names (hx.symm.trans ha) rfl
    exact dep_iff.mpr ⟨t, hxa, about_of_tag (hthr (hyt.symm.trans ht.symm))⟩
  · obtain ⟨t, ht, hya⟩ := names (hy.symm.trans hc) rfl
    exact dep_iff.mpr ⟨t, about_of_tag (hthr (hxt.symm.trans ht.symm)), hya⟩
  all_goals
    obtain ⟨t, ht, hxa⟩ := names (hx.symm.trans ha) rfl
    obtain ⟨t', ht', hya⟩ := names (hy.symm.trans hc) rfl
    exact dep_iff.mpr ⟨t, hxa, hthr (ht'.trans ht.symm) ▸ hya⟩

omit [DecidableEq X] in
/-- An entry the judgement that drops a faulting move's writes keeps (`notWrite`) writes nothing. -/
theorem lab_isW_of_notWrite {x : Ev E (Access X V b.AMd)} (hx : notWrite x = true)
    {l : Lab Md X V O} (hl : b.lab x = some l) : l.isW = false := by
  obtain ⟨t, q⟩ := x
  simp only [Binding.lab, Binding.plab] at hl
  cases q with
  | mem acc =>
    cases acc with
    | write _ _ _ => simp [notWrite] at hx
    | update _ _ _ _ => simp [notWrite] at hx
    | read _ _ _ => simp only [PoolEv.labVia, Option.some.injEq] at hl; subst hl; rfl
    | fence _ => simp only [PoolEv.labVia, Option.some.injEq] at hl; subst hl; rfl
  | ev e =>
    simp only [PoolEv.labVia, Option.map_eq_some_iff] at hl
    obtain ⟨o, -, rfl⟩ := hl
    rfl
  | badJoin u why =>
    cases why <;> simp only [PoolEv.labVia, Option.some.injEq, reduceCtorEq] at hl <;> subst hl <;>
      rfl
  | newBar _ | badBar _ _ | free _ => simp [PoolEv.labVia] at hl
  | test _ _ m =>
    cases m <;> simp only [PoolEv.labVia, Option.some.injEq, reduceCtorEq] at hl
    subst hl; rfl
  | rdv _ e =>
    cases e <;> simp only [PoolEv.labVia, Option.some.injEq, reduceCtorEq] at hl <;> subst hl <;>
      rfl
  | spawn _ _ | join _ | leave _ _ | drop _ _ _ | detach _ | arrive _ _ _ =>
    simp only [PoolEv.labVia, Option.some.injEq] at hl; subst hl; rfl

/-- **A last move that writes nothing is a sink**, under a truncation-exact model, for a binding
whose model threads are the pool's, in a consistent graph whose labelled entries about a common
thread are in program order (`CommonPoN`): a reads-from edge leaves only a write, and a
program-order edge back to an earlier move would close a cycle with the program order `CommonPoN`
gives (`dep_of_poStep`). -/
theorem faultSink_of_noWrite (hte : b.model.TruncExact) (hthr : Function.Injective b.thr)
    {ms : List (Tid × List (Ev E (Access X V b.AMd)))} {mv : Tid × List (Ev E (Access X V b.AMd))}
    {n : Nat} (htag : ∀ q ∈ b.mlog (logOf (ms ++ [mv])), q.1 < n)
    (hC : b.CommonPoN (logOf (ms ++ [mv])) n) (hW : (b.graphN (logOf (ms ++ [mv])) n).Wf)
    (hc : b.model.cons (b.graphN (logOf (ms ++ [mv])) n))
    (hnw : ∀ x ∈ mv.2, ∀ l, b.lab x = some l → l.isW = false) : b.FaultSink ms mv n := by
  intro k ⟨P₁, β₁, Q₁, P₂, β₂, Q₂, A₁, d, B₁, A₂, e, B₂, h₁, h₂, hk₁, hk₂, hne, hd₁, he₂, hd, he, hp⟩
  obtain ⟨hP, hβ, -⟩ := split_same h₁.symm hk₁
  subst P₁ β₁
  have hlen : P₂.length < ms.length := by
    have := congrArg List.length h₂
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega
  obtain ⟨M, hM, -⟩ := split_two h₂.symm hlen
  have hthrIn : ∀ x ∈ logOf (ms ++ [mv]), b.thr x.1 < n := fun x hx =>
    htag (b.thr x.1, x.2) (List.mem_map.mpr ⟨x, hx, rfl⟩)
  have hLd : logOf (ms ++ [mv]) = (logOf ms ++ A₁) ++ d :: B₁ := by simp [hd₁]
  have hLe : logOf (ms ++ [mv]) = (logOf P₂ ++ A₂) ++ e :: (B₂ ++ logOf M ++ mv.2) := by
    rw [hM]; simp [he₂]
  have hdm : d ∈ logOf (ms ++ [mv]) := by rw [hLd]; simp
  have hem : e ∈ logOf (ms ++ [mv]) := by rw [hLe]; simp
  have hla : (b.graphN (logOf (ms ++ [mv])) n).lab (b.evAfter (logOf ms ++ A₁) d) = b.lab d := by
    rw [hLd]; exact lab_evAfter (hthrIn d hdm) hd
  have hlc : (b.graphN (logOf (ms ++ [mv])) n).lab (b.evAfter (logOf P₂ ++ A₂) e) = b.lab e := by
    rw [hLe]; exact lab_evAfter (hthrIn e hem) he
  rcases hp with hpo | hrf
  · -- program order back to an earlier move closes a cycle
    have hdep := dep_of_poStep hthr hla hlc rfl rfl hpo
    obtain ⟨t, htd, hte'⟩ := dep_iff.mp hdep
    have hL : logOf (ms ++ [mv]) = (logOf P₂ ++ A₂) ++ e :: (B₂ ++ logOf M ++ A₁) ++ d :: B₁ := by
      rw [hLe]; simp [hd₁]
    have hAd : (logOf P₂ ++ A₂) ++ e :: (B₂ ++ logOf M ++ A₁) = logOf ms ++ A₁ := by
      rw [hM]; simp [he₂]
    have hpo' := hC _ e _ d _ hL (dep_iff.mpr ⟨t, hte', htd⟩) he hd
    rw [hAd] at hpo'
    exact porf_acyclic_of_cons hte hW hc _ (Relation.TransGen.trans (.single (Or.inl hpo))
      (transGen_mono (fun _ _ h => Or.inl h) hpo'))
  · -- reads-from leaves a write
    obtain ⟨l, hl, hw⟩ := (hW.rf_dom _ _ hrf).2.1
    rw [hla] at hl
    rw [hnw d (by rw [hd₁]; simp) l hl] at hw
    cases hw

/-- **A faulting move judged with its writes dropped is a sink** (`faultSink_of_noWrite`): what
`notWrite` keeps writes nothing. -/
theorem faultSink_filter_notWrite (hte : b.model.TruncExact) (hthr : Function.Injective b.thr)
    {ms : List (Tid × List (Ev E (Access X V b.AMd)))} {i : Tid}
    {l : List (Ev E (Access X V b.AMd))} {n : Nat}
    (htag : ∀ q ∈ b.mlog (logOf (ms ++ [(i, l.filter notWrite)])), q.1 < n)
    (hC : b.CommonPoN (logOf (ms ++ [(i, l.filter notWrite)])) n)
    (hW : (b.graphN (logOf (ms ++ [(i, l.filter notWrite)])) n).Wf)
    (hc : b.model.cons (b.graphN (logOf (ms ++ [(i, l.filter notWrite)])) n)) :
    b.FaultSink ms (i, l.filter notWrite) n :=
  faultSink_of_noWrite hte hthr htag hC hW hc fun _ hx _ hl =>
    lab_isW_of_notWrite (List.mem_filter.mp hx).2 hl

/-! ## The re-ordering along the liveness order

Lemma 3 of the bridge at the order address reuse is judged along (`Graph.AddrOkBy`,
`FVM.Libraries.Memory.Binding.Liveness`): the re-ordering along a relation (`reorder_wholeB_via`)
taken at `po ∪ rf` with the order, which is acyclic among the graph's events when `po ∪ rf` is
(`Graph.acyclic_porf_before`). Each prefix of the re-ordered log keeps of the graph a part closed
along the order, so its liveness events are an initial segment of the order and the part has an
order of `R⁺` (`Graph.AddrOkBy.restrict_closed`); closed along `rf`, the part is the prefix's graph
(`poolGraph_take`). The hypothesis left to the instance is that the moves are acyclic along
`po ∪ rf` with the order (`BlockStepVia`). -/

/-- **A log of moves consistent as a whole, whose graph has an order of `AddrOkBy`, has a whole-move
re-ordering each prefix of which is consistent in order and keeps the blocks apart along an order of
`R⁺` (`AddrOkR`)**, under a truncation-exact model, when its labelled entries about a common thread
are in program order (`CommonPoN`), its unlabelled entries are about their own thread only
(`UnlabOwn`), and its moves are acyclic along `po ∪ rf` with the order (`reorder_wholeB_via`). -/
theorem reorder_wholeB_addrOk {B : Type} [DecidableEq B] (hte : b.model.TruncExact)
    (hthr : Function.Injective b.thr) (n : Nat) {lv : LiveView Md X V O B}
    {rr : ReuseRule Md X V O B} {ms : List (Tid × List (Ev E (Access X V b.AMd)))} {l : List Eid}
    (htg : Tagged ms)
    (htag : ∀ q ∈ b.mlog (logOf ms), q.1 < n) (hU : b.UnlabOwn (logOf ms))
    (hC : b.CommonPoN (logOf ms) n) (hl : (b.graphN (logOf ms) n).AddrOkBy lv rr l)
    (hA : ∀ k, ¬ Relation.TransGen (b.BlockStepVia
      (fun a c => (b.graphN (logOf ms) n).porfStep a c ∨ Graph.Before l a c) ms) k k)
    (hW : (b.graphN (logOf ms) n).Wf) (hc : b.model.cons (b.graphN (logOf ms) n)) :
    ∃ ms', SameBlocks ms ms' ∧
      (∀ m, (b.graphN ((logOf ms').take m) n).Wf ∧
        b.model.cons (b.graphN ((logOf ms').take m) n)) ∧
      ∀ m, (b.graphN ((logOf ms').take m) n).AddrOkR lv rr := by
  obtain ⟨ms', hs, hcons, hclos⟩ := reorder_wholeB_via hte hthr n
    (fun a c => (b.graphN (logOf ms) n).porfStep a c ∨ Graph.Before l a c) ms.length ms rfl htg
    htag hU (hC.via fun _ _ h => .inl h) (fun _ _ h => .inl h)
    (Graph.acyclic_porf_before hl (porf_acyclic_of_cons hte hW hc)) hA hW hc
  have hG := graphN_sameCommon hthr hs.sameCommon n
  refine ⟨ms', hs, hcons, fun m => ?_⟩
  -- the prefix keeps the sources of its reads, so its graph is a restriction of the log's
  have hmt : b.mlog ((logOf ms').take m) = (b.mlog (logOf ms')).take m := by simp [Binding.mlog]
  have hrf : (b.graphN (logOf ms) n).RfClosed (labCount b.plab (b.mlog ((logOf ms').take m))) :=
    fun rr w hrw hr => hclos m w rr (.inl (.inr hrw)) (Graph.mem_of_has (hW.rf_dom rr w hrw).2.1) hr
  have heq : b.graphN ((logOf ms').take m) n =
      (b.graphN (logOf ms) n).restrict (labCount b.plab (b.mlog ((logOf ms').take m))) := by
    have hW' : (b.graphN (logOf ms') n).Wf := hG ▸ hW
    have hrf' : (b.graphN (logOf ms') n).RfClosed
        (labCount b.plab (b.mlog ((logOf ms').take m))) := hG ▸ hrf
    have h := poolGraph_take b.plab (src := PoolEv.src b.rsrc) (key := PoolEv.key b.wkey)
      (L := b.mlog (logOf ms')) (n := n) m hW' (by rw [← hmt]; exact hrf')
    rw [← hmt] at h
    rw [hG]
    exact h
  rw [heq]
  exact hl.restrict_closed _ fun a d hb hd =>
    hclos m a d (.inr hb) ((hl.mem_iff a).mp (Graph.mem_of_before_left hb)).1 hd

/-- **The bridge for a judgement intersected with address reuse, the faulting move kept last**: a
log of moves consistent as a whole whose graph keeps the blocks apart along an order `l` of
`AddrOkByC` (the judgement's, with the model's happens-before) and meets the reuse rule
(`ReuseRule`) has a re-ordering of the moves before the last, the last kept last, that is
consistent in order and that address reuse accepts on every prefix (`Binding.addrOk`, on each
prefix's graph over its own model threads, with its happens-before). It asks:
* no cycle of `R = po ∪ rf ∪ co_L ∪ fr_L` through a liveness event of the log's graph
  (`NoLiveCycle`, decidable), under which the judgement's order is one of `R⁺`
  (`addrOkByC_iff_of_noCycle`): the graph is well formed, so no read of it dangles
  (`Graph.not_dangles_of_wf`) and no event is open;
* the model's happens-before within `(po ∪ rf)⁺` on every graph;
* the bridge's hypotheses (`prefixReachable_wholeB_last_via`) at `po ∪ rf` with the order: the
  moves acyclic along it, and the faulting move a sink of it.

The rule carries over to each prefix because the prefix keeps the sources of its reads
(`ReuseRule.restrict`), the graph over the log's model threads agrees with each prefix's own
(`graphN_shrink_eq`, `addrOkBy_congr`), and on each prefix the order of `R⁺` is one of the
judgement's (`AddrOkByC.of_addrOkBy`). -/
theorem prefixReachable_wholeB_last_addrOk {B : Type} [DecidableEq B] (hte : b.model.TruncExact)
    (hext : ReadsEvents b.model.cons) (hthr : Function.Injective b.thr) {lv : LiveView Md X V O B}
    {rr : ReuseRule Md X V O B}
    {ms : List (Tid × List (Ev E (Access X V b.AMd)))} {mv : Tid × List (Ev E (Access X V b.AMd))}
    {l : List Eid} (htg : Tagged (ms ++ [mv])) (hU : b.UnlabOwn (logOf ms))
    (hC : b.CommonPo (logOf (ms ++ [mv])))
    (hhb : ∀ G a c, b.model.hb G a c → Relation.TransGen G.porfStep a c)
    (hl : (b.graph (logOf (ms ++ [mv]))).AddrOkByC lv rr (b.model.hb (b.graph (logOf (ms ++ [mv])))) l)
    (hnc : (b.graph (logOf (ms ++ [mv]))).NoLiveCycle lv)
    (hsync : rr.holds (b.graph (logOf (ms ++ [mv]))))
    (hA : ∀ k, ¬ Relation.TransGen (b.BlockStepVia
      (fun a c => (b.graph (logOf (ms ++ [mv]))).porfStep a c ∨ Graph.Before l a c) (ms ++ [mv])) k k)
    (hS : b.FaultSinkVia
      (fun a c => (b.graph (logOf (ms ++ [mv]))).porfStep a c ∨ Graph.Before l a c) ms mv)
    (hw : b.WCons (logOf (ms ++ [mv]))) :
    ∃ ms', SameBlocks ms ms' ∧ b.Cons (logOf (ms' ++ [mv])) ∧
      b.addrOk lv rr (.fin (logOf (ms' ++ [mv]))) := by
  have hlR : (b.graph (logOf (ms ++ [mv]))).AddrOkBy lv rr l :=
    (Graph.addrOkByC_iff_of_noCycle hnc (Graph.not_dangles_of_wf hw.1)
      (Graph.hb_sub_liveStep hw.1 (hhb _))).mp hl
  obtain ⟨ms', hs, hcons, hclos⟩ := prefixReachable_wholeB_last_via hte hext hthr
    (fun a c => (b.graph (logOf (ms ++ [mv]))).porfStep a c ∨ Graph.Before l a c) htg hU hC
    (fun _ _ h => .inl h) (Graph.acyclic_porf_before hlR (porf_acyclic_of_cons hte hw.1 hw.2)) hA
    hS hw
  refine ⟨ms', hs, hcons, ?_⟩
  intro m
  show (b.graph ((logOf (ms' ++ [mv])).take m)).LiveOk lv rr
    (b.model.hb (b.graph ((logOf (ms' ++ [mv])).take m)))
  have hsb : SameBlocks (ms ++ [mv]) (ms' ++ [mv]) := SameProj.append hs [mv]
  have hW := hw.1
  have hG := graphN_sameCommon hthr hsb.sameCommon (numThr (b.mlog (logOf (ms ++ [mv]))))
  -- the prefix keeps the sources of its reads, so its graph is a restriction of the log's
  have hmt : b.mlog ((logOf (ms' ++ [mv])).take m) = (b.mlog (logOf (ms' ++ [mv]))).take m := by
    simp [Binding.mlog]
  have hrf : (b.graph (logOf (ms ++ [mv]))).RfClosed
      (labCount b.plab (b.mlog ((logOf (ms' ++ [mv])).take m))) :=
    fun rr w hrw hr => hclos m w rr (.inl (.inr hrw)) (Graph.mem_of_has (hW.rf_dom rr w hrw).2.1) hr
  have heq : b.graphN ((logOf (ms' ++ [mv])).take m) (numThr (b.mlog (logOf (ms ++ [mv])))) =
      (b.graph (logOf (ms ++ [mv]))).restrict
        (labCount b.plab (b.mlog ((logOf (ms' ++ [mv])).take m))) := by
    have hW' : (b.graphN (logOf (ms' ++ [mv])) (numThr (b.mlog (logOf (ms ++ [mv]))))).Wf := hG ▸ hW
    have hrf' : (b.graphN (logOf (ms' ++ [mv])) (numThr (b.mlog (logOf (ms ++ [mv]))))).RfClosed
        (labCount b.plab (b.mlog ((logOf (ms' ++ [mv])).take m))) := hG ▸ hrf
    have h := poolGraph_take b.plab (src := PoolEv.src b.rsrc) (key := PoolEv.key b.wkey)
      (L := b.mlog (logOf (ms' ++ [mv]))) (n := numThr (b.mlog (logOf (ms ++ [mv])))) m hW'
      (by rw [← hmt]; exact hrf')
    rw [← hmt] at h
    show _ = (b.graphN (logOf (ms ++ [mv])) (numThr (b.mlog (logOf (ms ++ [mv]))))).restrict _
    rw [hG]
    exact h
  -- over the log's model threads
  have hbig : (b.graphN ((logOf (ms' ++ [mv])).take m) (numThr (b.mlog (logOf (ms ++ [mv]))))).AddrOkR
      lv rr ∧ rr.holds (b.graphN ((logOf (ms' ++ [mv])).take m)
        (numThr (b.mlog (logOf (ms ++ [mv]))))) := by
    rw [heq]
    exact ⟨hlR.restrict_closed _ fun a d hb hd =>
      hclos m a d (.inr hb) ((hlR.mem_iff a).mp (Graph.mem_of_before_left hb)).1 hd,
      rr.restrict hsync hrf⟩
  -- over the prefix's own
  have hWbig : (b.graphN ((logOf (ms' ++ [mv])).take m)
      (numThr (b.mlog (logOf (ms ++ [mv]))))).Wf := by
    rw [heq]; exact hW.restrict hrf
  have hmem : ∀ y ∈ (logOf (ms' ++ [mv])).take m, y ∈ logOf (ms ++ [mv]) := fun y hy =>
    mem_of_sameCommon hsb.sameCommon (List.mem_of_mem_take hy)
  have hle : numThr (b.mlog ((logOf (ms' ++ [mv])).take m)) ≤ numThr (b.mlog (logOf (ms ++ [mv]))) :=
    nthr_le_of fun q hq => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
      exact lt_nthr (List.mem_map.mpr ⟨y, hmem y hy, rfl⟩)
  obtain ⟨hlab, hrfe, hco⟩ := graphN_shrink_eq hle (fun q hq => lt_nthr hq) hWbig
  obtain ⟨l', hl'⟩ := (exists_congr fun _ => Graph.addrOkBy_congr hlab hrfe hco).mp hbig.1
  exact ⟨⟨l', Graph.AddrOkByC.of_addrOkBy hl' (Graph.hb_sub_liveStep (hcons m).1 (hhb _))⟩,
    (rr.congr hlab hrfe hco).mp hbig.2⟩

/-! ## The kept log order: barriers, detaches, failed joins, spawns that order nothing

Some pairs of labelled entries about a common thread or barrier are in no program order of the
graph: two barrier events of one barrier, such as two arrivals at a phase, and a pair with an entry
that the graph orders within its thread only, or only through the creation or the join it fails
against (`PoolEv.logKept`): a detach, a failed join or detach, a spawn that orders nothing. So
`CommonPo` fails on a log with such a pair (module doc). The re-ordering along a relation keeps any
order it is given (`reorder_wholeB_via`), so it can keep the log order of these pairs (`KeptLog`):
the result is then still a whole-move re-ordering that keeps every thread's and every barrier's
order (`SameBlocks`), and the pool's closures apply to it as they are. What the bridge then asks of
the log is `CommonPo` along `r⁺` (`CommonPoVia`), which follows from program order between the
other pairs (`CommonPoNK`) when `r` contains `po ∪ rf ∪ KeptLog` (`commonPoVia_of`); and of the
run, that `po ∪ rf ∪ KeptLog` be acyclic.

What the pool's shape gives of these:
* **`CommonPoNK`**, for a log in which no entry is an object's own and no event other than a barrier
  or rendezvous event names an object (`BarApart`, `FVM.Libraries.Memory.Binding.BarShape`;
  `commonPoNK_of_shape`), whatever its detaches, failed joins and spawns. The moves of a run that
  ends at its first fault have it when the start's objects are sound (`Cfg.ObjsOk`, as at
  `Cfg.init`) and no thread tries to join an object (`NoBarJoin`, left to the instance;
  `stopMoves_commonPoNK`), runs that create barriers and rendezvous, meet, detach threads or start
  threads that order nothing included. A failed join that names a barrier breaks `BarApart`
  (`FVM.Tests.Memory.Binding.RunPo`, `not_barApart_logJB`), though its pairs with the barrier's
  events are kept in log order (`keptLog_logJB`).
* **`UnlabOwn` fails on every run that creates a barrier or a rendezvous**, so the bridges for such
  runs ask fresh creations instead. A creation is unlabelled and about its object, so no log with
  one has `UnlabOwn` (`not_unlabOwn_logA`). It holds of the moves before the fault when they create
  no barrier and their rendezvous events are meetings' arrivals and leaves (`MeetsOnly`;
  `unlabOwn_of_labBar`, `stopMoves_unlabOwn`), every other event that names a thread or an object
  being labelled, but from a start with no object, as `Cfg.init`, such moves have no barrier event
  but meeting events. The moves before the fault of every run that quits no rendezvous (`NoQuit`)
  have their creations fresh (`FreshUnlab`: `stopMoves_freshUnlab`), which the bridges of section
  *Barriers created in the log* ask in its place; a barrier fault is unlabelled and about the
  barrier too, which the bridges with the faulting move kept last allow, asking `UnlabOwn` or
  `FreshUnlab` of the moves before it only.
* **The acyclicity of `po ∪ rf ∪ KeptLog` is a hypothesis on the run**, which a kept pair can break
  while the graph is porf-acyclic: on the runs that order what the model does not see. A thread
  that reads `x`, then starts with a spawn that orders nothing a thread that writes the value read,
  closes a cycle through the spawn (`not_acyclic_logAg`), and the module doc's run with a detach
  closes one through the spawn and the detach. At a barrier, with no unsynchronised drop: a
  synchronising drop does not wait for its phase, so at a barrier that is not strict, a member that
  drops after another arrived, then writes what the other read before arriving, closes a cycle with
  the barrier's log order (`not_acyclic_logDS`); and a thread may arrive at a phase it took no part
  in before, which no program-order edge joins to the earlier phase's arrivals (`not_acyclic_logF`,
  no drop at all, at a strict barrier of one member). An unsynchronised drop breaks it as well (a
  member reads, then exits; another passes the phase the exit completes, then writes what was
  read). A thread may also leave a phase after another arrived at the next one
  (`FVM.Tests.Memory.Binding.BarAcyclic`, `not_acyclic_logLA`, no drop, phase-chained arrivals). It
  holds when the barrier events follow the phases and are logged in phase order, and no labelled
  entry is kept for another reason (`Binding.acyclic_keptLog`,
  `FVM.Libraries.Memory.Binding.BarAcyclic`). -/

variable (b) in
/-- **The log order the bridge keeps**: the event of a labelled entry before the event of a later
labelled entry that depends on it (about a common thread or barrier), when both are barrier events
or one of them is an entry whose order the graph does not give (`PoolEv.logKept`: a detach, a
failed join or detach, a spawn that orders nothing). -/
def KeptLog (L : List (Ev E (Access X V b.AMd))) : Rel := fun a c =>
  ∃ A d B e C, L = A ++ d :: B ++ e :: C ∧
    (d.2.isBarOrRdv = true ∧ e.2.isBarOrRdv = true ∨ d.2.logKept = true ∨ e.2.logKept = true) ∧
    dep d e = true ∧ (b.lab d).isSome ∧ (b.lab e).isSome ∧ a = b.evAfter A d ∧
    c = b.evAfter (A ++ d :: B) e

/-- **`CommonPo` along `r⁺` from program order between the pairs whose kinds the graph orders**,
when `r` contains `po ∪ rf` and the kept log order: a kept pair is one step of `KeptLog`, any other
pair a path of `po`. -/
theorem commonPoVia_of {L : List (Ev E (Access X V b.AMd))} {n : Nat} {r : Rel}
    (htag : ∀ q ∈ b.mlog L, q.1 < n)
    (hr : Rel.Sub (b.graphN L n).porfStep r) (hkept : Rel.Sub (b.KeptLog L) r)
    (hC : b.CommonPoNK L n) : b.CommonPoVia r L n := by
  intro A d B e C hL hdep hd he
  by_cases hk : d.2.isBarOrRdv = true ∧ e.2.isBarOrRdv = true ∨ d.2.logKept = true ∨ e.2.logKept = true
  · have hLd : L = A ++ d :: (B ++ e :: C) := by rw [hL]; simp
    have hmd : (b.graphN L n).mem (b.evAfter A d) := by
      have h := mem_evAfter (A := A) (B := B ++ e :: C) (n := n) (by rw [← hLd]; exact htag) hd
      rwa [← hLd] at h
    have hme : (b.graphN L n).mem (b.evAfter (A ++ d :: B) e) := by
      have h := mem_evAfter (A := A ++ d :: B) (B := C) (n := n) (by rw [← hL]; exact htag) he
      rwa [← hL] at h
    exact .single ⟨hkept _ _ ⟨A, d, B, e, C, hL, hk, hdep, hd, he, rfl, rfl⟩, hmd, hme⟩
  · simp only [not_or, Bool.not_eq_true] at hk
    exact transGen_mono (fun x y h => ⟨hr x y (.inl h), (Graph.mem_of_poStep h).1,
      (Graph.mem_of_poStep h).2⟩) (hC A d B e C hL hdep hk.1 hk.2.1 hk.2.2 hd he)

/-- **The bridge over whole steps keeping the log order of the pairs the graph does not order**:
under a truncation-exact model that reads only events, for a binding whose model threads are the
pool's, a log of moves consistent as a whole has a re-ordering of whole moves consistent in order,
when its unlabelled entries are about their own thread only (`UnlabOwn`), its labelled entries
about a common thread whose kinds the graph orders are in program order (`CommonPoNK`), and, with
`r := po ∪ rf ∪ KeptLog`, `r` is acyclic among the graph's events and the moves are acyclic along
the steps of `r` between them. It covers logs with barrier events, detaches, failed joins and
spawns that order nothing. The re-ordering keeps each thread's and each barrier's order
(`SameBlocks`), so the pool's closures apply to it. Acyclicity of `r` is a hypothesis on the run:
a spawn that orders nothing of a thread whose write an earlier read of its spawner reads, a
synchronising drop after an arrival, an arrival at a phase its thread took no part in, or an
unsynchronised drop can break it while the graph is porf-acyclic (section doc); it holds when the
barrier events follow the phases and are logged in phase order, with no detach, failed join or spawn
that orders nothing labelled (`Binding.acyclic_keptLog`). With creations:
`prefixReachable_wholeB_bar_fresh`. -/
theorem prefixReachable_wholeB_bar (hte : b.model.TruncExact) (hext : ReadsEvents b.model.cons)
    (hthr : Function.Injective b.thr) {ms : List (Tid × List (Ev E (Access X V b.AMd)))}
    (htg : Tagged ms) (hU : b.UnlabOwn (logOf ms))
    (hC : b.CommonPoNK (logOf ms) (numThr (b.mlog (logOf ms))))
    (hac : Acyclic (fun a c => ((b.graph (logOf ms)).porfStep a c ∨ b.KeptLog (logOf ms) a c) ∧
      (b.graph (logOf ms)).mem a ∧ (b.graph (logOf ms)).mem c))
    (hA : ∀ k, ¬ Relation.TransGen (b.BlockStepVia
      (fun a c => (b.graph (logOf ms)).porfStep a c ∨ b.KeptLog (logOf ms) a c) ms) k k)
    (hw : b.WCons (logOf ms)) :
    ∃ ms', SameBlocks ms ms' ∧ b.Cons (logOf ms') := by
  obtain ⟨hW, hc⟩ := hw
  have htag : ∀ q ∈ b.mlog (logOf ms), q.1 < numThr (b.mlog (logOf ms)) := fun q hq => lt_nthr hq
  obtain ⟨ms', hs, hcons, -⟩ := reorder_wholeB_via hte hthr _
    (fun a c => (b.graph (logOf ms)).porfStep a c ∨ b.KeptLog (logOf ms) a c) ms.length ms rfl htg
    htag hU (commonPoVia_of htag (fun _ _ h => .inl h) (fun _ _ h => .inr h) hC)
    (fun _ _ h => .inl h) hac hA hW hc
  refine ⟨ms', hs, fun m => ?_⟩
  have hmem : ∀ y ∈ (logOf ms').take m, y ∈ logOf ms := fun y hy =>
    mem_of_sameCommon hs.sameCommon (List.mem_of_mem_take hy)
  have htag' : ∀ q ∈ b.mlog ((logOf ms').take m), q.1 < numThr (b.mlog ((logOf ms').take m)) :=
    fun q hq => lt_nthr hq
  have hle : numThr (b.mlog ((logOf ms').take m)) ≤ numThr (b.mlog (logOf ms)) := nthr_le_of fun q hq => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
    exact htag _ (List.mem_map.mpr ⟨y, hmem y hy, rfl⟩)
  exact graphN_shrink hext hle htag' (hcons m).1 (hcons m).2

/-- **The bridge keeping the log order of the pairs the graph does not order, the faulting move
kept last**: lemma 1 along a relation `r` holding `po ∪ rf` and the kept log order (`KeptLog`),
acyclic among the graph's events, along which the moves are acyclic and the last move is a sink.
The labelled entries about a common thread whose kinds the graph orders are in program order
(`CommonPoNK`), so those about a common thread are joined along `r` (`commonPoVia_of`); the
re-ordering keeps each thread's and each barrier's order (`SameBlocks`), the last move last, is
consistent in order and its prefixes are closed along `r`. Acyclicity of `r` is a hypothesis on the
run, as in `prefixReachable_wholeB_bar`. -/
theorem prefixReachable_wholeB_bar_last (hte : b.model.TruncExact)
    (hext : ReadsEvents b.model.cons) (hthr : Function.Injective b.thr) (r : Rel)
    {ms : List (Tid × List (Ev E (Access X V b.AMd)))} {mv : Tid × List (Ev E (Access X V b.AMd))}
    (htg : Tagged (ms ++ [mv])) (hU : b.UnlabOwn (logOf ms))
    (hC : b.CommonPoNK (logOf (ms ++ [mv])) (numThr (b.mlog (logOf (ms ++ [mv])))))
    (hr : Rel.Sub (b.graph (logOf (ms ++ [mv]))).porfStep r)
    (hbar : Rel.Sub (b.KeptLog (logOf (ms ++ [mv]))) r)
    (hac : Acyclic (fun a c => r a c ∧ (b.graph (logOf (ms ++ [mv]))).mem a ∧
      (b.graph (logOf (ms ++ [mv]))).mem c))
    (hA : ∀ k, ¬ Relation.TransGen (b.BlockStepVia r (ms ++ [mv])) k k)
    (hS : b.FaultSinkVia r ms mv) (hw : b.WCons (logOf (ms ++ [mv]))) :
    ∃ ms', SameBlocks ms ms' ∧ b.Cons (logOf (ms' ++ [mv])) ∧
      b.PrefixesClosedVia r (logOf (ms ++ [mv])) (logOf (ms' ++ [mv])) :=
  prefixReachable_wholeB_last_path hte hext hthr r htg hU
    (commonPoVia_of (fun _ hq => lt_nthr hq) hr hbar hC) hr hac hA hS hw

/-- **The bridge keeping the log order of the pairs the graph does not order, the faulting move
kept last, address reuse intersected**: `prefixReachable_wholeB_bar_last` along `po ∪ rf`, the kept
log order and an order `l` address reuse keeps the blocks apart along (`AddrOkByC`, with the model's
happens-before), so address reuse holds on every prefix of the re-ordered log
(`addrOk_of_prefixesClosedVia`). It asks, beside the barrier bridge's hypotheses at that relation,
no cycle of `R` through a liveness event of the log's graph (`NoLiveCycle`), the reuse rule on it
and the model's happens-before within `(po ∪ rf)⁺`. -/
theorem prefixReachable_wholeB_bar_last_addrOk {B : Type} [DecidableEq B]
    (hte : b.model.TruncExact) (hext : ReadsEvents b.model.cons) (hthr : Function.Injective b.thr)
    {lv : LiveView Md X V O B} {rr : ReuseRule Md X V O B}
    {ms : List (Tid × List (Ev E (Access X V b.AMd)))} {mv : Tid × List (Ev E (Access X V b.AMd))}
    {l : List Eid} (htg : Tagged (ms ++ [mv])) (hU : b.UnlabOwn (logOf ms))
    (hC : b.CommonPoNK (logOf (ms ++ [mv])) (numThr (b.mlog (logOf (ms ++ [mv])))))
    (hhb : ∀ G a c, b.model.hb G a c → Relation.TransGen G.porfStep a c)
    (hl : (b.graph (logOf (ms ++ [mv]))).AddrOkByC lv rr (b.model.hb (b.graph (logOf (ms ++ [mv])))) l)
    (hnc : (b.graph (logOf (ms ++ [mv]))).NoLiveCycle lv)
    (hsync : rr.holds (b.graph (logOf (ms ++ [mv]))))
    (hac : Acyclic (fun a c => ((b.graph (logOf (ms ++ [mv]))).porfStep a c ∨
      b.KeptLog (logOf (ms ++ [mv])) a c ∨ Graph.Before l a c) ∧
      (b.graph (logOf (ms ++ [mv]))).mem a ∧ (b.graph (logOf (ms ++ [mv]))).mem c))
    (hA : ∀ k, ¬ Relation.TransGen (b.BlockStepVia (fun a c =>
      (b.graph (logOf (ms ++ [mv]))).porfStep a c ∨ b.KeptLog (logOf (ms ++ [mv])) a c ∨
        Graph.Before l a c) (ms ++ [mv])) k k)
    (hS : b.FaultSinkVia (fun a c => (b.graph (logOf (ms ++ [mv]))).porfStep a c ∨
      b.KeptLog (logOf (ms ++ [mv])) a c ∨ Graph.Before l a c) ms mv)
    (hw : b.WCons (logOf (ms ++ [mv]))) :
    ∃ ms', SameBlocks ms ms' ∧ b.Cons (logOf (ms' ++ [mv])) ∧
      b.addrOk lv rr (.fin (logOf (ms' ++ [mv]))) := by
  have hlR : (b.graph (logOf (ms ++ [mv]))).AddrOkBy lv rr l :=
    (Graph.addrOkByC_iff_of_noCycle hnc (Graph.not_dangles_of_wf hw.1)
      (Graph.hb_sub_liveStep hw.1 (hhb _))).mp hl
  obtain ⟨ms', hs, hcons, hcl⟩ := prefixReachable_wholeB_bar_last hte hext hthr _ htg hU hC
    (fun _ _ h => .inl h) (fun _ _ h => .inr (.inl h)) hac hA hS hw
  exact ⟨ms', hs, hcons, addrOk_of_prefixesClosedVia hthr hhb (show SameBlocks (ms ++ [mv]) (ms' ++ [mv]) from SameProj.append hs [mv]).sameCommon
    hw.1 hlR hsync hcons fun k a c h ha hc => hcl k a c (h.elim .inl fun h => .inr (.inr h)) ha hc⟩

/-! ### Barriers created in the log

A barrier's creation is unlabelled and about its creator and its barrier, so a log that creates a
barrier has no `UnlabOwn` (`not_unlabOwn_logA`); so is a rendezvous's. It is fresh (`FreshUnlab`):
alone in its move, about an object no thread is and that nothing names before it, and no later
unlabelled entry is about the object but a barrier fault, which comes last, when the run quits no
rendezvous (`NoQuit`: a quit is unlabelled and about its rendezvous). The re-ordering keeps it after its
creator's earlier moves and before its barrier's moves (`SameBlocks`), so it asks that an entry
about the creator before it reach one about the barrier after it along the relation: `r` holds the
log order across each unlabelled entry (`UnlabLog`). That order is not one the graph gives: a thread
may use a barrier it guessed the id of, with no `po ∪ rf` path from its creation, and a read before
the creation of a write after an arrival at the barrier then closes a cycle of `po ∪ rf ∪ UnlabLog`
while the graph is porf-acyclic (`not_acyclic_logNG`, in the tests of
`FVM.Libraries.Memory.Binding.BarAcyclic`). Its acyclicity is a hypothesis on the run, as the kept
log order's is; it holds when each step of the order across a creation is a path of
`po ∪ rf ∪ KeptLog`, as when the creator creates the threads that use the barrier after creating it
(`Binding.acyclic_keptLog_unlabLog`, `FVM.Libraries.Memory.Binding.BarAcyclic`). The moves of every
run that ends at its first fault and quits no rendezvous have their creations fresh
(`stopMoves_freshUnlab`), so the bridge applies to every such run from `Cfg.init` up to the
hypotheses on the run (`stopMoves_prefixReachable_bar`). -/

variable (b) in
/-- **The log order across each unlabelled entry**: the event of a labelled entry, before the event
of a later labelled entry, when an unlabelled entry between them depends on both (an entry about a
barrier's creator, then one about the barrier, across its creation). -/
def UnlabLog (L : List (Ev E (Access X V b.AMd))) : Rel := fun a c =>
  ∃ A d B e C, L = A ++ d :: B ++ e :: C ∧
    (∃ x ∈ B, b.lab x = none ∧ dep d x = true ∧ dep x e = true) ∧ (b.lab d).isSome ∧
    (b.lab e).isSome ∧ a = b.evAfter A d ∧ c = b.evAfter (A ++ d :: B) e

/-- **`ThruVia` from each unlabelled entry's log order**: of a part `L` of a log `L ++ M`, two
labelled entries joined through an unlabelled one are one step of `UnlabLog (L ++ M)`. -/
theorem thruVia_of_unlabLog {L M : List (Ev E (Access X V b.AMd))} {n : Nat} {r : Rel}
    (htag : ∀ q ∈ b.mlog (L ++ M), q.1 < n) (hun : Rel.Sub (b.UnlabLog (L ++ M)) r) :
    b.ThruVia r (b.graphN (L ++ M) n) L := by
  intro A d B e C hL hx hd he
  have hL' : L ++ M = A ++ d :: B ++ e :: (C ++ M) := by rw [hL]; simp
  have hLd : L ++ M = A ++ d :: (B ++ e :: (C ++ M)) := by rw [hL']; simp
  have hmd : (b.graphN (L ++ M) n).mem (b.evAfter A d) := by
    have h := mem_evAfter (A := A) (B := B ++ e :: (C ++ M)) (n := n) (by rw [← hLd]; exact htag)
      hd
    rwa [← hLd] at h
  have hme : (b.graphN (L ++ M) n).mem (b.evAfter (A ++ d :: B) e) := by
    have h := mem_evAfter (A := A ++ d :: B) (B := C ++ M) (n := n) (by rw [← hL']; exact htag) he
    rwa [← hL'] at h
  exact .single ⟨hun _ _ ⟨A, d, B, e, C ++ M, hL', hx, hd, he, rfl, rfl⟩, hmd, hme⟩

/-- **`CommonPoViaU` from program order between the pairs whose kinds the graph orders**, when `r`
contains `po ∪ rf`, the kept log order and the log order across each unlabelled entry:
`commonPoVia_of`, and a pair joined through an unlabelled entry is one step of `UnlabLog`. -/
theorem commonPoViaU_of {L : List (Ev E (Access X V b.AMd))} {n : Nat} {r : Rel}
    (htag : ∀ q ∈ b.mlog L, q.1 < n)
    (hr : Rel.Sub (b.graphN L n).porfStep r) (hbar : Rel.Sub (b.KeptLog L) r)
    (hun : Rel.Sub (b.UnlabLog L) r) (hC : b.CommonPoNK L n) : b.CommonPoViaU r L n := by
  intro A d B e C hL hdep hd he
  rcases hdep with h | h
  · exact commonPoVia_of htag hr hbar hC A d B e C hL h hd he
  · have hT := thruVia_of_unlabLog (L := L) (M := []) (n := n) (r := r) (by simpa using htag)
      (by simpa using hun)
    simp only [List.append_nil] at hT
    exact hT A d B e C hL h hd he

/-- **The bridge over whole steps for logs that create barriers**, keeping the log order of the
pairs the graph does not order and the log order across each creation: `prefixReachable_wholeB_bar`
with the unlabelled entries about another thread than their own fresh (`FreshUnlab`, a barrier's
creation) in place of `UnlabOwn`, and `r := po ∪ rf ∪ KeptLog ∪ UnlabLog`. The re-ordering keeps
each thread's and each barrier's order (`SameBlocks`), so the pool's closures apply to it.
Acyclicity of `r` is a hypothesis on the run (section doc). -/
theorem prefixReachable_wholeB_bar_fresh (hte : b.model.TruncExact)
    (hext : ReadsEvents b.model.cons) (hthr : Function.Injective b.thr)
    {ms : List (Tid × List (Ev E (Access X V b.AMd)))} (htg : Tagged ms) (hF : b.FreshUnlab ms)
    (hC : b.CommonPoNK (logOf ms) (numThr (b.mlog (logOf ms))))
    (hac : Acyclic (fun a c => ((b.graph (logOf ms)).porfStep a c ∨ b.KeptLog (logOf ms) a c ∨
      b.UnlabLog (logOf ms) a c) ∧ (b.graph (logOf ms)).mem a ∧ (b.graph (logOf ms)).mem c))
    (hA : ∀ k, ¬ Relation.TransGen (b.BlockStepVia (fun a c => (b.graph (logOf ms)).porfStep a c ∨
      b.KeptLog (logOf ms) a c ∨ b.UnlabLog (logOf ms) a c) ms) k k)
    (hw : b.WCons (logOf ms)) :
    ∃ ms', SameBlocks ms ms' ∧ b.Cons (logOf ms') := by
  obtain ⟨hW, hc⟩ := hw
  have htag : ∀ q ∈ b.mlog (logOf ms), q.1 < numThr (b.mlog (logOf ms)) := fun q hq => lt_nthr hq
  obtain ⟨ms', hs, hcons, -⟩ := reorder_wholeB_fresh hte hthr _
    (fun a c => (b.graph (logOf ms)).porfStep a c ∨ b.KeptLog (logOf ms) a c ∨
      b.UnlabLog (logOf ms) a c) ms.length ms rfl htg htag hF
    (commonPoViaU_of htag (fun _ _ h => .inl h) (fun _ _ h => .inr (.inl h))
      (fun _ _ h => .inr (.inr h)) hC)
    (fun _ _ h => .inl h) hac hA hW hc
  refine ⟨ms', hs, fun m => ?_⟩
  have hmem : ∀ y ∈ (logOf ms').take m, y ∈ logOf ms := fun y hy =>
    mem_of_sameCommon hs.sameCommon (List.mem_of_mem_take hy)
  have htag' : ∀ q ∈ b.mlog ((logOf ms').take m), q.1 < numThr (b.mlog ((logOf ms').take m)) :=
    fun q hq => lt_nthr hq
  have hle : numThr (b.mlog ((logOf ms').take m)) ≤ numThr (b.mlog (logOf ms)) :=
    nthr_le_of fun q hq => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
    exact htag _ (List.mem_map.mpr ⟨y, hmem y hy, rfl⟩)
  exact graphN_shrink hext hle htag' (hcons m).1 (hcons m).2

/-- **The bridge for logs that create barriers, the faulting move kept last**: lemma 1 along a
relation `r` holding `po ∪ rf`, the kept log order (`KeptLog`) and the log order across each
unlabelled entry (`UnlabLog`), acyclic among the graph's events, along which the moves are acyclic
and the last move is a sink. The unlabelled entries of the moves before the last about another
thread are fresh (`FreshUnlab`: a barrier's or a rendezvous's creation); the last move may be a
barrier fault. The re-ordering keeps each thread's and each object's order (`SameBlocks`), the last
move last, is consistent in order and its prefixes are closed along `r`. -/
theorem prefixReachable_wholeB_bar_last_fresh (hte : b.model.TruncExact)
    (hext : ReadsEvents b.model.cons) (hthr : Function.Injective b.thr) (r : Rel)
    {ms : List (Tid × List (Ev E (Access X V b.AMd)))} {mv : Tid × List (Ev E (Access X V b.AMd))}
    (htg : Tagged (ms ++ [mv])) (hF : b.FreshUnlab ms)
    (hC : b.CommonPoNK (logOf (ms ++ [mv])) (numThr (b.mlog (logOf (ms ++ [mv])))))
    (hr : Rel.Sub (b.graph (logOf (ms ++ [mv]))).porfStep r)
    (hbar : Rel.Sub (b.KeptLog (logOf (ms ++ [mv]))) r)
    (hun : Rel.Sub (b.UnlabLog (logOf (ms ++ [mv]))) r)
    (hac : Acyclic (fun a c => r a c ∧ (b.graph (logOf (ms ++ [mv]))).mem a ∧
      (b.graph (logOf (ms ++ [mv]))).mem c))
    (hA : ∀ k, ¬ Relation.TransGen (b.BlockStepVia r (ms ++ [mv])) k k)
    (hS : b.FaultSinkVia r ms mv) (hw : b.WCons (logOf (ms ++ [mv]))) :
    ∃ ms', SameBlocks ms ms' ∧ b.Cons (logOf (ms' ++ [mv])) ∧
      b.PrefixesClosedVia r (logOf (ms ++ [mv])) (logOf (ms' ++ [mv])) := by
  have htag : ∀ q ∈ b.mlog (logOf (ms ++ [mv])), q.1 < numThr (b.mlog (logOf (ms ++ [mv]))) :=
    fun _ hq => lt_nthr hq
  have hl2 : logOf (ms ++ [mv]) = logOf ms ++ mv.2 := by simp
  have hT : b.ThruVia r (b.graph (logOf (ms ++ [mv]))) (logOf ms) := by
    have h := thruVia_of_unlabLog (L := logOf ms) (M := mv.2)
      (n := numThr (b.mlog (logOf (ms ++ [mv])))) (r := r) (by rw [← hl2]; exact htag)
      (by rw [← hl2]; exact hun)
    rw [← hl2] at h
    exact h
  exact prefixReachable_wholeB_last_fresh hte hext hthr r htg hF
    (commonPoVia_of (fun _ hq => lt_nthr hq) hr hbar hC) hT hr hac hA hS hw

/-- **The labelled entries of the moves of every run that ends at its first fault, about a common
thread or object, are in program order when the graph orders their kinds** (`CommonPoNK`), from a
start whose objects are sound (`Cfg.ObjsOk`, as `Cfg.init`), when no thread tries to join a
barrier or a rendezvous (`NoBarJoin`, left to the instance): `commonPoNK_of_shape` with
`StopMoves.barApart`. It covers runs that create barriers and rendezvous, meet at rendezvous,
detach threads or start threads with spawns that order nothing. -/
theorem stopMoves_commonPoNK {σ μ ε : Type} {p : Prog σ μ ε E C R (Access X V b.AMd)} {po : POrc}
    {k₀ : Cfg σ μ E C R} (h0 : ShapeInv k₀ k₀ ([] : List (Ev E (Access X V b.AMd))))
    (hO : k₀.ObjsOk) {ms : List (Tid × List (Ev E (Access X V b.AMd)))}
    (hms : StopMoves (ε := ε) p po k₀ ms) (hj : NoBarJoin (logOf ms)) :
    b.CommonPoNK (logOf ms) (numThr (b.mlog (logOf ms))) := by
  obtain ⟨i, f, -, hf⟩ := hms.faultRun
  exact commonPoNK_of_shape (hf.shape h0) (hms.barApart h0 hO hj)

omit [DecidableEq X] in
/-- **The unlabelled entries of the moves before the fault of a run that ends at its first fault
are about their own thread** (`UnlabOwn`) when those moves create no barrier, make no test that
finds its phase open (`NoOpenTest`; a true test is the leave of its phase), free none (`NoFree`),
and their rendezvous events are meetings' arrivals and leaves (`MeetsOnly`). Provisional: the
hypotheses `NoOpenTest` and `NoFree` (CONTRIBUTING, "Stability tiers"). Their barrier events do not
fault (`Reach.barOk_of_isBar`), so they are arrivals, leaves, drops, tests that found their phase
completed and meeting events, all labelled, as are detaches and spawns, and they have no failed join
and no global event (`stopMoves_noGlobal`, `unlabOwn_of_labBar`). The faulting move may be a barrier
fault or a global one. **Scope**: from a start with no barrier and no rendezvous (as `Cfg.init`),
moves that create none have no barrier event at all (`Reach.noBar_of_noNewBar`, for moves with no
rendezvous event), so this covers a run with barrier or meeting events only from a start that
already holds its objects, such as a configuration reached after the creations; a run that creates a
barrier has no `UnlabOwn` (`FVM.Tests.Memory.Binding.RunPo`, `not_unlabOwn_logA`) and has its
creations fresh instead (`stopMoves_freshUnlab`, `stopMoves_prefixReachable_bar`). -/
theorem stopMoves_unlabOwn {σ μ ε : Type} {p : Prog σ μ ε E C R (Access X V b.AMd)} {po : POrc}
    {k₀ : Cfg σ μ E C R} (h0 : ShapeInv k₀ k₀ ([] : List (Ev E (Access X V b.AMd))))
    {ms : List (Tid × List (Ev E (Access X V b.AMd)))} {mv : Tid × List (Ev E (Access X V b.AMd))}
    (hms : StopMoves (ε := ε) p po k₀ (ms ++ [mv])) (hnew : ∀ e ∈ logOf ms, ∀ c, e.2 ≠ .newBar c)
    (hM : MeetsOnly (logOf ms)) (hNT : NoOpenTest (logOf ms)) (hNF : NoFree (logOf ms)) :
    b.UnlabOwn (logOf ms) := by
  have hS : LogShape k₀ (logOf (ms ++ [mv])) := by
    obtain ⟨i, f, -, hf⟩ := hms.faultRun
    exact hf.shape h0
  rw [logOf_append] at hS
  have hg := stopMoves_noGlobal hms
  obtain ⟨ms₀, k, k', i, l, f, hr, -, -, he⟩ := hms
  obtain ⟨rfl, -⟩ := List.append_inj' he (by simp)
  refine unlabOwn_of_labBar hS.of_append (fun e he' hb => ?_) hg
  rcases hr.reach.barOk_of_isBar e he' hb with ⟨c, hc⟩ | ⟨r, x, hx⟩
  · have hnc := hnew e he'
    have hnt := hNT e he'
    have hnf := hNF e he'
    clear hM hNT hNF
    obtain ⟨j, pe⟩ := e
    cases pe
    case test c n m d => cases m <;> simp_all [PoolEv.barOk?, Binding.lab, plab, PoolEv.labVia]
    all_goals simp_all [PoolEv.barOk?, Binding.lab, plab, PoolEv.labVia]
  · rcases hM e he' r x hx with ⟨n, kd, rfl⟩ | ⟨n, rfl⟩ <;> obtain ⟨j, pe⟩ := e <;>
      simp only at hx <;> subst hx <;> rfl

omit [DecidableEq X] in
/-- **An unlabelled entry of a move that does not fault, about a thread other than its own, is
the creation of the mover's next child**, a barrier's or a rendezvous's, alone in the move, when
it is no rendezvous quit, no test of a barrier that found its phase open and no free of one. -/
theorem stepCase_unlab_foreign {σ μ ε : Type} {p : Prog σ μ ε E C R (Access X V b.AMd)}
    {po : POrc} {k k' : Cfg σ μ E C R} {i : Tid} {l : List (Ev E (Access X V b.AMd))}
    (h : StepCase p po k i l k') {x : Ev E (Access X V b.AMd)} (hx : x ∈ l)
    (hxl : b.lab x = none) {t : Tid} (ht : about t x = true) (hne : t ≠ x.1)
    (hxq : ∀ r kd, x.2 ≠ .rdv r (.quit kd)) (hxt : ∀ c n d, x.2 ≠ .test c n none d)
    (hxf : ∀ c, x.2 ≠ .free c) :
    ∃ th, k.get i = some th ∧ (x = (i, .newBar th.next) ∨ x = (i, .rdv th.next .new)) ∧
      l = [x] ∧ t = th.next := by
  obtain ⟨hxi, hc⟩ := h.evs_cases hx
  obtain ⟨j, pe⟩ := x
  simp only at hxi; subst hxi
  rcases hc with ⟨e, he⟩ | ⟨a, he⟩ | ⟨u, kd, he⟩ | ⟨u, he⟩ | ⟨th, hth, he, hl⟩ |
    ⟨c, n, kd, nd, he⟩ | ⟨c, n, d, he⟩ | ⟨c, n, m, d, he⟩ | ⟨c, n, kd, he⟩ | ⟨c, he⟩ |
    ⟨r, e, he⟩ | ⟨u, he⟩ <;> simp only at he <;> subst he
  · simp [about, PoolEv.names] at ht; exact absurd ht.symm hne
  · simp [Binding.lab, plab, PoolEv.labVia] at hxl
  · cases kd <;> simp [Binding.lab, plab, PoolEv.labVia] at hxl
  · simp [Binding.lab, plab, PoolEv.labVia] at hxl
  · refine ⟨th, hth, .inl rfl, hl, ?_⟩
    simp only [about, PoolEv.names, Bool.or_eq_true, beq_iff_eq] at ht
    exact ht.elim (fun h => absurd h.symm hne) Eq.symm
  · cases kd <;> simp [Binding.lab, plab, PoolEv.labVia] at hxl
  · simp [Binding.lab, plab, PoolEv.labVia] at hxl
  · cases m with
    | none => exact absurd rfl (hxt c n d)
    | some m => simp [Binding.lab, plab, PoolEv.labVia] at hxl
  · simp [Binding.lab, plab, PoolEv.labVia] at hxl
  · exact absurd rfl (hxf c)
  · cases e with
    | new =>
      obtain ⟨th, hth, rfl, hl⟩ := h.rdv_new hx rfl
      refine ⟨th, hth, .inr rfl, hl, ?_⟩
      simp only [about, PoolEv.names, Bool.or_eq_true, beq_iff_eq] at ht
      exact ht.elim (fun h => absurd h.symm hne) Eq.symm
    | meet n kd => simp [Binding.lab, plab, PoolEv.labVia] at hxl
    | gathered n => simp [Binding.lab, plab, PoolEv.labVia] at hxl
    | quit kd => exact absurd rfl (hxq r kd)
  · simp [Binding.lab, plab, PoolEv.labVia] at hxl

omit [DecidableEq X] in
/-- **The moves of a run without a fault create fresh objects** (`FreshUnlab`), from a start that
agrees with the empty log and whose objects are sound (`ShapeInv`, `Cfg.ObjsOk`, as at `Cfg.init`),
when no entry is an object's own and no event other than a barrier or rendezvous event names an
object (`BarApart`), and no entry is a rendezvous quit (`NoQuit`: a quit has no label and is about
its rendezvous) nor a test of a barrier that found its phase open (`NoOpenTest`, likewise; a test
that found it completed is labelled) nor a free of one (`NoFree`, likewise). Provisional: the
hypotheses `NoOpenTest` and `NoFree` (CONTRIBUTING, "Stability tiers"). Their only unlabelled
entries about another thread are the creations of barriers and rendezvous
(`stepCase_unlab_foreign`), alone in their moves, whose id no thread has (`Cfg.next_fresh`), which
nothing names before them (an earlier barrier or rendezvous event names an object that already
exists, and the id is no object's, `Cfg.next_fresh_rdv`) and which no later creation repeats. -/
theorem reachMoves_freshUnlab {σ μ ε : Type} {p : Prog σ μ ε E C R (Access X V b.AMd)}
    {po : POrc} {k₀ k : Cfg σ μ E C R}
    (h0 : ShapeInv k₀ k₀ ([] : List (Ev E (Access X V b.AMd)))) (hO : k₀.ObjsOk)
    {ms : List (Tid × List (Ev E (Access X V b.AMd)))} (h : ReachMoves p po k₀ ms k)
    (hB : BarApart (logOf ms)) (hQ : NoQuit (logOf ms)) (hNT : NoOpenTest (logOf ms))
    (hNF : NoFree (logOf ms)) : b.FreshUnlab ms := by
  suffices b.FreshUnlab ms ∧ ∀ x ∈ logOf ms, b.lab x = none → ∀ t, about t x = true → t ≠ x.1 →
      x.2 = .newBar t ∨ x.2 = .rdv t .new from this.1
  induction h with
  | refl =>
    refine ⟨fun P β Q hms => absurd hms.symm (by simp), fun x hx => by cases hx⟩
  | @tail k₁ k' ms' i l hr hs ih =>
    have hsub : ∀ y ∈ logOf ms', y ∈ logOf (ms' ++ [(i, l)]) := fun y hy => by
      simp only [logOf_append]; exact List.mem_append_left _ hy
    obtain ⟨ihF, ihT⟩ := ih (fun x hx c hc y hy => hB x (hsub x hx) c hc y (hsub y hy))
      (fun y hy => hQ y (hsub y hy)) (fun y hy => hNT y (hsub y hy)) fun y hy => hNF y (hsub y hy)
    have hsc := hs.cases
    have hk1 := hr.reach.idsOk h0.ids
    have hO1 := (hr.reach.toPostUB (u := .stop) (ε := ε)).objsOk h0 hO
    have hobj1 := hr.reach.objOk_mem hO.meets
    have hi1 : k₁.has i = true := hsc.has
    have hlog : logOf (ms' ++ [(i, l)]) = logOf ms' ++ l := by simp
    have hQl : ∀ y ∈ l, ∀ r kd, y.2 ≠ .rdv r (.quit kd) := fun y hy =>
      hQ y (by rw [hlog]; exact List.mem_append_right _ hy)
    have hTl : ∀ y ∈ l, ∀ c n d, y.2 ≠ .test c n none d := fun y hy =>
      hNT y (by rw [hlog]; exact List.mem_append_right _ hy)
    have hFl : ∀ y ∈ l, ∀ c, y.2 ≠ .free c := fun y hy =>
      hNF y (by rw [hlog]; exact List.mem_append_right _ hy)
    -- an object of `k₁` is no thread that moves
    have hne1 : ∀ t, (t ∈ k₁.bars.map Bar.id ∨ t ∈ k₁.rdvs.map Rdv.id) → i ≠ t :=
      fun t ht hit => by rw [hit, hO1.not_has ht] at hi1; cases hi1
    -- an earlier unlabelled entry about another thread is about an object of `k₁`
    have hT1 : ∀ x ∈ logOf ms', b.lab x = none → ∀ t, about t x = true → t ≠ x.1 →
        t ∈ k₁.bars.map Bar.id ∨ t ∈ k₁.rdvs.map Rdv.id := fun x hx hxl t ht hne =>
      hobj1 x hx t (by rcases ihT x hx hxl t ht hne with h | h <;> rw [h] <;> rfl)
    -- the new move's unlabelled entries are about no object of `k₁`
    have hnewU : ∀ y ∈ l, b.lab y = none → ∀ t,
        (t ∈ k₁.bars.map Bar.id ∨ t ∈ k₁.rdvs.map Rdv.id) → about t y = false := by
      intro y hy hyl t ht
      cases hab : about t y with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨hyi, -⟩ := hsc.evs_cases hy
        by_cases hty : t = y.1
        · exact hne1 t ht (hyi ▸ hty).symm
        · obtain ⟨th, hth, -, -, rfl⟩ := stepCase_unlab_foreign hsc hy hyl hab hty (hQl y hy)
            (hTl y hy) (hFl y hy)
          rcases ht with ht | ht
          · exact (Cfg.next_fresh hk1 hO1.barIds hth).2 ht
          · exact Cfg.next_fresh_rdv hO1.rdvs hth ht
    refine ⟨fun P β Q hms x hx hxl t ht hne => ?_, fun x hx hxl t ht hne => ?_⟩
    · rcases List.eq_nil_or_concat Q with rfl | ⟨Q', γ', rfl⟩
      · obtain ⟨hP, hβ⟩ := List.append_inj' hms.symm rfl
        subst hP
        simp only [List.cons.injEq, and_true] at hβ
        subst hβ
        obtain ⟨th, hth, hxe, hl1, rfl⟩ := stepCase_unlab_foreign hsc hx hxl ht hne (hQl x hx)
          (hTl x hx) (hFl x hx)
        have hfr := Cfg.next_fresh hk1 hO1.barIds hth
        have hfrR := Cfg.next_fresh_rdv hO1.rdvs hth
        have hxL : x ∈ logOf (P ++ [(i, l)]) := by
          rw [hlog]; exact List.mem_append_right _ hx
        have hBx := hB x hxL th.next (by rcases hxe with rfl | rfl <;> rfl)
        refine ⟨hl1, fun γ hγ hγt => ?_, fun y hy => ?_, fun y hy => by simp at hy⟩
        · rcases List.mem_append.mp hγ with hγ | hγ
          · have := hr.has γ hγ; rw [hγt, hfr.1] at this; cases this
          · simp only [List.mem_singleton] at hγ; subst hγ
            simp only at hγt; rw [hγt, hfr.1] at hi1; cases hi1
        · obtain ⟨hy1, hy2⟩ := hBx y (hsub y hy)
          simp only [about, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
          refine ⟨hy1, ?_⟩
          cases hyb : y.2.isBarOrRdv with
          | false =>
            -- a run without a fault has no failed join (`Reach.badJoins`), so no global event
            exact hy2 hyb (PoolEv.global_eq_false hyb
              (Bool.eq_false_iff.mpr (List.countP_eq_zero.mp hr.reach.badJoins y hy)))
          | true =>
            cases hn : y.2.names th.next with
            | false => rfl
            | true =>
              exfalso
              -- an earlier object event names an object of `k₁`, which the creation's id is not
              obtain ⟨c, hc⟩ : ∃ c, y.2.objOk? = some c := by
                rcases hr.reach.barOk_of_isBar y hy hyb with ⟨c, hc⟩ | ⟨r, e, he⟩
                · exact ⟨c, PoolEv.objOk?_of_barOk? hc⟩
                · exact ⟨r, by rw [he]; rfl⟩
              have hct := PoolEv.objOk?_of_names hc hn
              rcases hobj1 y hy c hc with hm | hm
              · exact hfr.2 (by rw [hct]; exact hm)
              · exact hfrR (by rw [hct]; exact hm)
      · have hms' : ms' = P ++ β :: Q' ∧ (i, l) = γ' := by
          have := List.append_inj' (hms.trans
            (show P ++ β :: Q'.concat γ' = (P ++ β :: Q') ++ [γ'] by
            simp)) rfl
          simpa using this
        obtain ⟨rfl, rfl⟩ := hms'
        have hxL : x ∈ logOf (P ++ β :: Q') := List.mem_flatMap.mpr ⟨β, by simp, hx⟩
        have htb := hT1 x hxL hxl t ht hne
        obtain ⟨h1, h2, h3, h4⟩ := ihF P β Q' rfl x hx hxl t ht hne
        refine ⟨h1, fun γ hγ => ?_, h3, fun y hy hyl => ?_⟩
        · rcases List.mem_append.mp hγ with hγ | hγ
          · exact h2 γ hγ
          · simp only [List.mem_singleton] at hγ; subst hγ
            exact hne1 t htb
        · have hy' : y ∈ logOf Q' ∨ y ∈ l := by simpa [logOf_append] using hy
          rcases hy' with hy | hy
          · exact h4 y hy hyl
          · exact hnewU y hy hyl t htb
    · rw [hlog] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ihT x hx hxl t ht hne
      · obtain ⟨th, -, hxe, -, rfl⟩ := stepCase_unlab_foreign hsc hx hxl ht hne (hQl x hx)
          (hTl x hx) (hFl x hx)
        rcases hxe with rfl | rfl
        · exact .inl rfl
        · exact .inr rfl

omit [DecidableEq X] in
/-- **The moves before the fault of a run that ends at its first fault create fresh objects**
(`FreshUnlab`, `reachMoves_freshUnlab`), from a start that agrees with the empty log and whose
objects are sound (`Cfg.ObjsOk`, as `Cfg.init`), when no thread tries to join a barrier or a
rendezvous (`NoBarJoin`, left to the instance) and the moves before the fault quit no rendezvous
(`NoQuit`, also left to the instance), make no test that finds its phase open and free no barrier
(`NoOpenTest`, `NoFree`, likewise). Provisional: the hypotheses `NoOpenTest` and `NoFree`
(CONTRIBUTING, "Stability tiers"). -/
theorem stopMoves_freshUnlab {σ μ ε : Type} {p : Prog σ μ ε E C R (Access X V b.AMd)} {po : POrc}
    {k₀ : Cfg σ μ E C R} (h0 : ShapeInv k₀ k₀ ([] : List (Ev E (Access X V b.AMd))))
    (hO : k₀.ObjsOk) {ms : List (Tid × List (Ev E (Access X V b.AMd)))}
    {mv : Tid × List (Ev E (Access X V b.AMd))} (hms : StopMoves (ε := ε) p po k₀ (ms ++ [mv]))
    (hj : NoBarJoin (logOf (ms ++ [mv]))) (hQ : NoQuit (logOf ms))
    (hNT : NoOpenTest (logOf ms)) (hNF : NoFree (logOf ms)) : b.FreshUnlab ms := by
  have hB := hms.barApart h0 hO hj
  obtain ⟨ms₀, k, k', i, l, f, hr, -, -, he⟩ := hms
  obtain ⟨rfl, -⟩ := List.append_inj' he (by simp)
  exact reachMoves_freshUnlab h0 hO hr (fun x hx c hc y hy =>
    hB x (by simp only [logOf_append]; exact List.mem_append_left _ hx) c hc y
      (by simp only [logOf_append]; exact List.mem_append_left _ hy)) hQ hNT hNF

/-- **The bridge for the runs that end at their first fault, barrier and rendezvous creations
included.** Provisional: the hypotheses `NoOpenTest` and `NoFree` (CONTRIBUTING, "Stability tiers").
Of the moves of such a run from a start that agrees with the empty log and whose objects are sound
(`Cfg.ObjsOk`, as `Cfg.init`), when no thread tries to join a barrier or a rendezvous (`NoBarJoin`,
left to the instance) and the moves before the fault quit no rendezvous (`NoQuit`), make no test
that finds its phase open and free no barrier (`NoOpenTest`, `NoFree`), a log consistent as a whole
has a re-ordering of the moves before the fault, the faulting move kept last, that keeps each
thread's and each object's order and is consistent in order:
`prefixReachable_wholeB_bar_last_fresh`, with the creations fresh (`stopMoves_freshUnlab`) and the
entries about a common thread or barrier in program order when the graph orders their kinds
(`stopMoves_commonPoNK`). What is left are hypotheses on the run: a relation `r` holding `po ∪ rf`,
the kept log order and the order across each creation, acyclic among the graph's events (for
`po ∪ rf ∪ KeptLog`, `Binding.acyclic_keptLog`, `FVM.Libraries.Memory.Binding.BarAcyclic`), along
which the moves are acyclic and the faulting move a sink. Detaches, failed joins and spawns that
order nothing are covered: they are labelled, and their pairs are kept in log order. -/
theorem stopMoves_prefixReachable_bar {σ μ ε : Type} {p : Prog σ μ ε E C R (Access X V b.AMd)}
    {po : POrc} {k₀ : Cfg σ μ E C R} (h0 : ShapeInv k₀ k₀ ([] : List (Ev E (Access X V b.AMd))))
    (hO : k₀.ObjsOk) (hte : b.model.TruncExact)
    (hext : ReadsEvents b.model.cons) (hthr : Function.Injective b.thr) (r : Rel)
    {ms : List (Tid × List (Ev E (Access X V b.AMd)))} {mv : Tid × List (Ev E (Access X V b.AMd))}
    (hms : StopMoves (ε := ε) p po k₀ (ms ++ [mv])) (hj : NoBarJoin (logOf (ms ++ [mv])))
    (hr : Rel.Sub (b.graph (logOf (ms ++ [mv]))).porfStep r)
    (hbar : Rel.Sub (b.KeptLog (logOf (ms ++ [mv]))) r)
    (hun : Rel.Sub (b.UnlabLog (logOf (ms ++ [mv]))) r)
    (hac : Acyclic (fun a c => r a c ∧ (b.graph (logOf (ms ++ [mv]))).mem a ∧
      (b.graph (logOf (ms ++ [mv]))).mem c))
    (hA : ∀ k, ¬ Relation.TransGen (b.BlockStepVia r (ms ++ [mv])) k k)
    (hS : b.FaultSinkVia r ms mv) (hw : b.WCons (logOf (ms ++ [mv]))) (hQ : NoQuit (logOf ms))
    (hNT : NoOpenTest (logOf ms)) (hNF : NoFree (logOf ms)) :
    ∃ ms', SameBlocks ms ms' ∧ b.Cons (logOf (ms' ++ [mv])) ∧
      b.PrefixesClosedVia r (logOf (ms ++ [mv])) (logOf (ms' ++ [mv])) :=
  prefixReachable_wholeB_bar_last_fresh hte hext hthr r hms.tagged
    (stopMoves_freshUnlab h0 hO hms hj hQ hNT hNF) (stopMoves_commonPoNK h0 hO hms hj) hr hbar hun
    hac hA hS hw

/-! ### Barriers along facets

The bridges along facets keep the log order of the barrier pairs only (`KeptBar`): the other pairs
the kept log order keeps, with a detach, a failed join or a spawn that orders nothing, are causal
edges, about no common facet, or edges into the log's last failed join (`commonPoFB_of_shape`). So
`po ∪ rf ∪ cau ∪ KeptBar` is acyclic under the barrier conditions alone, with no condition on the
other labelled entries (`Binding.acyclic_keptBar`, `FVM.Libraries.Memory.Binding.BarAcyclic`). The
creations stay fresh along facets (`FreshUnlab.facets`): a creation is about its creator's and its
barrier's own facets only. -/

omit [DecidableEq X] in
/-- **Two entries about a common facet are about a common thread.** -/
theorem dep_of_not_apartF {d e : Ev E (Access X V b.AMd)} (h : ¬ Apart aboutF d e) :
    dep d e = true :=
  let ⟨s, hd, he⟩ := exists_of_not_apart h
  dep_iff.mpr ⟨s.tid, about_of_aboutF hd, about_of_aboutF he⟩

omit [DecidableEq X] in
/-- `ThruVia` gives `ThruDep` along facets: entries about a common facet are about a common
thread. -/
theorem ThruVia.facets {r : Rel} {G : Graph Md X V O} {L : List (Ev E (Access X V b.AMd))}
    (h : b.ThruVia r G L) : b.ThruDep aboutF r G L :=
  fun A d B e C hL ⟨x, hx, hxl, h1, h2⟩ hd he =>
    h A d B e C hL ⟨x, hx, hxl, dep_of_not_apartF h1, dep_of_not_apartF h2⟩ hd he

omit [DecidableEq X] in
/-- **Fresh unlabelled entries are fresh along facets**, when none is global: an unlabelled entry
claims no thread, and one about another thread's own facet is about that thread. -/
theorem FreshUnlab.facets {ms : List (Tid × List (Ev E (Access X V b.AMd)))}
    (h : b.FreshUnlab ms) (hg : ∀ x ∈ logOf ms, b.lab x = none → x.2.global = false) :
    b.FreshUnlabBy Facet.own aboutF ms := by
  intro P β Q hms x hx hxl s hs hne
  have hxL : x ∈ logOf ms := List.mem_flatMap.mpr ⟨β, by rw [hms]; simp, hx⟩
  cases s with
  | own t =>
    have ht : t ≠ x.1 := fun h => hne (by rw [h])
    obtain ⟨h1, h2, h3, h4⟩ := h P β Q hms x hx hxl t (about_of_aboutF hs) ht
    refine ⟨h1, fun γ hγ he => h2 γ hγ (Facet.own.inj he), fun y hy => ?_, fun y hy hyl => ?_⟩
    · cases hy' : aboutF (.own t) y
      · rfl
      · have := h3 y hy
        rw [show about t y = true from about_of_aboutF hy'] at this
        cases this
    · cases hy' : aboutF (.own t) y
      · rfl
      · have := h4 y hy hyl
        rw [show about t y = true from about_of_aboutF hy'] at this
        cases this
  | claim t =>
    exfalso
    have hgx := hg x hxL hxl
    obtain ⟨i, q⟩ := x
    simp only [aboutF, Bool.or_eq_true] at hs
    rcases hs with hs | hs
    · cases q with
      | spawn u kd => cases kd <;> simp [Binding.lab, Binding.plab, PoolEv.labVia] at hxl
      | join u => simp [Binding.lab, Binding.plab, PoolEv.labVia] at hxl
      | detach u => simp [Binding.lab, Binding.plab, PoolEv.labVia] at hxl
      | badJoin u why =>
        cases why with
        | self => simp [PoolEv.claims] at hs
        | pending => simp [PoolEv.global, JoinFail.global] at hgx
        | _ => simp [Binding.lab, Binding.plab, PoolEv.labVia] at hxl
      | _ => simp [PoolEv.claims] at hs
    · simp only at hgx
      rw [hgx] at hs
      cases hs

/-- **The bridge along facets for the runs that end at their first fault, barrier and rendezvous
creations, meetings, detaches and spawns that order nothing included.** Provisional: the hypotheses
`NoOpenTest` and `NoFree` (CONTRIBUTING, "Stability tiers"). Of the moves of such a run from a start
that agrees with the empty log and whose objects are sound (`Cfg.ObjsOk`, as `Cfg.init`), when no
thread tries to join a barrier or a rendezvous (`NoBarJoin`, left to the instance) and the moves
before the fault quit no rendezvous (`NoQuit`), make no test that finds its phase open and free no
barrier (`NoOpenTest`, `NoFree`), a log consistent as a whole has a re-ordering of the moves before
the fault, the faulting move kept last, that keeps each facet's order (`SameFacetBlocks`) and is
consistent in order, along a relation `r` holding `po ∪ rf ∪ cau`, the edges into the log's last
failed join, the barrier pairs of the log order (`KeptBar`) and the log order across each creation
(`UnlabLog`), acyclic among the graph's events, along which the moves are acyclic and the faulting
move a sink. `stopMoves_prefixReachable_bar` keeps the log order of every pair with a detach, a
failed join or a spawn that orders nothing, which `acyclic_keptLog` asks to have none of; here only
the barrier pairs are kept (`commonPoFB_of_shape`), whose acyclicity asks nothing of the other
entries (`Binding.acyclic_keptBar`). -/
theorem stopMoves_prefixReachable_barF {σ μ ε : Type} {p : Prog σ μ ε E C R (Access X V b.AMd)}
    {po : POrc} {k₀ : Cfg σ μ E C R} (h0 : ShapeInv k₀ k₀ ([] : List (Ev E (Access X V b.AMd))))
    (hO : k₀.ObjsOk) (hte : b.model.TruncExact)
    (hext : ReadsEvents b.model.cons) (hthr : Function.Injective b.thr) (r : Rel)
    {ms : List (Tid × List (Ev E (Access X V b.AMd)))} {mv : Tid × List (Ev E (Access X V b.AMd))}
    (hms : StopMoves (ε := ε) p po k₀ (ms ++ [mv])) (hj : NoBarJoin (logOf (ms ++ [mv])))
    (hr : Rel.Sub (b.graph (logOf (ms ++ [mv]))).porfcStep r)
    (hfail : Rel.Sub (b.IntoFail (logOf (ms ++ [mv]))) r)
    (hbar : Rel.Sub (b.KeptBar (logOf (ms ++ [mv]))) r)
    (hun : Rel.Sub (b.UnlabLog (logOf (ms ++ [mv]))) r)
    (hac : Acyclic (fun a c => r a c ∧ (b.graph (logOf (ms ++ [mv]))).mem a ∧
      (b.graph (logOf (ms ++ [mv]))).mem c))
    (hA : ∀ k, ¬ Relation.TransGen (b.BlockStepVia r (ms ++ [mv])) k k)
    (hS : b.FaultSinkVia r ms mv) (hw : b.WCons (logOf (ms ++ [mv]))) (hQ : NoQuit (logOf ms))
    (hNT : NoOpenTest (logOf ms)) (hNF : NoFree (logOf ms)) :
    ∃ ms', SameFacetBlocks ms ms' ∧ b.Cons (logOf (ms' ++ [mv])) ∧
      b.PrefixesClosedVia r (logOf (ms ++ [mv])) (logOf (ms' ++ [mv])) := by
  obtain ⟨i, f, -, hf⟩ := hms.faultRun
  have hB := hms.barApart h0 hO hj
  have hC := (commonPoFB_of_shape (b := b) (hf.shape h0) hB hf.stop_failLast).mono
    fun a c h => h.elim (hr a c) fun h => h.elim (hfail a c) (hbar a c)
  have htag : ∀ q ∈ b.mlog (logOf (ms ++ [mv])), q.1 < numThr (b.mlog (logOf (ms ++ [mv]))) :=
    fun _ hq => lt_nthr hq
  have hl2 : logOf (ms ++ [mv]) = logOf ms ++ mv.2 := by simp
  have hT : b.ThruVia r (b.graph (logOf (ms ++ [mv]))) (logOf ms) := by
    have h := thruVia_of_unlabLog (L := logOf ms) (M := mv.2)
      (n := numThr (b.mlog (logOf (ms ++ [mv])))) (r := r) (by rw [← hl2]; exact htag)
      (by rw [← hl2]; exact hun)
    rw [← hl2] at h
    exact h
  have hF := (stopMoves_freshUnlab (b := b) h0 hO hms hj hQ hNT hNF).facets fun x hx _ =>
    stopMoves_noGlobal hms x hx
  exact prefixReachable_wholeB_last_dep hte hext hthr aboutF_own_tag r hms.tagged hF hC
    hT.facets (fun a c h => hr a c (.inl h)) hac hA hS hw


end Binding

end FVM.Memory.Binding
