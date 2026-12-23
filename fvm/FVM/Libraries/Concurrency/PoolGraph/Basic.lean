import FVM.Libraries.Concurrency.PoolGraph.Ann
import FVM.Libraries.Concurrency.PoolGraph.Logged
import FVM.Libraries.Concurrency.Pool.Run
import FVM.Libraries.Concurrency.Pool.Shape.Rendezvous

/-!
# The graph of a pool run

Each thread keeps the trace base `T`; the pool's run is one trace whose events are tagged with
their thread. The graph is read off that run: thread `t`'s events are the run's projection on `t`
(`LabRun.proj`), and the cross-thread edges (reads-from, coherence) are what the memory chose.
Program order within a thread is run order; within one pool step that order (own events, then
memory events) is the pool's convention, which models must not read between an observable event
and a memory event of the same step (`LabRun.proj`). Program order's spawn, join and spawn-join
edges come from the `spawn` and `join` labels (docs: graph of a pool run, "Reading the graph off the
keys").

One thread's graph is in `PoolGraph.OneThread`; labelled runs, the graph read off their
annotations and the run order on its events in `PoolGraph.Ann`.

* **Statement shapes** for the correspondence between a memory that checks each step and a model:
  `LabRun.Respects` (the run order linearizes `porf`), `LabRun.Stepwise` (every prefix passes the
  memory's check), `Corresponds` (for a well-formed graph, consistent iff the graph of a
  step-by-step accepted run that respects `porf`), `LinExact` (every `porf`-linearization of a
  well-formed consistent graph is an accepted run's order); `obs_linearizes` repackages
  `obsSeq_ids`. `built_iff` (`Graph.Construct`) is the graph-level form; `linExact` and
  `corresponds` (`PoolGraph.Exact`) prove them for prefix-closed (porf-acyclic) models, and
  `poolRunGraph_take_iff` (`PoolGraph.Exact`) states which of the pool's own runs pass the check at
  every prefix of the log (`stepwise_iff_take`, `PoolGraph.Take`), the half of the correspondence
  that judges a given run.
* **The pool** (`Pool.Basic`): with the logging memory's `Logged.delta` as the hook `ext`,
  the pool's memory events are accesses (`Access`). The graph numbers a run's threads by the codes
  of their ids (`numLog`, `Tid.enc`, injective), so the graph of a run depends only on its
  per-thread projections, like the ids. `poolRunGraph` labels a run's events (`PoolEv.lab`: an
  access by `Access.lab`; a spawn, an arrival and a drop with their kind, a `join`, a leave and a
  detach by themselves; a failed join or detach of another thread as `early` (before its creation)
  or `rejoin` (after it was joined or detached); a rendezvous's meeting as a barrier's phase, the
  rendezvous in the place of the barrier: an arrival at it, with its kind, as an arrival, and its
  leave as a leave; a test of a barrier that found its phase completed as the leave of that phase;
  the thread, barrier or rendezvous they name numbered by its code; a thread's own event by an
  observable label or not at all; a self-join, a join that failed because another join of its
  thread was pending, a barrier's creation and fault, a test of a barrier that found its phase
  open, a barrier's free, a rendezvous's creation and a quit get no label) and reads sources and
  keys off the accesses' modes.
  So the graph orders every synchronising arrival at a meeting before every leave of it, as it does
  a phase's (`Graph.barE`). A spawn that orders nothing, an arrival that synchronises with nothing
  and a detach have a label and no program-order edge of their own: program order orders them
  within their thread only, and the run's order on them is their causal edges (`Graph.cau`). A
  thread's observable events in the graph are its projection of the run (`poolRunGraph_obsThread`),
  hence its history along every interleaving (`Reach.obsThread`), every event of a reached run is
  an event of the graph over the codes of the threads that exist (`Reach.numLog_tags_lt`,
  `Cfg.width`), and the run's own events, through `obs`, are the graph's observable sequence along
  the run order (`Reach.obsSeq`). Every immediate program-order edge of the graph goes from an
  earlier entry of the labelled run to a later one, when every event of the log is what the log
  before it allows (`LogShape`) and the log puts every arrival and drop before the leaves of its
  slot, a barrier's phase or a rendezvous's meeting (`SlotsFirst`): the barrier edges by
  `poolRunGraph_barE_lt`, every edge by `poolRunGraph_poStep_lt`. So the graph of a pool run has
  acyclic program order (`poolRunGraph_po_acyclic`), and so has that of every run of the pool from
  a start that agrees with the empty log and whose pool objects are sound (`Cfg.ObjsOk`;
  `Reach.poolRunGraph_po_acyclic`). Every causal edge goes forward in the run
  too, under the same hypotheses (`poolRunGraph_cau_lt`; docs: graphs and models, "The causal
  order"): the log's shape checks a detach as it checks a join (`LogShape.detachOk`). So program
  order and the causal edges are acyclic together (`poolRunGraph_po_cau_acyclic`,
  `Reach.poolRunGraph_po_cau_acyclic`), and a prefix of the run keeps every causal edge into it.
* **The log** (`memEvents`, `MoveOk.memEvents`, `Reach.log_eq`): a move's memory events are the
  hook's reading of the memory before and after it, so over the logging memory the log along any
  interleaving is the starting log followed by the run's memory events, provided each step only
  appends to the log (the log part of the logging memory's rely, stated as a hypothesis on each
  step).

Not here: a simulation from the pool's runs over the logging memory `Logged μ` to its runs over
`μ`, the erasure lemma that a logged semantics asks for.
`Pool.Erase` compares one program with and without the hook, which never touches a
configuration; relating the two memories needs a map of the threads' language states and of their
steps, and is open (docs: graph of a pool run, "What the library leaves open").
-/

namespace FVM.Concurrency

open Graph

variable {Md X V O : Type}

/-! ## Statement shapes for the correspondence -/

/-- The run order linearizes `porf` of the graph: every event comes after its thread predecessors
and after the write it reads from. -/
def LabRun.Respects (r : LabRun Md X V O) (G : Graph Md X V O) : Prop := G.IsLin G.porf r.ids

/-- The graph of a run's first `k` entries, with reads-from and coherence restricted to them. -/
def LabRun.prefixGraph (r : LabRun Md X V O) (n : Nat) (rf : Eid → Option Eid)
    (co : Eid → Eid → Prop)
    (k : Nat) : Graph Md X V O :=
  let G := LabRun.graph (r.take k) n rf co
  ⟨G.thr, fun e => if (G.lab e).isSome then rf e else none,
    fun a b => co a b ∧ G.mem a ∧ G.mem b⟩

/-- Step-by-step acceptance: every prefix of the run, with `rf` and `co` restricted to it, passes
the memory's check `ok` (for a model `m`, `ok G := G.Wf ∧ m.cons G`). A whole-run acceptance would
make `Corresponds` say only that consistent graphs have a respecting run. -/
def LabRun.Stepwise (ok : Graph Md X V O → Prop) (r : LabRun Md X V O) (n : Nat)
    (rf : Eid → Option Eid) (co : Eid → Eid → Prop) : Prop :=
  ∀ k ≤ r.length, ok (r.prefixGraph n rf co k)

/-- **The interleaving correspondence** for a model with consistency `cons` and a memory whose
step check is `ok`: among the well-formed graphs over `n` threads, the consistent ones are exactly
the graphs of step-by-step accepted runs that respect `porf`. `G.Wf` is a hypothesis, as in
`LinExact`: `Stepwise` sees `co` restricted to the run's events, so a graph with no event and a
`co` pair between absent events would otherwise be accepted by the empty run. `built_iff`
(prefix-closed, porf-acyclic models) is the graph-level form; here it is the statement the pool
needs. -/
def Corresponds (n : Nat) (ok : Graph Md X V O → Prop)
    (cons : Graph Md X V O → Prop) : Prop :=
  ∀ G : Graph Md X V O, G.thr.length = n → G.Wf →
    (cons G ↔
      ∃ r : LabRun Md X V O, r.Stepwise ok n G.rf G.co ∧ r.graph n G.rf G.co = G ∧ r.Respects G)

/-- **Exactness of the run order** (the converse of `obs_linearizes`; `Concurrency.Graph`'s target,
from `drop_maximal`): every linearization of `porf` of a well-formed consistent graph is the order
of a step-by-step accepted labelled run whose graph is that graph. With `obs_linearizes`, the
observable traces of the labelled runs accepted step by step that respect `porf` are then exactly
the observable sequences of the `porf`-linearizations; that a pool emits a run in each such order,
for the graph of one of its runs, is not proved. -/
def LinExact (n : Nat) (ok : Graph Md X V O → Prop)
    (cons : Graph Md X V O → Prop) : Prop :=
  ∀ (G : Graph Md X V O) (l : List Eid), G.thr.length = n → G.Wf → cons G →
    G.IsLin G.porf l →
      ∃ r : LabRun Md X V O, r.ids = l ∧ r.graph n G.rf G.co = G ∧ r.Stepwise ok n G.rf G.co

/-- **Observable projections linearize along `porf`**: the observable trace of a run that respects
`porf` is the observable sequence of a linearization of `porf` of its graph. This repackages
`obsSeq_ids` (the hypothesis is the linearization); the content is in the converse, `LinExact`. -/
theorem obs_linearizes (r : LabRun Md X V O) (n : Nat) (rf : Eid → Option Eid)
    (co : Eid → Eid → Prop) (hn : ∀ p ∈ r, p.1 < n) (hr : r.Respects (r.graph n rf co)) :
    ∃ l, (r.graph n rf co).IsLin (r.graph n rf co).porf l ∧
      (r.graph n rf co).obsSeq l = r.filterMap fun p => p.2.obs? :=
  ⟨r.ids, hr, obsSeq_ids r n rf co hn⟩

/-! ## The graph of a pool run over a logging memory -/

section Pool

variable {E K : Type}

/-- A pool event with its thread numbered for the graph: by its id's code (`Tid.enc`). -/
def numEv {P : Type} (e : Tid × P) : Nat × P := (e.1.enc, e.2)

/-- **A pool log with its threads numbered for the graph** (`numEv`). The code is injective, so
the numbered log's projection on a thread's code is the numbered projection on the thread
(`proj_numLog`). -/
def numLog {P : Type} (L : List (Tid × P)) : List (Nat × P) := L.map numEv

@[simp] theorem numLog_append {P : Type} (L L' : List (Tid × P)) :
    numLog (L ++ L') = numLog L ++ numLog L' := List.map_append

theorem proj_numLog {P : Type} (L : List (Tid × P)) (t : Tid) :
    Concurrency.projThr Prod.fst (numLog L) t.enc = numLog (Concurrency.projThr Prod.fst L t) := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    simp only [numLog, Concurrency.projThr, List.map_cons, List.filter_cons, numEv, beq_iff_eq] at ih ⊢
    by_cases h : e.1 = t
    · simp [h, ih, numEv]
    · have : e.1.enc ≠ t.enc := fun he => h (Tid.enc_inj he)
      simp [h, this, ih]

/-- The label of a memory access, its mode kept whole (with the keys it carries). -/
def Access.lab : Access X V Md → Lab Md X V O
  | .read l v m => .rd m l v
  | .write l v m => .wr m l v
  | .update l vr vw m => .upd m l vr vw
  | .fence m => .fence m

/-- The label of a pool event whose memory events are accesses (the pool's hook `ext` being the
logging memory's `Logged.delta`): an access by `Access.lab`; a spawn, an arrival and a drop by
themselves, with their kind; a `join`, a leave and a detach by themselves; a failed join or detach
by why it failed (`early` before a creation, `rejoin` after a join or a detach, no label for a
self-join or for a join that failed because another join of its thread was pending,
`JoinFail.pending`); the thread or barrier they name numbered by its code; a thread's own event by
the observable label `obs` gives it, or not at all. A rendezvous's meeting is labelled as a
barrier's phase, the rendezvous in the place of the barrier: an arrival at meeting `n` as an arrival
at phase `n`, of its kind, and the leave of the meeting as the leave of that phase, following the
drops logged at `n` (`some n`: a rendezvous logs no drop), so that the
graph orders every synchronising arrival at a meeting before every leave of it (`Graph.barE`). A
test of a phase that found it completed (`PoolEv.test b n (some m)`) lets its thread out of phase
`m` as a leave does, and is labelled as the leave of phase `m`, with the drops it follows (`d`), so
that the graph orders every
synchronising arrival at the phase before it; a test that found its phase open has no label. A
barrier's creation and fault, a barrier's free (`PoolEv.free`), a rendezvous's creation and a quit
have no label either. A spawn and an arrival of kind
`unsync` and a detach order nothing: they have a label and no edge of their own (`Lab.poEdge`). -/
def PoolEv.lab (obs : E → Option O) : PoolEv E (Access X V Md) → Option (Lab Md X V O)
  | .ev e => (obs e).map .obs
  | .mem a => some a.lab
  | .spawn t kd => some (.spawn t.enc kd)
  | .join t => some (.join t.enc)
  | .badJoin t .absent => some (.early t.enc)
  | .badJoin t .joined | .badJoin t .detached => some (.rejoin t.enc)
  | .badJoin _ .self | .badJoin _ .pending => none
  | .detach t => some (.detach t.enc)
  | .arrive b n kd _ => some (.arrive b.enc n kd)
  | .leave b n d => some (.leave b.enc n d)
  | .drop b n kd => some (.drop b.enc n kd)
  | .rdv r (.meet n kd) => some (.arrive r.enc n kd)
  | .rdv r (.gathered n) => some (.leave r.enc n (some n))
  | .test b _ (some m) d => some (.leave b.enc m d)
  | .newBar _ | .badBar _ _ | .test _ _ none _ | .free _ | .rdv _ .new | .rdv _ (.quit _) => none

/-- The source a reading access names, read off its mode by `rsrc`. -/
def PoolEv.src (rsrc : Md → Option K) : PoolEv E (Access X V Md) → Option K
  | .mem (.read _ _ m) | .mem (.update _ _ _ m) => rsrc m
  | _ => none

/-- The coherence key of a writing access, read off its mode by `wkey`. -/
def PoolEv.key (wkey : Md → Option K) : PoolEv E (Access X V Md) → Option K
  | .mem (.write _ _ m) | .mem (.update _ _ _ m) => wkey m
  | _ => none

/-- A pool event's observable label is its own event's, through `obs`. -/
theorem PoolEv.lab_obs? (obs : E → Option O) (q : PoolEv E (Access X V Md)) :
    (PoolEv.lab obs q).bind Lab.obs? = q.own?.bind obs := by
  cases q with
  | ev e => cases h : obs e <;> simp [PoolEv.lab, PoolEv.own?, h, Lab.obs?]
  | mem a => cases a <;> rfl
  | spawn t kd => cases kd <;> rfl
  | join t => rfl
  | badJoin t why => cases why <;> rfl
  | detach t => rfl
  | newBar b => rfl
  | arrive b n kd => cases kd <;> rfl
  | leave b n => rfl
  | test b n m => cases m <;> rfl
  | free b => rfl
  | drop b n kd => rfl
  | badBar b why => rfl
  | rdv r e => cases e <;> rfl

variable [LT K] [DecidableEq K] [DecidableEq X]

/-- **The graph of a pool run over a logging memory**, over the thread numbers less than `n`: the
run's events numbered by their thread's code (`numLog`) and labelled by `PoolEv.lab`, program
order with the edges its labels give (spawn, join, failed join, barrier), reads-from and coherence
from the sources and keys the accesses' modes carry. -/
def poolRunGraph (obs : E → Option O) (rsrc wkey : Md → Option K)
    (L : List (Ev E (Access X V Md))) (n : Nat) : Graph Md X V O :=
  poolGraph (PoolEv.lab obs) (PoolEv.src rsrc) (PoolEv.key wkey) (numLog L) n

/-- **A thread's observable events in the graph are its projection of the run**, through `obs`,
at the thread's code. -/
theorem poolRunGraph_obsThread (obs : E → Option O) (rsrc wkey : Md → Option K)
    (L : List (Ev E (Access X V Md))) {n : Nat} {j : Tid} (hj : j.enc < n) :
    (poolRunGraph obs rsrc wkey L n).obsThread j.enc = (ownProj j L).filterMap obs := by
  simp only [Graph.obsThread, poolRunGraph, poolGraph, poolLabels, LabRun.graph,
    List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some, labelRun_proj,
    proj_numLog]
  simp only [ownProj, numLog, List.filterMap_map, List.filterMap_filterMap, Function.comp_def,
    numEv, PoolEv.lab_obs?]

omit [DecidableEq X] in
/-- A pool event labelled by a leave is a leave of slot `n` of the object numbered by the label
(`PoolEv.slotOut?`): of phase `n` of a barrier, or of meeting `n` of a rendezvous. -/
private theorem PoolEv.lab_eq_leave {obs : E → Option O} {pe : PoolEv E (Access X V Md)}
    {b n : Nat} {q : Option Nat} (h : pe.lab obs = some (Lab.leave b n q)) :
    ∃ b₀ : Tid, pe.slotOut? = some (b₀, n) ∧ b₀.enc = b := by
  cases pe with
  | badJoin t why => cases why <;> simp [PoolEv.lab] at h
  | leave b₀ n₀ q₀ =>
    simp only [PoolEv.lab, Option.some.injEq, Lab.leave.injEq] at h
    exact ⟨b₀, by rw [h.2.1]; rfl, h.1⟩
  | rdv r e =>
    cases e with
    | gathered n₀ =>
      simp only [PoolEv.lab, Option.some.injEq, Lab.leave.injEq] at h
      exact ⟨r, by rw [h.2.1]; rfl, h.1⟩
    | _ => simp [PoolEv.lab] at h
  | test b₀ n₀ m q₀ =>
    cases m with
    | none => simp [PoolEv.lab] at h
    | some m =>
      simp only [PoolEv.lab, Option.some.injEq, Lab.leave.injEq] at h
      exact ⟨b₀, by rw [h.2.1]; rfl, h.1⟩
  | mem a => cases a <;> simp [PoolEv.lab, Access.lab] at h
  | spawn t kd => cases kd <;> simp [PoolEv.lab] at h
  | arrive _ _ kd => cases kd <;> simp [PoolEv.lab] at h
  | _ => simp [PoolEv.lab] at h

omit [DecidableEq X] in
/-- A pool event labelled by a drop is a drop logged at that phase of the barrier numbered by the
label. -/
private theorem PoolEv.lab_eq_drop {obs : E → Option O} {pe : PoolEv E (Access X V Md)}
    {b n : Nat} {kd : DropKind} (h : pe.lab obs = some (Lab.drop b n kd)) :
    ∃ b₀ : Tid, pe = .drop b₀ n kd ∧ b₀.enc = b := by
  cases pe with
  | badJoin t why => cases why <;> simp [PoolEv.lab] at h
  | drop b₀ n₀ kd₀ =>
    simp only [PoolEv.lab, Option.some.injEq, Lab.drop.injEq] at h
    obtain ⟨h1, rfl, rfl⟩ := h
    exact ⟨b₀, rfl, h1⟩
  | mem a => cases a <;> simp [PoolEv.lab, Access.lab] at h
  | spawn t kd => cases kd <;> simp [PoolEv.lab] at h
  | arrive _ _ kd => cases kd <;> simp [PoolEv.lab] at h
  | rdv r e => cases e <;> simp [PoolEv.lab] at h
  | test _ _ m _ => cases m <;> simp [PoolEv.lab] at h
  | _ => simp [PoolEv.lab] at h

omit [DecidableEq X] in
/-- A pool event labelled by an arrival or a drop is an arrival at slot `n` of the object numbered
by the label, or a drop logged at it (`PoolEv.slotIn?`): at phase `n` of a barrier, or at meeting
`n` of a rendezvous. -/
private theorem PoolEv.lab_eq_arrive {obs : E → Option O} {pe : PoolEv E (Access X V Md)}
    {b n : Nat} {kd : DropKind}
    (h : pe.lab obs = some (Lab.arrive b n kd) ∨ pe.lab obs = some (Lab.drop b n kd)) :
    ∃ b₀ : Tid, pe.slotIn? = some (b₀, n) ∧ b₀.enc = b := by
  cases pe with
  | badJoin t why => cases why <;> simp [PoolEv.lab] at h
  | arrive b₀ n₀ kd₀ nd₀ =>
    simp only [PoolEv.lab, Option.some.injEq, Lab.arrive.injEq, reduceCtorEq, or_false] at h
    obtain ⟨h1, rfl, rfl⟩ := h
    exact ⟨b₀, rfl, h1⟩
  | drop b₀ n₀ kd₀ =>
    simp only [PoolEv.lab, Option.some.injEq, Lab.drop.injEq, reduceCtorEq, false_or] at h
    obtain ⟨h1, rfl, rfl⟩ := h
    exact ⟨b₀, rfl, h1⟩
  | rdv r e =>
    cases e with
    | meet n₀ kd₀ =>
      simp only [PoolEv.lab, Option.some.injEq, Lab.arrive.injEq, reduceCtorEq, or_false] at h
      obtain ⟨h1, rfl, rfl⟩ := h
      exact ⟨r, rfl, h1⟩
    | _ => simp [PoolEv.lab] at h
  | test _ _ m => cases m <;> simp [PoolEv.lab] at h
  | mem a => cases a <;> simp [PoolEv.lab, Access.lab] at h
  | spawn t kd => cases kd <;> simp [PoolEv.lab] at h
  | _ => simp [PoolEv.lab] at h

omit [DecidableEq X] in
/-- A pool event labelled by a spawn is a spawn, of the label's kind, of the thread numbered by
the label. -/
private theorem PoolEv.lab_eq_spawn {obs : E → Option O} {pe : PoolEv E (Access X V Md)} {u : Nat}
    {k : DropKind} (h : pe.lab obs = some (Lab.spawn u k)) :
    ∃ t : Tid, pe = .spawn t k ∧ t.enc = u := by
  cases pe with
  | badJoin t why => cases why <;> simp [PoolEv.lab] at h
  | spawn t kd =>
    simp only [PoolEv.lab, Option.some.injEq, Lab.spawn.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    exact ⟨t, rfl, h1⟩
  | test _ _ m => cases m <;> simp [PoolEv.lab] at h
  | mem a => cases a <;> simp [PoolEv.lab, Access.lab] at h
  | arrive _ _ kd => cases kd <;> simp [PoolEv.lab] at h
  | rdv r e => cases e <;> simp [PoolEv.lab] at h
  | _ => simp [PoolEv.lab] at h

omit [DecidableEq X] in
/-- A pool event labelled by a join is a join of the thread numbered by the label. -/
private theorem PoolEv.lab_eq_join {obs : E → Option O} {pe : PoolEv E (Access X V Md)} {u : Nat}
    (h : pe.lab obs = some (Lab.join u)) : ∃ t : Tid, pe = .join t ∧ t.enc = u := by
  cases pe with
  | badJoin t why => cases why <;> simp [PoolEv.lab] at h
  | join t => simp only [PoolEv.lab, Option.some.injEq, Lab.join.injEq] at h; exact ⟨t, rfl, h⟩
  | test _ _ m => cases m <;> simp [PoolEv.lab] at h
  | mem a => cases a <;> simp [PoolEv.lab, Access.lab] at h
  | spawn t kd => cases kd <;> simp [PoolEv.lab] at h
  | arrive _ _ kd => cases kd <;> simp [PoolEv.lab] at h
  | rdv r e => cases e <;> simp [PoolEv.lab] at h
  | _ => simp [PoolEv.lab] at h

omit [DecidableEq X] in
/-- A pool event labelled by an early join is a failed join of the thread numbered by the label,
which did not exist. -/
private theorem PoolEv.lab_eq_early {obs : E → Option O} {pe : PoolEv E (Access X V Md)} {u : Nat}
    (h : pe.lab obs = some (Lab.early u)) : ∃ t : Tid, pe = .badJoin t .absent ∧ t.enc = u := by
  cases pe with
  | badJoin t why => cases why <;> simp_all [PoolEv.lab]
  | test _ _ m => cases m <;> simp [PoolEv.lab] at h
  | mem a => cases a <;> simp [PoolEv.lab, Access.lab] at h
  | spawn t kd => cases kd <;> simp [PoolEv.lab] at h
  | arrive _ _ kd => cases kd <;> simp [PoolEv.lab] at h
  | rdv r e => cases e <;> simp [PoolEv.lab] at h
  | _ => simp [PoolEv.lab] at h

omit [DecidableEq X] in
/-- A pool event labelled by a repeated join is a failed join or detach of the thread numbered by
the label, which was joined or detached already. -/
private theorem PoolEv.lab_eq_rejoin {obs : E → Option O} {pe : PoolEv E (Access X V Md)} {u : Nat}
    (h : pe.lab obs = some (Lab.rejoin u)) :
    ∃ t : Tid, (pe = .badJoin t .joined ∨ pe = .badJoin t .detached) ∧ t.enc = u := by
  cases pe with
  | badJoin t why =>
    cases why <;> simp only [PoolEv.lab, Option.some.injEq, Lab.rejoin.injEq, reduceCtorEq] at h
    · exact ⟨t, .inl rfl, h⟩
    · exact ⟨t, .inr rfl, h⟩
  | test _ _ m => cases m <;> simp [PoolEv.lab] at h
  | mem a => cases a <;> simp [PoolEv.lab, Access.lab] at h
  | spawn t kd => cases kd <;> simp [PoolEv.lab] at h
  | arrive _ _ kd => cases kd <;> simp [PoolEv.lab] at h
  | rdv r e => cases e <;> simp [PoolEv.lab] at h
  | _ => simp [PoolEv.lab] at h

omit [DecidableEq X] in
/-- A pool event labelled by a detach is a detach of the thread numbered by the label. -/
private theorem PoolEv.lab_eq_detach {obs : E → Option O} {pe : PoolEv E (Access X V Md)} {u : Nat}
    (h : pe.lab obs = some (Lab.detach u)) : ∃ t : Tid, pe = .detach t ∧ t.enc = u := by
  cases pe with
  | badJoin t why => cases why <;> simp [PoolEv.lab] at h
  | detach t => simp only [PoolEv.lab, Option.some.injEq, Lab.detach.injEq] at h; exact ⟨t, rfl, h⟩
  | test _ _ m => cases m <;> simp [PoolEv.lab] at h
  | mem a => cases a <;> simp [PoolEv.lab, Access.lab] at h
  | spawn t kd => cases kd <;> simp [PoolEv.lab] at h
  | arrive _ _ kd => cases kd <;> simp [PoolEv.lab] at h
  | rdv r e => cases e <;> simp [PoolEv.lab] at h
  | _ => simp [PoolEv.lab] at h

omit [DecidableEq X] in
/-- The labelled run of a pool log, as one `filterMap` of the log. -/
private theorem labelRun_numLog (obs : E → Option O) (L : List (Ev E (Access X V Md))) :
    labelRun (PoolEv.lab obs) (numLog L) =
      L.filterMap fun p => (PoolEv.lab obs p.2).map fun l => (p.1.enc, l) := by
  simp only [labelRun, numLog, List.filterMap_map, Function.comp_def, numEv]

omit [LT K] [DecidableEq K] [DecidableEq X] in
/-- **In a labelled run, an arrival comes before every leave of its slot, and a drop before every
leave of its slot or a later one of its barrier**, of either kind, when the log puts every arrival
at a slot, and every drop logged at it, before the leaves of that slot, and every drop before the
leaves of the later phases too (`SlotsFirst`): a barrier's phase, or a rendezvous's meeting, which
the labels give as a phase of the rendezvous. -/
private theorem labelRun_arrive_lt (obs : E → Option O) {L : List (Ev E (Access X V Md))}
    (hL : SlotsFirst L) {x y : Nat}
    (hx : x < (labelRun (PoolEv.lab obs) (numLog L)).length)
    (hy : y < (labelRun (PoolEv.lab obs) (numLog L)).length) {b n m : Nat} {kd : DropKind}
    {q : Option Nat}
    (ha : ((labelRun (PoolEv.lab obs) (numLog L))[x].2 = .arrive b n kd ∧ m = n) ∨
      ((labelRun (PoolEv.lab obs) (numLog L))[x].2 = .drop b n kd ∧ n ≤ m))
    (hc : (labelRun (PoolEv.lab obs) (numLog L))[y].2 = .leave b m q) : x < y := by
  generalize hr : labelRun (PoolEv.lab obs) (numLog L) = r at hx hy ha hc
  refine Nat.lt_of_not_le fun hyx => ?_
  rcases Nat.lt_or_eq_of_le hyx with hlt | rfl
  · have e1 := List.drop_eq_getElem_cons hy
    have e2 := List.drop_eq_getElem_cons hx
    have e3 : (r.drop (y + 1)).drop (x - y - 1) = r.drop x := by
      rw [List.drop_drop]; congr 1; omega
    have hsplit : r.take y ++ r[y] :: ((r.drop (y + 1)).take (x - y - 1) ++ r[x] :: r.drop (x + 1))
        = r := by
      rw [← e2, ← e3, List.take_append_drop, ← e1, List.take_append_drop]
    rw [← hsplit, labelRun, numLog, List.filterMap_map] at hr
    obtain ⟨l₁, l₂, rfl, -, h₂⟩ := List.filterMap_eq_append_iff.mp hr
    obtain ⟨m₁, e, m₂, rfl, -, he, h₃⟩ := List.filterMap_eq_cons_iff.mp h₂
    obtain ⟨n₁, n₂, rfl, -, h₄⟩ := List.filterMap_eq_append_iff.mp h₃
    obtain ⟨q₁, d, q₂, rfl, -, hd, -⟩ := List.filterMap_eq_cons_iff.mp h₄
    simp only [Function.comp_apply, numEv, Option.map_eq_some_iff] at he hd
    obtain ⟨le, hle, hle'⟩ := he
    obtain ⟨ld, hld, hld'⟩ := hd
    rw [← hle'] at hc
    rw [← hld'] at ha
    have hc' : le = Lab.leave b m q := hc
    obtain ⟨b₀, he0, hb₀⟩ := PoolEv.lab_eq_leave (hc' ▸ hle)
    rcases ha with ⟨ha, rfl⟩ | ⟨ha, hnm⟩
    · have ha' : ld = Lab.arrive b m kd := ha
      obtain ⟨b₁, hd1, hb₁⟩ := PoolEv.lab_eq_arrive (.inl (ha' ▸ hld))
      have hb : b₁ = b₀ := Tid.enc_inj (hb₁.trans hb₀.symm)
      subst hb
      exact hL.1 (l₁ ++ (m₁ ++ e :: (n₁ ++ q₁))) d q₂ (b₁, m) (by simp) hd1 e (by simp) he0
    · have ha' : ld = Lab.drop b n kd := ha
      obtain ⟨b₁, hd1, hb₁⟩ := PoolEv.lab_eq_drop (ha' ▸ hld)
      have hb : b₁ = b₀ := Tid.enc_inj (hb₁.trans hb₀.symm)
      subst hb
      exact hL.2 (l₁ ++ (m₁ ++ e :: (n₁ ++ q₁))) d q₂ b₁ n kd (by simp) hd1 e (by simp) m hnm
        he0
  · rcases ha with ⟨ha, -⟩ | ⟨ha, -⟩ <;> rw [ha] at hc <;> cases hc

/-- **A run's position is a rank for the barrier edges of its graph**: when its log puts every
arrival at a slot, and every drop logged at it, before the leaves of that slot, a slot being a
barrier's phase or a rendezvous's meeting (`SlotsFirst`, as every run of the pool does from a start
that agrees with the empty log and whose objects are sound, `PostUB.Reach.slotsFirst`), and the
graph's width bounds the codes of the labelled run's threads (`hn`, which `Reach.labelRun_tags_lt`
gives at `Cfg.width`), a barrier edge between the events of two entries of the labelled run goes
from the earlier entry to the later. A meeting's edges are a phase's: the labels give a meeting's
arrivals and leaves as a phase's, the rendezvous in the place of the barrier (`PoolEv.lab`). -/
theorem poolRunGraph_barE_lt (obs : E → Option O) (rsrc wkey : Md → Option K)
    {L : List (Ev E (Access X V Md))} {n : Nat} (hL : SlotsFirst L)
    (hn : ∀ p ∈ labelRun (PoolEv.lab obs) (numLog L), p.1 < n) {x y : Nat}
    (hx : x < (labelRun (PoolEv.lab obs) (numLog L)).length)
    (hy : y < (labelRun (PoolEv.lab obs) (numLog L)).length)
    (h : (poolRunGraph obs rsrc wkey L n).barE ((labelRun (PoolEv.lab obs) (numLog L)).idAt x)
      ((labelRun (PoolEv.lab obs) (numLog L)).idAt y)) : x < y := by
  have hlab : ∀ k (hk : k < (labelRun (PoolEv.lab obs) (numLog L)).length),
      (poolRunGraph obs rsrc wkey L n).lab ((labelRun (PoolEv.lab obs) (numLog L)).idAt k) =
        some (labelRun (PoolEv.lab obs) (numLog L))[k].2 :=
    fun k hk => lab_idAt _ n (fun _ => none) (fun _ _ => False) hn k hk
  obtain ⟨b, n, ⟨ha, q, hc⟩ | ⟨ha, m, k, hc, -, hm⟩⟩ := h
  · rw [hlab x hx] at ha
    rw [hlab y hy] at hc
    simp only [Option.some.injEq] at ha hc
    exact labelRun_arrive_lt obs hL hx hy (kd := .sync) (.inl ⟨ha, rfl⟩) hc
  · rw [hlab x hx] at ha
    rw [hlab y hy] at hc
    simp only [Option.some.injEq] at ha hc
    exact labelRun_arrive_lt obs hL hx hy (.inr ⟨ha, hm⟩) hc

variable {σ μ ε C R : Type}

/-- **A run's position is a rank for every immediate program-order edge of its graph**: when every
event of the log is what the log before it allows (`LogShape`, as along every run of the pool from
a start that agrees with the empty log, `PostUB.Reach.shape`), every arrival and drop is logged
before the leaves of its slot, a barrier's phase or a rendezvous's meeting (`SlotsFirst`), and the
graph's width bounds the codes of the labelled run's threads (`hn`), an immediate edge between the
events of two entries goes from the earlier entry to the later. Within a thread this is the run's
order; a thread's events come after its spawn and before its join, a spawn before a join of its
thread, a join that failed because its thread did not exist before that thread's spawn, a join
before a join or detach of its thread that failed because that thread was joined or detached
already (a join follows no detach of its thread, `JoinOk`), and the barrier edges, a meeting's
included, are `poolRunGraph_barE_lt`. -/
theorem poolRunGraph_poStep_lt (obs : E → Option O) (rsrc wkey : Md → Option K)
    {k₀ : Cfg σ μ E C R} {L : List (Ev E (Access X V Md))} {n : Nat} (hS : LogShape k₀ L)
    (hA : SlotsFirst L) (hn : ∀ p ∈ labelRun (PoolEv.lab obs) (numLog L), p.1 < n) {x y : Nat}
    (hx : x < (labelRun (PoolEv.lab obs) (numLog L)).length)
    (hy : y < (labelRun (PoolEv.lab obs) (numLog L)).length)
    (h : (poolRunGraph obs rsrc wkey L n).poStep ((labelRun (PoolEv.lab obs) (numLog L)).idAt x)
      ((labelRun (PoolEv.lab obs) (numLog L)).idAt y)) : x < y := by
  have hlab : ∀ k (hk : k < (labelRun (PoolEv.lab obs) (numLog L)).length),
      (poolRunGraph obs rsrc wkey L n).lab ((labelRun (PoolEv.lab obs) (numLog L)).idAt k) =
        some (labelRun (PoolEv.lab obs) (numLog L))[k].2 :=
    fun k hk => lab_idAt _ n (fun _ => none) (fun _ _ => False) hn k hk
  rcases Graph.poStep_iff_union.mp h with h | h | h | h | h | h
  · exact LabRun.lt_of_idx_lt _ hx hy h.1 h.2.1
  rotate_left 4
  · exact poolRunGraph_barE_lt obs rsrc wkey hA hn hx hy h
  all_goals
    have hidx : ∀ k (hk : k < (labelRun (PoolEv.lab obs) (numLog L)).length),
        ((labelRun (PoolEv.lab obs) (numLog L)).idAt k).tid =
          (labelRun (PoolEv.lab obs) (numLog L))[k].1 :=
      fun k hk => by rw [LabRun.idAt_eq _ hk]
    simp only [Graph.spawnE, Graph.joinE, Graph.sjE, Graph.badE, hlab x hx, hlab y hy,
      hidx x hx, hidx y hy, Option.some.injEq] at h
    generalize hr : labelRun (PoolEv.lab obs) (numLog L) = r at hx hy h
    rw [labelRun_numLog] at hr
    have one : ∀ i (hi : i < r.length), ∃ A d B, L = A ++ d :: B ∧
        PoolEv.lab obs d.2 = some r[i].2 ∧ d.1.enc = r[i].1 := fun i hi => by
      obtain ⟨A, d, B, hL, hd⟩ := filterMap_split₁ _ L i r[i]
        (by rw [hr]; exact List.getElem?_eq_getElem hi)
      obtain ⟨l, hl, he⟩ := Option.map_eq_some_iff.mp hd
      exact ⟨A, d, B, hL, by rw [← he]; exact hl, by rw [← he]⟩
    have two : ∀ i j (hij : i < j) (hj : j < r.length), ∃ A d B e C,
        L = A ++ d :: (B ++ e :: C) ∧
        PoolEv.lab obs d.2 = some (r[i]'(by omega)).2 ∧ d.1.enc = (r[i]'(by omega)).1 ∧
        PoolEv.lab obs e.2 = some r[j].2 ∧ e.1.enc = r[j].1 := fun i j hij hj => by
      obtain ⟨A, d, B, e, C, hL, hd, he⟩ := filterMap_split₂ _ L i j (r[i]'(by omega)) r[j] hij
        (by rw [hr]; exact List.getElem?_eq_getElem _)
        (by rw [hr]; exact List.getElem?_eq_getElem hj)
      obtain ⟨l, hl, hle⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨m, hm, hme⟩ := Option.map_eq_some_iff.mp he
      exact ⟨A, d, B, e, C, hL, by rw [← hle]; exact hl, by rw [← hle],
        by rw [← hme]; exact hm, by rw [← hme]⟩
    refine Nat.lt_of_not_le fun hyx => ?_
    rcases Nat.lt_or_eq_of_le hyx with hlt | rfl
  · -- a spawn after an event of its thread
    rcases two y x hlt hx with ⟨A, ⟨d1, d2⟩, B, ⟨e1, e2⟩, C, hL, hdl, hdt, hel, het⟩
    dsimp only at hdl hdt hel het
    rw [h.1, ← hdt] at hel
    obtain ⟨t, rfl, ht⟩ := PoolEv.lab_eq_spawn hel
    obtain rfl := Tid.enc_inj ht
    have hE := (hS (A ++ (t, d2) :: B) (e1, .spawn t) C (by rw [hL]; simp)).2
    have hD := (hS A (t, d2) (B ++ (e1, .spawn t) :: C) hL).1.1
    exact hE (hD.imp id fun ⟨u, kd, hu⟩ => ⟨u, kd, List.mem_append_left _ hu⟩)
  · -- a thread's spawn of itself
    rcases one y hy with ⟨A, ⟨d1, d2⟩, B, hL, hdl, hdt⟩
    dsimp only at hdl hdt
    rw [h.1, ← hdt] at hdl
    obtain ⟨t, rfl, ht⟩ := PoolEv.lab_eq_spawn hdl
    obtain rfl := Tid.enc_inj ht
    have hD := hS A (t, .spawn t) B hL
    exact hD.2 hD.1.1
  · -- a join before an event of its thread
    rcases two y x hlt hx with ⟨A, ⟨d1, d2⟩, B, ⟨e1, e2⟩, C, hL, hdl, hdt, hel, het⟩
    dsimp only at hdl hdt hel het
    rw [h.1, ← het] at hdl
    obtain ⟨t, rfl, ht⟩ := PoolEv.lab_eq_join hdl
    obtain rfl := Tid.enc_inj ht
    exact (hS (A ++ (d1, .join t) :: B) (t, e2) C (by rw [hL]; simp)).1.2 (.inr ⟨d1, by simp⟩)
  · -- a thread's join of itself
    rcases one y hy with ⟨A, ⟨d1, d2⟩, B, hL, hdl, hdt⟩
    dsimp only at hdl hdt
    rw [h.1, ← hdt] at hdl
    obtain ⟨t, rfl, ht⟩ := PoolEv.lab_eq_join hdl
    obtain rfl := Tid.enc_inj ht
    exact (hS A (t, .join t) B hL).2.1 rfl
  · -- a spawn after a join of its thread
    obtain ⟨u, hsx, hjy⟩ := h
    rcases two y x hlt hx with ⟨A, ⟨d1, d2⟩, B, ⟨e1, e2⟩, C, hL, hdl, hdt, hel, het⟩
    dsimp only at hdl hdt hel het
    rw [hjy] at hdl
    rw [hsx] at hel
    obtain ⟨t, rfl, rfl⟩ := PoolEv.lab_eq_join hdl
    obtain ⟨t', rfl, ht⟩ := PoolEv.lab_eq_spawn hel
    obtain rfl := Tid.enc_inj ht
    have hD := (hS A (d1, .join t') (B ++ (e1, .spawn t') :: C) hL).2
    have hE := (hS (A ++ (d1, .join t') :: B) (e1, .spawn t') C (by rw [hL]; simp)).2
    exact hE (hD.2.1.imp id fun ⟨v, kd, hv⟩ => ⟨v, kd, List.mem_append_left _ hv⟩)
  · obtain ⟨u, hsx, hjy⟩ := h
    rw [hsx] at hjy
    cases hjy
  · -- a failed join's edge against the log
    rcases two y x hlt hx with ⟨A, ⟨d1, d2⟩, B, ⟨e1, e2⟩, C, hL, hdl, hdt, hel, het⟩
    dsimp only at hdl hdt hel het
    rcases h with ⟨u, hex, hsy⟩ | ⟨u, hjx, hry⟩
    · rw [hsy] at hdl
      rw [hex] at hel
      obtain ⟨t, rfl, rfl⟩ := PoolEv.lab_eq_spawn hdl
      obtain ⟨t', rfl, ht⟩ := PoolEv.lab_eq_early hel
      obtain rfl := Tid.enc_inj ht
      exact (hS (A ++ (d1, .spawn t') :: B) (e1, .badJoin t' .absent) C (by rw [hL]; simp)).2
        (.inr ⟨d1, .sync, by simp⟩)
    · rw [hry] at hdl
      rw [hjx] at hel
      obtain ⟨t, hdt', rfl⟩ := PoolEv.lab_eq_rejoin hdl
      obtain ⟨t', rfl, ht⟩ := PoolEv.lab_eq_join hel
      obtain rfl := Tid.enc_inj ht
      rcases hdt' with rfl | rfl
      · -- failed because `t'` was joined before it: the join after it finds `t'` joined
        have hD := (hS A (d1, .badJoin t' .joined) (B ++ (e1, .join t') :: C) hL).2
        have hE := (hS (A ++ (d1, .badJoin t' .joined) :: B) (e1, .join t') C
          (by rw [hL]; simp)).2
        exact hE.2.2.1 (hD.imp id fun ⟨v, hv⟩ => ⟨v, List.mem_append_left _ hv⟩)
      · -- failed because `t'` was detached before it: the join after it finds `t'` detached
        have hD := (hS A (d1, .badJoin t' .detached) (B ++ (e1, .join t') :: C) hL).2
        have hE := (hS (A ++ (d1, .badJoin t' .detached) :: B) (e1, .join t') C
          (by rw [hL]; simp)).2
        exact hE.2.2.2 (hD.imp id fun ⟨v, hv⟩ => ⟨v, List.mem_append_left _ hv⟩)
  · rcases h with ⟨u, hex, hsy⟩ | ⟨u, hjx, hry⟩
    · rw [hex] at hsy; cases hsy
    · rw [hjx] at hry; cases hry

/-- **The graph of a pool run has acyclic program order**, under the hypotheses of
`poolRunGraph_poStep_lt`: the position of each event's entry in the labelled run is a rank
(`acyclic_of_rank`). -/
theorem poolRunGraph_po_acyclic (obs : E → Option O) (rsrc wkey : Md → Option K)
    {k₀ : Cfg σ μ E C R} {L : List (Ev E (Access X V Md))} {n : Nat} (hS : LogShape k₀ L)
    (hA : SlotsFirst L) (hn : ∀ p ∈ labelRun (PoolEv.lab obs) (numLog L), p.1 < n) :
    Acyclic (poolRunGraph obs rsrc wkey L n).po := by
  classical
  have hmem : ∀ e, (poolRunGraph obs rsrc wkey L n).mem e →
      ((labelRun (PoolEv.lab obs) (numLog L)).graph n (fun _ => none) fun _ _ => False).mem e :=
    fun _ h => h
  generalize hr : labelRun (PoolEv.lab obs) (numLog L) = r at hn hmem
  let f : Eid → Nat := fun e =>
    if h : ∃ k, ∃ _ : k < r.length, r.idAt k = e then Classical.choose h else 0
  have hf : ∀ k (hk : k < r.length), f (r.idAt k) = k := fun k hk => by
    have h : ∃ k', ∃ _ : k' < r.length, r.idAt k' = r.idAt k := ⟨k, hk, rfl⟩
    simp only [f]
    rw [dite_eq_left h]
    obtain ⟨hk', he⟩ := Classical.choose_spec h
    exact r.idAt_inj hk' hk he
  refine acyclic_plus_iff.mpr (acyclic_of_rank f fun a b hab => ?_)
  obtain ⟨ha, hb⟩ := Graph.mem_of_poStep hab
  obtain ⟨x, hx, rfl⟩ := r.exists_idAt (hmem _ ha)
  obtain ⟨y, hy, rfl⟩ := r.exists_idAt (hmem _ hb)
  rw [hf x hx, hf y hy]
  subst hr
  exact poolRunGraph_poStep_lt obs rsrc wkey hS hA hn hx hy hab

/-- **A run's position is a rank for the causal edges of its graph**, under the hypotheses of
program order's (`poolRunGraph_poStep_lt`): a causal edge between the events of two entries of the
labelled run goes from the earlier entry to the later. A thread's events, and a join of it, come
after its spawn; a join that failed because its thread did not exist comes before that thread's
spawn; a thread's spawn comes before a detach of it, which needs it to exist, as the log's shape
checks (`LogShape.detachOk`); a detach comes before a failed join or detach that found its thread
joined or detached, which the detach needs it not to be; an arrival or a drop of either kind comes
before the leaves of its slot, a barrier's phase or a rendezvous's meeting. So the causal edges go
forward in a run, and a prefix of the run keeps every causal edge into it. -/
theorem poolRunGraph_cau_lt (obs : E → Option O) (rsrc wkey : Md → Option K)
    {k₀ : Cfg σ μ E C R} {L : List (Ev E (Access X V Md))} {n : Nat} (hS : LogShape k₀ L)
    (hA : SlotsFirst L) (hn : ∀ p ∈ labelRun (PoolEv.lab obs) (numLog L), p.1 < n) {x y : Nat}
    (hx : x < (labelRun (PoolEv.lab obs) (numLog L)).length)
    (hy : y < (labelRun (PoolEv.lab obs) (numLog L)).length)
    (h : (poolRunGraph obs rsrc wkey L n).cau ((labelRun (PoolEv.lab obs) (numLog L)).idAt x)
      ((labelRun (PoolEv.lab obs) (numLog L)).idAt y)) : x < y := by
  have hlab : ∀ k (hk : k < (labelRun (PoolEv.lab obs) (numLog L)).length),
      (poolRunGraph obs rsrc wkey L n).lab ((labelRun (PoolEv.lab obs) (numLog L)).idAt k) =
        some (labelRun (PoolEv.lab obs) (numLog L))[k].2 :=
    fun k hk => lab_idAt _ n (fun _ => none) (fun _ _ => False) hn k hk
  have hidx : ∀ k (hk : k < (labelRun (PoolEv.lab obs) (numLog L)).length),
      ((labelRun (PoolEv.lab obs) (numLog L)).idAt k).tid =
        (labelRun (PoolEv.lab obs) (numLog L))[k].1 :=
    fun k hk => by rw [LabRun.idAt_eq _ hk]
  obtain ⟨la, lb, ha, hb, h⟩ := h
  rw [hlab x hx, Option.some.injEq] at ha
  rw [hlab y hy, Option.some.injEq] at hb
  subst ha hb
  unfold Lab.cauEdge at h
  rw [hidx y hy] at h
  rcases h with h | h | h | h | h | ⟨β, m, ⟨hab, q, hl⟩ | ⟨hab, m', k, hl, -, hm⟩⟩
  rotate_left 5
  · exact labelRun_arrive_lt obs hA hx hy (kd := .unsync) (.inl ⟨hab, rfl⟩) hl
  · exact labelRun_arrive_lt obs hA hx hy (kd := .unsync) (.inr ⟨hab, hm⟩) hl
  all_goals
    generalize hr : labelRun (PoolEv.lab obs) (numLog L) = r at hx hy h
    rw [labelRun_numLog] at hr
    have one : ∀ i (hi : i < r.length), ∃ A d B, L = A ++ d :: B ∧
        PoolEv.lab obs d.2 = some r[i].2 ∧ d.1.enc = r[i].1 := fun i hi => by
      obtain ⟨A, d, B, hL, hd⟩ := filterMap_split₁ _ L i r[i]
        (by rw [hr]; exact List.getElem?_eq_getElem hi)
      obtain ⟨l, hl, he⟩ := Option.map_eq_some_iff.mp hd
      exact ⟨A, d, B, hL, by rw [← he]; exact hl, by rw [← he]⟩
    have two : ∀ i j (hij : i < j) (hj : j < r.length), ∃ A d B e C,
        L = A ++ d :: (B ++ e :: C) ∧
        PoolEv.lab obs d.2 = some (r[i]'(by omega)).2 ∧ d.1.enc = (r[i]'(by omega)).1 ∧
        PoolEv.lab obs e.2 = some r[j].2 ∧ e.1.enc = r[j].1 := fun i j hij hj => by
      obtain ⟨A, d, B, e, C, hL, hd, he⟩ := filterMap_split₂ _ L i j (r[i]'(by omega)) r[j] hij
        (by rw [hr]; exact List.getElem?_eq_getElem _)
        (by rw [hr]; exact List.getElem?_eq_getElem hj)
      obtain ⟨l, hl, hle⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨m, hm, hme⟩ := Option.map_eq_some_iff.mp he
      exact ⟨A, d, B, e, C, hL, by rw [← hle]; exact hl, by rw [← hle],
        by rw [← hme]; exact hm, by rw [← hme]⟩
    refine Nat.lt_of_not_le fun hyx => ?_
    rcases Nat.lt_or_eq_of_le hyx with hlt | rfl
  · -- an unsynchronised spawn after an event of its thread
    obtain ⟨u, hsx, hty⟩ := h
    rcases two y x hlt hx with ⟨A, ⟨d1, d2⟩, B, ⟨e1, e2⟩, C, hL, hdl, hdt, hel, het⟩
    dsimp only at hdl hdt hel het
    rw [hsx, ← hty, ← hdt] at hel
    obtain ⟨t, rfl, ht⟩ := PoolEv.lab_eq_spawn hel
    obtain rfl := Tid.enc_inj ht
    have hE := (hS (A ++ (t, d2) :: B) (e1, .spawn t .unsync) C (by rw [hL]; simp)).2
    have hD := (hS A (t, d2) (B ++ (e1, .spawn t .unsync) :: C) hL).1.1
    exact hE (hD.imp id fun ⟨u, kd, hu⟩ => ⟨u, kd, List.mem_append_left _ hu⟩)
  · -- a thread's unsynchronised spawn of itself
    obtain ⟨u, hsx, hty⟩ := h
    rcases one y hy with ⟨A, ⟨d1, d2⟩, B, hL, hdl, hdt⟩
    dsimp only at hdl hdt
    rw [hsx, ← hty, ← hdt] at hdl
    obtain ⟨t, rfl, ht⟩ := PoolEv.lab_eq_spawn hdl
    obtain rfl := Tid.enc_inj ht
    have hD := hS A (t, .spawn t .unsync) B hL
    exact hD.2 hD.1.1
  · -- an unsynchronised spawn after a join of its thread
    obtain ⟨u, hsx, hjy⟩ := h
    rcases two y x hlt hx with ⟨A, ⟨d1, d2⟩, B, ⟨e1, e2⟩, C, hL, hdl, hdt, hel, het⟩
    dsimp only at hdl hdt hel het
    rw [hjy] at hdl
    rw [hsx] at hel
    obtain ⟨t, rfl, rfl⟩ := PoolEv.lab_eq_join hdl
    obtain ⟨t', rfl, ht⟩ := PoolEv.lab_eq_spawn hel
    obtain rfl := Tid.enc_inj ht
    have hD := (hS A (d1, .join t') (B ++ (e1, .spawn t' .unsync) :: C) hL).2
    have hE := (hS (A ++ (d1, .join t') :: B) (e1, .spawn t' .unsync) C (by rw [hL]; simp)).2
    exact hE (hD.2.1.imp id fun ⟨v, kd, hv⟩ => ⟨v, kd, List.mem_append_left _ hv⟩)
  · obtain ⟨u, hsx, hjy⟩ := h
    rw [hsx] at hjy
    cases hjy
  · -- a failed join of a thread that did not exist, after its unsynchronised spawn
    obtain ⟨u, hex, hsy⟩ := h
    rcases two y x hlt hx with ⟨A, ⟨d1, d2⟩, B, ⟨e1, e2⟩, C, hL, hdl, hdt, hel, het⟩
    dsimp only at hdl hdt hel het
    rw [hsy] at hdl
    rw [hex] at hel
    obtain ⟨t, rfl, rfl⟩ := PoolEv.lab_eq_spawn hdl
    obtain ⟨t', rfl, ht⟩ := PoolEv.lab_eq_early hel
    obtain rfl := Tid.enc_inj ht
    exact (hS (A ++ (d1, .spawn t' .unsync) :: B) (e1, .badJoin t' .absent) C
      (by rw [hL]; simp)).2 (.inr ⟨d1, .unsync, by simp⟩)
  · obtain ⟨u, hex, hsy⟩ := h
    rw [hex] at hsy
    cases hsy
  · -- a spawn after a detach of its thread
    obtain ⟨u, k, hsx, hdy⟩ := h
    rcases two y x hlt hx with ⟨A, ⟨d1, d2⟩, B, ⟨e1, e2⟩, C, hL, hdl, hdt, hel, het⟩
    dsimp only at hdl hdt hel het
    rw [hdy] at hdl
    rw [hsx] at hel
    obtain ⟨t, rfl, rfl⟩ := PoolEv.lab_eq_detach hdl
    obtain ⟨t', rfl, ht⟩ := PoolEv.lab_eq_spawn hel
    obtain rfl := Tid.enc_inj ht
    have hD := (hS A (d1, .detach t') (B ++ (e1, .spawn t' k) :: C) hL).2
    have hE := (hS (A ++ (d1, .detach t') :: B) (e1, .spawn t' k) C (by rw [hL]; simp)).2
    exact hE (hD.1.imp id fun ⟨v, kd, hv⟩ => ⟨v, kd, List.mem_append_left _ hv⟩)
  · obtain ⟨u, k, hsx, hdy⟩ := h
    rw [hsx] at hdy
    cases hdy
  · -- a detach after a failed join or detach that found its thread joined or detached
    obtain ⟨u, hdx, hry⟩ := h
    rcases two y x hlt hx with ⟨A, ⟨d1, d2⟩, B, ⟨e1, e2⟩, C, hL, hdl, hdt, hel, het⟩
    dsimp only at hdl hdt hel het
    rw [hry] at hdl
    rw [hdx] at hel
    obtain ⟨t, hdt', rfl⟩ := PoolEv.lab_eq_rejoin hdl
    obtain ⟨t', rfl, ht⟩ := PoolEv.lab_eq_detach hel
    obtain rfl := Tid.enc_inj ht
    rcases hdt' with rfl | rfl
    · have hF := (hS A (d1, .badJoin t' .joined) (B ++ (e1, .detach t') :: C) hL).2
      have hE := (hS (A ++ (d1, .badJoin t' .joined) :: B) (e1, .detach t') C
        (by rw [hL]; simp)).2
      exact hE.2.1 (hF.imp id fun ⟨v, hv⟩ => ⟨v, List.mem_append_left _ hv⟩)
    · have hF := (hS A (d1, .badJoin t' .detached) (B ++ (e1, .detach t') :: C) hL).2
      have hE := (hS (A ++ (d1, .badJoin t' .detached) :: B) (e1, .detach t') C
        (by rw [hL]; simp)).2
      exact hE.2.2 (hF.imp id fun ⟨v, hv⟩ => ⟨v, List.mem_append_left _ hv⟩)
  · obtain ⟨u, hdx, hry⟩ := h
    rw [hdx] at hry
    cases hry

/-- **The graph of a pool run keeps program order and its causal edges acyclic together**, under
the hypotheses of `poolRunGraph_cau_lt`: the position of each event's entry in the labelled run
ranks both (`acyclic_of_rank`). -/
theorem poolRunGraph_po_cau_acyclic (obs : E → Option O) (rsrc wkey : Md → Option K)
    {k₀ : Cfg σ μ E C R} {L : List (Ev E (Access X V Md))} {n : Nat} (hS : LogShape k₀ L)
    (hA : SlotsFirst L) (hn : ∀ p ∈ labelRun (PoolEv.lab obs) (numLog L), p.1 < n) :
    Acyclic (Rel.union (poolRunGraph obs rsrc wkey L n).po
      (poolRunGraph obs rsrc wkey L n).cau) := by
  classical
  have hmem : ∀ e, (poolRunGraph obs rsrc wkey L n).mem e →
      ((labelRun (PoolEv.lab obs) (numLog L)).graph n (fun _ => none) fun _ _ => False).mem e :=
    fun _ h => h
  generalize hr : labelRun (PoolEv.lab obs) (numLog L) = r at hn hmem
  let f : Eid → Nat := fun e =>
    if h : ∃ k, ∃ _ : k < r.length, r.idAt k = e then Classical.choose h else 0
  have hf : ∀ k (hk : k < r.length), f (r.idAt k) = k := fun k hk => by
    have h : ∃ k', ∃ _ : k' < r.length, r.idAt k' = r.idAt k := ⟨k, hk, rfl⟩
    simp only [f]
    rw [dite_eq_left h]
    obtain ⟨hk', he⟩ := Classical.choose_spec h
    exact r.idAt_inj hk' hk he
  have hrank : Acyclic (Rel.union (poolRunGraph obs rsrc wkey L n).poStep
      (poolRunGraph obs rsrc wkey L n).cau) := acyclic_of_rank f fun a b hab => by
    obtain ⟨ha, hb⟩ := hab.elim Graph.mem_of_poStep Graph.mem_of_cau
    obtain ⟨x, hx, rfl⟩ := r.exists_idAt (hmem _ ha)
    obtain ⟨y, hy, rfl⟩ := r.exists_idAt (hmem _ hb)
    rw [hf x hx, hf y hy]
    subst hr
    rcases hab with hab | hab
    · exact poolRunGraph_poStep_lt obs rsrc wkey hS hA hn hx hy hab
    · exact poolRunGraph_cau_lt obs rsrc wkey hS hA hn hx hy hab
  refine Acyclic.mono (fun a b h => ?_) (acyclic_plus_iff.mpr hrank)
  rcases h with h | h
  · exact transGen_mono (fun _ _ => .inl) h
  · exact .single (.inr h)

/-- **Along every interleaving, a thread's observable history is its observable events in the
graph of the run**, after those it started with. -/
theorem Reach.obsThread {p : Prog σ μ ε E C R (Access X V Md)} {po : POrc}
    {k₀ k : Cfg σ μ E C R} {l : List (Ev E (Access X V Md))} (h : Reach p po k₀ l k)
    (obs : E → Option O) (rsrc wkey : Md → Option K) {n : Nat} {j : Tid} (hj : j.enc < n) :
    (k.hist j).filterMap obs =
      (k₀.hist j).filterMap obs ++ (poolRunGraph obs rsrc wkey l n).obsThread j.enc := by
  rw [h.hist, List.filterMap_append, poolRunGraph_obsThread obs rsrc wkey l hj]

/-- **The graph width of a configuration**: one more than the largest code of its threads' ids,
so that every thread's code is a thread number of a graph over that many. -/
def Cfg.width (k : Cfg σ μ E C R) : Nat := (k.thr.map fun th => th.id.enc + 1).foldr max 0

theorem Cfg.lt_width {k : Cfg σ μ E C R} {th : Thr σ μ E C R} (h : th ∈ k.thr) :
    th.id.enc < k.width := by
  unfold Cfg.width
  have : ∀ (l : List (Thr σ μ E C R)), th ∈ l → th.id.enc < (l.map fun th => th.id.enc +
      1).foldr max 0 := by
    intro l hl
    induction l with
    | nil => cases hl
    | cons u l ih =>
      simp only [List.map_cons, List.foldr_cons]
      rcases List.mem_cons.mp hl with rfl | hl
      · omega
      · have := ih hl; omega
  exact this _ h

omit [DecidableEq X] in
/-- Every event of a reached run is of a thread that exists, whose code is less than the width. -/
theorem Reach.numLog_tags_lt {p : Prog σ μ ε E C R (Access X V Md)} {po : POrc}
    {k₀ k : Cfg σ μ E C R} {l : List (Ev E (Access X V Md))} (h : Reach p po k₀ l k) :
    ∀ q ∈ numLog l, q.1 < k.width := by
  intro q hq
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
  obtain ⟨th, hth⟩ := Cfg.has_iff.mp (h.tags_has e he)
  rw [numEv, ← Cfg.get_id hth]
  exact Cfg.lt_width (Cfg.get_mem hth)

omit [DecidableEq X] in
/-- Every event of a reached run's labelling belongs to a thread that exists. -/
theorem Reach.labelRun_tags_lt {p : Prog σ μ ε E C R (Access X V Md)} {po : POrc}
    {k₀ k : Cfg σ μ E C R} {l : List (Ev E (Access X V Md))} (h : Reach p po k₀ l k)
    (obs : E → Option O) : ∀ q ∈ labelRun (PoolEv.lab (Md := Md) (X := X) (V := V) obs) (numLog l),
      q.1 < k.width := by
  intro q hq
  obtain ⟨e, he, hq⟩ := List.mem_filterMap.mp hq
  obtain ⟨lb, -, rfl⟩ := Option.map_eq_some_iff.mp hq
  exact h.numLog_tags_lt e he

/-- **The graph of every run of the pool has acyclic program order**, the graph being over the codes
of the threads of the configuration reached (`Cfg.width`), from a configuration that agrees with
the empty log (`ShapeInv k₀ k₀ []`, as the start's does, `Cfg.init_shapeInv`) and whose pool
objects are sound (`Cfg.ObjsOk`, as the start's are, `Cfg.init_objsOk`): such a run logs every
arrival before the leaves of its slot (`Reach.slotsFirst`). -/
theorem Reach.poolRunGraph_po_acyclic {p : Prog σ μ ε E C R (Access X V Md)} {po : POrc}
    {k₀ k : Cfg σ μ E C R} {L : List (Ev E (Access X V Md))} (h : Reach p po k₀ L k)
    (h0 : ShapeInv k₀ k₀ ([] : List (Ev E (Access X V Md)))) (hO : k₀.ObjsOk)
    (obs : E → Option O) (rsrc wkey : Md → Option K) :
    Acyclic (poolRunGraph obs rsrc wkey L k.width).po :=
  FVM.Concurrency.poolRunGraph_po_acyclic obs rsrc wkey
    ((h.toPostUB (ε := ε) (u := .stop)).shape h0).2 (h.slotsFirst h0 hO) (h.labelRun_tags_lt obs)

/-- **So are program order and the causal edges together**, from the same starts. -/
theorem Reach.poolRunGraph_po_cau_acyclic {p : Prog σ μ ε E C R (Access X V Md)} {po : POrc}
    {k₀ k : Cfg σ μ E C R} {L : List (Ev E (Access X V Md))} (h : Reach p po k₀ L k)
    (h0 : ShapeInv k₀ k₀ ([] : List (Ev E (Access X V Md)))) (hO : k₀.ObjsOk)
    (obs : E → Option O) (rsrc wkey : Md → Option K) :
    Acyclic (Rel.union (poolRunGraph obs rsrc wkey L k.width).po
      (poolRunGraph obs rsrc wkey L k.width).cau) :=
  FVM.Concurrency.poolRunGraph_po_cau_acyclic obs rsrc wkey
    ((h.toPostUB (ε := ε) (u := .stop)).shape h0).2 (h.slotsFirst h0 hO) (h.labelRun_tags_lt obs)

/-- **The run's observable events are the graph's observable sequence along the run order**, the
graph being over the codes of the threads of the configuration reached: the threads' own events of
the run, in run order, through `obs`. -/
theorem Reach.obsSeq {p : Prog σ μ ε E C R (Access X V Md)} {po : POrc}
    {k₀ k : Cfg σ μ E C R} {l : List (Ev E (Access X V Md))} (h : Reach p po k₀ l k)
    (obs : E → Option O) (rsrc wkey : Md → Option K) :
    (poolRunGraph obs rsrc wkey l k.width).obsSeq (labelRun (PoolEv.lab obs) (numLog l)).ids =
      l.filterMap fun q => q.2.own?.bind obs := by
  refine (obsSeq_ids _ k.width (fun _ => none) (fun _ _ => False)
    (h.labelRun_tags_lt obs)).trans ?_
  rw [labelRun, List.filterMap_filterMap, numLog, List.filterMap_map]
  apply filterMap_congr_mem
  intro q _
  simp only [Function.comp_apply, numEv]
  rw [← PoolEv.lab_obs?]
  cases PoolEv.lab obs q.2 <;> rfl

end Pool

/-! ## The log of a logging memory along a pool run -/

section Log

variable {σ μ ε E C R M A : Type}

/-- The memory event of a pool event, if it is one. -/
def PoolEv.mem? : PoolEv E M → Option M
  | .mem a => some a
  | _ => none

/-- The memory events of a pool trace, in order. -/
def memEvents (l : List (Ev E M)) : List M := l.filterMap (·.2.mem?)

@[simp] theorem memEvents_append (l l' : List (Ev E M)) :
    memEvents (l ++ l') = memEvents l ++ memEvents l' := List.filterMap_append

/-- **A move's memory events are the hook's reading of the memory before and after it**, when the
hook reads nothing off an unchanged memory (a join, a wake-up, a detach and a barrier move change
no memory). -/
theorem MoveOk.memEvents {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} (hext : ∀ m, p.ext m m = []) (h : MoveOk p po k i l k') :
    memEvents l = p.ext k.mem k'.mem := by
  have hc := h.cases
  cases hc with
  | @step _ _ _ nx _ =>
    have hmap : ∀ (f : M → Ev E M), (∀ a, (f a).2.mem? = some a) → ∀ l : List M,
        Concurrency.memEvents (l.map f) = l := fun f hf l => by
      induction l with
      | nil => rfl
      | cons a l ih =>
        simp only [List.map_cons, Concurrency.memEvents, List.filterMap_cons, hf] at ih ⊢
        rw [ih]
    have hnone : ∀ l : List E, Concurrency.memEvents (tagEv (M := M) i l) = [] := fun l => by
      induction l with
      | nil => rfl
      | cons a l ih => exact ih
    rw [memEvents_append, memEvents_append, hnone, tagMem, tagAccs, hmap _ fun _ => rfl]
    have hevs : ∀ n, Concurrency.memEvents (nx.evs (E := E) (M := M) i n) = [] := by
      intro n; cases nx <;> rfl
    rw [hevs, List.nil_append, List.append_nil]
    rfl
  | join => exact (hext k.mem).symm
  | wake => exact (hext k.mem).symm
  | detach => rw [Cfg.detachT_mem, hext]; rfl
  | bar _ _ hb =>
    obtain ⟨pe, st, rfl, hpe, hm, -⟩ := Cfg.barMove_ok hb
    rw [hm, hext]
    cases pe <;> simp_all [PoolEv.isBarOrRdv, Concurrency.memEvents, PoolEv.mem?]

/-- **Over a logging memory, the pool's memory events are the log's growth**: with the logging
memory's `Logged.delta` as the hook, along any interleaving the log is the starting log followed
by the run's memory events, provided every step of the run only appends to the log (the log
part of the logging memory's rely, `Logged.instMemModel`'s `GRel`, which `Logged.run` keeps:
`Logged.log_prefix_of_run`). A step that rewrote the state through the lens could shrink the log
and drop events; the hypothesis excludes it. -/
theorem Reach.log_eq {p : Prog σ (Logged μ A) ε E C R A} {po : POrc}
    {k₀ k : Cfg σ (Logged μ A) E C R} {l : List (Ev E A)} (hp : p.ext = Logged.delta)
    (hg : ∀ {k₁ k₂ : Cfg σ (Logged μ A) E C R} {i : Tid} {l₁ l₂ : List (Ev E A)},
      Reach p po k₀ l₁ k₁ → MoveOk p po k₁ i l₂ k₂ → k₁.mem.log <+: k₂.mem.log)
    (h : Reach p po k₀ l k) : k.mem.log = k₀.mem.log ++ Concurrency.memEvents l := by
  induction h with
  | refl => simp [Concurrency.memEvents]
  | tail hr hs ih =>
    rw [memEvents_append, ← List.append_assoc, ← ih,
      hs.memEvents (fun m => by rw [hp]; exact Logged.delta_self m), hp]
    exact Logged.log_eq_append_delta (hg hr hs)

end Log

end FVM.Concurrency
