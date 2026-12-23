import FVM.Libraries.Concurrency.Graph.DropKind

/-!
# Execution graphs: labels, events, graphs and their relations

The shared definitions of the graphs (docs: graphs and models, "Events and graphs"). Generic in
the language: the access modes `Md`, locations `X`, values `V` and observable payloads `O` are
the language's.

* `Lab Md X V O`: what an event does. A read, a write, an update (one event that reads `vr` and
  writes `vw`: a successful read-modify-write), a fence, an observable event (the payload of a
  trace event of a thread), the `spawn` of a thread, the `join` of one, a failed join, the
  `detach` of a thread (giving up the right to join it), a thread's arrival at a phase of a
  barrier, its leave of the phase once complete, and its drop from the barrier's members. A spawn,
  an arrival and a drop carry a kind (`DropKind`): a synchronising one orders as its kind does, an
  unsynchronised one orders nothing; a spawn and an arrival are synchronising unless the language
  says otherwise. What else an event is lives in its mode: whether an access is an instruction
  set's implicit one (an instruction fetch, say), and which system event a fence label is (a cache
  or TLB maintenance operation, an exception's entry or return), so the label type stays the same
  for every language (docs: graphs and models, "Events of an instruction set").
* `Eid`: an event is named by its thread and its index among that thread's events **in the graph**.
  For a graph read off a run these are the thread's labelled events: an event with no label takes
  no index, so `Eid.idx` is the index in the thread's labelled events, not in all of its events.
  Both indices survive re-interleaving, since each counts in one thread's events only.
* `Graph`: per-thread label lists (thread `t`'s events in program order), reads-from as a function
  (`rf r = some w`: `r` reads from `w`; `none`: no source write, which the model reads as it
  chooses) and coherence `co` as a relation. A graph given by lists of pairs takes its reads-from
  from its `(read, write)` pairs (`Graph.rfOf`).
* **Program order** `po` is the transitive closure of `poStep`: the order within a thread (`sb`),
  the **thread-creation edges** (`spawnE`: a synchronising `spawn u` precedes every event of `u`),
  the **join edges** (`joinE`: every event of `u` precedes a `join u`) and the **spawn-join edges**
  (`sjE`: a synchronising `spawn u` precedes a `join u`). The last are not implied by the others
  when `u` has no event in the graph (no memory access, no observable event): `u` still starts
  after its spawn and ends before its join, so without `sjE` a write before `spawn u` would be
  unordered with a read after `join u` in a third thread. A failed join is not a `join`: one
  attempted before `u` was created (`early u`) precedes the synchronising creation (`badE`), one
  attempted after `u` was joined or detached (`rejoin u`) follows that join, so that a graph in
  which the join would have succeeded (the creation or the first join after it) is not consistent
  with the failure. These edges are program order, so a model's happens-before sees them too: they
  go into or out of a failed join, a fault of its thread, undefined behaviour unless the language
  gives it another kind. **The barrier edges** (`barE`): every synchronising arrival at a phase of
  a barrier precedes every leave of that phase, the many-to-many form of `sjE`. A member that
  leaves the barrier's members for good (a drop) counts toward the expected number from the phase
  its drop is logged at on: the phase it drops in, or the next one if it arrived in that phase; a
  synchronising drop is then an arrival at the first of these phases it counts in, and precedes its
  leaves as an arrival does. A phase whose count an arrival named counts no member gone, so no drop
  precedes its leaves, and a drop logged at it first counts at the next phase whose count was not
  named: each leave carries which drops it follows (`Lab.leave`'s `d`), so the edge reads only its
  two labels.
  These edges are program order, so every model
  that orders by `po` sees a barrier: under SC, a read after a leave sees every write to its
  location made before an arrival at the phase: it reads from that write or from a later one in
  coherence (`Model.Barrier`; docs: graphs and models, "Program order across threads"). **An event
  that orders nothing**, an unsynchronised spawn (an asynchronous agent, whose events the
  spawner's earlier ones need not precede), arrival or drop, and a detach, has no edge of its own:
  it is ordered as every event of its thread is, within the thread, after the thread's
  synchronising creation and before a join of it. Each edge is read off the names and
  labels of its two events (`Lab.poEdge`), which defines `poStep`; proofs take it apart by kind
  through `poStep_iff_union`. Possibly infinite graphs and the models' static relations read the
  same description.
* **The causal edges** (`Lab.cauEdge`, `Graph.cau`): the orders every run puts on the events that
  order nothing, which carry no visibility (docs: graphs and models, "The causal order"). An
  unsynchronised `spawn u` precedes `u`'s events and a `join u`, an `early u` an unsynchronised
  `spawn u`, a spawn of `u` a `detach u`, a `detach u` a `rejoin u`, an unsynchronised arrival the
  leaves of its phase, and an unsynchronised drop those of the first phase it counts in, as a
  synchronising one's barrier edge. They are not program order: no happens-before and no closed
  prefix reads them, and a model reads them only through the causal axiom (`Cat.causalAx`), over
  `po ∪ rf ∪ cau` (`porfc`, `porfcStep`). A graph with no event that orders only causally
  (`Lab.isCausal`) has none (`cau_eq_empty_of`).
* `Wf`: structural well-formedness of reads-from and coherence; values are checked apart
  (`ValOk`), so a model may read a sourceless read as it chooses. `SyncWf`: well-formed `spawn` and
  `join`, and acyclic program order, which `Wf` does not ask; of barriers it asks nothing else.
* **Initial state.** A graph has no initial-value function; a read of an initial value gets it in
  one of two ways (docs: graphs and models, "The initial state"). Thread `0` may be an
  initialising thread, which writes the initial values before it spawns any thread, so that its
  writes precede in program order the events of every thread it spawns: the read reads from one
  of them, which carries whatever mode the language gives initial writes (atomic, release). Or no
  thread writes them, and the read has no source write (`Model.Init`). `InitFirst` is a stronger
  form of the first, in which every event of thread `0` precedes every other thread's, as a
  single `spawn`, at its end, of a thread every other thread descends from gives (`InitThread`
  adds a check of thread `0`'s labels); a closed prefix that keeps an event of another thread
  then keeps thread `0` whole (`InitFirst.whole`, in `Graph.Prefix`), so it keeps every initial
  write.
* `IsLin G r l`: `l` lists every event of `G` once, in an order extending `r`; `obsSeq G l`: the
  observable payloads along it; `obsThread G t`: along thread `t`.
-/

namespace FVM.Concurrency

/-- What an event does. `Md`: the access mode (an ordering, a scope), instance data. -/
inductive Lab (Md X V O : Type) where
  /-- a read of `v` at `x` -/
  | rd (m : Md) (x : X) (v : V)
  /-- a write of `v` at `x` -/
  | wr (m : Md) (x : X) (v : V)
  /-- a read-modify-write at `x`, one event that reads `vr` and writes `vw` -/
  | upd (m : Md) (x : X) (vr vw : V)
  /-- a fence: no location, an ordering by its mode; also an event of an instruction set that
  accesses no memory (a cache or TLB maintenance operation, an exception's entry or return), which
  its mode names -/
  | fence (m : Md)
  /-- an event the outside world sees, with its payload; no memory effect -/
  | obs (o : O)
  /-- the creation of thread `t`; of kind `sync`, it precedes every event of `t` and every `join t`
  (`Graph.spawnE`, `Graph.sjE`); of kind `unsync`, the creation of an asynchronous agent, it has no
  edge of its own, and is ordered as every event of its thread is (`Graph.sb`, `Graph.joinE`) -/
  | spawn (t : Nat) (k : DropKind := .sync)
  /-- waiting for thread `t` to finish, which orders every event of `t` before it -/
  | join (t : Nat)
  /-- a join of thread `t` attempted before `t` was created, a failed join: it orders itself
  before a synchronising creation of `t` (`Graph.badE`) and after none of `t`'s events -/
  | early (t : Nat)
  /-- a join of thread `t` attempted after `t` was joined or detached, a failed join: a join of `t`
  is ordered before it (`Graph.badE`), a detach is not -/
  | rejoin (t : Nat)
  /-- the thread gives up the right to join thread `t`: `t`'s end is then nobody's to join. It
  has no edge of its own, and is ordered as every event of its thread is -/
  | detach (t : Nat)
  /-- the arrival of the thread at phase `n` of barrier `b`; of kind `sync`, it precedes every
  leave of that phase (`Graph.barE`); of kind `unsync`, it only stops the phase waiting for the
  thread: no barrier edge leaves it, and it is ordered as every event of its thread is -/
  | arrive (b n : Nat) (k : DropKind := .sync)
  /-- the thread leaves phase `n` of barrier `b`, once complete: every synchronising arrival of that
  phase precedes it (`Graph.barE`); `d` says which synchronising drops precede it: with `some k`,
  those logged at a phase from `k` to `n`, which first counted as arrived at `n`; with `none`, none,
  the phase's count having been named by an arrival and counting no member gone -/
  | leave (b n : Nat) (d : Option Nat)
  /-- the thread leaves the members of barrier `b` for good, logged at phase `n`, the first phase
  it may count in (it counts toward the expected number from `n` on); of kind `sync`, it precedes
  every leave of the first phase it counts in, as an arrival does: a leave of phase `m` with
  `d = some k`, `k ≤ n ≤ m` (`Graph.barE`); of kind
  `unsync`, no barrier edge leaves it, but it precedes its thread's later events and every `join`
  of its thread (`Graph.sb`, `Graph.joinE`) -/
  | drop (b n : Nat) (k : DropKind)
  deriving DecidableEq, Repr

namespace Lab
variable {Md X V O : Type}

/-- the location accessed, if any -/
def loc? : Lab Md X V O → Option X
  | rd _ x _ | wr _ x _ | upd _ x _ _ => some x
  | _ => none

/-- the access mode, if any -/
def mode? : Lab Md X V O → Option Md
  | rd m _ _ | wr m _ _ | upd m _ _ _ | fence m => some m
  | _ => none

/-- reads: plain reads and updates -/
def isR : Lab Md X V O → Bool
  | rd .. | upd .. => true
  | _ => false

/-- writes: plain writes and updates -/
def isW : Lab Md X V O → Bool
  | wr .. | upd .. => true
  | _ => false

/-- the value read, if any -/
def rval? : Lab Md X V O → Option V
  | rd _ _ v | upd _ _ v _ => some v
  | _ => none

/-- the value written, if any -/
def wval? : Lab Md X V O → Option V
  | wr _ _ v | upd _ _ _ v => some v
  | _ => none

/-- the observable payload, if any -/
def obs? : Lab Md X V O → Option O
  | obs o => some o
  | _ => none

/-- the thread a synchronising spawn creates, if any: the one a creation edge leads to -/
def spawned? : Lab Md X V O → Option Nat
  | spawn t .sync => some t
  | _ => none

/-- the thread joined, if any -/
def joined? : Lab Md X V O → Option Nat
  | join t => some t
  | _ => none

theorem spawned?_eq_some {l : Lab Md X V O} {u : Nat} : l.spawned? = some u ↔ l = .spawn u := by
  constructor
  · intro h; unfold spawned? at h; split at h <;> simp_all
  · rintro rfl; rfl

theorem joined?_eq_some {l : Lab Md X V O} {u : Nat} : l.joined? = some u ↔ l = .join u := by
  cases l <;> simp [joined?]

/-- whether the label orders threads, an edge of its own entering or leaving it: a synchronising
creation, a join, a failed join, a synchronising arrival, a leave, a synchronising drop. A label
of kind `unsync` and a detach order nothing. -/
def syncs : Lab Md X V O → Bool
  | spawn _ .sync | join _ | early _ | rejoin _ | arrive _ _ .sync | leave _ _ _ | drop _ _ .sync =>
    true
  | _ => false

/-- whether two labels are the ends of a spawn-join edge (`Graph.sjE`): a synchronising `spawn u`
and a `join u` -/
def sjEdge : Lab Md X V O → Lab Md X V O → Bool
  | spawn u .sync, join u' => u == u'
  | _, _ => false

theorem sjEdge_iff {la lb : Lab Md X V O} :
    la.sjEdge lb = true ↔ ∃ u, la = .spawn u ∧ lb = .join u := by
  constructor
  · intro h; unfold sjEdge at h; split at h <;> simp_all
  · rintro ⟨u, rfl, rfl⟩; simp [sjEdge]

/-- whether two labels are the ends of a failed-join edge (`Graph.badE`): a join of `u` attempted
before `u`'s creation and that creation, when it synchronises, or a join of `u` and a join of `u`
attempted after it -/
def badEdge : Lab Md X V O → Lab Md X V O → Bool
  | early u, spawn u' .sync => u == u'
  | join u, rejoin u' => u == u'
  | _, _ => false

theorem badEdge_iff {la lb : Lab Md X V O} : la.badEdge lb = true ↔
    (∃ u, la = .early u ∧ lb = .spawn u) ∨ ∃ u, la = .join u ∧ lb = .rejoin u := by
  constructor
  · intro h; unfold badEdge at h; split at h <;> simp_all
  · rintro (⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩) <;> simp [badEdge]

/-- whether two labels are the ends of a barrier edge (`Graph.barE`): a synchronising arrival at a
phase and a leave of that phase; or a synchronising drop logged at phase `n` and a leave of a phase
`m` that follows the drops logged from phase `k` on (`d = some k`), `k ≤ n ≤ m`: `m` is the first
phase the drop counts in -/
def barEdge : Lab Md X V O → Lab Md X V O → Bool
  | arrive b n .sync, leave b' n' _ => b == b' && n == n'
  | drop b n .sync, leave b' m (some k) => b == b' && decide (k ≤ n) && decide (n ≤ m)
  | _, _ => false

theorem barEdge_iff {la lb : Lab Md X V O} : la.barEdge lb = true ↔
    ∃ b n, (la = .arrive b n ∧ ∃ d, lb = .leave b n d) ∨
      (la = .drop b n .sync ∧ ∃ m k, lb = .leave b m (some k) ∧ k ≤ n ∧ n ≤ m) := by
  constructor
  · intro h; unfold barEdge at h; split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h; exact ⟨_, _, .inl ⟨rfl, _, rfl⟩⟩
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, hk⟩, hm⟩ := h; exact ⟨_, _, .inr ⟨rfl, _, _, rfl, hk, hm⟩⟩
    · cases h
  · rintro ⟨b, n, ⟨rfl, d, rfl⟩ | ⟨rfl, m, k, rfl, hk, hm⟩⟩ <;> simp [barEdge, *]

/-- **At a barrier no arrival of which names a count**, where every leave of phase `n` follows the
drops logged at `n` (`Bar.CountFree`, `Bar.dropsFrom_of_countFree`), a synchronising drop logged at
`n` precedes every leave of `n`. Provisional. -/
@[simp] theorem barEdge_drop_leave_self (b n : Nat) :
    (drop b n .sync : Lab Md X V O).barEdge (leave b n (some n)) = true := by
  simp [barEdge]

/-- A read accesses a location. -/
theorem loc?_isSome_of_isR {l : Lab Md X V O} (h : l.isR = true) : l.loc?.isSome := by
  cases l <;> simp_all [isR, loc?]

end Lab

/-- An event name: thread `tid`, position `idx` among that thread's events in the graph, in
program order. -/
structure Eid where
  /-- the thread of the event -/
  tid : Nat
  /-- the position of the event among its thread's events, from `0` -/
  idx : Nat
  deriving DecidableEq, Repr

namespace Lab
variable {Md X V O : Type}

/-- **The immediate program-order edge** from the event `a`, labelled `la`, to the event `b`,
labelled `lb`, read off their names and labels alone: `a` comes earlier in `b`'s thread; `a` creates
`b`'s thread and synchronises; `b` joins `a`'s thread; `a` creates, synchronising, the thread `b`
joins; a failed-join edge, from an `early u` to a synchronising `spawn u` or from a `join u` to a
`rejoin u` (`badEdge`); or a barrier edge, from a synchronising arrival at a phase or a
synchronising drop to a leave of the first phase it counts in (`barEdge`). A label of kind `unsync` and a
detach have the first edges only. The one description of the edges: a finite graph's
(`Graph.poStep`, by kind
`Graph.sb`, …, `Graph.barE` through `Graph.poStep_iff_union`), a possibly infinite graph's
(`IG.porfStep`) and the models' static relation (`RE.poStepB`) are its edges. -/
def poEdge (a : Eid) (la : Lab Md X V O) (b : Eid) (lb : Lab Md X V O) : Prop :=
  (a.tid = b.tid ∧ a.idx < b.idx) ∨ la = .spawn b.tid ∨ lb = .join a.tid ∨
    (∃ u, la = .spawn u ∧ lb = .join u) ∨
      (∃ u, la = .early u ∧ lb = .spawn u) ∨ (∃ u, la = .join u ∧ lb = .rejoin u) ∨
        ∃ β n, (la = .arrive β n ∧ ∃ d, lb = .leave β n d) ∨
          (la = .drop β n .sync ∧ ∃ m k, lb = .leave β m (some k) ∧ k ≤ n ∧ n ≤ m)

/-- The edge is decided on names and labels, with no equality test on modes, locations, values or
payloads. -/
instance (a : Eid) (la : Lab Md X V O) (b : Eid) (lb : Lab Md X V O) :
    Decidable (poEdge a la b lb) :=
  decidable_of_iff
    ((decide (a.tid = b.tid ∧ a.idx < b.idx) || decide (la.spawned? = some b.tid) ||
      decide (lb.joined? = some a.tid) || la.sjEdge lb || la.badEdge lb || la.barEdge lb) = true)
    (by simp only [poEdge, Bool.or_eq_true, decide_eq_true_eq, spawned?_eq_some, joined?_eq_some,
      sjEdge_iff, badEdge_iff, barEdge_iff, or_assoc])

/-- **The causal edge** from an event labelled `la` to the event `b`, labelled `lb`, read off their
labels and `b`'s thread: an order every run puts on the two events that carries no visibility. An
unsynchronised `spawn u` precedes every event of `u` and every `join u`; a join of `u` attempted
before `u` was created precedes an unsynchronised creation of `u`; a `spawn u` of either kind
precedes every `detach u`; a `detach u` precedes every failed join or detach that found `u` detached
(`rejoin u`); an unsynchronised arrival at a phase precedes every leave of that phase, and an
unsynchronised drop every leave of the first phase it counts in (a leave of phase `m` with
`d = some k`, `k ≤ n ≤ m`, as for `barEdge`). The synchronising forms of the first, second, third
and last edges are program order (`poEdge`); these are their unsynchronised counterparts, and the
two edges of a detach, which no synchronising edge gives. The earlier event's name is not read; it
is an argument so that the edge has `poEdge`'s shape. A graph's causal edges are `Graph.cau`; the
models' static relation is `RE.cau`. -/
def cauEdge (_a : Eid) (la : Lab Md X V O) (b : Eid) (lb : Lab Md X V O) : Prop :=
  (∃ u, la = .spawn u .unsync ∧ b.tid = u) ∨ (∃ u, la = .spawn u .unsync ∧ lb = .join u) ∨
    (∃ u, la = .early u ∧ lb = .spawn u .unsync) ∨ (∃ u k, la = .spawn u k ∧ lb = .detach u) ∨
      (∃ u, la = .detach u ∧ lb = .rejoin u) ∨
        ∃ β n, (la = .arrive β n .unsync ∧ ∃ d, lb = .leave β n d) ∨
          (la = .drop β n .unsync ∧ ∃ m k, lb = .leave β m (some k) ∧ k ≤ n ∧ n ≤ m)

/-- the causal edge, decided on the later event's thread `t` and the two labels -/
def cauEdgeB : Lab Md X V O → Nat → Lab Md X V O → Bool
  | spawn u .unsync, t, join u' | spawn u .unsync, t, detach u' => t == u || u' == u
  | spawn u .unsync, t, _ => t == u
  | spawn u .sync, _, detach u' => u' == u
  | early u, _, spawn u' .unsync => u' == u
  | detach u, _, rejoin u' => u' == u
  | arrive β n .unsync, _, leave β' n' _ => β == β' && n == n'
  | drop β n .unsync, _, leave β' m (some k) => β == β' && decide (k ≤ n) && decide (n ≤ m)
  | _, _, _ => false

theorem cauEdgeB_iff {a b : Eid} {la lb : Lab Md X V O} :
    cauEdgeB la b.tid lb = true ↔ cauEdge a la b lb := by
  unfold cauEdge
  cases la with
  | spawn u k => cases k <;> cases lb <;> simp [cauEdgeB]
  | early u => cases lb with
    | spawn u' k => cases k <;> simp [cauEdgeB]
    | _ => simp [cauEdgeB]
  | detach u => cases lb <;> simp [cauEdgeB]
  | arrive β n k => cases k <;> cases lb <;> simp [cauEdgeB]
  | drop β n k =>
    cases k <;> cases lb <;> simp [cauEdgeB]
    case unsync.leave β' m d =>
      cases d with
      | none => simp
      | some k =>
        simp
        constructor
        · rintro ⟨⟨rfl, hk⟩, hm⟩; exact ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl, rfl⟩, hk, hm⟩
        · rintro ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl, rfl⟩, hk, hm⟩; exact ⟨⟨rfl, hk⟩, hm⟩
  | _ => simp [cauEdgeB]

/-- The causal edge is decided on names and labels, with no equality test on modes, locations,
values or payloads. -/
instance (a : Eid) (la : Lab Md X V O) (b : Eid) (lb : Lab Md X V O) :
    Decidable (cauEdge a la b lb) :=
  decidable_of_iff _ cauEdgeB_iff

/-- whether the label orders only causally: an unsynchronised spawn, arrival or drop, or a detach.
Every causal edge has an end of this kind (`cauEdge_isCausal`), so a graph with none has no causal
edge (`Graph.cau_eq_empty_of`). -/
def isCausal : Lab Md X V O → Bool
  | spawn _ .unsync | arrive _ _ .unsync | drop _ _ .unsync | detach _ => true
  | _ => false

/-- whether a causal edge may leave the label: a spawn of either kind, a join attempted before its
thread was created, a detach, an unsynchronised arrival or drop (`cauEdge_cauSrc`) -/
def cauSrc : Lab Md X V O → Bool
  | spawn _ _ | early _ | detach _ | arrive _ _ .unsync | drop _ _ .unsync => true
  | _ => false

/-- **Every causal edge has an end that orders only causally.** -/
theorem cauEdge_isCausal {a b : Eid} {la lb : Lab Md X V O} (h : cauEdge a la b lb) :
    la.isCausal = true ∨ lb.isCausal = true := by
  rcases h with ⟨u, rfl, -⟩ | ⟨u, rfl, -⟩ | ⟨u, -, rfl⟩ | ⟨u, k, -, rfl⟩ | ⟨u, rfl, -⟩ |
    ⟨β, n, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ <;> simp [isCausal]

/-- **A causal edge leaves a label that may start one.** -/
theorem cauEdge_cauSrc {a b : Eid} {la lb : Lab Md X V O} (h : cauEdge a la b lb) :
    la.cauSrc = true := by
  rcases h with ⟨u, rfl, -⟩ | ⟨u, rfl, -⟩ | ⟨u, rfl, -⟩ | ⟨u, k, rfl, -⟩ | ⟨u, rfl, -⟩ |
    ⟨β, n, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ <;> simp [cauSrc]

end Lab

/-- A finite execution graph. Thread `t`'s events are `thr[t]` in program order. -/
structure Graph (Md X V O : Type) where
  /-- the labels of each thread's events, thread by thread, each in program order -/
  thr : List (List (Lab Md X V O))
  /-- `rf r = some w`: `r` reads from `w`; `none`: `r` has no source write -/
  rf : Eid → Option Eid
  /-- coherence: per location, a strict total order on the writes (`Wf`) -/
  co : Eid → Eid → Prop

/-! ## Relations -/

/-- relations on events -/
abbrev Rel := Eid → Eid → Prop

namespace Rel
/-- the pairs in `r` or in `s` -/
def union (r s : Rel) : Rel := fun a b => r a b ∨ s a b
/-- the pairs in both `r` and `s` -/
def inter (r s : Rel) : Rel := fun a b => r a b ∧ s a b
/-- composition: a step of `r`, then a step of `s` -/
def seq (r s : Rel) : Rel := fun a c => ∃ b, r a b ∧ s b c
/-- the converse: `r` read backwards -/
def inv (r : Rel) : Rel := fun a b => r b a
/-- the transitive closure: one or more steps of `r` -/
def plus (r : Rel) : Rel := Relation.TransGen r
/-- inclusion -/
def Sub (r s : Rel) : Prop := ∀ a b, r a b → s a b
end Rel

/-- `r` has no cycle. -/
def Acyclic (r : Rel) : Prop := ∀ a, ¬ Relation.TransGen r a a

/-- `r` relates no event to itself. -/
def Irrefl (r : Rel) : Prop := ∀ a, ¬ r a a

theorem transGen_mono {r s : Rel} (h : Rel.Sub r s) {a b : Eid} (hab : Relation.TransGen r a b) :
    Relation.TransGen s a b := by
  induction hab with
  | single h1 => exact .single (h _ _ h1)
  | tail _ h2 ih => exact .tail ih (h _ _ h2)

theorem transGen_flatten {r : Rel} {a b : Eid}
    (h : Relation.TransGen (Relation.TransGen r) a b) : Relation.TransGen r a b := by
  induction h with
  | single h1 => exact h1
  | tail _ h2 ih => exact ih.trans h2

theorem Acyclic.mono {r s : Rel} (h : Rel.Sub r s) (hs : Acyclic s) : Acyclic r :=
  fun a hr => hs a (transGen_mono h hr)

/-- A relation is acyclic iff its transitive closure is. -/
theorem acyclic_plus_iff {r : Rel} : Acyclic (Rel.plus r) ↔ Acyclic r :=
  ⟨Acyclic.mono fun _ _ => .single, fun h a ha => h a (transGen_flatten ha)⟩

/-- An acyclic relation is irreflexive. -/
theorem Acyclic.irrefl {r : Rel} (h : Acyclic r) : Irrefl r := fun a ha => h a (.single ha)

/-- Acyclicity from a rank that every edge increases (how a litmus check proves consistency). -/
theorem acyclic_of_rank {r : Rel} (f : Eid → Nat) (h : ∀ a b, r a b → f a < f b) : Acyclic r := by
  have : ∀ a b, Relation.TransGen r a b → f a < f b := by
    intro a b hab
    induction hab with
    | single h1 => exact h _ _ h1
    | tail _ h2 ih => exact Nat.lt_trans ih (h _ _ h2)
  exact fun a ha => Nat.lt_irrefl _ (this a a ha)

namespace Graph
variable {Md X V O : Type} (G : Graph Md X V O)

/-- the label of an event, `none` when absent -/
def lab (e : Eid) : Option (Lab Md X V O) := G.thr[e.tid]?.bind (·[e.idx]?)

/-- the number of events of thread `t` -/
def len (t : Nat) : Nat := (G.thr[t]?.map List.length).getD 0

/-- `e` is an event of the graph -/
def mem (e : Eid) : Prop := (G.lab e).isSome = true

/-- an event of the graph whose label satisfies `p` -/
def has (p : Lab Md X V O → Bool) (e : Eid) : Prop := ∃ l, G.lab e = some l ∧ p l = true

/-- `e` is an event of the graph that reads: a read or a read-modify-write -/
def isR (e : Eid) : Prop := G.has Lab.isR e
/-- `e` is an event of the graph that writes: a write or a read-modify-write -/
def isW (e : Eid) : Prop := G.has Lab.isW e

/-- the location `e` accesses, `none` when it is absent or accesses none -/
def loc? (e : Eid) : Option X := (G.lab e).bind Lab.loc?

/-- `a` and `b` access one location -/
def sameLoc (a b : Eid) : Prop := ∃ x, G.loc? a = some x ∧ G.loc? b = some x

/-- the order within a thread: same thread, earlier index, both present -/
def sb : Rel := fun a b => a.tid = b.tid ∧ a.idx < b.idx ∧ G.mem b

/-- thread creation: a synchronising `spawn u` precedes every event of `u` -/
def spawnE : Rel := fun a b => G.lab a = some (.spawn b.tid) ∧ G.mem b

/-- join: every event of `u` precedes a `join u` -/
def joinE : Rel := fun a b => G.lab b = some (.join a.tid) ∧ G.mem a

/-- spawn and join: a synchronising `spawn u` precedes a `join u`, even when `u` has no event in
the graph -/
def sjE : Rel := fun a b => ∃ u, G.lab a = some (.spawn u) ∧ G.lab b = some (.join u)

/-- the failed-join edges: a join of `u` attempted before `u` was created precedes a synchronising
creation of `u`; a join of `u` precedes a join of `u` attempted after it -/
def badE : Rel := fun a b =>
  (∃ u, G.lab a = some (.early u) ∧ G.lab b = some (.spawn u)) ∨
    ∃ u, G.lab a = some (.join u) ∧ G.lab b = some (.rejoin u)

/-- the barrier edges: every synchronising arrival at a phase of a barrier precedes every leave of
that phase; every synchronising drop logged at phase `n` precedes every leave of the first phase it
counts in, a phase `m ≥ n` whose leaves follow the drops logged from a phase `k ≤ n` on -/
def barE : Rel := fun a c => ∃ b n,
  (G.lab a = some (.arrive b n) ∧ ∃ d, G.lab c = some (.leave b n d)) ∨
    (G.lab a = some (.drop b n .sync) ∧
      ∃ m k, G.lab c = some (.leave b m (some k)) ∧ k ≤ n ∧ n ≤ m)

/-- the immediate program-order edges: between two events of the graph, the edges of
`Lab.poEdge` read off their labels; by kind, the order within a thread, creation, join, spawn to
join, the failed-join edges and the barrier edges (`poStep_iff_union`) -/
def poStep : Rel := fun a b =>
  ∃ la lb, G.lab a = some la ∧ G.lab b = some lb ∧ Lab.poEdge a la b lb

/-- **program order**, its cross-thread edges included (`poStep`) -/
def po : Rel := Rel.plus G.poStep

/-- reads-from as a relation: `rfE w r` -/
def rfE : Rel := fun w r => G.rf r = some w

/-- from-reads, for reads with a source: `r` reads from a write `co`-before `w` -/
def fr : Rel := fun r w => r ≠ w ∧ ∃ w0, G.rf r = some w0 ∧ G.co w0 w

/-- `po ∪ rf`, the relation porf-acyclic models keep acyclic -/
def porf : Rel := Rel.union G.po G.rfE

/-- the immediate edges of `po ∪ rf`; same cycles as `porf` (`acyclic_porf_iff`) -/
def porfStep : Rel := Rel.union G.poStep G.rfE

/-- **The causal edges** between two events of the graph, read off their names and labels
(`Lab.cauEdge`): orders every run puts on them that carry no visibility. They are not program
order, so no happens-before contains them; a model keeps them acyclic together with program order
and reads-from (`Cat.causalAx`). -/
def cau : Rel := fun a b =>
  ∃ la lb, G.lab a = some la ∧ G.lab b = some lb ∧ Lab.cauEdge a la b lb

/-- **`po ∪ rf ∪ cau`**: program order, reads-from and the causal edges -/
def porfc : Rel := Rel.union G.porf G.cau

/-- the immediate edges of `po ∪ rf ∪ cau`; same cycles as `porfc` (`acyclic_porfc_iff`) -/
def porfcStep : Rel := Rel.union G.porfStep G.cau

/-- Structural well-formedness. Values are checked by `ValOk` (or by the model). -/
structure Wf : Prop where
  /-- only a read has a source, and its source is a write to its location -/
  rf_dom : ∀ r w, G.rf r = some w → G.isR r ∧ G.isW w ∧ G.sameLoc r w
  /-- coherence orders writes to one location only -/
  co_dom : ∀ a b, G.co a b → G.isW a ∧ G.isW b ∧ G.sameLoc a b
  /-- coherence is irreflexive -/
  co_irrefl : ∀ a, ¬ G.co a a
  /-- coherence is transitive -/
  co_trans : ∀ a b c, G.co a b → G.co b c → G.co a c
  /-- coherence orders any two writes to one location -/
  co_total : ∀ a b, G.isW a → G.isW b → G.sameLoc a b → a ≠ b → G.co a b ∨ G.co b a

/-- Values: a read with a source returns the written value. A sourceless read is the model's:
the graph has no initial-value function, and an initial value is read from a write of thread `0`
or by a read with no source write. -/
def ValOk : Prop :=
  ∀ r w, G.rf r = some w → (G.lab r).bind Lab.rval? = (G.lab w).bind Lab.wval?

/-- **Thread `0` comes first**: each of its events precedes in program order every event of
another thread. -/
def InitFirst : Prop := ∀ a b, G.mem a → G.mem b → a.tid = 0 → b.tid ≠ 0 → G.po a b

/-- **Thread `0` is an initialising thread that comes first** (`InitFirst`), and each of its labels
passes `ok` (the language's: an initial write in its initialising mode, or the spawn of the first
thread). -/
def InitThread (ok : Lab Md X V O → Prop) : Prop :=
  (∀ i l, G.lab ⟨0, i⟩ = some l → ok l) ∧ G.InitFirst

/-- **Well-formed thread creation, joins and barriers**: a thread other than `0` that has an event
is spawned; no thread is spawned twice, and thread `0` never is; a joined thread was spawned, and
is joined once; and program order has no cycle, so no thread is spawned by itself or by a
synchronising spawn of a thread it created, none joins itself, and no barrier phase is left before
one of its arrivals in a way that closes a cycle. A spawn counts whatever its kind.

Of a barrier's phases it asks nothing but that acyclicity, since a pool's runs have threads that
arrive and leave in other ways than once each: a thread that signals a phase without waiting may
arrive at that phase several times, each arrival counting; a thread that waits for a phase without
arriving leaves a phase it never arrived at; and a thread may wait for one phase twice, leaving it
twice. The graph's labels do not record whether an arrival waits, so no clause bounding a thread's
arrivals and leaves of one phase holds of every run. Some clauses do hold of every run: a thread
arrives at no phase it has left (a rendezvous's meeting, labelled as a phase, may have a lower
number than one the thread left), and drops at most once, arriving nowhere after; no
model here needs them, so `SyncWf` does not ask them.

`Wf` and `InitFirst` do not imply it (a thread whose first event is a join of a spawned
thread passes `InitFirst` without being spawned). A pool's runs are meant to have it, since a pool
gives each child a fresh id once and faults on a join of a thread that does not exist, of itself,
or of a thread joined already; the library does not prove it, and a model that needs it assumes
it. It asks nothing of detaches, as nothing of failed joins. It survives closed prefixes
(`SyncWf.restrict`). -/
structure SyncWf : Prop where
  /-- a thread other than `0` with an event is spawned -/
  spawned : ∀ b, G.mem b → b.tid ≠ 0 → ∃ a k, G.lab a = some (.spawn b.tid k)
  /-- no thread is spawned twice -/
  spawn_once : ∀ a b u k k', G.lab a = some (.spawn u k) → G.lab b = some (.spawn u k') → a = b
  /-- thread `0` is never spawned -/
  spawn_ne_zero : ∀ a k, G.lab a ≠ some (.spawn 0 k)
  /-- a joined thread was spawned -/
  join_spawned : ∀ b u, G.lab b = some (.join u) → ∃ a k, G.lab a = some (.spawn u k)
  /-- no thread is joined twice -/
  join_once : ∀ a b u, G.lab a = some (.join u) → G.lab b = some (.join u) → a = b
  /-- program order, with spawns, joins and barriers, has no cycle -/
  po_acyclic : Acyclic G.po

/-- every event, thread by thread -/
def events : List Eid :=
  (List.range G.thr.length).flatMap fun t => (List.range (G.len t)).map fun i => ⟨t, i⟩

/-! ## Linearizations and the observable projection -/

/-- `a` occurs before `b` in `l` -/
def Before (l : List Eid) (a b : Eid) : Prop :=
  ∃ i j : Nat, i < j ∧ l[i]? = some a ∧ l[j]? = some b

/-- `l` lists every event of `G` exactly once, in an order extending `r`. -/
structure IsLin (r : Rel) (l : List Eid) : Prop where
  /-- no event is listed twice -/
  nodup : l.Nodup
  /-- the listed events are the graph's -/
  mem_iff : ∀ e, e ∈ l ↔ G.mem e
  /-- the order of the list extends `r` -/
  ext : ∀ a b, r a b → Before l a b

/-- the observable payloads along an order of events -/
def obsSeq (l : List Eid) : List O := l.filterMap fun e => (G.lab e).bind Lab.obs?

/-- the observable payloads of thread `t`, in program order -/
def obsThread (t : Nat) : List O := (G.thr[t]?.getD []).filterMap Lab.obs?

/-! ## Basic facts -/

variable {G}

theorem len_eq (t : Nat) : G.len t = (G.thr[t]?.getD []).length := by
  unfold len; cases G.thr[t]? <;> rfl

theorem lab_isSome_iff (e : Eid) : (G.lab e).isSome = true ↔ e.idx < G.len e.tid := by
  rw [len_eq]; unfold lab
  cases h : G.thr[e.tid]? with
  | none => simp
  | some l =>
    simp only [Option.bind_some, Option.getD_some]
    cases h' : l[e.idx]? with
    | none => simp_all
    | some a => simp [(List.getElem?_eq_some_iff.mp h').1]

theorem mem_iff (e : Eid) : G.mem e ↔ e.idx < G.len e.tid := lab_isSome_iff e

/-- `has` is decided by the label. -/
theorem has_iff (p : Lab Md X V O → Bool) (e : Eid) : G.has p e ↔ (G.lab e).any p = true := by
  unfold has; cases G.lab e <;> simp

/-- `sameLoc` is decided by the locations. -/
theorem sameLoc_iff (a b : Eid) : G.sameLoc a b ↔ (G.loc? a).isSome ∧ G.loc? a = G.loc? b := by
  unfold sameLoc; cases G.loc? a <;> simp [eq_comm]

instance (e : Eid) : Decidable (G.mem e) := inferInstanceAs (Decidable (_ = true))

instance (p : Lab Md X V O → Bool) (e : Eid) : Decidable (G.has p e) :=
  decidable_of_iff _ (has_iff p e).symm

instance (e : Eid) : Decidable (G.isR e) := inferInstanceAs (Decidable (G.has _ e))

instance (e : Eid) : Decidable (G.isW e) := inferInstanceAs (Decidable (G.has _ e))

instance [DecidableEq X] (a b : Eid) : Decidable (G.sameLoc a b) :=
  decidable_of_iff _ (sameLoc_iff a b).symm

instance (a b : Eid) : Decidable (G.rfE a b) := inferInstanceAs (Decidable (G.rf b = some a))

/-- The spawn-join edge, through the thread the first event spawns. -/
theorem sjE_iff (a b : Eid) :
    G.sjE a b ↔ ∃ u ∈ ((G.lab a).bind Lab.spawned?).toList, G.lab b = some (.join u) := by
  unfold sjE
  cases G.lab a with
  | none => simp
  | some l =>
    cases l with
    | spawn t k => cases k <;> simp [Lab.spawned?]
    | _ => simp [Lab.spawned?]

instance [DecidableEq Md] [DecidableEq X] [DecidableEq V] [DecidableEq O] (a b : Eid) :
    Decidable (G.sjE a b) :=
  decidable_of_iff _ (sjE_iff a b).symm

/-- The barrier edges, through the labels of their ends (`Lab.barEdge`). -/
theorem barE_iff (a b : Eid) :
    G.barE a b ↔ ∃ la ∈ (G.lab a).toList, ∃ lb ∈ (G.lab b).toList, la.barEdge lb = true := by
  unfold barE
  cases G.lab a with
  | none => simp
  | some la =>
    cases G.lab b with
    | none => simp
    | some lb => simp [Lab.barEdge_iff]

instance [DecidableEq Md] [DecidableEq X] [DecidableEq V] [DecidableEq O] (a b : Eid) :
    Decidable (G.barE a b) :=
  decidable_of_iff _ (barE_iff a b).symm

/-- **A barrier edge reads only the labels of its ends**: it carries over to a graph that gives each
end the label it has here. Provisional. -/
theorem barE_of_lab {G' : Graph Md X V O} {a c : Eid}
    (ha : ∀ l, G.lab a = some l → G'.lab a = some l) (hc : ∀ l, G.lab c = some l → G'.lab c = some l)
    (h : G.barE a c) : G'.barE a c := by
  obtain ⟨b, n, ⟨h1, d, h2⟩ | ⟨h1, m, k, h2, hk, hm⟩⟩ := h
  · exact ⟨b, n, .inl ⟨ha _ h1, d, hc _ h2⟩⟩
  · exact ⟨b, n, .inr ⟨ha _ h1, m, k, hc _ h2, hk, hm⟩⟩

/-- The failed-join edges, through the labels of their ends (`Lab.badEdge`). -/
theorem badE_iff (a b : Eid) :
    G.badE a b ↔ ∃ la ∈ (G.lab a).toList, ∃ lb ∈ (G.lab b).toList, la.badEdge lb = true := by
  unfold badE
  cases G.lab a with
  | none => simp
  | some la =>
    cases G.lab b with
    | none => simp
    | some lb => simp [Lab.badEdge_iff]

instance [DecidableEq Md] [DecidableEq X] [DecidableEq V] [DecidableEq O] (a b : Eid) :
    Decidable (G.badE a b) :=
  decidable_of_iff _ (badE_iff a b).symm

theorem mem_of_lab {e : Eid} {l : Lab Md X V O} (h : G.lab e = some l) : G.mem e := by
  simp [mem, h]

theorem mem_of_has {p : Lab Md X V O → Bool} {e : Eid} (h : G.has p e) : G.mem e := by
  obtain ⟨l, hl, _⟩ := h; exact mem_of_lab hl

theorem mem_of_loc? {e : Eid} {x : X} (h : G.loc? e = some x) : G.mem e := by
  unfold loc? at h; unfold mem; cases hl : G.lab e <;> simp_all

theorem thr_length_of_mem {e : Eid} (h : G.mem e) : e.tid < G.thr.length := by
  rw [mem_iff, len_eq] at h
  cases ht : G.thr[e.tid]? with
  | none => simp [ht] at h
  | some l => exact (List.getElem?_eq_some_iff.mp ht).1

theorem mem_events (e : Eid) : e ∈ G.events ↔ G.mem e := by
  unfold events
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨t, _, i, hi, rfl⟩; exact (mem_iff _).mpr hi
  · intro h
    exact ⟨e.tid, thr_length_of_mem h, e.idx, (mem_iff e).mp h, rfl⟩

theorem mem_of_rf (hG : G.Wf) {r w : Eid} (h : G.rf r = some w) : G.mem r ∧ G.mem w :=
  ⟨mem_of_has (hG.rf_dom r w h).1, mem_of_has (hG.rf_dom r w h).2.1⟩

/-- Program-order edges join events of the graph. -/
theorem mem_of_poStep {a b : Eid} (h : G.poStep a b) : G.mem a ∧ G.mem b :=
  let ⟨_, _, ha, hb, _⟩ := h
  ⟨mem_of_lab ha, mem_of_lab hb⟩

/-- **The immediate program-order edges are those of `Lab.poEdge`**, between two events of the
graph: the definition. -/
theorem poStep_iff_poEdge {a b : Eid} :
    G.poStep a b ↔ ∃ la lb, G.lab a = some la ∧ G.lab b = some lb ∧ Lab.poEdge a la b lb :=
  Iff.rfl

/-- **The immediate program-order edges by kind**: within a thread (`sb`), creation (`spawnE`),
join (`joinE`), spawn to join (`sjE`), the failed-join edges (`badE`) and the barrier edges
(`barE`). -/
theorem poStep_iff_union {a b : Eid} :
    G.poStep a b ↔ Rel.union G.sb
      (Rel.union G.spawnE (Rel.union G.joinE (Rel.union G.sjE (Rel.union G.badE G.barE)))) a b := by
  constructor
  · rintro ⟨la, lb, ha, hb, h⟩
    rcases h with h | rfl | rfl | ⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩ |
      ⟨β, n, ⟨rfl, d, rfl⟩ | ⟨rfl, m, k, rfl, hk, hm⟩⟩
    · exact .inl ⟨h.1, h.2, mem_of_lab hb⟩
    · exact .inr (.inl ⟨ha, mem_of_lab hb⟩)
    · exact .inr (.inr (.inl ⟨hb, mem_of_lab ha⟩))
    · exact .inr (.inr (.inr (.inl ⟨u, ha, hb⟩)))
    · exact .inr (.inr (.inr (.inr (.inl (.inl ⟨u, ha, hb⟩)))))
    · exact .inr (.inr (.inr (.inr (.inl (.inr ⟨u, ha, hb⟩)))))
    · exact .inr (.inr (.inr (.inr (.inr ⟨β, n, .inl ⟨ha, d, hb⟩⟩))))
    · exact .inr (.inr (.inr (.inr (.inr ⟨β, n, .inr ⟨ha, m, k, hb, hk, hm⟩⟩))))
  · intro h
    have ⟨ha, hb⟩ : G.mem a ∧ G.mem b := by
      rcases h with ⟨ht, hi, hb⟩ | ⟨ha, hb⟩ | ⟨hb, ha⟩ | ⟨_, ha, hb⟩ | (⟨_, ha, hb⟩ | ⟨_, ha, hb⟩) |
        ⟨_, _, ⟨ha, _, hb⟩ | ⟨ha, _, _, hb, -⟩⟩
      · refine ⟨?_, hb⟩
        rw [mem_iff] at hb ⊢; rw [ht]; omega
      · exact ⟨mem_of_lab ha, hb⟩
      · exact ⟨ha, mem_of_lab hb⟩
      · exact ⟨mem_of_lab ha, mem_of_lab hb⟩
      · exact ⟨mem_of_lab ha, mem_of_lab hb⟩
      · exact ⟨mem_of_lab ha, mem_of_lab hb⟩
      · exact ⟨mem_of_lab ha, mem_of_lab hb⟩
      · exact ⟨mem_of_lab ha, mem_of_lab hb⟩
    obtain ⟨la, hla⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨lb, hlb⟩ := Option.isSome_iff_exists.mp hb
    refine ⟨la, lb, hla, hlb, ?_⟩
    rcases h with ⟨ht, hi, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨u, h1, h2⟩ | (⟨u, h1, h2⟩ | ⟨u, h1, h2⟩) |
      ⟨β, n, ⟨h1, d, h2⟩ | ⟨h1, m, k, h2, hk, hm⟩⟩
    · exact .inl ⟨ht, hi⟩
    · rw [hla] at h; exact .inr (.inl (Option.some.inj h))
    · rw [hlb] at h; exact .inr (.inr (.inl (Option.some.inj h)))
    · rw [hla] at h1; rw [hlb] at h2
      exact .inr (.inr (.inr (.inl ⟨u, Option.some.inj h1, Option.some.inj h2⟩)))
    · rw [hla] at h1; rw [hlb] at h2
      exact .inr (.inr (.inr (.inr (.inl ⟨u, Option.some.inj h1, Option.some.inj h2⟩))))
    · rw [hla] at h1; rw [hlb] at h2
      exact .inr (.inr (.inr (.inr (.inr (.inl ⟨u, Option.some.inj h1, Option.some.inj h2⟩)))))
    · rw [hla] at h1; rw [hlb] at h2
      exact .inr (.inr (.inr (.inr (.inr (.inr
        ⟨β, n, .inl ⟨Option.some.inj h1, d, Option.some.inj h2⟩⟩)))))
    · rw [hla] at h1; rw [hlb] at h2
      exact .inr (.inr (.inr (.inr (.inr (.inr
        ⟨β, n, .inr ⟨Option.some.inj h1, m, k, Option.some.inj h2, hk, hm⟩⟩)))))

instance [DecidableEq Md] [DecidableEq X] [DecidableEq V] [DecidableEq O] (a b : Eid) :
    Decidable (G.poStep a b) :=
  @decidable_of_iff _ _ G.poStep_iff_union.symm
    (by unfold Rel.union sb spawnE joinE; infer_instance)

/-- Program order joins events of the graph. -/
theorem mem_of_po {a b : Eid} (h : G.po a b) : G.mem a ∧ G.mem b := by
  induction h with
  | single h1 => exact mem_of_poStep h1
  | tail _ h2 ih => exact ⟨ih.1, (mem_of_poStep h2).2⟩

/-- `po ∪ rf` joins events of a well-formed graph. -/
theorem mem_of_porf (hG : G.Wf) {a b : Eid} (h : G.porf a b) : G.mem a ∧ G.mem b :=
  h.elim mem_of_po fun h => (mem_of_rf hG h).symm

theorem mem_of_porfStep (hG : G.Wf) {a b : Eid} (h : G.porfStep a b) : G.mem a ∧ G.mem b := by
  rcases h with h | h
  · exact mem_of_poStep h
  · exact (mem_of_rf hG h).symm

/-- `po ∪ rf` and its immediate edges have the same cycles. -/
theorem acyclic_porf_iff : Acyclic G.porf ↔ Acyclic G.porfStep := by
  constructor
  · exact Acyclic.mono fun a b h => h.elim (fun h => .inl (.single h)) .inr
  · intro h
    rw [← acyclic_plus_iff] at h
    refine Acyclic.mono (fun a b hab => ?_) h
    rcases hab with hab | hab
    · exact transGen_mono (fun _ _ => .inl) hab
    · exact .single (.inr hab)

/-! ### The causal edges -/

/-- The causal edges, through the labels of their ends (`Lab.cauEdgeB`). -/
theorem cau_iff (a b : Eid) : G.cau a b ↔
    (G.lab a).any (fun la => (G.lab b).any fun lb => Lab.cauEdgeB la b.tid lb) = true := by
  unfold cau
  cases G.lab a with
  | none => simp
  | some la =>
    cases G.lab b with
    | none => simp
    | some lb => simp [Lab.cauEdgeB_iff (a := a)]

instance (a b : Eid) : Decidable (G.cau a b) := decidable_of_iff _ (cau_iff a b).symm

/-- Causal edges join events of the graph. -/
theorem mem_of_cau {a b : Eid} (h : G.cau a b) : G.mem a ∧ G.mem b :=
  let ⟨_, _, ha, hb, _⟩ := h
  ⟨mem_of_lab ha, mem_of_lab hb⟩

/-- `po ∪ rf ∪ cau` joins events of a well-formed graph. -/
theorem mem_of_porfc (hG : G.Wf) {a b : Eid} (h : G.porfc a b) : G.mem a ∧ G.mem b :=
  h.elim (mem_of_porf hG) mem_of_cau

/-- **No causal edge leaves an event whose label starts none** (`Lab.cauSrc`): an access, a fence,
an observable event, a join, a failed join after a join or detach, a leave, a synchronising arrival
or drop. -/
theorem not_cau_of_lab {e : Eid} {l : Lab Md X V O} (he : G.lab e = some l)
    (h : l.cauSrc = false) (b : Eid) : ¬ G.cau e b := by
  rintro ⟨la, lb, ha, _, hc⟩
  rw [he, Option.some.injEq] at ha
  subst ha
  rw [Lab.cauEdge_cauSrc hc] at h; cases h

/-- **No causal edge leaves an access**: an event with a location is a read, a write or an update,
and starts no causal edge. -/
theorem not_cau_of_loc {e : Eid} {x : X} (h : G.loc? e = some x) (b : Eid) : ¬ G.cau e b := by
  unfold loc? at h
  cases he : G.lab e with
  | none => simp [he] at h
  | some l =>
    rw [he] at h
    exact not_cau_of_lab he (by cases l <;> simp_all [Lab.loc?, Lab.cauSrc]) b

/-- **A graph with no event that orders only causally has no causal edge**: no unsynchronised
spawn, arrival or drop and no detach (`Lab.isCausal`). On such a graph `po ∪ rf ∪ cau` is
`po ∪ rf` (`porfc_eq_porf_of`). -/
theorem cau_eq_empty_of (h : ∀ e, ¬ G.has Lab.isCausal e) : G.cau = fun _ _ => False := by
  funext a b
  refine propext ⟨fun ⟨la, lb, ha, hb, hc⟩ => ?_, False.elim⟩
  rcases Lab.cauEdge_isCausal hc with hl | hl
  · exact h a ⟨la, ha, hl⟩
  · exact h b ⟨lb, hb, hl⟩

/-- The same, edge by edge. -/
theorem not_cau_of_noCausal (h : ∀ e, ¬ G.has Lab.isCausal e) (a b : Eid) : ¬ G.cau a b := by
  rw [cau_eq_empty_of h]; exact id

/-- **No causal edge, decided on the graph's events**: none of them orders only causally. -/
theorem not_cau_of_check (h : G.events.all (fun e => !(G.lab e).any Lab.isCausal) = true)
    (a b : Eid) : ¬ G.cau a b :=
  not_cau_of_noCausal (fun e he => by
    have := List.all_eq_true.mp h e ((mem_events e).mpr (mem_of_has he))
    rw [has_iff] at he
    simp [he] at this) a b

theorem porfc_eq_porf_of (h : ∀ e, ¬ G.has Lab.isCausal e) : G.porfc = G.porf := by
  funext a b
  simp [porfc, Rel.union, cau_eq_empty_of h]

/-- `po ∪ rf ∪ cau` and its immediate edges have the same cycles. -/
theorem acyclic_porfc_iff : Acyclic G.porfc ↔ Acyclic G.porfcStep := by
  constructor
  · refine Acyclic.mono fun a b h => ?_
    rcases h with (h | h) | h
    · exact .inl (.inl (.single h))
    · exact .inl (.inr h)
    · exact .inr h
  · intro h
    rw [← acyclic_plus_iff] at h
    refine Acyclic.mono (fun a b hab => ?_) h
    rcases hab with (hab | hab) | hab
    · exact transGen_mono (fun _ _ h => .inl (.inl h)) hab
    · exact .single (.inl (.inr hab))
    · exact .single (.inr hab)

/-- Program order reads only the threads' labels. -/
theorem po_eq_of_thr {H : Graph Md X V O} (h : G.thr = H.thr) : G.po = H.po := by
  cases G; cases H; cases h; rfl

/-- Program order reads only the labels of the events, not how `thr` lists the threads. -/
theorem po_eq_of_lab {H : Graph Md X V O} (h : G.lab = H.lab) : G.po = H.po := by
  unfold po poStep; rw [h]

/-! ## Reads-from from pairs -/

/-- **Reads-from from its `(read, write)` pairs**: the first pair of a read gives its source, and a
read in no pair has none. A graph written as lists, such as a small test's or the list form of a
run's graph (`FVM.Memory.Binding.poolGraph_eq_mkG`), takes its reads-from from here. -/
def rfOf : List (Eid × Eid) → Eid → Option Eid
  | [], _ => none
  | (r, w) :: l, e => if e = r then some w else rfOf l e

theorem mem_of_rfOf {l : List (Eid × Eid)} {e w : Eid} (h : rfOf l e = some w) : (e, w) ∈ l := by
  induction l with
  | nil => cases h
  | cons p l ih =>
    obtain ⟨r, w'⟩ := p
    simp only [rfOf] at h
    split at h
    · cases h; subst_vars; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

/-- The pairs of the events of `l` that have a source under `g` give reads-from `g` on `l`. -/
theorem rfOf_filterMap (g : Eid → Option Eid) (r : Eid) :
    ∀ l : List Eid, rfOf ((l.map fun x => (g x).map (x, ·)).filterMap id) r =
      if r ∈ l then g r else none
  | [] => by simp [rfOf]
  | a :: l => by
    have ih := rfOf_filterMap g r l
    cases hg : g a with
    | none =>
      simp only [List.map_cons, hg, Option.map_none, List.filterMap_cons, id, ih, List.mem_cons]
      by_cases hr : r = a
      · subst hr; simp [hg]
      · simp [hr]
    | some w =>
      simp only [List.map_cons, hg, Option.map_some, List.filterMap_cons, id, rfOf, ih,
        List.mem_cons]
      by_cases hr : r = a
      · subst hr; simp [hg]
      · simp [hr]

end Graph

end FVM.Concurrency
