import FVM.Libraries.Concurrency.PoolGraph.Basic
import FVM.Tests.Concurrency.Pool.Toy

/-!
# Tests of `FVM.Libraries.Concurrency.PoolGraph.Basic`

The graph of a pool run. Pool events here carry their label, a read's source and a write's
coherence key, as a pool's memory events carry them in the modes of their logged accesses:
* message passing, run in two interleavings: the graph has the expected labels and reads-from,
  and both interleavings give the same graph;
* one thread: program order is the order of the thread's events, and a trace's graph has the
  trace as observable sequence along the run order;
* the graph of a pool run is well formed (`poolGraph_wf`), and one whose read names a missing
  source is not;
* message passing run through the pool (`Pool.Basic`) over the logging memory
  (`PoolGraph.Logged`): the memory counts its writes and gives each its count as coherence key,
  and a load names the key of the cell's last write as its source. The graph read off the run has
  program order across the spawns (checked with `poPathB`, sound for `po`) and the reads-from of
  the interleaving the scheduler chose; the log is the run's memory events;
* a pool run in which a thread joins a thread with no event: program order goes through the
  spawn-join edge;
* a detach has a label and no edge of its own: a pool run with a detach has its event, ordered
  within its thread only; a join after the detach fails, and the graph has a `rejoin` event for
  the failure, with no edge but its thread's (the run has no join of the detached thread);
* a spawn that orders nothing has a label, with its kind, and no edge of its own: message passing
  whose main thread starts the writer with a spawn that orders nothing has the spawn's event and no
  program order from the main thread's events to the other threads'; a run that starts a thread
  with a spawn that orders nothing and detaches it has both events; a thread started so and then
  joined has its events before the join, which orders them before the joiner's later events;
* an arrival that synchronises with nothing has a label, with its kind, and no edge of its own: in a
  log where a thread writes and arrives at a phase that the main thread then leaves and reads after,
  the arrival is an event of either kind, and program order runs from the write to the read only
  when the arrival synchronises;
* a rendezvous's meeting is labelled as a barrier's phase, and its creation and a quit not at all:
  in a log where a thread writes and arrives at a meeting that the main thread then arrives at,
  leaves and reads after, program order runs from the write to the read only when the writer's
  arrival synchronises; the log is decided to put every arrival before the leaves of its slot
  (`SlotsFirst`) and to have the pool's shape (`LogShape`), so its graph's program order is acyclic
  (`poolRunGraph_po_acyclic`);
* along every run of message passing, the hypotheses of `poolRunGraph_barE_lt` hold (a statement
  check; the program uses no barrier and no rendezvous), and the graph has acyclic program order
  (`Reach.poolRunGraph_po_acyclic`, a statement check);
* on the run that joins a thread with no event, every immediate program-order edge between two
  entries of the labelled run goes from the earlier entry to the later (`poolRunGraph_poStep_lt`,
  checked over every pair of entries);
* the causal edges of the runs with an unordered spawn, a detach and an unsynchronised arrival go
  from the earlier entry to the later (`poolRunGraph_cau_lt`, checked over every pair of entries),
  and along every run program order and the causal edges are acyclic together
  (`Reach.poolRunGraph_po_cau_acyclic`, a statement check).
-/

namespace FVM.Tests.Concurrency.PoolGraph.Basic

open FVM.Concurrency Graph

abbrev Lbl := Lab Unit Nat Nat Nat

/-- A program-order path of at most `n + 1` immediate edges, decided over the graph's events. -/
def poPathB {Md X V O : Type} [DecidableEq Md] [DecidableEq X] [DecidableEq V] [DecidableEq O]
    (G : Graph Md X V O) : Nat → Eid → Eid → Bool
  | 0, a, b => decide (G.poStep a b)
  | n + 1, a, b => decide (G.poStep a b) ||
      G.events.any fun c => decide (G.poStep a c) && poPathB G n c b

theorem po_of_poPathB {Md X V O : Type} [DecidableEq Md] [DecidableEq X] [DecidableEq V]
    [DecidableEq O] {G : Graph Md X V O} : ∀ {n : Nat} {a b : Eid}, poPathB G n a b = true →
      G.po a b
  | 0, _, _, h => .single (of_decide_eq_true h)
  | n + 1, a, b, h => by
    simp only [poPathB, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
      Bool.and_eq_true] at h
    rcases h with h | ⟨c, -, hac, hcb⟩
    · exact .single h
    · exact (Relation.TransGen.single hac).trans (po_of_poPathB (n := n) hcb)

/-- A pool event: its label (`none`: a thread's silent event), a read's source (the coherence key
of the write it reads from), a write's coherence key. -/
abbrev PE := Option Lbl × Option Nat × Option Nat

def lab (p : PE) : Option Lbl := p.1
def src (p : PE) : Option Nat := p.2.1
def key (p : PE) : Option Nat := p.2.2

/-- Message passing as a pool run: thread `0` initialises and spawns `1`, which spawns `2` and
writes; thread `2` reads `y = 1` from thread `1`'s write and `x = 1`. A silent event of thread `1`
is not in the graph. -/
def mp₁ : List (Nat × PE) :=
  [(0, (some (.wr () 0 0), none, some 0)), (0, (some (.wr () 1 0), none, some 0)),
   (0, (some (.spawn 1), none, none)), (1, (some (.spawn 2), none, none)),
   (1, (some (.wr () 0 1), none, some 1)), (1, (none, none, none)),
   (1, (some (.wr () 1 1), none, some 1)),
   (2, (some (.rd () 1 1), some 1, none)), (2, (some (.rd () 0 1), some 1, none))]

/-- The same events per thread, interleaved differently: thread `2`'s first read comes before
thread `1`'s last events. -/
def mp₂ : List (Nat × PE) :=
  [(0, (some (.wr () 0 0), none, some 0)), (0, (some (.wr () 1 0), none, some 0)),
   (0, (some (.spawn 1), none, none)), (1, (some (.spawn 2), none, none)),
   (1, (some (.wr () 0 1), none, some 1)), (2, (some (.rd () 1 1), some 1, none)),
   (1, (none, none, none)), (1, (some (.wr () 1 1), none, some 1)),
   (2, (some (.rd () 0 1), some 1, none))]

abbrev G₁ : Graph Unit Nat Nat Nat := poolGraph lab src key mp₁ 3

#guard G₁.thr.map List.length == [3, 3, 2]
#guard G₁.lab ⟨1, 2⟩ == some (.wr () 1 1)
#guard G₁.rf ⟨2, 0⟩ == some ⟨1, 2⟩ && G₁.rf ⟨2, 1⟩ == some ⟨1, 1⟩ && G₁.rf ⟨1, 1⟩ == none

/-- Coherence from the keys: the initial write to `x` before thread `1`'s. -/
example : G₁.co ⟨0, 0⟩ ⟨1, 1⟩ :=
  ⟨by decide, by decide, ⟨0, rfl, rfl⟩, 0, 1, rfl, rfl, by decide⟩

/-- A read's source is a write at its location with the key the read names. -/
example : G₁.isW ⟨1, 2⟩ ∧ G₁.loc? ⟨1, 2⟩ = G₁.loc? ⟨2, 0⟩ ∧ keyAt lab key mp₁ ⟨1, 2⟩ = some 1 := by
  rcases srcOf_spec lab (src := src) (key := key) (L := mp₁) (n := 3) (r := ⟨2, 0⟩) (w := ⟨1, 2⟩)
    (by decide) with h | h
  · exact h
  · exact absurd h (by decide)

/-- `mp₂` re-interleaves `mp₁` … -/
theorem same : SameThreads Prod.fst mp₁ mp₂ := by
  intro t
  rcases t with _ | _ | _ | t <;> simp [projThr, mp₁, mp₂]

/-- … so the two runs have the same graph. -/
example : poolGraph lab src key mp₁ 3 = poolGraph lab src key mp₂ 3 :=
  poolGraph_of_sameThreads lab src key same 3

/-- **The graph of the pool run is well formed**: its annotations are (`poolGraph_wf`). -/
example : (poolGraph lab src key mp₁ 3).Wf :=
  poolGraph_wf lab Nat.lt_irrefl (fun _ _ _ => Nat.lt_trans) (fun _ _ h => Nat.lt_or_gt_of_ne h)
    (by decide) (by decide) (by decide) (by decide)

/-! ## A read that names a missing source

Thread `1` reads `x` naming key `7`, which no write has, then naming key `3`, the key of the write
to `y`: both sources are missing, so both reads get the missing source and the graph is not well
formed (a read naming no source would have none). -/

def miss : List (Nat × PE) :=
  [(0, (some (.wr () 0 0), none, some 0)), (0, (some (.wr () 1 5), none, some 3)),
   (0, (some (.spawn 1), none, none)),
   (1, (some (.rd () 0 42), some 7, none)), (1, (some (.rd () 0 99), some 3, none))]

#guard (poolGraph lab src key miss 2).rf ⟨1, 0⟩ == some (missingSrc 2) &&
  (poolGraph lab src key miss 2).rf ⟨1, 1⟩ == some (missingSrc 2)

example : ¬ (poolGraph lab src key miss 2).Wf :=
  not_wf_of_srcOf_missing lab (r := ⟨1, 0⟩) (by decide)

/-! ## One thread -/

/-- A one-thread run: a write, a silent event, a read. -/
def one : List (Nat × PE) :=
  [(0, (some (.wr () 0 5), none, some 0)), (0, (none, none, none)),
   (0, (some (.rd () 0 5), some 0, none))]

/-- Its program order is the order of its two labelled events. -/
example (a b : Eid) : (poolGraph lab src key one 1).po a b ↔
    a.tid = 0 ∧ b.tid = 0 ∧ a.idx < b.idx ∧ b.idx < 2 :=
  poolGraph_po_single lab src key one (by decide) (by decide)
    (syncEdgesForward_of_forall (fun u => by simp [one, lab]) (fun _ _ => by simp [one, lab])) a b

/-- A trace of observable events: its graph's observable sequence along the trace order is the
trace. -/
example : (Graph.ofTrace [7, 8, 9] : Graph Unit Nat Nat Nat).obsSeq (traceIds 3) = [7, 8, 9] :=
  Graph.ofTrace_obsSeq [7, 8, 9]

/-- A thread's labels in a run are the run's image under the thread selector. -/
example (r : LabRun Unit Nat Nat Nat) (t : Nat) : r.proj t = r.filterMap (selThr t) := rfl

/-- A pool run of one thread has that thread's graph. -/
example : LabRun.graph ([Lab.obs 1, .wr () 0 2].map fun a => (0, a)) 1 (fun _ => none)
    (fun _ _ => False) = (oneThread [.obs 1, .wr () 0 2] : Graph Unit Nat Nat Nat) :=
  graph_single _

/-! ## Message passing through the pool, over the logging memory -/

section PoolMP

open FVM.Memory FVM.Tests.Core.Memory.Toy FVM.Tests.Concurrency.Pool.Toy

/-- The memory toy (`FVM.Tests.Core.Memory.Toy`) with a count of its stores and, per cell, the count
of its last store (`0`: none). -/
structure SM where
  m : TM
  next : Nat
  last : Nat × Nat → Nat

/-- The handler: the toy's, a store also taking the next count. -/
def SM.run : {β : Type} → TOp β → SM → Except TErr (β × SM)
  | _, .store l v, s => match TOp.run (.store l v) s.m with
    | .ok (u, m') => .ok (u, ⟨m', s.next + 1, fun c => if c = l then s.next else s.last c⟩)
    | .error e => .error e
  | _, o, s => match TOp.run o s.m with
    | .ok (u, m') => .ok (u, { s with m := m' })
    | .error e => .error e

instance : MemModel SM Nat (Nat × Nat) Nat Nat Nat TOp TErr where
  blkOf l := l.1
  run := SM.run
  init := ⟨MemModel.init, 1, fun _ => 0⟩
  cell? s := TM.cell s.m
  info? s b := s.m.len b
  glob s := s.next
  fp o s := TOp.fp o s.m
  Wf _ := True
  GRel a b := a ≤ b
  kind := TErr.kind

/-- The accesses, their mode the key: a load names the key of the cell's last store, a store
carries its own. -/
def smAcc : {β : Type} → TOp β → SM → β → SM → List (Access (Nat × Nat) Nat Nat)
  | _, .load l, s, v, _ => [.read l v (s.last l)]
  | _, .store l v, s, _, _ => [.write l v s.next]
  | _, _, _, _, _ => []

instance : MemEvents SM (Nat × Nat) Nat Nat TOp := ⟨smAcc⟩

/-- The logging memory over it. -/
abbrev LS := Logged SM (Access (Nat × Nat) Nat Nat)

/-- A memory access of the toy language, on the logging memory. -/
abbrev accL {β : Type} (o : TOp β) : SemM TErr LS Nat β := memOp (Lens.self LS) id o

/-- One instruction of the pool toy's language (`Pool.Toy`), on the logging memory. -/
def stepL (i : Tid) (c : Ctl) : SemM TErr LS Nat (Next LS LS Ctl Nat) :=
  match c.code[c.pc]? with
  | none => pure (.done c.enc)
  | some (.st x v) => do accL (.store (0, x) v); pure (.cont c.next)
  | some (.ld r x) => do let v ← accL (.load (0, x)); pure (.cont (c.next.set r v))
  | some (.out r) => do SemM.emit (c.get r); pure (.cont c.next)
  | some (.wait x) => do
      let v ← accL (.load (0, x))
      pure (.cont (if v = 0 then c else c.next))
  | some (.spawn r code) => do
      let s ← get
      pure (.spawn { code } s fun n => c.next.set r n.enc)
  | some (.async r code) => do
      let s ← get
      pure (.spawn { code } s (fun n => c.next.set r n.enc) .unsync)
  | some (.join r t) => pure (.block (.join (Tid.dec (c.get t)) fun v => c.next.set r v))
  | some (.detach t) => pure (.block (.detach (Tid.dec (c.get t)) c.next))
  | some .detachSelf => pure (.block (.detach i c.next))

/-- The program for the pool, the logging memory's `delta` as its memory-event hook. -/
def progL : Prog LS LS TErr Nat Ctl Nat (Access (Nat × Nat) Nat Nat) :=
  { L := Lens.self LS, step := stepL, ext := Logged.delta }

/-- The reader, thread `[0, 0]` (code `3`): `a := y; b := x`. -/
def reader : List Ins := [.ld 0 1, .ld 1 0]
/-- The writer, thread `[0]` (code `1`): `spawn reader; x := 1; y := 1`. -/
def writer : List Ins := [.spawn 0 reader, .st 0 1, .st 1 1]
/-- The main thread (code `0`), the initialising thread: `x := 0; y := 0; spawn writer`. -/
def initT : List Ins := [.st 0 0, .st 1 0, .spawn 0 writer]

/-- The logging memory at the start: block 0 of four zero cells, no store yet. -/
def lm₀ : LS := ⟨⟨mem₀, 1, fun _ => 0⟩, []⟩

/-- The pool at the start: the initialising thread alone. -/
def cfg₀ : Cfg LS LS Nat Ctl Nat :=
  { mem := lm₀, thr := [{ id := .root, st := lm₀, status := .run { code := initT } }] }

/-- The trace of the run under the schedule `sch` (an index into the ready threads at each step,
then `0`: the lowest ready thread). -/
def traceL (sch : List Nat) : List (Ev Nat (Access (Nat × Nat) Nat Nat)) :=
  match run progL (orc sch) cfg₀ with
  | .ret l _ => l
  | .div _ => []

/-- The graph of the run under `sch`, over the codes less than `4`: the main thread `0`, the writer
`1`, the reader `3` (code `2`, the main thread's second child, has no event). -/
abbrev graphL (sch : List Nat) : Graph Nat (Nat × Nat) Nat Nat :=
  poolRunGraph some some some (traceL sch) 4

-- the memory events: each thread's accesses, keys counting the stores
#guard (traceL []).filterMap (fun e => match e.2 with | .mem a => some (e.1, a) | _ => none) ==
  [([], .write (0, 0) 0 1), ([], .write (0, 1) 0 2), ([0], .write (0, 0) 1 3),
   ([0], .write (0, 1) 1 4), ([0, 0], .read (0, 1) 1 4), ([0, 0], .read (0, 0) 1 3)]
-- the threads: the initialising thread's two writes and spawn, the writer's spawn and writes, the
-- reader's two reads
#guard (graphL []).thr == [[.wr 1 (0, 0) 0, .wr 2 (0, 1) 0, .spawn 1],
  [.spawn 3, .wr 3 (0, 0) 1, .wr 4 (0, 1) 1], [], [.rd 4 (0, 1) 1, .rd 3 (0, 0) 1]]
-- reads-from: the flag read reads the writer's flag write, the data read its data write
#guard (graphL []).rf ⟨3, 0⟩ == some ⟨1, 2⟩ && (graphL []).rf ⟨3, 1⟩ == some ⟨1, 1⟩

-- coherence from the keys: the initial write to `x` (key 1) before the writer's (key 3); the run
-- is a least fixpoint, so these are evaluated, not decided in the kernel
#guard keyAt (PoolEv.lab some) (PoolEv.key some) (numLog (traceL [])) ⟨0, 0⟩ == some 1 &&
  keyAt (PoolEv.lab some) (PoolEv.key some) (numLog (traceL [])) ⟨1, 1⟩ == some 3
-- program order crosses both spawns: the main thread's first write precedes the reader's last
-- read, through the spawn of the writer and the spawn of the reader (`po_of_poPathB` turns the
-- check into `po`)
#guard (graphL []).lab ⟨0, 2⟩ == some (.spawn 1) && (graphL []).lab ⟨1, 0⟩ == some (.spawn 3)
#guard poPathB (graphL []) 2 ⟨0, 0⟩ ⟨3, 1⟩
-- … and no event of the reader precedes the writer's writes
#guard !poPathB (graphL []) 8 ⟨3, 0⟩ ⟨1, 1⟩
-- the logging memory's log is the run's memory events, in order
#guard match run progL (orc []) cfg₀ with
  | .ret l (_, k) => k.mem.log == l.filterMap fun e => match e.2 with | .mem a => some a | _ => none
  | .div _ => false

-- another interleaving: the reader reads the flag before the writer writes it, so it reads the
-- initial write, and the data afterwards
#guard (graphL [0, 0, 0, 0, 0, 1]).rf ⟨3, 0⟩ == some ⟨0, 1⟩ &&
  (graphL [0, 0, 0, 0, 0, 1]).rf ⟨3, 1⟩ == some ⟨1, 1⟩

/-- Along every interleaving, the log is the run's memory events, when every step only appends
to it. -/
example {l : List (Ev Nat (Access (Nat × Nat) Nat Nat))} {k : Cfg LS LS Nat Ctl Nat}
    (hg : ∀ {k₁ k₂ : Cfg LS LS Nat Ctl Nat} {i : Tid}
      {l₁ l₂ : List (Ev Nat (Access (Nat × Nat) Nat Nat))},
      Reach progL (orc []) cfg₀ l₁ k₁ → MoveOk progL (orc []) k₁ i l₂ k₂ →
        k₁.mem.log <+: k₂.mem.log)
    (h : Reach progL (orc []) cfg₀ l k) : k.mem.log = cfg₀.mem.log ++ memEvents l :=
  h.log_eq rfl hg

/-! ### Joining a thread that has no event

The spawner (`[0]`, code `1`) writes `x := 1`, spawns the idle thread (`[1, 0]`, code `5`, which
does nothing) and publishes its code in `y`; the joiner (`[0, 0]`, code `3`) waits for `y`, joins
the idle thread, then reads `x`. Program order runs from the write to the read through
`spawn 5 → join 5` (`sjE`): the idle thread has no event to carry it. -/

/-- The idle thread: nothing. -/
def idle : List Ins := []
/-- The joiner: wait for `y`, load it (the idle thread's code), join that thread, read `x`. -/
def joiner : List Ins := [.wait 1, .ld 0 1, .join 2 0, .ld 3 0]
/-- The spawner: spawn the joiner; `x := 1`; spawn the idle thread; `y := 5`. -/
def spawner : List Ins := [.spawn 0 joiner, .st 0 1, .spawn 1 idle, .st 1 5]
/-- The main thread: `x := 0; y := 0; spawn the spawner`. -/
def initJ : List Ins := [.st 0 0, .st 1 0, .spawn 0 spawner]

/-- The trace of the run under the schedule `sch`. -/
def traceJ (sch : List Nat) : List (Ev Nat (Access (Nat × Nat) Nat Nat)) :=
  match run progL (orc sch)
      { cfg₀ with thr := [{ id := .root, st := lm₀, status := .run { code := initJ } }] }
    with
  | .ret l _ => l
  | .div _ => []

/-- Its graph, over the codes less than `6`. -/
abbrev graphJ (sch : List Nat) : Graph Nat (Nat × Nat) Nat Nat :=
  poolRunGraph some some some (traceJ sch) 6

-- the joiner waits (one read of `y`), loads `y`, joins the idle thread, reads `x`; the idle thread
-- has no event, and codes `2` and `4` are no thread's
#guard (graphJ []).thr.map List.length == [3, 4, 0, 4, 0, 0]
#guard (graphJ []).lab ⟨3, 2⟩ == some (.join 5) && (graphJ []).lab ⟨1, 2⟩ == some (.spawn 5)
-- the read of `x` reads `x := 1`
#guard (graphJ []).rf ⟨3, 3⟩ == some ⟨1, 1⟩
-- `x := 1 → spawn 5 → join 5 → r := x`
#guard poPathB (graphJ []) 2 ⟨1, 1⟩ ⟨3, 3⟩

/-- The labelled run of the joining run. -/
abbrev runJ : LabRun Nat (Nat × Nat) Nat Nat := labelRun (PoolEv.lab some) (numLog (traceJ []))

-- the run's position ranks every immediate program-order edge, spawns and the join included: no
-- edge between two entries goes backwards, and the spawn of the idle thread precedes its join
#guard (List.range runJ.length).all fun x => (List.range runJ.length).all fun y =>
  !decide ((graphJ []).poStep (runJ.idAt x) (runJ.idAt y)) || decide (x < y)
#guard decide ((graphJ []).poStep ⟨1, 2⟩ ⟨3, 2⟩)

/-! ### A detach has a label and no edge of its own

The main thread spawns the idle thread (`[0]`, code `1`) and detaches it. The run logs the detach,
and the graph has its event, which orders nothing: no edge enters or leaves it but its thread's. A
join of the thread after the detach fails, and the graph labels the failure `rejoin`, a join
attempted after the thread's end was claimed; the run has no join of the thread, so the failure
has no edge but its thread's. -/

/-- The trace of that run. -/
def traceD : List (Ev Nat (Access (Nat × Nat) Nat Nat)) :=
  match run progL (orc [])
      { cfg₀ with thr := [{ id := .root, st := lm₀, status := .run { code := [.spawn 2 idle,
        .detach 2] } }] }
    with
  | .ret l _ => l
  | .div _ => []

#guard traceD.any fun e => match e.2 with | .detach t => t == [0] | _ => false
#guard (poolRunGraph some some some traceD 2).thr == [[.spawn 1, .detach 1], []]

/-- The trace of a run whose main thread spawns the idle thread, detaches it, then joins it: the
join fails, a fault. -/
def traceDJ : List (Ev Nat (Access (Nat × Nat) Nat Nat)) :=
  match run progL (orc [])
      { cfg₀ with thr := [{ id := .root, st := lm₀, status := .run { code := [.spawn 2 idle,
        .detach 2, .join 3 2] } }] }
    with
  | .ret l _ => l
  | .div _ => []

-- the run ends with the failed join of the detached thread, which the graph labels `rejoin`
#guard traceDJ.getLast? == some ([], .badJoin [0] .detached)
#guard (poolRunGraph some some some traceDJ 2).thr == [[.spawn 1, .detach 1, .rejoin 1], []]
-- its only edges are its thread's: from the spawn and the detach before it, none to another
#guard (poolRunGraph some some some traceDJ 2).events.all fun a =>
  (poolRunGraph some some some traceDJ 2).events.all fun c =>
    !decide ((poolRunGraph some some some traceDJ 2).poStep a c) || decide (a.tid = c.tid)

/-! ### A spawn that orders nothing

A spawn of kind `unsync` is labelled with its kind, and no program-order edge enters or leaves it
but its thread's; a spawn of kind `sync` precedes the child's events. Message passing again, the
main thread starting the writer with a spawn that orders nothing: the writer's own spawn of the
reader keeps its edge. -/

#guard PoolEv.lab (Md := Nat) (X := Nat × Nat) (V := Nat) (some : Nat → Option Nat)
    (.spawn [0] .unsync) == some (.spawn 1 .unsync)
#guard PoolEv.lab (Md := Nat) (X := Nat × Nat) (V := Nat) (some : Nat → Option Nat)
    (.spawn [0] .sync) == some (.spawn 1)

/-- The main thread: `x := 0; y := 0`, then the writer, started by a spawn that orders nothing. -/
def initA : List Ins := [.st 0 0, .st 1 0, .async 0 writer]

/-- The trace of that run under the schedule `sch`. -/
def traceA (sch : List Nat) : List (Ev Nat (Access (Nat × Nat) Nat Nat)) :=
  match run progL (orc sch)
      { cfg₀ with thr := [{ id := .root, st := lm₀, status := .run { code := initA } }] }
    with
  | .ret l _ => l
  | .div _ => []

/-- Its graph, over the codes less than `4`. -/
abbrev graphA (sch : List Nat) : Graph Nat (Nat × Nat) Nat Nat :=
  poolRunGraph some some some (traceA sch) 4

-- the run has the spawn's event, of kind `unsync`, where the ordinary run has one of kind `sync`
#guard (traceA []).filter (fun e => match e.2 with | .spawn _ _ => true | _ => false) ==
  [([], .spawn [0] .unsync), ([0], .spawn [0, 0] .sync)]
-- the main thread has its two writes and the spawn, with its kind; the writer keeps its spawn of
-- the reader
#guard (graphA []).thr.map List.length == [3, 3, 0, 2]
#guard (graphA []).lab ⟨0, 2⟩ == some (.spawn 1 .unsync) &&
  (graphA []).lab ⟨1, 0⟩ == some (.spawn 3)
-- program order runs neither from the main thread's writes nor from the spawn to the writer's or
-- the reader's events, and still runs from the writer's spawn to the reader's reads
#guard !poPathB (graphA []) 8 ⟨0, 0⟩ ⟨1, 1⟩ && !poPathB (graphA []) 8 ⟨0, 0⟩ ⟨3, 1⟩
#guard !poPathB (graphA []) 8 ⟨0, 2⟩ ⟨1, 0⟩ && !poPathB (graphA []) 8 ⟨0, 2⟩ ⟨3, 0⟩
#guard poPathB (graphA []) 1 ⟨1, 0⟩ ⟨3, 1⟩

/-- The trace of a run whose main thread spawns the idle thread with a spawn that orders nothing,
then detaches it. -/
def traceAD : List (Ev Nat (Access (Nat × Nat) Nat Nat)) :=
  match run progL (orc [])
      { cfg₀ with thr := [{ id := .root, st := lm₀, status := .run { code := [.async 2 idle,
        .detach 2] } }] }
    with
  | .ret l _ => l
  | .div _ => []

-- the run logs both events, and the graph has both, neither with an edge of its own
#guard traceAD = [([], .spawn [0] .unsync), ([], .detach [0])]
#guard (poolRunGraph some some some traceAD 2).thr == [[.spawn 1 .unsync, .detach 1], []]

/-- The agent: `x := 1`. -/
def agent : List Ins := [.st 0 1]

/-- The trace of a run whose main thread starts the agent (`[0]`, code `1`) with a spawn that
orders nothing, joins it, then reads `x`. -/
def traceAJ : List (Ev Nat (Access (Nat × Nat) Nat Nat)) :=
  match run progL (orc [])
      { cfg₀ with thr := [{ id := .root, st := lm₀, status := .run { code := [.async 2 agent,
        .join 3 2, .ld 1 0] } }] }
    with
  | .ret l _ => l
  | .div _ => []

/-- Its graph, over the codes less than `2`. -/
abbrev graphAJ : Graph Nat (Nat × Nat) Nat Nat := poolRunGraph some some some traceAJ 2

-- the main thread's spawn, join and read; the agent's write
#guard graphAJ.thr.map List.length == [3, 1]
#guard graphAJ.lab ⟨0, 0⟩ == some (.spawn 1 .unsync) && graphAJ.lab ⟨0, 1⟩ == some (.join 1)
-- no program order from the spawn to the agent's write; the write precedes the join, and through
-- it the read
#guard !poPathB graphAJ 8 ⟨0, 0⟩ ⟨1, 0⟩
#guard decide (graphAJ.poStep ⟨1, 0⟩ ⟨0, 1⟩) && poPathB graphAJ 1 ⟨1, 0⟩ ⟨0, 2⟩

/-! ### An arrival that synchronises with nothing

An arrival of kind `unsync` is labelled with its kind, and no barrier edge leaves it; one of kind
`sync` precedes the phase's leaves. -/

#guard PoolEv.lab (Md := Nat) (X := Nat × Nat) (V := Nat) (some : Nat → Option Nat)
    (.arrive [1] 0 .unsync) == some (.arrive 2 0 .unsync)
#guard PoolEv.lab (Md := Nat) (X := Nat × Nat) (V := Nat) (some : Nat → Option Nat)
    (.arrive [1] 0 .sync) == some (.arrive 2 0)

/-- A log with an arrival of kind `kd`: the main thread spawns `[0]`, which writes `x := 1` and
arrives at phase `0` of barrier `[1]`; the main thread arrives, leaves the phase and reads `x`. -/
def traceU (kd : DropKind) : List (Ev Nat (Access (Nat × Nat) Nat Nat)) :=
  [([], .spawn [0]), ([0], .mem (.write (0, 0) 1 1)), ([0], .arrive [1] 0 kd),
    ([], .arrive [1] 0), ([], .leave [1] 0 (some 0)), ([], .mem (.read (0, 0) 1 1))]

-- the writer's arrival is an event of the graph, of either kind
#guard (poolRunGraph some some some (traceU .sync) 2).thr.map List.length == [4, 2]
#guard (poolRunGraph some some some (traceU .unsync) 2).thr.map List.length == [4, 2]
#guard (poolRunGraph some some some (traceU .unsync) 2).lab ⟨1, 1⟩ == some (.arrive 2 0 .unsync)
-- program order runs from the write to the read through the barrier edge only when the arrival
-- synchronises; the unsynchronised arrival precedes no leave
#guard poPathB (poolRunGraph some some some (traceU .sync) 2) 4 ⟨1, 0⟩ ⟨0, 3⟩
#guard !poPathB (poolRunGraph some some some (traceU .unsync) 2) 8 ⟨1, 0⟩ ⟨0, 3⟩
#guard !poPathB (poolRunGraph some some some (traceU .unsync) 2) 8 ⟨1, 1⟩ ⟨0, 2⟩

/-! ### A meeting of a rendezvous orders its members

A rendezvous's meeting is labelled as a barrier's phase, the rendezvous in the place of the barrier
(`PoolEv.lab`): an arrival at meeting `n`, of its kind, as an arrival at phase `n`, its leave as
the leave of that phase; its creation and a quit have no label. So a synchronising arrival at a
meeting precedes every leave of it in program order, and an unsynchronised one precedes none. The
log is hand-written, and decided to put every arrival before the leaves of its slot (`SlotsFirst`)
and to have the pool's shape (`LogShape`), so that the graph's program order is acyclic
(`poolRunGraph_po_acyclic`). -/

#guard PoolEv.lab (Md := Nat) (X := Nat × Nat) (V := Nat) (some : Nat → Option Nat)
    (.rdv [1] (.meet 0 .sync)) == some (.arrive 2 0)
#guard PoolEv.lab (Md := Nat) (X := Nat × Nat) (V := Nat) (some : Nat → Option Nat)
    (.rdv [1] (.meet 0 .unsync)) == some (.arrive 2 0 .unsync)
#guard PoolEv.lab (Md := Nat) (X := Nat × Nat) (V := Nat) (some : Nat → Option Nat)
    (.rdv [1] (.gathered 0)) == some (.leave 2 0 (some 0))
#guard PoolEv.lab (Md := Nat) (X := Nat × Nat) (V := Nat) (some : Nat → Option Nat)
    (.rdv [1] .new) == none
#guard PoolEv.lab (Md := Nat) (X := Nat × Nat) (V := Nat) (some : Nat → Option Nat)
    (.rdv [1] (.quit .sync)) == none

/-- A log with a meeting whose writer's arrival is of kind `kd`: the main thread spawns `[0]` and
creates rendezvous `[1]` (code `2`); `[0]` writes `x := 1` and arrives at meeting `0`; the main
thread arrives, leaves the meeting and reads `x`; `[0]` leaves the meeting. -/
def traceR (kd : DropKind) : List (Ev Nat (Access (Nat × Nat) Nat Nat)) :=
  [([], .spawn [0]), ([], .rdv [1] .new), ([0], .mem (.write (0, 0) 1 1)),
    ([0], .rdv [1] (.meet 0 kd)), ([], .rdv [1] (.meet 0 .sync)), ([], .rdv [1] (.gathered 0)),
    ([], .mem (.read (0, 0) 1 1)), ([0], .rdv [1] (.gathered 0))]

/-- The graph of `traceR kd`, over the codes less than `2`. -/
abbrev graphR (kd : DropKind) : Graph Nat (Nat × Nat) Nat Nat :=
  poolRunGraph some some some (traceR kd) 2

-- the creation has no event; the main thread's spawn, arrival, leave and read, the writer's write,
-- arrival and leave, labelled as a barrier's at the rendezvous's code
#guard (graphR .sync).thr == [[.spawn 1, .arrive 2 0, .leave 2 0 (some 0), .rd 1 (0, 0) 1],
  [.wr 1 (0, 0) 1, .arrive 2 0, .leave 2 0 (some 0)]]
#guard (graphR .unsync).lab ⟨1, 1⟩ == some (.arrive 2 0 .unsync)
-- program order runs from the write to the read through the meeting only when the writer's
-- arrival synchronises: write, arrival, the main thread's leave, read
#guard decide ((graphR .sync).poStep ⟨1, 1⟩ ⟨0, 2⟩)
#guard poPathB (graphR .sync) 4 ⟨1, 0⟩ ⟨0, 3⟩
#guard !decide ((graphR .unsync).poStep ⟨1, 1⟩ ⟨0, 2⟩)
#guard !poPathB (graphR .unsync) 8 ⟨1, 0⟩ ⟨0, 3⟩
-- the main thread's synchronising arrival precedes the writer's leave, whatever the writer's kind
#guard decide ((graphR .sync).poStep ⟨0, 1⟩ ⟨1, 2⟩) &&
  decide ((graphR .unsync).poStep ⟨0, 1⟩ ⟨1, 2⟩)

/-- **`SlotsFirst`, decided**: no entry leaves a slot that a later entry arrives at, and none leaves
a slot a later drop must come before. -/
def slotsFirstB {E M : Type} : List (Ev E M) → Bool
  | [] => true
  | e :: L =>
    (match e.2.slotOut? with
      | none => true
      | some s => L.all fun d => decide (d.2.slotIn? ≠ some s)) &&
    L.all (fun d => e.2.leavesAfterDrop d.2 == false) && slotsFirstB L

/-- The decision is sound. -/
theorem slotsFirst_of_slotsFirstB {E M : Type} :
    ∀ {L : List (Ev E M)}, slotsFirstB L = true → SlotsFirst L
  | [], _ => slotsFirst_nil
  | e :: L, h => by
    simp only [slotsFirstB, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine slotsFirst_cons.mpr ⟨fun d hd => ⟨?_, h2 d hd⟩, slotsFirst_of_slotsFirstB h3⟩
    cases hs : d.2.slotIn? with
    | none => exact .inl rfl
    | some s' =>
      refine .inr ?_
      cases ho : e.2.slotOut? with
      | none => simp
      | some s =>
        rw [ho] at h1
        have := List.all_eq_true.mp h1 d hd
        rw [hs] at this
        intro h
        simp only [decide_eq_true_eq, ne_eq] at this
        exact this h.symm

-- a log that leaves the meeting before an arrival at it fails the check
#guard !slotsFirstB ([([], .rdv [1] (.gathered 0)), ([0], .rdv [1] (.meet 0 .sync))] :
  List (Ev Nat (Access (Nat × Nat) Nat Nat)))
-- so does one that leaves a later phase of a barrier before a drop logged at an earlier one
#guard !slotsFirstB ([([], .leave [1] 1 (some 0)), ([0], .drop [1] 0 .sync)] :
  List (Ev Nat (Access (Nat × Nat) Nat Nat)))

/-- `traceR kd` logs every arrival before the leaves of its slot. -/
theorem slotsFirst_traceR (kd : DropKind) : SlotsFirst (traceR kd) :=
  slotsFirst_of_slotsFirstB (by cases kd <;> decide)

/-- `traceR kd` has the pool's shape from the start with the main thread alone. -/
theorem shape_traceR (kd : DropKind) : LogShape cfg₀ (traceR kd) := by
  have step : ∀ (L : List (Ev Nat (Access (Nat × Nat) Nat Nat))) e, LogShape cfg₀ L →
      EvOk cfg₀ L e → LogShape cfg₀ (L ++ [e]) := fun L e hL he => hL.append fun A e' B' h => by
    cases A with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simpa using he
    | cons x A =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨-, h⟩ := h
      cases A <;> simp at h
  show LogShape cfg₀ ((((((([] ++ [_]) ++ [_]) ++ [_]) ++ [_]) ++ [_]) ++ [_]) ++ [_] ++ [_])
  refine step _ _ (step _ _ (step _ _ (step _ _ (step _ _ (step _ _ (step _ _ (step _ _
    (LogShape.nil _) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;>
    simp (config := { decide := true }) [EvOk, TagOk, PeOk, cfg₀]

/-- **The graph of the log has acyclic program order**, the meeting's edges included. -/
example (kd : DropKind) : Acyclic (graphR kd).po :=
  poolRunGraph_po_acyclic some some some (shape_traceR kd) (slotsFirst_traceR kd)
    (by cases kd <;> decide)

/-! ### The causal edges go forward in the run

The events that order nothing have causal edges (`Graph.cau`), with no visibility: the unordered
spawn of the agent precedes its write and its join, a spawn precedes the detach of its thread, the
detach precedes the failed join that found the thread detached, and the unsynchronised arrival
precedes the leave of its phase. Each goes from an earlier entry of the labelled run to a later one
(`poolRunGraph_cau_lt`, checked over every pair of entries). -/

#guard decide (graphAJ.cau ⟨0, 0⟩ ⟨1, 0⟩) && decide (graphAJ.cau ⟨0, 0⟩ ⟨0, 1⟩)
#guard decide ((poolRunGraph some some some traceAD 2).cau ⟨0, 0⟩ ⟨0, 1⟩)
#guard decide ((poolRunGraph some some some traceDJ 2).cau ⟨0, 0⟩ ⟨0, 1⟩) &&
  decide ((poolRunGraph some some some traceDJ 2).cau ⟨0, 1⟩ ⟨0, 2⟩)
#guard decide ((poolRunGraph some some some (traceU .unsync) 2).cau ⟨1, 1⟩ ⟨0, 2⟩) &&
  !decide ((poolRunGraph some some some (traceU .sync) 2).cau ⟨1, 1⟩ ⟨0, 2⟩)

/-- the labelled run of the agent that is joined -/
abbrev runAJ : LabRun Nat (Nat × Nat) Nat Nat := labelRun (PoolEv.lab some) (numLog traceAJ)
/-- the labelled run of the detach and the failed join after it -/
abbrev runDJ : LabRun Nat (Nat × Nat) Nat Nat := labelRun (PoolEv.lab some) (numLog traceDJ)
/-- the labelled run with the unsynchronised arrival -/
abbrev runU : LabRun Nat (Nat × Nat) Nat Nat :=
  labelRun (PoolEv.lab some) (numLog (traceU .unsync))

#guard (List.range runAJ.length).all fun x => (List.range runAJ.length).all fun y =>
  !decide (graphAJ.cau (runAJ.idAt x) (runAJ.idAt y)) || decide (x < y)
#guard (List.range runDJ.length).all fun x => (List.range runDJ.length).all fun y =>
  !decide ((poolRunGraph some some some traceDJ 2).cau (runDJ.idAt x) (runDJ.idAt y)) ||
    decide (x < y)
#guard (List.range runU.length).all fun x => (List.range runU.length).all fun y =>
  !decide ((poolRunGraph some some some (traceU .unsync) 2).cau (runU.idAt x) (runU.idAt y)) ||
    decide (x < y)

/-- Along every interleaving, a thread's observable history is its observable events in the graph
of the run. -/
example {l : List (Ev Nat (Access (Nat × Nat) Nat Nat))} {k : Cfg LS LS Nat Ctl Nat}
    (h : Reach progL (orc []) cfg₀ l k) (j : Tid) (hj : j.enc < 4) :
    (k.hist j).filterMap some = (cfg₀.hist j).filterMap some ++
      (poolRunGraph some some some l 4).obsThread j.enc :=
  h.obsThread some some some hj

/-- The hypotheses of `poolRunGraph_barE_lt` hold along every interleaving: the run's log puts
arrivals before the leaves of their slot (`Reach.slotsFirst`, from a start that agrees with the
empty log and whose pool objects are sound), and the graph's threads are those of the run
(`Reach.labelRun_tags_lt`). Message passing uses no barrier and no rendezvous, so no barrier edge
is exercised. -/
example {l : List (Ev Nat (Access (Nat × Nat) Nat Nat))} {k : Cfg LS LS Nat Ctl Nat}
    (h : Reach progL (orc []) cfg₀ l k) {x y : Nat}
    (hx : x < (labelRun (PoolEv.lab (Md := Nat) (X := Nat × Nat) (V := Nat) some)
      (numLog l)).length)
    (hy : y < (labelRun (PoolEv.lab (Md := Nat) (X := Nat × Nat) (V := Nat) some)
      (numLog l)).length)
    (hb : (poolRunGraph some some some l k.width).barE
      ((labelRun (PoolEv.lab some) (numLog l)).idAt x)
      ((labelRun (PoolEv.lab some) (numLog l)).idAt y)) : x < y :=
  poolRunGraph_barE_lt some some some
    (h.slotsFirst (Cfg.init_shapeInv lm₀ lm₀ ({ code := initT } : Ctl) : ShapeInv cfg₀ cfg₀ [])
      (Cfg.init_objsOk lm₀ lm₀ ({ code := initT } : Ctl) : cfg₀.ObjsOk))
    (h.labelRun_tags_lt some) hx hy hb

/-- Along every interleaving, the graph of the run has acyclic program order: the start agrees with
the empty log (`Cfg.init_shapeInv`) and its pool objects are sound (`Cfg.init_objsOk`). -/
example {l : List (Ev Nat (Access (Nat × Nat) Nat Nat))} {k : Cfg LS LS Nat Ctl Nat}
    (h : Reach progL (orc []) cfg₀ l k) :
    Acyclic (poolRunGraph (O := Nat) (K := Nat) some some some l k.width).po :=
  h.poolRunGraph_po_acyclic
    (Cfg.init_shapeInv lm₀ lm₀ ({ code := initT } : Ctl) : ShapeInv cfg₀ cfg₀ [])
    (Cfg.init_objsOk lm₀ lm₀ ({ code := initT } : Ctl) : cfg₀.ObjsOk) some some some

/-- Along every interleaving, program order and the causal edges of the graph of the run are
acyclic together: the log's shape checks each detach as it checks a join. -/
example {l : List (Ev Nat (Access (Nat × Nat) Nat Nat))} {k : Cfg LS LS Nat Ctl Nat}
    (h : Reach progL (orc []) cfg₀ l k) :
    Acyclic (Rel.union (poolRunGraph (O := Nat) (K := Nat) some some some l k.width).po
      (poolRunGraph (O := Nat) (K := Nat) some some some l k.width).cau) :=
  h.poolRunGraph_po_cau_acyclic
    (Cfg.init_shapeInv lm₀ lm₀ ({ code := initT } : Ctl) : ShapeInv cfg₀ cfg₀ [])
    (Cfg.init_objsOk lm₀ lm₀ ({ code := initT } : Ctl) : cfg₀.ObjsOk) some some some

end PoolMP

end FVM.Tests.Concurrency.PoolGraph.Basic
