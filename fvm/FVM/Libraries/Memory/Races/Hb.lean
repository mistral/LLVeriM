import FVM.Libraries.Concurrency.Pool.Basic
import FVM.Libraries.Concurrency.Model.Modes

/-!
# The clock pass: happens-before along a run, one event at a time

An executable happens-before over a run's events (`Ev E (Lab Md X V O)`), computed one event at a
time, so that a check can judge a run as it goes or once it ends: whether an earlier access happens
before a later one, and which accesses race (docs: races along a run, "How it works"). A graph model
states happens-before as a relation on a graph (`FVM.Libraries.Concurrency.Model`); this is a
computation over a run read as sequentially consistent, where a read reads the latest overlapping
write before it in the run.

* **Clocks** (`VClock T`): a thread's count of the accesses and ordering operations of each thread
  it has seen. An event of thread `t` stamped `k` happens before a point whose clock is `v` exactly
  when `k ≤ v.get t` (`VClock.sees`).
* **A thread's part** (`HbThr`): its clock, its clock at its last release fence (what a later
  atomic write of it releases), and the release clocks of the writes its atomic reads read (what
  its next acquire fence takes). Its transitions are the edges of one access or fence, by the
  mode classifiers (`ModeClass`): an acquire read takes the release clock of the write it reads
  (`HbThr.acquire`), an atomic read that does not acquire keeps it for its thread's next acquire
  fence; a release fence fixes what its thread's later atomic writes release (`HbThr.fence`); an
  atomic write releases its thread's clock if it releases, its last release fence's if not, and an
  atomic update also passes on what the write it reads released (`HbThr.release`); a plain write
  or update releases nothing.
* **The pass over a run** (`HbRun.step`, `hbAccs`): program order, spawn and join, the accesses'
  synchronisation of the previous item, and barrier phases (`HbCfg.bars`): each synchronising
  arrival at a phase happens before each leave of it, a true test of the phase included (the graph's
  label of the test, `PoolEv.lab`, is a leave of it too), and each synchronising drop
  (`DropKind.sync`) before each leave of the first phase it counts in, which the leave names
  (`PoolEv.leave`'s `d`, `Bar.dropsFrom`), as the graph's barrier edges do. A rendezvous's
  meetings (`Rdv`) synchronise alike: each synchronising arrival at meeting `(r, n)` happens before
  each leave of it, the meeting taking the place of a phase (along a run from a sound start, a
  rendezvous and a barrier never share an id, `PostUB.Reach.objsOk`). A quit
  of a rendezvous orders nothing here, whatever its kind: its event does not name the meetings it
  completes, and an edge left out only reports more races. A spawn or an arrival that orders nothing
  (`DropKind.unsync`), a silent drop, a detach, a barrier's creation and a fault order nothing. Only
  accesses of the exact same location (`HbCfg.same`) synchronise: a read whose write has another
  extent acquires nothing from it, and an update of another extent passes on nothing it read. A read
  may be marked as reading no write (`noSrc`); it then acquires nothing.
* **The language's readings** (`HbCfg`), where the pass read one way for every language, these
  three off by default (`HbCfg.default`, which orders barrier phases, `HbCfg.bars`): two accesses
  act together only when their modes are not apart (`HbCfg.apart`, `HbCfg.apartL`), so that scopes
  and proxies folded into apartness decide; a release continues through its thread's later atomic
  writes to its location (`HbCfg.relThread`), a release pattern in program order; a fence acquires
  and releases by the access kinds it orders (`HbCfg.fenceOrders`, `HbCfg.fenceAcq`,
  `HbCfg.fenceRel`), not by its mode's `acq` and `rel`.
* **Races** (`HbRec.races`, `hbPairs`): two accesses race when they overlap (`HbCfg.ov`), one
  writes, they do not act together (both atomic, of the exact same location, and not apart for the
  pass), and neither happens before the other.

Not here: a theorem relating the pass to a graph model's happens-before (tests compare them on
small runs, `FVM.Tests.Memory.Races.HbModel`: at the default readings it is RC11's with `rs20`,
except that a plain update continues no release sequence), which write a read reads from when the
run is not read as sequentially consistent, and the orders that memory allocation puts between
threads (docs: races along a run, "Limits").

**Credits.** Happens-before as a partial order on events is the "happened before" relation of
L. Lamport, "Time, Clocks, and the Ordering of Events in a Distributed System", CACM 1978. Its
computation with a clock of counts per thread, merged by the greater of each pair, is the vector
clocks of C. J. Fidge, "Timestamps in Message-Passing Systems That Preserve the Partial Ordering",
1988, and of F. Mattern, "Virtual Time and Global States of Distributed Systems", 1989; here the
threads share a memory and synchronise through it and the pool, in place of messages (docs:
credits, "Races along a run").

Everything is in the namespace `FVM.Memory.Races`, except `Lab.acc?`, which extends the labels of
`FVM.Concurrency.Graph` and is called with dot notation, so it keeps their namespace
`FVM.Concurrency`.
-/

namespace FVM.Memory.Races

open FVM.Concurrency

/-- A vector clock: a thread's count of the accesses and ordering operations of each thread it has
seen. -/
abbrev VClock (T : Type) := List (T × Nat)

namespace VClock

variable {T : Type} [BEq T]

/-- Thread `t`'s count. -/
def get (v : VClock T) (t : T) : Nat := ((v.find? (·.1 == t)).map (·.2)).getD 0

/-- Set thread `t`'s count. -/
def set (v : VClock T) (t : T) (n : Nat) : VClock T := (t, n) :: v.filter (·.1 != t)

/-- Thread `t` moves on: its own count grows by one. -/
def tick (v : VClock T) (t : T) : VClock T := v.set t (v.get t + 1)

/-- The pointwise maximum: what either has seen. -/
def join (a b : VClock T) : VClock T :=
  b.foldl (fun acc (t, n) => if acc.get t < n then acc.set t n else acc) a

/-- **The event of thread `t` stamped `k` happens before** the point whose clock is `v`. -/
def sees (v : VClock T) (t : T) (k : Nat) : Bool := k ≤ v.get t

end VClock

end FVM.Memory.Races

/-- The location, whether it writes, and the mode of a memory access (`none` for a fence and the
other labels). -/
def FVM.Concurrency.Lab.acc? {Md X V O : Type} : FVM.Concurrency.Lab Md X V O →
    Option (X × Bool × Md)
  | .rd m x _ => some (x, false, m)
  | .wr m x _ => some (x, true, m)
  | .upd m x _ _ => some (x, true, m)
  | _ => none

namespace FVM.Memory.Races

open FVM.Concurrency

/-- **A thread's part of happens-before**: its clock, its clock at its last release fence, and the
release clocks of the writes its atomic reads read, for its next acquire fence. -/
structure HbThr (T : Type) where
  /-- The thread's clock. -/
  clock : VClock T := []
  /-- Its clock at its last release fence (empty: none). -/
  relF : VClock T := []
  /-- The release clocks of the writes its atomic reads read, for its next acquire fence. -/
  acqP : VClock T := []
  deriving DecidableEq, Repr

namespace HbThr

variable {T Md : Type} [BEq T] [ModeClass Md]

/-- Thread `t` moves on. -/
def tick (l : HbThr T) (t : T) : HbThr T := { l with clock := l.clock.tick t }

/-- **A read of mode `m` of a write whose release clock is `r`**: taken at once if the read
acquires, kept for the thread's next acquire fence if it is atomic. -/
def acquire (l : HbThr T) (m : Md) (r : VClock T) : HbThr T :=
  if ModeClass.acq m then { l with clock := l.clock.join r }
  else if ModeClass.atomic m then { l with acqP := l.acqP.join r }
  else l

/-- **A fence that acquires when `acq` and releases when `rel`**, as the pass reads its mode
(`HbCfg.fenceAcq`, `HbCfg.fenceRel`): an acquire one takes what its thread's atomic reads read; a
release one fixes what its thread's later atomic writes release. -/
def fence (l : HbThr T) (acq rel : Bool) : HbThr T :=
  let l := if acq then { l with clock := l.clock.join l.acqP } else l
  if rel then { l with relF := l.clock } else l

/-- **The release clock of a write of mode `m`**, continuing `seq` (for an update, the release
clock of the write it reads, of the same location; empty for a write): its thread's clock if it
releases, its last release fence's if it is atomic, nothing if it is plain. -/
def release (l : HbThr T) (m : Md) (seq : VClock T) : VClock T :=
  if ModeClass.atomic m then ((if ModeClass.rel m then l.clock else []).join l.relF).join seq
  else []

end HbThr

/-- **How the pass reads locations, and the language's readings of synchronisation**: when two
locations overlap, when they are the exact same one, and whether barrier phases order; whether two
accesses act together only when their modes are not apart, whether a release continues through its
thread's later atomic writes to its location, and whether a fence orders by the pairs of access
kinds it orders. Each reading has a default, together `HbCfg.default` (docs: races along a
run, "What a language supplies"); the two readings of locations, `ov` and `same`, have no default.
-/
structure HbCfg (X : Type) where
  /-- Two locations overlap. **No default**, since locations are the language's: no reading of
  their overlap is neutral across languages. -/
  ov : X → X → Bool
  /-- Two locations are the exact same one (only those synchronise). **No default**, since
  locations are the language's: no reading of their identity is neutral across languages. -/
  same : X → X → Bool
  /-- A barrier phase's synchronising arrivals happen before its leaves, a synchronising drop
  before the leaves of the first phase it counts in, and a meeting's synchronising arrivals before
  its leaves. On by default (`HbCfg.default`). -/
  bars : Bool := true
  /-- Two atomic accesses of the exact same location act together only when their modes are not
  apart (`ModeClass.apart`, read in either order, `HbCfg.apartL`), so that a read acquires nothing
  from a write whose mode is apart from its own and two such atomic accesses race: a language whose
  scopes or proxies are folded into apartness (`FVM.Libraries.Concurrency.Model.Scope`) has them
  read. Off by default (`HbCfg.default`): atomic accesses of the exact same location act together
  whatever their modes. -/
  apart : Bool := false
  /-- A release continues through its thread's later atomic writes to the exact same location: such
  a write releases, besides what it releases itself, what its thread's latest atomic write there
  released, so that a release followed in program order by a strong write to its location
  synchronises with an acquire that reads the latter (a release pattern). Off by default
  (`HbCfg.default`): a write continues only what the write an update reads released (a release
  sequence of C++20). Unlike `RC11.rs11`, it also carries into a thread's later write what that
  thread's update passed on from another thread's release (`HbModel.relThread3`): with three
  threads it orders a write before a read that C11 leaves unordered, so with this reading on the
  pass can miss a race that C11 reports. -/
  relThread : Bool := false
  /-- A fence acquires and releases by the pairs of access kinds it orders (`ModeClass.orders`,
  `HbCfg.fenceAcq`, `HbCfg.fenceRel`) rather than by `ModeClass.acq` and `ModeClass.rel`. Off by
  default (`HbCfg.default`). -/
  fenceOrders : Bool := false

/-- **FVM's default readings of synchronisation**, at the language's readings of
locations (`ov`, `same`, which have no default): barrier phases order (`bars`); atomic accesses of
the exact same location act together whatever their modes (`apart`, `HbCfg.apartL_default`); a
write continues only what the write an update reads released (`relThread`: a write that is not an
update continues nothing, `HbRun.access_default`; an update continues what its source released,
`HbRun.access`); a fence acquires and releases as its mode does
(`fenceOrders`, `HbCfg.fenceAcq_default`, `HbCfg.fenceRel_default`). The field defaults give it:
`{ ov, same }` is `HbCfg.default ov same`. -/
abbrev HbCfg.default {X : Type} (ov same : X → X → Bool) : HbCfg X :=
  { ov, same, bars := true, apart := false, relThread := false, fenceOrders := false }

namespace HbCfg

variable {X Md V O : Type} [ModeClass Md] (c : HbCfg X)

/-- **Two accesses act apart for the pass**: when it reads apartness (`apart`), their modes are
apart (`Lab.apart`) in either order; never otherwise. For a mode type whose apartness is symmetric
(`ModeClass.ApartSymm`), either order is apartness itself. -/
def apartL (l l' : Lab Md X V O) : Bool := c.apart && (l.apart l' || l'.apart l)

/-- **A fence of mode `m` acquires, as the pass reads it**: by `ModeClass.orders` when the pass
reads fences so (`fenceOrders`), when the fence orders the reads before it with the reads and the
writes after it; otherwise when the mode acquires (`ModeClass.acq`). -/
def fenceAcq (m : Md) : Bool :=
  if c.fenceOrders then ModeClass.orders m .read .read && ModeClass.orders m .read .write
  else ModeClass.acq m

/-- **A fence of mode `m` releases, as the pass reads it**: by `ModeClass.orders` when the pass
reads fences so (`fenceOrders`), when the fence orders the reads and the writes before it with the
writes after it; otherwise when the mode releases (`ModeClass.rel`). -/
def fenceRel (m : Md) : Bool :=
  if c.fenceOrders then ModeClass.orders m .read .write && ModeClass.orders m .write .write
  else ModeClass.rel m

/-- **At the default (`HbCfg.default`), no two accesses act apart for the pass.** -/
theorem apartL_default (h : c.apart = false) (l l' : Lab Md X V O) : c.apartL l l' = false := by
  simp [apartL, h]

/-- **At the default (`HbCfg.default`), a fence acquires as its mode does.** -/
theorem fenceAcq_default (h : c.fenceOrders = false) (m : Md) :
    c.fenceAcq m = ModeClass.acq m := by
  simp [fenceAcq, h]

/-- **At the default (`HbCfg.default`), a fence releases as its mode does.** -/
theorem fenceRel_default (h : c.fenceOrders = false) (m : Md) :
    c.fenceRel m = ModeClass.rel m := by
  simp [fenceRel, h]

/-- **With the default fence classifier, reading fences by the kinds they order is reading them by
acquire and release**, for a mode type whose sequentially consistent modes acquire and release: the
default `orders` is read from them. -/
theorem fenceAcq_eq_of_orders (h : ∀ (m : Md) (k k' : AccKind), ModeClass.orders m k k' =
      (k.isMemory && k'.isMemory &&
        (ModeClass.sc m || (decide (k = .read) && ModeClass.acq m) ||
          (decide (k' = .write) && ModeClass.rel m))))
    (hsc : ∀ m : Md, ModeClass.sc m = true → ModeClass.acq m = true) (m : Md) :
    c.fenceAcq m = ModeClass.acq m := by
  unfold fenceAcq
  split
  · rw [h, h]
    cases hs : ModeClass.sc m <;> cases ha : ModeClass.acq m <;> simp_all [AccKind.isMemory]
  · rfl

/-- The release form of `fenceAcq_eq_of_orders`. -/
theorem fenceRel_eq_of_orders (h : ∀ (m : Md) (k k' : AccKind), ModeClass.orders m k k' =
      (k.isMemory && k'.isMemory &&
        (ModeClass.sc m || (decide (k = .read) && ModeClass.acq m) ||
          (decide (k' = .write) && ModeClass.rel m))))
    (hsc : ∀ m : Md, ModeClass.sc m = true → ModeClass.rel m = true) (m : Md) :
    c.fenceRel m = ModeClass.rel m := by
  unfold fenceRel
  split
  · rw [h, h]
    cases hs : ModeClass.sc m <;> cases hr : ModeClass.rel m <;> simp_all [AccKind.isMemory]
  · rfl

end HbCfg

/-- **An access as the pass keeps it**: its position among the run's accesses, its thread, the
thread's clock at it, its label, the clock a read synchronising with it acquires (a write's or an
update's; empty: none), and the position of the write it reads from. -/
structure HbRec (Md X V O : Type) where
  /-- The position among the run's memory events. -/
  pos : Nat
  /-- The thread. -/
  tid : Tid
  /-- The thread's clock at the access. -/
  clock : VClock Tid
  /-- The access. -/
  lab : Lab Md X V O
  /-- The clock released to a read that reads it. -/
  rel : VClock Tid := []
  /-- The position of the write it reads from (`none`: none, or `noSrc`). -/
  src : Option Nat := none

/-- **The state of the pass**: each thread's part, each barrier phase's clock (the join of its
arrivals'), the clock of the synchronising drops logged at each phase, the accesses so far and the
writes among them (latest first), and the next position. -/
structure HbRun (Md X V O : Type) where
  /-- Each thread's part. -/
  thr : List (Tid × HbThr Tid) := []
  /-- Each barrier phase's clock, by (barrier, phase), and each meeting's, by (rendezvous,
  meeting number). -/
  bars : List ((Tid × Nat) × VClock Tid) := []
  /-- the clock of the synchronising drops logged at each barrier phase, by (barrier,
  phase): apart from the arrivals', since a drop orders the leaves of the first phase it counts
  in, which may be a later one (`HbRun.leaveClock`). -/
  drops : List ((Tid × Nat) × VClock Tid) := []
  /-- The accesses so far, latest first. -/
  accs : List (HbRec Md X V O) := []
  /-- The writes and updates among them, latest first: where a read looks for its write. -/
  ws : List (HbRec Md X V O) := []
  /-- The next position. -/
  pos : Nat := 0

namespace HbRun

variable {Md X V O : Type} [ModeClass Md]

/-- Thread `t`'s part. -/
def get (s : HbRun Md X V O) (t : Tid) : HbThr Tid :=
  ((s.thr.find? (·.1 == t)).map (·.2)).getD {}

/-- Replace thread `t`'s part. -/
def put (s : HbRun Md X V O) (t : Tid) (l : HbThr Tid) : HbRun Md X V O :=
  { s with thr := (t, l) :: s.thr.filter (·.1 != t) }

/-- Barrier phase `p`'s clock. -/
def bar (s : HbRun Md X V O) (p : Tid × Nat) : VClock Tid :=
  ((s.bars.find? (·.1 == p)).map (·.2)).getD []

/-- The clock of the synchronising drops logged at barrier phase `p`. -/
def dropClock (s : HbRun Md X V O) (p : Tid × Nat) : VClock Tid :=
  ((s.drops.find? (·.1 == p)).map (·.2)).getD []

/-- **The clock a leave of phase `m` of barrier `b` takes.** It follows the drops `d`
names (`PoolEv.leave`): the phase's arrivals' clock, and with `d = some k` the clocks of the drops
logged at each phase from `k` to `m`, each of which first counts at `m`; with `none`, the phase's
count was named and no drop precedes the leave. -/
def leaveClock (s : HbRun Md X V O) (b : Tid) (m : Nat) : Option Nat → VClock Tid
  | none => s.bar (b, m)
  | some k =>
    (List.range' k (m + 1 - k)).foldl (fun v j => v.join (s.dropClock (b, j))) (s.bar (b, m))

/-- Thread `t` moves on. -/
def tick (s : HbRun Md X V O) (t : Tid) : HbRun Md X V O := s.put t ((s.get t).tick t)

/-- Thread `t` arrives at barrier phase `p`: the phase's clock takes its clock. -/
def arrive (s : HbRun Md X V O) (t : Tid) (p : Tid × Nat) : HbRun Md X V O :=
  let s := s.tick t
  { s with bars := (p, (s.bar p).join (s.get t).clock) :: s.bars.filter (·.1 != p) }

/-- Thread `t` makes a synchronising drop logged at barrier phase `p`: the phase's
drops' clock takes its clock. -/
def drop (s : HbRun Md X V O) (t : Tid) (p : Tid × Nat) : HbRun Md X V O :=
  let s := s.tick t
  { s with drops := (p, (s.dropClock p).join (s.get t).clock) :: s.drops.filter (·.1 != p) }

/-- **An access** `l` of thread `t` at the next position; `noSrc pos x` marks a read at `pos` of
`x` that reads nothing. A read acquires what the write it reads released when the two are of the
exact same location and do not act apart (`HbCfg.apartL`); a fence acquires and releases as the
configuration reads its mode (`HbCfg.fenceAcq`, `HbCfg.fenceRel`); an atomic write continues, when
the configuration says so (`HbCfg.relThread`), what its thread's latest atomic write to the exact
same location released. -/
def access (c : HbCfg X) (noSrc : Nat → X → Bool) (s : HbRun Md X V O) (t : Tid)
    (l : Lab Md X V O) : HbRun Md X V O :=
  let s := s.tick t
  let pos := s.pos
  -- the write a read reads: the latest overlapping one before it in the run, unless it reads
  -- nothing
  let src : Option (HbRec Md X V O) := match l.loc? with
    | some x =>
      if l.isR && !noSrc pos x then
        s.ws.find? fun a => match a.lab.loc? with
          | some y => c.ov y x
          | none => false
      else none
    | none => none
  -- what it acquires or continues: only from a write of the exact same location that does not
  -- act apart from it
  let sync : VClock Tid := match src, l.loc? with
    | some w, some x => match w.lab.loc? with
      | some y => if c.same y x && !c.apartL w.lab l then w.rel else []
      | none => []
    | _, _ => []
  -- what a write continues of its thread's own releases: what the thread's latest atomic write to
  -- the exact same location released, when the configuration continues releases so
  let cont : VClock Tid := match l.loc? with
    | some x =>
      if c.relThread && l.isW then
        ((s.ws.find? fun a => a.tid == t && a.lab.md ModeClass.atomic && match a.lab.loc? with
            | some y => c.same y x
            | none => false).map (·.rel)).getD []
      else []
    | none => []
  let th := s.get t
  let th := match l with
    | .fence m => th.fence (c.fenceAcq m) (c.fenceRel m)
    | .rd m .. | .upd m .. => th.acquire m sync
    | _ => th
  let s := s.put t th
  let rel : VClock Tid := match l with
    | .wr m .. => th.release m cont
    | .upd m .. => th.release m (sync.join cont)
    | _ => []
  let a : HbRec Md X V O := ⟨pos, t, th.clock, l, rel, src.map (·.pos)⟩
  { s with accs := a :: s.accs, ws := if l.isW then a :: s.ws else s.ws, pos := pos + 1 }

/-- **At the default (`HbCfg.default`), a write continues no release of its thread**
(`HbCfg.relThread = false`): the record of a write releases what its thread releases itself
(`HbThr.release`), with nothing continued. It covers the writes that are not updates; an update
continues, besides, what the write it reads released (`HbRun.access`). -/
theorem access_default {c : HbCfg X} (h : c.relThread = false) (noSrc : Nat → X → Bool)
    (s : HbRun Md X V O) (t : Tid) (m : Md) (x : X) (v : V) :
    (s.access c noSrc t (.wr m x v)).accs.head?.map (·.rel) =
      some (((s.tick t).get t).release m []) := by
  simp [access, h, Lab.loc?]

/-- **One pool event**: an access; a synchronising spawn (the child starts with its parent's
clock); a join (the joiner takes the joined thread's clock); a synchronising arrival at a barrier
phase (the phase's clock takes the thread's), or a synchronising drop logged at it (the phase's
drops' clock takes the thread's); a leave of a phase, or a true test of it, which leaves it as a
wait does (the thread takes the phase's clock, and the clocks of the drops the leave follows,
`leaveClock`); the same for an arrival at a rendezvous's meeting and the
leave of it, the meeting `(r, n)` in the place of the phase. A spawn that orders nothing (`DropKind.unsync`: the child
starts with no clock from its parent), an unsynchronised arrival or drop, a detach, a barrier's
creation, a fault and the thread's own events order nothing.

The pool emits every arrival at a phase before any leave of it (`ArrivesFirst`), and every drop
logged at a phase before any leave of it and of every later phase (`DropsFirst`, `ArriveInv.drops`;
`PostUB.Reach.arriveInv` carries both: a leave waits for its phase to complete, and a completed
phase never reopens), so the clocks at a leave join all its arrivals' and drops' clocks. So
does a rendezvous every arrival at a meeting before the leaves of it: a leave waits for the
meeting's result, and no arrival joins a meeting that has one (`Rdv.meet_fresh`; along a run,
`SlotsFirst`). A quit, an unsynchronised arrival at a meeting and a rendezvous's creation order
nothing. -/
def step {E : Type} (c : HbCfg X) (noSrc : Nat → X → Bool) (s : HbRun Md X V O) :
    Ev E (Lab Md X V O) → HbRun Md X V O
  | (t, .mem l) => s.access c noSrc t l
  | (t, .spawn u .sync) => let s := s.tick t; s.put u { clock := (s.get t).clock }
  | (_, .spawn _ .unsync) => s
  | (t, .join u) =>
    let s := s.tick t
    s.put t { s.get t with clock := (s.get t).clock.join (s.get u).clock }
  | (t, .arrive b n .sync _) => if c.bars then s.arrive t (b, n) else s
  | (_, .arrive _ _ .unsync _) => s
  | (t, .drop b n .sync) => if c.bars then s.drop t (b, n) else s
  | (t, .leave b n d) =>
    if c.bars then
      let s := s.tick t
      s.put t { s.get t with clock := (s.get t).clock.join (s.leaveClock b n d) }
    else s
  | (t, .test b _ (some n) d) =>
    if c.bars then
      let s := s.tick t
      s.put t { s.get t with clock := (s.get t).clock.join (s.leaveClock b n d) }
    else s
  | (t, .rdv r (.meet n .sync)) => if c.bars then s.arrive t (r, n) else s
  | (t, .rdv r (.gathered n)) =>
    if c.bars then
      let s := s.tick t
      s.put t { s.get t with clock := (s.get t).clock.join (s.bar (r, n)) }
    else s
  | _ => s

end HbRun

variable {Md X V O : Type} [ModeClass Md]

/-- **The accesses of a run** with their clocks, oldest first (`HbRun.step`). -/
def hbAccs {E : Type} (c : HbCfg X) (noSrc : Nat → X → Bool)
    (evs : List (Ev E (Lab Md X V O))) : List (HbRec Md X V O) :=
  ((evs.foldl (HbRun.step c noSrc) {}).accs).reverse

namespace HbRec

/-- `a` happens before `b`. -/
def hb (a b : HbRec Md X V O) : Bool := a.pos != b.pos && (b.clock.sees a.tid (a.clock.get a.tid))

/-- **`a` and `b` race**: they overlap, one writes, they do not act together (both atomic, of the
exact same location, and not apart for the pass, `HbCfg.apartL`), and neither happens before the
other. -/
def races (c : HbCfg X) (a b : HbRec Md X V O) : Bool :=
  a.pos != b.pos &&
    match a.lab.loc?, b.lab.loc?, a.lab.mode?, b.lab.mode? with
    | some x, some y, some ma, some mb =>
      c.ov x y && (a.lab.isW || b.lab.isW) &&
        !(ModeClass.atomic ma && ModeClass.atomic mb && c.same x y && !c.apartL a.lab b.lab) &&
          !a.hb b && !b.hb a
    | _, _, _, _ => false

end HbRec

/-- **The data races among the accesses `as`** (oldest first), as pairs (earlier, later), in the
log order of the later one. -/
def hbPairs (c : HbCfg X) (as : List (HbRec Md X V O)) : List (HbRec Md X V O × HbRec Md X V O) :=
  as.flatMap fun b => ((as.takeWhile (·.pos < b.pos)).filter (·.races c b)).map (·, b)

end FVM.Memory.Races
