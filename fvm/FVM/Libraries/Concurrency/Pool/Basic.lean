import FVM.Core.Trace.Map
import FVM.Core.Memory.ProgUnknown
import FVM.Libraries.Concurrency.Pool.Tid
import FVM.Libraries.Concurrency.Pool.Barrier.Rendezvous

/-!
# The pool of threads: configurations and moves

Threads share one memory state `μ`; each thread runs `SemM` steps on its own language state `σ`,
which reaches the shared memory through the lens `L : Lens σ μ` (the thread's own state, such as
which writes it has seen or its frames, lives in `σ` behind a second lens disjoint from `L`,
`FVM.Core.Memory.Thread`). A thread is a step function `step i : C → SemM ε σ E (Next σ μ C R)`, the
shape of the body of `FVM.iter` with pool requests added: one call is one atomic step of the pool
(docs: pool, "Programs and pool configurations"). Holds:

1. The vocabulary (docs: pool, "Moves and pool requests"): a thread's status (`Status`:
   running, finished with a result, blocked with the reason `Wait`), the end of a step (`Next`: go
   on, finish, `spawn`, block), their controls mapped by an embedding (`Next.mapCtl`), the pool's
   events (`PoolEv`, tagged with the thread as `Tid × PoolEv E M`), the pool's faults (`Fault`).
2. Configurations (`Cfg`: the shared memory once, then the threads in creation order, each with
   its id, language state, status, history, whether it has been joined or detached and how many
   threads and barriers it has created, then the barrier objects), thread ids (`Tid`, `Pool.Tid`:
   the `k`-th thread or barrier a thread creates has the parent's id extended by `k`, so ids do not
   depend on the interleaving), a thread found by its id (`Cfg.get`), a barrier by its id
   (`Cfg.bar?`), and the pool's oracle (`POrc`: one `Orc` per thread id and the scheduler; compiled
   code reads a recorded scheduler through an array, `POrc.ofList_eq_ofListArray`, and
   `POrc.ofListOnce` builds the oracles of the threads it lists once).
3. One move of thread `i` (`move`): its step run at its own oracle, then the request answered;
   or, for a blocked thread, its wake-up. Its events: the thread's own events, the memory events
   the hook `ext` reads off the memory before and after the step, the pool's own event, such as
   `spawn`, `join` or `detach`. A move answers a run of the trace base (`MoveT`): a fault keeps
   the state the faulting move left (for a step that ends in an error or blocks on a join of
   itself, the step's memory, language state and events, the thread's status unchanged; for a
   wake-up or a barrier operation that fails, the configuration as it was).

Reachability and the scheduler-driven pool step are in `Pool.Reach`.

Each thread reads its own `Orc` (`POrc.thr i`): two threads with separate counters on one oracle
would read the same indices, so their choices would be correlated (docs: effects layer,
"Reading an oracle by index"). The pool's oracle gives each thread id an oracle of its own, and a
re-interleaving keeps the ids, so a thread reads the same choices along every interleaving.

**A bad join is an event.** A join of a thread that does not exist, of the joining thread itself,
or of a thread joined or detached already is a fault (`Fault.join`), as is a detach of a thread
that does not exist or was joined or detached already, and the faulting move emits an event that
names the joined thread and says why the join failed (`PoolEv.badJoin`, `JoinFail`; `Fault.evs`).
A join of another thread blocks whether that thread exists or not, and its wake-up decides: so the
log shows which thread a join named and when, and why it is bad is decided by the `spawn`, `join`
and `detach` events before it (`Reach.join_bad`, `Pool.Run`; docs: pool, "Errors and their
kinds"). The wake-up comes as soon as the pool can decide: at once when the thread does not exist
or is detached, finished or not, so a join of a detached thread that never finishes still faults;
at the thread's end otherwise. **Two joins of one thread at once are a fault**: a join of a thread
that has not finished faults as soon as another thread waits to join it too (`JoinFail.pending`,
`Cfg.joinPending`), so a second join of a thread that never finishes faults; once the thread has
finished, the first join served gets its result and the other faults as a join of a joined thread.
Whether another join is pending is read off the other threads' waits, which no event shows, so that
fault's event is about every thread (`JoinFail.global`), as a stuck pool's is (docs: pool,
"Waits").

**Barriers** (`Pool.Barrier.Basic`; docs: pool, "Barriers in the pool"). A step requests a
barrier operation by blocking on it (`Wait.bar`: create, arrive, drop, test, free), so the step reads
only its thread's own state; the thread's next move answers the request (`Cfg.barMove`), reading and
changing the barrier, with one event: `newBar` (the barrier's id is the creator's next child,
`Thr.next`), `arrive b n kd a` (an arrival `a` of kind `kd` at phase `n`, as the barrier read it,
`BarArr`: its key and the count it names; after it the thread waits for the phase to complete, or goes on if the arrival does not wait,
`ArrOpt`), `drop b n kd` (a drop logged at phase `n`, the first phase it may count in, of the kind
`kd` the request carries, `DropKind`), or a fault's `badBar b why`. A thread waiting for a phase
that has completed leaves it with the event `leave b n d`, where `d` names the synchronising drops
the leave follows (`Bar.dropsFrom`). A test of a phase (`BarReq.test`) never waits: it has the event
`test b n r d` for the barrier's phase `n` and its answer `r`, the phase `m` it found completed
(`some m`), which it leaves as a wait does, with `d` as a leave of `m` has it, or `none`. A free
(`BarReq.free`) has the event `free b`, and marks the barrier freed (`Bar.freed`): every later
arrival, drop, test or free of it faults. **A pool stuck with a thread at a strict barrier is
undefined behaviour**: when no thread can move otherwise (`Cfg.stuck`), such a thread faults
(`BarFail.stuck`); another deadlock is a stop.

**What a step must keep to** (docs: pool, "Atomic steps"). A step is atomic: no other thread
runs during it. So an instance whose step makes several accesses to shared memory loses the
interleavings between them; it keeps to at most one shared access per step, or states what it loses
(such as a block copy, the copy of an argument passed by value, or a call into external code, each
several accesses in one step). A settled read of the global part (`readSettled`; docs: memory layer,
"Settled reads of the global part") is not a shared access: every successful request of another
thread keeps its defined value (`readSettled_steps`), so making it inside a step loses no
interleaving; unknown code makes no other read of the shared memory outside the handler (`ViaRun`,
`MemBlind`). A step that diverges makes the pool diverge (`Cfg.answerT`) with the thread's own
events only: its memory events are read off the memory after the step (`ext`), and there is no
after, so a diverging step emits none of them. Within one step, the thread's own events come first,
then its memory events, then its `spawn`: that order is a convention of the trace, not the program's
order, and a model of runs must not read program order between an own event and a memory event of
the same step.

**Credits.** The seeded scheduler (`seedSched`) draws its answers from splitmix64, S. Vigna's
fixed-increment form (2015) of the generator SplitMix of G. L. Steele Jr., D. Lea and C. H. Flood,
"Fast Splittable Pseudorandom Number Generators", OOPSLA 2014: their golden gamma (`seedGolden`),
and the mixing function they call `mix64variant13`, D. Stafford's variant 13 of MurmurHash3's
finaliser (`seedMix`) (docs: credits, "The pool").
-/

namespace FVM.Concurrency

open FVM FVM.Memory

/-! ## Vocabulary -/

/-- Why a blocked thread waits, with the control it resumes at: a join, a predicate on the
shared memory `μ`, a barrier, or a detach (docs: pool, "Waits").

`cond p k` is the generic blocking reason of a lock, a condition variable or a one-time
initialisation: the thread is not ready while `p` is false of the shared memory, and resumes at
`k` once it holds (`Cfg.resume`). The predicate is a scheduling condition, not an access: it emits
no event, and the instance re-does the access that blocked (the retried read-modify-write of a
lock) as a step of its own, so the predicate hides no access: every access the thread makes is a
request in one of its steps. A predicate the instance never makes true again is a deadlock: the
thread stays blocked, and the pool stops when no thread can move.

`bar r` is a barrier request or a wait at a barrier (`BarReq`): a request (create, arrive, drop)
is answered by the thread's next move, which reads and changes the barrier object
(`Cfg.barMove`); an arrival leaves the thread waiting for its phase to complete if it waits
(`ArrOpt.wait`), and running otherwise.

`detach t k` gives up the right to join thread `t`: `t`'s end is then nobody's to join, and a join
of `t` faults, whether `t` has finished or not (`Cfg.joinWakes`). Like a barrier request, it waits
for nothing: the thread's next move answers it (`Cfg.resume`), reading and changing `t`'s entry. A
thread may detach itself. -/
inductive Wait (μ C R : Type) where
  /-- until thread `t` has finished, or is detached, or another thread waits to join it too
  before it has finished, the last two making the join a fault; `k` is the control resumed with
  its result -/
  | join (t : Tid) (k : R → C)
  /-- until `p` holds of the shared memory; `k` is the control resumed -/
  | cond (p : μ → Bool) (k : C)
  /-- a barrier or rendezvous request, or a wait for a barrier's phase or a rendezvous's meeting
  to complete -/
  | bar (r : BarReq C)
  /-- a detach of thread `t`, answered by the thread's next move; `k` is the control resumed -/
  | detach (t : Tid) (k : C)

/-- A thread's status: running at a control, finished with a result, or blocked. -/
inductive Status (μ C R : Type) where
  /-- running: its next step starts at control `c` -/
  | run (c : C)
  /-- finished with result `r`, which a join hands to the joiner -/
  | done (r : R)
  /-- blocked until `w` is resolved; it takes no step meanwhile -/
  | blocked (w : Wait μ C R)

/-- **Where an arrival leaves its thread** (`Cfg.barMove`): waiting for the phase `n` of barrier
`b` it arrived in, to resume at `c` once the phase completes, if the arrival waits (`a.wait`); else
running at `c` at once. -/
def ArrOpt.after {μ C R : Type} (a : ArrOpt) (b : Tid) (n : Nat) (c : C) : Status μ C R :=
  if a.wait then .blocked (.bar (.phase b n c)) else .run c

/-- An arrival that waits leaves its thread waiting for its phase. -/
@[simp] theorem ArrOpt.after_wait {μ C R : Type} {a : ArrOpt} (h : a.wait = true) (b : Tid)
    (n : Nat) (c : C) :
    a.after (μ := μ) (R := R) b n c = .blocked (.bar (.phase b n c)) := by
  simp [ArrOpt.after, h]

/-- An arrival that does not wait leaves its thread running. -/
@[simp] theorem ArrOpt.after_go {μ C R : Type} {a : ArrOpt} (h : a.wait = false) (b : Tid)
    (n : Nat) (c : C) :
    a.after (μ := μ) (R := R) b n c = .run c := by
  simp [ArrOpt.after, h]

/-- The end of one thread step: go on at a control, finish with a result, ask the pool for a new
thread (`spawn c₀ s₀ k kd`: the child starts at control `c₀` in language state `s₀`, whose memory
component is not read; the parent resumes at `k` applied to the child's id), or block.

A spawn's kind `kd` (`DropKind`) says whether the spawn orders the parent's earlier events before
the child's events (`sync`, the default: a thread's creation) or orders nothing (`unsync`: a
thread that runs beside its issuer, such as a memory copy carried out in the background, whose
events the spawn does not order after the issuer's earlier ones). The pool treats both alike: the
child exists only after its spawn, in every run. The spawn's event carries the kind
(`PoolEv.spawn`), and a model of runs reads it there. -/
inductive Next (σ μ C R : Type) where
  /-- go on: the thread's next step starts at control `c` -/
  | cont (c : C)
  /-- the thread finishes with result `r` -/
  | done (r : R)
  /-- a new thread starts at `c₀` in state `s₀`, a spawn of kind `kd` (by default, one that
  orders the parent's earlier events before the child's); the parent resumes at `k` of the child's
  id -/
  | spawn (c₀ : C) (s₀ : σ) (k : Tid → C) (kd : DropKind := .sync)
  /-- the thread blocks for reason `w`; a join of itself faults at once (`Next.fault`), a join of
  a thread that does not exist or is detached at its wake-up (`Cfg.resume`) -/
  | block (w : Wait μ C R)

/-! ### Mapping the controls

A program whose controls embed another's (the controls of a thread run inside a larger program,
beside controls of its own) passes the inner program's step ends on with their controls mapped by
the embedding: every control the thread may resume at, and nothing else. The language state, the
shared memory and the results are kept. -/

/-- A wait with its controls mapped by `f`. -/
def Wait.mapCtl {μ C D R : Type} (f : C → D) : Wait μ C R → Wait μ D R
  | .join t k => .join t (f ∘ k)
  | .cond p k => .cond p (f k)
  | .bar r => .bar (r.mapCtl f)
  | .detach t k => .detach t (f k)

/-- A thread's status with its controls mapped by `f`. -/
def Status.mapCtl {μ C D R : Type} (f : C → D) : Status μ C R → Status μ D R
  | .run c => .run (f c)
  | .done r => .done r
  | .blocked w => .blocked (w.mapCtl f)

/-- **A step's end with its controls mapped by `f`**: the control it goes on at, a spawned
thread's first control and the controls its parent may resume at, a wait's (`Wait.mapCtl`). -/
def Next.mapCtl {σ μ C D R : Type} (f : C → D) : Next σ μ C R → Next σ μ D R
  | .cont c => .cont (f c)
  | .done r => .done r
  | .spawn c₀ s₀ k kd => .spawn (f c₀) s₀ (f ∘ k) kd
  | .block w => .block (w.mapCtl f)

section MapCtl

variable {σ μ C D F R : Type}

/-- Mapping a wait's controls by the identity keeps it. -/
@[simp] theorem Wait.mapCtl_id (w : Wait μ C R) : w.mapCtl id = w := by
  cases w with
  | bar r => simp only [Wait.mapCtl, BarReq.mapCtl_id]
  | _ => rfl

/-- Mapping a wait's controls by `f`, then by `g`, maps them by `g ∘ f`. -/
@[simp] theorem Wait.mapCtl_mapCtl (f : C → D) (g : D → F) (w : Wait μ C R) :
    (w.mapCtl f).mapCtl g = w.mapCtl (g ∘ f) := by
  cases w with
  | bar r => simp only [Wait.mapCtl, BarReq.mapCtl_mapCtl]
  | _ => rfl

/-- Mapping a status's controls by the identity keeps it. -/
@[simp] theorem Status.mapCtl_id (s : Status μ C R) : s.mapCtl id = s := by
  cases s with
  | blocked w => simp only [Status.mapCtl, Wait.mapCtl_id]
  | _ => rfl

/-- Mapping a status's controls by `f`, then by `g`, maps them by `g ∘ f`. -/
@[simp] theorem Status.mapCtl_mapCtl (f : C → D) (g : D → F) (s : Status μ C R) :
    (s.mapCtl f).mapCtl g = s.mapCtl (g ∘ f) := by
  cases s with
  | blocked w => simp only [Status.mapCtl, Wait.mapCtl_mapCtl]
  | _ => rfl

/-- Mapping a step end's controls by the identity keeps it. -/
@[simp] theorem Next.mapCtl_id (n : Next σ μ C R) : n.mapCtl id = n := by
  cases n with
  | block w => simp only [Next.mapCtl, Wait.mapCtl_id]
  | _ => rfl

/-- Mapping a step end's controls by `f`, then by `g`, maps them by `g ∘ f`. -/
@[simp] theorem Next.mapCtl_mapCtl (f : C → D) (g : D → F) (n : Next σ μ C R) :
    (n.mapCtl f).mapCtl g = n.mapCtl (g ∘ f) := by
  cases n with
  | block w => simp only [Next.mapCtl, Wait.mapCtl_mapCtl]
  | _ => rfl

end MapCtl

/-- **Why a join or a detach fails**: it names the joining thread itself (a join only), a thread
not created yet, a thread joined already, a thread detached already, or (a join only) a thread
another thread waits to join too. -/
inductive JoinFail where
  /-- the joining thread names itself -/
  | self
  /-- the named thread does not exist yet -/
  | absent
  /-- the named thread has been joined already -/
  | joined
  /-- the named thread has been detached: its end is nobody's to join -/
  | detached
  /-- another thread waits to join the named thread, which has not finished: two joins of one
  thread at once (a join only, `Cfg.joinPending`) -/
  | pending
  deriving DecidableEq, Repr

/-- **Whether a join fault reads every thread**: a join that faults because another join of its
thread is pending (`JoinFail.pending`) reads the other threads' waits (`Cfg.joinPending`), which
no event shows, so its event is about every thread and barrier (`PoolEv.global`), as a stuck pool's
fault is (`BarFail.global`). The other reasons read the joined thread only. -/
def JoinFail.global : JoinFail → Bool
  | .pending => true
  | _ => false

/-- An event of the pool, tagged with its thread as `Tid × PoolEv E M`: a thread's own trace
event, a memory event (`ext`), the creation of thread `t`, the join of thread `t`, a failed join or
detach, the detach of thread `t`, the barrier events: a barrier's creation, an arrival at a
phase, the leave of a completed phase, a test of a phase, a member's drop, a barrier's free, a
barrier or rendezvous fault; and the rendezvous events (`RdvEv`). -/
inductive PoolEv (E M : Type) where
  /-- an event the thread's step emitted itself -/
  | ev (e : E)
  /-- a memory event, read off the memory around the step by the hook `ext` -/
  | mem (m : M)
  /-- the tagged thread created thread `t`, a spawn of kind `kd` (by default, one that orders the
  tagged thread's earlier events before `t`'s) -/
  | spawn (t : Tid) (kd : DropKind := .sync)
  /-- the tagged thread joined thread `t`: received its result -/
  | join (t : Tid)
  /-- the tagged thread's join or detach of thread `t` failed for the reason `why`, a fault
  (`Fault.evs`, `Cfg.resume`) -/
  | badJoin (t : Tid) (why : JoinFail)
  /-- the tagged thread detached thread `t`: `t`'s end is nobody's to join -/
  | detach (t : Tid)
  /-- the tagged thread created barrier `b` -/
  | newBar (b : Tid)
  /-- the tagged thread arrived at phase `n` of barrier `b`, an arrival of kind `kd` (by default,
  a synchronising one), the arrival `a` as the barrier read it (by default, key `[]` naming no
  count): whether two arrivals of a phase commute depends on what the barrier reads of them
  (`BarOp.commute`) -/
  | arrive (b : Tid) (n : Nat) (kd : DropKind := .sync) (a : BarArr := { key := [] })
  /-- the tagged thread left phase `n` of barrier `b`, which had completed; `d` says which
  synchronising drops it follows, as the barrier knows when the thread leaves (`Bar.dropsFrom`):
  `none` when an arrival named the phase's count, which counted no member gone; `some k` for the
  drops logged at a phase from `k` to `n`, each of which first counted as arrived at `n` -/
  | leave (b : Tid) (n : Nat) (d : Option Nat)
  /-- the tagged thread tested barrier `b`, at phase `n`, without waiting (`BarReq.test`): it found
  the phase it selected completed, phase `m` (`some m`), which it leaves as a wait for that phase
  does, or selected no completed phase (`none`), which orders nothing: a false answer, or the true
  answer of a test of the odd parity at phase `0` when the language reads the barrier as starting
  after a completed phase (`BarSel.parity`, `Bar.answer`). With `some m`, `d` says which
  synchronising drops the test follows, as for a leave of `m` (`PoolEv.leave`); with `none`, it is
  `none` and read by nothing. The event names the barrier, which the test reads, whatever the
  answer -/
  | test (b : Tid) (n : Nat) (m : Option Nat) (d : Option Nat)
  /-- the tagged thread left the members of barrier `b` for good, a drop of kind `kd` logged at
  phase `n`, the first phase it may count in: the barrier's phase, or the next one when the thread
  had arrived in it (`Bar.dropPhase`) -/
  | drop (b : Tid) (n : Nat) (kd : DropKind)
  /-- the tagged thread freed barrier `b` (`BarReq.free`): every later arrival, drop, test or free
  of it faults -/
  | free (b : Tid)
  /-- the tagged thread's operation on barrier `b` failed for the reason `why`, a fault
  (`Cfg.barMove`); also a rendezvous's fault, `b` naming the rendezvous (`Cfg.rdvMove`) -/
  | badBar (b : Tid) (why : BarFail)
  /-- a rendezvous event of the tagged thread at rendezvous `r` (`RdvEv`, `Cfg.rdvMove`) -/
  | rdv (r : Tid) (e : RdvEv)
  deriving DecidableEq, Repr

/-- The pool's events, tagged with their thread. -/
abbrev Ev (E M : Type) := Tid × PoolEv E M

/-- What stops a pool: a thread's step ends in its error `e`, a thread joins `t`, which is not
an existing other thread, has been joined or detached already, or has not finished while another
thread waits to join it too, or detaches a `t` that does not exist or has been joined or detached
already, or a thread's operation on a barrier or a rendezvous fails.
Joining is not idempotent: the result and the resources the child returns go to one joiner, so a
second join is a fault, never a second copy (docs: pool, "Errors and their kinds"). A join fault
carries its reason (`JoinFail`) and a barrier fault its own (`BarFail`), so that a language gives
each reason its kind (`PoolKinds`, by default `PoolKinds.default`; `Fault.kind`). -/
inductive Fault (ε : Type) where
  /-- a thread's step ended in its error `e` -/
  | err (e : ε)
  /-- a thread joined or detached `t`, which it may not, for the reason `why` (`JoinFail`): itself
  (for a join), a thread that does not exist, a thread joined or detached already, or (for a join)
  a thread another thread waits to join too -/
  | join (t : Tid) (why : JoinFail)
  /-- a thread's operation on barrier or rendezvous `b` failed for the reason `why` (`BarFail`) -/
  | bar (b : Tid) (why : BarFail)
  deriving DecidableEq, Repr

/-- **The events a fault of thread `i` adds** to those of its step: a join of itself, so that
the log shows it (`Next.fault`: a step faults only on a self-join; a wake-up emits its own failed
join, `Cfg.resume`); nothing for a thread's error. -/
def Fault.evs {ε E M : Type} (i : Tid) : Fault ε → List (Ev E M)
  | .err _ => []
  | .join t _ => [(i, .badJoin t .self)]
  | .bar _ _ => []

/-! ## Configurations -/

/-- One thread's entry: its id, its language state (the memory component is not read: the thread
sees `L.set mem st`), its status, its own events so far, whether a thread has joined it or detached
it, and how many threads, barriers and rendezvous it has created (the index of its next creation,
`Thr.next`). -/
structure Thr (σ μ E C R : Type) where
  /-- the thread's id: its parent's extended by its index among the parent's creations -/
  id : Tid
  /-- the language state; its memory component is not read, the thread sees the shared memory in
  its place (`Cfg.stateOf`) -/
  st : σ
  /-- running, finished or blocked -/
  status : Status μ C R
  /-- the thread's own events so far, oldest first -/
  hist : List E := []
  /-- whether a thread has joined this one; a second join is a fault -/
  joined : Bool := false
  /-- whether a thread has detached this one: its end is nobody's to join, and a join of it or a
  second detach is a fault -/
  detached : Bool := false
  /-- how many threads, barriers and rendezvous this one has created -/
  kids : Nat := 0

/-- The id thread `th` gives the next thread, barrier or rendezvous it creates: spawns and the
creations of objects are numbered together, so an object's id is no thread's. -/
def Thr.next {σ μ E C R : Type} (th : Thr σ μ E C R) : Tid := th.id.child th.kids

/-- A pool configuration: the shared memory once, the threads in creation order, each found by its
id (`Cfg.get`), and the barrier and rendezvous objects, each found by its id (`Cfg.bar?`,
`Cfg.rdv?`). -/
structure Cfg (σ μ E C R : Type) where
  /-- the shared memory, the one copy every thread reads and writes -/
  mem : μ
  /-- the threads, in creation order; a thread is named by its id, not its index in the list -/
  thr : List (Thr σ μ E C R)
  /-- the barriers, in creation order; a barrier is named by its id -/
  bars : List Bar := []
  /-- the rendezvous objects, in creation order; one is named by its id -/
  rdvs : List Rdv := []

/-- The pool's oracle: one `Orc` per thread id, and the scheduler's choice at each pool step. -/
structure POrc where
  /-- thread `t`'s own oracle, so that two threads never read the same choices -/
  thr : Tid → Orc
  /-- the scheduler's answer at pool step `n`, an index into the ready threads (`Cfg.pick`) -/
  sched : Nat → Nat

/-- **The pool oracle of recorded answers**: thread `t` answers from its two lists `thr t`
(`Orc.ofList`), the scheduler at step `n` from `sched`'s `n`-th entry, zero past the lists' ends.
A pool run whose threads read their oracles at counters of their own is replayed at the answers
its threads read (`Reach.replay`, `Pool.Replay`). Compiled code builds a thread's oracle from its
lists again each time a run reads `thr t`, at each of the thread's steps: code that runs a replay
calls `POrc.replay` (`Reach.at_replay`), or `POrc.ofListOnce` given the threads' ids, which build
each thread's oracle once. -/
def POrc.ofList (thr : Tid → List Nat × List Nat) (sched : List Nat) : POrc :=
  ⟨fun t => Orc.ofList (thr t).1 (thr t).2, fun n => sched.getD n 0⟩

/-- **`POrc.ofList` with the scheduler's list read through an array** (compiled code only,
`POrc.ofList_eq_ofListArray`): the list turned into an array once, so that each answer takes
constant time where `List.getD` walks the list, and a run of `n` pool steps reads the scheduler in
time linear in `n` rather than quadratic. The threads' oracles are those of `Orc.ofList`, which
compiled code reads through arrays already (`Orc.ofList_eq_ofListArray`). -/
def POrc.ofListArray (thr : Tid → List Nat × List Nat) (sched : List Nat) : POrc :=
  let a := sched.toArray
  ⟨fun t => Orc.ofList (thr t).1 (thr t).2, fun n => a[n]?.getD 0⟩

/-- **Compiled code reads `POrc.ofList`'s scheduler through an array**: every definition compiled
after this theorem runs `POrc.ofListArray` where it calls `POrc.ofList`, in every module that
imports this one. Proofs, `decide` and the kernel keep `POrc.ofList`. -/
@[csimp] theorem POrc.ofList_eq_ofListArray : @POrc.ofList = @POrc.ofListArray := by
  funext thr sched
  simp only [POrc.ofList, POrc.ofListArray, List.getElem?_toArray, List.getD_eq_getElem?_getD]

/-- **`POrc.ofList` with the oracles of the threads `ids` built once** (equal to `POrc.ofList`
whatever `ids`, `POrc.ofList_eq_ofListOnce`): in compiled code, each listed thread's oracle is made
from its lists when the pool oracle is built, and every read of `thr t` for a listed `t` returns
that oracle, where `POrc.ofList` makes it again at each read. A run reads `po.thr i` at every
step of thread `i` (`move`), so through `POrc.ofList` each step also spends time linear in the
thread's recorded answers on its oracle (compiled code turns them into arrays, `Orc.ofListArray`),
and through this form a lookup among the listed ids. A thread not listed gets its oracle made at
each read, as through `POrc.ofList`. -/
def POrc.ofListOnce (ids : List Tid) (thr : Tid → List Nat × List Nat) (sched : List Nat) : POrc :=
  let os := ids.map fun t => (t, Orc.ofList (thr t).1 (thr t).2)
  let po := POrc.ofList thr sched
  ⟨fun t => match os.lookup t with
    | some o => o
    | none => po.thr t, po.sched⟩

/-- **`POrc.ofListOnce` is `POrc.ofList`**, whatever the threads listed: a listed thread's oracle
is the one `POrc.ofList` makes from its lists. -/
theorem POrc.ofList_eq_ofListOnce (ids : List Tid) (thr : Tid → List Nat × List Nat)
    (sched : List Nat) : POrc.ofList thr sched = POrc.ofListOnce ids thr sched := by
  show POrc.mk _ _ = POrc.mk _ _
  congr 1
  funext t
  split
  · rename_i o h
    induction ids with
    | nil => simp at h
    | cons x l ih =>
      simp only [List.map_cons, List.lookup_cons] at h
      split at h
      · rename_i hx
        simp only [beq_iff_eq] at hx
        cases h
        subst hx
        rfl
      · exact ih h
  · rfl

/-- The pool oracle with thread `i`'s oracle replaced by `o`. -/
def POrc.setThr (po : POrc) (i : Tid) (o : Orc) : POrc :=
  ⟨fun j => if j = i then o else po.thr j, po.sched⟩

@[simp] theorem POrc.setThr_thr (po : POrc) (i : Tid) (o : Orc) : (po.setThr i o).thr i = o := by
  simp [POrc.setThr]

/-! ### The scheduler from a seed

An executable run picks its schedule by a seed. Seed `0` picks the first ready thread in creation
order at every step (`Cfg.pick`): a thread moves only while every thread created before it has
finished or is blocked. A seed `N > 0` answers pseudo-randomly: at pool step `n`, the `n`-th
output (counting from `0`) of splitmix64 seeded with `N`. Every thread reads the zero oracle
(`Orc.zero`) for its own choices. -/

/-- splitmix64's increment, `⌊2⁶⁴/φ⌋`. -/
def seedGolden : UInt64 := 0x9E3779B97F4A7C15

/-- splitmix64's finaliser. -/
def seedMix (z : UInt64) : UInt64 :=
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  z ^^^ (z >>> 31)

/-- The scheduler's answers of seed `N`: at pool step `n`, the `n`-th output of splitmix64 seeded
with `N`. -/
def seedSched (N : Nat) : Nat → Nat := fun n =>
  (seedMix (UInt64.ofNat N + UInt64.ofNat (n + 1) * seedGolden)).toNat

/-- The schedule of seed `N`: `0` picks the first ready thread (in creation order) at every step,
others are pseudo-random. -/
def schedOf (N : Nat) : Nat → Nat := if N = 0 then fun _ => 0 else seedSched N

/-- The pool's oracle of schedule seed `N`: every thread at the zero oracle. -/
def POrc.ofSeed (N : Nat) : POrc := { thr := fun _ => Orc.zero, sched := schedOf N }

/-- **The default kind of a barrier fault** (`PoolKinds.bar`; docs: pool, "Errors and their kinds"):
`unsupported` for a breach of exit order (`BarFail.exit`: a barrier's arrival or drop, or a
rendezvous's arrival or quit, against it), `ub` for every other reason. Without exit order, a
member's end counts as its arrival, so it does not hold back the members waiting for the phase; a
barrier keeps exit order for a group whose members must all reach each phase while none has ended,
and it is there that a language's definition may leave unclear what a member's end does to the
others, or say it in clauses that disagree, so that the model cannot tell undefined behaviour from a
defined end it does not describe. So by default a run that faults there leaves what the model
describes: the semantics makes no claim about it, which is not undefined behaviour
(`ErrKind.unsupported`). A language whose definition settles it may give its own classifier
(`Prog.poolKinds`): one whose barriers require every member to execute the same barrier instance may
read every such fault, an end included, as undefined behaviour. -/
abbrev BarFail.defaultKind : BarFail → ErrKind
  | .exit => .unsupported
  | _ => .ub

/-- **The default kind of a join fault** (`PoolKinds.join`; docs: pool, "Errors and their
kinds"): `ub` for every reason (`JoinFail`). A join of the joining thread itself, of a thread that
does not exist, of one joined or detached already, or of one another thread waits to join too is
undefined behaviour in the languages the pool serves, or an error some define; `ub`
over-approximates both, so arbitrary continuation goes on past it and loses no report. A language
whose definition makes a bad join, for some reason or
all, a defined error gives its own classifier. A bad detach has the same reasons and the same kind
as a bad join (`Fault.join`), since the languages the pool serves treat the two alike; a detach
whose failure is a defined error that the thread goes on from would need a detach that resumes with
a result, not another kind: a fault ends the thread's move. -/
abbrev JoinFail.defaultKind : JoinFail → ErrKind := fun _ => .ub

/-- **The kinds of the pool's own faults** (docs: pool, "Errors and their kinds"): those the pool
decides rather than a thread's step, a join fault (`Fault.join`: a bad join or detach, by its
reason `JoinFail`) and a barrier fault (`Fault.bar`, by its reason `BarFail`). The kind of each is
the language's call, as the kind of a thread error is (`Prog.kind`): its definition may make a bad
join a defined error, or say what a member's end does at a barrier. FVM gives the defaults
(`PoolKinds.default`, which is `{}`): a join fault has its reason's default kind
(`JoinFail.defaultKind`, `ub` for every reason, which over-approximates the undefined behaviour of a
bad join), and a barrier fault its reason's (`BarFail.defaultKind`). -/
structure PoolKinds where
  /-- the kind of a join fault, by its reason -/
  join : JoinFail → ErrKind := JoinFail.defaultKind
  /-- the kind of a barrier fault, by its reason -/
  bar : BarFail → ErrKind := BarFail.defaultKind

/-- **FVM's default kinds of the pool's own faults** (`Prog.poolKinds`, `Binding.poolKinds`): each
field at its default, a join fault of its reason's default kind (`JoinFail.defaultKind`) and a
barrier fault of its reason's (`BarFail.defaultKind`). A statement that holds at these defaults says
so through this name (`Out.bad_default_iff`, `noPoolEndAfterUB_default_iff`). -/
abbrev PoolKinds.default : PoolKinds := {}

/-- **FVM's default thread classifier** (`Prog.kind`; docs: pool, "Errors and their kinds"): every
thread error is of kind `ub`. Arbitrary continuation continues every error of that kind, so the
default reports at least the faults any classifier would: a program that does not classify its
errors loses no report, only the end of a run at a defined error. An instance whose errors are not
all undefined behaviour gives its own classifier. -/
abbrev Prog.defaultKind {ε : Type} : ε → ErrKind := fun _ => .ub

/-- A program for the pool: the lens onto the shared memory, the step function (it receives the
thread's id), the memory-event hook `ext m m'`, the memory events a step appended, read off the
memory before and after it (default: none; docs: pool, "Memory events in the run"), the kind of
each thread error (`kind`, the language's classifier, as `MemModel.kind`; docs: pool, "Errors and
their kinds"), and the kinds of the pool's own faults, a join or a barrier fault (`poolKinds`). The
kinds are read by the rules for what follows undefined behaviour (`Pool.PostUB`, `Pool.LetterFirst`)
and the closures built on them (`Pool.Commute`, `Pool.Blind`, `Pool.Keyed`), the kinds of the
pool's faults also by the usual bad ends of a pool run (`Out.Bad`, `Pool.Terminates`), which count a
join or barrier fault bad unless its kind is `trap`, and both by the bad ends by kind
(`Out.BadByKind`), which judge a thread error so too; no move reads them. Under arbitrary
continuation, a fault of kind `ub` is continued and any other ends the run (an exit, a trap). The
default thread classifier (`Prog.defaultKind`), every error `ub`, continues every error: it reports
at least the faults the instance's classifier would, so a program that does not classify its errors
loses no report, only the end of a run at a defined error. An instance whose errors are not all
undefined behaviour gives its classifier: an instruction set's memory returns a fault as an answer
the program handles, not as an error, and its language reports `ub` only for what it leaves
undefined (an encoding it reserves), a fatal trap being of kind `trap`. The default kinds of the
pool's faults (`PoolKinds.default`) make every join fault `ub` (`JoinFail.defaultKind`), a breach
of a barrier's exit order `unsupported` and every other barrier fault `ub` (`BarFail.defaultKind`);
a language whose definition says otherwise gives its own. The library's theorems read the program's
kinds, whatever they are; one that needs a default says so in a hypothesis. -/
structure Prog (σ μ ε E C R M : Type) where
  /-- where the shared memory sits in a thread's language state -/
  L : Lens σ μ
  /-- one atomic step of thread `i` from a control; it ends as `Next` says -/
  step : Tid → C → SemM ε σ E (Next σ μ C R)
  /-- the memory events a step appended, read off the memory before and after it -/
  ext : μ → μ → List M := fun _ _ => []
  /-- the kind of a thread error, read only by the rules for what follows undefined behaviour and
  by the bad ends by kind of a pool run -/
  kind : ε → ErrKind := Prog.defaultKind
  /-- the kinds of the pool's own faults, read only by the rules for what follows undefined
  behaviour and by the bad ends of a pool run, the usual ones and those by kind -/
  poolKinds : PoolKinds := .default

variable {σ μ ε E C R M : Type}

/-- A configuration with the start's thread alone (id `root`), at control `c₀` in language state
`s₀`. -/
def Cfg.init (m : μ) (s₀ : σ) (c₀ : C) : Cfg σ μ E C R :=
  { mem := m, thr := [{ id := .root, st := s₀, status := .run c₀ }] }

/-- **Thread `t`'s entry**: the first with id `t`. A configuration a pool reaches from one whose
ids form a spawn tree has distinct ids (`Cfg.IdsOk`, `Reach.idsOk`, `Pool.Run`), so it is the only
one. -/
def Cfg.get (k : Cfg σ μ E C R) (t : Tid) : Option (Thr σ μ E C R) := k.thr.find? (·.id == t)

/-- Whether thread `t` exists. -/
def Cfg.has (k : Cfg σ μ E C R) (t : Tid) : Bool := (k.get t).isSome

/-- Configuration `k` with thread `t`'s entry replaced by `th`. -/
def Cfg.upd (k : Cfg σ μ E C R) (t : Tid) (th : Thr σ μ E C R) : Cfg σ μ E C R :=
  { k with thr := k.thr.map fun u => if u.id = t then th else u }

/-- Thread `th`'s language state in configuration `k`: its own fields, the shared memory (`L.set`
puts `k.mem` in its memory component). -/
def Cfg.stateOf (p : Prog σ μ ε E C R M) (k : Cfg σ μ E C R) (th : Thr σ μ E C R) : σ :=
  p.L.set k.mem th.st

theorem Cfg.get_id {k : Cfg σ μ E C R} {t : Tid} {th : Thr σ μ E C R} (h : k.get t = some th) :
    th.id = t := by
  simpa using List.find?_some h

theorem Cfg.get_mem {k : Cfg σ μ E C R} {t : Tid} {th : Thr σ μ E C R} (h : k.get t = some th) :
    th ∈ k.thr := List.mem_of_find?_eq_some h

theorem find?_map_upd_self (l : List (Thr σ μ E C R)) {t : Tid} {th : Thr σ μ E C R}
    (h : th.id = t) :
    (l.map fun u => if u.id = t then th else u).find? (·.id == t) =
      (l.find? (·.id == t)).map fun _ => th := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    by_cases hu : u.id = t
    · simp [hu, h]
    · simp [hu, ih]

theorem find?_map_upd_ne (l : List (Thr σ μ E C R)) {t t' : Tid} {th : Thr σ μ E C R}
    (h : th.id = t) (ht : t' ≠ t) :
    (l.map fun u => if u.id = t then th else u).find? (·.id == t') = l.find? (·.id == t') := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    by_cases hu : u.id = t
    · simp [hu, h, Ne.symm ht, ih]
    · simp only [hu, List.map_cons, ↓reduceIte, List.find?_cons, ih]

/-- **Looking a thread up after an update**: thread `t` has the new entry, if it exists; every
other thread is unchanged. -/
theorem Cfg.get_upd (k : Cfg σ μ E C R) {t : Tid} {th : Thr σ μ E C R} (h : th.id = t) (t' : Tid) :
    (k.upd t th).get t' = if t' = t then (k.get t).map fun _ => th else k.get t' := by
  by_cases ht : t' = t
  · subst ht; simpa [Cfg.get, Cfg.upd] using find?_map_upd_self k.thr h
  · simpa [Cfg.get, Cfg.upd, ht] using find?_map_upd_ne k.thr h ht

theorem Cfg.get_upd_self {k : Cfg σ μ E C R} {t : Tid} {th u : Thr σ μ E C R}
    (hu : k.get t = some u) (h : th.id = t) : (k.upd t th).get t = some th := by
  simp [k.get_upd h, hu]

theorem Cfg.get_upd_ne (k : Cfg σ μ E C R) {t t' : Tid} {th : Thr σ μ E C R} (h : th.id = t)
    (ht : t' ≠ t) : (k.upd t th).get t' = k.get t' := by
  simp [k.get_upd h, ht]

@[simp] theorem Cfg.upd_mem (k : Cfg σ μ E C R) (t : Tid) (th : Thr σ μ E C R) :
    (k.upd t th).mem = k.mem := rfl

@[simp] theorem Cfg.length_upd (k : Cfg σ μ E C R) (t : Tid) (th : Thr σ μ E C R) :
    (k.upd t th).thr.length = k.thr.length := by simp [Cfg.upd]

theorem Cfg.has_upd (k : Cfg σ μ E C R) {t : Tid} {th : Thr σ μ E C R} (h : th.id = t) (t' : Tid) :
    (k.upd t th).has t' = k.has t' := by
  by_cases ht : t' = t
  · subst ht; simp only [Cfg.has, k.get_upd h, ite_true]; cases k.get t' <;> rfl
  · simp only [Cfg.has, k.get_upd_ne h ht]

/-- Appending a thread: the threads there were are found as before, and the new one if its id is
new. -/
theorem Cfg.get_append (k : Cfg σ μ E C R) (l : List (Thr σ μ E C R)) (t : Tid) :
    ({ k with thr := k.thr ++ l } : Cfg σ μ E C R).get t = (k.get t).or (l.find? (·.id == t)) :=
  List.find?_append

/-- **Barrier `b`'s object**: the first with id `b`. -/
def Cfg.bar? (k : Cfg σ μ E C R) (b : Tid) : Option Bar := k.bars.find? (·.id == b)

/-- Configuration `k` with the barrier of `o`'s id replaced by `o`. -/
def Cfg.setBar (k : Cfg σ μ E C R) (o : Bar) : Cfg σ μ E C R :=
  { k with bars := k.bars.map fun u => if u.id = o.id then o else u }

@[simp] theorem Cfg.setBar_thr (k : Cfg σ μ E C R) (o : Bar) : (k.setBar o).thr = k.thr := rfl

@[simp] theorem Cfg.setBar_mem (k : Cfg σ μ E C R) (o : Bar) : (k.setBar o).mem = k.mem := rfl

@[simp] theorem Cfg.upd_bars (k : Cfg σ μ E C R) (t : Tid) (th : Thr σ μ E C R) :
    (k.upd t th).bars = k.bars := rfl

@[simp] theorem Cfg.get_setBar (k : Cfg σ μ E C R) (o : Bar) (t : Tid) :
    (k.setBar o).get t = k.get t := rfl

theorem find?_map_setBar (l : List Bar) (o : Bar) (b : Tid) :
    (l.map fun u => if u.id = o.id then o else u).find? (·.id == b) =
      if b = o.id then (l.find? (·.id == b)).map fun _ => o else l.find? (·.id == b) := by
  induction l with
  | nil => split <;> rfl
  | cons u l ih =>
    rw [List.map_cons, List.find?_cons, List.find?_cons, ih]
    by_cases hu : u.id = o.id
    · rw [ite_eq_left hu]
      by_cases hb : b = o.id
      · subst hb; simp [hu]
      · have h1 : (o.id == b) = false := beq_false_of_ne (Ne.symm hb)
        have h2 : (u.id == b) = false := by rw [hu]; exact h1
        simp only [h1, h2, ite_eq_right hb]
    · rw [ite_eq_right hu]
      by_cases hb : b = o.id
      · have h2 : (u.id == b) = false := beq_false_of_ne (by rw [hb]; exact hu)
        simp only [h2, ite_eq_left hb]
      · simp only [ite_eq_right hb]

/-- **Looking a barrier up after an update**: barrier `o.id` has the new object, if it exists;
every other barrier is unchanged. -/
theorem Cfg.bar?_setBar (k : Cfg σ μ E C R) (o : Bar) (b : Tid) :
    (k.setBar o).bar? b = if b = o.id then (k.bar? b).map fun _ => o else k.bar? b :=
  find?_map_setBar k.bars o b

theorem Cfg.bar?_id {k : Cfg σ μ E C R} {b : Tid} {o : Bar} (h : k.bar? b = some o) : o.id = b := by
  simpa using List.find?_some h

/-- **Rendezvous `r`'s object**: the first with id `r`. -/
def Cfg.rdv? (k : Cfg σ μ E C R) (r : Tid) : Option Rdv := k.rdvs.find? (·.id == r)

/-- Configuration `k` with the rendezvous of `o`'s id replaced by `o`. -/
def Cfg.setRdv (k : Cfg σ μ E C R) (o : Rdv) : Cfg σ μ E C R :=
  { k with rdvs := k.rdvs.map fun u => if u.id = o.id then o else u }

@[simp] theorem Cfg.setRdv_thr (k : Cfg σ μ E C R) (o : Rdv) : (k.setRdv o).thr = k.thr := rfl

@[simp] theorem Cfg.setRdv_mem (k : Cfg σ μ E C R) (o : Rdv) : (k.setRdv o).mem = k.mem := rfl

@[simp] theorem Cfg.setRdv_bars (k : Cfg σ μ E C R) (o : Rdv) : (k.setRdv o).bars = k.bars := rfl

@[simp] theorem Cfg.upd_rdvs (k : Cfg σ μ E C R) (t : Tid) (th : Thr σ μ E C R) :
    (k.upd t th).rdvs = k.rdvs := rfl

@[simp] theorem Cfg.setBar_rdvs (k : Cfg σ μ E C R) (o : Bar) : (k.setBar o).rdvs = k.rdvs := rfl

@[simp] theorem Cfg.get_setRdv (k : Cfg σ μ E C R) (o : Rdv) (t : Tid) :
    (k.setRdv o).get t = k.get t := rfl

/-! ## Moves -/

/-- The status after a step's end, `n` being the id a spawned child gets. -/
def Next.status (n : Tid) : Next σ μ C R → Status μ C R
  | .cont c => .run c
  | .done r => .done r
  | .spawn _ _ k _ => .run (k n)
  | .block w => .blocked w

/-- A thread's count of creations after a step's end, from `n` before it: one more for a spawn.
A barrier's creation is counted when the pool answers it (`Cfg.create`). -/
def Next.kids (n : Nat) : Next σ μ C R → Nat
  | .spawn _ _ _ _ => n + 1
  | _ => n

/-- The threads a step's end creates, `n` being the id a spawned child gets. -/
def Next.child (n : Tid) : Next σ μ C R → List (Thr σ μ E C R)
  | .spawn c₀ s₀ _ _ => [{ id := n, st := s₀, status := .run c₀ }]
  | _ => []

/-- The pool events of a step's end, by thread `i`, `n` being the id a spawned child gets: a
spawn's event carries its kind. -/
def Next.evs (i n : Tid) : Next σ μ C R → List (Ev E M)
  | .spawn _ _ _ kd => [(i, .spawn n kd)]
  | _ => []

/-- The fault of a step's end by thread `i`: a join of itself. A join of another thread blocks,
whether that thread exists or not; it is the wake-up that faults on a thread that does not exist
or has been joined or detached already (`Cfg.resume`). So the step that blocks reads only the
thread's own state, and whether a join is bad is decided at the join's event, by the threads
created, joined and detached before it. -/
def Next.fault (i : Tid) : Next σ μ C R → Option (Fault ε)
  | .block (.join t _) => if t = i then some (.join t .self) else none
  | _ => none

/-! ### The pool's reading of a step's end, with its controls mapped

A move reads a step's end through `Next.status`, `Next.kids`, `Next.child`, `Next.evs` and
`Next.fault` (`Cfg.after`, `Cfg.answer`). Mapping the controls by `f` maps the status after the
step by `f`, and a spawned child starts at `f` of its first control (`Next.child` of
`.spawn (f c₀) s₀ (f ∘ k) kd`); the number of threads spawned, the pool events and the fault stay
the same. The following lemmas state each of these but `Next.child`. -/

/-- The status after a mapped step's end is the status after it, mapped. -/
@[simp] theorem Next.status_mapCtl {D : Type} (f : C → D) (t : Tid) (n : Next σ μ C R) :
    (n.mapCtl f).status t = (n.status t).mapCtl f := by
  cases n <;> rfl

/-- A mapped step's end spawns as many threads. -/
@[simp] theorem Next.kids_mapCtl {D : Type} (f : C → D) (k : Nat) (n : Next σ μ C R) :
    (n.mapCtl f).kids k = n.kids k := by
  cases n <;> rfl

/-- A mapped step's end has the same pool events. -/
@[simp] theorem Next.evs_mapCtl {D : Type} (f : C → D) (i t : Tid) (n : Next σ μ C R) :
    (n.mapCtl f).evs (E := E) (M := M) i t = n.evs i t := by
  cases n <;> rfl

/-- A mapped step's end has the same fault. -/
@[simp] theorem Next.fault_mapCtl {D : Type} (f : C → D) (i : Tid) (n : Next σ μ C R) :
    (n.mapCtl f).fault (ε := ε) i = n.fault i := by
  cases n with
  | block w => cases w <;> rfl
  | _ => rfl

/-- Thread `i`'s own events, tagged. -/
def tagEv (i : Tid) (l : List E) : List (Ev E M) := l.map fun e => (i, .ev e)

/-- Thread `t`'s memory events: its accesses (or whatever the hook reads off the memory), tagged
with the thread. -/
def tagAccs {E A : Type} (t : Tid) (as : List A) : List (Ev E A) := as.map fun a => (t, .mem a)

/-- Thread `i`'s memory events between memories `m` and `m'`, tagged. -/
def tagMem (p : Prog σ μ ε E C R M) (i : Tid) (m m' : μ) : List (Ev E M) := tagAccs i (p.ext m m')

/-- A stream of thread `i`'s own events, tagged. -/
def tagStr (i : Tid) (s : Str E) : Str (Ev E M) := s.map fun e => (i, .ev e)

/-- Thread `i`, entry `th`, after a step with events `l` to state `s'`, at status `st`. -/
def Cfg.save (p : Prog σ μ ε E C R M) (k : Cfg σ μ E C R) (i : Tid) (th : Thr σ μ E C R)
    (l : List E) (s' : σ) (st : Status μ C R) : Cfg σ μ E C R :=
  { k with mem := p.L.get s',
           thr := (k.upd i { th with st := s', hist := th.hist ++ l, status := st }).thr }

/-- The configuration after thread `i`, entry `th`, ended a step with events `l` in state `s'` at
`nx`: a spawned child is appended, with the id `th.next`, and the parent counts it. -/
def Cfg.after (p : Prog σ μ ε E C R M) (k : Cfg σ μ E C R) (i : Tid) (th : Thr σ μ E C R)
    (l : List E) (s' : σ) (nx : Next σ μ C R) : Cfg σ μ E C R :=
  let k' := k.save p i { th with kids := nx.kids th.kids } l s' (nx.status th.next)
  { k' with thr := k'.thr ++ nx.child th.next }

/-- The configuration after thread `i` resumes at `c`, having joined thread `t`. -/
def Cfg.wake (k : Cfg σ μ E C R) (i t : Tid) (th u : Thr σ μ E C R) (c : C) : Cfg σ μ E C R :=
  (k.upd t { u with joined := true }).upd i { th with status := .run c }

/-- The configuration after thread `i`, entry `th`, detached thread `t`, entry `u`, and resumed
at `c`: `t` is marked detached; a thread that detaches itself is marked in its own entry. -/
def Cfg.detachT (k : Cfg σ μ E C R) (i t : Tid) (th u : Thr σ μ E C R) (c : C) : Cfg σ μ E C R :=
  if t = i then k.upd i { th with detached := true, status := .run c }
  else (k.upd t { u with detached := true }).upd i { th with status := .run c }

/-- A detach leaves the shared memory as it was. -/
@[simp] theorem Cfg.detachT_mem (k : Cfg σ μ E C R) (i t : Tid) (th u : Thr σ μ E C R) (c : C) :
    (k.detachT i t th u c).mem = k.mem := by
  unfold Cfg.detachT; split <;> rfl

/-- A detach leaves the barriers as they were. -/
@[simp] theorem Cfg.detachT_bars (k : Cfg σ μ E C R) (i t : Tid) (th u : Thr σ μ E C R) (c : C) :
    (k.detachT i t th u c).bars = k.bars := by
  unfold Cfg.detachT; split <;> rfl

/-- The configuration after thread `i` resumes at `c`, its wait over (a predicate that holds). -/
def Cfg.unblock (k : Cfg σ μ E C R) (i : Tid) (th : Thr σ μ E C R) (c : C) : Cfg σ μ E C R :=
  k.upd i { th with status := .run c }

/-- The configuration after thread `i`, entry `th`, created barrier `th.next` expecting `n`
members, strict or not, keeping exit order or not (`eo`), and resumed at `c`: it counts the
creation. -/
def Cfg.create (k : Cfg σ μ E C R) (i : Tid) (th : Thr σ μ E C R) (n : Nat) (s : Bool) (c : C)
    (eo : Bool) : Cfg σ μ E C R :=
  { k.upd i { th with kids := th.kids + 1, status := .run c } with
    bars := k.bars ++ [Bar.mk' th.next n s eo] }

/-- The configuration after thread `i`, entry `th`, created rendezvous `th.next`, strict or not,
keeping exit order or not (`eo`), and resumed at `c`: it counts the creation. -/
def Cfg.createRdv (k : Cfg σ μ E C R) (i : Tid) (th : Thr σ μ E C R) (s : Bool) (c : C)
    (eo : Bool) : Cfg σ μ E C R :=
  { k.upd i { th with kids := th.kids + 1, status := .run c } with
    rdvs := k.rdvs ++ [Rdv.mk' th.next s eo] }

/-- What one move answers: its events, then whether it faulted, with the configuration after it
(the shape of a run of the semantic monad `SemM`: a fault keeps the state it left). -/
abbrev MoveT (σ μ ε E C R M : Type) := T (Ev E M) (Except (Fault ε) Unit × Cfg σ μ E C R)

/-- The answer of a step's run. A fault keeps the thread's status: the thread stopped in the step
that faulted; a bad join adds its join event (`Fault.evs`). -/
def Cfg.answer (p : Prog σ μ ε E C R M) (k : Cfg σ μ E C R) (i : Tid) (th : Thr σ μ E C R)
    (l : List E) : Except ε (Next σ μ C R) × σ → MoveT σ μ ε E C R M
  | (.error e, s') =>
    .ret (tagEv i l ++ tagMem p i k.mem (p.L.get s'))
      (.error (.err e), k.save p i th l s' th.status)
  | (.ok nx, s') =>
    match nx.fault i with
    | some f => .ret (tagEv i l ++ tagMem p i k.mem (p.L.get s') ++ f.evs i)
        (.error f, k.save p i th l s' th.status)
    | none => .ret (tagEv i l ++ tagMem p i k.mem (p.L.get s') ++ nx.evs i th.next)
        (.ok (), k.after p i th l s' nx)

/-- Tag a thread step's run and answer it. A step that diverges diverges the pool with its tagged
stream: a step is atomic, so no other thread runs during it. The stream holds the thread's own
events only: the memory events are read off the memory after a step, which a diverging step has
not. -/
def Cfg.answerT (p : Prog σ μ ε E C R M) (k : Cfg σ μ E C R) (i : Tid) (th : Thr σ μ E C R) :
    T E (Except ε (Next σ μ C R) × σ) → MoveT σ μ ε E C R M
  | .ret l r => k.answer p i th l r
  | .div s => .div (tagStr i s)

theorem Cfg.get_save (p : Prog σ μ ε E C R M) (k : Cfg σ μ E C R) {i : Tid} {th : Thr σ μ E C R}
    (hth : k.get i = some th) (l : List E) (s' : σ) (st : Status μ C R) (t : Tid) :
    (k.save p i th l s' st).get t =
      if t = i then some { th with st := s', hist := th.hist ++ l, status := st } else k.get t := by
  show (k.upd i _).get t = _
  rw [Cfg.get_upd _ (by simpa using Cfg.get_id hth)]
  split
  · simp [hth]
  · rfl

/-- **The answer to a step leaves the barriers as they were.** -/
theorem Cfg.answer_bars {p : Prog σ μ ε E C R M} {k k₁ : Cfg σ μ E C R} {i : Tid}
    {th : Thr σ μ E C R} {l₀ : List E} {x : Except ε (Next σ μ C R) × σ}
    {l : List (Ev E M)} {res : Except (Fault ε) Unit}
    (h : k.answer p i th l₀ x = .ret l (res, k₁)) :
    k₁.bars = k.bars := by
  obtain ⟨r, s₁⟩ := x
  cases r with
  | error e =>
    simp only [Cfg.answer, T.ret.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl⟩ := h; rfl
  | ok nx =>
    simp only [Cfg.answer] at h
    split at h <;> (simp only [T.ret.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h; rfl)

/-- **Whether status `st` waits to join thread `t`.** -/
def Status.joins (t : Tid) : Status μ C R → Bool
  | .blocked (.join u _) => u == t
  | _ => false

/-- **Two joins of thread `t` are pending**: two threads, of distinct ids, wait to join `t`. A
thread whose join of `t` wakes is one of them, so for it this says that another thread waits to
join `t` too. The test reads every thread's wait, through its id (`Cfg.get`), so it depends only
on what the ids name (`Cfg.joinPending_iff`). -/
def Cfg.joinPending (k : Cfg σ μ E C R) (t : Tid) : Bool :=
  k.thr.any fun a => ((k.get a.id).any fun u => u.status.joins t) &&
    k.thr.any fun b => a.id != b.id && ((k.get b.id).any fun v => v.status.joins t)

/-- **Whether a join of thread `t` can move**: when `t` has finished, into its result or a fault
if it was joined or detached already (`Cfg.resume`); when `t` does not exist, or is detached and
has not finished, into a fault; when `t` has not finished and another thread waits to join it too
(`Cfg.joinPending`), into a fault. A join of a detached thread is thus judged as soon as the
thread is detached, not at its end, which may never come; and two joins of a thread that has not
finished, as soon as both wait, so a run does not stop while two joins of a thread that never
finishes wait: either can move, into the fault. A join of
a thread that has not finished, is not detached and that no other thread waits to join waits on
(docs: pool, "Waits"). -/
def Cfg.joinWakes (k : Cfg σ μ E C R) (t : Tid) : Bool :=
  match k.get t with
  | some u => match u.status with
    | .done _ => true
    | _ => u.detached || k.joinPending t
  | none => true

/-- **Two joins of `t` are pending exactly when two distinct ids name threads that wait to join
`t`.** -/
theorem Cfg.joinPending_iff {k : Cfg σ μ E C R} {t : Tid} :
    k.joinPending t = true ↔ ∃ a b u v, a ≠ b ∧ k.get a = some u ∧ k.get b = some v ∧
      u.status.joins t = true ∧ v.status.joins t = true := by
  unfold Cfg.joinPending
  simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, Option.any_eq_true]
  constructor
  · rintro ⟨a, -, ⟨u, hu, hju⟩, b, -, hab, v, hv, hjv⟩
    exact ⟨a.id, b.id, u, v, hab, hu, hv, hju, hjv⟩
  · rintro ⟨a, b, u, v, hab, hu, hv, hju, hjv⟩
    refine ⟨u, Cfg.get_mem hu, ⟨u, ?_, hju⟩, v, Cfg.get_mem hv, ?_, v, ?_, hjv⟩
    · rw [Cfg.get_id hu]; exact hu
    · rw [Cfg.get_id hu, Cfg.get_id hv]; exact hab
    · rw [Cfg.get_id hv]; exact hv

/-- **Whether two joins of `t` are pending depends only on the threads' statuses**, read through
their ids. -/
theorem Cfg.joinPending_congr {k k' : Cfg σ μ E C R}
    (h : ∀ a, (k.get a).map Thr.status = (k'.get a).map Thr.status) (t : Tid) :
    k.joinPending t = k'.joinPending t := by
  have key : ∀ {k k' : Cfg σ μ E C R},
      (∀ a, (k.get a).map Thr.status = (k'.get a).map Thr.status) →
      k.joinPending t = true → k'.joinPending t = true := by
    intro k k' h hp
    obtain ⟨a, b, u, v, hab, hu, hv, hju, hjv⟩ := Cfg.joinPending_iff.mp hp
    have ha := h a
    have hb := h b
    rw [hu] at ha
    rw [hv] at hb
    cases hu' : k'.get a with
    | none => rw [hu'] at ha; cases ha
    | some u' =>
      cases hv' : k'.get b with
      | none => rw [hv'] at hb; cases hb
      | some v' =>
        rw [hu'] at ha
        rw [hv'] at hb
        simp only [Option.map_some, Option.some.injEq] at ha hb
        exact Cfg.joinPending_iff.mpr ⟨a, b, u', v', hab, hu', hv', by rw [← ha]; exact hju,
          by rw [← hb]; exact hjv⟩
  exact Bool.eq_iff_iff.mpr ⟨key h, key fun a => (h a).symm⟩

/-- **Whether a thread of status `st` can move by a rule other than the stuck rule**, a thread
waiting on a condition counted as able to whatever the memory: running; a join that can move; a
barrier or rendezvous request; a wait for a phase or a meeting that has completed. -/
def Cfg.live (k : Cfg σ μ E C R) : Status μ C R → Bool
  | .run _ => true
  | .done _ => false
  | .blocked (.join t _) => k.joinWakes t
  | .blocked (.cond _ _) => true
  | .blocked (.bar (.phase b n _)) => match k.bar? b with
    | some o => n < o.phase
    | none => false
  | .blocked (.bar (.rdv (.gathered r n _ _))) => match k.rdv? r with
    | some o => (o.result n).isSome
    | none => false
  | .blocked (.bar _) => true
  | .blocked (.detach _ _) => true

/-- **The pool is stuck**: no thread can move by a rule other than the stuck rule (`Cfg.live`).
A thread waiting at a strict barrier whose phase has not completed, or for a meeting of a strict
rendezvous that has not completed, may then fault (`BarFail.stuck`, `Cfg.barMove`, `Cfg.rdvMove`):
a pool stuck with a thread at a strict barrier or rendezvous is undefined behaviour, another
deadlock a stop. The test reads the threads' statuses, the barriers and the rendezvous, not the
memory: a thread waiting on a condition counts as able to move, so a deadlock in which a thread
waits on a condition that stays false while another waits at a strict barrier is a stop, not
undefined behaviour. That loses the undefined behaviour of such deadlocks (the members of a strict
barrier seldom wait on a condition), and keeps the moves local to the threads and objects they
are about (`Pool.Local`). Each thread is read through its id (`Cfg.get`), so the test depends only
on what the ids name (`Cfg.stuck_iff`). -/
def Cfg.stuck (k : Cfg σ μ E C R) : Bool :=
  k.thr.all fun th => (k.get th.id).all fun u => !k.live u.status

/-- Whether a blocked thread can move: a join of a finished thread moves, and resumes if that
thread is not joined or detached yet (else it also moves, into the fault of a second join or of a
join of a detached thread, `Cfg.resume`); a join of a thread that does not exist, of a detached
one that runs or is blocked, or of one that runs or is blocked and that another thread waits to
join too, moves, into a fault; any other join of a running or blocked thread waits on
(`Cfg.joinWakes`). A wait on a predicate moves when the predicate holds of the
current shared memory. A barrier request moves, into its answer or a fault (a test too: it never
waits); a wait for a phase of
a barrier moves when the phase has completed, or, at a strict barrier, when the pool is stuck
(`Cfg.stuck`), into a fault; a wait for a meeting of a rendezvous likewise. A detach moves, into its
answer or a fault. -/
def Cfg.wakes (k : Cfg σ μ E C R) : Wait μ C R → Bool
  | .join t _ => k.joinWakes t
  | .cond p _ => p k.mem
  | .bar (.phase b n _) => match k.bar? b with
    | some o => n < o.phase || (o.strict && k.stuck)
    | none => false
  | .bar (.rdv (.gathered r n _ _)) => match k.rdv? r with
    | some o => (o.result n).isSome || (o.strict && k.stuck)
    | none => false
  | .bar _ => true
  | .detach _ _ => true

/-- **The answer to a rendezvous request of thread `i`, entry `th`** (`Pool.Barrier.Rendezvous`):

* `new s f eo`: a rendezvous with the thread's next id, `th.next`, strict when `s`, keeping exit
  order when `eo`; the thread counts the creation and resumes at `f` of the id, with the event
  `rdv r .new`.
* `meet r key ms v kd f`: the arrival is recorded (`Rdv.meet`), with the event `rdv r (.meet n kd)`
  for the meeting `n` it joined; the thread then waits for that meeting with its payload
  (`gathered r n v f`); or the rendezvous faults.
* `gathered r n v f`: once meeting `n` has completed, the thread leaves it with what it gathered,
  resuming at `f` of it, with the event `rdv r (.gathered n)`; at a strict rendezvous whose meeting
  has not completed, in a stuck pool, it faults (`BarFail.stuck`).
* `quit r kd c`: the thread quits for good (`Rdv.quit`), with the event `rdv r (.quit kd)`, and
  resumes; or the rendezvous faults.

A request at a rendezvous that does not exist faults (`BarFail.absent`), but a wait for a meeting
of one never moves. A fault emits `badBar r why` and leaves the configuration as it was. -/
def Cfg.rdvMove (k : Cfg σ μ E C R) (i : Tid) (th : Thr σ μ E C R) :
    RdvReq C → Option (MoveT σ μ ε E C R M)
  | .new s f eo =>
    some (.ret [(i, .rdv th.next .new)] (.ok (), k.createRdv i th s (f th.next) eo))
  | .meet r key ms v kd f =>
    match k.rdv? r with
    | none => some (.ret [(i, .badBar r .absent)] (.error (.bar r .absent), k))
    | some o =>
      match o.meet i key ms v with
      | .error why => some (.ret [(i, .badBar r why)] (.error (.bar r why), k))
      | .ok (o', n) => some (.ret [(i, .rdv r (.meet n kd))]
          (.ok (), (k.setRdv o').upd i
            { th with status := .blocked (.bar (.rdv (.gathered r n v f))) }))
  | .gathered r n _ f =>
    match k.rdv? r with
    | none => none
    | some o =>
      match o.result n with
      | some g => some (.ret [(i, .rdv r (.gathered n))] (.ok (), k.unblock i th (f g)))
      | none =>
        if o.strict && k.stuck then
          some (.ret [(i, .badBar r .stuck)] (.error (.bar r .stuck), k))
        else none
  | .quit r kd c =>
    match k.rdv? r with
    | none => some (.ret [(i, .badBar r .absent)] (.error (.bar r .absent), k))
    | some o =>
      match o.quit i with
      | .error why => some (.ret [(i, .badBar r why)] (.error (.bar r why), k))
      | .ok o' => some (.ret [(i, .rdv r (.quit kd))] (.ok (), (k.setRdv o').unblock i th c))

/-- **The answer to a barrier request of thread `i`, entry `th`** (docs: pool, "Barriers in
the pool"):

* `new n s f eo`: a barrier with the thread's next id, `th.next`, expecting `n` members, strict
  when `s`, keeping exit order when `eo`; the thread counts the creation and resumes at `f` of the
  id, with the event `newBar`.
* `arrive b key c opt`: the arrival is recorded (`Bar.arrive`, with the key and what `opt` asks
  the barrier, `ArrOpt.arr`), with the event `arrive b n opt.kd (opt.arr key)` for the phase `n` it
  arrived in; the thread then waits for that phase to complete if `opt.wait`, and else resumes at
  `c` at once (`ArrOpt.after`); or the barrier faults.
* `phase b n c`: once phase `n` has completed, the thread leaves it, with the event
  `leave b n (o.dropsFrom n)`, which names the synchronising drops it follows (`Bar.dropsFrom`),
  and the barrier stays as it was: the leave sets no `tested` flag (`Bar.tested`), though the thread
  saw the phase complete; at a strict barrier whose phase has not completed, in a stuck pool, it
  faults (`BarFail.stuck`).
* `drop b kd c`: the thread leaves the members (`Bar.drop`), with the event `drop b n kd` for the
  phase `n` it is logged at, the first it may count in (`Bar.dropPhase`: the barrier's phase, or
  the next one when the thread has arrived in it), and resumes; or the barrier faults. The kind
  changes no state.
* `test b sel f`: never waits. The thread resumes at `f` of the answer (`Bar.answer`): whether the
  phase `sel` selects has completed, a parity test answering by the parity of the barrier's
  current phase, and at phase `0` by the language's reading of the barrier's start
  (`BarSel.parity`), with the event `test b n r d` for the barrier's phase `n` and the completed
  phase `r` the test selects (`Bar.testDone`): `some m` when phase `m` has completed, which the
  thread leaves, `d` naming the synchronising drops it follows as a leave of `m` does
  (`Bar.dropsFrom`), `none` and `none` otherwise. A true answer has `r = some m`, except a test of
  the odd parity at phase `0` whose language reads the barrier as starting after a completed phase,
  which is true with `r = none`: it leaves nothing. A true test of the phase before the
  barrier's current one sets the barrier's `tested` flag (`Bar.observe`); the barrier is otherwise
  unchanged.
* `free b c`: the barrier is marked freed (`Bar.freed`), in place and with its id, with the event
  `free b`, and the thread resumes.

An arrival at a barrier that does not exist, a drop from one, a test or a free of one, is a fault
(`BarFail.absent`), and so is each at a barrier freed (`Bar.arrive` and `Bar.drop` check it, and
this move for a test and a free); a
wait for a phase of one never moves (`none`, and `Cfg.wakes` is false for it), and never faults. A
wait for a phase of a freed barrier is not checked: a phase that completed before the free may still
be left, and one that had not completed never completes, since no arrival is recorded any more. A
fault emits `badBar b why` and leaves the configuration as it was. A rendezvous request is
answered by `Cfg.rdvMove`. -/
def Cfg.barMove (k : Cfg σ μ E C R) (i : Tid) (th : Thr σ μ E C R) :
    BarReq C → Option (MoveT σ μ ε E C R M)
  | .new n s f eo =>
    some (.ret [(i, .newBar th.next)] (.ok (), k.create i th n s (f th.next) eo))
  | .arrive b key c opt =>
    match k.bar? b with
    | none => some (.ret [(i, .badBar b .absent)] (.error (.bar b .absent), k))
    | some o =>
      match o.arrive i (opt.arr key) with
      | .error why => some (.ret [(i, .badBar b why)] (.error (.bar b why), k))
      | .ok o' => some (.ret [(i, .arrive b o.phase opt.kd (opt.arr key))]
          (.ok (), (k.setBar o').upd i { th with status := opt.after b o.phase c }))
  | .phase b n c =>
    match k.bar? b with
    | none => none
    | some o =>
      if n < o.phase then some (.ret [(i, .leave b n (o.dropsFrom n))] (.ok (), k.unblock i th c))
      else if o.strict && k.stuck then
        some (.ret [(i, .badBar b .stuck)] (.error (.bar b .stuck), k))
      else none
  | .drop b kd c =>
    match k.bar? b with
    | none => some (.ret [(i, .badBar b .absent)] (.error (.bar b .absent), k))
    | some o =>
      match o.drop i with
      | .error why => some (.ret [(i, .badBar b why)] (.error (.bar b why), k))
      | .ok o' => some (.ret [(i, .drop b (o.dropPhase i) kd)]
          (.ok (), (k.setBar o').unblock i th c))
  | .test b sel f =>
    match k.bar? b with
    | none => some (.ret [(i, .badBar b .absent)] (.error (.bar b .absent), k))
    | some o =>
      if o.freed then some (.ret [(i, .badBar b .absent)] (.error (.bar b .absent), k))
      else some (.ret [(i, .test b o.phase (o.testDone sel) ((o.testDone sel).bind o.dropsFrom))]
        (.ok (), (k.setBar (o.observe sel)).unblock i th (f (o.answer sel))))
  | .free b c =>
    match k.bar? b with
    | none => some (.ret [(i, .badBar b .absent)] (.error (.bar b .absent), k))
    | some o =>
      if o.freed then some (.ret [(i, .badBar b .absent)] (.error (.bar b .absent), k))
      else some (.ret [(i, .free b)] (.ok (), (k.setBar { o with freed := true }).unblock i th c))
  | .rdv q => k.rdvMove i th q

/-- A blocked thread's wake-up, if it can move (`Cfg.wakes`): joining a finished thread resumes
with its result and marks it joined; joining a thread that does not exist, a thread joined already,
or a detached thread, finished or not (`Cfg.joinWakes`), is a fault, with the join's event, and so
is joining a thread that has not finished while another thread waits to join it too
(`JoinFail.pending`, `Cfg.joinPending`): two joins of one thread at once. A join of a finished
thread reads the joining and the joined thread only, so that its event names all it reads (the
first join served of a finished thread gets the result, another faults as `joined`); a
predicate that holds resumes the thread at its control, with no event and the memory unchanged; a
barrier request or wait is answered by `Cfg.barMove`; a detach of a thread that exists and is
neither joined nor detached marks it detached, with the event `detach t`, and resumes the thread
(`Cfg.detachT`), and any other detach is a fault, with the event of a failed join that says why. -/
def Cfg.resume (k : Cfg σ μ E C R) (i : Tid) (th : Thr σ μ E C R) :
    Wait μ C R → Option (MoveT σ μ ε E C R M)
  | .join t f =>
    match k.get t with
    | some u =>
      match u.status with
      | .done r =>
        if u.joined then some (.ret [(i, .badJoin t .joined)] (.error (.join t .joined), k))
        else if u.detached then
          some (.ret [(i, .badJoin t .detached)] (.error (.join t .detached), k))
        else some (.ret [(i, .join t)] (.ok (), k.wake i t th u (f r)))
      | _ =>
        if u.detached then some (.ret [(i, .badJoin t .detached)] (.error (.join t .detached), k))
        else if k.joinPending t then
          some (.ret [(i, .badJoin t .pending)] (.error (.join t .pending), k))
        else none
    | none => some (.ret [(i, .badJoin t .absent)] (.error (.join t .absent), k))
  | .cond q c => if q k.mem then some (.ret [] (.ok (), k.unblock i th c)) else none
  | .bar r => k.barMove i th r
  | .detach t c =>
    match k.get t with
    | some u =>
      if u.joined then some (.ret [(i, .badJoin t .joined)] (.error (.join t .joined), k))
      else if u.detached then
        some (.ret [(i, .badJoin t .detached)] (.error (.join t .detached), k))
      else some (.ret [(i, .detach t)] (.ok (), k.detachT i t th u c))
    | none => some (.ret [(i, .badJoin t .absent)] (.error (.join t .absent), k))

/-- **One move of thread `i`**, if it can move: a running thread takes a step at its own oracle; a
blocked thread wakes up if its reason is resolved. No move for a thread that does not exist, has
finished, or still waits. -/
def move (p : Prog σ μ ε E C R M) (po : POrc) (k : Cfg σ μ E C R) (i : Tid) :
    Option (MoveT σ μ ε E C R M) :=
  match k.get i with
  | none => none
  | some th =>
    match th.status with
    | .run c => some (k.answerT p i th ((p.step i c).run (po.thr i) (k.stateOf p th)))
    | .done _ => none
    | .blocked w => k.resume i th w

/-- Whether thread `i` can move (`move_isSome`). -/
def Cfg.ready (k : Cfg σ μ E C R) (i : Tid) : Bool :=
  match k.get i with
  | none => false
  | some th =>
    match th.status with
    | .run _ => true
    | .done _ => false
    | .blocked w => k.wakes w

/-- The threads that can move, in creation order. Empty: every thread has finished or waits for
good (a deadlock), so the pool stops. -/
def Cfg.readyList (k : Cfg σ μ E C R) : List Tid := (k.thr.map Thr.id).filter k.ready

/-! ### The stuck test, once per list

`Cfg.ready` evaluates `Cfg.stuck`, a scan of the threads, for each thread that waits at a strict
barrier whose phase has not completed (`Cfg.wakes`), so `Cfg.readyList` would scan the threads
once per waiting thread. The compiled pool computes the list as `Cfg.readyListOnce` instead,
which evaluates the stuck test at most once, when a thread first needs it (`Thunk`):
`Cfg.readyList_eq_once` proves the two equal, and `@[csimp]` has the compiler use the second.
The definitions and theorems read `Cfg.ready` and `Cfg.readyList`. -/

/-- `Cfg.wakes`, the stuck test's value given (`s`). -/
def Cfg.wakesWith (k : Cfg σ μ E C R) (s : Thunk Bool) : Wait μ C R → Bool
  | .join t _ => k.joinWakes t
  | .cond p _ => p k.mem
  | .bar (.phase b n _) => match k.bar? b with
    | some o => n < o.phase || (o.strict && s.get)
    | none => false
  | .bar (.rdv (.gathered r n _ _)) => match k.rdv? r with
    | some o => (o.result n).isSome || (o.strict && s.get)
    | none => false
  | .bar _ => true
  | .detach _ _ => true

/-- `Cfg.ready`, the stuck test's value given (`s`). -/
def Cfg.readyWith (k : Cfg σ μ E C R) (s : Thunk Bool) (i : Tid) : Bool :=
  match k.get i with
  | none => false
  | some th =>
    match th.status with
    | .run _ => true
    | .done _ => false
    | .blocked w => k.wakesWith s w

/-- **`Cfg.readyList`, the stuck test evaluated at most once**: a lazy value every thread's test
shares. -/
def Cfg.readyListOnce (k : Cfg σ μ E C R) : List Tid :=
  (k.thr.map Thr.id).filter (k.readyWith (Thunk.mk fun _ => k.stuck))

theorem Cfg.wakesWith_stuck (k : Cfg σ μ E C R) (w : Wait μ C R) :
    k.wakesWith (Thunk.mk fun _ => k.stuck) w = k.wakes w := by
  cases w with
  | bar r =>
    cases r with
    | rdv q => cases q <;> rfl
    | _ => rfl
  | _ => rfl

theorem Cfg.readyWith_stuck (k : Cfg σ μ E C R) (i : Tid) :
    k.readyWith (Thunk.mk fun _ => k.stuck) i = k.ready i := by
  unfold Cfg.readyWith Cfg.ready
  cases k.get i with
  | none => rfl
  | some th => cases th.status <;> simp only [Cfg.wakesWith_stuck]

/-- **The two lists are equal**, so the compiler may compute `Cfg.readyList` as
`Cfg.readyListOnce`. -/
@[csimp] theorem Cfg.readyList_eq_once : @Cfg.readyList = @Cfg.readyListOnce := by
  funext _ _ _ _ _ k
  simp only [Cfg.readyList, Cfg.readyListOnce]
  exact congrArg (List.filter · (k.thr.map Thr.id)) (funext fun i => (k.readyWith_stuck i).symm)

/-- The thread the scheduler's answer `a` picks: an index into the ready threads. Picking among
the ready threads only, the pool makes no idle step while a thread can move, so a pool of one
thread runs in lockstep with it (`Pool.Single`); which threads a schedule must eventually pick is
fairness, a separate parameter (`Pool.Fair`). -/
def Cfg.pick (k : Cfg σ μ E C R) (a : Nat) : Option Tid := k.readyList[a % k.readyList.length]?

/-- A barrier request or wait is answered exactly when it can move. -/
theorem Cfg.barMove_isSome (k : Cfg σ μ E C R) (i : Tid) (th : Thr σ μ E C R) (r : BarReq C) :
    (k.barMove (ε := ε) (M := M) i th r).isSome = k.wakes (.bar r) := by
  cases r with
  | new n s f => rfl
  | arrive b key c opt =>
    simp only [Cfg.barMove, Cfg.wakes]
    cases k.bar? b with
    | none => rfl
    | some o => dsimp only; cases o.arrive i (opt.arr key) <;> rfl
  | phase b n c =>
    simp only [Cfg.barMove, Cfg.wakes]
    cases k.bar? b with
    | none => rfl
    | some o =>
      dsimp only
      by_cases h₁ : n < o.phase
      · simp [h₁]
      · simp only [h₁, decide_false, ↓reduceIte, Bool.false_or]
        split <;> simp_all
  | drop b kd c =>
    simp only [Cfg.barMove, Cfg.wakes]
    cases k.bar? b with
    | none => rfl
    | some o => dsimp only; cases o.drop i <;> rfl
  | test b sel f =>
    simp only [Cfg.barMove, Cfg.wakes]
    cases k.bar? b with
    | none => rfl
    | some o => dsimp only; split <;> rfl
  | free b c =>
    simp only [Cfg.barMove, Cfg.wakes]
    cases k.bar? b with
    | none => rfl
    | some o => dsimp only; split <;> rfl
  | rdv q =>
    simp only [Cfg.barMove, Cfg.wakes]
    cases q with
    | new s f eo => rfl
    | meet r key ms v kd f =>
      simp only [Cfg.rdvMove]
      cases k.rdv? r with
      | none => rfl
      | some o => dsimp only; cases o.meet i key ms v <;> rfl
    | gathered r n _ f =>
      simp only [Cfg.rdvMove]
      cases k.rdv? r with
      | none => rfl
      | some o =>
        dsimp only
        cases o.result n with
        | some g => rfl
        | none => simp only [Option.isSome_none, Bool.false_or]; split <;> simp_all
    | quit r kd c =>
      simp only [Cfg.rdvMove]
      cases k.rdv? r with
      | none => rfl
      | some o => dsimp only; cases o.quit i <;> rfl

theorem move_isSome (p : Prog σ μ ε E C R M) (po : POrc) (k : Cfg σ μ E C R) (i : Tid) :
    (move p po k i).isSome = k.ready i := by
  unfold move Cfg.ready
  cases k.get i with
  | none => rfl
  | some th =>
    dsimp only
    cases th.status with
    | run c => rfl
    | done r => rfl
    | blocked w =>
      cases w with
      | join t f =>
        dsimp only [Cfg.resume, Cfg.wakes, Cfg.joinWakes]
        cases k.get t with
        | none => rfl
        | some u =>
          dsimp only
          cases u.status with
          | done r => cases u.joined <;> cases u.detached <;> rfl
          | run _ => cases u.detached <;> cases k.joinPending t <;> rfl
          | blocked _ => cases u.detached <;> cases k.joinPending t <;> rfl
      | cond q c =>
        dsimp only [Cfg.resume, Cfg.wakes]
        cases q k.mem <;> rfl
      | bar r => exact k.barMove_isSome i th r
      | detach t c =>
        dsimp only [Cfg.resume, Cfg.wakes]
        cases k.get t with
        | none => rfl
        | some u => dsimp only; cases u.joined <;> cases u.detached <;> rfl

theorem pick_ready {k : Cfg σ μ E C R} {a : Nat} {i : Tid} (h : k.pick a = some i) : k.ready i := by
  have hm : i ∈ k.readyList := List.mem_of_getElem? h
  exact (List.mem_filter.mp hm).2

theorem pick_eq_none {k : Cfg σ μ E C R} {a : Nat} : k.pick a = none ↔ k.readyList = [] := by
  unfold Cfg.pick
  constructor
  · intro h
    rw [List.getElem?_eq_none_iff] at h
    cases hl : k.readyList with
    | nil => rfl
    | cons x xs =>
      rw [hl] at h
      have : a % (xs.length + 1) < xs.length + 1 := Nat.mod_lt a (Nat.zero_lt_succ xs.length)
      simp only [List.length_cons] at h
      omega
  · intro h; rw [h]; rfl

end FVM.Concurrency
