import FVM.Libraries.Concurrency.Pool.Tid
import FVM.Libraries.Concurrency.Graph.DropKind

/-!
# The barrier object

A barrier is a pool object that counts its members in **phases** (docs: pool, "The barrier
object"); it is the pool's one barrier object, for every kind of barrier a language has. It is
created with the number of members it expects, whether it is **strict** and whether it keeps
**exit order**; each member arrives at it (`Bar.arrive`), or leaves the membership for good
(`Bar.drop`). A phase completes in a move after which its arrivals and the members gone reach the
phase's **count** and its pending count (below) is `0` (`Bar.settle`); the count is the expected
number, unless an arrival of the phase named another, which the arrivals alone reach. The phase
number then goes up, and every thread waiting for the phase may leave it. A completed phase never
reopens: the phase number only grows (`Bar.arrive_phase`, `Bar.drop_phase`), so a thread waiting
for a phase that has completed stays able to leave, and weak fairness lets it.

**What an arrival asks** (`ArrOpt`), besides its key, has eight parts, whose default is the
arrival of a classic barrier:

* its **kind** (`DropKind`): a synchronising arrival (`sync`) orders its thread's earlier events
  before what the threads that leave the phase do after; one that synchronises with nothing
  (`unsync`) only counts toward the phase. The barrier does not read the kind: the arrival's event
  carries it (`PoolEv.arrive`), for a model of runs;
* whether the thread **waits** for the phase: an arrival that does not wait lets its thread go on
  at once, as a thread that signals a phase it does not wait for; the pool reads it
  (`Cfg.barMove`), the barrier does not. A thread may arrive more than once in a phase only through
  arrivals that do not wait, each counting, which the barrier does not check;
* the **count** it names for its phase: the first arrival of a phase that names one sets the
  phase's count, and a later arrival of the phase that names another is a fault
  (`BarFail.count`); the count goes back to the expected number at the next phase. A count named
  is met by the phase's arrivals alone: the barrier cannot tell whether a member gone is among
  those the count stands for, so members gone count toward the expected number only;
* the change it makes to the phase's **pending count** (`tx`), and whether it is an **arrival** at
  all (`arrives`), below;
* four checks that read the barrier's state, all off by default, below: whether the arrival
  **must not complete** its phase (`noComplete`), a **bound** on the pending count (`txBound`),
  whether it **needs a test** of the phase before its own (`needTested`), and whether it **must not
  exceed** what its phase still expects (`noExcess`).

**The pending count** (`Bar.tx`) counts the transactions a phase waits for besides its arrivals,
in whatever unit the language counts them (operations, bytes): a phase completes when its arrivals
are all in (`Bar.counted`) and its pending count is `0` (`Bar.full`). An operation raises the count
by a positive `tx` (an **expectation**: the phase now waits for that much more) and lowers it by a
negative one (a **completion**). An arrival may carry either; an operation with `arrives` false is
no arrival: it changes the pending count only, carries no key and names no count the barrier reads,
and faults only when the barrier was freed, its thread has gone or the count leaves a bound it
names (`Bar.arrive`). Any thread may make one, a member or not, as an agent that completes a
transaction on the members' behalf does. Completions may come before the expectations they match:
the count then goes below `0`, and the phase waits until the expectations bring it back. The count
is the phase's: a completion counts in the phase open when it comes, so a language whose
transactions must count in a given phase orders their completions after that phase's start. Each
operation is applied whole, in its move: a language whose operation raises the count and arrives in
one step (an arrival with a positive `tx`) has its expectation in before the arrival can complete
the phase. A completion that no expectation matches is the language's to check; a count that grows
past a bound is too, unless the operation names the bound (below).

**Faults that read the barrier's state**, each asked by an option of the operation (`ArrOpt`),
off by default: an arrival that must not complete its phase (`noComplete`) faults when it would
(`BarFail.complete`); an operation, an arrival or one on the pending count alone, that names a bound
(`txBound`) faults when the count after its change lies outside `[-bound, bound]`
(`BarFail.txRange`, `BarArr.txOut`); an arrival that needs a test (`needTested`) faults at a phase
after the first whose predecessor no test has observed (`BarFail.untested`, `Bar.untested`); an
arrival that must not exceed what its phase still expects (`noExcess`) faults when the phase's
arrivals are all in before it (`BarFail.excess`, `Bar.excess`). The
barrier keeps that observation as a flag (`Bar.tested`): a true test of the phase before the
current one sets it (`Bar.observe`), and a phase's completion clears it (`Bar.settle`). Only a test
sets it: the leave of a wait for that phase, a phase wait's or a waiting arrival's, leaves the
barrier as it was (`Cfg.barMove`), though its thread saw the phase complete. So an arrival that
needs a test, after its thread waited for the phase before, faults unless a test observed that
phase. A language whose definition counts a wait as the observation too asks the check only at the
arrivals whose thread did not wait for the phase before; asked after a wait, the check would fault
where that definition does not.

**An arrival above what its phase still expects** can come: a phase whose arrivals are all in
stays open while its pending count is not `0`, and a phase complete from its start (every member
gone, or none expected) stays open until the barrier's next arrival or drop (`Bar.settle`). By
default such an arrival counts like any other, and the phase closes with it if it is then
complete. A language whose definition makes it undefined asks the check (`noExcess`).

The barrier reads an arrival as its key and the count it names (`BarArr`), which the pool takes
from the request (`ArrOpt.arr`).

A drop carries a kind too: whether it synchronises as an arrival does, as the language's
definition says. The kind changes no state of the barrier: both kinds count the member toward the
expected number from the phase the drop is logged at on, and a drop's request and event carry it
(`BarReq.drop`, `PoolEv.drop`). A member that has arrived in the phase (without waiting) and then
goes counts in the phase by its arrivals only: its drop adds no count there, and counts from the
next phase on (`Bar.late`). A language whose drop counts again in a phase its member arrived in
makes a further arrival that does not wait before the drop. The pool logs a drop at phase `n`, the
first phase it may count in (`Bar.dropPhase`): the barrier's phase, or the next one when its member
arrived in this one, whose leaves the drop does not order, since that phase completes on the
arrivals as it would without the drop.

**A synchronising drop is an arrival at the first phase it counts in**, and orders that phase's
leaves only. A phase whose count an arrival named completes on its arrivals and its pending count
and counts no member gone, so no drop precedes its leaves, and a drop logged at it first counts at
the next phase whose count was not named. Whether a phase's count was named is known only when it
completes, so the barrier keeps the completed phases whose count was named (`Bar.named`, added by
`Bar.settle`), and a leave of phase `m` carries which drops it follows (`Bar.dropsFrom`,
`PoolEv.leave`): none when `m`'s count was named, else those logged from the first phase of the run
of named phases just before `m` (`Bar.runStart`) up to `m`. The graph's barrier edge then reads
only its two labels (`Graph.barE`). A barrier whose arrivals name no count keeps no named phase
(`Bar.CountFree`, kept by every operation but an arrival that names a count), and there a drop
orders the leaves of the phase it is logged at (`Bar.dropsFrom_of_countFree`).

The same object serves the barriers a language may have, by two flags fixed at its creation:

* **Strict**, key agreement: every arrival of a phase carries the same **key**, the language's name
  for the barrier's dynamic instance (such as its site, call stack and loop iteration counts); an
  arrival whose key differs from an earlier arrival's in the phase faults (`BarFail.diverge`). A
  pool stuck with a thread at a strict barrier faults too (`BarFail.stuck`,
  `Cfg.stuck`, `Pool.Basic`; docs: pool, "Barriers in the pool"); a deadlock at a barrier that is
  not strict stays a stop.
* **Exit order**: no arrival may come after a member has gone, nor a member go while the phase has
  arrivals (`BarFail.exit`), for a group whose members must all reach each barrier while none has
  ended. Without exit order, a member's drop counts toward the expected number from the phase the
  others wait at on (from the next one if it arrived in this phase), for a group that waits
  only for the members that have not ended.

The language sets both flags at each creation (`BarReq.new`); neither has a default.

Each fault is raised by the first move that makes it visible: checking at that move rather than at
the phase's completion reports it also when the phase never completes. The kind of each is the
language's (`PoolKinds.bar`, read by `Fault.kind`). By default each is undefined behaviour but a
fault against exit order, of kind `unsupported` (`BarFail.defaultKind`): there a language's
definition may leave unclear what a member's end does to the others, or say it in clauses that
disagree, so the model cannot tell undefined behaviour from a defined end it does not describe, and
the run leaves what the model describes. A language whose definition settles it gives the kinds
that definition says.

An arrival or a drop by a member that has gone is a fault whatever the barrier: a member's end is
its last operation on the barrier. The barrier does not know its members: it counts the arrivals
and the members gone against the expected number, the arrivals alone against a count an arrival
named, and of the thread that asks, `Bar.arrive` and `Bar.drop` check only that it has not gone
(the other checks read the barrier's state, not who asks). A thread that is not a member may
arrive, and its arrival counts toward the phase as a member's would, or drop, and count as a member
gone. A language whose barriers have a fixed membership (a group's threads) keeps the other
threads from making those requests, or raises its own fault for them before it asks the pool. A
barrier is named by an id built like a thread id (its creator's id extended by the index of the
creation among the creator's spawns and barrier creations, `Pool.Tid`), so it does not depend on
the interleaving.

**A test** (`BarReq.test`) asks whether a phase has completed without waiting for it. It selects
the phase (`BarSel`) by its number, or by parity: the last phase completed, when its parity is the
one asked. Its answer (`Bar.answer`) is whether that phase has completed; past phase `0` a parity
test answers by parity alone, true exactly when the current phase's parity differs from the one
asked. At phase `0`, before any completion, a test of the odd parity answers as the language
chooses, by the test's `prior` (`BarSel.parity`): true when the language reads the barrier as
starting after a completed phase of the odd parity, false when it reads it as starting with none;
a test of the even parity is false either way. A true answer that selects a completed phase
(`Bar.testDone`) is the thread's leave of that phase, so a thread that tests a phase until the
answer is true synchronises with the phase's arrivals as a wait would; a true answer at phase `0`
selects no phase, leaves nothing and orders nothing, as a false answer. Either changes nothing at
the barrier but the flag `tested`,
which a true test of the phase before the current one sets (`Bar.observe`), and its event
(`PoolEv.test`) names the barrier and the answer. A test never waits and never stays stuck; of a
barrier that does not exist it faults (`BarFail.absent`).

**A free** (`BarReq.free`) ends a barrier's life. The barrier keeps its place and its id, marked
freed (`Bar.freed`), so that ids stay unique; every later arrival, drop, test or free of it faults
as one of a barrier that does not exist (`BarFail.absent`). A wait for a phase is not checked: a
phase that completed before the free may still be left, and one that had not completed never
completes, since no arrival is recorded any more.

Not modelled: an arrival that counts for more than one member, a phase that waits for a set of
members rather than a count, and values passed through a phase; a language answers `unsupported`
for them.

**Credits.** Phases that complete when every member has arrived, members that drop out for good at
their end, and members that signal a phase without waiting for it follow the phasers of
J. Shirako, D. M. Peixotto, V. Sarkar and W. N. Scherer III, "Phasers: a Unified Deadlock-Free
Construct for Collective and Point-to-Point Synchronization", ICS 2008. A divergence at a strict
barrier as undefined behaviour follows the barrier divergence of A. Betts, N. Chong,
A. F. Donaldson, S. Qadeer and P. Thomson, "GPUVerify: A Verifier for GPU Kernels", OOPSLA 2012
(docs: credits, "The pool").
-/

namespace FVM.Concurrency

/-- **The key of an arrival**: the language's encoding of the dynamic instance of the barrier a
thread reached. Two arrivals at a strict barrier in one phase must carry the same key. A barrier
that is not strict ignores it. -/
abbrev BKey := List Nat

/-- **What an arrival asks besides its key**: whether it synchronises (`kd`), whether its thread
waits for the phase (`wait`), the count it names for its phase (`need`), the change it makes to the
phase's pending count (`tx`), and whether it is an arrival at all (`arrives`). The default, `{}`,
is a synchronising arrival that waits, names no count and leaves the pending count. -/
structure ArrOpt where
  /-- whether the arrival orders its thread's earlier events before the phase's leaves (`sync`),
  or orders nothing (`unsync`); the barrier does not read it, a model reads it off the event -/
  kd : DropKind := .sync
  /-- whether the thread waits for the phase to complete; the pool reads it, the barrier does
  not -/
  wait : Bool := true
  /-- the count the arrival names for its phase: the number of the phase's arrivals that complete
  it, members gone not counting -/
  need : Option Nat := none
  /-- the change the operation makes to its phase's pending count (`Bar.tx`): positive to raise it
  by transactions the phase is to wait for (an expectation), negative to lower it by transactions
  completed (a completion) -/
  tx : Int := 0
  /-- whether the operation is an arrival, which counts toward its phase's count; an operation that
  is not only changes its phase's pending count by `tx` -/
  arrives : Bool := true
  /-- whether the arrival must not complete its phase: one that would faults
  (`BarFail.complete`) -/
  noComplete : Bool := false
  /-- a bound on the phase's pending count: the operation faults when the count after its change
  lies outside `[-bound, bound]` (`BarFail.txRange`) -/
  txBound : Option Nat := none
  /-- whether the arrival needs a test to have observed the completion of the phase before its own
  (`Bar.tested`): at a phase after the first whose predecessor no test observed, it faults
  (`BarFail.untested`). A true test counts, a wait's leave of that phase does not, so an arrival
  that asks it after its thread waited for the phase, with no test of it, faults where a barrier
  that counts a wait as the observation does not -/
  needTested : Bool := false
  /-- whether the arrival must not exceed what its phase still expects: one that comes when the
  phase's arrivals are all in (`Bar.counted`, `Bar.excess`) faults (`BarFail.excess`) -/
  noExcess : Bool := false
  deriving DecidableEq, Repr

/-- **An arrival as the barrier reads it**: its key, the count it names for its phase, the change it
makes to the phase's pending count, and whether it is an arrival at all or an operation on the
pending count alone. The pool builds it from the request (`ArrOpt.arr`); the arrival's kind and
whether its thread waits are not part of it, since the barrier reads neither. -/
structure BarArr where
  /-- the arrival's key, the language's name for the dynamic instance of the barrier the thread
  reached -/
  key : BKey
  /-- the count the arrival names for its phase: the number of the phase's arrivals that complete
  it, members gone not counting -/
  need : Option Nat := none
  /-- the change the operation makes to its phase's pending count (`Bar.tx`): positive for an
  expectation, negative for a completion -/
  tx : Int := 0
  /-- whether the operation is an arrival; one that is not changes only the phase's pending count,
  and the barrier reads neither its key nor its count -/
  arrives : Bool := true
  /-- whether the arrival must not complete its phase (`BarFail.complete`) -/
  noComplete : Bool := false
  /-- a bound on the phase's pending count after the operation's change (`BarFail.txRange`) -/
  txBound : Option Nat := none
  /-- whether the arrival needs a test to have observed the completion of the phase before its own
  (`BarFail.untested`) -/
  needTested : Bool := false
  /-- whether the arrival must not exceed what its phase still expects (`BarFail.excess`) -/
  noExcess : Bool := false
  deriving DecidableEq, Repr

/-- **The arrival a request makes**, as the barrier reads it: the key `key` and what `opt` asks
the barrier. -/
abbrev ArrOpt.arr (opt : ArrOpt) (key : BKey) : BarArr :=
  { key, need := opt.need, tx := opt.tx, arrives := opt.arrives, noComplete := opt.noComplete,
    txBound := opt.txBound, needTested := opt.needTested, noExcess := opt.noExcess }

/-- An arrival a request makes carries the request's key. -/
@[simp] theorem ArrOpt.arr_key (opt : ArrOpt) (key : BKey) : (opt.arr key).key = key := rfl

/-- An arrival a request makes names the count the request names. -/
@[simp] theorem ArrOpt.arr_need (opt : ArrOpt) (key : BKey) : (opt.arr key).need = opt.need := rfl

/-- An arrival a request makes changes the pending count as the request asks. -/
@[simp] theorem ArrOpt.arr_tx (opt : ArrOpt) (key : BKey) : (opt.arr key).tx = opt.tx := rfl

/-- An arrival a request makes is an arrival when the request asks for one. -/
@[simp] theorem ArrOpt.arr_arrives (opt : ArrOpt) (key : BKey) :
    (opt.arr key).arrives = opt.arrives := rfl

/-- An arrival a request makes must not complete its phase when the request says so. -/
@[simp] theorem ArrOpt.arr_noComplete (opt : ArrOpt) (key : BKey) :
    (opt.arr key).noComplete = opt.noComplete := rfl

/-- An arrival a request makes names the request's bound on the pending count. -/
@[simp] theorem ArrOpt.arr_txBound (opt : ArrOpt) (key : BKey) :
    (opt.arr key).txBound = opt.txBound := rfl

/-- An arrival a request makes needs a test when the request says so. -/
@[simp] theorem ArrOpt.arr_needTested (opt : ArrOpt) (key : BKey) :
    (opt.arr key).needTested = opt.needTested := rfl

/-- An arrival a request makes must not exceed what its phase expects when the request says so. -/
@[simp] theorem ArrOpt.arr_noExcess (opt : ArrOpt) (key : BKey) :
    (opt.arr key).noExcess = opt.noExcess := rfl

/-- **Whether a pending count lies outside an operation's bound**: the operation names a bound `n`
(`BarArr.txBound`) and the count `t` is outside `[-n, n]`. An operation that names none bounds
nothing. -/
def BarArr.txOut (a : BarArr) (t : Int) : Bool :=
  match a.txBound with
  | some n => decide (t < -(n : Int) ∨ (n : Int) < t)
  | none => false

/-- An operation that names no bound finds no count outside it. -/
@[simp] theorem BarArr.txOut_of_none {a : BarArr} (h : a.txBound = none) (t : Int) :
    a.txOut t = false := by
  simp [BarArr.txOut, h]

/-- **What a meeting of a rendezvous gathers** (`Pool.Barrier.Rendezvous`): each member that
arrived at it, in the order of the member list, with its payload. -/
abbrev Gather := List (Tid × List Nat)

/-- **A rendezvous request** of a thread, or its wait for a meeting, with the control it resumes
at (`Pool.Barrier.Rendezvous`). The pool answers it by the thread's next move (`Cfg.rdvMove`), as
it answers a barrier request. -/
inductive RdvReq (C : Type) where
  /-- create a rendezvous, strict or not, keeping exit order or not, both the language's choice
  (`Rdv.strict`, `Rdv.exitOrd`); resume at `k` of its id -/
  | new (strict : Bool) (k : Tid → C) (exitOrd : Bool)
  /-- arrive at rendezvous `r` with key `key`, member list `members` and payload `val`, an arrival
  of kind `kd`, then wait for the meeting to complete; resume at `k` of what it gathered -/
  | meet (r : Tid) (key : BKey) (members : List Tid) (val : List Nat) (kd : DropKind)
      (k : Gather → C)
  /-- wait until meeting `n` of rendezvous `r` has completed, having brought payload `val`; resume
  at `k` of what it gathered -/
  | gathered (r : Tid) (n : Nat) (val : List Nat) (k : Gather → C)
  /-- quit rendezvous `r` for good, a quit of kind `kd`, which nothing reads (a quit orders
  nothing); resume at `k` -/
  | quit (r : Tid) (kd : DropKind) (k : C)

/-- **A rendezvous request with its controls mapped by `f`**. -/
def RdvReq.mapCtl {C D : Type} (f : C → D) : RdvReq C → RdvReq D
  | .new s k eo => .new s (f ∘ k) eo
  | .meet r key ms v kd k => .meet r key ms v kd (f ∘ k)
  | .gathered r n v k => .gathered r n v (f ∘ k)
  | .quit r kd k => .quit r kd (f k)

/-- **A rendezvous event**, of the rendezvous the pool event names (`PoolEv.rdv`): its creation,
an arrival of kind `kd` at meeting `n`, the leave of meeting `n` once it completed, a quit of kind
`kd`. -/
inductive RdvEv where
  /-- the tagged thread created the rendezvous -/
  | new
  /-- the tagged thread arrived at meeting `n`, an arrival of kind `kd` -/
  | meet (n : Nat) (kd : DropKind)
  /-- the tagged thread left meeting `n`, which had completed (what it gathered is not on the
  event: `Rdv.result` gives it) -/
  | gathered (n : Nat)
  /-- the tagged thread quit the rendezvous for good, a quit of kind `kd`, which nothing reads -/
  | quit (kd : DropKind)
  deriving DecidableEq, Repr

/-- **What a test of a barrier selects** (`BarReq.test`, `Bar.testDone`, `Bar.answer`): a phase by
its number, or the last phase completed by its parity. -/
inductive BarSel where
  /-- phase `n`: the test is true once phase `n` has completed -/
  | phase (n : Nat)
  /-- the last phase completed, by parity: past phase `0`, the test is true when the barrier's
  current phase is even when `p`, odd when not `p`, the last phase completed then being odd when
  `p`, even when not `p`. At phase `0`, where no phase has completed, a test of the odd parity
  (`p` true) is true exactly when `prior`, the language's reading of the barrier's start: as after
  a completed phase of the odd parity (`prior`), or as before any completion; a test of the even
  parity is false. No default for `prior`, since either reading gets a language with the other
  wrong: a program whose first test of the odd parity must pass at once, such as a pipeline whose
  producer starts with the opposite parity, never passes it when `prior` is false, and a program
  that tests the odd parity for the first phase to complete would pass it before any completion
  when `prior` is true. -/
  | parity (p : Bool) (prior : Bool)
  deriving DecidableEq, Repr

/-- **A barrier request** of a thread, or a thread's wait at a barrier, with the control it
resumes at. The pool answers a request by the thread's next move (`Cfg.barMove`): the step that
makes it blocks the thread, reading only the thread's own state, and the move that answers it reads
and changes the barrier. -/
inductive BarReq (C : Type) where
  /-- create a barrier expecting `n` members, strict or not, keeping exit order or not, both the
  language's choice (`Bar.strict`, `Bar.exitOrd`); resume at `k` of its id -/
  | new (n : Nat) (strict : Bool) (k : Tid → C) (exitOrd : Bool)
  /-- arrive at barrier `b` with key `key`, as `opt` asks, then wait for the phase to complete if
  `opt.wait`; resume at `k` -/
  | arrive (b : Tid) (key : BKey) (k : C) (opt : ArrOpt := {})
  /-- wait until phase `n` of barrier `b` has completed; resume at `k` -/
  | phase (b : Tid) (n : Nat) (k : C)
  /-- leave the members of barrier `b` for good, a drop of kind `kd`; resume at `k` -/
  | drop (b : Tid) (kd : DropKind) (k : C)
  /-- test whether the phase of barrier `b` that `sel` selects has completed, without waiting;
  resume at `k` of the answer (`Bar.answer`) -/
  | test (b : Tid) (sel : BarSel) (k : Bool → C)
  /-- free barrier `b`: it stays in place, marked freed (`Bar.freed`), and every later request on
  it faults `absent`; resume at `k` -/
  | free (b : Tid) (k : C)
  /-- a rendezvous request or wait (`RdvReq`), passed through the barrier requests so that the
  pool's waits keep their shape -/
  | rdv (q : RdvReq C)

/-- **A barrier request with its controls mapped by `f`**: the same request, resuming at `f` of
the control it resumed at. It is how a program whose controls embed another's (a thread's control
inside a larger program's) passes the inner program's requests on. -/
def BarReq.mapCtl {C D : Type} (f : C → D) : BarReq C → BarReq D
  | .new n s k eo => .new n s (f ∘ k) eo
  | .arrive b key k opt => .arrive b key (f k) opt
  | .phase b n k => .phase b n (f k)
  | .drop b kd k => .drop b kd (f k)
  | .test b sel k => .test b sel (f ∘ k)
  | .free b k => .free b (f k)
  | .rdv q => .rdv (q.mapCtl f)

/-- Mapping a request's controls by the identity keeps it. -/
@[simp] theorem BarReq.mapCtl_id {C : Type} (r : BarReq C) : r.mapCtl id = r := by
  cases r with
  | rdv q => cases q <;> rfl
  | _ => rfl

/-- Mapping a request's controls by `f`, then by `g`, maps them by `g ∘ f`. -/
@[simp] theorem BarReq.mapCtl_mapCtl {C D F : Type} (f : C → D) (g : D → F) (r : BarReq C) :
    (r.mapCtl f).mapCtl g = r.mapCtl (g ∘ f) := by
  cases r with
  | rdv q => cases q <;> rfl
  | _ => rfl

/-- **Why a barrier operation faults.** The fault is the thread's that makes it, of the kind the
language gives its reason (`PoolKinds.bar`): by default undefined behaviour, but a fault against
exit order, which is of kind `unsupported` (`BarFail.defaultKind`). The last four are asked by an
option of the operation (`ArrOpt`), off by default. -/
inductive BarFail where
  /-- an arrival, a drop, a test or a free names no barrier, or a barrier freed (`Bar.freed`), or an
  arrival or a quit no rendezvous (a wait for a phase or a meeting of one that does not exist never
  moves, and does not fault) -/
  | absent
  /-- a member that has gone arrives or goes again -/
  | gone
  /-- strict: an arrival's key differs from an earlier arrival's in the phase (a key mismatch); at
  a rendezvous, an arrival clashes with a pending one (`Rdv.clash`) -/
  | diverge
  /-- exit order: an arrival after a member has gone, or a member going while the phase has
  arrivals; at a rendezvous, an arrival whose member list names a thread that has quit, or a quit
  while an arrival pends at a meeting that lists the quitting thread (`Rdv.meet`, `Rdv.quit`) -/
  | exit
  /-- strict: the pool is stuck with this thread waiting at the barrier, or for a meeting of the
  rendezvous -/
  | stuck
  /-- an arrival names a count for its phase that differs from the one an earlier arrival of the
  phase named -/
  | count
  /-- a rendezvous: an arrival whose thread is not in the member set it names
  (`Rdv.meet`, `Pool.Barrier.Rendezvous`) -/
  | notMember
  /-- an arrival that must not complete its phase (`ArrOpt.noComplete`) would complete it -/
  | complete
  /-- an operation that names a bound on the pending count (`ArrOpt.txBound`) leaves the count
  outside it -/
  | txRange
  /-- an arrival that needs a test (`ArrOpt.needTested`) comes at a phase after the first whose
  predecessor no test has observed (`Bar.tested`) -/
  | untested
  /-- an arrival that must not exceed what its phase still expects (`ArrOpt.noExcess`) comes when
  the phase's arrivals are all in (`Bar.excess`) -/
  | excess
  deriving DecidableEq, Repr

/-- **Whether a barrier fault reads every thread**: the fault of a stuck pool (`stuck`), which the
pool raises only once no thread can move (`Cfg.stuck`). -/
def BarFail.global : BarFail → Bool
  | .stuck => true
  | _ => false

/-- **A barrier object**: its id, the number of members it expects, whether it is strict, its
current phase, the arrivals of the phase as it read them (`BarArr`), the members that have gone, whether it
keeps exit order, the count an arrival of the phase named, how many members went after arriving
in the phase, the pending count, whether a test observed the phase before, and whether it was
freed. -/
structure Bar where
  /-- the barrier's id, built like a thread id -/
  id : Tid
  /-- the number of members a phase waits for, those gone included, unless an arrival of the phase
  names another count, which counts arrivals only -/
  expected : Nat
  /-- whether the arrivals of a phase must agree on the key (key agreement) -/
  strict : Bool
  /-- the current phase, from `0`; it only grows -/
  phase : Nat := 0
  /-- the arrivals of the current phase, oldest first, each as the barrier read it -/
  arrived : List (Tid × BarArr) := []
  /-- the members that have gone; each counts toward the expected number from the phase it went in
  on, or from the next one if it had arrived in that phase (`late`) -/
  exited : List Tid := []
  /-- whether no arrival may come after a member has gone, nor a member go while the phase has
  arrivals (exit order); without it, a member's drop counts as its arrival -/
  exitOrd : Bool
  /-- the count the phase's first arrival that named one set, if any -/
  need : Option Nat := none
  /-- the completed phases whose count an arrival named, oldest first
  (`Bar.settle` adds each): such a phase completed on its arrivals and its pending count and
  counted no member gone, so no drop precedes its leaves (`Bar.dropsFrom`) -/
  named : List Nat := []
  /-- how many of the members gone went in the current phase after arriving in it: each counts
  in the phase by its arrival, and as gone only from the next phase on -/
  late : Nat := 0
  /-- the phase's **pending count**: the transactions the phase still waits for, raised by
  expectations and lowered by completions (`BarArr.tx`), below zero when completions came first;
  the phase completes only when it is `0` -/
  tx : Int := 0
  /-- whether a test has observed the completion of the phase before the current one: set by a
  true test of that phase (`Bar.observe`), never by a wait's leave, cleared when a phase completes
  (`Bar.settle`) -/
  tested : Bool := false
  /-- whether the barrier was freed (`BarReq.free`): it keeps its place and its id, so that ids
  stay unique, and every later arrival, drop, test or free of it faults `absent` -/
  freed : Bool := false
  deriving DecidableEq, Repr

namespace Bar

/-- A new barrier with id `b`, expecting `n` members, strict when `s`, keeping exit order when
`eo`: at phase `0`, with no arrival and no member gone. -/
def mk' (b : Tid) (n : Nat) (s eo : Bool) : Bar :=
  { id := b, expected := n, strict := s, exitOrd := eo }

/-- **The count of the current phase**: the one an arrival of the phase named, or else the
expected number. -/
def count (o : Bar) : Nat := o.need.getD o.expected

/-- **Whether the current phase's arrivals are all in**: they reach the count an arrival of the
phase named, if any; otherwise its arrivals and the members gone reach the expected number, a
member that went after arriving in the phase counting once (`late`). The pending count aside. -/
def counted (o : Bar) : Bool :=
  match o.need with
  | some n => n ≤ o.arrived.length
  | none => o.expected + o.late ≤ o.arrived.length + o.exited.length

/-- **Whether the current phase is complete**: its arrivals are all in (`counted`) and its pending
count is `0`, every transaction it expected completed. -/
def full (o : Bar) : Bool := decide (o.tx = 0) && o.counted

/-- **Close the phase if it is complete**: the phase number goes up, the arrivals are cleared,
the count goes back to the expected number, and every member gone counts from the new phase on;
the threads that wait for the phase may now leave (`Cfg.barMove`). It closes one phase: the new
phase, which has no arrival, may be complete already, when every member it expects has gone or it
expects none, and stays open until the barrier's next arrival or drop. So a complete phase has no
arrival (`settle_arrived_of_full`), but a wait for such a phase does not move before then. -/
def settle (o : Bar) : Bar :=
  if o.full then
    { o with phase := o.phase + 1, arrived := [], need := none, late := 0, tested := false,
             named := if o.need.isSome then o.named ++ [o.phase] else o.named }
  else o

/-- **The first phase of the run of named phases that ends just before phase `m`**: `m` itself when
phase `m - 1`'s count was not named (`Bar.named`), or when `m = 0`; otherwise the run start of
`m - 1`. -/
def runStart (o : Bar) : Nat → Nat
  | 0 => 0
  | j + 1 => if j ∈ o.named then o.runStart j else j + 1

/-- **The synchronising drops a leave of completed phase `m` follows**, as the first phase they may
be logged at: `none` when an arrival named `m`'s count (`Bar.named`), so the phase counted no member
gone and no drop precedes its leaves; otherwise `some k` for `k = runStart m`, the drops logged at a
phase from `k` to `m`, each of which first counts as arrived at `m`, the phases from `k` to `m - 1`
having named their counts (`Graph.barE`). -/
def dropsFrom (o : Bar) (m : Nat) : Option Nat :=
  if m ∈ o.named then none else some (o.runStart m)

/-- The barrier with thread `i`'s arrival `a` recorded, the count it names kept as the phase's if
the phase has none, and the phase's pending count changed by `a.tx`; an operation that is not an
arrival changes the pending count only. -/
def record (o : Bar) (i : Tid) (a : BarArr) : Bar :=
  if a.arrives then
    { o with arrived := o.arrived ++ [(i, a)], need := o.need.or a.need, tx := o.tx + a.tx }
  else { o with tx := o.tx + a.tx }

/-- Whether a count an arrival names differs from the one the phase has. -/
def needClash (o : Bar) : Option Nat → Bool
  | some n => o.need.any (· != n)
  | none => false

/-- **Whether an arrival lacks the test it needs**: it needs one (`BarArr.needTested`), its phase
is not the first, and no test has observed the completion of the phase before (`Bar.tested`). -/
def untested (o : Bar) (a : BarArr) : Bool := a.needTested && decide (0 < o.phase) && !o.tested

/-- **Whether an arrival exceeds what its phase still expects**: it asks the check
(`BarArr.noExcess`) and the phase's arrivals are all in before it (`counted`), against the count
it names when the phase has none. Its phase then waits only on its pending count, or was complete
from its start (every member gone, or none expected), and the arrival would count above it. -/
def excess (o : Bar) (a : BarArr) : Bool :=
  a.noExcess && ({ o with need := o.need.or a.need } : Bar).counted

/-- **Thread `i` makes the arrival `a`**, with its key, naming its count if any: a fault if the
barrier was freed (`absent`, as of a barrier that does not exist); if the thread has gone; with
exit order, if a member has gone; at a strict barrier, if an earlier arrival
of the phase has another key; if it names a count other than the phase's; if it needs a test that
no test made (`untested`); if it must not exceed what its phase still expects and the phase's
arrivals are all in (`excess`); if it names a bound that the pending count, changed by `a.tx`, leaves
(`BarArr.txOut`); if it must not complete its phase and would; otherwise the arrival is recorded,
the phase's pending count changed by `a.tx`, and the phase closes if it is complete. An operation
on the pending count alone (`a.arrives` false) faults only if the barrier was freed, its thread has
gone or the count leaves its bound: it is no arrival, so it carries no key and names no count the
barrier reads. -/
def arrive (o : Bar) (i : Tid) (a : BarArr) : Except BarFail Bar :=
  if o.freed then .error .absent
  else if i ∈ o.exited then .error .gone
  else if a.arrives && o.exitOrd && !o.exited.isEmpty then .error .exit
  else if a.arrives && o.strict && o.arrived.any (·.2.key != a.key) then .error .diverge
  else if a.arrives && o.needClash a.need then .error .count
  else if a.arrives && o.untested a then .error .untested
  else if a.arrives && o.excess a then .error .excess
  else if a.txOut (o.tx + a.tx) then .error .txRange
  else if a.arrives && a.noComplete && (o.record i a).full then .error .complete
  else .ok (o.record i a).settle

/-- **The completed phase a test selects**, if it has completed (`BarReq.test`): for `phase n`,
`n` once the barrier's phase is past it; for `parity p`, the last phase completed, `phase - 1`,
when there is one and it is odd when `p`, even when not `p`; `none` otherwise. A test whose answer
is true leaves that phase (`Cfg.barMove`). -/
def testDone (o : Bar) : BarSel → Option Nat
  | .phase n => if n < o.phase then some n else none
  | .parity p _ =>
    if 0 < o.phase ∧ (o.phase - 1) % 2 = (if p then 1 else 0) then some (o.phase - 1) else none

/-- **A test of a phase by its number** finds it completed when the barrier's phase is past it. -/
@[simp] theorem testDone_phase (o : Bar) (n : Nat) :
    o.testDone (.phase n) = if n < o.phase then some n else none := rfl

/-- **A test of the last phase by its parity** finds it completed when a phase has completed and
the last one has the parity asked. -/
@[simp] theorem testDone_parity (o : Bar) (p prior : Bool) :
    o.testDone (.parity p prior) =
      if 0 < o.phase ∧ (o.phase - 1) % 2 = (if p then 1 else 0) then some (o.phase - 1)
      else none := rfl

/-- **A phase a test finds completed has completed**: it is below the barrier's phase. -/
theorem testDone_lt {o : Bar} {s : BarSel} {m : Nat} (h : o.testDone s = some m) :
    m < o.phase := by
  cases s with
  | phase n => simp only [testDone_phase] at h; split at h <;> simp_all
  | parity p prior => simp only [testDone_parity] at h; split at h <;> simp_all <;> omega

/-- **A test reads the barrier's phase only**: two barriers at the same phase answer it alike. -/
theorem testDone_congr {o o' : Bar} (h : o'.phase = o.phase) (s : BarSel) :
    o'.testDone s = o.testDone s := by
  cases s <;> simp only [testDone_phase, testDone_parity, h]

/-- **A test finds a phase completed exactly when a wait for it would leave**: phase `n` of a
barrier at phase `ph`, when `n < ph`. -/
theorem testDone_phase_eq_some {o : Bar} {n m : Nat} :
    o.testDone (.phase n) = some m ↔ n < o.phase ∧ m = n := by
  simp only [testDone_phase]; split
  · simp_all [eq_comm]
  · rename_i h; simp only [reduceCtorEq, false_iff, not_and]; intro h'; omega

/-- **The answer to a test** (`BarReq.test`, `Cfg.barMove`): for `phase n`, whether phase `n` has
completed; for `parity p prior`, past phase `0`, whether the parity of the barrier's current phase
differs from `p` (the phase is even when `p`, odd when not `p`), and at phase `0`, `p && prior`:
the language's reading of the barrier's start (`BarSel.parity`). A true answer selects a completed
phase (`testDone`, `answer_iff`), which the thread leaves, except at phase `0`, where
`parity true true` is true and selects none: no phase has completed, so the answer leaves nothing
and orders nothing. -/
def answer (o : Bar) : BarSel → Bool
  | .phase n => decide (n < o.phase)
  | .parity p prior => (o.phase % 2 == 1) != p && (decide (0 < o.phase) || prior)

/-- **A test of a phase by its number answers** whether the barrier's phase is past it. -/
@[simp] theorem answer_phase (o : Bar) (n : Nat) : o.answer (.phase n) = decide (n < o.phase) :=
  rfl

/-- **A test by parity answers** whether the barrier's current phase has the other parity, at
phase `0` only when the language reads the barrier as starting after a completed phase
(`prior`). -/
@[simp] theorem answer_parity (o : Bar) (p prior : Bool) :
    o.answer (.parity p prior) =
      ((o.phase % 2 == 1) != p && (decide (0 < o.phase) || prior)) := rfl

/-- **An answer reads the barrier's phase only**: two barriers at the same phase answer alike. -/
theorem answer_congr {o o' : Bar} (h : o'.phase = o.phase) (s : BarSel) :
    o'.answer s = o.answer s := by
  cases s <;> simp only [answer_phase, answer_parity, h]

/-- **A true answer selects a completed phase** (`testDone`), except a test of the odd parity at
phase `0` by a language that reads the barrier as starting after a completed phase, which selects
none. -/
theorem answer_iff (o : Bar) (s : BarSel) :
    o.answer s = true ↔ (o.testDone s).isSome ∨ (o.phase = 0 ∧ s = .parity true true) := by
  cases s with
  | phase n => simp [testDone_phase]
  | parity p prior =>
    simp only [answer_parity, testDone_parity, BarSel.parity.injEq]
    rcases Nat.eq_zero_or_pos o.phase with h0 | h0
    · rw [h0]; cases p <;> cases prior <;> simp
    · obtain ⟨m, hm⟩ : ∃ m, o.phase = m + 1 := ⟨o.phase - 1, by omega⟩
      rw [hm]
      cases p <;> rcases Nat.mod_two_eq_zero_or_one m with h | h <;>
        simp [h, Nat.add_mod]

/-- **A test that selects a completed phase answers true.** -/
theorem answer_of_testDone {o : Bar} {s : BarSel} {m : Nat} (h : o.testDone s = some m) :
    o.answer s = true :=
  (answer_iff o s).2 (.inl (by rw [h]; rfl))

/-- **A true answer past phase `0` selects a completed phase.** -/
theorem testDone_of_answer {o : Bar} {s : BarSel} (h : o.answer s = true) (hp : 0 < o.phase) :
    ∃ m, o.testDone s = some m := by
  rcases (answer_iff o s).1 h with h' | ⟨h', -⟩
  · exact Option.isSome_iff_exists.1 h'
  · omega

/-- **The barrier after a test of what `sel` selects** (`Cfg.barMove`): a true test of the phase
before the current one, `phase - 1`, sets `tested`; every other test leaves the barrier as it
was. -/
def observe (o : Bar) (sel : BarSel) : Bar :=
  if o.testDone sel = some (o.phase - 1) then { o with tested := true } else o

/-- **A test changes nothing but `tested`**: the barrier after it is the barrier with `tested`
set to some value. -/
theorem observe_eq (o : Bar) (sel : BarSel) : ∃ t, o.observe sel = { o with tested := t } := by
  unfold observe; split
  · exact ⟨true, rfl⟩
  · exact ⟨o.tested, rfl⟩

/-- A test keeps the barrier's id. -/
@[simp] theorem observe_id (o : Bar) (sel : BarSel) : (o.observe sel).id = o.id := by
  unfold observe; split <;> rfl

/-- A test keeps the phase. -/
@[simp] theorem observe_phase (o : Bar) (sel : BarSel) : (o.observe sel).phase = o.phase := by
  unfold observe; split <;> rfl

/-- A test keeps the phase's arrivals. -/
@[simp] theorem observe_arrived (o : Bar) (sel : BarSel) :
    (o.observe sel).arrived = o.arrived := by
  unfold observe; split <;> rfl

/-- A test keeps the members gone. -/
@[simp] theorem observe_exited (o : Bar) (sel : BarSel) : (o.observe sel).exited = o.exited := by
  unfold observe; split <;> rfl

/-- A test keeps the expected number. -/
@[simp] theorem observe_expected (o : Bar) (sel : BarSel) :
    (o.observe sel).expected = o.expected := by
  unfold observe; split <;> rfl

/-- A test keeps whether the barrier is strict. -/
@[simp] theorem observe_strict (o : Bar) (sel : BarSel) : (o.observe sel).strict = o.strict := by
  unfold observe; split <;> rfl

/-- A test keeps exit order. -/
@[simp] theorem observe_exitOrd (o : Bar) (sel : BarSel) :
    (o.observe sel).exitOrd = o.exitOrd := by
  unfold observe; split <;> rfl

/-- A test keeps the phase's count. -/
@[simp] theorem observe_need (o : Bar) (sel : BarSel) : (o.observe sel).need = o.need := by
  unfold observe; split <;> rfl

/-- A test keeps the members gone late. -/
@[simp] theorem observe_late (o : Bar) (sel : BarSel) : (o.observe sel).late = o.late := by
  unfold observe; split <;> rfl

/-- A test keeps the pending count. -/
@[simp] theorem observe_tx (o : Bar) (sel : BarSel) : (o.observe sel).tx = o.tx := by
  unfold observe; split <;> rfl

/-- **A test sets `tested` exactly when it is true of the phase before the current one**, and
otherwise keeps it. -/
theorem observe_tested (o : Bar) (sel : BarSel) :
    (o.observe sel).tested = (o.tested || decide (o.testDone sel = some (o.phase - 1))) := by
  unfold observe; split <;> simp_all

/-- A test keeps whether the barrier was freed. -/
@[simp] theorem observe_freed (o : Bar) (sel : BarSel) : (o.observe sel).freed = o.freed := by
  unfold observe; split <;> rfl

/-- A test answers alike after another test: it reads the phase only. -/
@[simp] theorem testDone_observe (o : Bar) (sel s : BarSel) :
    (o.observe sel).testDone s = o.testDone s :=
  testDone_congr (observe_phase o sel) s

/-- A test's answer is the same after another test: it reads the phase only. -/
@[simp] theorem answer_observe (o : Bar) (sel s : BarSel) :
    (o.observe sel).answer s = o.answer s :=
  answer_congr (observe_phase o sel) s

/-- The barrier with thread `i` among the members gone, counted from the next phase on if it
has arrived in this one (`late`). -/
def recordDrop (o : Bar) (i : Tid) : Bar :=
  { o with exited := o.exited ++ [i],
           late := if i ∈ o.arrived.map Prod.fst then o.late + 1 else o.late }

/-- **The phase a drop by thread `i` is logged at** (`PoolEv.drop`), the first phase it may count
in: the next phase when `i` has arrived in this one and the phase is not complete, the drop then
leaving this phase's count as it was (`late`); otherwise this one. A phase already complete when
the drop comes has no arrival (`settle_arrived_of_full`: the move that completed it closed it, and
the phase after starts with none), so `i` has not arrived in it, and it closes in the drop's move,
which logs the drop at it. -/
def dropPhase (o : Bar) (i : Tid) : Nat :=
  if o.full = false ∧ i ∈ o.arrived.map Prod.fst then o.phase + 1 else o.phase

/-- **Thread `i` leaves the members for good**: a fault if the barrier was freed (`absent`), if the
thread has gone already, or, with exit order, if a thread has arrived in the phase; otherwise it
counts toward the expected number from this phase on, or from the next one if it has arrived in
this one, and the phase closes if it is complete. -/
def drop (o : Bar) (i : Tid) : Except BarFail Bar :=
  if o.freed then .error .absent
  else if i ∈ o.exited then .error .gone
  else if o.exitOrd && !o.arrived.isEmpty then .error .exit
  else .ok (o.recordDrop i).settle

@[simp] theorem settle_id (o : Bar) : o.settle.id = o.id := by unfold settle; split <;> rfl

@[simp] theorem settle_strict (o : Bar) : o.settle.strict = o.strict := by
  unfold settle; split <;> rfl

@[simp] theorem settle_exitOrd (o : Bar) : o.settle.exitOrd = o.exitOrd := by
  unfold settle; split <;> rfl

@[simp] theorem settle_expected (o : Bar) : o.settle.expected = o.expected := by
  unfold settle; split <;> rfl

theorem settle_phase (o : Bar) : o.settle.phase = o.phase ∨ o.settle.phase = o.phase + 1 := by
  unfold settle; split
  · exact .inr rfl
  · exact .inl rfl

/-- Closing a phase keeps the pending count: a phase closes only when it is `0`, and the next phase
starts from it. -/
@[simp] theorem settle_tx (o : Bar) : o.settle.tx = o.tx := by unfold settle; split <;> rfl

/-- **A completed phase clears `tested`**: no test has observed the phase that just completed. -/
theorem settle_tested (o : Bar) : o.settle.tested = (o.tested && !o.full) := by
  unfold settle; split <;> simp_all

/-- Closing a phase keeps whether the barrier was freed. -/
@[simp] theorem settle_freed (o : Bar) : o.settle.freed = o.freed := by unfold settle; split <;> rfl

/-- A barrier with no member gone late keeps none when it settles. -/
theorem settle_late_of {o : Bar} (h : o.late = 0) : o.settle.late = 0 := by
  unfold settle; split <;> simp [h]

/-- An arrival that names no count records only the arrival. -/
@[simp] theorem record_none (o : Bar) (i : Tid) (key : BKey) :
    o.record i { key } = { o with arrived := o.arrived ++ [(i, ({ key } : BarArr))] } := by
  simp [record]

/-- **A phase is complete** when its arrivals are all in and its pending count is `0`. -/
theorem full_iff (o : Bar) : o.full = true ↔ o.tx = 0 ∧ o.counted = true := by
  simp [full]

/-- **A phase whose pending count is `0` is complete** when its arrivals are all in. -/
theorem full_of_tx {o : Bar} (ht : o.tx = 0) : o.full = o.counted := by
  simp [full, ht]

/-- **A phase whose pending count is not `0` is not complete**, whatever its arrivals. -/
theorem full_of_tx_ne {o : Bar} (ht : o.tx ≠ 0) : o.full = false := by
  simp [full, ht]

/-- **A phase with no count named has its arrivals all in** when its arrivals and the members gone
reach the expected number, a member that went after arriving in the phase counting once. -/
theorem counted_of_need {o : Bar} (h : o.need = none) :
    o.counted = decide (o.expected + o.late ≤ o.arrived.length + o.exited.length) := by
  simp [counted, h]

/-- **A phase whose count an arrival named has its arrivals all in** when its arrivals alone reach
it. -/
theorem counted_of_need_some {o : Bar} {n : Nat} (h : o.need = some n) :
    o.counted = decide (n ≤ o.arrived.length) := by
  simp [counted, h]

/-- **A phase with no count named and no transaction pending is full** when its arrivals and the
members gone reach the expected number, a member that went after arriving in the phase counting
once. -/
theorem full_of_need {o : Bar} (h : o.need = none) (ht : o.tx = 0) :
    o.full = decide (o.expected + o.late ≤ o.arrived.length + o.exited.length) := by
  rw [full_of_tx ht, counted_of_need h]

/-- **A phase whose count an arrival named, with no transaction pending, is full** when its
arrivals alone reach it. -/
theorem full_of_need_some {o : Bar} {n : Nat} (h : o.need = some n) (ht : o.tx = 0) :
    o.full = decide (n ≤ o.arrived.length) := by
  rw [full_of_tx ht, counted_of_need_some h]

/-- An arrival names a count that clashes only when it names one. -/
@[simp] theorem needClash_none (o : Bar) : o.needClash none = false := rfl

/-- Recording an arrival adds it to the phase's arrivals, whatever count it names. -/
@[simp] theorem record_arrived {a : BarArr} (o : Bar) (i : Tid) (h : a.arrives = true) :
    (o.record i a).arrived = o.arrived ++ [(i, a)] := by simp [record, h]

/-- Recording an operation on the pending count alone keeps the phase's arrivals. -/
@[simp] theorem record_arrived_of_not {a : BarArr} (o : Bar) (i : Tid) (h : a.arrives = false) :
    (o.record i a).arrived = o.arrived := by simp [record, h]

/-- Recording an operation keeps the barrier's id. -/
@[simp] theorem record_id (o : Bar) (i : Tid) (a : BarArr) :
    (o.record i a).id = o.id := by unfold record; split <;> rfl

/-- Recording an operation keeps the phase. -/
@[simp] theorem record_phase (o : Bar) (i : Tid) (a : BarArr) :
    (o.record i a).phase = o.phase := by unfold record; split <;> rfl

/-- Recording an operation keeps the members gone. -/
@[simp] theorem record_exited (o : Bar) (i : Tid) (a : BarArr) :
    (o.record i a).exited = o.exited := by unfold record; split <;> rfl

/-- Recording an operation keeps the expected number. -/
@[simp] theorem record_expected (o : Bar) (i : Tid) (a : BarArr) :
    (o.record i a).expected = o.expected := by unfold record; split <;> rfl

/-- Recording an operation keeps whether the barrier is strict. -/
@[simp] theorem record_strict (o : Bar) (i : Tid) (a : BarArr) :
    (o.record i a).strict = o.strict := by unfold record; split <;> rfl

/-- Recording an operation keeps exit order. -/
@[simp] theorem record_exitOrd (o : Bar) (i : Tid) (a : BarArr) :
    (o.record i a).exitOrd = o.exitOrd := by unfold record; split <;> rfl

/-- Recording an operation keeps the members gone late. -/
@[simp] theorem record_late (o : Bar) (i : Tid) (a : BarArr) :
    (o.record i a).late = o.late := by unfold record; split <;> rfl

/-- Recording an operation keeps whether a test observed the phase before. -/
@[simp] theorem record_tested (o : Bar) (i : Tid) (a : BarArr) :
    (o.record i a).tested = o.tested := by unfold record; split <;> rfl

/-- Recording an operation keeps whether the barrier was freed. -/
@[simp] theorem record_freed (o : Bar) (i : Tid) (a : BarArr) :
    (o.record i a).freed = o.freed := by unfold record; split <;> rfl

/-- **Recording an operation changes the pending count by what it asks**, an arrival or not. -/
@[simp] theorem record_tx (o : Bar) (i : Tid) (a : BarArr) :
    (o.record i a).tx = o.tx + a.tx := by unfold record; split <;> rfl

/-- Recording an arrival sets the phase's count to the one it names, if the phase has none; an
operation on the pending count alone keeps it. -/
theorem record_need (o : Bar) (i : Tid) (a : BarArr) :
    (o.record i a).need = if a.arrives then o.need.or a.need else o.need := by
  unfold record; split <;> rfl

/-- **An arrival among the phase's arrivals once an operation is recorded** was among them before,
or is the operation's own. -/
theorem mem_record_arrived {o : Bar} {i : Tid} {a : BarArr} {p : Tid × BarArr}
    (h : p ∈ (o.record i a).arrived) : p ∈ o.arrived ∨ p = (i, a) := by
  unfold record at h; split at h <;> simp_all

/-- **An arrival that names no count** records itself and its change of the pending count. -/
theorem record_of_arrives {a : BarArr} (o : Bar) (i : Tid) (hn : a.need = none)
    (ha : a.arrives = true) :
    o.record i a = { o with arrived := o.arrived ++ [(i, a)], tx := o.tx + a.tx } := by
  simp [record, ha, hn]

/-- **An operation on the pending count alone** records only the change of the count. -/
theorem record_of_not {a : BarArr} (o : Bar) (i : Tid) (h : a.arrives = false) :
    o.record i a = { o with tx := o.tx + a.tx } := by simp [record, h]

/-- **An arrival's answer**, at whatever count it names: the barrier with the arrival recorded,
settled. -/
theorem arrive_ok' {o o' : Bar} {i : Tid} {a : BarArr}
    (h : o.arrive i a = .ok o') : o' = (o.record i a).settle := by
  unfold arrive at h
  (repeat' split at h) <;> cases h <;> rfl

/-- **An arrival's answer**, when it names no count and leaves the pending count, whatever else it
asks: the barrier with the arrival recorded, settled. -/
theorem arrive_ok_of_need {o o' : Bar} {i : Tid} {a : BarArr} (hn : a.need = none)
    (ht : a.tx = 0) (ha : a.arrives = true)
    (h : o.arrive i a = .ok o') : o' = { o with arrived := o.arrived ++ [(i, a)] }.settle := by
  rw [arrive_ok' h]; simp [record, hn, ht, ha]

/-- **The answer to an operation on the pending count alone**: it faults only if the barrier was
freed, its thread has gone or the count leaves the bound it names, and otherwise changes the count
and closes the phase if that completes it. -/
theorem arrive_of_not {o : Bar} {i : Tid} {a : BarArr} (ha : a.arrives = false) :
    o.arrive i a = if o.freed then .error .absent
      else if i ∈ o.exited then .error .gone
      else if a.txOut (o.tx + a.tx) then .error .txRange
      else .ok { o with tx := o.tx + a.tx }.settle := by
  simp [arrive, ha, record_of_not o i ha]

/-- **An arrival that asks none of the checks reading the barrier's state** (no test needed, no
bound, free to complete its phase and to exceed what it expects) is answered as before them: the
barrier faults for the other reasons only. -/
theorem arrive_of_plain {o : Bar} {i : Tid} {a : BarArr} (hn : a.noComplete = false)
    (hb : a.txBound = none) (ht : a.needTested = false) (he : a.noExcess = false) :
    o.arrive i a =
      if o.freed then .error .absent
      else if i ∈ o.exited then .error .gone
      else if a.arrives && o.exitOrd && !o.exited.isEmpty then .error .exit
      else if a.arrives && o.strict && o.arrived.any (·.2.key != a.key) then .error .diverge
      else if a.arrives && o.needClash a.need then .error .count
      else .ok (o.record i a).settle := by
  simp [arrive, untested, excess, hn, hb, ht, he]

/-- **An arrival whose checks pass** (it lacks no test it needs, exceeds nothing, keeps the pending
count within its bound, and completes no phase it must not) is answered as an arrival that asks
none of them (`arrive_of_plain`): the checks it asks change no answer. Provisional. -/
theorem arrive_of_pass {o : Bar} {i : Tid} {a : BarArr} (ht : o.untested a = false)
    (he : o.excess a = false) (hb : a.txOut (o.tx + a.tx) = false)
    (hn : (a.noComplete && (o.record i a).full) = false) :
    o.arrive i a =
      if o.freed then .error .absent
      else if i ∈ o.exited then .error .gone
      else if a.arrives && o.exitOrd && !o.exited.isEmpty then .error .exit
      else if a.arrives && o.strict && o.arrived.any (·.2.key != a.key) then .error .diverge
      else if a.arrives && o.needClash a.need then .error .count
      else .ok (o.record i a).settle := by
  have hn' : (a.arrives && a.noComplete && (o.record i a).full) = false := by
    cases a.arrives <;> simp_all
  unfold arrive
  simp only [ht, he, hb, hn', Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- **An arrival's answer**, when it names no count: the barrier with the arrival recorded,
settled. -/
theorem arrive_ok {o o' : Bar} {i : Tid} {key : BKey} (h : o.arrive i { key } = .ok o') :
    o' = { o with arrived := o.arrived ++ [(i, ({ key } : BarArr))] }.settle := by
  rw [arrive_ok' h, record_none]

/-- **A drop's answer**: the barrier with the member gone recorded, settled. -/
theorem drop_ok' {o o' : Bar} {i : Tid} (h : o.drop i = .ok o') : o' = (o.recordDrop i).settle := by
  unfold drop at h
  (repeat' split at h) <;> cases h <;> rfl

/-- **An arrival at a freed barrier faults `absent`**, as one at a barrier that does not exist. -/
theorem arrive_freed {o : Bar} (h : o.freed = true) (i : Tid) (a : BarArr) :
    o.arrive i a = .error .absent := by
  simp [arrive, h]

/-- **A drop from a freed barrier faults `absent`**, as one from a barrier that does not exist. -/
theorem drop_freed {o : Bar} (h : o.freed = true) (i : Tid) : o.drop i = .error .absent := by
  simp [drop, h]

/-- **A barrier that answers an arrival was not freed**, and the barrier after it is not either. -/
theorem arrive_freed_eq {o o' : Bar} {i : Tid} {a : BarArr} (h : o.arrive i a = .ok o') :
    o.freed = false ∧ o'.freed = false := by
  have hf : o.freed = false := by
    cases hf : o.freed
    · rfl
    · rw [arrive_freed hf] at h; cases h
  rw [arrive_ok' h]; exact ⟨hf, by simp [hf]⟩

/-- **A barrier that answers a drop was not freed**, and the barrier after it is not either. -/
theorem drop_freed_eq {o o' : Bar} {i : Tid} (h : o.drop i = .ok o') :
    o.freed = false ∧ o'.freed = false := by
  have hf : o.freed = false := by
    cases hf : o.freed
    · rfl
    · rw [drop_freed hf] at h; cases h
  rw [drop_ok' h]; exact ⟨hf, by rw [settle_freed]; exact hf⟩

/-- Recording a member gone keeps the barrier's id. -/
@[simp] theorem recordDrop_id (o : Bar) (i : Tid) : (o.recordDrop i).id = o.id := rfl

/-- Recording a member gone keeps the phase. -/
@[simp] theorem recordDrop_phase (o : Bar) (i : Tid) : (o.recordDrop i).phase = o.phase := rfl

/-- Recording a member gone keeps the phase's arrivals. -/
@[simp] theorem recordDrop_arrived (o : Bar) (i : Tid) :
    (o.recordDrop i).arrived = o.arrived := rfl

/-- Recording a member gone adds it to the members gone. -/
@[simp] theorem recordDrop_exited (o : Bar) (i : Tid) :
    (o.recordDrop i).exited = o.exited ++ [i] := rfl

/-- Recording a member gone keeps the phase's count. -/
@[simp] theorem recordDrop_need (o : Bar) (i : Tid) : (o.recordDrop i).need = o.need := rfl

/-- Recording a member gone keeps the expected number. -/
@[simp] theorem recordDrop_expected (o : Bar) (i : Tid) :
    (o.recordDrop i).expected = o.expected := rfl

/-- Recording a member gone keeps the pending count. -/
@[simp] theorem recordDrop_tx (o : Bar) (i : Tid) : (o.recordDrop i).tx = o.tx := rfl

/-- Recording a member gone keeps whether a test observed the phase before. -/
@[simp] theorem recordDrop_tested (o : Bar) (i : Tid) : (o.recordDrop i).tested = o.tested := rfl

/-- Recording a member gone keeps whether the barrier was freed. -/
@[simp] theorem recordDrop_freed (o : Bar) (i : Tid) : (o.recordDrop i).freed = o.freed := rfl

/-- A member that has not arrived in the phase counts as gone at once. -/
theorem recordDrop_of_not_mem {o : Bar} {i : Tid} (h : i ∉ o.arrived.map Prod.fst) :
    o.recordDrop i = { o with exited := o.exited ++ [i] } := by
  simp [recordDrop, h]

/-- In a phase with no arrival, a member that goes counts as gone at once. -/
theorem recordDrop_of_nil {o : Bar} {i : Tid} (h : o.arrived = []) :
    o.recordDrop i = { o with exited := o.exited ++ [i] } :=
  recordDrop_of_not_mem (by simp [h])

/-- **A drop's answer**, by a member that has not arrived in the phase: the barrier with the
member gone, settled. -/
theorem drop_ok {o o' : Bar} {i : Tid} (h : o.drop i = .ok o') (ha : i ∉ o.arrived.map Prod.fst) :
    o' = { o with exited := o.exited ++ [i] }.settle := by
  rw [drop_ok' h, recordDrop_of_not_mem ha]

/-- A drop is logged at the barrier's phase or the next one. -/
theorem dropPhase_cases (o : Bar) (i : Tid) :
    o.dropPhase i = o.phase ∨ (o.dropPhase i = o.phase + 1 ∧ o.full = false ∧
      i ∈ o.arrived.map Prod.fst) := by
  unfold dropPhase; split
  · rename_i h; exact .inr ⟨rfl, h⟩
  · exact .inl rfl

/-- A drop counts from the barrier's phase on. -/
theorem phase_le_dropPhase (o : Bar) (i : Tid) : o.phase ≤ o.dropPhase i := by
  rcases o.dropPhase_cases i with h | ⟨h, -⟩ <;> omega

/-- A drop by a member that has not arrived in the phase is logged at it. -/
theorem dropPhase_of_not_mem {o : Bar} {i : Tid} (h : i ∉ o.arrived.map Prod.fst) :
    o.dropPhase i = o.phase := by
  simp [dropPhase, h]

/-- **A member that has arrived in the phase leaves its completion as it was when it goes.** -/
theorem full_recordDrop_of_mem {o : Bar} {i : Tid} (h : i ∈ o.arrived.map Prod.fst) :
    (o.recordDrop i).full = o.full := by
  simp only [full, recordDrop_tx]
  congr 1
  cases hn : o.need with
  | some n => rw [counted_of_need_some (by simpa using hn), counted_of_need_some hn]; rfl
  | none =>
    rw [counted_of_need (by simpa using hn), counted_of_need hn]
    simp only [recordDrop, h, ↓reduceIte, List.length_append, List.length_singleton,
      decide_eq_decide]
    omega

/-- **Recording a member gone never makes a complete phase incomplete.** -/
theorem full_recordDrop {o : Bar} (i : Tid) (h : o.full = true) : (o.recordDrop i).full = true := by
  by_cases hi : i ∈ o.arrived.map Prod.fst
  · rw [full_recordDrop_of_mem hi, h]
  · rw [recordDrop_of_not_mem hi]
    rw [full_iff] at h ⊢
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    unfold counted at h2 ⊢
    cases hn : o.need <;>
      simp only [hn, List.length_append, List.length_singleton, decide_eq_true_eq] at h2 ⊢ <;> omega

/-- **A drop that counts from the next phase closes none**: the phase stays. -/
theorem drop_phase_of_late {o o' : Bar} {i : Tid} (h : o.drop i = .ok o')
    (hl : o.dropPhase i = o.phase + 1) : o'.phase = o.phase := by
  rcases o.dropPhase_cases i with h' | ⟨-, hf, hm⟩
  · omega
  · rw [drop_ok' h]
    have : (o.recordDrop i).full = false := by rw [full_recordDrop_of_mem hm, hf]
    simp [settle, this]

/-- **A complete phase has no arrival** once the barrier has settled, as after every arrival and
drop (`arrive_ok'`, `drop_ok'`): the move that completes a phase closes it, and the phase after
starts with no arrival, though it may be complete already (`settle`). -/
theorem settle_arrived_of_full (o : Bar) (h : o.settle.full = true) : o.settle.arrived = [] := by
  unfold settle at h ⊢
  split
  · rfl
  · rename_i hf; split at h
    · contradiction
    · exact absurd h (by simpa using hf)

/-- An arrival adds no member gone late: a barrier with none keeps none. -/
theorem arrive_late {o o' : Bar} {i : Tid} {a : BarArr} (h : o.arrive i a = .ok o')
    (hl : o.late = 0) : o'.late = 0 := by
  rw [arrive_ok' h]; exact settle_late_of (by rw [record_late, hl])

/-- **With exit order, a drop is never late**: it comes only while the phase has no arrival
(`BarFail.exit`), so it is logged at the barrier's phase and adds no member gone late. A barrier
with exit order thus keeps `late` at `0` (with `arrive_late`), and logs a drop at the phase it
comes in. -/
theorem drop_late_of_exitOrd {o o' : Bar} {i : Tid} (he : o.exitOrd = true)
    (h : o.drop i = .ok o') : o.dropPhase i = o.phase ∧ (o.late = 0 → o'.late = 0) := by
  have harr : o.arrived = [] := by
    unfold drop at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i h2; simpa [he] using h2
  refine ⟨dropPhase_of_not_mem (by simp [harr]), fun hl => ?_⟩
  rw [drop_ok' h, recordDrop_of_nil harr]
  exact settle_late_of hl

/-- An arrival keeps the barrier's id. -/
theorem arrive_id {o o' : Bar} {i : Tid} {a : BarArr}
    (h : o.arrive i a = .ok o') : o'.id = o.id := by
  rw [arrive_ok' h]; simp

/-- A drop keeps the barrier's id. -/
theorem drop_id {o o' : Bar} {i : Tid} (h : o.drop i = .ok o') : o'.id = o.id := by
  rw [drop_ok' h]; simp [recordDrop]

/-- **An arrival never reopens a phase**: the phase stays or goes up by one. -/
theorem arrive_phase {o o' : Bar} {i : Tid} {a : BarArr}
    (h : o.arrive i a = .ok o') : o'.phase = o.phase ∨ o'.phase = o.phase + 1 := by
  rw [arrive_ok' h, ← record_phase o i a]; exact settle_phase _

/-- **A drop never reopens a phase**: the phase stays or goes up by one. -/
theorem drop_phase {o o' : Bar} {i : Tid} (h : o.drop i = .ok o') :
    o'.phase = o.phase ∨ o'.phase = o.phase + 1 := by
  rw [drop_ok' h]; exact settle_phase _

/-! ### The named phases (`named`, `runStart`, `dropsFrom`) -/

/-- **Closing a phase names it** when an arrival of it named its count. Provisional. -/
theorem settle_named (o : Bar) :
    o.settle.named = if o.full ∧ o.need.isSome then o.named ++ [o.phase] else o.named := by
  unfold settle; by_cases hf : o.full <;> by_cases hn : o.need.isSome <;> simp [hf, hn]

/-- Provisional: recording an operation keeps the named phases. -/
@[simp] theorem record_named (o : Bar) (i : Tid) (a : BarArr) :
    (o.record i a).named = o.named := by unfold record; split <;> rfl

/-- Provisional: recording a drop keeps the named phases. -/
@[simp] theorem recordDrop_named (o : Bar) (i : Tid) : (o.recordDrop i).named = o.named := rfl

/-- Provisional: a test keeps the named phases. -/
@[simp] theorem observe_named (o : Bar) (sel : BarSel) : (o.observe sel).named = o.named := by
  obtain ⟨t, h⟩ := observe_eq o sel; rw [h]

/-- **Closing a phase keeps which earlier phases are named**: it adds at most the phase it closes.
Provisional. -/
theorem mem_settle_named {o : Bar} {j : Nat} (hj : j < o.phase) :
    j ∈ o.settle.named ↔ j ∈ o.named := by
  rw [settle_named]; split
  · simp only [List.mem_append, List.mem_singleton, or_iff_left_iff_imp]; intro h; omega
  · exact .rfl

/-- Provisional: the run start of `m` reads only which phases below `m` are named. -/
theorem runStart_congr {o o' : Bar} {m : Nat} (h : ∀ j < m, j ∈ o.named ↔ j ∈ o'.named) :
    o.runStart m = o'.runStart m := by
  induction m with
  | zero => rfl
  | succ j ih =>
    simp only [runStart, h j (Nat.lt_succ_self j),
      ih fun l hl => h l (Nat.lt_succ_of_lt hl)]

/-- **What a leave of phase `m` follows reads only which phases up to `m` are named.**
Provisional. -/
theorem dropsFrom_congr {o o' : Bar} {m : Nat} (h : ∀ j ≤ m, j ∈ o.named ↔ j ∈ o'.named) :
    o.dropsFrom m = o'.dropsFrom m := by
  simp only [dropsFrom, h m (Nat.le_refl m),
    runStart_congr fun j hj => h j (Nat.le_of_lt hj)]

/-- Provisional: closing a phase keeps what a leave of a completed phase follows. -/
theorem dropsFrom_settle {o : Bar} {m : Nat} (hm : m < o.phase) :
    o.settle.dropsFrom m = o.dropsFrom m :=
  dropsFrom_congr fun _ hj => mem_settle_named (by omega)

/-- **An arrival keeps what a leave of a completed phase follows.** Provisional. -/
theorem dropsFrom_arrive {o o' : Bar} {i : Tid} {a : BarArr} (h : o.arrive i a = .ok o')
    {m : Nat} (hm : m < o.phase) : o'.dropsFrom m = o.dropsFrom m := by
  rw [arrive_ok' h, dropsFrom_settle (by rw [record_phase]; exact hm)]
  exact dropsFrom_congr fun j _ => by rw [record_named]

/-- **A drop keeps what a leave of a completed phase follows.** Provisional. -/
theorem dropsFrom_drop {o o' : Bar} {i : Tid} (h : o.drop i = .ok o') {m : Nat}
    (hm : m < o.phase) : o'.dropsFrom m = o.dropsFrom m := by
  rw [drop_ok' h, dropsFrom_settle (by rw [recordDrop_phase]; exact hm)]
  exact dropsFrom_congr fun j _ => by rw [recordDrop_named]

/-- Provisional: a test keeps what every leave follows. -/
@[simp] theorem dropsFrom_observe (o : Bar) (sel : BarSel) (m : Nat) :
    (o.observe sel).dropsFrom m = o.dropsFrom m :=
  dropsFrom_congr fun j _ => by rw [observe_named]

/-- **At a barrier no arrival of which named a count, a leave of phase `m` follows the drops logged
at `m`**, the edges of a barrier without named counts. Provisional. -/
theorem dropsFrom_of_named_nil {o : Bar} (h : o.named = []) (m : Nat) :
    o.dropsFrom m = some m := by
  have hr : ∀ j, o.runStart j = j := by
    intro j; induction j with
    | zero => rfl
    | succ j _ => simp [runStart, h]
  simp [dropsFrom, h, hr]

/-- **Closing a phase whose count no arrival named keeps the named phases.** Provisional. -/
theorem settle_named_of_need {o : Bar} (h : o.need = none) : o.settle.named = o.named := by
  rw [settle_named]; simp [h]

/-- **A barrier at which no arrival has named a count**: no completed phase is named (`named`) and
the current phase's count is not named (`need`). Provisional. A new barrier is one
(`mk'_countFree`), and every operation keeps it but an arrival that names a count
(`arrive_countFree`, `drop_countFree`, `observe_countFree`, `freed_countFree`), so a barrier whose
arrivals name no count stays one; there a leave of phase `m` follows the drops logged at `m`
(`dropsFrom_of_countFree`). -/
def CountFree (o : Bar) : Prop := o.named = [] ∧ o.need = none

/-- Provisional: a new barrier names no count. -/
theorem mk'_countFree (b : Tid) (n : Nat) (s eo : Bool) : (mk' b n s eo).CountFree := ⟨rfl, rfl⟩

/-- Provisional: closing a phase keeps a barrier that names no count. -/
theorem settle_countFree {o : Bar} (h : o.CountFree) : o.settle.CountFree := by
  refine ⟨?_, ?_⟩
  · rw [settle_named_of_need h.2]; exact h.1
  · unfold settle; split
    · rfl
    · exact h.2

/-- **An arrival that names no count keeps a barrier that names none**. Provisional. -/
theorem arrive_countFree {o o' : Bar} {i : Tid} {a : BarArr} (h : o.arrive i a = .ok o')
    (hc : o.CountFree) (ha : a.need = none) : o'.CountFree := by
  rw [arrive_ok' h]
  refine settle_countFree ⟨by rw [record_named]; exact hc.1, ?_⟩
  rw [record_need, hc.2, ha]; split <;> rfl

/-- Provisional: a drop keeps a barrier that names no count. -/
theorem drop_countFree {o o' : Bar} {i : Tid} (h : o.drop i = .ok o') (hc : o.CountFree) :
    o'.CountFree := by
  rw [drop_ok' h]
  exact settle_countFree ⟨by rw [recordDrop_named]; exact hc.1, by rw [recordDrop_need]; exact hc.2⟩

/-- Provisional: a test keeps a barrier that names no count. -/
theorem observe_countFree {o : Bar} (hc : o.CountFree) (sel : BarSel) :
    (o.observe sel).CountFree :=
  ⟨by rw [observe_named]; exact hc.1, by rw [observe_need]; exact hc.2⟩

/-- Provisional: freeing a barrier (`Cfg.barMove`'s free) keeps a barrier that names no count. -/
theorem freed_countFree {o : Bar} (hc : o.CountFree) : ({ o with freed := true } : Bar).CountFree :=
  hc

/-- **At a barrier that names no count, a leave of phase `m` follows the drops logged at `m`**, so a
synchronising drop orders the leaves of the phase it is logged at. Provisional. -/
theorem dropsFrom_of_countFree {o : Bar} (hc : o.CountFree) (m : Nat) : o.dropsFrom m = some m :=
  dropsFrom_of_named_nil hc.1 m

end Bar

end FVM.Concurrency
