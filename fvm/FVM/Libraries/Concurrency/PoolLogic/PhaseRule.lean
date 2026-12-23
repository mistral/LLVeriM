import FVM.Libraries.Concurrency.PoolLogic.Logic
import FVM.Libraries.Concurrency.Pool.Barrier.Uniform.Phase

/-!
# The pool logic at barriers: the phase rule

The pool logic (`PoolLogic.Logic`) at a second ghost component, the barriers', for threads that
synchronise at barriers (docs: pool logic, "Barriers and the phase rule"). At the join permissions
(`joinGhost`), a thread at a barrier has the assertion `False` (`wtA`), so no configuration that
satisfies the invariant has a thread at a barrier (`PInv.no_bar_wait`), and a program has no
specification whose invariant holds at a start from which an interleaving reaches a barrier
request. At the barriers' component (`barGhost`), a thread waiting at a barrier has an assertion,
and a barrier passes resources between its members.

Each barrier has a **barrier protocol** (`BarProtocol`), chosen by the proof of the step that
requests the barrier, the program asking only for the number of members, the strictness and the
exit order, and fixed from then on: how many members it has (its **slots**), how many phases they
go through together, and for each phase `n` and slot `s` the resource `pre n s` the member of slot
`s` hands in when it arrives and the resource `post n s` it takes out when it leaves.
**The phase rule**: the members redistribute their resources through the barrier, provided
`∗ₛ pre n s ⊢ ∗ₛ post n s` over the slots (`BarProtocol.phase_rule`). The barrier holds the
resources handed in until the phase completes, then the ones to take out until each member leaves
(`barHeld`).

## Slots and the ghost state

A slot is a ghost right, held by one thread (`BarSlot`): the creator of a barrier holds all its
slots, and a thread passes some of the slots it holds to a thread it spawns, as it passes join
permissions. A thread's assertions receive the slots it holds as a ghost argument, its **view**
(`BarView`: for each barrier and slot, the protocol and the number of phases the holder has arrived
at), as they receive its join permissions; only the pool changes it. A member arrives with one slot
of the barrier, the only one it holds whose phases are not over, at the phase its slot has reached,
with the protocol's key at a strict barrier; after its last phase it may drop the slot, or keep it,
idle. A slot is idle, waiting (arrived at its phase, its holder waiting for it), or **pending**
(arrived at its phase without waiting, its holder running on, `BarSlot.pend`): the barrier counts
a pending slot as a waiting one, its holder does not wait, and its entry in the view is past every
phase (`BarSlot.entry`), so that only a test moves it on. The level rule and a thread's slots being
over read each entry as the phase it is at next (`BarProtocol.nextAt`): a slot pending at phase `n`
is at phase `n + 1` next, as an idle one there.

## The pool logic at the barriers' component

The specifications are the pool's at one ghost component (`BarPSpec`, `PSpec` at `barGhost`): the
join permissions and the barriers' ghost state together. A thread's view is its permissions and its
slots, a spawn passes the child some of both, the component agrees with a configuration when the
join permissions are held as `HoldOk` says, the barriers agree with their ghost state (`BarsOk`,
each barrier counting its slots as `BarAcct` does, `BarOk`) and no thread waits for a rendezvous
meeting (`Cfg.NoMeetWait`), and it holds the barriers' resources (`barsHeld`). Its own moves
answer the barrier requests (`barGhost_bar_step`): a creation, an arrival (the phase rule), a leave
(the specification's `leave`, `barObligation`) and a drop. A detach consumes a permission and moves
no slot (`barGhost_ok_detach`). The pool logic's proof gives the rest: the invariant `BarPInv`
(`PInv` at the component), adequacy and safety. A specification is written by its parts
(`BarSpec`, `BarSpec.toBarPSpec`).

## What the logic excludes

Adequacy (`BarPSpec.adequacy`) keeps the invariant `BarPInv` along every interleaving, so a program
the logic proves reaches no barrier fault (`BarPSpec.no_bar_fault`, from `barGhost_bar_fault`):

* **absent**: a member holds a slot, and an observer an observer right, of a barrier that exists
  (the ghost protocol of a barrier is set when the pool creates it);
* **gone**: a member that dropped holds no slot of the barrier any more;
* **diverge**: at a strict barrier every arrival of phase `n` carries the protocol's key `key n`;
* **exit**: drops happen after the last phase only, when no member can arrive any more;
* **count**: no arrival names a count;
* **stuck**: a pool cannot be stuck with a thread at a barrier whose phase has not completed
  (`BarsOk.no_stuck`). Such a phase has a slot that has not arrived at it, held by a thread that is
  not finished and not waiting for a join (`BarEndOk`). The invariant `BarsOk` admits such a
  holder at a rendezvous; this component excludes it by `Cfg.NoMeetWait` (the phase rule covers no
  rendezvous request, whose assertion is `False`, and no step ends at one). So the holder is
  running, waiting on a condition (which counts as able to move), making a barrier request other
  than a wait for a phase, or a detach, waiting to leave a completed phase of this barrier, or
  waiting for a phase of another barrier. Phases have **levels** (`BarProtocol.level`): a thread
  waits at a phase only if every other slot it holds whose phases are not over has a higher level
  at its next phase (`BarView.LevelOk`, a pending slot read at the phase after the one it arrived
  at). The slot that has not arrived at a phase is idle at that phase, or pending at the phase
  before (its holder has not tested it out yet), so at that phase next, of its level: its holder
  is neither finished nor waiting for a join (`BarsOk.active`, `BarsOk.active_pend`) and waits
  only at lower levels (`BarsOk.level`, `BarsOk.level_pend`), so the chain of threads each waiting
  for the next ends, by induction on the level, at a thread that can move. Each level is a step (`BarsOk.no_stuck_level`) that takes the
  lower levels and the exclusion of a meeting wait as hypotheses, and the fault lemma takes the
  stuck case as one (`barGhost_bar_fault_of`), so that a component that also covers rendezvous
  can supply both.

The discipline is sound for barriers that are not strict too, whose deadlocks are a stop, not a
fault; it is the strict barrier's rule, applied to both: the invariant excludes a stuck pool at
any barrier, though only at a strict one is that a fault that a theorem states.

The rule covers an arrival that waits for its phase and names no count, of either kind
(`ArrOpt.WaitsNoCount`: of the arrival's options `ArrOpt`, `wait` is `true`, `need` is `none`,
`arrives` is `true` and `noComplete` is `false`, and `kd`, `tx` and the checks `txBound`,
`needTested` and `noExcess` are free, the assertion pinning `tx` to the slot's `up` and the
checks to the conditions below; a field added to `ArrOpt` is covered at its default only): one that
synchronises with nothing hands in only pure facts, on the empty resource (`BarProtocol.handIn`),
since nothing orders what it would hand in before the members' leaves; a barrier whose arrivals all
synchronise with nothing, with a protocol that hands in and takes out nothing, then only makes its
members wait for one another, ordering nothing between them; at a strict barrier they also agree
on a key. It covers a **completion** too (`ArrOpt.Completes`: an operation on the pending count
alone, which does not wait): its thread spends a completion right it holds, unspent, lowering the
pending count by the right's `down` and handing in its `give`, and resumes at once. Every phase
has its rights: those of phase `0` are issued at the barrier's creation to its creator, and right
`c` of phase `n + 1` to the member of slot `owner c` at its arrival at phase `n`
(`BarView.arriveSet`), or, if that arrival does not wait, at its test that finds phase `n`
completed. They live in two banks of ghost entries past the slots
(`BarProtocol.rIdx`), the open phase's and the next one's, which swap when a phase completes; an
owner waits at its phase holding the rights it was issued, so it spends or passes them only once it
leaves, when their phase is open (`BarOk.next`). A right counts as a slot idle at its phase for the
level rule (with rights, each phase is of a lower level than the next,
`BarProtocol.rights_level`), and its holder neither finishes nor waits for a join before spending
it, so a pool stuck at a phase whose count is pending has a holder that can move. Nor does a member
drop holding one: a drop comes after the last phase, its slot the only entry of the barrier in the
thread's view (`BarView.Only`), and by then every right is spent (`BarOk.rights_over`); a right is
never lost with a member gone. A phase completes
with its arrivals all in and its pending count at `0`: every slot raised its `up`, which the rights
lower in all (`BarProtocol.balanced`), so every right of the phase has been spent
(`BarProtocol.spent_all`), and the barrier turns what the slots and the rights handed in into what
the slots take out (`BarProtocol.full_rule`). It covers an **arrival that does not wait**
(`ArrOpt.ArrivesNoWait`), at any phase: the member hands in what a waiting arrival would, its
slot is pending, and its thread runs on; and a **test** (`BarReq.test`) of the phase of a slot it
holds pending, selected by number or parity (`BarSel.Selects`; with the barrier at that phase or
the next, either answers whether it has completed, `BarSel.answer_of_selects`): a false answer
changes nothing, a true one is the slot's leave, which takes out its `post`
(`barGhost_step_test`). The barrier counts a pending slot as a waiting one. Its holder waits for
nothing, so the slot binds it as an idle slot at the next phase does: it neither finishes nor
waits for a join while that phase is not over (`BarView.Idle`), and waits only at lower levels
(`BarView.LevelOk`), both read at the phase the slot is at next (`BarProtocol.nextAt`). The
rights of the next phase a pending owner owns are not issued at its arrival: its holder runs on,
and would spend them while their phase is not open yet. They are **lent** to the slot
(`BarProtocol.lent`), counted unspent and holding nothing, and issued at the true answer of its
test (`BarProtocol.testSlots`, the view `BarView.arriveSet`), when their phase is open: whoever
holds the pending slot then, the slot having passed through spawns with its rights. Any other
arrival has the assertion `False`. The rule covers a
barrier created keeping exit order or not: drops come after the last phase only, when no member
can arrive any more, so neither order can fault.

**Checks that read the barrier's state.** An arrival, waiting or not, may ask the checks that read
the barrier's state (`ArrOpt`'s `txBound`, `needTested` and `noExcess`, and, if it does not wait,
`noComplete`): none of them faults under the rule (`barGhost_bar_fault_of`), each from what the
ghost state knows of the phase, under the conditions the arrival's assertion states
(`BarProtocol.ArrAsks`). Not exceeding what the phase expects needs nothing: the arriving slot is
idle at the phase, so the phase's arrivals are not all in before it (`BarAcct.not_counted`). A
bound on the pending count must be at least what the slots raise it by together
(`BarProtocol.upSum`, what the rights lower it by): the count is what the slots waiting at the
phase raised less what the spent rights lowered (`BarOk.tx`), so it never leaves
`[-upSum, upSum]` (`BarOk.txOut_false`). That is also the least bound the rule admits: it sees
neither the order of the hand-ins and spends, so it covers both extremes, `-upSum` and `upSum`, and
refuses a smaller bound that the program's order would keep the count under. A test of the phase
before needs the slot to have left that phase by its own test: the protocol says which slots
**poll** which phases (`BarProtocol.polls`), arriving there without waiting (a waiting arrival at a
phase its slot polls is excluded), and a slot that polled the phase before is idle at the current
one only after its true test, which set `Bar.tested` until the phase completes (`BarOk.polled`); a
phase wait's leave sets no `tested`, so an arrival whose slot waited at the phase before cannot ask
the test. Not completing the phase needs the thread to hold another member slot of the barrier idle
at the phase, which keeps the phase's arrivals from being all in (`BarOk.complete_false`); a waiting
arrival holds none, by the level rule, and asks no `noComplete`. A completion may name a bound too,
under the same condition as an arrival: after it the count is what the slots waiting at the phase
raised less what the spent rights lowered, its own right included, within `[-upSum, upSum]`
(`BarOk.spend_txOut_false`). It asks none of the other three, which read arrivals only.

**Observer rights.** A thread may test a barrier's phase without being a member: the barrier has
`observers` observer rights (`BarProtocol.observers`, none by default), for all its phases, issued
at its creation to its creator with the slots (`BarView.add`, `BarGhost.create`) and passed at
spawns as slots are. Right `c` lives past the slots and the two banks of completion rights, at
`π.oIdx c`; unless the protocol's observer rights carry a phase (next), it is idle past every
phase (`.idle t (π.phases + 1)`, its view entry `π.phases + 1`, below any pending slot's): no
arrival or drop takes it, and the level rule, `BarView.Idle` and `nextAt` read it as a slot whose
phases are over, so it binds its holder to nothing. A holder of one may test the barrier (the test
request's second case, `barWaitAssn`): the right shows that the barrier exists, so the test never
faults, and the ghost state does not change, whatever the answer; the thread resumes with its view
unchanged and takes nothing out, and keeps the right. What it may read afterwards has to reach it
through another barrier (a toy: `Tests.Concurrency.PoolLogic.TxObservers`).
The barrier holds nothing for an observer right (`barHeld` reads the slots and the open phase's
bank only), and `BarOk` keeps each one held idle at its entry or gone (`BarOk.obs`).

**Observer rights that carry a phase.** A protocol may make its observer rights carry a phase
(`BarProtocol.obsGate`, `false` by default; it takes effect for a barrier whose over slots move and
which has a member, `BarProtocol.obsPhased`). An observer right is then at the phase its holder
tests next, idle there as a member slot is (`BarProtocol.obsAt`), and past every phase once it has
tested the last one: it binds its holder as an idle slot does (the level rule, the threads' ends),
and a meeting carries it as one. A holder of one at phase `n` tests with a selector that selects
`n`, following the level rule at the level of phase `n` (the test request's third case): a false
answer changes nothing, a true one moves the right on to the next phase (`BarOk.obs_step`). A member
arrives at a phase `n` after the first only holding every observer right of the barrier, each at `n`
or later (the observer gate, `BarProtocol.ObsGate`, one of the conditions `BarProtocol.ArrAsks`
states). So no observer is lapped (`BarOk.lag`, `BarOk.obs_lag`): an observer right at phase `n`
has the barrier at `n` or `n + 1`, so its test answers whether phase `n` has completed
(`BarSel.answer_of_selects`), whether an arrival or a completion closed the phase, since a phase
closes only once every member slot has arrived at it, past the gate.

The gate is a **deviation from the exact form**. The exact form asks only that each observer
right be at phase `n` or later, wherever it is held (`BarProtocol.ObsGateAt`, which the proofs below
the rule use); the gate asks the arriving thread to hold every one, because an assertion sees only
its thread's view, which shows no right another thread holds. It is sound for what the logic
proves, and it restricts. At a gated barrier with an observer right, no member waits at a phase
after the first: each right is then at that phase, and the waiting arrival's level rule, at the
level of the phase, reads the right it holds and refuses. So every later arrival is one that does
not wait, made by a thread that holds every observer right; so while a spinner holds its right at
such a phase no other member arrives there, and the spinner is released by completions, or by
arrivals it makes itself before it tests. The library does not give the exact form, with a
lower-bound witness of each right's phase that the observer mints and carries.

A thread that holds two gated rights of one barrier at the same phase can test neither: the test's
level rule at one right reads the other, at the same phase, and refuses, and only a test moves a
gated right on. A free needs every right past every phase (`BarView.HoldsAll`), so a gated right is
first tested through each remaining phase, and before a free the rights are spread over threads,
each testing its own.

A spawn passes slots whatever its kind: a thread started by a spawn that orders nothing may be a
member (`barNextAssn`), though it starts with no resource to hand in.

**Entries carried by a phase.** Entries move from a parent to a child at a spawn, and through a
barrier's phase between its members, siblings included. At an arrival, waiting or not, a member may
hand in entries of other barriers for the phase to carry (`BarView.Carried`: observer rights only,
which bind their holder to nothing, so neither the level rule nor the threads' ends change); they
leave its view and are in transit, held by no thread (`BarGhost.transit`, `BarGhost.handIn`), and
the barrier records what each slot handed in (`BarGhost.carried`). What each slot may hand in, and
what it takes out given what each slot handed in, is the specification's (`BarSpec.carryIn`,
`BarSpec.carryOut`, keyed by the protocol), with the obligation that some partition of what was
handed in gives each slot what it may take out (`BarSpec.carry_split`, `BarView.Shares`); the ghost
state takes that partition (`BarCarry.share`) once the phase completes. At its leave, or at the
true answer of its test, a slot's share joins its view (`BarView.union`, `BarGhost.takeOut`), and
the leave (`BarSpec.leave`) receives it with what `carryOut` says of it and with the fact that it
holds observer rights of other barriers only (`BarView.Carried`, `CarryOk.share_carried`), as each
hand-in does. The ghost state agrees with
what phases carry (`CarryOk`): an entry in transit is an observer right that no thread holds, at the
open phase each record of an arrived slot is in transit, and at the phase before each share of a
slot that has not left yet is. An observer right may reach a member that has dropped, so a member
gone holds no slot and no completion right (`BarOk.gone`), observer rights aside. By default
nothing is handed in and nothing taken out (`BarCarry.none`).

**Entries carried by a meeting.** At the combined rule (`PoolLogic.SyncRule`), a rendezvous
meeting may carry entries between its members too: idle slots, unspent completion rights of the
open phase, observer rights, and slots whose phases are over of a barrier whose over slots move
(`BarProtocol.moves`, `BarView.MCarried`). Such an entry stays held by a thread while in transit
(`BarGhost.mtransit`): by the one that handed it in (`BarGhost.mhandIn`) until the meeting
completes, then by the one that takes it out (`BarGhost.reassign`, the shares a partition indexed
by thread ids, `BarView.SharesL`), so that the level rule and the threads' ends still read it; no
view shows it (`BarGhost.mview`) until its taker leaves the meeting (`BarGhost.mreveal`). A drop
asks `moves = false`, so no member of a barrier whose over slots move has gone (`BarOk.moves`),
and a meeting brings none such a slot (`BarOk.remap`, `BarsOk.reassign`).

Not covered: a member that drops before its last phase (the pool allows it at a barrier without
exit order, and at one with exit order before any member arrives in the phase, and counts the
member as arrived for its phase and every later one), a number of phases or keys not fixed at
creation (a loop whose number of phases depends on what the threads read or gathered, as at a
rendezvous, `PoolLogic.RdvRule`), slots and completion rights carried by a phase or passed
through memory, and an arrival that names a count; the logic gives no assertion to them. They need a status per slot and phase in the
protocol (waits, drops,
gone) with the phase rule at every admitted map of statuses, slot states and a counting for those
statuses (here and in the pool's `BarAcct`), and nothing handed in by a drop that synchronises
with nothing (docs: pool logic, "What the library leaves open").
Levels belong to phases, not to barriers, so a thread may alternate between barriers: with two
barriers, phase `n` of the first at level `2 * n` and of the second at `2 * n + 1`, a thread holding
a slot of each arrives at them in turn.

**Credits.** The phase rule, a barrier that redistributes its members' resources at each phase,
provided what they hand in gives what they take out, follows the barrier definitions of
A. Hobor and C. Gherghina, "Barriers in Concurrent Separation Logic", ESOP 2011; the level rule
follows, in reverse order, the global wait order of K. R. M. Leino, P. Müller and J. Smans,
"Deadlock-Free Channels and Locks", ESOP 2010 (docs: credits, "The pool logic").
-/

namespace FVM.Concurrency

open Lean.Order Std.WP
open FVM FVM.Memory FVM.SemM MemModel LawfulMemModel MProp

/-! ## Protocols, slots and views -/

/-- Provisional: a sum of zeros is `0` (the default balance of a protocol without transactions). -/
theorem BarProtocol.sum_map_zero {α : Type} (l : List α) : (l.map fun _ => (0 : Nat)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simpa using ih

/-- **A barrier protocol**, fixed at the barrier's creation: its members (`slots`), the number of
phases each goes through (`phases`), the level of each phase, whether it is strict and the key of
each phase, and the resources each slot hands in (`pre n s`) and takes out (`post n s`) at phase
`n`. Provisional: the field `obsGate` (CONTRIBUTING, "Stability tiers"); a protocol at its default,
`false`, whose observer rights carry no phase, is stable. The phase rule (`phase_rule`): what the
slots hand in at a phase is what they take out, redistributed.

**Transactions** (the phase's pending count, `Bar.tx`), all at defaults that make a protocol
without them: each slot raises the count by `up n s` with its arrival, and each of `rights`
**completion rights** of a phase lowers it by `down n c`, made by whichever thread holds it, a
member or not, and hands in `give n c`; the rights of phase `0` are issued to the barrier's creator
at its creation (`BarView.add`), and right `c` of phase `n + 1` to the member of slot `owner c` at
its arrival at phase `n` (`BarView.arriveSet`), or at its test that finds phase `n` completed if
that arrival does not wait (`BarProtocol.lent`); a holder passes them on at spawns as it passes
slots. Then a slot hands in
`hand n s` with its arrival, and the transaction rule (`tx_rule`) turns what the slots and the
rights hand in into the slots' `pre`, which the phase rule redistributes
(`BarProtocol.full_rule`). Balance: the slots raise what the rights lower. The barriers' ghost
component reads them: an arrival raises the count by its slot's `up`, and a completion spends a
right of the open phase (`barWaitAssn`).

**Observer rights** (`observers`, none by default): rights to test the barrier without being a
member, for all its phases, issued to its creator and held past every phase
(`BarProtocol.oIdx`); a test with one takes nothing out. -/
structure BarProtocol (Blk Loc Cell Info : Type) where
  /-- the number of members, the barrier's expected count -/
  slots : Nat
  /-- the number of phases every member arrives at -/
  phases : Nat
  /-- the level of phase `n`: a thread waits at phase `n` only if each other slot it holds whose
  phases are not over is of a higher level at its next phase (`BarView.LevelOk`) -/
  level : Nat → Nat
  /-- whether the barrier is strict -/
  strict : Bool
  /-- the key every arrival of phase `n` carries, at a strict barrier -/
  key : Nat → BKey
  /-- what slot `s` hands in when it arrives at phase `n` -/
  pre : Nat → Nat → MProp Blk Loc Cell Info
  /-- what slot `s` takes out when it leaves phase `n` -/
  post : Nat → Nat → MProp Blk Loc Cell Info
  /-- **the phase rule**: the slots' resources handed in at a phase are those they take out -/
  phase_rule : ∀ n, n < phases → ∀ a, sepAll (List.range slots) (pre n) a →
    sepAll (List.range slots) (post n) a
  /-- what slot `s` hands in with its arrival at phase `n`; `pre n s` by default -/
  hand : Nat → Nat → MProp Blk Loc Cell Info := pre
  /-- the amount slot `s` raises the pending count by with its arrival at phase `n`; none by
  default -/
  up : Nat → Nat → Nat := fun _ _ => 0
  /-- the number of completion rights of each phase; none by default -/
  rights : Nat := 0
  /-- the amount completion right `c` lowers the pending count by at phase `n` -/
  down : Nat → Nat → Nat := fun _ _ => 1
  /-- what completion right `c` hands in at phase `n` -/
  give : Nat → Nat → MProp Blk Loc Cell Info := fun _ _ => emp
  /-- a barrier with completion rights is not strict: a pool stuck at it is a stop, not a fault, so
  whether a phase that waits on transactions completes is the client's to show -/
  rights_strict : 0 < rights → strict = false := by
    intro h; exact absurd h (Nat.lt_irrefl 0)
  /-- the slot each completion right of a phase after the first is issued to: the arrival of the
  member of slot `owner c` at phase `n` issues it right `c` of phase `n + 1`
  (`BarView.arriveSet`); slot `0` by default -/
  owner : Nat → Nat := fun _ => 0
  /-- every right's owner is a member's slot -/
  owner_lt : ∀ c, c < rights → owner c < slots := by
    intro _ h; exact absurd h (Nat.not_lt_zero _)
  /-- a protocol with completion rights has a phase, the one its creator's rights are issued
  for -/
  rights_phases : 0 < rights → 0 < phases := by
    intro h; exact absurd h (Nat.lt_irrefl 0)
  /-- with completion rights, each phase is of a lower level than the next: an owner waits at
  phase `n` holding the rights of phase `n + 1` it was issued at its arrival (the level rule) -/
  rights_level : 0 < rights → ∀ n, n + 1 < phases → level n < level (n + 1) := by
    intro h _ _; exact absurd h (Nat.lt_irrefl 0)
  /-- every completion right lowers the count by a positive amount -/
  down_pos : ∀ n c, c < rights → 0 < down n c := by
    intro _ _ h; exact absurd h (Nat.not_lt_zero _)
  /-- **balance**: what the slots raise at a phase is what its completion rights lower -/
  balanced : ∀ n, ((List.range slots).map (up n)).sum = ((List.range rights).map (down n)).sum := by
    intro _; simp only [List.range_zero, List.map_nil, List.sum_nil,
      _root_.FVM.Concurrency.BarProtocol.sum_map_zero]
  /-- **the transaction rule**: what the slots hand in with their arrivals and what the completion
  rights hand in at a phase give the slots' `pre` -/
  tx_rule : ∀ n, n < phases → ∀ a, (sepAll (List.range slots) (hand n) ∗
    sepAll (List.range rights) (give n)) a → sepAll (List.range slots) (pre n) a := by
    intro _ _ _ h; simpa only [List.range_zero, sepAll, sep_emp] using h
  /-- the number of **observer rights**, for all the phases: a thread holding one may test the
  barrier's phase without being a member (`BarProtocol.oIdx`); none by default -/
  observers : Nat := 0
  /-- whether slot `s` **polls** phase `n`: its member arrives at `n` without waiting
  and leaves it by a test, never by a phase wait, so that the barrier has seen a test of phase `n`
  when the slot arrives at `n + 1` (an arrival that needs one, `ArrOpt.needTested`); none by
  default -/
  polls : Nat → Nat → Bool := fun _ _ => false
  /-- whether a rendezvous meeting may carry the barrier's member slots once their phases are over
  (`BarView.MCarried`, the combined rule): then no member drops the barrier (a drop asks
  `moves = false`), its slots reach a thread that frees it; `false` by default -/
  moves : Bool := false
  /-- Provisional: whether the observer rights **carry a phase** (`BarProtocol.obsAt`), for a
  barrier whose over slots move and which has a member (`BarProtocol.obsPhased`): an observer right
  is then at the phase its holder tests next, a test that finds that phase completed moves it on,
  and a member arrives at a phase after the first only holding every observer right, each at that
  phase or later (`BarProtocol.ObsGate`), so that no observer is lapped (`BarOk.obs_lag`); `false`
  by default -/
  obsGate : Bool := false

/-- **Where observer right `c` lives** among a barrier's ghost entries: past the slots and the two
banks of completion rights. An observer right is a slot idle past every phase
(`.idle t (π.phases + 1)`, its view entry `π.phases + 1`), so that no arrival, drop, level rule or
`BarView.Idle` reads it, and below a pending slot's entry (`π.phases + 2 + n`, `BarSlot.entry`);
if the protocol's observer rights carry a phase, it is idle at that phase before it is done with
them (`BarProtocol.obsAt`). -/
def BarProtocol.oIdx {Blk Loc Cell Info : Type} (π : BarProtocol Blk Loc Cell Info) (c : Nat) :
    Nat :=
  π.slots + 2 * π.rights + c

/-- **Whether the observer rights carry a phase**: the protocol gates them (`obsGate`), its over
slots move, so that no member drops the barrier and no phase completes once its members are gone
(`BarOk.moves`), and it has a member. Provisional. -/
def BarProtocol.obsPhased {Blk Loc Cell Info : Type} (π : BarProtocol Blk Loc Cell Info) : Bool :=
  π.obsGate && π.moves && decide (0 < π.slots)

/-- **The entry of an observer right at phase `m`**, the phase its holder tests next: if the
protocol's observer rights carry a phase (`BarProtocol.obsPhased`) and `m` is a phase, `m`, an entry
idle at `m` as a member slot's, which binds its holder as such a slot does (the level rule, the
threads' ends) and which a meeting carries as one; otherwise, once the right is done with the phases
or for a protocol whose observer rights carry none, past every phase (`π.phases + 1`), binding
nothing. Neither is the last phase, which a drop reads, nor a pending slot's entry. Provisional. -/
def BarProtocol.obsAt {Blk Loc Cell Info : Type} (π : BarProtocol Blk Loc Cell Info) (m : Nat) :
    Nat :=
  if π.obsPhased = true ∧ m < π.phases then m else π.phases + 1

/-- Provisional: the observer rights carry a phase exactly for a protocol that gates them, whose
over slots move, with a member. -/
theorem BarProtocol.obsPhased_iff {Blk Loc Cell Info : Type} (π : BarProtocol Blk Loc Cell Info) :
    π.obsPhased = true ↔ π.obsGate = true ∧ π.moves = true ∧ 0 < π.slots := by
  simp [BarProtocol.obsPhased, Bool.and_eq_true, and_assoc]

/-- Provisional: an observer right's entry is past every phase, or its phase, before the last. -/
theorem BarProtocol.obsAt_cases {Blk Loc Cell Info : Type} (π : BarProtocol Blk Loc Cell Info)
    (m : Nat) :
    π.obsAt m = π.phases + 1 ∨ (π.obsPhased = true ∧ m < π.phases ∧ π.obsAt m = m) := by
  unfold BarProtocol.obsAt; split
  · next h => exact .inr ⟨h.1, h.2, rfl⟩
  · exact .inl rfl

/-- Provisional: an observer right's entry is at most one past the last phase. -/
theorem BarProtocol.obsAt_le {Blk Loc Cell Info : Type} (π : BarProtocol Blk Loc Cell Info)
    (m : Nat) : π.obsAt m ≤ π.phases + 1 := by
  rcases π.obsAt_cases m with e | ⟨-, h, e⟩ <;> omega

/-- Provisional: an observer right's entry is not the last phase. -/
theorem BarProtocol.obsAt_ne_phases {Blk Loc Cell Info : Type} (π : BarProtocol Blk Loc Cell Info)
    (m : Nat) : π.obsAt m ≠ π.phases := by
  rcases π.obsAt_cases m with e | ⟨-, h, e⟩ <;> omega

/-- Provisional: an observer right's entry before the last phase is its phase, of a protocol whose
observer rights carry one. -/
theorem BarProtocol.obsAt_lt {Blk Loc Cell Info : Type} {π : BarProtocol Blk Loc Cell Info}
    {m : Nat} (h : π.obsAt m < π.phases) : π.obsPhased = true ∧ π.obsAt m = m := by
  rcases π.obsAt_cases m with e | ⟨hp, -, e⟩
  · omega
  · exact ⟨hp, e⟩

/-- Provisional: past the phases, an observer right's entry is past every phase. -/
theorem BarProtocol.obsAt_of_le {Blk Loc Cell Info : Type} {π : BarProtocol Blk Loc Cell Info}
    {m : Nat} (h : π.phases ≤ m) : π.obsAt m = π.phases + 1 := by
  unfold BarProtocol.obsAt; rw [ite_eq_right (by omega)]

/-- Provisional: for a protocol whose observer rights carry no phase, an observer right is past
every phase. -/
theorem BarProtocol.obsAt_of_not {Blk Loc Cell Info : Type} {π : BarProtocol Blk Loc Cell Info}
    (h : π.obsPhased = false) (m : Nat) : π.obsAt m = π.phases + 1 := by
  unfold BarProtocol.obsAt; rw [ite_eq_right (by simp [h])]

/-- **The phase rule with transactions**: what the slots hand in with their arrivals and what the
completion rights hand in at a phase give what the slots take out. Provisional. -/
theorem BarProtocol.full_rule {Blk Loc Cell Info : Type} (π : BarProtocol Blk Loc Cell Info)
    {n : Nat} (hn : n < π.phases) {a : Res Blk Loc Cell Info}
    (h : (sepAll (List.range π.slots) (π.hand n) ∗ sepAll (List.range π.rights) (π.give n)) a) :
    sepAll (List.range π.slots) (π.post n) a :=
  π.phase_rule n hn a (π.tx_rule n hn a h)

/-- **What an arrival of kind `kd` hands in** from slot `s` at phase `n`: the protocol's
`hand n s` (its `pre n s` for a protocol without transactions) for an arrival that synchronises;
for one that synchronises with nothing, `hand n s` on the empty resource only, so pure facts and
no memory: what it handed in would reach the members' leaves unordered. -/
def BarProtocol.handIn {Blk Loc Cell Info : Type} (π : BarProtocol Blk Loc Cell Info) :
    DropKind → Nat → Nat →
    MProp Blk Loc Cell Info
  | .sync, n, s => π.hand n s
  | .unsync, n, s => fun r => r = Res.emp ∧ π.hand n s r

/-- What an arrival hands in gives the protocol's `hand` (its `pre` for a protocol
without transactions). -/
theorem BarProtocol.handIn_hand {Blk Loc Cell Info : Type} (π : BarProtocol Blk Loc Cell Info)
    {kd : DropKind} {n s : Nat} {r : Res Blk Loc Cell Info} (h : π.handIn kd n s r) :
    π.hand n s r := by
  cases kd
  · exact h
  · exact h.2

/-- The old name of `handIn_hand`, until the release after `fvm-v0.6.0`. Its old statement is gone:
`handIn_pre` concluded the protocol's `pre`, which an arrival no longer hands in once the protocol
has transactions; the alias concludes `hand`, which is `pre` for a protocol that leaves `hand` at
its default. -/
@[deprecated BarProtocol.handIn_hand (since := "fvm-v0.6.0")]
abbrev BarProtocol.handIn_pre := @BarProtocol.handIn_hand

/-- **What a completion of kind `kd` hands in** for completion right `c` at phase `n`: the
protocol's `give n c` for one that synchronises; for one that synchronises with nothing, `give n c`
on the empty resource only. -/
def BarProtocol.giveIn {Blk Loc Cell Info : Type} (π : BarProtocol Blk Loc Cell Info) :
    DropKind → Nat → Nat → MProp Blk Loc Cell Info
  | .sync, n, c => π.give n c
  | .unsync, n, c => fun r => r = Res.emp ∧ π.give n c r

/-- Provisional: what a completion hands in gives the protocol's `give`. -/
theorem BarProtocol.giveIn_give {Blk Loc Cell Info : Type} (π : BarProtocol Blk Loc Cell Info)
    {kd : DropKind} {n c : Nat} {r : Res Blk Loc Cell Info} (h : π.giveIn kd n c r) :
    π.give n c r := by
  cases kd
  · exact h
  · exact h.2

/-- **Where completion right `c` of phase `m` lives** among a barrier's ghost entries: beyond the
slots, in bank `m % 2` of two banks of `rights` entries each. The bank of the open phase holds its
rights; the other holds those of the next phase, issued at their owners' arrivals. -/
def BarProtocol.rIdx {Blk Loc Cell Info : Type} (π : BarProtocol Blk Loc Cell Info) (m c : Nat) :
    Nat :=
  π.slots + (m % 2) * π.rights + c

/-- **The two banks**: the rights of phase `m` and those of phase `m + 1` are in different banks,
one right after the slots, the other right after the first. Provisional. -/
theorem BarProtocol.rIdx_banks {Blk Loc Cell Info : Type} (π : BarProtocol Blk Loc Cell Info)
    (m : Nat) :
    (∀ c, π.rIdx m c = π.slots + c ∧ π.rIdx (m + 1) c = π.slots + π.rights + c) ∨
      (∀ c, π.rIdx m c = π.slots + π.rights + c ∧ π.rIdx (m + 1) c = π.slots + c) := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · have h1 : (m + 1) % 2 = 1 := by omega
    exact .inl fun c => by simp [BarProtocol.rIdx, h, h1]
  · have h1 : (m + 1) % 2 = 0 := by omega
    exact .inr fun c => by simp [BarProtocol.rIdx, h, h1]

/-- Provisional: phase `0`'s rights follow the slots. -/
@[simp] theorem BarProtocol.rIdx_zero {Blk Loc Cell Info : Type}
    (π : BarProtocol Blk Loc Cell Info) (c : Nat) : π.rIdx 0 c = π.slots + c := by
  simp [BarProtocol.rIdx]

/-- Provisional: phases two apart share their bank. -/
theorem BarProtocol.rIdx_add_two {Blk Loc Cell Info : Type} (π : BarProtocol Blk Loc Cell Info)
    (m c : Nat) : π.rIdx (m + 2) c = π.rIdx m c := by
  simp [BarProtocol.rIdx, Nat.add_mod_right]

/-- Provisional: a right's entry is beyond the slots. -/
theorem BarProtocol.slots_le_rIdx {Blk Loc Cell Info : Type} (π : BarProtocol Blk Loc Cell Info)
    (m c : Nat) : π.slots ≤ π.rIdx m c := by
  rcases π.rIdx_banks m with h | h <;> rw [(h c).1] <;> omega

/-- Provisional: a right's entry is within the two banks. -/
theorem BarProtocol.rIdx_lt {Blk Loc Cell Info : Type} (π : BarProtocol Blk Loc Cell Info)
    (m : Nat) {c : Nat} (hc : c < π.rights) : π.rIdx m c < π.slots + 2 * π.rights := by
  rcases π.rIdx_banks m with h | h <;> rw [(h c).1] <;> omega

/-- Provisional: within a bank, distinct rights have distinct entries. -/
theorem BarProtocol.rIdx_inj {Blk Loc Cell Info : Type} (π : BarProtocol Blk Loc Cell Info)
    {m c c' : Nat} (h : π.rIdx m c = π.rIdx m c') : c = c' := by
  unfold BarProtocol.rIdx at h; omega

/-- Provisional: the banks of consecutive phases do not meet. -/
theorem BarProtocol.rIdx_ne_succ {Blk Loc Cell Info : Type} (π : BarProtocol Blk Loc Cell Info)
    {m c c' : Nat} (hc : c < π.rights) (hc' : c' < π.rights) : π.rIdx (m + 1) c ≠ π.rIdx m c' := by
  rcases π.rIdx_banks m with h | h <;> rw [(h c).2, (h c').1] <;> omega

/-- **Every entry beyond the slots and within the banks** is a right of phase `m` or of phase
`m + 1`. Provisional. -/
theorem BarProtocol.rIdx_cases {Blk Loc Cell Info : Type} (π : BarProtocol Blk Loc Cell Info)
    (m : Nat) {s : Nat} (h1 : π.slots ≤ s) (h2 : s < π.slots + 2 * π.rights) :
    ∃ c, c < π.rights ∧ (s = π.rIdx m c ∨ s = π.rIdx (m + 1) c) := by
  rcases π.rIdx_banks m with h | h
  · by_cases hs : s < π.slots + π.rights
    · exact ⟨s - π.slots, by omega, .inl (by rw [(h _).1]; omega)⟩
    · exact ⟨s - π.slots - π.rights, by omega, .inr (by rw [(h _).2]; omega)⟩
  · by_cases hs : s < π.slots + π.rights
    · exact ⟨s - π.slots, by omega, .inr (by rw [(h _).2]; omega)⟩
    · exact ⟨s - π.slots - π.rights, by omega, .inl (by rw [(h _).1]; omega)⟩

/-- **The entries an arrival issues**: the member of slot `sl`, arriving at phase `n`, is issued
the rights of phase `n + 1` it owns (`owner`), if `n + 1` is a phase; `issues n sl s` says whether
entry `s` is one of them. -/
def BarProtocol.issues {Blk Loc Cell Info : Type} (π : BarProtocol Blk Loc Cell Info)
    (n sl s : Nat) : Bool :=
  decide (n + 1 < π.phases) &&
    (List.range π.rights).any fun c => decide (π.owner c = sl) && decide (s = π.rIdx (n + 1) c)

/-- Provisional: the entries an arrival issues, as a proposition. -/
theorem BarProtocol.issues_iff {Blk Loc Cell Info : Type} (π : BarProtocol Blk Loc Cell Info)
    {n sl s : Nat} : π.issues n sl s = true ↔
      n + 1 < π.phases ∧ ∃ c, c < π.rights ∧ π.owner c = sl ∧ s = π.rIdx (n + 1) c := by
  simp [BarProtocol.issues, List.any_eq_true]

/-- **An arrival the phase rule covers**: of `ArrOpt`'s fields, its kind (`kd`) is either, an
arrival that synchronises with nothing handing in pure facts only (`BarProtocol.handIn`); it may
ask the checks that read the barrier's state and that the rule shows cannot fault
(`BarProtocol.ArrAsks`): a bound on the pending count (`txBound`), a test of the phase before
(`needTested`), not exceeding what the phase expects (`noExcess`); every other field is at its
default: its thread waits for the phase (`wait`), it names no count for it (`need`), it leaves the
phase's pending count (`tx`), it is an arrival (`arrives`), and it may complete its phase
(`noComplete`: a waiting arrival holds no other entry of the barrier at its phase, by the level
rule, so nothing it holds keeps the phase open), field by field in `ArrOpt.waitsNoCount_iff`.
Stated as the default with the arrival's kind and checks, so that a field added to `ArrOpt` is
excluded at any value but its default until the rule covers it, and `ArrOpt.waitsNoCount_iff`
fails to build until this condition is revisited. -/
abbrev ArrOpt.WaitsNoCount (opt : ArrOpt) : Prop :=
  opt = { kd := opt.kd, tx := opt.tx, txBound := opt.txBound, needTested := opt.needTested,
          noExcess := opt.noExcess }

/-- **The arrivals the phase rule covers, field by field**: those that wait for their phase, name
no count and may complete it, of either kind, with whatever change of the pending count (the rule
pins it to the slot's `up`) and whatever bound, test and excess checks. -/
theorem ArrOpt.waitsNoCount_iff (opt : ArrOpt) :
    opt.WaitsNoCount ↔ opt.wait = true ∧ opt.need = none ∧ opt.arrives = true ∧
      opt.noComplete = false := by
  obtain ⟨kd, wait, need, tx, arrives, nc, tb, nt, ne⟩ := opt
  constructor
  · intro h; cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨h₁, h₂, h₄, h₅⟩
    cases h₁; cases h₂; cases h₄; cases h₅; rfl

/-- **A completion the rule covers**: an operation on the pending count alone that does not wait
and names no count, of either kind, with whatever change of the count (the rule pins it to the
right's `down`) and whatever bound on the count (`txBound`, the assertion asking it to be at least
`BarProtocol.upSum`); the count it names (`need`) and the checks that read arrivals only
(`noComplete`, `needTested`, `noExcess`) at their defaults. Pinning those four fields is deliberate:
the barrier reads none of them at a non-arrival, so a completion that sets one gets the assertion
`False` instead of a meaning the rule does not check, and a field added to `ArrOpt` stays excluded
until its condition is stated, as at `ArrOpt.WaitsNoCount`. -/
abbrev ArrOpt.Completes (opt : ArrOpt) : Prop :=
  opt = { kd := opt.kd, tx := opt.tx, wait := false, arrives := false, txBound := opt.txBound }

/-- **The completions the rule covers, field by field** Provisional. Those that do not wait, name
no count, are no arrival and ask none of the checks only an arrival reads, of either kind, with
whatever change of the pending count and whatever bound on it. -/
theorem ArrOpt.completes_iff (opt : ArrOpt) :
    opt.Completes ↔ opt.wait = false ∧ opt.need = none ∧ opt.arrives = false ∧
      opt.noComplete = false ∧ opt.needTested = false ∧ opt.noExcess = false := by
  obtain ⟨kd, wait, need, tx, arrives, nc, tb, nt, ne⟩ := opt
  constructor
  · intro h; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
    cases h₁; cases h₂; cases h₃; cases h₄; cases h₅; cases h₆; rfl

/-- **An arrival that does not wait, as the rule covers it**: an arrival that names no count, of
either kind, with whatever change of the pending count (the rule pins it to the slot's `up`), whose
thread runs on at once; its slot stays arrived until a test finds the phase completed. It may ask
every check that reads the barrier's state (`noComplete`, `txBound`, `needTested`, `noExcess`),
under the conditions that keep each from faulting (`BarProtocol.ArrAsks`). -/
abbrev ArrOpt.ArrivesNoWait (opt : ArrOpt) : Prop :=
  opt = { kd := opt.kd, tx := opt.tx, wait := false, noComplete := opt.noComplete,
          txBound := opt.txBound, needTested := opt.needTested, noExcess := opt.noExcess }

/-- **The arrivals that do not wait the phase rule covers, field by field**: those that name no
count, with whatever checks. Provisional. -/
theorem ArrOpt.arrivesNoWait_iff (opt : ArrOpt) :
    opt.ArrivesNoWait ↔ opt.wait = false ∧ opt.need = none ∧ opt.arrives = true := by
  obtain ⟨kd, wait, need, tx, arrives, nc, tb, nt, ne⟩ := opt
  constructor
  · intro h; cases h; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h₁, h₂, h₄⟩
    cases h₁; cases h₂; cases h₄; rfl

/-- **The phase a test selects, for a slot pending at phase `n`** (`BarReq.test`): `phase m`
selects `n` when `m = n`, `parity p prior` when `p` is the parity of `n`, whatever the language's
reading of phase `0` (`prior`). While the slot is pending, the
barrier is at phase `n` or `n + 1`, so either test is true exactly when phase `n` has completed
(`BarSel.answer_of_selects`). -/
def BarSel.Selects : BarSel → Nat → Prop
  | .phase m, n => m = n
  | .parity p _, n => p = (n % 2 == 1)

/-- **A test that selects a pending slot's phase answers whether that phase has completed**: with
the barrier at phase `n` or `n + 1`, the test is true exactly when `n` is below the barrier's
phase. Provisional. -/
theorem BarSel.testDone_of_selects {sel : BarSel} {n : Nat} (hs : sel.Selects n) {o : Bar}
    (ho : n = o.phase ∨ n + 1 = o.phase) : (o.testDone sel).isSome = decide (n < o.phase) := by
  cases sel with
  | phase m =>
    simp only [BarSel.Selects] at hs; subst hs
    simp only [Bar.testDone_phase]; split <;> simp_all
  | parity p prior =>
    simp only [BarSel.Selects] at hs; subst hs
    simp only [Bar.testDone_parity]
    rcases ho with ho | ho <;> rw [← ho] <;>
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h] <;> omega

/-- **The answer to a test that selects a pending slot's phase is whether that phase has
completed** (`Bar.answer`): with the barrier at phase `n` or `n + 1`, the answer is true exactly
when `n` is below the barrier's phase, as the completed phase the test selects says
(`BarSel.answer_of_selects`). Provisional. -/
theorem BarSel.answer_of_selects {sel : BarSel} {n : Nat} (hs : sel.Selects n) {o : Bar}
    (ho : n = o.phase ∨ n + 1 = o.phase) : o.answer sel = decide (n < o.phase) := by
  cases sel with
  | phase m =>
    simp only [BarSel.Selects] at hs; subst hs
    simp
  | parity p prior =>
    simp only [BarSel.Selects] at hs; subst hs
    simp only [Bar.answer_parity]
    rcases ho with ho | ho <;> rw [← ho] <;>
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h, Nat.add_mod] <;> omega

/-- **A test that selects a pending slot's phase, once it has completed, selects the phase before
the current one** (`Bar.testDone`): so it sets `Bar.tested` (`Bar.observe`). Provisional. -/
theorem BarSel.testDone_prev_of_selects {sel : BarSel} {n : Nat} (hs : sel.Selects n) {o : Bar}
    (ho : n + 1 = o.phase) : o.testDone sel = some (o.phase - 1) := by
  cases sel with
  | phase m =>
    simp only [BarSel.Selects] at hs; subst hs
    simp only [Bar.testDone_phase]
    split <;> simp <;> omega
  | parity p =>
    simp only [BarSel.Selects] at hs; subst hs
    unfold Bar.testDone
    dsimp only
    rw [show o.phase - 1 = n by omega]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h] <;> omega

/-- **The ghost state of one slot**: held by thread `t`, idle before its arrival at phase `n`,
waiting, having arrived at phase `n` and not left it yet, or pending, having arrived at phase `n`
without waiting and not left it yet (its holder runs on, and leaves by a test that finds the phase
completed). A slot that has gone (its holder dropped it) has no state. -/
inductive BarSlot where
  /-- held by `t`, whose next arrival is at phase `n` -/
  | idle (t : Tid) (n : Nat)
  /-- held by `t`, which arrived at phase `n` and has not left it -/
  | wait (t : Tid) (n : Nat)
  /-- held by `t`, which arrived at phase `n` without waiting and has not left it: the barrier
  counts it as a waiting slot, but its holder is not waiting -/
  | pend (t : Tid) (n : Nat)

namespace BarSlot

/-- The thread holding the slot. -/
def who : BarSlot → Tid
  | .idle t _ => t
  | .wait t _ => t
  | .pend t _ => t

/-- The number of phases the slot has arrived at. -/
def arrivals : BarSlot → Nat
  | .idle _ n => n
  | .wait _ n => n + 1
  | .pend _ n => n + 1

/-- **The slot's entry in its holder's view** (`BarGhost.view`), for a barrier of protocol `π`: the
number of phases it has arrived at, for an idle or waiting slot; for a pending one, arrived at phase
`n`, `π.phases + 2 + n`, past every phase (so that no arrival or drop takes it) and distinct from
any idle or waiting slot's entry (so that only a test moves it on, once). The level
rule and `BarView.Idle` read it at phase `n + 1` (`BarProtocol.nextAt`). -/
def entry {Blk Loc Cell Info : Type} (π : BarProtocol Blk Loc Cell Info) : BarSlot → Nat
  | .idle _ n => n
  | .wait _ n => n + 1
  | .pend _ n => π.phases + 2 + n

/-- The slot given to thread `n`, at the same point. -/
def give (n : Tid) : BarSlot → BarSlot
  | .idle _ m => .idle n m
  | .wait _ m => .wait n m
  | .pend _ m => .pend n m

@[simp] theorem give_who (n : Tid) (sg : BarSlot) : (sg.give n).who = n := by cases sg <;> rfl

@[simp] theorem give_arrivals (n : Tid) (sg : BarSlot) :
    (sg.give n).arrivals = sg.arrivals := by cases sg <;> rfl

/-- Provisional: a slot given to another thread keeps its entry. -/
@[simp] theorem give_entry {Blk Loc Cell Info : Type} (π : BarProtocol Blk Loc Cell Info) (n : Tid)
    (sg : BarSlot) : (sg.give n).entry π = sg.entry π := by cases sg <;> rfl

/-- Whether a slot has arrived at phase `n` and not left it, waiting or pending. -/
def waitAt (n : Nat) : Option BarSlot → Bool
  | some (.wait _ m) => m == n
  | some (.pend _ m) => m == n
  | _ => false

/-- **The slot as the barrier's counting sees it** (`BarAcct`, `Pool.Barrier.Uniform.Phase`), at
barrier `b`: idle before phase `n`, a slot held at `n`; waiting or pending at phase `n`, a slot
handed in at `n`. -/
def account (b : Tid) : BarSlot → Tid × Nat × Bool
  | .idle _ n => (b, n, false)
  | .wait _ n => (b, n, true)
  | .pend _ n => (b, n, true)

@[simp] theorem account_fst (b : Tid) (sg : BarSlot) : (sg.account b).1 = b := by cases sg <;> rfl

@[simp] theorem account_give (b n : Tid) (sg : BarSlot) : (sg.give n).account b = sg.account b := by
  cases sg <;> rfl

end BarSlot

/-- **The phase a view entry is at next** (`BarGhost.view`, `BarSlot.entry`), for a barrier of
protocol `π`: an entry past every phase is a pending slot's, arrived at phase `e - (π.phases + 2)`
without waiting, whose next phase is the one after; any other entry (an idle slot's or a right's
phase, a waiting slot's arrivals) is the phase it is at next. The level rule
(`BarView.LevelOk`) and a thread's slots being over (`BarView.Idle`) read entries so. -/
def BarProtocol.nextAt {Blk Loc Cell Info : Type} (π : BarProtocol Blk Loc Cell Info) (e : Nat) :
    Nat :=
  if π.phases + 2 ≤ e then e - (π.phases + 2) + 1 else e

/-- Provisional: an entry less than `π.phases + 2` is the phase it is at next. -/
theorem BarProtocol.nextAt_of_lt {Blk Loc Cell Info : Type} {π : BarProtocol Blk Loc Cell Info}
    {e : Nat} (h : e < π.phases + 2) : π.nextAt e = e := by
  simp [BarProtocol.nextAt, Nat.not_le.2 h]

/-- Provisional: a slot pending at phase `n` is at phase `n + 1` next. -/
@[simp] theorem BarProtocol.nextAt_pend {Blk Loc Cell Info : Type}
    (π : BarProtocol Blk Loc Cell Info) (n : Nat) : π.nextAt (π.phases + 2 + n) = n + 1 := by
  simp only [BarProtocol.nextAt, Nat.le_add_right, ite_true]; omega

/-- **The right of the next phase an owner slot in state `sg` has been issued**, while barrier
object `o` is at its phase: an owner waiting at the phase, before the last one, has been issued it,
idle at the next phase, held by the owner's holder; otherwise it has not been issued. -/
def BarProtocol.nextRight {Blk Loc Cell Info : Type} (π : BarProtocol Blk Loc Cell Info) (o : Bar) :
    Option BarSlot → Option BarSlot
  | some (.wait t n) => if n = o.phase ∧ o.phase + 1 < π.phases then some (.idle t (o.phase + 1))
    else none
  | _ => none

/-- **A thread's view of the barriers**: for each barrier and slot it holds, the barrier's
protocol and the number of phases the slot has arrived at. A ghost argument of the thread's
assertions, which only the pool changes. -/
abbrev BarView (Blk Loc Cell Info : Type) :=
  Tid → Nat → Option (BarProtocol Blk Loc Cell Info × Nat)

namespace BarView

variable {Blk Loc Cell Info : Type}

/-- No slot: a spawned thread's view when its parent passes it none. -/
def empty : BarView Blk Loc Cell Info := fun _ _ => none

/-- `V` with slot `s` of barrier `b` set to `v`. -/
def set (V : BarView Blk Loc Cell Info) (b : Tid) (s : Nat)
    (v : Option (BarProtocol Blk Loc Cell Info × Nat)) : BarView Blk Loc Cell Info :=
  fun b' s' => if b' = b ∧ s' = s then v else V b' s'

/-- Provisional: the field `obsGate` of `BarProtocol`, which places the observer rights' first
entry (CONTRIBUTING, "Stability tiers"); at its default, `false`, that entry is past every phase,
`π.phases + 1`, and `add` is stable. `V` with every slot of a new barrier `b` of protocol `π`, at
phase `0`, every completion right of its phase `0` (at `π.slots + c`, `π.rIdx 0 c`, also at phase
`0`: a right counts as a slot whose phase is not over for the level rule, and its holder neither
finishes nor waits for a join before spending it), and every observer right (at `π.oIdx c`, at its
first entry `π.obsAt 0`: past every phase, `π.phases + 1`, or phase `0` if the protocol's observer
rights carry a phase): what its creator holds. -/
def add (V : BarView Blk Loc Cell Info) (b : Tid) (π : BarProtocol Blk Loc Cell Info) :
    BarView Blk Loc Cell Info :=
  fun b' s => if b' = b then
    (if s < π.slots + π.rights then some (π, 0)
      else if s - (π.slots + 2 * π.rights) < π.observers ∧ π.slots + 2 * π.rights ≤ s then
        some (π, π.obsAt 0)
      else none)
    else V b' s

/-- **`V` after an arrival** with slot `sl` of barrier `b` of protocol `π` at phase `n`: the slot
moved on a phase, and each right of phase `n + 1` the slot owns (`π.owner`), if `n + 1` is a phase,
issued to the arriving thread at phase `n + 1` (`π.rIdx (n + 1) c`). It is `V.set b sl`
for a protocol without rights. -/
def arriveSet (π : BarProtocol Blk Loc Cell Info) (b : Tid) (sl n : Nat)
    (V : BarView Blk Loc Cell Info) : BarView Blk Loc Cell Info :=
  (List.range π.rights).foldl (fun W c => if π.owner c = sl ∧ n + 1 < π.phases then
    W.set b (π.rIdx (n + 1) c) (some (π, n + 1)) else W) (V.set b sl (some (π, n + 1)))

/-- Provisional: for a protocol without rights, `V` after an arrival has the slot moved on a phase
only. -/
theorem arriveSet_eq_set {π : BarProtocol Blk Loc Cell Info} (h : π.rights = 0) (b : Tid)
    (sl n : Nat) (V : BarView Blk Loc Cell Info) :
    arriveSet π b sl n V = V.set b sl (some (π, n + 1)) := by
  simp [arriveSet, h]

/-- Provisional: at the last phase, `V` after an arrival has the slot moved on a phase only: no
right is issued past the phases. -/
theorem arriveSet_last {π : BarProtocol Blk Loc Cell Info} {n : Nat} (h : π.phases ≤ n + 1)
    (b : Tid) (sl : Nat) (V : BarView Blk Loc Cell Info) :
    arriveSet π b sl n V = V.set b sl (some (π, n + 1)) := by
  have key : ∀ (l : List Nat) (W : BarView Blk Loc Cell Info),
      l.foldl (fun W c => if π.owner c = sl ∧ n + 1 < π.phases then
        W.set b (π.rIdx (n + 1) c) (some (π, n + 1)) else W) W = W := by
    intro l
    induction l with
    | nil => intro W; rfl
    | cons c l ih =>
      intro W
      rw [List.foldl_cons, ite_eq_right (fun h' => absurd h'.2 (by omega)), ih]
  exact key _ _

/-- **`V` after an arrival, entry by entry**: the arriving slot and the rights issued
(`BarProtocol.issues`) are at phase `n + 1`, the rest as in `V`. Provisional. -/
theorem arriveSet_apply (π : BarProtocol Blk Loc Cell Info) (b : Tid) (sl n : Nat)
    (V : BarView Blk Loc Cell Info) (b' : Tid) (s : Nat) :
    arriveSet π b sl n V b' s =
      if b' = b ∧ (s = sl ∨ π.issues n sl s = true) then some (π, n + 1) else V b' s := by
  have key : ∀ (l : List Nat) (W : BarView Blk Loc Cell Info),
      (l.foldl (fun W c => if π.owner c = sl ∧ n + 1 < π.phases then
        W.set b (π.rIdx (n + 1) c) (some (π, n + 1)) else W) W) b' s =
      if b' = b ∧ ∃ c ∈ l, π.owner c = sl ∧ n + 1 < π.phases ∧ s = π.rIdx (n + 1) c then
        some (π, n + 1) else W b' s := by
    intro l
    induction l with
    | nil => intro W; simp
    | cons c l ih =>
      intro W
      rw [List.foldl_cons, ih]
      by_cases hc : π.owner c = sl ∧ n + 1 < π.phases
      · rw [ite_eq_left hc]
        by_cases hb : b' = b ∧ s = π.rIdx (n + 1) c
        · obtain ⟨rfl, rfl⟩ := hb
          simp [set, hc]
        · unfold set
          by_cases hb' : b' = b
          · subst hb'
            have : s ≠ π.rIdx (n + 1) c := fun e => hb ⟨rfl, e⟩
            simp [this]
          · simp [hb']
      · rw [ite_eq_right hc]
        by_cases hb' : b' = b
        · subst hb'
          have e : (∃ c' ∈ c :: l, π.owner c' = sl ∧ n + 1 < π.phases ∧ s = π.rIdx (n + 1) c') ↔
              ∃ c' ∈ l, π.owner c' = sl ∧ n + 1 < π.phases ∧ s = π.rIdx (n + 1) c' := by
            constructor
            · rintro ⟨c', hc', h1, h2, h3⟩
              rcases List.mem_cons.1 hc' with rfl | hc'
              · exact absurd ⟨h1, h2⟩ hc
              · exact ⟨c', hc', h1, h2, h3⟩
            · rintro ⟨c', hc', h⟩; exact ⟨c', List.mem_cons_of_mem _ hc', h⟩
          simp only [true_and, e]
        · simp [hb']
  rw [arriveSet, key]
  by_cases hb' : b' = b
  · subst hb'
    have e : (∃ c ∈ List.range π.rights, π.owner c = sl ∧ n + 1 < π.phases ∧
        s = π.rIdx (n + 1) c) ↔ π.issues n sl s = true := by
      rw [π.issues_iff]
      constructor
      · rintro ⟨c, hc, h1, h2, h3⟩; exact ⟨h2, c, List.mem_range.1 hc, h1, h3⟩
      · rintro ⟨h2, c, hc, h1, h3⟩; exact ⟨c, List.mem_range.2 hc, h1, h2, h3⟩
    simp only [true_and, e, set]
    by_cases hi : π.issues n sl s = true
    · simp [hi]
    · by_cases hs : s = sl <;> simp [hi, hs]
  · simp [hb', set]

/-- `W` is part of `V`: a spawn passes the child only slots the parent holds. -/
def Sub (W V : BarView Blk Loc Cell Info) : Prop := ∀ b s y, W b s = some y → V b s = some y

/-- `V` without the slots `W` names: what a spawn leaves the parent. -/
def without (V W : BarView Blk Loc Cell Info) : BarView Blk Loc Cell Info :=
  fun b s => if (W b s).isSome then none else V b s

/-- **Every slot's phases are over**, read at the phase each entry is at next
(`BarProtocol.nextAt`: a slot pending at a phase before the last is not over): a thread finishes,
or waits for a join, only then. -/
def Idle (V : BarView Blk Loc Cell Info) : Prop :=
  ∀ b s π n, V b s = some (π, n) → π.phases ≤ π.nextAt n

/-- Slot `s` is the only one of barrier `b` in `V`. -/
def Only (V : BarView Blk Loc Cell Info) (b : Tid) (s : Nat) : Prop := ∀ s', s' ≠ s → V b s' = none

/-- **The level rule** at a wait at barrier `b` with slot `s`, of level `lv` (the level of the
phase it arrives at): every other slot whose phases are not over has a higher level at its next
phase, each entry read at the phase it is at next (`BarProtocol.nextAt`: a slot pending at phase
`n` is at `n + 1`). Another slot of `b` idle at the barrier's phase is at the same level, so it
also says that `s` is the only slot of `b` idle at a phase that is not over. -/
def LevelOk (V : BarView Blk Loc Cell Info) (b : Tid) (s : Nat) (lv : Nat) : Prop :=
  ∀ b' s' π' n', ¬ (b' = b ∧ s' = s) → V b' s' = some (π', n') → π'.nextAt n' < π'.phases →
    lv < π'.level (π'.nextAt n')

theorem empty_sub (V : BarView Blk Loc Cell Info) : empty.Sub V := fun _ _ _ h => by cases h

@[simp] theorem without_empty (V : BarView Blk Loc Cell Info) : V.without empty = V := by
  funext b s; simp [without, empty]

theorem empty_idle : (empty : BarView Blk Loc Cell Info).Idle := fun _ _ _ _ h => by cases h

/-- **`V` with the entries of `W` it lacks**: a leaver's view with its share of what a barrier
phase carried (`BarSpec.leave`). -/
def union (V W : BarView Blk Loc Cell Info) : BarView Blk Loc Cell Info := fun b s =>
  match V b s with
  | some y => some y
  | none => W b s

/-- A view with no share added is the view. -/
@[simp] theorem union_empty (V : BarView Blk Loc Cell Info) : V.union empty = V := by
  funext b s; unfold union; cases V b s <;> rfl

/-- **What a phase of barrier `b` may carry**: entries of other barriers only, each an observer
right (its entry past every phase, `π.phases + 1`), which binds its holder to nothing. -/
def Carried (W : BarView Blk Loc Cell Info) (b : Tid) : Prop :=
  (∀ s, W b s = none) ∧ ∀ b' s' (π' : BarProtocol Blk Loc Cell Info) e,
    W b' s' = some (π', e) → e = π'.phases + 1

/-- Provisional: a phase may carry nothing. -/
theorem empty_carried (b : Tid) : (empty : BarView Blk Loc Cell Info).Carried b :=
  ⟨fun _ => rfl, fun _ _ _ _ h => by cases h⟩

/-- **`G` shares out among `m` slots what they handed in (`Ws`)**: a partition of the entries,
values unchanged: each share's entry was handed in, each entry handed in is in a share, and no
entry is in two shares. -/
def Shares (m : Nat) (Ws G : Nat → BarView Blk Loc Cell Info) : Prop :=
  (∀ s, s < m → ∀ b' s' y, G s b' s' = some y → ∃ s₀, s₀ < m ∧ Ws s₀ b' s' = some y) ∧
  (∀ s₀, s₀ < m → ∀ b' s' y, Ws s₀ b' s' = some y → ∃ s, s < m ∧ G s b' s' = some y) ∧
  ∀ s₁ s₂, s₁ < m → s₂ < m → s₁ ≠ s₂ → ∀ b' s', G s₁ b' s' = none ∨ G s₂ b' s' = none

/-- **`V` holds every entry barrier `b` of protocol `π` has once its phases are over**: each member
slot, at least one, at `π.phases`, and each observer right (`BarProtocol.oIdx`) past every phase, at
`π.phases + 1`; the completion rights are all spent by then. A right that carries a phase gets there
only by a true test of each phase left (`BarOk.obs_step`), and a thread holding two at one phase can
test neither, so the rights are spread over threads, each testing its own, before one thread holds
them all. A thread frees `b` only so
(`BarReq.free`): no other thread holds or waits on `b`, and nothing of `b` is in transit. -/
def HoldsAll (V : BarView Blk Loc Cell Info) (b : Tid) (π : BarProtocol Blk Loc Cell Info) :
    Prop :=
  0 < π.slots ∧ (∀ s, s < π.slots → V b s = some (π, π.phases)) ∧
    ∀ c, c < π.observers → V b (π.oIdx c) = some (π, π.phases + 1)

/-- `V` without any entry of barrier `b`: its freer's view once `b` is freed. -/
def clear (V : BarView Blk Loc Cell Info) (b : Tid) : BarView Blk Loc Cell Info :=
  fun b' s => if b' = b then none else V b' s

/-- Provisional: a view with no entry of `b` is its own clearing. -/
theorem clear_of {V : BarView Blk Loc Cell Info} {b : Tid} (h : ∀ s, V b s = none) :
    V.clear b = V := by
  funext b' s; unfold clear; split
  · rename_i e; subst e; exact (h s).symm
  · rfl

end BarView

/-- **What barrier phases carry between their members**, keyed by the protocol (a protocol cannot
name views, which name protocols): what slot `s` may hand in at its arrival at phase `n`
(`carryIn`, entries of other barriers, `BarView.Carried`), what it may take out at its leave,
given what each slot handed in (`carryOut`), and the obligation that some partition of what was
handed in gives each slot what it may take out (`split`). -/
structure BarCarry (Blk Loc Cell Info : Type) where
  /-- what slot `s` may hand in at its arrival at phase `n` -/
  carryIn : BarProtocol Blk Loc Cell Info → Nat → Nat → BarView Blk Loc Cell Info → Prop
  /-- what slot `s` may take out at its leave of phase `n`, given what each slot handed in -/
  carryOut : BarProtocol Blk Loc Cell Info → Nat → Nat → (Nat → BarView Blk Loc Cell Info) →
    BarView Blk Loc Cell Info → Prop
  /-- some partition of what the slots handed in gives each what it may take out -/
  split : ∀ (π : BarProtocol Blk Loc Cell Info) n (Ws : Nat → BarView Blk Loc Cell Info),
    n < π.phases → (∀ s, s < π.slots → carryIn π n s (Ws s)) →
    ∃ G, BarView.Shares π.slots Ws G ∧ ∀ s, s < π.slots → carryOut π n s Ws (G s)

/-- **No phase carries anything**: nothing is handed in, nothing taken out. -/
def BarCarry.none {Blk Loc Cell Info : Type} : BarCarry Blk Loc Cell Info where
  carryIn _ _ _ W := W = BarView.empty
  carryOut _ _ _ _ G := G = BarView.empty
  split _ _ Ws _ h := ⟨fun _ => BarView.empty,
    ⟨fun _ _ _ _ _ e => (by cases e), fun s₀ hs₀ _ _ _ e => (by rw [h s₀ hs₀] at e; cases e),
      fun _ _ _ _ _ _ _ => .inl rfl⟩, fun _ _ => rfl⟩

/-- **The shares of a phase** the ghost state gives out, from what each slot handed in (`Ws`): the
partition the obligation `split` gives, once every slot has handed in what it may. -/
noncomputable def BarCarry.share {Blk Loc Cell Info : Type} (cy : BarCarry Blk Loc Cell Info)
    (π : BarProtocol Blk Loc Cell Info) (n : Nat) (Ws : Nat → BarView Blk Loc Cell Info) :
    Nat → BarView Blk Loc Cell Info :=
  open Classical in
  if h : n < π.phases ∧ ∀ s, s < π.slots → cy.carryIn π n s (Ws s) then
    Classical.choose (cy.split π n Ws h.1 h.2)
  else fun _ => BarView.empty

/-- Provisional: the shares partition what was handed in, and each is what its slot may take out. -/
theorem BarCarry.share_spec {Blk Loc Cell Info : Type} (cy : BarCarry Blk Loc Cell Info)
    {π : BarProtocol Blk Loc Cell Info} {n : Nat} {Ws : Nat → BarView Blk Loc Cell Info}
    (hn : n < π.phases) (h : ∀ s, s < π.slots → cy.carryIn π n s (Ws s)) :
    BarView.Shares π.slots Ws (cy.share π n Ws) ∧
      ∀ s, s < π.slots → cy.carryOut π n s Ws (cy.share π n Ws s) := by
  unfold BarCarry.share; rw [dite_eq_left ⟨hn, h⟩]; exact Classical.choose_spec (cy.split π n Ws hn h)

/-- **The entries of a new barrier**, all held by its creator `t`: every slot and every completion
right of phase `0` idle at phase `0`, and every observer right (`BarProtocol.oIdx`) idle at its
first entry (`BarProtocol.obsAt`), past every phase unless the observer rights carry a phase.
Provisional: the field `obsGate` of `BarProtocol`, which places that first entry (CONTRIBUTING,
"Stability tiers"); at its default, `false`, it is past every phase, `π.phases + 1`, and
`startSlots` is stable. -/
def BarProtocol.startSlots {Blk Loc Cell Info : Type} (π : BarProtocol Blk Loc Cell Info)
    (t : Tid) : Nat → Option BarSlot := fun s =>
  if s < π.slots + π.rights then some (.idle t 0)
  else if s - (π.slots + 2 * π.rights) < π.observers ∧ π.slots + 2 * π.rights ≤ s then
    some (.idle t (π.obsAt 0))
  else none

/-- Provisional: a new barrier's slots and rights of phase `0` are its creator's, idle at phase
`0`. -/
theorem BarProtocol.startSlots_lt {Blk Loc Cell Info : Type} (π : BarProtocol Blk Loc Cell Info)
    {t : Tid} {s : Nat} (h : s < π.slots + π.rights) : π.startSlots t s = some (.idle t 0) :=
  ite_eq_left h

/-- Provisional: a new barrier's bank of the rights of phase `1` is empty. -/
theorem BarProtocol.startSlots_mid {Blk Loc Cell Info : Type} (π : BarProtocol Blk Loc Cell Info)
    {t : Tid} {s : Nat} (h1 : π.slots + π.rights ≤ s) (h2 : s < π.slots + 2 * π.rights) :
    π.startSlots t s = none := by
  unfold BarProtocol.startSlots; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Provisional: a new barrier's observer rights are its creator's, idle at their first entry. -/
theorem BarProtocol.startSlots_oIdx {Blk Loc Cell Info : Type} (π : BarProtocol Blk Loc Cell Info)
    {t : Tid} {c : Nat} (hc : c < π.observers) :
    π.startSlots t (π.oIdx c) = some (.idle t (π.obsAt 0)) := by
  unfold BarProtocol.startSlots BarProtocol.oIdx
  rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩]

/-- Provisional: a new barrier has no entry past its observer rights. -/
theorem BarProtocol.startSlots_out {Blk Loc Cell Info : Type} (π : BarProtocol Blk Loc Cell Info)
    {t : Tid} {s : Nat} (h : π.slots + 2 * π.rights + π.observers ≤ s) :
    π.startSlots t s = none := by
  unfold BarProtocol.startSlots; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- **The barriers' ghost state**: each barrier's protocol, set when the pool creates it, and the
state of each of its slots. -/
structure BarGhost (Blk Loc Cell Info : Type) where
  /-- barrier `b`'s protocol, once created -/
  protocol : Tid → Option (BarProtocol Blk Loc Cell Info)
  /-- slot `s` of barrier `b`: who holds it and where it is; none once gone, or in transit -/
  slot : Tid → Nat → Option BarSlot
  /-- entry `s` of barrier `b`, if in transit: the barrier `b₀` and phase `n` carrying
  it, handed in at an arrival at that phase and held by no thread until a member of `b₀` takes it
  out -/
  transit : Tid → Nat → Option (Tid × Nat) := fun _ _ => none
  /-- what slot `s` of barrier `b₀` handed in at its arrival at phase `n` -/
  carried : Tid → Nat → Nat → BarView Blk Loc Cell Info := fun _ _ _ => BarView.empty
  /-- entry `s` of barrier `b`, if in transit through a rendezvous meeting: the
  rendezvous `r` and meeting `j` carrying it. Unlike an entry a phase carries, it stays in `slot`,
  held by the thread that handed it in until the meeting completes, then by the one that takes it
  out, so that the level rule and the threads' ends still bind a holder; views hide it
  (`BarGhost.mview`) -/
  mtransit : Tid → Nat → Option (Tid × Nat) := fun _ _ => none
  /-- what member `t` of rendezvous `r` handed in at its arrival at meeting `j` -/
  mcarried : Tid → Nat → Tid → BarView Blk Loc Cell Info := fun _ _ _ => BarView.empty

namespace BarGhost

variable {Blk Loc Cell Info : Type}

/-- No barrier: the ghost state of a pool's start. -/
def empty : BarGhost Blk Loc Cell Info := { protocol := fun _ => none, slot := fun _ _ => none }

/-- **Thread `t`'s view**: the slots it holds, with their barrier's protocol and their entry
(`BarSlot.entry`): the number of phases each has arrived at, or past every phase for a pending
slot. -/
def view (bg : BarGhost Blk Loc Cell Info) (t : Tid) : BarView Blk Loc Cell Info := fun b s =>
  match bg.protocol b, bg.slot b s with
  | some π, some sg => if sg.who = t then some (π, sg.entry π) else none
  | _, _ => none

@[simp] theorem empty_view (t : Tid) : (empty : BarGhost Blk Loc Cell Info).view t = .empty := by
  funext b s; simp [view, empty, BarView.empty]

/-! ### Entries carried by a rendezvous meeting

A meeting of the combined rule (`PoolLogic.SyncRule`) may carry barrier entries between its
members (`RdvCarry`): an entry handed in stays in `slot`, held by the thread that handed it in
until the meeting completes, then by the one that takes it out (`reassign`), until its leave
(`mreveal`); meanwhile it is in transit (`mtransit`) and no view shows it (`mview`). -/

/-- **Thread `t`'s view without the entries in transit through a meeting** (`mtransit`): what its
assertions see at the combined rule (`SyncG.view`). An entry in transit is still held
by a thread (`view`), which the level rule and the threads' ends read, but no thread may use it
until the meeting hands it over. -/
def mview (bg : BarGhost Blk Loc Cell Info) (t : Tid) : BarView Blk Loc Cell Info := fun b s =>
  if (bg.mtransit b s).isSome then none else bg.view t b s

/-- Provisional: an entry not in transit is seen as `view` has it. -/
theorem mview_of_none {bg : BarGhost Blk Loc Cell Info} {t b : Tid} {s : Nat}
    (h : bg.mtransit b s = none) : bg.mview t b s = bg.view t b s := by
  simp [mview, h]

/-- Provisional: an entry in transit is seen by nobody. -/
theorem mview_of_some {bg : BarGhost Blk Loc Cell Info} {t b : Tid} {s : Nat}
    (h : (bg.mtransit b s).isSome) : bg.mview t b s = none := by
  simp [mview, h]

/-- Provisional: what a thread sees is part of what it holds. -/
theorem mview_sub (bg : BarGhost Blk Loc Cell Info) (t : Tid) : (bg.mview t).Sub (bg.view t) :=
  fun b s y h => by
    unfold mview at h; split at h
    · cases h
    · exact h

/-- **A thread that holds no entry in transit sees its whole view.** Provisional. -/
theorem mview_eq {bg : BarGhost Blk Loc Cell Info} {t : Tid}
    (h : ∀ b s sg, (bg.mtransit b s).isSome → bg.slot b s = some sg → sg.who ≠ t) :
    bg.mview t = bg.view t := by
  funext b s
  unfold mview
  split
  · rename_i hm
    unfold view
    cases hs : bg.slot b s with
    | none => cases bg.protocol b <;> rfl
    | some sg =>
      cases bg.protocol b with
      | none => rfl
      | some π => simp [h b s sg hm hs]
  · rfl

/-- Provisional: with nothing in transit, every thread sees its whole view. -/
theorem mview_eq_of {bg : BarGhost Blk Loc Cell Info} (h : ∀ b s, bg.mtransit b s = none) :
    bg.mview = bg.view := by
  funext t b s; simp [mview, h]

/-- Provisional: with no barrier, every thread sees the empty view. -/
@[simp] theorem empty_mview (t : Tid) : (empty : BarGhost Blk Loc Cell Info).mview t = .empty := by
  rw [mview_eq_of (fun _ _ => rfl), empty_view]

/-- **The ghost state after member `t` of rendezvous `r` handed in `W` at meeting `j`**: the
entries of `W` in transit through that meeting, still held by `t` (so hidden from its view), and
the record of what `t` handed in. Provisional. -/
def mhandIn (bg : BarGhost Blk Loc Cell Info) (r : Tid) (j : Nat) (t : Tid)
    (W : BarView Blk Loc Cell Info) : BarGhost Blk Loc Cell Info :=
  { bg with
    mtransit := fun b s => if (W b s).isSome then some (r, j) else bg.mtransit b s
    mcarried := fun r' j' t' => if r' = r ∧ j' = j ∧ t' = t then W else bg.mcarried r' j' t' }

/-- **The ghost state after a meeting handed out its shares**: each entry of `G u`, for a member
`u` of `L`, given to `u` (the first such member, the shares being disjoint, `BarView.SharesL`),
still in transit until `u` leaves the meeting (`mreveal`). Provisional. -/
def reassign (bg : BarGhost Blk Loc Cell Info) (L : List Tid) (G : Tid → BarView Blk Loc Cell Info) :
    BarGhost Blk Loc Cell Info :=
  { bg with slot := fun b s => match L.find? (fun u => (G u b s).isSome) with
    | some u => (bg.slot b s).map (BarSlot.give u)
    | none => bg.slot b s }

/-- **The entries thread `t` holds in transit through meeting `j` of rendezvous `r`**, as a view:
its share, once the meeting has handed the shares out. Provisional. -/
def mheld (bg : BarGhost Blk Loc Cell Info) (r : Tid) (j : Nat) (t : Tid) :
    BarView Blk Loc Cell Info := fun b s =>
  if bg.mtransit b s = some (r, j) then bg.view t b s else none

/-- **The ghost state after thread `t` left meeting `j` of rendezvous `r`**: the entries it holds in
transit through that meeting (`mheld`, its share) leave transit, so its view shows them.
Provisional. -/
def mreveal (bg : BarGhost Blk Loc Cell Info) (r : Tid) (j : Nat) (t : Tid) :
    BarGhost Blk Loc Cell Info :=
  { bg with mtransit := fun b s => if (bg.mheld r j t b s).isSome then none else bg.mtransit b s }

end BarGhost

namespace BarView

variable {Blk Loc Cell Info : Type}

/-- **What a rendezvous meeting may carry**: entries whose state does not change while they are in
transit, an idle slot, an unspent completion right of the open phase or an observer right (an entry
at most past every phase, `π.phases + 1`; a pending slot's is further), a slot whose phases are over
(at `π.phases`) only of a barrier whose over slots move (`BarProtocol.moves`), which no member
drops. A waiting slot's holder waits at its phase, and a right lent to a pending slot has no entry,
so neither is handed in. -/
def MCarried (W : BarView Blk Loc Cell Info) : Prop :=
  ∀ b s (π : BarProtocol Blk Loc Cell Info) e, W b s = some (π, e) →
    e ≤ π.phases + 1 ∧ (e = π.phases → π.moves = true)

/-- Provisional: a meeting may carry nothing. -/
theorem empty_mcarried : (empty : BarView Blk Loc Cell Info).MCarried :=
  fun _ _ _ _ h => by cases h

/-- **`G` shares out among the members `L` what they handed in (`Ws`)**, indexed by thread ids: a
partition of the entries, values unchanged: each share's entry was handed in by a member, each
entry a member handed in is in a member's share, and no entry is in two members' shares. -/
def SharesL (L : List Tid) (Ws G : Tid → BarView Blk Loc Cell Info) : Prop :=
  (∀ u ∈ L, ∀ b s y, G u b s = some y → ∃ t ∈ L, Ws t b s = some y) ∧
  (∀ t ∈ L, ∀ b s y, Ws t b s = some y → ∃ u ∈ L, G u b s = some y) ∧
  ∀ u₁ ∈ L, ∀ u₂ ∈ L, u₁ ≠ u₂ → ∀ b s, G u₁ b s = none ∨ G u₂ b s = none

/-- Provisional: nothing handed in, nothing shared out. -/
theorem sharesL_empty (L : List Tid) :
    SharesL L (fun _ => (empty : BarView Blk Loc Cell Info)) (fun _ => empty) :=
  ⟨fun _ _ _ _ _ e => (by cases e), fun _ _ _ _ _ e => (by cases e), fun _ _ _ _ _ _ _ => .inl rfl⟩

/-- **What the members `L` handed in, together** (`Ws`): for each entry, the first member's that
holds it. Provisional. An election's share-out gives it all to the leader. -/
def gatherAll (L : List Tid) (Ws : Tid → BarView Blk Loc Cell Info) :
    BarView Blk Loc Cell Info := fun b s => (L.findSome? fun t => Ws t b s)

end BarView

/-- **What the slots raise the pending count of phase `n` by, together**: by `balanced`, what the
completion rights of the phase lower it by. Under the rule the pending count of phase
`n` stays within `[-upSum n, upSum n]` (`BarOk.txOut_false`), and a bound of `upSum n` is the least
the rule admits: it does not see the order of the hand-ins and spends, so it covers both extremes,
and a smaller bound that the program's order would keep the count under is refused. -/
def BarProtocol.upSum {Blk Loc Cell Info : Type} (π : BarProtocol Blk Loc Cell Info) (n : Nat) :
    Nat :=
  ((List.range π.slots).map (π.up n)).sum

/-- **The observer gate** (`BarProtocol.obsGate`) at an arrival at barrier `b` at phase `n`, for its
thread's view `V`: if the protocol's observer rights carry a phase (`BarProtocol.obsPhased`), at a
phase after the first, the thread holds every observer right of `b`, each at phase `n` or later (a
right done with the phases is past them all). So no member arrives at phase `n` before every
observer has seen phase `n - 1` complete, and no observer is lapped (`BarOk.obs_lag`). Provisional.

A **deviation from the exact form**, which asks only that each right be at phase `n` or later,
wherever it is held (`BarProtocol.ObsGateAt`, which the proofs below the rule use): the rule sees
only the arriving thread's view, in which a right another thread holds does not show. So at a gated
barrier with an observer right, no member waits at a phase after the first (the waiting arrival's
level rule, at the level of phase `n`, reads the right it holds, at phase `n`, and refuses), every
later arrival is one that does not wait, made by a thread that holds every observer right; so while
a spinner holds its right at such a phase no other member arrives there, and the spinner is released
by completions, or by arrivals it makes itself before it tests. The exact form needs a lower-bound
witness of each right's phase, minted by the observer and carried like a done right; not given. -/
def BarProtocol.ObsGate {Blk Loc Cell Info : Type} (π : BarProtocol Blk Loc Cell Info)
    (V : BarView Blk Loc Cell Info) (b : Tid) (n : Nat) : Prop :=
  π.obsPhased = true → 0 < n → ∀ c, c < π.observers → ∃ e, V b (π.oIdx c) = some (π, e) ∧ n ≤ e

/-- **The conditions under which an arrival's checks cannot fault**, for the member of slot `sl` of
barrier `b` arriving at phase `n` with options `opt`, its thread's view `V`: a bound it names
(`txBound`) is at least what the slots raise the phase's pending count by together
(`BarProtocol.upSum`, also the least the rule admits: it covers either order of the hand-ins and
spends, so a smaller bound the program's order would allow is refused); a test it needs
(`needTested`), at a phase after the first, comes after the slot polled the phase before
(`BarProtocol.polls`), so that its own test observed that phase's completion; if it must not
complete its phase (`noComplete`), its thread holds another member slot of `b` idle at the phase,
which keeps the phase open. Provisional: the field `obsGate` of `BarProtocol`, through the observer
gate the arrival passes besides (`BarProtocol.ObsGate`; CONTRIBUTING, "Stability tiers"); at its
default, `false`, the gate asks nothing and `ArrAsks` is stable. Not exceeding what the phase
expects (`noExcess`) needs no condition: the arriving slot is not counted yet
(`BarOk.excess_false`). -/
def BarProtocol.ArrAsks {Blk Loc Cell Info : Type} (π : BarProtocol Blk Loc Cell Info)
    (V : BarView Blk Loc Cell Info) (b : Tid) (sl n : Nat) (opt : ArrOpt) : Prop :=
  (∀ B, opt.txBound = some B → π.upSum n ≤ B) ∧
  (opt.needTested = true → 0 < n → π.polls (n - 1) sl = true) ∧
  (opt.noComplete = true → ∃ s', s' ≠ sl ∧ s' < π.slots ∧ V b s' = some (π, n)) ∧
  π.ObsGate V b n

/-- **An arrival that asks none of the three conditioned checks meets their conditions**
(`BarProtocol.ArrAsks`), at a barrier whose observer rights carry no phase (no observer gate).
Provisional. -/
theorem BarProtocol.arrAsks_of_plain {Blk Loc Cell Info : Type} (π : BarProtocol Blk Loc Cell Info)
    (V : BarView Blk Loc Cell Info) (b : Tid) (sl n : Nat) {opt : ArrOpt}
    (hb : opt.txBound = none) (ht : opt.needTested = false) (hc : opt.noComplete = false)
    (hg : π.obsPhased = false := by rfl) :
    π.ArrAsks V b sl n opt := by
  refine ⟨fun _ h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [hb] at h; cases h
  · rw [ht] at h; cases h
  · rw [hc] at h; cases h
  · rw [hg] at h; cases h

/-! ## The specification -/

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R M X : Type}

section Assn

variable (Inv : Tid → X → Perms X → BarView Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E)
  (Post : Tid → X → R → SAssn Blk Loc Cell Info σ E)
  (Wt : Tid → X → Perms X → BarView Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E)
  (carryIn : BarProtocol Blk Loc Cell Info → Nat → Nat → BarView Blk Loc Cell Info → Prop)

/-- **Thread `i`'s assertion blocked for `w`**, at index `x`, permissions `P`, view `V`, by the kind
of `w`. Provisional: the field `obsGate` of `BarProtocol`, read by the case of a test by an observer
whose right carries a phase (CONTRIBUTING, "Stability tiers"); at its default, `false`, an observer
right is past every phase (`BarOk.obs`), so that case never applies, and `barWaitAssn` is stable.

* a join or a condition: as in the pool's logic (`wtA`), the join holding the joined thread's
  permission;
* a barrier's creation, keeping exit order or not: for the fresh id `b` the pool gives it, a
  protocol of the requested count and strictness, and the thread's assertion at its resumption
  holding every slot (`BarView.add`);
* an arrival at `b` that waits for its phase and names no count, of either kind
  (`ArrOpt.WaitsNoCount`): the thread holds one slot `sl` of `b`, a member's (below the count),
  whose phases are not over, at phase `n`, carries the key of phase `n` at a strict barrier,
  follows the level rule, raises the pending count by `up n sl`, does not poll phase `n`
  (`BarProtocol.polls`), meets the conditions of the checks it asks (`BarProtocol.ArrAsks`; it
  asks no `noComplete`), and its resource is what it hands
  in (`hand n sl`, on the empty resource for an arrival that synchronises with nothing,
  `BarProtocol.handIn`) next to its assertion waiting for phase `n` with the slot moved on a phase
  and the rights of phase `n + 1` the slot owns issued to it (`BarView.arriveSet`), and without
  the entries `W` it hands in for the phase to carry (observer rights of other barriers,
  `BarView.Carried`, as `carryIn` allows);
* an arrival at `b` that does not wait and names no count, of either kind
  (`ArrOpt.ArrivesNoWait`): the thread holds one slot `sl` of `b`, a member's, whose phases are not
  over, at phase `n`, carries the key of phase `n` at a strict barrier, raises the pending count by
  `up n sl`, meets the conditions of the checks it asks (`BarProtocol.ArrAsks`), and its resource
  is what it hands in next to its assertion at its resumption, running,
  with the slot pending at `n` (its entry `π.phases + 2 + n`, `BarSlot.entry`) and without the
  entries `W` it hands in for the phase to carry, as at a waiting arrival; the rights of phase
  `n + 1` the slot owns are lent to it (`BarProtocol.lent`), issued at its test. Its thread waits
  for nothing, so no level rule applies here; the slot binds it until its test, read at phase
  `n + 1` (`BarView.Idle`, `BarView.LevelOk`);
* a completion at `b` (`ArrOpt.Completes`): the thread holds completion right `cr` of `b` for
  phase `n`, unspent (at `π.rIdx n cr`, at phase `n`), lowers the pending count by `down n cr`,
  names a bound on it, if any, of at least `upSum n` (as an arrival's, `BarProtocol.ArrAsks`), and
  its resource is what the right hands in (`give n cr`, on the empty resource for a completion that
  synchronises with nothing, `BarProtocol.giveIn`) next to its assertion at its resumption without
  the right; any other arrival has the assertion `False`;
* a wait for phase `n`: the specification's assertion `Wt`; its leave hands it `post n sl`
  (`BarSpec.leave`, the `ob` field at `barGhost`);
* a drop: the thread holds `sl` of `b` as its only slot of `b`, all its phases over, of a barrier
  whose over slots do not move (`BarProtocol.moves`), and has its assertion at its resumption
  without it;
* a test of a phase (`BarReq.test`), by a member: the thread holds a slot `sl` of `b` pending at
  phase `n`, the test selects `n` (`BarSel.Selects`), and it has both its assertion at the false
  answer and its assertion waiting for phase `n` with the slot moved on a phase and the rights of
  phase `n + 1` it owns issued to it (`BarView.arriveSet`, as at a waiting arrival; `Wt`), which
  the leave turns, with `post n sl`, into its assertion at the true answer (`BarSpec.leave`): a
  true answer is the slot's leave of the phase;
* a test by an observer: the thread holds an observer right `c` of `b` (`BarProtocol.oIdx`), and
  has its assertion at either answer, its view unchanged: it takes nothing out, what it may read
  afterwards reaching it through another barrier;
* a test by an observer whose right carries a phase (`BarProtocol.obsAt`): the thread holds
  observer right `c` of `b` at phase `n`, before the last, the test selects `n`, it follows the
  level rule at `π.level n` (its wait for the phase is a spin), and it has its assertion at the
  false answer, its view unchanged, and at the true answer with the right moved on to the next
  phase: what it may read afterwards reaching it through another barrier, as above. The level
  rule also reads the thread's other entries, so a thread that holds two such rights at one phase
  can test neither: the rights are spread over threads, each testing its own;
* a free of `b` (`BarReq.free`): the thread holds every entry of `b` there is, its phases over
  (`BarView.HoldsAll`: each member slot at `π.phases`, each observer right past every phase, a
  right that carries a phase having been tested through each phase), so that no other thread holds
  or waits on `b` and nothing of `b` is in transit, and has its assertion at its resumption without
  them (`BarView.clear`). A later request on `b` needs an entry of `b`, and none is left;
* a rendezvous request or wait: `False`, the phase rule covers no rendezvous (a program under it
  makes no rendezvous request);
* a detach of `t`: as in the pool's logic (`wtA`), the permission to join `t` and the thread's
  assertion at its resumption without it, the slots unchanged. -/
def barWaitAssn (i : Tid) (x : X) (P : Perms X) (V : BarView Blk Loc Cell Info) :
    Wait μ C R → SAssn Blk Loc Cell Info σ E
  | .join t f => fun o s h a => (∃ xt, P t = some xt) ∧ Wt i x P V (.join t f) o s h a
  | .cond q c => Wt i x P V (.cond q c)
  | .bar (.new n st f _) => fun o s h a => ∀ b, (∀ sl, V b sl = none) →
    ∃ π : BarProtocol Blk Loc Cell Info, π.slots = n ∧ π.strict = st ∧
      Inv i x P (V.add b π) (f b) o s h a
  | .bar (.arrive b key c opt) => match opt.arrives with
    | true => match opt.wait with
      | true => fun o s h a => opt.WaitsNoCount ∧
        ∃ sl π n, V b sl = some (π, n) ∧ sl < π.slots ∧ n < π.phases ∧
        (π.strict = true → key = π.key n) ∧ V.LevelOk b sl (π.level n) ∧
        opt.tx = (π.up n sl : Int) ∧ π.polls n sl = false ∧ π.ArrAsks V b sl n opt ∧
        ∃ W, W.Sub V ∧ W.Carried b ∧ carryIn π n sl W ∧
        (π.handIn opt.kd n sl ∗
          Wt i x P ((V.without W).arriveSet π b sl n) (.bar (.phase b n c)) o s h) a
      | false => fun o s h a => opt.ArrivesNoWait ∧
        ∃ sl π n, V b sl = some (π, n) ∧ sl < π.slots ∧ n < π.phases ∧
        (π.strict = true → key = π.key n) ∧ opt.tx = (π.up n sl : Int) ∧ π.ArrAsks V b sl n opt ∧
        ∃ W, W.Sub V ∧ W.Carried b ∧ carryIn π n sl W ∧
        (π.handIn opt.kd n sl ∗
          Inv i x P ((V.without W).set b sl (some (π, π.phases + 2 + n))) c o s h) a
    | false => fun o s h a => opt.Completes ∧
      ∃ cr π n, V b (π.rIdx n cr) = some (π, n) ∧ cr < π.rights ∧
      opt.tx = -(π.down n cr : Int) ∧ (∀ B, opt.txBound = some B → π.upSum n ≤ B) ∧
      (π.giveIn opt.kd n cr ∗ Inv i x P (V.set b (π.rIdx n cr) none) c o s h) a
  | .bar (.phase b n c) => Wt i x P V (.bar (.phase b n c))
  | .bar (.drop b _ c) => fun o s h a => ∃ sl π, V b sl = some (π, π.phases) ∧ π.moves = false ∧
    V.Only b sl ∧ Inv i x P (V.set b sl none) c o s h a
  | .bar (.test b sel k) => fun o s h a => (∃ sl π n, V b sl = some (π, π.phases + 2 + n) ∧
    sel.Selects n ∧ Inv i x P V (k false) o s h a ∧
    Wt i x P (V.arriveSet π b sl n) (.bar (.phase b n (k true))) o s h a) ∨
    (∃ c π, V b (π.oIdx c) = some (π, π.phases + 1) ∧ c < π.observers ∧
      Inv i x P V (k false) o s h a ∧ Inv i x P V (k true) o s h a) ∨
    ∃ c π n, V b (π.oIdx c) = some (π, n) ∧ c < π.observers ∧ n < π.phases ∧ sel.Selects n ∧
      V.LevelOk b (π.oIdx c) (π.level n) ∧ Inv i x P V (k false) o s h a ∧
      Inv i x P (V.set b (π.oIdx c) (some (π, π.obsAt (n + 1)))) (k true) o s h a
  | .bar (.free b c) => fun o s h a => (∃ π, V.HoldsAll b π) ∧ Inv i x P (V.clear b) c o s h a
  | .bar (.rdv _) => fun _ _ _ _ => False
  | .detach t k => fun o s h a => (∃ xt, P t = some xt) ∧ Inv i x (P.erase t) V k o s h a

/-- Thread `j`'s assertion at a status. -/
def barStatusAssn (j : Tid) (x : X) (P : Perms X) (V : BarView Blk Loc Cell Info) :
    Status μ C R → SAssn Blk Loc Cell Info σ E
  | .run c => Inv j x P V c
  | .done r => Post j x r
  | .blocked w => barWaitAssn Inv Wt carryIn j x P V w

/-- **The part of `BarEndOk` the barriers' agreement uses** (`barGhost_ok_step`): a thread
finishes, or blocks on a join, only with every slot's phases over, and a step never waits for a
phase directly (only an arrival leads there); any other end, a rendezvous request included, is
allowed. -/
def BarEndCore (V : BarView Blk Loc Cell Info) : Next σ μ C R → Prop
  | .done _ => V.Idle
  | .block (.join _ _) => V.Idle
  | .block (.bar (.phase _ _ _)) => False
  | _ => True

/-- **What a step's end must satisfy beside its assertion**: what its core says (`BarEndCore`),
and never a rendezvous request (the phase rule covers none). -/
def BarEndOk (V : BarView Blk Loc Cell Info) : Next σ μ C R → Prop
  | .block (.bar (.rdv _)) => False
  | nx => BarEndCore V nx

/-- A step's end as `BarEndOk` says ends as its core says. -/
theorem BarEndOk.core {V : BarView Blk Loc Cell Info} {nx : Next σ μ C R} (h : BarEndOk V nx) :
    BarEndCore V nx := by
  cases nx with
  | block w =>
    cases w with
    | bar q =>
      cases q with
      | rdv => exact h.elim
      | _ => exact h
    | _ => exact h
  | _ => exact h

/-- **Thread `i`'s assertion after a step's end.** A spawn: as in the pool's logic (`nxA`), and
the parent passes the child some of its slots `W`; a spawn that orders nothing passes them too,
but the child's assertion holds of the empty resource, as in the pool's logic (`nxK`). Otherwise
`BarEndOk` and the assertion at the status the step leads to. -/
def barNextAssn (L : Lens σ μ) (i : Tid) (x : X) (P : Perms X) (V : BarView Blk Loc Cell Info) :
    Next σ μ C R → SAssn Blk Loc Cell Info σ E
  | .spawn c₀ s₀ k .sync => fun o s h a =>
    ∀ n o', n ≠ i → P n = none → ∃ (x' : X) (Q : Perms X) (W : BarView Blk Loc Cell Info),
      Q.Sub P ∧ W.Sub V ∧ (Inv i x ((P.without Q).add n x') (V.without W) (k n) o s h ∗
        Inv n x' Q W c₀ o' (L.set (L.get s) s₀) []) a
  | .spawn c₀ s₀ k .unsync => fun o s h a =>
    ∀ n o', n ≠ i → P n = none → ∃ (x' : X) (Q : Perms X) (W : BarView Blk Loc Cell Info),
      Q.Sub P ∧ W.Sub V ∧ Inv i x ((P.without Q).add n x') (V.without W) (k n) o s h a ∧
        Inv n x' Q W c₀ o' (L.set (L.get s) s₀) [] Res.emp
  | nx => fun o s h a => BarEndOk V nx ∧
    barStatusAssn Inv Post Wt carryIn i x P V (nx.status i) o s h a

end Assn

/-- **A barrier specification by its parts**, over specification indices `X`: the front end of the
barrier logic (`BarSpec.toBarPSpec`). As `PSpec`, with each thread's assertions receiving its view
of the barriers `V` beside its join permissions, each step's postcondition saying how the step may
end (`barNextAssn`, with `BarEndOk`), and one more rule, `leave`: a thread waiting for phase `n` of
a barrier where it holds slot `sl`, once the phase has completed, takes out `post n sl` and resumes.
Stability is asked of each of the three assertions; the logic derives it for the barrier requests'
assertions (`barStatusAssn_stable`). -/
structure BarSpec (p : Prog σ μ ε E C R M) (X : Type) where
  /-- the shared resource at a memory, owned by no thread -/
  S : μ → MProp Blk Loc Cell Info
  /-- a running thread's assertion, for its id, index, join permissions and view, at a control -/
  Inv : Tid → X → Perms X → BarView Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E
  /-- a finished thread's assertion at its result; a join hands it to the joiner -/
  Post : Tid → X → R → SAssn Blk Loc Cell Info σ E
  /-- a blocked thread's assertion, for the reason it waits -/
  Wt : Tid → X → Perms X → BarView Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E
  /-- a thread's error assertion, for a step from its assertion at an index, permissions, a view
  and a control -/
  QE : Tid → X → Perms X → BarView Blk Loc Cell Info → C → SEAssn Blk Loc Cell Info ε σ E
  /-- a thread's divergence postcondition; adequacy never reads it -/
  D : Tid → DivPost E
  /-- a thread's guarantee: how one of its steps may change the shared memory -/
  G : Tid → μ → μ → Prop
  /-- what slot `s` of a barrier of protocol `π` may hand in at its arrival at phase
  `n`, for the phase to carry to the members (`BarCarry.carryIn`); nothing by default -/
  carryIn : BarProtocol Blk Loc Cell Info → Nat → Nat → BarView Blk Loc Cell Info → Prop :=
    fun _ _ _ W => W = BarView.empty
  /-- what slot `s` takes out at its leave of phase `n`, given what each slot handed in
  (`BarCarry.carryOut`); nothing by default -/
  carryOut : BarProtocol Blk Loc Cell Info → Nat → Nat → (Nat → BarView Blk Loc Cell Info) →
    BarView Blk Loc Cell Info → Prop := fun _ _ _ _ G => G = BarView.empty
  /-- **the share-out**: some partition of what the slots handed in gives each slot what it takes
  out (`BarCarry.split`); by default, nothing is handed in and nothing taken out. -/
  carry_split : ∀ (π : BarProtocol Blk Loc Cell Info) n (Ws : Nat → BarView Blk Loc Cell Info),
    n < π.phases → (∀ s, s < π.slots → carryIn π n s (Ws s)) →
    ∃ G, BarView.Shares π.slots Ws G ∧ ∀ s, s < π.slots → carryOut π n s Ws (G s) := by
    intro π n Ws _ h
    exact ⟨fun _ => BarView.empty, ⟨fun _ _ _ _ _ e => (by cases e), fun s₀ hs₀ _ _ _ e => (by
      have h' : Ws s₀ = BarView.empty := h s₀ hs₀
      rw [h'] at e; cases e), fun _ _ _ _ _ _ _ => .inl rfl⟩, fun _ _ => rfl⟩
  /-- every step satisfies the local triple, with the shared resource around it -/
  triple : ∀ i x P V c, LTriple p.L (p.step i c) (withS p.L S (Inv i x P V c))
    (fun nx => withS p.L S (barNextAssn Inv Post Wt carryIn p.L i x P V nx)) (QE i x P V c) (D i)
  /-- every returning step from a state where the stepping thread owns its assertion, with the
  shared resource, keeps the guarantee -/
  guar : ∀ i x P V c o s h l r s', Wf (p.L.get s) →
    own (withS p.L S (Inv i x P V c) o s h) (p.L.get s) →
    (p.step i c).run o s = .ret l (.ok r, s') → G i (p.L.get s) (p.L.get s')
  /-- a running thread's assertion is stable under another thread's guarantee -/
  stableInv : ∀ i j, i ≠ j → ∀ x P V c o s h a m', G i (p.L.get s) m' → Wf m' → ViewPart a m' →
    Inv j x P V c o s h a → Inv j x P V c o (p.L.set m' s) h a
  /-- a finished thread's assertion is stable under another thread's guarantee -/
  stablePost : ∀ i j, i ≠ j → ∀ x r o s h a m', G i (p.L.get s) m' → Wf m' → ViewPart a m' →
    Post j x r o s h a → Post j x r o (p.L.set m' s) h a
  /-- a blocked thread's assertion is stable under another thread's guarantee -/
  stableWt : ∀ i j, i ≠ j → ∀ x P V w o s h a m', G i (p.L.get s) m' → Wf m' → ViewPart a m' →
    Wt j x P V w o s h a → Wt j x P V w o (p.L.set m' s) h a
  /-- a join under the permission `P t = some xt` hands the joined thread's postcondition -/
  join : ∀ i x P V t f xt v o s h o' s' h' a, P t = some xt →
    (Wt i x P V (.join t f) o s h ∗ Post t xt v o' s' h') a → Inv i x (P.erase t) V (f v) o s h a
  /-- a wake-up on a condition that holds turns the blocked assertion into the resumption's -/
  wake : ∀ i x P V q c o s h a, q (p.L.get s) = true → Wt i x P V (.cond q c) o s h a →
    Inv i x P V c o s h a
  /-- **the leave**: a thread waiting for phase `n` of `b`, holding slot `sl` of `b` (now at phase
  `n + 1`), takes out `post n sl` and its share `G` of what the slots handed in (`Ws`), which
  `carryOut` describes and which holds observer rights of other barriers only
  (`BarView.Carried`), and resumes at its control with the share in its view -/
  leave : ∀ i x P (V : BarView Blk Loc Cell Info) b n c sl π o s h a, V b sl = some (π, n + 1) →
    ∀ Ws G, carryOut π n sl Ws G → G.Carried b →
    (Wt i x P V (.bar (.phase b n c)) o s h ∗ π.post n sl) a → Inv i x P (V.union G) c o s h a

/-- **What a specification's barrier phases carry** (`BarCarry`): its `carryIn`, `carryOut` and
share-out. -/
def BarSpec.carry {p : Prog σ μ ε E C R M} {X : Type} (sp : BarSpec p X) :
    BarCarry Blk Loc Cell Info :=
  ⟨sp.carryIn, sp.carryOut, sp.carry_split⟩

/-! ## The invariant -/

/-- The phase a thread waits for at a barrier, if it does. -/
def Status.barWait : Status μ C R → Option (Tid × Nat)
  | .blocked (.bar (.phase b n _)) => some (b, n)
  | _ => none

/-- The barrier and phase thread `t` waits for, if it does. -/
def Cfg.barWait (k : Cfg σ μ E C R) (t : Tid) : Option (Tid × Nat) :=
  (k.get t).bind fun th => th.status.barWait

/-- **No thread waits for a rendezvous meeting** (`RdvReq.gathered`). The barriers' component
keeps it, since the phase rule covers no rendezvous request; a component that also covers
rendezvous does not. -/
def Cfg.NoMeetWait (k : Cfg σ μ E C R) : Prop :=
  ∀ t th r n v f, k.get t = some th → th.status ≠ .blocked (.bar (.rdv (.gathered r n v f)))

/-- **What barrier `π` holds for a member's slot**: a slot waiting or pending at phase `n` handed in
`hand n s` until the phase completes, then holds `post n s` for its holder to take out; any other
holds nothing. -/
def BarProtocol.held (π : BarProtocol Blk Loc Cell Info) (o : Bar) :
    Option BarSlot → Nat → MProp Blk Loc Cell Info
  | some (.wait _ n), s => if n < o.phase then π.post n s else π.hand n s
  | some (.pend _ n), s => if n < o.phase then π.post n s else π.hand n s
  | _, _ => emp

/-- **What barrier `π` holds for completion right `c` of the open phase**: spent while the phase
is open (its entry gone, at `π.rIdx o.phase c`), the `give` its completion handed in, until the
phase completes; unspent, nothing. -/
def BarProtocol.heldR (π : BarProtocol Blk Loc Cell Info) (o : Bar) :
    Option BarSlot → Nat → MProp Blk Loc Cell Info
  | none, c => if o.phase < π.phases then π.give o.phase c else emp
  | some _, _ => emp

/-- **A right lent to a pending slot**: completion right `c` of the open phase, whose owner arrived
at the phase before without waiting and has not left it (its slot pending there, `BarSlot.pend`).
Such a right is not issued yet: its owner's holder is issued it at its test that finds
the phase before completed (`barGhost_step_test`), as a waiting owner is at its arrival, so that no
thread spends it before its phase opens. Until then the barrier counts it unspent and holds nothing
for it. -/
def BarProtocol.lent (π : BarProtocol Blk Loc Cell Info) (o : Bar) (sl : Nat → Option BarSlot)
    (c : Nat) : Bool :=
  match sl (π.owner c) with
  | some (.pend _ n) => n + 1 == o.phase
  | _ => false

/-- **What barrier `π` holds** at object `o` and slot states `sl`: what it holds for its members'
slots and for the rights of the open phase, nothing for a right lent to a pending slot
(`BarProtocol.lent`). -/
def BarProtocol.holds (π : BarProtocol Blk Loc Cell Info) (o : Bar) (sl : Nat → Option BarSlot) :
    MProp Blk Loc Cell Info :=
  sepAll (List.range π.slots) (fun s => π.held o (sl s) s) ∗
    sepAll (List.range π.rights)
      (fun c => if π.lent o sl c then emp else π.heldR o (sl (π.rIdx o.phase c)) c)

/-- **The resources barrier `b` holds**, over its slots and the completion rights of its open
phase. -/
def barHeld (bg : BarGhost Blk Loc Cell Info) (k : Cfg σ μ E C R)
    (b : Tid) : MProp Blk Loc Cell Info :=
  match bg.protocol b, k.bar? b with
  | some π, some o => π.holds o (bg.slot b)
  | _, _ => emp

/-- The resources every barrier holds. -/
def barsHeld (bg : BarGhost Blk Loc Cell Info) (k : Cfg σ μ E C R) : MProp Blk Loc Cell Info :=
  sepAll (k.bars.map Bar.id) (barHeld bg k)

/-- **A slot's state agrees with the barrier object**: an idle slot is at the current phase; a
waiting slot arrived at the current phase or at the one before, which completed; a pending slot
too; a slot gone means the phases are over. -/
def slotOk (π : BarProtocol Blk Loc Cell Info) (o : Bar) : Option BarSlot → Prop
  | some (.idle _ n) => n = o.phase ∧ n ≤ π.phases
  | some (.wait _ n) => n < π.phases ∧ (n = o.phase ∨ n + 1 = o.phase)
  | some (.pend _ n) => n < π.phases ∧ (n = o.phase ∨ n + 1 = o.phase)
  | none => π.phases ≤ o.phase

/-- **No observer right is lapped**: an observer right at a phase `e` before the last (its
protocol's observer rights carry a phase, `BarProtocol.obsAt`) has the barrier at `e` or `e + 1`,
and no member slot has arrived past `e` (each has at most `e + 1` arrivals): a member
arrives at `e + 1` only once every observer right is at `e + 1` or later (`BarProtocol.ObsGate`).
Provisional. -/
def BarProtocol.ObsLag (π : BarProtocol Blk Loc Cell Info) (o : Bar)
    (sl : Nat → Option BarSlot) : Prop :=
  ∀ c t e, c < π.observers → sl (π.oIdx c) = some (.idle t e) → e < π.phases →
    e ≤ o.phase ∧ o.phase ≤ e + 1 ∧ ∀ s sg, s < π.slots → sl s = some sg → sg.arrivals ≤ e + 1

/-- **The observer gate on a barrier's entries** (`BarProtocol.ObsGate` read on the ghost state): at
a phase after the first, every observer right at a phase before the last is at the open phase or
later. Provisional. -/
def BarProtocol.ObsGateAt (π : BarProtocol Blk Loc Cell Info) (o : Bar)
    (sl : Nat → Option BarSlot) : Prop :=
  0 < o.phase → ∀ c t e, c < π.observers → sl (π.oIdx c) = some (.idle t e) → e < π.phases →
    o.phase ≤ e

/-- **No observer right lapped, carried over** by a move that keeps the open phase, keeps the
observer rights at their phases, and raises no member slot's arrivals. Provisional. -/
theorem BarProtocol.ObsLag.frame {π : BarProtocol Blk Loc Cell Info} {o : Bar}
    {sl : Nat → Option BarSlot} {o' : Bar} {sl' : Nat → Option BarSlot} (h : π.ObsLag o sl)
    (hph : o'.phase = o.phase)
    (hobs : ∀ c t e, c < π.observers → sl' (π.oIdx c) = some (.idle t e) → e < π.phases →
      ∃ t', sl (π.oIdx c) = some (.idle t' e))
    (harr : ∀ s sg', s < π.slots → sl' s = some sg' →
      ∃ sg, sl s = some sg ∧ sg'.arrivals ≤ sg.arrivals) :
    π.ObsLag o' sl' := by
  intro c t e hc hs he
  obtain ⟨t', hs'⟩ := hobs c t e hc hs he
  obtain ⟨h1, h2, h3⟩ := h c t' e hc hs' he
  refine ⟨by omega, by omega, fun s sg hs₁ hsg => ?_⟩
  obtain ⟨sg₀, e₀, hle⟩ := harr s sg hs₁ hsg
  have := h3 s sg₀ hs₁ e₀; omega

/-- **No observer right lapped, carried over** by a move that changes one entry `s` within the
banks of rights, a member slot's arrivals not raised. Provisional. -/
theorem BarProtocol.ObsLag.upd {π : BarProtocol Blk Loc Cell Info} {o : Bar}
    {sl : Nat → Option BarSlot} {o' : Bar} {s : Nat} {v : Option BarSlot} (h : π.ObsLag o sl)
    (hph : o'.phase = o.phase) (hs : s < π.slots + 2 * π.rights)
    (hv : ∀ sg', v = some sg' → s < π.slots → ∃ sg, sl s = some sg ∧ sg'.arrivals ≤ sg.arrivals) :
    π.ObsLag o' (fun s' => if s' = s then v else sl s') := by
  refine h.frame hph (fun c t e _ hs' _ => ⟨t, ?_⟩) (fun s' sg' hs' hsg' => ?_)
  · have : π.oIdx c ≠ s := by unfold BarProtocol.oIdx; omega
    rwa [ite_eq_right this] at hs'
  · by_cases e : s' = s
    · subst e; rw [ite_eq_left rfl] at hsg'; exact hv sg' hsg' hs'
    · rw [ite_eq_right e] at hsg'; exact ⟨sg', hsg', Nat.le_refl _⟩

/-- **No observer right lapped at an arrival** at the open phase, past the observer gate
(`BarProtocol.ObsGateAt`): the arriving slot has one more arrival, at most one past every
observer right's phase. Provisional. -/
theorem BarProtocol.ObsLag.arrive {π : BarProtocol Blk Loc Cell Info} {o : Bar}
    {sl : Nat → Option BarSlot} {o' : Bar} {sl' : Nat → Option BarSlot} {s : Nat} {sg : BarSlot}
    (h : π.ObsLag o sl) (hgate : π.ObsGateAt o sl) (hph : o'.phase = o.phase)
    (hobs : ∀ c, sl' (π.oIdx c) = sl (π.oIdx c))
    (hlt : ∀ t, t < π.slots → sl' t = if t = s then some sg else sl t)
    (harr : sg.arrivals = o.phase + 1) : π.ObsLag o' sl' := by
  intro c t e hc hs' he
  rw [hobs] at hs'
  obtain ⟨h1, h2, h3⟩ := h c t e hc hs' he
  refine ⟨by omega, by omega, fun s' sg' hs₁ hsg' => ?_⟩
  rw [hlt s' hs₁] at hsg'
  by_cases e' : s' = s
  · rw [ite_eq_left e'] at hsg'; cases hsg'
    rw [harr]
    rcases Nat.eq_zero_or_pos o.phase with h0 | h0
    · omega
    · have := hgate h0 c t e hc hs' he; omega
  · rw [ite_eq_right e'] at hsg'; exact h3 s' sg' hs₁ hsg'

/-- **No observer right is lapped at a barrier whose over slots do not move**: its observer rights
carry no phase (`BarProtocol.obsPhased`). Provisional. -/
theorem BarProtocol.ObsLag.of_moves {π : BarProtocol Blk Loc Cell Info} {o : Bar}
    {sl : Nat → Option BarSlot} (hmv : π.moves = false)
    (hobs : ∀ c, c < π.observers → sl (π.oIdx c) = none ∨
      ∃ t m, sl (π.oIdx c) = some (.idle t (π.obsAt m))) : π.ObsLag o sl := by
  intro c t e hc hs he
  rcases hobs c hc with e0 | ⟨t', m, e0⟩ <;> rw [hs] at e0 <;> cases e0
  obtain ⟨hp, -⟩ := BarProtocol.obsAt_lt he
  rw [BarProtocol.obsPhased_iff, hmv] at hp; cases hp.2.1

/-- **No observer right is lapped at a protocol without the observer gate**: at the default of
`BarProtocol.obsGate`, `false`, each observer right that `BarOk.obs` gives is past every phase, or
gone. Provisional: the field `lag` of `BarOk` and `BarPre` it fills, and the field `obsGate` its
hypotheses read (CONTRIBUTING, "Stability tiers"); a protocol at the default meets `hg` by `rfl`. -/
theorem BarProtocol.lag_of_obs {π : BarProtocol Blk Loc Cell Info} {o : Bar}
    {sl : Nat → Option BarSlot}
    (hobs : ∀ c, c < π.observers → sl (π.oIdx c) = none ∨
      ∃ t m, sl (π.oIdx c) = some (.idle t (π.obsAt m)))
    (hg : π.obsGate = false := by rfl) : π.ObsLag o sl := by
  intro c t e hc hs he
  rcases hobs c hc with e0 | ⟨t', m, e0⟩ <;> rw [hs] at e0 <;> cases e0
  obtain ⟨hp, -⟩ := BarProtocol.obsAt_lt he
  rw [BarProtocol.obsPhased_iff, hg] at hp; cases hp.1

/-- **The observer gate on a barrier's entries holds at a protocol without the observer gate**: at
the default of `BarProtocol.obsGate`, `false`, no observer right that `BarOk.obs` gives is at a
phase. Provisional: the hypothesis `hgate` of `BarOk.arrive` and `BarOk.held_arrive` it fills, as
their default, and the field `obsGate` its hypotheses read (CONTRIBUTING, "Stability tiers"); a
protocol at the default meets `hg` by `rfl`. -/
theorem BarProtocol.gate_of_obs {π : BarProtocol Blk Loc Cell Info} {o : Bar}
    {sl : Nat → Option BarSlot}
    (hobs : ∀ c, c < π.observers → sl (π.oIdx c) = none ∨
      ∃ t m, sl (π.oIdx c) = some (.idle t (π.obsAt m)))
    (hg : π.obsGate = false := by rfl) : π.ObsGateAt o sl := by
  intro _ c t e hc hs he
  rcases hobs c hc with e0 | ⟨t', m, e0⟩ <;> rw [hs] at e0 <;> cases e0
  obtain ⟨hp, -⟩ := BarProtocol.obsAt_lt he
  rw [BarProtocol.obsPhased_iff, hg] at hp; cases hp.1

/-- **A slot's state within the protocol's phases**: an idle slot is at most at the last phase, a
waiting or pending slot arrived before it, and a slot gone means the phases are over. With the
counting
(`BarAcct`), it gives `slotOk` (`BarOk.slot`). -/
def slotIn (π : BarProtocol Blk Loc Cell Info) (o : Bar) : Option BarSlot → Prop
  | some (.idle _ n) => n ≤ π.phases
  | some (.wait _ n) => n < π.phases
  | some (.pend _ n) => n < π.phases
  | none => π.phases ≤ o.phase

/-- **The slots of barrier `b` as its counting sees them** (`BarAcct`): one entry for each slot
below `n` that has not gone. -/
def slotAccounts (b : Tid) (sl : Nat → Option BarSlot) (n : Nat) : List (Tid × Nat × Bool) :=
  (List.range n).filterMap fun s => (sl s).map (BarSlot.account b)

/-- **What the slots waiting at the current phase raised** the pending count by, with their
arrivals. -/
def BarProtocol.raised (π : BarProtocol Blk Loc Cell Info) (o : Bar) (sl : Nat → Option BarSlot) :
    Nat :=
  ((List.range π.slots).map fun s =>
    if BarSlot.waitAt o.phase (sl s) then π.up o.phase s else 0).sum

/-- **What the spent completion rights of the open phase lowered** the pending count by: a right
lent to a pending slot (`BarProtocol.lent`) is not spent. -/
def BarProtocol.spent (π : BarProtocol Blk Loc Cell Info) (o : Bar) (sl : Nat → Option BarSlot) :
    Nat :=
  ((List.range π.rights).map fun c =>
    if (sl (π.rIdx o.phase c)).isNone && decide (o.phase < π.phases) && !(π.lent o sl c) then
      π.down o.phase c
    else 0).sum

/-- **Barrier object `o` agrees with protocol `π` and slot states `sl`**: it expects the
protocol's slots, and counts them (`BarAcct`, the counting of
`Pool.Barrier.Uniform.Phase`): a slot held
is at the current phase, a slot waiting arrived at the current phase or at the one before, the
arrivals of the current phase are the slots waiting at it, the members gone are the slots gone,
and no arrival of the phase has named a count (`BarOk.need`). Provisional: the field `lag`, and the
field `obsGate` of `BarProtocol` as `obs` reads it (CONTRIBUTING, "Stability tiers"); at its
default, `false`, `obs` holds every observer right past every phase, which gives `lag`
(`BarProtocol.lag_of_obs`), and `BarOk` is stable.
Besides: each slot is within the protocol's phases, the keys of a strict barrier are the
protocol's, a member gone holds no slot, and the phase is full only when every slot has gone; each
completion right of the open phase (its bank, `BarProtocol.rIdx`) is unspent (idle at the phase) or
spent, all spent once the phases are over; each right of the next phase (the other bank) has been
issued, idle at the next phase to the holder of its owner, exactly when its owner waits at the
phase, before the last one (`BarProtocol.nextRight`; a pending owner is issued none, its rights
lent to it once the phase closes, `BarProtocol.lent`, with no entry until its test); the
pending count is what the slots waiting at the phase raised less what the spent rights lowered;
and each observer right (past the banks, `BarProtocol.oIdx`) is held idle at its entry
(`BarProtocol.obsAt`), or gone, none lapped (`BarProtocol.ObsLag`); the barrier was not freed (its
freer dropped its protocol, `BarGhost.free`); a member slot waiting at a phase does not poll it,
and one idle at a phase after the first that polled the phase before has seen that phase tested
(`Bar.tested`, `BarProtocol.polls`); and no member of a barrier whose over slots move has gone
(`BarProtocol.moves`). -/
structure BarOk (π : BarProtocol Blk Loc Cell Info) (o : Bar)
    (sl : Nat → Option BarSlot) : Prop where
  /-- the barrier expects the protocol's slots -/
  expected : o.expected = π.slots
  /-- the barrier is strict as the protocol says -/
  strict : o.strict = π.strict
  /-- no slot beyond the count, the two banks of completion rights and the observer rights -/
  out : ∀ s, π.slots + 2 * π.rights + π.observers ≤ s → sl s = none
  /-- **the counting**: the barrier agrees with its slots (`BarAcct`) -/
  account : BarAcct (slotAccounts o.id sl π.slots) o.id o
  /-- each slot is within the protocol's phases -/
  bound : ∀ s, s < π.slots → slotIn π o (sl s)
  /-- the arrivals at a strict barrier carry the phase's key -/
  keys : o.strict = true → ∀ e ∈ o.arrived, e.2.key = π.key o.phase
  /-- a member gone holds no slot and no completion right (an observer right may reach it through
  a phase that carries it) -/
  gone : ∀ t ∈ o.exited, ∀ s sg, s < π.slots + 2 * π.rights → sl s = some sg → sg.who ≠ t
  /-- the phase is full only once every slot has gone -/
  full : o.full = true → ∀ s, s < π.slots → sl s = none
  /-- no member has gone after arriving in the phase (`Bar.late`): every arrival waits -/
  late : o.late = 0
  /-- a completion right of the open phase is spent (none) or unspent, held idle at the phase -/
  rights : ∀ c, c < π.rights → sl (π.rIdx o.phase c) = none ∨
    ∃ t, sl (π.rIdx o.phase c) = some (.idle t o.phase)
  /-- a completion right of the next phase has been issued exactly when its owner waits at the
  phase, before the last one, idle at the next phase, to the owner's holder -/
  next : ∀ c, c < π.rights → sl (π.rIdx (o.phase + 1) c) = π.nextRight o (sl (π.owner c))
  /-- once the phases are over, every completion right is spent -/
  rights_over : π.phases ≤ o.phase → ∀ c, c < π.rights → sl (π.rIdx o.phase c) = none
  /-- **the pending count**: what the slots waiting at the phase raised, less what the spent
  completion rights lowered (`BarProtocol.raised`, `BarProtocol.spent`) -/
  tx : o.tx = (π.raised o sl : Int) - π.spent o sl
  /-- a right lent to a pending slot has no entry: it is issued at its owner's test -/
  lent_none : ∀ c, c < π.rights → π.lent o sl c = true → sl (π.rIdx o.phase c) = none
  /-- Provisional: the field `obsGate` of `BarProtocol`, which places the entry
  (`BarProtocol.obsAt`), past every phase at its default, `false` (CONTRIBUTING, "Stability
  tiers"); an observer right is gone (none) or held, idle at its entry: at the phase its holder
  tests next, or past every phase -/
  obs : ∀ c, c < π.observers → sl (π.oIdx c) = none ∨
    ∃ t m, sl (π.oIdx c) = some (.idle t (π.obsAt m))
  /-- the barrier was not freed (`Bar.freed`): a free drops the barrier's protocol -/
  unfreed : o.freed = false
  /-- a member slot waiting at a phase does not poll it (`BarProtocol.polls`): its member leaves the
  phase by its wait -/
  polls_wait : ∀ s t n, s < π.slots → sl s = some (.wait t n) → π.polls n s = false
  /-- **a slot that polled the phase before has seen it tested**: at a phase after the first, a
  member slot idle at it that polled the phase before (`BarProtocol.polls`) left that phase by a
  test, which the barrier keeps (`Bar.tested`) until the current phase completes -/
  polled : ∀ s t, s < π.slots → 0 < o.phase → π.polls (o.phase - 1) s = true →
    sl s = some (.idle t o.phase) → o.tested = true
  /-- **no member of a barrier whose over slots move has gone** (`BarProtocol.moves`): a drop asks
  `moves = false`, so a meeting that carries such a slot never brings it to a member gone -/
  moves : π.moves = true → o.exited = []
  /-- Provisional: no observer right is lapped (`BarProtocol.ObsLag`); at the default of
  `BarProtocol.obsGate`, `BarProtocol.lag_of_obs` gives it from `obs` -/
  lag : π.ObsLag o sl

/-- **A barrier that agrees with its slots before it settles** (`Bar.settle`): every field of
`BarOk` but `full`, which holds only once a complete phase has closed. Provisional: the field `lag`,
and the field `obsGate` of `BarProtocol` as `obs` reads it, as in `BarOk` (CONTRIBUTING, "Stability
tiers"). A move records its operation into such a barrier, and settling it gives the agreement
(`BarPre.settle`). -/
structure BarPre (π : BarProtocol Blk Loc Cell Info) (o : Bar)
    (sl : Nat → Option BarSlot) : Prop where
  /-- the barrier expects the protocol's slots -/
  expected : o.expected = π.slots
  /-- the barrier is strict as the protocol says -/
  strict : o.strict = π.strict
  /-- no slot beyond the count, the two banks of completion rights and the observer rights -/
  out : ∀ s, π.slots + 2 * π.rights + π.observers ≤ s → sl s = none
  /-- the counting: the barrier agrees with its slots (`BarAcct`) -/
  account : BarAcct (slotAccounts o.id sl π.slots) o.id o
  /-- each slot is within the protocol's phases -/
  bound : ∀ s, s < π.slots → slotIn π o (sl s)
  /-- the arrivals at a strict barrier carry the phase's key -/
  keys : o.strict = true → ∀ e ∈ o.arrived, e.2.key = π.key o.phase
  /-- a member gone holds no slot and no completion right (an observer right may reach it through
  a phase that carries it) -/
  gone : ∀ t ∈ o.exited, ∀ s sg, s < π.slots + 2 * π.rights → sl s = some sg → sg.who ≠ t
  /-- no member has gone after arriving in the phase -/
  late : o.late = 0
  /-- a completion right of the open phase is spent (none) or unspent, held idle at the phase -/
  rights : ∀ c, c < π.rights → sl (π.rIdx o.phase c) = none ∨
    ∃ t, sl (π.rIdx o.phase c) = some (.idle t o.phase)
  /-- a completion right of the next phase has been issued exactly when its owner waits at the
  phase, before the last one -/
  next : ∀ c, c < π.rights → sl (π.rIdx (o.phase + 1) c) = π.nextRight o (sl (π.owner c))
  /-- once the phases are over, every completion right is spent -/
  rights_over : π.phases ≤ o.phase → ∀ c, c < π.rights → sl (π.rIdx o.phase c) = none
  /-- the pending count: what the slots waiting at the phase raised, less what the spent rights
  lowered -/
  tx : o.tx = (π.raised o sl : Int) - π.spent o sl
  /-- a right lent to a pending slot has no entry -/
  lent_none : ∀ c, c < π.rights → π.lent o sl c = true → sl (π.rIdx o.phase c) = none
  /-- Provisional: the field `obsGate` of `BarProtocol`, which places the entry, past every phase at
  its default, `false`, as in `BarOk`; an observer right is gone or held, idle at its entry -/
  obs : ∀ c, c < π.observers → sl (π.oIdx c) = none ∨
    ∃ t m, sl (π.oIdx c) = some (.idle t (π.obsAt m))
  /-- the barrier was not freed -/
  unfreed : o.freed = false
  /-- a member slot waiting at a phase does not poll it -/
  polls_wait : ∀ s t n, s < π.slots → sl s = some (.wait t n) → π.polls n s = false
  /-- a member slot idle at a phase after the first that polled the phase before has seen it
  tested -/
  polled : ∀ s t, s < π.slots → 0 < o.phase → π.polls (o.phase - 1) s = true →
    sl s = some (.idle t o.phase) → o.tested = true
  /-- no member of a barrier whose over slots move has gone -/
  moves : π.moves = true → o.exited = []
  /-- Provisional: no observer right is lapped; at the default of `BarProtocol.obsGate`,
  `BarProtocol.lag_of_obs` gives it from `obs` -/
  lag : π.ObsLag o sl

/-- **The barriers agree with the ghost state.** Provisional: the parameter `jn` (CONTRIBUTING,
"Stability tiers"); `BarsOk` at the default is stable. Each barrier with a protocol exists and
agrees with it (`BarOk`); barrier ids are distinct, each the id of a creation (so the next
creation's id is fresh); a slot's holder exists, and is not a member gone; a thread waits for a
phase exactly when its slot of that barrier waits at it, as its only waiting slot, and with the
level rule; a holder of a slot whose phases are not over is neither finished nor waiting for a join,
except one `jn` admits (a relation between the holder and the thread it waits to join; none by
default). A slot pending at phase `n` counts in the last two as a slot idle at phase `n + 1`. -/
structure BarsOk (bg : BarGhost Blk Loc Cell Info) (k : Cfg σ μ E C R)
    (jn : Tid → Tid → Prop := fun _ _ => False) : Prop where
  /-- a barrier with a protocol exists and agrees with it -/
  object : ∀ b π, bg.protocol b = some π → ∃ o, k.bar? b = some o ∧ BarOk π o (bg.slot b)
  /-- a slot belongs to a barrier with a protocol -/
  slot_protocol : ∀ b s sg, bg.slot b s = some sg → (bg.protocol b).isSome
  /-- barrier ids are distinct -/
  nodup : (k.bars.map Bar.id).Nodup
  /-- each barrier's id is that of a creation already counted -/
  made : ∀ o ∈ k.bars, ∃ t j, j < k.kidsOf t ∧ o.id = t.child j
  /-- a slot's holder exists -/
  has : ∀ b s sg, bg.slot b s = some sg → k.has sg.who = true
  /-- a member gone exists -/
  exited_exist : ∀ b o, k.bar? b = some o → ∀ t ∈ o.exited, k.has t = true
  /-- a thread waiting for a phase holds a slot waiting at it -/
  waits : ∀ t b n, k.barWait t = some (b, n) → ∃ s, bg.slot b s = some (.wait t n)
  /-- a waiting slot's holder waits for its phase -/
  slot_waits : ∀ b s t n, bg.slot b s = some (.wait t n) → k.barWait t = some (b, n)
  /-- a thread has at most one waiting slot -/
  one : ∀ b s t n b' s' n', bg.slot b s = some (.wait t n) → bg.slot b' s' = some (.wait t n') →
    b' = b ∧ s' = s
  /-- the level rule of a waiting slot's holder: its other slots whose phases are not over are of
  a higher level at their next phase than the phase it waits at -/
  level : ∀ b s t n π b' s' n' π', bg.slot b s = some (.wait t n) → bg.protocol b = some π →
    bg.slot b' s' = some (.idle t n') → bg.protocol b' = some π' → n' < π'.phases →
        π.level n < π'.level n'
  /-- a holder of a slot whose phases are not over is neither finished nor waiting for a join,
  except one `jn` admits; it may wait at a rendezvous (excluded beside, at the barriers' component,
  by `Cfg.NoMeetWait`) -/
  active : ∀ b s t n π, bg.protocol b = some π → bg.slot b s = some (.idle t n) → n < π.phases →
    ∃ th, k.get t = some th ∧ (∀ r, th.status ≠ .done r) ∧
      ∀ u f, th.status = .blocked (.join u f) → jn t u
  /-- Provisional: a holder of a slot pending at a phase before the last (whose next phase is not
  over) is neither finished nor waiting for a join, except one `jn` admits -/
  active_pend : ∀ b s t n π, bg.protocol b = some π → bg.slot b s = some (.pend t n) →
    n + 1 < π.phases →
    ∃ th, k.get t = some th ∧ (∀ r, th.status ≠ .done r) ∧
      ∀ u f, th.status = .blocked (.join u f) → jn t u
  /-- Provisional: the level rule of a waiting slot's holder at its pending slots: one pending at
  phase `n'` before the last is of a higher level at its next phase, `n' + 1`, than the phase it
  waits at -/
  level_pend : ∀ b s t n π b' s' n' π', bg.slot b s = some (.wait t n) → bg.protocol b = some π →
    bg.slot b' s' = some (.pend t n') → bg.protocol b' = some π' → n' + 1 < π'.phases →
        π.level n < π'.level (n' + 1)

/-- **The ghost state after slot `s` of barrier `b` handed in `W` at its arrival at phase `n`**:
the entries of `W` leave their holder (none, held by no thread), in transit through that phase,
and the barrier records what the slot handed in. Provisional. -/
def BarGhost.handIn (bg : BarGhost Blk Loc Cell Info) (b : Tid) (n s : Nat)
    (W : BarView Blk Loc Cell Info) : BarGhost Blk Loc Cell Info :=
  { bg with
    slot := fun b' s' => if (W b' s').isSome then none else bg.slot b' s'
    transit := fun b' s' => if (W b' s').isSome then some (b, n) else bg.transit b' s'
    carried := fun b₀ n₀ s₀ => if b₀ = b ∧ n₀ = n ∧ s₀ = s then W else bg.carried b₀ n₀ s₀ }

/-- **The ghost state after thread `t` took out its share `G`**: each entry held by `t`, idle at
its entry (an observer right's, past every phase), no longer in transit. Provisional. -/
def BarGhost.takeOut (bg : BarGhost Blk Loc Cell Info) (t : Tid) (G : BarView Blk Loc Cell Info) :
    BarGhost Blk Loc Cell Info :=
  { bg with
    slot := fun b' s' => match G b' s' with
      | some y => some (.idle t y.2)
      | none => bg.slot b' s'
    transit := fun b' s' => if (G b' s').isSome then none else bg.transit b' s' }

/-- Every entry of `W` is in transit through phase `n` of barrier `b`. -/
def BarGhost.Live (bg : BarGhost Blk Loc Cell Info) (b : Tid) (n : Nat)
    (W : BarView Blk Loc Cell Info) : Prop :=
  ∀ b' s' y, W b' s' = some y → bg.transit b' s' = some (b, n)

/-- **What barrier phases carry agrees with the ghost state**, for the share-out `cy`: an entry in
transit is an observer right of a barrier with a protocol, which no thread holds; what a slot
handed in is observer rights of other barriers, at their entry, each barrier with the protocol
recorded or freed (no protocol any more, its object still there, `BarGhost.free`); at a barrier's
open phase, what
each slot that arrived handed in is as `carryIn` allows, and in transit through the phase; at the
phase before, what every slot handed in is as `carryIn` allows, and the share of each slot that
has not left the phase yet (`BarCarry.share`) is in transit through it. -/
structure CarryOk (cy : BarCarry Blk Loc Cell Info) (bg : BarGhost Blk Loc Cell Info)
    (k : Cfg σ μ E C R) : Prop where
  /-- an entry in transit is an observer right of a barrier with a protocol, held by no thread -/
  transit : ∀ b' s' b n, bg.transit b' s' = some (b, n) → bg.slot b' s' = none ∧
    ∃ π' : BarProtocol Blk Loc Cell Info, bg.protocol b' = some π' ∧
      π'.slots + 2 * π'.rights ≤ s' ∧ s' < π'.slots + 2 * π'.rights + π'.observers
  /-- what a slot handed in is observer rights of other barriers, at their entry, each with the
  protocol recorded, or freed: no protocol any more, its object still there (so that no creation
  takes its id) -/
  vals : ∀ b n s b' s' (π' : BarProtocol Blk Loc Cell Info) e,
    bg.carried b n s b' s' = some (π', e) → b' ≠ b ∧
      (bg.protocol b' = some π' ∨ bg.protocol b' = none ∧ (k.bar? b').isSome) ∧
      e = π'.phases + 1
  /-- at the open phase, what each slot that arrived handed in is in transit through it -/
  cur : ∀ b π o s, bg.protocol b = some π → k.bar? b = some o → s < π.slots →
    BarSlot.waitAt o.phase (bg.slot b s) = true →
    cy.carryIn π o.phase s (bg.carried b o.phase s) ∧ bg.Live b o.phase (bg.carried b o.phase s)
  /-- at the phase before, every slot handed in as allowed, and the share of each slot that has
  not left it yet is in transit through it -/
  prev : ∀ b π o n, bg.protocol b = some π → k.bar? b = some o → n + 1 = o.phase →
    n < π.phases → (∀ s, s < π.slots → cy.carryIn π n s (bg.carried b n s)) ∧
    ∀ sl, sl < π.slots → BarSlot.waitAt n (bg.slot b sl) = true →
      bg.Live b n (cy.share π n (bg.carried b n) sl)

variable {p : Prog σ μ ε E C R M} {jn : Tid → Tid → Prop}

/-! ## The ghost updates and the views after them -/

namespace BarView

variable {Blk Loc Cell Info : Type}

theorem set_same {V : BarView Blk Loc Cell Info} {b : Tid} {s : Nat}
    {v : Option (BarProtocol Blk Loc Cell Info × Nat)} (h : V b s = v) : V.set b s v = V := by
  funext b' s'; unfold set; split
  · rename_i hb; obtain ⟨rfl, rfl⟩ := hb; exact h.symm
  · rfl

end BarView

namespace BarGhost

variable {Blk Loc Cell Info : Type}

theorem view_of {bg : BarGhost Blk Loc Cell Info} {t b : Tid} {s : Nat}
    {π : BarProtocol Blk Loc Cell Info} {sg : BarSlot} (hb : bg.protocol b = some π)
    (hs : bg.slot b s = some sg) :
    bg.view t b s = if sg.who = t then some (π, sg.entry π) else none := by
  simp [view, hb, hs]

theorem view_none {bg : BarGhost Blk Loc Cell Info} {t b : Tid} {s : Nat}
    (hs : bg.slot b s = none) : bg.view t b s = none := by
  unfold view; rw [hs]; cases bg.protocol b <;> rfl

theorem view_eq_some {bg : BarGhost Blk Loc Cell Info} {t b : Tid} {s : Nat}
    {π : BarProtocol Blk Loc Cell Info} {n : Nat} (h : bg.view t b s = some (π, n)) :
    bg.protocol b = some π ∧ ∃ sg, bg.slot b s = some sg ∧ sg.who = t ∧ sg.entry π = n := by
  cases hs : bg.slot b s with
  | none => rw [view_none hs] at h; cases h
  | some sg =>
    cases hb : bg.protocol b with
    | none => unfold view at h; rw [hb] at h; cases h
    | some π' =>
      rw [view_of hb hs] at h
      split at h
      · cases h; exact ⟨rfl, sg, rfl, by assumption, rfl⟩
      · cases h

/-- `bg` with slot `s` of barrier `b` set to `v`. -/
def setSlot (bg : BarGhost Blk Loc Cell Info) (b : Tid) (s : Nat) (v : Option BarSlot) :
    BarGhost Blk Loc Cell Info :=
  { bg with slot := fun b' s' => if b' = b ∧ s' = s then v else bg.slot b' s' }

/-- **The views after one slot's update**: entry `(b, s)` is the new slot's, seen by its holder. -/
theorem setSlot_view (bg : BarGhost Blk Loc Cell Info) {b : Tid} {s : Nat}
    {π : BarProtocol Blk Loc Cell Info} (hb : bg.protocol b = some π) (v : Option BarSlot)
        (t : Tid) :
    (bg.setSlot b s v).view t =
      (bg.view t).set b s
          (v.bind fun sg => if sg.who = t then some (π, sg.entry π) else none) := by
  funext b' s'
  by_cases h : b' = b ∧ s' = s
  · obtain ⟨rfl, rfl⟩ := h
    cases v with
    | none => simp [view, setSlot, BarView.set, hb]
    | some sg => simp [view, setSlot, BarView.set, hb]
  · simp only [view, setSlot, BarView.set, h, ite_false]

/-- Provisional: `bg` with the entries `X` of barrier `b` issued to thread `t`, idle at phase `m`:
the rights an arrival issues (`BarProtocol.issues`). -/
def issue (bg : BarGhost Blk Loc Cell Info) (b : Tid) (X : Nat → Bool) (t : Tid) (m : Nat) :
    BarGhost Blk Loc Cell Info :=
  { bg with slot := fun b' s' => if b' = b ∧ X s' = true then some (.idle t m) else bg.slot b' s' }

/-- Provisional: issuing no entry changes nothing. -/
@[simp] theorem issue_false (bg : BarGhost Blk Loc Cell Info) (b : Tid) (t : Tid) (m : Nat) :
    bg.issue b (fun _ => false) t m = bg := by
  cases bg; simp [issue]

/-- Provisional: setting a slot of barrier `b` leaves another barrier's slots. -/
theorem setSlot_slot_ne (bg : BarGhost Blk Loc Cell Info) {b b' : Tid} {s : Nat}
    {v : Option BarSlot} (h : b' ≠ b) : (bg.setSlot b s v).slot b' = bg.slot b' := by
  funext s'; simp [setSlot, h]

/-- Provisional: issuing entries of barrier `b` leaves another barrier's slots. -/
theorem issue_slot_ne (bg : BarGhost Blk Loc Cell Info) {b b' : Tid} {X : Nat → Bool} {t : Tid}
    {m : Nat} (h : b' ≠ b) : (bg.issue b X t m).slot b' = bg.slot b' := by
  funext s'; simp [issue, h]

/-- **Another thread's view after entries without a state are issued to `t`** is unchanged.
Provisional. -/
theorem issue_view_other {bg : BarGhost Blk Loc Cell Info} {b : Tid} {X : Nat → Bool} {t : Tid}
    {m : Nat} (hX : ∀ s, X s = true → bg.slot b s = none) {j : Tid} (hj : j ≠ t) :
    (bg.issue b X t m).view j = bg.view j := by
  funext b' s'
  by_cases e : b' = b ∧ X s' = true
  · obtain ⟨rfl, e'⟩ := e
    rw [view_none (hX s' e')]
    cases hp : bg.protocol b' <;> simp [view, issue, e', hp, BarSlot.who, Ne.symm hj]
  · simp [view, issue, e]

/-- The ghost state after thread `t` created barrier `b` of protocol `π`: it holds every slot, at
phase `0`, every completion right of phase `0` and every observer right
(`BarProtocol.startSlots`). -/
def create (bg : BarGhost Blk Loc Cell Info) (b : Tid) (π : BarProtocol Blk Loc Cell Info)
    (t : Tid) : BarGhost Blk Loc Cell Info :=
  { bg with protocol := fun b' => if b' = b then some π else bg.protocol b',
            slot := fun b' s => if b' = b then π.startSlots t s else bg.slot b' s }

/-- The views after a creation: the creator's gains every entry of the new barrier
(`BarView.add`), the others' stay. -/
theorem create_view (bg : BarGhost Blk Loc Cell Info) {b : Tid} {π : BarProtocol Blk Loc Cell Info}
    {t : Tid} (hb : bg.protocol b = none) (t' : Tid) :
    (bg.create b π t).view t' = if t' = t then (bg.view t').add b π else bg.view t' := by
  funext b' s
  by_cases hbb : b' = b
  · subst hbb
    have hv : bg.view t' b' s = none := by unfold view; rw [hb]
    by_cases ht : t' = t
    · subst ht
      simp only [view, create, BarView.add, ite_true]
      unfold BarProtocol.startSlots
      by_cases hs : s < π.slots + π.rights
      · simp [hs, BarSlot.who, BarSlot.entry]
      · by_cases ho : s - (π.slots + 2 * π.rights) < π.observers ∧ π.slots + 2 * π.rights ≤ s
        · rw [ite_eq_right hs, ite_eq_left ho, ite_eq_right hs, ite_eq_left ho]
          simp [BarSlot.who, BarSlot.entry]
        · rw [ite_eq_right hs, ite_eq_right ho, ite_eq_right hs, ite_eq_right ho]
    · have hw : ∀ sg, π.startSlots t s = some sg → sg.who = t := by
        intro sg h; unfold BarProtocol.startSlots at h; split at h
        · cases h; rfl
        · split at h
          · cases h; rfl
          · cases h
      rw [ite_eq_right ht, hv]
      simp only [view, create, ite_true]
      cases e : π.startSlots t s with
      | none => rfl
      | some sg => simp [hw sg e, Ne.symm ht]
  · by_cases ht : t' = t
    · simp [view, create, BarView.add, hbb, ht]
    · simp [view, create, hbb, ht]

/-- **The ghost state after barrier `b` is freed** (`BarReq.free`): `b` has no protocol and no
slot any more; what is in transit and what phases recorded stay. Provisional. -/
def free (bg : BarGhost Blk Loc Cell Info) (b : Tid) : BarGhost Blk Loc Cell Info :=
  { bg with protocol := fun b' => if b' = b then none else bg.protocol b',
            slot := fun b' s => if b' = b then none else bg.slot b' s }

/-- Provisional: the views after a free: each loses its entries of `b` (`BarView.clear`), the others
stay. -/
theorem free_view (bg : BarGhost Blk Loc Cell Info) (b t : Tid) :
    (bg.free b).view t = (bg.view t).clear b := by
  funext b' s
  by_cases e : b' = b
  · subst e; simp [view, free, BarView.clear]
  · simp [view, free, BarView.clear, e]

/-- The ghost state after a spawn passed the child `n` the slots `W` names. -/
def give (bg : BarGhost Blk Loc Cell Info) (n : Tid) (W : BarView Blk Loc Cell Info) :
    BarGhost Blk Loc Cell Info :=
  { bg with slot := fun b s => if (W b s).isSome then (bg.slot b s).map (BarSlot.give n)
    else bg.slot b s }

@[simp] theorem give_empty (bg : BarGhost Blk Loc Cell Info) (n : Tid) :
    bg.give n BarView.empty = bg := by
  cases bg; simp [give, BarView.empty]

section Give

variable {bg : BarGhost Blk Loc Cell Info} {i n : Tid} {W : BarView Blk Loc Cell Info}

theorem give_slot_of_some (hW : W.Sub (bg.view i)) {b : Tid} {s : Nat} {y} (hy : W b s = some y) :
    ∃ π sg, bg.protocol b = some π ∧ bg.slot b s = some sg ∧ sg.who = i ∧ y = (π, sg.entry π) ∧
      (bg.give n W).slot b s = some (sg.give n) := by
  obtain ⟨hb, sg, hs, hw, hph⟩ := view_eq_some (hW b s y hy)
  exact ⟨_, sg, hb, hs, hw, by rw [hph], by simp [give, hy, hs]⟩

theorem give_slot_of_none {b : Tid} {s : Nat} (hy : W b s = none) :
    (bg.give n W).slot b s = bg.slot b s := by
  simp [give, hy]

theorem give_view_parent (hW : W.Sub (bg.view i)) (hin : i ≠ n) :
    (bg.give n W).view i = (bg.view i).without W := by
  funext b s
  cases hy : W b s with
  | some y =>
    obtain ⟨π, sg, hb, -, -, -, hs'⟩ := give_slot_of_some (n := n) hW hy
    simp [BarView.without, hy, view_of (bg := bg.give n W) hb hs', Ne.symm hin]
  | none => simp [BarView.without, hy, view, give]

theorem give_view_child (hW : W.Sub (bg.view i))
    (hn : ∀ b s sg, bg.slot b s = some sg → sg.who ≠ n) :
    (bg.give n W).view n = W := by
  funext b s
  cases hy : W b s with
  | some y =>
    obtain ⟨π, sg, hb, -, -, rfl, hs'⟩ := give_slot_of_some (n := n) hW hy
    simp [view_of (bg := bg.give n W) hb hs']
  | none =>
    rw [show (bg.give n W).view n b s = bg.view n b s by simp [view, give, hy]]
    cases hs : bg.slot b s with
    | none => exact view_none hs
    | some sg =>
      unfold view; rw [hs]
      cases bg.protocol b with
      | none => rfl
      | some π => simp [hn b s sg hs]

theorem give_view_other (hW : W.Sub (bg.view i)) {j : Tid} (hji : j ≠ i) (hjn : j ≠ n) :
    (bg.give n W).view j = bg.view j := by
  funext b s
  cases hy : W b s with
  | some y =>
    obtain ⟨π, sg, hb, hs, hw, -, hs'⟩ := give_slot_of_some (n := n) hW hy
    rw [view_of (bg := bg.give n W) hb hs', view_of hb hs]
    simp [hw, Ne.symm hji, Ne.symm hjn]
  | none => simp [view, give, hy]

end Give

/-! ### The views across a meeting's moves -/

section MeetViews

variable {bg : BarGhost Blk Loc Cell Info}

/-- Provisional: an entry one thread holds is in no other thread's view. -/
theorem view_other {t u b : Tid} {s : Nat} {y : BarProtocol Blk Loc Cell Info × Nat}
    (h : bg.view t b s = some y) (hu : u ≠ t) : bg.view u b s = none := by
  obtain ⟨hb, sg, hs, hw, -⟩ := view_eq_some h
  rw [view_of hb hs]; simp [hw, Ne.symm hu]

/-- Provisional: a hand-in at a meeting changes no thread's whole view. -/
@[simp] theorem mhandIn_view (r : Tid) (j : Nat) (t : Tid) (W : BarView Blk Loc Cell Info) :
    (bg.mhandIn r j t W).view = bg.view := rfl

/-- Provisional: a hand-in at a meeting changes no entry. -/
@[simp] theorem mhandIn_slot (r : Tid) (j : Nat) (t : Tid) (W : BarView Blk Loc Cell Info) :
    (bg.mhandIn r j t W).slot = bg.slot := rfl

/-- **The view of the thread that handed in `W` at a meeting**: without `W`. Provisional. -/
theorem mhandIn_mview_self {r : Tid} {j : Nat} {t : Tid} {W : BarView Blk Loc Cell Info} :
    (bg.mhandIn r j t W).mview t = (bg.mview t).without W := by
  funext b s
  show (if ((if (W b s).isSome then some (r, j) else bg.mtransit b s)).isSome then none
      else bg.view t b s) =
    if (W b s).isSome then none else (if (bg.mtransit b s).isSome then none else bg.view t b s)
  cases W b s <;> simp

/-- **Another thread's view after a hand-in at a meeting** is unchanged: the entries handed in were
the hander's. Provisional. -/
theorem mhandIn_mview_other {r : Tid} {j : Nat} {t u : Tid} {W : BarView Blk Loc Cell Info}
    (hW : W.Sub (bg.mview t)) (hu : u ≠ t) : (bg.mhandIn r j t W).mview u = bg.mview u := by
  funext b s
  show (if ((if (W b s).isSome then some (r, j) else bg.mtransit b s)).isSome then none
      else bg.view u b s) = if (bg.mtransit b s).isSome then none else bg.view u b s
  cases hy : W b s with
  | none => simp
  | some y =>
    have hv := hW b s y hy
    unfold mview at hv; split at hv
    · cases hv
    · rename_i hm
      simp [hm, view_other hv hu]

/-- Provisional: a share-out changes no entry in transit. -/
@[simp] theorem reassign_mtransit (L : List Tid) (G : Tid → BarView Blk Loc Cell Info) :
    (bg.reassign L G).mtransit = bg.mtransit := rfl

/-- **A share-out of entries in transit changes no view.** Provisional. -/
theorem reassign_mview {L : List Tid} {G : Tid → BarView Blk Loc Cell Info}
    (hT : ∀ u ∈ L, ∀ b s y, G u b s = some y → (bg.mtransit b s).isSome) (t : Tid) :
    (bg.reassign L G).mview t = bg.mview t := by
  funext b s
  unfold mview
  rw [reassign_mtransit]
  split
  · rfl
  · rename_i hm
    have hn : ∀ u ∈ L, G u b s = none := fun u hu => by
      cases hy : G u b s with
      | none => rfl
      | some y => exact absurd (hT u hu b s y hy) hm
    unfold view
    rw [show (bg.reassign L G).slot b s = bg.slot b s from by
      unfold reassign; dsimp only
      cases e : L.find? (fun u => (G u b s).isSome) with
      | none => rfl
      | some u =>
        have := (List.find?_eq_some_iff_append.1 e).1
        rw [hn u (List.mem_of_find?_eq_some e)] at this; cases this]
    rfl

/-- Provisional: a leave of a meeting changes no entry. -/
@[simp] theorem mreveal_slot (r : Tid) (j : Nat) (t : Tid) :
    (bg.mreveal r j t).slot = bg.slot := rfl

/-- Provisional: a leave of a meeting changes no thread's whole view. -/
@[simp] theorem mreveal_view (r : Tid) (j : Nat) (t : Tid) :
    (bg.mreveal r j t).view = bg.view := rfl

/-- **The view of a thread that leaves a meeting**: with its share (`mheld`). Provisional. -/
theorem mreveal_mview_self {r : Tid} {j : Nat} {t : Tid} :
    (bg.mreveal r j t).mview t = (bg.mview t).union (bg.mheld r j t) := by
  funext b s
  show (if ((if (bg.mheld r j t b s).isSome then none else bg.mtransit b s)).isSome then none
      else bg.view t b s) = BarView.union (bg.mview t) (bg.mheld r j t) b s
  unfold BarView.union mview mheld
  by_cases hm : bg.mtransit b s = some (r, j)
  · obtain hv | ⟨y, hv⟩ : bg.view t b s = none ∨ ∃ y, bg.view t b s = some y := by
      cases bg.view t b s <;> simp
    · simp [hm, hv]
    · simp [hm, hv]
  · rw [ite_eq_right_iff.2 (fun h => absurd h hm)]
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
    generalize (if (bg.mtransit b s).isSome = true then none else bg.view t b s) = z
    cases z <;> rfl

/-- **Another thread's view after a leave of a meeting** is unchanged: the share was the leaver's.
Provisional. -/
theorem mreveal_mview_other {r : Tid} {j : Nat} {t u : Tid} (hu : u ≠ t) :
    (bg.mreveal r j t).mview u = bg.mview u := by
  funext b s
  show (if ((if (bg.mheld r j t b s).isSome then none else bg.mtransit b s)).isSome then none
      else bg.view u b s) = if (bg.mtransit b s).isSome then none else bg.view u b s
  unfold mheld
  by_cases hm : bg.mtransit b s = some (r, j)
  · obtain hv | ⟨y, hv⟩ : bg.view t b s = none ∨ ∃ y, bg.view t b s = some y := by
      cases bg.view t b s <;> simp
    · simp [hm, hv]
    · simp [hm, hv, view_other hv hu]
  · simp [hm]

end MeetViews

end BarGhost

/-! ## Separating conjunctions over lists -/

section SepLemmas

variable {Blk Loc Cell Info : Type}

theorem sepAll_emp {α : Type} (l : List α) :
    sepAll l (fun _ => (emp : MProp Blk Loc Cell Info)) = emp := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [sepAll, ih, emp_sep]

end SepLemmas

/-! ## Counting slots -/

section Count

theorem countP_eq_of {l : List Nat} {f g : Nat → Bool} (h : ∀ t ∈ l, f t = g t) :
    l.countP f = l.countP g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.countP_cons, h a (List.mem_cons_self ..),
      ih fun t ht => h t (List.mem_cons_of_mem _ ht)]

theorem exists_of_countP {l : List Nat} {f g : Nat → Bool}
    (h : l.countP f + l.countP g < l.length) : ∃ t ∈ l, f t = false ∧ g t = false := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.countP_cons, List.length_cons] at h
    cases hfa : f a <;> cases hga : g a
    · exact ⟨a, List.mem_cons_self .., hfa, hga⟩
    all_goals
      simp only [hfa, hga] at h
      obtain ⟨t, ht, h1, h2⟩ := ih (by simp at h; omega)
      exact ⟨t, List.mem_cons_of_mem _ ht, h1, h2⟩

variable {b : Tid} {sl sl' : Nat → Option BarSlot} {n : Nat}

theorem slotAccounts_succ (b : Tid) (sl : Nat → Option BarSlot) (n : Nat) :
    slotAccounts b sl (n + 1) = slotAccounts b sl n ++ ((sl n).map (BarSlot.account b)).toList := by
  simp only [slotAccounts, List.range_succ, List.filterMap_append, List.filterMap_cons,
    List.filterMap_nil]
  cases sl n <;> simp

/-- The counting sees the slots below the count, without their holders. -/
theorem slotAccounts_congr
    (h : ∀ s, s < n → (sl' s).map (BarSlot.account b) = (sl s).map (BarSlot.account b)) :
    slotAccounts b sl' n = slotAccounts b sl n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [slotAccounts_succ, slotAccounts_succ, ih fun s hs => h s (by omega),
      h n (by omega)]

theorem mem_slotAccounts {s : Nat} {sg : BarSlot} (hs : s < n) (h : sl s = some sg) :
    sg.account b ∈ slotAccounts b sl n :=
  List.mem_filterMap.2 ⟨s, List.mem_range.2 hs, by rw [h]; rfl⟩

/-- **No entry of the barrier counted**: every slot has gone. -/
theorem slotAccounts_gone (h : ∀ x ∈ slotAccounts b sl n, x.1 ≠ b) : ∀ s, s < n → sl s = none := by
  intro s hs
  cases e : sl s with
  | none => rfl
  | some sg => exact absurd (BarSlot.account_fst b sg) (h _ (mem_slotAccounts hs e))

theorem countP_slotAccounts (q : Tid × Nat × Bool → Bool) :
    (slotAccounts b sl n).countP q =
      (List.range n).countP fun s => ((sl s).map fun sg => q (sg.account b)).getD false := by
  rw [slotAccounts, List.countP_filterMap]; simp only [Option.map_map]; rfl

/-- **Setting slot `s` to `v`** changes its entry only. -/
theorem slotAccounts_upd {s : Nat} (hs : s < n) (v : Option BarSlot) :
    (slotAccounts b (fun t => if t = s then v else sl t) n).Perm
      ((v.map (BarSlot.account b)).toList ++
        slotAccounts b (fun t => if t = s then none else sl t) n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [slotAccounts_succ, slotAccounts_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hs | hs
    · have hn : n ≠ s := by omega
      simp only [hn, ite_false]
      exact ((ih hs).append_right _).trans (List.Perm.of_eq (List.append_assoc ..))
    · subst hs
      simp only [ite_true, Option.map_none, Option.toList_none, List.append_nil]
      rw [slotAccounts_congr (sl := sl) fun t ht => by simp [Nat.ne_of_lt ht],
        slotAccounts_congr (sl' := fun t => if t = s then none else sl t) (sl := sl)
          fun t ht => by simp [Nat.ne_of_lt ht]]
      exact List.perm_append_comm

/-- **Slot `s`'s entry against the others'.** -/
theorem slotAccounts_pick {s : Nat} (hs : s < n) :
    (slotAccounts b sl n).Perm (((sl s).map (BarSlot.account b)).toList ++
      slotAccounts b (fun t => if t = s then none else sl t) n) := by
  have := slotAccounts_upd (b := b) (sl := sl) hs (sl s)
  rwa [slotAccounts_congr (sl' := fun t => if t = s then sl s else sl t) (sl := sl)
    fun t _ => by by_cases h : t = s <;> simp [h]] at this

end Count

/-! ## The pending count -/

section Pending

/-- **Changing one entry of a sum**: the sums of `f` and `g` over a list of distinct items, which
agree but at `x`, differ by their entries at `x`. Provisional. -/
theorem sum_map_upd {l : List Nat} {f g : Nat → Nat} {x : Nat} (hnd : l.Nodup) (hx : x ∈ l)
    (h : ∀ y ∈ l, y ≠ x → g y = f y) : (l.map g).sum + f x = (l.map f).sum + g x := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases hax : a = x
    · subst hax
      have : (l.map g).sum = (l.map f).sum := congrArg List.sum
        (List.map_congr_left fun y hy => h y (List.mem_cons_of_mem _ hy) fun e => hnd.1 (e ▸ hy))
      omega
    · have := ih hnd.2 (List.mem_of_ne_of_mem (Ne.symm hax) hx)
        fun y hy hyx => h y (List.mem_cons_of_mem _ hy) hyx
      have ha := h a List.mem_cons_self hax
      omega

/-- Provisional: a sum of entries each `0` or its amount is at most the sum of the amounts. -/
theorem sum_ite_le (l : List Nat) (p : Nat → Bool) (f : Nat → Nat) :
    (l.map fun x => if p x then f x else 0).sum ≤ (l.map f).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; split <;> omega

/-- **A sum of entries each `0` or a positive amount reaches the sum of the amounts only when
every entry is its amount.** Provisional. -/
theorem all_of_sum_ite {l : List Nat} {p : Nat → Bool} {f : Nat → Nat} (hpos : ∀ x ∈ l, 0 < f x)
    (he : (l.map f).sum ≤ (l.map fun x => if p x then f x else 0).sum) : ∀ x ∈ l, p x = true := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons] at he
    have h1 := sum_ite_le l p f
    have ha := hpos a List.mem_cons_self
    have hpa : p a = true := by
      cases hp : p a
      · simp only [hp, Bool.false_eq_true, ite_false] at he; omega
      · rfl
    simp only [hpa, ite_true] at he
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hpa
    · exact ih (fun y hy => hpos y (List.mem_cons_of_mem _ hy)) (by omega) x hx

variable {π : BarProtocol Blk Loc Cell Info} {o o' : Bar} {sl sl' : Nat → Option BarSlot}

/-- Provisional: what the slots raised depends on the phase and on which slots wait at it. -/
theorem BarProtocol.raised_congr (hph : o'.phase = o.phase)
    (h : ∀ s, s < π.slots → BarSlot.waitAt o.phase (sl' s) = BarSlot.waitAt o.phase (sl s)) :
    π.raised o' sl' = π.raised o sl := by
  unfold BarProtocol.raised; rw [hph]
  exact congrArg List.sum (List.map_congr_left fun s hs => by rw [h s (List.mem_range.1 hs)])

/-- Provisional: whether a right is lent depends on the phase and on its owner's slot only. -/
theorem BarProtocol.lent_congr (hph : o'.phase = o.phase) {c : Nat}
    (h : sl' (π.owner c) = sl (π.owner c)) : π.lent o' sl' c = π.lent o sl c := by
  unfold BarProtocol.lent; rw [h, hph]

/-- Provisional: a right whose owner's slot is not pending is not lent. -/
theorem BarProtocol.lent_of_not_pend {c : Nat} (h : ∀ t n, sl (π.owner c) ≠ some (.pend t n)) :
    π.lent o sl c = false := by
  unfold BarProtocol.lent
  split
  · rename_i t n e; exact absurd e (h t n)
  · rfl

/-- Provisional: a right whose owner's slot is pending at phase `n` is lent at phase `n + 1`. -/
theorem BarProtocol.lent_of_pend {c : Nat} {t : Tid} {n : Nat}
    (h : sl (π.owner c) = some (.pend t n)) : π.lent o sl c = (n + 1 == o.phase) := by
  unfold BarProtocol.lent; rw [h]

/-- Provisional: whether a right is lent depends on the phase only, at given slots. -/
theorem BarProtocol.lent_phase (h : o'.phase = o.phase) : π.lent o' = π.lent o := by
  funext sl c; exact BarProtocol.lent_congr h rfl

/-- Provisional: a lent right's owner is pending at the phase before. -/
theorem BarProtocol.pend_of_lent {c : Nat} (h : π.lent o sl c = true) :
    ∃ t m, sl (π.owner c) = some (.pend t m) ∧ m + 1 = o.phase := by
  unfold BarProtocol.lent at h
  split at h
  · rename_i t m e; exact ⟨t, m, e, by simpa using h⟩
  · cases h

/-- Provisional: setting slot `s` from a state that is not pending to another that is not pending
keeps the rights lent. -/
theorem BarProtocol.lent_upd_np {s : Nat} {v : Option BarSlot} (hv : ∀ t n, v ≠ some (.pend t n))
    (hs : ∀ t n, sl s ≠ some (.pend t n)) (c : Nat) :
    π.lent o (fun s' => if s' = s then v else sl s') c = π.lent o sl c := by
  by_cases ho : π.owner c = s
  · rw [BarProtocol.lent_of_not_pend (by intro t n; simp only [ho, ↓reduceIte]; exact hv t n),
      BarProtocol.lent_of_not_pend (by rw [ho]; exact hs)]
  · exact BarProtocol.lent_congr rfl (by simp only [ho, ↓reduceIte])

/-- Provisional: a slot that was not pending, pending at the open phase, lends no right yet (its
rights are lent once the phase closes). -/
theorem BarProtocol.lent_upd_pend {s : Nat} {i : Tid} (hs : ∀ t n, sl s ≠ some (.pend t n))
    (c : Nat) :
    π.lent o (fun s' => if s' = s then some (.pend i o.phase) else sl s') c = π.lent o sl c := by
  by_cases ho : π.owner c = s
  · rw [BarProtocol.lent_of_pend (t := i) (n := o.phase) (by simp only [ho, ↓reduceIte]),
      BarProtocol.lent_of_not_pend (by rw [ho]; exact hs)]
    simp
  · exact BarProtocol.lent_congr rfl (by simp only [ho, ↓reduceIte])

/-- Provisional: with every right of the open phase unspent or lent, the spent rights lowered
nothing. -/
theorem BarProtocol.spent_none_lent
    (h : ∀ c, c < π.rights → (sl (π.rIdx o.phase c)).isNone = false ∨ π.lent o sl c = true) :
    π.spent o sl = 0 := by
  unfold BarProtocol.spent
  rw [List.map_congr_left (g := fun _ => 0) fun c hc => by
    rcases h c (List.mem_range.1 hc) with e | e <;> simp [e]]
  exact BarProtocol.sum_map_zero _

/-- Provisional: what the spent rights lowered depends on the phase, on which rights of its bank are
spent, and on which are lent. -/
theorem BarProtocol.spent_congr (hph : o'.phase = o.phase)
    (h : ∀ c, c < π.rights → (sl' (π.rIdx o.phase c)).isNone = (sl (π.rIdx o.phase c)).isNone)
    (hl : ∀ c, c < π.rights → π.lent o' sl' c = π.lent o sl c) :
    π.spent o' sl' = π.spent o sl := by
  unfold BarProtocol.spent
  exact congrArg List.sum (List.map_congr_left fun c hc => by
    rw [hph, h c (List.mem_range.1 hc), hl c (List.mem_range.1 hc)])

/-- Provisional: past the phases, the spent rights lowered nothing. -/
theorem BarProtocol.spent_over (hph : π.phases ≤ o.phase) : π.spent o sl = 0 := by
  unfold BarProtocol.spent
  rw [List.map_congr_left (g := fun _ => 0) fun c _ => by simp [Nat.not_lt.2 hph]]
  exact BarProtocol.sum_map_zero _

/-- Provisional: with no slot waiting at the phase, the slots raised nothing. -/
theorem BarProtocol.raised_none (h : ∀ s, s < π.slots → BarSlot.waitAt o.phase (sl s) = false) :
    π.raised o sl = 0 := by
  unfold BarProtocol.raised
  rw [List.map_congr_left (g := fun _ => 0) fun s hs => by simp [h s (List.mem_range.1 hs)]]
  exact BarProtocol.sum_map_zero _

/-- Provisional: with every right of the open phase unspent, the spent rights lowered nothing. -/
theorem BarProtocol.spent_none
    (h : ∀ c, c < π.rights → (sl (π.rIdx o.phase c)).isNone = false) : π.spent o sl = 0 := by
  unfold BarProtocol.spent
  rw [List.map_congr_left (g := fun _ => 0) fun c hc => by simp [h c (List.mem_range.1 hc)]]
  exact BarProtocol.sum_map_zero _

/-- Provisional: past the phases, no slot waits at the phase (`slotIn`), so the slots raised
nothing. -/
theorem BarProtocol.raised_over (hph : π.phases ≤ o.phase)
    (hb : ∀ s, s < π.slots → slotIn π o (sl s)) : π.raised o sl = 0 :=
  BarProtocol.raised_none fun s hs => by
    have := hb s hs
    rcases e : sl s with _ | ⟨t, m⟩ | ⟨t, m⟩ | ⟨t, m⟩
    · rfl
    · rfl
    · rw [e] at this; simp only [slotIn] at this; simp only [BarSlot.waitAt, beq_eq_false_iff_ne]
      omega
    · rw [e] at this; simp only [slotIn] at this; simp only [BarSlot.waitAt, beq_eq_false_iff_ne]
      omega

/-- **An arrival raises the count by its slot's amount**: slot `s`, not waiting at the phase,
now waits at it. Provisional. -/
theorem BarProtocol.raised_arrive {s : Nat} {i : Tid} (hss : s < π.slots)
    (hs : BarSlot.waitAt o.phase (sl s) = false) :
    π.raised o (fun s' => if s' = s then some (.wait i o.phase) else sl s') =
      π.raised o sl + π.up o.phase s := by
  have := sum_map_upd (l := List.range π.slots) (x := s)
    (f := fun t => if BarSlot.waitAt o.phase (sl t) then π.up o.phase t else 0)
    (g := fun t => if BarSlot.waitAt o.phase (if t = s then some (.wait i o.phase) else sl t)
      then π.up o.phase t else 0) List.nodup_range (List.mem_range.2 hss)
    (fun y _ hy => by simp only [hy, ite_false])
  have e1 : (if BarSlot.waitAt o.phase (if s = s then some (BarSlot.wait i o.phase) else sl s)
      then π.up o.phase s else 0) = π.up o.phase s := by simp [BarSlot.waitAt]
  have e2 : (if BarSlot.waitAt o.phase (sl s) then π.up o.phase s else 0) = 0 := by simp [hs]
  rw [e1, e2] at this
  unfold BarProtocol.raised
  dsimp only
  omega

/-- **A completion lowers the count by its right's amount**, while the phase is open: right `c`,
unspent, is now spent. Provisional. -/
theorem BarProtocol.spent_spend {c : Nat} (hc : c < π.rights) (hph : o.phase < π.phases)
    (hs : (sl (π.rIdx o.phase c)).isNone = false) (hl : π.lent o sl c = false) :
    π.spent o (fun s' => if s' = π.rIdx o.phase c then none else sl s') =
      π.spent o sl + π.down o.phase c := by
  have hl' : ∀ c', c' < π.rights →
      π.lent o (fun s' => if s' = π.rIdx o.phase c then none else sl s') c' = π.lent o sl c' :=
    fun c' hc' => BarProtocol.lent_congr rfl (by
      have h1 := π.owner_lt c' hc'; have h2 := π.slots_le_rIdx o.phase c
      have h3 : π.owner c' ≠ π.rIdx o.phase c := by omega
      simp only [h3, ite_false])
  have := sum_map_upd (l := List.range π.rights) (x := c)
    (f := fun c' => if (sl (π.rIdx o.phase c')).isNone && decide (o.phase < π.phases) &&
      !(π.lent o sl c') then π.down o.phase c' else 0)
    (g := fun c' => if (if π.rIdx o.phase c' = π.rIdx o.phase c then (none : Option BarSlot)
        else sl (π.rIdx o.phase c')).isNone && decide (o.phase < π.phases) && !(π.lent o sl c')
      then π.down o.phase c' else 0) List.nodup_range (List.mem_range.2 hc)
    (fun y _ hy => by
      have : π.rIdx o.phase y ≠ π.rIdx o.phase c := fun e => hy (π.rIdx_inj e)
      simp only [this, ite_false])
  have e1 : (if (if π.rIdx o.phase c = π.rIdx o.phase c then (none : Option BarSlot)
      else sl (π.rIdx o.phase c)).isNone && decide (o.phase < π.phases) && !(π.lent o sl c)
      then π.down o.phase c else 0) = π.down o.phase c := by simp [hph, hl]
  have e2 : (if (sl (π.rIdx o.phase c)).isNone && decide (o.phase < π.phases) &&
      !(π.lent o sl c) then π.down o.phase c else 0) = 0 := by simp [hs]
  rw [e1, e2] at this
  have hg : π.spent o (fun s' => if s' = π.rIdx o.phase c then none else sl s') =
      ((List.range π.rights).map fun c' => if (if π.rIdx o.phase c' = π.rIdx o.phase c then
        (none : Option BarSlot) else sl (π.rIdx o.phase c')).isNone &&
        decide (o.phase < π.phases) && !(π.lent o sl c') then π.down o.phase c' else 0).sum := by
    unfold BarProtocol.spent
    exact congrArg List.sum (List.map_congr_left fun c' hc' => by
      rw [hl' c' (List.mem_range.1 hc')])
  rw [hg]
  unfold BarProtocol.spent
  omega

/-- Provisional: with every slot waiting at the phase, the slots raised all their amounts. -/
theorem BarProtocol.raised_of_all (h : ∀ s, s < π.slots → BarSlot.waitAt o.phase (sl s) = true) :
    π.raised o sl = ((List.range π.slots).map (π.up o.phase)).sum := by
  unfold BarProtocol.raised
  exact congrArg List.sum (List.map_congr_left fun s hs => by simp [h s (List.mem_range.1 hs)])

/-- Provisional: with every right spent while the phase is open, none lent, the rights lowered all
their amounts. -/
theorem BarProtocol.spent_of_all (hph : o.phase < π.phases)
    (h : ∀ c, c < π.rights → sl (π.rIdx o.phase c) = none)
    (hl : ∀ c, c < π.rights → π.lent o sl c = false) :
    π.spent o sl = ((List.range π.rights).map (π.down o.phase)).sum := by
  unfold BarProtocol.spent
  exact congrArg List.sum (List.map_congr_left fun c hc => by
    simp [h c (List.mem_range.1 hc), hph, hl c (List.mem_range.1 hc)])

/-- **A complete phase has every completion right spent**: every slot waits at it, so the slots
raised what the rights lower (`BarProtocol.balanced`), and with the pending count at `0` the spent
rights lowered all of it, each a positive amount (`BarProtocol.down_pos`). Provisional. -/
theorem BarProtocol.spent_all
    (hall : ∀ s, s < π.slots → BarSlot.waitAt o.phase (sl s) = true)
    (htx : (π.raised o sl : Int) - π.spent o sl = 0) :
    ∀ c, c < π.rights → sl (π.rIdx o.phase c) = none ∧ π.lent o sl c = false := by
  have hr := BarProtocol.raised_of_all hall
  have he : ((List.range π.rights).map (π.down o.phase)).sum ≤ π.spent o sl := by
    rw [← π.balanced, ← hr]; omega
  have := all_of_sum_ite (fun c hc => π.down_pos o.phase c (List.mem_range.1 hc)) he
  intro c hc
  have h1 := this c (List.mem_range.2 hc)
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at h1
  exact ⟨h1.1.1, h1.2⟩

end Pending

/-! ## Stability and congruences -/

/-- **A thread's assertion is stable under another thread's guarantee**, at every status: the
barrier requests' assertions are built from `Inv` and `Wt`, and a resource handed in does not read
the memory. -/
theorem barStatusAssn_stable (sp : BarSpec p X) {i j : Tid} (hij : i ≠ j) {x : X} {P : Perms X}
    {V : BarView Blk Loc Cell Info} {o : Orc} {s : σ} {hs : List E} {a : Res Blk Loc Cell Info}
    {m' : μ} (hg : sp.G i (p.L.get s) m') (hwf : Wf m') (ha : ViewPart a m') :
    ∀ st : Status μ C R, barStatusAssn sp.Inv sp.Post sp.Wt sp.carryIn j x P V st o s hs a →
      barStatusAssn sp.Inv sp.Post sp.Wt sp.carryIn j x P V st o (p.L.set m' s) hs a
  | .run c, h => sp.stableInv i j hij x P V c o s hs a m' hg hwf ha h
  | .done r, h => sp.stablePost i j hij x r o s hs a m' hg hwf ha h
  | .blocked (.join _ _), h => ⟨h.1, sp.stableWt i j hij x P V _ o s hs a m' hg hwf ha h.2⟩
  | .blocked (.cond _ _), h => sp.stableWt i j hij x P V _ o s hs a m' hg hwf ha h
  | .blocked (.detach _ _), h => ⟨h.1, sp.stableInv i j hij x _ V _ o s hs a m' hg hwf ha h.2⟩
  | .blocked (.bar (.new _ _ _ _)), h => fun b hb =>
    let ⟨π, h1, h2, h3⟩ := h b hb
    ⟨π, h1, h2, sp.stableInv i j hij x P _ _ o s hs a m' hg hwf ha h3⟩
  | .blocked (.bar (.arrive _ _ _ opt)), h => by
    simp only [barStatusAssn, barWaitAssn] at h ⊢
    generalize opt.arrives = ar at h ⊢
    cases ar with
    | true =>
      generalize opt.wait = wt at h ⊢
      cases wt with
      | true =>
        obtain ⟨h0, sl, π, n, h1, h1', h2, h3, h4, h4', hp, hk, W, hW1, hW2, hW3, h5⟩ := h
        exact ⟨h0, sl, π, n, h1, h1', h2, h3, h4, h4', hp, hk, W, hW1, hW2, hW3, sep_conv (fun _ _ h => h)
          (fun a' ha' h' => sp.stableWt i j hij x P _ _ o s hs a' m' hg hwf ha' h') a ha h5⟩
      | false =>
        obtain ⟨h0, sl, π, n, h1, h1', h2, h3, h4, hk, W, hW1, hW2, hW3, h5⟩ := h
        exact ⟨h0, sl, π, n, h1, h1', h2, h3, h4, hk, W, hW1, hW2, hW3, sep_conv (fun _ _ h => h)
          (fun a' ha' h' => sp.stableInv i j hij x P _ _ o s hs a' m' hg hwf ha' h') a ha h5⟩
    | false =>
      obtain ⟨h0, cr, π, n, h1, h2, h3, hb, h5⟩ := h
      exact ⟨h0, cr, π, n, h1, h2, h3, hb, sep_conv (fun _ _ h => h)
        (fun a' ha' h' => sp.stableInv i j hij x P _ _ o s hs a' m' hg hwf ha' h') a ha h5⟩
  | .blocked (.bar (.phase _ _ _)), h => sp.stableWt i j hij x P V _ o s hs a m' hg hwf ha h
  | .blocked (.bar (.drop _ _ _)), h => by
    obtain ⟨sl, π, h1, h0, h2, h3⟩ := h
    exact ⟨sl, π, h1, h0, h2, sp.stableInv i j hij x P _ _ o s hs a m' hg hwf ha h3⟩
  | .blocked (.bar (.test _ _ _)), h => by
    rcases h with ⟨sl, π, n, h1, h2, h3, h4⟩ | ⟨c, π, h1, h2, h3, h4⟩ |
      ⟨c, π, n, h1, h2, h3, h4, h5, h6, h7⟩
    · exact .inl ⟨sl, π, n, h1, h2, sp.stableInv i j hij x P _ _ o s hs a m' hg hwf ha h3,
        sp.stableWt i j hij x P _ _ o s hs a m' hg hwf ha h4⟩
    · exact .inr (.inl ⟨c, π, h1, h2, sp.stableInv i j hij x P _ _ o s hs a m' hg hwf ha h3,
        sp.stableInv i j hij x P _ _ o s hs a m' hg hwf ha h4⟩)
    · exact .inr (.inr ⟨c, π, n, h1, h2, h3, h4, h5,
        sp.stableInv i j hij x P _ _ o s hs a m' hg hwf ha h6,
        sp.stableInv i j hij x P _ _ o s hs a m' hg hwf ha h7⟩)
  | .blocked (.bar (.free _ _)), h => ⟨h.1, sp.stableInv i j hij x P _ _ o s hs a m' hg hwf ha h.2⟩
  | .blocked (.bar (.rdv _)), h => h.elim

theorem held_give (π : BarProtocol Blk Loc Cell Info) (o : Bar) (n : Tid) (sg : Option BarSlot)
    (s : Nat) : π.held o (sg.map (BarSlot.give n)) s = π.held o sg s := by
  rcases sg with _ | ⟨t, m⟩ | ⟨t, m⟩ <;> rfl

/-- Provisional: what a barrier holds for a right does not see its holder. -/
theorem heldR_give (π : BarProtocol Blk Loc Cell Info) (o : Bar) (n : Tid) (sg : Option BarSlot)
    (c : Nat) : π.heldR o (sg.map (BarSlot.give n)) c = π.heldR o sg c := by
  rcases sg with _ | ⟨t, m⟩ | ⟨t, m⟩ <;> rfl

/-- Provisional: handing a slot to another thread keeps the rights it lends. -/
theorem BarProtocol.lent_give (π : BarProtocol Blk Loc Cell Info) (o : Bar) {n : Tid}
    {sl sl' : Nat → Option BarSlot} {c : Nat}
    (h : sl' (π.owner c) = sl (π.owner c) ∨
      sl' (π.owner c) = (sl (π.owner c)).map (BarSlot.give n)) :
    π.lent o sl' c = π.lent o sl c := by
  unfold BarProtocol.lent
  rcases h with e | e <;> rw [e]
  rcases sl (π.owner c) with _ | ⟨t, m⟩ | ⟨t, m⟩ | ⟨t, m⟩ <;> rfl

/-- **What a barrier holds does not see the holders**: slots handed to thread `n` hold the same.
Provisional. -/
theorem BarProtocol.holds_map (π : BarProtocol Blk Loc Cell Info) (o : Bar) {n : Tid}
    {sl sl' : Nat → Option BarSlot}
    (h : ∀ s, sl' s = sl s ∨ sl' s = (sl s).map (BarSlot.give n)) :
    π.holds o sl' = π.holds o sl := by
  unfold BarProtocol.holds
  congr 1
  · refine sepAll_congr fun s _ => ?_
    rcases h s with e | e
    · rw [e]
    · rw [e]; exact held_give _ _ _ _ _
  · refine sepAll_congr fun c _ => ?_
    rw [π.lent_give o (h (π.owner c))]
    rcases h (π.rIdx o.phase c) with e | e
    · rw [e]
    · rw [e, heldR_give]

theorem barHeld_congr {bg bg' : BarGhost Blk Loc Cell Info} {k k' : Cfg σ μ E C R} {b : Tid}
    (hbp : bg'.protocol b = bg.protocol b) (hbar : k'.bar? b = k.bar? b)
    (hdep : ∀ (π : BarProtocol Blk Loc Cell Info) (o : Bar),
      π.holds o (bg'.slot b) = π.holds o (bg.slot b)) :
    barHeld bg' k' b = barHeld bg k b := by
  unfold barHeld; rw [hbp, hbar]
  cases bg.protocol b with
  | none => rfl
  | some π =>
    cases k.bar? b with
    | none => rfl
    | some o => exact hdep π o

theorem barsHeld_congr {bg bg' : BarGhost Blk Loc Cell Info} {k k' : Cfg σ μ E C R}
    (hbars : k'.bars = k.bars) (h : ∀ b ∈ k.bars.map Bar.id, barHeld bg' k' b = barHeld bg k b) :
    barsHeld bg' k' = barsHeld bg k := by
  unfold barsHeld; rw [hbars]; exact sepAll_congr h

/-- A move that keeps the barrier objects and passes slots keeps what the barriers hold. -/
theorem barsHeld_give {bg : BarGhost Blk Loc Cell Info} {k k' : Cfg σ μ E C R} (n : Tid)
    (W : BarView Blk Loc Cell Info) (hbars : k'.bars = k.bars) :
    barsHeld (bg.give n W) k' = barsHeld bg k := by
  refine barsHeld_congr hbars fun b _ => barHeld_congr rfl
      (by simp [Cfg.bar?, hbars]) fun π o => π.holds_map o (n := n) fun s => ?_
  simp only [BarGhost.give]
  split
  · exact .inr rfl
  · exact .inl rfl

/-! ## The barriers' agreement across moves -/

theorem Cfg.barWait_congr {k k' : Cfg σ μ E C R} {t : Tid} (h : k'.get t = k.get t) :
    k'.barWait t = k.barWait t := by
  simp [Cfg.barWait, h]

theorem Cfg.barWait_of_get {k : Cfg σ μ E C R} {t : Tid} {th : Thr σ μ E C R}
    (h : k.get t = some th) : k.barWait t = th.status.barWait := by
  simp [Cfg.barWait, h]

theorem Cfg.barWait_none {k : Cfg σ μ E C R} {t : Tid} (h : k.get t = none) :
    k.barWait t = none := by
  simp [Cfg.barWait, h]

theorem slotIn_give (π : BarProtocol Blk Loc Cell Info) (o : Bar) (n : Tid) (sg : Option BarSlot) :
    slotIn π o (sg.map (BarSlot.give n)) = slotIn π o sg := by
  rcases sg with _ | ⟨t, m⟩ | ⟨t, m⟩ <;> rfl

/-- **The right of the next phase an owner has been issued follows its holder.** Provisional. -/
theorem BarProtocol.nextRight_give (π : BarProtocol Blk Loc Cell Info) (o : Bar) (n : Tid)
    (sg : Option BarSlot) :
    π.nextRight o (sg.map (BarSlot.give n)) = (π.nextRight o sg).map (BarSlot.give n) := by
  rcases sg with _ | ⟨t, m⟩ | ⟨t, m⟩ | ⟨t, m⟩
  · rfl
  · rfl
  · simp only [Option.map_some, BarSlot.give, BarProtocol.nextRight]; split <;> rfl
  · rfl

/-- **A barrier keeps agreeing with slots handed to other threads**, each slot to its own one,
which is no member gone if the slot is a member slot or a completion right, the slots of a holder
of a waiting slot staying with it: the counting does not see the holders, and a right of the next
phase stays with its owner's holder. Provisional. -/
theorem BarOk.remap {π : BarProtocol Blk Loc Cell Info} {o : Bar} {sl sl' : Nat → Option BarSlot}
    (h : BarOk π o sl)
    (hsl : ∀ s, sl' s = sl s ∨ ∃ n, sl' s = (sl s).map (BarSlot.give n) ∧
      (s < π.slots + 2 * π.rights → n ∉ o.exited))
    (hw : ∀ s t m, sl s = some (.wait t m) → ∀ s', (sl s').map BarSlot.who = some t →
      sl' s' = sl s') : BarOk π o sl' := by
  have hacct : slotAccounts o.id sl' π.slots = slotAccounts o.id sl π.slots :=
    slotAccounts_congr fun s _ => by
      rcases hsl s with e | ⟨n, e, -⟩ <;> rw [e]; cases sl s <;> simp
  have hr : π.raised o sl' = π.raised o sl := BarProtocol.raised_congr rfl fun s _ => by
    rcases hsl s with e | ⟨n, e, -⟩ <;> rw [e]
    cases sl s with
    | none => rfl
    | some sg => cases sg <;> rfl
  have hlent : ∀ c, π.lent o sl' c = π.lent o sl c := fun c => by
    rcases hsl (π.owner c) with e | ⟨n, e, -⟩
    · exact π.lent_give o (n := o.id) (.inl e)
    · exact π.lent_give o (.inr e)
  have hsp : π.spent o sl' = π.spent o sl := BarProtocol.spent_congr rfl (fun c _ => by
    rcases hsl (π.rIdx o.phase c) with e | ⟨n, e, -⟩ <;> rw [e]
    cases sl (π.rIdx o.phase c) <;> rfl) fun c _ => hlent c
  refine ⟨h.expected, h.strict, fun s hs => ?_, by rw [hacct]; exact h.account, fun s hs => ?_,
    h.keys, ?_, ?_, h.late, fun c hc => ?_, fun c hc => ?_, fun hph c hc => ?_,
    by rw [hr, hsp]; exact h.tx, fun c hc hl => ?_, fun c hc => ?_, h.unfreed,
    fun s t m hs hw => ?_, fun s t hs h0 hp hi => ?_, h.moves,
    h.lag.frame rfl (fun c t e _ hs _ => by
      rcases hsl (π.oIdx c) with e' | ⟨n, e', -⟩ <;> rw [e'] at hs
      · exact ⟨t, hs⟩
      · cases e0 : sl (π.oIdx c) with
        | none => rw [e0] at hs; cases hs
        | some sg =>
          rw [e0] at hs
          cases sg with
          | idle u m =>
            simp only [Option.map_some, BarSlot.give, Option.some.injEq, BarSlot.idle.injEq] at hs
            exact ⟨u, by rw [hs.2]⟩
          | wait u m => simp [BarSlot.give] at hs
          | pend u m => simp [BarSlot.give] at hs)
      fun s sg' _ hs => by
        rcases hsl s with e' | ⟨n, e', -⟩ <;> rw [e'] at hs
        · exact ⟨sg', hs, Nat.le_refl _⟩
        · cases e0 : sl s with
          | none => rw [e0] at hs; cases hs
          | some sg =>
            rw [e0] at hs; simp only [Option.map_some, Option.some.injEq] at hs; subst hs
            exact ⟨sg, rfl, by simp⟩⟩
  · rcases hsl s with e | ⟨n, e, -⟩ <;> rw [e, h.out s hs] <;> rfl
  · rcases hsl s with e | ⟨n, e, -⟩ <;> rw [e]
    · exact h.bound s hs
    · rw [slotIn_give]; exact h.bound s hs
  · intro t ht s sg hlt hs
    rcases hsl s with e | ⟨n, e, hn⟩
    · rw [e] at hs; exact h.gone t ht s sg hlt hs
    · rw [e] at hs
      cases hs0 : sl s with
      | none => rw [hs0] at hs; cases hs
      | some sg0 =>
        rw [hs0] at hs; cases hs
        simp only [BarSlot.give_who]
        exact fun h => hn hlt (h ▸ ht)
  · intro hf s hs; rcases hsl s with e | ⟨n, e, -⟩ <;> rw [e, h.full hf s hs] <;> rfl
  · rcases h.rights c hc with e | ⟨t, e⟩ <;> rcases hsl (π.rIdx o.phase c) with e' | ⟨n, e', -⟩ <;>
      rw [e', e]
    · exact .inl rfl
    · exact .inl rfl
    · exact .inr ⟨t, rfl⟩
    · exact .inr ⟨n, rfl⟩
  · have hX := h.next c hc
    rcases e : sl (π.owner c) with _ | ⟨t, m⟩ | ⟨t, m⟩ | ⟨t, m⟩
    · rw [e] at hX
      rcases hsl (π.owner c) with e1 | ⟨_, e1, -⟩ <;>
        rcases hsl (π.rIdx (o.phase + 1) c) with e2 | ⟨_, e2, -⟩ <;> rw [e1, e2, e, hX] <;> rfl
    · rw [e] at hX
      rcases hsl (π.owner c) with e1 | ⟨_, e1, -⟩ <;>
        rcases hsl (π.rIdx (o.phase + 1) c) with e2 | ⟨_, e2, -⟩ <;> rw [e1, e2, e, hX] <;> rfl
    · rw [hw _ t m e (π.owner c) (by rw [e]; rfl), e]
      rw [e] at hX
      cases e3 : π.nextRight o (some (.wait t m)) with
      | none =>
        rw [e3] at hX
        rcases hsl (π.rIdx (o.phase + 1) c) with e2 | ⟨_, e2, -⟩ <;> rw [e2, hX] <;> rfl
      | some sg =>
        rw [e3] at hX
        have hwho : sg.who = t := by
          simp only [BarProtocol.nextRight] at e3; split at e3 <;> cases e3; rfl
        rw [hw _ t m e _ (by rw [hX]; exact congrArg some hwho), hX]
    · rw [e] at hX
      rcases hsl (π.owner c) with e1 | ⟨_, e1, -⟩ <;>
        rcases hsl (π.rIdx (o.phase + 1) c) with e2 | ⟨_, e2, -⟩ <;> rw [e1, e2, e, hX] <;> rfl
  · rcases hsl (π.rIdx o.phase c) with e | ⟨_, e, -⟩ <;> rw [e, h.rights_over hph c hc] <;> rfl
  · rw [hlent c] at hl
    rcases hsl (π.rIdx o.phase c) with e | ⟨_, e, -⟩ <;> rw [e, h.lent_none c hc hl] <;> rfl
  · rcases h.obs c hc with e | ⟨t, m, e⟩ <;> rcases hsl (π.oIdx c) with e' | ⟨n, e', -⟩ <;> rw [e', e]
    · exact .inl rfl
    · exact .inl rfl
    · exact .inr ⟨t, m, rfl⟩
    · exact .inr ⟨n, m, rfl⟩
  · rcases hsl s with e | ⟨_, e, -⟩ <;> rw [e] at hw
    · exact h.polls_wait s t m hs hw
    · cases e0 : sl s with
      | none => rw [e0] at hw; cases hw
      | some sg =>
        rw [e0] at hw
        cases sg with
        | idle u m' => cases hw
        | wait u m' => cases hw; exact h.polls_wait s u _ hs e0
        | pend u m' => cases hw
  · rcases hsl s with e | ⟨_, e, -⟩ <;> rw [e] at hi
    · exact h.polled s t hs h0 hp hi
    · cases e0 : sl s with
      | none => rw [e0] at hi; cases hi
      | some sg =>
        rw [e0] at hi
        cases sg with
        | idle u m' =>
          simp only [Option.map_some, BarSlot.give, Option.some.injEq, BarSlot.idle.injEq] at hi
          obtain ⟨-, rfl⟩ := hi; exact h.polled s u hs h0 hp e0
        | wait u m' => cases hi
        | pend u m' => cases hi


/-- A barrier keeps agreeing with slots handed to a thread that is no member gone, the slots of a
holder of a waiting slot staying with it: the counting does not see the holders, and a right of
the next phase stays with its owner's holder. -/
theorem BarOk.map {π : BarProtocol Blk Loc Cell Info} {o : Bar} {sl sl' : Nat → Option BarSlot}
    (h : BarOk π o sl) {n : Tid} (hsl : ∀ s, sl' s = sl s ∨ sl' s = (sl s).map (BarSlot.give n))
    (hn : n ∉ o.exited)
    (hw : ∀ s t m, sl s = some (.wait t m) → ∀ s', (sl s').map BarSlot.who = some t →
      sl' s' = sl s') : BarOk π o sl' :=
  h.remap (fun s => (hsl s).imp_right fun e => ⟨n, e, fun _ => hn⟩) hw

/-- **Admitting more joins keeps the agreement**: each holder blocked on a join `jn` admits is
blocked on one `jn'` admits too. Provisional. -/
theorem BarsOk.mono {bg : BarGhost Blk Loc Cell Info} {k : Cfg σ μ E C R} {jn' : Tid → Tid → Prop}
    (h : BarsOk bg k jn)
    (hjn : ∀ t th u f, k.get t = some th → th.status = .blocked (.join u f) → jn t u → jn' t u) :
    BarsOk bg k jn' where
  object := h.object
  slot_protocol := h.slot_protocol
  nodup := h.nodup
  made := h.made
  has := h.has
  exited_exist := h.exited_exist
  waits := h.waits
  slot_waits := h.slot_waits
  one := h.one
  level := h.level
  active b s t n π hb hs hn := by
    obtain ⟨th, hth, hd, hj⟩ := h.active b s t n π hb hs hn
    exact ⟨th, hth, hd, fun u f e => hjn t th u f hth e (hj u f e)⟩
  active_pend b s t n π hb hs hn := by
    obtain ⟨th, hth, hd, hj⟩ := h.active_pend b s t n π hb hs hn
    exact ⟨th, hth, hd, fun u f e => hjn t th u f hth e (hj u f e)⟩
  level_pend := h.level_pend

/-- **A move that touches no barrier and no slot** keeps the agreement: the barriers stay, the
threads too, nobody starts or stops waiting for a phase, and a holder of a slot whose phases are
not over is still neither finished nor waiting for a join. -/
theorem BarsOk.frame {bg : BarGhost Blk Loc Cell Info} {k k' : Cfg σ μ E C R} (h : BarsOk bg k jn)
    (hbars : k'.bars = k.bars) (hhas : ∀ t, k.has t = true → k'.has t = true)
    (hkids : ∀ t, k.kidsOf t ≤ k'.kidsOf t) (hwait : ∀ t, k'.barWait t = k.barWait t)
    (hact : ∀ b s t n π, bg.protocol b = some π → bg.slot b s = some (.idle t n) → n < π.phases →
      ∃ th, k'.get t = some th ∧ (∀ r, th.status ≠ .done r) ∧
        (∀ u f, th.status = .blocked (.join u f) → jn t u))
    (hactp : ∀ b s t n π, bg.protocol b = some π → bg.slot b s = some (.pend t n) →
      n + 1 < π.phases → ∃ th, k'.get t = some th ∧ (∀ r, th.status ≠ .done r) ∧
        (∀ u f, th.status = .blocked (.join u f) → jn t u)) :
    BarsOk bg k' jn := by
  have hbar := Cfg.bar?_of_bars hbars
  refine ⟨fun b π hb => ?_, h.slot_protocol, by rw [hbars]; exact h.nodup, fun o ho => ?_,
    fun b s sg hs => hhas _ (h.has b s sg hs),
    fun b o ho t ht => hhas _ (h.exited_exist b o (by rw [← hbar]; exact ho) t ht),
    fun t b n hw => h.waits t b n (by rw [← hwait]; exact hw),
    fun b s t n hs => by rw [hwait]; exact h.slot_waits b s t n hs, h.one, h.level, hact, hactp,
    h.level_pend⟩
  · obtain ⟨o, ho, hok⟩ := h.object b π hb; exact ⟨o, by rw [hbar]; exact ho, hok⟩
  · obtain ⟨t, j, hj, hid⟩ := h.made o (by rw [← hbars]; exact ho)
    exact ⟨t, j, Nat.lt_of_lt_of_le hj (hkids t), hid⟩

/-- **A spawn that passes slots** to the fresh child `n` keeps the agreement: the slots passed are
idle or pending slots of the parent, which waits for no phase, and the child is no member gone. -/
theorem BarsOk.give {bg : BarGhost Blk Loc Cell Info} {k k' : Cfg σ μ E C R} {i n : Tid}
    {W : BarView Blk Loc Cell Info} (h : BarsOk bg k jn) (hbars : k'.bars = k.bars)
    (hhas : ∀ t, k.has t = true → k'.has t = true) (hkids : ∀ t, k.kidsOf t ≤ k'.kidsOf t)
    (hwait : ∀ t, k'.barWait t = k.barWait t) (hW : W.Sub (bg.view i)) (hiw : k.barWait i = none)
    (hn : k.get n = none) (hn' : k'.has n = true)
    (hact : ∀ b s t m π, bg.protocol b = some π → (bg.give n W).slot b s = some (.idle t m) →
      m < π.phases → ∃ th, k'.get t = some th ∧ (∀ r, th.status ≠ .done r) ∧
        (∀ u f, th.status = .blocked (.join u f) → jn t u))
    (hactp : ∀ b s t m π, bg.protocol b = some π → (bg.give n W).slot b s = some (.pend t m) →
      m + 1 < π.phases → ∃ th, k'.get t = some th ∧ (∀ r, th.status ≠ .done r) ∧
        (∀ u f, th.status = .blocked (.join u f) → jn t u)) :
    BarsOk (bg.give n W) k' jn := by
  have hbar := Cfg.bar?_of_bars hbars
  have hnw : k.barWait n = none := Cfg.barWait_none hn
  -- the slots passed are idle or pending slots of `i`
  have hgiv : ∀ b s y, W b s = some y → ∃ sg, bg.slot b s = some sg ∧ sg.who = i ∧
      (∀ t m, sg ≠ .wait t m) ∧ (bg.give n W).slot b s = some (sg.give n) := by
    intro b s y hy
    obtain ⟨π, sg, -, hs, hw, -, hs'⟩ := BarGhost.give_slot_of_some (n := n) hW hy
    refine ⟨sg, hs, hw, fun t m e => ?_, hs'⟩
    subst e; simp only [BarSlot.who] at hw; subst hw
    have := h.slot_waits b s _ m hs; rw [hiw] at this; cases this
  have hsl : ∀ b s, (bg.give n W).slot b s = bg.slot b s ∨
      ∃ sg, bg.slot b s = some sg ∧ sg.who = i ∧ (∀ t m, sg ≠ .wait t m) ∧
        (bg.give n W).slot b s = some (sg.give n) := by
    intro b s
    cases hy : W b s with
    | none => exact .inl (BarGhost.give_slot_of_none hy)
    | some y => exact .inr (hgiv b s y hy)
  have hgw : ∀ (sg : BarSlot) t m, (∀ t m, sg ≠ .wait t m) → sg.give n ≠ .wait t m := by
    intro sg t m hsg e
    cases sg with
    | idle => cases e
    | wait t' m' => exact hsg t' m' rfl
    | pend => cases e
  have hwt : ∀ b s t m,
      (bg.give n W).slot b s = some (.wait t m) → bg.slot b s = some (.wait t m) :=
    fun b s t m hs => by
      rcases hsl b s with e | ⟨sg, -, -, hsg, e⟩ <;> rw [e] at hs
      · exact hs
      · exact absurd (Option.some.inj hs) (hgw sg t m hsg)
  have hnex : ∀ b o, k.bar? b = some o → n ∉ o.exited := fun b o ho hm => by
    have := h.exited_exist b o ho n hm; simp [Cfg.has, hn] at this
  refine ⟨fun b π hb => ?_, fun b s sg hs => ?_, by rw [hbars]; exact h.nodup, fun o ho => ?_,
    fun b s sg hs => ?_, fun b o ho t ht => hhas _
        (h.exited_exist b o (by rw [← hbar]; exact ho) t ht),
    fun t b m hw => ?_, fun b s t m hs => ?_, fun b s t m b' s' m' hs hs' => ?_,
    fun b s t m π b' s' m' π' hs hb hs' hb' hm => ?_, hact, hactp,
    fun b s t m π b' s' m' π' hs hb hs' hb' hm => ?_⟩
  · obtain ⟨o, ho, hok⟩ := h.object b π hb
    refine ⟨o, by rw [hbar]; exact ho, hok.map (n := n) (fun s => ?_) (hnex b o ho)
      fun s t m hs s' hs' => ?_⟩
    · rcases hsl b s with e | ⟨sg, e₀, -, -, e⟩
      · exact .inl e
      · exact .inr (by rw [e, e₀]; rfl)
    · rcases hsl b s' with e | ⟨sg, e₀, hwho, -, -⟩
      · exact e
      · rw [e₀] at hs'; simp only [Option.map_some, Option.some.injEq] at hs'
        rw [hwho] at hs'; subst hs'
        have := h.slot_waits b s _ m hs; rw [hiw] at this; cases this
  · rcases hsl b s with e | ⟨sg, e₀, -, -, e⟩
    · rw [e] at hs; exact h.slot_protocol b s sg hs
    · exact h.slot_protocol b s _ e₀
  · obtain ⟨t, j, hj, hid⟩ := h.made o (by rw [← hbars]; exact ho)
    exact ⟨t, j, Nat.lt_of_lt_of_le hj (hkids t), hid⟩
  · rcases hsl b s with e | ⟨sg', -, -, -, e⟩
    · rw [e] at hs; exact hhas _ (h.has b s sg hs)
    · rw [e] at hs; cases hs; rw [BarSlot.give_who]; exact hn'
  · obtain ⟨s, hs⟩ := h.waits t b m (by rw [← hwait]; exact hw)
    refine ⟨s, ?_⟩
    rcases hsl b s with e | ⟨sg, e₀, -, hsg, -⟩
    · rw [e]; exact hs
    · rw [hs] at e₀; exact absurd (Option.some.inj e₀).symm (hsg t m)
  · rw [hwait]; exact h.slot_waits b s t m (hwt b s t m hs)
  · exact h.one b s t m b' s' m' (hwt b s t m hs) (hwt b' s' t m' hs')
  · rcases hsl b' s' with e | ⟨sg, -, -, -, e⟩
    · rw [e] at hs'; exact h.level b s t m π b' s' m' π' (hwt b s t m hs) hb hs' hb' hm
    · rw [e] at hs'
      have ht : t = n := by
        have := congrArg BarSlot.who (Option.some.inj hs')
        rw [BarSlot.give_who] at this; exact this.symm
      subst ht
      have := h.slot_waits b s t m (hwt b s t m hs); rw [hnw] at this; cases this
  · rcases hsl b' s' with e | ⟨sg, -, -, -, e⟩
    · rw [e] at hs'; exact h.level_pend b s t m π b' s' m' π' (hwt b s t m hs) hb hs' hb' hm
    · rw [e] at hs'
      have ht : t = n := by
        have := congrArg BarSlot.who (Option.some.inj hs')
        rw [BarSlot.give_who] at this; exact this.symm
      subst ht
      have := h.slot_waits b s t m (hwt b s t m hs); rw [hnw] at this; cases this

/-- **An entry after a meeting's share-out**: unchanged, or given to a member of `L` whose share
holds it. Provisional. -/
theorem BarGhost.reassign_slot (bg : BarGhost Blk Loc Cell Info) (L : List Tid)
    (G : Tid → BarView Blk Loc Cell Info) (b : Tid) (s : Nat) :
    (bg.reassign L G).slot b s = bg.slot b s ∨
      ∃ u ∈ L, (G u b s).isSome ∧ (bg.reassign L G).slot b s = (bg.slot b s).map (BarSlot.give u) := by
  unfold BarGhost.reassign
  dsimp only
  cases e : L.find? (fun u => (G u b s).isSome) with
  | none => exact .inl rfl
  | some u => exact .inr ⟨u, List.mem_of_find?_eq_some e, (List.find?_eq_some_iff_append.1 e).1, rfl⟩

/-- **An entry in a member's share goes to that member**, the shares being disjoint. Provisional. -/
theorem BarGhost.reassign_slot_of (bg : BarGhost Blk Loc Cell Info) {L : List Tid}
    {G : Tid → BarView Blk Loc Cell Info}
    (hdis : ∀ u₁ ∈ L, ∀ u₂ ∈ L, u₁ ≠ u₂ → ∀ b s, G u₁ b s = none ∨ G u₂ b s = none)
    {u : Tid} (hu : u ∈ L) {b : Tid} {s : Nat} (hy : (G u b s).isSome) :
    (bg.reassign L G).slot b s = (bg.slot b s).map (BarSlot.give u) := by
  unfold BarGhost.reassign
  dsimp only
  cases e : L.find? (fun u => (G u b s).isSome) with
  | none => exact absurd hy (by simpa using List.find?_eq_none.1 e u hu)
  | some u' =>
    have hu' := List.mem_of_find?_eq_some e
    have hy' : (G u' b s).isSome := (List.find?_eq_some_iff_append.1 e).1
    by_cases hne : u' = u
    · subst hne; rfl
    · rcases hdis u' hu' u hu hne b s with h | h
      · rw [h] at hy'; cases hy'
      · rw [h] at hy; cases hy

/-- Provisional: an entry in no member's share stays. -/
theorem BarGhost.reassign_slot_none (bg : BarGhost Blk Loc Cell Info) {L : List Tid}
    {G : Tid → BarView Blk Loc Cell Info} {b : Tid} {s : Nat} (h : ∀ u ∈ L, G u b s = none) :
    (bg.reassign L G).slot b s = bg.slot b s := by
  rcases bg.reassign_slot L G b s with e | ⟨u, hu, hy, -⟩
  · exact e
  · rw [h u hu] at hy; cases hy

/-- **A meeting's share-out keeps the agreement**: each entry handed out is an idle slot of a thread
that waits for no phase, given to a member that exists, waits for no phase and is neither finished
nor waiting for a join but one `jn` admits, and that is no member gone of the entry's barrier if
the entry is a member slot or a completion right. Provisional. -/
theorem BarsOk.reassign {bg : BarGhost Blk Loc Cell Info} {k : Cfg σ μ E C R}
    (h : BarsOk bg k jn) {L : List Tid} {G : Tid → BarView Blk Loc Cell Info}
    (hG : ∀ u ∈ L, ∀ b s y, G u b s = some y →
      ∃ t m, bg.slot b s = some (.idle t m) ∧ k.barWait t = none)
    (hL : ∀ u ∈ L, k.barWait u = none ∧ ∃ th, k.get u = some th ∧ (∀ r, th.status ≠ .done r) ∧
      ∀ u' f, th.status = .blocked (.join u' f) → jn u u')
    (hex : ∀ u ∈ L, ∀ b s y π o, G u b s = some y → bg.protocol b = some π → k.bar? b = some o →
      s < π.slots + 2 * π.rights → u ∉ o.exited) :
    BarsOk (bg.reassign L G) k jn := by
  have hsl : ∀ b s, (bg.reassign L G).slot b s = bg.slot b s ∨
      ∃ u ∈ L, ∃ y t m, G u b s = some y ∧ bg.slot b s = some (.idle t m) ∧ k.barWait t = none ∧
        (bg.reassign L G).slot b s = some (.idle u m) := by
    intro b s
    rcases bg.reassign_slot L G b s with e | ⟨u, hu, hy, e⟩
    · exact .inl e
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hy
      obtain ⟨t, m, hs, hw⟩ := hG u hu b s y hy
      exact .inr ⟨u, hu, y, t, m, hy, hs, hw, by rw [e, hs]; rfl⟩
  have hwt : ∀ b s t m, (bg.reassign L G).slot b s = some (.wait t m) →
      bg.slot b s = some (.wait t m) := fun b s t m hs => by
    rcases hsl b s with e | ⟨u, -, y, t', m', -, -, -, e⟩ <;> rw [e] at hs
    · exact hs
    · cases hs
  have hpd : ∀ b s t m, (bg.reassign L G).slot b s = some (.pend t m) →
      bg.slot b s = some (.pend t m) := fun b s t m hs => by
    rcases hsl b s with e | ⟨u, -, y, t', m', -, -, -, e⟩ <;> rw [e] at hs
    · exact hs
    · cases hs
  refine ⟨fun b π hb => ?_, fun b s sg hs => ?_, h.nodup, h.made, fun b s sg hs => ?_,
    h.exited_exist, fun t b m hw => ?_, fun b s t m hs => h.slot_waits b s t m (hwt b s t m hs),
    fun b s t m b' s' m' hs hs' => h.one b s t m b' s' m' (hwt b s t m hs) (hwt b' s' t m' hs'),
    fun b s t m π b' s' m' π' hs hb hs' hb' hm => ?_, fun b s t m π hb hs hm => ?_,
    fun b s t m π hb hs hm => h.active_pend b s t m π hb (hpd b s t m hs) hm,
    fun b s t m π b' s' m' π' hs hb hs' hb' hm =>
      h.level_pend b s t m π b' s' m' π' (hwt b s t m hs) hb (hpd b' s' t m' hs') hb' hm⟩
  · obtain ⟨o, ho, hok⟩ := h.object b π hb
    refine ⟨o, ho, hok.remap (fun s => ?_) fun s t m hs s' hs' => ?_⟩
    · rcases hsl b s with e | ⟨u, hu, y, t, m, hy, e₀, -, e⟩
      · exact .inl e
      · exact .inr ⟨u, by rw [e, e₀]; rfl, hex u hu b s y π o hy hb ho⟩
    · rcases hsl b s' with e | ⟨u, -, y, t', m', -, e₀, hw', -⟩
      · exact e
      · rw [e₀] at hs'; simp only [Option.map_some, Option.some.injEq, BarSlot.who] at hs'
        subst hs'
        have := h.slot_waits b s _ m hs; rw [hw'] at this; cases this
  · rcases hsl b s with e | ⟨u, -, y, t, m, -, e₀, -, -⟩
    · rw [e] at hs; exact h.slot_protocol b s sg hs
    · exact h.slot_protocol b s _ e₀
  · rcases hsl b s with e | ⟨u, hu, y, t, m, -, -, -, e⟩
    · rw [e] at hs; exact h.has b s sg hs
    · rw [e] at hs; cases hs
      obtain ⟨-, th, hth, -⟩ := hL u hu
      exact Cfg.has_of_get hth
  · obtain ⟨s, hs⟩ := h.waits t b m hw
    refine ⟨s, ?_⟩
    rcases hsl b s with e | ⟨u, -, y, t', m', -, e₀, -, -⟩
    · rw [e]; exact hs
    · rw [hs] at e₀; cases e₀
  · rcases hsl b' s' with e | ⟨u, hu, y, t', m'', -, -, -, e⟩
    · rw [e] at hs'; exact h.level b s t m π b' s' m' π' (hwt b s t m hs) hb hs' hb' hm
    · rw [e] at hs'; cases hs'
      have := h.slot_waits b s _ m (hwt b s _ m hs); rw [(hL _ hu).1] at this; cases this
  · rcases hsl b s with e | ⟨u, hu, y, t', m', -, -, -, e⟩
    · rw [e] at hs; exact h.active b s t m π hb hs hm
    · rw [e] at hs; cases hs; exact (hL _ hu).2

/-! ### One barrier's agreement across its own moves -/

section BarOkMoves

variable {π : BarProtocol Blk Loc Cell Info} {o : Bar} {sl : Nat → Option BarSlot}

theorem waitAt_true {n : Nat} {sg : Option BarSlot} (h : BarSlot.waitAt n sg = true) :
    ∃ u, sg = some (.wait u n) ∨ sg = some (.pend u n) := by
  rcases sg with _ | ⟨u, m⟩ | ⟨u, m⟩ | ⟨u, m⟩
  · cases h
  · cases h
  · simp only [BarSlot.waitAt, beq_iff_eq] at h; subst h; exact ⟨u, .inl rfl⟩
  · simp only [BarSlot.waitAt, beq_iff_eq] at h; subst h; exact ⟨u, .inr rfl⟩

/-- **No arrival of the phase has named a count**, from the counting. -/
theorem BarOk.need (h : BarOk π o sl) : o.need = none := h.account.2.2.2

theorem slotIn_mono {o' : Bar} (h : o.phase ≤ o'.phase) {sg : Option BarSlot}
    (hs : slotIn π o sg) : slotIn π o' sg := by
  rcases sg with _ | ⟨t, m⟩ | ⟨t, m⟩ | ⟨t, m⟩ <;> simp only [slotIn] at hs ⊢ <;> omega

/-- Provisional: an owner not waiting at the phase has been issued no right of the next phase. -/
theorem BarProtocol.nextRight_of_waitAt {sg : Option BarSlot}
    (h : BarSlot.waitAt o.phase sg = false) : π.nextRight o sg = none := by
  rcases sg with _ | ⟨t, m⟩ | ⟨t, m⟩ | ⟨t, m⟩
  · rfl
  · rfl
  · simp only [BarSlot.waitAt, beq_eq_false_iff_ne] at h
    simp [BarProtocol.nextRight, h]
  · rfl

/-- Provisional: past the last phase, no right of the next phase is issued. -/
theorem BarProtocol.nextRight_over (hph : π.phases ≤ o.phase + 1) (sg : Option BarSlot) :
    π.nextRight o sg = none := by
  rcases sg with _ | ⟨t, m⟩ | ⟨t, m⟩ | ⟨t, m⟩
  · rfl
  · rfl
  · simp only [BarProtocol.nextRight]; split
    · omega
    · rfl
  · rfl

/-- Provisional: a right of the next phase, if issued, is idle at it, before the last phase. -/
theorem BarProtocol.nextRight_cases (sg : Option BarSlot) :
    π.nextRight o sg = none ∨
      ∃ t, π.nextRight o sg = some (.idle t (o.phase + 1)) ∧ o.phase + 1 < π.phases := by
  rcases sg with _ | ⟨t, m⟩ | ⟨t, m⟩ | ⟨t, m⟩
  · exact .inl rfl
  · exact .inl rfl
  · simp only [BarProtocol.nextRight]; split
    · rename_i hm; exact .inr ⟨t, rfl, hm.2⟩
    · exact .inl rfl
  · exact .inl rfl

/-- Provisional: every right's entry is in the bank of phase `p` or of phase `p + 1`. -/
theorem BarProtocol.rIdx_two (π : BarProtocol Blk Loc Cell Info) (m p c : Nat) :
    π.rIdx m c = π.rIdx p c ∨ π.rIdx m c = π.rIdx (p + 1) c := by
  unfold BarProtocol.rIdx
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one p with h' | h'
  · exact .inl (by rw [h, h'])
  · exact .inr (by rw [h, show (p + 1) % 2 = 0 by omega])
  · exact .inr (by rw [h, show (p + 1) % 2 = 1 by omega])
  · exact .inl (by rw [h, h'])

/-- Provisional: an arrival issues no member's slot. -/
theorem BarProtocol.issues_lt {n sl s : Nat} (hs : s < π.slots) : π.issues n sl s = false := by
  cases e : π.issues n sl s
  · rfl
  · obtain ⟨-, c, -, -, rfl⟩ := π.issues_iff.1 e
    exact absurd (π.slots_le_rIdx _ _) (Nat.not_le.2 hs)

/-- Provisional: an arrival at phase `n` issues no right of phase `n`'s bank. -/
theorem BarProtocol.issues_cur {n sl c : Nat} (hc : c < π.rights) :
    π.issues n sl (π.rIdx n c) = false := by
  cases e : π.issues n sl (π.rIdx n c)
  · rfl
  · obtain ⟨-, c', hc', -, e'⟩ := π.issues_iff.1 e
    exact absurd e'.symm (π.rIdx_ne_succ hc' hc)

/-- **An arrival issues right `c` of the next phase** exactly when it owns it, before the last
phase. Provisional. -/
theorem BarProtocol.issues_next {n sl c : Nat} (hc : c < π.rights) :
    π.issues n sl (π.rIdx (n + 1) c) = true ↔ n + 1 < π.phases ∧ π.owner c = sl := by
  rw [π.issues_iff]
  constructor
  · rintro ⟨h1, c', -, h2, e⟩; rw [π.rIdx_inj e]; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, c, hc, h2, rfl⟩

/-- **The slot states after an arrival** of the member of slot `s`, held by `i`, at phase `n`: the
slot waits at `n`, and the rights of phase `n + 1` it owns are issued to `i`
(`BarProtocol.issues`). -/
def BarProtocol.arriveSlots (π : BarProtocol Blk Loc Cell Info) (sl : Nat → Option BarSlot)
    (s : Nat) (i : Tid) (n : Nat) : Nat → Option BarSlot := fun s' =>
  if s' = s then some (.wait i n) else if π.issues n s s' then some (.idle i (n + 1)) else sl s'

/-- **The slots after a test that finds a pending slot's phase completed**: slot `s`, pending at
phase `n`, is idle at phase `n + 1`, and the rights of phase `n + 1` it owns, lent to it until
then (`BarProtocol.lent`), are issued to its holder `i`, idle at phase `n + 1`, as at a waiting
owner's arrival (`BarProtocol.arriveSlots`). Provisional. -/
def BarProtocol.testSlots (π : BarProtocol Blk Loc Cell Info) (sl : Nat → Option BarSlot)
    (s : Nat) (i : Tid) (n : Nat) : Nat → Option BarSlot := fun s' =>
  if s' = s then some (.idle i (n + 1)) else if π.issues n s s' then some (.idle i (n + 1))
  else sl s'

/-- Provisional: of the barrier's slots, an arrival changes the arriving one only. -/
theorem BarProtocol.arriveSlots_lt {s s' : Nat} {i : Tid} {n : Nat} (hs' : s' < π.slots) :
    π.arriveSlots sl s i n s' = if s' = s then some (.wait i n) else sl s' := by
  simp [BarProtocol.arriveSlots, π.issues_lt hs']

/-- Provisional: an observer right's entry is past the slots and the banks of rights. -/
theorem BarProtocol.banks_le_oIdx (π : BarProtocol Blk Loc Cell Info) (c : Nat) :
    π.slots + 2 * π.rights ≤ π.oIdx c := by
  unfold BarProtocol.oIdx; omega

/-- Provisional: no arrival issues an observer right's entry. -/
theorem BarProtocol.issues_oIdx {n s c : Nat} : π.issues n s (π.oIdx c) = false := by
  cases e : π.issues n s (π.oIdx c)
  · rfl
  · obtain ⟨-, c', hc', -, he⟩ := π.issues_iff.1 e
    have := π.rIdx_lt (n + 1) hc'; have := π.banks_le_oIdx c; omega

/-- Provisional: an arrival leaves the observer rights as they were. -/
theorem BarProtocol.arriveSlots_oIdx {s : Nat} {i : Tid} {n c : Nat} (hs : s < π.slots) :
    π.arriveSlots sl s i n (π.oIdx c) = sl (π.oIdx c) := by
  have : π.oIdx c ≠ s := by have := π.banks_le_oIdx c; omega
  simp [BarProtocol.arriveSlots, this, π.issues_oIdx]

/-- Provisional: a test that finds its phase completed leaves the observer rights as they were. -/
theorem BarProtocol.testSlots_oIdx {s : Nat} {i : Tid} {n c : Nat} (hs : s < π.slots) :
    π.testSlots sl s i n (π.oIdx c) = sl (π.oIdx c) := by
  have : π.oIdx c ≠ s := by have := π.banks_le_oIdx c; omega
  simp [BarProtocol.testSlots, this, π.issues_oIdx]

/-- **The observer rights carried over** by a move that leaves their entries as they were: each
is held idle at its entry (`BarProtocol.obsAt`: past every phase unless the right carries a phase),
or gone. Provisional. -/
theorem BarProtocol.obs_of_eq {sl' : Nat → Option BarSlot}
    (h : ∀ c, c < π.observers → sl (π.oIdx c) = none ∨
      ∃ t m, sl (π.oIdx c) = some (.idle t (π.obsAt m)))
    (he : ∀ c, sl' (π.oIdx c) = sl (π.oIdx c)) :
    ∀ c, c < π.observers → sl' (π.oIdx c) = none ∨
      ∃ t m, sl' (π.oIdx c) = some (.idle t (π.obsAt m)) := fun c hc => by
  rw [he c]; exact h c hc

/-- **The observer rights carried over** by a move that changes one entry `s` within the banks of
rights (a slot or a right). Provisional. -/
theorem BarProtocol.obs_upd {s : Nat} (hs : s < π.slots + 2 * π.rights) {v : Option BarSlot}
    (h : ∀ c, c < π.observers → sl (π.oIdx c) = none ∨
      ∃ t m, sl (π.oIdx c) = some (.idle t (π.obsAt m))) :
    ∀ c, c < π.observers → (if π.oIdx c = s then v else sl (π.oIdx c)) = none ∨
      ∃ t m, (if π.oIdx c = s then v else sl (π.oIdx c)) = some (.idle t (π.obsAt m)) :=
  fun c hc => by
    have : π.oIdx c ≠ s := by have := π.banks_le_oIdx c; omega
    rw [ite_eq_right this]; exact h c hc

/-- **Every entry past the banks of rights is an observer right**, held idle at its entry.
Provisional. -/
theorem BarOk.obs_entry (h : BarOk π o sl) {s : Nat} {sg : BarSlot} (hs : sl s = some sg)
    (hss : π.slots + 2 * π.rights ≤ s) :
    ∃ c t m, c < π.observers ∧ s = π.oIdx c ∧ sg = .idle t (π.obsAt m) := by
  rcases Nat.lt_or_ge s (π.slots + 2 * π.rights + π.observers) with hr | hr
  · have e : s = π.oIdx (s - (π.slots + 2 * π.rights)) := by unfold BarProtocol.oIdx; omega
    rcases h.obs (s - (π.slots + 2 * π.rights)) (by omega) with e' | ⟨t, m, e'⟩ <;>
      rw [← e, hs] at e' <;> cases e'
    exact ⟨_, t, m, by omega, e, rfl⟩
  · rw [h.out s hr] at hs; cases hs

/-- **An entry that is not an observer right's is within the banks of rights**: past them are
observer rights only. Provisional. -/
theorem BarOk.lt_banks (h : BarOk π o sl) {s : Nat} {sg : BarSlot} (hs : sl s = some sg)
    (hsg : ∀ t m, sg ≠ .idle t (π.obsAt m)) : s < π.slots + 2 * π.rights := by
  rcases Nat.lt_or_ge s (π.slots + 2 * π.rights) with hr | hr
  · exact hr
  · obtain ⟨c, t, m, -, -, e⟩ := h.obs_entry hs hr; exact absurd e (hsg t m)

/-- **Every entry beyond the slots and within the banks is a right**: unspent, idle at the phase,
before the phases are over; or issued, idle at the next phase, before the last one, to the holder
of its owner, which waits at the phase. Provisional. -/
theorem BarOk.right_entry (h : BarOk π o sl) {s : Nat} {sg : BarSlot} (hs : sl s = some sg)
    (hss : π.slots ≤ s) (hr : s < π.slots + 2 * π.rights) :
    ∃ c t, c < π.rights ∧
      ((s = π.rIdx o.phase c ∧ sg = .idle t o.phase ∧ o.phase < π.phases) ∨
        (s = π.rIdx (o.phase + 1) c ∧ sg = .idle t (o.phase + 1) ∧ o.phase + 1 < π.phases ∧
          sl (π.owner c) = some (.wait t o.phase))) := by
  · obtain ⟨c, hc, e | e⟩ := π.rIdx_cases o.phase hss hr
    · subst e
      rcases h.rights c hc with e' | ⟨t, e'⟩ <;> rw [e'] at hs <;> cases hs
      refine ⟨c, t, hc, .inl ⟨rfl, rfl, ?_⟩⟩
      rcases Nat.lt_or_ge o.phase π.phases with hlt | hge
      · exact hlt
      · rw [h.rights_over hge c hc] at e'; cases e'
    · subst e
      have hX := h.next c hc
      rw [hs] at hX
      rcases e3 : sl (π.owner c) with _ | ⟨t, m⟩ | ⟨t, m⟩ | ⟨t, m⟩
      · rw [e3] at hX; simp [BarProtocol.nextRight] at hX
      · rw [e3] at hX; simp [BarProtocol.nextRight] at hX
      rotate_left
      · rw [e3] at hX; simp [BarProtocol.nextRight] at hX
      · rw [e3] at hX
        simp only [BarProtocol.nextRight] at hX
        split at hX
        · rename_i hm; cases hX; exact ⟨c, t, hc, .inr ⟨rfl, rfl, hm.2, by rw [e3, hm.1]⟩⟩
        · cases hX

/-- **A member's slot is below the count**: so is any slot that is not idle (a completion right,
beyond the count, and an observer right, past the rights, are idle), and any slot of a protocol
without rights or observer rights. -/
theorem BarOk.slot_lt (h : BarOk π o sl) {s : Nat} {sg : BarSlot} (hs : sl s = some sg)
    (hsg : ∀ t m, sg = .idle t m → π.rights = 0 ∧ π.observers = 0) : s < π.slots := by
  rcases Nat.lt_or_ge s π.slots with hc | hc
  · exact hc
  · rcases Nat.lt_or_ge s (π.slots + 2 * π.rights) with hr | hr
    · obtain ⟨c, t, hcr, ⟨-, e, -⟩ | ⟨-, e, -⟩⟩ := h.right_entry hs hc hr <;>
        (have := (hsg _ _ e).1; omega)
    · obtain ⟨c, t, m, hco, -, e⟩ := h.obs_entry hs hr
      have := (hsg _ _ e).2; omega

/-- Provisional: a waiting slot is a member's. -/
theorem BarOk.wait_lt (h : BarOk π o sl) {s : Nat} {t : Tid} {n : Nat}
    (hs : sl s = some (.wait t n)) : s < π.slots := by
  rcases Nat.lt_or_ge s π.slots with hc | hc
  · exact hc
  · obtain ⟨c, t', -, ⟨-, e, -⟩ | ⟨-, e, -⟩⟩ :=
      h.right_entry hs hc (h.lt_banks hs fun _ _ e => by cases e) <;> cases e

/-- Provisional: a slot idle at the last phase is a member's: a right is idle at a
phase before the last, an observer right past it or, if it carries a phase, at a phase before the
last (`BarProtocol.obsAt_ne_phases`). -/
theorem BarOk.last_lt (h : BarOk π o sl) {s : Nat} {t : Tid}
    (hs : sl s = some (.idle t π.phases)) : s < π.slots := by
  rcases Nat.lt_or_ge s π.slots with hc | hc
  · exact hc
  · obtain ⟨c, t', -, ⟨-, e, h1⟩ | ⟨-, e, h1, -⟩⟩ :=
      h.right_entry hs hc (h.lt_banks hs fun _ m e => by injection e with _ e; exact π.obsAt_ne_phases m e.symm) <;>
      (injection e with _ e; omega)

/-- **Past the phases, every right's entry is spent**, of either bank. Provisional. -/
theorem BarOk.rights_none (h : BarOk π o sl) (hph : π.phases ≤ o.phase) (m : Nat) {c : Nat}
    (hc : c < π.rights) : sl (π.rIdx m c) = none := by
  rcases π.rIdx_two m o.phase c with e | e <;> rw [e]
  · exact h.rights_over hph c hc
  · rw [h.next c hc]; exact BarProtocol.nextRight_over (by omega) _

/-- Provisional: a barrier that agrees with its slots agrees with them before it settles. -/
theorem BarOk.toPre (h : BarOk π o sl) : BarPre π o sl :=
  ⟨h.expected, h.strict, h.out, h.account, h.bound, h.keys, h.gone, h.late, h.rights, h.next,
    h.rights_over, h.tx, h.lent_none, h.obs, h.unfreed, h.polls_wait, h.polled, h.moves, h.lag⟩

/-- **At a complete phase every slot waits**: the counting has every slot handed in at it
(`BarAcct.full_all`), and before the phases are over no slot has gone. Provisional. -/
theorem BarPre.wait_all (h : BarPre π o sl) (hf : o.full = true) (hph : o.phase < π.phases) :
    ∀ s, s < π.slots → BarSlot.waitAt o.phase (sl s) = true := by
  intro s hs
  cases e : sl s with
  | none => have := h.bound s hs; rw [e] at this; exact absurd this (Nat.not_le.2 hph)
  | some sg =>
    have := h.account.full_all hf _ (mem_slotAccounts hs e) (BarSlot.account_fst _ _)
    cases sg with
    | idle u m => simp [BarSlot.account] at this
    | wait u m =>
      simp only [BarSlot.account, Prod.mk.injEq] at this; simp [BarSlot.waitAt, this.2.1]
    | pend u m =>
      simp only [BarSlot.account, Prod.mk.injEq] at this; simp [BarSlot.waitAt, this.2.1]

/-- Provisional: at a complete phase no slot waits at the next one. -/
theorem BarPre.wait_none (h : BarPre π o sl) (hf : o.full = true) :
    ∀ s, s < π.slots → BarSlot.waitAt (o.phase + 1) (sl s) = false := by
  intro s hs
  cases e : sl s with
  | none => rfl
  | some sg =>
    have := h.account.full_all hf _ (mem_slotAccounts hs e) (BarSlot.account_fst _ _)
    cases sg with
    | idle u m => rfl
    | wait u m =>
      simp only [BarSlot.account, Prod.mk.injEq] at this; simp [BarSlot.waitAt, this.2.1]
    | pend u m =>
      simp only [BarSlot.account, Prod.mk.injEq] at this; simp [BarSlot.waitAt, this.2.1]

/-- **The members gone are the slots gone**, before the barrier settles, from the counting.
Provisional. -/
theorem BarPre.exited (h : BarPre π o sl) :
    o.exited.length = (List.range π.slots).countP fun s => (sl s).isNone := by
  have h2 := h.account.2.1
  rw [h.expected, countP_slotAccounts] at h2
  have := List.length_eq_countP_add_countP (fun s => (sl s).isSome) (l := List.range π.slots)
  rw [List.length_range, countP_eq_of (f := fun s => decide ¬((sl s).isSome = true))
    (g := fun s => (sl s).isNone) fun s _ => by cases sl s <;> simp] at this
  rw [countP_eq_of (g := fun s => (sl s).isSome) fun s _ => by cases sl s <;> simp] at h2
  omega

/-- Provisional: with no member gone, every member slot is held. -/
theorem BarPre.some_of_exited (h : BarPre π o sl) (hex : o.exited = []) {s : Nat}
    (hs : s < π.slots) : (sl s).isSome = true := by
  have e := h.exited
  rw [hex, List.length_nil, eq_comm, List.countP_eq_zero] at e
  have := e s (List.mem_range.2 hs)
  cases e' : sl s <;> simp_all

/-- **Settling keeps the agreement**: a barrier that agrees with its slots before it settles agrees
with them once settled. Provisional. A phase that closes had every slot waiting at it, so every
right of the phase was spent (`BarProtocol.spent_all`) and every right of the next phase issued; the
next phase starts with no slot waiting, its rights all unspent (or the phases over), and the bank of
the closed phase, all spent, holds the rights of the phase after. -/
theorem BarPre.settle (h : BarPre π o sl) : BarOk π o.settle sl := by
  have hA := h.account.settle
  by_cases hf : o.full = true
  · have hset : o.settle =
        { o with phase := o.phase + 1, arrived := [], need := none, late := 0, tested := false,
                 named := if o.need.isSome then o.named ++ [o.phase] else o.named } := by
      unfold Bar.settle; simp [hf]
    have htx0 : o.tx = 0 := ((Bar.full_iff o).1 hf).1
    have hsp : ∀ c, c < π.rights → sl (π.rIdx o.phase c) = none := fun c hc => by
      rcases Nat.lt_or_ge o.phase π.phases with hlt | hge
      · exact (BarProtocol.spent_all (h.wait_all hf hlt) (by rw [← h.tx, htx0]) c hc).1
      · exact h.rights_over hge c hc
    have hown : ∀ c, c < π.rights →
        BarSlot.waitAt (o.phase + 1) (sl (π.owner c)) = false :=
      fun c hc => h.wait_none hf _ (π.owner_lt c hc)
    rw [hset]
    refine ⟨h.expected, h.strict, h.out, by simpa [hset] using hA,
      fun t ht => slotIn_mono (Nat.le_succ _) (h.bound t ht), fun _ e he => by simp at he,
      fun t ht => h.gone t (by simpa using ht),
      fun hf' => slotAccounts_gone (hA.full_gone (by rw [hset]; exact hf')
        (Bar.settle_full (by rw [hset]; exact hf'))),
      by rw [← hset]; exact Bar.settle_late_of h.late, fun c hc => ?_, fun c hc => ?_,
      fun hph c hc => ?_, ?_, fun c hc hl => ?_, h.obs, h.unfreed, h.polls_wait,
      fun s t hs _ _ e => ?_, h.moves, ?_⟩
    · show sl (π.rIdx (o.phase + 1) c) = none ∨
        ∃ t, sl (π.rIdx (o.phase + 1) c) = some (.idle t (o.phase + 1))
      rw [h.next c hc]
      rcases BarProtocol.nextRight_cases (π := π) (o := o) (sl (π.owner c)) with e | ⟨t, e, -⟩
      · exact .inl e
      · exact .inr ⟨t, e⟩
    · show sl (π.rIdx (o.phase + 1 + 1) c) = _
      rw [show o.phase + 1 + 1 = o.phase + 2 by omega, π.rIdx_add_two, hsp c hc]
      exact (BarProtocol.nextRight_of_waitAt (hown c hc)).symm
    · show sl (π.rIdx (o.phase + 1) c) = none
      rw [h.next c hc]; exact BarProtocol.nextRight_over hph _
    · have e1 : π.raised
          { o with phase := o.phase + 1, arrived := [], need := none, late := 0, tested := false,
                   named := if o.need.isSome then o.named ++ [o.phase] else o.named } sl = 0 :=
        BarProtocol.raised_none (h.wait_none hf)
      have e2 : π.spent
          { o with phase := o.phase + 1, arrived := [], need := none, late := 0, tested := false,
                   named := if o.need.isSome then o.named ++ [o.phase] else o.named } sl = 0 := by
        rcases Nat.lt_or_ge (o.phase + 1) π.phases with hlt | hge
        · refine BarProtocol.spent_none_lent fun c hc => ?_
          obtain ⟨u, e | e⟩ := waitAt_true (h.wait_all hf (by omega) _ (π.owner_lt c hc))
          · refine .inl ?_
            show (sl (π.rIdx (o.phase + 1) c)).isNone = false
            rw [h.next c hc, e]; simp [BarProtocol.nextRight, hlt]
          · exact .inr (by rw [BarProtocol.lent_of_pend e]; simp)
        · exact BarProtocol.spent_over hge
      rw [e1, e2]; show o.tx = _; rw [htx0]; rfl
    · -- a right lent to an owner pending at the phase that closed was not issued
      obtain ⟨t, m, e, -⟩ := BarProtocol.pend_of_lent hl
      show sl (π.rIdx (o.phase + 1) c) = none
      rw [h.next c hc, e]; rfl
    · -- no member slot is idle at the next phase: every one waited at the phase that closed
      have e' : sl s = some (.idle t (o.phase + 1)) := e
      exfalso
      rcases Nat.lt_or_ge o.phase π.phases with hlt | hge
      · have := h.wait_all hf hlt s hs; rw [e'] at this; simp [BarSlot.waitAt] at this
      · have := h.bound s hs; rw [e'] at this; simp only [slotIn] at this; omega
    · -- no observer right lapped: every slot, none gone, handed in at the phase that closed, so at
      -- most at an observer right's phase
      intro c t e hc hs he
      obtain ⟨h1, -, h3⟩ := h.lag c t e hc hs he
      have hp : π.obsPhased = true := by
        rcases h.obs c hc with e0 | ⟨t', m, e0⟩ <;> rw [hs] at e0 <;> cases e0
        exact (BarProtocol.obsAt_lt he).1
      obtain ⟨-, hmv, hsl0⟩ := (BarProtocol.obsPhased_iff π).1 hp
      obtain ⟨sg, e0⟩ := Option.isSome_iff_exists.1 (h.some_of_exited (h.moves hmv) hsl0)
      have hw := h.account.full_all hf _ (mem_slotAccounts hsl0 e0) (BarSlot.account_fst _ _)
      have ha := h3 0 sg hsl0 e0
      refine ⟨by show e ≤ o.phase + 1; omega, ?_, fun s sg' hs' hsg' => h3 s sg' hs' hsg'⟩
      show o.phase + 1 ≤ e + 1
      cases sg with
      | idle u m => simp [BarSlot.account] at hw
      | wait u m =>
        simp only [BarSlot.account, Prod.mk.injEq] at hw; simp only [BarSlot.arrivals] at ha
        have := hw.2.1; omega
      | pend u m =>
        simp only [BarSlot.account, Prod.mk.injEq] at hw; simp only [BarSlot.arrivals] at ha
        have := hw.2.1; omega
  · have hset : o.settle = o := by unfold Bar.settle; simp [hf]
    rw [hset]
    exact ⟨h.expected, h.strict, h.out, h.account, h.bound, h.keys, h.gone,
      fun hf' => absurd hf' hf, h.late, h.rights, h.next, h.rights_over, h.tx, h.lent_none, h.obs,
      h.unfreed, h.polls_wait, h.polled, h.moves, h.lag⟩

/-- **Each slot agrees with the phase**, from the counting and the protocol's phases. -/
theorem BarOk.slot (h : BarOk π o sl) : ∀ s, s < π.slots → slotOk π o (sl s) := by
  intro s hs
  have hb := h.bound s hs
  cases e : sl s with
  | none => rw [e] at hb; exact hb
  | some sg =>
    rw [e] at hb
    have := h.account.1 _ (mem_slotAccounts hs e) (BarSlot.account_fst _ _)
    cases sg with
    | idle t m => exact ⟨by simpa [BarSlot.account] using this, hb⟩
    | wait t m => exact ⟨hb, by simpa [BarSlot.account] using this⟩
    | pend t m => exact ⟨hb, by simpa [BarSlot.account] using this⟩

/-- **The arrivals of the phase are the slots waiting at it**, from the counting. -/
theorem BarOk.arrived (h : BarOk π o sl) :
    o.arrived.length = (List.range π.slots).countP fun s => BarSlot.waitAt o.phase (sl s) := by
  rw [h.account.2.2.1, countP_slotAccounts]
  exact countP_eq_of fun s _ => by
    rcases sl s with _ | ⟨t, m⟩ | ⟨t, m⟩ | ⟨t, m⟩ <;> simp [BarSlot.account, BarSlot.waitAt] <;>
      rw [Bool.eq_iff_iff] <;> simp

/-- **The members gone are the slots gone**, from the counting. -/
theorem BarOk.exited (h : BarOk π o sl) :
    o.exited.length = (List.range π.slots).countP fun s => (sl s).isNone := by
  have h2 := h.account.2.1
  rw [h.expected, countP_slotAccounts] at h2
  have := List.length_eq_countP_add_countP (fun s => (sl s).isSome) (l := List.range π.slots)
  rw [List.length_range, countP_eq_of (f := fun s => decide ¬((sl s).isSome = true))
    (g := fun s => (sl s).isNone) fun s _ => by cases sl s <;> simp] at this
  rw [countP_eq_of (g := fun s => (sl s).isSome) fun s _ => by cases sl s <;> simp] at h2
  omega

/-- Before the phases are over, no slot has gone, so no member has. -/
theorem BarOk.exited_nil (h : BarOk π o sl) (hph : o.phase < π.phases) : o.exited = [] := by
  refine List.eq_nil_of_length_eq_zero (h.exited.trans ?_)
  rw [List.countP_eq_zero]; intro t ht hn
  have := h.bound t (List.mem_range.1 ht)
  cases e : sl t with
  | none => rw [e] at this; exact absurd this (Nat.not_le.2 hph)
  | some _ => rw [e] at hn; cases hn

/-- After the phases, no slot waits at the current phase, so nobody has arrived in it. -/
theorem BarOk.arrived_nil (h : BarOk π o sl) (hph : π.phases ≤ o.phase) : o.arrived = [] := by
  refine List.eq_nil_of_length_eq_zero (h.arrived.trans ?_)
  rw [List.countP_eq_zero]; intro t ht hw
  obtain ⟨u, e | e⟩ := waitAt_true hw <;> have := h.slot t (List.mem_range.1 ht) <;>
    rw [e] at this <;> simp only [slotOk] at this <;> omega

/-- **The counting at an arrival**, before the phase closes (`BarAcct.record_arrive`): the slot
handed in, whatever the arrival and the pending count (which the counting does not read). -/
theorem BarOk.arrive_account (h : BarOk π o sl) {s : Nat} {i : Tid} {a : BarArr} {x : Int}
    (hss : s < π.slots) (hs : sl s = some (.idle i o.phase)) :
    BarAcct (slotAccounts o.id (fun s' => if s' = s then some (.wait i o.phase) else sl s') π.slots)
      o.id { o with arrived := o.arrived ++ [(i, a)], tx := x } := by
  have hp := slotAccounts_pick (b := o.id) (sl := sl) hss
  have hu := (slotAccounts_upd (b := o.id) (sl := sl) hss (some (.wait i o.phase))).symm
  simp only [hs, Option.map_some, Option.toList_some, BarSlot.account,
      List.singleton_append] at hp hu
  exact ((h.account.perm hp).record_arrive (i := i) (a := a)).2.perm hu

/-- **The counting at a drop**, before the phase closes (`BarAcct.record_drop`): the slot
gone. -/
theorem BarOk.drop_account (h : BarOk π o sl) {s : Nat} {i : Tid} {n : Nat} (hss : s < π.slots)
    (hs : sl s = some (.idle i n)) :
    BarAcct (slotAccounts o.id (fun s' => if s' = s then none else sl s') π.slots) o.id
      { o with exited := o.exited ++ [i] } := by
  have hp := slotAccounts_pick (b := o.id) (sl := sl) hss
  simp only [hs, Option.map_some, Option.toList_some, BarSlot.account, List.singleton_append] at hp
  exact (h.account.perm hp).record_drop

/-- **A barrier with a member slot not arrived has its arrivals not all in** (`Bar.counted`): the
counting (`BarAcct`) has the barrier expect every slot not gone and count as arrived only those that
wait or are pending at its phase, and an idle slot is neither. Provisional. -/
theorem BarAcct.not_counted {sl : Nat → Option BarSlot} {n : Nat} {o : Bar} {s : Nat} {t : Tid}
    {m : Nat} (h : BarAcct (slotAccounts o.id sl n) o.id o) (hl : o.late = 0) (hss : s < n)
    (hs : sl s = some (.idle t m)) : o.counted = false := by
  have hp := slotAccounts_pick (b := o.id) (sl := sl) hss
  simp only [hs, Option.map_some, Option.toList_some, BarSlot.account,
    List.singleton_append] at hp
  obtain ⟨-, he, ha, hn⟩ := h.perm hp
  generalize slotAccounts o.id (fun t' => if t' = s then none else sl t') n = R at he ha
  have hle : R.countP (fun x => decide (x = (o.id, o.phase, true))) ≤
      R.countP (fun x => decide (x.1 = o.id)) :=
    List.countP_mono_left fun x _ hx => by
      simp only [decide_eq_true_eq] at hx ⊢; rw [hx]
  simp only [List.countP_cons, decide_true, ite_true, Prod.mk.injEq, and_false, decide_false,
    Bool.false_eq_true, ite_false, Nat.add_zero] at he ha
  unfold Bar.counted
  rw [hn, hl]
  simp only [Nat.add_zero, decide_eq_false_iff_not, Nat.not_le]
  omega

/-- **Under the rule an arrival lacks no test it needs** (`Bar.untested`): at a phase after the
first, its slot, idle at the phase, polled the phase before (`BarProtocol.ArrAsks`), and a slot that
polled it left it by a test, which set `Bar.tested` (`BarOk.polled`). Provisional. -/
theorem BarOk.untested_false (h : BarOk π o sl) {s : Nat} {t : Tid} (hss : s < π.slots)
    (hs : sl s = some (.idle t o.phase)) {a : BarArr}
    (hnt : a.needTested = true → 0 < o.phase → π.polls (o.phase - 1) s = true) :
    o.untested a = false := by
  unfold Bar.untested
  cases e : a.needTested
  · rfl
  · by_cases h0 : 0 < o.phase
    · simp [h.polled s t hss h0 (hnt e h0) hs]
    · simp [h0]

/-- **Under the rule an arrival exceeds nothing its phase expects** (`Bar.excess`): its slot, idle at
the phase, is not counted yet, so the phase's arrivals are not all in before it
(`BarAcct.not_counted`). Provisional. -/
theorem BarOk.excess_false (h : BarOk π o sl) {s : Nat} {t : Tid} {m : Nat} (hss : s < π.slots)
    (hs : sl s = some (.idle t m)) {a : BarArr} (hna : a.need = none) : o.excess a = false := by
  unfold Bar.excess
  rw [hna, Option.or_none]
  show (a.noExcess && o.counted) = false
  rw [h.account.not_counted h.late hss hs, Bool.and_false]

/-- Provisional: what a list's entries kept by a test add up to is at most what they all add up
to. -/
theorem BarProtocol.sum_map_ite_le (l : List Nat) (p : Nat → Bool) (f : Nat → Nat) :
    (l.map fun x => if p x then f x else 0).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons]; split <;> omega

/-- **What the slots waiting at a phase raised is at most what they all raise**
(`BarProtocol.upSum`). Provisional. -/
theorem BarProtocol.raised_le (o : Bar) (sl : Nat → Option BarSlot) :
    π.raised o sl ≤ π.upSum o.phase :=
  BarProtocol.sum_map_ite_le _ (fun s => BarSlot.waitAt o.phase (sl s)) (π.up o.phase)

/-- **What the spent rights of a phase lowered is at most what they all lower**, which is what the
slots all raise (`BarProtocol.balanced`). Provisional. -/
theorem BarProtocol.spent_le (o : Bar) (sl : Nat → Option BarSlot) :
    π.spent o sl ≤ π.upSum o.phase := by
  unfold BarProtocol.upSum; rw [π.balanced o.phase]
  exact BarProtocol.sum_map_ite_le _ (fun c => (sl (π.rIdx o.phase c)).isNone &&
    decide (o.phase < π.phases) && !(π.lent o sl c)) (π.down o.phase)

/-- **Under the rule an arrival keeps the pending count within its bound** (`BarArr.txOut`): the
count is what the slots waiting at the phase raised less what the spent rights lowered
(`BarOk.tx`); the arriving slot, idle, adds its own amount, so the count after it lies within
`[-upSum, upSum]` (`BarProtocol.raised_le`, `BarProtocol.spent_le`), inside a bound of at least
`upSum` (`BarProtocol.ArrAsks`). Provisional. -/
theorem BarOk.txOut_false (h : BarOk π o sl) {s : Nat} {t : Tid} (hss : s < π.slots)
    (hs : sl s = some (.idle t o.phase)) {a : BarArr} (htx : a.tx = (π.up o.phase s : Int))
    (hb : ∀ B, a.txBound = some B → π.upSum o.phase ≤ B) : a.txOut (o.tx + a.tx) = false := by
  unfold BarArr.txOut
  cases e : a.txBound with
  | none => rfl
  | some B =>
    have hB := hb B e
    have hw : BarSlot.waitAt o.phase (sl s) = false := by rw [hs]; rfl
    have h1 := BarProtocol.raised_arrive (π := π) (o := o) (sl := sl) (i := t) hss hw
    have h2 := BarProtocol.raised_le (π := π) o
      (fun s' => if s' = s then some (.wait t o.phase) else sl s')
    have h3 := BarProtocol.spent_le (π := π) o sl
    rw [h.tx, htx]
    simp only [decide_eq_false_iff_not, not_or, Int.not_lt]
    omega

/-- **Under the rule an arrival whose thread holds another member slot idle at the phase does not
complete it** (`Bar.full`): that slot is not counted after the arrival either
(`BarAcct.not_counted`). Provisional. -/
theorem BarOk.complete_false (h : BarOk π o sl) {s s' : Nat} {i t : Tid} (hss : s < π.slots)
    (hs : sl s = some (.idle i o.phase)) (hss' : s' < π.slots) (hne : s' ≠ s)
    (hs' : sl s' = some (.idle t o.phase)) {a : BarArr} (har : a.arrives = true)
    (hna : a.need = none) : (o.record i a).full = false := by
  rw [Bar.record_of_arrives o i hna har]
  have hA := h.arrive_account (a := a) (x := o.tx + a.tx) hss hs
  have hc := BarAcct.not_counted
    (o := { o with arrived := o.arrived ++ [(i, a)], tx := o.tx + a.tx })
    (sl := fun s'' => if s'' = s then some (.wait i o.phase) else sl s'') hA h.late hss'
    (show (if s' = s then some (BarSlot.wait i o.phase) else sl s') = some (.idle t o.phase) by
      rw [ite_eq_right hne]; exact hs')
  unfold Bar.full; rw [hc, Bool.and_false]

/-- **An arrival recorded agrees with its slots before the barrier settles**: the arriving member's
slot, idle at the current phase before the phases are over, waits at it, with the phase's key, and
has raised the pending count by the slot's amount (`BarProtocol.raised_arrive`); the rights of the
next phase it owns are issued to its holder (`BarProtocol.arriveSlots`). Provisional. -/
theorem BarOk.arrive_pre (h : BarOk π o sl) {s : Nat} {i : Tid} {a : BarArr}
    (hss : s < π.slots) (hs : sl s = some (.idle i o.phase)) (hph : o.phase < π.phases)
    (hkey : π.strict = true → a.key = π.key o.phase) (hpoll : π.polls o.phase s = false)
    (hgate : π.ObsGateAt o sl) :
    BarPre π { o with arrived := o.arrived ++ [(i, a)], tx := o.tx + π.up o.phase s }
      (π.arriveSlots sl s i o.phase) := by
  have hex := h.exited_nil hph
  have hlt : ∀ t, t < π.slots →
      π.arriveSlots sl s i o.phase t = if t = s then some (.wait i o.phase) else sl t :=
    fun t ht => BarProtocol.arriveSlots_lt ht
  have hacc : slotAccounts o.id (π.arriveSlots sl s i o.phase) π.slots =
      slotAccounts o.id (fun s' => if s' = s then some (.wait i o.phase) else sl s') π.slots :=
    slotAccounts_congr fun t ht => by rw [hlt t ht]
  have hcur : ∀ c, c < π.rights →
      π.arriveSlots sl s i o.phase (π.rIdx o.phase c) = sl (π.rIdx o.phase c) := fun c hc => by
    have : π.rIdx o.phase c ≠ s := by have := π.slots_le_rIdx o.phase c; omega
    simp [BarProtocol.arriveSlots, this, π.issues_cur hc]
  have hlent : ∀ c, c < π.rights → π.lent o (π.arriveSlots sl s i o.phase) c = π.lent o sl c :=
    fun c hc => by
      rw [BarProtocol.lent_congr (sl := fun t => if t = s then some (.wait i o.phase) else sl t) rfl
        (hlt _ (π.owner_lt c hc))]
      exact BarProtocol.lent_upd_np (by simp) (by rw [hs]; simp) c
  refine ⟨h.expected, h.strict, fun s' hs' => ?_, by rw [hacc]; exact h.arrive_account hss hs,
    fun t ht => ?_, fun hst e he => ?_, by simp [hex], h.late, fun c hc => ?_, fun c hc => ?_,
    fun hph' => absurd hph' (Nat.not_le.2 hph), ?_, fun c hc hl' => ?_,
    BarProtocol.obs_of_eq h.obs (fun c => π.arriveSlots_oIdx hss), h.unfreed,
    fun t u m ht hw => ?_, fun t u ht h0 hp hi => ?_, h.moves,
    h.lag.arrive hgate rfl (fun c => π.arriveSlots_oIdx hss) (fun t ht => π.arriveSlots_lt ht) rfl⟩
  · have h1 : s' ≠ s := by omega
    have h2 : π.issues o.phase s s' = false := by
      cases e : π.issues o.phase s s'
      · rfl
      · obtain ⟨-, c, hc, -, rfl⟩ := π.issues_iff.1 e
        exact absurd hs'
          (Nat.not_le.2 (Nat.lt_of_lt_of_le (π.rIdx_lt _ hc) (Nat.le_add_right _ _)))
    simp [BarProtocol.arriveSlots, h1, h2, h.out s' hs']
  · rw [hlt t ht]
    by_cases hts : t = s
    · simp only [hts, ite_true, slotIn]; exact hph
    · simp only [hts, ite_false]; exact h.bound t ht
  · rcases List.mem_append.1 he with he | he
    · exact h.keys hst e he
    · simp at he; subst he; exact hkey (by rw [← h.strict]; exact hst)
  · show π.arriveSlots sl s i o.phase (π.rIdx o.phase c) = none ∨
      ∃ t, π.arriveSlots sl s i o.phase (π.rIdx o.phase c) = some (.idle t o.phase)
    rw [hcur c hc]; exact h.rights c hc
  · show π.arriveSlots sl s i o.phase (π.rIdx (o.phase + 1) c) =
      π.nextRight o (π.arriveSlots sl s i o.phase (π.owner c))
    have hne : π.rIdx (o.phase + 1) c ≠ s := by
      have := π.slots_le_rIdx (o.phase + 1) c; omega
    rw [hlt _ (π.owner_lt c hc)]
    by_cases ho : π.owner c = s
    · rw [ho, ite_eq_left rfl]
      simp only [BarProtocol.arriveSlots, hne, ite_false]
      by_cases hn : o.phase + 1 < π.phases
      · rw [ite_eq_left ((π.issues_next hc).2 ⟨hn, ho⟩)]
        simp [BarProtocol.nextRight, hn]
      · have : π.issues o.phase s (π.rIdx (o.phase + 1) c) = false := by
          cases e : π.issues o.phase s (π.rIdx (o.phase + 1) c)
          · rfl
          · exact absurd ((π.issues_next hc).1 e).1 hn
        rw [this]
        simp only [Bool.false_eq_true, ite_false]
        rw [h.next c hc, ho, hs]
        simp [BarProtocol.nextRight, hn]
    · rw [ite_eq_right ho]
      have : π.issues o.phase s (π.rIdx (o.phase + 1) c) = false := by
        cases e : π.issues o.phase s (π.rIdx (o.phase + 1) c)
        · rfl
        · exact absurd ((π.issues_next hc).1 e).2 ho
      simp only [BarProtocol.arriveSlots, hne, this, ite_false, Bool.false_eq_true]
      exact h.next c hc
  · show o.tx + (π.up o.phase s : Int) =
      (π.raised o (π.arriveSlots sl s i o.phase) : Int) - π.spent o (π.arriveSlots sl s i o.phase)
    have hw : BarSlot.waitAt o.phase (sl s) = false := by rw [hs]; rfl
    have hr : π.raised o (π.arriveSlots sl s i o.phase) =
        π.raised o (fun s' => if s' = s then some (.wait i o.phase) else sl s') :=
      BarProtocol.raised_congr rfl fun t ht => by rw [hlt t ht]
    have hsp : π.spent o (π.arriveSlots sl s i o.phase) = π.spent o sl :=
      BarProtocol.spent_congr rfl (fun c hc => by rw [hcur c hc]) fun c hc => hlent c hc
    rw [hr, BarProtocol.raised_arrive hss hw, hsp, h.tx]
    omega
  · change π.lent o _ c = true at hl'
    rw [hlent c hc] at hl'; rw [hcur c hc]; exact h.lent_none c hc hl'
  · rw [BarProtocol.arriveSlots_lt ht] at hw
    by_cases hts : t = s
    · subst hts; rw [ite_eq_left rfl] at hw; cases hw; exact hpoll
    · rw [ite_eq_right hts] at hw; exact h.polls_wait t u m ht hw
  · rw [BarProtocol.arriveSlots_lt ht] at hi
    by_cases hts : t = s
    · rw [hts, ite_eq_left rfl] at hi; cases hi
    · rw [ite_eq_right hts] at hi; exact h.polled t u ht h0 hp hi

/-- **An arrival keeps the agreement**: the arriving member's slot was idle at the current phase,
before the phases are over, with the phase's key; the counting follows `BarAcct`'s, the pending
count rises by the slot's amount, and the rights of the next phase the slot owns are issued to its
holder (`BarOk.arrive_pre`, `BarPre.settle`). Provisional: the hypothesis `hgate` (CONTRIBUTING,
"Stability tiers"); at the default of `BarProtocol.obsGate`, `false`, its own default fills it from
`BarOk.obs` (`BarProtocol.gate_of_obs`). -/
theorem BarOk.arrive (h : BarOk π o sl) {s : Nat} {i : Tid} {a : BarArr}
    (hss : s < π.slots) (hs : sl s = some (.idle i o.phase)) (hph : o.phase < π.phases)
    (hkey : π.strict = true → a.key = π.key o.phase) (hpoll : π.polls o.phase s = false)
    (hgate : π.ObsGateAt o sl := by exact BarProtocol.gate_of_obs h.obs) :
    BarOk π ({ o with arrived := o.arrived ++ [(i, a)], tx := o.tx + π.up o.phase s } : Bar).settle
      (π.arriveSlots sl s i o.phase) :=
  (h.arrive_pre hss hs hph hkey hpoll hgate).settle

/-- **A completion recorded agrees with its slots before the barrier settles**: the right of the
open phase, unspent, is spent, and has lowered the pending count by its amount
(`BarProtocol.spent_spend`); nothing else changes. Provisional. -/
theorem BarOk.spend_pre (h : BarOk π o sl) {c : Nat} {i : Tid} (hc : c < π.rights)
    (hs : sl (π.rIdx o.phase c) = some (.idle i o.phase)) :
    BarPre π { o with tx := o.tx + -(π.down o.phase c : Int) }
      (fun s' => if s' = π.rIdx o.phase c then none else sl s') := by
  have hph : o.phase < π.phases := by
    rcases Nat.lt_or_ge o.phase π.phases with hlt | hge
    · exact hlt
    · rw [h.rights_over hge c hc] at hs; cases hs
  have hne : ∀ s, s < π.slots → s ≠ π.rIdx o.phase c := fun s hs => by
    have := π.slots_le_rIdx o.phase c; omega
  have hacc : slotAccounts o.id (fun s' => if s' = π.rIdx o.phase c then none else sl s')
      π.slots = slotAccounts o.id sl π.slots :=
    slotAccounts_congr fun s hs => by simp only [hne s hs, ite_false]
  have hlent : ∀ c', c' < π.rights →
      π.lent o (fun s' => if s' = π.rIdx o.phase c then none else sl s') c' = π.lent o sl c' :=
    fun c' hc' => BarProtocol.lent_congr rfl (by simp only [hne _ (π.owner_lt c' hc'), ite_false])
  have hl : π.lent o sl c = false := by
    cases e : π.lent o sl c
    · rfl
    · rw [h.lent_none c hc e] at hs; cases hs
  refine ⟨h.expected, h.strict, fun s' hs' => ?_, ?_, fun t ht => ?_, h.keys,
    fun t ht s' sg hlt hs' => ?_, h.late, fun c' hc' => ?_, fun c' hc' => ?_, fun hph' => ?_, ?_,
    fun c' hc' hl' => ?_,
    BarProtocol.obs_upd (π.rIdx_lt o.phase hc) h.obs, h.unfreed,
    fun t u m ht hw => h.polls_wait t u m ht (by rwa [ite_eq_right (hne t ht)] at hw),
    fun t u ht h0 hp hi => h.polled t u ht h0 hp (by rwa [ite_eq_right (hne t ht)] at hi), h.moves,
    h.lag.upd rfl (π.rIdx_lt o.phase hc) fun _ e => by cases e⟩
  · by_cases e : s' = π.rIdx o.phase c
    · simp [e]
    · simp only [e, ite_false]; exact h.out s' hs'
  · have := h.account; rw [← hacc] at this; exact this
  · simp only [hne t ht, ite_false]; exact h.bound t ht
  · by_cases e : s' = π.rIdx o.phase c
    · simp [e] at hs'
    · simp only [e, ite_false] at hs'; exact h.gone t ht s' sg hlt hs'
  · show (if π.rIdx o.phase c' = π.rIdx o.phase c then none else sl (π.rIdx o.phase c')) = none ∨
      ∃ t, (if π.rIdx o.phase c' = π.rIdx o.phase c then none else sl (π.rIdx o.phase c')) =
        some (.idle t o.phase)
    by_cases e : c' = c
    · subst e; exact .inl (by simp)
    · have : π.rIdx o.phase c' ≠ π.rIdx o.phase c := fun e' => e (π.rIdx_inj e')
      simp only [this, ite_false]; exact h.rights c' hc'
  · show (if π.rIdx (o.phase + 1) c' = π.rIdx o.phase c then none
        else sl (π.rIdx (o.phase + 1) c')) =
      π.nextRight o (if π.owner c' = π.rIdx o.phase c then none else sl (π.owner c'))
    rw [ite_eq_right (π.rIdx_ne_succ hc' hc), ite_eq_right (hne _ (π.owner_lt c' hc'))]
    exact h.next c' hc'
  · exact absurd hph' (by show ¬ π.phases ≤ o.phase; omega)
  · show o.tx + -(π.down o.phase c : Int) =
      (π.raised o (fun s' => if s' = π.rIdx o.phase c then none else sl s') : Int) -
        π.spent o (fun s' => if s' = π.rIdx o.phase c then none else sl s')
    have hr : π.raised o (fun s' => if s' = π.rIdx o.phase c then none else sl s') =
        π.raised o sl :=
      BarProtocol.raised_congr rfl fun s hs => by simp only [hne s hs, ite_false]
    rw [hr, BarProtocol.spent_spend hc hph (by rw [hs]; rfl) hl, h.tx]
    omega
  · change π.lent o (fun s' => if s' = π.rIdx o.phase c then none else sl s') c' = true at hl'
    rw [hlent c' hc'] at hl'
    show (if π.rIdx o.phase c' = π.rIdx o.phase c then none else sl (π.rIdx o.phase c')) = none
    split
    · rfl
    · exact h.lent_none c' hc' hl'

/-- **A completion keeps the agreement**: its thread holds an unspent right of the open phase; the
right is spent and the pending count lowered by its amount, and the phase closes if that completes
it (`BarOk.spend_pre`, `BarPre.settle`). Provisional. -/
theorem BarOk.spend (h : BarOk π o sl) {c : Nat} {i : Tid} (hc : c < π.rights)
    (hs : sl (π.rIdx o.phase c) = some (.idle i o.phase)) :
    BarOk π ({ o with tx := o.tx + -(π.down o.phase c : Int) } : Bar).settle
      (fun s' => if s' = π.rIdx o.phase c then none else sl s') :=
  (h.spend_pre hc hs).settle

/-- **Under the rule a completion keeps the pending count within its bound** (`BarArr.txOut`): with
the right spent, the count is what the slots waiting at the phase raised less what the spent rights
lowered, this one included (`BarOk.spend_pre`), so it lies within `[-upSum, upSum]`
(`BarProtocol.raised_le`, `BarProtocol.spent_le`), inside a bound of at least `upSum`.
Provisional. -/
theorem BarOk.spend_txOut_false (h : BarOk π o sl) {c : Nat} {i : Tid} (hc : c < π.rights)
    (hs : sl (π.rIdx o.phase c) = some (.idle i o.phase)) {a : BarArr}
    (htx : a.tx = -(π.down o.phase c : Int))
    (hb : ∀ B, a.txBound = some B → π.upSum o.phase ≤ B) : a.txOut (o.tx + a.tx) = false := by
  unfold BarArr.txOut
  cases e : a.txBound with
  | none => rfl
  | some B =>
    have hB := hb B e
    have hp := (h.spend_pre hc hs).tx
    have h2 := BarProtocol.raised_le (π := π)
      ({ o with tx := o.tx + -(π.down o.phase c : Int) } : Bar)
      (fun s' => if s' = π.rIdx o.phase c then none else sl s')
    have h3 := BarProtocol.spent_le (π := π)
      ({ o with tx := o.tx + -(π.down o.phase c : Int) } : Bar)
      (fun s' => if s' = π.rIdx o.phase c then none else sl s')
    dsimp only at hp h2 h3
    rw [htx]
    simp only [decide_eq_false_iff_not, not_or, Int.not_lt]
    omega

/-- **A leave keeps the agreement**: the slot waited at a completed phase, the one before the
current one, and is idle at the current one. -/
theorem BarOk.leave (h : BarOk π o sl) {s : Nat} {i : Tid} {n : Nat}
    (hs : sl s = some (.wait i n)) (hn : n < o.phase) :
    BarOk π o (fun s' => if s' = s then some (.idle i (n + 1)) else sl s') := by
  have hss := h.wait_lt hs
  have hp := slotAccounts_pick (b := o.id) (sl := sl) hss
  have hu := (slotAccounts_upd (b := o.id) (sl := sl) hss (some (.idle i (n + 1)))).symm
  simp only [hs, Option.map_some, Option.toList_some, BarSlot.account,
      List.singleton_append] at hp hu
  have hne : ∀ m c, π.rIdx m c ≠ s := fun m c => by have := π.slots_le_rIdx m c; omega
  have hr : π.raised o (fun s' => if s' = s then some (.idle i (n + 1)) else sl s') =
      π.raised o sl := BarProtocol.raised_congr rfl fun t _ => by
    by_cases hts : t = s
    · subst hts; rw [hs]; simp [BarSlot.waitAt, Nat.ne_of_lt hn]
    · simp only [hts, ite_false]
  have hlent : ∀ c, π.lent o (fun s' => if s' = s then some (.idle i (n + 1)) else sl s') c =
      π.lent o sl c := BarProtocol.lent_upd_np (by simp) (by rw [hs]; simp)
  have hsp : π.spent o (fun s' => if s' = s then some (.idle i (n + 1)) else sl s') =
      π.spent o sl := BarProtocol.spent_congr rfl (fun c _ => by
    simp only [hne, ite_false]) fun c _ => hlent c
  refine ⟨h.expected, h.strict, fun s' hs' => ?_, ((h.account.perm hp).leave hn).2.perm hu,
    fun t ht => ?_, h.keys, ?_, ?_, h.late, fun c hc => ?_, fun c hc => ?_, fun hph c hc => ?_,
    by rw [hr, hsp]; exact h.tx, fun c hc hl => ?_,
    BarProtocol.obs_upd (by omega) h.obs, h.unfreed, fun t u m ht hw => ?_,
    fun t u ht h0 hp hi => ?_, h.moves,
    h.lag.upd rfl (by omega) fun _ e _ => by cases e; exact ⟨_, hs, Nat.le_refl _⟩⟩
  · have : s' ≠ s := by omega
    simp [this, h.out s' hs']
  · by_cases hts : t = s
    · have := h.bound s hss; rw [hs] at this
      simp only [hts, ite_true, slotIn]; exact this
    · simp only [hts, ite_false]; exact h.bound t ht
  · intro t ht s' sg hlt hs'
    by_cases hts : s' = s
    · simp only [hts, ite_true, Option.some.injEq] at hs'; subst hs'
      simpa [BarSlot.who] using h.gone t ht s _ (by omega) hs
    · simp only [hts, ite_false] at hs'; exact h.gone t ht s' sg hlt hs'
  · intro hf; have := h.full hf s hss; rw [hs] at this; cases this
  · simp only [hne, ite_false]; exact h.rights c hc
  · simp only [hne, ite_false]
    rw [h.next c hc]
    by_cases ho : π.owner c = s
    · rw [ho, hs, ite_eq_left rfl]
      simp [BarProtocol.nextRight, Nat.ne_of_lt hn]
    · rw [ite_eq_right ho]
  · simp only [hne, ite_false]; exact h.rights_over hph c hc
  · rw [hlent c] at hl; simp only [hne, ite_false]; exact h.lent_none c hc hl
  · by_cases hts : t = s
    · rw [hts, ite_eq_left rfl] at hw; cases hw
    · rw [ite_eq_right hts] at hw; exact h.polls_wait t u m ht hw
  · by_cases hts : t = s
    · rw [hts, ite_eq_left rfl] at hi
      simp only [Option.some.injEq, BarSlot.idle.injEq] at hi
      obtain ⟨-, hn1⟩ := hi
      rw [hts, show o.phase - 1 = n by omega, h.polls_wait s i n hss hs] at hp; cases hp
    · rw [ite_eq_right hts] at hi; exact h.polled t u ht h0 hp hi

/-- **A drop keeps the agreement**: the slot was idle at the current phase, with every phase over,
and was its holder's only slot of the barrier; it goes, and the barrier counts its holder gone. -/
theorem BarOk.drop (h : BarOk π o sl) {s : Nat} {i : Tid} (hs : sl s = some (.idle i o.phase))
    (hph : o.phase = π.phases) (honly : ∀ s' sg, s' ≠ s → sl s' = some sg → sg.who ≠ i)
    (hmv : π.moves = false) :
    BarOk π ({ o with exited := o.exited ++ [i] }.settle)
      (fun s' => if s' = s then none else sl s') := by
  have harr := h.arrived_nil (Nat.le_of_eq hph.symm)
  have hss : s < π.slots := h.last_lt (by rw [← hph]; exact hs)
  have hA := (h.drop_account hss hs).settle
  have hge : π.phases ≤ ({ o with exited := o.exited ++ [i] } : Bar).settle.phase := by
    have := Bar.phase_le_settle { o with exited := o.exited ++ [i] }; simp only at this; omega
  have hbd : ∀ t, t < π.slots → slotIn π ({ o with exited := o.exited ++ [i] } : Bar).settle
      (if t = s then none else sl t) := fun t ht => by
    by_cases hts : t = s
    · simp only [hts, ite_true, slotIn]; exact hge
    · simp only [hts, ite_false]; exact slotIn_mono (Bar.phase_le_settle _) (h.bound t ht)
  have hne : ∀ m c, π.rIdx m c ≠ s := fun m c => by have := π.slots_le_rIdx m c; omega
  have hnone : ∀ m c, c < π.rights → (if π.rIdx m c = s then none else sl (π.rIdx m c)) = none :=
    fun m c hc => by rw [ite_eq_right (hne m c)]; exact h.rights_none (Nat.le_of_eq hph.symm) m hc
  refine ⟨by simp [h.expected], by simp [h.strict], fun s' hs' => ?_, by simpa using hA,
    hbd, fun _ e he => ?_, fun t ht s' sg hlt hs' => ?_,
    fun hf => slotAccounts_gone (b := o.id) ?_,
    Bar.settle_late_of h.late, fun c hc => .inl (hnone _ c hc), fun c hc => ?_,
    fun _ c hc => hnone _ c hc, ?_, fun c hc _ => hnone _ c hc,
    BarProtocol.obs_upd (by omega) h.obs, by rw [Bar.settle_freed]; exact h.unfreed,
    fun t u m ht hw => ?_, fun t u ht h0 hp hi => ?_, fun hm => (by rw [hmv] at hm; cases hm),
    BarProtocol.ObsLag.of_moves hmv (BarProtocol.obs_upd (by omega) h.obs)⟩
  · by_cases hts : s' = s <;> simp [hts, h.out s' hs']
  · rcases Bar.settle_cases { o with exited := o.exited ++ [i] } with h0 | ⟨-, ha'⟩
    · rw [h0] at he; cases he
    · rw [ha'] at he; simp [harr] at he
  · by_cases hts : s' = s
    · simp [hts] at hs'
    · simp only [hts, ite_false] at hs'
      rw [Bar.settle_exited] at ht
      rcases List.mem_append.1 ht with ht | ht
      · exact h.gone t ht s' sg hlt hs'
      · simp at ht; subst ht; exact honly s' sg hts hs'
  · exact hA.full_gone hf (Bar.settle_full hf)
  · rw [hnone _ c hc]; exact (BarProtocol.nextRight_over (by omega) _).symm
  · rw [BarProtocol.raised_over hge hbd, BarProtocol.spent_over hge, Bar.settle_tx]
    show o.tx = _
    rw [h.tx, BarProtocol.raised_over (Nat.le_of_eq hph.symm) h.bound,
      BarProtocol.spent_over (Nat.le_of_eq hph.symm)]
  · by_cases hts : t = s
    · rw [hts, ite_eq_left rfl] at hw; cases hw
    · rw [ite_eq_right hts] at hw; exact h.polls_wait t u m ht hw
  · -- no slot is idle past the phases, and before the barrier settles none is idle above them
    by_cases hts : t = s
    · rw [hts, ite_eq_left rfl] at hi; cases hi
    · rw [ite_eq_right hts] at hi
      have hb := h.bound t ht; rw [hi] at hb; simp only [slotIn] at hb
      rcases Bar.settle_phase { o with exited := o.exited ++ [i] } with e | e
      · have hso : ({ o with exited := o.exited ++ [i] } : Bar).settle =
            { o with exited := o.exited ++ [i] } := by
          unfold Bar.settle; split
          · rename_i hf; exfalso; simp [Bar.settle, hf] at e
          · rfl
        rw [hso] at hi h0 hp ⊢; exact h.polled t u ht h0 hp hi
      · simp only at e; omega

/-- **A new barrier agrees with its protocol**, every slot and every completion right of phase `0`
idle at phase `0`, held by its creator, whether it keeps exit order or not; its counting is
`BarAcct.create`'s, no right of phase `1` is issued yet, and its pending count is `0`, nothing
raised and nothing spent. -/
theorem BarOk.create {b i : Tid} {π : BarProtocol Blk Loc Cell Info} {eo : Bool} :
    BarOk π (Bar.mk' b π.slots π.strict eo) (π.startSlots i) := by
  have hl : slotAccounts b (π.startSlots i) π.slots = List.replicate π.slots (b, 0, false) := by
    rw [slotAccounts_congr (sl := fun _ => some (.idle i 0)) fun s hs => by
      rw [π.startSlots_lt (by omega)]]
    simp [slotAccounts, BarSlot.account, List.filterMap_eq_map', List.map_const']
  have e1 : π.raised (Bar.mk' b π.slots π.strict eo) (π.startSlots i) = 0 :=
    BarProtocol.raised_none fun s hs => by rw [π.startSlots_lt (by omega)]; rfl
  have e2 : π.spent (Bar.mk' b π.slots π.strict eo) (π.startSlots i) = 0 := by
    unfold BarProtocol.spent
    rw [List.map_congr_left (g := fun _ => 0) fun c hc => by
      have hc' := List.mem_range.1 hc
      rw [show (Bar.mk' b π.slots π.strict eo).phase = 0 from rfl, BarProtocol.rIdx_zero,
        π.startSlots_lt (by omega)]
      rfl]
    exact BarProtocol.sum_map_zero _
  have hph : (Bar.mk' b π.slots π.strict eo).phase = 0 := rfl
  refine ⟨rfl, rfl, fun s hs => π.startSlots_out hs, ?_, fun s hs => ?_, by simp [Bar.mk'],
    by simp [Bar.mk'], fun hf s hs => ?_, rfl,
    fun c hc => .inr ⟨i, by rw [hph, BarProtocol.rIdx_zero, π.startSlots_lt (by omega)]⟩,
    fun c hc => ?_, fun hph' c hc => ?_, by rw [e1, e2]; rfl, fun c hc hl => ?_,
    fun c hc => .inr ⟨i, 0, π.startSlots_oIdx hc⟩, rfl,
    fun s t m hs hw => absurd hw (by rw [π.startSlots_lt (by omega)]; simp),
    fun _ _ _ h0 => absurd h0 (Nat.lt_irrefl 0), fun _ => rfl, fun c t e hc hs he => ?_⟩
  · show BarAcct (slotAccounts b _ π.slots) b _
    rw [hl]
    simpa using BarAcct.create (Rs := []) (b := b) (n := π.slots) (st := π.strict) (eo := eo)
      (by simp)
  · rw [π.startSlots_lt (by omega)]; exact Nat.zero_le _
  · simp [Bar.full, Bar.counted, Bar.mk'] at hf; omega
  · have h1 : π.rIdx (0 + 1) c = π.slots + π.rights + c := by simp [BarProtocol.rIdx]
    have h2 := π.owner_lt c hc
    rw [hph, h1, π.startSlots_mid (by omega) (by omega), π.startSlots_lt (by omega)]
    rfl
  · have := π.rights_phases (by omega); rw [hph] at hph'; omega
  · rw [BarProtocol.lent_of_not_pend fun t n => by
      rw [π.startSlots_lt (by have := π.owner_lt c hc; omega)]; exact fun h => by cases h] at hl
    cases hl
  · -- a new barrier's observer rights are at phase `0`, its slots idle at it
    rw [π.startSlots_oIdx hc] at hs; cases hs
    have e0 := (BarProtocol.obsAt_lt he).2
    refine ⟨by omega, by omega, fun s sg hs' hsg => ?_⟩
    rw [π.startSlots_lt (by omega)] at hsg; cases hsg; exact Nat.zero_le _

end BarOkMoves

/-! ### What barrier phases carry: the ghost moves -/

section CarryMoves

variable {π : BarProtocol Blk Loc Cell Info} {o o' : Bar} {sl sl' : Nat → Option BarSlot}

/-- **What a barrier holds reads its slots and its banks of rights only**, not its observer
rights. Provisional. -/
theorem BarProtocol.holds_low (h : ∀ s, s < π.slots + 2 * π.rights → sl' s = sl s) :
    π.holds o sl' = π.holds o sl := by
  unfold BarProtocol.holds
  congr 1
  · exact sepAll_congr fun s hs => by rw [h s (by have := List.mem_range.1 hs; omega)]
  · refine sepAll_congr fun c hc => ?_
    have hc' := List.mem_range.1 hc
    rw [BarProtocol.lent_congr (o' := o) rfl (h _ (by have := π.owner_lt c hc'; omega)),
      h _ (π.rIdx_lt _ hc')]

/-- **A barrier agrees with entries changed past its banks of rights only**, given the observer
rights' entries after the change and that none is lapped: the rest of the agreement reads the
slots and the banks. Provisional. -/
theorem BarOk.of_low (h : BarOk π o sl)
    (hlow : ∀ s, s < π.slots + 2 * π.rights → sl' s = sl s)
    (hout : ∀ s, π.slots + 2 * π.rights + π.observers ≤ s → sl' s = none)
    (hobs : ∀ c, c < π.observers → sl' (π.oIdx c) = none ∨
      ∃ t m, sl' (π.oIdx c) = some (.idle t (π.obsAt m)))
    (hlag : π.ObsLag o sl') : BarOk π o sl' := by
  have hslots : ∀ s, s < π.slots → sl' s = sl s := fun s hs => hlow s (by omega)
  have hacct : slotAccounts o.id sl' π.slots = slotAccounts o.id sl π.slots :=
    slotAccounts_congr fun s hs => by rw [hslots s hs]
  have hl : ∀ c, c < π.rights → π.lent o sl' c = π.lent o sl c := fun c hc =>
    BarProtocol.lent_congr rfl (hslots _ (π.owner_lt c hc))
  have hr : π.raised o sl' = π.raised o sl :=
    BarProtocol.raised_congr rfl fun s hs => by rw [hslots s hs]
  have hsp : π.spent o sl' = π.spent o sl :=
    BarProtocol.spent_congr rfl (fun c hc => by rw [hlow _ (π.rIdx_lt _ hc)]) hl
  exact ⟨h.expected, h.strict, hout, by rw [hacct]; exact h.account,
    fun s hs => by rw [hslots s hs]; exact h.bound s hs, h.keys,
    fun t ht s sg hs hsg => h.gone t ht s sg hs (by rw [← hlow s hs]; exact hsg),
    fun hf s hs => by rw [hslots s hs]; exact h.full hf s hs, h.late,
    fun c hc => by rw [hlow _ (π.rIdx_lt _ hc)]; exact h.rights c hc,
    fun c hc => by rw [hlow _ (π.rIdx_lt _ hc), hslots _ (π.owner_lt c hc)]; exact h.next c hc,
    fun hph c hc => by rw [hlow _ (π.rIdx_lt _ hc)]; exact h.rights_over hph c hc,
    by rw [hr, hsp]; exact h.tx,
    fun c hc hlc => by
      rw [hlow _ (π.rIdx_lt _ hc)]; exact h.lent_none c hc (by rw [← hl c hc]; exact hlc),
    hobs, h.unfreed,
    fun s t m hs hw => h.polls_wait s t m hs (by rw [← hslots s hs]; exact hw),
    fun s t hs h0 hp hi => h.polled s t hs h0 hp (by rw [← hslots s hs]; exact hi), h.moves, hlag⟩

/-- **A barrier agrees with entries changed past its banks of rights only**, each an observer right
held idle at its entry (`BarProtocol.obsAt`), or gone (`BarOk.obs`). Provisional. -/
theorem BarOk.obs_change (h : BarOk π o sl)
    (hsl : ∀ s, sl' s = sl s ∨ (π.slots + 2 * π.rights ≤ s ∧
      s < π.slots + 2 * π.rights + π.observers ∧
      (sl' s = none ∨ ∃ t, sl' s = some (.idle t (π.phases + 1))))) : BarOk π o sl' := by
  have hlow : ∀ s, s < π.slots + 2 * π.rights → sl' s = sl s := fun s hs => by
    rcases hsl s with e | ⟨e, -⟩
    · exact e
    · omega
  refine h.of_low hlow (fun s hs => ?_) (fun c hc => ?_) ?_
  · rcases hsl s with e | ⟨-, e, -⟩
    · rw [e]; exact h.out s hs
    · omega
  · rcases hsl (π.oIdx c) with e | ⟨-, -, e | ⟨t, e⟩⟩
    · rw [e]; exact h.obs c hc
    · exact .inl e
    · exact .inr ⟨t, π.phases, by rw [BarProtocol.obsAt_of_le (Nat.le_refl _)]; exact e⟩
  · refine h.lag.frame rfl (fun c t e hc hs he => ?_)
      (fun s sg hs hsg => ⟨sg, by rw [← hlow s (by omega)]; exact hsg, Nat.le_refl _⟩)
    rcases hsl (π.oIdx c) with e' | ⟨-, -, e' | ⟨t', e'⟩⟩
    · rw [e'] at hs; exact ⟨t, hs⟩
    · rw [e'] at hs; cases hs
    · rw [e'] at hs; cases hs; omega

/-- **An observer right moved on a phase** (its holder's test found its phase completed): the
barrier agrees with the right at the next phase, or past every phase after the last, held by the
tester. Provisional. -/
theorem BarOk.obs_step (h : BarOk π o sl) {c : Nat} {t i : Tid} {n : Nat} (hc : c < π.observers)
    (hs : sl (π.oIdx c) = some (.idle t n)) (hn : n < π.phases) (hlt : n < o.phase) :
    BarOk π o (fun s' => if s' = π.oIdx c then some (.idle i (π.obsAt (n + 1))) else sl s') := by
  generalize hdef : (fun s' => if s' = π.oIdx c then some (BarSlot.idle i (π.obsAt (n + 1)))
    else sl s') = sl'
  have hsl' : ∀ s', sl' s' = if s' = π.oIdx c then some (.idle i (π.obsAt (n + 1))) else sl s' :=
    fun s' => by rw [← hdef]
  have hne : ∀ s, s < π.slots + 2 * π.rights → s ≠ π.oIdx c := fun s hs' => by
    have := π.banks_le_oIdx c; omega
  obtain ⟨-, hl2, hl3⟩ := h.lag c t n hc hs hn
  have hoc : π.oIdx c = π.slots + 2 * π.rights + c := rfl
  refine h.of_low (fun s hs' => by rw [hsl', ite_eq_right (hne s hs')]) (fun s hs' => ?_)
    (fun c' hc' => ?_) ?_
  · rw [hsl', ite_eq_right (by omega)]; exact h.out s hs'
  · rw [hsl']
    by_cases e : π.oIdx c' = π.oIdx c
    · rw [ite_eq_left e]; exact .inr ⟨i, n + 1, rfl⟩
    · rw [ite_eq_right e]; exact h.obs c' hc'
  · intro c' t' e hc' hs' he
    rw [hsl'] at hs'
    by_cases e' : π.oIdx c' = π.oIdx c
    · rw [ite_eq_left e'] at hs'; cases hs'
      have e1 := (BarProtocol.obsAt_lt he).2
      rw [e1] at he ⊢
      refine ⟨by omega, by omega, fun s sg hs₁ hsg => ?_⟩
      rw [hsl', ite_eq_right (hne s (by omega))] at hsg
      have := hl3 s sg hs₁ hsg; omega
    · rw [ite_eq_right e'] at hs'
      obtain ⟨h1, h2, h3⟩ := h.lag c' t' e hc' hs' he
      refine ⟨h1, h2, fun s sg hs₁ hsg => ?_⟩
      rw [hsl', ite_eq_right (hne s (by omega))] at hsg
      exact h3 s sg hs₁ hsg

/-- **No observer right is lapped** (`BarOk.lag`): an observer right at a phase before the last
has the barrier at that phase or the next, so that a test selecting that phase answers whether it
has completed (`BarSel.answer_of_selects`). Provisional. -/
theorem BarOk.obs_lag (h : BarOk π o sl) {c : Nat} {t : Tid} {n : Nat} (hc : c < π.observers)
    (hs : sl (π.oIdx c) = some (.idle t n)) (hn : n < π.phases) :
    n = o.phase ∨ n + 1 = o.phase := by
  obtain ⟨h1, h2, -⟩ := h.lag c t n hc hs hn; omega

/-- **A tester's level rule read on the ghost state**: the level rule at level `lv` in a thread's
view, but at its entry `s` of barrier `b` (`BarView.LevelOk`, as a test asks: a member's at its
pending slot, an observer's at its right), puts every other idle entry of the thread whose phases
are not over, and every other pending one at its next phase when not over, above `lv`: the form of
the level rule `BarsOk.level` and `BarsOk.level_pend` take, for a thread that spins at its test.
Provisional. -/
theorem BarGhost.levelOk_slots {bg : BarGhost Blk Loc Cell Info} {t b : Tid} {s lv : Nat}
    (hl : (bg.view t).LevelOk b s lv) :
    (∀ b' s' n' (π' : BarProtocol Blk Loc Cell Info), ¬ (b' = b ∧ s' = s) →
      bg.slot b' s' = some (.idle t n') → bg.protocol b' = some π' → n' < π'.phases →
        lv < π'.level n') ∧
    (∀ b' s' n' (π' : BarProtocol Blk Loc Cell Info), ¬ (b' = b ∧ s' = s) →
      bg.slot b' s' = some (.pend t n') → bg.protocol b' = some π' → n' + 1 < π'.phases →
        lv < π'.level (n' + 1)) := by
  refine ⟨fun b' s' n' π' hne hs hp hn => ?_, fun b' s' n' π' hne hs hp hn => ?_⟩
  · have hv : bg.view t b' s' = some (π', n') := by
      rw [BarGhost.view_of hp hs]; simp [BarSlot.who, BarSlot.entry]
    have := hl b' s' π' n' hne hv (by rw [BarProtocol.nextAt_of_lt (by omega)]; exact hn)
    rwa [BarProtocol.nextAt_of_lt (by omega)] at this
  · have hv : bg.view t b' s' = some (π', π'.phases + 2 + n') := by
      rw [BarGhost.view_of hp hs]; simp [BarSlot.who, BarSlot.entry]
    have := hl b' s' π' _ hne hv (by rw [BarProtocol.nextAt_pend]; exact hn)
    rwa [BarProtocol.nextAt_pend] at this

/-- **The observer gate read on the ghost state** (`BarProtocol.ObsGateAt`), from the gate on the
arriving thread's view (`BarProtocol.ObsGate`): every observer right at a phase before the last is
the thread's, at the arrival's phase or later. Provisional. -/
theorem BarOk.obsGateAt_of_view {bg : BarGhost Blk Loc Cell Info} {b i : Tid}
    (h : BarOk π o (bg.slot b)) (hg : π.ObsGate (bg.view i) b o.phase) :
    π.ObsGateAt o (bg.slot b) := by
  intro h0 c t e hc hs he
  rcases h.obs c hc with e0 | ⟨t', m, e0⟩ <;> rw [hs] at e0 <;> cases e0
  obtain ⟨hp, -⟩ := BarProtocol.obsAt_lt he
  obtain ⟨e', hv, hle⟩ := hg hp h0 c hc
  obtain ⟨-, sg, hsl, -, hent⟩ := BarGhost.view_eq_some hv
  rw [hs] at hsl; cases hsl
  simp only [BarSlot.entry] at hent; omega

/-- **An entry at the observer rights' place in a view** (`π.phases + 1`, past every phase and
below the pending entries) is an observer right: past the banks of rights, idle past every
phase. Provisional. -/
theorem BarOk.obs_of_entry (h : BarOk π o sl) {s : Nat} {sg : BarSlot} (hs : sl s = some sg)
    (he : sg.entry π = π.phases + 1) :
    π.slots + 2 * π.rights ≤ s ∧ s < π.slots + 2 * π.rights + π.observers ∧
      ∃ t, sg = .idle t (π.phases + 1) := by
  rcases Nat.lt_or_ge s (π.slots + 2 * π.rights) with hr | hr
  · exfalso
    rcases Nat.lt_or_ge s π.slots with hss | hss
    · have := h.slot s hss; rw [hs] at this
      cases sg with
      | idle t m => simp only [BarSlot.entry] at he; simp only [slotOk] at this; omega
      | wait t m => simp only [BarSlot.entry] at he; simp only [slotOk] at this; omega
      | pend t m => simp only [BarSlot.entry] at he; omega
    · obtain ⟨c, t, -, (⟨-, e, hph⟩ | ⟨-, e, hph, -⟩)⟩ := h.right_entry hs hss hr <;>
        subst e <;> simp only [BarSlot.entry] at he <;> omega
  · obtain ⟨c, t, m, hc, e, rfl⟩ := h.obs_entry hs hr
    simp only [BarSlot.entry] at he
    exact ⟨hr, by unfold BarProtocol.oIdx at e; omega, t, by rw [he]⟩

/-- Provisional: no slot of a barrier waits at the phase after its open one. -/
theorem BarOk.not_wait_succ (h : BarOk π o sl) {s : Nat} (hs : s < π.slots) :
    BarSlot.waitAt (o.phase + 1) (sl s) = false := by
  have := h.slot s hs
  cases e : sl s with
  | none => rfl
  | some sg =>
    rw [e] at this
    cases sg with
    | idle => rfl
    | wait t m => simp only [slotOk] at this; simp only [BarSlot.waitAt, beq_eq_false_iff_ne]; omega
    | pend t m => simp only [slotOk] at this; simp only [BarSlot.waitAt, beq_eq_false_iff_ne]; omega

/-- **A slot unchanged by a move that completed the open phase waited at it**: from the agreement
before (a slot idle at the open phase, or arrived at it or the one before) and after.
Provisional. -/
theorem BarOk.wait_of_succ (h : BarOk π o sl) (h' : BarOk π o' sl') (hph : o.phase < π.phases)
    (hph' : o'.phase = o.phase + 1) {s : Nat} (hs : s < π.slots) (he : sl' s = sl s) :
    BarSlot.waitAt o.phase (sl s) = true := by
  have h1 := h.slot s hs
  have h2 := h'.slot s hs
  rw [he] at h2
  cases e : sl s with
  | none => rw [e] at h1; simp only [slotOk] at h1; omega
  | some sg =>
    rw [e] at h1 h2
    cases sg with
    | idle t m => simp only [slotOk] at h1 h2; omega
    | wait t m => simp only [slotOk] at h1 h2; simp only [BarSlot.waitAt, beq_iff_eq]; omega
    | pend t m => simp only [slotOk] at h1 h2; simp only [BarSlot.waitAt, beq_iff_eq]; omega

end CarryMoves

/-- **The barriers keep agreeing with entries changed at observer places only**: each changed entry
of a barrier with a protocol is gone, or an observer right held idle at its entry
(`BarProtocol.obsAt`) by a thread that exists. Provisional. -/
theorem BarsOk.obs_change {bg bg' : BarGhost Blk Loc Cell Info} {k : Cfg σ μ E C R}
    (h : BarsOk bg k jn) (hp : bg'.protocol = bg.protocol)
    (hsl : ∀ b s, bg'.slot b s = bg.slot b s ∨ ∃ π : BarProtocol Blk Loc Cell Info,
      bg.protocol b = some π ∧
      π.slots + 2 * π.rights ≤ s ∧ s < π.slots + 2 * π.rights + π.observers ∧
      (bg'.slot b s = none ∨ ∃ t, k.has t = true ∧ bg'.slot b s = some (.idle t (π.phases + 1)))) :
    BarsOk bg' k jn := by
  have hsome : ∀ b s sg, bg'.slot b s = some sg → bg.slot b s = some sg ∨
      ∃ (π : BarProtocol Blk Loc Cell Info) (t : Tid), bg.protocol b = some π ∧ k.has t = true ∧
        sg = .idle t (π.phases + 1) := by
    intro b s sg hs
    rcases hsl b s with e | ⟨π, hp', -, -, e | ⟨t, ht, e⟩⟩
    · rw [e] at hs; exact .inl hs
    · rw [e] at hs; cases hs
    · rw [e] at hs; cases hs; exact .inr ⟨π, t, hp', ht, rfl⟩
  have hw : ∀ b s t n, bg'.slot b s = some (.wait t n) → bg.slot b s = some (.wait t n) := by
    intro b s t n hs
    rcases hsome b s _ hs with e | ⟨π, t', -, -, e⟩
    · exact e
    · cases e
  have hpd : ∀ b s t n, bg'.slot b s = some (.pend t n) → bg.slot b s = some (.pend t n) := by
    intro b s t n hs
    rcases hsome b s _ hs with e | ⟨π, t', -, -, e⟩
    · exact e
    · cases e
  have hidle : ∀ b s t n (π : BarProtocol Blk Loc Cell Info), bg.protocol b = some π →
      bg'.slot b s = some (.idle t n) → n < π.phases → bg.slot b s = some (.idle t n) := by
    intro b s t n π hp' hs hn
    rcases hsome b s _ hs with e | ⟨π', t', hp'', -, e⟩
    · exact e
    · rw [hp'] at hp''; cases hp''; cases e; omega
  refine ⟨fun b π hb => ?_, fun b s sg hs => ?_, h.nodup, h.made, fun b s sg hs => ?_,
    h.exited_exist, fun t b n hwt => ?_, fun b s t n hs => h.slot_waits b s t n (hw b s t n hs),
    fun b s t n b' s' n' h1 h2 => h.one b s t n b' s' n' (hw _ _ _ _ h1) (hw _ _ _ _ h2),
    fun b s t n π b' s' n' π' h1 h2 h3 h4 h5 => h.level b s t n π b' s' n' π' (hw _ _ _ _ h1)
      (by rwa [hp] at h2) (hidle _ _ _ _ _ (by rwa [hp] at h4) h3 h5) (by rwa [hp] at h4) h5,
    fun b s t n π h1 h2 h3 => h.active b s t n π (by rwa [hp] at h1)
      (hidle _ _ _ _ _ (by rwa [hp] at h1) h2 h3) h3,
    fun b s t n π h1 h2 h3 => h.active_pend b s t n π (by rwa [hp] at h1) (hpd _ _ _ _ h2) h3,
    fun b s t n π b' s' n' π' h1 h2 h3 h4 h5 => h.level_pend b s t n π b' s' n' π'
      (hw _ _ _ _ h1) (by rwa [hp] at h2) (hpd _ _ _ _ h3) (by rwa [hp] at h4) h5⟩
  · rw [hp] at hb
    obtain ⟨o, ho, hok⟩ := h.object b π hb
    refine ⟨o, ho, hok.obs_change fun s => ?_⟩
    rcases hsl b s with e | ⟨π', hp', h1, h2, h3 | ⟨t, -, h3⟩⟩
    · exact .inl e
    · rw [hb] at hp'; cases hp'; exact .inr ⟨h1, h2, .inl h3⟩
    · rw [hb] at hp'; cases hp'; exact .inr ⟨h1, h2, .inr ⟨t, h3⟩⟩
  · rcases hsome b s sg hs with e | ⟨π, t, hp', -, -⟩
    · rw [hp]; exact h.slot_protocol b s sg e
    · rw [hp, hp']; rfl
  · rcases hsome b s sg hs with e | ⟨π, t, -, ht, rfl⟩
    · exact h.has b s sg e
    · exact ht
  · obtain ⟨s, hs⟩ := h.waits t b n hwt
    refine ⟨s, ?_⟩
    rcases hsl b s with e | ⟨π, hp', h1, -, -⟩
    · rw [e]; exact hs
    · obtain ⟨o, -, hok⟩ := h.object b π hp'
      obtain ⟨_, _, _, _, _, e'⟩ := hok.obs_entry hs h1
      cases e'

/-- **Entries changed at observer places only keep what the barriers hold**: a barrier holds
nothing for its observer rights. Provisional. -/
theorem barsHeld_obs_change {bg bg' : BarGhost Blk Loc Cell Info} {k : Cfg σ μ E C R}
    (hp : bg'.protocol = bg.protocol)
    (hsl : ∀ b (π : BarProtocol Blk Loc Cell Info), bg.protocol b = some π →
      ∀ s, s < π.slots + 2 * π.rights → bg'.slot b s = bg.slot b s) :
    barsHeld bg' k = barsHeld bg k := by
  refine barsHeld_congr rfl fun b _ => ?_
  unfold barHeld; rw [hp]
  cases e : bg.protocol b with
  | none => rfl
  | some π =>
    cases k.bar? b with
    | none => rfl
    | some o => exact BarProtocol.holds_low (hsl b π e)

namespace BarGhost

variable {bg : BarGhost Blk Loc Cell Info} {b b' : Tid} {n s s' : Nat}
  {W G : BarView Blk Loc Cell Info} {y : BarProtocol Blk Loc Cell Info × Nat}

/-- Provisional: a hand-in empties the entries it hands in. -/
theorem handIn_slot_some (hy : W b' s' = some y) : (bg.handIn b n s W).slot b' s' = none := by
  simp [handIn, hy]

/-- Provisional: a hand-in keeps the entries it does not hand in. -/
theorem handIn_slot_none (hy : W b' s' = none) :
    (bg.handIn b n s W).slot b' s' = bg.slot b' s' := by
  simp [handIn, hy]

/-- Provisional: an entry handed in is in transit through the arriving slot's phase. -/
theorem handIn_transit_some (hy : W b' s' = some y) :
    (bg.handIn b n s W).transit b' s' = some (b, n) := by
  simp [handIn, hy]

/-- Provisional: a hand-in keeps the transit of the entries it does not hand in. -/
theorem handIn_transit_none (hy : W b' s' = none) :
    (bg.handIn b n s W).transit b' s' = bg.transit b' s' := by
  simp [handIn, hy]

/-- Provisional: a take-out gives each entry of the share to the thread, idle at its entry. -/
theorem takeOut_slot_some {t : Tid} (hy : G b' s' = some y) :
    (bg.takeOut t G).slot b' s' = some (.idle t y.2) := by
  simp [takeOut, hy]

/-- Provisional: a take-out keeps the entries outside the share. -/
theorem takeOut_slot_none {t : Tid} (hy : G b' s' = none) :
    (bg.takeOut t G).slot b' s' = bg.slot b' s' := by
  simp [takeOut, hy]

/-- Provisional: an entry taken out is no longer in transit. -/
theorem takeOut_transit_some {t : Tid} (hy : G b' s' = some y) :
    (bg.takeOut t G).transit b' s' = none := by
  simp [takeOut, hy]

/-- Provisional: a take-out keeps the transit of the entries outside the share. -/
theorem takeOut_transit_none {t : Tid} (hy : G b' s' = none) :
    (bg.takeOut t G).transit b' s' = bg.transit b' s' := by
  simp [takeOut, hy]

/-- **The views after a hand-in by thread `i`**: its view without the entries handed in, the
others' kept. Provisional. -/
theorem handIn_view {i : Tid} (hW : W.Sub (bg.view i)) (t : Tid) :
    (bg.handIn b n s W).view t = if t = i then (bg.view i).without W else bg.view t := by
  funext b' s'
  cases hy : W b' s' with
  | some y =>
    obtain ⟨hp, sg, hsl, hwho, -⟩ := view_eq_some (hW b' s' y hy)
    rw [view_none (handIn_slot_some hy)]
    by_cases hti : t = i
    · rw [ite_eq_left hti]; simp [BarView.without, hy]
    · rw [ite_eq_right hti, view_of hp hsl, ite_eq_right (by rw [hwho]; exact Ne.symm hti)]
  | none =>
    have e1 : (bg.handIn b n s W).view t b' s' = bg.view t b' s' := by
      simp [view, handIn, hy]
    rw [e1]
    by_cases hti : t = i
    · subst t; rw [ite_eq_left rfl]; simp [BarView.without, hy]
    · rw [ite_eq_right hti]

/-- **The views after thread `t` took out `G`**, entries in transit of barriers with a protocol:
its view gains them (`BarView.union`), the others' are kept. Provisional. -/
theorem takeOut_view {t : Tid}
    (hG : ∀ b' s' (π' : BarProtocol Blk Loc Cell Info) e, G b' s' = some (π', e) →
      bg.protocol b' = some π' ∧ bg.slot b' s' = none) (j : Tid) :
    (bg.takeOut t G).view j = if j = t then (bg.view t).union G else bg.view j := by
  funext b' s'
  cases hy : G b' s' with
  | some y =>
    obtain ⟨π', e⟩ := y
    obtain ⟨hp, hn⟩ := hG b' s' π' e hy
    rw [view_of (bg := bg.takeOut t G) hp (takeOut_slot_some hy)]
    simp only [BarSlot.who, BarSlot.entry]
    by_cases hj : j = t
    · subst hj; simp [BarView.union, view_none hn, hy]
    · have hj' : t ≠ j := Ne.symm hj
      simp [hj, hj', view_none hn]
  | none =>
    have e1 : (bg.takeOut t G).view j b' s' = bg.view j b' s' := by
      simp [view, takeOut, hy]
    rw [e1]
    by_cases hj : j = t
    · subst hj; cases hv : bg.view j b' s' <;> simp [BarView.union, hv, hy]
    · simp [hj]

end BarGhost

section CarryOkMoves

variable {cy : BarCarry Blk Loc Cell Info}

/-- **Each share of a phase is in transit** once every slot handed in as allowed, in transit.
Provisional. -/
theorem BarGhost.live_share {bg : BarGhost Blk Loc Cell Info} {b : Tid}
    {π : BarProtocol Blk Loc Cell Info} {n : Nat} (hn : n < π.phases)
    (h : ∀ s, s < π.slots → cy.carryIn π n s (bg.carried b n s) ∧
      bg.Live b n (bg.carried b n s)) :
    (∀ s, s < π.slots → cy.carryIn π n s (bg.carried b n s)) ∧
      ∀ sl, sl < π.slots → bg.Live b n (cy.share π n (bg.carried b n) sl) := by
  refine ⟨fun s hs => (h s hs).1, fun sl hsl b' s' y hy => ?_⟩
  obtain ⟨⟨h1, -, -⟩, -⟩ := cy.share_spec hn fun s hs => (h s hs).1
  obtain ⟨s₀, hs₀, e⟩ := h1 sl hsl b' s' y hy
  exact (h s₀ hs₀).2 b' s' y e

/-- Provisional: nothing is carried at the start. -/
theorem CarryOk.init (m : μ) (s₀ : σ) (c₀ : C) :
    CarryOk cy (BarGhost.empty : BarGhost Blk Loc Cell Info)
      (Cfg.init (R := R) (E := E) m s₀ c₀) :=
  ⟨fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ _ _ h => (by cases h),
    fun _ _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩

/-- Provisional: nothing is carried by the empty ghost state, at any configuration. -/
theorem CarryOk.empty (k : Cfg σ μ E C R) :
    CarryOk cy (BarGhost.empty : BarGhost Blk Loc Cell Info) k :=
  ⟨fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ _ _ h => (by cases h),
    fun _ _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩

/-- **A move that keeps every barrier's phase** and the ghost state keeps what phases carry.
Provisional. -/
theorem CarryOk.frame {bg : BarGhost Blk Loc Cell Info} {k k' : Cfg σ μ E C R}
    (h : CarryOk cy bg k)
    (hbar : ∀ b o', k'.bar? b = some o' → ∃ o, k.bar? b = some o ∧ o.phase = o'.phase)
    (hex : ∀ b, (k.bar? b).isSome → (k'.bar? b).isSome) :
    CarryOk cy bg k' := by
  refine ⟨h.transit, fun b₀ n₀ s₀ b' s' π' e hv => ?_, fun b π o' s hp ho' hs hw => ?_,
    fun b π o' n hp ho' hn hn' => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := h.vals b₀ n₀ s₀ b' s' π' e hv
    exact ⟨h1, h2.imp_right fun h4 => ⟨h4.1, hex b' h4.2⟩, h3⟩
  · obtain ⟨o, ho, e⟩ := hbar b o' ho'
    rw [← e] at hw ⊢; exact h.cur b π o s hp ho hs hw
  · obtain ⟨o, ho, e⟩ := hbar b o' ho'
    exact h.prev b π o n hp ho (by rw [e]; exact hn) hn'

/-- **A spawn that passes entries** keeps what phases carry: no entry in transit is a thread's.
Provisional. -/
theorem CarryOk.give {bg : BarGhost Blk Loc Cell Info} {k k' : Cfg σ μ E C R}
    (h : CarryOk cy bg k) (n : Tid) (W : BarView Blk Loc Cell Info)
    (hbar : ∀ b, k'.bar? b = k.bar? b) : CarryOk cy (bg.give n W) k' := by
  have hw : ∀ b s m, BarSlot.waitAt m ((bg.give n W).slot b s) = BarSlot.waitAt m (bg.slot b s) := by
    intro b s m; simp only [BarGhost.give]; split
    · cases bg.slot b s with
      | none => rfl
      | some sg => cases sg <;> rfl
    · rfl
  refine ⟨fun b' s' b m ht => ?_, fun b₀ n₀ s₀ b' s' π' e hv => ?_, fun b π o s hp ho hs hwt => ?_,
    fun b π o m hp ho hm hm' => ?_⟩
  · obtain ⟨h1, h2⟩ := h.transit b' s' b m ht
    refine ⟨?_, h2⟩; simp only [BarGhost.give]; split <;> simp [h1]
  · rw [hbar]; exact h.vals b₀ n₀ s₀ b' s' π' e hv
  · rw [hbar] at ho; rw [hw] at hwt; exact h.cur b π o s hp ho hs hwt
  · rw [hbar] at ho
    obtain ⟨h1, h2⟩ := h.prev b π o m hp ho hm hm'
    exact ⟨h1, fun sl hsl hwt => h2 sl hsl (by rw [hw] at hwt; exact hwt)⟩

/-- **An observer right's entry set anew** (its holder's test moved it on a phase) keeps what phases
carry: the entry was held, so not in transit, and no member slot changes. Provisional. -/
theorem CarryOk.setObs {bg : BarGhost Blk Loc Cell Info} {k k' : Cfg σ μ E C R}
    (h : CarryOk cy bg k) {b : Tid} {π : BarProtocol Blk Loc Cell Info} {s : Nat} {sg : BarSlot}
    (hbp : bg.protocol b = some π) (hss : π.slots ≤ s) (hs : bg.slot b s = some sg) (v : BarSlot)
    (hbar : ∀ b', k'.bar? b' = k.bar? b') : CarryOk cy (bg.setSlot b s (some v)) k' := by
  have hsl : ∀ b' s', ¬ (b' = b ∧ s' = s) → (bg.setSlot b s (some v)).slot b' s' = bg.slot b' s' :=
    fun b' s' hne => by
      show (if b' = b ∧ s' = s then some v else bg.slot b' s') = _; rw [ite_eq_right hne]
  refine ⟨fun b' s' b₀ m ht => ?_, fun b₀ n₀ s₀ b' s' π' e hv => ?_,
    fun b₀ π₀ o s₀ hp ho hs₀ hwt => ?_, fun b₀ π₀ o m hp ho hm hm' => ?_⟩
  · obtain ⟨h1, h2⟩ := h.transit b' s' b₀ m ht
    refine ⟨?_, h2⟩
    have hne : ¬ (b' = b ∧ s' = s) := fun ⟨e1, e2⟩ => by
      rw [e1, e2, hs] at h1; cases h1
    rw [hsl b' s' hne]; exact h1
  · rw [hbar]; exact h.vals b₀ n₀ s₀ b' s' π' e hv
  · rw [hbar] at ho
    have hp' : bg.protocol b₀ = some π₀ := hp
    have hne : ¬ (b₀ = b ∧ s₀ = s) := fun ⟨e1, e2⟩ => by
      rw [e1, hbp] at hp'; cases hp'; omega
    rw [hsl _ _ hne] at hwt; exact h.cur b₀ π₀ o s₀ hp ho hs₀ hwt
  · rw [hbar] at ho
    have hp' : bg.protocol b₀ = some π₀ := hp
    obtain ⟨h1, h2⟩ := h.prev b₀ π₀ o m hp ho hm hm'
    refine ⟨h1, fun sl hsl' hwt => h2 sl hsl' ?_⟩
    have hne : ¬ (b₀ = b ∧ sl = s) := fun ⟨e1, e2⟩ => by
      rw [e1, hbp] at hp'; cases hp'; omega
    rwa [hsl _ _ hne] at hwt

/-- **A move of barrier `b`** keeps what phases carry, given what it carries at its phase after:
the other barriers' entries and objects kept, `b`'s observer rights kept, what is in transit and
recorded kept. Provisional. -/
theorem CarryOk.move {bg bg' : BarGhost Blk Loc Cell Info} {k k' : Cfg σ μ E C R}
    (h : CarryOk cy bg k) {b : Tid} {π : BarProtocol Blk Loc Cell Info}
    (hbp : bg.protocol b = some π) (hp : bg'.protocol = bg.protocol)
    (ht : bg'.transit = bg.transit) (hc : bg'.carried = bg.carried)
    (hslot : ∀ b' s', b' ≠ b → bg'.slot b' s' = bg.slot b' s')
    (hobs : ∀ s, π.slots + 2 * π.rights ≤ s → bg'.slot b s = bg.slot b s)
    (hbar : ∀ b', b' ≠ b → k'.bar? b' = k.bar? b')
    (hcur : ∀ o', k'.bar? b = some o' → ∀ s, s < π.slots →
      BarSlot.waitAt o'.phase (bg'.slot b s) = true →
      cy.carryIn π o'.phase s (bg.carried b o'.phase s) ∧
        bg.Live b o'.phase (bg.carried b o'.phase s))
    (hprev : ∀ o' n, k'.bar? b = some o' → n + 1 = o'.phase → n < π.phases →
      (∀ s, s < π.slots → cy.carryIn π n s (bg.carried b n s)) ∧
      ∀ sl, sl < π.slots → BarSlot.waitAt n (bg'.slot b sl) = true →
        bg.Live b n (cy.share π n (bg.carried b n) sl)) :
    CarryOk cy bg' k' := by
  have hL : ∀ b₀ n₀ W, bg'.Live b₀ n₀ W ↔ bg.Live b₀ n₀ W := fun _ _ _ => by
    unfold BarGhost.Live; rw [ht]
  refine ⟨fun b' s' b₀ n₀ htr => ?_, fun b₀ n₀ s₀ b' s' π' e hv => ?_,
    fun b₀ π₀ o s hp₀ ho hs hw => ?_, fun b₀ π₀ o n hp₀ ho hn hn' => ?_⟩
  · rw [ht] at htr
    obtain ⟨hnone, π', hp', h1, h2⟩ := h.transit b' s' b₀ n₀ htr
    refine ⟨?_, π', by rw [hp]; exact hp', h1, h2⟩
    by_cases hb : b' = b
    · subst hb; rw [hbp] at hp'; cases hp'; rw [hobs s' h1]; exact hnone
    · rw [hslot b' s' hb]; exact hnone
  · rw [hc] at hv; rw [hp]
    obtain ⟨h1, h2, h3⟩ := h.vals b₀ n₀ s₀ b' s' π' e hv
    refine ⟨h1, h2.imp_right fun h4 => ⟨h4.1, ?_⟩, h3⟩
    have hb' : b' ≠ b := by rintro rfl; rw [hbp] at h4; exact absurd h4.1 (by simp)
    rw [hbar b' hb']; exact h4.2
  · rw [hp] at hp₀; rw [hc, hL]
    by_cases hb : b₀ = b
    · subst hb; rw [hbp] at hp₀; cases hp₀; exact hcur o ho s hs hw
    · rw [hbar b₀ hb] at ho; rw [hslot b₀ s hb] at hw; exact h.cur b₀ π₀ o s hp₀ ho hs hw
  · rw [hp] at hp₀; rw [hc]
    by_cases hb : b₀ = b
    · subst hb; rw [hbp] at hp₀; cases hp₀
      obtain ⟨h1, h2⟩ := hprev o n ho hn hn'
      exact ⟨h1, fun sl hsl hw => (hL _ _ _).2 (h2 sl hsl hw)⟩
    · rw [hbar b₀ hb] at ho
      obtain ⟨h1, h2⟩ := h.prev b₀ π₀ o n hp₀ ho hn hn'
      exact ⟨h1, fun sl hsl hw => (hL _ _ _).2
        (h2 sl hsl (by rw [hslot b₀ sl hb] at hw; exact hw))⟩

/-- **A hand-in** by thread `i` of `W` at slot `s` of barrier `b`, arriving at its open phase `n`:
the entries leave its view, in transit, and the barrier records them; the agreement and what
phases carry are kept (the slot's own record is read once it has arrived). Provisional. -/
theorem CarryOk.handIn {bg : BarGhost Blk Loc Cell Info} {k : Cfg σ μ E C R}
    (h : CarryOk cy bg k) (hbo : BarsOk bg k jn) {i b : Tid} {n s : Nat}
    {W : BarView Blk Loc Cell Info} (hW : W.Sub (bg.view i)) (hWc : W.Carried b)
    (hnot : ∀ o, k.bar? b = some o → n = o.phase ∧ BarSlot.waitAt o.phase (bg.slot b s) = false) :
    BarsOk (bg.handIn b n s W) k jn ∧ barsHeld (bg.handIn b n s W) k = barsHeld bg k ∧
      CarryOk cy (bg.handIn b n s W) k := by
  -- each entry handed in is an observer right of a barrier with a protocol
  have hobs : ∀ b' s' y, W b' s' = some y → ∃ π' : BarProtocol Blk Loc Cell Info,
      bg.protocol b' = some π' ∧ π'.slots + 2 * π'.rights ≤ s' ∧
      s' < π'.slots + 2 * π'.rights + π'.observers ∧ (∃ sg, bg.slot b' s' = some sg) := by
    intro b' s' y hy
    obtain ⟨π', e'⟩ := y
    obtain ⟨hp', sg, hsl, -, he⟩ := BarGhost.view_eq_some (hW b' s' _ hy)
    obtain ⟨o', -, hok'⟩ := hbo.object b' π' hp'
    obtain ⟨h1, h2, -⟩ := hok'.obs_of_entry hsl (by rw [he]; exact hWc.2 b' s' π' e' hy)
    exact ⟨π', hp', h1, h2, sg, hsl⟩
  have hnW : ∀ b' s' p, bg.transit b' s' = some p → W b' s' = none := by
    intro b' s' p hp
    cases e : W b' s' with
    | none => rfl
    | some y =>
      obtain ⟨_, -, -, -, sg, hsl⟩ := hobs b' s' y e
      obtain ⟨b₀, n₀⟩ := p
      rw [(h.transit b' s' b₀ n₀ hp).1] at hsl; cases hsl
  have hL : ∀ b₀ n₀ W', bg.Live b₀ n₀ W' → (bg.handIn b n s W).Live b₀ n₀ W' := by
    intro b₀ n₀ W' hl b' s' y hy
    have e := hl b' s' y hy
    rw [BarGhost.handIn_transit_none (hnW b' s' _ e)]; exact e
  have hslb : ∀ s'', (bg.handIn b n s W).slot b s'' = bg.slot b s'' := fun s'' =>
    BarGhost.handIn_slot_none (hWc.1 s'')
  have hcar : ∀ b₁ n₁ s₁, ¬(b₁ = b ∧ n₁ = n ∧ s₁ = s) →
      (bg.handIn b n s W).carried b₁ n₁ s₁ = bg.carried b₁ n₁ s₁ := fun _ _ _ hne => by
    simp only [BarGhost.handIn, ite_eq_right hne]
  have hwt : ∀ b' s' m, BarSlot.waitAt m ((bg.handIn b n s W).slot b' s') = true →
      (bg.handIn b n s W).slot b' s' = bg.slot b' s' := by
    intro b' s' m hw
    cases hy : W b' s' with
    | none => exact BarGhost.handIn_slot_none hy
    | some y => rw [BarGhost.handIn_slot_some hy] at hw; cases hw
  refine ⟨hbo.obs_change rfl fun b' s' => ?_, barsHeld_obs_change rfl fun b' π' hp' s' hs' => ?_,
    fun b' s' b₀ n₀ htr => ?_, fun b₀ n₀ s₀ b' s' π' e hv => ?_,
    fun b₀ π₀ o s' hp₀ ho hs hw => ?_, fun b₀ π₀ o n' hp₀ ho hn hn' => ?_⟩
  · cases hy : W b' s' with
    | none => exact .inl (BarGhost.handIn_slot_none hy)
    | some y =>
      obtain ⟨π', hp', h1, h2, -⟩ := hobs b' s' y hy
      exact .inr ⟨π', hp', h1, h2, .inl (BarGhost.handIn_slot_some hy)⟩
  · cases hy : W b' s' with
    | none => exact BarGhost.handIn_slot_none hy
    | some y =>
      obtain ⟨π'', hp'', h1, -⟩ := hobs b' s' y hy
      rw [hp'] at hp''; cases hp''; omega
  · cases hy : W b' s' with
    | none =>
      rw [BarGhost.handIn_transit_none hy] at htr
      rw [BarGhost.handIn_slot_none hy]; exact h.transit b' s' b₀ n₀ htr
    | some y =>
      obtain ⟨π', hp', h1, h2, -⟩ := hobs b' s' y hy
      exact ⟨BarGhost.handIn_slot_some hy, π', hp', h1, h2⟩
  · by_cases hr : b₀ = b ∧ n₀ = n ∧ s₀ = s
    · have hv' : W b' s' = some (π', e) := by simpa [BarGhost.handIn, hr] using hv
      obtain ⟨rfl, -, -⟩ := hr
      obtain ⟨hp', -⟩ := BarGhost.view_eq_some (hW b' s' _ hv')
      refine ⟨fun hbb => ?_, .inl hp', hWc.2 b' s' π' e hv'⟩
      subst hbb; rw [hWc.1 s'] at hv'; cases hv'
    · rw [hcar _ _ _ hr] at hv; exact h.vals b₀ n₀ s₀ b' s' π' e hv
  · rw [hwt _ _ _ hw] at hw
    have hne : ¬(b₀ = b ∧ o.phase = n ∧ s' = s) := by
      rintro ⟨rfl, -, rfl⟩
      rw [(hnot o ho).2] at hw; cases hw
    rw [hcar _ _ _ hne]
    obtain ⟨h1, h2⟩ := h.cur b₀ π₀ o s' hp₀ ho hs hw
    exact ⟨h1, hL _ _ _ h2⟩
  · have hne : ∀ s₁, ¬(b₀ = b ∧ n' = n ∧ s₁ = s) := by
      rintro s₁ ⟨rfl, rfl, -⟩
      have := (hnot o ho).1; omega
    have hfun : (bg.handIn b n s W).carried b₀ n' = bg.carried b₀ n' := funext fun s₁ =>
      hcar _ _ _ (hne s₁)
    rw [hfun]
    obtain ⟨h1, h2⟩ := h.prev b₀ π₀ o n' hp₀ ho hn hn'
    exact ⟨h1, fun sl hsl hw => hL _ _ _ (h2 sl hsl (by rw [hwt _ _ _ hw] at hw; exact hw))⟩

/-- **A take-out** by thread `t` of the share of slot `sl` of barrier `b` at phase `n`, completed,
once the slot has left it: the entries join `t`'s view; the agreement, what the barriers hold and
what phases carry are kept. Provisional. -/
theorem CarryOk.takeOut {bg : BarGhost Blk Loc Cell Info} {k : Cfg σ μ E C R}
    (h : CarryOk cy bg k) (hbo : BarsOk bg k jn) {t b : Tid} {π : BarProtocol Blk Loc Cell Info}
    {o : Bar} {n sl : Nat} (hbp : bg.protocol b = some π) (ho : k.bar? b = some o)
    (hn : n + 1 = o.phase) (hn' : n < π.phases) (hsl : sl < π.slots)
    (hleft : BarSlot.waitAt n (bg.slot b sl) = false)
    (hlive : bg.Live b n (cy.share π n (bg.carried b n) sl)) (ht : k.has t = true) :
    BarsOk (bg.takeOut t (cy.share π n (bg.carried b n) sl)) k jn ∧
      barsHeld (bg.takeOut t (cy.share π n (bg.carried b n) sl)) k = barsHeld bg k ∧
      CarryOk cy (bg.takeOut t (cy.share π n (bg.carried b n) sl)) k ∧
      ∀ b' s' (π' : BarProtocol Blk Loc Cell Info) e,
        cy.share π n (bg.carried b n) sl b' s' = some (π', e) →
        bg.protocol b' = some π' ∧ bg.slot b' s' = none := by
  have hall := (h.prev b π o n hbp ho hn hn').1
  obtain ⟨⟨hsub, -, hdis⟩, -⟩ := cy.share_spec hn' hall
  generalize hG : cy.share π n (bg.carried b n) sl = G at hlive ⊢
  -- each entry of the share is an observer right in transit, at its entry
  have hGv : ∀ b' s' (π' : BarProtocol Blk Loc Cell Info) e, G b' s' = some (π', e) →
      bg.protocol b' = some π' ∧ bg.slot b' s' = none ∧ e = π'.phases + 1 ∧
      π'.slots + 2 * π'.rights ≤ s' ∧ s' < π'.slots + 2 * π'.rights + π'.observers := by
    intro b' s' π' e hy
    obtain ⟨s₀, hs₀, e₀⟩ := hsub sl hsl b' s' (π', e) (by rw [hG]; exact hy)
    obtain ⟨-, hp₀, he⟩ := h.vals b n s₀ b' s' π' e e₀
    obtain ⟨hnone, π'', hp'', h1, h2⟩ := h.transit b' s' b n (hlive b' s' _ hy)
    have hp' : bg.protocol b' = some π' :=
      hp₀.resolve_right fun h4 => by rw [h4.1] at hp''; cases hp''
    rw [hp'] at hp''; cases hp''
    exact ⟨hp', hnone, he, h1, h2⟩
  -- an entry in transit elsewhere is not in the share
  have hnG : ∀ b' s' p, bg.transit b' s' = some p → p ≠ (b, n) → G b' s' = none := by
    intro b' s' p hp hne
    cases e : G b' s' with
    | none => rfl
    | some y => rw [hlive b' s' y e] at hp; cases hp; exact absurd rfl hne
  have hL : ∀ b₀ n₀ W', bg.Live b₀ n₀ W' → (∀ b' s' y, W' b' s' = some y → G b' s' = none) →
      (bg.takeOut t G).Live b₀ n₀ W' := by
    intro b₀ n₀ W' hl hd b' s' y hy
    rw [BarGhost.takeOut_transit_none (hd b' s' y hy)]; exact hl b' s' y hy
  have hLne : ∀ b₀ n₀ W', bg.Live b₀ n₀ W' → (b₀, n₀) ≠ (b, n) →
      (bg.takeOut t G).Live b₀ n₀ W' := fun b₀ n₀ W' hl hne =>
    hL b₀ n₀ W' hl fun b' s' y hy => hnG b' s' _ (hl b' s' y hy) hne
  have hwt : ∀ b' s' m, BarSlot.waitAt m ((bg.takeOut t G).slot b' s') = true →
      (bg.takeOut t G).slot b' s' = bg.slot b' s' := by
    intro b' s' m hw
    cases hy : G b' s' with
    | none => exact BarGhost.takeOut_slot_none hy
    | some y => rw [BarGhost.takeOut_slot_some hy] at hw; cases hw
  refine ⟨hbo.obs_change rfl fun b' s' => ?_, barsHeld_obs_change rfl fun b' π' hp' s' hs' => ?_,
    ⟨fun b' s' b₀ n₀ htr => ?_, h.vals, fun b₀ π₀ o₀ s' hp₀ ho₀ hs hw => ?_,
      fun b₀ π₀ o₀ n₀ hp₀ ho₀ hn₀ hn₀' => ?_⟩,
    fun b' s' π' e hy => ⟨(hGv b' s' π' e hy).1, (hGv b' s' π' e hy).2.1⟩⟩
  · cases hy : G b' s' with
    | none => exact .inl (BarGhost.takeOut_slot_none hy)
    | some y =>
      obtain ⟨π', e⟩ := y
      obtain ⟨hp', -, he, h1, h2⟩ := hGv b' s' π' e hy
      exact .inr ⟨π', hp', h1, h2, .inr ⟨t, ht, by rw [BarGhost.takeOut_slot_some hy, he]⟩⟩
  · cases hy : G b' s' with
    | none => exact BarGhost.takeOut_slot_none hy
    | some y =>
      obtain ⟨π'', e⟩ := y
      obtain ⟨hp'', -, -, h1, -⟩ := hGv b' s' π'' e hy
      rw [hp'] at hp''; cases hp''; omega
  · cases hy : G b' s' with
    | none =>
      rw [BarGhost.takeOut_transit_none hy] at htr
      rw [BarGhost.takeOut_slot_none hy]; exact h.transit b' s' b₀ n₀ htr
    | some y => rw [BarGhost.takeOut_transit_some hy] at htr; cases htr
  · rw [hwt _ _ _ hw] at hw
    obtain ⟨h1, h2⟩ := h.cur b₀ π₀ o₀ s' hp₀ ho₀ hs hw
    refine ⟨h1, hLne _ _ _ h2 fun e => ?_⟩
    obtain ⟨rfl, e2⟩ := Prod.mk.inj e
    rw [ho] at ho₀; cases ho₀; omega
  · obtain ⟨h1, h2⟩ := h.prev b₀ π₀ o₀ n₀ hp₀ ho₀ hn₀ hn₀'
    refine ⟨h1, fun sl' hsl' hw => ?_⟩
    rw [hwt _ _ _ hw] at hw
    have hl := h2 sl' hsl' hw
    by_cases hbn : (b₀, n₀) = (b, n)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hbn
      change bg.protocol b₀ = some π₀ at hp₀
      rw [hbp] at hp₀; cases hp₀
      have hne : sl' ≠ sl := fun e => by subst e; rw [hleft] at hw; cases hw
      refine hL _ _ _ hl fun b' s' y hy => ?_
      rcases hdis sl' sl hsl' hsl hne b' s' with e | e
      · change cy.share π n₀ (bg.carried b₀ n₀) sl' b' s' = some y at hy
        rw [e] at hy; cases hy
      · rw [hG] at e; exact e
    · exact hLne _ _ _ hl hbn

/-- **A creation** keeps what phases carry: the new barrier carries nothing yet. Provisional. -/
theorem CarryOk.create {bg : BarGhost Blk Loc Cell Info} {k k' : Cfg σ μ E C R}
    (h : CarryOk cy bg k) {b t : Tid} {π : BarProtocol Blk Loc Cell Info}
    (hb : bg.protocol b = none) (hfresh : k.bar? b = none)
    (hbar : ∀ b', b' ≠ b → k'.bar? b' = k.bar? b')
    (hnew : ∀ o', k'.bar? b = some o' → o'.phase = 0) :
    CarryOk cy (bg.create b π t) k' := by
  have hp : ∀ b', b' ≠ b → (bg.create b π t).protocol b' = bg.protocol b' := fun b' hb' => by
    simp [BarGhost.create, hb']
  have hs : ∀ b' s', b' ≠ b → (bg.create b π t).slot b' s' = bg.slot b' s' := fun b' s' hb' => by
    simp [BarGhost.create, hb']
  have hne : ∀ b' (π' : BarProtocol Blk Loc Cell Info), bg.protocol b' = some π' → b' ≠ b :=
    fun b' π' h' e => by subst e; rw [hb] at h'; cases h'
  refine ⟨fun b' s' b₀ n₀ htr => ?_, fun b₀ n₀ s₀ b' s' π' e hv => ?_,
    fun b₀ π₀ o s hp₀ ho hs' hw => ?_, fun b₀ π₀ o n hp₀ ho hn hn' => ?_⟩
  · obtain ⟨hnone, π', hp', h1, h2⟩ := h.transit b' s' b₀ n₀ htr
    have := hne b' π' hp'
    exact ⟨by rw [hs b' s' this]; exact hnone, π', by rw [hp b' this]; exact hp', h1, h2⟩
  · obtain ⟨h1, hp', h2⟩ := h.vals b₀ n₀ s₀ b' s' π' e hv
    have hb' : b' ≠ b := by
      rintro rfl
      rcases hp' with e' | ⟨-, e'⟩
      · rw [hb] at e'; cases e'
      · rw [hfresh] at e'; cases e'
    exact ⟨h1, by rw [hp b' hb', hbar b' hb']; exact hp', h2⟩
  · by_cases hb₀ : b₀ = b
    · subst hb₀
      exfalso
      have e : (bg.create b₀ π t).slot b₀ s = π.startSlots t s := by simp [BarGhost.create]
      rw [e] at hw
      unfold BarProtocol.startSlots at hw
      split at hw
      · cases hw
      · split at hw <;> cases hw
    · rw [hp b₀ hb₀] at hp₀; rw [hbar b₀ hb₀] at ho; rw [hs b₀ s hb₀] at hw
      exact h.cur b₀ π₀ o s hp₀ ho hs' hw
  · by_cases hb₀ : b₀ = b
    · subst hb₀; have := hnew o ho; omega
    · rw [hp b₀ hb₀] at hp₀; rw [hbar b₀ hb₀] at ho
      obtain ⟨h1, h2⟩ := h.prev b₀ π₀ o n hp₀ ho hn hn'
      exact ⟨h1, fun sl hsl hw => h2 sl hsl (by rw [hs b₀ sl hb₀] at hw; exact hw)⟩

/-- **An arrival or a completion at barrier `b`** keeps what phases carry: the arriving slot (if
any) waits at the open phase with its record in transit; if the phase completes, every slot has
arrived at it, and each one's share is in transit. Provisional. -/
theorem CarryOk.arrival {bg bg' : BarGhost Blk Loc Cell Info} {k k' : Cfg σ μ E C R}
    (h : CarryOk cy bg k) {b : Tid} {π : BarProtocol Blk Loc Cell Info} {o o' : Bar}
    (hbp : bg.protocol b = some π) (ho : k.bar? b = some o) (hok : BarOk π o (bg.slot b))
    (hok' : BarOk π o' (bg'.slot b)) (hph : o.phase < π.phases)
    (hph' : o'.phase = o.phase ∨ o'.phase = o.phase + 1)
    (hp : bg'.protocol = bg.protocol) (ht : bg'.transit = bg.transit)
    (hc : bg'.carried = bg.carried) (hslot : ∀ b' s', b' ≠ b → bg'.slot b' s' = bg.slot b' s')
    (hobs : ∀ s, π.slots + 2 * π.rights ≤ s → bg'.slot b s = bg.slot b s)
    (hbar : ∀ b', k'.bar? b' = if b' = b then some o' else k.bar? b')
    (hsl : ∀ s, s < π.slots → bg'.slot b s = bg.slot b s ∨
      ((∀ m, BarSlot.waitAt m (bg'.slot b s) = (o.phase == m)) ∧
        cy.carryIn π o.phase s (bg.carried b o.phase s) ∧
        bg.Live b o.phase (bg.carried b o.phase s))) :
    CarryOk cy bg' k' := by
  refine h.move hbp hp ht hc hslot hobs (fun b' hb' => by rw [hbar, ite_eq_right hb'])
    (fun o'' ho'' s hs hw => ?_) (fun o'' m ho'' hm hm' => ?_)
  · rw [hbar, ite_eq_left rfl] at ho''; cases ho''
    rcases hsl s hs with e | ⟨hwm, hcar⟩
    · rw [e] at hw
      rcases hph' with e' | e'
      · rw [e'] at hw ⊢; exact h.cur b π o s hbp ho hs hw
      · rw [e', hok.not_wait_succ hs] at hw; cases hw
    · rw [hwm] at hw
      have e' : o'.phase = o.phase := by simp at hw; omega
      rw [e']; exact hcar
  · rw [hbar, ite_eq_left rfl] at ho''; cases ho''
    rcases hph' with e' | e'
    · rw [e'] at hm
      obtain ⟨h1, h2⟩ := h.prev b π o m hbp ho hm hm'
      refine ⟨h1, fun sl hsl' hw => ?_⟩
      rcases hsl sl hsl' with e | ⟨hwm, -⟩
      · rw [e] at hw; exact h2 sl hsl' hw
      · rw [hwm] at hw; simp at hw; omega
    · have hm2 : m = o.phase := by omega
      subst hm2
      obtain ⟨h1, h2⟩ := BarGhost.live_share hm' fun s hs => by
        rcases hsl s hs with e | ⟨-, hcar⟩
        · exact h.cur b π o s hbp ho hs (hok.wait_of_succ hok' hph e' hs e)
        · exact hcar
      exact ⟨h1, fun sl hsl _ => h2 sl hsl⟩

/-- **A leave of barrier `b`** by slot `sl` (waiting or pending at the phase before, idle at the
open one after) keeps what phases carry, its share still in transit until it is taken out.
Provisional. -/
theorem CarryOk.leave_move {bg bg' : BarGhost Blk Loc Cell Info} {k k' : Cfg σ μ E C R}
    (h : CarryOk cy bg k) {b : Tid} {π : BarProtocol Blk Loc Cell Info} {o o' : Bar} {sl : Nat}
    (hbp : bg.protocol b = some π) (ho : k.bar? b = some o) (hph' : o'.phase = o.phase)
    (hp : bg'.protocol = bg.protocol) (ht : bg'.transit = bg.transit)
    (hc : bg'.carried = bg.carried) (hslot : ∀ b' s', b' ≠ b → bg'.slot b' s' = bg.slot b' s')
    (hobs : ∀ s, π.slots + 2 * π.rights ≤ s → bg'.slot b s = bg.slot b s)
    (hbar : ∀ b', k'.bar? b' = if b' = b then some o' else k.bar? b')
    (hsl : ∀ s, s < π.slots → s ≠ sl → bg'.slot b s = bg.slot b s)
    (hsl' : ∀ m, BarSlot.waitAt m (bg'.slot b sl) = false) :
    CarryOk cy bg' k' := by
  refine h.move hbp hp ht hc hslot hobs (fun b' hb' => by rw [hbar, ite_eq_right hb'])
    (fun o'' ho'' s hs hw => ?_) (fun o'' m ho'' hm hm' => ?_)
  · rw [hbar, ite_eq_left rfl] at ho''; cases ho''
    by_cases e : s = sl
    · subst e; rw [hsl'] at hw; cases hw
    · rw [hsl s hs e, hph'] at hw; rw [hph']; exact h.cur b π o s hbp ho hs hw
  · rw [hbar, ite_eq_left rfl] at ho''; cases ho''
    rw [hph'] at hm
    obtain ⟨h1, h2⟩ := h.prev b π o m hbp ho hm hm'
    refine ⟨h1, fun s hs hw => ?_⟩
    by_cases e : s = sl
    · subst e; rw [hsl'] at hw; cases hw
    · rw [hsl s hs e] at hw; exact h2 s hs hw

/-- **A drop at barrier `b`**, after its phases, keeps what phases carry. Provisional. -/
theorem CarryOk.drop_move {bg bg' : BarGhost Blk Loc Cell Info} {k k' : Cfg σ μ E C R}
    (h : CarryOk cy bg k) {b : Tid} {π : BarProtocol Blk Loc Cell Info} {o o' : Bar}
    (hbp : bg.protocol b = some π) (ho : k.bar? b = some o) (hok : BarOk π o (bg.slot b))
    (hph : π.phases ≤ o.phase) (hle : o.phase ≤ o'.phase)
    (hp : bg'.protocol = bg.protocol) (ht : bg'.transit = bg.transit)
    (hc : bg'.carried = bg.carried) (hslot : ∀ b' s', b' ≠ b → bg'.slot b' s' = bg.slot b' s')
    (hobs : ∀ s, π.slots + 2 * π.rights ≤ s → bg'.slot b s = bg.slot b s)
    (hbar : ∀ b', k'.bar? b' = if b' = b then some o' else k.bar? b')
    (hsl : ∀ s, s < π.slots → bg'.slot b s = bg.slot b s ∨ bg'.slot b s = none) :
    CarryOk cy bg' k' := by
  have hw' : ∀ s m, s < π.slots → BarSlot.waitAt m (bg'.slot b s) = true →
      bg'.slot b s = bg.slot b s := fun s m hs hw => by
    rcases hsl s hs with e | e
    · exact e
    · rw [e] at hw; cases hw
  refine h.move hbp hp ht hc hslot hobs (fun b' hb' => by rw [hbar, ite_eq_right hb'])
    (fun o'' ho'' s hs hw => ?_) (fun o'' m ho'' hm hm' => ?_)
  · rw [hbar, ite_eq_left rfl] at ho''; cases ho''
    exfalso
    rw [hw' s _ hs hw] at hw
    have := hok.slot s hs
    cases e : bg.slot b s with
    | none => rw [e] at hw; cases hw
    | some sg =>
      rw [e] at hw this
      cases sg with
      | idle => cases hw
      | wait t m => simp only [slotOk] at this; simp [BarSlot.waitAt] at hw; omega
      | pend t m => simp only [slotOk] at this; simp [BarSlot.waitAt] at hw; omega
  · rw [hbar, ite_eq_left rfl] at ho''; cases ho''
    have e' : o'.phase = o.phase := by omega
    rw [e'] at hm
    obtain ⟨h1, h2⟩ := h.prev b π o m hbp ho hm hm'
    exact ⟨h1, fun s hs hw => h2 s hs (by rw [hw' s _ hs hw] at hw; exact hw)⟩

/-- Provisional: a move that keeps the barrier objects keeps what phases carry. -/
theorem CarryOk.of_bars {bg : BarGhost Blk Loc Cell Info} {k k' : Cfg σ μ E C R}
    (h : CarryOk cy bg k) (hb : k'.bars = k.bars) : CarryOk cy bg k' :=
  h.frame (fun b o' h' => ⟨o', by rw [Cfg.bar?_of_bars hb] at h'; exact h', rfl⟩)
    fun b h' => by rw [Cfg.bar?_of_bars hb]; exact h'

/-- Provisional: a test's flag on a barrier object (`Bar.tested`) keeps what phases carry. -/
theorem CarryOk.setTested {bg : BarGhost Blk Loc Cell Info} {k : Cfg σ μ E C R}
    (h : CarryOk cy bg k) {b : Tid} {o : Bar} (ho : k.bar? b = some o) (t : Bool) :
    CarryOk cy bg (k.setBar { o with tested := t }) :=
  h.frame (fun b' o' h' => by
    rw [Cfg.bar?_setBar_of ho (by have e := Cfg.bar?_id ho; exact e) b']
      at h'
    by_cases hb : b' = b
    · rw [ite_eq_left hb] at h'; cases h'; exact ⟨o, by rw [hb]; exact ho, rfl⟩
    · rw [ite_eq_right hb] at h'; exact ⟨o', h', rfl⟩) fun b' h' => by
    rw [Cfg.bar?_setBar_of ho (by have e := Cfg.bar?_id ho; exact e) b']
    by_cases hb : b' = b
    · rw [ite_eq_left hb]; rfl
    · rw [ite_eq_right hb]; exact h'

/-- **A slot's share is carried**: what slot `sl` takes out of phase `n` of `b`, once every slot
handed in as allowed, is observer rights of other barriers, at their entry (`BarView.Carried`),
as each hand-in is. Provisional. -/
theorem CarryOk.share_carried {bg : BarGhost Blk Loc Cell Info} {k : Cfg σ μ E C R}
    (h : CarryOk cy bg k) {b : Tid} {π : BarProtocol Blk Loc Cell Info} {n sl : Nat}
    (hn : n < π.phases) (hall : ∀ s, s < π.slots → cy.carryIn π n s (bg.carried b n s))
    (hsl : sl < π.slots) : (cy.share π n (bg.carried b n) sl).Carried b := by
  obtain ⟨⟨hsub, -, -⟩, -⟩ := cy.share_spec hn hall
  refine ⟨fun s => ?_, fun b' s' π' e hy => ?_⟩
  · cases hy : cy.share π n (bg.carried b n) sl b s with
    | none => rfl
    | some y =>
      obtain ⟨π', e⟩ := y
      obtain ⟨s₀, -, e₀⟩ := hsub sl hsl b s (π', e) hy
      exact absurd rfl (h.vals b n s₀ b s π' e e₀).1
  · obtain ⟨s₀, -, e₀⟩ := hsub sl hsl b' s' (π', e) hy
    exact (h.vals b n s₀ b' s' π' e e₀).2.2

/-- **A free of barrier `b`** keeps what phases carry, once the ghost state drops `b`
(`BarGhost.free`): nothing of `b` is in transit, the other barriers stay, and `b`'s object stays,
so that what phases recorded may still name it. Provisional. -/
theorem CarryOk.free {bg : BarGhost Blk Loc Cell Info} {k k' : Cfg σ μ E C R}
    (h : CarryOk cy bg k) {b : Tid} (htr : ∀ s, bg.transit b s = none)
    (hbar : ∀ b', b' ≠ b → k'.bar? b' = k.bar? b') (hb : (k'.bar? b).isSome) :
    CarryOk cy (bg.free b) k' := by
  have hp : ∀ b', b' ≠ b → (bg.free b).protocol b' = bg.protocol b' := fun b' e => by
    simp [BarGhost.free, e]
  have hs : ∀ b' s', b' ≠ b → (bg.free b).slot b' s' = bg.slot b' s' := fun b' s' e => by
    simp [BarGhost.free, e]
  have hnb : ∀ b' π', (bg.free b).protocol b' = some π' → b' ≠ b := fun b' π' h' e => by
    subst e; simp [BarGhost.free] at h'
  refine ⟨fun b' s' b₀ n₀ ht => ?_, fun b₀ n₀ s₀ b' s' π' e hv => ?_,
    fun b₀ π₀ o s hp₀ ho hs' hw => ?_, fun b₀ π₀ o n hp₀ ho hn hn' => ?_⟩
  · have hne : b' ≠ b := fun e => by
      subst e; change bg.transit b' s' = _ at ht; rw [htr] at ht; cases ht
    obtain ⟨hnone, π', hp', h1, h2⟩ := h.transit b' s' b₀ n₀ ht
    exact ⟨by rw [hs b' s' hne]; exact hnone, π', by rw [hp b' hne]; exact hp', h1, h2⟩
  · obtain ⟨h1, h2, h3⟩ := h.vals b₀ n₀ s₀ b' s' π' e hv
    refine ⟨h1, ?_, h3⟩
    by_cases hne : b' = b
    · subst hne; exact .inr ⟨by simp [BarGhost.free], hb⟩
    · rw [hp b' hne, hbar b' hne]; exact h2
  · have hne := hnb b₀ π₀ hp₀
    rw [hp b₀ hne] at hp₀; rw [hbar b₀ hne] at ho; rw [hs b₀ s hne] at hw
    exact h.cur b₀ π₀ o s hp₀ ho hs' hw
  · have hne := hnb b₀ π₀ hp₀
    rw [hp b₀ hne] at hp₀; rw [hbar b₀ hne] at ho
    obtain ⟨h1, h2⟩ := h.prev b₀ π₀ o n hp₀ ho hn hn'
    exact ⟨h1, fun sl hsl hw => h2 sl hsl (by rw [hs b₀ sl hne] at hw; exact hw)⟩

end CarryOkMoves

/-! ### The pool's barrier moves -/

theorem Cfg.setBar_ids (k : Cfg σ μ E C R) (o : Bar) :
    (k.setBar o).bars.map Bar.id = k.bars.map Bar.id := by
  simp only [Cfg.setBar, List.map_map]
  exact List.map_congr_left fun u _ => by by_cases h : u.id = o.id <;> simp [h]

theorem Cfg.mem_setBar {k : Cfg σ μ E C R} {o o' : Bar} (h : o' ∈ (k.setBar o).bars) :
    o' ∈ k.bars ∨ o'.id = o.id := by
  simp only [Cfg.setBar, List.mem_map] at h
  obtain ⟨u, hu, e⟩ := h
  by_cases hu' : u.id = o.id
  · simp only [hu', ite_true] at e; subst e; exact .inr rfl
  · simp only [hu', ite_false] at e; subst e; exact .inl hu

/-- **A barrier object with `tested` kept or set agrees with the protocol as the object did**: the
agreement reads `tested` only as what a test made (`BarOk.polled`), which a test only sets
(`Bar.observe_tested`). Provisional. -/
theorem BarOk.tested {π : BarProtocol Blk Loc Cell Info} {o : Bar} {sl : Nat → Option BarSlot}
    (h : BarOk π o sl) (t : Bool) (ht : o.tested = true → t = true) :
    BarOk π { o with tested := t } sl :=
  ⟨h.expected, h.strict, h.out, h.account, h.bound, h.keys, h.gone, h.full, h.late, h.rights,
    h.next, h.rights_over, h.tx, h.lent_none, h.obs, h.unfreed, h.polls_wait,
    fun s u hs h0 hp hi => ht (h.polled s u hs h0 hp hi), h.moves,
    h.lag.frame rfl (fun _ t _ _ hs _ => ⟨t, hs⟩) fun _ sg _ hs => ⟨sg, hs, Nat.le_refl _⟩⟩

/-- **Keeping or setting a barrier's `tested` keeps the barriers' agreement** (`Bar.observe`, the
pool's test, only sets it): the agreement reads `tested` only as what a test made
(`BarOk.polled`), and the threads and the other barriers stay. Provisional. -/
theorem BarsOk.setTested {bg : BarGhost Blk Loc Cell Info} {k : Cfg σ μ E C R} (h : BarsOk bg k jn)
    {b : Tid} {o : Bar} (ho : k.bar? b = some o) (t : Bool) (ht : o.tested = true → t = true) :
    BarsOk bg (k.setBar { o with tested := t }) jn where
  object b' π hp := by
    obtain ⟨o', ho', hok⟩ := h.object b' π hp
    rw [Cfg.bar?_setBar]
    by_cases hb : b' = o.id
    · have hb' : b' = ({ o with tested := t } : Bar).id := hb
      have e : b' = b := hb.trans (Cfg.bar?_id ho)
      subst e
      rw [ho] at ho'; cases ho'
      rw [ite_eq_left hb', ho]
      exact ⟨_, rfl, hok.tested t ht⟩
    · have hb' : ¬ b' = ({ o with tested := t } : Bar).id := hb
      rw [ite_eq_right hb']
      exact ⟨o', ho', hok⟩
  slot_protocol := h.slot_protocol
  nodup := by rw [Cfg.setBar_ids]; exact h.nodup
  made o' ho' := by
    rcases Cfg.mem_setBar ho' with ho' | e
    · exact h.made o' ho'
    · obtain ⟨t', j, hj, e'⟩ := h.made o (List.mem_of_find?_eq_some ho)
      exact ⟨t', j, hj, e.trans e'⟩
  has := h.has
  exited_exist b' o' ho' := by
    rw [Cfg.bar?_setBar] at ho'
    by_cases hb : b' = o.id
    · have hb' : b' = ({ o with tested := t } : Bar).id := hb
      have e : b' = b := hb.trans (Cfg.bar?_id ho)
      subst e
      rw [ite_eq_left hb', ho] at ho'; cases ho'
      exact h.exited_exist b' o ho
    · have hb' : ¬ b' = ({ o with tested := t } : Bar).id := hb
      rw [ite_eq_right hb'] at ho'
      exact h.exited_exist b' o' ho'
  waits := h.waits
  slot_waits := h.slot_waits
  one := h.one
  level := h.level
  active := h.active
  active_pend := h.active_pend
  level_pend := h.level_pend

/-- **Changing a barrier's `tested` keeps what the barriers hold**: it reads no `tested`.
Provisional. -/
theorem barsHeld_setTested {bg : BarGhost Blk Loc Cell Info} {k : Cfg σ μ E C R} {b : Tid}
    {o : Bar} (ho : k.bar? b = some o) (t : Bool) :
    barsHeld bg (k.setBar { o with tested := t }) = barsHeld bg k := by
  unfold barsHeld
  rw [Cfg.setBar_ids]
  refine sepAll_congr fun b' _ => ?_
  unfold barHeld
  rw [Cfg.bar?_setBar]
  by_cases hb : b' = o.id
  · have hb' : b' = ({ o with tested := t } : Bar).id := hb
    have e : b' = b := hb.trans (Cfg.bar?_id ho)
    subst e
    rw [ite_eq_left hb', ho]
    cases bg.protocol b' with
    | none => rfl
    | some π => rfl
  · have hb' : ¬ b' = ({ o with tested := t } : Bar).id := hb
    rw [ite_eq_right hb']

theorem Cfg.bar?_mem {k : Cfg σ μ E C R} {b : Tid} {o : Bar} (h : k.bar? b = some o) :
    o ∈ k.bars := List.mem_of_find?_eq_some h

theorem Cfg.get_upd_of {k : Cfg σ μ E C R} {i : Tid} {th th' : Thr σ μ E C R}
    (hth : k.get i = some th) (hid : th'.id = th.id) (t : Tid) :
    (k.upd i th').get t = if t = i then some th' else k.get t := by
  rw [Cfg.get_upd _ (by rw [hid]; exact Cfg.get_id hth)]
  by_cases h : t = i
  · subst h; simp [hth]
  · simp [h]

/-- **A barrier move of thread `i` on slot `s` of barrier `b`, issuing entries `X` of `b` to `i`**
keeps the agreement, given the barrier's agreement after it (`BarOk`): the move changes `i`'s entry
(not its count of creations), replaces `b`'s object, sets slot `s` (held by `i`) to `v`, issues the
entries `X` (other than `s`, without a state before) to `i`, idle at phase `m`, and `i` waits for a
phase before and after it exactly at the slot's waiting state; a new waiting slot follows the level
rule, the entries issued included, and `i` is neither finished nor waiting for a join after it, but
one `jn` admits. Provisional. -/
theorem BarsOk.moveIssue {bg : BarGhost Blk Loc Cell Info} {k k' : Cfg σ μ E C R}
    (h : BarsOk bg k jn) {i b : Tid} {th th' : Thr σ μ E C R} {s : Nat}
    {π : BarProtocol Blk Loc Cell Info} {o o' : Bar} {v : Option BarSlot} {X : Nat → Bool}
    {m : Nat} (hth : k.get i = some th)
    (hget : ∀ t, k'.get t = if t = i then some th' else k.get t) (hkids : th'.kids = th.kids)
    (hbar : ∀ b', k'.bar? b' = if b' = b then some o' else k.bar? b')
    (hbars : ∀ o'' ∈ k'.bars, o'' ∈ k.bars ∨ o''.id = b)
    (hids : k'.bars.map Bar.id = k.bars.map Bar.id)
    (hb : bg.protocol b = some π) (ho : k.bar? b = some o)
    (hok : BarOk π o' (fun s' => if s' = s then v else
      if X s' = true then some (.idle i m) else bg.slot b s'))
    (hex : ∀ t ∈ o'.exited, t ∈ o.exited ∨ t = i)
    (hsi : ∃ sg, bg.slot b s = some sg ∧ sg.who = i) (hvi : ∀ sg, v = some sg → sg.who = i)
    (hX : ∀ s', X s' = true → s' ≠ s ∧ bg.slot b s' = none)
    (hw : ∀ b'' n, th.status.barWait = some (b'', n) → b'' = b ∧ bg.slot b s = some (.wait i n))
    (hw' : ∀ b'' n, th'.status.barWait = some (b'', n) ↔ (b'' = b ∧ v = some (.wait i n)))
    (hlv : ∀ n, v = some (.wait i n) → ∀ b' s' m' π', ¬ (b' = b ∧ s' = s) →
      (bg.issue b X i m).slot b' s' = some (.idle i m') → bg.protocol b' = some π' →
        m' < π'.phases → π.level n < π'.level m')
    (hlvp : ∀ n, v = some (.wait i n) → ∀ b' s' m' π', ¬ (b' = b ∧ s' = s) →
      bg.slot b' s' = some (.pend i m') → bg.protocol b' = some π' → m' + 1 < π'.phases →
        π.level n < π'.level (m' + 1))
    (hst' : (∀ r, th'.status ≠ .done r) ∧
      (∀ u f, th'.status = .blocked (.join u f) → jn i u)) :
    BarsOk ((bg.issue b X i m).setSlot b s v) k' jn := by
  have hsl : ∀ b' s', ((bg.issue b X i m).setSlot b s v).slot b' s' =
      if b' = b ∧ s' = s then v else
        if b' = b ∧ X s' = true then some (.idle i m) else bg.slot b' s' :=
    fun _ _ => rfl
  have hsl₀ : ∀ b' s', ¬ (b' = b ∧ s' = s) → ¬ (b' = b ∧ X s' = true) →
      ((bg.issue b X i m).setSlot b s v).slot b' s' = bg.slot b' s' := fun b' s' h1 h2 => by
    rw [hsl, ite_eq_right h1, ite_eq_right h2]
  have hkid : ∀ t, k'.kidsOf t = k.kidsOf t := fun t => by
    unfold Cfg.kidsOf; rw [hget]
    by_cases ht : t = i
    · subst ht; rw [ite_eq_left rfl, hth]; simp [hkids]
    · rw [ite_eq_right ht]
  have hhas : ∀ t, k.has t = true → k'.has t = true := fun t ht => by
    unfold Cfg.has at ht ⊢; rw [hget]; by_cases hti : t = i <;> simp [hti, ht]
  have hhasi : k'.has i = true := by simp [Cfg.has, hget]
  have hbw : ∀ t, k'.barWait t = if t = i then th'.status.barWait else k.barWait t := fun t => by
    simp only [Cfg.barWait, hget]; by_cases ht : t = i <;> simp [ht]
  have hthw : k.barWait i = th.status.barWait := Cfg.barWait_of_get hth
  obtain ⟨sg₀, hs₀, hw₀⟩ := hsi
  -- an entry issued had no state, and is no waiting slot after
  have hXn : ∀ b' s', b' = b ∧ X s' = true → bg.slot b' s' = none := fun b' s' ⟨e, hx⟩ => by
    subst e; exact (hX s' hx).2
  -- a waiting slot other than `(b, s)` is not `i`'s
  have hnoti : ∀ b' s' t n, bg.slot b' s' = some (.wait t n) → ¬ (b' = b ∧ s' = s) → t ≠ i := by
    rintro b' s' t n hs' hne rfl
    have hwt := h.slot_waits b' s' t n hs'
    rw [hthw] at hwt
    obtain ⟨rfl, hs⟩ := hw b' n hwt
    exact hne ⟨rfl, (h.one b' s t n b' s' n hs hs').2⟩
  -- the new state of an entry: the slot moved, an entry issued, or an old one
  have hcase : ∀ b' s' sg, ((bg.issue b X i m).setSlot b s v).slot b' s' = some sg →
      ((b' = b ∧ s' = s) ∧ v = some sg) ∨ (¬ (b' = b ∧ s' = s) ∧ (b' = b ∧ X s' = true) ∧
        sg = .idle i m) ∨ (¬ (b' = b ∧ s' = s) ∧ ¬ (b' = b ∧ X s' = true) ∧
          bg.slot b' s' = some sg) := by
    intro b' s' sg hs'
    rw [hsl] at hs'
    by_cases e₁ : b' = b ∧ s' = s
    · exact .inl ⟨e₁, by rw [ite_eq_left e₁] at hs'; exact hs'⟩
    · rw [ite_eq_right e₁] at hs'
      by_cases e₂ : b' = b ∧ X s' = true
      · rw [ite_eq_left e₂] at hs'; cases hs'; exact .inr (.inl ⟨e₁, e₂, rfl⟩)
      · rw [ite_eq_right e₂] at hs'; exact .inr (.inr ⟨e₁, e₂, hs'⟩)
  refine ⟨fun b'' π'' hb'' => ?_, fun b'' s'' sg hs'' => ?_, by rw [hids]; exact h.nodup,
    fun o'' ho'' => ?_, fun b'' s'' sg hs'' => ?_, fun b'' o'' ho'' t ht => ?_,
    fun t b'' n hwt => ?_, fun b'' s'' t n hs'' => ?_, fun b₁ s₁ t n₁ b₂ s₂ n₂ h₁ h₂ => ?_,
    fun b₁ s₁ t n₁ π₁ b₂ s₂ m' π₂ h₁ hb₁ h₂ hb₂ hm => ?_, fun b'' s'' t m' π'' hb'' hs'' hm => ?_,
    fun b'' s'' t m' π'' hb'' hs'' hm => ?_,
    fun b₁ s₁ t n₁ π₁ b₂ s₂ m' π₂ h₁ hb₁ h₂ hb₂ hm => ?_⟩
  · -- object
    change bg.protocol b'' = some π'' at hb''
    by_cases hbb : b'' = b
    · subst hbb; rw [hb] at hb''; cases hb''
      refine ⟨o', by rw [hbar]; simp, ?_⟩
      have : ((bg.issue b'' X i m).setSlot b'' s v).slot b'' = fun s' => if s' = s then v else
          if X s' = true then some (.idle i m) else bg.slot b'' s' := by
        funext s'; simp [hsl]
      rw [this]; exact hok
    · obtain ⟨o₁, ho₁, hok₁⟩ := h.object b'' π'' hb''
      refine ⟨o₁, by rw [hbar]; simp [hbb, ho₁], ?_⟩
      have : ((bg.issue b X i m).setSlot b s v).slot b'' = bg.slot b'' := by
        funext s'; simp [hsl, hbb]
      rw [this]; exact hok₁
  · -- slot_protocol
    show (bg.protocol b'').isSome = true
    rcases hcase b'' s'' sg hs'' with ⟨⟨rfl, -⟩, -⟩ | ⟨-, ⟨rfl, -⟩, -⟩ | ⟨-, -, e⟩
    · rw [hb]; rfl
    · rw [hb]; rfl
    · exact h.slot_protocol b'' s'' sg e
  · -- made
    rcases hbars o'' ho'' with hm | hid
    · obtain ⟨t, j, hj, e⟩ := h.made o'' hm; exact ⟨t, j, by rw [hkid]; exact hj, e⟩
    · obtain ⟨t, j, hj, e⟩ := h.made o (Cfg.bar?_mem ho)
      exact ⟨t, j, by rw [hkid]; exact hj, by rw [hid, ← e, Cfg.bar?_id ho]⟩
  · -- has
    rcases hcase b'' s'' sg hs'' with ⟨-, e⟩ | ⟨-, -, rfl⟩ | ⟨-, -, e⟩
    · rw [hvi sg e]; exact hhasi
    · exact hhasi
    · exact hhas _ (h.has b'' s'' sg e)
  · -- exited_exist
    rw [hbar] at ho''
    by_cases hbb : b'' = b
    · simp only [hbb, ite_true, Option.some.injEq] at ho''; subst ho''
      rcases hex t ht with ht | rfl
      · exact hhas _ (h.exited_exist b o ho t ht)
      · exact hhasi
    · simp only [hbb, ite_false] at ho''; exact hhas _ (h.exited_exist b'' o'' ho'' t ht)
  · -- waits
    rw [hbw] at hwt
    by_cases hti : t = i
    · subst hti; simp only [ite_true] at hwt
      obtain ⟨rfl, hv⟩ := (hw' b'' n).1 hwt
      refine ⟨s, ?_⟩; rw [hsl]; simp only [and_self, ite_true]; exact hv
    · simp only [hti, ite_false] at hwt
      obtain ⟨s'', hs''⟩ := h.waits t b'' n hwt
      refine ⟨s'', ?_⟩
      have hne : ¬ (b'' = b ∧ s'' = s) := fun ⟨e₁, e₂⟩ => by
        subst e₁ e₂; rw [hs₀] at hs''; cases hs''; exact hti (by simpa [BarSlot.who] using hw₀)
      have hne' : ¬ (b'' = b ∧ X s'' = true) := fun e => by rw [hXn _ _ e] at hs''; cases hs''
      rw [hsl₀ _ _ hne hne']; exact hs''
  · -- slot_waits
    rcases hcase b'' s'' _ hs'' with ⟨⟨rfl, rfl⟩, e⟩ | ⟨-, -, e⟩ | ⟨hne, -, e⟩
    · have := hvi _ e; simp only [BarSlot.who] at this; subst this
      rw [hbw]; simp only [ite_true]; exact (hw' b'' n).2 ⟨rfl, e⟩
    · cases e
    · have hti := hnoti b'' s'' t n e hne
      rw [hbw]; simp only [hti, ite_false]; exact h.slot_waits b'' s'' t n e
  · -- one
    rcases hcase b₁ s₁ _ h₁ with ⟨e₁, f₁⟩ | ⟨-, -, f₁⟩ | ⟨e₁, -, f₁⟩
    · rcases hcase b₂ s₂ _ h₂ with ⟨e₂, f₂⟩ | ⟨-, -, f₂⟩ | ⟨e₂, -, f₂⟩
      · rw [e₁.1, e₁.2, e₂.1, e₂.2]; exact ⟨rfl, rfl⟩
      · cases f₂
      · have := hvi _ f₁; simp only [BarSlot.who] at this
        exact absurd this (hnoti b₂ s₂ t n₂ f₂ e₂)
    · cases f₁
    · rcases hcase b₂ s₂ _ h₂ with ⟨e₂, f₂⟩ | ⟨-, -, f₂⟩ | ⟨e₂, -, f₂⟩
      · have := hvi _ f₂; simp only [BarSlot.who] at this
        exact absurd this (hnoti b₁ s₁ t n₁ f₁ e₁)
      · cases f₂
      · exact h.one b₁ s₁ t n₁ b₂ s₂ n₂ f₁ f₂
  · -- level
    change bg.protocol _ = _ at hb₁ hb₂
    rcases hcase b₁ s₁ _ h₁ with ⟨⟨rfl, rfl⟩, f₁⟩ | ⟨-, -, f₁⟩ | ⟨e₁, -, f₁⟩
    · have := hvi _ f₁; simp only [BarSlot.who] at this; subst this
      rw [hb] at hb₁; cases hb₁
      rcases hcase b₂ s₂ _ h₂ with ⟨e₂, f₂⟩ | ⟨e₂, e₂', f₂⟩ | ⟨e₂, e₂', f₂⟩
      · rw [f₁] at f₂; cases f₂
      · refine hlv n₁ f₁ b₂ s₂ m' π₂ e₂ ?_ hb₂ hm
        cases f₂; show (if b₂ = b₁ ∧ X s₂ = true then _ else _) = _; rw [ite_eq_left e₂']
      · refine hlv n₁ f₁ b₂ s₂ m' π₂ e₂ ?_ hb₂ hm
        show (if b₂ = b₁ ∧ X s₂ = true then _ else _) = _; rw [ite_eq_right e₂']; exact f₂
    · cases f₁
    · have hti := hnoti b₁ s₁ t n₁ f₁ e₁
      rcases hcase b₂ s₂ _ h₂ with ⟨-, f₂⟩ | ⟨-, -, f₂⟩ | ⟨-, -, f₂⟩
      · exact absurd (by simpa [BarSlot.who] using hvi _ f₂) hti
      · cases f₂; exact absurd rfl hti
      · exact h.level b₁ s₁ t n₁ π₁ b₂ s₂ m' π₂ f₁ hb₁ f₂ hb₂ hm
  · -- active
    change bg.protocol _ = _ at hb''
    rcases hcase b'' s'' _ hs'' with ⟨-, f⟩ | ⟨-, -, f⟩ | ⟨-, -, f⟩
    · have := hvi _ f; simp only [BarSlot.who] at this; subst this
      exact ⟨th', by simp [hget], hst'⟩
    · cases f; exact ⟨th', by simp [hget], hst'⟩
    · obtain ⟨th₀, h₀, hd, hj⟩ := h.active b'' s'' t m' π'' hb'' f hm
      by_cases hti : t = i
      · subst hti; exact ⟨th', by simp [hget], hst'⟩
      · exact ⟨th₀, by rw [hget]; simp [hti, h₀], hd, hj⟩
  · -- active_pend
    change bg.protocol _ = _ at hb''
    rcases hcase b'' s'' _ hs'' with ⟨-, f⟩ | ⟨-, -, f⟩ | ⟨-, -, f⟩
    · have := hvi _ f; simp only [BarSlot.who] at this; subst this
      exact ⟨th', by simp [hget], hst'⟩
    · cases f
    · obtain ⟨th₀, h₀, hd, hj⟩ := h.active_pend b'' s'' t m' π'' hb'' f hm
      by_cases hti : t = i
      · subst hti; exact ⟨th', by simp [hget], hst'⟩
      · exact ⟨th₀, by rw [hget]; simp [hti, h₀], hd, hj⟩
  · -- level_pend
    change bg.protocol _ = _ at hb₁ hb₂
    rcases hcase b₁ s₁ _ h₁ with ⟨⟨rfl, rfl⟩, f₁⟩ | ⟨-, -, f₁⟩ | ⟨e₁, -, f₁⟩
    · have := hvi _ f₁; simp only [BarSlot.who] at this; subst this
      rw [hb] at hb₁; cases hb₁
      rcases hcase b₂ s₂ _ h₂ with ⟨e₂, f₂⟩ | ⟨-, -, f₂⟩ | ⟨e₂, -, f₂⟩
      · rw [f₁] at f₂; cases f₂
      · cases f₂
      · exact hlvp n₁ f₁ b₂ s₂ m' π₂ e₂ f₂ hb₂ hm
    · cases f₁
    · have hti := hnoti b₁ s₁ t n₁ f₁ e₁
      rcases hcase b₂ s₂ _ h₂ with ⟨-, f₂⟩ | ⟨-, -, f₂⟩ | ⟨-, -, f₂⟩
      · exact absurd (by simpa [BarSlot.who] using hvi _ f₂) hti
      · cases f₂
      · exact h.level_pend b₁ s₁ t n₁ π₁ b₂ s₂ m' π₂ f₁ hb₁ f₂ hb₂ hm

/-- **A barrier move of thread `i` on slot `s` of barrier `b`** keeps the agreement, given the
barrier's agreement after it (`BarOk`): `BarsOk.moveIssue` issuing nothing. -/
theorem BarsOk.move {bg : BarGhost Blk Loc Cell Info} {k k' : Cfg σ μ E C R} (h : BarsOk bg k jn)
    {i b : Tid} {th th' : Thr σ μ E C R} {s : Nat} {π : BarProtocol Blk Loc Cell Info} {o o' : Bar}
    {v : Option BarSlot} (hth : k.get i = some th)
    (hget : ∀ t, k'.get t = if t = i then some th' else k.get t) (hkids : th'.kids = th.kids)
    (hbar : ∀ b', k'.bar? b' = if b' = b then some o' else k.bar? b')
    (hbars : ∀ o'' ∈ k'.bars, o'' ∈ k.bars ∨ o''.id = b)
    (hids : k'.bars.map Bar.id = k.bars.map Bar.id)
    (hb : bg.protocol b = some π) (ho : k.bar? b = some o)
    (hok : BarOk π o' (fun s' => if s' = s then v else bg.slot b s'))
    (hex : ∀ t ∈ o'.exited, t ∈ o.exited ∨ t = i)
    (hsi : ∃ sg, bg.slot b s = some sg ∧ sg.who = i) (hvi : ∀ sg, v = some sg → sg.who = i)
    (hw : ∀ b'' n, th.status.barWait = some (b'', n) → b'' = b ∧ bg.slot b s = some (.wait i n))
    (hw' : ∀ b'' n, th'.status.barWait = some (b'', n) ↔ (b'' = b ∧ v = some (.wait i n)))
    (hlv : ∀ n, v = some (.wait i n) → ∀ b' s' m π', ¬ (b' = b ∧ s' = s) →
      bg.slot b' s' = some (.idle i m) → bg.protocol b' = some π' → m < π'.phases →
          π.level n < π'.level m)
    (hlvp : ∀ n, v = some (.wait i n) → ∀ b' s' m π', ¬ (b' = b ∧ s' = s) →
      bg.slot b' s' = some (.pend i m) → bg.protocol b' = some π' → m + 1 < π'.phases →
        π.level n < π'.level (m + 1))
    (hst' : (∀ r, th'.status ≠ .done r) ∧
      (∀ u f, th'.status = .blocked (.join u f) → jn i u)) :
    BarsOk (bg.setSlot b s v) k' jn := by
  have e := h.moveIssue (X := fun _ => false) (m := 0) hth hget hkids hbar hbars hids hb ho hok hex
    hsi hvi (fun _ e => by cases e) hw hw' (fun n hv b' s' m π' hne hs' => hlv n hv b' s' m π' hne
      (by rw [← hs']; simp [BarGhost.issue])) hlvp hst'
  rwa [BarGhost.issue_false] at e

/-- **The next creation's id is fresh**: no barrier has it (`BarsOk.made`), so the ghost state has
no protocol and no slot for it. -/
theorem BarsOk.fresh {bg : BarGhost Blk Loc Cell Info} {k : Cfg σ μ E C R} (h : BarsOk bg k jn)
    {i : Tid} {th : Thr σ μ E C R} (hth : k.get i = some th) :
    (∀ o ∈ k.bars, o.id ≠ th.next) ∧ k.bar? th.next = none ∧ bg.protocol th.next = none ∧
      ∀ s, bg.slot th.next s = none := by
  have hid : th.id = i := Cfg.get_id hth
  have hkid0 : k.kidsOf i = th.kids := by simp [Cfg.kidsOf, hth]
  have hfresh : ∀ o ∈ k.bars, o.id ≠ th.next := by
    intro o ho e
    obtain ⟨t, j, hj, e'⟩ := h.made o ho
    rw [e, Thr.next, hid, Tid.child_inj] at e'
    obtain ⟨rfl, rfl⟩ := e'
    rw [hkid0] at hj; exact Nat.lt_irrefl _ hj
  have hnone : k.bar? th.next = none := by
    unfold Cfg.bar?; rw [List.find?_eq_none]; intro o ho; simpa using hfresh o ho
  have hbp : bg.protocol th.next = none := by
    cases e : bg.protocol th.next with
    | none => rfl
    | some π' => obtain ⟨o, ho, -⟩ := h.object _ π' e; rw [hnone] at ho; cases ho
  refine ⟨hfresh, hnone, hbp, fun s => ?_⟩
  cases e : bg.slot th.next s with
  | none => rfl
  | some sg => have := h.slot_protocol _ s sg e; rw [hbp] at this; cases this

/-- **A barrier's creation** keeps the agreement: its id, the creator's next one, is no barrier's
yet (`BarsOk.made`), so the ghost state has nothing for it; its creator holds all its slots, idle
at phase `0`, and resumes running. -/
theorem BarsOk.create {bg : BarGhost Blk Loc Cell Info} {k : Cfg σ μ E C R} (h : BarsOk bg k jn)
    {i : Tid} {th : Thr σ μ E C R} (hth : k.get i = some th) (hiw : th.status.barWait = none)
    (π : BarProtocol Blk Loc Cell Info) (c : C) (eo : Bool) :
    BarsOk (bg.create th.next π i) (k.create i th π.slots π.strict c eo) jn := by
  have hid : th.id = i := Cfg.get_id hth
  obtain ⟨hfresh, hnone, hbp, hsl0⟩ := h.fresh hth
  have hex : ∃ th' : Thr σ μ E C R, th' = { th with kids := th.kids + 1, status := .run c } :=
    ⟨_, rfl⟩
  obtain ⟨th', hth'⟩ := hex
  have hget : ∀ t, (k.create i th π.slots π.strict c eo).get t =
      if t = i then some th' else k.get t := by
    intro t; rw [hth']
    exact Cfg.get_upd_of (k := k) hth
      (show ({ th with kids := th.kids + 1, status := .run c } : Thr σ μ E C R).id = th.id
        from rfl) t
  have hbar :=
    Cfg.bar?_create_of (i := i) (n := π.slots) (st := π.strict) (c := c) (eo := eo) hnone
  have hkid : ∀ t, k.kidsOf t ≤ (k.create i th π.slots π.strict c eo).kidsOf t := fun t => by
    simp only [Cfg.kidsOf, hget]; by_cases ht : t = i <;> simp [ht, hth, hth']
  have hhas : ∀ t, k.has t = true → (k.create i th π.slots π.strict c eo).has t = true :=
      fun t ht => by
    unfold Cfg.has at ht ⊢; rw [hget]; by_cases hti : t = i <;> simp [hti, ht]
  have hbw : ∀ t, (k.create i th π.slots π.strict c eo).barWait t = k.barWait t := fun t => by
    unfold Cfg.barWait; rw [hget]
    by_cases ht : t = i
    · subst ht; rw [ite_eq_left rfl, hth]
      show th'.status.barWait = th.status.barWait; rw [hiw, hth']; rfl
    · rw [ite_eq_right ht]
  have hiw' : k.barWait i = none := by rw [Cfg.barWait_of_get hth, hiw]
  have hsl : ∀ b' s, (bg.create th.next π i).slot b' s =
      if b' = th.next then π.startSlots i s else bg.slot b' s :=
    fun _ _ => rfl
  -- the new barrier's entries are its creator's, idle at phase `0` or past every phase
  have hnew : ∀ s sg, π.startSlots i s = some sg →
      sg = .idle i 0 ∨ sg = .idle i (π.phases + 1) := by
    intro s sg h; unfold BarProtocol.startSlots at h; split at h
    · cases h; exact .inl rfl
    · split at h
      · cases h; rcases π.obsAt_cases 0 with e | ⟨-, -, e⟩ <;> rw [e] <;> simp
      · cases h
  have hbp' : ∀ b',
      (bg.create th.next π i).protocol b' = if b' = th.next then some π else bg.protocol b' :=
    fun _ => rfl
  -- the old slots are not the new barrier's
  have hold : ∀ b' s sg, bg.slot b' s = some sg → b' ≠ th.next := fun b' s sg hs e => by
    subst e; rw [hsl0] at hs; cases hs
  refine ⟨fun b π' hb => ?_, fun b s sg hs => ?_, ?_, fun o ho => ?_, fun b s sg hs => ?_,
    fun b o ho t ht => ?_, fun t b n hw => ?_, fun b s t n hs => ?_,
    fun b s t n b' s' n' hs hs' => ?_, fun b s t n π₁ b' s' n' π' hs hb hs' hb' hn => ?_,
    fun b s t n π' hb hs hn => ?_, fun b s t n π' hb hs hn => ?_,
    fun b s t n π₁ b' s' n' π' hs hb hs' hb' hn => ?_⟩
  · rw [hbp'] at hb
    by_cases hbn : b = th.next
    · subst hbn; simp only [ite_true, Option.some.injEq] at hb; cases hb
      have hsl' : (bg.create th.next π i).slot th.next = π.startSlots i := by
        funext s; simp [hsl]
      exact ⟨_, by rw [hbar, ite_eq_left rfl], by rw [hsl']; exact BarOk.create⟩
    · simp only [hbn, ite_false] at hb
      obtain ⟨o, ho, hok⟩ := h.object b π' hb
      refine ⟨o, by rw [hbar]; simp [hbn, ho], ?_⟩
      have : (bg.create th.next π i).slot b = bg.slot b := by funext s; simp [hsl, hbn]
      rw [this]; exact hok
  · rw [hsl] at hs; rw [hbp']
    by_cases hbn : b = th.next
    · simp [hbn]
    · simp only [hbn, ite_false] at hs ⊢; exact h.slot_protocol b s sg hs
  · show ((k.bars ++ [_]).map Bar.id).Nodup
    rw [List.map_append, List.nodup_append]
    refine ⟨h.nodup, by simp, ?_⟩
    simp only [List.map_cons, List.map_nil, List.mem_singleton]
    intro a ha b hb e
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 ha
    exact hfresh o ho (by rw [e, hb]; rfl)
  · rcases List.mem_append.1 ho with ho | ho
    · obtain ⟨t, j, hj, e⟩ := h.made o ho
      exact ⟨t, j, Nat.lt_of_lt_of_le hj (hkid t), e⟩
    · simp only [List.mem_singleton] at ho; subst ho
      refine ⟨i, th.kids, ?_, by simp [Bar.mk', Thr.next, hid]⟩
      simp [Cfg.kidsOf, hget, hth']
  · rw [hsl] at hs
    by_cases hbn : b = th.next
    · simp only [hbn, ite_true] at hs
      rcases hnew s sg hs with rfl | rfl <;> simp [Cfg.has, hget, BarSlot.who]
    · simp only [hbn, ite_false] at hs; exact hhas _ (h.has b s sg hs)
  · rw [hbar] at ho
    by_cases hbn : b = th.next
    · simp only [hbn, ite_true, Option.some.injEq] at ho; subst ho; simp [Bar.mk'] at ht
    · simp only [hbn, ite_false] at ho; exact hhas _ (h.exited_exist b o ho t ht)
  · rw [hbw] at hw
    obtain ⟨s, hs⟩ := h.waits t b n hw
    exact ⟨s, by rw [hsl]; simp [hold b s _ hs, hs]⟩
  · rw [hsl] at hs
    by_cases hbn : b = th.next
    · simp only [hbn, ite_true] at hs; rcases hnew _ _ hs with e | e <;> cases e
    · simp only [hbn, ite_false] at hs; rw [hbw]; exact h.slot_waits b s t n hs
  · rw [hsl] at hs hs'
    by_cases hbn : b = th.next
    · simp only [hbn, ite_true] at hs; rcases hnew _ _ hs with e | e <;> cases e
    by_cases hbn' : b' = th.next
    · simp only [hbn', ite_true] at hs'; rcases hnew _ _ hs' with e | e <;> cases e
    simp only [hbn, hbn', ite_false] at hs hs'; exact h.one b s t n b' s' n' hs hs'
  · rw [hsl] at hs hs'; rw [hbp'] at hb hb'
    by_cases hbn : b = th.next
    · simp only [hbn, ite_true] at hs; rcases hnew _ _ hs with e | e <;> cases e
    simp only [hbn, ite_false] at hs hb
    by_cases hbn' : b' = th.next
    · simp only [hbn', ite_true] at hs'
      rcases hnew _ _ hs' with e | e <;> cases e <;>
        (have := h.slot_waits b s i n hs; rw [hiw'] at this; cases this)
    · simp only [hbn', ite_false] at hs' hb'; exact h.level b s t n π₁ b' s' n' π' hs hb hs' hb' hn
  · rw [hsl] at hs; rw [hbp'] at hb
    by_cases hbn : b = th.next
    · simp only [hbn, ite_true] at hs
      rcases hnew _ _ hs with e | e <;> cases e <;>
        (refine ⟨th', by simp [hget], ?_, ?_⟩ <;> simp [hth'])
    · simp only [hbn, ite_false] at hs hb
      obtain ⟨th₀, h₀, hd, hj⟩ := h.active b s t n π' hb hs hn
      by_cases hti : t = i
      · subst hti; refine ⟨th', by simp [hget], ?_, ?_⟩ <;> simp [hth']
      · exact ⟨th₀, by rw [hget]; simp [hti, h₀], hd, hj⟩
  · rw [hsl] at hs; rw [hbp'] at hb
    by_cases hbn : b = th.next
    · simp only [hbn, ite_true] at hs; rcases hnew _ _ hs with e | e <;> cases e
    · simp only [hbn, ite_false] at hs hb
      obtain ⟨th₀, h₀, hd, hj⟩ := h.active_pend b s t n π' hb hs hn
      by_cases hti : t = i
      · subst hti; refine ⟨th', by simp [hget], ?_, ?_⟩ <;> simp [hth']
      · exact ⟨th₀, by rw [hget]; simp [hti, h₀], hd, hj⟩
  · rw [hsl] at hs hs'; rw [hbp'] at hb hb'
    by_cases hbn : b = th.next
    · simp only [hbn, ite_true] at hs; rcases hnew _ _ hs with e | e <;> cases e
    simp only [hbn, ite_false] at hs hb
    by_cases hbn' : b' = th.next
    · simp only [hbn', ite_true] at hs'; rcases hnew _ _ hs' with e | e <;> cases e
    · simp only [hbn', ite_false] at hs' hb'
      exact h.level_pend b s t n π₁ b' s' n' π' hs hb hs' hb' hn

/-! ## What a barrier holds across its moves -/

section BarRes

variable {π : BarProtocol Blk Loc Cell Info} {o : Bar} {sl : Nat → Option BarSlot}

theorem held_phase {o' : Bar} (h : o'.phase = o.phase) : π.held o' = π.held o := by
  funext x s; rcases x with _ | ⟨t, m⟩ | ⟨t, m⟩ <;> simp [BarProtocol.held, h]

/-- Provisional: what a barrier holds for a right depends on its phase only. -/
theorem heldR_phase {o' : Bar} (h : o'.phase = o.phase) : π.heldR o' = π.heldR o := by
  funext x c; rcases x with _ | ⟨t, m⟩ | ⟨t, m⟩ <;> simp [BarProtocol.heldR, h]

/-- Provisional: what a barrier holds depends on its phase only. -/
theorem holds_phase {o' : Bar} (h : o'.phase = o.phase) : π.holds o' = π.holds o := by
  funext sl; unfold BarProtocol.holds; rw [held_phase h, heldR_phase h, BarProtocol.lent_phase h, h]

/-- Provisional: `A ∗ (B ∗ C)` is `B ∗ (A ∗ C)`. -/
theorem sep_left_comm' (A B C : MProp Blk Loc Cell Info) : (A ∗ (B ∗ C)) = (B ∗ (A ∗ C)) := by
  ac_rfl

/-- An arrival that fills the phase leaves every slot waiting at it (`BarAcct.full_all`). -/
theorem BarOk.arrive_all (h : BarOk π o sl) {s : Nat} {i : Tid} {a : BarArr}
    (hss : s < π.slots) (hs : sl s = some (.idle i o.phase)) (hph : o.phase < π.phases)
    (hfull : ({ o with
        arrived := o.arrived ++ [(i, a)], tx := o.tx + π.up o.phase s } : Bar).full = true) :
    ∀ t ∈ List.range π.slots,
      BarSlot.waitAt o.phase (if t = s then some (.wait i o.phase) else sl t) = true := by
  intro t ht
  cases e : (if t = s then some (BarSlot.wait i o.phase) else sl t) with
  | none =>
    by_cases hts : t = s
    · simp [hts] at e
    · simp only [hts, ite_false] at e
      have := h.bound t (List.mem_range.1 ht); rw [e] at this
      exact absurd this (Nat.not_le.2 hph)
  | some sg =>
    have := (h.arrive_account (a := a)
        (x := o.tx + π.up o.phase s) hss hs).full_all hfull _
        (mem_slotAccounts (List.mem_range.1 ht) e)
      (BarSlot.account_fst _ _)
    cases sg with
    | idle u m => simp [BarSlot.account] at this
    | wait u m =>
      simp only [BarSlot.account, Prod.mk.injEq] at this; simp [BarSlot.waitAt, this.2.1]
    | pend u m =>
      simp only [BarSlot.account, Prod.mk.injEq] at this; simp [BarSlot.waitAt, this.2.1]

/-- **The phase rule when a phase closes**: what the barrier holds before it settles gives what it
holds after. Provisional. A phase that closes had every slot waiting at it, each having handed in
its `hand`, and every completion right of the phase spent (`BarProtocol.spent_all`), each having
handed in its `give`; the barrier then holds every slot's `post` instead (`BarProtocol.full_rule`),
and nothing for the rights of the next phase, all issued. -/
theorem BarPre.held (h : BarPre π o sl) (hph : o.phase < π.phases) :
    ∀ r, π.holds o sl r → π.holds o.settle sl r := by
  intro r hr
  by_cases hf : o.full = true
  · have hset : o.settle =
        { o with phase := o.phase + 1, arrived := [], need := none, late := 0, tested := false,
                 named := if o.need.isSome then o.named ++ [o.phase] else o.named } := by
      unfold Bar.settle; simp [hf]
    have hall := h.wait_all hf hph
    have hsp := BarProtocol.spent_all hall (by rw [← h.tx]; exact ((Bar.full_iff o).1 hf).1)
    unfold BarProtocol.holds at hr ⊢
    have e1 : sepAll (List.range π.slots) (fun t => π.held o (sl t) t) =
        sepAll (List.range π.slots) (π.hand o.phase) := sepAll_congr fun t ht => by
      obtain ⟨u, e | e⟩ := waitAt_true (hall t (List.mem_range.1 ht)) <;> rw [e] <;>
        simp [BarProtocol.held]
    have e2 : sepAll (List.range π.rights)
        (fun c => if π.lent o sl c then emp else π.heldR o (sl (π.rIdx o.phase c)) c) =
        sepAll (List.range π.rights) (π.give o.phase) := sepAll_congr fun c hc => by
      rw [(hsp c (List.mem_range.1 hc)).1, (hsp c (List.mem_range.1 hc)).2]
      simp [BarProtocol.heldR, hph]
    have e3 : sepAll (List.range π.slots) (fun t => π.held o.settle (sl t) t) =
        sepAll (List.range π.slots) (π.post o.phase) := sepAll_congr fun t ht => by
      obtain ⟨u, e | e⟩ := waitAt_true (hall t (List.mem_range.1 ht)) <;> rw [e, hset] <;>
        simp [BarProtocol.held]
    have e4 : sepAll (List.range π.rights)
        (fun c => if π.lent o.settle sl c then emp else
          π.heldR o.settle (sl (π.rIdx o.settle.phase c)) c) = emp := by
      rw [sepAll_congr (B := fun _ => emp) fun c hc => by
        rw [hset]
        obtain ⟨u, e | e⟩ := waitAt_true (hall _ (π.owner_lt c (List.mem_range.1 hc)))
        · rw [BarProtocol.lent_of_not_pend (by rw [e]; simp)]
          show π.heldR _ (sl (π.rIdx (o.phase + 1) c)) c = emp
          rw [h.next c (List.mem_range.1 hc)]
          rw [e]; by_cases hn : o.phase + 1 < π.phases <;>
            simp [BarProtocol.nextRight, BarProtocol.heldR, hn]
        · -- a pending owner: the right of the next phase is lent to it
          rw [BarProtocol.lent_of_pend e]; simp]
      exact sepAll_emp _
    rw [e1, e2] at hr; rw [e3, e4, sep_emp]; exact π.full_rule hph hr
  · have hset : o.settle = o := by unfold Bar.settle; simp [hf]
    rw [hset]; exact hr

/-- Provisional: `BarPre.held` from what the barrier held at another object of the same phase. -/
theorem BarPre.held_of (h : BarPre π o sl) (hph : o.phase < π.phases) {o₀ : Bar}
    (h₀ : o.phase = o₀.phase) : ∀ r, π.holds o₀ sl r → π.holds o.settle sl r :=
  fun r hr => h.held hph r (by rw [holds_phase h₀]; exact hr)

/-- **The phase rule at an arrival**: the arriving slot's `hand` joins what the barrier holds (the
rights it issues, of the next phase, hold nothing); if the arrival completes the phase, every slot
has handed in its `hand` and every completion right of the phase its `give`, and the barrier holds
every slot's `post` instead (`BarPre.held`). Provisional: the hypothesis `hgate` (CONTRIBUTING,
"Stability tiers"); at the default of `BarProtocol.obsGate`, `false`, its own default fills it from
`BarOk.obs` (`BarProtocol.gate_of_obs`). -/
theorem BarOk.held_arrive (h : BarOk π o sl) {s : Nat} {i : Tid} {a : BarArr}
    (hss : s < π.slots) (hs : sl s = some (.idle i o.phase)) (hph : o.phase < π.phases)
    (hkey : π.strict = true → a.key = π.key o.phase) (hpoll : π.polls o.phase s = false)
    (hgate : π.ObsGateAt o sl := by exact BarProtocol.gate_of_obs h.obs) :
    ∀ r, (π.hand o.phase s ∗ π.holds o sl) r →
      π.holds ({ o with
            arrived := o.arrived ++ [(i, a)], tx := o.tx + π.up o.phase s } : Bar).settle
          (π.arriveSlots sl s i o.phase) r := by
  intro r hr
  refine (h.arrive_pre hss hs hph hkey hpoll hgate).held_of hph (o₀ := o) rfl r ?_
  have hmem : s ∈ List.range π.slots := List.mem_range.2 hss
  unfold BarProtocol.holds at hr ⊢
  have hS : sepAll (List.range π.slots) (fun t => π.held o (π.arriveSlots sl s i o.phase t) t) =
      sepAll (List.range π.slots)
        (fun t => π.held o (if t = s then some (.wait i o.phase) else sl t) t) :=
    sepAll_congr fun t ht => by rw [BarProtocol.arriveSlots_lt (List.mem_range.1 ht)]
  have hRt : sepAll (List.range π.rights)
      (fun c => if π.lent o (π.arriveSlots sl s i o.phase) c then emp else
        π.heldR o (π.arriveSlots sl s i o.phase (π.rIdx o.phase c)) c) =
      sepAll (List.range π.rights)
        (fun c => if π.lent o sl c then emp else π.heldR o (sl (π.rIdx o.phase c)) c) :=
    sepAll_congr fun c hc => by
      have : π.rIdx o.phase c ≠ s := by have := π.slots_le_rIdx o.phase c; omega
      rw [BarProtocol.lent_congr (sl := fun t => if t = s then some (.wait i o.phase) else sl t) rfl
        (BarProtocol.arriveSlots_lt (π.owner_lt c (List.mem_range.1 hc))),
        BarProtocol.lent_upd_np (sl := sl) (s := s) (v := some (.wait i o.phase)) (by simp)
          (by rw [hs]; simp) c]
      simp [BarProtocol.arriveSlots, this, π.issues_cur (List.mem_range.1 hc)]
  have hL := sepAll_pick (fun t => π.held o (sl t) t) hmem List.nodup_range
  have hR := sepAll_pick (fun t => π.held o (if t = s then some (.wait i o.phase) else sl t) t) hmem
    List.nodup_range
  have e2 : upd
      (fun t => π.held o (if t = s then some (BarSlot.wait i o.phase) else sl t) t) s emp =
      upd (fun t => π.held o (sl t) t) s emp := by
    funext t; by_cases ht : t = s <;> simp [upd, ht]
  have hmid : (π.hand o.phase s ∗ sepAll (List.range π.slots) (fun t => π.held o (sl t) t)) =
      sepAll (List.range π.slots)
        (fun t => π.held o (if t = s then some (.wait i o.phase) else sl t) t) := by
    rw [hL, hR, e2]
    simp only [ite_true, hs, BarProtocol.held, Nat.lt_irrefl, ite_false]
    rw [emp_sep]
  rw [hS, hRt, ← hmid, sep_assoc]; exact hr

/-- **The phase rule at a completion**: the right's `give` joins what the barrier holds, at the
right's place; if the completion completes the phase, every slot has handed in its `hand` and every
completion right of the phase its `give`, and the barrier holds every slot's `post` instead
(`BarPre.held`). Provisional. -/
theorem BarOk.held_spend (h : BarOk π o sl) {c : Nat} {i : Tid} (hc : c < π.rights)
    (hs : sl (π.rIdx o.phase c) = some (.idle i o.phase)) :
    ∀ r, (π.give o.phase c ∗ π.holds o sl) r →
      π.holds ({ o with tx := o.tx + -(π.down o.phase c : Int) } : Bar).settle
        (fun t => if t = π.rIdx o.phase c then none else sl t) r := by
  have hph : o.phase < π.phases := by
    rcases Nat.lt_or_ge o.phase π.phases with hlt | hge
    · exact hlt
    · rw [h.rights_over hge c hc] at hs; cases hs
  have hl : π.lent o sl c = false := by
    cases e : π.lent o sl c
    · rfl
    · rw [h.lent_none c hc e] at hs; cases hs
  intro r hr
  refine (h.spend_pre hc hs).held_of hph (o₀ := o) rfl r ?_
  unfold BarProtocol.holds at hr ⊢
  have hS : sepAll (List.range π.slots)
      (fun t => π.held o (if t = π.rIdx o.phase c then none else sl t) t) =
      sepAll (List.range π.slots) (fun t => π.held o (sl t) t) := sepAll_congr fun t ht => by
    have : t ≠ π.rIdx o.phase c := by
      have := π.slots_le_rIdx o.phase c; have := List.mem_range.1 ht; omega
    rw [ite_eq_right this]
  have hmem : c ∈ List.range π.rights := List.mem_range.2 hc
  have hRl : sepAll (List.range π.rights) (fun c' =>
      if π.lent o (fun t => if t = π.rIdx o.phase c then none else sl t) c' then emp else
        π.heldR o (if π.rIdx o.phase c' = π.rIdx o.phase c then none
          else sl (π.rIdx o.phase c')) c') =
      sepAll (List.range π.rights) (fun c' => if π.lent o sl c' then emp else
        π.heldR o (if π.rIdx o.phase c' = π.rIdx o.phase c then none
          else sl (π.rIdx o.phase c')) c') :=
    sepAll_congr fun c' hc' => by
      have h1 := π.owner_lt c' (List.mem_range.1 hc'); have h2 := π.slots_le_rIdx o.phase c
      have h3 : π.owner c' ≠ π.rIdx o.phase c := by omega
      rw [BarProtocol.lent_congr (sl' := fun t => if t = π.rIdx o.phase c then none else sl t)
        (sl := sl) rfl (by simp only [h3, ite_false])]
  have hL := sepAll_pick (fun c' => if π.lent o sl c' then emp else
    π.heldR o (sl (π.rIdx o.phase c')) c') hmem List.nodup_range
  have hR := sepAll_pick (fun c' => if π.lent o sl c' then emp else
    π.heldR o (if π.rIdx o.phase c' = π.rIdx o.phase c then none
      else sl (π.rIdx o.phase c')) c') hmem List.nodup_range
  have e2 : upd (fun c' => if π.lent o sl c' then emp else
      π.heldR o (if π.rIdx o.phase c' = π.rIdx o.phase c then none
        else sl (π.rIdx o.phase c')) c') c emp =
      upd (fun c' => if π.lent o sl c' then emp else
        π.heldR o (sl (π.rIdx o.phase c')) c') c emp := by
    funext c'
    by_cases hcc : c' = c
    · simp [upd, hcc]
    · have : π.rIdx o.phase c' ≠ π.rIdx o.phase c := fun e => hcc (π.rIdx_inj e)
      simp [upd, hcc, this]
  have e3 : (if π.lent o sl c then emp else π.heldR o (sl (π.rIdx o.phase c)) c) = emp := by
    simp [hs, hl, BarProtocol.heldR]
  have e4 : (if π.lent o sl c then emp else π.heldR o (if π.rIdx o.phase c = π.rIdx o.phase c
      then none else sl (π.rIdx o.phase c)) c) = π.give o.phase c := by
    simp [hl, BarProtocol.heldR, hph]
  rw [hL, e3, emp_sep] at hr
  rw [hS, hRl, hR, e2, e4, sep_left_comm']
  exact hr

/-- **The phase rule at a leave**: the barrier holds the leaving slot's `post`, which goes to its
holder. -/
theorem BarOk.held_leave (h : BarOk π o sl) {s : Nat} {i : Tid} {n : Nat}
    (hs : sl s = some (.wait i n)) (hn : n < o.phase) :
    π.holds o sl =
      (π.post n s ∗ π.holds o (fun t => if t = s then some (.idle i (n + 1)) else sl t)) := by
  have hss := h.wait_lt hs
  have hmem : s ∈ List.range π.slots := List.mem_range.2 hss
  unfold BarProtocol.holds
  have hRt : sepAll (List.range π.rights)
      (fun c => if π.lent o (fun t => if t = s then some (.idle i (n + 1)) else sl t) c then emp
        else π.heldR o (if π.rIdx o.phase c = s then some (.idle i (n + 1))
          else sl (π.rIdx o.phase c)) c) =
      sepAll (List.range π.rights)
        (fun c => if π.lent o sl c then emp else π.heldR o (sl (π.rIdx o.phase c)) c) :=
    sepAll_congr fun c _ => by
      have : π.rIdx o.phase c ≠ s := by have := π.slots_le_rIdx o.phase c; omega
      rw [ite_eq_right this, BarProtocol.lent_upd_np (sl := sl) (s := s)
        (v := some (.idle i (n + 1))) (by simp) (by rw [hs]; simp) c]
  rw [hRt, sepAll_pick (fun t => π.held o (sl t) t) hmem List.nodup_range,
    sepAll_pick (fun t => π.held o (if t = s then some (.idle i (n + 1)) else sl t) t) hmem
      List.nodup_range]
  have e2 : upd
      (fun t => π.held o (if t = s then some (BarSlot.idle i (n + 1)) else sl t) t) s emp =
      upd (fun t => π.held o (sl t) t) s emp := by
    funext t; by_cases ht : t = s <;> simp [upd, ht]
  rw [e2]
  simp only [ite_true, hs, BarProtocol.held, hn]
  rw [emp_sep, sep_assoc]

/-- A drop leaves what the barrier holds as it was: the slot dropped held nothing, every right is
spent past the phases and holds nothing then, and if the drop completes the phase, no slot is
left. -/
theorem BarOk.held_drop (h : BarOk π o sl) {s : Nat} {i : Tid} (hs : sl s = some (.idle i o.phase))
    (hph : o.phase = π.phases) :
    π.holds ({ o with exited := o.exited ++ [i] }.settle) (fun t => if t = s then none else sl t) =
      π.holds o sl := by
  have hss : s < π.slots := h.last_lt (by rw [← hph]; exact hs)
  have hge : π.phases ≤ ({ o with exited := o.exited ++ [i] } : Bar).settle.phase := by
    have := Bar.phase_le_settle { o with exited := o.exited ++ [i] }; simp only at this; omega
  -- past the phases, the rights' entries are all spent and hold nothing
  have hRe : ∀ (o' : Bar) (sl' : Nat → Option BarSlot), π.phases ≤ o'.phase →
      (∀ c, c < π.rights → sl' (π.rIdx o'.phase c) = none) →
      sepAll (List.range π.rights)
        (fun c => if π.lent o' sl' c then emp else π.heldR o' (sl' (π.rIdx o'.phase c)) c) = emp :=
    fun o' sl' h' hn => by
      rw [sepAll_congr (B := fun _ => emp) fun c hc => by
        rw [hn c (List.mem_range.1 hc)]; split <;> simp [BarProtocol.heldR, Nat.not_lt.2 h']]
      exact sepAll_emp _
  have hne : ∀ m c, π.rIdx m c ≠ s := fun m c => by have := π.slots_le_rIdx m c; omega
  have hcongr : ∀ (o' : Bar), o'.phase = o.phase →
      sepAll (List.range π.slots) (fun t => π.held o' (if t = s then none else sl t) t) =
        sepAll (List.range π.slots) (fun t => π.held o (sl t) t) := fun o' e =>
    sepAll_congr fun t _ => by
      rw [held_phase e]; by_cases ht : t = s
      · subst ht; rw [hs, ite_eq_left rfl]; rfl
      · simp [ht]
  simp only [BarProtocol.holds]
  rw [hRe _ (fun t => if t = s then none else sl t) hge fun c hc => by
      rw [ite_eq_right (hne _ c)]; exact h.rights_none (Nat.le_of_eq hph.symm) _ hc,
    hRe o sl (Nat.le_of_eq hph.symm) fun c hc => h.rights_over (Nat.le_of_eq hph.symm) c hc]
  congr 1
  unfold Bar.settle
  split
  · rename_i hfull
    -- the phase completes with no arrival: every slot has gone (`BarAcct.full_gone`)
    have hnone := slotAccounts_gone
      ((h.drop_account hss hs).full_gone hfull (h.arrived_nil (Nat.le_of_eq hph.symm)))
    rw [← hcongr o rfl]
    refine sepAll_congr fun t ht => ?_
    rw [hnone t (List.mem_range.1 ht)]; rfl
  · exact hcongr _ rfl

/-- A new barrier holds nothing: every slot and every completion right of phase `0` is idle. -/
theorem held_create (i : Tid) (o : Bar) (hph : o.phase = 0) :
    π.holds o (π.startSlots i) = emp := by
  simp only [BarProtocol.holds]
  have e1 : ∀ t ∈ List.range π.slots, π.held o (π.startSlots i t) t = emp :=
    fun t ht => by
      rw [π.startSlots_lt (by have := List.mem_range.1 ht; omega)]; rfl
  have e2 : ∀ c ∈ List.range π.rights,
      (if π.lent o (π.startSlots i) c then emp
        else π.heldR o (π.startSlots i (π.rIdx o.phase c)) c) = emp := fun c hc => by
    split
    · rfl
    rw [hph, BarProtocol.rIdx_zero, π.startSlots_lt (by have := List.mem_range.1 hc; omega)]
    rfl
  rw [sepAll_congr e1, sepAll_congr e2, sepAll_emp, sepAll_emp, sep_emp]

/-- **A barrier whose phases are over holds nothing** once each member's slot is idle or gone:
past the phases, no completion right hands anything in. Provisional. -/
theorem holds_over (hph : π.phases ≤ o.phase)
    (hs : ∀ s, s < π.slots → sl s = none ∨ ∃ t m, sl s = some (.idle t m)) :
    π.holds o sl = emp := by
  simp only [BarProtocol.holds]
  have e1 : ∀ t ∈ List.range π.slots, π.held o (sl t) t = emp := fun t ht => by
    rcases hs t (List.mem_range.1 ht) with e | ⟨u, m, e⟩ <;> rw [e] <;> rfl
  have e2 : ∀ c ∈ List.range π.rights,
      (if π.lent o sl c then emp else π.heldR o (sl (π.rIdx o.phase c)) c) = emp := fun c _ => by
    split
    · rfl
    cases sl (π.rIdx o.phase c) with
    | none => simp only [BarProtocol.heldR]; rw [ite_eq_right (by omega)]
    | some _ => rfl
  rw [sepAll_congr e1, sepAll_congr e2, sepAll_emp, sepAll_emp, sep_emp]

/-! ### Pending slots -/

/-- **A pending slot is a member's**, below the count: entries beyond the count are rights, all
idle. Provisional. -/
theorem BarOk.pend_lt (h : BarOk π o sl) {s : Nat} {t : Tid} {n : Nat}
    (hs : sl s = some (.pend t n)) : s < π.slots := by
  rcases Nat.lt_or_ge s π.slots with hc | hc
  · exact hc
  · obtain ⟨c, t', -, ⟨-, e, -⟩ | ⟨-, e, -⟩⟩ :=
      h.right_entry hs hc (h.lt_banks hs fun _ _ e => by cases e) <;> cases e

/-- **An idle slot is at most one past the last phase**: a member's at most at the last phase by
`slotIn`, a right before it, an observer right one past it. Provisional. -/
theorem BarOk.idle_le (h : BarOk π o sl) {s : Nat} {t : Tid} {m : Nat}
    (hs : sl s = some (.idle t m)) : m ≤ π.phases + 1 := by
  rcases Nat.lt_or_ge s π.slots with hc | hc
  · have := h.bound s hc; rw [hs] at this; exact Nat.le_succ_of_le this
  · rcases Nat.lt_or_ge s (π.slots + 2 * π.rights) with hr | hr
    · obtain ⟨c, t', -, ⟨-, e, h1⟩ | ⟨-, e, h1, -⟩⟩ := h.right_entry hs hc hr <;>
        (injection e with _ e; omega)
    · obtain ⟨c, t', m', -, -, e⟩ := h.obs_entry hs hr
      injection e with _ e; have := π.obsAt_le m'; omega

/-- **An arrival that does not wait, recorded, agrees with its slots before the barrier settles**:
the arriving member's slot, idle at the current phase before the phases are over, is pending at
it, with the phase's key, and has raised the pending count by the slot's amount, as a waiting
arrival (`BarOk.arrive_pre`); the rights of the next phase it owns are not issued: they are lent
to the slot once the phase closes (`BarProtocol.lent`), until its test. Provisional. -/
theorem BarOk.arrive_pend_pre (h : BarOk π o sl) {s : Nat} {i : Tid} {a : BarArr}
    (hss : s < π.slots) (hs : sl s = some (.idle i o.phase)) (hph : o.phase < π.phases)
    (hkey : π.strict = true → a.key = π.key o.phase) (hgate : π.ObsGateAt o sl) :
    BarPre π { o with
        arrived := o.arrived ++ [(i, a)], tx := o.tx + π.up o.phase s }
      (fun s' => if s' = s then some (.pend i o.phase) else sl s') := by
  have hex := h.exited_nil hph
  have hacc : slotAccounts o.id (fun s' => if s' = s then some (.pend i o.phase) else sl s')
      π.slots = slotAccounts o.id (fun s' => if s' = s then some (.wait i o.phase) else sl s')
      π.slots :=
    slotAccounts_congr fun t _ => by by_cases hts : t = s <;> simp [hts, BarSlot.account]
  have hne : ∀ m c, π.rIdx m c ≠ s := fun m c => by have := π.slots_le_rIdx m c; omega
  have hlent := BarProtocol.lent_upd_pend (π := π) (o := o) (sl := sl) (s := s) (i := i)
    (by rw [hs]; simp)
  refine ⟨h.expected, h.strict, fun s' hs' => ?_, by rw [hacc]; exact h.arrive_account hss hs,
    fun t ht => ?_, fun hst e he => ?_, by simp [hex], h.late, fun c hc => ?_, fun c hc => ?_,
    fun hph' => absurd hph' (Nat.not_le.2 hph), ?_, fun c hc hl => ?_,
    BarProtocol.obs_upd (by omega) h.obs, h.unfreed, fun t u m ht hw => ?_,
    fun t u ht h0 hp hi => ?_, h.moves,
    h.lag.arrive hgate rfl (fun c => ite_eq_right (by have := π.banks_le_oIdx c; omega))
      (fun _ _ => rfl) rfl⟩
  · have h1 : s' ≠ s := by omega
    simp [h1, h.out s' hs']
  · by_cases hts : t = s
    · simp only [hts, ↓reduceIte, slotIn]; exact hph
    · simp only [hts, ↓reduceIte]; exact h.bound t ht
  · rcases List.mem_append.1 he with he | he
    · exact h.keys hst e he
    · simp at he; subst he; exact hkey (by rw [← h.strict]; exact hst)
  · show (if π.rIdx o.phase c = s then _ else sl (π.rIdx o.phase c)) = none ∨
      ∃ t, (if π.rIdx o.phase c = s then _ else sl (π.rIdx o.phase c)) = some (.idle t o.phase)
    rw [ite_eq_right (hne _ c)]; exact h.rights c hc
  · show (if π.rIdx (o.phase + 1) c = s then _ else sl (π.rIdx (o.phase + 1) c)) =
      π.nextRight o (if π.owner c = s then some (.pend i o.phase) else sl (π.owner c))
    rw [ite_eq_right (hne _ c), h.next c hc]
    by_cases ho : π.owner c = s
    · rw [ho, hs]; simp [BarProtocol.nextRight]
    · rw [ite_eq_right ho]
  · show o.tx + (π.up o.phase s : Int) =
      (π.raised o (fun s' => if s' = s then some (.pend i o.phase) else sl s') : Int) -
        π.spent o (fun s' => if s' = s then some (.pend i o.phase) else sl s')
    have hw : BarSlot.waitAt o.phase (sl s) = false := by rw [hs]; rfl
    have hr : π.raised o (fun s' => if s' = s then some (.pend i o.phase) else sl s') =
        π.raised o (fun s' => if s' = s then some (.wait i o.phase) else sl s') :=
      BarProtocol.raised_congr rfl fun t _ => by
        by_cases hts : t = s <;> simp [hts, BarSlot.waitAt]
    have hsp : π.spent o (fun s' => if s' = s then some (.pend i o.phase) else sl s') =
        π.spent o sl :=
      BarProtocol.spent_congr rfl (fun c _ => by simp only [hne, ↓reduceIte]) fun c _ => hlent c
    rw [hr, BarProtocol.raised_arrive hss hw, hsp, h.tx]
    omega
  · change π.lent o (fun s' => if s' = s then some (.pend i o.phase) else sl s') c = true at hl
    rw [hlent c] at hl
    show (if π.rIdx o.phase c = s then _ else sl (π.rIdx o.phase c)) = none
    rw [ite_eq_right (hne _ c)]; exact h.lent_none c hc hl
  · by_cases hts : t = s
    · rw [hts, ite_eq_left rfl] at hw; cases hw
    · rw [ite_eq_right hts] at hw; exact h.polls_wait t u m ht hw
  · by_cases hts : t = s
    · rw [hts, ite_eq_left rfl] at hi; cases hi
    · rw [ite_eq_right hts] at hi; exact h.polled t u ht h0 hp hi

/-- **An arrival that does not wait keeps the agreement**, before the phases are over: the
arriving member's slot, idle at the phase, is pending at it, with the phase's key, and has raised
the pending count by the slot's amount (`BarOk.arrive_pend_pre`, `BarPre.settle`); the barrier
holds what it hands in, as at a waiting arrival, and if the arrival completes the phase, every
slot's `post` instead (`BarPre.held`). Provisional. -/
theorem BarOk.arrive_pend (h : BarOk π o sl) {s : Nat} {i : Tid} {a : BarArr}
    (hss : s < π.slots) (hs : sl s = some (.idle i o.phase)) (hph : o.phase < π.phases)
    (hkey : π.strict = true → a.key = π.key o.phase) (hgate : π.ObsGateAt o sl) :
    BarOk π ({ o with
        arrived := o.arrived ++ [(i, a)], tx := o.tx + π.up o.phase s } : Bar).settle
      (fun s' => if s' = s then some (.pend i o.phase) else sl s') ∧
    ∀ r, (π.hand o.phase s ∗ π.holds o sl) r →
      π.holds ({ o with
            arrived := o.arrived ++ [(i, a)], tx := o.tx + π.up o.phase s } : Bar).settle
          (fun s' => if s' = s then some (.pend i o.phase) else sl s') r := by
  refine ⟨(h.arrive_pend_pre hss hs hph hkey hgate).settle, fun r hr => ?_⟩
  refine (h.arrive_pend_pre hss hs hph hkey hgate).held_of hph (o₀ := o) rfl r ?_
  have hmem : s ∈ List.range π.slots := List.mem_range.2 hss
  have hne : ∀ m c, π.rIdx m c ≠ s := fun m c => by have := π.slots_le_rIdx m c; omega
  unfold BarProtocol.holds at hr ⊢
  have hRt : sepAll (List.range π.rights)
      (fun c => if π.lent o (fun s' => if s' = s then some (.pend i o.phase) else sl s') c then emp
        else π.heldR o (if π.rIdx o.phase c = s then some (.pend i o.phase)
          else sl (π.rIdx o.phase c)) c) =
      sepAll (List.range π.rights)
        (fun c => if π.lent o sl c then emp else π.heldR o (sl (π.rIdx o.phase c)) c) :=
    sepAll_congr fun c _ => by
      rw [ite_eq_right (hne _ c), BarProtocol.lent_upd_pend (sl := sl) (s := s) (i := i)
        (by rw [hs]; simp) c]
  have hL := sepAll_pick (fun t => π.held o (sl t) t) hmem List.nodup_range
  have hR := sepAll_pick (fun t => π.held o (if t = s then some (.pend i o.phase) else sl t) t)
    hmem List.nodup_range
  have e2 : upd
      (fun t => π.held o (if t = s then some (BarSlot.pend i o.phase) else sl t) t) s emp =
      upd (fun t => π.held o (sl t) t) s emp := by
    funext t; by_cases ht : t = s <;> simp [upd, ht]
  have hmid : (π.hand o.phase s ∗ sepAll (List.range π.slots) (fun t => π.held o (sl t) t)) =
      sepAll (List.range π.slots)
        (fun t => π.held o (if t = s then some (.pend i o.phase) else sl t) t) := by
    rw [hL, hR, e2]
    simp only [ite_true, hs, BarProtocol.held, Nat.lt_irrefl, ite_false]
    rw [emp_sep]
  rw [hRt, ← hmid, sep_assoc]; exact hr

/-- **A test that finds a pending slot's phase completed keeps the agreement**: the slot, pending
at the phase before the current one, which completed, is idle at the current one, and the rights
of the current phase it owns, lent to it (`BarProtocol.lent`), are issued to its holder, idle at
the phase (`BarProtocol.testSlots`); the barrier holds the slot's `post`, which goes to its
holder, as at a leave (`BarOk.leave`, `BarOk.held_leave`), and nothing for the rights issued.
Provisional. The test has set the barrier's `tested` (`Bar.observe`), which the slot, idle at the
current phase, needs if it polled the phase before (`BarOk.polled`). -/
theorem BarOk.test_leave (h : BarOk π o sl) {s : Nat} {i : Tid} {n : Nat}
    (hs : sl s = some (.pend i n)) (hn : n < o.phase) (ht : o.tested = true) :
    BarOk π o (π.testSlots sl s i n) ∧
    π.holds o sl = (π.post n s ∗ π.holds o (π.testSlots sl s i n)) := by
  have hss := h.pend_lt hs
  have hsok := h.slot s hss; rw [hs] at hsok
  obtain ⟨hnp, hor⟩ := hsok
  have hn1 : n + 1 = o.phase := by rcases hor with h1 | h1 <;> omega
  have hne : ∀ m c, π.rIdx m c ≠ s := fun m c => by have := π.slots_le_rIdx m c; omega
  have hlt : ∀ t, t < π.slots →
      π.testSlots sl s i n t = if t = s then some (.idle i (n + 1)) else sl t := fun t ht => by
    simp [BarProtocol.testSlots, π.issues_lt ht]
  -- the entries issued are the rights of the current phase the slot owns
  have hx : ∀ c, c < π.rights →
      π.issues n s (π.rIdx o.phase c) = (decide (n + 1 < π.phases) && decide (π.owner c = s)) := by
    intro c hc
    rw [← hn1]
    cases e : π.issues n s (π.rIdx (n + 1) c)
    · cases e' : decide (n + 1 < π.phases) && decide (π.owner c = s)
      · rfl
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at e'
        rw [(π.issues_next hc).2 e'] at e; cases e
    · have := (π.issues_next hc).1 e; simp [this]
  have hxo : ∀ s', π.issues n s s' = true → ∃ c, c < π.rights ∧ s' = π.rIdx o.phase c := by
    intro s' e
    obtain ⟨-, c, hc, -, rfl⟩ := π.issues_iff.1 e
    exact ⟨c, hc, by rw [hn1]⟩
  have hnext : ∀ c, c < π.rights → π.issues n s (π.rIdx (o.phase + 1) c) = false := by
    intro c hc
    rw [← hn1, show n + 1 + 1 = n + 2 by omega, π.rIdx_add_two]; exact π.issues_cur hc
  have hlent : ∀ c, c < π.rights → π.owner c = s → π.lent o sl c = true := fun c hc ho => by
    rw [BarProtocol.lent_of_pend (by rw [ho]; exact hs)]; simp [hn1]
  have hlent' : ∀ c, c < π.rights → π.owner c ≠ s →
      π.lent o (π.testSlots sl s i n) c = π.lent o sl c := fun c hc ho =>
    BarProtocol.lent_congr rfl (by rw [hlt _ (π.owner_lt c hc)]; simp [ho])
  have hlent0 : ∀ c, c < π.rights → π.owner c = s →
      π.lent o (π.testSlots sl s i n) c = false := fun c hc ho =>
    BarProtocol.lent_of_not_pend (by rw [ho, hlt _ hss]; simp)
  -- the counting: as at a leave
  have hacc : slotAccounts o.id (π.testSlots sl s i n) π.slots =
      slotAccounts o.id (fun t => if t = s then some (.idle i (n + 1)) else sl t) π.slots :=
    slotAccounts_congr fun t ht => by rw [hlt t ht]
  have hp := slotAccounts_pick (b := o.id) (sl := sl) hss
  have hu := (slotAccounts_upd (b := o.id) (sl := sl) hss (some (.idle i (n + 1)))).symm
  simp only [hs, Option.map_some, Option.toList_some, BarSlot.account,
      List.singleton_append] at hp hu
  have hr : π.raised o (π.testSlots sl s i n) = π.raised o sl := BarProtocol.raised_congr rfl
    fun t ht => by
      rw [hlt t ht]
      by_cases hts : t = s
      · subst hts; rw [hs]; simp [BarSlot.waitAt, Nat.ne_of_lt hn]
      · simp only [hts, ite_false]
  have hsp : π.spent o (π.testSlots sl s i n) = π.spent o sl := by
    unfold BarProtocol.spent
    refine congrArg List.sum (List.map_congr_left fun c hc => ?_)
    have hc := List.mem_range.1 hc
    by_cases ho : π.owner c = s
    · by_cases hp' : n + 1 < π.phases
      · simp [BarProtocol.testSlots, hne _ c, hx c hc, hp', ho, hlent c hc ho]
      · have : ¬ o.phase < π.phases := by omega
        simp [this]
    · simp [BarProtocol.testSlots, hne _ c, hx c hc, ho, hlent' c hc ho]
  refine ⟨⟨h.expected, h.strict, fun s' hs' => ?_, ?_, fun t ht => ?_, h.keys, ?_, ?_, h.late,
    fun c hc => ?_, fun c hc => ?_, fun hph c hc => ?_, by rw [hr, hsp]; exact h.tx,
    fun c hc hl => ?_, BarProtocol.obs_of_eq h.obs (fun c => π.testSlots_oIdx hss), h.unfreed,
    fun t u m htl hw => ?_, fun _ _ _ _ _ _ => ht, h.moves,
    h.lag.frame rfl (fun c t e _ hs' _ => ⟨t, by rwa [π.testSlots_oIdx hss] at hs'⟩)
      fun s' sg' hs' hsg' => by
        have e1 : π.testSlots sl s i n s' = if s' = s then some (.idle i (n + 1)) else sl s' := by
          simp [BarProtocol.testSlots, π.issues_lt hs']
        rw [e1] at hsg'
        by_cases e : s' = s
        · subst e; rw [ite_eq_left rfl] at hsg'; cases hsg'; exact ⟨_, hs, Nat.le_refl _⟩
        · rw [ite_eq_right e] at hsg'; exact ⟨sg', hsg', Nat.le_refl _⟩⟩, ?_⟩
  · have h1 : s' ≠ s := by omega
    have h2 : π.issues n s s' = false := by
      cases e : π.issues n s s'
      · rfl
      · obtain ⟨c, hc, rfl⟩ := hxo s' e
        exact absurd hs'
          (Nat.not_le.2 (Nat.lt_of_lt_of_le (π.rIdx_lt _ hc) (Nat.le_add_right _ _)))
    simp [BarProtocol.testSlots, h1, h2, h.out s' hs']
  · rw [hacc]; exact ((h.account.perm hp).leave hn).2.perm hu
  · rw [hlt t ht]
    by_cases hts : t = s
    · simp only [hts, ite_true, slotIn]; omega
    · simp only [hts, ite_false]; exact h.bound t ht
  · intro t ht s' sg hlt hs'
    have hi : i ≠ t := by simpa [BarSlot.who] using h.gone t ht s _ (by omega) hs
    simp only [BarProtocol.testSlots] at hs'
    split at hs'
    · cases hs'; exact hi
    · split at hs'
      · cases hs'; exact hi
      · exact h.gone t ht s' sg hlt hs'
  · intro hf; have := h.full hf s hss; rw [hs] at this; cases this
  · show π.testSlots sl s i n (π.rIdx o.phase c) = none ∨
      ∃ t, π.testSlots sl s i n (π.rIdx o.phase c) = some (.idle t o.phase)
    by_cases hxc : π.issues n s (π.rIdx o.phase c) = true
    · exact .inr ⟨i, by simp [BarProtocol.testSlots, hne _ c, hxc, hn1]⟩
    · simp only [BarProtocol.testSlots, hne _ c, hxc, ite_false, Bool.false_eq_true]
      exact h.rights c hc
  · show π.testSlots sl s i n (π.rIdx (o.phase + 1) c) =
      π.nextRight o (π.testSlots sl s i n (π.owner c))
    rw [hlt _ (π.owner_lt c hc)]
    simp only [BarProtocol.testSlots, hne _ c, hnext c hc, ite_false, Bool.false_eq_true]
    rw [h.next c hc]
    by_cases ho : π.owner c = s
    · rw [ho, hs]; simp [BarProtocol.nextRight]
    · rw [ite_eq_right ho]
  · have hxc : π.issues n s (π.rIdx o.phase c) = false := by rw [hx c hc]; simp; omega
    simp only [BarProtocol.testSlots, hne _ c, hxc, ite_false, Bool.false_eq_true]
    exact h.rights_over hph c hc
  · have ho : π.owner c ≠ s := fun ho => by rw [hlent0 c hc ho] at hl; cases hl
    rw [hlent' c hc ho] at hl
    have hxc : π.issues n s (π.rIdx o.phase c) = false := by rw [hx c hc]; simp [ho]
    simp only [BarProtocol.testSlots, hne _ c, hxc, ite_false, Bool.false_eq_true]
    exact h.lent_none c hc hl
  · rw [hlt t htl] at hw
    by_cases hts : t = s
    · rw [hts, ite_eq_left rfl] at hw; cases hw
    · rw [ite_eq_right hts] at hw; exact h.polls_wait t u m htl hw
  · -- what the barrier holds: the slot's `post`, and nothing for the rights issued
    have hmem : s ∈ List.range π.slots := List.mem_range.2 hss
    unfold BarProtocol.holds
    have hS : sepAll (List.range π.slots) (fun t => π.held o (π.testSlots sl s i n t) t) =
        sepAll (List.range π.slots)
          (fun t => π.held o (if t = s then some (.idle i (n + 1)) else sl t) t) :=
      sepAll_congr fun t ht => by rw [hlt t (List.mem_range.1 ht)]
    have hRt : sepAll (List.range π.rights)
        (fun c => if π.lent o (π.testSlots sl s i n) c then emp else
          π.heldR o (π.testSlots sl s i n (π.rIdx o.phase c)) c) =
        sepAll (List.range π.rights)
          (fun c => if π.lent o sl c then emp else π.heldR o (sl (π.rIdx o.phase c)) c) :=
      sepAll_congr fun c hc => by
        have hc := List.mem_range.1 hc
        by_cases ho : π.owner c = s
        · rw [hlent c hc ho, hlent0 c hc ho]
          by_cases hp' : n + 1 < π.phases
          · simp [BarProtocol.testSlots, hne _ c, hx c hc, hp', ho, BarProtocol.heldR]
          · have hxc : π.issues n s (π.rIdx o.phase c) = false := by rw [hx c hc]; simp [hp']
            simp [BarProtocol.testSlots, hne _ c, hxc, BarProtocol.heldR,
              h.rights_over (by omega) c hc, show ¬ o.phase < π.phases by omega]
        · have hxc : π.issues n s (π.rIdx o.phase c) = false := by rw [hx c hc]; simp [ho]
          rw [hlent' c hc ho]
          simp only [BarProtocol.testSlots, hne _ c, hxc, ite_false, Bool.false_eq_true]
    rw [hS, hRt, sepAll_pick (fun t => π.held o (sl t) t) hmem List.nodup_range,
      sepAll_pick (fun t => π.held o (if t = s then some (.idle i (n + 1)) else sl t) t) hmem
        List.nodup_range]
    have e2 : upd
        (fun t => π.held o (if t = s then some (BarSlot.idle i (n + 1)) else sl t) t) s emp =
        upd (fun t => π.held o (sl t) t) s emp := by
      funext t; by_cases ht : t = s <;> simp [upd, ht]
    rw [e2]
    simp only [ite_true, hs, BarProtocol.held, hn]
    rw [emp_sep, sep_assoc]

end BarRes

/-! ## Helpers for the barrier moves -/

theorem HoldOk.upd {g : Ghost X} {k k' : Cfg σ μ E C R} {i : Tid} {th th' : Thr σ μ E C R}
    (hho : HoldOk g k) (hth : k.get i = some th)
    (hget : ∀ t, k'.get t = if t = i then some th' else k.get t) (hj : th'.joined = th.joined)
    (hd : th'.detached = th.detached) : HoldOk g k' := by
  intro t j ht
  obtain ⟨hj', htj, u, hu, huj⟩ := hho t j ht
  refine ⟨?_, htj, ?_⟩
  · unfold Cfg.has at hj' ⊢; rw [hget]; split <;> simp_all
  · rw [hget]; split
    · rename_i h; subst h; rw [hth] at hu; cases hu
      exact ⟨th', rfl, hj.trans huj.1, hd.trans huj.2⟩
    · exact ⟨u, hu, huj⟩

theorem barHeld_of {bg : BarGhost Blk Loc Cell Info} {k : Cfg σ μ E C R} {b : Tid}
    {π : BarProtocol Blk Loc Cell Info} {o : Bar} (hb : bg.protocol b = some π)
        (ho : k.bar? b = some o) :
    barHeld bg k b = π.holds o (bg.slot b) := by
  unfold barHeld; rw [hb, ho]

theorem barHeld_setSlot {bg : BarGhost Blk Loc Cell Info} {k : Cfg σ μ E C R} {b : Tid}
    {π : BarProtocol Blk Loc Cell Info} {o : Bar} {s : Nat} {v : Option BarSlot}
    (hb : bg.protocol b = some π) (ho : k.bar? b = some o) :
    barHeld (bg.setSlot b s v) k b = π.holds o (fun t => if t = s then v else bg.slot b t) := by
  rw [barHeld_of (bg := bg.setSlot b s v) hb ho]
  congr 1; funext t; simp [BarGhost.setSlot]

/-- Another thread's view after slot `s` of `b`, held by `i` before and after, is set. -/
theorem view_setSlot_other {bg : BarGhost Blk Loc Cell Info} {b : Tid} {s : Nat}
    {π : BarProtocol Blk Loc Cell Info} {i j : Tid} {sg : BarSlot} {v : Option BarSlot}
    (hb : bg.protocol b = some π) (hs : bg.slot b s = some sg) (hw : sg.who = i)
    (hv : ∀ sg', v = some sg' → sg'.who = i) (hj : j ≠ i) :
    (bg.setSlot b s v).view j = bg.view j := by
  rw [BarGhost.setSlot_view bg hb]
  have e : (v.bind fun sg' => if sg'.who = j then some (π, sg'.entry π) else none) = none := by
    cases e : v with
    | none => rfl
    | some sg' => simp [hv sg' e, Ne.symm hj]
  rw [e]; exact BarView.set_same (by rw [BarGhost.view_of hb hs]; simp [hw, Ne.symm hj])

/-- What a move of thread `i` alone keeps: the threads, the counts of creations of the others,
and the others' waits. -/
theorem Cfg.upd_facts {k k' : Cfg σ μ E C R} {i : Tid} {th' : Thr σ μ E C R}
    (hget : ∀ t, k'.get t = if t = i then some th' else k.get t) :
    (∀ t, k.has t = true → k'.has t = true) ∧
      (∀ t, k'.kidsOf t = if t = i then th'.kids else k.kidsOf t) ∧
      ∀ t, k'.barWait t = if t = i then th'.status.barWait else k.barWait t := by
  refine ⟨fun t ht => ?_, fun t => ?_, fun t => ?_⟩
  · unfold Cfg.has at ht ⊢; rw [hget]; by_cases hti : t = i <;> simp [hti, ht]
  · unfold Cfg.kidsOf; rw [hget]; by_cases hti : t = i <;> simp [hti]
  · unfold Cfg.barWait; rw [hget]; by_cases hti : t = i <;> simp [hti]

theorem sep_rotate (P W D : MProp Blk Loc Cell Info) : ((P ∗ W) ∗ D) = (W ∗ (P ∗ D)) := by
  ac_rfl

theorem Cfg.get_upd_status {k : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R}
    (hth : k.get i = some th) (st : Status μ C R) (t : Tid) :
    (k.upd i { th with status := st }).get t =
      if t = i then some { th with status := st } else k.get t :=
  Cfg.get_upd_of hth (show ({ th with status := st } : Thr σ μ E C R).id = th.id from rfl) t

/-! ## No stuck pool -/

/-- **One level of the stuck argument**: in a stuck pool, no thread waits for a phase of level `L`
that has not completed, given that none waits for a phase of a lower level (`hlow`) and that no
holder of a slot at a phase of level `L` next (idle at it, or pending at the phase before) waits for
a rendezvous meeting (`hmeet`). Provisional: the parameter `jn` and the premise `hjn` (CONTRIBUTING,
"Stability tiers"); the default needs neither. The phase is not full, so a slot has neither arrived
nor gone, or a completion right is unspent: the slot, or the right, is idle at that phase, or
pending at the phase before (a lent right's owner), of level `L` next, and its holder can move,
unless it waits for a phase of a lower level that has not completed either (the level rule), or for
a meeting. A holder blocked on a join `jn` admits is no exception: that join cannot move in a stuck
pool, so the thread it waits for can (`hjn`), and none can. -/
theorem BarsOk.no_stuck_level {bg : BarGhost Blk Loc Cell Info} {k : Cfg σ μ E C R}
    (h : BarsOk bg k jn) (hstuck : k.stuck = true) (L : Nat)
    (hlow : ∀ (b : Tid) (π : BarProtocol Blk Loc Cell Info) (o : Bar) (t : Tid) (n : Nat) (c : C)
      (th : Thr σ μ E C R), bg.protocol b = some π → π.level n < L → k.bar? b = some o →
      k.get t = some th → th.status = .blocked (.bar (.phase b n c)) → ¬ n < o.phase → False)
    (hmeet : ∀ (u : Tid) (th : Thr σ μ E C R) (r : Tid) (n : Nat) (v : List Nat)
      (f : Gather → C) (b : Tid) (s m : Nat) (π : BarProtocol Blk Loc Cell Info),
      k.get u = some th →
      th.status = .blocked (.bar (.rdv (.gathered r n v f))) →
      (bg.slot b s = some (.idle u m) ∨ ∃ m', bg.slot b s = some (.pend u m') ∧ m' + 1 = m) →
      bg.protocol b = some π → m < π.phases → π.level m = L → False)
    (hjn : k.JoinsLive jn := by exact Cfg.joinsLive_none _) :
    ∀ (b : Tid) (π : BarProtocol Blk Loc Cell Info) (o : Bar) (t : Tid) (n : Nat) (c : C)
      (th : Thr σ μ E C R), bg.protocol b = some π → π.level n = L → k.bar? b = some o →
      k.get t = some th → th.status = .blocked (.bar (.phase b n c)) → ¬ n < o.phase → False := by
  intro b π o t n c th hb hL ho hth hst hn
  have hlive := (Cfg.stuck_iff k).1 hstuck
  obtain ⟨s, hs⟩ := h.waits t b n (by rw [Cfg.barWait_of_get hth, hst]; rfl)
  obtain ⟨o₀, ho₀, hok⟩ := h.object b π hb
  rw [ho] at ho₀; cases ho₀
  have hsok := hok.slot s (hok.wait_lt hs); rw [hs] at hsok
  obtain ⟨hnp, hn2⟩ := hsok
  have hnph : n = o.phase := by omega
  subst hnph
  have hnf : o.full = false := by
    cases e : o.full
    · rfl
    · have := hok.full e s (hok.wait_lt hs); rw [hs] at this; cases this
  -- a slot that has not arrived at the phase waits at the one before, is idle at it, or is
  -- pending at the one before
  have hslot : ∀ s', s' < π.slots → BarSlot.waitAt o.phase (bg.slot b s') = false →
      ∃ sg, bg.slot b s' = some sg ∧
        ((∃ u m, sg = .wait u m ∧ m < o.phase) ∨ (∃ u, sg = .idle u o.phase) ∨
          ∃ u m, sg = .pend u m ∧ m + 1 = o.phase) := by
    intro s' hs' hw'
    have hsok' := hok.slot s' hs'
    cases e : bg.slot b s' with
    | none => rw [e] at hsok'; exact absurd hsok' (Nat.not_le.2 hnp)
    | some sg =>
      rw [e] at hsok' hw'
      refine ⟨sg, rfl, ?_⟩
      cases sg with
      | wait u m =>
        have hm : m ≠ o.phase := by simpa [BarSlot.waitAt] using hw'
        exact .inl ⟨u, m, rfl, by have := hsok'.2; omega⟩
      | idle u m => exact .inr (.inl ⟨u, by rw [hsok'.1]⟩)
      | pend u m =>
        have hm : m ≠ o.phase := by simpa [BarSlot.waitAt] using hw'
        exact .inr (.inr ⟨u, m, rfl, by have := hsok'.2; omega⟩)
  -- the phase is not complete: a slot has not arrived, or, its arrivals all in, the pending
  -- count is not `0`, so a completion right is unspent, idle at the phase, or lent to a slot
  -- pending at the phase before
  obtain ⟨s', sg, e, hsg⟩ : ∃ s' sg, bg.slot b s' = some sg ∧
      ((∃ u m, sg = .wait u m ∧ m < o.phase) ∨ (∃ u, sg = .idle u o.phase) ∨
        ∃ u m, sg = .pend u m ∧ m + 1 = o.phase) := by
    by_cases htx : o.tx = 0
    · have hlt : (List.range π.slots).countP (fun s => BarSlot.waitAt o.phase (bg.slot b s)) +
          (List.range π.slots).countP (fun s => (bg.slot b s).isNone) <
              (List.range π.slots).length := by
        rw [← hok.arrived, ← hok.exited, List.length_range, ← hok.expected]
        simp only [Bar.full_of_need hok.need htx, hok.late, Nat.add_zero, decide_eq_false_iff_not,
          Nat.not_le] at hnf
        exact hnf
      obtain ⟨s', hs'mem, hw', -⟩ := exists_of_countP hlt
      obtain ⟨sg, e, hsg⟩ := hslot s' (List.mem_range.1 hs'mem) hw'
      exact ⟨s', sg, e, hsg⟩
    · by_cases hall : ∀ s, s < π.slots → BarSlot.waitAt o.phase (bg.slot b s) = true
      · obtain ⟨c, hc, hne⟩ : ∃ c, c < π.rights ∧
            (bg.slot b (π.rIdx o.phase c) ≠ none ∨ π.lent o (bg.slot b) c = true) :=
          Classical.byContradiction fun hno => htx (by
            rw [hok.tx, BarProtocol.raised_of_all hall, BarProtocol.spent_of_all hnp
              (fun c hc => Classical.byContradiction fun h' => hno ⟨c, hc, .inl h'⟩)
              (fun c hc => by
                cases e : π.lent o (bg.slot b) c
                · rfl
                · exact absurd ⟨c, hc, .inr e⟩ hno), π.balanced]
            simp)
        rcases hne with hne | hl
        · rcases hok.rights c hc with e | ⟨u, e⟩
          · exact absurd e hne
          · exact ⟨π.rIdx o.phase c, _, e, .inr (.inl ⟨u, rfl⟩)⟩
        · obtain ⟨u, m, e, hm⟩ := BarProtocol.pend_of_lent hl
          exact ⟨π.owner c, _, e, .inr (.inr ⟨u, m, rfl, hm⟩)⟩
      · obtain ⟨s', hs', hw'⟩ :
            ∃ s', s' < π.slots ∧ BarSlot.waitAt o.phase (bg.slot b s') = false :=
          Classical.byContradiction fun hno => hall fun s hs => by
            cases hw : BarSlot.waitAt o.phase (bg.slot b s)
            · exact absurd ⟨s, hs, hw⟩ hno
            · rfl
        obtain ⟨sg, e, hsg⟩ := hslot s' hs' hw'
        exact ⟨s', sg, e, hsg⟩
  -- a holder that is active and waits only at lower levels, and for no meeting, can move
  have hcont : ∀ u, (∃ thu, k.get u = some thu ∧ (∀ r, thu.status ≠ .done r) ∧
        ∀ u' f, thu.status = .blocked (.join u' f) → jn u u') →
      (∀ b' s'' m' π', bg.slot b' s'' = some (.wait u m') → bg.protocol b' = some π' →
        π'.level m' < L) →
      (∀ thu r' n' v' f', k.get u = some thu →
        thu.status = .blocked (.bar (.rdv (.gathered r' n' v' f'))) → False) → False := by
    intro u ⟨thu, hthu, hd, hj⟩ hlv hmu
    have hl := hlive u thu hthu
    cases hstu : thu.status with
    | run c' => rw [hstu] at hl; simp [Cfg.live] at hl
    | done r => exact hd r hstu
    | blocked w =>
      cases w with
      | join u' f =>
        -- a join `jn` admits cannot move, so the thread it waits for can
        have hw : k.joinWakes u' = false := by rw [hstu] at hl; simpa [Cfg.live] using hl
        obtain ⟨thv, hthv, hlv'⟩ := hjn u u' (hj u' f hstu) hw
        rw [hlive u' thv hthv] at hlv'; cases hlv'
      | cond q c' => rw [hstu] at hl; simp [Cfg.live] at hl
      | detach u' c' => rw [hstu] at hl; simp [Cfg.live] at hl
      | bar r =>
        cases r with
        | phase b' m' c' =>
          obtain ⟨s'', hs''⟩ := h.waits u b' m' (by rw [Cfg.barWait_of_get hthu, hstu]; rfl)
          obtain ⟨π', hb'⟩ := Option.isSome_iff_exists.1 (h.slot_protocol b' s'' _ hs'')
          obtain ⟨o', ho', -⟩ := h.object b' π' hb'
          have hm'' : ¬ m' < o'.phase := by rw [hstu] at hl; simpa [Cfg.live, ho'] using hl
          exact hlow b' π' o' u m' c' thu hb' (hlv b' s'' m' π' hs'' hb') ho' hthu hstu hm''
        | new => rw [hstu] at hl; simp [Cfg.live] at hl
        | arrive => rw [hstu] at hl; simp [Cfg.live] at hl
        | drop => rw [hstu] at hl; simp [Cfg.live] at hl
        | test => rw [hstu] at hl; simp [Cfg.live] at hl
        | free => rw [hstu] at hl; simp [Cfg.live] at hl
        | rdv q =>
          cases q with
          | gathered r' n' v' f' => exact hmu thu r' n' v' f' hthu hstu
          | _ => rw [hstu] at hl; simp [Cfg.live] at hl
  rcases hsg with ⟨u, m, rfl, hm'⟩ | ⟨u, rfl⟩ | ⟨u, m, rfl, hm'⟩
  · -- it waits at a completed phase: it can leave
    have hwu := h.slot_waits b s' u m e
    unfold Cfg.barWait at hwu
    cases hu : k.get u with
    | none => rw [hu] at hwu; cases hwu
    | some thu =>
      rw [hu] at hwu
      have hl := hlive u thu hu
      simp only [Option.bind_some] at hwu
      unfold Status.barWait at hwu
      split at hwu
      · rename_i b'' n'' c'' hstu
        cases hwu
        rw [hstu] at hl; simp [Cfg.live, ho, hm'] at hl
      · cases hwu
  · -- idle at the phase (a member's slot or a completion right): its holder is active
    exact hcont u (h.active b s' u o.phase π hb e hnp)
      (fun b' s'' m' π' hs'' hb' => by
        have := h.level b' s'' u m' π' b s' o.phase π hs'' hb' e hb hnp; omega)
      (fun thu r' n' v' f' hthu hstu =>
        hmeet u thu r' n' v' f' b s' o.phase π hthu hstu (.inl e) hb hnp hL)
  · -- pending at the phase before, so at this phase next: its holder is active
    exact hcont u (h.active_pend b s' u m π hb e (by omega))
      (fun b' s'' m' π' hs'' hb' => by
        have := h.level_pend b' s'' u m' π' b s' m π hs'' hb' e hb (by omega)
        rw [hm'] at this; omega)
      (fun thu r' n' v' f' hthu hstu =>
        hmeet u thu r' n' v' f' b s' o.phase π hthu hstu (.inr ⟨m, e, hm'⟩) hb hnp hL)

/-- **A pool stuck with a thread waiting for a phase that has not completed contradicts the
invariant**, at any barrier, when no thread waits for a rendezvous meeting: by induction on the
level of the phase, each level by `BarsOk.no_stuck_level`, a holder blocked on a join `jn` admits
counting as one that can move (`hjn`). Provisional: the parameter `jn` and the premise `hjn`
(CONTRIBUTING, "Stability tiers"); the default needs neither. -/
theorem BarsOk.no_stuck {bg : BarGhost Blk Loc Cell Info} {k : Cfg σ μ E C R} (h : BarsOk bg k jn)
    (hm : k.NoMeetWait) (hstuck : k.stuck = true) (L : Nat)
    (hjn : k.JoinsLive jn := by exact Cfg.joinsLive_none _) :
    ∀ (b : Tid) (π : BarProtocol Blk Loc Cell Info) (o : Bar) (t : Tid) (n : Nat) (c : C)
      (th : Thr σ μ E C R), bg.protocol b = some π → π.level n = L → k.bar? b = some o →
      k.get t = some th → th.status = .blocked (.bar (.phase b n c)) → ¬ n < o.phase → False := by
  induction L using Nat.strongRecOn with
  | ind L ih =>
  exact h.no_stuck_level hstuck L
    (fun b π o t n c th hb hlt => ih (π.level n) hlt b π o t n c th hb rfl)
    (fun u th r n v f _ _ _ _ hu hst _ _ _ _ => hm u th r n v f hu hst) hjn

/-! ## The barriers as a ghost component of the pool's logic

The barrier logic is the pool's logic at one ghost component (`barGhost`, a `PGhost`): the join
permissions and the barriers' ghost state together. A thread's view is its join permissions and its
slots; the component agrees with a configuration when the permissions are held as `HoldOk` says,
the barriers agree with their ghost state (`BarsOk`) and no thread waits for a rendezvous meeting
(`Cfg.NoMeetWait`); the resources it holds are the barriers' (`barsHeld`). A spawn passes the
child permissions and slots; the component's own moves answer the barrier requests: a creation, an
arrival (the phase rule), a leave (`barObligation`, what the specification owes) and a drop. -/

section Component

variable {cy : BarCarry Blk Loc Cell Info}

/-- **The creator's assertion at a creation whose barrier gets id `b`** (`BarReq.new`), at index
`x`, with join permissions and slots `v`: when `v` holds nothing of `b`, a protocol of the requested
count `n` and strictness `st`, and the assertion at its resumption at `b` holding every slot of `b`
(`BarView.add`). The phase rule asks it of every id the view holds nothing of
(`barRequestAssn`), since a thread's view does not count its creations; the combined rule, whose
view does, asks it of the id the pool gives, `i.child kids` (`syncRequestAssn`). -/
def barNewAssn
    (Inv : Tid → X → Perms X × BarView Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E)
    (i : Tid) (x : X) (v : Perms X × BarView Blk Loc Cell Info) (n : Nat) (st : Bool)
    (f : Tid → C) (b : Tid) : SAssn Blk Loc Cell Info σ E :=
  fun o s h a => (∀ sl, v.2 b sl = none) →
    ∃ π : BarProtocol Blk Loc Cell Info, π.slots = n ∧ π.strict = st ∧
      Inv i x (v.1, v.2.add b π) (f b) o s h a

/-- **A thread's assertion at a barrier request**, at index `x`, with join permissions and slots
`v`, for what a slot may hand in at its arrival (`carryIn`, `BarCarry.carryIn`): as
`barWaitAssn`'s barrier clauses; at a creation, `barNewAssn` at every id. Provisional: the field
`obsGate` of `BarProtocol`, as in `barWaitAssn` (CONTRIBUTING, "Stability tiers"); at its default,
`false`, the case of a test by an observer whose right carries a phase never applies, and
`barRequestAssn` is stable. -/
def barRequestAssn
    (carryIn : BarProtocol Blk Loc Cell Info → Nat → Nat → BarView Blk Loc Cell Info → Prop)
    (Inv : Tid → X → Perms X × BarView Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E)
    (Wt : Tid → X → Perms X × BarView Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E)
    (i : Tid) (x : X) (v : Perms X × BarView Blk Loc Cell Info) :
    BarReq C → SAssn Blk Loc Cell Info σ E
  | .new n st f _ => fun o s h a => ∀ b, (∀ sl, v.2 b sl = none) →
    ∃ π : BarProtocol Blk Loc Cell Info, π.slots = n ∧ π.strict = st ∧
      Inv i x (v.1, v.2.add b π) (f b) o s h a
  | .arrive b key c opt => match opt.arrives with
    | true => match opt.wait with
      | true => fun o s h a => opt.WaitsNoCount ∧
        ∃ sl π n, v.2 b sl = some (π, n) ∧ sl < π.slots ∧ n < π.phases ∧
        (π.strict = true → key = π.key n) ∧ v.2.LevelOk b sl (π.level n) ∧
        opt.tx = (π.up n sl : Int) ∧ π.polls n sl = false ∧ π.ArrAsks v.2 b sl n opt ∧
        ∃ W, W.Sub v.2 ∧ W.Carried b ∧ carryIn π n sl W ∧
        (π.handIn opt.kd n sl ∗
          Wt i x (v.1, (v.2.without W).arriveSet π b sl n) (.bar (.phase b n c)) o s h) a
      | false => fun o s h a => opt.ArrivesNoWait ∧
        ∃ sl π n, v.2 b sl = some (π, n) ∧ sl < π.slots ∧ n < π.phases ∧
        (π.strict = true → key = π.key n) ∧ opt.tx = (π.up n sl : Int) ∧
        π.ArrAsks v.2 b sl n opt ∧ ∃ W, W.Sub v.2 ∧ W.Carried b ∧ carryIn π n sl W ∧
        (π.handIn opt.kd n sl ∗
          Inv i x (v.1, (v.2.without W).set b sl (some (π, π.phases + 2 + n))) c o s h) a
    | false => fun o s h a => opt.Completes ∧
      ∃ cr π n, v.2 b (π.rIdx n cr) = some (π, n) ∧ cr < π.rights ∧
      opt.tx = -(π.down n cr : Int) ∧ (∀ B, opt.txBound = some B → π.upSum n ≤ B) ∧
      (π.giveIn opt.kd n cr ∗ Inv i x (v.1, v.2.set b (π.rIdx n cr) none) c o s h) a
  | .phase b n c => Wt i x v (.bar (.phase b n c))
  | .drop b _ c => fun o s h a => ∃ sl π, v.2 b sl = some (π, π.phases) ∧ π.moves = false ∧
    v.2.Only b sl ∧ Inv i x (v.1, v.2.set b sl none) c o s h a
  | .test b sel k => fun o s h a => (∃ sl π n, v.2 b sl = some (π, π.phases + 2 + n) ∧
    sel.Selects n ∧ Inv i x v (k false) o s h a ∧
    Wt i x (v.1, v.2.arriveSet π b sl n) (.bar (.phase b n (k true))) o s h a) ∨
    (∃ c π, v.2 b (π.oIdx c) = some (π, π.phases + 1) ∧ c < π.observers ∧
      Inv i x v (k false) o s h a ∧ Inv i x v (k true) o s h a) ∨
    ∃ c π n, v.2 b (π.oIdx c) = some (π, n) ∧ c < π.observers ∧ n < π.phases ∧ sel.Selects n ∧
      v.2.LevelOk b (π.oIdx c) (π.level n) ∧ Inv i x v (k false) o s h a ∧
      Inv i x (v.1, v.2.set b (π.oIdx c) (some (π, π.obsAt (n + 1)))) (k true) o s h a
  | .free b c => fun o s h a => (∃ π, v.2.HoldsAll b π) ∧ Inv i x (v.1, v.2.clear b) c o s h a
  | .rdv _ => fun _ _ _ _ => False

/-- **The leave** the specification owes the barrier's moves, for what phases carry `cy`: a thread
waiting for phase `n` of `b`, holding slot `sl` of `b` (now at phase `n + 1`), takes out
`post n sl` and its share `G` of what the slots handed in (`Ws`), as `cy.carryOut` says, observer
rights of other barriers (`BarView.Carried`), and resumes at its control with the share in its
view. -/
def barObligation (cy : BarCarry Blk Loc Cell Info)
    (Inv : Tid → X → Perms X × BarView Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E)
    (Wt : Tid → X → Perms X × BarView Blk Loc Cell Info → Wait μ C R →
      SAssn Blk Loc Cell Info σ E) :
    Prop :=
  ∀ i x (v : Perms X × BarView Blk Loc Cell Info) b n c sl
      (π : BarProtocol Blk Loc Cell Info) o s h a,
    v.2 b sl = some (π, n + 1) → ∀ Ws G, cy.carryOut π n sl Ws G → G.Carried b →
    (Wt i x v (.bar (.phase b n c)) o s h ∗ π.post n sl) a →
    Inv i x (v.1, v.2.union G) c o s h a

/-- A move of barrier `b` changes what `b` holds, next to an assertion `A` that turns into `A'`,
and keeps what the other barriers hold. -/
theorem barsHeld_move {bg bg' : BarGhost Blk Loc Cell Info} {k k' : Cfg σ μ E C R} {b : Tid}
    {A A' : MProp Blk Loc Cell Info} (hb : b ∈ k.bars.map Bar.id) (hbnd : (k.bars.map Bar.id).Nodup)
    (hbids : k'.bars.map Bar.id = k.bars.map Bar.id)
    (hOB : ∀ b', b' ≠ b → barHeld bg' k' b' = barHeld bg k b')
    (hAB : ∀ r, (A ∗ barHeld bg k b) r → (A' ∗ barHeld bg' k' b) r) :
    ∀ r, (A ∗ barsHeld bg k) r → (A' ∗ barsHeld bg' k') r := by
  unfold barsHeld
  rw [hbids, sepAll_pick (barHeld bg k) hb hbnd, sepAll_pick (barHeld bg' k') hb hbnd]
  have e2 : sepAll (k.bars.map Bar.id) (upd (barHeld bg' k') b emp) =
      sepAll (k.bars.map Bar.id) (upd (barHeld bg k) b emp) := sepAll_congr fun b' _ => by
    by_cases hb' : b' = b
    · subst hb'; simp
    · rw [upd_ne _ _ hb', upd_ne _ _ hb', hOB b' hb']
  rw [e2]
  intro r hr
  rw [← sep_assoc, sep_comm] at hr
  rw [← sep_assoc, sep_comm]
  exact sep_mono hAB r hr

/-- The component at the start: no permission held, no barrier. -/
theorem barGhost_start_ok (x₀ : X) (m : μ) (s₀ : σ) (c₀ : C) :
    HoldOk (Ghost.start fun _ => x₀) (Cfg.init (R := R) (E := E) m s₀ c₀) ∧
      BarsOk (BarGhost.empty : BarGhost Blk Loc Cell Info)
        (Cfg.init (R := R) (E := E) m s₀ c₀) := by
  refine ⟨fun t i ht => by simp [Ghost.start] at ht, ⟨fun b π hb => by simp [BarGhost.empty] at hb,
      fun b s sg hs => by simp [BarGhost.empty] at hs, by simp [Cfg.init],
      fun o ho => by simp [Cfg.init] at ho, fun b s sg hs => by simp [BarGhost.empty] at hs,
      fun b o ho => by simp [Cfg.bar?, Cfg.init] at ho,
      fun t b n hw => ?_, fun b s t n hs => by simp [BarGhost.empty] at hs,
      fun b s t n _ _ _ hs => by simp [BarGhost.empty] at hs,
      fun b s t n _ _ _ _ _ hs => by simp [BarGhost.empty] at hs,
      fun b s t n _ _ hs => by simp [BarGhost.empty] at hs,
      fun b s t n _ _ hs => by simp [BarGhost.empty] at hs,
      fun b s t n _ _ _ _ _ hs => by simp [BarGhost.empty] at hs⟩⟩
  unfold Cfg.barWait Cfg.get at hw
  simp only [Cfg.init, List.find?_cons, List.find?_nil] at hw
  split at hw <;> simp [Status.barWait] at hw

/-- **A running thread's step without a spawn, by the status it leads to**, keeps the component's
agreement: the permissions stay, and the step leads to no wait for a phase and, when the thread
holds a slot whose phases are not over, to neither a finish nor a join but one `jn` admits (`hst'`).
Provisional. The common part of `barGhost_ok_step` and `barGhost_ok_step_join`. -/
theorem barGhost_ok_step_of (p : Prog σ μ ε E C R M) (po : POrc)
    {g : Ghost X × BarGhost Blk Loc Cell Info} {k : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R}
    {c : C} {l₁ : List E} {nx : Next σ μ C R} {s' : σ} (hok : HoldOk g.1 k ∧ BarsOk g.2 k jn)
    (hth : k.get i = some th) (hst : th.status = .run c)
    (hr : (p.step i c).run (po.thr i) (k.stateOf p th) = .ret l₁ (.ok nx, s'))
    (hf : nx.fault (ε := ε) i = none) (hch : nx.child (E := E) th.next = [])
    (hst' : (nx.status i).barWait = none ∧ ((∃ b s π n, (g.2.view i) b s = some (π, n) ∧
      π.nextAt n < π.phases) →
        (∀ r, nx.status i ≠ .done r) ∧ (∀ u f, nx.status i = .blocked (.join u f) → jn i u))) :
    HoldOk g.1 (k.after p i th l₁ s' nx) ∧ BarsOk g.2 (k.after p i th l₁ s' nx) jn := by
  obtain ⟨g, bg⟩ := g
  obtain ⟨hho, hbo⟩ := hok
  have hc : StepCase p po k i _ (k.after p i th l₁ s' nx) := .step hth hst hr hf
  have hmono : ∀ t, k.has t = true → (k.after p i th l₁ s' nx).has t = true :=
    fun t h => hc.has_mono h
  have hkids : ∀ t, k.kidsOf t ≤ (k.after p i th l₁ s' nx).kidsOf t := fun t => by
    obtain ⟨c, -, -, e⟩ := hc.spawns t; omega
  have hself : (k.after p i th l₁ s' nx).get i =
      some { th with kids := nx.kids th.kids, st := s', hist := th.hist ++ l₁,
                     status := nx.status th.next } := by
    rw [Cfg.get_after p k hth, ite_eq_left rfl]
  have hnx : ∀ n, nx.status n = nx.status i := fun n => by
    cases nx <;> simp_all [Next.child, Next.status]
  have hgeti : ∀ t, (k.after p i th l₁ s' nx).get t = if t = i then
      some { th with kids := nx.kids th.kids, st := s', hist := th.hist ++ l₁,
                     status := nx.status th.next } else k.get t := by
    intro t
    rw [Cfg.get_after p k hth]
    split
    · rfl
    · rw [hch]; cases k.get t <;> rfl
  have hbw : ∀ t, (k.after p i th l₁ s' nx).barWait t = k.barWait t := fun t => by
    unfold Cfg.barWait; rw [hgeti]
    by_cases ht : t = i
    · subst ht; rw [ite_eq_left rfl, hth]; show (nx.status th.next).barWait = th.status.barWait
      rw [hnx, hst'.1, hst]; rfl
    · rw [ite_eq_right ht]
  refine ⟨hho.of_live hmono fun _ _ hu huj => after_live p l₁ s' nx hth hu huj, ?_⟩
  · refine hbo.frame rfl hmono hkids hbw (fun b s t n π hb hs hn => ?_)
      fun b s t n π hb hs hn => ?_
    · by_cases hti : t = i
      · subst hti
        have hv : bg.view t b s = some (π, n) := by
          rw [BarGhost.view_of hb hs]; simp [BarSlot.who, BarSlot.entry]
        obtain ⟨hd, hj⟩ := hst'.2 ⟨b, s, π, n, hv, by rw [BarProtocol.nextAt_of_lt (by omega)]; exact hn⟩
        refine ⟨_, hself, ?_, ?_⟩ <;> rw [hnx] <;> assumption
      · obtain ⟨th₀, h₀, hd, hj⟩ := hbo.active b s t n π hb hs hn
        exact ⟨th₀, by rw [hgeti, ite_eq_right hti, h₀], hd, hj⟩
    · by_cases hti : t = i
      · subst hti
        have hv : bg.view t b s = some (π, π.phases + 2 + n) := by
          rw [BarGhost.view_of hb hs]; simp [BarSlot.who, BarSlot.entry]
        obtain ⟨hd, hj⟩ := hst'.2 ⟨b, s, π, _, hv, by rw [BarProtocol.nextAt_pend]; exact hn⟩
        refine ⟨_, hself, ?_, ?_⟩ <;> rw [hnx] <;> assumption
      · obtain ⟨th₀, h₀, hd, hj⟩ := hbo.active_pend b s t n π hb hs hn
        exact ⟨th₀, by rw [hgeti, ite_eq_right hti, h₀], hd, hj⟩

/-- **A running thread's step without a spawn** keeps the component's agreement: the permissions
stay, and the step ends as `BarEndCore` says (as `BarEndOk` does, or at a rendezvous request), so
a holder of a slot whose phases are not over still neither finishes nor waits for a join but one
`jn` admits (none, as `BarEndCore` lets a step end at a join only with every slot idle). -/
theorem barGhost_ok_step (p : Prog σ μ ε E C R M) (po : POrc)
    {g : Ghost X × BarGhost Blk Loc Cell Info} {k : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R}
    {c : C} {l₁ : List E} {nx : Next σ μ C R} {s' : σ} (hok : HoldOk g.1 k ∧ BarsOk g.2 k jn)
    (hth : k.get i = some th) (hst : th.status = .run c)
    (hr : (p.step i c).run (po.thr i) (k.stateOf p th) = .ret l₁ (.ok nx, s'))
    (hf : nx.fault (ε := ε) i = none) (hch : nx.child (E := E) th.next = [])
    (hnxok : BarEndCore (g.2.view i) nx) :
    HoldOk g.1 (k.after p i th l₁ s' nx) ∧ BarsOk g.2 (k.after p i th l₁ s' nx) jn := by
  refine barGhost_ok_step_of p po hok hth hst hr hf hch ?_
  -- the step leads to no wait for a phase, and to a finish or a join only with every slot idle
  cases nx with
  | spawn => simp [Next.child] at hch
  | cont =>
    exact ⟨rfl, fun _ => ⟨(fun _ h => by cases h), (fun _ _ h => by cases h)⟩⟩
  | done r =>
    refine ⟨rfl, fun ⟨b, s, π, n, hv, hn⟩ => absurd (hnxok b s π n hv) (Nat.not_le.2 hn)⟩
  | block w =>
    cases w with
    | join t f =>
      exact ⟨rfl, fun ⟨b, s, π, n, hv, hn⟩ => absurd (hnxok b s π n hv) (Nat.not_le.2 hn)⟩
    | cond q c' =>
      exact ⟨rfl, fun _ => ⟨(fun _ h => by cases h), (fun _ _ h => by cases h)⟩⟩
    | detach t c' =>
      exact ⟨rfl, fun _ => ⟨(fun _ h => by cases h), (fun _ _ h => by cases h)⟩⟩
    | bar r =>
      cases r with
      | phase => exact hnxok.elim
      | _ =>
        exact ⟨rfl, fun _ => ⟨(fun _ h => by cases h), (fun _ _ h => by cases h)⟩⟩

/-- **A running thread's step that blocks it on a join `jn` admits** keeps the component's
agreement, whatever slots the thread holds: the ghost state stays, the thread waits for the join of
`t` and keeps its slots, and a holder blocked on that join is one `jn` admits (`jn i t`).
Provisional. -/
theorem barGhost_ok_step_join (p : Prog σ μ ε E C R M) (po : POrc)
    {g : Ghost X × BarGhost Blk Loc Cell Info} {k : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R}
    {c : C} {l₁ : List E} {nx : Next σ μ C R} {s' : σ} (hok : HoldOk g.1 k ∧ BarsOk g.2 k jn)
    (hth : k.get i = some th) (hst : th.status = .run c)
    (hr : (p.step i c).run (po.thr i) (k.stateOf p th) = .ret l₁ (.ok nx, s'))
    (hf : nx.fault (ε := ε) i = none) (hch : nx.child (E := E) th.next = [])
    {t : Tid} {f : R → C} (hnx : nx = .block (.join t f)) (hjn : jn i t) :
    HoldOk g.1 (k.after p i th l₁ s' nx) ∧ BarsOk g.2 (k.after p i th l₁ s' nx) jn := by
  subst hnx
  exact barGhost_ok_step_of p po hok hth hst hr hf hch
    ⟨rfl, fun _ => ⟨(fun _ h => by cases h), (fun _ _ h => by cases h; exact hjn)⟩⟩

/-- **A spawn**, of either kind, keeps the component's agreement: the child gets the permissions
`q.1` and the slots `q.2` the step chose, idle slots of the parent, which waits for no phase. -/
theorem barGhost_ok_spawn (p : Prog σ μ ε E C R M) (po : POrc)
    {g : Ghost X × BarGhost Blk Loc Cell Info} {k : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R}
    {c : C} {l₁ : List E} {c₀ : C} {s₀ : σ} {f : Tid → C} {s' : σ} {x : X}
    {q : Perms X × BarView Blk Loc Cell Info} {kd : DropKind} (hok : HoldOk g.1 k ∧ BarsOk g.2 k jn)
    (hids : k.IdsOk) (hth : k.get i = some th) (hst : th.status = .run c)
    (hr : (p.step i c).run (po.thr i) (k.stateOf p th) = .ret l₁ (.ok (.spawn c₀ s₀ f kd), s'))
    (hq : q.1.Sub (g.1.perms i) ∧ q.2.Sub (g.2.view i)) :
    HoldOk (g.1.spawn i th.next x q.1) (k.after p i th l₁ s' (.spawn c₀ s₀ f kd)) ∧
      BarsOk (g.2.give th.next q.2) (k.after p i th l₁ s' (.spawn c₀ s₀ f kd)) jn := by
  obtain ⟨g, bg⟩ := g
  obtain ⟨Q, W⟩ := q
  obtain ⟨hQ, hW⟩ := hq
  obtain ⟨hho, hbo⟩ := hok
  dsimp only at hQ hW ⊢
  have hc : StepCase p po k i _ (k.after p i th l₁ s' (.spawn c₀ s₀ f kd)) := .step hth hst hr rfl
  have hmono : ∀ t, k.has t = true → (k.after p i th l₁ s' (.spawn c₀ s₀ f kd)).has t = true :=
    fun t h => hc.has_mono h
  have hkids : ∀ t, k.kidsOf t ≤ (k.after p i th l₁ s' (.spawn c₀ s₀ f kd)).kidsOf t := fun t => by
    obtain ⟨c, -, -, e⟩ := hc.spawns t; omega
  have hid := Cfg.get_id hth
  have hthm := Cfg.get_mem hth
  have hfresh : k.get th.next = none := hids.fresh hthm
  have hni : th.next ≠ i := by rw [← hid]; exact Tid.child_ne_self _ _
  have hiw : k.barWait i = none := by rw [Cfg.barWait_of_get hth, hst]; rfl
  have hself : (k.after p i th l₁ s' (.spawn c₀ s₀ f kd)).get i =
      some { th with kids := th.kids + 1, st := s', hist := th.hist ++ l₁,
                     status := .run (f th.next) } := by
    rw [Cfg.get_after p k hth, ite_eq_left rfl]; rfl
  have hnget : (k.after p i th l₁ s' (.spawn c₀ s₀ f kd)).get th.next =
      some { id := th.next, st := s₀, status := .run c₀ } := by
    rw [Cfg.get_after p k hth, ite_eq_right hni, hfresh]
    simp [Next.child]
  have hgeti : ∀ t, t ≠ th.next → (k.after p i th l₁ s' (.spawn c₀ s₀ f kd)).get t =
      if t = i then some { th with kids := th.kids + 1, st := s', hist := th.hist ++ l₁,
                                   status := .run (f th.next) } else k.get t := by
    intro t htn
    rw [Cfg.get_after p k hth]
    split
    · rfl
    · cases e : k.get t with
      | some u => rfl
      | none =>
        simp only [Option.none_or]
        cases e' : List.find? (fun x => x.id == t) (Next.child (E := E) th.next
          (Next.spawn c₀ s₀ f kd)) with
        | none => rfl
        | some u => exact absurd (Next.find?_child e').1 htn
  have hbw : ∀ t, (k.after p i th l₁ s' (.spawn c₀ s₀ f kd)).barWait t = k.barWait t := by
    intro t
    by_cases htn : t = th.next
    · subst htn; rw [Cfg.barWait_of_get hnget, Cfg.barWait_none hfresh]; rfl
    · unfold Cfg.barWait; rw [hgeti t htn]
      by_cases ht : t = i
      · subst ht; rw [ite_eq_left rfl, hth]; simp only [Option.bind_some, hst]; rfl
      · rw [ite_eq_right ht]
  refine ⟨hho.spawn hQ (Cfg.has_of_get hth) hni hmono
    (fun _ _ hu huj => after_live p l₁ s' _ hth hu huj) ⟨_, hnget, rfl, rfl⟩, ?_⟩
  · refine hbo.give rfl hmono hkids hbw hW hiw hfresh (Cfg.has_of_get hnget)
      (fun b s t m π hb hs hm => ?_) fun b s t m π hb hs hm => ?_
    · by_cases htn : t = th.next
      · subst htn
        exact ⟨_, hnget, (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
      · by_cases hti : t = i
        · subst hti
          exact ⟨_, hself, (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
        · have hs0 : bg.slot b s = some (.idle t m) := by
            cases hy : W b s with
            | none => rw [BarGhost.give_slot_of_none hy] at hs; exact hs
            | some y =>
              obtain ⟨_, _, _, _, _, _, hs'⟩ := BarGhost.give_slot_of_some (n := th.next) hW hy
              rw [hs'] at hs
              have e := congrArg (Option.map BarSlot.who) hs
              simp only [Option.map, BarSlot.give_who, Option.some.injEq] at e
              exact (htn e.symm).elim
          obtain ⟨th₀, h₀, hd, hj⟩ := hbo.active b s t m π hb hs0 hm
          exact ⟨th₀, by rw [hgeti t htn, ite_eq_right hti, h₀], hd, hj⟩
    · by_cases htn : t = th.next
      · subst htn
        exact ⟨_, hnget, (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
      · by_cases hti : t = i
        · subst hti
          exact ⟨_, hself, (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
        · have hs0 : bg.slot b s = some (.pend t m) := by
            cases hy : W b s with
            | none => rw [BarGhost.give_slot_of_none hy] at hs; exact hs
            | some y =>
              obtain ⟨_, _, _, _, _, _, hs'⟩ := BarGhost.give_slot_of_some (n := th.next) hW hy
              rw [hs'] at hs
              have e := congrArg (Option.map BarSlot.who) hs
              simp only [Option.map, BarSlot.give_who, Option.some.injEq] at e
              exact (htn e.symm).elim
          obtain ⟨th₀, h₀, hd, hj⟩ := hbo.active_pend b s t m π hb hs0 hm
          exact ⟨th₀, by rw [hgeti t htn, ite_eq_right hti, h₀], hd, hj⟩

/-- **The views after a spawn**: the parent keeps what it did not pass, the child has what it was
passed, the others are unchanged. -/
theorem barGhost_view_spawn {g : Ghost X × BarGhost Blk Loc Cell Info} {k : Cfg σ μ E C R}
    {i n : Tid} {x : X} {q : Perms X × BarView Blk Loc Cell Info}
    (hok : HoldOk g.1 k ∧ BarsOk g.2 k jn) (hi : k.has i = true) (hn : k.get n = none)
    (hq : q.1.Sub (g.1.perms i) ∧ q.2.Sub (g.2.view i)) :
    ((g.1.spawn i n x q.1).perms i, (g.2.give n q.2).view i) =
        (((g.1.perms i).without q.1).add n x, (g.2.view i).without q.2) ∧
      ((g.1.spawn i n x q.1).perms n, (g.2.give n q.2).view n) = q ∧
      ∀ j, j ≠ i → j ≠ n →
        ((g.1.spawn i n x q.1).perms j, (g.2.give n q.2).view j) = (g.1.perms j, g.2.view j) := by
  have hin : i ≠ n := fun h => by subst h; simp [Cfg.has, hn] at hi
  have hfree := hok.1.hold_none hn
  have hnh := hok.1.not_holder hn
  have hnsl : ∀ b s sg, g.2.slot b s = some sg → sg.who ≠ n := fun b s sg hs e => by
    have := hok.2.has b s sg hs; rw [e] at this; simp [Cfg.has, hn] at this
  refine ⟨?_, ?_, fun j hji hjn => ?_⟩
  · rw [Ghost.spawn_perms_self hin, BarGhost.give_view_parent hq.2 hin]
  · rw [Ghost.spawn_perms_child hin hfree hnh hq.1, BarGhost.give_view_child hq.2 hnsl]
  · rw [Ghost.spawn_perms_other hfree hq.1 hjn hji, BarGhost.give_view_other hq.2 hji hjn]

/-- **A join** keeps the component's agreement: the joined thread has finished, so it holds no slot
whose phases are not over, and the joiner's slots do not move. -/
theorem barGhost_ok_join {g : Ghost X × BarGhost Blk Loc Cell Info} {k : Cfg σ μ E C R}
    {i t : Tid} {th u : Thr σ μ E C R} {f : R → C} {v : R} {xt : X}
    (hok : HoldOk g.1 k ∧ BarsOk g.2 k jn) (hth : k.get i = some th)
    (hst : th.status = .blocked (.join t f)) (hu : k.get t = some u) (hus : u.status = .done v)
    (hj : g.1.perms i t = some xt) :
    HoldOk (g.1.join t) (k.wake i t th u (f v)) ∧ BarsOk g.2 (k.wake i t th u (f v)) jn := by
  obtain ⟨g, bg⟩ := g
  obtain ⟨hho, hbo⟩ := hok
  dsimp only at hj ⊢
  have hit := join_ne hth hst hu hus
  have hw := Cfg.get_wake k (f v) hth hu hit
  have hmono : ∀ w, k.has w = true → (k.wake i t th u (f v)).has w = true := fun w hw' => by
    unfold Cfg.has at hw' ⊢; rw [hw]
    split
    · rfl
    · split
      · rfl
      · exact hw'
  refine ⟨hho.join hth hst hu hus, ?_⟩
  · refine hbo.frame rfl hmono (fun j => ?_) (fun j => ?_) (fun b s t' n π hb hs hn => ?_)
      fun b s t' n π hb hs hn => ?_
    · simp only [Cfg.kidsOf, hw]; split
      · subst_vars; simp [hth]
      · split
        · subst_vars; simp [hu]
        · exact Nat.le_refl _
    · simp only [Cfg.barWait, hw]; split
      · subst_vars; simp [hth, hst, Status.barWait]
      · split
        · subst_vars; simp [hu]
        · rfl
    · obtain ⟨th₀, h₀, hd, hj⟩ := hbo.active b s t' n π hb hs hn
      rw [hw]
      by_cases ht'i : t' = i
      · subst ht'i
        exact ⟨{ th with status := .run (f v) }, by simp, (fun _ h => by cases h),
          (fun _ _ h => by cases h)⟩
      · by_cases ht't : t' = t
        · subst ht't; rw [hu] at h₀; cases h₀; exact absurd hus (hd v)
        · exact ⟨th₀, by simp [ht'i, ht't, h₀], hd, hj⟩
    · obtain ⟨th₀, h₀, hd, hj⟩ := hbo.active_pend b s t' n π hb hs hn
      rw [hw]
      by_cases ht'i : t' = i
      · subst ht'i
        exact ⟨{ th with status := .run (f v) }, by simp, (fun _ h => by cases h),
          (fun _ _ h => by cases h)⟩
      · by_cases ht't : t' = t
        · subst ht't; rw [hu] at h₀; cases h₀; exact absurd hus (hd v)
        · exact ⟨th₀, by simp [ht'i, ht't, h₀], hd, hj⟩

/-- **The views after a join**: the joiner loses the permission, the slots do not move. -/
theorem barGhost_view_join {g : Ghost X × BarGhost Blk Loc Cell Info} {i t : Tid} {xt : X}
    (hj : g.1.perms i t = some xt) :
    ((g.1.join t).perms i, g.2.view i) = ((g.1.perms i).erase t, g.2.view i) ∧
      ∀ j, j ≠ i → ((g.1.join t).perms j, g.2.view j) = (g.1.perms j, g.2.view j) := by
  refine ⟨by rw [Ghost.join_perms_self], fun j hji => ?_⟩
  rw [Ghost.join_perms_other (Ghost.perms_eq_some hj).1 hji]

/-- **A wake-up on a condition** keeps the component's agreement: nothing moves. -/
theorem barGhost_ok_wake {g : Ghost X × BarGhost Blk Loc Cell Info} {k : Cfg σ μ E C R} {i : Tid}
    {th : Thr σ μ E C R} {q : μ → Bool} {c : C} (hok : HoldOk g.1 k ∧ BarsOk g.2 k jn)
    (hth : k.get i = some th) (hst : th.status = .blocked (.cond q c)) :
    HoldOk g.1 (k.unblock i th c) ∧ BarsOk g.2 (k.unblock i th c) jn := by
  have hget := Cfg.get_unblock k c hth
  obtain ⟨hhas, hkid, hbw⟩ := Cfg.upd_facts hget
  refine ⟨hok.1.upd hth hget rfl rfl, ?_⟩
  refine hok.2.frame rfl hhas (fun t => by rw [hkid]; split <;> simp_all [Cfg.kidsOf])
    (fun t => by rw [hbw]; split <;> simp_all [Cfg.barWait_of_get hth, Status.barWait])
    (fun b s t n π hb hs hn => ?_) fun b s t n π hb hs hn => ?_
  · obtain ⟨th₀, h₀, hd, hj⟩ := hok.2.active b s t n π hb hs hn
    by_cases hti : t = i
    · subst hti
      exact ⟨{ th with status := .run c }, by simp [hget], (fun _ h => by cases h),
        (fun _ _ h => by cases h)⟩
    · exact ⟨th₀, by rw [hget, ite_eq_right hti, h₀], hd, hj⟩
  · obtain ⟨th₀, h₀, hd, hj⟩ := hok.2.active_pend b s t n π hb hs hn
    by_cases hti : t = i
    · subst hti
      exact ⟨{ th with status := .run c }, by simp [hget], (fun _ h => by cases h),
        (fun _ _ h => by cases h)⟩
    · exact ⟨th₀, by rw [hget, ite_eq_right hti, h₀], hd, hj⟩

/-- **A detach** keeps the component's agreement: the detacher's permission is consumed, the slots
do not move, and the detacher, which waited for no phase, resumes running. -/
theorem barGhost_ok_detach {g : Ghost X × BarGhost Blk Loc Cell Info} {k : Cfg σ μ E C R}
    {i t : Tid} {th u : Thr σ μ E C R} {c : C} {xt : X}
    (hok : HoldOk g.1 k ∧ BarsOk g.2 k jn) (hth : k.get i = some th)
    (hst : th.status = .blocked (.detach t c)) (hu : k.get t = some u)
    (hj : g.1.perms i t = some xt) :
    HoldOk (g.1.join t) (k.detachT i t th u c) ∧ BarsOk g.2 (k.detachT i t th u c) jn := by
  obtain ⟨g, bg⟩ := g
  obtain ⟨hho, hbo⟩ := hok
  dsimp only at hj ⊢
  have hhold := (Ghost.perms_eq_some hj).1
  have hti : t ≠ i := (hho t i hhold).2.1
  have hget := Cfg.get_detachT_ne k c hth hu hti
  refine ⟨hho.detach hth hu hhold, ?_⟩
  refine hbo.frame (Cfg.detachT_bars _ _ _ _ _ _)
    (fun w hw => by rw [Cfg.has_detachT _ _ hth hu]; exact hw) (fun j => ?_) (fun j => ?_)
    (fun b s t' n π hb hs hn => ?_) fun b s t' n π hb hs hn => ?_
  · simp only [Cfg.kidsOf, hget]; split
    · subst_vars; simp [hth]
    · split
      · subst_vars; simp [hu]
      · exact Nat.le_refl _
  · simp only [Cfg.barWait, hget]; split
    · subst_vars; simp [hth, hst, Status.barWait]
    · split
      · subst_vars; simp [hu]
      · rfl
  · obtain ⟨th₀, h₀, hd, hj'⟩ := hbo.active b s t' n π hb hs hn
    rw [hget]
    by_cases ht'i : t' = i
    · subst ht'i
      exact ⟨{ th with status := .run c }, by simp, (fun _ h => by cases h),
        (fun _ _ h => by cases h)⟩
    · by_cases ht't : t' = t
      · subst ht't; rw [hu] at h₀; cases h₀
        exact ⟨{ u with detached := true }, by simp [ht'i], hd, hj'⟩
      · exact ⟨th₀, by simp [ht'i, ht't, h₀], hd, hj'⟩
  · obtain ⟨th₀, h₀, hd, hj'⟩ := hbo.active_pend b s t' n π hb hs hn
    rw [hget]
    by_cases ht'i : t' = i
    · subst ht'i
      exact ⟨{ th with status := .run c }, by simp, (fun _ h => by cases h),
        (fun _ _ h => by cases h)⟩
    · by_cases ht't : t' = t
      · subst ht't; rw [hu] at h₀; cases h₀
        exact ⟨{ u with detached := true }, by simp [ht'i], hd, hj'⟩
      · exact ⟨th₀, by simp [ht'i, ht't, h₀], hd, hj'⟩

/-- **A creation** answered, from the creator's assertion at the id the pool gives, `th.next`
(`barNewAssn`): it names a protocol of the requested count and strictness; the creator holds every
slot, and the new barrier holds nothing. Provisional. -/
theorem barGhost_step_new_at
    {Inv : Tid → X → Perms X × BarView Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E}
    {g : Ghost X × BarGhost Blk Loc Cell Info} {k : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R}
    {n : Nat} {st eo : Bool} {f : Tid → C} (hok : HoldOk g.1 k ∧ BarsOk g.2 k jn)
    (hco : CarryOk cy g.2 k)
    (hth : k.get i = some th) (hst : th.status = .blocked (.bar (.new n st f eo))) {x : X}
    {os : Orc} {s : σ} {h : List E} {a : Res Blk Loc Cell Info}
    (ha : (barNewAssn Inv i x (g.1.perms i, g.2.view i) n st f th.next os s h ∗
      barsHeld g.2 k) a) :
    ∃ bg' : BarGhost Blk Loc Cell Info, HoldOk g.1 (k.create i th n st (f th.next) eo) ∧
      BarsOk bg' (k.create i th n st (f th.next) eo) jn ∧ (∀ j, j ≠ i → bg'.view j = g.2.view j) ∧
      (Inv i x (g.1.perms i, bg'.view i) (f th.next) os s h ∗
        barsHeld bg' (k.create i th n st (f th.next) eo)) a ∧
      CarryOk cy bg' (k.create i th n st (f th.next) eo) := by
  obtain ⟨g, bg⟩ := g
  dsimp only at hok ha hco ⊢
  obtain ⟨hho, hbo⟩ := hok
  obtain ⟨hfresh, hnone, hbp, hsl0⟩ := hbo.fresh hth
  have hV : ∀ sl, bg.view i th.next sl = none := fun sl => BarGhost.view_none (hsl0 sl)
  obtain ⟨a₁, a₂, h12, hA, hB⟩ := ha
  obtain ⟨π, rfl, rfl, hπ⟩ := hA hV
  dsimp only at hπ
  have hget : ∀ t, (k.create i th π.slots π.strict (f th.next) eo).get t =
      if t = i then some { th with kids := th.kids + 1, status := .run (f th.next) } else k.get t :=
    Cfg.get_upd_of (k := k) hth rfl
  have hbar := Cfg.bar?_create_of (i := i) (n := π.slots) (st := π.strict) (c := f th.next)
    (eo := eo) hnone
  have hview := BarGhost.create_view bg (π := π) (t := i) hbp
  -- the new barrier holds nothing, the others what they held
  have hBe : barsHeld (bg.create th.next π i) (k.create i th π.slots π.strict (f th.next) eo) =
      barsHeld bg k := by
    unfold barsHeld
    show sepAll ((k.bars ++ [Bar.mk' th.next π.slots π.strict eo]).map Bar.id) _ = _
    rw [List.map_append, List.map_cons, List.map_nil, sepAll_snoc]
    have hnew : barHeld (bg.create th.next π i) (k.create i th π.slots π.strict (f th.next) eo)
        (Bar.mk' th.next π.slots π.strict eo).id = emp := by
      rw [barHeld_of (π := π) (o := Bar.mk' th.next π.slots π.strict eo)
        (by simp [BarGhost.create, Bar.mk'])
        (by rw [hbar]; simp [Bar.mk'])]
      rw [← held_create (π := π) i (Bar.mk' th.next π.slots π.strict eo) rfl]
      congr 1; funext t; simp [BarGhost.create, Bar.mk']
    rw [hnew, sep_emp]
    refine sepAll_congr fun b hb => barHeld_congr ?_ ?_ fun _ _ => ?_
    · have : b ≠ th.next := by
        obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hb; exact hfresh o ho
      simp [BarGhost.create, this]
    · have : b ≠ th.next := by
        obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hb; exact hfresh o ho
      rw [hbar, ite_eq_right this]
    · have : b ≠ th.next := by
        obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hb; exact hfresh o ho
      simp [BarGhost.create, this]
  refine ⟨bg.create th.next π i, hho.upd hth hget rfl rfl,
    hbo.create hth (by rw [hst]; rfl) π (f th.next) eo,
    fun j hj => by rw [hview, ite_eq_right hj], ?_,
    hco.create hbp hnone (fun b' hb' => by rw [hbar, ite_eq_right hb'])
      (fun o' ho' => by rw [hbar, ite_eq_left rfl] at ho'; cases ho'; rfl)⟩
  rw [hBe, hview, ite_eq_left rfl]
  exact ⟨a₁, a₂, h12, hπ, hB⟩

/-- **A creation** answered: the creator's request names, for every fresh id and so for the one the
pool gives, a protocol of the requested count and strictness; it holds every slot, and the new
barrier holds nothing (`barGhost_step_new_at`). -/
theorem barGhost_step_new
    {Inv : Tid → X → Perms X × BarView Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E}
    {Wt : Tid → X → Perms X × BarView Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E}
    {g : Ghost X × BarGhost Blk Loc Cell Info} {k : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R}
    {n : Nat} {st eo : Bool} {f : Tid → C} (hok : HoldOk g.1 k ∧ BarsOk g.2 k jn)
    (hco : CarryOk cy g.2 k)
    (hth : k.get i = some th) (hst : th.status = .blocked (.bar (.new n st f eo))) {x : X}
    {os : Orc} {s : σ} {h : List E} {a : Res Blk Loc Cell Info}
    (ha : (barRequestAssn cy.carryIn Inv Wt i x (g.1.perms i, g.2.view i) (.new n st f eo) os s h ∗
      barsHeld g.2 k) a) :
    ∃ bg' : BarGhost Blk Loc Cell Info, HoldOk g.1 (k.create i th n st (f th.next) eo) ∧
      BarsOk bg' (k.create i th n st (f th.next) eo) jn ∧ (∀ j, j ≠ i → bg'.view j = g.2.view j) ∧
      (Inv i x (g.1.perms i, bg'.view i) (f th.next) os s h ∗
        barsHeld bg' (k.create i th n st (f th.next) eo)) a ∧
      CarryOk cy bg' (k.create i th n st (f th.next) eo) := by
  obtain ⟨a₁, a₂, h12, hA, hB⟩ := ha
  exact barGhost_step_new_at hok hco hth hst ⟨a₁, a₂, h12, hA th.next, hB⟩

/-- **An arrival** answered: the member hands in its slot's `hand` (the phase rule redistributes
when the arrival completes the phase, `BarOk.held_arrive`), raises the pending count by its slot's
amount, and waits for the phase with its slot moved on and the rights of the next phase it owns
issued to it (`BarView.arriveSet`); its record of what it handed in (`hcar`) in transit.
Provisional. -/
theorem barGhost_step_arrive_core
    {Wt : Tid → X → Perms X × BarView Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E}
    {g : Ghost X} {bg : BarGhost Blk Loc Cell Info} {k : Cfg σ μ E C R} {i b : Tid}
    {th : Thr σ μ E C R} {key : BKey} {c : C} {kd : DropKind} {tx : Int}
    {tb : Option Nat} {nt ne : Bool} {o o' : Bar}
    (hok : HoldOk g k ∧ BarsOk bg k jn) (hco : CarryOk cy bg k) (hth : k.get i = some th)
    (hst : th.status = .blocked (.bar (.arrive b key c
      { kd, tx, txBound := tb, needTested := nt, noExcess := ne })))
    (ho : k.bar? b = some o) (harr : o.arrive i { key, tx, txBound := tb, needTested := nt, noExcess := ne } = .ok o')
    {x : X} {os : Orc} {s : σ}
    {h : List E} {a : Res Blk Loc Cell Info} {s₁ : Nat} {π : BarProtocol Blk Loc Cell Info}
    {n : Nat} (hv : bg.view i b s₁ = some (π, n)) (hss : s₁ < π.slots) (hn : n < π.phases)
    (hkey : π.strict = true → key = π.key n) (hlv : (bg.view i).LevelOk b s₁ (π.level n))
    (htx : tx = (π.up n s₁ : Int)) (hpoll : π.polls n s₁ = false)
    (hgate : π.ObsGate (bg.view i) b n)
    (hcar : ∀ o₁, k.bar? b = some o₁ → n = o₁.phase →
      cy.carryIn π n s₁ (bg.carried b n s₁) ∧ bg.Live b n (bg.carried b n s₁))
    (ha : ((π.handIn kd n s₁ ∗ Wt i x (g.perms i, (bg.view i).arriveSet π b s₁ n)
      (.bar (.phase b n c)) os s h) ∗ barsHeld bg k) a) :
    ∃ bg' : BarGhost Blk Loc Cell Info,
      HoldOk g ((k.setBar o').upd i { th with status := .blocked (.bar (.phase b o.phase c)) }) ∧
      BarsOk bg' ((k.setBar o').upd i { th with status := .blocked (.bar (.phase b o.phase c)) })
        jn ∧
      (∀ j, j ≠ i → bg'.view j = bg.view j) ∧
      (Wt i x (g.perms i, bg'.view i) (.bar (.phase b o.phase c)) os s h ∗
        barsHeld bg'
          ((k.setBar o').upd i { th with status := .blocked (.bar (.phase b o.phase c)) })) a ∧
      CarryOk cy bg'
        ((k.setBar o').upd i { th with status := .blocked (.bar (.phase b o.phase c)) }) := by
  obtain ⟨hho, hbo⟩ := hok
  have hiw : k.barWait i = none := by rw [Cfg.barWait_of_get hth, hst]; rfl
  have hid : o'.id = b := by rw [Bar.arrive_id harr]; exact Cfg.bar?_id ho
  obtain ⟨a₁, a₂, h12, hA, hB⟩ := ha
  -- what the arrival hands in is the protocol's `hand`, on the empty resource if it orders nothing
  replace hA := MProp.sep_mono_l (fun r hr => π.handIn_hand hr) hA
  obtain ⟨hbp, sg, hsl, hwho, hph⟩ := BarGhost.view_eq_some hv
  have hidle : bg.slot b s₁ = some (.idle i n) := by
    cases sg with
    | idle t m => simp only [BarSlot.who, BarSlot.entry] at hwho hph; subst hwho hph; exact hsl
    | wait t m =>
      simp only [BarSlot.who] at hwho; subst hwho
      have := hbo.slot_waits b s₁ _ m hsl; rw [hiw] at this; cases this
    | pend t m => simp only [BarSlot.entry] at hph; omega
  obtain ⟨o₀, ho₀, hok⟩ := hbo.object b π hbp
  rw [ho] at ho₀; cases ho₀
  have hn' : n = o.phase := by
    have := hok.slot s₁ hss; rw [hidle] at this; exact this.1
  subst hn' htx
  have ho' : o' = ({ o with
      arrived := o.arrived ++ [(i, ({ key, tx := (π.up o.phase s₁ : Int), txBound := tb,
                                          needTested := nt, noExcess := ne } : BarArr))],
      tx := o.tx + π.up o.phase s₁ } : Bar).settle := by
    rw [Bar.arrive_ok' harr, Bar.record_of_arrives o i rfl rfl]
  -- the entries issued: the rights of the next phase the slot owns, without a state before
  have hX : ∀ s', π.issues o.phase s₁ s' = true → s' ≠ s₁ ∧ bg.slot b s' = none := by
    intro s' hx
    obtain ⟨-, c', hc', hown, rfl⟩ := π.issues_iff.1 hx
    refine ⟨by have := π.slots_le_rIdx (o.phase + 1) c'; omega, ?_⟩
    rw [hok.next c' hc', hown, hidle]; rfl
  have hslot : ((bg.issue b (π.issues o.phase s₁) i (o.phase + 1)).setSlot b s₁
      (some (.wait i o.phase))).slot b = π.arriveSlots (bg.slot b) s₁ i o.phase := by
    funext s'; simp [BarGhost.setSlot, BarGhost.issue, BarProtocol.arriveSlots]
  have hok' : BarOk π o' (π.arriveSlots (bg.slot b) s₁ i o.phase) := by
    rw [ho']; exact hok.arrive hss hidle hn hkey hpoll (hok.obsGateAt_of_view hgate)
  have hget : ∀ t, ((k.setBar o').upd i
      { th with status := .blocked (.bar (.phase b o.phase c)) }).get t =
      if t = i then some { th with status := .blocked (.bar (.phase b o.phase c)) } else k.get t :=
    Cfg.get_upd_status (k := k.setBar _) hth _
  have hbar : ∀ b', ((k.setBar o').upd i
      { th with status := .blocked (.bar (.phase b o.phase c)) }).bar? b' =
      if b' = b then some o' else k.bar? b' := fun b' => by
    rw [Cfg.bar?_of_bars (Cfg.upd_bars _ _ _)]; exact Cfg.bar?_setBar_of ho hid b'
  have hbmem : b ∈ k.bars.map Bar.id := List.mem_map.2 ⟨o, Cfg.bar?_mem ho, Cfg.bar?_id ho⟩
  -- the arriving thread's view: its slot moved on, the rights issued (`BarView.arriveSet`)
  have hviewi : ((bg.issue b (π.issues o.phase s₁) i (o.phase + 1)).setSlot b s₁
      (some (.wait i o.phase))).view i = (bg.view i).arriveSet π b s₁ o.phase := by
    funext b' s'
    rw [BarView.arriveSet_apply]
    simp only [BarGhost.view, BarGhost.setSlot, BarGhost.issue]
    by_cases hb' : b' = b
    · subst hb'
      rw [hbp]
      by_cases e1 : s' = s₁
      · subst e1; simp [BarSlot.who, BarSlot.entry]
      · by_cases e2 : π.issues o.phase s₁ s' = true
        · simp [e1, e2, BarSlot.who, BarSlot.entry]
        · simp [e1, e2]
    · simp [hb']
  have hs₁ : (bg.issue b (π.issues o.phase s₁) i (o.phase + 1)).slot b s₁ =
      some (.idle i o.phase) := by
    simp [BarGhost.issue, π.issues_lt hss, hidle]
  refine ⟨(bg.issue b (π.issues o.phase s₁) i (o.phase + 1)).setSlot b s₁ (some (.wait i o.phase)),
    hho.upd hth hget rfl rfl, ?_, fun j hj => ?_, ?_, ?_⟩
  · refine hbo.moveIssue (X := π.issues o.phase s₁) (m := o.phase + 1) hth hget rfl hbar
      (fun o'' ho'' => ?_) (Cfg.setBar_ids _ _) hbp ho hok'
      (fun t ht => .inl (by rw [ho', Bar.settle_exited] at ht; exact ht))
      ⟨_, hidle, rfl⟩ (fun sg' e => by cases e; rfl) hX
      (fun b'' n' h => by rw [hst] at h; cases h)
      (fun b'' n' => ⟨fun h => by cases h; exact ⟨rfl, rfl⟩,
        fun ⟨e1, e2⟩ => by cases e2; subst e1; rfl⟩)
      (fun n' e b' s' m π' hne hs' hb' hm => ?_) (fun n' e b' s' m π' hne hs' hb' hm => ?_)
      ⟨(fun _ h => by cases h), (fun _ _ h => by cases h)⟩
    · rcases Cfg.mem_setBar (by simpa using ho'') with h | h
      · exact .inl h
      · exact .inr (h.trans hid)
    · cases e
      simp only [BarGhost.issue] at hs'
      by_cases e2 : b' = b ∧ π.issues o.phase s₁ s' = true
      · rw [ite_eq_left e2] at hs'; cases hs'
        obtain ⟨rfl, e3⟩ := e2
        rw [hbp] at hb'; cases hb'
        obtain ⟨-, c', hc', -⟩ := π.issues_iff.1 e3
        exact π.rights_level (by omega) o.phase hm
      · rw [ite_eq_right e2] at hs'
        have := hlv b' s' π' m hne
          (by rw [BarGhost.view_of hb' hs']; simp [BarSlot.who, BarSlot.entry])
          (by rw [BarProtocol.nextAt_of_lt (by omega)]; exact hm)
        rwa [BarProtocol.nextAt_of_lt (by omega)] at this
    · -- a pending slot of the thread is of a higher level at its next phase
      cases e
      have := hlv b' s' π' (π'.phases + 2 + m) hne
        (by rw [BarGhost.view_of hb' hs']; simp [BarSlot.who, BarSlot.entry])
        (by rw [BarProtocol.nextAt_pend]; exact hm)
      rwa [BarProtocol.nextAt_pend] at this
  · rw [view_setSlot_other (bg := bg.issue b (π.issues o.phase s₁) i (o.phase + 1)) hbp hs₁ rfl
      (fun sg' e => by cases e; rfl) hj, BarGhost.issue_view_other (fun s hx => (hX s hx).2) hj]
  · rw [hviewi]
    refine barsHeld_move (bg := bg)
      (bg' := (bg.issue b (π.issues o.phase s₁) i (o.phase + 1)).setSlot b s₁
        (some (.wait i o.phase))) (k := k)
      (k' := (k.setBar o').upd i { th with status := .blocked (.bar (.phase b o.phase c)) })
      hbmem hbo.nodup (Cfg.setBar_ids _ _)
      (fun b' hb' => barHeld_congr rfl (by rw [hbar, ite_eq_right hb']) fun _ _ => by
        rw [BarGhost.setSlot_slot_ne _ hb', BarGhost.issue_slot_ne _ hb'])
      (fun r hr => ?_) a ⟨a₁, a₂, h12, hA, hB⟩
    rw [barHeld_of hbp ho] at hr
    rw [barHeld_of (bg := (bg.issue b (π.issues o.phase s₁) i (o.phase + 1)).setSlot b s₁
        (some (.wait i o.phase))) hbp (by rw [hbar, ite_eq_left rfl]), hslot, ho']
    rw [sep_rotate] at hr
    exact sep_mono (hok.held_arrive hss hidle hn hkey hpoll (hok.obsGateAt_of_view hgate)) r hr
  · -- what phases carry: the slot's record in transit, every share once the phase completes
    refine hco.arrival (o' := o') hbp ho hok (by rw [hslot]; exact hok') hn ?_ rfl rfl rfl
      (fun b' s' hb' => by rw [BarGhost.setSlot_slot_ne _ hb', BarGhost.issue_slot_ne _ hb'])
      (fun s hs => ?_) hbar (fun s hs => ?_)
    · have := hok'.slot s₁ hss
      rw [BarProtocol.arriveSlots_lt hss, ite_eq_left rfl] at this
      simp only [slotOk] at this; omega
    · have h1 : s ≠ s₁ := by omega
      have h2 : π.issues o.phase s₁ s = false := by
        cases e : π.issues o.phase s₁ s
        · rfl
        · obtain ⟨-, c', hc', -, rfl⟩ := π.issues_iff.1 e
          have := π.rIdx_lt (o.phase + 1) hc'; omega
      simp [BarGhost.setSlot, BarGhost.issue, h1, h2]
    · rw [hslot, BarProtocol.arriveSlots_lt hs]
      by_cases e : s = s₁
      · subst e; exact .inr ⟨fun m => by simp [BarSlot.waitAt], hcar o ho rfl⟩
      · rw [ite_eq_right e]; exact .inl rfl

/-- **An arrival** answered: the member hands in the entries `W` it hands in for the phase to
carry (in transit, out of its view, `CarryOk.handIn`), then as `barGhost_step_arrive_core`. -/
theorem barGhost_step_arrive
    {Inv : Tid → X → Perms X × BarView Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E}
    {Wt : Tid → X → Perms X × BarView Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E}
    {g : Ghost X × BarGhost Blk Loc Cell Info} {k : Cfg σ μ E C R} {i b : Tid} {th : Thr σ μ E C R}
    {key : BKey} {c : C} {kd : DropKind} {tx : Int}
    {tb : Option Nat} {nt ne : Bool} {o o' : Bar}
    (hok : HoldOk g.1 k ∧ BarsOk g.2 k jn) (hco : CarryOk cy g.2 k) (hth : k.get i = some th)
    (hst : th.status = .blocked (.bar (.arrive b key c
      { kd, tx, txBound := tb, needTested := nt, noExcess := ne })))
    (ho : k.bar? b = some o) (harr : o.arrive i { key, tx, txBound := tb, needTested := nt, noExcess := ne } = .ok o')
    {x : X} {os : Orc} {s : σ}
    {h : List E} {a : Res Blk Loc Cell Info}
    (ha : (barRequestAssn cy.carryIn Inv Wt i x (g.1.perms i, g.2.view i)
      (.arrive b key c { kd, tx, txBound := tb, needTested := nt, noExcess := ne }) os s
      h ∗ barsHeld g.2 k) a) :
    ∃ bg' : BarGhost Blk Loc Cell Info,
      HoldOk g.1 ((k.setBar o').upd i { th with status := .blocked (.bar (.phase b o.phase c)) }) ∧
      BarsOk bg' ((k.setBar o').upd i { th with status := .blocked (.bar (.phase b o.phase c)) })
        jn ∧
      (∀ j, j ≠ i → bg'.view j = g.2.view j) ∧
      (Wt i x (g.1.perms i, bg'.view i) (.bar (.phase b o.phase c)) os s h ∗
        barsHeld bg'
          ((k.setBar o').upd i { th with status := .blocked (.bar (.phase b o.phase c)) })) a ∧
      CarryOk cy bg'
        ((k.setBar o').upd i { th with status := .blocked (.bar (.phase b o.phase c)) }) := by
  obtain ⟨g, bg⟩ := g
  dsimp only at hok hco ha ⊢
  have hiw : k.barWait i = none := by rw [Cfg.barWait_of_get hth, hst]; rfl
  obtain ⟨a₁, a₂, h12, ⟨-, s₁, π, n, hv, hss, hn, hkey, hlv, htx, hpoll, hasks, W, hWs, hWc, hWin,
    hA⟩, hB⟩ := ha
  dsimp only at hv hlv htx hA
  obtain ⟨hbp, sg, hsl, hwho, hph⟩ := BarGhost.view_eq_some hv
  have hidle : bg.slot b s₁ = some (.idle i n) := by
    cases sg with
    | idle t m => simp only [BarSlot.who, BarSlot.entry] at hwho hph; subst hwho hph; exact hsl
    | wait t m =>
      simp only [BarSlot.who] at hwho; subst hwho
      have := hok.2.slot_waits b s₁ _ m hsl; rw [hiw] at this; cases this
    | pend t m => simp only [BarSlot.entry] at hph; omega
  obtain ⟨o₀, ho₀, hok₀⟩ := hok.2.object b π hbp
  rw [ho] at ho₀; cases ho₀
  have hn' : n = o.phase := by
    have := hok₀.slot s₁ hss; rw [hidle] at this; exact this.1
  obtain ⟨hbo₁, hB₁, hco₁⟩ := hco.handIn hok.2 hWs hWc (n := n) (s := s₁) fun o₁ ho₁ => by
    rw [ho] at ho₁; cases ho₁; exact ⟨hn', by rw [hidle]; rfl⟩
  have hview₁ := BarGhost.handIn_view (bg := bg) (b := b) (n := n) (s := s₁) hWs
  have hsub : ∀ b' s' y, (bg.view i).without W b' s' = some y → bg.view i b' s' = some y :=
    fun b' s' y h' => by
      unfold BarView.without at h'; split at h'
      · cases h'
      · exact h'
  have hv₁ : (bg.handIn b n s₁ W).view i b s₁ = some (π, n) := by
    rw [hview₁, ite_eq_left rfl]; simp [BarView.without, hWc.1 s₁, hv]
  have hlv₁ : ((bg.handIn b n s₁ W).view i).LevelOk b s₁ (π.level n) := by
    rw [hview₁, ite_eq_left rfl]
    exact fun b' s' π' n' hne h' => hlv b' s' π' n' hne (hsub _ _ _ h')
  have hcar : ∀ o₁, k.bar? b = some o₁ → n = o₁.phase →
      cy.carryIn π n s₁ ((bg.handIn b n s₁ W).carried b n s₁) ∧
        (bg.handIn b n s₁ W).Live b n ((bg.handIn b n s₁ W).carried b n s₁) := fun _ _ _ => by
    have e : (bg.handIn b n s₁ W).carried b n s₁ = W := by simp [BarGhost.handIn]
    rw [e]; exact ⟨hWin, fun b' s' y hy => BarGhost.handIn_transit_some hy⟩
  obtain ⟨bg', h1, h2, h3, h4, h5⟩ := barGhost_step_arrive_core (bg := bg.handIn b n s₁ W)
    ⟨hok.1, hbo₁⟩ hco₁ hth hst ho harr hv₁ hss hn hkey hlv₁ htx hpoll
    (fun hp h0 c hc => by
      obtain ⟨e, hv', hle⟩ := hasks.2.2.2 hp h0 c hc
      exact ⟨e, by rw [hview₁, ite_eq_left rfl]; simp [BarView.without, hWc.1 (π.oIdx c)]; exact hv',
        hle⟩)
    hcar
    (by rw [hview₁, ite_eq_left rfl, hB₁]; exact ⟨a₁, a₂, h12, hA, hB⟩)
  exact ⟨bg', h1, h2, fun j hj => by rw [h3 j hj, hview₁, ite_eq_right hj], h4, h5⟩

/-- **A completion** answered: the thread spends a completion right of the open phase that it
holds, unspent (a right of the next phase is held by an owner waiting at the phase, which makes no
completion): it hands in the right's `give` (the phase rule redistributes when the completion
completes the phase, `BarOk.held_spend`), lowers the pending count by the right's amount, and
resumes at once at its control, its view without the right. Provisional. -/
theorem barGhost_step_spend
    {Inv : Tid → X → Perms X × BarView Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E}
    {Wt : Tid → X → Perms X × BarView Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E}
    {g : Ghost X × BarGhost Blk Loc Cell Info} {k : Cfg σ μ E C R} {i b : Tid} {th : Thr σ μ E C R}
    {key : BKey} {c : C} {kd : DropKind} {tx : Int} {tb : Option Nat} {o o' : Bar}
    (hok : HoldOk g.1 k ∧ BarsOk g.2 k jn) (hco : CarryOk cy g.2 k) (hth : k.get i = some th)
    (hst : th.status =
      .blocked (.bar (.arrive b key c { kd, tx, wait := false, arrives := false, txBound := tb })))
    (ho : k.bar? b = some o)
    (harr : o.arrive i { key, tx, arrives := false, txBound := tb } = .ok o') {x : X}
    {os : Orc} {s : σ} {h : List E} {a : Res Blk Loc Cell Info}
    (ha : (barRequestAssn cy.carryIn Inv Wt i x (g.1.perms i, g.2.view i)
      (.arrive b key c { kd, tx, wait := false, arrives := false, txBound := tb }) os s h ∗
        barsHeld g.2 k) a) :
    ∃ bg' : BarGhost Blk Loc Cell Info,
      HoldOk g.1 ((k.setBar o').upd i { th with status := .run c }) ∧
      BarsOk bg' ((k.setBar o').upd i { th with status := .run c }) jn ∧
      (∀ j, j ≠ i → bg'.view j = g.2.view j) ∧
      (Inv i x (g.1.perms i, bg'.view i) c os s h ∗
        barsHeld bg' ((k.setBar o').upd i { th with status := .run c })) a ∧
      CarryOk cy bg' ((k.setBar o').upd i { th with status := .run c }) := by
  obtain ⟨g, bg⟩ := g
  dsimp only at hok ha hco ⊢
  obtain ⟨hho, hbo⟩ := hok
  have hid : o'.id = b := by rw [Bar.arrive_id harr]; exact Cfg.bar?_id ho
  obtain ⟨a₁, a₂, h12, ⟨-, cr, π, n, hv, hcr, htx, -, hA⟩, hB⟩ := ha
  dsimp only at hv htx hA
  -- what the completion hands in is the right's `give`, on the empty resource if it orders nothing
  replace hA := MProp.sep_mono_l (fun r hr => π.giveIn_give hr) hA
  obtain ⟨hbp, sg, hsl, hwho, hph⟩ := BarGhost.view_eq_some hv
  obtain ⟨o₀, ho₀, hok⟩ := hbo.object b π hbp
  rw [ho] at ho₀; cases ho₀
  -- the right is of the open phase: one of the next phase is held by an owner waiting at the phase
  obtain ⟨c', t, -, ⟨e1, e2, -⟩ | ⟨-, e2, -, e3⟩⟩ :=
    hok.right_entry hsl (π.slots_le_rIdx n cr) (π.rIdx_lt n hcr)
  rotate_left
  · subst e2; simp only [BarSlot.who] at hwho; rw [hwho] at e3
    have := hbo.slot_waits b _ i o.phase e3
    rw [Cfg.barWait_of_get hth, hst] at this; cases this
  subst e2
  simp only [BarSlot.who, BarSlot.entry] at hwho hph; subst hph
  have hright : bg.slot b (π.rIdx o.phase cr) = some (.idle i o.phase) := by rw [hsl, hwho]
  clear e1
  subst htx
  have hgone : i ∉ o.exited := fun hm => hok.gone i hm _ _ (π.rIdx_lt _ hcr) hright rfl
  have ho' : o' = ({ o with tx := o.tx + -(π.down o.phase cr : Int) } : Bar).settle := by
    have hfr : (o.freed = true) = False := by simp [hok.unfreed]
    rw [Bar.arrive_of_not rfl] at harr
    simp only [hfr, hgone, ↓reduceIte] at harr
    split at harr
    · cases harr
    · cases harr; rfl
  have hok' : BarOk π o' (fun s' => if s' = π.rIdx o.phase cr then none else bg.slot b s') := by
    rw [ho']; exact hok.spend hcr hright
  have hget : ∀ u, ((k.setBar o').upd i { th with status := .run c }).get u =
      if u = i then some { th with status := .run c } else k.get u :=
    Cfg.get_upd_status (k := k.setBar _) hth _
  have hbar : ∀ b', ((k.setBar o').upd i { th with status := .run c }).bar? b' =
      if b' = b then some o' else k.bar? b' := fun b' => by
    rw [Cfg.bar?_of_bars (Cfg.upd_bars _ _ _)]; exact Cfg.bar?_setBar_of ho hid b'
  have hbmem : b ∈ k.bars.map Bar.id := List.mem_map.2 ⟨o, Cfg.bar?_mem ho, Cfg.bar?_id ho⟩
  have hviewi := BarGhost.setSlot_view bg hbp (s := π.rIdx o.phase cr) none i
  simp only [Option.bind_none] at hviewi
  refine ⟨bg.setSlot b (π.rIdx o.phase cr) none, hho.upd hth hget rfl rfl, ?_,
    fun j hj => view_setSlot_other hbp hright rfl (fun sg' e => by cases e) hj, ?_, ?_⟩
  · refine hbo.move hth hget rfl hbar (fun o'' ho'' => ?_) (Cfg.setBar_ids _ _) hbp ho hok'
      (fun u hu => .inl (by rw [ho', Bar.settle_exited] at hu; exact hu))
      ⟨_, hright, rfl⟩ (fun sg' e => by cases e)
      (fun b'' n' h => by rw [hst] at h; cases h)
      (fun b'' n' => ⟨(fun h => by cases h), (fun ⟨_, e⟩ => by cases e)⟩)
      (fun n' e => by cases e) (fun n' e => by cases e)
      ⟨(fun _ h => by cases h), (fun _ _ h => by cases h)⟩
    rcases Cfg.mem_setBar (by simpa using ho'') with h | h
    · exact .inl h
    · exact .inr (h.trans hid)
  · rw [hviewi]
    refine barsHeld_move (bg := bg) (bg' := bg.setSlot b (π.rIdx o.phase cr) none) (k := k)
      (k' := (k.setBar o').upd i { th with status := .run c }) hbmem hbo.nodup
      (Cfg.setBar_ids _ _)
      (fun b' hb' => barHeld_congr rfl (by rw [hbar, ite_eq_right hb']) fun _ _ => by
        rw [BarGhost.setSlot_slot_ne _ hb'])
      (fun r hr => ?_) a ⟨a₁, a₂, h12, hA, hB⟩
    rw [barHeld_of hbp ho] at hr
    rw [barHeld_setSlot hbp (by rw [hbar, ite_eq_left rfl]), ho']
    rw [sep_rotate] at hr
    exact sep_mono (hok.held_spend hcr hright) r hr
  · -- what phases carry: no slot moves, every share once the phase completes
    have hph : o.phase < π.phases := Nat.lt_of_not_le fun hle => by
      rw [hok.rights_over hle cr hcr] at hright; cases hright
    have hsl' : (bg.setSlot b (π.rIdx o.phase cr) none).slot b =
        fun s' => if s' = π.rIdx o.phase cr then none else bg.slot b s' :=
      funext fun s' => by simp [BarGhost.setSlot]
    refine hco.arrival (o' := o') hbp ho hok (by rw [hsl']; exact hok') hph
      (by rw [ho']; exact Bar.settle_phase _) rfl rfl rfl
      (fun b' s' hb' => by rw [BarGhost.setSlot_slot_ne _ hb']) (fun s hs => ?_) hbar
      (fun s hs => .inl ?_)
    · have : s ≠ π.rIdx o.phase cr := by have := π.rIdx_lt o.phase hcr; omega
      rw [hsl']; simp [this]
    · have : s ≠ π.rIdx o.phase cr := by have := π.slots_le_rIdx o.phase cr; omega
      rw [hsl']; simp [this]

/-- **A leave** answered: the phase has completed, the barrier holds the leaving slot's `post`,
which the thread takes out with its share of what the phase carried (`barObligation`); its view
gains the share (`BarGhost.takeOut`). -/
theorem barGhost_step_leave
    {Inv : Tid → X → Perms X × BarView Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E}
    {Wt : Tid → X → Perms X × BarView Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E}
    (hob : barObligation cy Inv Wt) {g : Ghost X × BarGhost Blk Loc Cell Info} {k : Cfg σ μ E C R}
    {i b : Tid} {th : Thr σ μ E C R} {n : Nat} {c : C} {o : Bar}
    (hok : HoldOk g.1 k ∧ BarsOk g.2 k jn) (hco : CarryOk cy g.2 k) (hth : k.get i = some th)
    (hst : th.status = .blocked (.bar (.phase b n c))) (ho : k.bar? b = some o) (hn : n < o.phase)
    {x : X} {os : Orc} {s : σ} {h : List E} {a : Res Blk Loc Cell Info}
    (ha : (Wt i x (g.1.perms i, g.2.view i) (.bar (.phase b n c)) os s h ∗ barsHeld g.2 k) a) :
    ∃ bg' : BarGhost Blk Loc Cell Info, HoldOk g.1 (k.unblock i th c) ∧
      BarsOk bg' (k.unblock i th c) jn ∧ (∀ j, j ≠ i → bg'.view j = g.2.view j) ∧
      (Inv i x (g.1.perms i, bg'.view i) c os s h ∗ barsHeld bg' (k.unblock i th c)) a ∧
      CarryOk cy bg' (k.unblock i th c) := by
  obtain ⟨g, bg⟩ := g
  dsimp only at hok ha hco ⊢
  obtain ⟨hho, hbo⟩ := hok
  obtain ⟨s₁, hs⟩ := hbo.waits i b n (by rw [Cfg.barWait_of_get hth, hst]; rfl)
  obtain ⟨π, hbp⟩ := Option.isSome_iff_exists.1 (hbo.slot_protocol b s₁ _ hs)
  obtain ⟨o₀, ho₀, hok⟩ := hbo.object b π hbp
  rw [ho] at ho₀; cases ho₀
  have hss : s₁ < π.slots := hok.wait_lt hs
  have hsk := hok.slot s₁ hss
  rw [hs] at hsk; simp only [slotOk] at hsk
  have hn1 : n + 1 = o.phase := by omega
  have hnp : n < π.phases := hsk.1
  have hget := Cfg.get_unblock k c hth
  have hbars : (k.unblock i th c).bars = k.bars := rfl
  have hbar : ∀ b', (k.unblock i th c).bar? b' = if b' = b then some o else k.bar? b' :=
      fun b' => by
    rw [Cfg.bar?_of_bars hbars]; by_cases h : b' = b
    · subst h; simp [ho]
    · simp [h]
  have hviewi : (bg.setSlot b s₁ (some (.idle i (n + 1)))).view i = bg.view i := by
    rw [BarGhost.setSlot_view bg hbp]
    simp only [Option.bind_some, BarSlot.who, BarSlot.entry, ite_true]
    exact BarView.set_same (by rw [BarGhost.view_of hbp hs]; simp [BarSlot.who, BarSlot.entry])
  have hbmem : b ∈ k.bars.map Bar.id := List.mem_map.2 ⟨o, Cfg.bar?_mem ho, Cfg.bar?_id ho⟩
  have hbo₁ : BarsOk (bg.setSlot b s₁ (some (.idle i (n + 1)))) (k.unblock i th c) jn :=
    hbo.move hth hget rfl hbar (fun o'' ho'' => .inl (by rw [← hbars]; exact ho''))
      (by rw [hbars]) hbp ho (hok.leave hs hn) (fun t ht => .inl ht) ⟨_, hs, rfl⟩
      (fun sg' e => by cases e; rfl)
      (fun b'' n' h => by
        rw [hst] at h; cases h; exact ⟨rfl, hs⟩)
      (fun b'' n' => ⟨(fun h => by cases h), (fun ⟨_, e⟩ => by cases e)⟩)
      (fun n' e => by cases e) (fun n' e => by cases e)
      ⟨(fun _ h => by cases h), (fun _ _ h => by cases h)⟩
  have hco₁ : CarryOk cy (bg.setSlot b s₁ (some (.idle i (n + 1)))) (k.unblock i th c) :=
    hco.leave_move (sl := s₁) hbp ho rfl rfl rfl rfl
      (fun b' s' hb' => by rw [BarGhost.setSlot_slot_ne _ hb'])
      (fun s' hs' => by
        have : s' ≠ s₁ := by omega
        simp [BarGhost.setSlot, this]) hbar
      (fun s' _ hne => by simp [BarGhost.setSlot, hne])
      (fun m => by simp [BarGhost.setSlot, BarSlot.waitAt])
  -- the slot's share of what the phase carried, in transit until now
  have hall := hco.prev b π o n hbp ho hn1 hnp
  have hlive := hall.2 s₁ hss (by rw [hs]; simp [BarSlot.waitAt])
  obtain ⟨hbo₂, hB₂, hco₂, hGv⟩ := hco₁.takeOut (t := i) hbo₁ hbp
    (by rw [hbar, ite_eq_left rfl]) hn1 hnp hss
    (by simp [BarGhost.setSlot, BarSlot.waitAt]) hlive
    (Cfg.has_of_get (by rw [hget, ite_eq_left rfl]))
  have hview₂ := BarGhost.takeOut_view (bg := bg.setSlot b s₁ (some (.idle i (n + 1)))) (t := i)
    hGv
  refine ⟨_, hho.upd hth hget rfl rfl, hbo₂, fun j hj => ?_, ?_, hco₂⟩
  · rw [hview₂, ite_eq_right hj]
    exact view_setSlot_other hbp hs rfl (fun sg' e => by cases e; rfl) hj
  · rw [hview₂, ite_eq_left rfl, hviewi, hB₂]
    refine barsHeld_move (bg := bg) (bg' := bg.setSlot b s₁ (some (.idle i (n + 1)))) (k := k)
      (k' := k.unblock i th c) hbmem hbo.nodup (by rw [hbars])
      (fun b' hb' => barHeld_congr rfl (by rw [hbar, ite_eq_right hb']) fun _ _ => by
        rw [BarGhost.setSlot_slot_ne _ hb'])
      (fun r hr => ?_) a ha
    rw [barHeld_of hbp ho, hok.held_leave hs hn] at hr
    rw [barHeld_setSlot hbp (by rw [hbar, ite_eq_left rfl])]
    rw [← sep_assoc] at hr
    obtain ⟨x', y, hxy, hx, hy⟩ := hr
    exact ⟨x', y, hxy, hob i x (g.perms i, bg.view i) b n c s₁ π _ _ _ x'
      (by
        show bg.view i b s₁ = _
        rw [BarGhost.view_of hbp hs]; simp [BarSlot.who, BarSlot.entry])
      _ _ ((cy.share_spec hnp hall.1).2 s₁ hss) (hco.share_carried hnp hall.1 hss) hx, hy⟩

/-- **A drop** answered (`Bar.drop`): the thread gives up its slot, its only slot of the barrier,
its phases over, at a barrier whose over slots do not move (`BarProtocol.moves`, which the drop's
assertion asks); what the barrier holds does not change. -/
theorem barGhost_step_drop
    {Inv : Tid → X → Perms X × BarView Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E}
    {Wt : Tid → X → Perms X × BarView Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E}
    {g : Ghost X × BarGhost Blk Loc Cell Info} {k : Cfg σ μ E C R} {i b : Tid} {th : Thr σ μ E C R}
    {kd : DropKind} {c : C} {o o' : Bar} (hok : HoldOk g.1 k ∧ BarsOk g.2 k jn)
    (hco : CarryOk cy g.2 k)
    (hth : k.get i = some th) (hst : th.status = .blocked (.bar (.drop b kd c)))
    (ho : k.bar? b = some o) (hdrop : o.drop i = .ok o') {x : X} {os : Orc} {s : σ} {h : List E}
    {a : Res Blk Loc Cell Info}
    (ha : (barRequestAssn cy.carryIn Inv Wt i x (g.1.perms i, g.2.view i) (.drop b kd c) os s h ∗
      barsHeld g.2 k) a) :
    ∃ bg' : BarGhost Blk Loc Cell Info, HoldOk g.1 ((k.setBar o').unblock i th c) ∧
      BarsOk bg' ((k.setBar o').unblock i th c) jn ∧ (∀ j, j ≠ i → bg'.view j = g.2.view j) ∧
      (Inv i x (g.1.perms i, bg'.view i) c os s h ∗
        barsHeld bg' ((k.setBar o').unblock i th c)) a ∧
      CarryOk cy bg' ((k.setBar o').unblock i th c) := by
  obtain ⟨g, bg⟩ := g
  dsimp only at hok ha hco ⊢
  obtain ⟨hho, hbo⟩ := hok
  have hiw : k.barWait i = none := by rw [Cfg.barWait_of_get hth, hst]; rfl
  obtain ⟨a₁, a₂, h12, ⟨s₁, π, hv, hmv, honly, hA⟩, hB⟩ := ha
  dsimp only at hv honly hA
  obtain ⟨hbp, sg, hsl, hwho, hph⟩ := BarGhost.view_eq_some hv
  have hidle : bg.slot b s₁ = some (.idle i π.phases) := by
    cases sg with
    | idle t m => simp only [BarSlot.who, BarSlot.entry] at hwho hph; subst hwho hph; exact hsl
    | wait t m =>
      simp only [BarSlot.who] at hwho; subst hwho
      have := hbo.slot_waits b s₁ _ m hsl; rw [hiw] at this; cases this
    | pend t m => simp only [BarSlot.entry] at hph; omega
  obtain ⟨o₀, ho₀, hok⟩ := hbo.object b π hbp
  rw [ho] at ho₀; cases ho₀
  have hph' : o.phase = π.phases := by
    have := hok.slot s₁ (hok.last_lt hidle); rw [hidle] at this; exact this.1.symm
  rw [← hph'] at hidle
  have hothers : ∀ s' sg', s' ≠ s₁ → bg.slot b s' = some sg' → sg'.who ≠ i :=
      fun s' sg' hne hs' e => by
    have := honly s' hne; rw [BarGhost.view_of hbp hs'] at this; simp [e] at this
  have ho' := Bar.drop_ok hdrop (by simp [hok.arrived_nil (Nat.le_of_eq hph'.symm)])
  subst ho'
  have hid : ({ o with exited := o.exited ++ [i] } : Bar).settle.id = b := by
    rw [Bar.settle_id]; show o.id = b; exact Cfg.bar?_id ho
  have hget : ∀ t,
      ((k.setBar ({ o with exited := o.exited ++ [i] } : Bar).settle).unblock i th c).get t =
      if t = i then some { th with status := .run c } else k.get t :=
    Cfg.get_upd_status (k := k.setBar _) hth _
  have hbar : ∀ b', ((k.setBar ({ o with exited := o.exited ++ [i] } : Bar).settle).unblock i th
      c).bar? b' = if b' = b then some ({ o with exited := o.exited ++ [i] } : Bar).settle
      else k.bar? b' := fun b' => by
    have e : ((k.setBar ({ o with exited := o.exited ++ [i] } : Bar).settle).unblock i th c).bar? b'
        = (k.setBar ({ o with exited := o.exited ++ [i] } : Bar).settle).bar? b' :=
      Cfg.bar?_of_bars rfl b'
    rw [e]; exact Cfg.bar?_setBar_of ho hid b'
  have hbmem : b ∈ k.bars.map Bar.id := List.mem_map.2 ⟨o, Cfg.bar?_mem ho, Cfg.bar?_id ho⟩
  have hviewi := BarGhost.setSlot_view bg hbp (s := s₁) none i
  simp only [Option.bind_none] at hviewi
  refine ⟨bg.setSlot b s₁ none, hho.upd hth hget rfl rfl, ?_,
    fun j hj => view_setSlot_other hbp hidle rfl (fun sg' e => by cases e) hj, ?_, ?_⟩
  · refine hbo.move hth hget rfl hbar (fun o'' ho'' => ?_) (Cfg.setBar_ids _ _) hbp ho
      (hok.drop hidle hph' hothers hmv) (fun t ht => ?_) ⟨_, hidle, rfl⟩ (fun sg' e => by cases e)
      (fun b'' n' h => by rw [hst] at h; cases h)
      (fun b'' n' => ⟨(fun h => by cases h), (fun ⟨_, e⟩ => by cases e)⟩)
      (fun n' e => by cases e) (fun n' e => by cases e)
      ⟨(fun _ h => by cases h), (fun _ _ h => by cases h)⟩
    · rcases Cfg.mem_setBar (show o'' ∈ (k.setBar _).bars from ho'') with h | h
      · exact .inl h
      · exact .inr (h.trans hid)
    · have : t ∈ o.exited ++ [i] := by unfold Bar.settle at ht; split at ht <;> exact ht
      rcases List.mem_append.1 this with h | h
      · exact .inl h
      · exact .inr (List.mem_singleton.1 h)
  · rw [hviewi]
    refine barsHeld_move (bg := bg) (bg' := bg.setSlot b s₁ none) (k := k)
      (k' := (k.setBar ({ o with exited := o.exited ++ [i] } : Bar).settle).unblock i th c) hbmem
      hbo.nodup (Cfg.setBar_ids _ _)
      (fun b' hb' => barHeld_congr rfl (by rw [hbar, ite_eq_right hb']) fun _ _ => by
        rw [BarGhost.setSlot_slot_ne _ hb'])
      (fun r hr => ?_) a ⟨a₁, a₂, h12, hA, hB⟩
    rw [barHeld_setSlot hbp (by rw [hbar, ite_eq_left rfl]), hok.held_drop hidle hph',
        ← barHeld_of hbp ho]
    exact hr
  · -- what phases carry: the phases are over, nothing moves
    have hss : s₁ < π.slots := hok.last_lt (by rw [← hph']; exact hidle)
    exact hco.drop_move hbp ho hok (Nat.le_of_eq hph'.symm)
      (Bar.phase_le_settle ({ o with exited := o.exited ++ [i] } : Bar)) rfl rfl rfl
      (fun b' s' hb' => by rw [BarGhost.setSlot_slot_ne _ hb'])
      (fun s' hs' => by
        have : s' ≠ s₁ := by omega
        simp [BarGhost.setSlot, this]) hbar
      (fun s' _ => by
        by_cases e : s' = s₁
        · subst e; exact .inr (by simp [BarGhost.setSlot])
        · exact .inl (by simp [BarGhost.setSlot, e]))

/-- **A free of barrier `b`** by thread `i`, which waits for no phase and holds every slot of `b`
there is, keeps the agreement once the ghost state drops `b` (`BarGhost.free`): the other barriers
and their slots stay, `b`'s object stays, marked freed, and `i` resumes running. Provisional. -/
theorem BarsOk.free {bg : BarGhost Blk Loc Cell Info} {k : Cfg σ μ E C R} (h : BarsOk bg k jn)
    {i b : Tid} {th : Thr σ μ E C R} {o : Bar} (c : C) (hth : k.get i = some th)
    (hiw : th.status.barWait = none) (ho : k.bar? b = some o)
    (hmine : ∀ s sg, bg.slot b s = some sg → sg.who = i) :
    BarsOk (bg.free b) ((k.setBar { o with freed := true }).unblock i th c) jn := by
  have hid : ({ o with freed := true } : Bar).id = b := by show o.id = b; exact Cfg.bar?_id ho
  have hget : ∀ t, ((k.setBar { o with freed := true }).unblock i th c).get t =
      if t = i then some { th with status := .run c } else k.get t :=
    Cfg.get_upd_status (k := k.setBar _) hth _
  obtain ⟨hhas, hkid, hbw⟩ := Cfg.upd_facts hget
  have hkids : ∀ t, ((k.setBar { o with freed := true }).unblock i th c).kidsOf t = k.kidsOf t :=
    fun t => by rw [hkid]; split <;> simp_all [Cfg.kidsOf]
  have hbar : ∀ b', ((k.setBar { o with freed := true }).unblock i th c).bar? b' =
      if b' = b then some { o with freed := true } else k.bar? b' := fun b' => by
    rw [Cfg.bar?_of_bars rfl b']; exact Cfg.bar?_setBar_of ho hid b'
  have hiw' : k.barWait i = none := by rw [Cfg.barWait_of_get hth, hiw]
  have hbw' : ∀ t, ((k.setBar { o with freed := true }).unblock i th c).barWait t =
      if t = i then none else k.barWait t := fun t => by rw [hbw]; rfl
  have hsl : ∀ b' s sg, (bg.free b).slot b' s = some sg → b' ≠ b ∧ bg.slot b' s = some sg :=
      fun b' s sg h' => by
    by_cases e : b' = b
    · subst e; simp [BarGhost.free] at h'
    · exact ⟨e, by simpa [BarGhost.free, e] using h'⟩
  have hpr : ∀ b' π, (bg.free b).protocol b' = some π → b' ≠ b ∧ bg.protocol b' = some π :=
      fun b' π h' => by
    by_cases e : b' = b
    · subst e; simp [BarGhost.free] at h'
    · exact ⟨e, by simpa [BarGhost.free, e] using h'⟩
  have hsl' : ∀ b' s, b' ≠ b → (bg.free b).slot b' s = bg.slot b' s := fun b' s e => by
    simp [BarGhost.free, e]
  have hpr' : ∀ b', b' ≠ b → (bg.free b).protocol b' = bg.protocol b' := fun b' e => by
    simp [BarGhost.free, e]
  -- a waiting slot is not `i`'s, nor of `b`
  have hwne : ∀ b' s t n, bg.slot b' s = some (.wait t n) → t ≠ i := fun b' s t n h' e => by
    subst e; have := h.slot_waits b' s t n h'; rw [hiw'] at this; cases this
  refine ⟨fun b' π hp => ?_, fun b' s sg hs => ?_, ?_, fun o' ho' => ?_,
    fun b' s sg hs => hhas _ (h.has b' s sg (hsl b' s sg hs).2), fun b' o' ho' t ht => ?_,
    fun t b' n hw => ?_, fun b' s t n hs => ?_, fun b₁ s₁ t n b₂ s₂ n' h1 h2 => ?_,
    fun b₁ s₁ t n π b₂ s₂ n' π' h1 h2 h3 h4 hn => ?_, fun b' s t n π hp hs hn => ?_,
    fun b' s t n π hp hs hn => ?_, fun b₁ s₁ t n π b₂ s₂ n' π' h1 h2 h3 h4 hn => ?_⟩
  · obtain ⟨hne, hp⟩ := hpr b' π hp
    obtain ⟨o₀, ho₀, hok⟩ := h.object b' π hp
    refine ⟨o₀, by rw [hbar, ite_eq_right hne]; exact ho₀, ?_⟩
    have e : (bg.free b).slot b' = bg.slot b' := funext fun s => hsl' b' s hne
    rw [e]; exact hok
  · obtain ⟨hne, hs⟩ := hsl b' s sg hs
    rw [hpr' b' hne]; exact h.slot_protocol b' s sg hs
  · show ((k.setBar _).bars.map Bar.id).Nodup; rw [Cfg.setBar_ids]; exact h.nodup
  · rcases Cfg.mem_setBar (show o' ∈ (k.setBar _).bars from ho') with h' | h'
    · obtain ⟨t, j, hj, e⟩ := h.made o' h'; exact ⟨t, j, by rw [hkids]; exact hj, e⟩
    · obtain ⟨t, j, hj, e⟩ := h.made o (Cfg.bar?_mem ho)
      exact ⟨t, j, by rw [hkids]; exact hj, by rw [h']; exact e⟩
  · rw [hbar] at ho'
    by_cases e : b' = b
    · rw [ite_eq_left e] at ho'; cases ho'; exact hhas _ (h.exited_exist b o ho t ht)
    · rw [ite_eq_right e] at ho'; exact hhas _ (h.exited_exist b' o' ho' t ht)
  · rw [hbw'] at hw
    by_cases e : t = i
    · rw [ite_eq_left e] at hw; cases hw
    · rw [ite_eq_right e] at hw
      obtain ⟨s, hs⟩ := h.waits t b' n hw
      have hne : b' ≠ b := fun e' => by subst e'; exact e (hmine _ _ hs)
      exact ⟨s, by rw [hsl' b' s hne]; exact hs⟩
  · obtain ⟨-, hs⟩ := hsl b' s _ hs
    rw [hbw', ite_eq_right (hwne b' s t n hs)]; exact h.slot_waits b' s t n hs
  · exact h.one b₁ s₁ t n b₂ s₂ n' (hsl _ _ _ h1).2 (hsl _ _ _ h2).2
  · exact h.level b₁ s₁ t n π b₂ s₂ n' π' (hsl _ _ _ h1).2 (hpr _ _ h2).2 (hsl _ _ _ h3).2
      (hpr _ _ h4).2 hn
  · obtain ⟨th₀, h₀, hd, hj⟩ := h.active b' s t n π (hpr _ _ hp).2 (hsl _ _ _ hs).2 hn
    by_cases e : t = i
    · subst e; exact ⟨_, by rw [hget, ite_eq_left rfl], by simp, by simp⟩
    · exact ⟨th₀, by rw [hget, ite_eq_right e]; exact h₀, hd, hj⟩
  · obtain ⟨th₀, h₀, hd, hj⟩ := h.active_pend b' s t n π (hpr _ _ hp).2 (hsl _ _ _ hs).2 hn
    by_cases e : t = i
    · subst e; exact ⟨_, by rw [hget, ite_eq_left rfl], by simp, by simp⟩
    · exact ⟨th₀, by rw [hget, ite_eq_right e]; exact h₀, hd, hj⟩
  · exact h.level_pend b₁ s₁ t n π b₂ s₂ n' π' (hsl _ _ _ h1).2 (hpr _ _ h2).2 (hsl _ _ _ h3).2
      (hpr _ _ h4).2 hn

/-- **A free of barrier `b`** answered: the thread holds every entry of `b` there is, its phases
over (`BarView.HoldsAll`), so that no other thread holds or waits on `b`, nothing of `b` is in
transit and the barrier holds nothing; the ghost state drops `b` (`BarGhost.free`), and the thread
resumes without its entries (`BarView.clear`). Provisional. -/
theorem barGhost_step_free
    {Inv : Tid → X → Perms X × BarView Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E}
    {Wt : Tid → X → Perms X × BarView Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E}
    {g : Ghost X × BarGhost Blk Loc Cell Info} {k : Cfg σ μ E C R} {i b : Tid} {th : Thr σ μ E C R}
    {c : C} {o : Bar} (hok : HoldOk g.1 k ∧ BarsOk g.2 k jn) (hco : CarryOk cy g.2 k)
    (hth : k.get i = some th) (hst : th.status = .blocked (.bar (.free b c)))
    (ho : k.bar? b = some o) {x : X} {os : Orc} {s : σ} {h : List E}
    {a : Res Blk Loc Cell Info}
    (ha : (barRequestAssn cy.carryIn Inv Wt i x (g.1.perms i, g.2.view i) (.free b c) os s h ∗
      barsHeld g.2 k) a) :
    ∃ bg' : BarGhost Blk Loc Cell Info,
      HoldOk g.1 ((k.setBar { o with freed := true }).unblock i th c) ∧
      BarsOk bg' ((k.setBar { o with freed := true }).unblock i th c) jn ∧
      (∀ j, j ≠ i → bg'.view j = g.2.view j) ∧
      (Inv i x (g.1.perms i, bg'.view i) c os s h ∗
        barsHeld bg' ((k.setBar { o with freed := true }).unblock i th c)) a ∧
      CarryOk cy bg' ((k.setBar { o with freed := true }).unblock i th c) := by
  obtain ⟨g, bg⟩ := g
  dsimp only at hok ha hco ⊢
  obtain ⟨hho, hbo⟩ := hok
  have hiw : k.barWait i = none := by rw [Cfg.barWait_of_get hth, hst]; rfl
  obtain ⟨a₁, a₂, h12, ⟨⟨π, hpos, hmem, hobs⟩, hA⟩, hB⟩ := ha
  dsimp only at hmem hobs hA
  obtain ⟨hbp, -⟩ := BarGhost.view_eq_some (hmem 0 hpos)
  obtain ⟨o₀, ho₀, hok⟩ := hbo.object b π hbp
  rw [ho] at ho₀; cases ho₀
  -- each member slot is the thread's, idle at the end of the phases
  have hidle : ∀ s, s < π.slots → bg.slot b s = some (.idle i π.phases) := fun s hs => by
    obtain ⟨-, sg, hsl, hwho, he⟩ := BarGhost.view_eq_some (hmem s hs)
    cases sg with
    | idle t m => simp only [BarSlot.who, BarSlot.entry] at hwho he; subst hwho he; exact hsl
    | wait t m =>
      simp only [BarSlot.who] at hwho; subst hwho
      have := hbo.slot_waits b s _ m hsl; rw [hiw] at this; cases this
    | pend t m => simp only [BarSlot.entry] at he; omega
  have hph : o.phase = π.phases := by
    have := hok.slot 0 hpos; rw [hidle 0 hpos] at this; exact this.1.symm
  -- an observer right's entry, past the banks
  have hoIdx : ∀ s, π.slots + 2 * π.rights ≤ s → s < π.slots + 2 * π.rights + π.observers →
      ∃ sg, bg.slot b s = some sg ∧ sg.who = i := fun s h1 h2 => by
    have e : s = π.oIdx (s - (π.slots + 2 * π.rights)) := by unfold BarProtocol.oIdx; omega
    have hv := hobs (s - (π.slots + 2 * π.rights)) (by omega)
    rw [← e] at hv
    obtain ⟨-, sg, hsl, hwho, -⟩ := BarGhost.view_eq_some hv
    exact ⟨sg, hsl, hwho⟩
  -- every entry of `b` there is is the thread's
  have hmine : ∀ s sg, bg.slot b s = some sg → sg.who = i := fun s sg hs => by
    rcases Nat.lt_or_ge s π.slots with h1 | h1
    · rw [hidle s h1] at hs; cases hs; rfl
    rcases Nat.lt_or_ge s (π.slots + 2 * π.rights) with h2 | h2
    · obtain ⟨c', hc', e | e⟩ := π.rIdx_cases o.phase h1 h2 <;>
        rw [e, hok.rights_none (by omega) _ hc'] at hs <;> cases hs
    rcases Nat.lt_or_ge s (π.slots + 2 * π.rights + π.observers) with h3 | h3
    · obtain ⟨sg', hsl, hwho⟩ := hoIdx s h2 h3
      rw [hsl] at hs; cases hs; exact hwho
    · rw [hok.out s h3] at hs; cases hs
  -- nothing of `b` is in transit: the thread holds its observer rights
  have htr : ∀ s, bg.transit b s = none := fun s => by
    cases e : bg.transit b s with
    | none => rfl
    | some p =>
      obtain ⟨b₀, n₀⟩ := p
      obtain ⟨hnone, π', hp', h1, h2⟩ := hco.transit b s b₀ n₀ e
      rw [hbp] at hp'; cases hp'
      obtain ⟨sg', hsl, -⟩ := hoIdx s h1 h2
      rw [hsl] at hnone; cases hnone
  have hget : ∀ t, ((k.setBar { o with freed := true }).unblock i th c).get t =
      if t = i then some { th with status := .run c } else k.get t :=
    Cfg.get_upd_status (k := k.setBar _) hth _
  have hid : ({ o with freed := true } : Bar).id = b := by show o.id = b; exact Cfg.bar?_id ho
  have hbar : ∀ b', ((k.setBar { o with freed := true }).unblock i th c).bar? b' =
      if b' = b then some { o with freed := true } else k.bar? b' := fun b' => by
    rw [Cfg.bar?_of_bars rfl b']; exact Cfg.bar?_setBar_of ho hid b'
  have hbmem : b ∈ k.bars.map Bar.id := List.mem_map.2 ⟨o, Cfg.bar?_mem ho, Cfg.bar?_id ho⟩
  refine ⟨bg.free b, hho.upd hth hget rfl rfl,
    hbo.free c hth (by rw [hst]; rfl) ho hmine, fun j hj => ?_, ?_,
    hco.free htr (fun b' hb' => by rw [hbar, ite_eq_right hb']) (by rw [hbar, ite_eq_left rfl]; rfl)⟩
  · rw [BarGhost.free_view]
    refine BarView.clear_of fun s => ?_
    cases e : bg.slot b s with
    | none => exact BarGhost.view_none e
    | some sg => rw [BarGhost.view_of hbp e, ite_eq_right (by rw [hmine s sg e]; exact Ne.symm hj)]
  · rw [BarGhost.free_view]
    refine barsHeld_move (bg := bg) (bg' := bg.free b) (k := k)
      (k' := (k.setBar { o with freed := true }).unblock i th c) hbmem hbo.nodup
      (Cfg.setBar_ids _ _)
      (fun b' hb' => barHeld_congr (by simp [BarGhost.free, hb']) (by rw [hbar, ite_eq_right hb'])
        fun _ _ => by
          rw [show (bg.free b).slot b' = bg.slot b' from
            funext fun s' => by simp [BarGhost.free, hb']])
      (fun r hr => ?_) a ⟨a₁, a₂, h12, hA, hB⟩
    have e1 : barHeld (bg.free b) ((k.setBar { o with freed := true }).unblock i th c) b =
        emp := by
      unfold barHeld; simp [BarGhost.free]
    have e2 : barHeld bg k b = emp := by
      rw [barHeld_of hbp ho]
      exact holds_over (by omega) fun s hs => .inr ⟨i, π.phases, hidle s hs⟩
    rw [e1]; rw [e2] at hr; exact hr

/-- **An arrival that does not wait** answered, before the phases are over: the member hands in
its slot's `hand` (the phase rule redistributes when the arrival completes the phase,
`BarOk.arrive_pend`), raises the pending count by its slot's amount, and resumes at once at its
control, its slot pending at the phase (its entry past every phase, `BarSlot.entry`), the rights of
the next phase it owns lent to it. Provisional. -/
theorem barGhost_step_arrive_pend_core
    {Inv : Tid → X → Perms X × BarView Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E}
    {g : Ghost X} {bg : BarGhost Blk Loc Cell Info} {k : Cfg σ μ E C R} {i b : Tid}
    {th : Thr σ μ E C R} {key : BKey} {c : C} {kd : DropKind} {tx : Int}
    {nc : Bool} {tb : Option Nat} {nt ne : Bool} {o o' : Bar}
    (hok : HoldOk g k ∧ BarsOk bg k jn) (hco : CarryOk cy bg k) (hth : k.get i = some th)
    (hst : th.status = .blocked (.bar (.arrive b key c
      { kd, tx, wait := false, noComplete := nc, txBound := tb, needTested := nt, noExcess := ne })))
    (ho : k.bar? b = some o) (harr : o.arrive i
      { key, tx, noComplete := nc, txBound := tb, needTested := nt, noExcess := ne } = .ok o') {x : X} {os : Orc} {s : σ}
    {h : List E} {a : Res Blk Loc Cell Info} {s₁ : Nat} {π : BarProtocol Blk Loc Cell Info}
    {n : Nat} (hv : bg.view i b s₁ = some (π, n)) (hss : s₁ < π.slots) (hn : n < π.phases)
    (hkey : π.strict = true → key = π.key n) (htx : tx = (π.up n s₁ : Int))
    (hgate : π.ObsGate (bg.view i) b n)
    (hcar : ∀ o₁, k.bar? b = some o₁ → n = o₁.phase →
      cy.carryIn π n s₁ (bg.carried b n s₁) ∧ bg.Live b n (bg.carried b n s₁))
    (ha : ((π.handIn kd n s₁ ∗
      Inv i x (g.perms i, (bg.view i).set b s₁ (some (π, π.phases + 2 + n))) c os s h) ∗
      barsHeld bg k) a) :
    ∃ bg' : BarGhost Blk Loc Cell Info,
      HoldOk g ((k.setBar o').upd i { th with status := .run c }) ∧
      BarsOk bg' ((k.setBar o').upd i { th with status := .run c }) jn ∧
      (∀ j, j ≠ i → bg'.view j = bg.view j) ∧
      (Inv i x (g.perms i, bg'.view i) c os s h ∗
        barsHeld bg' ((k.setBar o').upd i { th with status := .run c })) a ∧
      CarryOk cy bg' ((k.setBar o').upd i { th with status := .run c }) := by
  obtain ⟨hho, hbo⟩ := hok
  have hiw : k.barWait i = none := by rw [Cfg.barWait_of_get hth, hst]; rfl
  have hid : o'.id = b := by rw [Bar.arrive_id harr]; exact Cfg.bar?_id ho
  obtain ⟨a₁, a₂, h12, hA, hB⟩ := ha
  -- what the arrival hands in is the protocol's `hand`, on the empty resource if it orders nothing
  replace hA := MProp.sep_mono_l (fun r hr => π.handIn_hand hr) hA
  obtain ⟨hbp, sg, hsl, hwho, hph⟩ := BarGhost.view_eq_some hv
  have hidle : bg.slot b s₁ = some (.idle i n) := by
    cases sg with
    | idle t m => simp only [BarSlot.who, BarSlot.entry] at hwho hph; subst hwho hph; exact hsl
    | wait t m =>
      simp only [BarSlot.who] at hwho; subst hwho
      have := hbo.slot_waits b s₁ _ m hsl; rw [hiw] at this; cases this
    | pend t m => simp only [BarSlot.entry] at hph; omega
  obtain ⟨o₀, ho₀, hok⟩ := hbo.object b π hbp
  rw [ho] at ho₀; cases ho₀
  have hn' : n = o.phase := by
    have := hok.slot s₁ hss; rw [hidle] at this; exact this.1
  subst hn' htx
  have ho' : o' = ({ o with
      arrived := o.arrived ++ [(i, ({ key, tx := (π.up o.phase s₁ : Int), noComplete := nc,
                                          txBound := tb, needTested := nt, noExcess := ne } : BarArr))],
      tx := o.tx + π.up o.phase s₁ } : Bar).settle := by
    rw [Bar.arrive_ok' harr, Bar.record_of_arrives o i rfl rfl]
  obtain ⟨hok', hheld⟩ := hok.arrive_pend
    (a := { key, tx := (π.up o.phase s₁ : Int), noComplete := nc, txBound := tb,
            needTested := nt, noExcess := ne }) hss hidle hn hkey (hok.obsGateAt_of_view hgate)
  rw [← ho'] at hok' hheld
  have hget : ∀ u, ((k.setBar o').upd i { th with status := .run c }).get u =
      if u = i then some { th with status := .run c } else k.get u :=
    Cfg.get_upd_status (k := k.setBar _) hth _
  have hbar : ∀ b', ((k.setBar o').upd i { th with status := .run c }).bar? b' =
      if b' = b then some o' else k.bar? b' := fun b' => by
    rw [Cfg.bar?_of_bars (Cfg.upd_bars _ _ _)]; exact Cfg.bar?_setBar_of ho hid b'
  have hbmem : b ∈ k.bars.map Bar.id := List.mem_map.2 ⟨o, Cfg.bar?_mem ho, Cfg.bar?_id ho⟩
  have hviewi := BarGhost.setSlot_view bg hbp (s := s₁) (some (.pend i o.phase)) i
  simp only [Option.bind_some, BarSlot.who, BarSlot.entry, ite_true] at hviewi
  refine ⟨bg.setSlot b s₁ (some (.pend i o.phase)), hho.upd hth hget rfl rfl, ?_,
    fun j hj => view_setSlot_other hbp hidle rfl (fun sg' e => by cases e; rfl) hj, ?_, ?_⟩
  · refine hbo.move hth hget rfl hbar (fun o'' ho'' => ?_) (Cfg.setBar_ids _ _) hbp ho hok'
      (fun t ht => .inl (by rw [ho', Bar.settle_exited] at ht; exact ht))
      ⟨_, hidle, rfl⟩ (fun sg' e => by cases e; rfl)
      (fun b'' n' h => by rw [hst] at h; cases h)
      (fun b'' n' => ⟨(fun h => by cases h), (fun ⟨_, e⟩ => by cases e)⟩)
      (fun n' e => by cases e) (fun n' e => by cases e)
      ⟨(fun _ h => by cases h), (fun _ _ h => by cases h)⟩
    rcases Cfg.mem_setBar (by simpa using ho'') with h | h
    · exact .inl h
    · exact .inr (h.trans hid)
  · rw [hviewi]
    refine barsHeld_move (bg := bg) (bg' := bg.setSlot b s₁ (some (.pend i o.phase))) (k := k)
      (k' := (k.setBar o').upd i { th with status := .run c }) hbmem hbo.nodup
      (Cfg.setBar_ids _ _)
      (fun b' hb' => barHeld_congr rfl (by rw [hbar, ite_eq_right hb']) fun _ _ => by
        rw [BarGhost.setSlot_slot_ne _ hb'])
      (fun r hr => ?_) a ⟨a₁, a₂, h12, hA, hB⟩
    rw [barHeld_of hbp ho] at hr
    rw [barHeld_setSlot hbp (by rw [hbar, ite_eq_left rfl])]
    rw [sep_rotate] at hr
    exact sep_mono hheld r hr
  · -- what phases carry: the slot's record in transit, every share once the phase completes
    refine hco.arrival (o' := o') hbp ho hok
      (by
        have e : (bg.setSlot b s₁ (some (.pend i o.phase))).slot b =
            fun s' => if s' = s₁ then some (.pend i o.phase) else bg.slot b s' :=
          funext fun s' => by simp [BarGhost.setSlot]
        rw [e]; exact hok') hn ?_ rfl rfl rfl
      (fun b' s' hb' => by rw [BarGhost.setSlot_slot_ne _ hb'])
      (fun s' hs' => by
        have : s' ≠ s₁ := by omega
        simp [BarGhost.setSlot, this]) hbar (fun s' hs' => ?_)
    · have := hok'.slot s₁ hss
      simp only [ite_true, slotOk] at this; omega
    · by_cases e : s' = s₁
      · subst e; exact .inr ⟨fun m => by simp [BarGhost.setSlot, BarSlot.waitAt], hcar o ho rfl⟩
      · exact .inl (by simp [BarGhost.setSlot, e])

/-- **An arrival that does not wait** answered: the member hands in the entries `W` it hands in
for the phase to carry (in transit, out of its view, `CarryOk.handIn`), then as
`barGhost_step_arrive_pend_core`. Provisional. -/
theorem barGhost_step_arrive_pend
    {Inv : Tid → X → Perms X × BarView Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E}
    {Wt : Tid → X → Perms X × BarView Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E}
    {g : Ghost X × BarGhost Blk Loc Cell Info} {k : Cfg σ μ E C R} {i b : Tid} {th : Thr σ μ E C R}
    {key : BKey} {c : C} {kd : DropKind} {tx : Int}
    {nc : Bool} {tb : Option Nat} {nt ne : Bool} {o o' : Bar}
    (hok : HoldOk g.1 k ∧ BarsOk g.2 k jn) (hco : CarryOk cy g.2 k) (hth : k.get i = some th)
    (hst : th.status = .blocked (.bar (.arrive b key c
      { kd, tx, wait := false, noComplete := nc, txBound := tb, needTested := nt, noExcess := ne })))
    (ho : k.bar? b = some o) (harr : o.arrive i
      { key, tx, noComplete := nc, txBound := tb, needTested := nt, noExcess := ne } = .ok o') {x : X} {os : Orc} {s : σ}
    {h : List E} {a : Res Blk Loc Cell Info}
    (ha : (barRequestAssn cy.carryIn Inv Wt i x (g.1.perms i, g.2.view i)
      (.arrive b key c
      { kd, tx, wait := false, noComplete := nc, txBound := tb, needTested := nt, noExcess := ne }) os s h ∗ barsHeld g.2 k) a) :
    ∃ bg' : BarGhost Blk Loc Cell Info,
      HoldOk g.1 ((k.setBar o').upd i { th with status := .run c }) ∧
      BarsOk bg' ((k.setBar o').upd i { th with status := .run c }) jn ∧
      (∀ j, j ≠ i → bg'.view j = g.2.view j) ∧
      (Inv i x (g.1.perms i, bg'.view i) c os s h ∗
        barsHeld bg' ((k.setBar o').upd i { th with status := .run c })) a ∧
      CarryOk cy bg' ((k.setBar o').upd i { th with status := .run c }) := by
  obtain ⟨g, bg⟩ := g
  dsimp only at hok hco ha ⊢
  have hiw : k.barWait i = none := by rw [Cfg.barWait_of_get hth, hst]; rfl
  obtain ⟨a₁, a₂, h12, ⟨-, s₁, π, n, hv, hss, hn, hkey, htx, hasks, W, hWs, hWc, hWin, hA⟩, hB⟩ := ha
  dsimp only at hv htx hA
  obtain ⟨hbp, sg, hsl, hwho, hph⟩ := BarGhost.view_eq_some hv
  have hidle : bg.slot b s₁ = some (.idle i n) := by
    cases sg with
    | idle t m => simp only [BarSlot.who, BarSlot.entry] at hwho hph; subst hwho hph; exact hsl
    | wait t m =>
      simp only [BarSlot.who] at hwho; subst hwho
      have := hok.2.slot_waits b s₁ _ m hsl; rw [hiw] at this; cases this
    | pend t m => simp only [BarSlot.entry] at hph; omega
  obtain ⟨o₀, ho₀, hok₀⟩ := hok.2.object b π hbp
  rw [ho] at ho₀; cases ho₀
  have hn' : n = o.phase := by
    have := hok₀.slot s₁ hss; rw [hidle] at this; exact this.1
  obtain ⟨hbo₁, hB₁, hco₁⟩ := hco.handIn hok.2 hWs hWc (n := n) (s := s₁) fun o₁ ho₁ => by
    rw [ho] at ho₁; cases ho₁; exact ⟨hn', by rw [hidle]; rfl⟩
  have hview₁ := BarGhost.handIn_view (bg := bg) (b := b) (n := n) (s := s₁) hWs
  have hv₁ : (bg.handIn b n s₁ W).view i b s₁ = some (π, n) := by
    rw [hview₁, ite_eq_left rfl]; simp [BarView.without, hWc.1 s₁, hv]
  have hcar : ∀ o₁, k.bar? b = some o₁ → n = o₁.phase →
      cy.carryIn π n s₁ ((bg.handIn b n s₁ W).carried b n s₁) ∧
        (bg.handIn b n s₁ W).Live b n ((bg.handIn b n s₁ W).carried b n s₁) := fun _ _ _ => by
    have e : (bg.handIn b n s₁ W).carried b n s₁ = W := by simp [BarGhost.handIn]
    rw [e]; exact ⟨hWin, fun b' s' y hy => BarGhost.handIn_transit_some hy⟩
  obtain ⟨bg', h1, h2, h3, h4, h5⟩ := barGhost_step_arrive_pend_core
    (bg := bg.handIn b n s₁ W) ⟨hok.1, hbo₁⟩ hco₁ hth hst ho harr hv₁ hss hn hkey htx
    (fun hp h0 c hc => by
      obtain ⟨e, hv', hle⟩ := hasks.2.2.2 hp h0 c hc
      exact ⟨e, by rw [hview₁, ite_eq_left rfl]; simp [BarView.without, hWc.1 (π.oIdx c)]; exact hv',
        hle⟩)
    hcar
    (by rw [hview₁, ite_eq_left rfl, hB₁]; exact ⟨a₁, a₂, h12, hA, hB⟩)
  exact ⟨bg', h1, h2, fun j hj => by rw [h3 j hj, hview₁, ite_eq_right hj], h4, h5⟩


/-- **A test that changes no ghost state** (a member's false answer, or an observer's test): the
thread resumes at control `c`, the barriers' agreement and what they hold as they were. -/
private theorem barGhost_test_same {g : Ghost X} {bg : BarGhost Blk Loc Cell Info}
    {k : Cfg σ μ E C R} {i b : Tid} {th : Thr σ μ E C R} {sel : BarSel} {f : Bool → C}
    (hho : HoldOk g k) (hbo : BarsOk bg k jn) (hth : k.get i = some th)
    (hst : th.status = .blocked (.bar (.test b sel f))) (c : C) :
    HoldOk g (k.unblock i th c) ∧ BarsOk bg (k.unblock i th c) jn ∧
      barsHeld bg (k.unblock i th c) = barsHeld bg k := by
  have hget := Cfg.get_unblock k c hth
  obtain ⟨hhas, hkid, hbw⟩ := Cfg.upd_facts hget
  refine ⟨hho.upd hth hget rfl rfl, ?_, barsHeld_congr rfl fun b' _ => barHeld_congr rfl
    (Cfg.bar?_of_bars rfl b') fun _ _ => rfl⟩
  refine hbo.frame rfl hhas (fun t => by rw [hkid]; split <;> simp_all [Cfg.kidsOf])
    (fun t => by rw [hbw]; split <;> simp_all [Cfg.barWait_of_get hth, Status.barWait])
    (fun b' s' t n' π' hb' hs' hn' => ?_) fun b' s' t n' π' hb' hs' hn' => ?_
  · obtain ⟨th₀, h₀, hd, hj⟩ := hbo.active b' s' t n' π' hb' hs' hn'
    by_cases hti : t = i
    · subst hti
      exact ⟨{ th with status := .run c }, by simp [hget], (fun _ h => by cases h),
        (fun _ _ h => by cases h)⟩
    · exact ⟨th₀, by rw [hget, ite_eq_right hti, h₀], hd, hj⟩
  · obtain ⟨th₀, h₀, hd, hj⟩ := hbo.active_pend b' s' t n' π' hb' hs' hn'
    by_cases hti : t = i
    · subst hti
      exact ⟨{ th with status := .run c }, by simp [hget], (fun _ h => by cases h),
        (fun _ _ h => by cases h)⟩
    · exact ⟨th₀, by rw [hget, ite_eq_right hti, h₀], hd, hj⟩

/-- **A test** answered. An observer's changes nothing, the thread resuming at the control of the
answer (`barGhost_test_same`). A member's: the thread's slot of the barrier is pending at the
phase the test selects, so the barrier is at that phase or the next one, and the answer is whether
the phase has completed (`BarSel.answer_of_selects`). A false answer changes nothing, the thread
resuming at its false control; a true one is the slot's leave: the slot is idle at the next phase, the rights
of that phase it owns, lent to it, are issued to the thread (`BarProtocol.testSlots`, its view
`BarView.arriveSet`), and the barrier's `post` for the slot goes to the thread, which the leave
(`barObligation`) turns, with its assertion waiting for the phase, into its assertion at its true
control. -/
private theorem barGhost_step_test_unblock
    {Inv : Tid → X → Perms X × BarView Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E}
    {Wt : Tid → X → Perms X × BarView Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E}
    (hob : barObligation cy Inv Wt) {g : Ghost X × BarGhost Blk Loc Cell Info} {k : Cfg σ μ E C R}
    {i b : Tid} {th : Thr σ μ E C R} {sel : BarSel} {f : Bool → C} {o : Bar}
    (hok : HoldOk g.1 k ∧ BarsOk g.2 k jn) (hco : CarryOk cy g.2 k) (hth : k.get i = some th)
    (hst : th.status = .blocked (.bar (.test b sel f))) (ho : k.bar? b = some o)
    (htd : o.testDone sel = some (o.phase - 1) → o.tested = true)
    {x : X} {os : Orc} {s : σ} {h : List E} {a : Res Blk Loc Cell Info}
    (ha : (barRequestAssn cy.carryIn Inv Wt i x (g.1.perms i, g.2.view i) (.test b sel f) os s h ∗
      barsHeld g.2 k) a) :
    ∃ bg' : BarGhost Blk Loc Cell Info,
      HoldOk g.1 (k.unblock i th (f (o.answer sel))) ∧
      BarsOk bg' (k.unblock i th (f (o.answer sel))) jn ∧
      (∀ j, j ≠ i → bg'.view j = g.2.view j) ∧
      (Inv i x (g.1.perms i, bg'.view i) (f (o.answer sel)) os s h ∗
        barsHeld bg' (k.unblock i th (f (o.answer sel)))) a ∧
      CarryOk cy bg' (k.unblock i th (f (o.answer sel))) := by
  obtain ⟨g, bg⟩ := g
  dsimp only at hok ha hco ⊢
  obtain ⟨hho, hbo⟩ := hok
  obtain ⟨a₁, a₂, h12, hA, hB⟩ := ha
  rcases hA with ⟨s₁, π, n, hv, hsel, hF, hT⟩ | ⟨c, π, -, -, hF, hT⟩ |
    ⟨c, π, n, hv, hc, hn, hsel, -, hF, hT⟩
  rotate_left
  · -- an observer's test: nothing changes, whatever the answer
    obtain ⟨h1, h2, h3⟩ := barGhost_test_same hho hbo hth hst (f (o.answer sel))
    refine ⟨bg, h1, h2, fun _ _ => rfl, ⟨a₁, a₂, h12, ?_, by rw [h3]; exact hB⟩, hco.of_bars rfl⟩
    cases o.answer sel
    · exact hF
    · exact hT
  · -- a test by an observer whose right carries a phase: the barrier is at the right's phase or
    -- the next (`BarOk.obs_lag`), so the answer is whether that phase has completed; a true one
    -- moves the right on a phase
    obtain ⟨hbp, sg, hsl, hwho, hph⟩ := BarGhost.view_eq_some hv
    obtain ⟨o₀, ho₀, hok⟩ := hbo.object b π hbp
    rw [ho] at ho₀; cases ho₀
    have hsl' : bg.slot b (π.oIdx c) = some (.idle i n) := by
      rcases hok.obs c hc with e | ⟨t, m, e⟩ <;> rw [hsl] at e <;> cases e
      simp only [BarSlot.who, BarSlot.entry] at hwho hph; subst hwho; rw [hph] at hsl; exact hsl
    rw [BarSel.answer_of_selects hsel (hok.obs_lag hc hsl' hn)]
    by_cases hlt : n < o.phase
    · simp only [hlt, decide_true]
      have hget := Cfg.get_unblock k (f true) hth
      have hbars : (k.unblock i th (f true)).bars = k.bars := rfl
      have hbar : ∀ b', (k.unblock i th (f true)).bar? b' = if b' = b then some o else k.bar? b' :=
          fun b' => by
        rw [Cfg.bar?_of_bars hbars]; by_cases h : b' = b
        · subst h; simp [ho]
        · simp [h]
      have hbo₁ : BarsOk (bg.setSlot b (π.oIdx c) (some (.idle i (π.obsAt (n + 1)))))
          (k.unblock i th (f true)) jn :=
        hbo.move hth hget rfl hbar (fun o'' ho'' => .inl (by rw [← hbars]; exact ho''))
          (by rw [hbars]) hbp ho (hok.obs_step hc hsl' hn hlt) (fun t ht => .inl ht)
          ⟨_, hsl', rfl⟩ (fun sg' e => by cases e; rfl)
          (fun b'' n' h => by rw [hst] at h; cases h)
          (fun b'' n' => ⟨(fun h => by cases h), (fun ⟨_, e⟩ => by cases e)⟩)
          (fun n' e => by cases e) (fun n' e => by cases e)
          ⟨(fun _ h => by cases h), (fun _ _ h => by cases h)⟩
      have hvi : (bg.setSlot b (π.oIdx c) (some (.idle i (π.obsAt (n + 1))))).view i =
          (bg.view i).set b (π.oIdx c) (some (π, π.obsAt (n + 1))) := by
        rw [BarGhost.setSlot_view bg hbp]; simp [BarSlot.who, BarSlot.entry]
      have hBe : barsHeld (bg.setSlot b (π.oIdx c) (some (.idle i (π.obsAt (n + 1)))))
          (k.unblock i th (f true)) = barsHeld bg k := by
        rw [barsHeld_obs_change (bg := bg)
            (bg' := bg.setSlot b (π.oIdx c) (some (.idle i (π.obsAt (n + 1))))) rfl
            fun b' π' hp' s' hs' => by
          show (if b' = b ∧ s' = π.oIdx c then _ else _) = _
          refine ite_eq_right fun he => ?_
          obtain ⟨e1, e2⟩ := he
          rw [e1, hbp] at hp'; cases hp'; have := π.banks_le_oIdx c; omega]
        exact barsHeld_congr rfl fun b' _ => barHeld_congr rfl (Cfg.bar?_of_bars rfl b')
          fun _ _ => rfl
      refine ⟨_, hho.upd hth hget rfl rfl, hbo₁, fun j hj =>
        view_setSlot_other hbp hsl' rfl (fun sg' e => by cases e; rfl) hj,
        ⟨a₁, a₂, h12, by rw [hvi]; exact hT, by rw [hBe]; exact hB⟩,
        hco.setObs hbp (by have := π.banks_le_oIdx c; omega) hsl' _ fun b' =>
          Cfg.bar?_of_bars rfl b'⟩
    · simp only [hlt, decide_false]
      obtain ⟨h1, h2, h3⟩ := barGhost_test_same hho hbo hth hst (f false)
      exact ⟨bg, h1, h2, fun _ _ => rfl, ⟨a₁, a₂, h12, hF, by rw [h3]; exact hB⟩, hco.of_bars rfl⟩
  obtain ⟨hbp, sg, hsl, hwho, hph⟩ := BarGhost.view_eq_some hv
  obtain ⟨o₀, ho₀, hok⟩ := hbo.object b π hbp
  rw [ho] at ho₀; cases ho₀
  -- the slot is pending: an idle or waiting slot's entry is at most one past the number of phases
  have hpend : bg.slot b s₁ = some (.pend i n) := by
    cases sg with
    | idle t m =>
      simp only [BarSlot.entry] at hph; have := hok.idle_le hsl; omega
    | wait t m =>
      simp only [BarSlot.entry] at hph
      have := hok.slot s₁ (hok.wait_lt hsl); rw [hsl] at this; have := this.1; omega
    | pend t m =>
      simp only [BarSlot.who, BarSlot.entry] at hwho hph; subst hwho
      rw [show m = n by omega] at hsl; exact hsl
  have hss := hok.pend_lt hpend
  have hso := hok.slot s₁ hss
  rw [hpend] at hso
  rw [BarSel.answer_of_selects hsel hso.2]
  have hget := Cfg.get_unblock k (f (decide (n < o.phase))) hth
  obtain ⟨hhas, hkid, hbw⟩ := Cfg.upd_facts hget
  by_cases hn : n < o.phase
  · -- a true answer: the slot leaves the completed phase, and the rights lent to it are issued
    simp only [hn, decide_true] at hget hhas hkid hbw ⊢
    have hn1 : n + 1 = o.phase := by rcases hso.2 with h1 | h1 <;> omega
    have hbars : (k.unblock i th (f true)).bars = k.bars := rfl
    have hbar : ∀ b', (k.unblock i th (f true)).bar? b' = if b' = b then some o else k.bar? b' :=
        fun b' => by
      rw [Cfg.bar?_of_bars hbars]; by_cases h : b' = b
      · subst h; simp [ho]
      · simp [h]
    obtain ⟨hok', hheld⟩ := hok.test_leave hpend hn (htd (BarSel.testDone_prev_of_selects hsel hn1))
    -- the entries issued: the rights of the current phase the slot owns, lent, without a state
    have hX : ∀ s', π.issues n s₁ s' = true → s' ≠ s₁ ∧ bg.slot b s' = none := by
      intro s' hx
      obtain ⟨-, c', hc', hown, rfl⟩ := π.issues_iff.1 hx
      refine ⟨by have := π.slots_le_rIdx (n + 1) c'; omega, ?_⟩
      rw [hn1]
      exact hok.lent_none c' hc' (by rw [BarProtocol.lent_of_pend (by rw [hown]; exact hpend)]; simp [hn1])
    have hslot : ((bg.issue b (π.issues n s₁) i (n + 1)).setSlot b s₁
        (some (.idle i (n + 1)))).slot b = π.testSlots (bg.slot b) s₁ i n := by
      funext s'; simp [BarGhost.setSlot, BarGhost.issue, BarProtocol.testSlots]
    have hviewi : ((bg.issue b (π.issues n s₁) i (n + 1)).setSlot b s₁
        (some (.idle i (n + 1)))).view i = (bg.view i).arriveSet π b s₁ n := by
      funext b' s'
      rw [BarView.arriveSet_apply]
      simp only [BarGhost.view, BarGhost.setSlot, BarGhost.issue]
      by_cases hb' : b' = b
      · subst hb'
        rw [hbp]
        by_cases e1 : s' = s₁
        · subst e1; simp [BarSlot.who, BarSlot.entry]
        · by_cases e2 : π.issues n s₁ s' = true
          · simp [e1, e2, BarSlot.who, BarSlot.entry]
          · simp [e1, e2]
      · simp [hb']
    have hs₁ : (bg.issue b (π.issues n s₁) i (n + 1)).slot b s₁ = some (.pend i n) := by
      simp [BarGhost.issue, π.issues_lt hss, hpend]
    have hbmem : b ∈ k.bars.map Bar.id := List.mem_map.2 ⟨o, Cfg.bar?_mem ho, Cfg.bar?_id ho⟩
    have hnp : n < π.phases := hso.1
    have hall := hco.prev b π o n hbp ho hn1 hnp
    have hlive := hall.2 s₁ hss (by rw [hpend]; simp [BarSlot.waitAt])
    have hco₁ : CarryOk cy ((bg.issue b (π.issues n s₁) i (n + 1)).setSlot b s₁
        (some (.idle i (n + 1)))) (k.unblock i th (f true)) :=
      hco.leave_move (sl := s₁) hbp ho rfl rfl rfl rfl
        (fun b' s' hb' => by rw [BarGhost.setSlot_slot_ne _ hb', BarGhost.issue_slot_ne _ hb'])
        (fun s' hs' => by
          have h1 : s' ≠ s₁ := by omega
          have h2 : π.issues n s₁ s' = false := by
            cases e : π.issues n s₁ s'
            · rfl
            · obtain ⟨-, c', hc', -, rfl⟩ := π.issues_iff.1 e
              have := π.rIdx_lt (n + 1) hc'; omega
          simp [BarGhost.setSlot, BarGhost.issue, h1, h2]) hbar
        (fun s' hs' hne => by simp [BarGhost.setSlot, BarGhost.issue, hne, π.issues_lt hs'])
        (fun m => by simp [BarGhost.setSlot, BarSlot.waitAt])
    have hbo₁ : BarsOk ((bg.issue b (π.issues n s₁) i (n + 1)).setSlot b s₁
        (some (.idle i (n + 1)))) (k.unblock i th (f true)) jn := by
      exact hbo.moveIssue (X := π.issues n s₁) (m := n + 1) hth hget rfl hbar
        (fun o'' ho'' => .inl (by rw [← hbars]; exact ho''))
        (by rw [hbars]) hbp ho hok' (fun t ht => .inl ht) ⟨_, hpend, rfl⟩
        (fun sg' e => by cases e; rfl) hX
        (fun b'' n' h => by rw [hst] at h; cases h)
        (fun b'' n' => ⟨(fun h => by cases h), (fun ⟨_, e⟩ => by cases e)⟩)
        (fun n' e => by cases e) (fun n' e => by cases e)
        ⟨(fun _ h => by cases h), (fun _ _ h => by cases h)⟩
    obtain ⟨hbo₂, hB₂, hco₂, hGv⟩ := hco₁.takeOut (t := i) hbo₁ hbp
      (by rw [hbar, ite_eq_left rfl]) hn1 hnp hss
      (by simp [BarGhost.setSlot, BarSlot.waitAt]) hlive
      (Cfg.has_of_get (by rw [hget, ite_eq_left rfl]))
    have hview₂ := BarGhost.takeOut_view (bg := (bg.issue b (π.issues n s₁) i (n + 1)).setSlot b s₁
      (some (.idle i (n + 1)))) (t := i) hGv
    refine ⟨_, hho.upd hth hget rfl rfl, hbo₂, fun j hj => ?_, ?_, hco₂⟩
    · rw [hview₂, ite_eq_right hj]
      rw [view_setSlot_other (bg := bg.issue b (π.issues n s₁) i (n + 1)) hbp hs₁ rfl
        (fun sg' e => by cases e; rfl) hj, BarGhost.issue_view_other (fun s hx => (hX s hx).2) hj]
    · rw [hview₂, ite_eq_left rfl, hviewi, hB₂]
      refine barsHeld_move (bg := bg)
        (bg' := (bg.issue b (π.issues n s₁) i (n + 1)).setSlot b s₁ (some (.idle i (n + 1))))
        (k := k) (k' := k.unblock i th (f true)) hbmem hbo.nodup (by rw [hbars])
        (fun b' hb' => barHeld_congr rfl (by rw [hbar, ite_eq_right hb']) fun _ _ => by
          rw [BarGhost.setSlot_slot_ne _ hb', BarGhost.issue_slot_ne _ hb'])
        (fun r hr => ?_) a ⟨a₁, a₂, h12, hT, hB⟩
      rw [barHeld_of hbp ho, hheld] at hr
      rw [barHeld_of (bg := (bg.issue b (π.issues n s₁) i (n + 1)).setSlot b s₁
          (some (.idle i (n + 1)))) hbp (by rw [hbar, ite_eq_left rfl]), hslot]
      rw [← sep_assoc] at hr
      obtain ⟨x', y, hxy, hx, hy⟩ := hr
      exact ⟨x', y, hxy, hob i x (g.perms i, (bg.view i).arriveSet π b s₁ n) b n (f true)
        s₁ π _ _ _ x' (by simp [BarView.arriveSet_apply]) _ _
        ((cy.share_spec hnp hall.1).2 s₁ hss) (hco.share_carried hnp hall.1 hss) hx, hy⟩
  · -- a false answer: nothing changes
    simp only [hn, decide_false]
    obtain ⟨h1, h2, h3⟩ := barGhost_test_same hho hbo hth hst (f false)
    exact ⟨bg, h1, h2, fun _ _ => rfl, ⟨a₁, a₂, h12, hF, by rw [h3]; exact hB⟩, hco.of_bars rfl⟩

/-- **A test** answered, in the configuration the pool's test move gives
(`barGhost_step_test_unblock` for the rest): the barrier observes the test first, its `tested`
flag kept or set (`Bar.observe`, `BarsOk.setTested`), which what the barriers hold does not read;
a true answer at a pending slot sets it, so the slot that leaves its phase by the test is idle at
the next one with the barrier's `tested` set (`BarOk.polled`, `BarOk.test_leave`). Provisional. -/
theorem barGhost_step_test
    {Inv : Tid → X → Perms X × BarView Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E}
    {Wt : Tid → X → Perms X × BarView Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E}
    (hob : barObligation cy Inv Wt) {g : Ghost X × BarGhost Blk Loc Cell Info} {k : Cfg σ μ E C R}
    {i b : Tid} {th : Thr σ μ E C R} {sel : BarSel} {f : Bool → C} {o : Bar}
    (hok : HoldOk g.1 k ∧ BarsOk g.2 k jn) (hco : CarryOk cy g.2 k) (hth : k.get i = some th)
    (hst : th.status = .blocked (.bar (.test b sel f))) (ho : k.bar? b = some o)
    {x : X} {os : Orc} {s : σ} {h : List E} {a : Res Blk Loc Cell Info}
    (ha : (barRequestAssn cy.carryIn Inv Wt i x (g.1.perms i, g.2.view i) (.test b sel f) os s h ∗
      barsHeld g.2 k) a) :
    ∃ bg' : BarGhost Blk Loc Cell Info,
      HoldOk g.1 ((k.setBar (o.observe sel)).unblock i th (f (o.answer sel))) ∧
      BarsOk bg' ((k.setBar (o.observe sel)).unblock i th (f (o.answer sel))) jn ∧
      (∀ j, j ≠ i → bg'.view j = g.2.view j) ∧
      (Inv i x (g.1.perms i, bg'.view i) (f (o.answer sel)) os s h ∗
        barsHeld bg' ((k.setBar (o.observe sel)).unblock i th (f (o.answer sel)))) a ∧
      CarryOk cy bg' ((k.setBar (o.observe sel)).unblock i th (f (o.answer sel))) := by
  -- the barrier observes the test first (`tested` only set), then the thread moves
  obtain ⟨t, ht⟩ := o.observe_eq sel
  have htt : o.tested = true → t = true := fun h0 => by
    have e := o.observe_tested sel; rw [ht] at e; exact e.trans (by rw [h0]; rfl)
  have htd : ({ o with tested := t } : Bar).testDone sel =
      some (({ o with tested := t } : Bar).phase - 1) → ({ o with tested := t } : Bar).tested = true :=
    fun hd => by
      rw [← ht] at hd ⊢
      simp only [Bar.testDone_observe, Bar.observe_phase] at hd
      rw [Bar.observe_tested, hd]; simp
  have hans : ({ o with tested := t } : Bar).answer sel = o.answer sel := by
    rw [← ht, Bar.answer_observe]
  have ho₁ : (k.setBar { o with tested := t }).bar? b = some { o with tested := t } := by
    have hid : o.id = b := Cfg.bar?_id ho
    rw [Cfg.bar?_setBar_of (o' := { o with tested := t }) ho hid b, ite_eq_left rfl]
  obtain ⟨bg', h1, h2, h3, h4, h5⟩ := barGhost_step_test_unblock (k := k.setBar { o with tested := t })
    hob ⟨hok.1, hok.2.setTested ho t htt⟩ (hco.setTested ho t) (by rw [Cfg.get_setBar]; exact hth)
    hst ho₁ htd (by rw [barsHeld_setTested ho t]; exact ha)
  rw [hans] at h1 h2 h4 h5
  rw [ht]
  exact ⟨bg', h1, h2, h3, h4, h5⟩

/-- **A barrier request answered** keeps the component's agreement, with the moving thread's
assertion and what the barriers hold turned into their new ones together (the component's
`bar_step`). -/
theorem barGhost_bar_step
    {Inv : Tid → X → Perms X × BarView Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E}
    {Post : Tid → X → R → SAssn Blk Loc Cell Info σ E}
    {Wt : Tid → X → Perms X × BarView Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E}
    (hob : barObligation cy Inv Wt) {g : Ghost X × BarGhost Blk Loc Cell Info} {k k' : Cfg σ μ E C R}
    {i : Tid} {th : Thr σ μ E C R} {r : BarReq C} {l : List (Ev E M)}
    (hok : HoldOk g.1 k ∧ BarsOk g.2 k jn) (hco : CarryOk cy g.2 k) (hth : k.get i = some th)
    (hst : th.status = .blocked (.bar r))
    (hb : k.barMove (ε := ε) (M := M) i th r = some (.ret l (.ok (), k')))
    {th' : Thr σ μ E C R} (hth' : k'.get i = some th') {x : X} {os : Orc} {s : σ} {h : List E}
    {a : Res Blk Loc Cell Info}
    (ha : (barRequestAssn cy.carryIn Inv Wt i x (g.1.perms i, g.2.view i) r os s h ∗ barsHeld g.2 k) a) :
    ∃ g' : Ghost X × BarGhost Blk Loc Cell Info,
      (HoldOk g'.1 k' ∧ BarsOk g'.2 k' jn ∧ CarryOk cy g'.2 k') ∧
      g'.1.ix = g.1.ix ∧ g'.1.hold = g.1.hold ∧
      (∀ j, j ≠ i → (g'.1.perms j, g'.2.view j) = (g.1.perms j, g.2.view j)) ∧
      (stOf (fun v t xt => v.1 t = some xt) (fun v t => (v.1.erase t, v.2)) (barRequestAssn cy.carryIn) Inv
          Post Wt i x
          (g'.1.perms i, g'.2.view i)
        th'.status os s h ∗ barsHeld g'.2 k') a := by
  cases r with
  | new n st f eo =>
    simp only [Cfg.barMove, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
    obtain ⟨-, -, rfl⟩ := hb
    have hg : ∀ t, (k.create i th n st (f th.next) eo).get t = if t = i then
        some { th with kids := th.kids + 1, status := .run (f th.next) } else k.get t :=
      Cfg.get_upd_of (k := k) hth rfl
    rw [hg, ite_eq_left rfl] at hth'
    cases hth'
    obtain ⟨bg', h1, h2, h3, h4, h5⟩ := barGhost_step_new hok hco hth hst ha
    exact ⟨(g.1, bg'), ⟨h1, h2, h5⟩, rfl, rfl, fun j hj => by rw [h3 j hj], h4⟩
  | arrive b key c opt =>
    cases har : opt.arrives with
    | true =>
      cases hwt : opt.wait with
      | true =>
        -- a member's arrival that waits and names no count, of either kind, with its slot's amount
        have hopt : opt = { kd := opt.kd, tx := opt.tx, txBound := opt.txBound,
                            needTested := opt.needTested, noExcess := opt.noExcess } := by
          obtain ⟨_, _, _, h0, -⟩ := ha
          simp only [barRequestAssn, har, hwt] at h0; exact h0.1
        generalize opt.kd = kd at hopt
        generalize opt.tx = tx at hopt
        generalize opt.txBound = tb at hopt
        generalize opt.needTested = nt at hopt
        generalize opt.noExcess = ne at hopt
        subst hopt
        simp only [Cfg.barMove] at hb
        cases ho : k.bar? b with
        | none => simp [ho] at hb
        | some o =>
          simp only [ho] at hb
          cases harr : o.arrive i { key, tx, txBound := tb, needTested := nt, noExcess := ne } with
          | error why => simp [harr] at hb
          | ok o' =>
            simp only [harr, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
            obtain ⟨-, -, rfl⟩ := hb
            rw [Cfg.get_upd_status (k := k.setBar o') hth, ite_eq_left rfl] at hth'
            cases hth'
            obtain ⟨bg', h1, h2, h3, h4, h5⟩ := barGhost_step_arrive hok hco hth hst ho harr ha
            exact ⟨(g.1, bg'), ⟨h1, h2, h5⟩, rfl, rfl, fun j hj => by rw [h3 j hj], h4⟩
      | false =>
        -- a member's arrival that does not wait, with its slot's amount
        have hopt : opt = { kd := opt.kd, tx := opt.tx, wait := false,
                            noComplete := opt.noComplete, txBound := opt.txBound,
                            needTested := opt.needTested, noExcess := opt.noExcess } := by
          obtain ⟨_, _, _, h0, -⟩ := ha
          simp only [barRequestAssn, har, hwt] at h0; exact h0.1
        generalize opt.kd = kd at hopt
        generalize opt.tx = tx at hopt
        generalize opt.noComplete = nc at hopt
        generalize opt.txBound = tb at hopt
        generalize opt.needTested = nt at hopt
        generalize opt.noExcess = ne at hopt
        subst hopt
        simp only [Cfg.barMove] at hb
        cases ho : k.bar? b with
        | none => simp [ho] at hb
        | some o =>
          simp only [ho] at hb
          cases harr : o.arrive i
              { key, tx, noComplete := nc, txBound := tb, needTested := nt, noExcess := ne } with
          | error why => simp [harr] at hb
          | ok o' =>
            simp only [harr, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
            obtain ⟨-, -, rfl⟩ := hb
            rw [Cfg.get_upd_status (k := k.setBar o') hth, ite_eq_left rfl] at hth'
            cases hth'
            obtain ⟨bg', h1, h2, h3, h4, h5⟩ := barGhost_step_arrive_pend hok hco hth hst ho harr ha
            exact ⟨(g.1, bg'), ⟨h1, h2, h5⟩, rfl, rfl, fun j hj => by rw [h3 j hj], h4⟩
    | false =>
      -- a completion: an operation on the pending count alone, which does not wait
      have hopt : opt = { kd := opt.kd, tx := opt.tx, wait := false, arrives := false,
                          txBound := opt.txBound } := by
        obtain ⟨_, _, _, h0, -⟩ := ha
        simp only [barRequestAssn, har] at h0; exact h0.1
      generalize opt.kd = kd at hopt
      generalize opt.tx = tx at hopt
      generalize opt.txBound = tb at hopt
      subst hopt
      simp only [Cfg.barMove] at hb
      cases ho : k.bar? b with
      | none => simp [ho] at hb
      | some o =>
        simp only [ho] at hb
        cases harr : o.arrive i { key, tx, arrives := false, txBound := tb } with
        | error why => simp [harr] at hb
        | ok o' =>
          simp only [harr, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
          obtain ⟨-, -, rfl⟩ := hb
          rw [Cfg.get_upd_status (k := k.setBar o') hth, ite_eq_left rfl] at hth'
          cases hth'
          obtain ⟨bg', h1, h2, h3, h4, h5⟩ := barGhost_step_spend hok hco hth hst ho harr ha
          exact ⟨(g.1, bg'), ⟨h1, h2, h5⟩, rfl, rfl, fun j hj => by rw [h3 j hj], h4⟩
  | phase b n c =>
    simp only [Cfg.barMove] at hb
    cases ho : k.bar? b with
    | none => simp [ho] at hb
    | some o =>
      simp only [ho] at hb
      split at hb
      · rename_i hn
        simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
        obtain ⟨-, -, rfl⟩ := hb
        rw [Cfg.get_unblock k c hth, ite_eq_left rfl] at hth'
        cases hth'
        obtain ⟨bg', h1, h2, h3, h4, h5⟩ := barGhost_step_leave hob hok hco hth hst ho hn ha
        exact ⟨(g.1, bg'), ⟨h1, h2, h5⟩, rfl, rfl, fun j hj => by rw [h3 j hj], h4⟩
      · split at hb
        · simp at hb
        · cases hb
  | drop b kd c =>
    simp only [Cfg.barMove] at hb
    cases ho : k.bar? b with
    | none => simp [ho] at hb
    | some o =>
      simp only [ho] at hb
      cases hd : o.drop i with
      | error why => simp [hd] at hb
      | ok o' =>
        simp only [hd, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
        obtain ⟨-, -, rfl⟩ := hb
        have hg : ∀ t, ((k.setBar o').unblock i th c).get t = if t = i then
            some { th with status := .run c } else k.get t :=
          Cfg.get_upd_status (k := k.setBar o') hth _
        rw [hg, ite_eq_left rfl] at hth'
        cases hth'
        obtain ⟨bg', h1, h2, h3, h4, h5⟩ := barGhost_step_drop hok hco hth hst ho hd ha
        exact ⟨(g.1, bg'), ⟨h1, h2, h5⟩, rfl, rfl, fun j hj => by rw [h3 j hj], h4⟩
  | test b sel f =>
    simp only [Cfg.barMove] at hb
    cases ho : k.bar? b with
    | none => simp [ho] at hb
    | some o =>
      simp only [ho] at hb
      split at hb
      · simp at hb
      simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
      obtain ⟨-, -, rfl⟩ := hb
      rw [Cfg.get_unblock (k.setBar (o.observe sel)) _ hth, ite_eq_left rfl] at hth'
      cases hth'
      obtain ⟨bg', h1, h2, h3, h4, h5⟩ := barGhost_step_test hob hok hco hth hst ho ha
      exact ⟨(g.1, bg'), ⟨h1, h2, h5⟩, rfl, rfl, fun j hj => by rw [h3 j hj], h4⟩
  | free b c =>
    simp only [Cfg.barMove] at hb
    cases ho : k.bar? b with
    | none => simp [ho] at hb
    | some o =>
      simp only [ho] at hb
      split at hb
      · simp at hb
      simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
      obtain ⟨-, -, rfl⟩ := hb
      rw [Cfg.get_unblock (k.setBar { o with freed := true }) _ hth, ite_eq_left rfl] at hth'
      cases hth'
      obtain ⟨bg', h1, h2, h3, h4, h5⟩ := barGhost_step_free hok hco hth hst ho ha
      exact ⟨(g.1, bg'), ⟨h1, h2, h5⟩, rfl, rfl, fun j hj => by rw [h3 j hj], h4⟩
  | rdv q =>
    -- the assertion at a rendezvous request is `False`
    obtain ⟨-, -, -, ⟨⟩, -⟩ := ha

/-- **No barrier fault from a thread whose request assertion holds**, given that a stuck pool has
no thread waiting for a phase that has not completed (`hns`): an arrival, a drop, a test or a free
holds an entry of a barrier that exists and was not freed (*absent*), and an arrival or a drop is
no member gone (*gone*); an arrival happens before the
phases are over, so no member has gone, with the phase's key (*exit*, *diverge*); the checks that
read the barrier's state an arrival asks hold under the conditions its assertion states
(`BarProtocol.ArrAsks`: *complete*, *txRange*, *untested*, *excess*), and a completion's bound holds
the count (*txRange*, `BarOk.spend_txOut_false`); a drop happens after the phases, so nobody has
arrived (*exit*); a wait for a phase faults only in a stuck pool (*stuck*), which `hns`
excludes. -/
theorem barGhost_bar_fault_of
    {Inv : Tid → X → Perms X × BarView Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E}
    {Wt : Tid → X → Perms X × BarView Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E}
    {g : Ghost X × BarGhost Blk Loc Cell Info} {k k' : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R}
    {r : BarReq C} {l : List (Ev E M)} {b : Tid} {why : BarFail} {x : X} {os : Orc} {s : σ}
    {h : List E} (hok : HoldOk g.1 k ∧ BarsOk g.2 k jn)
    (hns : k.stuck = true → ∀ (b : Tid) (π : BarProtocol Blk Loc Cell Info) (o : Bar) (t : Tid)
      (n : Nat) (c : C) (th : Thr σ μ E C R), g.2.protocol b = some π → k.bar? b = some o →
      k.get t = some th → th.status = .blocked (.bar (.phase b n c)) → ¬ n < o.phase → False)
    (hth : k.get i = some th)
    (hst : th.status = .blocked (.bar r))
    (ha : ∃ a, barRequestAssn cy.carryIn Inv Wt i x (g.1.perms i, g.2.view i) r os s h a)
    (hb : k.barMove (ε := ε) (M := M) i th r = some (.ret l (.error (.bar b why), k'))) :
    False := by
  obtain ⟨g, bg⟩ := g
  have hbo : BarsOk bg k jn := hok.2
  -- a slot the thread holds, not waiting and not pending, is idle
  have hidle : ∀ b' s sg, bg.slot b' s = some sg → sg.who = i →
      (∀ b'' n c, th.status ≠ .blocked (.bar (.phase b'' n c))) → (∀ m, sg ≠ .pend i m) →
      ∃ m, sg = .idle i m := by
    intro b' s sg hs hw hnw hnp
    cases sg with
    | idle t m => simp only [BarSlot.who] at hw; subst hw; exact ⟨m, rfl⟩
    | pend t m => simp only [BarSlot.who] at hw; subst hw; exact absurd rfl (hnp m)
    | wait t m =>
      simp only [BarSlot.who] at hw; subst hw
      have := hbo.slot_waits b' s _ m hs
      rw [Cfg.barWait_of_get hth] at this
      unfold Status.barWait at this
      split at this
      · rename_i b'' n'' c'' e; cases this; exact absurd e (hnw _ _ _)
      · cases this
  cases r with
  | new n st f => simp [Cfg.barMove] at hb
  | arrive b' key c opt =>
    obtain ⟨a, ha⟩ := ha
    cases har : opt.arrives with
    | true =>
      -- a member's arrival that names no count, of either kind, waiting or not
      simp only [barRequestAssn, har] at ha
      obtain ⟨s₁, π, n, hv, hss, hn, hkey, htx, hask, hneed⟩ : ∃ s₁ π n,
          bg.view i b' s₁ = some (π, n) ∧ s₁ < π.slots ∧ n < π.phases ∧
          (π.strict = true → key = π.key n) ∧ opt.tx = (π.up n s₁ : Int) ∧
          π.ArrAsks (bg.view i) b' s₁ n opt ∧ opt.need = none := by
        cases hwt : opt.wait with
        | true =>
          simp only [hwt] at ha
          obtain ⟨hopt, s₁, π, n, hv, hss, hn, hkey, -, htx, -, hask, -⟩ := ha
          exact ⟨s₁, π, n, hv, hss, hn, hkey, htx, hask, congrArg ArrOpt.need hopt⟩
        | false =>
          simp only [hwt] at ha
          obtain ⟨hopt, s₁, π, n, hv, hss, hn, hkey, htx, hask, -⟩ := ha
          exact ⟨s₁, π, n, hv, hss, hn, hkey, htx, hask, congrArg ArrOpt.need hopt⟩
      obtain ⟨hbp, sg, hsl, hwho, hph⟩ := BarGhost.view_eq_some hv
      obtain ⟨m, hsg⟩ := hidle b' s₁ sg hsl hwho (fun _ _ _ e => by rw [hst] at e; cases e)
        (fun m e => by subst e; simp only [BarSlot.entry] at hph; omega)
      subst hsg
      simp only [BarSlot.entry] at hph; rw [hph] at hsl
      obtain ⟨o, ho, hok⟩ := hbo.object b' π hbp
      have hn' : n = o.phase := by
        have := hok.slot s₁ hss; rw [hsl] at this; exact this.1
      subst hn'
      have hex := hok.exited_nil hn
      have hany : (o.strict && o.arrived.any (·.2.key != key)) = false := by
        cases hs : o.strict
        · rfl
        · simp only [Bool.true_and]
          rw [List.any_eq_false]
          intro e he
          rw [hok.keys hs e he, hkey (by rw [← hok.strict]; exact hs)]
          simp
      -- the checks the arrival asks cannot fault under the rule
      have hnc : ((opt.arr key).noComplete && (o.record i (opt.arr key)).full) = false := by
        cases e : opt.noComplete
        · simp [e]
        · obtain ⟨s', hne, hss', hv'⟩ := hask.2.2.1 e
          obtain ⟨-, sg', hsl', hwho', hph'⟩ := BarGhost.view_eq_some hv'
          obtain ⟨m', hsg'⟩ := hidle b' s' sg' hsl' hwho' (fun _ _ _ e' => by rw [hst] at e'; cases e')
            (fun m e' => by subst e'; simp only [BarSlot.entry] at hph'; omega)
          subst hsg'
          simp only [BarSlot.entry] at hph'; rw [hph'] at hsl'
          rw [hok.complete_false hss hsl hss' hne hsl' (by simpa using har) (by simpa using hneed),
            Bool.and_false]
      have harr : o.arrive i (opt.arr key) = .ok ((o.record i (opt.arr key)).settle) := by
        rw [Bar.arrive_of_pass (hok.untested_false hss hsl (by simpa using hask.2.1))
          (hok.excess_false hss hsl (by simpa using hneed))
          (hok.txOut_false hss hsl (by simpa using htx) (by simpa using hask.1)) hnc]
        simp [hok.unfreed, hex, hany, Bar.needClash, hneed, har]
      simp only [Cfg.barMove, ho] at hb
      simp [harr] at hb
    | false =>
      -- a completion by a holder of an unspent right of the open phase: its thread has not gone,
      -- and a bound it names holds the count
      simp only [barRequestAssn, har] at ha
      obtain ⟨-, cr, π, n, hv, hcr, htx, hbd, -⟩ := ha
      obtain ⟨hbp, sg, hsl, hwho, hph⟩ := BarGhost.view_eq_some hv
      obtain ⟨o, ho, hok⟩ := hbo.object b' π hbp
      have hgone : i ∉ o.exited := fun hm => hok.gone i hm _ sg (π.rIdx_lt _ hcr) hsl hwho
      -- the right is of the open phase: one of the next phase is held by an owner waiting at the
      -- phase
      obtain ⟨c', t, -, ⟨-, e2, -⟩ | ⟨-, e2, -, e3⟩⟩ :=
        hok.right_entry hsl (π.slots_le_rIdx n cr) (π.rIdx_lt n hcr)
      rotate_left
      · subst e2; simp only [BarSlot.who] at hwho; rw [hwho] at e3
        have := hbo.slot_waits b' _ i o.phase e3
        rw [Cfg.barWait_of_get hth, hst] at this; cases this
      subst e2
      simp only [BarSlot.who, BarSlot.entry] at hwho hph; subst hph
      have hright : bg.slot b' (π.rIdx o.phase cr) = some (.idle i o.phase) := by rw [hsl, hwho]
      have hto := hok.spend_txOut_false hcr hright (a := opt.arr key) (by simpa using htx)
        (by simpa using hbd)
      have harr : o.arrive i (opt.arr key) = .ok ({ o with tx := o.tx + opt.tx } : Bar).settle := by
        rw [Bar.arrive_of_not (a := opt.arr key) har]; simp [hok.unfreed, hgone, hto]
      simp [Cfg.barMove, ho, harr] at hb
  | phase b' n c =>
    simp only [Cfg.barMove] at hb
    cases ho : k.bar? b' with
    | none => simp [ho] at hb
    | some o =>
      simp only [ho] at hb
      split at hb
      · simp at hb
      · rename_i hn
        split at hb
        · rename_i hstk
          obtain ⟨s₁, hs⟩ := hbo.waits i b' n (by rw [Cfg.barWait_of_get hth, hst]; rfl)
          obtain ⟨π, hbp⟩ := Option.isSome_iff_exists.1 (hbo.slot_protocol b' s₁ _ hs)
          simp only [Bool.and_eq_true] at hstk
          exact hns hstk.2 b' π o i n c th hbp ho hth hst hn
        · cases hb
  | drop b' kd c =>
    obtain ⟨s₁, π, hv, honly⟩ : ∃ s π, bg.view i b' s = some (π, π.phases) ∧
        (bg.view i).Only b' s := by
      obtain ⟨a, s₁, π, h1, -, h2, -⟩ := ha; exact ⟨s₁, π, h1, h2⟩
    obtain ⟨hbp, sg, hsl, hwho, hph⟩ := BarGhost.view_eq_some hv
    obtain ⟨m, hsg⟩ := hidle b' s₁ sg hsl hwho (fun _ _ _ e => by rw [hst] at e; cases e)
      (fun m e => by subst e; simp only [BarSlot.entry] at hph; omega)
    subst hsg
    simp only [BarSlot.entry] at hph; subst hph
    obtain ⟨o, ho, hok⟩ := hbo.object b' π hbp
    have hph' : o.phase = π.phases := by
      have := hok.slot s₁ (hok.last_lt hsl); rw [hsl] at this; exact this.1.symm
    have harr := hok.arrived_nil (Nat.le_of_eq hph'.symm)
    have hgone : i ∉ o.exited := fun h => hok.gone i h s₁ _ (by have := hok.last_lt hsl; omega) hsl rfl
    have hdrop : o.drop i = .ok ({ o with exited := o.exited ++ [i] }.settle) := by
      unfold Bar.drop; simp [hok.unfreed, hgone, harr, Bar.recordDrop_of_nil harr]
    simp only [Cfg.barMove, ho, hdrop] at hb
    simp at hb
  | test b' sel f =>
    -- a test of a barrier where the thread holds a slot or an observer right: the barrier exists
    obtain ⟨s₁, π, e, hv⟩ : ∃ s₁ π e, bg.view i b' s₁ = some (π, e) := by
      obtain ⟨a, ⟨s₁, π, n, hv, -⟩ | ⟨c, π, hv, -⟩ | ⟨c, π, n, hv, -⟩⟩ := ha
      · exact ⟨s₁, π, _, hv⟩
      · exact ⟨π.oIdx c, π, _, hv⟩
      · exact ⟨π.oIdx c, π, _, hv⟩
    obtain ⟨hbp, -⟩ := BarGhost.view_eq_some hv
    obtain ⟨o, ho, hok⟩ := hbo.object b' π hbp
    simp [Cfg.barMove, ho, hok.unfreed] at hb
  | free b' c =>
    -- a free of a barrier whose member slots the thread holds: the barrier exists, not freed
    obtain ⟨a, ⟨π, hpos, hmem, -⟩, -⟩ := ha
    obtain ⟨hbp, -⟩ := BarGhost.view_eq_some (hmem 0 hpos)
    obtain ⟨o, ho, hok⟩ := hbo.object b' π hbp
    simp [Cfg.barMove, ho, hok.unfreed] at hb
  | rdv q =>
    -- the assertion at a rendezvous request is `False`
    obtain ⟨-, ⟨⟩⟩ := ha

/-- **No barrier fault from a thread whose request assertion holds** (`barGhost_bar_fault_of`),
when no thread waits for a rendezvous meeting: a stuck pool contradicts the agreement
(`BarsOk.no_stuck`), a holder blocked on a join `jn` admits counting as one that can move
(`hjn`). Provisional: the parameter `jn` and the premise `hjn` (CONTRIBUTING, "Stability tiers");
the default needs neither. -/
theorem barGhost_bar_fault
    {Inv : Tid → X → Perms X × BarView Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E}
    {Wt : Tid → X → Perms X × BarView Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E}
    {g : Ghost X × BarGhost Blk Loc Cell Info} {k k' : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R}
    {r : BarReq C} {l : List (Ev E M)} {b : Tid} {why : BarFail} {x : X} {os : Orc} {s : σ}
    {h : List E} (hok : HoldOk g.1 k ∧ BarsOk g.2 k jn ∧ k.NoMeetWait) (hth : k.get i = some th)
    (hst : th.status = .blocked (.bar r))
    (ha : ∃ a, barRequestAssn cy.carryIn Inv Wt i x (g.1.perms i, g.2.view i) r os s h a)
    (hb : k.barMove (ε := ε) (M := M) i th r = some (.ret l (.error (.bar b why), k')))
    (hjn : k.JoinsLive jn := by exact Cfg.joinsLive_none _) :
    False :=
  barGhost_bar_fault_of ⟨hok.1, hok.2.1⟩
    (fun hs b π o t n c th hb' =>
      hok.2.1.no_stuck hok.2.2 hs (π.level n) hjn b π o t n c th hb' rfl)
    hth hst ha hb

/-! ### No thread waits for a meeting

The barriers' component keeps `Cfg.NoMeetWait` beside `HoldOk` and `BarsOk`: no step ends at a
rendezvous request (`BarEndOk`), and a rendezvous request has the assertion `False`, so the
component never answers one. The lemmas above keep `HoldOk` and `BarsOk` only, so that a component
that also covers rendezvous can reuse them. -/

/-- A step's end as `BarEndOk` says waits for no meeting. -/
theorem BarEndOk.not_meet {V : BarView Blk Loc Cell Info} {nx : Next σ μ C R} (h : BarEndOk V nx)
    (n r : Tid) (m : Nat) (v : List Nat) (f : Gather → C) :
    nx.status n ≠ .blocked (.bar (.rdv (.gathered r m v f))) := by
  intro e
  cases nx with
  | block w => cases e; exact h
  | _ => cases e

/-- A barrier request whose assertion holds is no rendezvous request. -/
theorem barRequestAssn_not_rdv
    {Inv : Tid → X → Perms X × BarView Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E}
    {Wt : Tid → X → Perms X × BarView Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E}
    {i : Tid} {x : X} {v : Perms X × BarView Blk Loc Cell Info} {r : BarReq C} {os : Orc} {s : σ}
    {h : List E} {A : MProp Blk Loc Cell Info} {a : Res Blk Loc Cell Info}
    (ha : (barRequestAssn cy.carryIn Inv Wt i x v r os s h ∗ A) a) : ∀ q, r ≠ .rdv q := by
  rintro q rfl
  obtain ⟨-, -, -, ⟨⟩, -⟩ := ha

/-- **`NoMeetWait` across a move**: each thread after it has its status before it, or waits for no
meeting. -/
theorem Cfg.NoMeetWait.of_get {k k' : Cfg σ μ E C R} (h : k.NoMeetWait)
    (h' : ∀ t th', k'.get t = some th' → (∃ th, k.get t = some th ∧ th'.status = th.status) ∨
      ∀ r n v f, th'.status ≠ .blocked (.bar (.rdv (.gathered r n v f)))) : k'.NoMeetWait := by
  intro t th' r n v f ht hst
  rcases h' t th' ht with ⟨th, h0, e⟩ | hn
  · exact h t th r n v f h0 (e ▸ hst)
  · exact hn r n v f hst

/-- `NoMeetWait` across a move of thread `i` alone, to a status that waits for no meeting. -/
theorem Cfg.NoMeetWait.upd {k k' : Cfg σ μ E C R} (h : k.NoMeetWait) {i : Tid}
    {th' : Thr σ μ E C R} (hget : ∀ t, k'.get t = if t = i then some th' else k.get t)
    (hst : ∀ r n v f, th'.status ≠ .blocked (.bar (.rdv (.gathered r n v f)))) : k'.NoMeetWait := by
  refine h.of_get fun t u ht => ?_
  rw [hget] at ht
  split at ht
  · cases ht; exact .inr hst
  · exact .inl ⟨u, ht, rfl⟩

/-- No thread waits for a meeting at the start: the start thread runs. -/
theorem Cfg.NoMeetWait.init (m : μ) (s₀ : σ) (c₀ : C) :
    (Cfg.init (R := R) (E := E) m s₀ c₀).NoMeetWait := by
  intro t th r n v f ht e
  unfold Cfg.get at ht
  simp only [Cfg.init, List.find?_cons, List.find?_nil] at ht
  split at ht
  · cases ht; cases e
  · cases ht

/-- **A step's end keeps `NoMeetWait`** when the stepping thread's new status waits for no meeting
(`BarEndOk.not_meet`): a spawned child runs. -/
theorem Cfg.NoMeetWait.after (p : Prog σ μ ε E C R M) {k : Cfg σ μ E C R} (h : k.NoMeetWait)
    {i : Tid} {th : Thr σ μ E C R} (hth : k.get i = some th) (l : List E) (s' : σ)
    {nx : Next σ μ C R}
    (hnx : ∀ r n v f, nx.status th.next ≠ .blocked (.bar (.rdv (.gathered r n v f)))) :
    (k.after p i th l s' nx).NoMeetWait := by
  refine h.of_get fun t th' ht => ?_
  rw [Cfg.get_after p k hth] at ht
  split at ht
  · cases ht; exact .inr hnx
  · cases e : k.get t with
    | some u => rw [e] at ht; cases ht; exact .inl ⟨_, rfl, rfl⟩
    | none =>
      rw [e, Option.none_or] at ht
      have hm := (Next.find?_child ht).2
      cases nx with
      | spawn =>
        simp only [Next.child, List.mem_singleton] at hm
        subst hm; exact .inr fun _ _ _ _ e' => by cases e'
      | _ => simp [Next.child] at hm

/-- A wake-up of `i` to run keeps `NoMeetWait`. -/
theorem Cfg.NoMeetWait.unblock {k : Cfg σ μ E C R} (h : k.NoMeetWait) {i : Tid}
    {th : Thr σ μ E C R} (hth : k.get i = some th) (c : C) : (k.unblock i th c).NoMeetWait :=
  h.upd (Cfg.get_unblock k c hth) fun _ _ _ _ e => by cases e

/-- A join keeps `NoMeetWait`: the joiner runs, the joined thread keeps its status. -/
theorem Cfg.NoMeetWait.wake {k : Cfg σ μ E C R} (h : k.NoMeetWait) {i t : Tid}
    {th u : Thr σ μ E C R} (hth : k.get i = some th) (hu : k.get t = some u) (hit : i ≠ t)
    (c : C) : (k.wake i t th u c).NoMeetWait := by
  refine h.of_get fun j th' ht => ?_
  rw [Cfg.get_wake k c hth hu hit] at ht
  split at ht
  · cases ht; exact .inr fun _ _ _ _ e => by cases e
  · split at ht
    · rename_i hj; subst hj; cases ht; exact .inl ⟨u, hu, rfl⟩
    · exact .inl ⟨th', ht, rfl⟩

/-- A detach keeps `NoMeetWait`: the detacher runs, the detached thread keeps its status. -/
theorem Cfg.NoMeetWait.detachT {k : Cfg σ μ E C R} (h : k.NoMeetWait) {i t : Tid}
    {th u : Thr σ μ E C R} (hth : k.get i = some th) (hu : k.get t = some u) (hti : t ≠ i)
    (c : C) : (k.detachT i t th u c).NoMeetWait := by
  refine h.of_get fun j th' ht => ?_
  rw [Cfg.get_detachT_ne k c hth hu hti] at ht
  split at ht
  · cases ht; exact .inr fun _ _ _ _ e => by cases e
  · split at ht
    · rename_i hj; subst hj; cases ht; exact .inl ⟨u, hu, rfl⟩
    · exact .inl ⟨th', ht, rfl⟩

/-- **An answer to a barrier request other than a rendezvous request keeps `NoMeetWait`**: the
requester runs or waits for a phase, the others keep their statuses. -/
theorem Cfg.NoMeetWait.barMove {k k' : Cfg σ μ E C R} (h : k.NoMeetWait) {i : Tid}
    {th : Thr σ μ E C R} (hth : k.get i = some th) {r : BarReq C} (hr : ∀ q, r ≠ .rdv q)
    {l : List (Ev E M)} (hb : k.barMove (ε := ε) (M := M) i th r = some (.ret l (.ok (), k'))) :
    k'.NoMeetWait := by
  cases r with
  | new n st f eo =>
    simp only [Cfg.barMove, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
    obtain ⟨-, -, rfl⟩ := hb
    have hg : ∀ t, (k.create i th n st (f th.next) eo).get t = if t = i then
        some { th with kids := th.kids + 1, status := .run (f th.next) } else k.get t :=
      Cfg.get_upd_of (k := k) hth rfl
    exact h.upd hg fun _ _ _ _ e => by cases e
  | arrive b key c opt =>
    simp only [Cfg.barMove] at hb
    cases ho : k.bar? b with
    | none => simp [ho] at hb
    | some o =>
      simp only [ho] at hb
      cases harr : o.arrive i (opt.arr key) with
      | error why => simp [harr] at hb
      | ok o' =>
        simp only [harr, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
        obtain ⟨-, -, rfl⟩ := hb
        refine h.upd (Cfg.get_upd_status (k := k.setBar o') hth _) fun _ _ _ _ e => ?_
        simp only [ArrOpt.after] at e
        split at e <;> cases e
  | phase b n c =>
    simp only [Cfg.barMove] at hb
    cases ho : k.bar? b with
    | none => simp [ho] at hb
    | some o =>
      simp only [ho] at hb
      split at hb
      · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
        obtain ⟨-, -, rfl⟩ := hb
        exact h.unblock hth c
      · split at hb
        · simp at hb
        · cases hb
  | drop b kd c =>
    simp only [Cfg.barMove] at hb
    cases ho : k.bar? b with
    | none => simp [ho] at hb
    | some o =>
      simp only [ho] at hb
      cases hd : o.drop i with
      | error why => simp [hd] at hb
      | ok o' =>
        simp only [hd, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
        obtain ⟨-, -, rfl⟩ := hb
        exact h.upd (Cfg.get_upd_status (k := k.setBar o') hth _) fun _ _ _ _ e => by cases e
  | test b sel f =>
    simp only [Cfg.barMove] at hb
    cases ho : k.bar? b with
    | none => simp [ho] at hb
    | some o =>
      simp only [ho] at hb
      split at hb
      · simp at hb
      simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
      obtain ⟨-, -, rfl⟩ := hb
      exact h.unblock hth _
  | free b c =>
    simp only [Cfg.barMove] at hb
    cases ho : k.bar? b with
    | none => simp [ho] at hb
    | some o =>
      simp only [ho] at hb
      split at hb
      · simp at hb
      simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
      obtain ⟨-, -, rfl⟩ := hb
      exact h.unblock hth _
  | rdv q => exact (hr q rfl).elim

/-- **The barriers' ghost component** of the pool's logic, over specification indices `X`, for what
barrier phases carry `cy`: the join permissions and the barriers' ghost state; a thread's view is
its permissions and its slots, and a spawn passes the child some of both. -/
@[reducible] def barGhost (X : Type) (cy : BarCarry Blk Loc Cell Info) :
    PGhost X σ μ E C R Blk Loc Cell Info where
  St := Ghost X × BarGhost Blk Loc Cell Info
  V := Perms X × BarView Blk Loc Cell Info
  Gift := Perms X × BarView Blk Loc Cell Info
  ix g := g.1.ix
  view g t := (g.1.perms t, g.2.view t)
  start x₀ := (Ghost.start fun _ => x₀, BarGhost.empty)
  empty := (Perms.empty, BarView.empty)
  Ok g k := HoldOk g.1 k ∧ BarsOk g.2 k ∧ k.NoMeetWait ∧ CarryOk cy g.2 k
  Hold g k := barsHeld g.2 k
  Fresh _ v n := v.1 n = none
  GiftOk v q := q.1.Sub v.1 ∧ q.2.Sub v.2
  parent v n x q := ((v.1.without q.1).add n x, v.2.without q.2)
  child q := q
  spawn g i n x q := (g.1.spawn i n x q.1, g.2.give n q.2)
  Joins v t xt := v.1 t = some xt
  joined v t := (v.1.erase t, v.2)
  join g _ t := (g.1.join t, g.2)
  detached v t := (v.1.erase t, v.2)
  detach g _ t := (g.1.join t, g.2)
  EndOk _ v nx := BarEndOk v.2 nx
  ReqA := barRequestAssn cy.carryIn
  Ob := barObligation cy
  start_ok x₀ m s₀ c₀ :=
    ⟨(barGhost_start_ok (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) x₀ m s₀ c₀).1,
      (barGhost_start_ok x₀ m s₀ c₀).2, Cfg.NoMeetWait.init m s₀ c₀, CarryOk.init m s₀ c₀⟩
  start_ix _ _ := rfl
  start_view _ := by simp
  start_hold _ _ _ _ := rfl
  hold_bars _ _ _ h := barsHeld_congr h fun _ _ => barHeld_congr rfl
      (Cfg.bar?_of_bars h _) fun _ _ => rfl
  fresh _ _ _ _ _ h _ _ hn := by simp [Ghost.perms, h.1.hold_none hn]
  ok_step p po _ _ _ _ _ _ _ _ hok _ _ hth hst hr hf hch hend :=
    have h := barGhost_ok_step p po ⟨hok.1, hok.2.1⟩ hth hst hr hf hch (BarEndOk.core hend)
    ⟨h.1, h.2, hok.2.2.1.after p hth _ _ (hend.not_meet _), hok.2.2.2.of_bars rfl⟩
  ok_spawn p po _ _ _ _ _ _ _ _ _ _ _ _ _ hok _ hids hth hst hr hq :=
    have h := barGhost_ok_spawn p po ⟨hok.1, hok.2.1⟩ hids hth hst hr hq
    ⟨h.1, h.2, hok.2.2.1.after p hth _ _ fun _ _ _ _ e => (by cases e),
      hok.2.2.2.give _ _ fun _ => Cfg.bar?_of_bars rfl _⟩
  view_spawn _ _ _ _ _ _ _ hok hth _ hn hq :=
    barGhost_view_spawn ⟨hok.1, hok.2.1⟩ (Cfg.has_of_get hth) hn hq
  ix_spawn _ _ _ _ _ _ := rfl
  hold_spawn _ _ n _ q _ := barsHeld_give n q.2 rfl
  join_ix _ _ _ _ _ _ hj := (Ghost.perms_eq_some hj).2
  join_live _ _ _ _ _ hok _ hj :=
    let ⟨_, hti, u, hu, huj⟩ := hok.1 _ _ (Ghost.perms_eq_some hj).1
    ⟨hti, u, hu, huj⟩
  join_one _ _ _ _ _ _ _ _ hi hj :=
    Option.some.inj ((Ghost.perms_eq_some hi).1.symm.trans (Ghost.perms_eq_some hj).1)
  ok_join _ _ _ _ _ _ _ _ _ hok _ _ hth hst hu hus _ hj :=
    have h := barGhost_ok_join ⟨hok.1, hok.2.1⟩ hth hst hu hus hj
    ⟨h.1, h.2, hok.2.2.1.wake hth hu (join_ne hth hst hu hus) _, hok.2.2.2.of_bars rfl⟩
  view_join _ _ _ _ _ _ _ _ _ _ _ hj := ⟨(barGhost_view_join hj).1, fun j hji _ => (barGhost_view_join hj).2 j hji⟩
  ix_join _ _ _ := rfl
  hold_join _ _ _ _ := rfl
  ok_wake _ _ _ _ _ _ hok _ _ hth hst _ :=
    have h := barGhost_ok_wake ⟨hok.1, hok.2.1⟩ hth hst
    ⟨h.1, h.2, hok.2.2.1.unblock hth _, hok.2.2.2.of_bars rfl⟩
  ok_detach _ _ _ _ _ _ _ _ hok _ _ hth hst hu _ _ hJ :=
    have h := barGhost_ok_detach ⟨hok.1, hok.2.1⟩ hth hst hu hJ
    ⟨h.1, h.2, hok.2.2.1.detachT hth hu (hok.1 _ _ (Ghost.perms_eq_some hJ).1).2.1 _,
      hok.2.2.2.of_bars (by simp)⟩
  view_detach _ _ _ _ _ _ hj := barGhost_view_join hj
  ix_detach _ _ _ := rfl
  hold_detach _ _ _ _ := rfl
  bar_step _ _ _ hob _ _ _ _ _ _ _ hok _ _ hth hst hb _ hth' _ _ _ _ ha := by
    obtain ⟨g', h1, h2, -, h3, h4⟩ := barGhost_bar_step hob ⟨hok.1, hok.2.1⟩ hok.2.2.2 hth hst hb
      hth' ha
    exact ⟨g', ⟨h1.1, h1.2.1, hok.2.2.1.barMove hth (barRequestAssn_not_rdv ha) hb, h1.2.2⟩, h2, h3,
      h4⟩
  bar_fault _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hok _ _ hth hst ha hb :=
    barGhost_bar_fault ⟨hok.1, hok.2.1, hok.2.2.1⟩ hth hst ha hb

end Component

/-! ## The barrier logic: the pool's at the barriers' component -/

/-- **A pool specification with barriers**, over specification indices `X`: the pool's
specification at the barriers' component (`barGhost`). A thread's view is its join permissions and
its slots; its step ends as `BarEndOk` says (`ends`); the leave is what it owes the barrier's moves
(`ob`, `barObligation`), for what barrier phases carry `cy` (`BarCarry.none` by default). Its front
end is `BarSpec` (`BarSpec.toBarPSpec`). -/
abbrev BarPSpec (p : Prog σ μ ε E C R M) (X : Type)
    (cy : BarCarry Blk Loc Cell Info := BarCarry.none) :=
  PSpec p X (barGhost (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) X cy)

/-- **The pool invariant with barriers**: the pool's at the barriers' component, at join
permissions `g` and barrier ghost state `bg`. -/
abbrev BarPInv {cy : BarCarry Blk Loc Cell Info} (sp : BarPSpec p X cy) (po : POrc) (g : Ghost X) (bg : BarGhost Blk Loc Cell Info)
    (k : Cfg σ μ E C R) : Prop :=
  PInv sp po (g, bg) k

section Front

variable {Inv : Tid → X → Perms X → BarView Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E}
  {Post : Tid → X → R → SAssn Blk Loc Cell Info σ E}
  {Wt : Tid → X → Perms X → BarView Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E}
  {cy : BarCarry Blk Loc Cell Info}

/-- A step's end as `barNextAssn` says ends as `BarEndOk` says. -/
theorem barNextAssn_barEndOk {L : Lens σ μ} {i : Tid} {x : X} {P : Perms X}
    {V : BarView Blk Loc Cell Info}
    {nx : Next σ μ C R} {o : Orc} {s : σ} {h : List E} {a : Res Blk Loc Cell Info}
    (hn : barNextAssn Inv Post Wt cy.carryIn L i x P V nx o s h a) : BarEndOk V nx := by
  cases nx with
  | spawn => trivial
  | cont => exact hn.1
  | done => exact hn.1
  | block => exact hn.1

/-- **`barNextAssn` is the component's assertion after a step's end** (`nxK` at `barGhost`), with
the step's end condition besides. -/
theorem barNextAssn_nxK {L : Lens σ μ} {i : Tid} {x : X} {P : Perms X}
    {V : BarView Blk Loc Cell Info}
    {nx : Next σ μ C R} {o : Orc} {s : σ} {h : List E} {a : Res Blk Loc Cell Info}
    (hn : barNextAssn Inv Post Wt cy.carryIn L i x P V nx o s h a) :
    nxK (barGhost X cy) L (fun i x v c => Inv i x v.1 v.2 c) Post (fun i x v w => Wt i x v.1 v.2 w)
      i x (P, V) nx o s h a := by
  cases nx with
  | spawn c₀ s₀ f kd =>
    cases kd <;> intro n o' hn' hP <;> obtain ⟨x', Q, W, hQ, hW, hA⟩ := hn n o' hn' hP <;>
      exact ⟨x', (Q, W), ⟨hQ, hW⟩, hA⟩
  | cont c => exact hn.2
  | done r => exact hn.2
  | block w =>
    rcases w with ⟨t, f⟩ | ⟨q, c⟩ | (⟨n, st, f⟩ | ⟨b, key, c⟩ | ⟨b, n, c⟩ | ⟨b, c⟩) <;>
      exact hn.2

end Front

/-- **The pool specification of a `BarSpec`**: its assertions at a view split into permissions and
slots; the step triples' postconditions without the end condition, which gives `ends`; stability at
every status from that of each assertion (`barStatusAssn_stable`); the leave as `ob`. -/
def BarSpec.toBarPSpec (sp : BarSpec p X) : BarPSpec p X sp.carry where
  S := sp.S
  Inv i x v c := sp.Inv i x v.1 v.2 c
  Post := sp.Post
  Wt i x v w := sp.Wt i x v.1 v.2 w
  QE i x v c := sp.QE i x v.1 v.2 c
  D := sp.D
  G := sp.G
  triple i x v c := (sp.triple i x v.1 v.2 c).post fun _ _ _ _ _ ⟨a₁, a₂, h12, hS, hB⟩ =>
    ⟨a₁, a₂, h12, hS, barNextAssn_nxK (cy := sp.carry) hB⟩
  guar i x v c o s h l r s' hwf hown hr := sp.guar i x v.1 v.2 c o s h l r s' hwf hown hr
  stable i j hij x v st o s h a m' hg hwf hv hst := by
    have key := barStatusAssn_stable sp (x := x) (P := v.1) (V := v.2) (o := o)
        (hs := h) hij hg hwf hv st
    rcases st with c | r | (⟨t, f⟩ | ⟨q, c⟩ | (⟨n, st, f⟩ | ⟨b, key', c⟩ | ⟨b, n, c⟩ | ⟨b, c⟩)) <;>
      exact key hst
  join i x v t f xt r o s h o' s' h' a hJ ha := sp.join i x v.1 v.2 t f xt r o s h o' s' h' a hJ ha
  wake i x v q c o s h a hq ha := sp.wake i x v.1 v.2 q c o s h a hq ha
  ends i x v c o s h l nx s' hwf hown hr := by
    have hw := (sp.triple i x v.1 v.2 c emp).le_wp o s h ⟨hwf, by rw [emp_sep]; exact hown⟩
    rw [SemM.wp_eq, hr] at hw
    obtain ⟨-, hown'⟩ := hw
    exact own_elim hown' fun _ hr => sep_elim_right hr fun _ hb => sep_elim_right hb
      fun _ ha => barNextAssn_barEndOk (cy := sp.carry) ha
  ob i x v b n c sl π o s h a hv Ws G hG hC ha :=
    sp.leave i x v.1 v.2 b n c sl π o s h a hv Ws G hG hC ha

/-! ### Adequacy and safety, from the pool's -/

variable {cy : BarCarry Blk Loc Cell Info}

/-- **The invariant at the start** of a pool of one thread, of index `x₀`, holding no slot: its
precondition next to the shared resource (`PInv.init`). -/
theorem BarPInv.init (sp : BarPSpec p X cy) (po : POrc) {m : μ} {s₀ : σ} {c₀ : C} (x₀ : X) (hwf : Wf m)
    (h : own (sp.S m ∗ sp.Inv .root x₀ (Perms.empty, BarView.empty) c₀ (po.thr .root)
      (p.L.set m s₀) []) m) :
    BarPInv sp po (Ghost.start fun _ => x₀) BarGhost.empty (Cfg.init (E := E) m s₀ c₀) :=
  PInv.init sp po x₀ hwf h

/-- **Adequacy**: the invariant holds at every configuration reached by any interleaving, at ghost
states that keep the indices of the threads of the start (`adequacy`). -/
theorem BarPSpec.adequacy (sp : BarPSpec p X cy) {po : POrc} {g₀ : Ghost X}
    {bg₀ : BarGhost Blk Loc Cell Info} {k₀ k : Cfg σ μ E C R} {l : List (Ev E M)}
    (h₀ : BarPInv sp po g₀ bg₀ k₀) (hr : Reach p po k₀ l k) :
    ∃ g bg, BarPInv sp po g bg k ∧ ∀ j ∈ k₀.thr.map Thr.id, g.ix j = g₀.ix j :=
  let ⟨g, hk, hix⟩ := _root_.FVM.Concurrency.adequacy sp h₀ hr
  ⟨g.1, g.2, hk, hix⟩

/-- **A finished thread satisfies its postcondition** in every configuration reached, until it is
joined, at its index: the start's for a thread of the start (`adequacy_done`). -/
theorem BarPSpec.adequacy_done (sp : BarPSpec p X cy) {po : POrc} {g₀ : Ghost X}
    {bg₀ : BarGhost Blk Loc Cell Info} {k₀ k : Cfg σ μ E C R} {l : List (Ev E M)}
    (h₀ : BarPInv sp po g₀ bg₀ k₀) (hr : Reach p po k₀ l k) {j : Tid} {th : Thr σ μ E C R} {v : R}
    (hth : k.get j = some th) (hd : th.status = .done v) (hj : th.joined = false) :
    ∃ x, (j ∈ k₀.thr.map Thr.id → x = g₀.ix j) ∧
      own (sp.Post j x v (po.thr j) (k.stateOf p th) th.hist) k.mem :=
  _root_.FVM.Concurrency.adequacy_done sp h₀ hr hth hd hj

/-- **Safety**: a thread error reached by any interleaving satisfies the erring thread's error
assertion for the step it took (`safety`): at join permissions `g` and barrier ghost state `bg` at
which the configuration it erred in satisfies the invariant, the thread runs at control `c`, its
step from there ends in the error, and its error assertion at its index and view holds, for some
owned resource. -/
theorem BarPSpec.safety (sp : BarPSpec p X cy) {po : POrc} {g₀ : Ghost X}
    {bg₀ : BarGhost Blk Loc Cell Info} {k₀ k k' : Cfg σ μ E C R} {l l' : List (Ev E M)}
    (h₀ : BarPInv sp po g₀ bg₀ k₀) (hr : Reach p po k₀ l k) {i : Tid} {e : ε}
    (he : MoveFault p po k i l' (.err e) k') :
    ∃ (g : Ghost X) (bg : BarGhost Blk Loc Cell Info) (th : Thr σ μ E C R) (c : C) (lt : List E)
      (s : σ) (b : Res Blk Loc Cell Info), BarPInv sp po g bg k ∧ k.get i = some th ∧
      th.status = .run c ∧ (p.step i c).run (po.thr i) (k.stateOf p th) = .ret lt (.error e, s) ∧
      sp.QE i (g.ix i) (g.perms i, bg.view i) c e s (th.hist ++ lt) b :=
  let ⟨⟨g, bg⟩, th, c, lt, s, b, hk, hth, hst, hrun, hb⟩ :=
    _root_.FVM.Concurrency.safety sp h₀ hr he
  ⟨g, bg, th, c, lt, s, b, hk, hth, hst, hrun, hb⟩

/-- **Safety by kind**: under `kindQE` for the program's classifier, a thread error reached has an
allowed kind (`safety_kind`). -/
theorem BarPSpec.safety_kind (sp : BarPSpec p X cy) {tp : SEAssn Blk Loc Cell Info ε σ E}
    (hQE : ∀ i x v c, sp.QE i x v c = kindQE p.kind tp) {po : POrc} {g₀ : Ghost X}
    {bg₀ : BarGhost Blk Loc Cell Info} {k₀ k k' : Cfg σ μ E C R} {l l' : List (Ev E M)}
    (h₀ : BarPInv sp po g₀ bg₀ k₀) (hr : Reach p po k₀ l k) {i : Tid} {e : ε}
    (he : MoveFault p po k i l' (.err e) k') : (p.kind e).allowed = true :=
  _root_.FVM.Concurrency.safety_kind sp hQE h₀ hr he

/-- **No join fault is reached** by any interleaving (`no_join_fault`). -/
theorem BarPSpec.no_join_fault (sp : BarPSpec p X cy) {po : POrc} {g₀ : Ghost X}
    {bg₀ : BarGhost Blk Loc Cell Info} {k₀ k k' : Cfg σ μ E C R} {l l' : List (Ev E M)}
    (h₀ : BarPInv sp po g₀ bg₀ k₀) (hr : Reach p po k₀ l k) {i t : Tid}
    {why : JoinFail} (he : MoveFault p po k i l' (.join t why) k') : False :=
  _root_.FVM.Concurrency.no_join_fault sp h₀ hr he

/-- **No barrier fault is reached** by any interleaving, a stuck pool's included: the component's
moves do not fault from a request assertion (`barGhost_bar_fault`, `no_bar_fault`). -/
theorem BarPSpec.no_bar_fault (sp : BarPSpec p X cy) {po : POrc} {g₀ : Ghost X}
    {bg₀ : BarGhost Blk Loc Cell Info} {k₀ k k' : Cfg σ μ E C R} {l l' : List (Ev E M)}
    (h₀ : BarPInv sp po g₀ bg₀ k₀) (hr : Reach p po k₀ l k) {i b : Tid} {why : BarFail}
    (he : MoveFault p po k i l' (.bar b why) k') : False :=
  _root_.FVM.Concurrency.no_bar_fault sp h₀ hr he

/-- **Every fault reached is a thread error of an allowed kind**, under `kindQE` for the program's
classifier (`fault_kind`). -/
theorem BarPSpec.fault_kind (sp : BarPSpec p X cy) {tp : SEAssn Blk Loc Cell Info ε σ E}
    (hQE : ∀ i x v c, sp.QE i x v c = kindQE p.kind tp) {po : POrc} {g₀ : Ghost X}
    {bg₀ : BarGhost Blk Loc Cell Info} {k₀ k k' : Cfg σ μ E C R} {l l' : List (Ev E M)}
    (h₀ : BarPInv sp po g₀ bg₀ k₀) (hr : Reach p po k₀ l k) {i : Tid} {f : Fault ε}
    (he : MoveFault p po k i l' f k') : ∃ e, f = .err e ∧ (p.kind e).allowed = true :=
  _root_.FVM.Concurrency.fault_kind sp hQE h₀ hr he

/-- **The scheduler-driven run is safe** (`run_safe`). -/
theorem BarPSpec.run_safe (sp : BarPSpec p X cy) {tp : SEAssn Blk Loc Cell Info ε σ E}
    (hQE : ∀ i x v c, sp.QE i x v c = kindQE p.kind tp) {g₀ : Ghost X}
    {bg₀ : BarGhost Blk Loc Cell Info} {k₀ k' : Cfg σ μ E C R} (po : POrc)
    (h₀ : BarPInv sp po g₀ bg₀ k₀) {l : List (Ev E M)} {i : Tid} {f : Fault ε}
    (h : run p po k₀ = .ret l (.error (i, f), k')) : ∃ e, f = .err e ∧ (p.kind e).allowed = true :=
  _root_.FVM.Concurrency.run_safe sp hQE po h₀ h

/-- **A program the barrier logic proves safe reports no UB**, under arbitrary continuation and
for every model of runs (`safe_no_report`). -/
theorem BarPSpec.safe_no_report (sp : BarPSpec p X cy) {tp : SEAssn Blk Loc Cell Info ε σ E}
    (hQE : ∀ i x v c, sp.QE i x v c = kindQE p.kind tp) {po : POrc} {g₀ : Ghost X}
    {bg₀ : BarGhost Blk Loc Cell Info} {k₀ : Cfg σ μ E C R} (h₀ : BarPInv sp po g₀ bg₀ k₀)
    (Mdl : RunModel (Ev E M)) : ¬ PostUB.Reports .arb Mdl p po k₀ :=
  _root_.FVM.Concurrency.safe_no_report sp hQE h₀ Mdl

end FVM.Concurrency
