import FVM.Libraries.Concurrency.Pool.Barrier.Basic
import FVM.Libraries.Concurrency.Pool.Blind
import FVM.Tests.Concurrency.Pool.Toy

/-!
# Tests of the barrier object and of the pool's barrier moves

* **The object** (`Bar.arrive`, `Bar.drop`): a phase completes when its arrivals and the members
  gone reach the count, and never reopens; a strict barrier faults on a key that differs and, when
  it keeps exit order, on a member gone while another arrives; a member that arrives without
  waiting and then goes counts once in that phase, by its arrival, and as gone from the next one;
  the first count an arrival names is the phase's, and another count in the phase is a fault; a
  count named is met by arrivals alone, members gone counting toward the expected number only; a
  synchronising drop and a count named at one phase meet without a fault, and the barrier keeps the
  phases whose count was named (`Bar.named`), from which a leave reads which drops it follows
  (`Bar.dropsFrom`).
* **The pool**, over the toy's memory (`FVM.Tests.Concurrency.Pool.Toy`, one state that every
  access reads and writes at once), with every interleaving explored (`explore`): a barrier that
  is not strict, for two members and two phases, releases its members at each phase; a read after
  a barrier sees the value another member wrote before it; a strict barrier whose members disagree
  on the key is undefined behaviour in every interleaving, and one of whose members drops while the
  other arrives faults against its exit order in every interleaving, a fault of kind
  `unsupported`, not undefined behaviour, under the default kinds of the pool's faults; under kinds
  that make every barrier fault `ub`, that breach is `ub` in every interleaving, and under kinds
  that make a pool stuck at a strict barrier `unsupported`, the deadlock below is, while the key
  mismatch stays `ub`; a member's drop releases a barrier that is not strict (a
  synchronising drop), and the drop's event carries the phase and the kind; a strict barrier whose
  members agree and drop at their end (unsynchronised drops) runs to its end; one without exit
  order lets a member go while the other waits, which releases it, also when the member that goes
  has detached itself;
  a phase completes with an arrival that does not wait, with one that synchronises with nothing
  (its event carries the kind), and at a count an arrival names, two counts that differ being
  undefined behaviour; a pool stuck at a strict barrier is undefined behaviour, at a barrier that
  is not strict a stop; a barrier's id is its creator's next child, and the next spawn's id the
  one after (`Thr.next`).
* **The closure under common-thread re-orderings covers barriers**
  (`reinterleaveClosed_sameCommon`), on a program blind to the memory that creates a barrier, spawns
  a thread and has both arrive: under the default kinds, for a start whose runs have no fault
  against a barrier's exit order after a `ub` fault (`NoUnsupportedBarAfterUB`, taken as a
  hypothesis: the program requests barriers, so `NoPoolEndAfterUB.of_noBarReq` does not give it; it is
  `NoPoolEndAfterUB` under the default kinds); under kinds that make every barrier fault `ub`, from
  the start with no hypothesis (`NoPoolEndAfterUB.of_kinds_ub`).

The explorer reports the interleavings its bound on moves cuts (`Toy.Runs`), and `allEnd` checks
that it cut none.
-/

namespace FVM.Tests.Concurrency.Pool.Barrier.Basic

open FVM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy
open FVM.Tests.Concurrency.Pool.Toy (acc mem₀ orc Runs)

/-! ## The object -/

/-- An arrival with key `[5]`, naming no count. -/
def a5 : BarArr := { key := [5] }

/-- An arrival with key `[6]`, naming no count. -/
def a6 : BarArr := { key := [6] }

/-- An arrival with key `[5]`, naming the count `n`. -/
def a5n (n : Nat) : BarArr := { key := [5], need := some n }

/-- A strict barrier for two members. -/
def b2 : Bar := Bar.mk' [0] 2 true true

-- the first arrival waits, the second completes phase `0`
#guard (b2.arrive [1] a5).toOption.map (·.phase) == some 0
#guard ((b2.arrive [1] a5).toOption.bind (·.arrive [2] a5 |>.toOption)).map
  (fun o => (o.phase, o.arrived.length)) == some (1, 0)
-- a different key is a divergence
#guard ((b2.arrive [1] a5).toOption.map (·.arrive [2] a6)).map
  (fun r => match r with | .error .diverge => true | _ => false) == some true
-- a member gone while another arrives, in either order
#guard ((b2.arrive [1] a5).toOption.map (·.drop [2])).map
  (fun r => match r with | .error .exit => true | _ => false) == some true
#guard ((b2.drop [2]).toOption.map (·.arrive [1] a5)).map
  (fun r => match r with | .error .exit => true | _ => false) == some true
-- not strict: a drop counts as an arrival, for this phase and every later one
#guard (((Bar.mk' [0] 2 false false).drop [2]).toOption.bind (·.arrive [1] a5 |>.toOption)).map
  (·.phase) == some 1
-- a member gone may not arrive again
#guard (((Bar.mk' [0] 2 false false).drop [2]).toOption.map (·.arrive [2] a5)).map
  (fun r => match r with | .error .gone => true | _ => false) == some true

/-- A strict barrier for two members without exit order: keys must agree, and a member that
goes releases the others. -/
def r2 : Bar := Bar.mk' [0] 2 true false

-- a member gone after another arrived completes the phase, in either order, with no fault
#guard ((r2.arrive [1] a5).toOption.bind (·.drop [2] |>.toOption)).map (·.phase) == some 1
#guard ((r2.drop [2]).toOption.bind (·.arrive [1] a5 |>.toOption)).map (·.phase) == some 1
-- the keys are still checked
#guard ((r2.arrive [1] a5).toOption.map (·.arrive [2] a6)).map
  (fun r => match r with | .error .diverge => true | _ => false) == some true

/-- A barrier that is not strict, for three members. -/
def n3 : Bar := Bar.mk' [0] 3 false false

/-- Run a list of operations from a barrier: an arrival (`some nd`, naming the count `nd`) or a
drop (`none`) by the thread given, stopping at the first fault. -/
def ops (o : Bar) : List (Tid × Option (Option Nat)) → Except BarFail Bar
  | [] => .ok o
  | (i, some nd) :: r => o.arrive i { key := [], need := nd } >>= (ops · r)
  | (i, none) :: r => o.drop i >>= (ops · r)

-- a member that arrives in a phase, then goes, counts once in that phase: `[1]` arrives without
-- waiting and goes, `[2]` arrives, and phase `0` still waits for `[3]`
#guard ((ops n3 [([1], some none), ([1], none), ([2], some none)]).toOption.map
  (fun o => (o.phase, o.arrived.length))) == some (0, 2)
-- `[3]`'s arrival completes it, and from phase `1` on the member gone counts as arrived
#guard ((ops n3 [([1], some none), ([1], none), ([2], some none), ([3], some none)]).toOption.map
  (·.phase)) == some 1
#guard ((ops n3 [([1], some none), ([1], none), ([2], some none), ([3], some none),
  ([2], some none), ([3], some none)]).toOption.map (·.phase)) == some 2
-- a member gone that had not arrived in the phase counts in it at once
#guard ((ops n3 [([1], none), ([2], some none), ([3], some none)]).toOption.map (·.phase)) == some 1
-- a member that arrived twice without waiting counts twice in the phase, then goes: the drop adds
-- nothing to the phase
#guard ((ops n3 [([1], some none), ([1], some none), ([1], none)]).toOption.map
  (·.phase)) == some 0
-- a complete phase has no arrival (`Bar.settle_arrived_of_full`), but may stay open: two drops at a
-- barrier for two complete phase `0`, and phase `1`, whose members are all gone, is complete with
-- no arrival; a barrier that expects no member is complete at phase `0`
#guard ((ops (Bar.mk' [0] 2 false false) [([1], none), ([2], none)]).toOption.map
  (fun o => (o.phase, o.full, o.arrived.length))) == some (1, true, 0)
#guard (Bar.mk' [0] 0 false false).full
-- a drop by a member that has not arrived is logged at the barrier's phase (`Bar.dropPhase`), also
-- when an arrival then names a count, which the phase meets with arrivals alone: `[3]` drops at
-- phase `0`, and `[1]`'s arrival naming one then completes phase `0` without the drop's count
#guard n3.dropPhase [3] == 0
#guard ((ops n3 [([3], none), ([1], some (some 1))]).toOption.map (·.phase)) == some 1
-- the barrier keeps the completed phases whose count an arrival named (`Bar.named`): phase `0`
-- above is one; phase `1`, completed by two arrivals naming no count and `[3]` gone, is not; phase
-- `2`, whose arrivals name two, is
#guard ((ops n3 [([3], none), ([1], some (some 1))]).toOption.map (·.named)) == some [0]
#guard ((ops n3 [([3], none), ([1], some (some 1)), ([1], some none), ([2], some none)]).toOption.map
  (·.named)) == some [0]
#guard ((ops n3 [([3], none), ([1], some (some 1)), ([1], some none), ([2], some none),
  ([1], some (some 2)), ([2], some (some 2))]).toOption.map (fun o => (o.phase, o.named))) ==
  some (3, [0, 2])
-- a synchronising drop and a named count meet without a fault, in either order
#guard ((ops n3 [([1], some (some 2)), ([3], none), ([2], some (some 2))]).toOption.map
  (fun o => (o.phase, o.named))) == some (1, [0])
-- which drops a leave follows (`Bar.dropsFrom`): with phases `0` and `1` named, a leave of either
-- follows none, and a leave of phase `2` the drops logged from phase `0` on, which first count at
-- `2`; with no phase named, a leave of phase `m` follows those logged at `m`
#guard [0, 1, 2].map ({ n3 with phase := 3, named := [0, 1] } : Bar).dropsFrom == [none, none, some 0]
#guard [0, 1, 2].map ({ n3 with phase := 3, named := [1] } : Bar).dropsFrom == [some 0, none, some 1]
#guard [0, 1, 2].map ({ n3 with phase := 3 } : Bar).dropsFrom == [some 0, some 1, some 2]
-- a barrier whose arrivals name no count keeps no named phase (`Bar.CountFree`): two phases
-- completed by two arrivals each leave `named` empty and the count unnamed
#guard (((Bar.mk' Tid.root 2 false false).arrive Tid.root { key := [0] }).toOption.bind
    (·.arrive (Tid.root.child 0) { key := [0] } |>.toOption) |>.bind
    (·.arrive Tid.root { key := [0] } |>.toOption) |>.bind
    (·.arrive (Tid.root.child 0) { key := [0] } |>.toOption)).map
    (fun o => (o.phase, o.named, o.need)) == some (2, [], none)
-- with exit order a drop is never late: it counts in the barrier's phase, and adds no member gone
-- late (`Bar.drop_late_of_exitOrd`)
example : (Bar.mk' [0] 2 false true).dropPhase [1] = (Bar.mk' [0] 2 false true).phase :=
  (Bar.drop_late_of_exitOrd (o' := { Bar.mk' [0] 2 false true with exited := [[1]] }) rfl rfl).1

/-- A barrier that expects four members. -/
def b4 : Bar := Bar.mk' [0] 4 false false

-- the phase's first arrival names a count of two: two arrivals complete the phase, and the next
-- phase's count is the expected four again
#guard ((b4.arrive [1] (a5n 2)).toOption.bind (·.arrive [2] (a5n 2) |>.toOption)).map
  (fun o => (o.phase, o.count)) == some (1, 4)
-- an arrival that names no count takes the phase's count
#guard ((b4.arrive [1] (a5n 2)).toOption.bind (·.arrive [2] a5 |>.toOption)).map
  (·.phase) == some 1
-- an arrival that names another count in the same phase is a fault
#guard ((b4.arrive [1] (a5n 2)).toOption.map (·.arrive [2] (a5n 3))).map
  (fun r => match r with | .error .count => true | _ => false) == some true
-- members gone do not count toward a count an arrival names: `[3]` and `[4]` go, `[1]` arrives
-- naming two, and the phase waits for a second arrival
#guard ((ops b4 [([3], none), ([4], none), ([1], some (some 2))]).toOption.map (·.phase)) == some 0
#guard ((ops b4 [([3], none), ([4], none), ([1], some (some 2)), ([2], some none)]).toOption.map
  (·.phase)) == some 1
-- they still count toward the expected number: the next phase completes with `[1]` and `[2]`
#guard ((ops b4 [([3], none), ([4], none), ([1], some (some 2)), ([2], some none),
  ([1], some none), ([2], some none)]).toOption.map (·.phase)) == some 2

/-! ## A toy language with barriers -/

/-- The toy's instructions, with barriers. -/
inductive BIns where
  | st (x v : Nat)
  | ld (r x : Nat)
  | spawn (r : Nat) (code : List BIns)
  | join (r t : Nat)
  | bnew (r n : Nat) (strict : Bool) (exitOrd : Bool := strict)
  | arrive (b key : Nat) (opt : ArrOpt := {})
  | drop (b : Nat) (kd : DropKind)
  | detachSelf
  | out (v : Nat)
  | test (r b : Nat) (sel : BarSel)
  | jnz (r pc : Nat)
  | free (b : Nat)

/-- A thread's control: its program, its program counter, its registers. A spawned thread starts
with its parent's registers, so it knows the barriers its parent created. -/
structure BCtl where
  code : List BIns
  pc : Nat := 0
  regs : List Nat := [0, 0, 0, 0]

def BCtl.next (c : BCtl) : BCtl := { c with pc := c.pc + 1 }
def BCtl.set (c : BCtl) (r v : Nat) : BCtl := { c with regs := c.regs.set r v }
def BCtl.get (c : BCtl) (r : Nat) : Nat := c.regs.getD r 0

/-- One instruction: one pool step. A barrier's id, like a thread's, is kept in a register by its
code (`Tid.enc`). The result of a thread is its register `3`. -/
def bstep (i : Tid) (c : BCtl) : SemM TErr TM Nat (Next TM TM BCtl Nat) :=
  match c.code[c.pc]? with
  | none => pure (.done (c.get 3))
  | some (.st x v) => do acc (.store (0, x) v); pure (.cont c.next)
  | some (.ld r x) => do let v ← acc (.load (0, x)); pure (.cont (c.next.set r v))
  | some (.spawn r code) => do
      let s ← get
      pure (.spawn { code, regs := c.regs } s fun n => c.next.set r n.enc)
  | some (.join r t) => pure (.block (.join (Tid.dec (c.get t)) fun v => c.next.set r v))
  | some (.bnew r n s eo) => pure (.block (.bar (.new n s (fun b => c.next.set r b.enc) eo)))
  | some (.arrive b key opt) =>
    pure (.block (.bar (.arrive (Tid.dec (c.get b)) [key] c.next opt)))
  | some (.drop b kd) => pure (.block (.bar (.drop (Tid.dec (c.get b)) kd c.next)))
  | some (.test r b sel) =>
    pure (.block (.bar (.test (Tid.dec (c.get b)) sel fun a => c.next.set r (if a then 1 else 0))))
  | some (.jnz r pc) => pure (.cont (if c.get r = 0 then c.next else { c with pc }))
  | some (.free b) => pure (.block (.bar (.free (Tid.dec (c.get b)) c.next)))
  | some .detachSelf => pure (.block (.detach i c.next))
  | some (.out v) => do SemM.emit v; pure (.cont c.next)

/-- The toy program with barriers. -/
def bprog : Prog TM TM TErr Nat BCtl Nat Unit := { L := Lens.self TM, step := bstep }

/-- The main thread alone at `code`. -/
def bstart (code : List BIns) : Cfg TM TM Nat BCtl Nat :=
  { mem := mem₀, thr := [{ id := .root, st := mem₀, status := .run { code } }] }

/-- Every interleaving of the program `pr` (`bprog` by default) within `fuel` moves (`Runs`): the
outcome of each one that ended, the threads' results (`none` for a thread not finished) and the
fault, if any; and the number of those that `fuel` moves did not bring to their end. -/
def explore (fuel : Nat) (k : Cfg TM TM Nat BCtl Nat)
    (pr : Prog TM TM TErr Nat BCtl Nat Unit := bprog) :
    Runs (List (Option Nat) × Option (Fault TErr)) :=
  match fuel, k.readyList with
  | _, [] => ⟨[(k.thr.map res, none)], 0⟩
  | 0, _ => ⟨[], 1⟩
  | n + 1, rs => Runs.join <| rs.map fun i =>
    match move pr (orc []) k i with
    | some (.ret _ (.ok (), k')) => explore n k' pr
    | some (.ret _ (.error f, k')) => ⟨[(k'.thr.map res, some f)], 0⟩
    | _ => ⟨[], 1⟩
where
  res (th : Thr TM TM Nat BCtl Nat) : Option Nat :=
    match th.status with
    | .done r => some r
    | _ => none

/-- Every interleaving of `code` under the program `pr` (`bprog` by default), from the main thread
alone, ends within 60 moves (none cut) as `ok` says, and there is one. -/
def allEnd (code : List BIns) (ok : List (Option Nat) × Option (Fault TErr) → Bool)
    (pr : Prog TM TM TErr Nat BCtl Nat Unit := bprog) : Bool :=
  let os := explore 60 (bstart code) pr
  !os.ended.isEmpty && os.all ok

/-- The barrier the main thread creates first: its first creation. -/
def bar0 : Tid := Tid.root.child 0

/-! ## Barriers in the pool -/

-- A barrier that is not strict, for the main thread and its child, two phases each: every
-- interleaving ends with both finished, no fault.
#guard allEnd [.bnew 0 2 false, .spawn 1 [.arrive 0 0, .arrive 0 0], .arrive 0 0, .arrive 0 0,
  .join 2 1] fun o => o == ([some 0, some 0], none)

-- A write before a barrier is seen after it: the child writes `1` at cell `0` then arrives; the
-- main thread arrives, then reads cell `0` (into its result): it reads `1` in every interleaving.
#guard allEnd [.bnew 0 2 false, .spawn 1 [.st 0 1, .arrive 0 0], .arrive 0 0, .ld 3 0, .join 2 1]
  fun o => o == ([some 1, some 0], none)

-- A strict barrier whose members disagree on the key: undefined behaviour in every interleaving,
-- a divergence fault on the main thread's first barrier.
#guard allEnd [.bnew 0 2 true, .spawn 1 [.arrive 0 1], .arrive 0 0, .join 2 1]
  fun o => o.2 == some (.bar bar0 .diverge)

-- A strict barrier one of whose members drops while the other arrives: a fault against its exit
-- order in every interleaving, whichever of the two moves first.
#guard allEnd [.bnew 0 2 true, .spawn 1 [.drop 0 .unsync], .arrive 0 0, .join 2 1]
  fun o => o.2 == some (.bar bar0 .exit)

-- That fault is of kind `unsupported` under the default kinds of the pool's faults, not undefined
-- behaviour: the run leaves what the model describes. The divergence at the same barrier is of kind
-- `ub`.
#guard allEnd [.bnew 0 2 true, .spawn 1 [.drop 0 .unsync], .arrive 0 0, .join 2 1]
  fun o => o.2.map (·.kind bprog.kind bprog.poolKinds) == some .unsupported
#guard allEnd [.bnew 0 2 true, .spawn 1 [.arrive 0 1], .arrive 0 0, .join 2 1]
  fun o => o.2.map (·.kind bprog.kind bprog.poolKinds) == some .ub

/-- The toy program for a language whose definition makes a member's end while another waits at
the barrier undefined behaviour: every barrier fault is of kind `ub`. -/
def bprogU : Prog TM TM TErr Nat BCtl Nat Unit :=
  { bprog with poolKinds := { bar := fun _ => .ub } }

/-- The toy program for a language whose definition leaves a pool stuck at a strict barrier to what
the model does not describe: that fault is of kind `unsupported`, the others of their default
kinds. -/
def bprogS : Prog TM TM TErr Nat BCtl Nat Unit :=
  { bprog with
    poolKinds := { bar := fun why => if why = .stuck then .unsupported else why.defaultKind } }

-- Under `bprogU`, the same breach of exit order is undefined behaviour in every interleaving.
#guard allEnd [.bnew 0 2 true, .spawn 1 [.drop 0 .unsync], .arrive 0 0, .join 2 1]
  (fun o => o.2 == some (.bar bar0 .exit) &&
    o.2.map (·.kind bprogU.kind bprogU.poolKinds) == some .ub) bprogU

-- The same barrier, not strict, whose child makes a synchronising drop: the child's drop counts as
-- its arrival, and the main thread is released.
#guard allEnd [.bnew 0 2 false, .spawn 1 [.drop 0 .sync], .arrive 0 0, .join 2 1]
  fun o => o == ([some 0, some 0], none)

-- The child's drop event carries the phase it drops in, `0`, and its kind.
#guard (match run bprog (orc []) (bstart [.bnew 0 2 false, .spawn 1 [.drop 0 .sync], .arrive 0 0,
    .join 2 1]) with
  | .ret l _ => l.any fun e => match e.2 with
    | .drop _ 0 .sync => true
    | _ => false
  | .div _ => false)

-- A strict barrier whose members agree and drop at their end, with unsynchronised drops: both
-- arrive with the same key, then leave the members, and every interleaving runs to its end.
#guard allEnd [.bnew 0 2 true, .spawn 1 [.arrive 0 5, .drop 0 .unsync], .arrive 0 5,
  .drop 0 .unsync, .join 2 1] fun o => o == ([some 0, some 0], none)

-- A strict barrier without exit order, whose child arrives at phase `0` and then leaves the
-- members, while the main thread arrives twice: the child's drop counts as its arrival at phase
-- `1`, and every interleaving runs to its end, with no fault; with exit order, the same program
-- faults `exit` in every interleaving.
#guard allEnd [.bnew 0 2 true false, .spawn 1 [.arrive 0 5, .drop 0 .unsync], .arrive 0 5,
  .arrive 0 6, .join 2 1] fun o => o == ([some 0, some 0], none)
#guard allEnd [.bnew 0 2 true, .spawn 1 [.arrive 0 5, .drop 0 .unsync], .arrive 0 5, .arrive 0 6,
  .join 2 1] fun o => o.2 == some (.bar bar0 .exit)

-- A detached child that leaves the members at its end, as a launched thread does (`exitDrop`):
-- it arrives at phase `0`, detaches itself and drops; the main thread arrives twice and joins
-- nobody. The drop releases the main thread at phase `1`, and every interleaving runs to its end
-- with no fault.
#guard allEnd [.bnew 0 2 true false, .spawn 1 [.arrive 0 5, .detachSelf, .drop 0 .unsync],
  .arrive 0 5, .arrive 0 6] fun o => o == ([some 0, some 0], none)

-- A producer that does not wait: the child writes `1` at cell `0`, arrives without waiting and
-- ends; the main thread arrives, waits, then reads cell `0`: it reads `1` in every interleaving.
#guard allEnd [.bnew 0 2 false, .spawn 1 [.st 0 1, .arrive 0 0 { wait := false }], .arrive 0 0,
  .ld 3 0, .join 2 1] fun o => o == ([some 1, some 0], none)

-- An arrival that synchronises with nothing: its event carries its kind, and the phase completes
-- as with any arrival.
#guard allEnd [.bnew 0 2 false, .spawn 1 [.arrive 0 0 { kd := .unsync }], .arrive 0 0, .join 2 1]
  fun o => o == ([some 0, some 0], none)
#guard (match run bprog (orc []) (bstart [.bnew 0 2 false, .spawn 1 [.arrive 0 0 { kd := .unsync }],
    .arrive 0 0, .join 2 1]) with
  | .ret l _ => l.any fun e => e.1 == [1] && match e.2 with
    | .arrive _ 0 .unsync _ => true
    | _ => false
  | .div _ => false)

-- A count named per phase: a barrier that expects three members, whose two arrivals name a count
-- of two, completes its phase; two counts that differ are undefined behaviour in every
-- interleaving.
#guard allEnd [.bnew 0 3 false, .spawn 1 [.arrive 0 0 { need := some 2 }],
  .arrive 0 0 { need := some 2 }, .join 2 1] fun o => o == ([some 0, some 0], none)
#guard allEnd [.bnew 0 3 false, .spawn 1 [.arrive 0 0 { need := some 2 }],
  .arrive 0 0 { need := some 3 }, .join 2 1] fun o => o.2 == some (.bar bar0 .count)

-- A deadlock at a strict barrier: the child ends without arriving or dropping, the main thread
-- waits for a phase that never completes; the pool is stuck, which is undefined behaviour under the
-- default kinds.
#guard allEnd [.bnew 0 2 true, .spawn 1 [], .arrive 0 0, .join 2 1]
  fun o => o.2 == some (.bar bar0 .stuck) && o.2.map (·.kind bprog.kind bprog.poolKinds) == some .ub

-- Under `bprogS`, the same deadlock is `unsupported` in every interleaving, while the key mismatch
-- stays undefined behaviour.
#guard allEnd [.bnew 0 2 true, .spawn 1 [], .arrive 0 0, .join 2 1]
  (fun o => o.2 == some (.bar bar0 .stuck) &&
    o.2.map (·.kind bprogS.kind bprogS.poolKinds) == some .unsupported) bprogS
#guard allEnd [.bnew 0 2 true, .spawn 1 [.arrive 0 1], .arrive 0 0, .join 2 1]
  (fun o => o.2 == some (.bar bar0 .diverge) &&
    o.2.map (·.kind bprogS.kind bprogS.poolKinds) == some .ub) bprogS

-- The same deadlock at a barrier that is not strict is a stop: the main thread stays blocked.
#guard allEnd [.bnew 0 2 false, .spawn 1 [], .arrive 0 0, .join 2 1]
  fun o => o == ([none, some 0], none)

-- An arrival at a barrier that does not exist (register `0` names none) is undefined behaviour.
#guard allEnd [.arrive 0 0] fun o => o.2 == some (.bar .root .absent)

-- A barrier's id is its creator's next child (`[0]`), and the thread spawned after it is the
-- next one (`[1]`): spawns and barrier creations are numbered together.
#guard (match run bprog (orc []) (bstart [.bnew 0 1 false, .spawn 1 [], .join 2 1]) with
  | .ret l _ => l.filterMap fun e => match e.2 with
    | .newBar b => some (0, b) | .spawn t _ => some (1, t) | _ => none
  | .div _ => []) == [(0, [0]), (1, [1])]

/-! ## The closure under common-thread re-orderings, with barriers -/

/-- A control-only program: the main thread creates a barrier for two (`start`), spawns a child
(`spawned`), and both arrive (`arr`), then emit their number (`out`) and finish. -/
inductive UC where
  | start
  | spawned (b : Tid)
  | arr (b : Tid) (n : Nat)
  | out (n : Nat)
  | fin

/-- How a step ends. -/
def unext : UC → Next Unit Unit UC Nat
  | .start => .block (.bar (.new 2 false (fun b => .spawned b) false))
  | .spawned b => .spawn (.arr b 1) () fun _ => .arr b 0
  | .arr b n => .block (.bar (.arrive b [] (.out n)))
  | .out _ => .cont .fin
  | .fin => .done 0

/-- The events a step emits. -/
def uevs : UC → List Nat
  | .out n => [n]
  | _ => []

/-- One step: its events, its end, the (trivial) state unchanged. -/
def ustep (_ : Tid) (c : UC) : SemM Empty Unit Nat (Next Unit Unit UC Nat) :=
  fun _ => ExceptT.mk fun s => T.ret (uevs c) (.ok (unext c), s)

/-- The program, over a trivial memory, with no memory events. -/
def uprog : Prog Unit Unit Empty Nat UC Nat Empty := { L := Lens.self Unit, step := ustep }

/-- The same program with the kinds `π` of the pool's faults: `uprog` is the one with the
defaults. -/
def uprogK (π : PoolKinds) : Prog Unit Unit Empty Nat UC Nat Empty := { uprog with poolKinds := π }

theorem uprogK_blind (π : PoolKinds) : (uprogK π).Blind where
  step _ _ _ _ m m' _ r s₁ h :=
    ⟨r, s₁, by cases m; cases m'; exact h, Prog.REqv.refl _ r, Prog.SEq.refl _ s₁, rfl⟩
  cond _ _ _ _ _ _ _ _ _ m m' := by cases m; cases m'; rfl

theorem uprogK_extFree (π : PoolKinds) : (uprogK π).ExtFree := fun _ as =>
  ⟨(), by cases as with | nil => rfl | cons e _ => exact e.elim⟩

theorem uprogK_oneEvent (π : PoolKinds) : (uprogK π).OneEvent := by
  intro k i th c o l r s₁ l' res k' hrun ha
  have hr : T.ret (uevs c) (Except.ok (unext c), k.stateOf (uprogK π) th) = T.ret l (r, s₁) :=
    hrun
  injection hr with h1 h2
  injection h2 with h2 h3
  subst h1 h2 h3
  cases c <;>
    simp only [Cfg.answer, unext, uevs, Next.fault, T.ret.injEq, Prod.mk.injEq] at ha <;>
    obtain ⟨rfl, -⟩ := ha <;> simp [tagEv, tagMem, tagAccs, Next.evs, uprogK, uprog]

theorem uprogK_quietEnds (π : PoolKinds) : (uprogK π).QuietEnds := fun _ _ _ _ _ _ e => e.elim

/-- **The runs with a `ub` fault of a program that uses a barrier are closed under common-thread
re-orderings**: `reinterleaveClosed_sameCommon` applies, the barrier's moves being local to the
thread and the barrier they name, for a start whose runs have no fault against a barrier's exit
order after a `ub` fault (`hxo`), the condition `NoPoolEndAfterUB` under the default kinds. -/
example (po : POrc) (hxo : NoUnsupportedBarAfterUB uprog po (Cfg.init () () .start)) :
    ReinterleaveClosed (ε := Empty) SameCommon uprog po (Cfg.init () () .start) :=
  reinterleaveClosed_sameCommon (uprogK_blind {}) (uprogK_extFree {}) (uprogK_oneEvent {})
    (uprogK_quietEnds {}) (Cfg.init_waitsOk _ _ _ _)
    ((noPoolEndAfterUB_default_iff rfl).mpr hxo)

/-- **With every join and barrier fault `ub`, the closure needs no condition on the pool's faults**:
here the program's, for a language whose definition makes every barrier fault undefined behaviour
(`NoPoolEndAfterUB.of_kinds_ub`): such a fault is then continued like any other `ub` fault. The
program's other conditions hold whatever its kinds. -/
example (po : POrc) :
    ReinterleaveClosed (ε := Empty) SameCommon (uprogK { bar := fun _ => .ub }) po
      (Cfg.init () () .start) :=
  reinterleaveClosed_sameCommon (uprogK_blind _) (uprogK_extFree _) (uprogK_oneEvent _)
    (uprogK_quietEnds _) (Cfg.init_waitsOk _ _ _ _)
    (NoPoolEndAfterUB.of_kinds_ub (fun _ => rfl) fun _ => rfl)

-- The program does use its barrier: both threads arrive at phase `0` and leave it.
#guard (match run uprog (orc []) (Cfg.init () () UC.start : Cfg Unit Unit Nat UC Nat) with
  | .ret l _ => l.filterMap fun e => match e.2 with
    | .arrive _ n _ _ => some (0, n) | .leave _ n _ => some (1, n) | _ => none
  | .div _ => []) == [(0, 0), (0, 0), (1, 0), (1, 0)]

end FVM.Tests.Concurrency.Pool.Barrier.Basic
