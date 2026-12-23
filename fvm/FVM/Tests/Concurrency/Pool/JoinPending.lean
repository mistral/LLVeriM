import FVM.Libraries.Concurrency.Pool.PostUB
import FVM.Libraries.Concurrency.Pool.Reinterleave
import FVM.Tests.Concurrency.Pool.Toy

/-!
# Tests of two joins of one thread at once (`JoinFail.pending`)

The pool over the toy language (`FVM.Tests.Concurrency.Pool.Toy`), with its blocking `wait`
(`Toy.progB`): a thread `T` that waits for a cell nobody writes never finishes. Two threads join
`T`: in every interleaving one of the two joins faults, as soon as both wait, with a failed join
that says why (`JoinFail.pending`), and each of the two is the faulting one in some interleaving.
One thread alone joining `T` does not fault: the pool stops with the join still waiting. Two joins
of a thread that finishes fault in every interleaving: while it runs, for the pending join; once it
has ended, the first join served gets the result and the other faults as a join of a joined thread.
The fault's kind is the language's (`PoolKinds.join`, `Fault.kind`), `ub` by default; its event is
about every thread (`JoinFail.global`, `about`), since it reads the other threads' waits
(`Cfg.joinPending`).
-/

namespace FVM.Tests.Concurrency.Pool.JoinPending

open FVM FVM.Concurrency FVM.Tests.Concurrency.Pool.Toy FVM.Tests.Core.Memory.Toy

/-- A joiner of the thread whose id has code `1`, the start's thread `[0]` (`Tid.enc [0] = 1`):
it loads the code into register 2 through cell 2, then joins. -/
def joinT : List Ins := [.st 2 1, .ld 2 2, .join 0 2]

/-- A thread that never finishes under `Toy.progB`: it waits for cell 3, which nobody writes. -/
def never : List Ins := [.wait 3]

/-- The trace of a scheduler-driven run of the toy program with a blocking `wait`, at most `fuel`
steps. -/
def traceB (fuel : Nat) (sch : List Nat) (k : Cfg TM TM Nat Ctl Nat) : List (Ev Nat Unit) :=
  match runN progB (orc sch) fuel (0, k) with
  | .ret l _ => l
  | .div _ => []

/-! ## Two joins of a thread that never finishes -/

-- every interleaving ends at a fault of one of the two joiners, none cut
#guard (explore 40 (start [[], never, joinT, joinT]) progB).all
  fun o => o.2 == some [1] || o.2 == some [2]
-- each joiner is the faulting one in some interleaving
#guard (explore 40 (start [[], never, joinT, joinT]) progB).ended.any (·.2 == some [1])
#guard (explore 40 (start [[], never, joinT, joinT]) progB).ended.any (·.2 == some [2])
-- the first ready thread at each step: the first joiner faults once the second waits too, with the
-- failed join's event, which says why
#guard traceB 40 [] (start [[], never, joinT, joinT]) = [([1], .badJoin [0] .pending)]

/-! ## One join alone does not fault -/

-- every interleaving stops with no fault, the joiner and `T` still waiting
#guard let os := explore 40 (start [[], never, joinT]) progB
  os.ended ≠ [] ∧ os.all fun o => o.2 == none && o.1 == [some 0, none, none]
#guard traceB 40 [] (start [[], never, joinT]) = []

/-! ## Two joins of a thread that finishes -/

-- every interleaving faults
#guard (explore 40 (start [[], [.st 3 1], joinT, joinT])).all fun o => o.2.isSome
-- `T` ends first: the first join gets its result, the second faults as a join of a joined thread
#guard runTrace 40 [] (start [[], [], joinT, joinT]) =
  [([1], .join [0]), ([2], .badJoin [0] .joined)]
-- both joins wait before `T`'s step: the first ready joiner faults for the pending join
#guard runTrace 40 [0, 1, 1, 1, 1, 1, 1, 1] (start [[], [.st 3 1], joinT, joinT]) =
  [([1], .badJoin [0] .pending)]

/-! ## Its kind and its event -/

-- the default kind of the fault is `ub`; a language may choose another through `PoolKinds`
#guard Fault.kind (Prog.defaultKind (ε := TErr)) PoolKinds.default (.join [0] .pending) == .ub
#guard Fault.kind (Prog.defaultKind (ε := TErr))
  { join := fun w => if w = .pending then .trap else .ub } (.join [0] .pending) == .trap
-- the only global reason, and its event is about every thread
#guard [JoinFail.self, .absent, .joined, .detached, .pending].map JoinFail.global =
  [false, false, false, false, true]
#guard [[], [0], [1], [7, 3]].all fun t =>
  about t (([1] : Tid), (PoolEv.badJoin [0] .pending : PoolEv Nat Unit))
#guard !about [2] (([1] : Tid), (PoolEv.badJoin [0] .joined : PoolEv Nat Unit))

/-- **Two joins pending**: in the start whose two joiners have blocked on `[0]`, `Cfg.joinPending`
holds; with one of them only, it does not. -/
def blockedOn (n : Nat) : Cfg TM TM Nat Ctl Nat :=
  let k := start ([[], never] ++ List.replicate n joinT)
  { k with thr := k.thr.map fun th =>
      if th.id = [] ∨ th.id = [0] then th
      else { th with status := .blocked (.join [0] fun v => { code := [], regs := [v] }) } }

#guard (blockedOn 2).joinPending [0] && !(blockedOn 1).joinPending [0] &&
  !(blockedOn 2).joinPending [1]

end FVM.Tests.Concurrency.Pool.JoinPending
