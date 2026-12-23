import FVM.Libraries.Concurrency.Pool.Run.Ids
import FVM.Tests.Concurrency.Pool.Basic

/-!
# Tests of `FVM.Libraries.Concurrency.Pool.Run.Ids`

On the toy pool (`FVM.Tests.Concurrency.Pool.Toy`): the main thread's spawns are its first
children, in order, along every interleaving (`Reach.spawns`); the ids stay a spawn tree
(`Reach.idsOk`); a join that succeeds is good after the log before it (`Reach.join_ok`), and a
failed join's reason is read off the log before it (`Reach.join_bad`), as far as the log shows it:
a join that faults because another thread waits to join the same thread (`JoinFail.pending`) may be
good after the log before it, which shows only that the thread was created and not detached.
-/

namespace FVM.Tests.Concurrency.Pool.Run.Ids

open FVM FVM.Concurrency FVM.Tests.Concurrency.Pool.Toy
open FVM.Tests.Concurrency.Pool.Basic FVM.Tests.Core.Memory.Toy

/-! ## Spawned ids, the spawn tree, and bad joins -/

/-- **Spawned ids** on an instance: along every interleaving of `mainMP`, the main thread's
spawns are its first children, in order, whatever the other threads do. -/
example (l : List (Ev Nat Unit)) (k : Cfg _ _ _ _ _)
    (h : Reach prog (orc []) (Cfg.init mem₀ mem₀ { code := mainMP }) l k) :
    spawnsOf .root l = (List.range (spawnsOf .root l).length).map (Tid.root.child ·) := by
  have := (h.spawns .root).1
  simpa [Cfg.kidsOf, Cfg.get, Cfg.init] using this

/-- **The ids form a spawn tree** in every configuration reached from the main thread alone. -/
example (l : List (Ev Nat Unit)) (k : Cfg _ _ _ _ _)
    (h : Reach prog (orc []) (Cfg.init mem₀ mem₀ { code := mainMP }) l k) : k.IdsOk :=
  h.idsOk (Cfg.init_idsOk _ _ _)

/-- A second join: the first succeeds, the second faults. -/
def twice : Cfg TM TM Nat Ctl Nat :=
  Cfg.init mem₀ mem₀ { code := [.spawn 2 writer, .join 0 2, .join 1 2] }

-- the faulting run's log: the spawn, the first join, then the second join's failure, `joined`
#guard runTrace 30 [] twice = [([], .spawn [0]), ([], .join [0]), ([], .badJoin [0] .joined)]

/-- **A join that succeeds is good after the log before it**: when the first join of `[0]`
wakes, the log has spawned `[0]` and joined nothing, so `JoinOk` holds. -/
example (l l' : List (Ev Nat Unit)) (k k' : Cfg _ _ _ _ _) (h : Reach prog (orc []) twice l k)
    (hs : MoveOk prog (orc []) k .root l' k') (hj : (Tid.root, PoolEv.join [0]) ∈ l') :
    JoinOk twice l .root [0] :=
  h.join_ok hs hj

/-- **A bad join is read off the log before it**: when the second join of `[0]` faults, the log
before it already joins `[0]`, so the join is bad (`JoinOk` fails, the reason not being a pending
join), and the fault's event says why: `[0]` is joined (`JoinFail.Holds`). -/
example (l l' : List (Ev Nat Unit)) (k k' : Cfg _ _ _ _ _) (h : Reach prog (orc []) twice l k)
    (he : MoveFault prog (orc []) k .root l' (.join [0] .joined) k') :
    ∃ why, (Tid.root, PoolEv.badJoin [0] why) ∈ l' ∧ JoinFail.Holds twice l .root [0] why ∧
      (why ≠ .pending → ¬ JoinOk twice l .root [0]) :=
  h.join_bad he

/-! ## A pending join, which the log does not show -/

/-- A joiner of the start's thread `[0]` (`Tid.enc [0] = 1`): it loads the code into register 2
through cell 2, then joins. -/
def joinT : List Ins := [.st 2 1, .ld 2 2, .join 0 2]

/-- Two threads join the start's thread `[0]`, which waits for cell 3, which nobody writes: under
the blocking `wait` (`Toy.progB`) it never finishes. -/
def pending : Cfg TM TM Nat Ctl Nat := start [[], [.wait 3], joinT, joinT]

-- the first ready joiner faults once the other waits too; the joins that blocked emitted no event,
-- so the log before the fault is empty
#guard (match runN progB (orc []) 40 (0, pending) with | .ret l _ => l | .div _ => []) =
  [([1], .badJoin [0] .pending)]

/-- **A pending join is not read off the log**: the log before the pending fault of the run above
is empty, and after it the join of `[0]` by `[1]` is good (`JoinOk`), which is why `Reach.join_bad`
says that the join is not good for every reason but `JoinFail.pending`; what the log shows is that
`[0]` was created and not detached (`JoinFail.Holds`). -/
example : JoinOk (E := Nat) (M := Unit) pending [] [1] [0] ∧
    JoinFail.Holds (E := Nat) (M := Unit) pending [] [1] [0] .pending := by
  simp only [JoinOk, JoinFail.Holds, List.not_mem_nil, exists_false, or_false]
  decide

end FVM.Tests.Concurrency.Pool.Run.Ids
