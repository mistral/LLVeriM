import FVM.Tests.Concurrency.Pool.Barrier.Basic

/-!
# Tests of the kind of a barrier drop in the pool

The kind of a drop (`FVM.Libraries.Concurrency.Graph.DropKind`) changes no state of the pool. On the
barrier toy of `FVM.Tests.Concurrency.Pool.Barrier.Basic`, a child's drop of either kind counts as
its arrival and releases the main thread at a barrier that is not strict, in every interleaving
(`allEnd`, which checks that the bound on moves cut none); the scheduler-driven runs with a
synchronising and with an unsynchronised drop have the same log but for the drop event's kind, which
the event carries.
-/

namespace FVM.Tests.Concurrency.Pool.Barrier.DropKind

open FVM FVM.Concurrency FVM.Tests.Concurrency.Pool.Barrier.Basic
open FVM.Tests.Concurrency.Pool.Toy (orc)

-- the two kinds differ
#guard DropKind.sync != DropKind.unsync

/-- A drop request's controls map with its kind kept. -/
example (b : Tid) (k : Nat) :
    (BarReq.drop b .unsync k).mapCtl (· + 1) = .drop b .unsync (k + 1) := rfl

-- either kind releases the main thread at a barrier that is not strict, in every interleaving
#guard [DropKind.sync, .unsync].all fun kd =>
  allEnd [.bnew 0 2 false, .spawn 1 [.drop 0 kd], .arrive 0 0, .join 2 1]
    fun o => o == ([some 0, some 0], none)

/-- The log of the scheduler-driven run in which the child drops with kind `kd`. -/
def dropLog (kd : DropKind) : Option (List (Ev Nat Unit)) :=
  match run bprog (orc []) (bstart [.bnew 0 2 false, .spawn 1 [.drop 0 kd], .arrive 0 0,
      .join 2 1]) with
  | .ret l _ => some l
  | .div _ => none

/-- An event with a drop's kind forgotten. -/
def forget : Ev Nat Unit → Ev Nat Unit
  | (i, .drop b n _) => (i, .drop b n .sync)
  | e => e

-- the two runs have the same log but for the drop event's kind
#guard (dropLog .sync).map (·.map forget) == (dropLog .unsync).map (·.map forget)
#guard dropLog .sync != dropLog .unsync

end FVM.Tests.Concurrency.Pool.Barrier.DropKind
