import FVM.Tests.Memory.Races.Hb
import FVM.Tests.Concurrency.Pool.Barrier.DropCount.Support

/-!
# The support of the races of every interleaving of a drop and a named count

The labels of the program's outputs, and the summary of the races of every interleaving, shared by
the parts of `FVM.Tests.Memory.Races.HbEveryRun`.
-/

namespace FVM.Tests.Memory.Races.HbEveryRun

open FVM FVM.Concurrency
open FVM.Tests.Memory.Races.Hb (E races data flag)
open FVM.Tests.Concurrency.Pool.Barrier.DropCount (allRunsAlong dropAt)

/-- A pool event of the program as a labelled one: `out 1` is `T0`'s plain write of `x` (`data`),
`out 2` a plain read of it, `out 3` `T0`'s relaxed write of the flag (`flag`) and `out 4` `T2`'s
relaxed read of it; the barrier and thread events carry over. -/
def toLab : Ev Nat Unit → List E
  | (i, .ev 1) => [(i, .mem (.wr .na data 7))]
  | (i, .ev 3) => [(i, .mem (.wr .rlx flag 1))]
  | (i, .ev 4) => [(i, .mem (.rd .rlx flag 1))]
  | (i, .ev _) => [(i, .mem (.rd .na data 7))]
  | (i, .spawn t kd) => [(i, .spawn t kd)]
  | (i, .join t) => [(i, .join t)]
  | (i, .arrive b n kd nd) => [(i, .arrive b n kd nd)]
  | (i, .leave b n d) => [(i, .leave b n d)]
  | (i, .test b n m d) => [(i, .test b n m d)]
  | (i, .drop b n kd) => [(i, .drop b n kd)]
  | _ => []

/-- The interleavings of the program that follow `path` at their first branching points
(`allRunsAlong path kd nd fl n1`; every interleaving for `[]`) and end without a fault: their
(phase of the drop, number of racing pairs) pairs, without repeats, and the number of such runs. -/
def raceSummary (path : List Nat) (kd : Option DropKind) (nd : Option Nat) (fl : Bool)
    (n1 : Option Nat := some 2) : List (Option Nat × Nat) × Nat :=
  let ls := (allRunsAlong path kd nd fl n1).ended.filterMap fun (l, f) =>
    if f.isNone then some l else none
  ((ls.map fun l => (dropAt l, (races (l.flatMap toLab)).length)).eraseDups, ls.length)

end FVM.Tests.Memory.Races.HbEveryRun
