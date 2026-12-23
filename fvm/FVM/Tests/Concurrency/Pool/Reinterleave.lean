import FVM.Libraries.Concurrency.Pool.Reinterleave

/-!
# Tests of `FVM.Libraries.Concurrency.Pool.Reinterleave`

`SameCommon` on small logs: moving a child's event before its `spawn` breaks it (the re-ordering
that `FVM.Tests.Concurrency.Pool.PostUB` shows is no run keeps each thread's events but not the
common-thread order), swapping the events of two independent threads keeps it, and moving a `join`
of a thread before that thread's last event breaks it. A common-thread re-ordering keeps each
thread's events. A barrier fault is about its thread and its barrier, and the fault of a stuck pool
about every thread and barrier.
-/

namespace FVM.Tests.Concurrency.Pool.Reinterleave

open FVM.Concurrency

/-- The main thread spawns `[0]`, which emits `0`. -/
def L : List (Ev Nat Unit) := [([], .spawn [0]), ([0], .ev 0)]

/-- The child's event first. -/
def L' : List (Ev Nat Unit) := [([0], .ev 0), ([], .spawn [0])]

-- each thread's events are kept, the common-thread order is not
#guard aboutProj L [0] ≠ aboutProj L' [0]
example : ¬ SameCommon L L' := fun h => by have := h [0]; revert this; decide

/-- Two children each emit after both spawns; their events swapped. -/
def M : List (Ev Nat Unit) := [([], .spawn [0]), ([], .spawn [1]), ([0], .ev 1), ([1], .ev 2)]
def M' : List (Ev Nat Unit) := [([], .spawn [0]), ([], .spawn [1]), ([1], .ev 2), ([0], .ev 1)]

-- the about-projections of the three threads that occur are equal (the others are empty in both)
#guard [[], [0], [1]].all fun t => aboutProj M t == aboutProj M' t

/-- A join of `[0]` after its event, and the same join moved before it. -/
def J : List (Ev Nat Unit) := [([], .spawn [0]), ([0], .ev 1), ([], .join [0])]
def J' : List (Ev Nat Unit) := [([], .spawn [0]), ([], .join [0]), ([0], .ev 1)]

example : ¬ SameCommon J J' := fun h => by have := h [0]; revert this; decide

/-- The two children's events, swapped: one swap of independent events. -/
example : SwapEq M M' :=
  .swap [([], .spawn [0]), ([], .spawn [1])] [] (by decide) (.refl _)

/-- **A common-thread re-ordering is a sequence of such swaps** (`SameCommon.swapEq`). -/
example (h : SameCommon M M') : SwapEq M M' := h.swapEq

/-- A common-thread re-ordering keeps each thread's events. -/
example (N N' : List (Ev Nat Unit)) (h : SameCommon N N') : SameThreads Prod.fst N N' :=
  h.sameThreads

/-- A barrier fault of thread `[0]` at barrier `[1]`, for the reason `why`. -/
def badBar (why : BarFail) : Ev Nat Unit := ([0], .badBar [1] why)

-- a barrier's fault is about its thread and its barrier only, unless the pool was stuck
#guard [[0], [1]].all fun t => about t (badBar .absent)
#guard [[], [2], [0, 1]].all fun t => !about t (badBar .absent)
#guard [[], [0], [1], [2], [0, 1]].all fun t => about t (badBar .stuck)

/-! ## Swaps of independent items -/

/-- **`Merge.swapEqBy`**: the interleaving `[1, 2, 3, 4]` of the odd `[1, 3]` and the even `[2, 4]`
is made of swaps of numbers of different parities into `[1, 3, 2, 4]`. -/
example : SwapEqBy (fun a b : Nat => a % 2 ≠ b % 2) [1, 2, 3, 4] [1, 3, 2, 4] :=
  Merge.swapEqBy (P := [1, 3]) (Q := [2, 4]) (.left (.right (.left (.right .nil)))) (by decide)

/-- An item about its home index and some others. -/
def homed (t : Nat) (a : Nat × List Nat) : Bool := t == a.1 || a.2.contains t

/-- **`SameProj.swapEqBy`**: items about index `0`, index `1`, then both; the first two, about no
common index, exchanged. -/
example : SwapEqBy (Apart homed) [(0, []), (1, []), (0, [1])] [(1, []), (0, []), (0, [1])] :=
  SameProj.swapEqBy Prod.fst (by simp [homed])
    (by intro t; by_cases h0 : t = 0 <;> by_cases h1 : t = 1 <;> simp [homed, h0, h1])

end FVM.Tests.Concurrency.Pool.Reinterleave
