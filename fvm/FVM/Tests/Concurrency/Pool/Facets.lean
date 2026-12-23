import FVM.Libraries.Concurrency.Pool.Facets

/-!
# Tests of `FVM.Libraries.Concurrency.Pool.Facets`

`SameFacets` on small logs: a detach of `[0]` by the main thread and `[0]`'s own event swapped keeps
each facet's order but not the common-thread order; a swap that moves a detach before the spawn of
the thread it detaches, or a detach and a join of one thread, breaks it. A self-join's failure is
about its thread's own facet only, and a failed join of another thread about both its facets. On
logs whose detaches are their own thread's, the facet order is the common-thread order
(`sameFacets_iff_sameCommon`).
-/

namespace FVM.Tests.Concurrency.Pool.Facets

open FVM.Concurrency

/-- The main thread spawns `[0]`, detaches it, and `[0]` emits `7`. -/
def L : List (Ev Nat Empty) := [([], .spawn [0]), ([], .detach [0]), ([0], .ev 7)]

/-- The detach and `[0]`'s event swapped. -/
def L' : List (Ev Nat Empty) := [([], .spawn [0]), ([0], .ev 7), ([], .detach [0])]

-- the detach is about `[0]`'s claim, not its own facet; `[0]`'s event is about its own facet only
#guard aboutF (.own [0]) (([], .detach [0]) : Ev Nat Empty) == false
#guard aboutF (.claim [0]) (([], .detach [0]) : Ev Nat Empty)
#guard aboutF (.claim [0]) (([0], .ev 7) : Ev Nat Empty) == false
-- a self-detach is about both facets of its thread
#guard aboutF (.own [0]) (([0], .detach [0]) : Ev Nat Empty)
#guard aboutF (.claim [0]) (([0], .detach [0]) : Ev Nat Empty)

/-- **The swap keeps each facet's order.** -/
example : SameFacets L L' := SameFacets.of_threads (by decide)

/-- **The swap breaks the common-thread order**: both events are about `[0]`. -/
example : ¬ SameCommon L L' := fun h => by have := h [0]; revert this; decide

/-- `[1]` detaches `[0]` after the main thread spawned both. -/
def D : List (Ev Nat Empty) := [([], .spawn [0]), ([], .spawn [1]), ([1], .detach [0])]

/-- The detach moved before the spawn of the thread it detaches. -/
def D' : List (Ev Nat Empty) := [([], .spawn [1]), ([1], .detach [0]), ([], .spawn [0])]

/-- **A detach stays after the spawn of its target**: both are about `[0]`'s claim. -/
example : ¬ SameFacets D D' := fun h => by have := h (.claim [0]); revert this; decide

/-- The main thread joins `[0]`, then `[1]` detaches `[0]` (and fails, in a run). -/
def J : List (Ev Nat Empty) := [([0], .ev 7), ([], .join [0]), ([1], .badJoin [0] .joined)]

/-- The join and the failed detach swapped. -/
def J' : List (Ev Nat Empty) := [([0], .ev 7), ([1], .badJoin [0] .joined), ([], .join [0])]

/-- **A detach and a join of one thread keep their order**: both claim it. -/
example : ¬ SameFacets J J' := fun h => by have := h (.claim [0]); revert this; decide

/-- A join of `[0]` and a detach of `[0]` by `[1]`, swapped with `[0]`'s event. -/
def K : List (Ev Nat Empty) := [([1], .detach [0]), ([0], .ev 7), ([], .join [0])]
def K' : List (Ev Nat Empty) := [([0], .ev 7), ([1], .detach [0]), ([], .join [0])]

example : SameFacets K K' := SameFacets.of_threads (by decide)

-- a failed join of the joining thread itself is about its own facet, not its claim; a failed join
-- of another thread is about both its facets
#guard aboutF (.claim [0]) (([0], .badJoin [0] .self) : Ev Nat Empty) == false
#guard aboutF (.own [0]) (([0], .badJoin [0] .self) : Ev Nat Empty)
#guard aboutF (.own [0]) (([], .badJoin [0] .detached) : Ev Nat Empty)
#guard aboutF (.claim [0]) (([], .badJoin [0] .detached) : Ev Nat Empty)

/-- Two children's events swapped: no detach, so the facet order is the common-thread order. -/
def M : List (Ev Nat Empty) := [([], .spawn [0]), ([], .spawn [1]), ([0], .ev 1), ([1], .ev 2)]
def M' : List (Ev Nat Empty) := [([], .spawn [0]), ([], .spawn [1]), ([1], .ev 2), ([0], .ev 1)]

example : SameCommon M M' :=
  (sameFacets_iff_sameCommon (fun e he t h => by simp [M] at he; rcases he with rfl | rfl | rfl |
    rfl <;> simp [PoolEv.detaches] at h)).mp (SameFacets.of_threads (by decide))

/-- The moves of `L`, one event each. -/
def ms : List (Tid × List (Ev Nat Empty)) :=
  [([], [([], .spawn [0])]), ([], [([], .detach [0])]), ([0], [([0], .ev 7)])]

/-- The detach move and `[0]`'s move swapped. -/
def ms' : List (Tid × List (Ev Nat Empty)) :=
  [([], [([], .spawn [0])]), ([0], [([0], .ev 7)]), ([], [([], .detach [0])])]

/-- **Whole moves keep each facet's order** when the swapped ones touch no common facet. -/
example : SameFacetBlocks ms ms' := by
  refine SameProj.swap_apart (A := ms.take 1) (B := []) fun x hx => ?_
  cases x with
  | own t =>
    have ht : t = [] := by
      simp [blockAboutBy, aboutF, about, PoolEv.names, PoolEv.detaches] at hx
      rcases hx with h | ⟨h | h, h'⟩
      · exact h
      · exact h
      · subst h; simp at h'
    subst ht; decide
  | claim t => simp_all [blockAboutBy, aboutF, PoolEv.claims, PoolEv.global]

end FVM.Tests.Concurrency.Pool.Facets
