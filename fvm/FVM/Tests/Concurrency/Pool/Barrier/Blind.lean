import FVM.Libraries.Concurrency.Pool.Barrier.Blind
import FVM.Tests.Concurrency.Pool.Barrier.Basic

/-!
# Tests of the pool's runs re-ordered across barrier operations

On the blind program of `FVM.Tests.Concurrency.Pool.Barrier.Basic`, whose main thread creates a
barrier for two members, spawns a child, and both arrive at the barrier:

* **A run of the pool's swap system** (`blindSwapSys`), move by move, up to both arrivals, each move
  computed.
* **The reduction** (`blind_reduce`) puts the child's arrival before the main thread's: the two
  arrivals touch a common barrier, so no re-ordering that keeps each thread's and barrier's order
  exchanges them, but they are independent (`BarPair`).
-/

namespace FVM.Tests.Concurrency.Pool.Barrier.Blind

open FVM FVM.Concurrency
open FVM.Tests.Concurrency.Pool.Barrier.Basic (uprog uprogK_blind uprogK_extFree UC)
open FVM.Tests.Concurrency.Pool.Toy (orc)

/-- The pool's swap system for `uprog`. -/
abbrev Y := blindSwapSys (ε := Empty) uprog (orc []) (uprogK_blind {}) (uprogK_extFree {})

/-- The barrier's id: the main thread's first creation. -/
def bid : Tid := Tid.root.child 0

/-- The child's id: the main thread's second creation. -/
def cid : Tid := Tid.root.child 1

/-- The moves before the arrivals: the main thread blocks on the creation, creates the barrier,
spawns the child, and both block on their arrivals. -/
def pre : List (Tid × List (Ev Nat Empty)) :=
  [(.root, []), (.root, [(.root, .newBar bid)]), (.root, [(.root, .spawn cid)]), (.root, []),
    (cid, [])]

/-- The main thread's arrival. -/
def mainArr : Tid × List (Ev Nat Empty) := (.root, [(.root, .arrive bid 0)])

/-- The child's arrival, which completes the phase. -/
def childArr : Tid × List (Ev Nat Empty) := (cid, [(cid, .arrive bid 0)])

/-- **A run of `uprog`** under the swap system, from its start with no fault, each move computed. -/
theorem urun : ∃ t, Y.Runs (Cfg.init () () .start, []) (pre ++ [mainArr, childArr] ++ []) t :=
  ⟨_, .cons (.step (fun _ h => nomatch h) rfl) <| .cons (.step (fun _ h => nomatch h) rfl) <|
    .cons (.step (fun _ h => nomatch h) rfl) <| .cons (.step (fun _ h => nomatch h) rfl) <|
    .cons (.step (fun _ h => nomatch h) rfl) <| .cons (.step (fun _ h => nomatch h) rfl) <|
    .cons (.step (fun _ h => nomatch h) rfl) (.nil _)⟩

/-- **The reduction on `uprog`'s run**: the child's arrival first, then the main thread's, ending
alike. -/
example : ∃ t t', Y.Runs (Cfg.init () () .start, []) (pre ++ ([childArr] ++ [mainArr]) ++ []) t' ∧
    Y.Runs (Cfg.init () () .start, []) (pre ++ [mainArr, childArr] ++ []) t ∧
    PermEqv uprog t t' := by
  obtain ⟨t, h⟩ := urun
  obtain ⟨t', h', e⟩ := blind_reduce (uprogK_blind {}) (uprogK_extFree {})
    (Cfg.init_waitsOk _ _ _ _) h (P := [childArr]) (Q := [mainArr]) (.right (.left .nil)) (by
      intro a ha b hb
      simp only [List.mem_singleton] at ha hb
      subst ha hb
      exact .inr ⟨_, _, _, _, rfl, rfl, by decide, rfl, rfl, rfl⟩)
  exact ⟨t, t', h', h, e⟩

end FVM.Tests.Concurrency.Pool.Barrier.Blind
