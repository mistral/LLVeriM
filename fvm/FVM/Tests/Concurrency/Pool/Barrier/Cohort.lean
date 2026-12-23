import FVM.Libraries.Concurrency.Pool.Barrier.Cohort
import FVM.Tests.Concurrency.Pool.Barrier.Moves

/-!
# Tests of a cohort at a barrier

On a pool of four threads, `[1]` to `[4]`, each waiting to arrive at the strict barrier `[9]`
expecting four, with key `[5]`, the moves run in the order given (`events`, from the tests of
`Pool.Barrier.Moves`):

* **A cohort enrolls** (`Reach.enroll`, applied with its hypotheses met by computation): `[1]`,
  `[2]` and `[3]` arrive at phase `0`, which stays open, and the barrier holds their arrivals in
  that order.
* **A leave before the phase completes waits** (`Cfg.barMove_leave_early`): `[1]`, waiting for
  phase `0`, cannot move while `[4]` has not arrived. In a pool of the three members alone, which is
  stuck, the same wait faults instead, so the theorem's condition on a strict barrier is needed.
* **The last arrival closes the phase** (`Bar.arrive_last`): `[4]`'s arrival takes the barrier to
  phase `1`, with no arrival, and `[1]` then leaves phase `0`.
-/

namespace FVM.Tests.Concurrency.Pool.Barrier.Cohort

open FVM FVM.Concurrency FVM.Tests.Concurrency.Pool.Barrier.Moves

/-- The strict barrier `[9]` expecting four members, at phase `0` with no arrival. -/
def strict4 : Bar := Bar.mk' [9] 4 true false

/-- An arrival at barrier `[9]` with key `[5]`, that waits. -/
def arr5 : BarReq Unit := .arrive [9] [5] ()

/-- Threads `[t]` for `t` in `ts`, each waiting to arrive by `arr5`, and barrier `strict4`. -/
def pool (ts : List Nat) : K :=
  { mem := (), thr := ts.map (waiting · arr5), bars := [strict4] }

/-- `strict4` with the arrivals of `ts`, in that order, each of key `[5]`. -/
def after (ts : List Nat) : Bar :=
  { strict4 with arrived := ts.map fun t => ([t], ({ key := [5] } : BarArr)) }

/-! ## A cohort enrolls -/

-- `[1]`, `[2]` and `[3]` arrive at phase `0`, which stays open, in that order
#guard events (pool [1, 2, 3, 4]) [1, 2, 3] = some
  [([1], .arrive [9] 0 .sync { key := [5] }), ([2], .arrive [9] 0 .sync { key := [5] }),
   ([3], .arrive [9] 0 .sync { key := [5] })]

/-- The configuration the moves of threads `ts` reach, each answering its thread's barrier
request, if each moves without a fault. -/
def reach : K → List Nat → Option K
  | k, [] => some k
  | k, t :: ts =>
    match k.get [t] with
    | some th =>
      match th.status with
      | .blocked (.bar r) =>
        match k.barMove (ε := Unit) (M := Unit) [t] th r with
        | some (.ret _ (.ok (), k')) => reach k' ts
        | _ => none
      | _ => none
    | none => none

-- the barrier then holds the three arrivals in order, at phase `0`
#guard ((reach (pool [1, 2, 3, 4]) [1, 2, 3]).bind (·.bar? [9])) = some (after [1, 2, 3])

/-- **`Reach.enroll`** for the cohort `[1]`, `[2]`, `[3]`, at any program and oracle: every
hypothesis holds by computation. -/
example (p : Prog Unit Unit Unit Unit Unit Unit Unit) (po : POrc) :=
  Reach.enroll (p := p) (po := po) (k := pool [1, 2, 3, 4]) (b := [9]) (o := strict4) (key := [5])
    (opt := {}) (cs := [[1], [2], [3]]) rfl rfl rfl rfl rfl (fun _ q hq => nomatch hq) rfl rfl rfl
    rfl rfl (by decide) (by decide)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> exact ⟨_, (), rfl, rfl⟩)

/-! ## A leave before the phase completes waits -/

-- `[1]` waits for phase `0` after its arrival, and cannot leave before `[4]` arrives
#guard events (pool [1, 2, 3, 4]) [1, 2, 3, 1] = none

/-- The configuration `Reach.enroll` gives after the arrivals of `[1]`, `[2]` and `[3]`: they
wait for phase `0`, and `[4]` still waits to arrive. -/
def enrolled : K :=
  { mem := (), bars := [after [1, 2, 3]],
    thr := [1, 2, 3].map (waiting · (.phase [9] 0 ())) ++ [waiting 4 arr5] }

-- the same barrier, and the same wait, as the moves reach
#guard ((reach (pool [1, 2, 3, 4]) [1, 2, 3]).bind (·.bar? [9])) = enrolled.bar? [9]
#guard events enrolled [1] = none

/-- **`Cfg.barMove_leave_early`** after the three arrivals: the barrier is strict, but the pool is
not stuck, since `[4]` can still arrive. -/
example := Cfg.barMove_leave_early (ε := Unit) (M := Unit) (k := enrolled) (i := [1]) (b := [9])
  (n := 0) (th := waiting 1 (.phase [9] 0 ())) (c := ()) (o := after [1, 2, 3]) rfl (Nat.le_refl 0)
  rfl

-- with the three members alone, the pool is stuck at the strict barrier, and the wait faults
#guard events (pool [1, 2, 3]) [1, 2, 3, 1] = some
  [([1], .arrive [9] 0 .sync { key := [5] }), ([2], .arrive [9] 0 .sync { key := [5] }),
   ([3], .arrive [9] 0 .sync { key := [5] }), ([1], .badBar [9] .stuck)]

/-! ## The last arrival closes the phase -/

-- `[4]`'s arrival closes phase `0`: phase `1`, no arrival; `[1]` then leaves phase `0`
#guard ((reach (pool [1, 2, 3, 4]) [1, 2, 3, 4]).bind (·.bar? [9])) =
  some { strict4 with phase := 1 }
#guard events (pool [1, 2, 3, 4]) [1, 2, 3, 4, 1] = some
  [([1], .arrive [9] 0 .sync { key := [5] }), ([2], .arrive [9] 0 .sync { key := [5] }),
   ([3], .arrive [9] 0 .sync { key := [5] }), ([4], .arrive [9] 0 .sync { key := [5] }),
   ([1], .leave [9] 0 (some 0))]

/-- **`Bar.arrive_last`**: `[4]`'s arrival after the three; every hypothesis holds by
computation. -/
example := Bar.arrive_last (o := after [1, 2, 3]) (i := [4]) (a := { key := [5] }) rfl rfl rfl rfl
  (fun _ q hq => by simp only [after, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> rfl)
  rfl rfl rfl rfl rfl rfl

end FVM.Tests.Concurrency.Pool.Barrier.Cohort
