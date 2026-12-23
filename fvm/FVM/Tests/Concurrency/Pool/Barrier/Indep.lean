import FVM.Libraries.Concurrency.Pool.Barrier.Indep
import FVM.Libraries.Concurrency.Pool.Commute
import FVM.Tests.Concurrency.Pool.Barrier.Moves

/-!
# Tests of independent barrier events

* **Two arrivals of one phase naming the same count are independent** (`PoolEv.BarIndep`),
  whatever their kinds, though their moves touch a common barrier and so are never apart
  (`Apart blockAbout`): the arrivals of a barrier interval may be re-ordered.
* **Two drops logged at one phase are independent**, whether both members arrived in the phase
  (both drops then logged at the next one) or neither did.
* **The dependent pairs**: two arrivals naming different counts, or changing the pending count
  differently; an operation on the pending count alone and an arrival; an arrival naming a count and a
  drop; a drop and then an arrival of its phase, whose two orders log the drop at different phases
  when the arrival names a count that its arrival meets; two arrivals of two phases; an arrival and
  the leave of its phase.
* **The diamond** (`Cfg.barMove_indep`) at configurations of
  `FVM.Tests.Concurrency.Pool.Barrier.Moves`: two threads arrive at a barrier expecting three; two
  threads drop from it, before arriving and after.
-/

namespace FVM.Tests.Concurrency.Pool.Barrier.Indep

open FVM.Concurrency FVM.Tests.Concurrency.Pool.Barrier.Moves

/-! ## Independent and dependent pairs -/

/-- **Two arrivals of one phase naming one count are independent**, a synchronising and an
unsynchronised one. -/
example :
    (PoolEv.arrive (E := Unit) (M := Unit) [9] 0 .sync { key := [], need := some 1 }).BarIndep
    (.arrive [9] 0 .unsync { key := [], need := some 1 }) := ⟨rfl, rfl, rfl⟩

/-- **Their moves are not apart**: both touch the barrier. -/
example : ¬ Apart (blockAbout : Tid → Tid × List (Ev Unit Unit) → Bool)
    ([1], [([1], .arrive [9] 0 .sync)]) ([2], [([2], .arrive [9] 0 .sync)]) := fun h => by
  have := h [9] (by simp [blockAbout, about, PoolEv.names])
  simp [blockAbout, about, PoolEv.names] at this

-- two arrivals naming different counts: dependent
example : ¬ (PoolEv.arrive (E := Unit) (M := Unit) [9] 0 .sync).BarIndep
    (.arrive [9] 0 .sync { key := [], need := some 1 }) := fun ⟨_, _, h⟩ => by cases h

-- two arrivals that change the pending count differently: dependent, since the first may leave the
-- phase open where the second, counted first, completes it
example : ¬ (PoolEv.arrive (E := Unit) (M := Unit) [9] 0 .sync { key := [], tx := 1 }).BarIndep
    (.arrive [9] 0 .sync) := fun ⟨_, _, h⟩ => by cases h
-- an operation on the pending count alone and an arrival: dependent, since the operation counts
-- no arrival
example : ¬ (PoolEv.arrive (E := Unit) (M := Unit) [9] 0 .sync
    { key := [], arrives := false }).BarIndep (.arrive [9] 0 .sync) := fun ⟨_, _, h⟩ => by
  cases h

-- an arrival and then a drop of one phase: independent when the arrival names no count, not
-- otherwise
example : (PoolEv.arrive (E := Unit) (M := Unit) [9] 0 .sync).BarIndep
    (.drop [9] 0 .unsync) := ⟨rfl, rfl, rfl⟩
example :
    ¬ (PoolEv.arrive (E := Unit) (M := Unit) [9] 0 .sync { key := [], need := some 1 }).BarIndep
    (.drop [9] 0 .unsync) := fun ⟨_, _, h⟩ => by cases h
-- a drop and then an arrival of one phase: dependent, since a count named in the phase is met by
-- arrivals alone, so the arrival, counted first, may complete the phase where the drop did not
example : ¬ (PoolEv.drop (E := Unit) (M := Unit) [9] 0 .unsync).BarIndep
    (.arrive [9] 0 .sync) := fun h => h
-- at a barrier expecting three, `[1]` drops, then `[2]` arrives naming the count one, which its
-- arrival meets: the drop is logged at phase `0`; the other way round, the arrival completes phase
-- `0` and the drop is logged at phase `1`
#guard events (cfg (loose 3) dropR (arrR (some 1))) [1, 2] =
  some [([1], .drop [9] 0 .unsync), ([2], .arrive [9] 0 .sync { key := [], need := some 1 })]
#guard events (cfg (loose 3) dropR (arrR (some 1))) [2, 1] =
  some [([2], .arrive [9] 0 .sync { key := [], need := some 1 }), ([1], .drop [9] 1 .unsync)]
-- two drops of one phase: independent
example : (PoolEv.drop (E := Unit) (M := Unit) [9] 0 .unsync).BarIndep (.drop [9] 0 .sync) :=
  ⟨rfl, rfl⟩
-- two drops of two phases: dependent
example : ¬ (PoolEv.drop (E := Unit) (M := Unit) [9] 0 .unsync).BarIndep
    (.drop [9] 1 .unsync) := fun ⟨_, h⟩ => by cases h

-- two arrivals of two phases, an arrival and the leave of its phase: dependent
example : ¬ (PoolEv.arrive (E := Unit) (M := Unit) [9] 0 .sync).BarIndep
    (.arrive [9] 1 .sync) := fun ⟨_, h, _⟩ => by cases h
example : ¬ (PoolEv.arrive (E := Unit) (M := Unit) [9] 0 .sync).BarIndep
    (.leave [9] 0 (some 0)) := fun ⟨_, h⟩ => by omega

-- a leave of phase `0` and an arrival of phase `1`: independent
example : (PoolEv.leave (E := Unit) (M := Unit) [9] 0 (some 0)).BarIndep (.arrive [9] 1 .sync) :=
  ⟨rfl, by decide⟩

/-! ## The diamond -/

/-- **`Cfg.barMove_indep`** for the two arrivals; every hypothesis holds by computation. -/
example := Cfg.barMove_indep (ε := Unit) (M := Unit) (k := cfg (loose 3) (arrR) (arrR))
  (d := .arrive [9] 0 .sync) (e := .arrive [9] 0 .sync)
  (thi := waiting 1 (arrR)) (thj := waiting 2 (arrR)) (ri := arrR) (rj := arrR)
  (by decide) rfl rfl (by exact rfl) (by exact rfl) (by exact ⟨rfl, rfl, rfl⟩)

/-- **`Cfg.barMove_indep` for two drops of phase `0`**, by members that have not arrived in it. -/
example := Cfg.barMove_indep (ε := Unit) (M := Unit) (k := cfg (loose 3) dropR dropR)
  (d := .drop [9] 0 .unsync) (e := .drop [9] 0 .unsync)
  (thi := waiting 1 dropR) (thj := waiting 2 dropR) (ri := dropR) (rj := dropR)
  (by decide) rfl rfl (by exact rfl) (by exact rfl) ⟨rfl, rfl⟩

/-- Barrier `[9]` expecting three, with `[1]`'s and `[2]`'s arrivals in phase `0`. -/
def o12 : Bar := { loose 3 with arrived := [([1], { key := [] }), ([2], { key := [] })] }

-- `[1]` and `[2]` drop after arriving in phase `0`: each drop counts from phase `1`, where the pool
-- logs it, in either order, and phase `0` stays open
#guard events (cfg o12 dropR dropR) [1, 2] =
  some [([1], .drop [9] 1 .unsync), ([2], .drop [9] 1 .unsync)]
#guard events (cfg o12 dropR dropR) [2, 1] =
  some [([2], .drop [9] 1 .unsync), ([1], .drop [9] 1 .unsync)]

/-- **`Cfg.barMove_indep` for two drops logged at phase `1`**, by members that arrived in phase
`0`. -/
example := Cfg.barMove_indep (ε := Unit) (M := Unit) (k := cfg o12 dropR dropR)
  (d := .drop [9] 1 .unsync) (e := .drop [9] 1 .unsync)
  (thi := waiting 1 dropR) (thj := waiting 2 dropR) (ri := dropR) (rj := dropR)
  (by decide) rfl rfl (by exact rfl) (by exact rfl) ⟨rfl, rfl⟩

end FVM.Tests.Concurrency.Pool.Barrier.Indep
