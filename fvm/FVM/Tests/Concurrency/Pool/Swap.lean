import FVM.Libraries.Concurrency.Pool.Swap

/-!
# Tests of re-ordering runs by swaps of independent moves

* **A shared counter** whose moves add to it is a system whose independent moves commute
  (`SwapSys`), every two moves being independent though each reads and writes the one counter: its
  runs are closed under every swap (`SwapSys.reorder`), as footprints would never allow.
* **A system local in its indices** (`BlockSys.toSwapSys`): its closure under the re-orderings that
  keep each index's order (`BlockSys.reorder`) follows from `SwapSys.reorder` and
  `SameProj.swapEqBy`.
-/

namespace FVM.Tests.Concurrency.Pool.Swap

open FVM.Concurrency

/-- **A counter** that each move adds to: every two moves commute, ending in the same state. -/
def counter : SwapSys Nat Nat where
  step s a s' := s' = s + a
  eqv := Eq
  inv _ := True
  indep _ _ := True
  eqv_refl _ := rfl
  eqv_trans h₁ h₂ := h₁.trans h₂
  inv_step _ _ := trivial
  inv_eqv _ _ := trivial
  sim _ he hs := ⟨_, rfl, by rw [hs, he]⟩
  diamond {s} {_ _} {a b} _ h₁ h₂ _ := ⟨s + b, s + b + a, rfl, rfl, by rw [h₂, h₁]; omega⟩

/-- Adding `1`, then `2`, from `0`. -/
theorem counter_runs : counter.Runs 0 [1, 2] 3 := .cons rfl (.cons rfl (.nil _))

/-- **`SwapSys.reorder` on the counter**: `2`, then `1`, ends at `3` too. -/
example : ∃ t, counter.Runs 0 [2, 1] t ∧ 3 = t :=
  counter.reorder (.swap [] [] trivial (.refl _)) trivial counter_runs

/-- **`BlockSys.reorder` again**, through swaps of moves that touch no common index. -/
example {S A K : Type} (Y : BlockSys S A K) (home : A → K) (hh : ∀ a, Y.touch (home a) a = true)
    {as as' : List A} {s t : S} (hs : SameProj Y.touch as as') (hi : Y.inv s) (h : Y.Runs s as t) :
    ∃ t', Y.Runs s as' t' ∧ Y.Eqv t t' :=
  let ⟨t', h', e⟩ := Y.toSwapSys.reorder (SameProj.swapEqBy home hh hs) hi h.toSwap
  ⟨t', BlockSys.Runs.ofSwap h', e⟩

end FVM.Tests.Concurrency.Pool.Swap
