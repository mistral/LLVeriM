import FVM.Libraries.Concurrency.Pool.Commute

/-!
# Re-ordering runs by swaps of independent moves

The closures of `Pool.Commute` take moves as independent when they touch disjoint parts of the
state (`Apart`, `BlockSys`). Two operations of one barrier phase touch a common object, its count,
yet commute (`BarOp.commute`): independence may come from the effects of the moves rather than from
their footprints. This module states the closure for any independence (docs: pool, "Barrier
operations that commute"; pool, "Systems of local moves"):

* **A system whose independent moves commute** (`SwapSys`): moves, a relation saying when two
  states are alike, which every move respects (`SwapSys.sim`), and an independence between moves,
  two independent moves in a row being possible in the other order, ending alike
  (`SwapSys.diamond`).
* **Its runs are closed under swaps of independent moves** (`SwapSys.reorder`, on `SwapEqBy`): a
  run has, for every re-ordering of its moves by adjacent swaps of independent moves, a run with
  those moves, ending in a state alike to its end.
* **A system local in its indices is one** (`BlockSys.toSwapSys`), the independence being disjoint
  footprints; its re-orderings that keep each index's order are swaps (`SameProj.swapEqBy`), so
  the closure covers `BlockSys.reorder`'s.

The independence need not be symmetric: `I a b` says that `a` then `b` may be swapped. The
barrier's independence is `Pool.Barrier.Indep`, and the pool's runs with it are such a system
(`Pool.Barrier.Blind`).

**Credits.** Independent transitions that commute, here with the condition on their effects rather
than on their footprints, and the runs of one trace that reach the same state, follow
P. Godefroid, "Partial-Order Methods for the Verification of Concurrent Systems", LNCS 1032, 1996
(Definition 3.1 and Theorem 3.10 of the thesis it revises) (docs: credits, "The pool").
-/

namespace FVM.Concurrency

/-- **A system whose independent moves commute**: states `S`, moves `A`, a relation `eqv` that says
when two states are alike, an invariant, and an independence `indep` between moves. Moves respect
`eqv`; two independent moves in a row are possible in the other order, ending alike. -/
structure SwapSys (S A : Type) where
  /-- a move from a state to another -/
  step : S → A → S → Prop
  /-- two states are alike -/
  eqv : S → S → Prop
  /-- the states the argument keeps to -/
  inv : S → Prop
  /-- move `a`, then move `b`, may be swapped -/
  indep : A → A → Prop
  /-- a state is alike to itself -/
  eqv_refl : ∀ s, eqv s s
  /-- likeness is transitive -/
  eqv_trans : ∀ {s₁ s₂ s₃ : S}, eqv s₁ s₂ → eqv s₂ s₃ → eqv s₁ s₃
  /-- a move keeps the invariant -/
  inv_step : ∀ {s s' : S} {a : A}, inv s → step s a s' → inv s'
  /-- a state alike to one that keeps the invariant keeps it -/
  inv_eqv : ∀ {s s' : S}, inv s → eqv s s' → inv s'
  /-- a move is possible from a state alike to its start, and ends alike -/
  sim : ∀ {s s' t : S} {a : A}, inv s → eqv s s' → step s a t → ∃ t', step s' a t' ∧ eqv t t'
  /-- two independent moves in a row are possible in the other order, and end alike -/
  diamond : ∀ {s s₁ s₂ : S} {a b : A}, inv s → step s a s₁ → step s₁ b s₂ → indep a b →
    ∃ s₁' s₂', step s b s₁' ∧ step s₁' a s₂' ∧ eqv s₂ s₂'

namespace SwapSys

variable {S A : Type}

/-- **A run**: a sequence of moves. -/
inductive Runs (Y : SwapSys S A) : S → List A → S → Prop where
  /-- no move -/
  | nil (s : S) : Runs Y s [] s
  /-- a move, then a run -/
  | cons {s s₁ s₂ : S} {a : A} {as : List A} :
      Y.step s a s₁ → Runs Y s₁ as s₂ → Runs Y s (a :: as) s₂

variable {Y : SwapSys S A}

theorem Runs.inv {s t : S} {as : List A} (hi : Y.inv s) (h : Y.Runs s as t) : Y.inv t := by
  induction h with
  | nil => exact hi
  | cons hs _ ih => exact ih (Y.inv_step hi hs)

theorem Runs.append {s t u : S} {as as' : List A} (h : Y.Runs s as t) (h' : Y.Runs t as' u) :
    Y.Runs s (as ++ as') u := by
  induction h with
  | nil => exact h'
  | cons hs _ ih => exact .cons hs (ih h')

theorem Runs.split {s t : S} {as as' : List A} (h : Y.Runs s (as ++ as') t) :
    ∃ u, Y.Runs s as u ∧ Y.Runs u as' t := by
  induction as generalizing s with
  | nil => exact ⟨s, .nil _, h⟩
  | cons a as ih =>
    cases h with
    | cons hs h =>
      obtain ⟨u, h₁, h₂⟩ := ih h
      exact ⟨u, .cons hs h₁, h₂⟩

/-- **A run is possible from a state alike to its start**, and ends alike. -/
theorem Runs.sim {s s' t : S} {as : List A} (hi : Y.inv s) (h : Y.Runs s as t) (he : Y.eqv s s') :
    ∃ t', Y.Runs s' as t' ∧ Y.eqv t t' := by
  induction h generalizing s' with
  | nil => exact ⟨s', .nil _, he⟩
  | cons hs _ ih =>
    obtain ⟨s₁', h₁, he₁⟩ := Y.sim hi he hs
    obtain ⟨t', h₂, he₂⟩ := ih (Y.inv_step hi hs) he₁
    exact ⟨t', .cons h₁ h₂, he₂⟩

/-- **One swap of two independent moves keeps a run**, ending alike. -/
theorem swap_one {s t : S} {d e : A} (P Q : List A) (hi : Y.inv s)
    (h : Y.Runs s (P ++ d :: e :: Q) t) (hd : Y.indep d e) :
    ∃ t', Y.Runs s (P ++ e :: d :: Q) t' ∧ Y.eqv t t' := by
  obtain ⟨u, hP, hr⟩ := Runs.split h
  cases hr with
  | cons h₁ hr =>
    cases hr with
    | cons h₂ hQ =>
      obtain ⟨s₁', s₂', h₁', h₂', he⟩ := Y.diamond (hP.inv hi) h₁ h₂ hd
      obtain ⟨t', hQ', he'⟩ :=
        hQ.sim (Y.inv_step (Y.inv_step (hP.inv hi) h₁) h₂) he
      exact ⟨t', hP.append (.cons h₁' (.cons h₂' hQ')), he'⟩

/-- **The runs are closed under swaps of independent moves**: a run has, for every re-ordering of
its moves by adjacent swaps of independent moves (`SwapEqBy Y.indep`), a run with those moves,
ending in a state alike to its end. -/
theorem reorder {as as' : List A} (hs : SwapEqBy Y.indep as as') {s t : S} (hi : Y.inv s)
    (h : Y.Runs s as t) : ∃ t', Y.Runs s as' t' ∧ Y.eqv t t' := by
  induction hs generalizing t with
  | refl => exact ⟨t, h, Y.eqv_refl t⟩
  | swap P Q hd _ ih =>
    obtain ⟨t₁, h₁, e₁⟩ := swap_one P Q hi h hd
    obtain ⟨t₂, h₂, e₂⟩ := ih h₁
    exact ⟨t₂, h₂, Y.eqv_trans e₁ e₂⟩

end SwapSys

namespace BlockSys

variable {S A K : Type}

/-- **A system local in its indices is a system whose independent moves commute**, two moves being
independent when they touch no common index (`BlockSys.commute`). Its re-orderings that keep each
index's order are swaps of such moves (`SameProj.swapEqBy`). -/
def toSwapSys (Y : BlockSys S A K) : SwapSys S A where
  step := Y.step
  eqv := Y.Eqv
  inv := Y.inv
  indep := Apart Y.touch
  eqv_refl s x := Y.agree_refl s x
  eqv_trans h₁ h₂ x := Y.agree_trans (h₁ x) (h₂ x)
  inv_step := Y.inv_step
  inv_eqv := Y.inv_agree
  sim hi he hs := Y.step_sim hi hs he
  diamond hi h₁ h₂ hd := Y.commute hi h₁ h₂ hd

/-- A run of a system local in its indices is a run of its swap system. -/
theorem Runs.toSwap {Y : BlockSys S A K} {s t : S} {as : List A} (h : Y.Runs s as t) :
    Y.toSwapSys.Runs s as t := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons (show Y.toSwapSys.step _ _ _ from hs) ih

/-- A run of the swap system of a system local in its indices is one of that system. -/
theorem Runs.ofSwap {Y : BlockSys S A K} {s t : S} {as : List A} (h : Y.toSwapSys.Runs s as t) :
    Y.Runs s as t := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons (show Y.step _ _ _ from hs) ih

end BlockSys

end FVM.Concurrency
