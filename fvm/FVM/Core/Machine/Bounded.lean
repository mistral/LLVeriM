import Std.WP
import FVM.Core.Iteration.Fuel
import FVM.Core.Machine.View
import FVM.Core.Machine.Stack
import FVM.Core.Machine.StackLogic

/-!
# Bounded verification on every base

What a check of `iterFuel step k` says about the loop `iter step`, for the monad `SemB ε σ B` over
any base `B` with a result view. From a fixed state the run of an unrolling is below the loop's
run (`SemB.run_iterFuel_le`), and a run more defined than an ended run ends the same way
(`ResultView.view_le`), so a result the unrolling reaches is the loop's result. Hence:
* a bug found within `k` steps is a bug of the loop (`SemB.bounded_bug_real`);
* a bounded proof covers every run that leaves within `k` steps (`SemB.bounded_sound`);
* when the unrolling ends from every state and position, it is the loop
  (`SemB.iter_eq_iterFuel_of_ret`, through `ResultView.eq_of_le`);
* a *total* proof of the unrolling is one of the loop (`SemB.iter_of_iterFuel_total`, for a base
  whose view the program logic can read, `ResultView.Logic`): proving the out-of-fuel bottom
  unreachable is the unwinding assertion, which shows that every run leaves within `k` steps.

Stated on `SemB` over a generic base because none of it needs more than whether a run ended and
with what, which is the view. So all four hold at every base with a view and a logic, such as
`Option` and the log base `LogBase Ev` (through the `StateT` lifts of both type classes). The run
of `stuck`, which an unrolling continues with where its fuel runs out, is `SemB.run_stuck`
(`FVM.Core.Machine.Stack`); `vcgen` proves the total triple
of an unrolling with `SemB.stuck_spec_total` (`FVM.Core.Machine.StackLogic`), whose verification
condition at `stuck` is that it is unreachable.

**Credits.** Bounded unrolling and the unwinding assertion, which checks that a loop never needs
more than its bound, are CBMC's (Clarke, Kroening and Lerda, 2004)
(docs: credits, "The machine layer").
-/

open Lean.Order Std.WP

namespace FVM

namespace SemB

section Bounded
variable {ε σ : Type} {B : Type → Type} [Monad B] [∀ α, CCPO (B α)] [MonoBind B] [Stuck B]
  {S R : Type}

/-- The run of an unrolling is below the loop's run, from every state. -/
theorem run_iterFuel_le (step : S → SemB ε σ B (S ⊕ R)) (k : Nat) (s : S) (st : σ) :
    (iterFuel step k s).run st ⊑ (iter step s).run st :=
  iterFuel_le_iter step k s st

variable [ResultView B]

/-- A run that ended with fuel is the loop's run: same result, state and end position. -/
theorem run_iter_of_iterFuel {step : S → SemB ε σ B (S ⊕ R)} {k : Nat} {s : S} {st : σ}
    {i : ResultView.Pos B} {p : (Except ε R × σ) × ResultView.Pos B}
    (h : view ((iterFuel step k s).run st) i = some p) : view ((iter step s).run st) i = some p :=
  ResultView.view_le h (run_iterFuel_le step k s st)

/-- A bounded bug is a real bug: an outcome reached within `k` steps is reached by the loop,
in the same state and at the same end position (after the same events, on a base that records
them). -/
theorem bounded_bug_real {step : S → SemB ε σ B (S ⊕ R)} {k : Nat} {s : S} {st st' : σ}
    {i j : ResultView.Pos B} {e : ε}
    (h : view ((iterFuel step k s).run st) i = some ((.error e, st'), j)) :
    view ((iter step s).run st) i = some ((.error e, st'), j) :=
  run_iter_of_iterFuel h

/-- A bounded proof is correct up to the bound: if every run of the unrolling with fuel `k` that
ends from `i` satisfies `Q`, every run of the loop that leaves within `k` steps is one of them, and
satisfies `Q`. Runs longer than the bound are unconstrained. -/
theorem bounded_sound {step : S → SemB ε σ B (S ⊕ R)} {k : Nat} {s : S} {i : ResultView.Pos B}
    {Q : Except ε R × σ → ResultView.Pos B → Prop}
    (h : ∀ st p j, view ((iterFuel step k s).run st) i = some (p, j) → Q p j)
    {st : σ} {j : ResultView.Pos B} {p : Except ε R × σ}
    (hk : view ((iterFuel step k s).run st) i = some (p, j)) :
    view ((iter step s).run st) i = some (p, j) ∧ Q p j :=
  ⟨run_iter_of_iterFuel hk, h st p j hk⟩

/-- When the bound covers every run, bounded = full: if the unrolling with fuel `k` ends from
every state and position, it is the loop. -/
theorem iter_eq_iterFuel_of_ret {step : S → SemB ε σ B (S ⊕ R)} {k : Nat} {s : S}
    (h : ∀ st i, view ((iterFuel step k s).run st) i ≠ none) : iter step s = iterFuel step k s := by
  funext st
  exact ResultView.eq_of_le (h st) (run_iterFuel_le step k s st)

end Bounded

section BoundedLogic
variable {ε σ : Type} {B : Type → Type} [Monad B] [∀ α, CCPO (B α)] [MonoBind B] [Stuck B]
  [ResultView B] {Pred EPred : Type} [Assertion Pred] [Assertion EPred]
  [WPMonad B Pred EPred] [ResultView.Logic B Pred EPred] {S R : Type}

/-- **The unwinding assertion**: a total-correctness triple of the unrolling with fuel `k`
(exception postcondition `ResultView.Logic.total B`, so the out-of-fuel bottom is unreachable) is a
triple of the loop, for any exception postcondition of the base. From each state and position, the
unrolling's run ended (`wp_total`), so it is the loop's run, and the `wp` of both is the
postcondition at the same end (`wp_some`). After CBMC's unwinding assertion
(docs: credits, "The machine layer"). -/
theorem iter_of_iterFuel_total (step : S → SemB ε σ B (S ⊕ R)) (k : Nat) (s : S)
    (pre : σ → Pred) (post : R → σ → Pred) (EU : ε → σ → Pred) (Q : EPred)
    (h : Triple (iterFuel step k s) pre post (EU, ResultView.Logic.total B)) :
    Triple (iter step s) pre post (EU, Q) := by
  rw [triple_iff_holds] at h ⊢
  intro st i hp
  have hw := h st i hp
  cases hv : view ((iterFuel step k s).run st) i with
  | none => exact absurd hv (ResultView.Logic.wp_total _ hw)
  | some q =>
    obtain ⟨p, j⟩ := q
    rw [ResultView.Logic.wp_some _ _ (run_iter_of_iterFuel hv)]
    rwa [ResultView.Logic.wp_some _ _ hv] at hw

end BoundedLogic

end SemB

end FVM
