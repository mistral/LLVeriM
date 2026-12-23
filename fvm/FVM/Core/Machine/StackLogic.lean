import Std.WP
import FVM.Core.Machine.View
import FVM.Core.Machine.Stack

/-!
# The `wp` of `SemB`, read through the view of its base

On the monad `SemB ε σ B`, the `wp` of a computation from a state is the base's `wp` of its run,
with the normal postcondition at a result and the outcome postcondition at an outcome, both given
the final state (`SemB.wp_eq_run`, by `rfl`). On a base whose program logic reads through its view
(`ResultView.Logic`), that `wp` is then read off the view, from every state and position:

* a triple is an implication at every state and position (`SemB.triple_iff_holds`);
* the `wp` of a run that ended is its postcondition at the end (`SemB.holds_wp_of_view_some`);
  for `pure`, at the same position (`ResultView.Logic.wp_pure`);
* the `wp` of a run without a result reads neither the normal nor the outcome postcondition
  (`SemB.holds_wp_of_view_none`).

The contract statements on `SemB` (bounded checks, time travel) are proved through these.

**`stuck` for `vcgen`.** Where its fuel runs out, an unrolling continues with `stuck`, which has
no result (`ResultView.view_stuck`). Under total correctness (exception postcondition
`ResultView.Logic.total B`) no position satisfies its `wp` (`ResultView.Logic.wp_total`), so its
exact precondition is `⊥`: `SemB.stuck_spec_total`, registered for `vcgen`, makes `vcgen` prove the
total triple of an unrolling that the unwinding assertion (`SemB.iter_of_iterFuel_total`) asks for,
on every such base. Its priority is low, so a base with its own specification of `stuck` (one that
also covers partial correctness) keeps it.
-/

open Lean.Order Std.WP

namespace FVM

namespace SemB

section Run

variable {ε σ : Type} {B : Type → Type} [Monad B] {Pred EPred : Type} [Assertion Pred]
  [Assertion EPred] [WPMonad B Pred EPred] {α : Type}

/-- **The `wp` of `SemB` is the base's `wp` of the run**: the normal postcondition at a result,
the outcome postcondition at an outcome (`pushExcept`), the base's exception postcondition `Q`
otherwise. -/
theorem wp_eq_run (x : SemB ε σ B α) (post : α → σ → Pred) (EU : ε → σ → Pred) (Q : EPred)
    (s : σ) : wp x post (EU, Q) s = wp (x.run s) (fun p => pushExcept post EU p.1 p.2) Q := rfl

end Run

section Logic

variable {ε σ : Type} {B : Type → Type} [Monad B] [∀ α, CCPO (B α)] [ResultView B] {α : Type}
  {Pred EPred : Type} [Assertion Pred] [Assertion EPred] [WPMonad B Pred EPred]
  [ResultView.Logic B Pred EPred]

open ResultView.Logic (holds)

/-- **A triple on `SemB`, read at the base's positions**: from every state and position where
the precondition holds, the `wp` of the run holds (`le_iff` at each state, `wp_eq_run`). -/
theorem triple_iff_holds (x : SemB ε σ B α) (P : σ → Pred) (Q : α → σ → Pred)
    (EU : ε → σ → Pred) (D : EPred) :
    Triple x P Q (EU, D) ↔ ∀ s i, holds (B := B) (P s) i →
      holds (B := B) (wp (x.run s) (fun p => pushExcept Q EU p.1 p.2) D) i :=
  ⟨fun t s => (ResultView.Logic.le_iff (B := B)).1 (t.le_wp s),
    fun h => ⟨fun s => (ResultView.Logic.le_iff (B := B)).2 (h s)⟩⟩

/-- **The `wp` of a run that ended** is its postcondition at the end position: the normal one on
a result, the outcome one on an outcome. Read off the base's view (`ResultView.Logic.wp_some`):
the `wp` of `SemB` is the base's `wp` of the run. -/
theorem holds_wp_of_view_some (x : SemB ε σ B α) (post : α → σ → Pred) (EU : ε → σ → Pred)
    (Q : EPred) {s : σ} {i j : ResultView.Pos B} {r : Except ε α} {s' : σ}
    (h : view (x.run s) i = some ((r, s'), j)) :
    holds (B := B) (wp x post (EU, Q) s) i ↔ holds (B := B) (pushExcept post EU r s') j :=
  ResultView.Logic.wp_some (fun p : Except ε α × σ => pushExcept post EU p.1 p.2) Q h

/-- **The `wp` of a run without a result** does not read the normal or outcome postcondition:
only the base's exception postcondition `Q` (divergence) decides it. From
`ResultView.Logic.wp_bind_none` with `pure` continuations. -/
theorem holds_wp_of_view_none [LawfulMonad B] {x : SemB ε σ B α} {s : σ} {i : ResultView.Pos B}
    (h : view (x.run s) i = none) (post post' : α → σ → Pred) (EU EU' : ε → σ → Pred)
    (Q : EPred) :
    holds (B := B) (wp x post (EU, Q) s) i ↔ holds (B := B) (wp x post' (EU', Q) s) i := by
  have := ResultView.Logic.wp_bind_none (B := B) pure pure
    (fun p => pushExcept post EU p.1 p.2) (fun p => pushExcept post' EU' p.1 p.2) Q h
  rw [bind_pure] at this
  exact this

/-- **`stuck` under total correctness**, on every base whose logic reads through its view: the
precondition is `⊥`, which is exact, since `stuck` has no result (`ResultView.view_stuck`) and
`total` holds of no run without one (`ResultView.Logic.wp_total`). Provisional. Registered for
`vcgen` at low priority, so that a base's own specification of `stuck` is tried first. -/
@[spec low] theorem stuck_spec_total [Stuck B] (post : α → σ → Pred) (EU : ε → σ → Pred) :
    Triple (stuck : SemB ε σ B α) (fun _ => ⊥) post (EU, ResultView.Logic.total B) :=
  ⟨fun _ => bot_le _⟩

end Logic

end SemB

end FVM
