import Std.WP
import FVM.Core.Machine.View
import FVM.Core.Machine.Stack
import FVM.Core.Machine.StackLogic

/-!
# A class of outcomes as exceptions or as any behaviour

A refinement may read a class of outcomes, picked by a predicate `isUB`, as any behaviour: once one
run of a program reaches such an outcome, every behaviour is possible, including behaviours whose
earlier events differ from the ones that run produced before the outcome (*time travel*; docs:
machine layer, "FVM.Core.Machine.TimeTravel"). In the monad `SemB`, the same outcome is an
exception: the run stops, keeping its state and what the base recorded so far. For safety the two
readings agree:

**`behAny_iff_exc`**: for every specification that excludes at least one behaviour, "every behaviour
in the any-behaviour reading satisfies `Q`" is equivalent to "under every resolution of the internal
choices, the run does not reach the class and its behaviour satisfies `Q`". Time travel only changes
the behaviours of runs that a safety proof shows do not exist. So safety is proved with the
exception reading, where these outcomes are outcomes like any other; the any-behaviour reading is
stated here to show that this is sound. A program that reaches the class under one resolution meets
no non-trivial specification under the any-behaviour reading (`not_behAny_of_reachesUB`), which is
why an outcome postcondition accepting the class is unsound under that reading
(`SemB.ub_post_true_unsound`).

**Names.** `isUB`, `ReachesUB`, `forall_noUB_iff_wp` and `ub_post_true_unsound` take their names
from undefined behaviour, the class that a language usually reads this way. The statements hold
for every class.

The statement is generic in the types of resolutions and of behaviours (`BehAny`), then
instantiated on the monad `SemB ε σ B` over any base with a result view: a program with internal
choices is a family `x : O → SemB ε σ B α` (one run per resolution of the internal choices, every
other input fixed), a behaviour is a run of the base, and "reaches the class" is read through the
view from a position (`SemB.ReachesUB`), so the same statement covers the `Option` base, the log
base `LogBase Ev` and a base whose runs keep their events. The `wp` reading
(`SemB.forall_noUB_iff_wp`, `SemB.behAny_iff_wp`) needs a base whose logic can be read through the
view (`ResultView.Logic`, read with `FVM.Core.Machine.StackLogic`): the exception reading is the
`wp` with the class excluded from the outcome postcondition (`False` wherever `isUB e`;
docs: machine layer, "Time travel"). The base's assertions are abstract here, so "excluded" is a
hypothesis on the outcome postcondition (`hEU'`) rather than a conjunct written in it.

**Scope of `ReachesUB`:** it detects the class raised as an outcome. A silent divergence that a
language forbids is not an outcome but a run without a result; it is ruled out by the divergence
postcondition, not by `ReachesUB`.

**Credits.** Time travel is described in the section "Time Travel" of LLVM's guide to undefined
behaviour (docs: credits, "The machine layer"); `behAny_iff_exc` is FVM's own
(docs: credits, "Original to FVM").
-/

open Lean.Order Std.WP

namespace FVM

section Generic

variable {O B : Type}

/-- The behaviours of a program in the any-behaviour reading: if the run under some resolution of
the internal choices reaches the class, every behaviour; otherwise the behaviours of the runs.
`isUB o` says the run under the resolution `o` reaches the class, `obs o` is its behaviour when it
does not. -/
def BehAny (isUB : O → Prop) (obs : O → B) : B → Prop :=
  fun b => (∃ o, isUB o) ∨ (∃ o, ¬ isUB o ∧ obs o = b)

/-- **The any-behaviour reading and the exception reading agree on safety**: for a specification `Q`
that rules out at least one behaviour, the behaviours that `BehAny` gives satisfy `Q` iff under no
resolution of the internal choices does the run reach the class, and every run satisfies `Q`. -/
theorem behAny_iff_exc (isUB : O → Prop) (obs : O → B) (Q : B → Prop) (hQ : ∃ b, ¬ Q b) :
    (∀ b, BehAny isUB obs b → Q b) ↔ (∀ o, ¬ isUB o ∧ Q (obs o)) := by
  constructor
  · intro h o
    have hno : ¬ isUB o := fun hu => by
      obtain ⟨b, hb⟩ := hQ; exact hb (h b (.inl ⟨o, hu⟩))
    exact ⟨hno, h _ (.inr ⟨o, hno, rfl⟩)⟩
  · rintro h b (⟨o, hu⟩ | ⟨o, _, rfl⟩)
    · exact absurd hu (h o).1
    · exact (h o).2

/-- A program that reaches the class under some resolution of the internal choices meets no
specification that rules out a behaviour, under the any-behaviour reading. -/
theorem not_behAny_of_reachesUB (isUB : O → Prop) (obs : O → B) (Q : B → Prop) (hQ : ∃ b, ¬ Q b)
    (o₀ : O) (hub : isUB o₀) : ¬ (∀ b, BehAny isUB obs b → Q b) := by
  intro h; obtain ⟨b, hb⟩ := hQ; exact hb (h b (.inl ⟨o₀, hub⟩))

end Generic

namespace SemB

section View

variable {ε σ : Type} {B : Type → Type} [Monad B] [∀ α, CCPO (B α)] [ResultView B] {α : Type}

/-- The run of `x` from state `s`, observed from position `i`, ends with an outcome satisfying
`isUB`. Read through the view, so a run without a result (divergence, `stuck`) never reaches the
class: a forbidden divergence is a divergence postcondition's business (docs: machine layer, "Time
travel"). -/
def ReachesUB (isUB : ε → Prop) (x : SemB ε σ B α) (s : σ) (i : ResultView.Pos B) : Prop :=
  ∃ e s' j, view (x.run s) i = some ((.error e, s'), j) ∧ isUB e

/-- `throw e` reaches the class exactly when `isUB e`, from every state and position. -/
theorem reachesUB_throw (isUB : ε → Prop) (e : ε) (s : σ) (i : ResultView.Pos B) :
    ReachesUB isUB (throw e : SemB ε σ B α) s i ↔ isUB e := by
  constructor
  · rintro ⟨e', s', j, h, hu⟩
    rw [run_throw, ResultView.view_pure] at h
    cases h; exact hu
  · intro hu; exact ⟨e, s, i, by rw [run_throw, ResultView.view_pure], hu⟩

/-- The behaviours, in the any-behaviour reading, of a program whose resolutions of the internal
choices range over `O` (`x o` is the run under the resolution `o`), from state `s` and position `i`:
if the run under one resolution reaches the class, every run of the base is possible. Every other
input of the run (a reader value, say) is fixed inside `x`. -/
def behAny {O : Type} (isUB : ε → Prop) (x : O → SemB ε σ B α) (s : σ) (i : ResultView.Pos B) :
    B (Except ε α × σ) → Prop :=
  BehAny (fun o => ReachesUB isUB (x o) s i) (fun o => (x o).run s)

/-- **`behAny_iff_exc` on `SemB`**, on every base: the behaviours that `SemB.behAny` gives meet a
`Q` that rules out at least one behaviour iff, under every resolution of the internal choices, the
run does not reach the class and meets `Q`. -/
theorem behAny_iff_exc {O : Type} (isUB : ε → Prop) (x : O → SemB ε σ B α) (s : σ)
    (i : ResultView.Pos B) (Q : B (Except ε α × σ) → Prop) (hQ : ∃ b, ¬ Q b) :
    (∀ b, behAny isUB x s i b → Q b) ↔ ∀ o, ¬ ReachesUB isUB (x o) s i ∧ Q ((x o).run s) :=
  FVM.behAny_iff_exc _ _ Q hQ

end View

/-! ## The `wp` reading -/

section Logic

variable {ε σ : Type} {B : Type → Type} [Monad B] [∀ α, CCPO (B α)] [ResultView B] {α : Type}
  {Pred EPred : Type} [Assertion Pred] [Assertion EPred] [WPMonad B Pred EPred]
  [ResultView.Logic B Pred EPred]

open ResultView.Logic (holds)

/-- **The exception reading as a `wp`** (docs: machine layer, "FVM.Core.Machine.TimeTravel"): "the
class is not reached and the specification holds" is the `wp` whose outcome postcondition `EU'`
excludes the class (`False` wherever `isUB e`) and otherwise is `EU`. The base's assertions are
abstract, so `EU'` is given with its meaning (`hEU'`); on a base whose assertions read a history
`h`, it is `fun e s' h => ¬ isUB e ∧ EU e s' h`. -/
theorem forall_noUB_iff_wp [LawfulMonad B] (isUB : ε → Prop) (x : SemB ε σ B α) (s : σ)
    (i : ResultView.Pos B) (post : α → σ → Pred) (EU EU' : ε → σ → Pred) (Q : EPred)
    (hEU' : ∀ e s' j, holds (B := B) (EU' e s') j ↔ ¬ isUB e ∧ holds (B := B) (EU e s') j) :
    (¬ ReachesUB isUB x s i ∧ holds (B := B) (wp x post (EU, Q) s) i) ↔
      holds (B := B) (wp x post (EU', Q) s) i := by
  cases hv : view (x.run s) i with
  | none =>
    rw [holds_wp_of_view_none hv post post EU EU' Q]
    exact and_iff_right fun ⟨_, _, _, h, _⟩ => nomatch hv.symm.trans h
  | some p =>
    obtain ⟨⟨r, s'⟩, j⟩ := p
    rw [holds_wp_of_view_some x post EU Q hv, holds_wp_of_view_some x post EU' Q hv]
    cases r with
    | ok a => exact and_iff_right fun ⟨_, _, _, h, _⟩ => nomatch hv.symm.trans h
    | error e =>
      have hub : ReachesUB isUB x s i ↔ isUB e :=
        ⟨fun ⟨_, _, _, h, hu⟩ => by cases hv.symm.trans h; exact hu, fun hu => ⟨e, s', j, hv, hu⟩⟩
      rw [hub, pushExcept_error, pushExcept_error, hEU']

/-- A specification on behaviours, read off by `wp` from position `i₀`: result or outcome, final
state, and what the base records. It does not mention the resolution of the internal choices: a
behaviour does not record the resolution that produced it, so a specification of the behaviours that
`behAny` gives can read only the behaviour. -/
def spec (post : α → σ → Pred) (EU : ε → σ → Pred) (Q : EPred) (i₀ : ResultView.Pos B) :
    B (Except ε α × σ) → Prop :=
  fun b => holds (B := B) (wp b (fun p => pushExcept post EU p.1 p.2) Q) i₀

/-- **The any-behaviour reading against a `wp`**, on every base with a logic: the behaviours in this
reading meet a specification on behaviours (`spec`) that excludes at least one behaviour iff, under
every resolution of the internal choices, the program meets it with the class excluded from the
outcome postcondition. -/
theorem behAny_iff_wp [LawfulMonad B] {O : Type} (isUB : ε → Prop) (x : O → SemB ε σ B α) (s : σ)
    (i : ResultView.Pos B) (post : α → σ → Pred) (EU EU' : ε → σ → Pred) (Q : EPred)
    (hEU' : ∀ e s' j, holds (B := B) (EU' e s') j ↔ ¬ isUB e ∧ holds (B := B) (EU e s') j)
    (hQ : ∃ b, ¬ spec post EU Q i b) :
    (∀ b, behAny isUB x s i b → spec post EU Q i b) ↔
      ∀ o, holds (B := B) (wp (x o) post (EU', Q) s) i := by
  rw [behAny_iff_exc isUB x s i _ hQ]
  exact forall_congr' fun o => forall_noUB_iff_wp isUB (x o) s i post EU EU' Q hEU'

/-- **An outcome postcondition that accepts the class is unsound under the any-behaviour reading**:
`throw e` with `isUB e` meets every `wp` whose outcome postcondition accepts `e` (`hEU`), yet, as
soon as there is one resolution of the internal choices, its behaviours in this reading meet no
non-trivial specification. -/
theorem ub_post_true_unsound {O : Type} (isUB : ε → Prop) (e : ε) (he : isUB e)
    (s : σ) (i : ResultView.Pos B) (post : α → σ → Pred) (EU : ε → σ → Pred) (Q : EPred)
    (hEU : holds (B := B) (EU e s) i) (S : B (Except ε α × σ) → Prop) (hS : ∃ b, ¬ S b)
    (o₀ : O) :
    holds (B := B) (wp (throw e : SemB ε σ B α) post (EU, Q) s) i ∧
      ¬ ∀ b, behAny isUB (fun _ : O => (throw e : SemB ε σ B α)) s i b → S b :=
  ⟨(holds_wp_of_view_some _ post EU Q (by rw [run_throw, ResultView.view_pure])).mpr hEU,
   not_behAny_of_reachesUB _ _ S hS o₀ ((reachesUB_throw isUB e s i).mpr he)⟩

end Logic

end SemB

end FVM
