import Std.WP
import FVM.Core.Iteration.Fuel

/-!
# Result views of a base monad

The machine layer is generic over the base monad `B` it runs in (docs: bases, "What a base is"):
`Option` for executable checks, a base whose runs keep their events for event histories, the log
base `LogBase Ev` for an event log that only a run that ended reports. Bounded checks and time
travel are statements about *whether a run ended and with what*; this type class names that
observation once, so they are stated over every base that has it instead of once per base.

A view is a monad morphism into `StateT Pos Option` such that a run more defined than an ended run
ends the same way, and such that if the supremum of a chain of runs ends with a result, one of the
runs already does. Those are exactly the facts the fuel-adequacy argument (`view_iter_iff`) uses, so
any base with a view gets "a loop ends iff some unrolling does" for free. A position is what the
base holds when the run starts, and a view reports the position the run ends at: nothing (`Option`,
positions `Unit`), an event history that a run can only extend (a base whose runs keep their
events), or a state that a run may read and overwrite (the `StateT` lift; the log of `LogBase Ev`
is such a state). A `StateT` run is a function of its start state, so neither the end of a run nor
`bind` would be expressible without the start position.

`ResultView.Logic` is the second type class: what the program logic needs to read a `wp` through a
view, so that contract-transfer statements (bounded checks, time travel) are stated once over
every base.

Instances here, for both type classes: `Option`, and the lift through `StateT σ` (positions carry
the state next to the base's). The module also names the log base: the lift through `StateT` covers
`LogBase Ev`, which is `StateT (List Ev) Option`. There is deliberately no direct `LogBase Ev`
instance: it would form a diamond with the lift. A base defined in a higher layer states its
instances where it is defined.
-/

open Lean.Order

namespace FVM

/-- **A result view of a base monad.** A run, observed from a position `i` (what the base holds
when it starts: a history, a state, or nothing), has ended with a value and the position it ended
at (`some (a, j)`), or has no result (`none`: it diverged, or is the bottom). The view is a monad
morphism into `StateT Pos Option` (`view_pure`, `view_bind`); a run more defined than an ended run
ends the same way (`view_le`), and a run that ends from every position is below nothing but itself
(`eq_of_le`); if the supremum of a chain of runs ends with `p`, one of the runs already does
(`adm_view`). -/
class ResultView (B : Type → Type) [Monad B] [∀ α, CCPO (B α)] where
  /-- Positions: what the base holds when a run starts (the history of a base whose runs keep their
  events, a `StateT` lift's state, `Unit` for `Option`). -/
  Pos : Type
  /-- The run of `x` from position `i`: `some (a, j)` if it ended, `none` otherwise. -/
  view : {α : Type} → B α → Pos → Option (α × Pos)
  /-- `pure a` ends at once with `a`, at the position it started from. -/
  view_pure : ∀ {α : Type} (a : α) (i : Pos), view (pure a) i = some (a, i)
  /-- A bind runs `x`, then `f` on its value from the position `x` ended at; without a result
  from `x`, it has none. -/
  view_bind : ∀ {α β : Type} (x : B α) (f : α → B β) (i : Pos),
    view (x >>= f) i = (view x i).bind fun p => view (f p.1) p.2
  /-- A run more defined than an ended run ends the same way. -/
  view_le : ∀ {α : Type} {x y : B α} {i : Pos} {p : α × Pos},
    view x i = some p → x ⊑ y → view y i = some p
  /-- A run that ends from every position is below nothing but itself. -/
  eq_of_le : ∀ {α : Type} {x y : B α}, (∀ i, view x i ≠ none) → x ⊑ y → y = x
  /-- If the supremum of a chain of runs ends with `p`, one of the runs already does. Stated as:
  "ends with `p` implies `Q`" is admissible, for every `Q`. -/
  adm_view : ∀ {α : Type} (i : Pos) (p : α × Pos) (Q : Prop),
    admissible (fun x : B α => view x i = some p → Q)

export ResultView (view)

namespace ResultView

variable {B : Type → Type} [Monad B] [∀ α, CCPO (B α)] [ResultView B] {α β : Type}

/-- The bottom has no result (from compactness: the bottom is the supremum of the empty chain). -/
theorem view_bot (i : Pos B) : view (bot : B α) i = none := by
  cases h : view (bot : B α) i with
  | none => rfl
  | some p =>
    exact absurd h (adm_view (B := B) i p False _ (chain_empty _) (fun _ hx => absurd hx id))

/-- A stuck run has no result: `stuck` is the bottom. -/
theorem view_stuck [Stuck B] (i : Pos B) : view (stuck : B α) i = none := by
  rw [stuck_eq_bot]; exact view_bot i

/-- The view commutes with `map`: a consequence of `view_bind` and `view_pure`. -/
theorem view_map [LawfulMonad B] (g : α → β) (x : B α) (i : Pos B) :
    view (g <$> x) i = (view x i).map fun p => (g p.1, p.2) := by
  rw [← bind_pure_comp, view_bind]
  cases view x i with
  | none => rfl
  | some p => simp only [Option.bind_some, view_pure, Option.map_some]

/-- **Fuel is adequate on every base** (generalises `iter_eq_some_iff` from `Option`): a loop
ends with `p` iff some unrolling does. -/
theorem view_iter_iff [MonoBind B] [Stuck B] {S R : Type} (step : S → B (S ⊕ R)) (s : S)
    (i : Pos B) (p : R × Pos B) :
    view (iter step s) i = some p ↔ ∃ k, view (iterFuel step k s) i = some p := by
  refine ⟨?_, fun ⟨k, hk⟩ => view_le hk (iterFuel_le_iter step k s)⟩
  revert s i p
  apply iter.fixpoint_induct step
    (fun X => ∀ s i p, view (X s) i = some p → ∃ k, view (iterFuel step k s) i = some p)
  · exact admissible_pi _ fun s => admissible_pi _ fun i => admissible_pi _ fun p =>
      adm_at s (adm_view i p _)
  · intro X ih s i p h
    change view (step s >>= kont X) i = some p at h
    rw [view_bind] at h
    cases hs : view (step s) i with
    | none => rw [hs] at h; cases h
    | some q =>
      rw [hs, Option.bind_some] at h
      obtain ⟨x, j⟩ := q
      cases x with
      | inl s' =>
        obtain ⟨k, hk⟩ := ih s' j p h
        exact ⟨k + 1, by rw [iterFuel_succ, view_bind, hs, Option.bind_some]; exact hk⟩
      | inr r =>
        exact ⟨1, by rw [iterFuel_succ, view_bind, hs, Option.bind_some]; exact h⟩

end ResultView

/-! ## Instances -/

/-- The log base: `Option` with a log of events of type `Ev` in its state. A run that halts keeps
the events it recorded in its final log; a run that never ends is `none` and loses them.
Reducible, so the instances of `Option` and their lifts through `StateT` apply: its positions are
the log so far, `List Ev × Unit` (docs: bases, "The log base"). -/
abbrev LogBase (Ev : Type) := StateT (List Ev) Option

/-- `Option`: no positions (`Unit`); `some a` is the run that ended with `a`. -/
instance instResultViewOption : ResultView Option where
  Pos := Unit
  view x _ := x.map (·, ())
  view_pure _ _ := rfl
  view_bind x f i := by cases x <;> rfl
  view_le {_ x y _ _} h hle := by
    cases x with
    | none => cases h
    | some a => rw [_root_.Option.eq_of_some_le hle]; exact h
  eq_of_le {_ x y} h hle := by
    cases x with
    | none => exact absurd rfl (h ())
    | some a => exact _root_.Option.eq_of_some_le hle
  adm_view _ _ Q := by
    change admissible fun x : FlatOrder none => (Option.map (·, ()) x) = _ → Q
    apply admissible_flatOrder; intro h; cases h

/-- The lift through `StateT σ`: positions carry the state next to the base's position. It covers
the log base `LogBase Ev` (positions `List Ev × Unit`). -/
instance instResultViewStateT {σ : Type} {B : Type → Type} [Monad B] [∀ α, CCPO (B α)]
    [ResultView B] : ResultView (StateT σ B) where
  Pos := σ × ResultView.Pos B
  view x p := (view (x p.1) p.2).map fun q => (q.1.1, (q.1.2, q.2))
  view_pure a p := by
    show (view (pure (a, p.1) : B _) p.2).map _ = _
    rw [ResultView.view_pure]; rfl
  view_bind x f p := by
    show (view (x p.1 >>= fun q => f q.1 q.2) p.2).map _ = _
    rw [ResultView.view_bind]
    cases view (x p.1) p.2 <;> rfl
  view_le {_ x y p q} h hle := by
    simp only [Option.map_eq_some_iff] at h ⊢
    obtain ⟨r, hr, rfl⟩ := h
    exact ⟨r, ResultView.view_le hr (hle p.1), rfl⟩
  eq_of_le {_ x y} h hle := by
    funext s
    refine ResultView.eq_of_le (fun i hi => h (s, i) ?_) (hle s)
    show Option.map _ _ = none; rw [hi]; rfl
  adm_view {α} p q Q := by
    have key : admissible (fun y : B (α × σ) =>
        (view y p.2).map (fun q => (q.1.1, (q.1.2, q.2))) = some q → Q) := by
      have : (fun y : B (α × σ) => (view y p.2).map (fun q => (q.1.1, (q.1.2, q.2))) = some q → Q) =
          fun y => ∀ r, view y p.2 = some r → (r.1.1, (r.1.2, r.2)) = q → Q := by
        funext y; apply propext; simp only [Option.map_eq_some_iff]
        exact ⟨fun h r hr hq => h ⟨r, hr, hq⟩, fun h ⟨r, hr, hq⟩ => h r hr hq⟩
      rw [this]
      exact admissible_pi _ fun r => ResultView.adm_view _ _ _
    exact admissible_apply (β := fun _ : σ => B (α × σ))
      (fun _ y => (view y p.2).map (fun q => (q.1.1, (q.1.2, q.2))) = some q → Q) p.1 key

/-! ## The logic of a result view -/

open Std.WP

/-- **A result view the program logic can read.** Assertions are evaluated at positions (`holds`)
and ordered pointwise (`le_iff`); the `wp` of a run that ended is its postcondition at the end
position (`wp_some`); `wp` is exact on `bind` (`wp_bind`, where `WPMonad` only gives `⊑`), so the
`wp` of a bind is the `wp` of its first part with the second's as postcondition, in both
directions; a run without a result ignores what follows it (`wp_bind_none`); one exception
postcondition, `total`, excludes runs without a result (`wp_total`).

`holds` and `le_iff` cannot infer `B` from `Pred` (`Pos` is not injective): write
`ResultView.Logic.le_iff (B := B)`, and `ResultView.Logic.total B`. -/
class ResultView.Logic (B : Type → Type) [Monad B] [∀ α, CCPO (B α)] [ResultView B]
    (Pred EPred : outParam Type) [Assertion Pred] [Assertion EPred] [WPMonad B Pred EPred] where
  /-- An assertion evaluated at a position. -/
  holds : Pred → ResultView.Pos B → Prop
  /-- Assertions are ordered pointwise: `P ⊑ P'` iff `P'` holds at every position where `P` does. -/
  le_iff : ∀ {P P' : Pred}, P ⊑ P' ↔ ∀ i, holds P i → holds P' i
  /-- The `wp` of a run that ends from `i` with `a` at `j` holds at `i` iff the postcondition of
  `a` holds at `j`. -/
  wp_some : ∀ {α : Type} {x : B α} {i j : ResultView.Pos B} {a : α} (post : α → Pred) (Q : EPred),
    view x i = some (a, j) → (holds (wp x post Q) i ↔ holds (post a) j)
  /-- `wp` is exact on `bind`, at every position, where `WPMonad` gives only `⊑`: the `wp` of a
  bind is the `wp` of its first part with the second's as postcondition. -/
  wp_bind : ∀ {α β : Type} (x : B α) (f : α → B β) (post : β → Pred) (Q : EPred)
    (i : ResultView.Pos B),
    holds (wp (x >>= f) post Q) i ↔ holds (wp x (fun a => wp (f a) post Q) Q) i
  /-- A run without a result from `i` ignores what follows it: at `i`, the `wp` of `x >>= f` does
  not depend on `f` or on the postcondition. -/
  wp_bind_none : ∀ {α β : Type} {x : B α} {i : ResultView.Pos B} (f f' : α → B β)
    (post post' : β → Pred) (Q : EPred),
    view x i = none → (holds (wp (x >>= f) post Q) i ↔ holds (wp (x >>= f') post' Q) i)
  /-- The exception postcondition that excludes runs without a result (total correctness). -/
  total : EPred
  /-- A `wp` whose exception postcondition is `total` holds only of a run that ends. -/
  wp_total : ∀ {α : Type} {x : B α} {i : ResultView.Pos B} (post : α → Pred),
    holds (wp x post total) i → view x i ≠ none

namespace ResultView.Logic

variable {B : Type → Type} [Monad B] [∀ α, CCPO (B α)] [ResultView B] {Pred EPred : Type}
  [Assertion Pred] [Assertion EPred] [WPMonad B Pred EPred] [ResultView.Logic B Pred EPred]
  {α : Type}

/-- The `wp` of `pure a` is the postcondition of `a`, at the same position (`wp_some` on
`view_pure`). -/
theorem wp_pure (a : α) (post : α → Pred) (Q : EPred) (i : ResultView.Pos B) :
    holds (B := B) (wp (pure a : B α) post Q) i ↔ holds (B := B) (post a) i :=
  wp_some post Q (ResultView.view_pure a i)

end ResultView.Logic

/-- `Option`: `Prop` assertions, a `Unit`-indexed exception postcondition; `none` fails every
`wp` whose exception postcondition is `fun _ => False`. -/
instance instResultViewLogicOption : ResultView.Logic Option Prop (Unit → Prop) where
  holds P _ := P
  le_iff := ⟨fun h _ => h, fun h => h ()⟩
  wp_some {_ x i j a} post Q h := by
    cases x with
    | none => cases h
    | some a' => cases h; exact Iff.rfl
  wp_bind x f post Q i := by cases x <;> exact Iff.rfl
  wp_bind_none {_ _ x i} f f' post post' Q h := by
    cases x with
    | none => exact Iff.rfl
    | some a => cases h
  total := fun _ => False
  wp_total {_ x i} post h := by
    cases x with
    | none => exact absurd h id
    | some a => intro h'; cases h'

/-- The lift through `StateT σ`: an assertion is a family indexed by the state, evaluated at the
state part of the position; the exception postcondition and `total` are the base's. Every law is
the base's law at the run from the position's state (`x p.1`), whose view the lifted view maps. -/
instance instResultViewLogicStateT {σ : Type} {B : Type → Type} [Monad B] [∀ α, CCPO (B α)]
    [ResultView B] {Pred EPred : Type} [Assertion Pred] [Assertion EPred] [WPMonad B Pred EPred]
    [ResultView.Logic B Pred EPred] : ResultView.Logic (StateT σ B) (σ → Pred) EPred where
  holds P p := ResultView.Logic.holds (B := B) (P p.1) p.2
  le_iff {P P'} := by
    constructor
    · intro h p hp
      exact (ResultView.Logic.le_iff (B := B)).1 (h p.1) p.2 hp
    · intro h s
      exact (ResultView.Logic.le_iff (B := B)).2 fun i hi => h (s, i) hi
  wp_some {α x i j a} post Q h := by
    change (view (x i.1) i.2).map _ = _ at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨⟨a', s'⟩, j'⟩, hv, hq⟩ := h
    cases hq
    exact ResultView.Logic.wp_some (B := B) (fun p => post p.1 p.2) Q hv
  wp_bind x f post Q i := ResultView.Logic.wp_bind (B := B) (x i.1) (fun p => f p.1 p.2)
    (fun p => post p.1 p.2) Q i.2
  wp_bind_none {α β x i} f f' post post' Q h := by
    have hv : view (x i.1) i.2 = none := by
      change (view (x i.1) i.2).map _ = none at h
      cases hv : view (x i.1) i.2 with
      | none => rfl
      | some _ => rw [hv] at h; cases h
    exact ResultView.Logic.wp_bind_none (B := B) (fun p => f p.1 p.2) (fun p => f' p.1 p.2)
      (fun p => post p.1 p.2) (fun p => post' p.1 p.2) Q hv
  total := ResultView.Logic.total B
  wp_total {α x i} post h := by
    have := ResultView.Logic.wp_total (B := B) (x := x i.1) (i := i.2) (fun p => post p.1 p.2) h
    change (view (x i.1) i.2).map _ ≠ none
    intro h'; apply this
    cases hv : view (x i.1) i.2 with
    | none => rfl
    | some _ => rw [hv] at h'; cases h'

end FVM
