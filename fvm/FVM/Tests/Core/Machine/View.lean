import FVM.Core.Machine.View

/-!
# Tests for `FVM.Core.Machine.View`

* the `Option` view and the `StateT` lift (on `StateT (List Nat) Option`, the log base
  `LogBase Nat`, with the event log in the state) on concrete runs (`#guard`);
* fuel adequacy `view_iter_iff` on a countdown loop, at both bases;
* the five laws and the derived lemmas, instantiated; the view and the logic of `LogBase Nat`,
  found through the `abbrev`;
* `ResultView.Logic` at both bases: the `Option` instance and the `StateT` lift (`holds P (h, ())`
  is `P h`, `total` is `Option`'s), its laws and `ResultView.Logic.wp_pure`, on concrete runs.

`#guard` needs `DecidableEq` of the view's type, and instance search does not unfold `Pos B`
through the instance, so the checks go through `viewO`/`viewS`, which state the positions' type.
-/

open Lean.Order Std.WP

namespace FVM.Tests.Core.Machine.View

open FVM FVM.ResultView

/-- The `Option` view, at its positions `Unit`. -/
def viewO {α : Type} (x : Option α) : Option (α × Unit) := view x ()

/-- The lifted view on `StateT (List Nat) Option`, from the log `h`. -/
def viewS {α : Type} (x : StateT (List Nat) Option α) (h : List Nat) :
    Option (α × List Nat × Unit) :=
  view x (h, ())

/-! ## Concrete runs -/

#guard viewO (pure 3) = some (3, ())
#guard viewO (none : Option Nat) = none
#guard viewO (some 2 >>= fun n => some (n + 1)) = some (3, ())

/-- Append an event to the log, then return the log's length. -/
def logLen : StateT (List Nat) Option Nat := do
  modify (· ++ [7])
  return (← get).length

#guard viewS logLen [1] = some (2, [1, 7], ())
#guard viewS (logLen >>= fun _ => StateT.lift none : StateT (List Nat) Option Nat) [1] = none

/-- A countdown from `n`: `n` steps go round, then one leaves with `42`. -/
def countdown (n : Nat) : Option (Nat ⊕ Nat) :=
  if n = 0 then some (.inr 42) else some (.inl (n - 1))

/-- The same countdown logging each step on the `StateT` base. -/
def countdownS (n : Nat) : StateT (List Nat) Option (Nat ⊕ Nat) := do
  modify (· ++ [n])
  if n = 0 then return .inr 42 else return .inl (n - 1)

#guard viewO (iterFuel countdown 4 3) = some (42, ())
#guard viewO (iterFuel countdown 3 3) = none
#guard viewS (iterFuel countdownS 4 2) [9] = some (42, [9, 2, 1, 0], ())
#guard viewS (iterFuel countdownS 2 2) [9] = none

/-! ## Fuel adequacy -/

/-- The loop terminates, by the unrolling with fuel 4. -/
example : view (iter countdown 3) () = some (42, ()) :=
  (view_iter_iff countdown 3 () (42, ())).mpr ⟨4, rfl⟩

/-- ... and on the `StateT` base, with the log. -/
example : view (iter countdownS 2) (([9] : List Nat), ()) = some (42, ([9, 2, 1, 0], ())) :=
  (view_iter_iff countdownS 2 _ _).mpr ⟨4, rfl⟩

/-! ## The laws, instantiated -/

example : ResultView.Pos Option = Unit := rfl
example : ResultView.Pos (StateT (List Nat) Option) = (List Nat × Unit) := rfl

/-- The log base has the result view and its logic through the `StateT` lift, found through the
`abbrev`. -/
example : ResultView.Pos (LogBase Nat) = (List Nat × Unit) := rfl
example : ResultView.Logic (LogBase Nat) (List Nat → Prop) (Unit → Prop) := inferInstance

example (a : Nat) : view (pure a : Option Nat) () = some (a, ()) := view_pure (B := Option) a ()
example (x : Option Nat) (f : Nat → Option Bool) :
    view (x >>= f) () = (view x ()).bind fun p => view (f p.1) p.2 :=
  view_bind (B := Option) x f ()
example (y : Option Nat) (h : some 3 ⊑ y) : view y () = some (3, ()) :=
  view_le (B := Option) rfl h
example (y : Option Nat) (h : some 3 ⊑ y) : y = some 3 :=
  eq_of_le (B := Option) (fun _ h' => nomatch h') h
example (Q : Prop) : admissible (fun x : Option Nat => view x () = some (3, ()) → Q) :=
  adm_view (B := Option) () (3, ()) Q

example (x : StateT (List Nat) Option Nat) (f : Nat → StateT (List Nat) Option Bool)
    (i : List Nat × Unit) :
    view (x >>= f) i = (view x i).bind fun p => view (f p.1) p.2 :=
  view_bind x f i

example : view (bot : Option Nat) () = none := view_bot (B := Option) ()
example : view (stuck : StateT (List Nat) Option Nat) ([], ()) = none := view_stuck _
example (x : Option Nat) :
    view (Nat.succ <$> x) () = (view x ()).map fun p => (p.1.succ, p.2) :=
  view_map (B := Option) _ x ()

/-! ## The logic, on `Option` -/

example : ResultView.Logic.total Option = fun _ => False := rfl

/-- A terminated run's `wp` is its postcondition at the result. -/
example (x : Option Nat) (post : Nat → Prop) (h : view x () = some (3, ())) :
    ResultView.Logic.holds (B := Option) (wp x post fun _ => False) () ↔ post 3 :=
  ResultView.Logic.wp_some (B := Option) post _ h

/-- Total correctness excludes `none`. -/
example (x : Option Nat) (post : Nat → Prop) (h : wp x post (ResultView.Logic.total Option)) :
    view x () ≠ none :=
  ResultView.Logic.wp_total (B := Option) (i := ()) post h

example (P P' : Prop) : P ⊑ P' ↔ ∀ i, ResultView.Logic.holds (B := Option) P i →
    ResultView.Logic.holds (B := Option) P' i :=
  ResultView.Logic.le_iff

/-- `pure`'s `wp` is the postcondition, at the same position. -/
example (post : Nat → Prop) (Q : Unit → Prop) :
    ResultView.Logic.holds (B := Option) (wp (pure 3 : Option Nat) post Q) () ↔ post 3 :=
  ResultView.Logic.wp_pure (B := Option) 3 post Q ()

/-! ## The logic, through the `StateT` lift -/

abbrev S := StateT (List Nat) Option

example : ResultView.Logic S (List Nat → Prop) (Unit → Prop) := inferInstance

example : ResultView.Logic.total S = fun _ => False := rfl

/-- An assertion is read at the log: `holds P (h, ())` is `P h`. -/
example (P : List Nat → Prop) (h : List Nat) :
    ResultView.Logic.holds (B := S) P (h, ()) ↔ P h := Iff.rfl

/-- `logLen` from the log `[1]` ends with `2` and the log `[1, 7]`: its `wp` is the postcondition
there. -/
example (post : Nat → List Nat → Prop) :
    ResultView.Logic.holds (B := S) (wp logLen post fun _ => False) ([1], ()) ↔ post 2 [1, 7] :=
  ResultView.Logic.wp_some (B := S) post _ (rfl : view logLen ([1], ()) = some (2, ([1, 7], ())))

/-- `wp` is exact on `bind`, at the lifted positions. -/
example (post : Nat → List Nat → Prop) (h : List Nat) :
    ResultView.Logic.holds (B := S) (wp (logLen >>= fun n => pure (n + 1)) post fun _ => False)
        (h, ()) ↔
      ResultView.Logic.holds (B := S)
        (wp logLen (fun n => wp (pure (n + 1) : S Nat) post fun _ => False) fun _ => False) (h, ()) :=
  ResultView.Logic.wp_bind (B := S) logLen _ post _ (h, ())

/-- A run without a result ignores what follows it. -/
example (f f' : Nat → S Nat) (post post' : Nat → List Nat → Prop) (Q : Unit → Prop)
    (h : List Nat) :
    ResultView.Logic.holds (B := S) (wp ((stuck : S Nat) >>= f) post Q) (h, ()) ↔
      ResultView.Logic.holds (B := S) (wp ((stuck : S Nat) >>= f') post' Q) (h, ()) :=
  ResultView.Logic.wp_bind_none (B := S) f f' post post' Q (view_stuck _)

/-- Total correctness excludes a run without a result, from every log. -/
example (x : S Nat) (post : Nat → List Nat → Prop) (h : List Nat)
    (hw : ResultView.Logic.holds (B := S) (wp x post (ResultView.Logic.total S)) (h, ())) :
    view x (h, ()) ≠ none :=
  ResultView.Logic.wp_total (B := S) post hw

example (P P' : List Nat → Prop) : P ⊑ P' ↔ ∀ i, ResultView.Logic.holds (B := S) P i →
    ResultView.Logic.holds (B := S) P' i :=
  ResultView.Logic.le_iff

example (post : Nat → List Nat → Prop) (h : List Nat) :
    ResultView.Logic.holds (B := S) (wp (pure 3 : S Nat) post fun _ => False) (h, ()) ↔ post 3 h :=
  ResultView.Logic.wp_pure (B := S) 3 post _ (h, ())

end FVM.Tests.Core.Machine.View
