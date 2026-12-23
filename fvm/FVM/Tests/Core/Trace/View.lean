import FVM.Core.Trace.View
import FVM.Core.Trace.Fuel

/-!
# Tests for `FVM.Core.Trace.View`

* the view of `T` on concrete runs: a halted run ends at the history extended by its trace, a
  diverging run has no result (`#guard`);
* fuel adequacy `view_iter_iff` at `T`, read back as `iter step s = .ret l r` through
  `T.view_nil_eq_some`;
* the laws, the bridges `T.view_eq_some` (from any history), `T.view_nil_eq_some` and
  `T.view_eq_none`, and the `T` instance of `ResultView.Logic`, instantiated.

`viewT` states the positions' type `List Nat`, so that `#guard` finds `DecidableEq`.
-/

open Lean.Order Std.WP

namespace FVM.Tests.Core.Trace.View

open FVM FVM.ResultView

/-- The view of `T Nat`, at its positions `List Nat`. -/
def viewT {α : Type} (x : T Nat α) (h : List Nat) : Option (α × List Nat) := view x h

#guard viewT (T.ret [1, 2] 5) [0] = some (5, [0, 1, 2])
#guard viewT (T.div Str.empty : T Nat Nat) [0] = none
#guard viewT (T.emit 3 >>= fun _ => T.ret [4] 7) [1] = some (7, [1, 3, 4])
#guard viewT (T.div (Str.ofList [3]) >>= fun (_ : Nat) => T.ret [4] 7) [1] = none
#guard T.viewAt (T.ret [2] 1 : T Nat Nat) [] = some (1, [2])

/-- A countdown that emits each counter value. -/
def tick (n : Nat) : T Nat (Nat ⊕ Nat) := T.ret [n] (if n = 0 then .inr 42 else .inl (n - 1))

#guard viewT (iterFuel tick 4 2) [9] = some (42, [9, 2, 1, 0])
#guard viewT (iterFuel tick 2 2) [9] = none

/-! ## Fuel adequacy at `T` -/

example : view (iter tick 2) [9] = some (42, [9, 2, 1, 0]) :=
  (view_iter_iff tick 2 _ _).mpr ⟨4, rfl⟩

/-- The view from the empty history reads the trace back as a `T` value. -/
example : iter tick 2 = T.ret [2, 1, 0] 42 :=
  T.view_nil_eq_some.mp ((view_iter_iff tick 2 [] _).mpr ⟨4, rfl⟩)

/-! ## The laws and the bridges, instantiated -/

example : ResultView.Pos (T Nat) = List Nat := rfl
example : view (T.ret [1, 2] 5 : T Nat Nat) [0] = some (5, [0, 1, 2]) := rfl

example (f : Nat → T Nat Bool) (h : List Nat) :
    view (T.ret [1] 3 >>= f) h = view (f 3) (h ++ [1]) :=
  view_bind (B := T Nat) _ f h
example (y : T Nat Nat) (h : T.ret [1] 3 ⊑ y) : view y [] = some (3, [1]) :=
  view_le (B := T Nat) rfl h
example (y : T Nat Nat) (h : T.ret [1] 3 ⊑ y) : y = T.ret [1] 3 :=
  eq_of_le (B := T Nat) (fun _ h' => nomatch h') h
example : view (bot : T Nat Nat) [5] = none := view_bot (B := T Nat) _

example (s : Str Nat) (h : List Nat) : view (T.div s : T Nat Nat) h = none :=
  T.view_eq_none.mpr ⟨s, rfl⟩
example (x : T Nat Nat) (h : view x [1] = none) : ∃ s, x = T.div s := T.view_eq_none.mp h
example (x : T Nat Nat) (h : view x [] = some (3, [1, 2])) : x = T.ret [1, 2] 3 :=
  T.view_nil_eq_some.mp h

/-- From any history: the run is a `ret` whose trace is what the end position adds. -/
example (x : T Nat Nat) (h : view x [9] = some (3, [9, 1, 2])) : x = T.ret [1, 2] 3 := by
  obtain ⟨l, rfl, hl⟩ := T.view_eq_some.mp h
  cases (List.append_cancel_left hl.symm : l = [1, 2]); rfl

example : view (T.ret [1, 2] 3 : T Nat Nat) [9] = some (3, [9, 1, 2]) :=
  T.view_eq_some.mpr ⟨[1, 2], rfl, rfl⟩

/-! ## The logic at `T` -/

example : ResultView.Logic.total (T Nat) = DivPost.total := rfl

/-- A halted run's `wp` is its postcondition at the extended history. -/
example (post : Nat → List Nat → Prop) (D : DivPost Nat) :
    ResultView.Logic.holds (B := T Nat) (wp (T.ret [1] 5 : T Nat Nat) post D) [0] ↔
      post 5 [0, 1] :=
  ResultView.Logic.wp_some (B := T Nat) post D rfl

/-- Total correctness excludes divergence: the run is a `ret`. -/
example (x : T Nat Nat) (post : Nat → List Nat → Prop) (h : wp x post DivPost.total []) :
    ∃ l a, x = T.ret l a := by
  cases hv : view x [] with
  | none => exact absurd hv (ResultView.Logic.wp_total (B := T Nat) post h)
  | some p => exact ⟨p.2, p.1, T.view_nil_eq_some.mp hv⟩

/-- `wp` is exact on `bind`. -/
example (x : T Nat Nat) (f : Nat → T Nat Bool) (post : Bool → List Nat → Prop) (D : DivPost Nat)
    (h : List Nat) :
    wp (x >>= f) post D h ↔ wp x (fun a => wp (f a) post D) D h :=
  ResultView.Logic.wp_bind (B := T Nat) x f post D h

end FVM.Tests.Core.Trace.View
