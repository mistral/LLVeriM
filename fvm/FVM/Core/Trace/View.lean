import FVM.Core.Machine.View
import FVM.Core.Trace.Erase
import FVM.Core.Trace.WP

/-!
# The result view of the trace base

`T E` is a base with a result view (`FVM.Core.Machine.View`; docs: bases, "The type classes of T"):
positions are histories (`List E`, the events emitted before the run), and a run `ret l a` observed
after the history `h` ends with `a` at `h ++ l`; a diverging run `div s` has no result. So the
machine-layer theorems stated through `view`, on a generic base, apply to the trace base, and
`T.view_eq_some` (from any history) and `T.view_nil_eq_some` (from the empty one) turn their
conclusions back into the `T`-level form `x = .ret l a`; `T.view_eq_none` turns "no result" into
`x = .div s`.

The program-logic reading (`ResultView.Logic`) evaluates an assertion `List E → Prop` at the
history, and takes `DivPost.total` as the exception postcondition that excludes divergence.
-/

open Lean.Order Std.WP

namespace FVM

namespace T

variable {E α : Type}

/-- The run of `x` after the history `h`: a run that halted ends at `h` extended by its trace. It
is `erase`, read as a view. -/
def viewAt (x : T E α) (h : List E) : Option (α × List E) := erase x h

@[simp] theorem viewAt_ret (l : List E) (a : α) (h : List E) :
    viewAt (ret l a) h = some (a, h ++ l) := rfl

@[simp] theorem viewAt_div (s : Str E) (h : List E) : viewAt (div s : T E α) h = none := rfl

/-- The trace base: positions are histories. The laws rest on three facts: bind prepends the trace
of a halted run (`view_bind`); a run that halted is maximal (`eq_of_ret_le`, for `view_le` and
`eq_of_le`); and a predicate that holds of every diverging run is admissible (`adm_of_div`, for the
law compact, `adm_view`). -/
instance instResultView : ResultView (T E) where
  Pos := List E
  view := viewAt
  view_pure a h := by simp
  view_bind x f h := by
    cases x with
    | div s => rfl
    | ret l a =>
      show viewAt (prepend l (f a)) h = viewAt (f a) (h ++ l)
      cases f a <;> simp
  view_le {_ x y _ _} h hle := by
    cases x with
    | div s => cases h
    | ret l a => rw [eq_of_ret_le hle]; exact h
  eq_of_le {_ x y} h hle := by
    cases x with
    | div s => exact absurd rfl (h [])
    | ret l a => exact eq_of_ret_le hle
  adm_view _ _ _ := adm_of_div _ fun _ h => by cases h

/-- **The bridge to `T.ret`**: from the empty history, the view reads the trace off. -/
theorem view_nil_eq_some {x : T E α} {a : α} {l : List E} :
    view x [] = some (a, l) ↔ x = ret l a := by
  cases x with
  | div s => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | ret l' a' =>
    show viewAt (ret l' a') [] = some (a, l) ↔ ret l' a' = ret l a
    simp only [viewAt_ret, List.nil_append, Option.some.injEq, Prod.mk.injEq, ret.injEq]
    constructor <;> rintro ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩

/-- **The bridge to `T.ret`, from any history**: a run that halted after the history `h` is a
`ret`, and ends at `h` extended by its trace. -/
theorem view_eq_some {x : T E α} {h j : List E} {a : α} :
    view x h = some (a, j) ↔ ∃ l, x = ret l a ∧ j = h ++ l := by
  cases x with
  | div s => exact ⟨fun hv => (nomatch hv), fun ⟨_, hx, _⟩ => (nomatch hx)⟩
  | ret l a' =>
    show viewAt (ret l a') h = _ ↔ _
    rw [viewAt_ret]
    constructor
    · intro hv; cases hv; exact ⟨l, rfl, rfl⟩
    · rintro ⟨l', hx, rfl⟩; cases hx; rfl

/-- No result, after any history, is divergence. -/
theorem view_eq_none {x : T E α} {h : List E} : view x h = none ↔ ∃ s, x = div s := by
  cases x with
  | div s => exact ⟨fun _ => ⟨s, rfl⟩, fun _ => rfl⟩
  | ret l a =>
    constructor
    · intro h; cases h
    · rintro ⟨_, h⟩; cases h

/-- The trace base's logic: an assertion holds at a history by applying it; `DivPost.total`
excludes divergence. `wp_bind` is exact here because a first run that halted prepends its trace
(`wp_prepend`). -/
instance instResultViewLogic : ResultView.Logic (T E) (List E → Prop) (DivPost E) where
  holds P h := P h
  le_iff := Iff.rfl
  wp_some {_ x i j a} post Q h := by
    cases x with
    | div s => cases h
    | ret l a' =>
      have h' : viewAt (ret l a') i = some (a, j) := h
      simp only [viewAt_ret, Option.some.injEq, Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      exact Iff.rfl
  wp_bind x f post Q i := by
    cases x with
    | div s => exact Iff.rfl
    | ret l a =>
      show wp (prepend l (f a)) post Q i ↔ _
      rw [wp_prepend]; exact Iff.rfl
  wp_bind_none {_ _ x i} f f' post post' Q h := by
    cases x with
    | div s => exact Iff.rfl
    | ret l a => cases h
  total := DivPost.total
  wp_total {_ x i} post h := by
    cases x with
    | div s => exact absurd h id
    | ret l a => intro h'; cases h'

end T

end FVM
