import FVM.Core.IterMorph
import FVM.Core.Machine.View
import FVM.Core.Trace.WP

/-!
# Erasure: `T` to the log base

`T.erase : T E α → LogBase E α` maps `T` to the log base, `StateT (List E) Option`, which keeps
the events of a halted run in its state and loses those of a diverging run: a run that halted
appends its trace to the log in the state (`ret l a ↦ some (a, h ++ l)`), and a diverging run loses
its trace (`div _ ↦ none`) (docs: bases, "Erasure to the log base"). It is an `IterMorph` (a monad
morphism with `erase x ⊑ y` admissible, `FVM.IterMorph`;
docs: base layer, "Changing the monad under a loop"), so it commutes with `iter` (`T.erase_iter`).
So a triple proved over the log base about `erase x` holds of `x` over `T`, with a divergence
postcondition that ignores the trace (`T.wp_erase`). Morphisms lift through `ReaderT`, `ExceptT`
and `StateT` (`FVM.IterMorph`), so the erasure of a monad built from these transformers over `T` is
this one, lifted through them.
-/

open Lean.Order Std.WP

namespace FVM

/-! ## The erasure of `T` -/

namespace T

variable {E α β : Type}

/-- Forget the trace of a diverging run; append the trace of a run that halted to the log. -/
def erase : T E α → LogBase E α
  | ret l a => fun h => some (a, h ++ l)
  | div _ => fun _ => none

@[simp] theorem erase_ret (l : List E) (a : α) (h : List E) :
    erase (ret l a) h = some (a, h ++ l) := rfl
@[simp] theorem erase_div (s : Str E) (h : List E) : erase (div s : T E α) h = none := rfl

theorem erase_prepend (l : List E) (y : T E α) (h : List E) :
    erase (prepend l y) h = erase y (h ++ l) := by
  cases y <;> simp

@[simp] theorem erase_pure (a : α) : erase (pure a : T E α) = pure a := by
  funext h; simp; rfl

/-- Emitting an event erases to appending it to the log in the state. -/
@[simp] theorem erase_emit (e : E) :
    erase (emit e) = (modify (· ++ [e]) : LogBase E Unit) := rfl

@[simp] theorem erase_bind (x : T E α) (f : α → T E β) :
    erase (x >>= f) = (erase x >>= fun a => erase (f a)) := by
  funext h
  cases x with
  | ret l a => rw [ret_bind, erase_prepend]; rfl
  | div s => rfl

theorem erase_mono {x y : T E α} (hxy : x ⊑ y) : erase x ⊑ erase y := by
  intro h
  cases hxy with
  | ret => exact PartialOrder.rel_refl
  | divRet => exact FlatOrder.rel.bot
  | div => exact FlatOrder.rel.bot

/-- The erasure is an `IterMorph`: a monad morphism, and `erase x ⊑ y` is admissible because every
`div` erases to the bottom `none`. -/
theorem erase_iterMorph : IterMorph (m := T E) (n := LogBase E) (fun _ => erase) where
  map_pure := erase_pure
  map_bind := erase_bind
  adm _ := adm_of_div _ fun _ _ => FlatOrder.rel.bot

/-- **Erasure commutes with `iter`**: the least fixpoint over `T`, erased, is the least fixpoint
over the log base. -/
theorem erase_iter {S R : Type} (step : S → T E (S ⊕ R)) (s : S) :
    erase (iter step s) = iter (fun s => erase (step s)) s :=
  erase_iterMorph.map_iter step s

/-- The erased run diverges exactly when the run in `T` is a `div`, with whatever trace. -/
theorem erase_eq_none_iff (x : T E α) (h : List E) : erase x h = none ↔ ∃ s, x = div s := by
  cases x <;> simp

/-- **Spec transfer.** The `wp` of the erasure is the `wp` of the run with the constant
divergence postcondition `fun _ => D ()`: a triple proved of `erase x` over the log base is one
about `x` over `T`. -/
theorem wp_erase (x : T E α) (post : α → List E → Prop) (D : Unit → Prop) (h : List E) :
    wp (erase x) post D h = wp x post (fun _ => D ()) h := by
  cases x <;> rfl

end T

end FVM
