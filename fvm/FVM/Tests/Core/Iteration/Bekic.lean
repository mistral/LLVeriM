import FVM.Core.Iteration.Bekic

/-!
# Tests for `FVM.Core.Iteration.Bekic`

`bekic_fst` and `bekic_subst` on a product of two function spaces into `Option` (two mutually
recursive "blocks"); `fix_transport` at the identity.
-/

open Lean.Order

namespace FVM.Tests.Core.Iteration.Bekic

open FVM

abbrev D := Nat → Option Nat

/-- A header block `x` that jumps to a non-header `y`, which goes back to `x`: `y`'s equation
does not mention `y`. -/
def hdr : D ×' D → D := fun p n => if n = 0 then some 0 else p.2 n
def body : D → D := fun x n => x (n - 1)

theorem hdr_mono : monotone hdr := fun _ _ h n => by
  unfold hdr; split
  · exact PartialOrder.rel_refl
  · exact h.2 n

theorem body_mono : monotone body := fun _ _ h n => h (n - 1)

/-- `bekic_subst` on this system: `y` is substituted into `x`'s equation. -/
example : fix (Bekic.joint hdr (fun p => body p.1)) (Bekic.joint_mono hdr _ hdr_mono
      (fun _ _ h => body_mono _ _ h.1)) =
    ⟨fix (fun x => hdr ⟨x, body x⟩) (fun _ _ h => hdr_mono _ _ ⟨h, body_mono _ _ h⟩),
     body (fix (fun x => hdr ⟨x, body x⟩) (fun _ _ h => hdr_mono _ _ ⟨h, body_mono _ _ h⟩))⟩ :=
  bekic_subst hdr body hdr_mono body_mono

/-- `bekic_fst` at a general system over `Option`-valued functions. -/
example (f : D ×' D → D) (g : D ×' D → D) (hf : monotone f) (hg : monotone g) :
    (fix (Bekic.joint f g) (Bekic.joint_mono f g hf hg)).1 = Bekic.xstar f g hf hg :=
  bekic_fst f g hf hg

/-- Transport along the identity is trivial. -/
example (f : D → D) (hf : monotone f) : fix (fun b => id (f (id b))) hf = id (fix f hf) :=
  fix_transport id id (fun _ _ h => h) (fun _ => rfl) (fun _ => rfl) f hf hf

/-- The prefixed-point rule for `fix`: the everywhere-`none` function is a fixpoint of `x ↦ x`, so
the least fixpoint is below it. -/
example : fix (fun x : D => x) (fun _ _ h => h) ⊑ (fun _ => none) :=
  fix_le_of_prefixed _ PartialOrder.rel_refl

end FVM.Tests.Core.Iteration.Bekic
