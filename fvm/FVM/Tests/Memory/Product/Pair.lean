import FVM.Libraries.Memory.Product.Pair

/-!
# Tests of `FVM.Libraries.Memory.Product.Pair`

A record of three numbers, its first and third fields reached by two lenses: the pair's lens reads
and writes both fields and leaves the middle one (`#guard`s), and the lens onto the middle field
is disjoint from the pair (`Lens.pair_disjoint`).
-/

namespace FVM.Tests.Memory.Product

open FVM.Memory

/-- The first field of a record of three numbers. -/
def oneL : Lens (Nat × Nat × Nat) Nat :=
  ⟨fun s => s.1, fun m s => (m, s.2), fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

/-- The middle field. -/
def twoL : Lens (Nat × Nat × Nat) Nat :=
  ⟨fun s => s.2.1, fun m s => (s.1, m, s.2.2), fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

/-- The last field. -/
def threeL : Lens (Nat × Nat × Nat) Nat :=
  ⟨fun s => s.2.2, fun m s => (s.1, s.2.1, m), fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

/-- The first and the last fields, as one lens. -/
def oneThreeL : Lens (Nat × Nat × Nat) (Nat × Nat) :=
  Lens.pair oneL threeL ⟨fun _ _ => rfl, fun _ _ => rfl⟩ fun _ _ _ => rfl

#guard oneThreeL.get (1, 2, 3) == (1, 3)
#guard oneThreeL.set (7, 9) (1, 2, 3) == (7, 2, 9)
#guard oneThreeL.set (7, 9) (oneThreeL.set (4, 5) (1, 2, 3)) == (7, 2, 9)

/-- The middle field stays beside the pair. -/
example : LensDisjoint oneThreeL twoL :=
  Lens.pair_disjoint ⟨fun _ _ => rfl, fun _ _ => rfl⟩ ⟨fun _ _ => rfl, fun _ _ => rfl⟩

end FVM.Tests.Memory.Product
