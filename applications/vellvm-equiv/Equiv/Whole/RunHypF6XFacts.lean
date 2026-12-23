import Equiv.Whole.F6

/-!
# `RunHypF6X`'s clauses at a reached position

The class arms generic in `Bx` (`CodeStep6 … Rq Ad Bx`) cannot read `¬ Bad6` from `hB : ¬ Bx x`. They
read each clause of `RunHypF6X Adm p` at the head's `Reach6 p F x` instead. This file states those
reads once: `Bad4` (clause 0, the six `RunHypF4At` conjuncts), `BadStoreRange` (clause 2),
`BadWild` (clause 3), `BadUnnamedObs` (clause 4), `BadDangling` (clause 5) and `BadPtrMix` (clause 6).
None reads clause 1 (`Adm`).

`GepF6Excused.not_bad4_of_X` is `not_bad4_X` under the gep arms' name (one proof).
-/

namespace Equiv.Whole.RunHypF6XFacts

open Equiv.Whole.F6 (RunHypF6X Reach6)
open Equiv.Whole.RunHypF3 (FTab VPos)

set_option autoImplicit false

variable {Adm : Prop} {p : Equiv.Fragment.Prog} (h : RunHypF6X Adm p) {F : FTab} {x : VPos}
  (hx : Reach6 p F x)
include h hx

/-- **`Bad4` is refuted along `RunHypF6X`'s run** (clause 0, `RunHypF4At` over `Reach6`). -/
theorem not_bad4_X : ¬ Equiv.Whole.GlueF4.Bad4 (Equiv.Corr.lower p) F x := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, -⟩ := h
  rintro (b | b | b | b | b | b)
  · exact h1 F x hx b
  · exact h2 F x hx b
  · exact h3 F x hx b
  · exact h4 F x hx b
  · exact h5 F x hx b
  · exact h6 F x hx b

/-- Clause 2 (`StoreInRange`), its store half. -/
theorem not_storeRange_X : ¬ Equiv.Whole.F6.BadStoreRange F x := (h.2.2.1 F x hx).1

/-- Clause 3 (`NoWildAccess`). -/
theorem not_wild_X : ¬ Equiv.Whole.F6.BadWild F x := h.2.2.2.1 F x hx

/-- Clause 4 (`NoUnnamedAddrObs`). -/
theorem not_unnamed_X : ¬ Equiv.Whole.F6.BadUnnamedObs (Equiv.Corr.lower p) F x := h.2.2.2.2.1 F x hx

/-- Clause 5 (`NoDanglingObs`). -/
theorem not_dangling_X : ¬ Equiv.Whole.F6.BadDangling F x := h.2.2.2.2.2.1 F x hx

/-- Clause 6 (`NoPtrMix`). -/
theorem not_ptrMix_X : ¬ Equiv.Whole.F6.BadPtrMix F x := h.2.2.2.2.2.2.1 F x hx

end Equiv.Whole.RunHypF6XFacts
