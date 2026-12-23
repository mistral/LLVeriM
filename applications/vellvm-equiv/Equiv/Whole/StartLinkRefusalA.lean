import Equiv.Whole.StartLinkRefusal

/-!
# `refusal_none_of_F6fr` under option (A) (`reservedFree` in `fxfr?`)

Option (A) puts the reserved-prefix clause on globals and declarations into the fragments
(`FragX.reservedOk`, `reservedFree`, from F4 on). Under it, `reservedGD`, the explicit premise of
`refusal_none_of_F6fr`, follows from `InF6fr`: the two Booleans are the same text
(`reservedGD_eq_reservedFree`). This file is (A) only: under (B), it is dropped and
`reservedGD` comes from (B)'s clause instead; `StartLinkRefusal.lean` does not change.
-/

namespace Equiv.Whole.StartLinkRefusal

open Equiv.Fragment Equiv.FragX

theorem resName_eq_reservedName : resName = reservedName := by
  funext n; cases n <;> rfl

theorem reservedGD_eq_reservedFree (p : Prog) : reservedGD p = reservedFree p := by
  simp only [reservedGD, reservedFree, resName_eq_reservedName]

/-- Option (A): an `InF6fr` program has no global and no declaration named `__llvm2lean.…`. -/
theorem reservedGD_of_inF6fr {p : Prog} (hp : InF6fr p) : reservedGD p = true := by
  unfold InF6fr f6fr? fxfr? at hp
  simp only [Bool.and_eq_true] at hp
  have h := hp.2.2
  simpa [reservedOk, reservedGD_eq_reservedFree] using h

/-- **`refusal_none_of_F6fr` under option (A)**: `reservedGD` discharged by the fragment. -/
theorem refusal_none_of_F6fr_A (p : Prog) (m : LLVM2Lean.IR.Module) (hp : InF6fr p)
    (hc : Equiv.Corr.CorrP p m) (hDefs : noReservedDefs p = true)
    (hSingle : noLibcSingleDef p = true) : LLVM2Lean.IR.Start.refusal? m = none :=
  refusal_none_of_F6fr p m hp hc (reservedGD_of_inF6fr hp) hDefs hSingle

end Equiv.Whole.StartLinkRefusal
