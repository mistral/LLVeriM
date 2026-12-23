import Equiv.Whole.MemF6InitF6NullExt6
import Equiv.Whole.EntryF6Examples
import Equiv.Ops.MemInvInitF4ModExamples

/-!
# Rule 6 for `MemF6InitF6NullExt6`

Both discharges take only `InF6 ∧ CorrP`, so they apply
directly to the pointer-global probe `PB`/`mB` (`MemInvInitF4ModExamples`: `@p = global ptr @g`),
where `ModF4` fails (`not_modF4_PB`). This makes `hnull` unconditional on that program.

`MemF6InitF6Ext6.entrySealedP_of_inF6` takes the same two
premises, so `entrySealedP_of_inF6_PB` is its instance on `PB`, where the `NoPtrGlob6` route does not
apply.

`#print axioms`: propext, Classical.choice, Quot.sound.
-/

namespace Equiv.Whole.MemF6InitF6NullExt6Examples

open Equiv.Ops.MemInvInitF4ModExamples (PB mB corrP_PB)

/-- **Instance**: `NullEntry6Main0` on the pointer-global probe `PB`. -/
theorem nullEntry6Main0_PB : MemF6InitF6Ext6.NullEntry6Main0 PB mB :=
  MemF6InitF6NullExt6.nullEntry6Main0_of_F6 PB mB EntryF6Examples.inF6_PB corrP_PB

/-- **Instance**: `NullEntry6Argc` on the pointer-global probe `PB`. -/
theorem nullEntry6Argc_PB : MemF6InitF6Ext6.NullEntry6Argc PB mB :=
  MemF6InitF6NullExt6.nullEntry6Argc_of_F6 PB mB EntryF6Examples.inF6_PB corrP_PB

/-- **Instance**: `entrySealedP_of_inF6` on the pointer-global probe `PB`. -/
theorem entrySealedP_of_inF6_PB : ArgvSealedF6.EntrySealedP PB :=
  MemF6InitF6Ext6.entrySealedP_of_inF6 EntryF6Examples.inF6_PB corrP_PB

end Equiv.Whole.MemF6InitF6NullExt6Examples
