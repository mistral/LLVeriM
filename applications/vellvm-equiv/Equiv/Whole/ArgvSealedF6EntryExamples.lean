import Equiv.Whole.ArgvSealedF6Entry
import Equiv.Ops.MemInvInitF4ModExamples

/-!
# An `EntrySealedP` instance with globals (rule 6)

`entrySealedP_PA`: `entry_f4_align.ll` (`@g = global i32 7`, `@putchar`, `@llvm.memset`, `@main`) is
`EntrySealedP`, by `entrySealedP_of_modF4` at `MemInvInitF4ModExamples.modF4_PA`. Its `genv` binds
`@g`, `@putchar` and `@main` to addresses (the intrinsic gets none), each with an allocation id
above `argv`'s and at most the provenance counter, and its memory holds `@g`'s initialiser bytes.
`entrySealedP_mainArgs` (`ArgvSealedF6.lean`) has no global.

So the genv clause's `≤ counter` bound is exercised on real global addresses. The byte clause is
not: `ModF4` requires a pointer-free memory type for every initialiser, so no byte of `PA`'s memory
carries an allocation id. A pointer-*initialised* global is outside `entrySealedP_of_modF4`'s reach,
since `entry_f4_ptrinit.ll` (`@p = global ptr @g`) fails `ModF4`
(`MemInvInitF4ModExamples.not_modF4_PB`). That is the `NoPtrGlob6` cut of `ArgvSealedF6Entry`; an
instance with an address byte comes with the discharge that lifts the cut.
-/

namespace Equiv.Whole.ArgvSealedF6.Examples

open Equiv.Ops.MemInvInitF4ModExamples (PA modF4_PA)
open Vellvm.Syntax.CFG

theorem mcfg_ba_PA : mcfg_block_addresses (Equiv.Corr.lower PA) = [] := by decide +kernel

/-- **Instance** (`EntrySealedP` with globals): `entry_f4_align.ll`. -/
theorem entrySealedP_PA : EntrySealedP PA := entrySealedP_of_modF4 modF4_PA mcfg_ba_PA

end Equiv.Whole.ArgvSealedF6.Examples
