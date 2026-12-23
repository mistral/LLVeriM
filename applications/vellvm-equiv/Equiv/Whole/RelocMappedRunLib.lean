import Equiv.Whole.RelocMappedRun
import Equiv.Whole.RelocMappedRunMalloc

/-!
# `LibLogStep` discharged

`RelocMappedRun.LibLogStep p F` (the library half of the `Reach6` log induction, the premise
`hLib` of `relocLogged_reach6`) holds for every `InF6` program and every table `F`:
`libLogStep_of_inF6` is `libCallStep_log_cases` read through `logAt`, `nextAid`
and `mallocKey`. `relocLogged_reach6_of_inF6` is `relocLogged_reach6` without `hLib`.

All proofs use the three standard axioms.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Equiv.Whole.RunHypF3 (FTab VPos)
open Equiv.Whole.F6 (Reach6)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.RelocMappedRun

/-- **`LibLogStep` holds at every `InF6` program**, at every table. -/
theorem libLogStep_of_inF6 {p : Equiv.Fragment.Prog} (hF6 : Equiv.Fragment.InF6 p) (F : FTab) :
    LibLogStep p F := by
  intro x y hx h
  rcases libCallStep_log_cases hF6 hx h with h | ⟨hm, n, hy⟩
  · exact .inl h
  · exact .inr ⟨hm, n, hy⟩

/-- **`RelocLogged R` at every reached position**, from `RelocTest` and `AllocaNotR` only
(`relocLogged_reach6` with `hLib := libLogStep_of_inF6 hF6 F`). -/
theorem relocLogged_reach6_of_inF6 {p : Equiv.Fragment.Prog} (hF6 : Equiv.Fragment.InF6 p)
    {F : FTab} {R : N → Prop} (hRc : OtherIntrMallocAA.RelocTest p F R)
    (hnR : AllocaNotR p F R) : ∀ x, Reach6 p F x → AARelocSink.RelocLogged R x :=
  relocLogged_reach6 (libLogStep_of_inF6 hF6 F) hRc hnR

end Equiv.Whole.RelocMappedRun
