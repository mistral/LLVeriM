import Equiv.Whole.UBFreeOracleIndepACor
import Equiv.Whole.UBFreeOracleIndep
import Equiv.Whole.FnF4PtrLocalRule6
import Equiv.Whole.FnF4PtrLocalUBFree

/-!
# Rule 6

* **Instance** (`fn_call_ptr_local.ll`: an `alloca`, a store, a call passing the pointer, a load):
  `premises_local` proves every premise of `equiv_F4_of_ubfreeZ_stmt` there, `Kept` included
  (`FnF4PtrLocalRule6.kept_local'`). `UBFreeZ`/`NoOomZ` come from the kernel run at `Orc.zero`
  (`run_local_main_zero`, `ret 18`). So `e1ok_local_of_A` gives `E1ok` from (A)'s statement alone.
  The conclusion is true there independently: `e1ok_local` is `PrefixLockClose.equiv_F4_of_ubfree`
  at the per-program `UBFreeL` proof `FnF4PtrLocalUBFree.ubfreeL_local`. (`align_structglobal.ll`,
  (A)'s own instance, is not one: it fails `Kept`'s `AlignedRunL`, `not_alignedRunL_sg`.)
* **Mutations for the replaced premise**: `UBFreeZ ∧ NoOomZ` does not give `UBFreeL` once a premise
  that (A) adds or relies on is dropped.
  - `oracle_addr.ll` (`ptrtoint`): UB-free with no `oom` at `Orc.zero`, UB at a `LibOk` oracle that
    moves its `alloca`; outside F4 (`not_inF4_oa`). This is `UBFreeOracleIndep.not_ubfreeL_oa`.
  - `nusw_wrap.ll`: meets `Setting`, `UBFreeZ` and `NoOomZ`, not `NoWrapGep`, and is not `UBFreeL`.
    This is `UBFreeOracleIndep.not_ubfreeL_nw`.
  `mut_oa`/`mut_nw` restate them with the premise of the corollary that each one fails.
No `sorry`; standard axioms only; kernel runs by `decide +kernel`.
-/

namespace Equiv.Whole.UBFreeOracleIndepACorExamples

open Equiv.Whole.UBFreeOracleIndep (UBFreeZ NoOomZ NoWrapGep ubfreeL_of_zero_stmt)
open Equiv.Whole.FnF4PtrLocalExamples (localP localM)
open Equiv.Whole.UBFreeOracleIndepACor

set_option autoImplicit false

/-- `fn_call_ptr_local.ll` has no `getelementptr`. -/
theorem noWrapGep_local : NoWrapGep localP := by unfold NoWrapGep; decide +kernel

/-- At `Orc.zero`, `@main` of `fn_call_ptr_local.ll` returns 18: no UB, no `oom`. -/
theorem ubfreeZ_local :
    UBFreeZ localM "fn_call_ptr_local.ll" ∧ NoOomZ localM "fn_call_ptr_local.ll" := by
  obtain ⟨evs, s, hr⟩ := FnF4PtrLocalExamples.run_local_main_zero
  constructor
  · intro f args hs evs' why s' h
    rw [FnF4PtrLocalUBFree.start_local] at hs; cases hs
    rw [Equiv.Whole.Glue.runL_nil, hr] at h; cases h
  · intro f args hs evs' s' h
    rw [FnF4PtrLocalUBFree.start_local] at hs; cases hs
    rw [Equiv.Whole.Glue.runL_nil, hr] at h; cases h

/-- **Rule 6, instance**: every premise of `equiv_F4_of_ubfreeZ_stmt` holds on
`fn_call_ptr_local.ll`. -/
theorem premises_local :
    UBFreeF4.Setting localP localM "fn_call_ptr_local.ll" ∧ NoWrapGep localP ∧
      UBFreeZ localM "fn_call_ptr_local.ll" ∧ NoOomZ localM "fn_call_ptr_local.ll" ∧
      UBFreeF4.Kept localP :=
  ⟨FnF4PtrLocalProofExamples.setting_local, noWrapGep_local, ubfreeZ_local.1, ubfreeZ_local.2,
    FnF4PtrLocalRule6.kept_local'⟩

/-- The corollary applies at the instance: `E1ok` from (A)'s statement. -/
theorem e1ok_local_of_A (hA : ubfreeL_of_zero_stmt) (ι : Equiv.Bridge.PtrMap) :
    E1ok ι localP localM "fn_call_ptr_local.ll" :=
  have ⟨⟨hp, hs, hc, hf, hav⟩, hw, hz, ho, hk⟩ := premises_local
  equiv_F4_of_ubfreeZ_of_A hA ι localP localM _ hp hs hc hf hav hw hz ho hk

/-- The conclusion holds at the instance independently of (A), by the per-program `UBFreeL`. -/
theorem e1ok_local (ι : Equiv.Bridge.PtrMap) : E1ok ι localP localM "fn_call_ptr_local.ll" :=
  have ⟨⟨hp, hs, hc, hf, hav⟩, _, _, _, hk⟩ := premises_local
  PrefixLockClose.equiv_F4_of_ubfree ι localP localM _ hp hs hc hf hav
    FnF4PtrLocalUBFree.ubfreeL_local hk

/-- **Rule 6, `Setting` must stay (`InF4`)**: `oracle_addr.ll` meets `UBFreeZ` and `NoOomZ` but fails
`InF4`, a conjunct of `Setting`, and is not `UBFreeL`. `InF4` is a premise the corollary keeps, not
one it replaces (`NoWrapGep`/`UBFreeZ`/`NoOomZ`). So this shows that `Setting` cannot be dropped,
not that a replaced premise is needed; `mut_nw` is the mutation of a replaced premise. -/
theorem mut_oa :
    ¬ Equiv.Fragment.InF4 UBFreeOracleIndep.oaP ∧
      UBFreeZ UBFreeOracleIndep.oaM "oracle_addr.ll" ∧ NoOomZ UBFreeOracleIndep.oaM "oracle_addr.ll" ∧
      ¬ UBFreeF4.UBFreeL UBFreeOracleIndep.oaM "oracle_addr.ll" :=
  ⟨UBFreeOracleIndep.not_inF4_oa, UBFreeOracleIndep.not_ubfreeL_oa⟩

/-- **Rule 6, mutation (`NoWrapGep`)**: `nusw_wrap.ll` meets `Setting`, `UBFreeZ` and `NoOomZ` but
not `NoWrapGep`, and is not `UBFreeL`. -/
theorem mut_nw :
    UBFreeF4.Setting UBFreeOracleIndep.nwP UBFreeOracleIndep.nwM "nusw_wrap.ll" ∧
      ¬ NoWrapGep UBFreeOracleIndep.nwP ∧
      UBFreeZ UBFreeOracleIndep.nwM "nusw_wrap.ll" ∧ NoOomZ UBFreeOracleIndep.nwM "nusw_wrap.ll" ∧
      ¬ UBFreeF4.UBFreeL UBFreeOracleIndep.nwM "nusw_wrap.ll" :=
  have ⟨h1, _, h3, h4, h5, h6⟩ := UBFreeOracleIndep.not_ubfreeL_nw
  ⟨h1, h3, h4, h5, h6⟩

end Equiv.Whole.UBFreeOracleIndepACorExamples
