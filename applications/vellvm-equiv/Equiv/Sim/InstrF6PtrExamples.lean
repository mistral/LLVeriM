import Equiv.Sim.InstrF6Ptr

/-!
# Rule-6 pair for `InstrF6Ptr.NotArgvVal`

`NotArgvVal v`, the `hna` premise of `ptrtoint_step` /
`icmpPtr_step`, says that a pointer of one allocation is not in `argv`'s allocations
(`RelF6.ArgvAid`: aid `1` or `2`).

* Instance `notArgvVal_aid3`: a pointer of allocation `3`.
* Instance `notArgvVal_poison`: a non-pointer value (`poison`) (the premise is vacuous there).
* Mutation `not_notArgvVal_aid1`: a pointer of allocation `1` (argv's array; this is the toy pointer
  `pV` of `PtrIntAgreeExamples`), so `NotArgvVal` fails and `addrAt_of_noArgv` cannot be applied.
* Mutation `not_notArgvVal_aid2`: the same for allocation `2` (argv's string).
-/

namespace Equiv.Sim.InstrF6Ptr.Examples

open Equiv.Sim.InstrF6Ptr
open Vellvm.Semantics.DynamicValues
open Vellvm.Numeric
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
set_option autoImplicit false
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- **Instance**: a pointer of allocation `3` is outside `argv`. -/
theorem notArgvVal_aid3 : NotArgvVal (DVALUE_Base (DVALUE_Pointer (Z.ofInt 4096, some [N.ofNat 3]))) := by
  intro p aid hv hp
  cases hv
  cases hp
  unfold Equiv.Whole.RelF6.ArgvAid
  decide

/-- **Instance**: a value that is not a pointer satisfies `NotArgvVal` vacuously. -/
theorem notArgvVal_poison : NotArgvVal (DVALUE_Base DVALUE_Poison) := by
  intro p aid hv _
  cases hv

/-- **Mutation**: a pointer of allocation `1` (`argv`'s array) is not `NotArgvVal`. -/
theorem not_notArgvVal_aid1 :
    ¬ NotArgvVal (DVALUE_Base (DVALUE_Pointer (Z.ofInt 4096, some [N.ofNat 1]))) := fun h =>
  h _ (N.ofNat 1) rfl rfl (Or.inl rfl)

/-- **Mutation**: a pointer of allocation `2` (`argv`'s string) is not `NotArgvVal`. -/
theorem not_notArgvVal_aid2 :
    ¬ NotArgvVal (DVALUE_Base (DVALUE_Pointer (Z.ofInt 16, some [N.ofNat 2]))) := fun h =>
  h _ (N.ofNat 2) rfl rfl (Or.inr rfl)

end Equiv.Sim.InstrF6Ptr.Examples
