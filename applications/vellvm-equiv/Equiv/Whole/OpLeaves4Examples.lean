import Equiv.Whole.RelF4Walk
import Equiv.Whole.RelF4Examples

/-!
# `GlobPtrs` (instance, mutation, necessity)

Rule 6 for `RelF4.GlobPtrs q x`, the premise `opLeaves4`/`localsInLogG_leaf4_op` take (every `@g` of
`globNamesD q` is bound to a pointer in `globals x.st`), on Vellvm's test
`third_party/vellvm/tests/ll/global1.ll` (`@gbl`, `ExamplesF4.global1V`).
* **Instance** `globPtrs_global1`: at any position whose globals are global1.ll's real setup genv
  (`RelF4Examples.genv1 3`), `GlobPtrs` holds, derived from `RelF4Examples.globalsInv_global1` by
  `globPtrs_of_inv`, exactly as `walk_ok4` derives it.
* **Mutation** `not_globPtrs_int`: with `@gbl` bound to a non-pointer (`DVALUE_None`), `GlobPtrs` fails.
* **Necessity** `struct_aid_unlogged`: with `@gbl` bound to a struct holding a pointer to
  allocation 5, aid 5 is in the value's `dvAids` (so an `extractvalue` of `@gbl` yields it), but
  `globalLogE` does not cover it. Without `GlobPtrs`, `opLeaves4`'s `@g` case has no conclusion.

`#print axioms`: propext, Classical.choice, Quot.sound.
-/

namespace Equiv.Whole.OpLeaves4Examples

open Equiv.Whole.RelF4 Equiv.Whole.RunHypF3 Equiv.Sim.VInstr Equiv.Whole.RelF4Examples
open Equiv.Corr.ExamplesF4
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **Instance.** -/
theorem globPtrs_global1 (x : VPos) (hgl : globals x.st = genv1 3) : GlobPtrs global1V x :=
  globPtrs_of_inv globalsInv_global1 x hgl

theorem gbl_mem : gbl ∈ Equiv.Corr.globNamesD global1V := by
  have h0 : global1V.m_globals[0]?.map (·.g_ident) = some gbl := by decide +kernel
  obtain ⟨g, hg⟩ : ∃ g, global1V.m_globals[0]? = some g :=
    Option.isSome_iff_exists.1 (by decide +kernel)
  rw [hg] at h0
  exact List.mem_map.2 ⟨g, List.mem_of_getElem? hg, Option.some.inj h0⟩

/-- **Mutation**: `@gbl` bound to a non-pointer (`DVALUE_None`). -/
theorem not_globPtrs_int (x : VPos)
    (hgl : globals x.st = RM.add gbl (DVALUE_Base DVALUE_None) RM.empty) :
    ¬ GlobPtrs global1V x := by
  intro h
  obtain ⟨p, hp⟩ := h gbl gbl_mem
  rw [hgl] at hp
  have : RM.find gbl (RM.add gbl (DVALUE_Base DVALUE_None) RM.empty : rmap dvalue)
      = some (DVALUE_Base DVALUE_None) := by
    simp only [RM.find, RM.add]; exact Std.TreeMap.getElem?_insert_self
  simp only [Maps.lookup] at hp
  rw [this] at hp; cases hp

/-- `@gbl` bound to a struct holding a pointer to allocation 5. -/
def sv : dvalue := DVALUE_Struct false [DVALUE_Base (DVALUE_Pointer (Z.ofInt 16, some [N.ofNat 5]))]

/-- **Necessity**: aid 5 is an aid of `@gbl`'s value but not `globalLogE`'s. -/
theorem struct_aid_unlogged (x : VPos) (hgl : globals x.st = RM.add gbl sv RM.empty) :
    N.ofNat 5 ∈ RelF3.dvAids sv ∧ GlueF4.globalLogE global1V x (N.ofNat 5) = none := by
  refine ⟨by decide +kernel, ?_⟩
  have hf : RM.find gbl (RM.add gbl sv RM.empty : rmap dvalue) = some sv := by
    simp only [RM.find, RM.add]; exact Std.TreeMap.getElem?_insert_self
  have hl : global1V.m_globals.length = 1 := by decide +kernel
  simp only [GlueF4.globalLogE]
  rw [List.findSome?_eq_none_iff]
  intro g hg
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hg
  obtain ⟨-, hgi⟩ := gbl_ident hi
  simp only [Maps.lookup] at *
  rw [hgi, hgl, hf]
  rfl

end Equiv.Whole.OpLeaves4Examples
