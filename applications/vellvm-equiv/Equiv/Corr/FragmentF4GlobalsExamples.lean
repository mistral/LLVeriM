import Equiv.Corr.FragmentF4
import Equiv.Examples.P3dF4
import Equiv.FragmentXGlobalsExamples
import Equiv.Corr.GcostF4

/-!
# `globalsSmallD`, the globals clause of `InF4D` (rule-6 instances)

1. **Instance.** `global_array.ll` (in F4 and F4fr, `inF4_F4_global_array`) lowers to a module with
   `lowBoundD = 21 + 16·1 + (4 + 12) = 53` (`main`'s slot; `@a : [3 x i32]`), so
   `globalsSmallD (lower F4_global_arrayP) = true` (`globalsSmallD_global_array`). Without
   globals, the `isEmpty` disjunct decides: `putchar.ll` (`globalsSmallD_noGlobals`).
2. **Mutation.** `bigP` is `global_array.ll` with `@a : [2^62 x i8]`. Every other F4 clause
   holds for it (`globalOk` checks the memory type and padding, not the size), but it is out of
   F4 through FragX's `globalsSmallX` (route A: `FragXGlobalsExamples.inF4Core_big` and
   `FragXGlobalsExamples.not_inF4_big`). Its lowered form, `bigV` (`global_array.ll`'s lowered
   module with the same type change), has `globalsSmallD bigV = false` (`globalsSmallD_big`), so
   the D-side clause is not vacuous.
3. **`lowBoundD_lower` and `gcostX_eq` on the corpus** (rule 6). Their
   premises (each global's type is `memTyOk 4` and `padFree`) hold on `global_array.ll`
   (`[3 x i32]`), `global_struct.ll` (`{i32, i32}`, through `lay_fields`) and `global_vec.ll`
   (`<4 x i32>`, through the power-of-two vector case). `lowBoundD_lower` gives the identity there,
   and both sides evaluate (`lowBound_*`). `gcostX_eq` is instantiated on `{i32, i32}`,
   with both sides evaluated on the struct type (`gcost_struct`).
-/

namespace Equiv.Corr.FragmentF4GlobalsExamples

open Vellvm.Syntax.LLVMAst Equiv.Corr Equiv.Examples.P3dF4

theorem globalsSmallD_global_array : globalsSmallD (lower F4_global_arrayP) = true := by
  rw [lower_F4_global_array]; decide +kernel

/-- **Instance, no globals**: `putchar.ll` (in F4) has no globals, so the
clause holds through its `isEmpty` disjunct, whatever `lowBoundD` is. -/
theorem globalsSmallD_noGlobals : (lower F4_putcharP).m_globals.isEmpty = true ∧
    globalsSmallD (lower F4_putcharP) = true := by
  rw [lower_F4_putchar]; exact ⟨by decide +kernel, by unfold globalsSmallD; decide +kernel⟩

/-- `global_array.ll` with its global's type replaced by `[2^62 x i8]`. -/
def bigP : Equiv.Fragment.Prog :=
  F4_global_arrayP.map fun
    | TLE_Global g => TLE_Global { g with g_typ := TYPE_Array (N.ofNat (2 ^ 62)) (TYPE_I 8) }
    | e => e

/-- Main's FragX clause rejects `bigP` (`FragXGlobalsExamples.not_inF4_big`). -/
theorem not_inF4_big : ¬ Equiv.Fragment.InF4 bigP :=
  Equiv.FragXGlobalsExamples.not_inF4_big

open Vellvm.Syntax.DynamicTypes in
/-- `global_array.ll`'s lowered module with the global's type changed to `[2^62 x i8]`. -/
def bigV : VProg :=
  { F4_global_arrayV with
    m_globals := F4_global_arrayV.m_globals.map fun g =>
      { g with g_typ := (DTYPE_Array false (N.ofNat (2 ^ 62)) (DTYPE_Base (DTYPE_I 8))) } }

open Vellvm.Syntax.DynamicTypes in
theorem SS_big :
    (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp
      (DTYPE_Array false (N.ofNat (2 ^ 62)) (DTYPE_Base (DTYPE_I 8)))).toNat = 2 ^ 62 := by
  decide +kernel

/-- **Mutation** (module level): the decider rejects `bigV`, whose global alone makes the bound
`≥ 2^62`. -/
theorem globalsSmallD_big : globalsSmallD bigV = false := by
  have e : bigV.m_globals.length = 1 := by decide +kernel
  have h : 2 ^ 62 ≤ lowBoundD bigV := by
    unfold lowBoundD
    match hg : bigV.m_globals, e with
    | [g], _ =>
      have : g.g_typ = Vellvm.Syntax.DynamicTypes.DTYPE_Array false (N.ofNat (2 ^ 62))
          (Vellvm.Syntax.DynamicTypes.DTYPE_Base (Vellvm.Syntax.DynamicTypes.DTYPE_I 8)) := by
        have : bigV.m_globals.map (·.g_typ) = [g.g_typ] := by rw [hg]; rfl
        have h2 : bigV.m_globals.map (·.g_typ) = [Vellvm.Syntax.DynamicTypes.DTYPE_Array false
            (N.ofNat (2 ^ 62)) (Vellvm.Syntax.DynamicTypes.DTYPE_Base
              (Vellvm.Syntax.DynamicTypes.DTYPE_I 8))] := by decide +kernel
        rw [this] at h2; exact List.cons.inj h2 |>.1
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, this, SS_big]
      omega
  have hne : bigV.m_globals.isEmpty = false := by decide +kernel
  unfold globalsSmallD; simp only [hne, Bool.false_or, decide_eq_false_iff_not]; omega

/-! ### `lowBoundD_lower` and `gcostX_eq` on the corpus -/

open Equiv.FragX (globals memTyOk padFree gcostX lowBoundX)
open Equiv.Examples.P3dF4

theorem lowBound_global_array :
    lowBoundD (lower F4_global_arrayP) = lowBoundX F4_global_arrayP ∧
      lowBoundX F4_global_arrayP = 53 :=
  ⟨LowerF4.lowBoundD_lower _ (by decide +kernel), by decide +kernel⟩

theorem lowBound_global_struct :
    lowBoundD (lower F4_global_structP) = lowBoundX F4_global_structP ∧
      lowBoundX F4_global_structP = 49 :=
  ⟨LowerF4.lowBoundD_lower _ (by decide +kernel), by decide +kernel⟩

theorem lowBound_global_vec :
    lowBoundD (lower F4_global_vecP) = lowBoundX F4_global_vecP ∧
      lowBoundX F4_global_vecP = 69 :=
  ⟨LowerF4.lowBoundD_lower _ (by decide +kernel), by decide +kernel⟩

/-- The rule-6 check of `lowBoundD_lower` against its own computation: the lowered module's side,
evaluated directly. -/
theorem lowBoundD_global_struct_eval : lowBoundD (lower F4_global_structP) = 49 := by
  rw [lower_F4_global_struct]; decide +kernel

open Vellvm.Syntax.LLVMAst in
theorem gcost_struct :
    gcostX (TYPE_Struct [TYPE_I 32, TYPE_I 32]) = 12 ∧
      gcostX (TYPE_Struct [TYPE_I 32, TYPE_I 32]) =
        (Vellvm.Semantics.Interfaces.Sizeof.preferred_alignment
          (Vellvm.Semantics.Implementations.Sizeof.Dtyp_alignment
            (Vellvm.Syntax.TypToDtyp.typ_to_dtyp [] (TYPE_Struct [TYPE_I 32, TYPE_I 32])))).toNat
        + (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp
            (Vellvm.Syntax.TypToDtyp.typ_to_dtyp [] (TYPE_Struct [TYPE_I 32, TYPE_I 32]))).toNat :=
  ⟨by decide +kernel, GcostF4.gcostX_eq [] _ (by decide +kernel) (by decide +kernel)⟩

end Equiv.Corr.FragmentF4GlobalsExamples
