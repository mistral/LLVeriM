import Equiv.Ops.LayoutMemTy

open Vellvm.Syntax.DynamicTypes (dtyp dtyp_base)
open Vellvm.Semantics.Implementations.Sizeof (Store_size_dtyp Dtyp_alignment)
open LLVM2Lean.IR (Ty)
open Equiv.Bridge

/-!
# Layout of F5 memory types on both sides

`LayoutMemTy.good` gives, for an F3/F4 memory type (`byteTy`), LLVM2Lean's `Ty` with the premises
of `MemAgg.ser_ok`, `store_agree` and `alloca_agree` (`Good`: `toTy?`, `LayEq`, `layoutOk?`,
`ByteVecs`, `storable`). F5 (`Corr.memTyD5`, `FragmentX.memTyOk 5`) adds `float` and `double`
leaves, also inside arrays and non-packed structs, and no floating-point vector. This file states:

* `byteTy5`: `byteTy` with the two floating-point leaves. Integer vectors keep `byteTy`'s clause;
  `<n x float>` is not in it (`memTyD5` has no floating-point vector either). Like `byteTy`,
  `byteTy5` accepts zero-size shapes such as `[0 x double]` and `{}`, which `memTyD5` excludes
  (D-0044); `good5` holds on them too, since `good` already covers those shapes.
* `byteTy_byteTy5`: every `byteTy` type is a `byteTy5` type, so F3/F4's types keep their layout.
* `float_lay`/`double_lay`: `float` and `double` have the same store size and alignment on both
  sides (`LayEq`): 4/4 and 8/8.
* `good5`/`goodL5`: `good` at `byteTy5`, which is the same `Good` conclusion.

`Good` and `LayEq` are `LayoutMemTy`'s, so the consumers (`InstrF3`'s `layEq_of`/`layAgree_ofS`
at F5, in `Sim/MemF5Helpers.lean`) use the conclusion unchanged.

**Status:** proved.
-/

namespace Equiv.Ops.LayoutMemTyF5

open Equiv.Ops.LayoutMemTy (LayEq Good byteTy byteTyL)

mutual
/-- The memory types of F5 on `dtyp`, layout side: `LayoutMemTy.byteTy` and `float`/`double`
leaves (also inside arrays and non-packed structs; no floating-point vector). -/
def byteTy5 : dtyp → Bool
  | .DTYPE_Base (.DTYPE_I sz) => Equiv.FragX.byteWidth sz
  | .DTYPE_Base (.DTYPE_FP .FP_float) | .DTYPE_Base (.DTYPE_FP .FP_double) => true
  | .DTYPE_Array true n (.DTYPE_Base (.DTYPE_I sz)) => decide (0 < n.toNat) && Equiv.FragX.byteWidth sz
  | .DTYPE_Array false _ t => byteTy5 t
  | .DTYPE_Struct false ts => byteTyL5 ts
  | _ => false
/-- `byteTy5` on every field. -/
def byteTyL5 : List dtyp → Bool
  | [] => true
  | t :: ts => byteTy5 t && byteTyL5 ts
end

mutual
/-- An F3/F4 layout type (`byteTy`) is an F5 one. -/
theorem byteTy_byteTy5 : ∀ dt : dtyp, byteTy dt = true → byteTy5 dt = true
  | .DTYPE_Base (.DTYPE_I _), h => by simpa [byteTy, byteTy5] using h
  | .DTYPE_Array true _ (.DTYPE_Base (.DTYPE_I _)), h => by simpa [byteTy, byteTy5] using h
  | .DTYPE_Array false _ t, h => by
      simp only [byteTy] at h; simp only [byteTy5]; exact byteTy_byteTy5 t h
  | .DTYPE_Struct false ts, h => by
      simp only [byteTy] at h; simp only [byteTy5]; exact byteTyL_byteTyL5 ts h
  | .DTYPE_Base (.DTYPE_B _), h | .DTYPE_Base .DTYPE_Pointer, h | .DTYPE_Base .DTYPE_Void, h
  | .DTYPE_Base (.DTYPE_FP _), h | .DTYPE_Base .DTYPE_Iptr, h | .DTYPE_Base .DTYPE_Label, h
  | .DTYPE_Base .DTYPE_Token, h | .DTYPE_Base .DTYPE_Metadata, h | .DTYPE_Base .DTYPE_X86_mmx, h
  | .DTYPE_Base .DTYPE_Opaque, h | .DTYPE_Struct true _, h => by simp [byteTy] at h
  | .DTYPE_Array true _ (.DTYPE_Base (.DTYPE_B _)), h | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Pointer), h
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Void), h | .DTYPE_Array true _ (.DTYPE_Base (.DTYPE_FP _)), h
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Iptr), h | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Label), h
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Token), h | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Metadata), h
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_X86_mmx), h | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Opaque), h
  | .DTYPE_Array true _ (.DTYPE_Struct _ _), h | .DTYPE_Array true _ (.DTYPE_Array _ _ _), h => by
      simp [byteTy] at h
/-- `byteTy_byteTy5` on every field. -/
theorem byteTyL_byteTyL5 : ∀ ds : List dtyp, byteTyL ds = true → byteTyL5 ds = true
  | [], _ => rfl
  | d :: ds, h => by
      simp only [byteTyL, Bool.and_eq_true] at h
      simp only [byteTyL5, Bool.and_eq_true]
      exact ⟨byteTy_byteTy5 d h.1, byteTyL_byteTyL5 ds h.2⟩
end

/-- **`float` has the same layout on both sides**: store size 4, alignment 4 (`LayEq`). -/
theorem float_lay : LayEq (.DTYPE_Base (.DTYPE_FP .FP_float)) (.fp .float) := by
  refine ⟨?_, ?_⟩
  · rw [Store_size_dtyp.eq_def]; decide
  · rw [Dtyp_alignment.eq_def]; decide

/-- **`double` has the same layout on both sides**: store size 8, alignment 8 (`LayEq`). -/
theorem double_lay : LayEq (.DTYPE_Base (.DTYPE_FP .FP_double)) (.fp .double) := by
  refine ⟨?_, ?_⟩
  · rw [Store_size_dtyp.eq_def]; decide
  · rw [Dtyp_alignment.eq_def]; decide

open Equiv.Ops.LayoutMemTy (int_lay vec_lay arr_lay struct_lay nodeOk_of fieldsOk_of bw_cases vec_idx) in
mutual
/-- **`good` at F5**: an F5 layout type (`byteTy5`) has LLVM2Lean's `Ty` with every premise of
`MemAgg.ser_ok`, `store_agree` and `alloca_agree` (`LayoutMemTy.Good`). -/
theorem good5 : ∀ dt : dtyp, byteTy5 dt = true → ∃ t, Good dt t
  | .DTYPE_Base (.DTYPE_FP .FP_float), _ =>
      ⟨.fp .float, rfl, float_lay, by simp only [Equiv.Ops.layoutOk?]; exact nodeOk_of rfl float_lay,
        trivial, rfl⟩
  | .DTYPE_Base (.DTYPE_FP .FP_double), _ =>
      ⟨.fp .double, rfl, double_lay, by simp only [Equiv.Ops.layoutOk?]; exact nodeOk_of rfl double_lay,
        trivial, rfl⟩
  | .DTYPE_Base (.DTYPE_I sz), h => Equiv.Ops.LayoutMemTy.good _ (by simpa [byteTy, byteTy5] using h)
  | .DTYPE_Array true n (.DTYPE_Base (.DTYPE_I sz)), h =>
      Equiv.Ops.LayoutMemTy.good _ (by simpa [byteTy, byteTy5] using h)
  | .DTYPE_Array false n e, h => by
      have he : byteTy5 e = true := by simpa [byteTy5] using h
      obtain ⟨t, ht, hl, hlo, hbv, hst⟩ := good5 e he
      have hl' := arr_lay n e t hl
      refine ⟨.arr n.toNat t, by simp [toTy?, ht], hl', ?_, hbv, hst⟩
      simp only [Equiv.Ops.layoutOk?, Bool.and_eq_true]
      exact ⟨⟨nodeOk_of (by simp [toTy?, ht]) hl', rfl⟩, hlo⟩
  | .DTYPE_Struct false ds, h => by
      have hd : byteTyL5 ds = true := by simpa [byteTy5] using h
      obtain ⟨ts, hts, hl, hlo, hbv, hst⟩ := goodL5 ds hd
      have hl' := struct_lay ds ts hl
      have ht : toTy? (.DTYPE_Struct false ds) = some (.struct false ts) := by simp [toTy?, hts]
      refine ⟨.struct false ts, ht, hl', ?_, hbv, hst⟩
      simp only [Equiv.Ops.layoutOk?, Bool.and_eq_true]
      exact ⟨⟨nodeOk_of ht hl', fieldsOk_of ds ts hts hl⟩, hlo⟩
  | .DTYPE_Base (.DTYPE_B _), h | .DTYPE_Base .DTYPE_Pointer, h | .DTYPE_Base .DTYPE_Void, h
  | .DTYPE_Base (.DTYPE_FP .FP_half), h | .DTYPE_Base (.DTYPE_FP .FP_bfloat), h
  | .DTYPE_Base (.DTYPE_FP .FP_x86_fp80), h | .DTYPE_Base (.DTYPE_FP .FP_fp128), h
  | .DTYPE_Base (.DTYPE_FP .FP_ppc_fp128), h
  | .DTYPE_Base .DTYPE_Iptr, h | .DTYPE_Base .DTYPE_Label, h
  | .DTYPE_Base .DTYPE_Token, h | .DTYPE_Base .DTYPE_Metadata, h | .DTYPE_Base .DTYPE_X86_mmx, h
  | .DTYPE_Base .DTYPE_Opaque, h | .DTYPE_Struct true _, h => by simp [byteTy5] at h
  | .DTYPE_Array true _ (.DTYPE_Base (.DTYPE_B _)), h | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Pointer), h
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Void), h | .DTYPE_Array true _ (.DTYPE_Base (.DTYPE_FP _)), h
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Iptr), h | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Label), h
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Token), h | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Metadata), h
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_X86_mmx), h | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Opaque), h
  | .DTYPE_Array true _ (.DTYPE_Struct _ _), h | .DTYPE_Array true _ (.DTYPE_Array _ _ _), h => by
      simp [byteTy5] at h
/-- `good5` on every field (`LayoutMemTy.goodL`'s conclusion). -/
theorem goodL5 : ∀ ds : List dtyp, byteTyL5 ds = true →
    ∃ ts, toTyList? ds = some ts ∧ LayoutMemTy.LayEqL ds ts ∧
      Equiv.Ops.layoutOkList? ds = true ∧ Equiv.Ops.ByteVecsList ts ∧ Ty.storableFields ts = true
  | [], _ => ⟨[], rfl, .nil, rfl, trivial, rfl⟩
  | d :: ds, h => by
      simp only [byteTyL5, Bool.and_eq_true] at h
      obtain ⟨t, ht, hl, hlo, hbv, hst⟩ := good5 d h.1
      obtain ⟨ts, hts, hls, hlos, hbvs, hsts⟩ := goodL5 ds h.2
      refine ⟨t :: ts, by simp [toTyList?, ht, hts], .cons hl hls,
        by simp [Equiv.Ops.layoutOkList?, hlo, hlos], ⟨hbv, hbvs⟩, by simp [Ty.storableFields, hst, hsts]⟩
end

end Equiv.Ops.LayoutMemTyF5
