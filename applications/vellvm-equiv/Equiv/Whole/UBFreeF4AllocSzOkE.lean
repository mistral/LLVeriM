import Equiv.Whole.UBFreeF4AllocEndVecE

/-!
# `allocSzOkE_lower`

`AllocSzOkE (lower p)` for every F4 program, with no `AllocEndVec`. Every `alloca` of `lower p`
comes from a source `alloca t0` with `memTyOk 4 t0` (`f4?`), lowered as `typ_to_dtyp env t0`.
If `t0` is not `vecPad`, `allocEqD_of_noVecPad` gives LLVM2Lean's alloc size = Vellvm's store size
(`.inl`, the argument of `UBFreeF4ConverseAllocSize.allocEqD_lower`). If it is, `t0` is an integer
vector, its lowering is `vecPadD`, and `LayEq` + `Ty.storeSize_le_allocSize` give store size
≤ alloc size (`.inr`).

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.UBFreeF4AllocSzOkE
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp
open Vellvm.Syntax.CFG Vellvm.Syntax.ModuleRefs Vellvm.Syntax.Traversal
open Equiv.Fragment Equiv.FragX
open Equiv.Whole.UBFreeF4AllocEndVecE (vecPadD AllocSzOkE allocSzOkE_lower_stmt)
open Equiv.Whole.UBFreeF4ConverseAllocSize (allocEqD_of_noVecPad memTyOk_of_instrX allocSize_eq_store)

/-- Every `alloca` of the lowering of an F4 program has `memTyD`, and `allocEqD` or `vecPadD`. -/
theorem alloca_lower {p : Prog} (hp : f4? p = true)
    {d : definition dtyp (cfg dtyp)} (hd : d ∈ (Equiv.Corr.lower p).m_definitions)
    {b : block dtyp} (hb : b ∈ d.df_instrs.blks) {iid : instr_id} {t : dtyp}
    {anns : List (annotation dtyp)} {md : List (metadata dtyp)}
    (hi : ((iid, INSTR_Alloca t anns), md) ∈ b.blk_code) :
    Equiv.Corr.memTyD t = true ∧ (Equiv.Corr.allocEqD t = true ∨ vecPadD t = true) := by
  rw [Equiv.Corr.Lower.lower_defs, List.mem_map] at hd
  obtain ⟨d0, hd0, rfl⟩ := hd
  rcases d0 with ⟨dc, args, b0, bs⟩
  have hblks : (Equiv.Corr.Lower.lowerDef ((resolve_module_refs p).flatMap type_defs_of)
      (metadata_defs p) (attribute_groups p) (callee_attrs p) ⟨dc, args, b0, bs⟩).df_instrs.blks =
      (b0 :: bs).map fun b => tfmap (T := block) (typ_to_dtyp ((resolve_module_refs p).flatMap type_defs_of))
        (annotate_indirectbr (expand_declaration (attribute_groups p) dc).dc_name
          (resolve_block (metadata_defs p) (attribute_groups p) (callee_attrs p) b)) := by
    simp [Equiv.Corr.Lower.lowerDef, resolve_definition, cfg_of_definition, tfmap]
  rw [hblks, List.mem_map] at hb
  obtain ⟨b1, hb1, rfl⟩ := hb
  have hc : (annotate_indirectbr (expand_declaration (attribute_groups p) dc).dc_name
      (resolve_block (metadata_defs p) (attribute_groups p) (callee_attrs p) b1)).blk_code =
      (resolve_block (metadata_defs p) (attribute_groups p) (callee_attrs p) b1).blk_code := by
    unfold annotate_indirectbr; split <;> rfl
  have hi' : ((iid, INSTR_Alloca t anns), md) ∈ tfmap (T := code)
      (typ_to_dtyp ((resolve_module_refs p).flatMap type_defs_of))
      (annotate_indirectbr (expand_declaration (attribute_groups p) dc).dc_name
        (resolve_block (metadata_defs p) (attribute_groups p) (callee_attrs p) b1)).blk_code := hi
  rw [hc] at hi'
  simp only [resolve_block, tfmap, List.map_map, List.mem_map] at hi'
  obtain ⟨⟨⟨iid0, i0⟩, md0⟩, hm0, heq⟩ := hi'
  cases i0 with
  | INSTR_Alloca t0 anns0 =>
    simp only [Function.comp, resolve_instr, Prod.mk.injEq, instr.INSTR_Alloca.injEq] at heq
    obtain ⟨⟨-, rfl, -⟩, -⟩ := heq
    have hmem : memTyOk 4 t0 = true := by
      unfold f4? f4fr? fxfr? at hp
      simp only [Bool.and_eq_true, List.all_eq_true] at hp
      have hx := hp.1.1.2 _ hd0
      unfold defX at hx
      simp only at hx
      generalize (if isMain _ = true then _ else _) = rt? at hx
      rcases rt? with _ | rt
      · simp at hx
      · simp only [Bool.and_eq_true, List.all_eq_true] at hx
        have hbx := hx.1.1.2 _ hb1
        unfold blockX at hbx
        simp only [Bool.and_eq_true, List.all_eq_true] at hbx
        exact memTyOk_of_instrX (hbx.1.2 _ hm0).1
    refine ⟨Equiv.Corr.LowerF4.memTyD4_ft _ t0 hmem, ?_⟩
    cases hv : UBFreeF4.vecPad t0
    · exact .inl (allocEqD_of_noVecPad _ t0 hmem hv)
    · right
      -- a `vecPad` type is an integer vector, lowered to `DTYPE_Array true`
      match t0, hv with
      | TYPE_Vector n (TYPE_I sz), hv =>
        rw [Equiv.Corr.typ_to_dtyp_VecI]
        simpa [vecPadD, UBFreeF4.vecPad] using hv
  | INSTR_Call fn args anns0 obs =>
    simp [Function.comp, resolve_instr] at heq
  | _ => simp [Function.comp, resolve_instr] at heq

/-- **`allocSzOkE_lower`**: `AllocSzOkE (lower p)` for every F4 program. -/
theorem allocSzOkE_lower : allocSzOkE_lower_stmt := by
  intro p hp d hd blk hb iid t anns md hi T ht hs
  obtain ⟨hD, hA | hV⟩ := alloca_lower hp hd hb hi
  · exact .inl (allocSize_eq_store ht hD hs hA)
  · refine .inr ⟨hV, ?_⟩
    have hl := (Equiv.Sim.InstrF3.layEq_of ht hD hs).1
    rw [hl.1]
    exact LLVM2Lean.IR.Ty.storeSize_le_allocSize T

end Equiv.Whole.UBFreeF4AllocSzOkE
