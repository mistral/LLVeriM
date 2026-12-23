import Equiv.Whole.UBFreeF4ConverseAlloca

/-!
# `alloca` sizes agree outside `vecPad`

`UBFreeF4ConverseAlloca.exact_step_alloca` takes `hsz : size = (n * Store_size_dtyp t).toNat`,
where LLVM2Lean allocates `n * T.allocSize` (`allocaStep`). This file discharges that premise for
every `alloca` of the lowering of an F4 program with `AllocEndVec` (`Kept`'s conjunct), for every
memory type F4 admits, including tail-padded structs:

* `allocEqD_of_noVecPad`: on a surface type with `memTyOk 4` and not `vecPad`, Vellvm's
  `alloc_size_dtyp` of the lowered type is its `Store_size_dtyp` (`FragmentF4.allocEqD`).
  Only the top-level type matters. An integer, and a vector of power-of-two byte size, have
  alignment = size. An array's store size is `n * pad_to al s`, a multiple of its alignment `al`
  (`pad_to_mul`). A non-packed struct's store size is already `pad_to` its preferred alignment
  (`store_size_struct`), tail padding included, so `pad_to_idem`.
* `allocEqD_lower`: every `INSTR_Alloca t` of `(lower p).m_definitions` comes from a source
  `INSTR_Alloca t0` (`resolve_instr` is the identity on it), with `memTyOk 4 t0` from `f4?` and
  `!vecPad t0` from `allocEndVec p`, so `t` has `memTyD` and `allocEqD`.
* `allocSize_eq_store`/`hsz_of_allocEqD`: with `TyRel t T` and `T.sized` (the alloca's
  `InstRel`/`Inst.wf`), `LayoutMemTy.alloc_eq` makes `T.allocSize` Vellvm's alloc size, so
  `n.toNat * T.allocSize = (n * Store_size_dtyp t).toNat`.
* `hsz_lower`: the two together, in `exact_step_alloca`'s form.

Witnesses: `allocEqD_tailpad` (`{i32, i8}`: store size 8, tail padding included) and
`not_allocEqD_v3i8` (`<3 x i8>`, D-0026: store size 3, alloc size 4), the case `AllocEndVec`
excludes. No non-`vecPad` mismatch was found on the corpus.

No statement changes. Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.UBFreeF4ConverseAllocSize
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp
open Vellvm.Semantics.Interfaces.Sizeof (pad_to pad_to_align preferred_alignment)
open Vellvm.Semantics.Implementations.Sizeof (Store_size_dtyp Dtyp_alignment)
open Equiv.FragX

/-- `pad_to a` fixes every multiple of a value it produced (also at `a = 0`). -/
theorem pad_to_mul (a k x : N) : pad_to a (k * pad_to a x) = k * pad_to a x := by
  by_cases ha : a = 0
  · subst ha; rw [Vellvm.Semantics.Interfaces.Sizeof.pad_to_0]
  · have hm := congrArg N.toNat (Vellvm.Semantics.Interfaces.Sizeof.pad_to_mod a x ha)
    rw [Vellvm.Semantics.Interfaces.Sizeof.N_toNat_mod'] at hm
    apply Vellvm.Semantics.Interfaces.Sizeof.N_toNat_inj
    rw [Vellvm.Semantics.Interfaces.Sizeof.pad_to_toNat, Vellvm.Semantics.Interfaces.Sizeof.N_toNat_mul',
      Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hm) (Nat.dvd_mul_left _ _))]
    simp

section Env
variable (env : List (ident × typ))
local notation "τ" => typ_to_dtyp env

/-- **`allocEqD` outside `vecPad`**: on every F4 memory type that is not
a `vecPad` vector, Vellvm's alloc size of the lowered type is its store size. Integers and the
remaining vectors have alignment = size; an array's store size is a multiple of its element's
alloc size, and its alignment is the element's; a struct's store size is already padded to its
alignment (tail padding included), so `pad_to` adds nothing again. -/
theorem allocEqD_of_noVecPad (t : typ) (h : memTyOk 4 t = true)
    (hv : UBFreeF4.vecPad t = false) : Equiv.Corr.allocEqD (τ t) = true := by
  simp only [Equiv.Corr.allocEqD, beq_iff_eq]
  show pad_to (preferred_alignment (Dtyp_alignment (τ t))) (Store_size_dtyp (τ t)) = _
  rcases Equiv.Corr.GcostF4.memTyOk4_cases h with ⟨w, rfl, hw⟩ | ⟨n, w, rfl, hw⟩ | ⟨n, u, rfl, hu⟩ | ⟨ts, rfl, hts⟩
  · rw [Equiv.Corr.typ_to_dtyp_I]
    obtain ⟨hs, ha⟩ := Equiv.Corr.GcostF4.int_ft w hw
    apply Vellvm.Semantics.Interfaces.Sizeof.N_toNat_inj
    exact Equiv.Corr.GcostF4.pad_to_dvd (by rw [hs, ha]; exact Nat.dvd_refl _)
  · rw [Equiv.Corr.typ_to_dtyp_VecI]
    have hb : (byteWidth w && decide (n.toNat * (w.toNat / 8) > 0) &&
        (n.toNat * (w.toNat / 8) &&& (n.toNat * (w.toNat / 8) - 1) == 0)) = true := by
      simp only [UBFreeF4.vecPad, Bool.not_eq_false'] at hv
      simp only [hw, Bool.true_and]; exact hv
    obtain ⟨hs, ha⟩ := Equiv.Corr.GcostF4.vec_ft n w hw hb
    apply Vellvm.Semantics.Interfaces.Sizeof.N_toNat_inj
    exact Equiv.Corr.GcostF4.pad_to_dvd (by rw [hs, ha]; exact Nat.dvd_refl _)
  · rw [Equiv.Corr.typ_to_dtyp_Array, Store_size_dtyp.eq_def, Dtyp_alignment.eq_def]
    exact pad_to_mul _ _ _
  · rw [Equiv.Corr.typ_to_dtyp_Struct,
      Vellvm.Semantics.Implementations.Sizeof.preferred_Dtyp_alignment_Struct (ts.map τ)]
    have := Equiv.Ops.store_size_struct false (ts.map τ)
    simp only [Bool.false_eq_true, ite_false] at this
    have hmx : Vellvm.Semantics.Implementations.Sizeof.max_preferred_dtyp_alignment (ts.map τ) =
        @Vellvm.Semantics.Interfaces.Sizeof.max_preferred_dtyp_alignment
          Vellvm.Semantics.Implementations.Sizeof.SizeofV (ts.map τ) := rfl
    show pad_to _ (Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp (.DTYPE_Struct false (ts.map τ))) =
      Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp (.DTYPE_Struct false (ts.map τ))
    rw [this, hmx]
    exact Vellvm.Semantics.Interfaces.Sizeof.pad_to_idem _ _

end Env

open Vellvm.Syntax.CFG Vellvm.Syntax.ModuleRefs Vellvm.Syntax.Traversal
open Equiv.Fragment

/-- An F4 `alloca` has a memory type of F4. -/
theorem memTyOk_of_instrX {fr env ha} {iid : instr_id} {t : typ} {anns}
    (h : instrX 4 fr env ha (iid, INSTR_Alloca t anns) = true) : memTyOk 4 t = true := by
  cases iid <;> simp_all [instrX, instrOk, instrF3]

/-- **Every `alloca` of the lowering of an F4 program with `AllocEndVec` has `allocEqD`**. -/
theorem allocEqD_lower {p : Prog} (hp : f4? p = true) (hv : UBFreeF4.allocEndVec p = true)
    {d : definition dtyp (cfg dtyp)} (hd : d ∈ (Equiv.Corr.lower p).m_definitions)
    {b : block dtyp} (hb : b ∈ d.df_instrs.blks) {iid : instr_id} {t : dtyp}
    {anns : List (annotation dtyp)} {md : List (metadata dtyp)}
    (hi : ((iid, INSTR_Alloca t anns), md) ∈ b.blk_code) :
    Equiv.Corr.memTyD t = true ∧ Equiv.Corr.allocEqD t = true := by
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
  -- the source instruction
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
    -- `AllocEndVec`: not `vecPad`
    unfold UBFreeF4.allocEndVec at hv
    have hvp : UBFreeF4.vecPad t0 = false := by
      have := List.all_eq_true.1 hv _ hd0
      have := List.all_eq_true.1 this _ hb1
      have := List.all_eq_true.1 this _ hm0
      simpa using this
    -- `f4?`: a memory type of F4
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
    exact ⟨Equiv.Corr.LowerF4.memTyD4_ft _ t0 hmem, allocEqD_of_noVecPad _ t0 hmem hvp⟩
  | INSTR_Call fn args anns0 obs =>
    simp [Function.comp, resolve_instr] at heq
  | _ => simp [Function.comp, resolve_instr] at heq


/-- **LLVM2Lean's alloc size is Vellvm's store size** on a lowered memory type with `allocEqD`. -/
theorem allocSize_eq_store {dt : dtyp} {T : LLVM2Lean.IR.Ty} (ht : Equiv.Bridge.TyRel dt T)
    (hd : Equiv.Corr.memTyD dt = true) (hs : T.sized = true) (hA : Equiv.Corr.allocEqD dt = true) :
    T.allocSize = (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat := by
  have hl := (Equiv.Sim.InstrF3.layEq_of ht hd hs).1
  rw [← Equiv.Ops.LayoutMemTy.alloc_eq hl]
  simp only [Equiv.Corr.allocEqD, beq_iff_eq] at hA
  rw [hA]

/-- `exact_step_alloca`'s `hsz`, at any count `n`. -/
theorem hsz_of_allocEqD {dt : dtyp} {T : LLVM2Lean.IR.Ty} (ht : Equiv.Bridge.TyRel dt T)
    (hd : Equiv.Corr.memTyD dt = true) (hs : T.sized = true) (hA : Equiv.Corr.allocEqD dt = true)
    (n : N) :
    n.toNat * T.allocSize = (n * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat := by
  rw [Vellvm.Semantics.Interfaces.Sizeof.N_toNat_mul', allocSize_eq_store ht hd hs hA]

/-- **`hsz` of `exact_step_alloca`** for an `alloca` of the lowering of an F4 program with
`AllocEndVec`: LLVM2Lean's `T.allocSize` (count 1) is Vellvm's `1 * Store_size_dtyp t`. -/
theorem hsz_lower {p : Equiv.Fragment.Prog} (hp : Equiv.FragX.f4? p = true)
    (hv : UBFreeF4.allocEndVec p = true)
    {d : definition dtyp (Vellvm.Syntax.CFG.cfg dtyp)}
    (hd : d ∈ (Equiv.Corr.lower p).m_definitions)
    {b : Vellvm.Syntax.LLVMAst.block dtyp} (hb : b ∈ d.df_instrs.blks) {iid : instr_id} {t : dtyp}
    {anns : List (annotation dtyp)} {md : List (metadata dtyp)}
    (hi : ((iid, INSTR_Alloca t anns), md) ∈ b.blk_code)
    {T : LLVM2Lean.IR.Ty} (ht : Equiv.Bridge.TyRel t T) (hs : T.sized = true) (n : N) :
    n.toNat * T.allocSize = (n * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat :=
  let h := allocEqD_lower hp hv hd hb hi
  hsz_of_allocEqD ht h.1 hs h.2 n

/-- A tail-padded struct: `{i32, i8}` has store size 8 (5 bytes plus 3 of tail padding), so its
alloc size is its store size. -/
theorem allocEqD_tailpad :
    Equiv.Corr.allocEqD (.DTYPE_Struct false [.DTYPE_Base (.DTYPE_I 32), .DTYPE_Base (.DTYPE_I 8)]) = true := by
  decide +kernel
/-- The excluded case (D-0026): `<3 x i8>` (`vecPad`) has store size 3 and alloc size 4. -/
theorem not_allocEqD_v3i8 : Equiv.Corr.allocEqD (.DTYPE_Array true 3 (.DTYPE_Base (.DTYPE_I 8))) = false := by
  decide +kernel
end Equiv.Whole.UBFreeF4ConverseAllocSize

