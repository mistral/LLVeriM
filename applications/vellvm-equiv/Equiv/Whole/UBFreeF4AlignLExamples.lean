import Equiv.Whole.UBFreeF4Examples
import Equiv.Whole.BadLogGlobalsReach
import Equiv.Whole.VStep4Examples
import Equiv.Whole.GlobalAlignF4

/-!
# The `¬ AlignedRunL` witnesses, proved

`UBFreeF4Examples` states why `AlignedRunL` is kept as a premise of `equiv_F4_of_ubfree`, with one
program per source of `BadAlignL` positions. This file proves the `¬ AlignedRunL` half of two of
them on Vellvm's real run (`Reach4`, built from `runV` with no assumption):

* `not_alignedRunL_sg` (`sg_ubfree_not_alignedL_stmt`, D-0053, `align_structglobal.ll`): `@main`'s
  entry (`BadLogGlobalsReach.reach4_main0_entry`) is at `load i64, ptr @s, align 8`. `logG` gives
  `@s`'s block alignment `declAlign {i32, i32} [] = 4`, `8 ∤ 4`, the offset is `0`, and
  `AlignLCand`'s global case is `Ty.globalAlign (struct [i32, i32]) = 8`, which `8` divides.
* `not_alignedRunL_d50` (`d50_ubfree_not_alignedL_stmt`, D-0050, `D-0050.ll`): from `@main`'s entry
  the `alloca {i8}` and the `store i8 5, align 1` are `VStep4` steps (no library head), and the next
  position is at `load i8, ptr %p, align 8`. The `alloca` logs `declAlign {i8} [] = 1`, `8 ∤ 1`,
  the offset is `0`, and `AlignLCand`'s `alloca` case is `Ty.prefAlign (struct [i8]) = 8`.

* `not_alignedRunL_d53` (`d53_ubfree_not_alignedL_stmt`, D-0053, `D-0053.ll`): at
  `GlobalAlignF4.d53_pos` (`load i8, ptr @g, align 8`), `logG` has `@g`'s entry with
  `declAlign {i8} [] = 1`, `8 ∤ 1`, offset `0`, and `AlignLCand`'s global case is
  `Ty.globalAlign {i8} = 8`.

The every-oracle `UBFreeL` halves, and the full statements `sg_ubfree_not_alignedL`,
`d50_ubfree_not_alignedL` and `d53_ubfree_not_alignedL`, are in `UBFreeF4AlignLUBFree`. Standard axioms only.
-/

namespace Equiv.Whole.UBFreeF4AlignLExamples

open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs
open Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3
open Equiv.Whole.GlueF4 (logG withLogG globalLogE Reach4 GenvPin)
open Equiv.Whole.UBFreeF4 (BadAlignL AlignedRunL AlignLCand)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

@[local simp] theorem t2d_I (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Function (env) (r ps va) :
    typ_to_dtyp env (TYPE_Function r ps va) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Pointer (env) (a) :
    typ_to_dtyp env (TYPE_Pointer a) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_struct2 : typ_to_dtyp [] (TYPE_Struct [TYPE_I 32, TYPE_I 32]) =
    DTYPE_Struct false [DTYPE_Base (DTYPE_I 32), DTYPE_Base (DTYPE_I 32)] := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option, Vellvm.Utils.ListUtil.map_In]

/-! ## `align_structglobal.ll` (D-0053, `{i32, i32}` global) -/

abbrev sgP := UBFreeF4Examples.sgP
def sgV : VProg := vellvm_prog% "docs/hypotheses/ubfree/align_structglobal.v.ast"

set_option maxRecDepth 10000 in
theorem lower_sg : lower sgP = sgV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [UBFreeF4Examples.sgP, sgV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, ft_exp.ftexp]

set_option maxRecDepth 100000 in
theorem modF4_sg : Equiv.Ops.MemInvInitF4.ModF4 (lower sgP) UBFreeF4Examples.sgM where
  globals := by rw [lower_sg]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_sg]; decide +kernel
  nodup := by rw [lower_sg]; decide +kernel
  noKernel := by decide +kernel

abbrev sName : raw_id := Name (string% "s")
abbrev vId : raw_id := Name (string% "v")
abbrev al8 : annotation dtyp := .ANN_align (Number.IntDecimal (Decimal.Pos (Decimal.D8 Decimal.Nil)))
abbrev i64 : dtyp := DTYPE_Base (DTYPE_I 64)
/-- `%v = load i64, ptr @s, align 8`. -/
abbrev ldS : instr_id × instr dtyp :=
  (IId vId, INSTR_Load i64 (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global sName)) [al8])

def sgG : global dtyp := sgV.m_globals[0]!
set_option maxRecDepth 10000 in
theorem sg_defs : sgV.m_definitions = [sgV.m_definitions[0]!] := by unfold sgV; rfl
set_option maxRecDepth 10000 in
theorem sgV_globals : sgV.m_globals = [sgG] := by unfold sgG sgV; rfl
theorem sgG_ident : sgG.g_ident = sName := rfl
theorem sgG_typ : sgG.g_typ = DTYPE_Struct false [DTYPE_Base (DTYPE_I 32), DTYPE_Base (DTYPE_I 32)] := rfl
theorem sgG_exp : sgG.g_exp.isSome = true := rfl
theorem sg_da : declAlign sgG.g_typ [] = 4 := by decide +kernel
theorem sg_acc : accAlign i64 [al8] = 8 := by decide +kernel
theorem sg_toTy : Equiv.Bridge.toTy? sgG.g_typ =
    some (.struct false [.int 32, .int 32]) := by decide +kernel
theorem sg_ga : (LLVM2Lean.IR.Ty.struct false [.int 32, .int 32]).globalAlign = 8 := by decide +kernel
set_option maxRecDepth 10000 in
theorem sg_head : ∃ md c, (blks (df_instrs sgV.m_definitions[0]!))[0]!.blk_code = (ldS, md) :: c :=
  ⟨_, _, rfl⟩

set_option maxRecDepth 100000 in
/-- `align_structglobal.ll`'s entry: a `Reach4` position at `%v = load i64, ptr @s, align 8`. -/
theorem entry_sg : ∃ F x md c, Reach4 sgP F x ∧ x.top.code = (ldS, md) :: c ∧
    GenvPin (lower sgP) x.st ∧ ∀ aid, x.log aid = none := by
  obtain ⟨md, c, hc⟩ := sg_head
  obtain ⟨F, x, hR, hx, hG, hl⟩ := BadLogGlobalsReach.reach4_main0_entry sgP UBFreeF4Examples.sgM
    sgV.m_definitions[0]! (blks (df_instrs sgV.m_definitions[0]!))[0]! modF4_sg
    (by rw [lower_sg]; decide +kernel) (by rw [lower_sg]; decide +kernel)
    (by rw [lower_sg]; decide +kernel) (by rw [lower_sg]; decide +kernel)
    (by rw [lower_sg, sg_defs]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold sgV; rfl) (by unfold sgV; rfl) (by unfold sgV; rfl)
  exact ⟨F, x, md, c, hR, hx.trans hc, hG, hl⟩

/-- **`¬ AlignedRunL` on `align_structglobal.ll`** (D-0053): the entry `load i64, ptr @s, align 8`
is a `BadAlignL` position. Vellvm's log for `@s` (`logG`) has alignment 4, LLVM2Lean's block
alignment (`AlignLCand`, `Ty.globalAlign`) is 8. -/
theorem not_alignedRunL_sg : ¬ AlignedRunL sgP := by
  intro hA
  obtain ⟨F, x, md, c, hR, hc, hG, hl⟩ := entry_sg
  have hg : sgG ∈ (lower sgP).m_globals := by rw [lower_sg, sgV_globals]; simp
  obtain ⟨addr, aid, hb, -, -⟩ := hG sgG hg
  have hle : logG (lower sgP) x aid = some ⟨addr,
      Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp sgG.g_typ, declAlign sgG.g_typ []⟩ := by
    simp only [logG, hl aid, Option.none_or, globalLogE]
    rw [lower_sg, sgV_globals]
    have hb' : Maps.lookup sgG.g_ident (globals x.st) = some (Equiv.Ops.vptr (addr, some [aid])) := hb
    simp [hb', ptrOf, Equiv.Bridge.VPtr.aid?]
  refine hA F x hR ⟨i64, 8, DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global sgG.g_ident), _, addr, aid,
    _, 8, ?_, BadLogGlobalsExamples.evalTo_global hb, rfl, hle, ?_, ?_, ?_, ?_⟩
  · rw [headAccess, hc]; show some (i64, accAlign i64 [al8], _, _) = _; rw [sg_acc, sgG_ident]
  · show ¬ ((8 : N).toNat ∣ (declAlign sgG.g_typ []).toNat); rw [sg_da]; decide
  · simp
  · exact .inl ⟨sgG, _, addr, _, hg, hb, rfl, sg_toTy, by simp only [sgG_exp, if_true, sg_ga]⟩
  · decide

/-! ## `D-0050.ll` (struct `alloca` without `align`) -/

section D50
open Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU Equiv.Sim
open Vellvm.Semantics.Handlers.Memory (memM_interp next_key_with_alignment)
open Equiv.Whole.RunHypF3Reach (alloca_step store_step store_base)
open Equiv.Differences.Vellvm.D0050 (d50P d50V lower_d50)

@[local simp] theorem t2d_struct1 : typ_to_dtyp [] (TYPE_Struct [TYPE_I 8]) =
    DTYPE_Struct false [DTYPE_Base (DTYPE_I 8)] := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option, Vellvm.Utils.ListUtil.map_In]

set_option maxRecDepth 100000 in
theorem modF4_d50 : Equiv.Ops.MemInvInitF4.ModF4 (lower d50P) Equiv.Differences.D0050.d50M where
  globals := by rw [lower_d50]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_d50]; decide +kernel
  nodup := by rw [lower_d50]; decide +kernel
  noKernel := by decide +kernel

abbrev i8 : dtyp := DTYPE_Base (DTYPE_I 8)
abbrev s8 : dtyp := DTYPE_Struct false [i8]
abbrev pId : raw_id := Name (string% "p")
abbrev al1 : annotation dtyp := .ANN_align (Number.IntDecimal (Decimal.Pos (Decimal.D1 Decimal.Nil)))
abbrev five : exp dtyp := EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D5 Decimal.Nil)))
abbrev allocaP : instr_id × instr dtyp := (IId pId, INSTR_Alloca s8 [])
abbrev storeP : instr_id × instr dtyp :=
  (IVoid 0, INSTR_Store (i8, five) (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local pId)) [al1])
abbrev loadP : instr_id × instr dtyp :=
  (IId vId, INSTR_Load i8 (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local pId)) [al8])

def d50Df : definition dtyp (cfg dtyp) := d50V.m_definitions[0]!
def d50b0 : block dtyp := (blks (df_instrs d50Df))[0]!
set_option maxRecDepth 10000 in
theorem d50defs : d50V.m_definitions = [d50Df] := by unfold d50Df d50V; rfl
set_option maxRecDepth 10000 in
theorem d50blks : blks (df_instrs d50Df) = [d50b0] := by unfold d50b0 d50Df d50V; rfl
set_option maxRecDepth 10000 in
theorem d50_code : ∃ mdA mdS mdL c, d50b0.blk_code = (allocaP, mdA) :: (storeP, mdS) :: (loadP, mdL) :: c :=
  ⟨_, _, _, _, rfl⟩

theorem d50_da : declAlign s8 [] = 1 := by decide +kernel
theorem d50_acc : accAlign i8 [al8] = 8 := by decide +kernel
theorem d50_toTy : Equiv.Bridge.toTy? s8 = some (.struct false [.int 8]) := by decide +kernel
theorem d50_pa : (LLVM2Lean.IR.Ty.struct false [.int 8]).prefAlign = 8 := by decide +kernel
theorem ss_i8 : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i8).toNat = 1 := by decide +kernel
theorem ss_s8 : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp s8).toNat = 1 := by decide +kernel

/-- `assert_alignment` at `align 1` always passes. -/
theorem hal1 (addr : Z) (aid : N) (msg : string) :
    Vellvm.Semantics.Attributes.assert_alignment (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) [al1] msg = raise_ret () := by
  have ha : Vellvm.Semantics.Interfaces.Pointer.ptr_aligned_to ((addr, some [aid]) : Vellvm.Semantics.Interfaces.Pointer.ptr) 1 = true := by
    unfold Vellvm.Semantics.Interfaces.Pointer.ptr_aligned_to
    simp only [Bool.or_eq_true]; right
    rw [Equiv.Bridge.Num.Z_eqb_toInt, beq_iff_eq, Equiv.Bridge.Num.Z_modulo_toInt_of_nonneg _ _ (by decide)]
    show addr.toInt % (Z.of_N 1).toInt = (0 : Z).toInt
    rw [Equiv.Bridge.Num.Z_of_N_toInt]
    exact Int.emod_eq_zero_of_dvd (by simp)
  unfold Vellvm.Semantics.Attributes.assert_alignment Vellvm.Semantics.Attributes.assert_aligned_to
  simp only [Vellvm.Utils.ListUtil.find_option, ann_align]
  show (if _ then _ else _) = _
  have e1 : (Vellvm.Semantics.Attributes.denote_int_syntax (Number.IntDecimal (Decimal.Pos (Decimal.D1 Decimal.Nil)))).to_N = 1 := rfl
  rw [e1]; simp only [ha, ite_true]; rfl

set_option maxRecDepth 100000 in
/-- **`¬ AlignedRunL` on `D-0050.ll`** (D-0050): from `@main`'s entry, the `alloca {i8}` and the
`store i8 5, align 1` are `VStep4` steps, and the next position, `load i8, ptr %p, align 8`, is a
`BadAlignL` position. Vellvm logs `declAlign {i8} [] = 1`, LLVM2Lean's block alignment
(`AlignLCand`'s `alloca` case, `Ty.prefAlign`) is 8. -/
theorem not_alignedRunL_d50 : ¬ AlignedRunL d50P := by
  intro hA
  obtain ⟨mdA, mdS, mdL, c, hcode⟩ := d50_code
  obtain ⟨F, x, hR, hx, -, hl⟩ := BadLogGlobalsReach.reach4_main0_entry d50P
    Equiv.Differences.D0050.d50M d50Df d50b0 modF4_d50
    (by rw [lower_d50]; decide +kernel) (by rw [lower_d50]; decide +kernel)
    (by rw [lower_d50]; decide +kernel) (by rw [lower_d50]; decide +kernel)
    (by rw [lower_d50, d50defs]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold d50Df d50V; rfl) (by unfold d50Df d50V; rfl)
    (by unfold d50b0 d50Df d50V; rfl)
  have hxc : x.top.code = (allocaP, mdA) :: (storeP, mdS) :: (loadP, mdL) :: c := hx.trans hcode
  -- the alloca
  obtain ⟨σA, vA, hAl, hσA, hvA⟩ : ∃ σA vA, memM_interp (E := MCFGEbot) (handle_memoryM (Alloca s8 1
      (Vellvm.Semantics.Attributes.explicit_alignment []))) x.st.1 = Ret (σA, vA) ∧
      σA = Equiv.Bridge.VState.allocStack { state_memory_stack := x.st.1.state_memory_stack, state_provenance := Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance } (Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance) (next_key_with_alignment x.st.1.state_memory_stack.Memory_stack_memory (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment s8).preferred_alignment) (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes s8))) ∧
      vA = DVALUE_Base (DVALUE_Pointer (next_key_with_alignment x.st.1.state_memory_stack.Memory_stack_memory (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment s8).preferred_alignment, some [Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance])) := by
    refine ⟨_, _, ?_, rfl, rfl⟩
    have he : Vellvm.Semantics.Attributes.explicit_alignment ([] : List (annotation dtyp)) = none := rfl
    rw [he, Equiv.Ops.memM_interp_eq_runMemE, Equiv.Ops.AllocaAux.alloca_run s8 1 none x.st.1 rfl]
    rfl
  subst hσA hvA
  generalize next_key_with_alignment _ _ = addr at hAl
  generalize Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance = aid at hAl
  generalize hσ1 : Equiv.Bridge.VState.allocStack _ aid addr
    (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes s8))) = σ1 at hAl
  let pv : dvalue := DVALUE_Base (DVALUE_Pointer (addr, some [aid]))
  let s1 := withLocals (σ1, x.st.2) (Maps.add pId pv (locals x.st))
  let le : LogE := ⟨addr, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp s8, declAlign s8 []⟩
  let log1 : N → Option LogE := fun a => if a = aid then some le else x.log a
  have hrunA : RunsTo F (denote_instr (allocaP, mdA) x.top.va) x.st () s1 :=
    alloca_step F pId s8 [] mdA x.top.va rfl x.st σ1 pv hAl
  have hlp : Maps.lookup pId (locals s1) = some pv := RMLaw.lookup_add_eq _ _ _
  have st1 := VStep.instr (q := lower d50P) (F := F) x.top _ _ x.callers x.st s1 x.log log1
    hxc rfl hrunA ⟨1, pv, addr, aid, rfl, hlp, rfl, rfl⟩
  -- the store
  obtain ⟨dv5, hv5⟩ : ∃ dv, atomVal (locals s1) (some i8) five = some (DVALUE_Base dv) := ⟨_, rfl⟩
  have hown : ∀ i < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i8).toNat,
      ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ1) (Z.ofInt (addr.toInt + i)) = some (mb, some aid) := by
    intro i hi
    rw [ss_i8] at hi
    rw [← hσ1, Equiv.Ops.MainEntryF4.read_alloc]
    split
    · exact ⟨_, rfl⟩
    · rename_i hn
      exact absurd (by rw [Z.toInt_ofInt, Equiv.Ops.MainEntryF4.alloc_bytes_len, ss_s8]; omega) hn
  obtain ⟨σ2, hst⟩ := store_base (DTYPE_I 8) dv5 σ1 addr aid hown
  have hrunS : RunsTo F (denote_instr (storeP, mdS) x.top.va) s1 () (σ2, s1.2) :=
    store_step F 0 i8 (DTYPE_Base DTYPE_Pointer) _ (EXP_Ident (ID_Local pId)) [al1] mdS x.top.va s1 _
      (addr, some [aid]) σ2 hv5 hlp (hal1 addr aid) hst
  let fr1 : VFrm := { x.top with code := (storeP, mdS) :: (loadP, mdL) :: c }
  have st2 := VStep.instr (q := lower d50P) (F := F) fr1 _ _ x.callers s1 (σ2, s1.2) log1 log1 rfl rfl hrunS rfl
  let x2 : VPos := ⟨{ fr1 with code := (loadP, mdL) :: c }, x.callers, (σ2, s1.2), log1⟩
  have hn0 : GlueF4.NoLibHead (lower d50P) ⟨x.top, x.callers, x.st, x.log⟩ := by
    intro i c' h
    have h' : x.top.code = i :: c' := h
    rw [hxc] at h'
    injection h' with h1; subst h1; exact ⟨rfl, by rw [lower_d50]; with_unfolding_all rfl⟩
  have hn1 : GlueF4.NoLibHead (lower d50P) ⟨fr1, x.callers, s1, log1⟩ := by
    intro i c' h
    injection h with h1; subst h1; exact ⟨rfl, by rw [lower_d50]; with_unfolding_all rfl⟩
  have hR2 : Reach4 d50P F x2 :=
    hR.steps (.step ⟨.inl ⟨st1, hn0⟩, rfl⟩ (.step ⟨.inl ⟨st2, hn1⟩, rfl⟩ (.refl _)))
  have hlog : x2.log aid = some le := if_pos rfl
  have hle : logG (lower d50P) x2 aid = some le := by
    show (x2.log aid).or _ = _; rw [hlog]; rfl
  refine hA F x2 hR2 ⟨i8, 8, DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local pId), pv, addr, aid, le,
    8, ?_, ?_, rfl, hle, ?_, ?_, ?_, ?_⟩
  · show some (i8, accAlign i8 [al8], _, _) = _; rw [d50_acc]
  · intro T O r _ k
    exact VRun_atom r _ _ k _ pv hlp
  · show ¬ ((8 : N).toNat ∣ (declAlign s8 []).toNat); rw [d50_da]; decide
  · simp [le]
  · refine .inr ⟨hlog, d50Df, d50b0, IId pId, s8, [], mdA, _, ?_, ?_, ?_, rfl, rfl, d50_toTy, d50_pa.symm⟩
    · rw [lower_d50, d50defs]; exact List.mem_singleton_self _
    · show d50b0 ∈ blks (df_instrs d50Df); rw [d50blks]; exact List.mem_singleton_self _
    · rw [hcode]; simp
  · decide

end D50

/-! ## `D-0053.ll` (D-0053, `{i8}` global) -/

section D53
open Equiv.Whole.GlobalAlignF4 (d53P d53G d53_pos)

theorem d53G_exp : d53G.g_exp.isSome = true := rfl
theorem d53_toTy : Equiv.Bridge.toTy? d53G.g_typ = some (.struct false [.int 8]) := by decide +kernel
theorem d53_ga : (LLVM2Lean.IR.Ty.struct false [.int 8]).globalAlign = 8 := by decide +kernel

/-- **`D-0053.ll` is not `AlignedRunL`** (the `¬ AlignedRunL` half of `d53_ubfree_not_alignedL_stmt`):
at `GlobalAlignF4.d53_pos` (`load i8, ptr @g, align 8`), `logG` holds
`@g`'s own entry with `declAlign {i8} = 1`, `8 ∤ 1`, the offset is `0`, and `AlignLCand`'s global
case is `Ty.globalAlign {i8} = 8`. -/
theorem not_alignedRunL_d53 : ¬ AlignedRunL d53P := by
  intro hA
  obtain ⟨F, x, addr, aid, hR, hh, hg, hb, -, hle, hda⟩ := d53_pos
  refine hA F x hR ⟨i8, 8, DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global d53G.g_ident), _, addr, aid,
    _, 8, hh, BadLogGlobalsExamples.evalTo_global hb, rfl, hle, ?_, ?_, ?_, ?_⟩
  · show ¬ ((8 : _root_.N).toNat ∣ (declAlign d53G.g_typ []).toNat); rw [hda]; decide
  · simp
  · exact .inl ⟨d53G, _, addr, _, hg, hb, rfl, d53_toTy, by simp only [d53G_exp, ite_true, d53_ga]⟩
  · decide

end D53

end Equiv.Whole.UBFreeF4AlignLExamples
