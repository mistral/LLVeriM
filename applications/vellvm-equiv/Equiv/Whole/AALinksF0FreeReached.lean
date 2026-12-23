import Equiv.Sim.VGep
import Equiv.Whole.AARelocSinkF6
import Equiv.Whole.LogClosedAtF0
import Equiv.Whole.AALinksF0Free


/-!
# a reached zero-address `free` for `hZR`

`AALeaves`' `hZR` is `AALinksF0Free.hZR_F0_bad`: under `RunHypF6AA p`, at `F0 p`, a reached,
log-closed, non-excused `free` of a local `(addr, some [aid])` with `addr = 0` has `¬ relocR p (F0 p) aid`.
`FreeZeroOk` only reads zero-address `free` heads, and Vellvm never allocates at `0`, so
`witness_ret.ll`'s and `ret1.ll`'s frees exercise it only vacuously
(`AALinksF0FreeMut.freeZeroOk_of_mallocBase`). This file gives the reached instance on
`docs/hypotheses/f6-freezero/zw_gep_malloc.ll`
(`%m = malloc 8`, `%z = gep i8 %m, -(ptrtoint %m)`, `free(%z)`): Vellvm's `%z` is `(0, some [aid of %m])`.

* (a) `zw_free0_reached_at` (any `Entry6 zwP e`) and `zw_free0_reached_F0` (at `F6EntryF0.F0 zwP`):
  the `free` head is reached (`Reach6`), log-closed, frees `%z = (a', some [aid])` with `a' = 0`, `aid`
  is `%m`'s id with log entry `mLog base`, and `relocR zwP (F0 zwP) aid ↔ base % 16 = 8`.
  The walk is real: entry, `malloc`, `store`, `ptrtoint`, `sub`, `gep` (`gep_i8_64`, `signed_neg`).
* (b) `zw_free0_hZR_F0 (hr : RunHypF6AA zwP)`: `hZR_F0_bad` applied at that head, so if the head is
  not `Bad6AA`-excused then `¬ relocR aid` and `base % 16 ≠ 8`.
* Reached mutation at this head: `zw_free0_not_freeZeroOk`. `FreeZeroOk` fails at
  `R := fun _ => True`, and at `R := relocR zwP (F0 zwP)` when the freed `aid`'s logged base
  (`x.log aid = some (mLog base)`, bound to the head) is `8 mod 16` (any `Bx` not excusing the head). So the guard `¬ R aid` is what `hZR` buys here, and dropping it is refuted at a reached head.

**Vacuity, and the named gap.** By (b), under `RunHypF6AA zwP` the non-excused zero-address `free`
has `base ≢ 8 (mod 16)`, so `relocR` does not hold at the freed `aid`, and `hZR`'s conclusion `¬ R aid`
is met with `R aid` false; in the `8 mod 16` run the program is outside `RunHypF6AA`
(`AALinksF0FreeMut.not_runHypF6AA_of_free0_relocR`). (b) is conditional on `RunHypF6AA zwP`,
which is not proved here. An instance at a reached zero-address `free` with a **non-empty** `R` (some
relocated block in the run) under a proved `RunHypF6AA` needs a `NoRelocObs` proof for a ptrtoint
program; no such proof exists yet.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Equiv.Whole.AALinksF0FreeReached
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Numeric Vellvm.Semantics.DynamicValues
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.ExamplesRunCommon (vagg map_In_const EOU_map_ret)
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
  ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array ExamplesRunCommon.t2d_Struct ExamplesRunCommon.t2d_Vector_I
  ExamplesRunCommon.t2d_FP

/-! ## `docs/hypotheses/f6-freezero/zw_gep_malloc.ll` -/

def zwP : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/f6-freezero/zw_gep_malloc.v.ast"
def zwV : VProg := vellvm_prog% "docs/hypotheses/f6-freezero/zw_gep_malloc.v.ast"
def zwM : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/f6-freezero/zw_gep_malloc.ll"

theorem inF6_zw : Equiv.Fragment.InF6 zwP := by decide +kernel

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 10000 in
theorem lower_zw : lower zwP = zwV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc")) (callee_attrs zwP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "free")) (callee_attrs zwP) = some ([], [[]]) := rfl
  have h2 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs zwP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs zwP = C at h0 h1 h2 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1 h2
  simp [h0, h1, h2, zwP, zwV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_zw : CorrP zwP zwM :=
  ⟨lower_zw ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

def zwDf : definition dtyp (cfg dtyp) := zwV.m_definitions[0]!
def zwB0 : block dtyp := (blks (df_instrs zwDf))[0]!

end Equiv.Whole.AALinksF0FreeReached

namespace Equiv.Whole.AALinksF0FreeReached
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Numeric
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Handlers.Memory (memM_interp)
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps Vellvm.Semantics.EOU
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Mutations Equiv.Whole.AASink
open Equiv.Whole.AASinkExamples (mLog mallocPos vstep6_malloc8 lookup_malloc8 lookup_malloc8_ne np8_malloc8 p2i)
open Equiv.Whole.AARelocSinkF6 (ptrT zId freeI headFree_freeI)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

set_option maxRecDepth 10000 in
theorem zw_facts : zwV.m_definitions = [zwDf] ∧ zwV.m_globals = [] ∧
    RM.find (init (df_instrs zwDf)) (ocfg_map (blks (df_instrs zwDf))) = some zwB0 ∧
    df_args zwDf = [] := by
  refine ⟨by unfold zwDf zwV; rfl, by unfold zwV; rfl, rfl, by unfold zwDf zwV; rfl⟩

set_option maxRecDepth 100000 in
theorem modF4_zw : Equiv.Ops.MemInvInitF4.ModF4 (lower zwP) zwM where
  globals := by rw [lower_zw]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_zw]; decide +kernel
  nodup := by rw [lower_zw]; decide +kernel
  noKernel := by decide +kernel

abbrev mId : raw_id := Name (string% "m")
abbrev miId : raw_id := Name (string% "mi")
abbrev nId : raw_id := Name (string% "n")
abbrev i64 : dtyp := DTYPE_Base (DTYPE_I 64)
abbrev al8 : annotation dtyp := ANN_align (Number.IntDecimal (Decimal.Pos (Decimal.D8 Decimal.Nil)))
abbrev c7 : exp dtyp := EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D7 Decimal.Nil)))
abbrev c0 : exp dtyp := EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D0 Decimal.Nil)))

/-- `store i64 7, ptr %m, align 8`. -/
abbrev storeM7 (m : List (metadata dtyp)) : VInstrT :=
  ((IVoid 0, INSTR_Store (i64, c7) (ptrT, EXP_Ident (ID_Local mId)) [al8]), m)
/-- `%n = sub i64 0, %mi`. -/
abbrev subN (m : List (metadata dtyp)) : VInstrT :=
  ((IId nId, INSTR_Op (OP_IBinop (Vellvm.Syntax.LLVMAst.ibinop.Sub false false) i64 c0 (EXP_Ident (ID_Local miId)))), m)
/-- `%z = getelementptr i8, ptr %m, i64 %n`. -/
abbrev gepZn (m : List (metadata dtyp)) : VInstrT :=
  ((IId zId, INSTR_Op (OP_GetElementPtr gep_no_flags (DTYPE_Base (DTYPE_I 8)) (ptrT, EXP_Ident (ID_Local mId))
    [(i64, EXP_Ident (ID_Local nId))])), m)

set_option maxRecDepth 10000 in
theorem zw_code : ∃ m1 mS mP mN mG mF c, zwB0.blk_code =
    mallocI8 mId m1 :: storeM7 mS :: p2i miId mId mP :: subN mN :: gepZn mG :: freeI 1 zId mF :: c ∧
    metadata_range m1 = none := by
  refine ⟨_, _, _, _, _, _, _, rfl, ?_⟩ <;> with_unfolding_all rfl

/-- **`LogClosedAtExamples.entry_abE_at` plus the key bound**: at any entry `e` of a program whose
`@main` takes no arguments, Vellvm's keys are in `(0, lowBound + 13)` (`reach6_main0_entry`'s
`KeysBelow`, per entry). -/
theorem entry_kb_at (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (hM : Equiv.Ops.MemInvInitF4.ModF4 (lower p) m) (hba : mcfg_block_addresses (lower p) = [])
    (hni : ∀ d ∈ (lower p).m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false)
    (hal : ∀ g ∈ (lower p).m_globals, g.g_alias = false)
    (hv : ∀ g ∈ (lower p).m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false)
    (hnd : ((lower p).m_definitions.map (fun d => dc_name (df_prototype d))).Nodup)
    (hmain : df ∈ (lower p).m_definitions) (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    (hargs : df_args df = [])
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    {e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos} (he : Entry6 p e) :
    Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV e.2.2.2.2.st.1)
      (Equiv.Ops.MemInvInitF4.lowBound (lower p) + 13) := by
  obtain ⟨-, -, s0', -, -, -, -, -, hV, -, -, -, -, -, -, -, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [p] []) (lower p) df rfl hba
      hM.nodup hni hal hv Equiv.Ops.GInitF4.iniOf
      (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok) hmain hn
  obtain ⟨-, hm, -, -, -, hpin⟩ := he
  have hs0 : s0' = e.2.2.2.1 := Equiv.Whole.GlueF4.vpre_det hV hpin.1
  subst hs0
  obtain ⟨df', b0', bs, vs, σ1, σ2, va, hd', hn', -, hb', hc, ha, hs, hx⟩ := hm
  rw [hx]
  have hdd : df' = df := Equiv.Whole.RunHypF3.nodup_map_inj hnd hd' hmain (hn'.trans hn.symm)
  subst hdd
  rw [hpin.2.2.2, hargs] at hc
  cases hc
  exact keysBelow_va (by unfold Equiv.Ops.MemInvInitF4.lowBound; omega) _
    (Equiv.Ops.MemInvInitF4.keysBelow_of_vpre hM hba hV) ha hs

theorem lit7_64 (l : Vellvm.Semantics.Handlers.local_env) :
    atomVal l (some i64) c7 = some (DVALUE_Base (DVALUE_I 64 (Integers.repr 64 7))) := rfl
theorem lit0_64 (l : Vellvm.Semantics.Handlers.local_env) :
    atomVal l (some i64) c0 = some (DVALUE_Base (DVALUE_I 64 (Integers.repr 64 0))) := rfl

/-- **`%mi = ptrtoint ptr %m to i64`**, with the value: the address mod `2^64`. -/
theorem p2i_val_step (F : FTab) (dst x : raw_id) (md : List (metadata dtyp)) (va : Option _)
    (s : FusedS) (a : Vellvm.Semantics.Interfaces.Pointer.ptr)
    (hx : Maps.lookup x (locals s) = some (DVALUE_Base (DVALUE_Pointer a))) :
    ∃ i, (dvalue_base_int_unsigned (DVALUE_I 64 i)).toInt = a.1.toInt % 2^64 ∧
      RunsTo F (denote_instr (p2i dst x md) va) s ()
        (withLocals s (Maps.add dst (DVALUE_Base (DVALUE_I 64 i)) (locals s))) := by
  obtain ⟨i, hi, hv⟩ := ptrtoint_mem s.1 a
  refine ⟨i, hv, ?_⟩
  intro T O r _ k
  rw [denote_instr_op, bind_bind, denote_exp'_convImpure, bind_bind]
  refine (VRun_atom r _ (EXP_Ident (ID_Local x)) _ s _ hx).trans ?_
  refine (Run_vis_mem r _ _ s _ _ hi).trans ?_
  rw [lwrite_eq, bind_vis, bind_vis]
  refine (r.write _ _ _ (s.1, s.2)).trans (.of_eq ?_)
  simp only [bind_ret_l]

open Equiv.Bridge.Int (toBV ofBV) in
/-- **`%n = sub i64 0, %mi`** as an operation: `0 - %mi` on bit vectors. -/
theorem subN_op (l : Vellvm.Semantics.Handlers.local_env) (i : Integers.bit_int 64)
    (hl : Maps.lookup miId l = some (DVALUE_Base (DVALUE_I 64 i))) :
    opVal l (OP_IBinop (Vellvm.Syntax.LLVMAst.ibinop.Sub false false) i64 c0 (EXP_Ident (ID_Local miId))) =
      some (raise_ret (DVALUE_Base (DVALUE_I 64 (ofBV 64 (toBV 64 (Integers.repr 64 0) - toBV 64 i))))) := by
  have hE := Equiv.Ops.eval_int_op_arith .sub false false 64 (Integers.repr 64 0) i
  have hb : (Equiv.Ops.ArithOp.sub.lop.evalBits (Equiv.Ops.arithFlags false false)
      (toBV 64 (Integers.repr 64 0)) (toBV 64 i)) = .val (toBV 64 (Integers.repr 64 0) - toBV 64 i) := rfl
  rw [hb] at hE
  change eval_int_op (Vellvm.Syntax.LLVMAst.ibinop.Sub false false) _ _ = _ at hE
  simp only [opVal, atomVal, hl]
  show some (eval_iop (Vellvm.Syntax.LLVMAst.ibinop.Sub false false) i64
    (DVALUE_Base (DVALUE_I 64 (Integers.repr 64 0))) (DVALUE_Base (DVALUE_I 64 i))) = _
  simp only [Vellvm.Semantics.DynamicValues.eval_iop, Vellvm.Semantics.DynamicValues.eval_iop_integer_base]
  split
  · rw [hE]; rfl
  · rename_i hne _; exact absurd rfl hne

theorem alloc_i8 : (Z.of_N (Vellvm.Semantics.Interfaces.Sizeof.alloc_size_dtyp (DTYPE_Base (DTYPE_I 8)))).toInt = 1 := by
  decide +kernel

open Vellvm.Semantics.Operations.Gep (gep_steps) in
/-- `gep i8, ptr a, i64 j`: the address plus `signed j`, the provenance kept. -/
theorem gep_i8_64 (a : Z) (pr : _) (j : Integers.bit_int 64) : ∃ a',
    Vellvm.Semantics.Operations.Gep.eval_gep gep_no_flags (DTYPE_Base (DTYPE_I 8)) (DVALUE_Base (DVALUE_Pointer (a, pr)))
      [DVALUE_Base (DVALUE_I 64 j)] = raise_ret (DVALUE_Base (DVALUE_Pointer (a', pr))) ∧
      a'.toInt = a.toInt + (Integers.signed 64 j).toInt := by
  rw [Equiv.Ops.eval_gep_noflags, Equiv.Sim.gep_steps_64, Equiv.Sim.gep_steps_h_nil]
  refine ⟨_, rfl, ?_⟩
  show (a + _).toInt = _
  rw [Z.toInt_add', Equiv.Ops.gep_offset_toInt]
  simp [Equiv.Ops.vsum, alloc_i8]; rfl

/-- **`%z = getelementptr i8, ptr %m, i64 %n`**: `%m`'s address plus `signed %n`, `%m`'s provenance. -/
theorem gepZn_step (F : FTab) (md : List (metadata dtyp)) (va : Option _) (s : FusedS)
    (a : Z) (pr : _) (j : Integers.bit_int 64)
    (hm : Maps.lookup mId (locals s) = some (DVALUE_Base (DVALUE_Pointer (a, pr))))
    (hn : Maps.lookup nId (locals s) = some (DVALUE_Base (DVALUE_I 64 j))) :
    ∃ a', a'.toInt = a.toInt + (Integers.signed 64 j).toInt ∧
      RunsTo F (denote_instr (gepZn md) va) s ()
        (withLocals s (Maps.add zId (DVALUE_Base (DVALUE_Pointer (a', pr))) (locals s))) := by
  obtain ⟨a', hg, ha'⟩ := gep_i8_64 a pr j
  refine ⟨a', ha', ?_⟩
  intro T O r _ k
  rw [denote_instr_op, bind_bind, RunHypF3Reach.denote_exp'_gep, bind_bind]
  refine (VRun_atom r (some ptrT) (EXP_Ident (ID_Local mId)) _ s _ hm).trans ?_
  simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l]
  refine (VRun_atom r (some i64) (EXP_Ident (ID_Local nId)) _ s _ hn).trans ?_
  rw [hg, VRun_EOU_ret, lwrite_eq, bind_vis]
  refine (r.write _ _ _ s).trans (.of_eq ?_)
  simp only [bind_ret_l]

open Equiv.Bridge.Int (toBV ofBV) in
/-- `signed (0 - i)` is `-unsigned i` when `0 < unsigned i < 2^63`. -/
theorem signed_neg (i : Integers.bit_int 64) (h0 : 0 < (Integers.unsigned 64 i).toInt)
    (h1 : (Integers.unsigned 64 i).toInt < 2^63) :
    (Integers.signed 64 (ofBV 64 (toBV 64 (Integers.repr 64 0) - toBV 64 i))).toInt =
      -(Integers.unsigned 64 i).toInt := by
  rw [Equiv.Bridge.Int.signed_toInt, Equiv.Bridge.Int.toBV_ofBV, Equiv.Bridge.Int.toBV_repr]
  have hu := Equiv.Bridge.Int.unsigned_toInt 64 i
  generalize toBV 64 i = b at hu
  generalize (Integers.unsigned 64 i).toInt = u at h0 h1 hu
  subst hu
  have h64 : (64 : positive).toNat = 64 := rfl
  revert b; rw [h64]; intro b h0 h1
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub]
  simp
  omega

theorem logG_zw (x : VPos) (aid : N) : GlueF4.logG (lower zwP) x aid = x.log aid := by
  have hgl : (lower zwP).m_globals = [] := by rw [lower_zw]; exact zw_facts.2.1
  simp [GlueF4.logG, GlueF4.globalLogE, hgl]

theorem lowBound_zw : Equiv.Ops.MemInvInitF4.lowBound (lower zwP) < 2 ^ 20 := by
  rw [lower_zw]; decide +kernel

/-- The entry facts of `zw_gep_malloc.ll` at any entry `e`: the code, `AidBound`, empty log and
locals, and Vellvm's next 8-aligned key in `(0, 2^63)`. -/
theorem zw_entry {e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos} (he : Entry6 zwP e) :
    ∃ m1 mS mP mN mG mF c, e.2.2.2.2.top.code =
      mallocI8 mId m1 :: storeM7 mS :: p2i miId mId mP :: subN mN :: gepZn mG :: freeI 1 zId mF :: c ∧
    metadata_range m1 = none ∧ Equiv.Ops.MainEntryF4.AidBound e.2.2.2.2.st.1 ∧
    (∀ aid, e.2.2.2.2.log aid = none) ∧ (∀ y, Maps.lookup y (locals e.2.2.2.2.st) = none) ∧
    0 < (nk8 e.2.2.2.2.st).toInt ∧ (nk8 e.2.2.2.2.st).toInt < 2 ^ 63 := by
  obtain ⟨hdf, hgl, hfind, hargs⟩ := zw_facts
  obtain ⟨m1, mS, mP, mN, mG, mF, c, hcode, hm1⟩ := zw_code
  have hba : mcfg_block_addresses (lower zwP) = [] := by rw [lower_zw]; decide +kernel
  have hni : ∀ d ∈ (lower zwP).m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false := by
    rw [lower_zw]; decide +kernel
  have hal : ∀ g ∈ (lower zwP).m_globals, g.g_alias = false := by rw [lower_zw, hgl]; decide
  have hv : ∀ g ∈ (lower zwP).m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false := by
    rw [lower_zw, hgl]; decide
  have hmain : zwDf ∈ (lower zwP).m_definitions := by rw [lower_zw, hdf]; exact List.mem_singleton_self _
  have hn : dc_name (df_prototype zwDf) = Name (string.ofString "main") := by
    rw [Equiv.Sim.VMainF1.main_str]; unfold zwDf zwV; rfl
  obtain ⟨hx, hAB, hlog, hloc⟩ := LogClosedAtExamples.entry_abE_at zwP zwM zwDf zwB0 modF4_zw hba hni hal hv
    (F6.nodup_of_inF6 inF6_zw) hmain hn hargs hfind he
  have hK := entry_kb_at zwP zwM zwDf zwB0 modF4_zw hba hni hal hv (F6.nodup_of_inF6 inF6_zw) hmain hn
    hargs hfind he
  have hb := Equiv.Ops.MemInvInitF4.nextKey_le (by omega) hK 8
  have hlb := lowBound_zw
  refine ⟨m1, mS, mP, mN, mG, mF, c, by rw [hx, hcode], hm1, hAB, hlog, hloc, hb.1, ?_⟩
  have h8 : (8 : N).toNat = 8 := rfl
  have := hb.2
  rw [h8] at this
  show (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment (Equiv.Ops.memV e.2.2.2.2.st.1) 8).toInt < _
  omega

theorem mId_ne : mId ≠ miId ∧ mId ≠ nId ∧ miId ≠ nId ∧ mId ≠ zId ∧ nId ≠ zId ∧ miId ≠ zId := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 100000 in
/-- **The reached zero-address `free`, per entry** (instance): from any entry `e` of
`zw_gep_malloc.ll`, Vellvm's run reaches `call void @free(ptr %z)` at table `e.1`, where `%z`
holds `(a', some [aid])` with `a' = 0` and `aid` the `malloc(8)` block's id, and `LogClosedAt`
holds. The block is in `relocR zwP e.1` iff its Vellvm base is `8 mod 16`. -/
theorem zw_free0_reached_at {e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos}
    (he : Entry6 zwP e) : ∃ (x : VPos) (a' : Z) (aid : N), Reach6 zwP e.1 x ∧
      AALogClosed.LogClosedAt (lower zwP) x ∧
      GlueF4.headFree x = some (ptrT, EXP_Ident (ID_Local zId)) ∧
      Maps.lookup zId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a', some [aid]))) ∧
      a'.toInt = 0 ∧ aid = np8 e.2.2.2.2.st ∧ x.log aid = some (mLog (nk8 e.2.2.2.2.st)) ∧
      (Equiv.Whole.RelocTestAA.relocR zwP e.1 aid ↔ (nk8 e.2.2.2.2.st).toInt % 16 = 8) := by
  obtain ⟨m1, mS, mP, mN, mG, mF, c, hxc, hm1, hAB, hlog, hloc, hk0, hk1⟩ := zw_entry he
  obtain ⟨hne1, hne2, hne3, hne4, hne5, hne6⟩ := mId_ne
  have hR0 := LogClosedAtExamples.reach6_of_entry he
  generalize e.1 = F at hR0 ⊢
  generalize e.2.2.2.2 = x0 at hR0 hxc hAB hlog hloc hk0 hk1 ⊢
  have hd : (8:Int) ∣ (nk8 x0.st).toInt := Equiv.Whole.RunHypF3frExamples.nk_dvd8 _
  -- 1. `%m = malloc(8)`
  have st1 := vstep6_malloc8 (lower zwP) F x0 mId m1 hm1 _ hxc
  let x1 := mallocPos x0 mId (storeM7 mS :: p2i miId mId mP :: subN mN :: gepZn mG :: freeI 1 zId mF :: c)
  have hm1l : Maps.lookup mId (locals x1.st) =
      some (DVALUE_Base (DVALUE_Pointer (nk8 x0.st, some [np8 x0.st]))) := lookup_malloc8 _ _
  -- 2. `store i64 7, ptr %m, align 8`
  have hown : ∀ i < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (DTYPE_Base (DTYPE_I 64))).toNat,
      ∃ mb, read_byte_raw_mem (Equiv.Ops.memV x1.st.1) (Z.ofInt ((nk8 x0.st).toInt + i)) =
        some (mb, some (np8 x0.st)) := by
    intro i hi
    rw [F6Mutations.ss_i64] at hi
    exact ⟨_, Equiv.Bridge.read_allocHeap_in _ (np8 x0.st) (nk8 x0.st) bytes8 i (by rw [bytes8_len]; omega)⟩
  have hst := F6Mutations.store_base_eq (DTYPE_I 64) (DVALUE_I 64 (Integers.repr 64 7)) x1.st.1
    (nk8 x0.st) (np8 x0.st) hown
  generalize hσ2 : Equiv.Ops.VState.setMem x1.st.1 (Equiv.Ops.setRange (Equiv.Ops.memV x1.st.1) (np8 x0.st)
    (nk8 x0.st).toInt (F6Mutations.baseBytes (DTYPE_I 64) (DVALUE_I 64 (Integers.repr 64 7)))) = σ2 at hst
  have hr2 : RunsTo F (denote_instr (storeM7 mS) x1.top.va) x1.st () (σ2, x1.st.2) :=
    RunHypF3Reach.store_step F 0 i64 ptrT c7 (EXP_Ident (ID_Local mId)) [al8] mS x1.top.va x1.st
      (DVALUE_Base (DVALUE_I 64 (Integers.repr 64 7))) (nk8 x0.st, some [np8 x0.st]) σ2 (lit7_64 _) hm1l
      (F6Mutations.hal8 _ _ hd) hst
  have st2 := vstep6_instr (q := lower zwP) x1.top _ (p2i miId mId mP :: subN mN :: gepZn mG :: freeI 1 zId mF :: c)
    x1.callers x1.st (σ2, x1.st.2) x1.log x1.log rfl rfl hr2 rfl ⟨rfl, rfl⟩ rfl
  let x2 : VPos := ⟨{ x1.top with code := p2i miId mId mP :: subN mN :: gepZn mG :: freeI 1 zId mF :: c },
    x1.callers, (σ2, x1.st.2), x1.log⟩
  -- 3. `%mi = ptrtoint ptr %m to i64`
  obtain ⟨i, hi, hr3⟩ := p2i_val_step F miId mId mP x2.top.va x2.st (nk8 x0.st, some [np8 x0.st]) hm1l
  let s3 := withLocals x2.st (Maps.add miId (DVALUE_Base (DVALUE_I 64 i)) (locals x2.st))
  have st3 := vstep6_instr (q := lower zwP) x2.top _ (subN mN :: gepZn mG :: freeI 1 zId mF :: c)
    x2.callers x2.st s3 x2.log x2.log rfl rfl hr3 rfl ⟨rfl, rfl⟩ rfl
  let x3 : VPos := ⟨{ x2.top with code := subN mN :: gepZn mG :: freeI 1 zId mF :: c }, x2.callers, s3, x2.log⟩
  -- 4. `%n = sub i64 0, %mi`
  have hmi3 : Maps.lookup miId (locals x3.st) = some (DVALUE_Base (DVALUE_I 64 i)) :=
    Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  let j := Equiv.Bridge.Int.ofBV 64 (Equiv.Bridge.Int.toBV 64 (Integers.repr 64 0) - Equiv.Bridge.Int.toBV 64 i)
  let s4 := withLocals x3.st (Maps.add nId (DVALUE_Base (DVALUE_I 64 j)) (locals x3.st))
  have hr4 : RunsTo F (denote_instr (subN mN) x3.top.va) x3.st () s4 :=
    fun r _ k => VRun_instr_op r nId _ mN _ k _ _ (subN_op _ i hmi3)
  have st4 := vstep6_instr (q := lower zwP) x3.top _ (gepZn mG :: freeI 1 zId mF :: c)
    x3.callers x3.st s4 x3.log x3.log rfl rfl hr4 rfl ⟨rfl, rfl⟩ rfl
  let x4 : VPos := ⟨{ x3.top with code := gepZn mG :: freeI 1 zId mF :: c }, x3.callers, s4, x3.log⟩
  -- 5. `%z = getelementptr i8, ptr %m, i64 %n`
  have hm4 : Maps.lookup mId (locals x4.st) = some (DVALUE_Base (DVALUE_Pointer (nk8 x0.st, some [np8 x0.st]))) := by
    show Maps.lookup mId (Maps.add nId _ (Maps.add miId _ (locals x1.st))) = _
    rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ (Ne.symm hne2), Equiv.Sim.RMLaw.lookup_add_ne _ _ (Ne.symm hne1), hm1l]
  have hn4 : Maps.lookup nId (locals x4.st) = some (DVALUE_Base (DVALUE_I 64 j)) :=
    Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  obtain ⟨a', ha', hr5⟩ := gepZn_step F mG x4.top.va x4.st (nk8 x0.st) (some [np8 x0.st]) j hm4 hn4
  let s5 := withLocals x4.st (Maps.add zId (DVALUE_Base (DVALUE_Pointer (a', some [np8 x0.st]))) (locals x4.st))
  have st5 := vstep6_instr (q := lower zwP) x4.top _ (freeI 1 zId mF :: c)
    x4.callers x4.st s5 x4.log x4.log rfl rfl hr5 rfl ⟨rfl, rfl⟩ rfl
  let x5 : VPos := ⟨{ x4.top with code := freeI 1 zId mF :: c }, x4.callers, s5, x4.log⟩
  have hR5 : Reach6 zwP F x5 :=
    Reach6.steps hR0 (.step st1 (.step st2 (.step st3 (.step st4 (.step st5 (.refl _))))))
  -- the address: `nk8 - unsigned i = 0`
  have hu : (Integers.unsigned 64 i).toInt = (nk8 x0.st).toInt := by
    have h := hi
    change (Integers.unsigned 64 i).toInt = (nk8 x0.st).toInt % 2 ^ 64 at h
    rw [h]; exact Int.emod_eq_of_lt (by omega) (by omega)
  have ha0 : a'.toInt = 0 := by
    rw [ha', signed_neg i (by omega) (by omega), hu]; omega
  -- the log guard
  have hlog5 : ∀ aid, x5.log aid = if aid = np8 x0.st then some (mLog (nk8 x0.st)) else none := by
    intro aid; show (if _ = _ then _ else _) = _; rw [hlog]
  have hloc5 : ∀ y v, Maps.lookup y (locals x5.st) = some v → ∀ aid ∈ RelF3.dvAids v, aid = np8 x0.st := by
    intro y v hv aid ha
    change Maps.lookup y (Maps.add zId _ (Maps.add nId _ (Maps.add miId _ (Maps.add mId _ (locals x0.st))))) = _ at hv
    simp only [Equiv.Sim.RMLaw.lookup_add, hloc] at hv
    repeat' (split at hv)
    all_goals first
      | (cases hv; simp [RelF3.dvAids, Equiv.Bridge.VPtr.aid?] at ha <;> exact ha)
      | cases hv
  have hLC : AALogClosed.LogClosedAt (lower zwP) x5 := by
    refine AALogClosed.logClosedAt_of_pair (ex := none) rfl (fun _ h => by cases h) ⟨?_, ?_⟩
    · intro y v hv _ aid ha
      rw [logG_zw, hloc5 y v hv aid ha, hlog5]; simp
    · intro a mb aid0 hr hl aid ha
      rw [logG_zw, hlog5] at hl
      change read_byte_raw_mem (Equiv.Ops.memV σ2) a = _ at hr
      rw [← hσ2] at hr
      change read_byte_raw_mem (Equiv.Ops.setRange _ _ _ _) a = _ at hr
      rw [Equiv.Ops.find_setRange] at hr
      split at hr
      · injection hr with hr
        injection hr with hmb _
        subst hmb
        simp [F6Mutations.baseBytes, Equiv.Ops.baseGen, Vellvm.Semantics.MemoryBytes.memory_byte_of_dvalue_bv,
          GlueF4.mbAids] at ha
      · rcases LogClosedAtExamples.read_malloc8 x0.st mId a mb (some aid0) hr with ⟨-, hm⟩ | hr0
        · rw [hm] at ha; cases ha
        · exfalso
          have hb := hAB a mb aid0 hr0
          have hnp : x0.st.1.state_provenance.toNat < (np8 x0.st).toNat :=
            Equiv.Ops.next_provenance_toNat_gt _
          by_cases h0 : aid0 = np8 x0.st
          · subst h0; omega
          · simp [h0] at hl
  -- the `relocR` link at the `malloc` head
  have hT := Equiv.Whole.RelocTestAA.relocTest_relocR inF6_zw (F := F) x0 hR0
    (Equiv.Whole.RelocTestAA.Examples.headMalloc_mallocI8 hxc)
  exact ⟨x5, a', np8 x0.st, hR5, hLC, headFree_freeI x5 1 zId mF c rfl,
    Equiv.Sim.RMLaw.lookup_add_eq _ _ _, ha0, rfl, by rw [hlog5]; simp, hT⟩

/-- `zw_gep_malloc.ll`'s run has an entry. -/
theorem zw_entry_ex : ∃ e, Entry6 zwP e := by
  obtain ⟨hdf, hgl, hfind, hargs⟩ := zw_facts
  obtain ⟨F, x, hR, -⟩ := reach6_main0_entry zwP zwM zwDf zwB0 modF4_zw
    (by rw [lower_zw]; decide +kernel) (by rw [lower_zw]; decide +kernel)
    (by rw [lower_zw, hgl]; decide) (by rw [lower_zw, hgl]; decide)
    (by rw [lower_zw, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold zwDf zwV; rfl) hargs hfind
  obtain ⟨e, he, -⟩ := RelocTestAA.FreshExamples.entry_of_reach6' hR
  exact ⟨e, he⟩

/-- **(a) Instance at `F0`**: `zw_free0_reached_at` at the chosen entry, whose table is
`F6EntryF0.F0 zwP`. A reached `free` head at the glue's table, with `LogClosedAt`, whose operand
`%z` is `(a', some [aid])` at address `0`; `aid` is the `malloc(8)` block, logged at `base`, and
`aid ∈ relocR zwP (F0 zwP)` iff `base` is `8 mod 16`. All of `FreeZeroOk`'s premises but `¬ Bx x`
hold here, and the guard is satisfiable. -/
theorem zw_free0_reached_F0 : ∃ (x : VPos) (a' : Z) (aid : N) (base : Z),
    Reach6 zwP (F6EntryF0.F0 zwP) x ∧ AALogClosed.LogClosedAt (lower zwP) x ∧
    GlueF4.headFree x = some (ptrT, EXP_Ident (ID_Local zId)) ∧
    Maps.lookup zId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a', some [aid]))) ∧
    a'.toInt = 0 ∧ x.log aid = some (mLog base) ∧
    (RelocTestAA.relocR zwP (F6EntryF0.F0 zwP) aid ↔ base.toInt % 16 = 8) := by
  obtain ⟨he, hF⟩ := F6EntryF0.F0_spec zw_entry_ex
  rw [← hF]
  obtain ⟨x, a', aid, hR, hLC, hhf, hz, ha0, -, hl, hT⟩ := zw_free0_reached_at he
  exact ⟨x, a', aid, _, hR, hLC, hhf, hz, ha0, hl, hT⟩

/-- **(b) `hZR_F0_bad` applied at the reached head** (`AALinksF0Free`): under `RunHypF6AA zwP`, at
the zero-address `free` of `zw_free0_reached_F0`, if `Bad6AA` does not excuse the head, then the
freed block is not in `relocR zwP (F0 zwP)`, so its Vellvm base is not `8 mod 16`. -/
theorem zw_free0_hZR_F0 (hr : F6FullAA.RunHypF6AA zwP) : ∃ (x : VPos) (a' : Z) (aid : N) (base : Z),
    Reach6 zwP (F6EntryF0.F0 zwP) x ∧ AALogClosed.LogClosedAt (lower zwP) x ∧
    GlueF4.headFree x = some (ptrT, EXP_Ident (ID_Local zId)) ∧
    Maps.lookup zId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a', some [aid]))) ∧
    a'.toInt = 0 ∧ x.log aid = some (mLog base) ∧
    (¬ AAStmtProvisional.Bad6AA (lower zwP) (F6EntryF0.F0 zwP) x →
      ¬ RelocTestAA.relocR zwP (F6EntryF0.F0 zwP) aid ∧ base.toInt % 16 ≠ 8) := by
  obtain ⟨x, a', aid, base, hR, hLC, hhf, hz, ha0, hl, hT⟩ := zw_free0_reached_F0
  refine ⟨x, a', aid, base, hR, hLC, hhf, hz, ha0, hl, fun hB => ?_⟩
  have hn := AALinksF0Free.hZR_F0_bad inF6_zw hr x ptrT zId a' aid hR hLC hB hhf hz ha0
  exact ⟨hn, fun h8 => hn (hT.2 h8)⟩

/-- **Reached mutation of hZR at `zw_gep_malloc.ll`**: at the reached zero-address `free`
of `zw_free0_reached_F0`, which frees `%z = (a', some [aid])` with `aid` logged at `base`
(`x.log aid = some (mLog base)`), `FreeZeroOk` fails at `R := fun _ => True` unconditionally, and at
`R := relocR zwP (F0 zwP)` whenever that `base` is `8 mod 16` (for any `Bx` not excusing the head).
`base` is the freed block's logged base, bound to the head through `aid`, so the second conjunct
is about this head's block. This is `AALinksF0FreeMut.not_freeZeroOk_of_head` /
`not_freeZeroOk_true_of_head` applied at a reached head, written here as the direct
application of `FreeZeroOk`. -/
theorem zw_free0_not_freeZeroOk : ∃ (x : VPos) (a' : Z) (aid : N) (base : Z),
    Reach6 zwP (F6EntryF0.F0 zwP) x ∧
    GlueF4.headFree x = some (ptrT, EXP_Ident (ID_Local zId)) ∧
    Maps.lookup zId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a', some [aid]))) ∧
    a'.toInt = 0 ∧ x.log aid = some (mLog base) ∧
    (∀ Bx : VPos → Prop, ¬ Bx x →
      ¬ FreeSiteF6.FreeZeroOk zwP (F6EntryF0.F0 zwP) (fun _ => True) Bx) ∧
    (base.toInt % 16 = 8 → ∀ Bx : VPos → Prop, ¬ Bx x →
      ¬ FreeSiteF6.FreeZeroOk zwP (F6EntryF0.F0 zwP) (RelocTestAA.relocR zwP (F6EntryF0.F0 zwP)) Bx) := by
  obtain ⟨x, a', aid, base, hR, hLC, hhf, hz, ha0, hl, hT⟩ := zw_free0_reached_F0
  exact ⟨x, a', aid, base, hR, hhf, hz, ha0, hl,
    fun Bx hB h => h x ptrT zId a' aid hR hLC hB hhf hz ha0 trivial,
    fun h8 Bx hB h => h x ptrT zId a' aid hR hLC hB hhf hz ha0 (hT.2 h8)⟩

end Equiv.Whole.AALinksF0FreeReached
