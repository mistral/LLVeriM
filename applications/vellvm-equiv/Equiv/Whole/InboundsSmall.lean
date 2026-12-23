import Equiv.Whole.InboundsReach
import Equiv.Whole.RunHypF3Ctl
import Equiv.Whole.RunHypF4frUninit

/-!
# `gep_in_inbounds.ll`: `InboundsInObject4` holds, the positive half of G3's rule-6 pair
(Reach4 audit: instance + mutation)

`docs/hypotheses/ubfree/gep_in_inbounds.ll` is `gep_oob_inbounds.ll` with the index `5` replaced by
`1`: `%p = alloca [2 x i32], align 4; %q = getelementptr inbounds i32, ptr %p, i64 1; ret i32 0`.
Vellvm's `vellvm -i` gives `i32 0`. It is in F4 (`inF4_gin`, kernel).

`inboundsInObject4_gin : UBFreeF4.InboundsInObject4 ginP`: the `Reach4` positions of its run are
@main's entry (the `alloca` head, no `gep`), the `gep` position and the empty-code position before
`ret`, which has no further step. The `alloca` step is inverted as an instruction step
(`vstep4_inv_ret`), so the `gep` position's state and log are the `alloca`'s. There `%p` is
`(addr, some [aid])` and the log has `aid ↦ (addr, 8, 4)`.
- `BadInboundsLog` fails: the base offset is `0` and the one step is `4` bytes, inside `[0, 8]`
  (`gep_in`, kernel).
- `BadInboundsNull` fails: `%p`'s provenance is `some [aid]`, not `some []`.

The module has no globals, so `withLogG` is the identity (`RunHypF4frUninit.withLogG_nil`). The
mutation is `InboundsReach.not_inboundsInObject4_gep`, on `gep_oob_inbounds.ll`, which differs only
in the index (`5`: 20 bytes out of the 8-byte object). Standard axioms only.
-/

namespace Equiv.Whole.InboundsSmall
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs
open Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU Equiv.Sim
open Vellvm.Semantics.Handlers.Memory (memM_interp next_key_with_alignment)
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3
open Equiv.Whole.GlueF4 (withLogG Reach4)
open Equiv.Whole.RunHypF3Reach (alloca_step alloca_al)
open Equiv.Whole.InboundsReach (i32 i64 ptrT arrT pId qId al4 allocaI ss_arr)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false
set_option linter.unusedSimpArgs false

@[local simp] theorem t2d_I (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Function (env) (r ps va) :
    typ_to_dtyp env (TYPE_Function r ps va) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Pointer (env) (a) :
    typ_to_dtyp env (TYPE_Pointer a) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Array (env) (sz t) :
    typ_to_dtyp env (TYPE_Array sz t) = DTYPE_Array false sz (typ_to_dtyp env t) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]

def ginP : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/ubfree/gep_in_inbounds.v.ast"
def ginV : VProg := vellvm_prog% "docs/hypotheses/ubfree/gep_in_inbounds.v.ast"

/-- **gep_in_inbounds.ll is in F4**, by the kernel. -/
theorem inF4_gin : Equiv.Fragment.InF4 ginP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_gin : lower ginP = ginV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [ginP, ginV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, ft_exp.ftexp]

abbrev one : exp dtyp := EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D1 Decimal.Nil)))
/-- `%q = getelementptr inbounds i32, ptr %p, i64 1`. -/
abbrev gepI : instr_id × instr dtyp :=
  (IId qId, INSTR_Op (OP_GetElementPtr (mk_gep_flags true false false) i32
    (ptrT, EXP_Ident (ID_Local pId)) [(i64, one)]))

def ginDf : definition dtyp (cfg dtyp) := ginV.m_definitions[0]!
def ginB0 : block dtyp := (blks (df_instrs ginDf))[0]!
set_option maxRecDepth 10000 in
theorem gin_defs : (lower ginP).m_definitions = [ginDf] := by rw [lower_gin]; unfold ginDf ginV; rfl
set_option maxRecDepth 10000 in
theorem gin_globs : (lower ginP).m_globals = [] := by rw [lower_gin]; decide +kernel
set_option maxRecDepth 10000 in
theorem gin_find : RM.find (init (df_instrs ginDf)) (ocfg_map (blks (df_instrs ginDf))) = some ginB0 := by
  unfold ginB0 ginDf ginV; rfl
set_option maxRecDepth 10000 in
theorem gin_code : ∃ mdA mdG iid dt op mt,
    blk_code ginB0 = [(allocaI, mdA), (gepI, mdG)] ∧ blk_term ginB0 = ((iid, TERM_Ret (dt, op)), mt) :=
  ⟨_, _, _, _, _, _, by unfold ginB0 ginDf ginV; rfl, by unfold ginB0 ginDf ginV; rfl⟩

/-! ## `i64 1` and its `gep_steps` -/

def dv1 : dvalue :=
  match Vellvm.Semantics.Denotation.denote_int_syntax_as_int i64
      (Number.IntDecimal (Decimal.Pos (Decimal.D1 Decimal.Nil))) with
  | raise_ret v => v
  | _ => DVALUE_Base DVALUE_Poison

def isRet1 : EOU dvalue → Bool
  | raise_ret _ => true
  | _ => false

theorem one_ret : isRet1 (Vellvm.Semantics.Denotation.denote_int_syntax_as_int i64
    (Number.IntDecimal (Decimal.Pos (Decimal.D1 Decimal.Nil)))) = true := by
  decide +kernel

theorem atom_one (l : _) : atomVal l (some i64) one = some dv1 := by
  have h := one_ret
  show (match Vellvm.Semantics.Denotation.denote_int_syntax_as_int i64
      (Number.IntDecimal (Decimal.Pos (Decimal.D1 Decimal.Nil))) with
      | raise_ret v => some v
      | _ => none) = some dv1
  unfold dv1
  revert h
  generalize Vellvm.Semantics.Denotation.denote_int_syntax_as_int i64 _ = r
  cases r <;> simp [isRet1]

/-- LLVM2Lean's object check holds: 4 bytes from offset 0 stay inside the 8-byte object, for every
`steps` Vellvm's `gep_steps` gives. -/
theorem gep_in (steps : List (Z × Z))
    (h : Vellvm.Semantics.Operations.Gep.gep_steps i32 [dv1] = raise_ret (some steps)) :
    gepInObject false ([dv1].all fun w => Vellvm.Semantics.Operations.Gep.gep_index w == some 0)
      0 8 steps = true := by
  have e : steps = RunHypF3Examples.stepsOf (Vellvm.Semantics.Operations.Gep.gep_steps i32 [dv1]) := by
    rw [h]; rfl
  subst e
  decide +kernel

/-! ## Step inversion for `VStep4` -/

/-- **A `VStep4` from a non-call head that Vellvm's runner runs to `Ret` is an instruction step**
(copy of `FnF4Examples.FnCallRH.vstep4_inv_ret`): the `intr` library step needs a call head
(`libIntr?`), and the `io` step would make the same runner emit a `Call` event. -/
theorem vstep4_inv_ret {q : mcfg dtyp} {F : FTab} {fr : VFrm} {i : VInstrT} {c : code dtyp}
    {cs : List VCaller} {s : FusedS} {log : N → Option LogE} {y : VPos}
    (hc : fr.code = i :: c) (hnc : isCall i = false)
    (hret : ∃ s1, TauTo (VRun (mcfg_ctx F) (denote_instr i fr.va) s) (Ret (s1, ())))
    (h : GlueF4.VStep4 q F ⟨fr, cs, s, log⟩ y) :
    ∃ s' log', y = ⟨{ fr with code := c }, cs, s', log'⟩ ∧ RunsTo F (denote_instr i fr.va) s () s' ∧
      logAfter F i s s' log log' := by
  rcases h with ⟨⟨hv, -⟩ | ⟨hl, -⟩, -⟩
  · exact RunHypF3Ctl.vstep_instr_inv hc hnc hv
  · cases hl with
    | intr _ i' c' _ _ _ _ _ _ hc' hn =>
      rw [hc] at hc'; cases hc'
      exfalso; unfold isCall at hnc; unfold GlueF4.libIntr? at hn
      split at hn
      · rename_i h; rw [h] at hnc; cases hnc
      · cases hn
    | io _ i' c' _ _ s1 _ _ dt cc fv args kV ld bs hc' hr =>
      rw [hc] at hc'; cases hc'
      obtain ⟨s2, h2⟩ := hret
      obtain ⟨h1, k', h3, -⟩ := hr (VRunner (mcfg_ctx F) Unit) rfl
        (Equiv.Sim.VInstr.libCallLaw_VRunner _ _) Ret
      have hv := h1.trans h3
      simp only [bind_ret_r, VRunner] at hv
      exact (Equiv.Whole.GlueExamples.TauTo_ret_vis h2 hv).elim

/-- A `VStep4` from a non-call head drops it, whatever state it leaves. -/
theorem vstep4_drop {q : mcfg dtyp} {F : FTab} {fr : VFrm} {i : VInstrT} {c : code dtyp}
    {cs : List VCaller} {s : FusedS} {log : N → Option LogE} {y : VPos}
    (hc : fr.code = i :: c) (hnc : isCall i = false) (h : GlueF4.VStep4 q F ⟨fr, cs, s, log⟩ y) :
    ∃ s' log', y = ⟨{ fr with code := c }, cs, s', log'⟩ := by
  rcases h with ⟨⟨hv, -⟩ | ⟨hl, -⟩, -⟩
  · obtain ⟨s', log', rfl, -⟩ := RunHypF3Ctl.vstep_instr_inv hc hnc hv
    exact ⟨s', log', rfl⟩
  · cases hl with
    | intr _ _ _ _ _ s' _ log' _ hc' =>
      rw [hc] at hc'; cases hc'; exact ⟨s', log', rfl⟩
    | io _ _ _ _ _ _ s' _ _ _ _ _ _ _ _ hc' =>
      rw [hc] at hc'; cases hc'; exact ⟨s', _, rfl⟩

/-- No `VStep4` from the end of `@main`'s code when its terminator is a `ret` and there is no
caller. -/
theorem vstep4_ret_nil {q : mcfg dtyp} {F : FTab} {fr : VFrm} {s : FusedS} {log : N → Option LogE}
    {y : VPos} (hc : fr.code = []) (iid : instr_id) (dt : dtyp) (op : exp dtyp) (md : List (metadata dtyp))
    (ht : fr.term = ((iid, TERM_Ret (dt, op)), md)) : ¬ GlueF4.VStep4 q F ⟨fr, [], s, log⟩ y := by
  rintro ⟨⟨h, -⟩ | ⟨hl, -⟩, -⟩
  · exact RunHypF3Ctl.vstep_ret_nil hc iid dt op md ht h
  · cases hl with
    | intr _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'
    | io _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'

/-! ## The instance -/

set_option maxRecDepth 10000 in
/-- **Instance** (rule 6, positive half of G3): `InboundsInObject4` holds on `gep_in_inbounds.ll`,
at every `Reach4` position of its run. With `InboundsReach.not_inboundsInObject4_gep` (the same
program with index `5`) this is the pair. -/
theorem inboundsInObject4_gin : UBFreeF4.InboundsInObject4 ginP := by
  intro F x hR hB
  rw [RunHypF4frUninit.withLogG_nil gin_globs] at hB
  obtain ⟨fv, a, s0, x0, -, hVE, hs, -, -, -, -⟩ := hR
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdf, -, -, hb, -, -, -, rfl⟩ := hVE
  rw [gin_defs] at hdf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdf
  subst df
  rw [gin_find] at hb; cases hb
  obtain ⟨mdA, mdG, iid, dt, op, mt, hcode, hterm⟩ := gin_code
  generalize callStV s0 σ2 bs = s at hs
  -- the `alloca`
  have hAl := alloca_al arrT 4 s.1 rfl
  generalize next_key_with_alignment _ _ = addr at hAl
  generalize Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance = aid at hAl
  generalize Equiv.Bridge.VState.allocStack _ aid addr
    (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes arrT))) = σ1 at hAl
  let pv : dvalue := DVALUE_Base (DVALUE_Pointer (addr, some [aid]))
  let s1 := withLocals (σ1, s.2) (Maps.add pId pv (locals s))
  have hrunA : RunsTo F (denote_instr (allocaI, mdA) (some va)) s () s1 :=
    alloca_step F pId arrT [al4] mdA _ rfl s σ1 pv hAl
  have hlp : Maps.lookup pId (locals s1) = some pv := RMLaw.lookup_add_eq _ _ _
  have hx0c : (entryFrm ginDf ginB0 (some va)).code = (allocaI, mdA) :: [(gepI, mdG)] := hcode
  -- position 0: the `alloca`, no `gep` at the head
  cases hs with
  | refl =>
    obtain ⟨_, _, _, _, _, _, _, _, h'⟩ := badInbounds_head hB
    rw [hx0c] at h'; cases h'
  | step h1 hs =>
  obtain ⟨s1', log1, rfl, hr1, hl1⟩ :=
    vstep4_inv_ret hx0c rfl ⟨_, RunHypF3Reach.RunsTo.vrun hrunA⟩ h1
  cases (RunHypF3Reach.RunsTo.det hr1 hrunA).2
  have hlog1 : log1 aid = some ⟨addr, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp arrT,
      declAlign arrT [al4]⟩ := by
    obtain ⟨n, v, base, aid', hn, hv, hp, rfl⟩ := hl1
    have hn1 : n = 1 := hn
    subst hn1
    rw [hlp] at hv; cases hv; cases hp
    simp
  have hev : EvalTo F (some ptrT) (EXP_Ident (ID_Local pId)) s1 pv :=
    fun r _ k => VRun_atom r _ _ k _ _ hlp
  have hev1 : EvalTo F (some i64) one s1 dv1 :=
    fun r _ k => VRun_atom r _ _ k _ _ (atom_one _)
  -- position 1: the `gep`, inside `%p`'s object
  cases hs with
  | refl =>
    rcases hB with ⟨id, fl, t, du, e, idxs, md, c, v, ws, a', aid', le, steps, hh, -, he, hp, hle, hlen, hws,
        hst, hin⟩ | ⟨id, fl, t, du, e, idxs, md, c, a', ws, steps, hh, -, he, -⟩
    · injection hh with hh1 hh2; cases hh1; cases hh2
      cases RunHypF3Reach.EvalTo.det hev he
      cases hp
      change log1 aid = some le at hle
      rw [hlog1] at hle; cases hle
      obtain ⟨w, rfl⟩ : ∃ w, ws = [w] := by
        match ws, hlen with
        | [w], _ => exact ⟨w, rfl⟩
      cases RunHypF3Reach.EvalTo.det hev1 (hws (i64, one) w (by simp))
      have := gep_in steps hst
      simp only [Int.sub_self] at hin
      rw [ss_arr] at hin
      rw [hin] at this; cases this
    · injection hh with hh1 hh2; cases hh1; cases hh2
      have hd := RunHypF3Reach.EvalTo.det hev he
      simp [pv, Equiv.Ops.vptr] at hd
      injection hd with h1 h2; injection h2 with h3; cases h3
  | step h2 hs =>
  obtain ⟨s2, log2, rfl⟩ := vstep4_drop rfl rfl h2
  -- position 2: the `ret`; no further step
  cases hs with
  | refl =>
    obtain ⟨_, _, _, _, _, _, _, _, h'⟩ := badInbounds_head hB
    cases h'
  | step h3 _ => exact absurd h3 (vstep4_ret_nil rfl _ _ _ _ hterm)

end Equiv.Whole.InboundsSmall
