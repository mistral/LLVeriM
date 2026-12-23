import Equiv.Whole.RunHypF3Reach
/-!
# The allocating positive control of `RunHypF3`

`data/runhyp/D-0009-align4.ll` is `differences/D-0009.ll` with the `load` at `align 4`:

```
define i32 @main(i32 %argc, ptr %argv) {
  %p = alloca i32, align 4
  store i32 5, ptr %p, align 4
  %v = load i32, ptr %p, align 4
  ret i32 %v
}
```

`runHypF3_d9a4` proves `GlueF3.RunHypF3` on it in full: `AccessInRange`, `InboundsInObject`,
`AlignedRun` and `MemBound`, at every position `Reach` admits. The proof inverts `Reach`:
`VMainEntry` at the pinned arguments (`ArgsPin`) passes no vararg, so the varargs block is the
empty struct (`alloca_ok`, `store_ok`) and the body starts in `s0`'s memory; then each `VStep` is
inverted (`vstep_instr_inv`, `vstep_ret_nil`) and the states are fixed by `RunsTo.det`. At the
`alloca`, `EntryPin` bounds the live bytes (`≤ 8 · 3`) and the next address (`≤ 16 · 3 + 4`,
`EntryBound.nextKey_le`), so `AllocOk` holds. The `store` and the `load` access 4 bytes at offset 0
of the 4-byte, 4-aligned block, at an address in `[0, 52]`.

This is the control of `RunHypF3Reach.not_alignedRun_d9`: the two files differ only in the `load`'s
alignment.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel
open Vellvm.Semantics.Handlers.Memory (memM_interp next_key_with_alignment)
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.EOU
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs Vellvm.Syntax.RawIdMaps
open Equiv Equiv.Corr Equiv.Whole
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.RunHypF3Reach
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace Equiv.Whole.RunHypF3Ctl

/-! ## Step inversion -/

/-- **A non-call instruction step is the only step**: its successor runs the instruction. -/
theorem vstep_instr_inv {q : mcfg dtyp} {F : FTab} {fr : VFrm} {i : VInstrT} {c : code dtyp}
    {cs : List VCaller} {s : FusedS} {log : N → Option LogE} {y : VPos}
    (hc : fr.code = i :: c) (hnc : isCall i = false) (h : VStep q F ⟨fr, cs, s, log⟩ y) :
    ∃ s' log', y = ⟨{ fr with code := c }, cs, s', log'⟩ ∧ RunsTo F (denote_instr i fr.va) s () s' ∧
      logAfter F i s s' log log' := by
  cases h with
  | instr _ i' c' _ _ s' _ log' hc' _ hr hl =>
    rw [hc] at hc'; cases hc'
    exact ⟨s', log', rfl, hr, hl⟩
  | call _ i' c' _ _ _ _ _ _ _ _ _ _ _ hc' hi' =>
    rw [hc] at hc'; cases hc'; rw [hnc] at hi'; cases hi'
  | jump _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'
  | ret _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'

/-- **No step from the end of `@main`'s code** when its terminator is a `ret` and there is no
caller. -/
theorem vstep_ret_nil {q : mcfg dtyp} {F : FTab} {fr : VFrm} {s : FusedS} {log : N → Option LogE}
    {y : VPos} (hc : fr.code = []) (iid : instr_id) (dt : dtyp) (op : exp dtyp) (md : List (metadata dtyp))
    (ht : fr.term = ((iid, TERM_Ret (dt, op)), md)) : ¬ VStep q F ⟨fr, [], s, log⟩ y := by
  intro h
  cases h with
  | instr _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'
  | call _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'
  | jump _ _ _ _ _ _ _ _ _ hj => rw [ht] at hj; exact ret_term_not_jump _ _ _ _ _ _ _ hj

/-! ## The program -/

@[local simp] theorem t2d_I (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Function (env) (r ps va) :
    typ_to_dtyp env (TYPE_Function r ps va) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Pointer (env) (a) :
    typ_to_dtyp env (TYPE_Pointer a) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]

def d9a4P : Equiv.Fragment.Prog := vellvm_ast% "data/runhyp/D-0009-align4.ll.v.ast"
def d9a4V : VProg := vellvm_prog% "data/runhyp/D-0009-align4.ll.v.ast"

theorem inF3_d9a4 : Equiv.Fragment.InF3 d9a4P := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_d9a4 : lower d9a4P = d9a4V := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [d9a4P, d9a4V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

def aDf : definition dtyp (cfg dtyp) := d9a4V.m_definitions[0]!
def aB0 : block dtyp := (blks (df_instrs aDf))[0]!
set_option maxRecDepth 10000 in
theorem a_defs : d9a4V.m_definitions = [aDf] := by unfold aDf d9a4V; rfl

abbrev vId : raw_id := Name (string% "v")
set_option maxRecDepth 10000 in
theorem a_facts : RM.find (init (df_instrs aDf)) (ocfg_map (blks (df_instrs aDf))) = some aB0 ∧
    (df_args aDf).length = 2 ∧ ∃ mdA mdS mdL mdT,
    blk_code aB0 = [((IId pId, INSTR_Alloca i32 [al4]), mdA),
      ((IVoid 0, INSTR_Store (i32, EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D5)))
        (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local pId)) [al4]), mdS),
      ((IId vId, INSTR_Load i32 (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local pId)) [al4]), mdL)] ∧
    blk_term aB0 = ((IVoid 1, TERM_Ret (i32, EXP_Ident (ID_Local vId))), mdT) :=
  ⟨rfl, rfl, _, _, _, _, rfl, rfl⟩

/-! ## Head-level facts -/

abbrev pE : exp dtyp := EXP_Ident (ID_Local pId)
abbrev c5 : exp dtyp := EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D5))
/-- The log entry of `%p`'s allocation at `addr`. -/
def leP (addr : Z) : LogE :=
  ⟨addr, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32, declAlign i32 [al4]⟩

theorem headAccess_none_of_alloca {x : VPos} {id : raw_id} {t : dtyp} {anns : List (annotation dtyp)}
    {md : List (metadata dtyp)} {c : code dtyp}
    (h : x.top.code = ((IId id, INSTR_Alloca t anns), md) :: c) : headAccess x = none := by
  unfold headAccess; rw [h]

theorem not_badInbounds_of_head {F : FTab} {x : VPos} {i : VInstrT} {c : code dtyp}
    (h : x.top.code = i :: c) (hi : ∀ id fl t du e idxs, i.1 ≠ (IId id, INSTR_Op (OP_GetElementPtr fl t (du, e) idxs))) :
    ¬ BadInbounds F x := by
  intro hb
  obtain ⟨id, fl, t, du, e, idxs, md, c', h'⟩ := badInbounds_head hb
  rw [h] at h'; cases h'; exact hi id fl t du e idxs rfl

theorem not_badBound_of_head {F : FTab} {x : VPos} {i : VInstrT} {c : code dtyp}
    (h : x.top.code = i :: c) (hi : ∀ id t anns, i.1 ≠ (IId id, INSTR_Alloca t anns)) :
    ¬ BadBound F x := by
  rintro ⟨id, t, anns, md, c', n, h', -⟩
  rw [h] at h'; cases h'; exact hi id t anns rfl

theorem not_badAlign_of_none {F : FTab} {x : VPos} (h : headAccess x = none) : ¬ BadAlign F x := by
  rintro ⟨_, _, _, _, _, _, _, _, h', _⟩; rw [h] at h'; cases h'

theorem not_badAccess_of_none {F : FTab} {x : VPos} (h : headAccess x = none) : ¬ BadAccess F x := by
  rintro (⟨_, _, _, _, _, _, _, h', _⟩ | ⟨_, _, _, _, _, _, _, _, h', _⟩) <;> rw [h] at h' <;> cases h'

/-- **The `store`/`load` through `%p`**: 4 bytes at offset 0 of `%p`'s logged 4-byte block, at a
4-aligned address in `[0, 52]`, is neither a bad access nor misaligned. -/
theorem access_ok {F : FTab} {x : VPos} (addr : Z) (aid : N)
    (hA : headAccess x = some (i32, accAlign i32 [al4], DTYPE_Base DTYPE_Pointer, pE))
    (hl : Maps.lookup pId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))))
    (hlog : x.log aid = some (leP addr)) (h0 : 0 ≤ addr.toInt) (h52 : addr.toInt ≤ 52) :
    ¬ BadAccess F x ∧ ¬ BadAlign F x := by
  have hev : EvalTo F (some (DTYPE_Base DTYPE_Pointer)) pE x.st (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) :=
    fun r _ k => VRun_atom r _ _ k _ _ hl
  refine ⟨?_, ?_⟩
  · rintro (⟨t, k, du, e, v, a', aid', hh, he, hp, hn⟩ | ⟨t, k, du, e, v, a', aid', le, hh, he, hp, hle, hn⟩)
    · rw [hA] at hh; cases hh
      cases EvalTo.det hev he
      cases hp
      apply hn; simp only; rw [ss_i32]; omega
    · rw [hA] at hh; cases hh
      cases EvalTo.det hev he
      cases hp
      rw [hlog] at hle; cases hle
      revert hn; simp only [leP, Int.sub_self]; decide +kernel
  · rintro ⟨t, k, du, e, v, a', aid', le, hh, he, hp, hle, hn⟩
    rw [hA] at hh; cases hh
    cases EvalTo.det hev he
    cases hp
    rw [hlog] at hle; cases hle
    apply hn; simp only [leP, Int.sub_self]
    exact ⟨by decide +kernel, Int.dvd_zero _⟩

/-- `AllocOk` for a 4-byte, 4-aligned request with few live bytes and a small address. -/
theorem allocOk_small (live : Nat) (addr : Int) (hl : live ≤ 24) (ha : addr ≤ 52) :
    AllocOk live 4 4 addr := by
  unfold AllocOk BV Equiv.Ops.PlaceOk.B; omega

theorem nk4_nonneg {A : Type} (mem : Vellvm.Utils.IntMaps.IM.t A) :
    0 ≤ (next_key_with_alignment mem 4).toInt := by
  unfold next_key_with_alignment
  split <;> (rw [Equiv.Bridge.Num.Z_of_N_toInt]; omega)

theorem nk4_le {A : Type} (mem : Vellvm.Utils.IntMaps.IM.t A)
    (hk : ∀ k, Vellvm.Utils.IntMaps.IM.find k mem ≠ none → k.toInt < 16 * ((3 : Nat) : Int)) :
    (next_key_with_alignment mem 4).toInt ≤ 52 := by
  have := Equiv.Ops.EntryBound.nextKey_le mem 3 4 (by decide) hk
  have h4 : (4 : N).toNat = 4 := rfl
  rw [h4] at this; omega

theorem a_decls : d9a4V.m_declarations = [] := by decide +kernel
theorem a_globals : d9a4V.m_globals = [] := by decide +kernel

/-! ## The control -/

/-- **`RunHypF3` holds in full on a real F3 file with an `alloca`**:
`data/runhyp/D-0009-align4.ll`, at every position of its run that `Reach` admits. -/
theorem runHypF3_d9a4 : GlueF3.RunHypF3 d9a4P := by
  have key : ∀ F x, Reach d9a4P F x → ¬ Bad F x := by
    intro F x hx
    obtain ⟨fv, a, s0, x0, -, hVE, hs, hpin, ⟨pa, rfl⟩⟩ := hx
    rw [lower_d9a4] at hVE hs hpin
    replace hs := hs.vsteps
    obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdf, -, -, hb, hcomb, hA, hS, rfl⟩ := hVE
    rw [a_defs] at hdf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdf
    subst df
    obtain ⟨hfind, hlen, mdA, mdS, mdL, mdT, hcode, hterm⟩ := a_facts
    rw [hfind] at hb; cases hb
    rw [combine_lists_varargs_eq _ _ (by rw [hlen]; rfl)] at hcomb
    cases hcomb
    simp only [List.map_nil] at hA hS
    rw [alloca_ok] at hA
    cases Equiv.Whole.GlueExamples.ret_inj' hA
    rw [store_ok] at hS
    cases Equiv.Whole.GlueExamples.ret_inj' hS
    -- the entry state's bounds
    have hprov : s0.1.state_provenance.toNat ≤ 3 := by
      have := hpin.2; rw [a_defs, a_decls, a_globals] at this; simpa using this
    obtain ⟨μ, hV⟩ := hpin.1
    have hlive : vlive s0.1 ≤ 24 := by
      have := hV.bound.live; unfold Equiv.Ops.LiveBound.VLive at this; unfold vlive; omega
    have hkeys : ∀ k, Vellvm.Utils.IntMaps.IM.find k (Memory_stack_memory (state_memory_stack s0.1)) ≠ none →
        k.toInt < 16 * ((3 : Nat) : Int) := by
      intro k hk; have := hpin.key_lt k hk; rw [a_defs, a_decls, a_globals] at this; simpa using this
    generalize hs0 : callStV s0 _ _ = s at hs
    have hmem : s.1.state_memory_stack.Memory_stack_memory = s0.1.state_memory_stack.Memory_stack_memory := by
      rw [← hs0]; rfl
    have hvl : vlive s.1 = vlive s0.1 := by unfold vlive; rw [hmem]
    have hss : ((1 : N) * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat = 4 := by decide +kernel
    have hda : (declAlign i32 [al4]).toNat = 4 := by decide +kernel
    -- the alloca
    have hAl := alloca_al i32 4 s.1 rfl
    generalize haddr : next_key_with_alignment s.1.state_memory_stack.Memory_stack_memory 4 = addr at hAl
    have h0 : 0 ≤ addr.toInt := haddr ▸ nk4_nonneg _
    have h52 : addr.toInt ≤ 52 := haddr ▸ hmem ▸ nk4_le _ hkeys
    generalize haid : Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance = aid at hAl
    generalize hσ1 : Equiv.Bridge.VState.allocStack _ aid addr
      (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes i32))) = σ1 at hAl
    let pv : dvalue := DVALUE_Base (DVALUE_Pointer (addr, some [aid]))
    let s1 := withLocals (σ1, s.2) (Maps.add pId pv (locals s))
    have hrunA : ∀ va, RunsTo F (denote_instr ((IId pId, INSTR_Alloca i32 [al4]), mdA) va) s () s1 :=
      fun va => alloca_step F pId i32 [al4] mdA va rfl s σ1 pv hAl
    have hlp : Maps.lookup pId (locals s1) = some pv := RMLaw.lookup_add_eq _ _ _
    -- position 0: the alloca
    cases hs with
    | refl =>
      refine fun hb => ?_
      have hc0 : ∀ va, (entryFrm aDf aB0 va).code = ((IId pId, INSTR_Alloca i32 [al4]), mdA) ::
          [((IVoid 0, INSTR_Store (i32, c5) (DTYPE_Base DTYPE_Pointer, pE) [al4]), mdS),
           ((IId vId, INSTR_Load i32 (DTYPE_Base DTYPE_Pointer, pE) [al4]), mdL)] := fun _ => hcode
      rcases hb with hb | hb | hb | hb
      · exact not_badAccess_of_none (headAccess_none_of_alloca (hc0 _)) hb
      · exact not_badInbounds_of_head (hc0 _) (by intros; simp) hb
      · exact not_badAlign_of_none (headAccess_none_of_alloca (hc0 _)) hb
      · obtain ⟨id, t, anns, md, c, n, h', hn, hno⟩ := hb
        rw [hc0] at h'; cases h'
        have hn1 : n = 1 := hn
        subst hn1
        apply hno
        rw [hss, hda]
        refine allocOk_small _ _ (hvl ▸ hlive) ?_
        show (next_key_with_alignment _ (N.ofNat 4)).toInt ≤ 52
        exact hmem ▸ nk4_le _ hkeys
    | step h1 hs =>
    obtain ⟨s1', log1, rfl, hr1, hl1⟩ := vstep_instr_inv (by show aB0.blk_code = _; rw [hcode]) rfl h1
    cases (RunsTo.det hr1 (hrunA _)).2
    have hlog1 : log1 aid = some (leP addr) := by
      obtain ⟨n, v, base, aid', hn, hv, hp, rfl⟩ := hl1
      have hn1 : n = 1 := hn
      subst hn1
      rw [hlp] at hv; cases hv; cases hp
      simp [leP]
    have hdvd : (4:Int) ∣ addr.toInt := haddr ▸ nk_dvd4 _
    -- the store
    have hown : ∀ i < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat,
        ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ1) (Z.ofInt (addr.toInt + i)) = some (mb, some aid) := by
      intro i hi
      rw [← hσ1, Equiv.Ops.MainEntryF4.read_alloc]
      split
      · exact ⟨_, rfl⟩
      · rename_i hn
        exact absurd (by rw [Z.toInt_ofInt, Equiv.Ops.MainEntryF4.alloc_bytes_len]; omega) hn
    obtain ⟨dv5, hv5⟩ : ∃ dv, atomVal (locals s1) (some i32) c5 = some (DVALUE_Base dv) := ⟨_, rfl⟩
    obtain ⟨σ2, hst⟩ := store_base (DTYPE_I 32) dv5 σ1 addr aid hown
    have hrunS : ∀ va, RunsTo F (denote_instr ((IVoid 0, INSTR_Store (i32, c5) (DTYPE_Base DTYPE_Pointer, pE) [al4]), mdS) va)
        s1 () (σ2, s1.2) := fun va =>
      store_step F 0 i32 _ _ pE [al4] mdS va s1 _ (addr, some [aid]) σ2 hv5 hlp (hal4 addr aid hdvd) hst
    -- position 1: the store
    cases hs with
    | refl =>
      refine fun hb => ?_
      rcases hb with hb | hb | hb | hb
      · exact (access_ok addr aid (by rfl) hlp hlog1 h0 h52).1 hb
      · exact not_badInbounds_of_head rfl (by intros; simp) hb
      · exact (access_ok addr aid (by rfl) hlp hlog1 h0 h52).2 hb
      · exact not_badBound_of_head rfl (by intros; simp) hb
    | step h2 hs =>
    obtain ⟨s2', log2, rfl, hr2, hl2⟩ := vstep_instr_inv rfl rfl h2
    cases (RunsTo.det hr2 (hrunS _)).2
    have hlog2 : log2 = log1 := hl2
    subst hlog2
    -- position 2: the load
    cases hs with
    | refl =>
      refine fun hb => ?_
      rcases hb with hb | hb | hb | hb
      · exact (access_ok addr aid (by rfl) hlp hlog1 h0 h52).1 hb
      · exact not_badInbounds_of_head rfl (by intros; simp) hb
      · exact (access_ok addr aid (by rfl) hlp hlog1 h0 h52).2 hb
      · exact not_badBound_of_head rfl (by intros; simp) hb
    | step h3 hs =>
    obtain ⟨s3, log3, rfl, -, -⟩ := vstep_instr_inv rfl rfl h3
    -- position 3: the `ret`; no further step
    cases hs with
    | refl =>
      rintro (hb | hb | hb | hb)
      · exact not_badAccess_of_none rfl hb
      · obtain ⟨_, _, _, _, _, _, _, _, h'⟩ := badInbounds_head hb; cases h'
      · exact not_badAlign_of_none rfl hb
      · obtain ⟨_, _, _, _, _, _, h', -⟩ := hb; cases h'
    | step h4 _ => exact absurd h4 (vstep_ret_nil rfl _ _ _ _ hterm)
  exact ⟨fun F x hx hb => key F x hx (.inl hb), fun F x hx hb => key F x hx (.inr (.inl hb)),
    fun F x hx hb => key F x hx (.inr (.inr (.inl hb))), fun F x hx hb => key F x hx (.inr (.inr (.inr hb)))⟩

end Equiv.Whole.RunHypF3Ctl
