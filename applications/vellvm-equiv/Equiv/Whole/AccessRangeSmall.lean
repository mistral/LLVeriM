import Equiv.Whole.AllocF4Reach
import Equiv.Whole.RunHypF3Ctl
import Equiv.Whole.UBFreeF4

/-!
# `accessrange_small.ll`: `AccessInRange64` holds, the positive half of G2's rule-6 pair

`docs/hypotheses/ubfree/accessrange_small.ll` is `D-0045.ll` without the two `getelementptr`s:
`%x = alloca i32, align 4; store i32 42, ptr %x; %v = load i32, ptr %x; ret i32 %v`. Vellvm's
`vellvm -i` gives `i32 42`. It is in F4 (`inF4_ar`, kernel).

`accessInRange64_ar : UBFreeF4.AccessInRange64 arP`: the `Reach4` positions of its run are the entry
(the `alloca` head), the `store` and the `load` (both through `%x`), and the empty-code position
before `ret`, which has no further step. The `store` and the `load` are inverted as instruction steps
(`vstep4_inv_ret`: the `intr` library step needs a call head, and the `io` step would make the
instruction emit a `Call`), so their states are fixed by `RunsTo.det` and `%x` is the `alloca`'s
pointer at `addr = next_key_with_alignment … 4`. The pinned entry (`ar_entry`, both `EntryPinF4`
cases, as in `MemBoundSmall`) gives `0 ≤ addr ≤ 84`, so the 4 accessed bytes are in `[0, 2^64)`.
The mutation is `AccessRangeReach.not_accessInRange64_d45`, on `D-0045.ll`, which adds the two
`gep i8 …, i64 -2^63` steps before the `load`. Standard axioms only.
-/

namespace Equiv.Whole.AccessRangeSmall
open Equiv Equiv.Corr Equiv.Whole Vellvm.Numeric Vellvm.Semantics.DynamicValues
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.EOU Vellvm.Syntax.RawIdMaps Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3 ITree Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Equiv.Whole.GlueF4 (withLogG Reach4)
open Equiv.Whole.RunHypF3Reach (xId ptrT c42 i32 al4 nk_dvd4 hal4 alloca_step store_step alloca_al
  store_base ss_i32)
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

def arP : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/ubfree/accessrange_small.v.ast"

/-- **accessrange_small.ll is in F4**, by the kernel. -/
theorem inF4_ar : Equiv.Fragment.InF4 arP := by decide +kernel

def arV : VProg := vellvm_prog% "docs/hypotheses/ubfree/accessrange_small.v.ast"

set_option maxRecDepth 10000 in
theorem lower_ar : lower arP = arV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [arP, arV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in,
    List.any_nil, List.filter_cons]

def arDf : definition dtyp (cfg dtyp) := arV.m_definitions[0]!
def arB0 : block dtyp := (blks (df_instrs arDf))[0]!
set_option maxRecDepth 10000 in
theorem ar_defs : (lower arP).m_definitions = [arDf] := by rw [lower_ar]; unfold arDf arV; rfl
set_option maxRecDepth 10000 in
theorem ar_decls : (lower arP).m_declarations = [] := by rw [lower_ar]; decide +kernel
set_option maxRecDepth 10000 in
theorem ar_globs : (lower arP).m_globals = [] := by rw [lower_ar]; decide +kernel
set_option maxRecDepth 10000 in
theorem ar_find : RM.find (init (df_instrs arDf)) (ocfg_map (blks (df_instrs arDf))) = some arB0 := by
  unfold arB0 arDf arV; rfl
set_option maxRecDepth 10000 in
theorem ar_args : (df_args arDf).length = 0 := by unfold arDf arV; rfl

abbrev vId : raw_id := Name (string% "v")
set_option maxRecDepth 10000 in
/-- The entry block: `alloca`, `store` and `load` through `%x`, then `ret`. -/
theorem ar_code : ∃ mdA mdS mdL mdT,
    blk_code arB0 = [((IId xId, INSTR_Alloca i32 [al4]), mdA),
      ((IVoid 0, INSTR_Store (i32, c42) (ptrT, EXP_Ident (ID_Local xId)) [al4]), mdS),
      ((IId vId, INSTR_Load i32 (ptrT, EXP_Ident (ID_Local xId)) [al4]), mdL)] ∧
    blk_term arB0 = ((IVoid 1, TERM_Ret (i32, EXP_Ident (ID_Local vId))), mdT) :=
  ⟨_, _, _, _, by unfold arB0 arDf arV; rfl, by unfold arB0 arDf arV; rfl⟩

open Vellvm.Semantics.Handlers.Memory (memM_interp next_key_with_alignment) in
open Vellvm.Utils.IntMaps in
/-- `@main`'s entry (copy of `AllocF4Reach.small_entry` for `arP`): the varargs block adds 12
bytes, so keys stay below `80` and at most `48` bytes are live. -/
theorem ar_entry {F : FTab} {fv : dvalue} {a : List (dtyp × dvalue)} {s0 : FusedS} {x0 : VPos}
    (hVE : VMainEntry (lower arP) F fv a s0 x0)
    (hkeys : ∀ k, IM.find k (Memory_stack_memory (state_memory_stack s0.1)) ≠ none →
      k.toInt < 16 * ((4 : Nat) : Int))
    (hlive : vlive s0.1 ≤ 36) (hpa : ArgsPin a) :
    ∃ va s, x0 = ⟨entryFrm arDf arB0 (some va), [], s, fun _ => none⟩ ∧
      (∀ k, IM.find k (Memory_stack_memory (state_memory_stack s.1)) ≠ none → k.toInt < 16 * ((5 : Nat) : Int)) ∧
      vlive s.1 ≤ 48 := by
  obtain ⟨pa, rfl⟩ := hpa
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdf, -, -, hb, hcomb, hA, hS, rfl⟩ := hVE
  rw [ar_defs] at hdf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdf
  subst df
  rw [ar_find] at hb; cases hb
  have hc : combine_lists_varargs (df_args arDf) (Equiv.Sim.VInstr.mainArgs pa) = raise_ret ([], Equiv.Sim.VInstr.mainArgs pa) := by
    have hlen := ar_args
    generalize df_args arDf = l at hlen
    match l, hlen with
    | [], _ => rfl
  rw [hc] at hcomb; cases hcomb
  refine ⟨va, _, rfl, ?_⟩
  have hA' := Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hA
  rw [Equiv.Ops.AllocaAux.alloca_run _ _ _ _ rfl] at hA'
  injection hA' with hA'
  injection hA' with hσ1 hva
  have hS' := Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hS
  have hk : Equiv.Ops.KeepsOwn (handle_memoryM (Store (DTYPE_Struct true (List.map Prod.fst (Equiv.Sim.VInstr.mainArgs pa)))
      (DVALUE_Base (DVALUE_Pointer va)) (canonicalize_agg (DTYPE_Struct true (List.map Prod.fst (Equiv.Sim.VInstr.mainArgs pa)))
        (List.map Prod.snd (Equiv.Sim.VInstr.mainArgs pa))))) := by
    simp only [handle_memoryM]; keeps_own
  have hown := (hk σ1 σ2 () hS').2
  have hsz : vlive σ2 = vlive σ1 := by
    unfold vlive
    exact (RunHypF3Flags23.size_eq_of_find _ _ (fun k => by
      have := hown k
      unfold Equiv.Ops.memV read_byte_raw_mem at this
      cases h1 : IM.find k (Memory_stack_memory (state_memory_stack σ2)) <;>
        cases h2 : IM.find k (Memory_stack_memory (state_memory_stack σ1)) <;> simp_all))
  have hfk : ∀ k, (IM.find k (Memory_stack_memory (state_memory_stack σ2))).isSome =
      (IM.find k (Memory_stack_memory (state_memory_stack σ1))).isSome := by
    intro k
    have := hown k
    unfold Equiv.Ops.memV read_byte_raw_mem at this
    cases h1 : IM.find k (Memory_stack_memory (state_memory_stack σ2)) <;>
      cases h2 : IM.find k (Memory_stack_memory (state_memory_stack σ1)) <;> simp_all
  have hal : (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment
      (DTYPE_Struct true (List.map Prod.fst (Equiv.Sim.VInstr.mainArgs pa)))).preferred_alignment = 1 := by
    have e : List.map Prod.fst (Equiv.Sim.VInstr.mainArgs pa) = [DTYPE_Base (DTYPE_I 32), DTYPE_Base DTYPE_Pointer] := rfl
    rw [e]; decide +kernel
  have hlen12 : (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1
      (generate_poison_bytes (DTYPE_Struct true (List.map Prod.fst (Equiv.Sim.VInstr.mainArgs pa)))))).length = 12 := by
    have e : List.map Prod.fst (Equiv.Sim.VInstr.mainArgs pa) = [DTYPE_Base (DTYPE_I 32), DTYPE_Base DTYPE_Pointer] := rfl
    rw [Equiv.Ops.MainEntryF4.alloc_bytes_len, e]; decide +kernel
  rw [hal] at hσ1
  generalize hb : Vellvm.Utils.ListUtil.concat_acc _ = bytes at hσ1 hlen12
  have hnk := Equiv.Ops.EntryBound.nextKey_le (Memory_stack_memory (pushMS s0.1.state_memory_stack)) 4 1 (by decide) hkeys
  have h1 : (1 : N).toNat = 1 := rfl
  rw [h1] at hnk
  generalize hva0 : next_key_with_alignment _ 1 = addr0 at hσ1 hnk
  refine ⟨fun k hk => ?_, ?_⟩
  · have hk1 : IM.find k (Memory_stack_memory (state_memory_stack σ1)) ≠ none := by
      have := hfk k
      intro hn; apply hk
      show IM.find k (Memory_stack_memory (state_memory_stack σ2)) = none
      rw [hn] at this
      cases h : IM.find k (Memory_stack_memory (state_memory_stack σ2)) <;> simp_all
    rw [← hσ1] at hk1
    by_cases hin : ∃ j : Nat, j < bytes.length ∧ k = Z.ofInt (addr0.toInt + j)
    · obtain ⟨j, hj, rfl⟩ := hin
      simp only [Z.toInt_ofInt]; push_cast at hnk ⊢; omega
    · have := hkeys k (by
        have e := Equiv.Bridge.find_add_all_index_acc_out (Vellvm.Semantics.Implementations.Memory.memory_bytes_to_bytes (some (Vellvm.Semantics.Interfaces.Provenance.next_provenance
          s0.1.state_provenance)) bytes) addr0 (Memory_stack_memory (pushMS s0.1.state_memory_stack)) k
          (by simpa [Equiv.Sim.VInstr.memory_bytes_to_bytes_eq] using fun j hj he => hin ⟨j, hj, he⟩)
        have hk' := hk1
        erw [Equiv.Bridge.allocStack_mem] at hk'
        rw [e] at hk'; exact hk')
      push_cast at this; omega
  · show vlive σ2 ≤ 48
    rw [hsz, ← hσ1]
    unfold vlive
    rw [Equiv.Bridge.allocStack_mem]
    have := Equiv.Ops.EntryBound.size_add_all_le (Vellvm.Semantics.Implementations.Memory.memory_bytes_to_bytes (some (Vellvm.Semantics.Interfaces.Provenance.next_provenance
      s0.1.state_provenance)) bytes) addr0 (Memory_stack_memory (pushMS s0.1.state_memory_stack))
    rw [Equiv.Sim.VInstr.memory_bytes_to_bytes_eq, List.length_map, hlen12] at this
    have hl : (Vellvm.Utils.IntMaps.IM.elements (Memory_stack_memory (pushMS s0.1.state_memory_stack))).length ≤ 36 := hlive
    rw [Equiv.Sim.VInstr.memory_bytes_to_bytes_eq]; exact Nat.le_trans this (by omega)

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

open Vellvm.Semantics.Handlers.Memory (memM_interp next_key_with_alignment) in
set_option maxRecDepth 10000 in
/-- **Instance** (rule 6, positive half of G2): `AccessInRange64` holds on `accessrange_small.ll`,
at every `Reach4` position of its run. With `AccessRangeReach.not_accessInRange64_d45` (the same
`alloca`/`store`/`load` with two `gep i8 …, i64 -2^63` steps before the `load`) this is the pair. -/
theorem accessInRange64_ar : UBFreeF4.AccessInRange64 arP := by
  intro F x hR hB
  obtain ⟨fv, a, s0, x0, -, hVE, hs, hpin, -, hpa, -⟩ := hR
  have hb : (∀ k, Vellvm.Utils.IntMaps.IM.find k (Memory_stack_memory (state_memory_stack s0.1)) ≠ none →
      k.toInt < 16 * ((4 : Nat) : Int)) ∧ vlive s0.1 ≤ 36 := by
    rcases hpin with ⟨hp, -⟩ | ⟨hp, -⟩
    · have hprov : s0.1.state_provenance.toNat ≤ 3 := by
        have := hp.2; rw [ar_defs, ar_decls, ar_globs] at this; simpa using this
      refine ⟨fun k hk => ?_, ?_⟩
      · have := hp.key_lt k hk; rw [ar_defs, ar_decls, ar_globs] at this; simp at this; omega
      · obtain ⟨μ, hV⟩ := hp.1
        have := hV.bound.live; unfold Equiv.Ops.LiveBound.VLive at this; unfold vlive; omega
    · obtain ⟨hk, hl⟩ := hp.bounds
      have hlb : Equiv.Ops.MemInvInitF4.lowBound (lower arP) = 37 := by rw [lower_ar]; decide +kernel
      rw [hlb] at hk hl
      refine ⟨fun k hkk => ?_, by unfold Equiv.Ops.LiveBound.VLive at hl; unfold vlive; omega⟩
      cases hf : Vellvm.Utils.IntMaps.IM.find k (Memory_stack_memory (state_memory_stack s0.1)) with
      | none => exact absurd hf hkk
      | some b => have := (hk k b hf).2; push_cast; omega
  obtain ⟨va, s, rfl, hkeys, -⟩ := ar_entry hVE hb.1 hb.2 hpa
  obtain ⟨mdA, mdS, mdL, mdT, hcode, hterm⟩ := ar_code
  -- the `alloca`'s pointer `addr`, in `[0, 84]`
  have hAl := alloca_al i32 4 s.1 rfl
  have hnk := Equiv.Ops.EntryBound.nextKey_le (Memory_stack_memory (state_memory_stack s.1)) 5 4
    (by decide) hkeys
  generalize haddr : next_key_with_alignment s.1.state_memory_stack.Memory_stack_memory 4 = addr at hAl hnk
  have h4 : (4 : N).toNat = 4 := rfl
  rw [h4] at hnk
  have h0 : 0 ≤ addr.toInt := haddr ▸ RunHypF3Ctl.nk4_nonneg _
  have hdvd : (4:Int) ∣ addr.toInt := haddr ▸ nk_dvd4 _
  generalize haid : Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance = aid at hAl
  generalize hσ1 : Equiv.Bridge.VState.allocStack _ aid addr
    (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes i32))) = σ1 at hAl
  let pv : dvalue := DVALUE_Base (DVALUE_Pointer (addr, some [aid]))
  let s1 := withLocals (σ1, s.2) (Maps.add xId pv (locals s))
  have hrunA : RunsTo F (denote_instr ((IId xId, INSTR_Alloca i32 [al4]), mdA) (some va)) s () s1 :=
    alloca_step F xId i32 [al4] mdA _ rfl s σ1 pv hAl
  have hlp : Maps.lookup xId (locals s1) = some pv := RMLaw.lookup_add_eq _ _ _
  -- an access through `%x` is in range; a position with no access is not `BadRange`
  have hbad : ∀ y : VPos, Maps.lookup xId (locals y.st) = some pv →
      headAccess y = some (i32, accAlign i32 [al4], ptrT, EXP_Ident (ID_Local xId)) → ¬ BadRange F y := by
    rintro y hl hA ⟨t, k, du, e, v, a', aid', hh, he, hp, hn⟩
    rw [hA] at hh; cases hh
    have hev : EvalTo F (some ptrT) (EXP_Ident (ID_Local xId)) y.st pv :=
      fun r _ k => VRun_atom r _ _ k _ _ hl
    cases RunHypF3Reach.EvalTo.det hev he
    cases hp
    apply hn; simp only; rw [ss_i32]; omega
  have hnone : ∀ y : VPos, headAccess y = none → ¬ BadRange F y := by
    rintro y h ⟨_, _, _, _, _, _, _, h', _⟩; rw [h] at h'; cases h'
  have hx0c : (entryFrm arDf arB0 (some va)).code = ((IId xId, INSTR_Alloca i32 [al4]), mdA) ::
      [((IVoid 0, INSTR_Store (i32, c42) (ptrT, EXP_Ident (ID_Local xId)) [al4]), mdS),
       ((IId vId, INSTR_Load i32 (ptrT, EXP_Ident (ID_Local xId)) [al4]), mdL)] := hcode
  -- position 0: the `alloca`
  cases hs with
  | refl =>
    refine hnone _ ?_ hB
    unfold headAccess; simp only [withLogG]; rw [hx0c]
  | step h1 hs =>
  obtain ⟨s1', log1, rfl, hr1, -⟩ :=
    vstep4_inv_ret hx0c rfl ⟨_, RunHypF3Reach.RunsTo.vrun hrunA⟩ h1
  cases (RunHypF3Reach.RunsTo.det hr1 hrunA).2
  -- the `store`
  have hown : ∀ i < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat,
      ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ1) (Z.ofInt (addr.toInt + i)) = some (mb, some aid) := by
    intro i hi
    rw [← hσ1, Equiv.Ops.MainEntryF4.read_alloc]
    split
    · exact ⟨_, rfl⟩
    · rename_i hn
      exact absurd (by rw [Z.toInt_ofInt, Equiv.Ops.MainEntryF4.alloc_bytes_len]; omega) hn
  obtain ⟨dv42, hv42⟩ : ∃ dv, atomVal (locals s1) (some i32) c42 = some (DVALUE_Base dv) := ⟨_, rfl⟩
  obtain ⟨σ2, hst⟩ := store_base (DTYPE_I 32) dv42 σ1 addr aid hown
  have hrunS : RunsTo F (denote_instr ((IVoid 0, INSTR_Store (i32, c42) (ptrT, EXP_Ident (ID_Local xId)) [al4]), mdS)
      (some va)) s1 () (σ2, s1.2) :=
    store_step F 0 i32 ptrT c42 (EXP_Ident (ID_Local xId)) [al4] mdS _ s1 _ (addr, some [aid]) σ2 hv42 hlp (hal4 addr aid hdvd) hst
  -- position 1: the `store`
  cases hs with
  | refl => exact hbad _ hlp rfl hB
  | step h2 hs =>
  obtain ⟨s2', log2, rfl, hr2, -⟩ := vstep4_inv_ret rfl rfl ⟨_, RunHypF3Reach.RunsTo.vrun hrunS⟩ h2
  cases (RunHypF3Reach.RunsTo.det hr2 hrunS).2
  -- position 2: the `load`
  cases hs with
  | refl => exact hbad _ hlp rfl hB
  | step h3 hs =>
  obtain ⟨s3, log3, rfl⟩ := vstep4_drop rfl rfl h3
  -- position 3: the `ret`; no further step
  cases hs with
  | refl => exact hnone _ rfl hB
  | step h4 _ => exact absurd h4 (vstep4_ret_nil rfl _ _ _ _ hterm)

end Equiv.Whole.AccessRangeSmall
