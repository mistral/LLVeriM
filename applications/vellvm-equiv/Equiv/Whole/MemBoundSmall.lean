import Equiv.Whole.AllocF4Reach
import Equiv.Whole.UBFreeF4

/-!
# `membound_small.ll`: `MemBound4` holds, the positive half of G1's rule-6 pair

`docs/hypotheses/ubfree/membound_small.ll` is `D-0048.ll` with the `alloca` shrunk under the
budget: `%p = alloca [4 x i8], align 1; ret i32 0`. Vellvm's `vellvm -i` gives `i32 0`.
It is in F4 (`inF4_mb`, kernel).

`memBound4_mb : UBFreeF4.MemBound4 mbP`: every `Reach4` position of its run is `@main`'s entry
(the `alloca` head) or the position after it (empty code, `ret` terminator, no further step:
`mpos_steps`). At the entry, `small_entry`'s bounds (pinned entry, `EntryPinF4`'s two cases as in
`AllocF4Reach.mallocBound_small`) give at most 48 live bytes and keys below 80, so the 4-byte request
is `AllocOk` (`4 < 2^63`, `48 + 4 ≤ BV`, `1 ≤ PlaceOk.B`, `nextAddr + 4 < 2^62`). The mutation is
`MemBoundReach.not_memBound4_d48`, on `D-0048.ll`, where only the array length differs. Standard
axioms only.
-/

namespace Equiv.Whole.MemBoundSmall
open Equiv Equiv.Corr Equiv.Whole Vellvm.Numeric Vellvm.Semantics.DynamicValues
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.EOU Vellvm.Syntax.RawIdMaps Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3 ITree Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Equiv.Whole.GlueF4 (withLogG Reach4)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

@[local simp] theorem t2d_I (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Function (env) (r ps va) :
    typ_to_dtyp env (TYPE_Function r ps va) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Array (env) (sz t) :
    typ_to_dtyp env (TYPE_Array sz t) = DTYPE_Array false sz (typ_to_dtyp env t) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]

def mbP : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/ubfree/membound_small.v.ast"

/-- **membound_small.ll is in F4**, by the kernel. -/
theorem inF4_mb : Equiv.Fragment.InF4 mbP := by decide +kernel

def mbV : VProg := vellvm_prog% "docs/hypotheses/ubfree/membound_small.v.ast"

set_option maxRecDepth 10000 in
theorem lower_mb : lower mbP = mbV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [mbP, mbV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find]

def mbDf : definition dtyp (cfg dtyp) := mbV.m_definitions[0]!
def mbB0 : block dtyp := (blks (df_instrs mbDf))[0]!
set_option maxRecDepth 10000 in
theorem mb_defs : (lower mbP).m_definitions = [mbDf] := by rw [lower_mb]; unfold mbDf mbV; rfl
set_option maxRecDepth 10000 in
theorem mb_decls : (lower mbP).m_declarations = [] := by rw [lower_mb]; decide +kernel
set_option maxRecDepth 10000 in
theorem mb_globs : (lower mbP).m_globals = [] := by rw [lower_mb]; decide +kernel
set_option maxRecDepth 10000 in
theorem mb_find : RM.find (init (df_instrs mbDf)) (ocfg_map (blks (df_instrs mbDf))) = some mbB0 := by
  unfold mbB0 mbDf mbV; rfl
set_option maxRecDepth 10000 in
theorem mb_args : (df_args mbDf).length = 0 := by unfold mbDf mbV; rfl

set_option maxRecDepth 10000 in
/-- The entry block: one `alloca` of `4` bytes at alignment `1`, then `ret`. -/
theorem mb_code : ∃ id t anns md iid dt op mt, blk_code mbB0 = [((IId id, INSTR_Alloca t anns), md)] ∧
    blk_term mbB0 = ((iid, TERM_Ret (dt, op)), mt) ∧
    Vellvm.Utils.ListUtil.find_option ann_num_elements anns = none ∧
    ((1 : N) * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat = 4 ∧
    (declAlign t anns).toNat = 1 :=
  ⟨_, _, _, _, _, _, _, _, by unfold mbB0 mbDf mbV; rfl, by unfold mbB0 mbDf mbV; rfl,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

open Vellvm.Semantics.Handlers.Memory (memM_interp next_key_with_alignment) in
open Vellvm.Utils.IntMaps in
/-- `@main`'s entry (copy of `AllocF4Reach.small_entry` for `mbP`): the varargs block adds 12
bytes, so keys stay below `80` and at most `48` bytes are live. -/
theorem mb_entry {F : FTab} {fv : dvalue} {a : List (dtyp × dvalue)} {s0 : FusedS} {x0 : VPos}
    (hVE : VMainEntry (lower mbP) F fv a s0 x0)
    (hkeys : ∀ k, IM.find k (Memory_stack_memory (state_memory_stack s0.1)) ≠ none →
      k.toInt < 16 * ((4 : Nat) : Int))
    (hlive : vlive s0.1 ≤ 36) (hpa : ArgsPin a) :
    ∃ va s, x0 = ⟨entryFrm mbDf mbB0 (some va), [], s, fun _ => none⟩ ∧
      (∀ k, IM.find k (Memory_stack_memory (state_memory_stack s.1)) ≠ none → k.toInt < 16 * ((5 : Nat) : Int)) ∧
      vlive s.1 ≤ 48 := by
  obtain ⟨pa, rfl⟩ := hpa
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdf, -, -, hb, hcomb, hA, hS, rfl⟩ := hVE
  rw [mb_defs] at hdf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdf
  subst df
  rw [mb_find] at hb; cases hb
  have hc : combine_lists_varargs (df_args mbDf) (Equiv.Sim.VInstr.mainArgs pa) = raise_ret ([], Equiv.Sim.VInstr.mainArgs pa) := by
    have hlen := mb_args
    generalize df_args mbDf = l at hlen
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

/-- The positions of the run from the entry `x0`: `x0` itself, or `@main`'s frame after the
`alloca` (empty code, `x0`'s terminator, no caller). -/
def MPos (x0 x : VPos) : Prop :=
  x = x0 ∨ (x.callers = [] ∧ x.top.code = [] ∧ x.top.term = x0.top.term)

set_option maxRecDepth 10000 in
theorem mpos_step {F : FTab} {x0 x y : VPos} (hc0 : x0.top.code = blk_code mbB0)
    (ht0 : x0.top.term = blk_term mbB0) (hn0 : x0.callers = [])
    (hx : MPos x0 x) (h : GlueF4.VStep4 (lower mbP) F x y) : MPos x0 y := by
  obtain ⟨id, t, anns, md, iid, dt, op, mt, hcode, hterm, -, -, -⟩ := mb_code
  rcases hx with rfl | ⟨hn, hc, ht⟩
  · right
    obtain ⟨fr, cs, s, log⟩ := x
    simp only at hc0 ht0 hn0
    subst hn0
    rw [hcode] at hc0
    rcases h with ⟨⟨hv, -⟩ | ⟨hl, -⟩, -⟩
    · obtain ⟨s', log', rfl, -⟩ := RunHypF3Ctl.vstep_instr_inv hc0 rfl hv
      exact ⟨rfl, rfl, rfl⟩
    · cases hl with
      | intr _ i c _ _ s' _ log' _ hc' =>
        rw [hc0] at hc'; cases hc'; exact ⟨rfl, rfl, rfl⟩
      | io _ i c _ _ _ s' _ _ _ _ _ _ _ _ hc' =>
        rw [hc0] at hc'; cases hc'; exact ⟨rfl, rfl, rfl⟩
  · exfalso
    obtain ⟨fr, cs, s, log⟩ := x
    simp only at hn hc ht
    subst hn
    rcases h with ⟨⟨hv, -⟩ | ⟨hl, -⟩, -⟩
    · exact RunHypF3Ctl.vstep_ret_nil hc _ _ _ _ (ht.trans (ht0.trans hterm)) hv
    · cases hl with
      | intr _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'
      | io _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'

theorem mpos_steps {F : FTab} {x0 x y : VPos} (hc0 : x0.top.code = blk_code mbB0)
    (ht0 : x0.top.term = blk_term mbB0) (hn0 : x0.callers = [])
    (hx : MPos x0 x) (h : GlueF4.VSteps4 (lower mbP) F x y) : MPos x0 y := by
  induction h with
  | refl => exact hx
  | step h1 _ ih => exact ih (mpos_step hc0 ht0 hn0 hx h1)

set_option maxRecDepth 10000 in
/-- **Instance** (rule 6, positive half of G1): `MemBound4` holds on `membound_small.ll`, at every
`Reach4` position of its run. With `MemBoundReach.not_memBound4_d48` (the same program with a
`2^47`-byte `alloca`) this is the pair. -/
theorem memBound4_mb : UBFreeF4.MemBound4 mbP := by
  intro F x hR hB
  obtain ⟨fv, a, s0, x0, -, hVE, hs, hpin, -, hpa, -⟩ := hR
  have hb : (∀ k, Vellvm.Utils.IntMaps.IM.find k (Memory_stack_memory (state_memory_stack s0.1)) ≠ none →
      k.toInt < 16 * ((4 : Nat) : Int)) ∧ vlive s0.1 ≤ 36 := by
    rcases hpin with ⟨hp, -⟩ | ⟨hp, -⟩
    · have hprov : s0.1.state_provenance.toNat ≤ 3 := by
        have := hp.2; rw [mb_defs, mb_decls, mb_globs] at this; simpa using this
      refine ⟨fun k hk => ?_, ?_⟩
      · have := hp.key_lt k hk; rw [mb_defs, mb_decls, mb_globs] at this; simp at this; omega
      · obtain ⟨μ, hV⟩ := hp.1
        have := hV.bound.live; unfold Equiv.Ops.LiveBound.VLive at this; unfold vlive; omega
    · obtain ⟨hk, hl⟩ := hp.bounds
      have hlb : Equiv.Ops.MemInvInitF4.lowBound (lower mbP) = 37 := by rw [lower_mb]; decide +kernel
      rw [hlb] at hk hl
      refine ⟨fun k hkk => ?_, by unfold Equiv.Ops.LiveBound.VLive at hl; unfold vlive; omega⟩
      cases hf : Vellvm.Utils.IntMaps.IM.find k (Memory_stack_memory (state_memory_stack s0.1)) with
      | none => exact absurd hf hkk
      | some b => have := (hk k b hf).2; push_cast; omega
  obtain ⟨va, s, rfl, hkeys, hlive⟩ := mb_entry hVE hb.1 hb.2 hpa
  obtain ⟨id, t, anns, md, iid, dt, op, mt, hcode, hterm, hne, hsz, hda⟩ := mb_code
  rcases mpos_steps (x0 := ⟨entryFrm mbDf mbB0 (some va), [], s, fun _ => none⟩)
    rfl rfl rfl (.inl rfl) hs with rfl | ⟨-, hc, -⟩
  · obtain ⟨id', t', anns', md', c', n, hh, hn, hno⟩ := hB
    simp only [withLogG, entryFrm, hcode, List.cons.injEq, Prod.mk.injEq, instr.INSTR_Alloca.injEq,
      instr_id.IId.injEq] at hh
    obtain ⟨⟨⟨rfl, rfl, rfl⟩, rfl⟩, rfl⟩ := hh
    have hn1 : n = 1 := by
      have := hn; unfold AllocaCount at this; rw [hne] at this; exact this
    subst hn1
    apply hno
    simp only [withLogG] at hsz ⊢
    rw [hsz, hda]
    have hnk := Equiv.Ops.EntryBound.nextKey_le (Memory_stack_memory (state_memory_stack s.1)) 5
      (N.ofNat 1) (by decide) hkeys
    have e1 : (N.ofNat 1).toNat = 1 := rfl
    rw [e1] at hnk
    unfold AllocOk BV Equiv.Ops.PlaceOk.B nextAddr
    refine ⟨by decide, ?_, by decide, ?_⟩
    · show vlive s.1 + 4 ≤ 2 ^ 22 / 2; omega
    · push_cast at hnk ⊢; omega
  · obtain ⟨_, _, _, _, _, _, hh, -⟩ := hB
    simp only [withLogG] at hh
    rw [hc] at hh; cases hh

end Equiv.Whole.MemBoundSmall
