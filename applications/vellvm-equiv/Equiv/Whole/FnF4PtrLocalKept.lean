import Equiv.Whole.FnF4PtrLocalProofExamples
import Equiv.Whole.AccessRangeSmall
import Equiv.Whole.PrefixLockRetResume
import Equiv.Whole.CallPremData
import Equiv.Whole.PrefixLockRealCallPrem
import Equiv.Whole.UBFreePrefixLockCallTarget
import Equiv.Whole.FnF4AggI64RunHypPtr0
import Equiv.Whole.RunHypF3Callee
import Equiv.Whole.RunHypF3Ctl
import Equiv.Whole.NWalkCall
import Equiv.Whole.PrefixLockCtxELock
import Equiv.Whole.KVPostCallPost

/-!
# `fn_call_ptr_local.ll`: `MemBound4` and `AccessInRange64`

`local_good`: every `Reach4` position of `localP` is `@main`'s entry (the only `alloca` head, with
keys below `96` and at most `81` live bytes), an access through `%p` holding `@main`'s `alloca`
pointer at an address in `[0, 100]` (`@main`'s `store`/`load`, `@wr9`'s `store`/`load`), or a head
with neither an access nor an `alloca`. The call of `@wr9` is pinned by `realCallPrem_reach4`,
`vstep_call_real`, the continuation uniqueness
`PrefixLockCtxELock.callPrem_kont_unique` and `call_target_unique_reach4`.
`memBound4_local` and `accessInRange64_local` follow. Standard axioms only.
-/

namespace Equiv.Whole.FnF4PtrLocalKept

open Equiv Equiv.Corr Equiv.Whole Vellvm.Numeric Vellvm.Semantics.DynamicValues
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.EOU Vellvm.Syntax.RawIdMaps
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3 ITree Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Equiv.Whole.GlueF4 (withLogG Reach4 VStep4 VSteps4)
open Equiv.Whole.RunHypF3Reach (i32 al4 pId ss_i32)
open Equiv.Whole.FnF4PtrLocalExamples
open Equiv.Whole.FnF4PtrLocalSiteExamples (mainDef mainB0 mainB0_find rId ptrT st5 callW9 decls_nil globals_nil)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! ## The program -/

def d0 : VDef := localV.m_definitions[0]!
def d1 : VDef := localV.m_definitions[1]!
def w9B0 : block dtyp := (blks (df_instrs d0))[0]!

set_option maxRecDepth 10000 in
theorem defs_eq : localV.m_definitions = [d0, d1, mainDef] := by
  unfold d0 d1 mainDef localV; rfl

set_option maxRecDepth 10000 in
theorem d0_find : RM.find (init (df_instrs d0)) (ocfg_map (blks (df_instrs d0))) = some w9B0 := by
  unfold w9B0 d0 localV; rfl

set_option maxRecDepth 10000 in
theorem d0_args : df_args d0 = [pId] := by unfold d0 localV; rfl

set_option maxRecDepth 10000 in
theorem d0_name : dc_name (df_prototype d0) = Name (string% "wr9") := by unfold d0 localV; rfl

set_option maxRecDepth 10000 in
theorem d1_name : dc_name (df_prototype d1) = Name (string% "wr7") := by unfold d1 localV; rfl

set_option maxRecDepth 10000 in
theorem main_args : df_args mainDef = [] := by unfold mainDef localV; rfl

abbrev pE : exp dtyp := EXP_Ident (ID_Local pId)
abbrev xI : raw_id := Name (string% "x")
abbrev yI : raw_id := Name (string% "y")
abbrev sI : raw_id := Name (string% "s")
abbrev c9 : exp dtyp := EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D9))
abbrev opS : instr dtyp := INSTR_Op (OP_IBinop (ibinop.Add false false) i32 (EXP_Ident (ID_Local rId))
  (EXP_Ident (ID_Local yI)))

set_option maxRecDepth 10000 in
theorem main_code : ∃ mdA mdS mdC mdL mdO mdT,
    blk_code mainB0 = [((IId pId, INSTR_Alloca i32 [al4]), mdA), ((IVoid 0, st5), mdS),
      ((IId rId, callW9), mdC), ((IId yI, INSTR_Load i32 (ptrT, pE) [al4]), mdL), ((IId sI, opS), mdO)] ∧
    blk_term mainB0 = ((IVoid 1, TERM_Ret (i32, EXP_Ident (ID_Local sI))), mdT) ∧
    metadata_range mdC = none ∧ Equiv.Corr.loadMdNone mdL = true :=
  ⟨_, _, _, _, _, _, by unfold mainB0 mainDef localV; rfl, by unfold mainB0 mainDef localV; rfl,
    by rfl, by decide +kernel⟩

set_option maxRecDepth 10000 in
theorem w9_code : ∃ mdS mdL mdT,
    blk_code w9B0 = [((IVoid 0, INSTR_Store (i32, c9) (ptrT, pE) [al4]), mdS),
      ((IId xI, INSTR_Load i32 (ptrT, pE) [al4]), mdL)] ∧
    blk_term w9B0 = ((IVoid 1, TERM_Ret (i32, EXP_Ident (ID_Local xI))), mdT) ∧
    Equiv.Corr.loadMdNone mdL = true :=
  ⟨_, _, _, by unfold w9B0 d0 localV; rfl, by unfold w9B0 d0 localV; rfl, by decide +kernel⟩

theorem lower_defs : (lower localP).m_definitions = [d0, d1, mainDef] := by rw [lower_local, defs_eq]
theorem lower_decls : (lower localP).m_declarations = [] := by rw [lower_local, decls_nil]
theorem lower_globs : (lower localP).m_globals = [] := by rw [lower_local, globals_nil]

theorem d0_mem : d0 ∈ (lower localP).m_definitions := by rw [lower_defs]; simp
theorem name_ne_wr9 : Name (string% "wr9") ≠ Name (string.ofString "main") := by decide +kernel
theorem name_ne_wr7 : Name (string% "wr7") ≠ Name (string.ofString "main") := by decide +kernel

open Vellvm.Semantics.Handlers.Memory (memM_interp next_key_with_alignment) in
open Vellvm.Utils.IntMaps in
/-- `@main`'s entry (copy of `AccessRangeSmall.ar_entry` for `localP`): the varargs block adds 12
bytes, so keys stay below `96` and the live bytes grow by `12`. -/
theorem loc_entry {F : FTab} {fv : dvalue} {a : List (dtyp × dvalue)} {s0 : FusedS} {x0 : VPos}
    (hVE : VMainEntry (lower localP) F fv a s0 x0)
    (hkeys : ∀ k, IM.find k (Memory_stack_memory (state_memory_stack s0.1)) ≠ none →
      k.toInt < 16 * ((5 : Nat) : Int))
    (hlive : vlive s0.1 ≤ 69) (hpa : ArgsPin a) :
    ∃ va s, x0 = ⟨entryFrm mainDef mainB0 (some va), [], s, fun _ => none⟩ ∧
      (∀ k, IM.find k (Memory_stack_memory (state_memory_stack s.1)) ≠ none → k.toInt < 16 * ((6 : Nat) : Int)) ∧
      vlive s.1 ≤ 81 := by
  obtain ⟨pa, rfl⟩ := hpa
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdf, hname, -, hb, hcomb, hA, hS, rfl⟩ := hVE
  rw [lower_defs] at hdf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdf
  rcases hdf with rfl | rfl | rfl
  · exact absurd (d0_name.symm.trans hname) name_ne_wr9
  · exact absurd (d1_name.symm.trans hname) name_ne_wr7
  rw [mainB0_find] at hb; cases hb
  have hc : combine_lists_varargs (df_args mainDef) (Equiv.Sim.VInstr.mainArgs pa) = raise_ret ([], Equiv.Sim.VInstr.mainArgs pa) := by
    rw [main_args]; rfl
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
  have hnk := Equiv.Ops.EntryBound.nextKey_le (Memory_stack_memory (pushMS s0.1.state_memory_stack)) 5 1 (by decide) hkeys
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
  · show vlive σ2 ≤ 81
    rw [hsz, ← hσ1]
    unfold vlive
    rw [Equiv.Bridge.allocStack_mem]
    have := Equiv.Ops.EntryBound.size_add_all_le (Vellvm.Semantics.Implementations.Memory.memory_bytes_to_bytes (some (Vellvm.Semantics.Interfaces.Provenance.next_provenance
      s0.1.state_provenance)) bytes) addr0 (Memory_stack_memory (pushMS s0.1.state_memory_stack))
    rw [Equiv.Sim.VInstr.memory_bytes_to_bytes_eq, List.length_map, hlen12] at this
    have hl : (Vellvm.Utils.IntMaps.IM.elements (Memory_stack_memory (pushMS s0.1.state_memory_stack))).length ≤ 69 := hlive
    rw [Equiv.Sim.VInstr.memory_bytes_to_bytes_eq]; exact Nat.le_trans this (by omega)

/-- The entry bounds of `Reach4`'s pin at `localP`. -/
theorem loc_pin {s0 : FusedS} (hpin : GlueF4.EntryPinF4 (lower localP) s0) :
    (∀ k, Vellvm.Utils.IntMaps.IM.find k (Memory_stack_memory (state_memory_stack s0.1)) ≠ none →
      k.toInt < 16 * ((5 : Nat) : Int)) ∧ vlive s0.1 ≤ 69 := by
  rcases hpin with ⟨hp, -⟩ | ⟨hp, -⟩
  · have hprov : s0.1.state_provenance.toNat ≤ 5 := by
      have := hp.2; rw [lower_defs, lower_decls, lower_globs] at this; simpa using this
    refine ⟨fun k hk => ?_, ?_⟩
    · have := hp.key_lt k hk; rw [lower_defs, lower_decls, lower_globs] at this; simp at this; omega
    · obtain ⟨μ, hV⟩ := hp.1
      have := hV.bound.live; unfold Equiv.Ops.LiveBound.VLive at this; unfold vlive; omega
  · obtain ⟨hk, hl⟩ := hp.bounds
    have hlb : Equiv.Ops.MemInvInitF4.lowBound (lower localP) = 69 := by rw [lower_local]; decide +kernel
    rw [hlb] at hk hl
    refine ⟨fun k hkk => ?_, by unfold Equiv.Ops.LiveBound.VLive at hl; unfold vlive; omega⟩
    cases hf : Vellvm.Utils.IntMaps.IM.find k (Memory_stack_memory (state_memory_stack s0.1)) with
    | none => exact absurd hf hkk
    | some b => have := (hk k b hf).2; push_cast; omega

theorem libIntr_w9 (md : List (metadata dtyp)) : GlueF4.libIntr? ((IId rId, callW9), md) = none := by
  unfold GlueF4.libIntr?; simp only [callW9]; decide +kernel
theorem hint_wr9 : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic (string% "wr9") = none := by
  decide +kernel



/-! ## The `Reach4` positions -/

/-- What `Reach4` gives at a position of `localP`: `@main`'s entry (the `alloca` head) with its key
and live-byte bounds, an access through `%p` holding a pointer into `[0, 100]`, or a head that is
neither an access nor an `alloca`. -/
def Good (x : VPos) : Prop :=
  (x.top.code = blk_code mainB0 ∧
    (∀ k, Vellvm.Utils.IntMaps.IM.find k (Memory_stack_memory (state_memory_stack x.st.1)) ≠ none →
      k.toInt < 16 * ((6 : Nat) : Int)) ∧ vlive x.st.1 ≤ 81) ∨
  (∃ (addr : Z) (aid : N), headAccess x = some (i32, accAlign i32 [al4], ptrT, pE) ∧
    Maps.lookup pId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) ∧
    0 ≤ addr.toInt ∧ addr.toInt ≤ 100) ∨
  (headAccess x = none ∧ ∀ i c, x.top.code = i :: c → ∀ id t anns, i.1 ≠ (IId id, INSTR_Alloca t anns))

theorem rId_ne_pId : rId ≠ pId := by decide +kernel

open Vellvm.Semantics.Handlers.Memory (memM_interp next_key_with_alignment) in
set_option maxRecDepth 10000 in
/-- **Every `Reach4` position of `localP` is `Good`**: the run is `@main`'s `alloca`, `store`, the call
of `@wr9` (its `store`, `load`, `ret`), then `@main`'s `load`, `add` and `ret`. -/
theorem local_good {F : FTab} {x : VPos} (hR : Reach4 localP F x) : Good x := by
  obtain ⟨fv, a, s0, x0, ht, hVE, hs, hpin, hg, hpa, hP⟩ := hR
  have hb := loc_pin hpin
  obtain ⟨va, s, rfl, hkeys, hlive⟩ := loc_entry hVE hb.1 hb.2 hpa
  have hR0 : Reach4 localP F ⟨entryFrm mainDef mainB0 (some va), [], s, fun _ => none⟩ :=
    ⟨fv, a, s0, _, ht, hVE, .refl _, hpin, hg, hpa, hP⟩
  obtain ⟨mdA, mdS, mdC, mdL, mdO, mdT, hcode, hterm, hmdC, hmdL⟩ := main_code
  have hx0c : (entryFrm mainDef mainB0 (some va)).code = ((IId pId, INSTR_Alloca i32 [al4]), mdA) ::
      [((IVoid 0, st5), mdS), ((IId rId, callW9), mdC), ((IId yI, INSTR_Load i32 (ptrT, pE) [al4]), mdL),
       ((IId sI, opS), mdO)] := hcode
  cases hs with
  | refl => exact Or.inl ⟨rfl, hkeys, hlive⟩
  | step h1 hs =>
  -- the `alloca`
  have hAl := RunHypF3Reach.alloca_al i32 4 s.1 rfl
  have hnk := Equiv.Ops.EntryBound.nextKey_le (Memory_stack_memory (state_memory_stack s.1)) 6 4
    (by decide) hkeys
  generalize haddr : next_key_with_alignment s.1.state_memory_stack.Memory_stack_memory 4 = addr at hAl hnk
  have h4 : (4 : N).toNat = 4 := rfl
  rw [h4] at hnk
  have h0 : 0 ≤ addr.toInt := haddr ▸ RunHypF3Ctl.nk4_nonneg _
  have hdvd : (4:Int) ∣ addr.toInt := haddr ▸ RunHypF3Reach.nk_dvd4 _
  generalize haid : Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance = aid at hAl
  generalize hσ1 : Equiv.Bridge.VState.allocStack _ aid addr
    (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes i32))) = σ1 at hAl
  let pv : dvalue := DVALUE_Base (DVALUE_Pointer (addr, some [aid]))
  let s1 := withLocals (σ1, s.2) (Maps.add pId pv (locals s))
  have hrunA : RunsTo F (denote_instr ((IId pId, INSTR_Alloca i32 [al4]), mdA) (some va)) s () s1 :=
    RunHypF3Reach.alloca_step F pId i32 [al4] mdA _ rfl s σ1 pv hAl
  have hlp : Maps.lookup pId (locals s1) = some pv := RMLaw.lookup_add_eq _ _ _
  obtain ⟨s1', log1, rfl, hr1, -⟩ :=
    AccessRangeSmall.vstep4_inv_ret hx0c rfl ⟨_, RunHypF3Reach.RunsTo.vrun hrunA⟩ h1
  cases (RunHypF3Reach.RunsTo.det hr1 hrunA).2
  have hR1 := UBFreePrefixLockProofF4.reach4_step hR0 h1
  -- the `store i32 5`
  have hown : ∀ i < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat,
      ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ1) (Z.ofInt (addr.toInt + i)) = some (mb, some aid) := by
    intro i hi
    rw [← hσ1, Equiv.Ops.MainEntryF4.read_alloc]
    split
    · exact ⟨_, rfl⟩
    · rename_i hn
      exact absurd (by rw [Z.toInt_ofInt, Equiv.Ops.MainEntryF4.alloc_bytes_len]; omega) hn
  obtain ⟨dv5, hv5⟩ : ∃ dv, atomVal (locals s1) (some i32)
      (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D5))) = some (DVALUE_Base dv) := ⟨_, rfl⟩
  obtain ⟨σ2, hst⟩ := RunHypF3Reach.store_base (DTYPE_I 32) dv5 σ1 addr aid hown
  have hrunS : RunsTo F (denote_instr ((IVoid 0, st5), mdS) (some va)) s1 () (σ2, s1.2) :=
    RunHypF3Reach.store_step F 0 i32 ptrT _ pE [al4] mdS _ s1 _ (addr, some [aid]) σ2 hv5 hlp
      (RunHypF3Reach.hal4 addr aid hdvd) hst
  cases hs with
  | refl => exact Or.inr (Or.inl ⟨addr, aid, rfl, hlp, h0, by push_cast at hnk; omega⟩)
  | step h2 hs =>
  obtain ⟨s2', log2, rfl, hr2, -⟩ :=
    AccessRangeSmall.vstep4_inv_ret rfl rfl ⟨_, RunHypF3Reach.RunsTo.vrun hrunS⟩ h2
  cases (RunHypF3Reach.RunsTo.det hr2 hrunS).2
  have hR2 := UBFreePrefixLockProofF4.reach4_step hR1 h2
  have hlp2 : Maps.lookup pId (locals ((σ2, s1.2) : FusedS)) = some pv := hlp
  -- the `call @wr9(ptr %p)`
  cases hs with
  | refl => exact Or.inr (Or.inr ⟨rfl, fun i c h id t anns he => by cases h; cases he⟩)
  | step h3 hs =>
  have hR3 := UBFreePrefixLockProofF4.reach4_step hR2 h3
  rcases h3 with ⟨⟨hv3, -⟩ | ⟨hl3, hok3⟩, -⟩
  rotate_left
  · exfalso
    cases hl3 with
    | intr _ i' c' _ _ _ _ _ n hc' hn =>
      obtain ⟨rfl, -⟩ := List.cons.inj hc'
      rw [libIntr_w9] at hn; cases hn
    | io _ i' c' _ _ _ _ _ _ _ _ _ _ _ _ hc' _ =>
      have := hok3 _ _ rfl (libIntr_w9 _)
      rw [GlueF4.libIO?_nil lower_decls] at this; cases this
  obtain ⟨s1c, dt, cc, fvc, args, kV, dfg, b0, rfl, hr, -, hm, hn, hb0⟩ :=
    RunHypF3Calls.vstep_call_inv rfl rfl hv3
  obtain ⟨rfl, id', t', f', as', anns', md', dvs', hi', -, -, hlf'⟩ :=
    CallPremData.callPrem_data FnF4PtrLocalProofExamples.setting_local hR2 rfl rfl hr
  cases hi'
  have hreal : VNormRunner.CallPrem F (denote_instr ((IId rId, callW9), mdC) (some va)) (σ2, s1.2) i32
      (anns_cconv ([] : List (annotation dtyp))) fvc
      (Equiv.Sim.Call.callArgs [((ptrT, pE), [])] [pv]) (Equiv.Sim.Call.callPost (IId rId) i32 [] mdC)
      (σ2, s1.2) := by
    intro T O r _ k
    exact Equiv.Sim.CallF4.VRun_call_to_event4 r (IId rId) i32 (string% "wr9") _ [] mdC (some va)
      hint_wr9 rfl rfl k _ [pv] fvc
      (by simp only [List.mapM_cons, List.mapM_nil]
          rw [show Equiv.Sim.LocalsLive4.atomVal4 (locals ((σ2, s1.2) : FusedS)) (globals ((σ2, s1.2) : FusedS))
            (some ptrT) pE = Maps.lookup pId (locals ((σ2, s1.2) : FusedS)) from rfl, hlp2]; rfl)
      hlf'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hwalk, -⟩ :=
    PrefixLockRealCallPrem.realCallPrem_reach4 FnF4PtrLocalProofExamples.setting_local hR2 rfl rfl hr
  obtain ⟨rfl, rfl, -, rfl, -⟩ := VNormRunner.vstep_call_real hr hreal hwalk
  have hk := PrefixLockCtxELock.callPrem_kont_unique hr hreal hwalk
  subst hk
  obtain ⟨rfl, rfl⟩ := UBFreePrefixLockCallTarget.call_target_unique_reach4 inF4_local corrP_local hR2 hm
    d0_mem hn (by rw [d0_name]; exact hlf') hb0 d0_find
  -- `@wr9`'s `store i32 9, ptr %p`
  have hlp3 : Maps.lookup pId (locals (callSt (σ2, s1.2) d0 (Equiv.Sim.Call.callArgs [((ptrT, pE), [])] [pv]))) =
      some pv := RunHypF3Callee.callSt_lookup_p d0_args _ ptrT pv
  obtain ⟨mdS9, mdL9, mdT9, hw9, htw9, hmdL9⟩ := w9_code
  have hx3c : (entryFrm d0 w9B0 (some (callVa (σ2, s1.2)))).code =
      ((IVoid 0, INSTR_Store (i32, c9) (ptrT, pE) [al4]), mdS9) ::
      [((IId xI, INSTR_Load i32 (ptrT, pE) [al4]), mdL9)] := hw9
  cases hs with
  | refl =>
    refine Or.inr (Or.inl ⟨addr, aid, ?_, hlp3, h0, by push_cast at hnk; omega⟩)
    unfold headAccess; rw [hx3c]
  | step h4 hs =>
  have hR4 := UBFreePrefixLockProofF4.reach4_step hR3 h4
  obtain ⟨w, hw⟩ : ∃ w, Equiv.Sim.LocalsLive4.atomVal4
      (locals (callSt (σ2, s1.2) d0 (Equiv.Sim.Call.callArgs [((ptrT, pE), [])] [pv])))
      (globals (callSt (σ2, s1.2) d0 (Equiv.Sim.Call.callArgs [((ptrT, pE), [])] [pv]))) (some i32) c9 =
      some w := ⟨_, rfl⟩
  have hst4 := FnF4AggI64RunHypPtr0.store_step (a := addr) (aid := aid) hx3c hw hlp3 h4
  obtain ⟨s4, log4, rfl⟩ := AccessRangeSmall.vstep4_drop hx3c rfl h4
  have hlp4 : Maps.lookup pId (locals s4) = some pv := by rw [hst4.1]; exact hlp3
  -- `@wr9`'s `load`
  cases hs with
  | refl => exact Or.inr (Or.inl ⟨addr, aid, rfl, hlp4, h0, by push_cast at hnk; omega⟩)
  | step h5 hs =>
  have hR5 := UBFreePrefixLockProofF4.reach4_step hR4 h5
  obtain ⟨s5, log5, rfl⟩ := AccessRangeSmall.vstep4_drop rfl rfl h5
  -- `@wr9`'s `ret`
  cases hs with
  | refl => exact Or.inr (Or.inr ⟨rfl, fun i c h => by cases h⟩)
  | step h6 hs =>
  have hR6 := UBFreePrefixLockProofF4.reach4_step hR5 h6
  rcases h6 with ⟨⟨hv6, -⟩ | ⟨hl6, -⟩, -⟩
  rotate_left
  · exfalso
    cases hl6 with
    | intr _ _ _ _ _ _ _ _ _ hc' => cases hc'
    | io _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' => cases hc'
  obtain ⟨v6, s62, s63, fm, rfl, -, -, hk6⟩ := RunHypF3Calls.vstep_ret_inv rfl _ _ _ _ htw9 hv6
  have hs63 := KVPostCallPost.runsTo_callPost_inr (IId rId) i32 [] mdC rfl rfl hmdC hk6
  subst hs63
  have hlp6 : Maps.lookup pId (locals (Equiv.Sim.Call.callWrite (IId rId) v6 (retSt (σ2, s1.2) s62 fm))) =
      some pv := by
    simp only [Equiv.Sim.Call.callWrite, locals_withLocals, locals_retSt]
    rw [RMLaw.lookup_add_ne _ _ rId_ne_pId]; exact hlp2
  -- `@main`'s `load`
  cases hs with
  | refl => exact Or.inr (Or.inl ⟨addr, aid, rfl, hlp6, h0, by push_cast at hnk; omega⟩)
  | step h7 hs =>
  obtain ⟨s7, log7, rfl⟩ := AccessRangeSmall.vstep4_drop rfl rfl h7
  -- the `add`
  cases hs with
  | refl => exact Or.inr (Or.inr ⟨rfl, fun i c h id t anns he => by cases h; cases he⟩)
  | step h8 hs =>
  obtain ⟨s8, log8, rfl⟩ := AccessRangeSmall.vstep4_drop rfl rfl h8
  -- the `ret`: no further step
  cases hs with
  | refl => exact Or.inr (Or.inr ⟨rfl, fun i c h => by cases h⟩)
  | step h9 _ => exact absurd h9 (AccessRangeSmall.vstep4_ret_nil rfl _ _ _ _ hterm)

/-! ## The two instances -/

set_option maxRecDepth 10000 in
/-- **`AccessInRange64` holds on `fn_call_ptr_local.ll`**: every access of the run (`@main`'s `store`
and `load`, `@wr9`'s `store` and `load`) goes through `%p`, `@main`'s `alloca i32` block at an
address in `[0, 100]`, so its 4 bytes are in `[0, 2^64)`. -/
theorem accessInRange64_local : Equiv.Whole.UBFreeF4.AccessInRange64 localP := by
  intro F x hR hB
  rcases local_good hR with ⟨hc, -, -⟩ | ⟨addr, aid, hA, hl, h0, h1⟩ | ⟨hn, -⟩
  · obtain ⟨_, _, _, _, _, _, _, hh, _⟩ := hB
    obtain ⟨mdA, mdS, mdC, mdL, mdO, mdT, hcode, -⟩ := main_code
    unfold headAccess at hh; simp only [withLogG] at hh; rw [hc, hcode] at hh; cases hh
  · obtain ⟨t, k, du, e, v, a', aid', hh, he, hp, hn⟩ := hB
    have hA' : headAccess (withLogG (lower localP) x) = some (i32, accAlign i32 [al4], ptrT, pE) := hA
    rw [hA'] at hh; cases hh
    have hev : EvalTo F (some ptrT) pE (withLogG (lower localP) x).st
        (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) :=
      fun r _ k => VRun_atom r _ _ k _ _ hl
    cases RunHypF3Reach.EvalTo.det hev he
    cases hp
    apply hn; simp only; rw [RunHypF3Reach.ss_i32]; omega
  · obtain ⟨_, _, _, _, _, _, _, hh, _⟩ := hB
    have hn' : headAccess (withLogG (lower localP) x) = none := hn
    rw [hn'] at hh; cases hh

set_option maxRecDepth 10000 in
/-- **`MemBound4` holds on `fn_call_ptr_local.ll`**: its only `alloca` is `@main`'s `alloca i32,
align 4`, at `@main`'s entry, where fewer than `82` bytes are live and the keys are below `96`. -/
theorem memBound4_local : Equiv.Whole.UBFreeF4.MemBound4 localP := by
  intro F x hR hB
  rcases local_good hR with ⟨hc, hkeys, hlive⟩ | ⟨addr, aid, hA, -⟩ | ⟨-, hno⟩
  · obtain ⟨id', t', anns', md', c', n, hh, hn, hno⟩ := hB
    obtain ⟨mdA, mdS, mdC, mdL, mdO, mdT, hcode, -⟩ := main_code
    simp only [withLogG] at hh hn hno
    rw [hc, hcode] at hh
    simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Alloca.injEq, instr_id.IId.injEq] at hh
    obtain ⟨⟨⟨rfl, rfl, rfl⟩, rfl⟩, rfl⟩ := hh
    have hn1 : n = 1 := by
      have := hn; unfold AllocaCount at this; exact this
    subst hn1
    apply hno
    have hsz : ((1 : N) * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat = 4 := by
      decide +kernel
    have hda : (declAlign i32 [al4]).toNat = 4 := by decide +kernel
    rw [hsz, hda]
    have hnk := Equiv.Ops.EntryBound.nextKey_le (Memory_stack_memory (state_memory_stack x.st.1)) 6
      (N.ofNat 4) (by decide) hkeys
    have e4 : (N.ofNat 4).toNat = 4 := rfl
    rw [e4] at hnk
    unfold AllocOk BV Equiv.Ops.PlaceOk.B nextAddr
    refine ⟨by decide, ?_, by decide, ?_⟩
    · show vlive x.st.1 + 4 ≤ 2 ^ 22 / 2; omega
    · push_cast at hnk ⊢; omega
  · obtain ⟨id', t', anns', md', c', n, hh, -⟩ := hB
    have hA' : headAccess x = some (i32, accAlign i32 [al4], ptrT, pE) := hA
    simp only [withLogG] at hh
    unfold headAccess at hA'; rw [hh] at hA'; cases hA'
  · obtain ⟨id', t', anns', md', c', n, hh, -⟩ := hB
    simp only [withLogG] at hh
    exact hno _ _ hh id' t' anns' rfl

end Equiv.Whole.FnF4PtrLocalKept
