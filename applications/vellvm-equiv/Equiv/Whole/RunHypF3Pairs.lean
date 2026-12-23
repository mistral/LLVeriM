import Equiv.Whole.RunHypF3Flags23
import Equiv.Whole.RunHypF3frExamples
/-!
# `RunHypF3` on the straight-line F3 pairs

`ExamplesRunF3`'s `agree_F3_X` take `GlueF3.RunHypF3 F3_XP` as a premise. This file proves it for
the pairs whose `@main` is one block of non-call instructions ending in `ret`, by inverting `Reach`
as `RunHypF3Flags23.runHypF3_flags23` does:
- `main0_entry` is `RunHypF3Flags23.f_entry` for any one-definition module whose `@main` takes no
  argument: the body starts with keys `< 64` and at most 36 live bytes;
- each `VStep` is inverted (`vstep_instr_inv`) and fixed by `RunsTo.det`; the `alloca`'s address
  is `next_key_with_alignment` (`alloca_al`), bounded by `EntryBound.nextKey_le`, so `AllocOk`
  holds, and its log entry is `⟨addr, Store_size, declAlign⟩`;
- each access is in range and aligned against that entry.

Pairs: `store_load`, `pun` (an `i32` store read back as its low `i8` through a `gep`) and
`partial_write` (an `i16` store at offset 4 of an `i64`, read back as the `i64`).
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
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.RunHypF3Reach Equiv.Whole.RunHypF3Ctl
open Equiv.Examples.P3dF3
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace Equiv.Whole.RunHypF3Pairs
open Equiv.Whole.RunHypF3Flags23 (size_eq_of_find quiet_head)

/-! ## The entry of a one-definition module whose `@main` takes no argument -/

open Vellvm.Utils.IntMaps in
theorem main0_entry {q : mcfg dtyp} {df : definition dtyp (cfg dtyp)} {b0 : block dtyp}
    (hdefs : q.m_definitions = [df]) (hdecls : q.m_declarations = []) (hglobals : q.m_globals = [])
    (hfind : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hlen : (df_args df).length = 0) {F : FTab} {fv : dvalue} {a : List (dtyp × dvalue)} {s0 : FusedS} {x0 : VPos}
    (hVE : VMainEntry q F fv a s0 x0) (hpin : EntryPin q s0)
    (hpa : ArgsPin a) : ∃ va s, x0 = ⟨entryFrm df b0 (some va), [], s, fun _ => none⟩ ∧
      (∀ k, IM.find k (Memory_stack_memory (state_memory_stack s.1)) ≠ none → k.toInt < 64) ∧
      vlive s.1 ≤ 36 := by
  obtain ⟨pa, rfl⟩ := hpa
  obtain ⟨df', b0', bs, vs, σ1, σ2, va, hdf, -, -, hb, hcomb, hA, hS, rfl⟩ := hVE
  rw [hdefs] at hdf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdf
  subst df'
  rw [hfind] at hb; cases hb
  have hc : combine_lists_varargs (df_args df) (Equiv.Sim.VInstr.mainArgs pa) = raise_ret ([], Equiv.Sim.VInstr.mainArgs pa) := by
    generalize df_args df = l at hlen
    match l, hlen with
    | [], _ => rfl
  rw [hc] at hcomb; cases hcomb
  refine ⟨va, _, rfl, ?_⟩
  -- the entry bounds
  have hprov : s0.1.state_provenance.toNat ≤ 3 := by
    have := hpin.2; rw [hdefs, hdecls, hglobals] at this; simpa using this
  obtain ⟨μ, hV⟩ := hpin.1
  have hlive : vlive s0.1 ≤ 24 := by
    have := hV.bound.live; unfold Equiv.Ops.LiveBound.VLive at this; unfold vlive; omega
  have hkeys : ∀ k, IM.find k (Memory_stack_memory (state_memory_stack s0.1)) ≠ none →
      k.toInt < 16 * ((3 : Nat) : Int) := by
    intro k hk; have := hpin.key_lt k hk; rw [hdefs, hdecls, hglobals] at this; simpa using this
  -- σ1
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
    exact (size_eq_of_find _ _ (fun k => by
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
  have hnk := Equiv.Ops.EntryBound.nextKey_le (Memory_stack_memory (pushMS s0.1.state_memory_stack)) 3 1 (by decide) hkeys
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
  · show vlive σ2 ≤ 36
    rw [hsz, ← hσ1]
    unfold vlive
    rw [Equiv.Bridge.allocStack_mem]
    have := Equiv.Ops.EntryBound.size_add_all_le (Vellvm.Semantics.Implementations.Memory.memory_bytes_to_bytes (some (Vellvm.Semantics.Interfaces.Provenance.next_provenance
      s0.1.state_provenance)) bytes) addr0 (Memory_stack_memory (pushMS s0.1.state_memory_stack))
    rw [Equiv.Sim.VInstr.memory_bytes_to_bytes_eq, List.length_map, hlen12] at this
    have hl : (IM.elements (Memory_stack_memory (pushMS s0.1.state_memory_stack))).length ≤ 24 := hlive
    rw [Equiv.Sim.VInstr.memory_bytes_to_bytes_eq]; exact Nat.le_trans this (by omega)

theorem nk8_le {A : Type} (mem : Vellvm.Utils.IntMaps.IM.t A)
    (hk : ∀ k, Vellvm.Utils.IntMaps.IM.find k mem ≠ none → k.toInt < 64) :
    (next_key_with_alignment mem 8).toInt ≤ 72 := by
  have := Equiv.Ops.EntryBound.nextKey_le mem 4 8 (by decide) (by intro k h; have := hk k h; push_cast; omega)
  have h8 : (8 : N).toNat = 8 := rfl
  rw [h8] at this; push_cast at this; omega

/-- The log entry of an `alloca i32, align 8` at `addr`. -/
def leP8 (addr : Z) : LogE :=
  ⟨addr, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32, declAlign i32 [al8]⟩

/-- **A 4-byte, 4-aligned access through `%p`** at offset 0 of `%p`'s logged `alloca i32, align 8`
block at `addr ≤ 72` is neither a bad access nor misaligned. -/
theorem access_ok8 {F : FTab} {x : VPos} (addr : Z) (aid : N)
    (hA : headAccess x = some (i32, accAlign i32 [al4], DTYPE_Base DTYPE_Pointer, pE))
    (hl : Maps.lookup pId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))))
    (hlog : x.log aid = some (leP8 addr)) (h0 : 0 ≤ addr.toInt) (h72 : addr.toInt ≤ 72) :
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
      revert hn; simp only [leP8, Int.sub_self]; decide +kernel
  · rintro ⟨t, k, du, e, v, a', aid', le, hh, he, hp, hle, hn⟩
    rw [hA] at hh; cases hh
    cases EvalTo.det hev he
    cases hp
    rw [hlog] at hle; cases hle
    apply hn; simp only [leP8, Int.sub_self]
    exact ⟨by decide +kernel, Int.dvd_zero _⟩

/-! ## `store_load.ll`

```
define i32 @main() {
  %p = alloca i32, align 8
  store i32 41, ptr %p, align 4
  %x = load i32, ptr %p, align 4
  %y = add i32 %x, 1
  ret i32 %y
}
```
-/

def slDf : definition dtyp (cfg dtyp) := F3_store_loadV.m_definitions[0]!
def slB0 : block dtyp := (blks (df_instrs slDf))[0]!
set_option maxRecDepth 10000 in
theorem sl_defs : F3_store_loadV.m_definitions = [slDf] := by unfold slDf F3_store_loadV; rfl
theorem sl_decls : F3_store_loadV.m_declarations = [] := by decide +kernel
theorem sl_globals : F3_store_loadV.m_globals = [] := by decide +kernel

abbrev xI : raw_id := Name (string% "x")
abbrev yI : raw_id := Name (string% "y")
abbrev c41 : exp dtyp := EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1.D4))
abbrev opY : exp dtyp := OP_IBinop (ibinop.Add false false) i32 (EXP_Ident (ID_Local xI))
  (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1)))

set_option maxRecDepth 10000 in
theorem sl_facts : RM.find (init (df_instrs slDf)) (ocfg_map (blks (df_instrs slDf))) = some slB0 ∧
    (df_args slDf).length = 0 ∧ ∃ mdA mdS mdL mdY mdT,
    blk_code slB0 = [((IId pId, INSTR_Alloca i32 [al8]), mdA),
      ((IVoid 0, INSTR_Store (i32, c41) (DTYPE_Base DTYPE_Pointer, pE) [al4]), mdS),
      ((IId xI, INSTR_Load i32 (DTYPE_Base DTYPE_Pointer, pE) [al4]), mdL),
      ((IId yI, INSTR_Op opY), mdY)] ∧
    blk_term slB0 = ((IVoid 1, TERM_Ret (i32, EXP_Ident (ID_Local yI))), mdT) :=
  ⟨rfl, rfl, _, _, _, _, _, rfl, rfl⟩

/-- **`RunHypF3` holds on `store_load.ll`** at every position `Reach` admits. -/
theorem runHypF3_store_load : GlueF3.RunHypF3 F3_store_loadP := by
  have key : ∀ F x, Reach F3_store_loadP F x → ¬ Bad F x := by
    intro F x hx
    obtain ⟨fv, a, s0, x0, -, hVE, hs, hpin, hpa⟩ := hx
    rw [lower_F3_store_load] at hVE hs hpin
    replace hs := hs.vsteps
    obtain ⟨hfind, hlen, mdA, mdS, mdL, mdY, mdT, hcode, hterm⟩ := sl_facts
    obtain ⟨va, s, rfl, hkeys, hlive⟩ := main0_entry sl_defs sl_decls sl_globals hfind hlen hVE hpin hpa
    have hss : ((1 : N) * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat = 4 := by decide +kernel
    have hda : (declAlign i32 [al8]).toNat = 8 := by decide +kernel
    -- the alloca
    have hAl := alloca_al i32 8 s.1 rfl
    generalize haddr : next_key_with_alignment s.1.state_memory_stack.Memory_stack_memory 8 = addr at hAl
    have hpos : 0 < addr.toInt := haddr ▸ Equiv.Sim.VMainF1.next_key_pos _ _
    have h72 : addr.toInt ≤ 72 := haddr ▸ nk8_le _ hkeys
    have hdvd : (8:Int) ∣ addr.toInt := haddr ▸ RunHypF3frExamples.nk_dvd8 _
    generalize haid : Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance = aid at hAl
    generalize hσ1 : Equiv.Bridge.VState.allocStack _ aid addr
      (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes i32))) = σ1 at hAl
    let pv : dvalue := DVALUE_Base (DVALUE_Pointer (addr, some [aid]))
    let s1 := withLocals (σ1, s.2) (Maps.add pId pv (locals s))
    have hrunA : ∀ va, RunsTo F (denote_instr ((IId pId, INSTR_Alloca i32 [al8]), mdA) va) s () s1 :=
      fun va => alloca_step F pId i32 [al8] mdA va rfl s σ1 pv hAl
    have hlp : Maps.lookup pId (locals s1) = some pv := RMLaw.lookup_add_eq _ _ _
    have hc0 : slB0.blk_code = ((IId pId, INSTR_Alloca i32 [al8]), mdA) ::
        [((IVoid 0, INSTR_Store (i32, c41) (DTYPE_Base DTYPE_Pointer, pE) [al4]), mdS),
         ((IId xI, INSTR_Load i32 (DTYPE_Base DTYPE_Pointer, pE) [al4]), mdL),
         ((IId yI, INSTR_Op opY), mdY)] := hcode
    -- position 0: the alloca
    cases hs with
    | refl =>
      refine fun hb => ?_
      rcases hb with hb | hb | hb | hb
      · exact not_badAccess_of_none (headAccess_none_of_alloca hc0) hb
      · exact not_badInbounds_of_head hc0 (by intros; simp) hb
      · exact not_badAlign_of_none (headAccess_none_of_alloca hc0) hb
      · obtain ⟨id, t, anns, md, c, n, h', hn, hno⟩ := hb
        rw [show (entryFrm slDf slB0 (some va)).code = slB0.blk_code from rfl, hc0] at h'; cases h'
        have hn1 : n = 1 := hn
        subst hn1
        apply hno
        rw [hss, hda]
        have ha : nextAddr s.1 8 ≤ 72 := by
          unfold nextAddr; rw [show N.ofNat 8 = (8 : N) from rfl, haddr]; exact h72
        show AllocOk (vlive s.1) 4 8 (nextAddr s.1 8)
        unfold AllocOk BV Equiv.Ops.PlaceOk.B; omega
    | step h1 hs =>
    obtain ⟨s1', log1, rfl, hr1, hl1⟩ := vstep_instr_inv hc0 rfl h1
    cases (RunsTo.det hr1 (hrunA _)).2
    have hlog1 : log1 aid = some (leP8 addr) := by
      obtain ⟨n, v, base, aid', hn, hv, hp, rfl⟩ := hl1
      have hn1 : n = 1 := hn
      subst hn1
      rw [hlp] at hv; cases hv; cases hp
      simp [leP8]
    -- the store
    have hown : ∀ i < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat,
        ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ1) (Z.ofInt (addr.toInt + i)) = some (mb, some aid) := by
      intro i hi
      rw [← hσ1, Equiv.Ops.MainEntryF4.read_alloc]
      split
      · exact ⟨_, rfl⟩
      · rename_i hn
        exact absurd (by rw [Z.toInt_ofInt, Equiv.Ops.MainEntryF4.alloc_bytes_len]; omega) hn
    obtain ⟨dv41, hv41⟩ : ∃ dv, atomVal (locals s1) (some i32) c41 = some (DVALUE_Base dv) := ⟨_, rfl⟩
    obtain ⟨σ2, hst⟩ := store_base (DTYPE_I 32) dv41 σ1 addr aid hown
    have hrunS : ∀ va, RunsTo F (denote_instr ((IVoid 0, INSTR_Store (i32, c41) (DTYPE_Base DTYPE_Pointer, pE) [al4]), mdS) va)
        s1 () (σ2, s1.2) := fun va =>
      store_step F 0 i32 _ _ pE [al4] mdS va s1 _ (addr, some [aid]) σ2 hv41 hlp
        (hal4 addr aid (Int.dvd_trans (by decide) hdvd)) hst
    -- position 1: the store
    cases hs with
    | refl =>
      refine fun hb => ?_
      rcases hb with hb | hb | hb | hb
      · exact (access_ok8 addr aid rfl hlp hlog1 (by omega) h72).1 hb
      · exact not_badInbounds_of_head rfl (by intros; simp) hb
      · exact (access_ok8 addr aid rfl hlp hlog1 (by omega) h72).2 hb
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
      · exact (access_ok8 addr aid rfl hlp hlog1 (by omega) h72).1 hb
      · exact not_badInbounds_of_head rfl (by intros; simp) hb
      · exact (access_ok8 addr aid rfl hlp hlog1 (by omega) h72).2 hb
      · exact not_badBound_of_head rfl (by intros; simp) hb
    | step h3 hs =>
    obtain ⟨s3, log3, rfl, -, -⟩ := vstep_instr_inv rfl rfl h3
    -- position 3: the add
    cases hs with
    | refl => exact quiet_head rfl rfl
    | step h4 hs =>
    obtain ⟨s4, log4, rfl, -, -⟩ := vstep_instr_inv rfl rfl h4
    -- position 4: the `ret`; no further step
    cases hs with
    | refl => exact not_bad_of_quiet (fun i c h => by cases h)
    | step h5 _ => exact absurd h5 (vstep_ret_nil rfl _ _ _ _ hterm)
  exact ⟨fun F x hx hb => key F x hx (.inl hb), fun F x hx hb => key F x hx (.inr (.inl hb)),
    fun F x hx hb => key F x hx (.inr (.inr (.inl hb))), fun F x hx hb => key F x hx (.inr (.inr (.inr hb)))⟩

/-! ## Generic steps: `alloca`, in-range access, one-index `gep` -/

/-- **An `alloca` within the budget is not `Bad`.** -/
theorem alloca_ok {F : FTab} {x : VPos} {id : raw_id} {dt : dtyp} {anns : List (annotation dtyp)}
    {md : List (metadata dtyp)} {c : code dtyp}
    (h : x.top.code = ((IId id, INSTR_Alloca dt anns), md) :: c)
    (hn : Vellvm.Utils.ListUtil.find_option ann_num_elements anns = none)
    (hok : AllocOk (vlive x.st.1) (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat
      (declAlign dt anns).toNat (nextAddr x.st.1 (declAlign dt anns).toNat)) : ¬ Bad F x := by
  rintro (hb | hb | hb | hb)
  · exact not_badAccess_of_none (headAccess_none_of_alloca h) hb
  · exact not_badInbounds_of_head h (by intros; simp) hb
  · exact not_badAlign_of_none (headAccess_none_of_alloca h) hb
  · obtain ⟨id', t, anns', md', c', n, h', hc, hno⟩ := hb
    rw [h] at h'; cases h'
    unfold AllocaCount at hc; rw [hn] at hc
    subst hc
    apply hno; simpa using hok

/-- **A load or store through a local pointer**, in range and aligned against its logged
allocation, is neither a bad access nor misaligned. -/
theorem access_okG {F : FTab} {x : VPos} {t : dtyp} {k : N} {pid : raw_id} (a : Z) (aid : N) (le : LogE)
    (hA : headAccess x = some (t, k, DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local pid)))
    (hl : Maps.lookup pid (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))))
    (hlog : x.log aid = some le) (h0 : 0 ≤ a.toInt)
    (hhi : a.toInt + ((Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat : Int) ≤ 2 ^ 64)
    (hin : inAlloc (a.toInt - le.base.toInt) (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat
      le.size.toNat = true)
    (hal : k.toNat ∣ le.align.toNat ∧ (k.toNat : Int) ∣ a.toInt - le.base.toInt) :
    ¬ BadAccess F x ∧ ¬ BadAlign F x := by
  have hev : EvalTo F (some (DTYPE_Base DTYPE_Pointer)) (EXP_Ident (ID_Local pid)) x.st
      (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) :=
    fun r _ k => VRun_atom r _ _ k _ _ hl
  refine ⟨?_, ?_⟩
  · rintro (⟨t', k', du, e, v, a', aid', hh, he, hp, hn⟩ | ⟨t', k', du, e, v, a', aid', le', hh, he, hp, hle, hn⟩)
    · rw [hA] at hh; cases hh
      cases EvalTo.det hev he
      cases hp
      exact hn ⟨h0, hhi⟩
    · rw [hA] at hh; cases hh
      cases EvalTo.det hev he
      cases hp
      rw [hlog] at hle; cases hle
      rw [hin] at hn; cases hn
  · rintro ⟨t', k', du, e, v, a', aid', le', hh, he, hp, hle, hn⟩
    rw [hA] at hh; cases hh
    cases EvalTo.det hev he
    cases hp
    rw [hlog] at hle; cases hle
    exact hn hal

/-- **`access_okG` as `¬ Bad`**: a load or store head is never a `gep` or an `alloca`. -/
theorem access_bad_ok {F : FTab} {x : VPos} {t : dtyp} {k : N} {pid : raw_id} (a : Z) (aid : N) (le : LogE)
    (hA : headAccess x = some (t, k, DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local pid)))
    (hl : Maps.lookup pid (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))))
    (hlog : x.log aid = some le) (h0 : 0 ≤ a.toInt)
    (hhi : a.toInt + ((Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat : Int) ≤ 2 ^ 64)
    (hin : inAlloc (a.toInt - le.base.toInt) (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat
      le.size.toNat = true)
    (hal : k.toNat ∣ le.align.toNat ∧ (k.toNat : Int) ∣ a.toInt - le.base.toInt) : ¬ Bad F x := by
  have hok := access_okG (F := F) a aid le hA hl hlog h0 hhi hin hal
  rintro (hb | hb | hb | hb)
  · exact hok.1 hb
  · obtain ⟨id, fl, t', du, e, idxs, md, c', h'⟩ := badInbounds_head hb
    unfold headAccess at hA; rw [h'] at hA; cases hA
  · exact hok.2 hb
  · obtain ⟨id, t', anns, md, c', n, h', -⟩ := hb
    unfold headAccess at hA; rw [h'] at hA; cases hA

/-- The bytes `[off, off + n)` of a fresh `alloca dt` block at `addr` are owned by its `aid`. -/
theorem owned_alloc (σ : Equiv.Bridge.VState) (aid : N) (addr a : Z) (dt : dtyp) (off n : Nat)
    (ha : a.toInt = addr.toInt + off)
    (h : off + n ≤ (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat) :
    ∀ i < n, ∃ mb, read_byte_raw_mem (Equiv.Ops.memV (Equiv.Bridge.VState.allocStack
      { state_memory_stack := σ.state_memory_stack, state_provenance := aid } aid addr
      (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes dt)))))
      (Z.ofInt (a.toInt + i)) = some (mb, some aid) := by
  intro i hi
  rw [Equiv.Ops.MainEntryF4.read_alloc]
  split
  · exact ⟨_, rfl⟩
  · rename_i hn
    exact absurd (by rw [Z.toInt_ofInt, Equiv.Ops.MainEntryF4.alloc_bytes_len]; omega) hn

/-- A `store` keeps every byte's owner. -/
theorem owned_store {dt : dtyp} {p v : dvalue} {σ σ' : state}
    (h : memM_interp (E := MCFGEbot) (handle_memoryM (Store dt p v)) σ = Ret (σ', ())) (aid : N) (z : Z)
    (ho : ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ) z = some (mb, some aid)) :
    ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ') z = some (mb, some aid) := by
  have hk : Equiv.Ops.KeepsOwn (handle_memoryM (Store dt p v)) := by
    simp only [handle_memoryM]; keeps_own
  have e := (hk σ σ' () (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp h)).2 z
  obtain ⟨mb, hm⟩ := ho
  unfold Equiv.Ops.memV at hm e ⊢
  rw [hm] at e
  cases h' : read_byte_raw_mem (Memory_stack_memory (state_memory_stack σ')) z with
  | none => rw [h'] at e; cases e
  | some p => rw [h'] at e; obtain ⟨mb', o⟩ := p; simp at e; subst e; exact ⟨mb', rfl⟩

/-- `assert_alignment` through `[align c]` passes at a `k`-aligned address. -/
theorem halK (addr : Z) (pr : _) (c : int_syntax) (k : N)
    (hk : Z.to_N (Vellvm.Semantics.Attributes.denote_int_syntax c) = k) (h : (k.toNat : Int) ∣ addr.toInt)
    (msg : string) :
    Vellvm.Semantics.Attributes.assert_alignment (DVALUE_Base (DVALUE_Pointer (addr, pr))) [ANN_align c] msg = raise_ret () := by
  have ha : Vellvm.Semantics.Interfaces.Pointer.ptr_aligned_to ((addr, pr) : Vellvm.Semantics.Interfaces.Pointer.ptr) k = true := by
    unfold Vellvm.Semantics.Interfaces.Pointer.ptr_aligned_to
    simp only [Bool.or_eq_true]; right
    rw [Equiv.Bridge.Num.Z_eqb_toInt, beq_iff_eq, Equiv.Bridge.Num.Z_modulo_toInt_of_nonneg _ _ (by rw [Equiv.Bridge.Num.Z_of_N_toInt]; omega)]
    show addr.toInt % (Z.of_N k).toInt = (0 : Z).toInt
    rw [Equiv.Bridge.Num.Z_of_N_toInt]
    exact Int.emod_eq_zero_of_dvd h
  unfold Vellvm.Semantics.Attributes.assert_alignment Vellvm.Semantics.Attributes.assert_aligned_to
  simp only [Vellvm.Utils.ListUtil.find_option, ann_align]
  show (if _ then _ else _) = _
  rw [hk]; simp only [ha, ite_true]; rfl

open Vellvm.Semantics.Operations.Gep in
/-- A one-step `gep_steps` result with index `n` and stride 1, checked by `decide`. -/
def isSteps1 (n : Int) : EOUP (List (Z × Z)) → Bool
  | raise_ret (some [(k, sz)]) => k.toInt == n && sz.toInt == 1
  | _ => false

theorem steps1_of (n : Int) (r : EOUP (List (Z × Z))) (h : isSteps1 n r = true) :
    ∃ k sz : Z, r = raise_ret (some [(k, sz)]) ∧ k.toInt = n ∧ sz.toInt = 1 := by
  match r, h with
  | raise_ret (some [(k, sz)]), h =>
    simp only [isSteps1, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨k, sz, rfl, h.1, h.2⟩

open Vellvm.Semantics.Operations.Gep in
/-- **A one-index `gep` at a small non-negative offset** from a nonzero address below `1000`. -/
theorem gep1 (fl : gep_flags) (t : dtyp) (dv : dvalue) (k sz : Z) (addr : Z) (pr : _)
    (hst : gep_steps t [dv] = raise_ret (some [(k, sz)])) (ht : gep_trunc_violated fl [dv] = false)
    (hk : 0 ≤ k.toInt) (hsz : sz.toInt = 1) (hkb : k.toInt ≤ 1000)
    (h0 : 0 < addr.toInt) (h1 : addr.toInt ≤ 1000) :
    ∃ a', a'.toInt = addr.toInt + k.toInt ∧
      eval_gep fl t (DVALUE_Base (DVALUE_Pointer (addr, pr))) [dv] =
        raise_ret (DVALUE_Base (DVALUE_Pointer (a', pr))) := by
  have e := Equiv.Ops.eval_gep_steps fl t (addr, pr) [dv] _ hst
  have ham : addr % Z.pow 2 gep_index_bits = addr := by
    apply Equiv.Bridge.Num.Z_toInt_inj
    have e : addr % Z.pow 2 gep_index_bits = Z.modulo addr (Z.pow 2 gep_index_bits) := rfl
    rw [e, Equiv.Bridge.Num.Z_modulo_toInt_of_nonneg _ _ (by rw [Equiv.Ops.pow64_toInt']; omega), Equiv.Ops.pow64_toInt']
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hs : ∀ s ∈ ([(k, sz)] : List (Z × Z)), s.1.toInt = k.toInt ∧ s.2.toInt = 1 := by
    intro s hs; simp at hs; subst hs; exact ⟨rfl, hsz⟩
  have hp : ∀ j ≤ ([(k, sz)] : List (Z × Z)).length, (0:Int) ≤ (0 : Z).toInt + Equiv.Ops.vsum (([(k, sz)] : List (Z × Z)).take j) ∧
      (0 : Z).toInt + Equiv.Ops.vsum (([(k, sz)] : List (Z × Z)).take j) ≤ k.toInt := by
    intro j hj
    simp only [List.length_cons, List.length_nil] at hj
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
    · simp only [List.take, Equiv.Ops.vsum, List.map, List.sum_nil]
      exact ⟨by decide, by show (0:Z).toInt + 0 ≤ _; have : (0:Z).toInt = 0 := rfl; omega⟩
    · simp only [List.take, Equiv.Ops.vsum, List.map, List.sum_cons, List.sum_nil, hsz]
      have : (0:Z).toInt = 0 := rfl
      constructor <;> omega
  have hnusw := Equiv.Ops.nusw_ok_true [(k, sz)] addr 0 0 k.toInt
    (fun s hs' => by have := hs s hs'; omega) hp (by omega) (by omega) (by omega) (by omega) (by omega)
  have hnuw := Equiv.Ops.nuw_ok_true [(k, sz)] addr 0 0 k.toInt
    (fun s hs' => by have := hs s hs'; omega) hp (by decide) (by omega) (by omega) (by omega)
  have hviol : gep_flags_violated fl addr [(k, sz)] = false := by
    have hne : Z.eqb addr 0 = false := by
      rw [Equiv.Bridge.Num.Z_eqb_toInt]; simp only [beq_eq_false_iff_ne]; show addr.toInt ≠ 0; omega
    simp only [gep_flags_violated, ham, hnusw, hnuw, hne, Bool.not_true, Bool.and_false, Bool.or_false,
      Bool.false_and, Bool.false_or]
  rw [hviol, ht] at e
  refine ⟨_, ?_, e⟩
  show (addr + gep_offset [(k, sz)]).toInt = _
  rw [Z.toInt_add', Equiv.Ops.gep_offset_toInt]; simp [Equiv.Ops.vsum, hsz]

open Vellvm.Semantics.Operations.Gep in
/-- **The `gep` step** `%dst = getelementptr fl t, ptr %src, it c` for a constant index `c`. -/
theorem gep1_step (F : FTab) (dst src : raw_id) (fl : gep_flags) (t it : dtyp) (c : exp dtyp)
    (md : List (metadata dtyp)) (va : Option _) (s : FusedS) (dv : dvalue)
    (hc : ∀ l, atomVal l (some it) c = some dv) (k sz : Z)
    (hst : gep_steps t [dv] = raise_ret (some [(k, sz)])) (ht : gep_trunc_violated fl [dv] = false)
    (hk : 0 ≤ k.toInt) (hsz : sz.toInt = 1) (hkb : k.toInt ≤ 1000)
    (a : Z) (pr : _) (hx : Maps.lookup src (locals s) = some (DVALUE_Base (DVALUE_Pointer (a, pr))))
    (h0 : 0 < a.toInt) (h1 : a.toInt ≤ 1000) :
    ∃ a', a'.toInt = a.toInt + k.toInt ∧
      RunsTo F (denote_instr ((IId dst, INSTR_Op (OP_GetElementPtr fl t (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local src)) [(it, c)])), md) va) s ()
        (withLocals s (Maps.add dst (DVALUE_Base (DVALUE_Pointer (a', pr))) (locals s))) := by
  obtain ⟨a', ha', hg⟩ := gep1 fl t dv k sz a pr hst ht hk hsz hkb h0 h1
  refine ⟨a', ha', ?_⟩
  intro T O r _ kk
  rw [denote_instr_op, bind_bind, denote_exp'_gep, bind_bind]
  refine (VRun_atom r (some (DTYPE_Base DTYPE_Pointer)) (EXP_Ident (ID_Local src)) _ s _ hx).trans ?_
  simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l]
  refine (VRun_atom r _ _ _ s _ (hc _)).trans ?_
  rw [hg, VRun_EOU_ret, lwrite_eq, bind_vis]
  refine (r.write _ _ _ s).trans (.of_eq ?_)
  simp only [bind_ret_l]

open Vellvm.Semantics.Operations.Gep in
/-- **That `gep` is not `Bad`** when its base is the start of its logged allocation and the offset
stays within it. -/
theorem gep1_ok {F : FTab} {x : VPos} {dst src : raw_id} {fl : gep_flags} {t it : dtyp} {c : exp dtyp}
    {md : List (metadata dtyp)} {cd : code dtyp} {dv : dvalue}
    (h : x.top.code = ((IId dst, INSTR_Op (OP_GetElementPtr fl t (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local src)) [(it, c)])), md) :: cd)
    (hc : ∀ l, atomVal l (some it) c = some dv) (k sz : Z)
    (hst : gep_steps t [dv] = raise_ret (some [(k, sz)]))
    (hk : 0 ≤ k.toInt) (hsz : sz.toInt = 1) (hkb : k.toInt < 2 ^ 63)
    (a : Z) (aid : N) (le : LogE)
    (hx : Maps.lookup src (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))))
    (hlog : x.log aid = some le) (hbase : le.base = a) (hin : k.toInt ≤ le.size.toNat) : ¬ Bad F x := by
  have hacc : headAccess x = none := by unfold headAccess; rw [h]
  have hev : EvalTo F (some (DTYPE_Base DTYPE_Pointer)) (EXP_Ident (ID_Local src)) x.st
      (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) := fun r _ k => VRun_atom r _ _ k _ _ hx
  rintro (hb | hb | hb | hb)
  · exact not_badAccess_of_none hacc hb
  · rcases hb with ⟨id, fl', t', du, e, idxs, md', c', v, vs, b, aid', le', steps, h', -, he, hp, hle, hlen, hidx, hst', hin'⟩ |
        ⟨id, fl', t', du, e, idxs, md', c', b, vs, steps, h', -, he, -⟩
    · rw [h] at h'; cases h'
      cases EvalTo.det hev he
      cases hp
      have hle' : x.log aid = some le' := hle
      rw [hlog] at hle'; cases hle'
      obtain _ | ⟨w, _ | ⟨w', vs⟩⟩ := vs <;> simp at hlen
      have hw : EvalTo F (some it) c x.st w := hidx (it, c) w (by simp)
      have hw' : EvalTo F (some it) c x.st dv := fun r _ k => VRun_atom r _ _ k _ _ (hc _)
      cases EvalTo.det hw' hw
      rw [hst] at hst'; cases hst'
      revert hin'
      subst hbase
      simp [gepInObject, psums, hsz]
      omega
    · rw [h] at h'; cases h'
      have e := EvalTo.det hev he
      simp [Equiv.Ops.vptr] at e
      have e2 := congrArg Prod.snd e
      injection e2 with e3
      cases e3
  · exact not_badAlign_of_none hacc hb
  · exact not_badBound_of_head h (by intros; simp) hb

/-! ## `pun.ll` -/

def pnDf : definition dtyp (cfg dtyp) := F3_punV.m_definitions[0]!
def pnB0 : block dtyp := (blks (df_instrs pnDf))[0]!
set_option maxRecDepth 10000 in
theorem pn_defs : F3_punV.m_definitions = [pnDf] := by unfold pnDf F3_punV; rfl
theorem pn_decls : F3_punV.m_declarations = [] := by decide +kernel
theorem pn_globals : F3_punV.m_globals = [] := by decide +kernel

abbrev qI : raw_id := Name (string% "q")
abbrev bI : raw_id := Name (string% "b")
abbrev rI : raw_id := Name (string% "r")
abbrev i8 : dtyp := DTYPE_Base (DTYPE_I 8)
abbrev i64 : dtyp := DTYPE_Base (DTYPE_I 64)
abbrev al1 : annotation dtyp := ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1))
abbrev ptrT : dtyp := DTYPE_Base DTYPE_Pointer
abbrev qE : exp dtyp := EXP_Ident (ID_Local qI)
abbrev cPun : exp dtyp := EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D6.D9.D8.D9.D1.D4.D5.D0.D3))
abbrev c1 : exp dtyp := EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1))
abbrev flIb : gep_flags := { gep_inbounds := true, gep_nusw := false, gep_nuw := false }
abbrev opQ1 : exp dtyp := OP_GetElementPtr flIb i8 (ptrT, pE) [(i64, c1)]
abbrev opR : exp dtyp := OP_Conversion (CONV_Pure (Zext false)) i8 (EXP_Ident (ID_Local bI)) i32

def dv1 : dvalue := DVALUE_Base (DVALUE_I 64 (Vellvm.Semantics.VellvmIntegers.repr
  (Vellvm.Semantics.Attributes.denote_int_syntax (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1)))))
theorem atom_c1 (l : Vellvm.Semantics.Handlers.Local.local_env) : atomVal l (some i64) c1 = some dv1 := rfl

set_option maxRecDepth 10000 in
theorem pn_facts : RM.find (init (df_instrs pnDf)) (ocfg_map (blks (df_instrs pnDf))) = some pnB0 ∧
    (df_args pnDf).length = 0 ∧ ∃ mdA mdS mdG mdL mdR mdT,
    blk_code pnB0 = [((IId pId, INSTR_Alloca i32 [al8]), mdA),
      ((IVoid 0, INSTR_Store (i32, cPun) (ptrT, pE) [al4]), mdS),
      ((IId qI, INSTR_Op opQ1), mdG),
      ((IId bI, INSTR_Load i8 (ptrT, qE) [al1]), mdL),
      ((IId rI, INSTR_Op opR), mdR)] ∧
    blk_term pnB0 = ((IVoid 1, TERM_Ret (i32, EXP_Ident (ID_Local rI))), mdT) :=
  ⟨rfl, rfl, _, _, _, _, _, _, rfl, rfl⟩

/-- **`RunHypF3` holds on `pun.ll`** at every position `Reach` admits. -/
theorem runHypF3_pun : GlueF3.RunHypF3 F3_punP := by
  have key : ∀ F x, Reach F3_punP F x → ¬ Bad F x := by
    intro F x hx
    obtain ⟨fv, a, s0, x0, -, hVE, hs, hpin, hpa⟩ := hx
    rw [lower_F3_pun] at hVE hs hpin
    replace hs := hs.vsteps
    obtain ⟨hfind, hlen, mdA, mdS, mdG, mdL, mdR, mdT, hcode, hterm⟩ := pn_facts
    obtain ⟨va, s, rfl, hkeys, hlive⟩ := main0_entry pn_defs pn_decls pn_globals hfind hlen hVE hpin hpa
    -- the alloca
    have hAl := alloca_al i32 8 s.1 rfl
    generalize haddr : next_key_with_alignment s.1.state_memory_stack.Memory_stack_memory 8 = addr at hAl
    have hpos : 0 < addr.toInt := haddr ▸ Equiv.Sim.VMainF1.next_key_pos _ _
    have h72 : addr.toInt ≤ 72 := haddr ▸ nk8_le _ hkeys
    have hdvd : (8:Int) ∣ addr.toInt := haddr ▸ RunHypF3frExamples.nk_dvd8 _
    generalize haid : Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance = aid at hAl
    generalize hσ1 : Equiv.Bridge.VState.allocStack _ aid addr
      (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes i32))) = σ1 at hAl
    let pv : dvalue := DVALUE_Base (DVALUE_Pointer (addr, some [aid]))
    let s1 := withLocals (σ1, s.2) (Maps.add pId pv (locals s))
    have hrunA : ∀ va, RunsTo F (denote_instr ((IId pId, INSTR_Alloca i32 [al8]), mdA) va) s () s1 :=
      fun va => alloca_step F pId i32 [al8] mdA va rfl s σ1 pv hAl
    have hlp : Maps.lookup pId (locals s1) = some pv := RMLaw.lookup_add_eq _ _ _
    have hc0 : (entryFrm pnDf pnB0 (some va)).code = ((IId pId, INSTR_Alloca i32 [al8]), mdA) ::
        [((IVoid 0, INSTR_Store (i32, cPun) (ptrT, pE) [al4]), mdS),
         ((IId qI, INSTR_Op opQ1), mdG),
         ((IId bI, INSTR_Load i8 (ptrT, qE) [al1]), mdL),
         ((IId rI, INSTR_Op opR), mdR)] := hcode
    -- position 0: the alloca
    cases hs with
    | refl =>
      refine alloca_ok hc0 rfl ?_
      have ha : nextAddr s.1 8 ≤ 72 := by
        unfold nextAddr; rw [show N.ofNat 8 = (8 : N) from rfl, haddr]; exact h72
      rw [show (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat = 4 by decide +kernel,
        show (declAlign i32 [al8]).toNat = 8 by decide +kernel]
      show AllocOk (vlive s.1) 4 8 (nextAddr s.1 8)
      unfold AllocOk BV Equiv.Ops.PlaceOk.B; omega
    | step h1 hs =>
    obtain ⟨s1', log1, rfl, hr1, hl1⟩ := vstep_instr_inv hc0 rfl h1
    cases (RunsTo.det hr1 (hrunA _)).2
    have hlog1 : log1 aid = some (leP8 addr) := by
      obtain ⟨n, v, base, aid', hn, hv, hp, rfl⟩ := hl1
      have hn1 : n = 1 := hn
      subst hn1
      rw [hlp] at hv; cases hv; cases hp
      simp [leP8]
    -- the store
    have hown := owned_alloc s.1 aid addr addr i32 0 4 (by simp) (by decide +kernel)
    rw [hσ1] at hown
    obtain ⟨dvS, hvS⟩ : ∃ dv, atomVal (locals s1) (some i32) cPun = some (DVALUE_Base dv) := ⟨_, rfl⟩
    obtain ⟨σ2, hst⟩ := store_base (DTYPE_I 32) dvS σ1 addr aid (fun i hi => hown i (by
      have : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (DTYPE_Base (DTYPE_I 32))).toNat = 4 := by
        decide +kernel
      omega))
    have hrunS : ∀ va, RunsTo F (denote_instr ((IVoid 0, INSTR_Store (i32, cPun) (ptrT, pE) [al4]), mdS) va)
        s1 () (σ2, s1.2) := fun va =>
      store_step F 0 i32 _ _ pE [al4] mdS va s1 _ (addr, some [aid]) σ2 hvS hlp
        (hal4 addr aid (Int.dvd_trans (by decide) hdvd)) hst
    -- position 1: the store
    cases hs with
    | refl =>
      exact access_bad_ok addr aid (leP8 addr) rfl hlp hlog1 (by omega)
        (by rw [ss_i32]; omega) (by simp only [leP8, Int.sub_self]; decide +kernel)
        (by simp only [leP8, Int.sub_self]; exact ⟨by decide +kernel, Int.dvd_zero _⟩)
    | step h2 hs =>
    obtain ⟨s2', log2, rfl, hr2, hl2⟩ := vstep_instr_inv rfl rfl h2
    cases (RunsTo.det hr2 (hrunS _)).2
    have hlog2 : log2 = _ := hl2
    subst hlog2
    -- position 2: the gep
    obtain ⟨k, sz, hst1, hk, hsz⟩ := steps1_of 1 _ (by decide +kernel : isSteps1 1
      (Vellvm.Semantics.Operations.Gep.gep_steps i8 [dv1]) = true)
    have hlp2 : Maps.lookup pId (locals (σ2, s1.2)) = some pv := hlp
    obtain ⟨a', ha', hrunG⟩ := gep1_step F qI pId flIb i8 i64 c1 mdG (some va) (σ2, s1.2) dv1 atom_c1 k sz hst1
      (by decide +kernel) (by omega) hsz (by omega) addr (some [aid]) hlp2 hpos (by omega)
    cases hs with
    | refl =>
      exact gep1_ok rfl atom_c1 k sz hst1 (by omega) hsz (by omega) addr aid (leP8 addr) hlp2 hlog1 rfl
        (by rw [hk]; simp only [leP8]; decide +kernel)
    | step h3 hs =>
    obtain ⟨s3', log3, rfl, hr3, hl3⟩ := vstep_instr_inv rfl rfl h3
    cases (RunsTo.det hr3 hrunG).2
    have hlog3 : log3 = _ := hl3
    subst hlog3
    -- position 3: the load
    cases hs with
    | refl =>
      have hoff : a'.toInt - addr.toInt = 1 := by omega
      exact access_bad_ok a' aid (leP8 addr) rfl (RMLaw.lookup_add_eq _ _ _) hlog1 (by omega)
        (by rw [show (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i8).toNat = 1 by decide +kernel]; omega)
        (by simp only [leP8, hoff]; decide +kernel)
        (by simp only [leP8, hoff]; exact ⟨by decide +kernel, by decide +kernel⟩)
    | step h4 hs =>
    obtain ⟨s4, log4, rfl, -, -⟩ := vstep_instr_inv rfl rfl h4
    -- position 4: the zext
    cases hs with
    | refl => exact quiet_head rfl rfl
    | step h5 hs =>
    obtain ⟨s5, log5, rfl, -, -⟩ := vstep_instr_inv rfl rfl h5
    -- position 5: the `ret`; no further step
    cases hs with
    | refl => exact not_bad_of_quiet (fun i c h => by cases h)
    | step h6 _ => exact absurd h6 (vstep_ret_nil rfl _ _ _ _ hterm)
  exact ⟨fun F x hx hb => key F x hx (.inl hb), fun F x hx hb => key F x hx (.inr (.inl hb)),
    fun F x hx hb => key F x hx (.inr (.inr (.inl hb))), fun F x hx hb => key F x hx (.inr (.inr (.inr hb)))⟩

/-! ## `partial_write.ll` -/

def pwDf : definition dtyp (cfg dtyp) := F3_partial_writeV.m_definitions[0]!
def pwB0 : block dtyp := (blks (df_instrs pwDf))[0]!
set_option maxRecDepth 10000 in
theorem pw_defs : F3_partial_writeV.m_definitions = [pwDf] := by unfold pwDf F3_partial_writeV; rfl
theorem pw_decls : F3_partial_writeV.m_declarations = [] := by decide +kernel
theorem pw_globals : F3_partial_writeV.m_globals = [] := by decide +kernel

abbrev i16 : dtyp := DTYPE_Base (DTYPE_I 16)
abbrev al2 : annotation dtyp := ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D2))
abbrev c0 : exp dtyp := EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0))
abbrev c4 : exp dtyp := EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))
abbrev c513 : exp dtyp := EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D3.D1.D5))
abbrev opQ4 : exp dtyp := OP_GetElementPtr flIb i8 (ptrT, pE) [(i64, c4)]
abbrev opYs : exp dtyp := OP_IBinop (ibinop.LShr false) i64 (EXP_Ident (ID_Local xI))
  (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D2.D3)))
abbrev opRt : exp dtyp := OP_Conversion (CONV_Pure (Trunc false false)) i64 (EXP_Ident (ID_Local yI)) i32

def dv4 : dvalue := DVALUE_Base (DVALUE_I 64 (Vellvm.Semantics.VellvmIntegers.repr
  (Vellvm.Semantics.Attributes.denote_int_syntax (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4)))))
theorem atom_c4 (l : Vellvm.Semantics.Handlers.Local.local_env) : atomVal l (some i64) c4 = some dv4 := rfl

set_option maxRecDepth 10000 in
theorem pw_facts : RM.find (init (df_instrs pwDf)) (ocfg_map (blks (df_instrs pwDf))) = some pwB0 ∧
    (df_args pwDf).length = 0 ∧ ∃ mdA mdS mdG mdS2 mdL mdY mdR mdT,
    blk_code pwB0 = [((IId pId, INSTR_Alloca i64 [al8]), mdA),
      ((IVoid 0, INSTR_Store (i64, c0) (ptrT, pE) [al8]), mdS),
      ((IId qI, INSTR_Op opQ4), mdG),
      ((IVoid 1, INSTR_Store (i16, c513) (ptrT, qE) [al2]), mdS2),
      ((IId xI, INSTR_Load i64 (ptrT, pE) [al8]), mdL),
      ((IId yI, INSTR_Op opYs), mdY),
      ((IId rI, INSTR_Op opRt), mdR)] ∧
    blk_term pwB0 = ((IVoid 2, TERM_Ret (i32, EXP_Ident (ID_Local rI))), mdT) :=
  ⟨rfl, rfl, _, _, _, _, _, _, _, _, rfl, rfl⟩

/-- The log entry of an `alloca i64, align 8` at `addr`. -/
def leQ8 (addr : Z) : LogE :=
  ⟨addr, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i64, declAlign i64 [al8]⟩

/-- **`RunHypF3` holds on `partial_write.ll`** at every position `Reach` admits. -/
theorem runHypF3_partial_write : GlueF3.RunHypF3 F3_partial_writeP := by
  have key : ∀ F x, Reach F3_partial_writeP F x → ¬ Bad F x := by
    intro F x hx
    obtain ⟨fv, a, s0, x0, -, hVE, hs, hpin, hpa⟩ := hx
    rw [lower_F3_partial_write] at hVE hs hpin
    replace hs := hs.vsteps
    obtain ⟨hfind, hlen, mdA, mdS, mdG, mdS2, mdL, mdY, mdR, mdT, hcode, hterm⟩ := pw_facts
    obtain ⟨va, s, rfl, hkeys, hlive⟩ := main0_entry pw_defs pw_decls pw_globals hfind hlen hVE hpin hpa
    have ss64 : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (DTYPE_Base (DTYPE_I 64))).toNat = 8 := by
      decide +kernel
    have ss16 : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (DTYPE_Base (DTYPE_I 16))).toNat = 2 := by
      decide +kernel
    -- the alloca
    have hAl := alloca_al i64 8 s.1 rfl
    generalize haddr : next_key_with_alignment s.1.state_memory_stack.Memory_stack_memory 8 = addr at hAl
    have hpos : 0 < addr.toInt := haddr ▸ Equiv.Sim.VMainF1.next_key_pos _ _
    have h72 : addr.toInt ≤ 72 := haddr ▸ nk8_le _ hkeys
    have hdvd : (8:Int) ∣ addr.toInt := haddr ▸ RunHypF3frExamples.nk_dvd8 _
    generalize haid : Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance = aid at hAl
    generalize hσ1 : Equiv.Bridge.VState.allocStack _ aid addr
      (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes i64))) = σ1 at hAl
    let pv : dvalue := DVALUE_Base (DVALUE_Pointer (addr, some [aid]))
    let s1 := withLocals (σ1, s.2) (Maps.add pId pv (locals s))
    have hrunA : ∀ va, RunsTo F (denote_instr ((IId pId, INSTR_Alloca i64 [al8]), mdA) va) s () s1 :=
      fun va => alloca_step F pId i64 [al8] mdA va rfl s σ1 pv hAl
    have hlp : Maps.lookup pId (locals s1) = some pv := RMLaw.lookup_add_eq _ _ _
    have hc0 : (entryFrm pwDf pwB0 (some va)).code = ((IId pId, INSTR_Alloca i64 [al8]), mdA) ::
        [((IVoid 0, INSTR_Store (i64, c0) (ptrT, pE) [al8]), mdS),
         ((IId qI, INSTR_Op opQ4), mdG),
         ((IVoid 1, INSTR_Store (i16, c513) (ptrT, qE) [al2]), mdS2),
         ((IId xI, INSTR_Load i64 (ptrT, pE) [al8]), mdL),
         ((IId yI, INSTR_Op opYs), mdY),
         ((IId rI, INSTR_Op opRt), mdR)] := hcode
    -- position 0: the alloca
    cases hs with
    | refl =>
      refine alloca_ok hc0 rfl ?_
      have ha : nextAddr s.1 8 ≤ 72 := by
        unfold nextAddr; rw [show N.ofNat 8 = (8 : N) from rfl, haddr]; exact h72
      rw [ss64, show (declAlign i64 [al8]).toNat = 8 by decide +kernel]
      show AllocOk (vlive s.1) 8 8 (nextAddr s.1 8)
      unfold AllocOk BV Equiv.Ops.PlaceOk.B; omega
    | step h1 hs =>
    obtain ⟨s1', log1, rfl, hr1, hl1⟩ := vstep_instr_inv hc0 rfl h1
    cases (RunsTo.det hr1 (hrunA _)).2
    have hlog1 : log1 aid = some (leQ8 addr) := by
      obtain ⟨n, v, base, aid', hn, hv, hp, rfl⟩ := hl1
      have hn1 : n = 1 := hn
      subst hn1
      rw [hlp] at hv; cases hv; cases hp
      simp [leQ8]
    have hown := owned_alloc s.1 aid addr addr i64 0 8 (by simp) (by rw [ss64]; omega)
    rw [hσ1] at hown
    have hal8 : ∀ (b : Z) msg, (8:Int) ∣ b.toInt →
        Vellvm.Semantics.Attributes.assert_alignment (DVALUE_Base (DVALUE_Pointer (b, some [aid]))) [al8] msg = raise_ret () :=
      fun b msg h => halK b _ _ 8 rfl (by simpa using h) msg
    -- the first store
    obtain ⟨dvS, hvS⟩ : ∃ dv, atomVal (locals s1) (some i64) c0 = some (DVALUE_Base dv) := ⟨_, rfl⟩
    obtain ⟨σ2, hst⟩ := store_base (DTYPE_I 64) dvS σ1 addr aid (fun i hi => hown i (by rw [ss64] at hi; exact hi))
    have hrunS : ∀ va, RunsTo F (denote_instr ((IVoid 0, INSTR_Store (i64, c0) (ptrT, pE) [al8]), mdS) va)
        s1 () (σ2, s1.2) := fun va =>
      store_step F 0 i64 _ _ pE [al8] mdS va s1 _ (addr, some [aid]) σ2 hvS hlp (fun msg => hal8 addr msg hdvd) hst
    -- position 1: the first store
    cases hs with
    | refl =>
      exact access_bad_ok addr aid (leQ8 addr) rfl hlp hlog1 (by omega)
        (by rw [ss64]; omega) (by simp only [leQ8, Int.sub_self]; decide +kernel)
        (by simp only [leQ8, Int.sub_self]; exact ⟨by decide +kernel, Int.dvd_zero _⟩)
    | step h2 hs =>
    obtain ⟨s2', log2, rfl, hr2, hl2⟩ := vstep_instr_inv rfl rfl h2
    cases (RunsTo.det hr2 (hrunS _)).2
    have hlog2 : log2 = _ := hl2
    subst hlog2
    -- position 2: the gep
    obtain ⟨k, sz, hst1, hk, hsz⟩ := steps1_of 4 _ (by decide +kernel : isSteps1 4
      (Vellvm.Semantics.Operations.Gep.gep_steps i8 [dv4]) = true)
    have hlp2 : Maps.lookup pId (locals (σ2, s1.2)) = some pv := hlp
    obtain ⟨a', ha', hrunG⟩ := gep1_step F qI pId flIb i8 i64 c4 mdG (some va) (σ2, s1.2) dv4 atom_c4 k sz hst1
      (by decide +kernel) (by omega) hsz (by omega) addr (some [aid]) hlp2 hpos (by omega)
    cases hs with
    | refl =>
      exact gep1_ok rfl atom_c4 k sz hst1 (by omega) hsz (by omega) addr aid (leQ8 addr) hlp2 hlog1 rfl
        (by rw [hk]; simp only [leQ8]; decide +kernel)
    | step h3 hs =>
    obtain ⟨s3', log3, rfl, hr3, hl3⟩ := vstep_instr_inv rfl rfl h3
    cases (RunsTo.det hr3 hrunG).2
    have hlog3 : log3 = _ := hl3
    subst hlog3
    -- the second store
    generalize hs3 : withLocals (σ2, s1.2) _ = s3 at hs
    have hq3 : Maps.lookup qI (locals s3) = some (DVALUE_Base (DVALUE_Pointer (a', some [aid]))) := by
      rw [← hs3]; exact RMLaw.lookup_add_eq _ _ _
    have hp3 : Maps.lookup pId (locals s3) = some pv := by
      rw [← hs3, locals_withLocals, RMLaw.lookup_add_ne _ _ (by decide)]; exact hlp
    have hm3 : s3.1 = σ2 := by rw [← hs3]; rfl
    have hoff : a'.toInt - addr.toInt = 4 := by omega
    obtain ⟨dv2, hv2⟩ : ∃ dv, atomVal (locals s3) (some i16) c513 = some (DVALUE_Base dv) := ⟨_, rfl⟩
    obtain ⟨σ3, hst2⟩ := store_base (DTYPE_I 16) dv2 s3.1 a' aid (fun i hi => by
      rw [ss16] at hi
      rw [hm3]
      have := hown (4 + i) (by omega)
      rw [show addr.toInt + ((4 + i : Nat) : Int) = a'.toInt + (i : Int) by push_cast; omega] at this
      exact owned_store hst aid _ this)
    have hrunS2 : RunsTo F (denote_instr ((IVoid 1, INSTR_Store (i16, c513) (ptrT, qE) [al2]), mdS2) (some va))
        s3 () (σ3, s3.2) :=
      store_step F 1 i16 _ _ qE [al2] mdS2 (some va) s3 _ (a', some [aid]) σ3 hv2 hq3
        (fun msg => halK a' _ _ 2 rfl (by show (2:Int) ∣ _; omega) msg) hst2
    -- position 3: the second store
    cases hs with
    | refl =>
      exact access_bad_ok a' aid (leQ8 addr) rfl hq3 hlog1 (by omega)
        (by rw [ss16]; omega) (by simp only [leQ8, hoff]; decide +kernel)
        (by simp only [leQ8, hoff]; exact ⟨by decide +kernel, by decide +kernel⟩)
    | step h4 hs =>
    obtain ⟨s4', log4, rfl, hr4, hl4⟩ := vstep_instr_inv rfl rfl h4
    cases (RunsTo.det hr4 hrunS2).2
    have hlog4 : log4 = _ := hl4
    subst hlog4
    -- position 4: the load
    cases hs with
    | refl =>
      exact access_bad_ok addr aid (leQ8 addr) rfl hp3 hlog1 (by omega)
        (by rw [ss64]; omega) (by simp only [leQ8, Int.sub_self]; decide +kernel)
        (by simp only [leQ8, Int.sub_self]; exact ⟨by decide +kernel, Int.dvd_zero _⟩)
    | step h5 hs =>
    obtain ⟨s5, log5, rfl, -, -⟩ := vstep_instr_inv rfl rfl h5
    -- positions 5, 6: the lshr and the trunc
    cases hs with
    | refl => exact quiet_head rfl rfl
    | step h6 hs =>
    obtain ⟨s6, log6, rfl, -, -⟩ := vstep_instr_inv rfl rfl h6
    cases hs with
    | refl => exact quiet_head rfl rfl
    | step h7 hs =>
    obtain ⟨s7, log7, rfl, -, -⟩ := vstep_instr_inv rfl rfl h7
    -- position 7: the `ret`; no further step
    cases hs with
    | refl => exact not_bad_of_quiet (fun i c h => by cases h)
    | step h8 _ => exact absurd h8 (vstep_ret_nil rfl _ _ _ _ hterm)
  exact ⟨fun F x hx hb => key F x hx (.inl hb), fun F x hx hb => key F x hx (.inr (.inl hb)),
    fun F x hx hb => key F x hx (.inr (.inr (.inl hb))), fun F x hx hb => key F x hx (.inr (.inr (.inr hb)))⟩

end Equiv.Whole.RunHypF3Pairs
