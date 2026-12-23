import Equiv.Whole.F6Mutations

/-!
# `heap_gap.ll`'s entry key

The exact Vellvm memory at `@main`'s entry of `heap_gap.ll`, as far as the next key goes:
`heap_gap_entry_nk8` says that at every `Entry6` of `heap_gap.ll`, the next 8-aligned key
(`F6Mutations.nk8`, where the first `malloc(8)` is placed) is `48`.

The keys at the entry are `build_main_args`' (`a4`, in `(0, 21)`), `@main`'s pointer slot
`[24, 32)` from `build_global_environment` (`genv_hg`: `@malloc` is an intrinsic and gets no slot,
and there are no globals), and `@main`'s 12-byte varargs block `[32, 44)` (`va_present`). So the
greatest key is `43`, and `F6Mutations.nextKey_of_top` gives `alignTo 44 8 = 48`.

Consumers: `ArgvStrPlaceMallocExamples.hg_strPlace_malloc_entry` (its `16 ∣ nk8` antecedent, via
`heap_gap_entry_nk8_dvd16`) and `AAHeapGapRunHyp.runHypF6X_aa_heap_gap`.
Falsification check: on `heap_gap.ll`, Vellvm puts `%p` at 48 and `%q` at 56.
-/

namespace Equiv.Whole.HeapGapEntryKey
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus Equiv.Whole.F6Mutations
open Equiv.Ops.MainEntryF4 (TopRet allocBind)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

def ptrT : dtyp := DTYPE_Base DTYPE_Pointer
def hgD1 : declaration dtyp := heap_gapV.m_declarations[0]!
def hgD2 : declaration dtyp := hgDf.df_prototype

set_option maxRecDepth 100000 in
theorem hg_eD : (lower heap_gapP).m_declarations ++ (lower heap_gapP).m_definitions.map df_prototype =
    [hgD1, hgD2] := by
  rw [lower_heap_gap, hg_facts.1]
  have h1 : heap_gapV.m_declarations.length = 1 := by decide +kernel
  unfold hgD1 hgD2
  match e1 : heap_gapV.m_declarations, h1 with
  | [d], _ => rfl

set_option maxRecDepth 100000 in
theorem hg_ba : mcfg_block_addresses (lower heap_gapP) = [] := by
  rw [lower_heap_gap]; decide +kernel

theorem hgD1_intr : Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name hgD1) = true := by
  unfold hgD1; decide +kernel

theorem hgD2_name : dc_name hgD2 = Name (string.ofString "main") := by
  rw [Equiv.Sim.VMainF1.main_str]; unfold hgD2 hgDf heap_gapV; rfl

set_option maxRecDepth 100000 in
/-- `build_global_environment` on `heap_gap.ll`: `@malloc` is an intrinsic (no slot), `@main` gets
one pointer slot, and there are no globals. -/
theorem genv_hg (s1 : FusedS) :
    TopRet (build_global_environment (lower heap_gapP)) s1
      (allocBind s1 (Name (string.ofString "main")) ptrT) () := by
  unfold build_global_environment
  rw [hg_eD, hg_ba, show (lower heap_gapP).m_globals = [] by rw [lower_heap_gap]; exact hg_facts.2.1]
  have hd : TopRet (allocate_declarations [hgD1, hgD2]) s1
      (allocBind s1 (Name (string.ofString "main")) ptrT) () := by
    unfold allocate_declarations; simp only [Vellvm.Utils.ListUtil.loop_monad]
    have r1 : TopRet (allocate_declaration hgD1) s1 s1 () := by
      unfold allocate_declaration; simp only [hgD1_intr, ite_true]; exact TopRet.ret () s1
    have r2 : TopRet (allocate_declaration hgD2) s1 (allocBind s1 (Name (string.ofString "main")) ptrT) () := by
      have hi : Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name hgD2) = false := by
        rw [hgD2_name]; decide +kernel
      unfold allocate_declaration
      simp only [hi, Bool.false_eq_true, ite_false]
      rw [hgD2_name]
      exact TopRet.seq (TopRet.alloca _ 1 none s1 rfl) (TopRet.gwrite _ _ _)
    exact TopRet.seq r1 (TopRet.seq r2 (TopRet.ret () _))
  generalize allocBind s1 (Name (string.ofString "main")) ptrT = s2 at hd ⊢
  have r0 : TopRet (allocate_block_addresses (List.nodup block_address_eq_dec [])) s2 s2 () := by
    unfold allocate_block_addresses; simp only [List.nodup, Vellvm.Utils.ListUtil.loop_monad]
    exact TopRet.ret () _
  have r1 : TopRet (allocate_globals []) s2 s2 () := by
    unfold allocate_globals; simp only [Vellvm.Utils.ListUtil.loop_monad]; exact TopRet.ret () _
  have r2 : TopRet (initialize_globals []) s2 s2 () := by
    unfold initialize_globals; simp only [Vellvm.Utils.ListUtil.loop_monad]; exact TopRet.ret () _
  show TopRet (ITree.bind _ fun _ => ITree.bind _ fun _ => ITree.bind _ fun _ => _) _ _ _
  exact TopRet.seq hd (TopRet.seq r0 (TopRet.seq r1 r2))


/-- Vellvm's state after `build_main_args` and `heap_gap.ll`'s global environment (the stack and
globals part does not matter for the memory). -/
def S0 : Equiv.Bridge.VState :=
  (allocBind (Equiv.Ops.MemInvVOnlyExamples.a4, ((Vellvm.Semantics.Handlers.Stack.Build_stack_frame Maps.empty none none, []), Maps.empty))
    (Name (string.ofString "main")) ptrT).1

def A1 : Equiv.Bridge.VState := Equiv.Ops.MemInvVOnlyExamples.a4

theorem addrMain : (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment (Equiv.Ops.memV A1)
    (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment ptrT).preferred_alignment).toInt = 24 := by
  unfold A1; simp only [← Equiv.Bridge.MemExamples.nextKey_eq]; decide +kernel

theorem ptr_len : (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1
    (generate_poison_bytes ptrT))).length = 8 := by
  rw [Equiv.Ops.MainEntryF4.alloc_bytes_len]; decide +kernel

/-- `S0`'s bytes: `a4`'s (keys in `(0, 21)`) and `@main`'s slot at `[24, 32)`. -/
theorem S0_read (z : Z) :
    read_byte_raw_mem (Equiv.Ops.memV S0) z =
      if h : 24 ≤ z.toInt ∧ z.toInt < 32 then
        some ((Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1
          (generate_poison_bytes ptrT)))[(z.toInt - 24).toNat]'(by rw [ptr_len]; omega),
          some (Vellvm.Semantics.Interfaces.Provenance.next_provenance A1.state_provenance))
      else read_byte_raw_mem (Equiv.Ops.memV A1) z := by
  unfold S0 allocBind; dsimp only
  rw [Equiv.Ops.MainEntryF4.read_alloc]
  have ha := addrMain
  unfold A1 at ha
  simp only [ha, ptr_len]
  rfl

theorem S0_keys : Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV S0) 32 := by
  intro z b hz
  rw [S0_read] at hz
  split at hz
  · rename_i h; omega
  · have := Equiv.Ops.MemInvInitF4.a4_keys z b hz; omega

theorem S0_find31 : read_byte_raw_mem (Equiv.Ops.memV S0) (Z.ofInt 31) ≠ none := by
  rw [S0_read]
  have h : 24 ≤ (Z.ofInt 31).toInt ∧ (Z.ofInt 31).toInt < 32 := by rw [Z.toInt_ofInt]; omega
  simp [h]

open Vellvm.Semantics.Handlers.Memory (next_key_with_alignment) in
/-- **`@main`'s varargs block, exactly**: after its `alloca`/`store` on top of `σ`, a key is present
iff it was present in `σ` or lies in the 12 bytes from `next_key_with_alignment (memV σ) 1`. -/
theorem va_present {σ σ1 σ2 : state} {va : Vellvm.Semantics.Interfaces.Pointer.ptr}
    (pa : Vellvm.Semantics.Interfaces.Pointer.ptr)
    (hA : Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot) (handle_memoryM (Alloca Equiv.Sim.VInstr.mainVaT 1 none))
      (mkState (Equiv.Sim.VInstr.pushMS σ.state_memory_stack) σ.state_provenance) = Ret (σ1, DVALUE_Base (DVALUE_Pointer va)))
    (hS : Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot) (handle_memoryM (Store Equiv.Sim.VInstr.mainVaT (DVALUE_Base (DVALUE_Pointer va))
      (canonicalize_agg Equiv.Sim.VInstr.mainVaT (List.map Prod.snd (mainArgs pa))))) σ1 = Ret (σ2, ())) (z : Z) :
    (read_byte_raw_mem (Equiv.Ops.memV σ2) z ≠ none) ↔
      (((next_key_with_alignment (Equiv.Ops.memV σ) 1).toInt ≤ z.toInt ∧
          z.toInt < (next_key_with_alignment (Equiv.Ops.memV σ) 1).toInt + 12) ∨
        read_byte_raw_mem (Equiv.Ops.memV σ) z ≠ none) := by
  have hA' := Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hA
  rw [Equiv.Ops.AllocaAux.alloca_run _ _ _ _ rfl] at hA'
  injection hA' with hA'
  injection hA' with hσ1 hva
  have hS' := Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hS
  have hk : Equiv.Ops.KeepsOwn (handle_memoryM (Store Equiv.Sim.VInstr.mainVaT (DVALUE_Base (DVALUE_Pointer va))
      (canonicalize_agg Equiv.Sim.VInstr.mainVaT (List.map Prod.snd (mainArgs pa))))) := by
    simp only [handle_memoryM]; keeps_own
  have hown := (hk σ1 σ2 () hS').2 z
  have hlen12 : (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1
      (generate_poison_bytes Equiv.Sim.VInstr.mainVaT))).length = 12 := by
    rw [Equiv.Ops.MainEntryF4.alloc_bytes_len]; decide +kernel
  have hal : (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment Equiv.Sim.VInstr.mainVaT).preferred_alignment = 1 := by
    decide +kernel
  dsimp only at hσ1
  rw [hal] at hσ1
  generalize Vellvm.Utils.ListUtil.concat_acc _ = bytes at hσ1 hlen12
  have e : (Equiv.Sim.VInstr.pushMS σ.state_memory_stack).Memory_stack_memory = Equiv.Ops.memV σ := rfl
  rw [e] at hσ1
  generalize next_key_with_alignment (Equiv.Ops.memV σ) 1 = addr0 at hσ1 ⊢
  have h2 : (read_byte_raw_mem (Equiv.Ops.memV σ2) z ≠ none) ↔ (read_byte_raw_mem (Equiv.Ops.memV σ1) z ≠ none) := by
    constructor
    · intro h h'; apply h; rw [h'] at hown; cases e2 : read_byte_raw_mem (Equiv.Ops.memV σ2) z <;> simp_all
    · intro h h'; apply h; rw [h'] at hown; cases e2 : read_byte_raw_mem (Equiv.Ops.memV σ1) z <;> simp_all
  rw [h2, ← hσ1]
  have hra := Equiv.Ops.MainEntryF4.read_alloc
    (mkState (Equiv.Sim.VInstr.pushMS σ.state_memory_stack) σ.state_provenance)
    (Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance) addr0 bytes z
  erw [hra]
  have e2 : read_byte_raw_mem (Equiv.Ops.memV (mkState (Equiv.Sim.VInstr.pushMS σ.state_memory_stack)
        σ.state_provenance)) z = read_byte_raw_mem (Equiv.Ops.memV σ) z := rfl
  split
  · rename_i hh; rw [hlen12] at hh
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_iff]
    left; push_cast at hh; omega
  · rename_i hh; rw [hlen12] at hh; rw [e2]
    have : ¬ (addr0.toInt ≤ z.toInt ∧ z.toInt < addr0.toInt + 12) := by push_cast at hh; exact hh
    simp only [this, false_or]

open Vellvm.Semantics.Handlers.Memory (next_key_with_alignment) in
/-- `S0`'s next key at alignment 1 is `32` (its greatest key is `31`, `@main`'s slot's last byte). -/
theorem S0_nk1 : (next_key_with_alignment (Equiv.Ops.memV S0) 1).toInt = 32 := by
  rw [nextKey_of_top _ 1 (Z.ofInt 31) S0_find31 (by rw [Z.toInt_ofInt]; omega)]
  · rw [Z.toInt_ofInt]; decide
  · intro k hk
    obtain ⟨b, hb⟩ : ∃ b, read_byte_raw_mem (Equiv.Ops.memV S0) k = some b := by
      cases h : read_byte_raw_mem (Equiv.Ops.memV S0) k with
      | none => exact absurd h hk
      | some b => exact ⟨b, rfl⟩
    have := S0_keys k b hb
    rw [Z.toInt_ofInt]; omega

set_option maxRecDepth 10000 in
/-- **Every `VPre` state of `heap_gap.ll` has `S0`'s memory**: `build_main_args` ends in `a4`
(`main_args_a4`), and `build_global_environment` allocates `@main`'s slot (`genv_hg`). -/
theorem vpre_hg {s0 : FusedS} (hV : Equiv.Ops.MemInvInitF4.VPre (lower heap_gapP) s0) : s0.1 = S0 := by
  obtain ⟨s1, a, h1, h2⟩ := hV
  obtain ⟨s1', a', h1', -, h4⟩ := Equiv.Ops.MemInvInitF4.main_args_a4
  obtain ⟨rfl, -⟩ := Equiv.Ops.MemInvInitF4.TopRet_det h1 h1'
  obtain ⟨rfl, -⟩ := Equiv.Ops.MemInvInitF4.TopRet_det h2 (genv_hg s1)
  obtain ⟨m, r⟩ := s1
  simp only at h4
  subst h4
  rfl

open Vellvm.Semantics.Handlers.Memory (next_key_with_alignment) in
/-- **`heap_gap.ll`'s entry key** (the exact Vellvm entry memory): at
every `Entry6` of `heap_gap.ll`, the next 8-aligned key is `48`. Vellvm's keys at `@main`'s entry are
`build_main_args`' (in `(0, 21)`), `@main`'s pointer slot `[24, 32)` (`@malloc` is an intrinsic and
gets no slot; there are no globals) and the 12-byte varargs block `[32, 44)`, so the greatest key is
`43` and the next key at alignment 8 is `48`. So the first `malloc(8)` is at `48` (16-aligned) and
the second at `56` (`F6Mutations.nk8_after`), as observed on `heap_gap.ll`. -/
theorem heap_gap_entry_nk8 {F : FTab} {fv : dvalue} {a : List (dtyp × dvalue)} {s0 : FusedS} {x0 : VPos}
    (he : Entry6 heap_gapP (F, fv, a, s0, x0)) : (nk8 x0.st).toInt = 48 := by
  obtain ⟨-, hVE, -, -, -, hP4⟩ := he
  simp only at hVE hP4
  obtain ⟨hV, -, -, ha⟩ := hP4
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdm, -, -, -, hcomb, hA, hS, rfl⟩ := hVE
  obtain ⟨hdf, -, -, hargs, -⟩ := hg_facts
  rw [lower_heap_gap, hdf] at hdm
  simp only [List.mem_singleton] at hdm
  subst hdm ha
  have e : combine_lists_varargs (df_args hgDf) (mainArgs (Z.ofInt 8, some [N.ofNat 1])) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs (Z.ofInt 8, some [N.ofNat 1])) := by
    rw [hargs]; rfl
  rw [e] at hcomb; cases hcomb
  have hs0 := vpre_hg hV
  have hva := va_present (σ := s0.1) _ hA hS
  rw [hs0, S0_nk1] at hva
  show (next_key_with_alignment (Equiv.Ops.memV σ2) 8).toInt = 48
  have hfind : read_byte_raw_mem (Equiv.Ops.memV σ2) (Z.ofInt 43) ≠ none :=
    (hva _).2 (.inl (by rw [Z.toInt_ofInt]; omega))
  rw [nextKey_of_top _ 8 (Z.ofInt 43) hfind (by rw [Z.toInt_ofInt]; omega)]
  · rw [Z.toInt_ofInt]; decide
  · intro k hk
    rw [Z.toInt_ofInt]
    rcases (hva k).1 hk with h | h
    · omega
    · obtain ⟨b, hb⟩ : ∃ b, read_byte_raw_mem (Equiv.Ops.memV S0) k = some b := by
        cases h' : read_byte_raw_mem (Equiv.Ops.memV S0) k with
        | none => exact absurd h' h
        | some b => exact ⟨b, rfl⟩
      have := S0_keys k b hb
      omega

/-- The first `malloc(8)` of `heap_gap.ll` is 16-aligned at every entry (`48 % 16 = 0`). -/
theorem heap_gap_entry_nk8_dvd16 {F : FTab} {fv : dvalue} {a : List (dtyp × dvalue)} {s0 : FusedS} {x0 : VPos}
    (he : Entry6 heap_gapP (F, fv, a, s0, x0)) : (nk8 x0.st).toInt % 16 = 0 := by
  rw [heap_gap_entry_nk8 he]; decide

/-- **Mutation, the key is not `56`**: the entry key is the first block's (`48`), not the second's;
`56 % 16 ≠ 0`, so a claim that the first `malloc(8)` lands at `56` (the not-16-aligned block of
`heap_gap_reach_bad`) is refuted at every entry. -/
theorem heap_gap_entry_nk8_ne56 {F : FTab} {fv : dvalue} {a : List (dtyp × dvalue)} {s0 : FusedS} {x0 : VPos}
    (he : Entry6 heap_gapP (F, fv, a, s0, x0)) : (nk8 x0.st).toInt ≠ 56 := by
  rw [heap_gap_entry_nk8 he]; decide

end Equiv.Whole.HeapGapEntryKey
