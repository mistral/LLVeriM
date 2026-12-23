import Equiv.Whole.F6
import Equiv.Whole.F6Corpus
import Equiv.Whole.BadLogGlobalsReach
import Equiv.Sim.Call
import Equiv.Whole.RunHypF3frExamples
import Equiv.Ops.MemHeap
import Equiv.Bridge.MemHeapLemmas

namespace Equiv.Whole.F6Mutations
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus
open Equiv.Whole.GlueF4 (GenvPin)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-!
# Rule 6: the mutations of `RunHypF6`'s clauses

Over the corpus (loaded in `F6Corpus`), each theorem below shows a
violating program reaches a position where the clause's `Bad*` predicate holds, so the program
fails the clause (`∃ F x, Reach6 p F x ∧ Bad F x`). All proofs use only the three standard
axioms (propext, Classical.choice, Quot.sound).

- `not_addrAdmissible_heap_gap` (AddrAdmissible, D-0039): `BadPlace` at the second `malloc`.
- `not_storeInRange_sir_store_wrap` (StoreInRange, D-0045-b): `BadStoreRange` at the store of
  the out-of-range pointer.
- `not_storeInRange_ptrint_wrap` (StoreInRange's `ptrtoint` arm, D-0045 variant): `BadPtrIntRange`
  at the `ptrtoint ptr %w to i128` of the wrapped pointer.
- `not_noWildAccess_wild_next` (NoWildAccess, D-0038): `BadWild` at the `load i64` through
  `inttoptr (ptrtoint @g + 4)` (wildcard provenance; Vellvm reads into the next global).
- `not_noWildAccess_wild_const` (an `inttoptr` of a constant, no object): `BadWild` at the load.
- `not_noWildAccess_wild_inside`, `not_noWildAccess_wild_inbounds` (NoWildAccess, coarse): the two
  `inttoptr` round trips inside `@g` are `BadWild` too. Both runners return 5 on them, so they are
  the clause's over-exclusion: `BadWild` has no "inside one live block" exception, since that
  exception would admit an `inttoptr` landing in a block other than its contributor's
  (`F6.BadWild`).
- `not_noWildAccess_pun_self` (NoWildAccess, pointer pun through memory, `pun_self.ll`): `%a`'s
  address is stored as an `i64` and read back by `load ptr` with no provenance (Vellvm's `nil_prov`);
  `BadWild` at the `load i32` through it. Vellvm: UB; LLVM2Lean: unsupported.
- `not_noUnnamedAddrObs_unnamed` (NoUnnamedAddrObs): `BadUnnamedObs` at the `ptrtoint`.

**Instance (StoreInRange), at the store only**: `sir_store_ok_store_ok` shows that the
`store ptr %x, ptr %s` of `sir_store_ok.ll` is reached and is not `BadStoreRange` (`%x`'s address is
in `(0, lowBound + 17]`). The `∀`-over-`Reach6` form is not proved.
**Instance (StoreInRange's `ptrtoint` arm), at the `ptrtoint`**: `ptrint_ok_ptrtoint_ok` shows
that the `ptrtoint ptr %x to i128` of `ptrint_ok.ll` is reached and is not `BadPtrIntRange`. The whole
clause on `ptrint_ok.ll`, both arms at every `Reach6` position, is
`F6PtrIntRun.storeInRange_ptrint_ok`.

**The NoUnnamedAddrObs `puts`-arm mutations `unnamed_puts.ll` and `unnamed_puts_st.ll`**
(`BadUnnamedPuts`). Reaching the `puts` is `@main`'s entry, but the arm needs Vellvm's byte at `@g`
to be `@c`'s `BYTE_Pointer`: after module initialisation (`unnamed_puts`) or after the `store`
(`unnamed_puts_st`). No F6 lemma states Vellvm's memory with pointer leaves after initialisation.
Both are run-level facts (Vellvm prints and returns 7, LLVM2Lean *unsupported* at every
oracle).

**The NoDanglingObs mutation `dangle_load.ll`.** Reaching its `load` needs the `free`
step through `FreeOk` and a proof that the freed allocation id is no longer live (`VLiveAid`), which
this file's lemmas do not cover. It is UB on both sides, so it is not a disagreement and
the clause is not needed to exclude it; the statement does not depend on it. The clause's
rule-6 mutation where the sides disagree is `dangle_stack.ll` (D-0001: Vellvm UB, LLVM2Lean poison).
It is proved in `F6Dangle` (`not_noDanglingObs_dangle_stack`).
The instance `dangle_icmp` at every `Reach6` position is
`F6DangleIcmpRun.noDanglingObs_dangle_icmp`, with `store_reached` for its non-vacuity.

**NoPtrMix's mutation `foreign_int.ll`** is `F6PtrMixRun.not_noPtrMix_foreign_int`.
It reaches the `load ptr` past the `llvm.memcpy` of 4 bytes (`LibCallStep.intr`), where Vellvm's 8
bytes at the slot are two pointers' bytes (`HasPtrByte`, `¬ OnePtrBytes`), arm 1 (`BadFragPtrLoad`).
**NoPtrMix's arm-2 mutation `nullpun.ll`** is `F6PtrMixArm2Run.not_noPtrMix_nullpun`.
It reaches the pun `%z = load ptr, ptr %s` past `store i64 0, ptr %s`,
where Vellvm's 8 bytes at the slot are the `i64`'s `BYTE_I` bytes (`¬ HasPtrByte`, `BadIntPtrLoad`).
**The NoPtrMix mutation `nullmix.ll`.** `BadPtrMix` at its `load ptr` needs the run
reached past the stores of two nulls of different provenance (an `inttoptr` and `store ptr null`),
which no file here proves. Its exclusion is run-level: LLVM2Lean refuses the load, Vellvm returns a
`nil_prov` address, and the differential runs count `mix` 1 on it and on `foreign_int`.
NoPtrMix's Lean instances are `F6Examples.noPtrMix_pun_h_i64` and `noPtrMix_named`. -/

open Vellvm.Semantics.Handlers.Memory (next_key_with_alignment) in
/-- **The varargs block keeps the keys bounded**: `@main`'s varargs `alloca`/`store` on top of a
memory with keys in `(0, B)` leaves them in `(0, B + 13)` (12 packed bytes at alignment 1). -/
theorem keysBelow_va {σ σ1 σ2 : state} {va : Vellvm.Semantics.Interfaces.Pointer.ptr} {B : Nat} (hB : 1 ≤ B) (pa : Vellvm.Semantics.Interfaces.Pointer.ptr)
    (hK : Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV σ) B)
    (hA : Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot) (handle_memoryM (Alloca Equiv.Sim.VInstr.mainVaT 1 none))
      (mkState (Equiv.Sim.VInstr.pushMS σ.state_memory_stack) σ.state_provenance) = Ret (σ1, DVALUE_Base (DVALUE_Pointer va)))
    (hS : Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot) (handle_memoryM (Store Equiv.Sim.VInstr.mainVaT (DVALUE_Base (DVALUE_Pointer va))
      (canonicalize_agg Equiv.Sim.VInstr.mainVaT (List.map Prod.snd (mainArgs pa))))) σ1 = Ret (σ2, ())) :
    Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV σ2) (B + 13) := by
  have hA' := Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hA
  rw [Equiv.Ops.AllocaAux.alloca_run _ _ _ _ rfl] at hA'
  injection hA' with hA'
  injection hA' with hσ1 hva
  have hS' := Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hS
  have hk : Equiv.Ops.KeepsOwn (handle_memoryM (Store Equiv.Sim.VInstr.mainVaT (DVALUE_Base (DVALUE_Pointer va))
      (canonicalize_agg Equiv.Sim.VInstr.mainVaT (List.map Prod.snd (mainArgs pa))))) := by
    simp only [handle_memoryM]; keeps_own
  have hown := (hk σ1 σ2 () hS').2
  have hlen12 : (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1
      (generate_poison_bytes Equiv.Sim.VInstr.mainVaT))).length = 12 := by
    rw [Equiv.Ops.MainEntryF4.alloc_bytes_len]; decide +kernel
  have hal : (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment Equiv.Sim.VInstr.mainVaT).preferred_alignment = 1 := by
    decide +kernel
  dsimp only at hσ1
  rw [hal] at hσ1
  generalize Vellvm.Utils.ListUtil.concat_acc _ = bytes at hσ1 hlen12
  have hnk := Equiv.Ops.MemInvInitF4.nextKey_le hB hK 1
  have h1 : (1 : N).toNat = 1 := rfl
  rw [h1] at hnk
  have e : (Equiv.Sim.VInstr.pushMS σ.state_memory_stack).Memory_stack_memory = Equiv.Ops.memV σ := rfl
  rw [e] at hσ1
  generalize next_key_with_alignment (Equiv.Ops.memV σ) 1 = addr0 at hσ1 hnk
  intro z b hz
  have h1 := hown z
  rw [hz] at h1
  obtain ⟨b1, hb1⟩ : ∃ b1, read_byte_raw_mem (Equiv.Ops.memV σ1) z = some b1 := by
    cases h : read_byte_raw_mem (Equiv.Ops.memV σ1) z <;> simp_all
  rw [← hσ1] at hb1
  have hra := Equiv.Ops.MainEntryF4.read_alloc
    (mkState (Equiv.Sim.VInstr.pushMS σ.state_memory_stack) σ.state_provenance)
    (Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance) addr0 bytes z
  erw [hra] at hb1
  split at hb1
  · rename_i hh
    rw [hlen12] at hh
    omega
  · have e2 : read_byte_raw_mem (Equiv.Ops.memV (mkState (Equiv.Sim.VInstr.pushMS σ.state_memory_stack)
        σ.state_provenance)) z = read_byte_raw_mem (Equiv.Ops.memV σ) z := rfl
    rw [e2] at hb1
    have := hK z b1 hb1; omega

/-- **Each global's bytes are its own**: `g` is bound to `(a, some [aid])`, the store-size bytes
from `a` carry `aid`, and no other byte does (`MainEntryF4.Tab`'s first and fourth clauses for the
globals, carried to `@main`'s entry). -/
def GOwn (q : mcfg dtyp) (s : FusedS) : Prop :=
  ∀ g ∈ q.m_globals, ∃ (a : Z) (aid : N),
    Maps.lookup g.g_ident s.2.2 = some (Equiv.Ops.vptr (a, some [aid])) ∧
    Equiv.Ops.MainEntryF4.Owns s.1 a aid (Equiv.Ops.MainEntryF4.SS g.g_typ) ∧
    ∀ z mb, read_byte_raw_mem (Equiv.Ops.memV s.1) z = some (mb, some aid) →
      a.toInt ≤ z.toInt ∧ z.toInt < a.toInt + Equiv.Ops.MainEntryF4.SS g.g_typ

/-- **The varargs block keeps every existing byte's allocation id**, and a byte it creates carries
the fresh id `provenance + 1`. -/
theorem ownPres_va {σ σ1 σ2 : state} {va : Vellvm.Semantics.Interfaces.Pointer.ptr} (pa : Vellvm.Semantics.Interfaces.Pointer.ptr)
    (hA : Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot) (handle_memoryM (Alloca Equiv.Sim.VInstr.mainVaT 1 none))
      (mkState (Equiv.Sim.VInstr.pushMS σ.state_memory_stack) σ.state_provenance) = Ret (σ1, DVALUE_Base (DVALUE_Pointer va)))
    (hS : Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot) (handle_memoryM (Store Equiv.Sim.VInstr.mainVaT (DVALUE_Base (DVALUE_Pointer va))
      (canonicalize_agg Equiv.Sim.VInstr.mainVaT (List.map Prod.snd (mainArgs pa))))) σ1 = Ret (σ2, ())) :
    (∀ z b, read_byte_raw_mem (Equiv.Ops.memV σ) z = some b →
      (read_byte_raw_mem (Equiv.Ops.memV σ2) z).map Prod.snd = some b.2) ∧
    (∀ z mb aid, read_byte_raw_mem (Equiv.Ops.memV σ2) z = some (mb, some aid) →
      read_byte_raw_mem (Equiv.Ops.memV σ) z = none → aid.toNat = σ.state_provenance.toNat + 1) := by
  have hA' := Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hA
  rw [Equiv.Ops.AllocaAux.alloca_run _ _ _ _ rfl] at hA'
  injection hA' with hA'
  injection hA' with hσ1 hva
  have hS' := Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hS
  have hk : Equiv.Ops.KeepsOwn (handle_memoryM (Store Equiv.Sim.VInstr.mainVaT (DVALUE_Base (DVALUE_Pointer va))
      (canonicalize_agg Equiv.Sim.VInstr.mainVaT (List.map Prod.snd (mainArgs pa))))) := by
    simp only [handle_memoryM]; keeps_own
  have hown := (hk σ1 σ2 () hS').2
  dsimp only at hσ1
  have e : (Equiv.Sim.VInstr.pushMS σ.state_memory_stack).Memory_stack_memory = Equiv.Ops.memV σ := rfl
  rw [e] at hσ1
  have hfr := (Equiv.Ops.next_key_fresh (Equiv.Ops.memV σ)
    (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment Equiv.Sim.VInstr.mainVaT).preferred_alignment).2
  generalize Vellvm.Semantics.Handlers.Memory.next_key_with_alignment (Equiv.Ops.memV σ) _ = addr0 at hσ1 hfr
  generalize Vellvm.Utils.ListUtil.concat_acc _ = bytes at hσ1
  have hprov : (Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance).toNat =
      σ.state_provenance.toNat + 1 := Equiv.Bridge.Num.N_succ_toNat _
  have hra := fun z => Equiv.Ops.MainEntryF4.read_alloc
    (mkState (Equiv.Sim.VInstr.pushMS σ.state_memory_stack) σ.state_provenance)
    (Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance) addr0 bytes z
  have e2 : ∀ z, read_byte_raw_mem (Equiv.Ops.memV (mkState (Equiv.Sim.VInstr.pushMS σ.state_memory_stack)
        σ.state_provenance)) z = read_byte_raw_mem (Equiv.Ops.memV σ) z := fun _ => rfl
  constructor
  · intro z b hz
    rw [hown z, ← hσ1]
    erw [hra z]
    split
    · rename_i hh
      have := hfr z b hz; omega
    · rw [e2, hz]; rfl
  · intro z mb aid h2 hz
    have h1 := hown z
    rw [h2, ← hσ1] at h1
    erw [hra z] at h1
    split at h1
    · simp at h1; rw [Option.some.inj h1]; exact hprov
    · rw [e2, hz] at h1; cases h1

theorem reach6_main0_entry (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (hM : Equiv.Ops.MemInvInitF4.ModF4 (lower p) m) (hba : mcfg_block_addresses (lower p) = [])
    (hni : ∀ d ∈ (lower p).m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false)
    (hal : ∀ g ∈ (lower p).m_globals, g.g_alias = false)
    (hv : ∀ g ∈ (lower p).m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false)
    (hmain : df ∈ (lower p).m_definitions) (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    (hargs : df_args df = [])
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0) :
    ∃ F x, Reach6 p F x ∧ x.top.code = b0.blk_code ∧ GenvPin (lower p) x.st ∧ (∀ aid, x.log aid = none) ∧
      Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) (Equiv.Ops.MemInvInitF4.lowBound (lower p) + 13) ∧
      GOwn (lower p) x.st := by
  obtain ⟨F, fv, s0, h1, hfv, -, -, -, hV, hnull_, htab_, hlib_, -, -, -, ⟨-, -, hT1, -, -, hT4⟩, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [p] []) (lower p) df rfl hba
      hM.nodup hni hal hv Equiv.Ops.GInitF4.iniOf
      (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok) hmain hn
  obtain ⟨σ1, va, hal', σ2, hst, -⟩ := va_ok
    (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) (Z.ofInt 8, some [N.ofNat 1])
    s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  have hrv : runV p = interpreter [string.ofString "todo"] (link_all [p] []) :=
    congrArg (fun a => interpreter [a] (link_all [p] [])) (by decide +kernel)
  have hcomb : combine_lists_varargs (df_args df) (mainArgs (Z.ofInt 8, some [N.ofNat 1])) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs (Z.ofInt 8, some [N.ofNat 1])) := by
    rw [hargs]; rfl
  let x0 : VPos := ⟨entryFrm df b0 (some va), [], callStV s0 σ2 [], fun _ => none⟩
  have he : VMainEntry (lower p) F fv (mainArgs (Z.ofInt 8, some [N.ofNat 1])) s0 x0 :=
    ⟨df, b0, [], mainArgs (Z.ofInt 8, some [N.ofNat 1]), σ1, σ2, va, hmain, hn, hfv, hb0, hcomb,
      hal', hst, rfl⟩
  have hG : GenvPin (lower p) s0 := Equiv.Whole.GlueF4.genvPin_F4 hM hba hV
  have hR : Reach6 p F x0 :=
    ⟨fv, _, s0, x0, hrv ▸ h1, he, .refl _, .inr ⟨Equiv.Whole.GlueF4.entryPin4_F4 hM hba hV, hV⟩, hG,
      ⟨_, rfl⟩, hV, ⟨hnull_, htab_⟩, hlib_, rfl⟩
  have hK := Equiv.Ops.MemInvInitF4.keysBelow_of_vpre hM hba hV
  refine ⟨F, x0, hR, rfl, hG, fun _ => rfl,
    keysBelow_va (by unfold Equiv.Ops.MemInvInitF4.lowBound; omega) _ hK hal' hst, ?_⟩
  obtain ⟨hkeep, hnew⟩ := ownPres_va _ hal' hst
  intro g hg
  have hp : (g.g_ident, g.g_typ) ∈ Equiv.Ops.MainEntryF4.declTab ((lower p).m_declarations ++
      (lower p).m_definitions.map df_prototype) ++ Equiv.Ops.MainEntryF4.globTab (lower p).m_globals :=
    List.mem_append_right _ (List.mem_map_of_mem hg)
  obtain ⟨a, aid, hl, -, -, hle, how⟩ := hT1 _ hp
  refine ⟨a, aid, hl, ?_, ?_⟩
  · intro j hj
    obtain ⟨mb, hmb⟩ := how j hj
    have h2 := hkeep _ _ hmb
    show ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ2) _ = some (mb, some aid)
    revert h2
    cases read_byte_raw_mem (Equiv.Ops.memV σ2) (Z.ofInt (a.toInt + j)) with
    | none => intro h2; cases h2
    | some b => intro h2; obtain ⟨b1, b2⟩ := b; cases h2; exact ⟨b1, rfl⟩
  · intro z mb hz
    change read_byte_raw_mem (Equiv.Ops.memV σ2) z = some (mb, some aid) at hz
    cases h0 : read_byte_raw_mem (Equiv.Ops.memV s0.1) z with
    | none => have := hnew z mb aid hz h0; omega
    | some b =>
      have h2 := hkeep z b h0
      rw [hz] at h2
      obtain ⟨b1, b2⟩ := b
      simp only [Option.map_some, Option.some.injEq] at h2
      subst h2
      exact hT4 _ hp a aid hl z b1 h0

/-! ## NoUnnamedAddrObs: `unnamed_ptrtoint.ll` -/

set_option maxRecDepth 100000 in
theorem modF4_unnamed : Equiv.Ops.MemInvInitF4.ModF4 (lower unnamed_ptrtointP) unnamed_ptrtointM where
  globals := by rw [lower_unnamed_ptrtoint]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_unnamed_ptrtoint]; decide +kernel
  nodup := by rw [lower_unnamed_ptrtoint]; decide +kernel
  noKernel := by decide +kernel

def unnG : global dtyp := unnamed_ptrtointV.m_globals[0]!
def unnDf : definition dtyp (cfg dtyp) := unnamed_ptrtointV.m_definitions[0]!
def unnB0 : block dtyp := (blks (df_instrs unnDf))[0]!

set_option maxRecDepth 10000 in
theorem unn_facts : unnamed_ptrtointV.m_globals = [unnG] ∧ unnamed_ptrtointV.m_definitions = [unnDf] ∧
    unnG.g_constant = true ∧ (g_unnamed_addr unnG).isSome ∧
    RM.find (init (df_instrs unnDf)) (ocfg_map (blks (df_instrs unnDf))) = some unnB0 ∧
    ∃ id t' md c, unnB0.blk_code = ((IId id, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint)
      (DTYPE_Base DTYPE_Pointer) (EXP_Ident (ID_Global unnG.g_ident)) t')), md) :: c := by
  refine ⟨by unfold unnG unnamed_ptrtointV; rfl, by unfold unnDf unnamed_ptrtointV; rfl, by decide +kernel,
    by decide +kernel, rfl, _, _, _, _, rfl⟩

set_option maxRecDepth 100000 in
/-- **Mutation** (NoUnnamedAddrObs): `unnamed_ptrtoint.ll`'s first instruction `ptrtoint ptr @g`
observes the address of the `unnamed_addr` global `@g`, at `@main`'s entry. -/
theorem unnamed_reach_bad : ∃ F x, Reach6 unnamed_ptrtointP F x ∧
    BadUnnamedObs (lower unnamed_ptrtointP) F x := by
  obtain ⟨hgl, hdf, hcst, hun, hfind, id, t', md, c, hcode⟩ := unn_facts
  obtain ⟨F, x, hR, hx, hG, -⟩ := reach6_main0_entry unnamed_ptrtointP unnamed_ptrtointM unnDf unnB0
    modF4_unnamed (by rw [lower_unnamed_ptrtoint]; decide +kernel) (by rw [lower_unnamed_ptrtoint]; decide +kernel)
    (by rw [lower_unnamed_ptrtoint]; decide +kernel) (by rw [lower_unnamed_ptrtoint]; decide +kernel)
    (by rw [lower_unnamed_ptrtoint, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold unnDf unnamed_ptrtointV; rfl) (by unfold unnDf unnamed_ptrtointV; rfl) hfind
  have hg : unnG ∈ (lower unnamed_ptrtointP).m_globals := by
    rw [lower_unnamed_ptrtoint, hgl]; exact List.mem_singleton_self _
  obtain ⟨a, aid, hl, -, -⟩ := hG unnG hg
  refine ⟨F, x, hR, .inl ⟨(DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global unnG.g_ident)), _, a, aid, ?_,
    BadLogGlobalsExamples.evalTo_global hl, by simp [ptrOf, Equiv.Bridge.VPtr.aid?],
    unnG.g_ident, _, a, .inl ⟨unnG, hg, rfl, hcst, hun⟩, hl, by simp [ptrOf, Equiv.Bridge.VPtr.aid?]⟩⟩
  simp [headAddrObs, hx, hcode]

/-- **`unnamed_ptrtoint.ll` fails `NoUnnamedAddrObs`.** -/
theorem not_noUnnamedAddrObs_unnamed : ¬ NoUnnamedAddrObs unnamed_ptrtointP := fun h =>
  let ⟨F, x, hR, hB⟩ := unnamed_reach_bad
  h F x hR hB

set_option autoImplicit false

theorem denote_exp'_convImpure (ct : impure_conversion) (t1 t2 : dtyp) (e : exp dtyp) :
    denote_exp' none (OP_Conversion (CONV_Impure ct) t1 e t2) =
      ITree.bind (denote_exp' (some t1) e) (fun v => Vis (memE (Conv ct t1 v t2)) Ret) := by
  simp only [denote_exp', denote_exp, ITree.bind_eq, withCall_bind]
  congr 1; funext v
  simp only [Vellvm.Semantics.Operations.Conversion.convert, conv, withCall, ITree.trigger, translate_vis, translate_ret, subevent, ReSum.resum]
  rfl

theorem inttoptr_mem (σ : state) (i : _) :
    Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
      (handle_memoryM (Conv Inttoptr (DTYPE_Base (DTYPE_I 64)) (DVALUE_Base (DVALUE_I 64 i)) (DTYPE_Base DTYPE_Pointer))) σ =
      Ret (σ, DVALUE_Base (DVALUE_Pointer (dvalue_base_int_unsigned (DVALUE_I 64 i), none))) := rfl

/-- One `inttoptr` step from an `i64` atom: the result is a pointer with wildcard provenance. -/
theorem inttoptr_step (F : FTab) (dst : raw_id) (e : exp dtyp) (md : List (metadata dtyp)) (va : Option _)
    (s : FusedS) (i : _) (he : atomVal (locals s) (some (DTYPE_Base (DTYPE_I 64))) e = some (DVALUE_Base (DVALUE_I 64 i))) :
    RunsTo F (denote_instr ((IId dst, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr)
        (DTYPE_Base (DTYPE_I 64)) e (DTYPE_Base DTYPE_Pointer))), md) va) s ()
      (withLocals s (Maps.add dst
        (DVALUE_Base (DVALUE_Pointer (dvalue_base_int_unsigned (DVALUE_I 64 i), none))) (locals s))) := by
  have ha := inttoptr_mem s.1 i
  intro T O r _ k
  rw [denote_instr_op, bind_bind, denote_exp'_convImpure, bind_bind]
  refine (VRun_atom r _ _ _ s _ he).trans ?_
  refine (Run_vis_mem r _ _ s _ _ ha).trans ?_
  rw [lwrite_eq, bind_vis, bind_vis]
  refine (r.write _ _ _ (s.1, s.2)).trans (.of_eq ?_)
  simp only [bind_ret_l]

def wcDf : definition dtyp (cfg dtyp) := wild_constV.m_definitions[0]!
def wcB0 : block dtyp := (blks (df_instrs wcDf))[0]!

set_option maxRecDepth 10000 in
theorem wc_facts : wild_constV.m_definitions = [wcDf] ∧ wild_constV.m_globals = [] ∧
    RM.find (init (df_instrs wcDf)) (ocfg_map (blks (df_instrs wcDf))) = some wcB0 ∧
    ∃ pid e md1 vid anns md2 c, wcB0.blk_code =
      ((IId pid, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) (DTYPE_Base (DTYPE_I 64)) e
        (DTYPE_Base DTYPE_Pointer))), md1) ::
      ((IId vid, INSTR_Load (DTYPE_Base (DTYPE_I 32)) (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local pid)) anns), md2) :: c ∧
      ∃ i, (∀ l, atomVal l (some (DTYPE_Base (DTYPE_I 64))) e = some (DVALUE_Base (DVALUE_I 64 i))) ∧
        dvalue_base_int_unsigned (DVALUE_I 64 i) = 4096 :=
  ⟨by unfold wcDf wild_constV; rfl, rfl, rfl, _, _, _, _, _, _, _, rfl, _, fun _ => rfl, by decide +kernel⟩

theorem lowBound_wc : Equiv.Ops.MemInvInitF4.lowBound (lower wild_constP) + 13 ≤ 4096 := by
  rw [lower_wild_const]; decide +kernel


theorem vsteps6_trans {q : mcfg dtyp} {F : FTab} {x y z : VPos} (h1 : VSteps6 q F x y)
    (h2 : VSteps6 q F y z) : VSteps6 q F x z := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact .step h (ih h2)

theorem Reach6.steps {p : Equiv.Fragment.Prog} {F : FTab} {x y : VPos} (h : Reach6 p F x)
    (hxy : VSteps6 (lower p) F x y) : Reach6 p F y :=
  let ⟨fv, a, s0, x0, ht, he, hs, h1, h2, h3, h4⟩ := h
  ⟨fv, a, s0, x0, ht, he, vsteps6_trans hs hxy, h1, h2, h3, h4⟩

/-- **A non-call, non-library instruction step is an F6 step** (`CallPin` is vacuous, the global
environment is kept). -/
theorem vstep6_instr {q : mcfg dtyp} {F : FTab} (fr : VFrm) (i : VInstrT) (c : code dtyp)
    (cs : List VCaller) (s s' : FusedS) (log log' : N → Option LogE)
    (hc : fr.code = i :: c) (hi : isCall i = false) (hr : RunsTo F (denote_instr i fr.va) s () s')
    (hl : logAfter F i s s' log log') (hn : GlueF4.libIntr? i = none ∧ GlueF4.libIO? q i = false)
    (hg : s'.2.2 = s.2.2) :
    VStep6 q F ⟨fr, cs, s, log⟩ ⟨{ fr with code := c }, cs, s', log'⟩ := by
  refine ⟨.inl ⟨VStep.instr fr i c cs s s' log log' hc hi hr hl, ?_, ?_⟩, hg⟩
  · intro i' c' h
    have h' : fr.code = i' :: c' := h
    rw [hc] at h'; injection h' with h1; subst h1; exact hn
  · intro i' c' h hi'
    have h' : fr.code = i' :: c' := h
    rw [hc] at h'; injection h' with h1; subst h1; rw [hi] at hi'; cases hi'

set_option maxRecDepth 100000 in
theorem modF4_wc : Equiv.Ops.MemInvInitF4.ModF4 (lower wild_constP) wild_constM where
  globals := by rw [lower_wild_const]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_wild_const]; decide +kernel
  nodup := by rw [lower_wild_const]; decide +kernel
  noKernel := by decide +kernel

/-- **A `load` through a pointer with no single allocation id is `BadWild`**: the head of `x` is a
`load dt` through `%p`, and `%p` evaluates to a pointer `a` with `VPtr.aid? a = none` (a wildcard
from `inttoptr`, or the empty provenance). -/
theorem badWild_load (F : FTab) (x : VPos) (vId pId : raw_id) (dt : dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (c : code dtyp) (a : Vellvm.Semantics.Interfaces.Pointer.ptr)
    (hx : x.top.code = ((IId vId, INSTR_Load dt (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local pId)) anns), md) :: c)
    (hev : EvalTo F (some (DTYPE_Base DTYPE_Pointer)) (EXP_Ident (ID_Local pId)) x.st (DVALUE_Base (DVALUE_Pointer a)))
    (ha : Equiv.Bridge.VPtr.aid? a = none) : BadWild F x :=
  ⟨(DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local pId)), a,
    by simp [headAccessOps, headAccess, GlueF4.headMemIntr, hx], hev, ha⟩

set_option maxRecDepth 100000 in
/-- **Mutation** (NoWildAccess, no object): `wild_const.ll`'s `load i32, ptr %p` with
`%p = inttoptr i64 4096` is reached on Vellvm's run, and `%p` has wildcard provenance. -/
theorem wild_const_reach_bad : ∃ F x, Reach6 wild_constP F x ∧ BadWild F x := by
  obtain ⟨hdf, hgl, hfind, pid, e, md1, vid, anns, md2, c, hcode, i, hi, -⟩ := wc_facts
  obtain ⟨F, x, hR, hx, -⟩ := reach6_main0_entry wild_constP wild_constM wcDf wcB0
    modF4_wc (by rw [lower_wild_const]; decide +kernel) (by rw [lower_wild_const]; decide +kernel)
    (by rw [lower_wild_const, hgl]; decide) (by rw [lower_wild_const, hgl]; decide)
    (by rw [lower_wild_const, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold wcDf wild_constV; rfl) (by unfold wcDf wild_constV; rfl) hfind
  let cL := ((IId vid, INSTR_Load (DTYPE_Base (DTYPE_I 32)) (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local pid)) anns), md2) :: c
  let a : Vellvm.Semantics.Interfaces.Pointer.ptr := (dvalue_base_int_unsigned (DVALUE_I 64 i), none)
  let pv : dvalue := DVALUE_Base (DVALUE_Pointer a)
  let s1 := withLocals x.st (Maps.add pid pv (locals x.st))
  have st := vstep6_instr (q := lower wild_constP) x.top _ cL x.callers x.st s1 x.log x.log
    (by rw [hx, hcode]) rfl (inttoptr_step F pid e md1 x.top.va x.st i (hi _)) rfl ⟨rfl, rfl⟩ rfl
  have hR1 : Reach6 wild_constP F ⟨{ x.top with code := cL }, x.callers, s1, x.log⟩ :=
    Reach6.steps hR (.step st (.refl _))
  have hev : EvalTo F (some (DTYPE_Base DTYPE_Pointer)) (EXP_Ident (ID_Local pid)) s1 pv := by
    intro T O r _ k
    exact VRun_atom r _ _ k _ pv (Equiv.Sim.RMLaw.lookup_add_eq _ _ _)
  exact ⟨F, _, hR1, badWild_load F _ vid pid _ anns md2 c a rfl hev rfl⟩

/-- **`wild_const.ll` fails `NoWildAccess`.** -/
theorem not_noWildAccess_wild_const : ¬ NoWildAccess wild_constP := fun h =>
  let ⟨F, x, hR, hB⟩ := wild_const_reach_bad
  h F x hR hB

/-! ## StoreInRange: `sir_store_wrap.ll` -/

open Equiv.Whole.RunHypF3Reach (xId w1Id wId ptrT gepI c42 i32 al4 al8 nk_dvd4 hal4 alloca_step store_step
  alloca_al store_base gep_step ss_i32)

set_option maxRecDepth 100000 in
theorem modF4_sw : Equiv.Ops.MemInvInitF4.ModF4 (lower sir_store_wrapP) sir_store_wrapM where
  globals := by rw [lower_sir_store_wrap]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_sir_store_wrap]; decide +kernel
  nodup := by rw [lower_sir_store_wrap]; decide +kernel
  noKernel := by decide +kernel

def swDf : definition dtyp (cfg dtyp) := sir_store_wrapV.m_definitions[0]!
def swB0 : block dtyp := (blks (df_instrs swDf))[0]!
abbrev sId : raw_id := Name (string% "s")

set_option maxRecDepth 10000 in
theorem sw_facts : sir_store_wrapV.m_definitions = [swDf] ∧ sir_store_wrapV.m_globals = [] ∧
    RM.find (init (df_instrs swDf)) (ocfg_map (blks (df_instrs swDf))) = some swB0 ∧
    df_args swDf = [] ∧
    ∃ mdA mdS mdG1 mdG2 mdA2 mdS2 c, swB0.blk_code =
      [((IId xId, INSTR_Alloca i32 [al4]), mdA),
       ((IVoid 0, INSTR_Store (i32, c42) (ptrT, EXP_Ident (ID_Local xId)) [al4]), mdS),
       ((IId w1Id, gepI xId), mdG1),
       ((IId wId, gepI w1Id), mdG2),
       ((IId sId, INSTR_Alloca ptrT [al8]), mdA2),
       ((IVoid 1, INSTR_Store (ptrT, EXP_Ident (ID_Local wId)) (ptrT, EXP_Ident (ID_Local sId)) [al8]), mdS2)] ++ c :=
  ⟨by unfold swDf sir_store_wrapV; rfl, rfl, rfl, by unfold swDf sir_store_wrapV; rfl,
    _, _, _, _, _, _, _, rfl⟩

theorem lowBound_sw : Equiv.Ops.MemInvInitF4.lowBound (lower sir_store_wrapP) < 100 := by
  rw [lower_sir_store_wrap]; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- **Mutation** (StoreInRange, D-0045-b without `memcpy`): on Vellvm's run of `sir_store_wrap.ll`,
`%x`'s address is below `lowBound + 17 < 2^64`, so `%w = %x - 2^64` is negative, and the
`store ptr %w, ptr %s` stores a pointer leaf outside `[0, 2^64)`. -/
theorem sir_store_wrap_reach_bad : ∃ F x, Reach6 sir_store_wrapP F x ∧ BadStoreRange F x := by
  obtain ⟨hdf, hgl, hfind, hargs, mdA, mdS, mdG1, mdG2, mdA2, mdS2, c, hcode⟩ := sw_facts
  obtain ⟨F, x, hR, hx, -, -, hK, -⟩ := reach6_main0_entry sir_store_wrapP sir_store_wrapM swDf swB0
    modF4_sw (by rw [lower_sir_store_wrap]; decide +kernel) (by rw [lower_sir_store_wrap]; decide +kernel)
    (by rw [lower_sir_store_wrap, hgl]; decide) (by rw [lower_sir_store_wrap, hgl]; decide)
    (by rw [lower_sir_store_wrap, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold swDf sir_store_wrapV; rfl) hargs hfind
  have hlb := lowBound_sw
  let cS2 := [((IVoid 1, INSTR_Store (ptrT, EXP_Ident (ID_Local wId)) (ptrT, EXP_Ident (ID_Local sId)) [al8]), mdS2)] ++ c
  let cA2 := ((IId sId, INSTR_Alloca ptrT [al8]), mdA2) :: cS2
  let cG2 := ((IId wId, gepI w1Id), mdG2) :: cA2
  let cG1 := ((IId w1Id, gepI xId), mdG1) :: cG2
  let cS := ((IVoid 0, INSTR_Store (i32, c42) (ptrT, EXP_Ident (ID_Local xId)) [al4]), mdS) :: cG1
  have hxc : x.top.code = ((IId xId, INSTR_Alloca i32 [al4]), mdA) :: cS := by
    rw [hx, hcode]; rfl
  -- the alloca of `%x`
  let s := x.st
  have hnk := Equiv.Ops.MemInvInitF4.nextKey_le (by omega) hK 4
  have hAl := alloca_al i32 4 s.1 rfl
  generalize haddr : Vellvm.Semantics.Handlers.Memory.next_key_with_alignment s.1.state_memory_stack.Memory_stack_memory 4 = addr at hAl
  have hnk' : addr.toInt ≤ (Equiv.Ops.MemInvInitF4.lowBound (lower sir_store_wrapP) + 13 : Nat) + (4 : N).toNat := by
    rw [← haddr]; exact hnk.2
  have h4 : (4 : N).toNat = 4 := rfl
  rw [h4] at hnk'
  have hdvd : (4:Int) ∣ addr.toInt := haddr ▸ nk_dvd4 _
  generalize haid : Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance = aid at hAl
  generalize hσ1 : Equiv.Bridge.VState.allocStack _ aid addr
    (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes i32))) = σ1 at hAl
  let pv : dvalue := DVALUE_Base (DVALUE_Pointer (addr, some [aid]))
  let s1 := withLocals (σ1, s.2) (Maps.add xId pv (locals s))
  have hrunA : RunsTo F (denote_instr ((IId xId, INSTR_Alloca i32 [al4]), mdA) x.top.va) s () s1 :=
    alloca_step F xId i32 [al4] mdA x.top.va rfl s σ1 pv hAl
  have hlp : Maps.lookup xId (locals s1) = some pv := Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  let le : LogE := ⟨addr, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32, declAlign i32 [al4]⟩
  let log1 : N → Option LogE := fun a => if a = aid then some le else x.log a
  have st1 := vstep6_instr (q := lower sir_store_wrapP) x.top _ cS x.callers s s1 x.log log1
    hxc rfl hrunA ⟨1, pv, addr, aid, rfl, hlp, rfl, rfl⟩ ⟨rfl, rfl⟩ rfl
  let fr1 : VFrm := { x.top with code := cS }
  -- the store of 42
  obtain ⟨dv42, hv42⟩ : ∃ dv, atomVal (locals s1) (some i32) c42 = some (DVALUE_Base dv) := ⟨_, rfl⟩
  have hown : ∀ i < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat,
      ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ1) (Z.ofInt (addr.toInt + i)) = some (mb, some aid) := by
    intro i hi
    rw [← hσ1, Equiv.Ops.MainEntryF4.read_alloc]
    split
    · exact ⟨_, rfl⟩
    · rename_i hn
      exact absurd (by rw [Z.toInt_ofInt, Equiv.Ops.MainEntryF4.alloc_bytes_len]; omega) hn
  obtain ⟨σ2, hst⟩ := store_base (DTYPE_I 32) dv42 σ1 addr aid hown
  have hrunS : RunsTo F (denote_instr ((IVoid 0, INSTR_Store (i32, c42) (ptrT, EXP_Ident (ID_Local xId)) [al4]), mdS) x.top.va)
      s1 () (σ2, s1.2) :=
    store_step F 0 i32 ptrT _ (EXP_Ident (ID_Local xId)) [al4] mdS x.top.va s1 _
      (addr, some [aid]) σ2 hv42 hlp (hal4 addr aid hdvd) hst
  have st2 := vstep6_instr (q := lower sir_store_wrapP) fr1 _ cG1 x.callers s1 (σ2, s1.2) log1 log1 rfl rfl hrunS rfl
    ⟨rfl, rfl⟩ rfl
  -- the two `getelementptr`s
  let s2 : FusedS := (σ2, s1.2)
  have hl2 : Maps.lookup xId (locals s2) = some pv := hlp
  obtain ⟨a1, ha1, hg1⟩ := gep_step F w1Id xId mdG1 x.top.va s2 addr (some [aid]) hl2
  let s3 := withLocals s2 (Maps.add w1Id (DVALUE_Base (DVALUE_Pointer (a1, some [aid]))) (locals s2))
  have st3 := vstep6_instr (q := lower sir_store_wrapP) { fr1 with code := cG1 } _ cG2 x.callers s2 s3 log1 log1
    rfl rfl hg1 rfl ⟨rfl, rfl⟩ rfl
  have hl3 : Maps.lookup w1Id (locals s3) = some (DVALUE_Base (DVALUE_Pointer (a1, some [aid]))) := by
    simp only [s3, locals_withLocals]; exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  obtain ⟨a2, ha2, hg2⟩ := gep_step F wId w1Id mdG2 x.top.va s3 a1 (some [aid]) hl3
  let pw : dvalue := DVALUE_Base (DVALUE_Pointer (a2, some [aid]))
  let s4 := withLocals s3 (Maps.add wId pw (locals s3))
  have st4 := vstep6_instr (q := lower sir_store_wrapP) { fr1 with code := cG2 } _ cA2 x.callers s3 s4 log1 log1
    rfl rfl hg2 rfl ⟨rfl, rfl⟩ rfl
  have hl4 : Maps.lookup wId (locals s4) = some pw := by
    simp only [s4, locals_withLocals]; exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  -- the alloca of `%s`
  have hAl2 := alloca_al ptrT 8 s4.1 rfl
  generalize Vellvm.Semantics.Handlers.Memory.next_key_with_alignment s4.1.state_memory_stack.Memory_stack_memory 8 = ab at hAl2
  generalize Vellvm.Semantics.Interfaces.Provenance.next_provenance s4.1.state_provenance = aidb at hAl2
  generalize hσ5 : Equiv.Bridge.VState.allocStack _ _ _ _ = σ5 at hAl2
  let ps : dvalue := DVALUE_Base (DVALUE_Pointer (ab, some [aidb]))
  let s5 := withLocals (σ5, s4.2) (Maps.add sId ps (locals s4))
  have hrunA2 : RunsTo F (denote_instr ((IId sId, INSTR_Alloca ptrT [al8]), mdA2) x.top.va) s4 () s5 :=
    alloca_step F sId ptrT [al8] mdA2 x.top.va rfl s4 σ5 ps hAl2
  have hls : Maps.lookup sId (locals s5) = some ps := Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  have hpsb : ptrOf ps = some (ab, aidb) := by simp [ps, ptrOf, Equiv.Bridge.VPtr.aid?]
  let log2 : N → Option LogE := fun a => if a = aidb then some ⟨ab, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp ptrT, declAlign ptrT [al8]⟩ else log1 a
  have st5 := vstep6_instr (q := lower sir_store_wrapP) { fr1 with code := cA2 } _ cS2 x.callers s4 s5 log1 log2
    rfl rfl hrunA2 ⟨1, ps, ab, aidb, rfl, hls, hpsb, rfl⟩ ⟨rfl, rfl⟩ rfl
  have hl5 : Maps.lookup wId (locals s5) = some pw := by
    simp only [s5, locals_withLocals]
    rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide)]; exact hl4
  have hR5 : Reach6 sir_store_wrapP F ⟨{ fr1 with code := cS2 }, x.callers, s5, log2⟩ :=
    Reach6.steps hR (.step st1 (.step st2 (.step st3 (.step st4 (.step st5 (.refl _))))))
  refine ⟨F, _, hR5, IVoid 1, ptrT, EXP_Ident (ID_Local wId), (ptrT, EXP_Ident (ID_Local sId)), [al8], mdS2, c,
    pw, (a2, some [aid]), rfl, ?_, ?_, ?_⟩
  · intro T O r _ k
    exact VRun_atom r _ _ k _ pw hl5
  · simp [pw, ptrLeaves]
  · intro ⟨h, _⟩
    have h0 : (0 : Int) < addr.toInt := by rw [← haddr]; exact hnk.1
    dsimp only at h
    omega

/-- **`sir_store_wrap.ll` fails `StoreInRange`.** -/
theorem not_storeInRange_sir_store_wrap : ¬ StoreInRange sir_store_wrapP := fun h =>
  let ⟨F, x, hR, hB⟩ := sir_store_wrap_reach_bad
  (h F x hR).1 hB

/-! ## StoreInRange's `ptrtoint` arm: `ptrint_wrap.ll` -/

set_option maxRecDepth 100000 in
theorem modF4_pw : Equiv.Ops.MemInvInitF4.ModF4 (lower ptrint_wrapP) ptrint_wrapM where
  globals := by rw [lower_ptrint_wrap]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_ptrint_wrap]; decide +kernel
  nodup := by rw [lower_ptrint_wrap]; decide +kernel
  noKernel := by decide +kernel

def pwDf : definition dtyp (cfg dtyp) := ptrint_wrapV.m_definitions[0]!
def pwB0 : block dtyp := (blks (df_instrs pwDf))[0]!
abbrev iId : raw_id := Name (string% "i")
/-- `ptrtoint ptr %w to i128`. -/
abbrev p2i128 : instr dtyp :=
  INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (EXP_Ident (ID_Local wId)) (DTYPE_Base (DTYPE_I 128)))

set_option maxRecDepth 10000 in
theorem pw_facts : ptrint_wrapV.m_definitions = [pwDf] ∧ ptrint_wrapV.m_globals = [] ∧
    RM.find (init (df_instrs pwDf)) (ocfg_map (blks (df_instrs pwDf))) = some pwB0 ∧
    df_args pwDf = [] ∧
    ∃ mdA mdS mdG1 mdG2 mdP c, pwB0.blk_code =
      [((IId xId, INSTR_Alloca i32 [al4]), mdA),
       ((IVoid 0, INSTR_Store (i32, c42) (ptrT, EXP_Ident (ID_Local xId)) [al4]), mdS),
       ((IId w1Id, gepI xId), mdG1),
       ((IId wId, gepI w1Id), mdG2),
       ((IId iId, p2i128), mdP)] ++ c :=
  ⟨by unfold pwDf ptrint_wrapV; rfl, rfl, rfl, by unfold pwDf ptrint_wrapV; rfl,
    _, _, _, _, _, _, rfl⟩

theorem lowBound_pw : Equiv.Ops.MemInvInitF4.lowBound (lower ptrint_wrapP) < 100 := by
  rw [lower_ptrint_wrap]; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- **Mutation** (StoreInRange's `ptrtoint` arm, D-0045 at `ptrtoint`): on Vellvm's run of
`ptrint_wrap.ll`, `%x`'s address is below `lowBound + 17 < 2^64`, so `%w = %x - 2^64` is negative,
and the `ptrtoint ptr %w to i128` is `BadPtrIntRange`. Vellvm returns `4294967295` (the high half of
`%w mod 2^128`), LLVM2Lean `0` (its 64-bit address, zero-extended). -/
theorem ptrint_wrap_reach_bad : ∃ F x, Reach6 ptrint_wrapP F x ∧ BadPtrIntRange F x := by
  obtain ⟨hdf, hgl, hfind, hargs, mdA, mdS, mdG1, mdG2, mdP, c, hcode⟩ := pw_facts
  obtain ⟨F, x, hR, hx, -, -, hK, -⟩ := reach6_main0_entry ptrint_wrapP ptrint_wrapM pwDf pwB0
    modF4_pw (by rw [lower_ptrint_wrap]; decide +kernel) (by rw [lower_ptrint_wrap]; decide +kernel)
    (by rw [lower_ptrint_wrap, hgl]; decide) (by rw [lower_ptrint_wrap, hgl]; decide)
    (by rw [lower_ptrint_wrap, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold pwDf ptrint_wrapV; rfl) hargs hfind
  have hlb := lowBound_pw
  let cP := [((IId iId, p2i128), mdP)] ++ c
  let cG2 := ((IId wId, gepI w1Id), mdG2) :: cP
  let cG1 := ((IId w1Id, gepI xId), mdG1) :: cG2
  let cS := ((IVoid 0, INSTR_Store (i32, c42) (ptrT, EXP_Ident (ID_Local xId)) [al4]), mdS) :: cG1
  have hxc : x.top.code = ((IId xId, INSTR_Alloca i32 [al4]), mdA) :: cS := by
    rw [hx, hcode]; rfl
  -- the alloca of `%x`
  let s := x.st
  have hnk := Equiv.Ops.MemInvInitF4.nextKey_le (by omega) hK 4
  have hAl := alloca_al i32 4 s.1 rfl
  generalize haddr : Vellvm.Semantics.Handlers.Memory.next_key_with_alignment s.1.state_memory_stack.Memory_stack_memory 4 = addr at hAl
  have hnk' : addr.toInt ≤ (Equiv.Ops.MemInvInitF4.lowBound (lower ptrint_wrapP) + 13 : Nat) + (4 : N).toNat := by
    rw [← haddr]; exact hnk.2
  have h4 : (4 : N).toNat = 4 := rfl
  rw [h4] at hnk'
  have hdvd : (4:Int) ∣ addr.toInt := haddr ▸ nk_dvd4 _
  generalize haid : Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance = aid at hAl
  generalize hσ1 : Equiv.Bridge.VState.allocStack _ aid addr
    (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes i32))) = σ1 at hAl
  let pv : dvalue := DVALUE_Base (DVALUE_Pointer (addr, some [aid]))
  let s1 := withLocals (σ1, s.2) (Maps.add xId pv (locals s))
  have hrunA : RunsTo F (denote_instr ((IId xId, INSTR_Alloca i32 [al4]), mdA) x.top.va) s () s1 :=
    alloca_step F xId i32 [al4] mdA x.top.va rfl s σ1 pv hAl
  have hlp : Maps.lookup xId (locals s1) = some pv := Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  let le : LogE := ⟨addr, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32, declAlign i32 [al4]⟩
  let log1 : N → Option LogE := fun a => if a = aid then some le else x.log a
  have st1 := vstep6_instr (q := lower ptrint_wrapP) x.top _ cS x.callers s s1 x.log log1
    hxc rfl hrunA ⟨1, pv, addr, aid, rfl, hlp, rfl, rfl⟩ ⟨rfl, rfl⟩ rfl
  let fr1 : VFrm := { x.top with code := cS }
  -- the store of 42
  obtain ⟨dv42, hv42⟩ : ∃ dv, atomVal (locals s1) (some i32) c42 = some (DVALUE_Base dv) := ⟨_, rfl⟩
  have hown : ∀ i < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat,
      ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ1) (Z.ofInt (addr.toInt + i)) = some (mb, some aid) := by
    intro i hi
    rw [← hσ1, Equiv.Ops.MainEntryF4.read_alloc]
    split
    · exact ⟨_, rfl⟩
    · rename_i hn
      exact absurd (by rw [Z.toInt_ofInt, Equiv.Ops.MainEntryF4.alloc_bytes_len]; omega) hn
  obtain ⟨σ2, hst⟩ := store_base (DTYPE_I 32) dv42 σ1 addr aid hown
  have hrunS : RunsTo F (denote_instr ((IVoid 0, INSTR_Store (i32, c42) (ptrT, EXP_Ident (ID_Local xId)) [al4]), mdS) x.top.va)
      s1 () (σ2, s1.2) :=
    store_step F 0 i32 ptrT _ (EXP_Ident (ID_Local xId)) [al4] mdS x.top.va s1 _
      (addr, some [aid]) σ2 hv42 hlp (hal4 addr aid hdvd) hst
  have st2 := vstep6_instr (q := lower ptrint_wrapP) fr1 _ cG1 x.callers s1 (σ2, s1.2) log1 log1 rfl rfl hrunS rfl
    ⟨rfl, rfl⟩ rfl
  -- the two `getelementptr`s
  let s2 : FusedS := (σ2, s1.2)
  have hl2 : Maps.lookup xId (locals s2) = some pv := hlp
  obtain ⟨a1, ha1, hg1⟩ := gep_step F w1Id xId mdG1 x.top.va s2 addr (some [aid]) hl2
  let s3 := withLocals s2 (Maps.add w1Id (DVALUE_Base (DVALUE_Pointer (a1, some [aid]))) (locals s2))
  have st3 := vstep6_instr (q := lower ptrint_wrapP) { fr1 with code := cG1 } _ cG2 x.callers s2 s3 log1 log1
    rfl rfl hg1 rfl ⟨rfl, rfl⟩ rfl
  have hl3 : Maps.lookup w1Id (locals s3) = some (DVALUE_Base (DVALUE_Pointer (a1, some [aid]))) := by
    simp only [s3, locals_withLocals]; exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  obtain ⟨a2, ha2, hg2⟩ := gep_step F wId w1Id mdG2 x.top.va s3 a1 (some [aid]) hl3
  let pw : dvalue := DVALUE_Base (DVALUE_Pointer (a2, some [aid]))
  let s4 := withLocals s3 (Maps.add wId pw (locals s3))
  have st4 := vstep6_instr (q := lower ptrint_wrapP) { fr1 with code := cG2 } _ cP x.callers s3 s4 log1 log1
    rfl rfl hg2 rfl ⟨rfl, rfl⟩ rfl
  have hl4 : Maps.lookup wId (locals s4) = some pw := by
    simp only [s4, locals_withLocals]; exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  have hR4 : Reach6 ptrint_wrapP F ⟨{ fr1 with code := cP }, x.callers, s4, log1⟩ :=
    Reach6.steps hR (.step st1 (.step st2 (.step st3 (.step st4 (.refl _)))))
  refine ⟨F, _, hR4, IId iId, ptrT, EXP_Ident (ID_Local wId), 128, mdP, c, (a2, some [aid]), rfl,
    by decide, ?_, ?_⟩
  · intro T O r _ k
    exact VRun_atom r _ _ k _ pw hl4
  · intro ⟨h, _⟩
    have h0 : (0 : Int) < addr.toInt := by rw [← haddr]; exact hnk.1
    dsimp only at h
    omega

/-- **`ptrint_wrap.ll` fails `StoreInRange`** (its `ptrtoint` arm). -/
theorem not_storeInRange_ptrint_wrap : ¬ StoreInRange ptrint_wrapP := fun h =>
  let ⟨F, x, hR, hB⟩ := ptrint_wrap_reach_bad
  (h F x hR).2 hB

/-! ### StoreInRange instance: `sir_store_ok.ll`, at the reached pointer store -/

set_option maxRecDepth 100000 in
theorem modF4_so : Equiv.Ops.MemInvInitF4.ModF4 (lower sir_store_okP) sir_store_okM where
  globals := by rw [lower_sir_store_ok]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_sir_store_ok]; decide +kernel
  nodup := by rw [lower_sir_store_ok]; decide +kernel
  noKernel := by decide +kernel

def soDf : definition dtyp (cfg dtyp) := sir_store_okV.m_definitions[0]!
def soB0 : block dtyp := (blks (df_instrs soDf))[0]!

set_option maxRecDepth 10000 in
theorem so_facts : sir_store_okV.m_definitions = [soDf] ∧ sir_store_okV.m_globals = [] ∧
    RM.find (init (df_instrs soDf)) (ocfg_map (blks (df_instrs soDf))) = some soB0 ∧
    df_args soDf = [] ∧
    ∃ mdA mdS mdA2 mdS2 c, soB0.blk_code =
      [((IId xId, INSTR_Alloca i32 [al4]), mdA),
       ((IVoid 0, INSTR_Store (i32, c42) (ptrT, EXP_Ident (ID_Local xId)) [al4]), mdS),
       ((IId sId, INSTR_Alloca ptrT [al8]), mdA2),
       ((IVoid 1, INSTR_Store (ptrT, EXP_Ident (ID_Local xId)) (ptrT, EXP_Ident (ID_Local sId)) [al8]), mdS2)] ++ c :=
  ⟨by unfold soDf sir_store_okV; rfl, rfl, rfl, by unfold soDf sir_store_okV; rfl,
    _, _, _, _, _, rfl⟩

theorem lowBound_so : Equiv.Ops.MemInvInitF4.lowBound (lower sir_store_okP) < 100 := by
  rw [lower_sir_store_ok]; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- **Instance** (StoreInRange, `sir_store_ok.ll`), at the reached pointer store: on Vellvm's run,
the `store ptr %x, ptr %s` is reached and is not `BadStoreRange`: its only pointer leaf is `%x`'s
address, in `(0, lowBound + 17] ⊆ [0, 2^64)`. This is the store position only; the other
positions are an `i32` store (no pointer leaf), `alloca`s, `load`s and `ret`, but the `∀`-over-`Reach6`
form `StoreInRange` is not proved. -/
theorem sir_store_ok_store_ok : ∃ F x, Reach6 sir_store_okP F x ∧
    (∃ id tv ev pa anns md c, x.top.code = ((id, INSTR_Store (tv, ev) pa anns), md) :: c) ∧
    ¬ BadStoreRange F x := by
  obtain ⟨hdf, hgl, hfind, hargs, mdA, mdS, mdA2, mdS2, c, hcode⟩ := so_facts
  obtain ⟨F, x, hR, hx, -, -, hK, -⟩ := reach6_main0_entry sir_store_okP sir_store_okM soDf soB0
    modF4_so (by rw [lower_sir_store_ok]; decide +kernel) (by rw [lower_sir_store_ok]; decide +kernel)
    (by rw [lower_sir_store_ok, hgl]; decide) (by rw [lower_sir_store_ok, hgl]; decide)
    (by rw [lower_sir_store_ok, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold soDf sir_store_okV; rfl) hargs hfind
  have hlb := lowBound_so
  let cS2 := [((IVoid 1, INSTR_Store (ptrT, EXP_Ident (ID_Local xId)) (ptrT, EXP_Ident (ID_Local sId)) [al8]), mdS2)] ++ c
  let cA2 := ((IId sId, INSTR_Alloca ptrT [al8]), mdA2) :: cS2
  let cS := ((IVoid 0, INSTR_Store (i32, c42) (ptrT, EXP_Ident (ID_Local xId)) [al4]), mdS) :: cA2
  have hxc : x.top.code = ((IId xId, INSTR_Alloca i32 [al4]), mdA) :: cS := by
    rw [hx, hcode]; rfl
  let s := x.st
  have hnk := Equiv.Ops.MemInvInitF4.nextKey_le (by omega) hK 4
  have hAl := alloca_al i32 4 s.1 rfl
  generalize haddr : Vellvm.Semantics.Handlers.Memory.next_key_with_alignment s.1.state_memory_stack.Memory_stack_memory 4 = addr at hAl
  have hnk' : addr.toInt ≤ (Equiv.Ops.MemInvInitF4.lowBound (lower sir_store_okP) + 13 : Nat) + (4 : N).toNat := by
    rw [← haddr]; exact hnk.2
  have h4 : (4 : N).toNat = 4 := rfl
  rw [h4] at hnk'
  have hdvd : (4:Int) ∣ addr.toInt := haddr ▸ nk_dvd4 _
  generalize haid : Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance = aid at hAl
  generalize hσ1 : Equiv.Bridge.VState.allocStack _ aid addr
    (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes i32))) = σ1 at hAl
  let pv : dvalue := DVALUE_Base (DVALUE_Pointer (addr, some [aid]))
  let s1 := withLocals (σ1, s.2) (Maps.add xId pv (locals s))
  have hrunA : RunsTo F (denote_instr ((IId xId, INSTR_Alloca i32 [al4]), mdA) x.top.va) s () s1 :=
    alloca_step F xId i32 [al4] mdA x.top.va rfl s σ1 pv hAl
  have hlp : Maps.lookup xId (locals s1) = some pv := Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  let le : LogE := ⟨addr, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32, declAlign i32 [al4]⟩
  let log1 : N → Option LogE := fun a => if a = aid then some le else x.log a
  have st1 := vstep6_instr (q := lower sir_store_okP) x.top _ cS x.callers s s1 x.log log1
    hxc rfl hrunA ⟨1, pv, addr, aid, rfl, hlp, rfl, rfl⟩ ⟨rfl, rfl⟩ rfl
  let fr1 : VFrm := { x.top with code := cS }
  obtain ⟨dv42, hv42⟩ : ∃ dv, atomVal (locals s1) (some i32) c42 = some (DVALUE_Base dv) := ⟨_, rfl⟩
  have hown : ∀ i < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat,
      ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ1) (Z.ofInt (addr.toInt + i)) = some (mb, some aid) := by
    intro i hi
    rw [← hσ1, Equiv.Ops.MainEntryF4.read_alloc]
    split
    · exact ⟨_, rfl⟩
    · rename_i hn
      exact absurd (by rw [Z.toInt_ofInt, Equiv.Ops.MainEntryF4.alloc_bytes_len]; omega) hn
  obtain ⟨σ2, hst⟩ := store_base (DTYPE_I 32) dv42 σ1 addr aid hown
  have hrunS : RunsTo F (denote_instr ((IVoid 0, INSTR_Store (i32, c42) (ptrT, EXP_Ident (ID_Local xId)) [al4]), mdS) x.top.va)
      s1 () (σ2, s1.2) :=
    store_step F 0 i32 ptrT _ (EXP_Ident (ID_Local xId)) [al4] mdS x.top.va s1 _
      (addr, some [aid]) σ2 hv42 hlp (hal4 addr aid hdvd) hst
  have st2 := vstep6_instr (q := lower sir_store_okP) fr1 _ cA2 x.callers s1 (σ2, s1.2) log1 log1 rfl rfl hrunS rfl
    ⟨rfl, rfl⟩ rfl
  let s2 : FusedS := (σ2, s1.2)
  have hl2 : Maps.lookup xId (locals s2) = some pv := hlp
  have hAl2 := alloca_al ptrT 8 s2.1 rfl
  generalize Vellvm.Semantics.Handlers.Memory.next_key_with_alignment s2.1.state_memory_stack.Memory_stack_memory 8 = ab at hAl2
  generalize Vellvm.Semantics.Interfaces.Provenance.next_provenance s2.1.state_provenance = aidb at hAl2
  generalize hσ5 : Equiv.Bridge.VState.allocStack _ _ _ _ = σ5 at hAl2
  let ps : dvalue := DVALUE_Base (DVALUE_Pointer (ab, some [aidb]))
  let s5 := withLocals (σ5, s2.2) (Maps.add sId ps (locals s2))
  have hrunA2 : RunsTo F (denote_instr ((IId sId, INSTR_Alloca ptrT [al8]), mdA2) x.top.va) s2 () s5 :=
    alloca_step F sId ptrT [al8] mdA2 x.top.va rfl s2 σ5 ps hAl2
  have hls : Maps.lookup sId (locals s5) = some ps := Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  have hpsb : ptrOf ps = some (ab, aidb) := by simp [ps, ptrOf, Equiv.Bridge.VPtr.aid?]
  let log2 : N → Option LogE := fun a => if a = aidb then some ⟨ab, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp ptrT, declAlign ptrT [al8]⟩ else log1 a
  have st5 := vstep6_instr (q := lower sir_store_okP) { fr1 with code := cA2 } _ cS2 x.callers s2 s5 log1 log2
    rfl rfl hrunA2 ⟨1, ps, ab, aidb, rfl, hls, hpsb, rfl⟩ ⟨rfl, rfl⟩ rfl
  have hl5 : Maps.lookup xId (locals s5) = some pv := by
    simp only [s5, locals_withLocals]
    rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide)]; exact hl2
  have hR5 : Reach6 sir_store_okP F ⟨{ fr1 with code := cS2 }, x.callers, s5, log2⟩ :=
    Reach6.steps hR (.step st1 (.step st2 (.step st5 (.refl _))))
  have hev : EvalTo F (some ptrT) (EXP_Ident (ID_Local xId)) s5 pv := by
    intro T O r _ k
    exact VRun_atom r _ _ k _ pv hl5
  refine ⟨F, _, hR5, ⟨_, _, _, _, _, _, _, rfl⟩, ?_⟩
  rintro ⟨id, t, ev, pa, anns, md, c', v, a, hh, hev', ha, hnr⟩
  simp only [cS2, List.singleton_append, List.cons.injEq, Prod.mk.injEq, instr.INSTR_Store.injEq] at hh
  obtain ⟨⟨⟨-, ⟨rfl, rfl⟩, -, -⟩, -⟩, -⟩ := hh
  have := Equiv.Whole.RunHypF3Reach.EvalTo.det hev hev'
  subst this
  simp only [pv, ptrLeaves, List.mem_singleton] at ha
  subst ha
  have h0 : (0 : Int) < addr.toInt := by rw [← haddr]; exact hnk.1
  exact hnr ⟨by dsimp only; omega, by dsimp only; omega⟩

/-! ### StoreInRange's `ptrtoint` arm, instance: `ptrint_ok.ll`, at the reached `ptrtoint` -/

set_option maxRecDepth 100000 in
theorem modF4_po : Equiv.Ops.MemInvInitF4.ModF4 (lower ptrint_okP) ptrint_okM where
  globals := by rw [lower_ptrint_ok]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_ptrint_ok]; decide +kernel
  nodup := by rw [lower_ptrint_ok]; decide +kernel
  noKernel := by decide +kernel

def poDf : definition dtyp (cfg dtyp) := ptrint_okV.m_definitions[0]!
def poB0 : block dtyp := (blks (df_instrs poDf))[0]!
/-- `ptrtoint ptr %x to i128`. -/
abbrev p2i128x : instr dtyp :=
  INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (EXP_Ident (ID_Local xId)) (DTYPE_Base (DTYPE_I 128)))

set_option maxRecDepth 10000 in
theorem po_facts : ptrint_okV.m_definitions = [poDf] ∧ ptrint_okV.m_globals = [] ∧
    RM.find (init (df_instrs poDf)) (ocfg_map (blks (df_instrs poDf))) = some poB0 ∧
    df_args poDf = [] ∧
    ∃ mdA mdS mdP c, poB0.blk_code =
      [((IId xId, INSTR_Alloca i32 [al4]), mdA),
       ((IVoid 0, INSTR_Store (i32, c42) (ptrT, EXP_Ident (ID_Local xId)) [al4]), mdS),
       ((IId iId, p2i128x), mdP)] ++ c :=
  ⟨by unfold poDf ptrint_okV; rfl, rfl, rfl, by unfold poDf ptrint_okV; rfl,
    _, _, _, _, rfl⟩

theorem lowBound_po : Equiv.Ops.MemInvInitF4.lowBound (lower ptrint_okP) < 100 := by
  rw [lower_ptrint_ok]; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- **Instance** (StoreInRange's `ptrtoint` arm, `ptrint_ok.ll`), at the reached `ptrtoint`: on
Vellvm's run, the `ptrtoint ptr %x to i128` is reached and is not `BadPtrIntRange`: `%x`'s address is
in `(0, lowBound + 17] ⊆ [0, 2^64)`. Both sides return `0`. The `∀`-over-`Reach6` form, both arms, is
`F6PtrIntRun.storeInRange_ptrint_ok`. -/
theorem ptrint_ok_ptrtoint_ok : ∃ F x, Reach6 ptrint_okP F x ∧
    (∃ md c, x.top.code = ((IId iId, p2i128x), md) :: c) ∧ ¬ BadPtrIntRange F x := by
  obtain ⟨hdf, hgl, hfind, hargs, mdA, mdS, mdP, c, hcode⟩ := po_facts
  obtain ⟨F, x, hR, hx, -, -, hK, -⟩ := reach6_main0_entry ptrint_okP ptrint_okM poDf poB0
    modF4_po (by rw [lower_ptrint_ok]; decide +kernel) (by rw [lower_ptrint_ok]; decide +kernel)
    (by rw [lower_ptrint_ok, hgl]; decide) (by rw [lower_ptrint_ok, hgl]; decide)
    (by rw [lower_ptrint_ok, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold poDf ptrint_okV; rfl) hargs hfind
  have hlb := lowBound_po
  let cP := [((IId iId, p2i128x), mdP)] ++ c
  let cS := ((IVoid 0, INSTR_Store (i32, c42) (ptrT, EXP_Ident (ID_Local xId)) [al4]), mdS) :: cP
  have hxc : x.top.code = ((IId xId, INSTR_Alloca i32 [al4]), mdA) :: cS := by
    rw [hx, hcode]; rfl
  let s := x.st
  have hnk := Equiv.Ops.MemInvInitF4.nextKey_le (by omega) hK 4
  have hAl := alloca_al i32 4 s.1 rfl
  generalize haddr : Vellvm.Semantics.Handlers.Memory.next_key_with_alignment s.1.state_memory_stack.Memory_stack_memory 4 = addr at hAl
  have hnk' : addr.toInt ≤ (Equiv.Ops.MemInvInitF4.lowBound (lower ptrint_okP) + 13 : Nat) + (4 : N).toNat := by
    rw [← haddr]; exact hnk.2
  have h4 : (4 : N).toNat = 4 := rfl
  rw [h4] at hnk'
  have hdvd : (4:Int) ∣ addr.toInt := haddr ▸ nk_dvd4 _
  generalize haid : Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance = aid at hAl
  generalize hσ1 : Equiv.Bridge.VState.allocStack _ aid addr
    (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes i32))) = σ1 at hAl
  let pv : dvalue := DVALUE_Base (DVALUE_Pointer (addr, some [aid]))
  let s1 := withLocals (σ1, s.2) (Maps.add xId pv (locals s))
  have hrunA : RunsTo F (denote_instr ((IId xId, INSTR_Alloca i32 [al4]), mdA) x.top.va) s () s1 :=
    alloca_step F xId i32 [al4] mdA x.top.va rfl s σ1 pv hAl
  have hlp : Maps.lookup xId (locals s1) = some pv := Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  let le : LogE := ⟨addr, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32, declAlign i32 [al4]⟩
  let log1 : N → Option LogE := fun a => if a = aid then some le else x.log a
  have st1 := vstep6_instr (q := lower ptrint_okP) x.top _ cS x.callers s s1 x.log log1
    hxc rfl hrunA ⟨1, pv, addr, aid, rfl, hlp, rfl, rfl⟩ ⟨rfl, rfl⟩ rfl
  let fr1 : VFrm := { x.top with code := cS }
  obtain ⟨dv42, hv42⟩ : ∃ dv, atomVal (locals s1) (some i32) c42 = some (DVALUE_Base dv) := ⟨_, rfl⟩
  have hown : ∀ i < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat,
      ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ1) (Z.ofInt (addr.toInt + i)) = some (mb, some aid) := by
    intro i hi
    rw [← hσ1, Equiv.Ops.MainEntryF4.read_alloc]
    split
    · exact ⟨_, rfl⟩
    · rename_i hn
      exact absurd (by rw [Z.toInt_ofInt, Equiv.Ops.MainEntryF4.alloc_bytes_len]; omega) hn
  obtain ⟨σ2, hst⟩ := store_base (DTYPE_I 32) dv42 σ1 addr aid hown
  have hrunS : RunsTo F (denote_instr ((IVoid 0, INSTR_Store (i32, c42) (ptrT, EXP_Ident (ID_Local xId)) [al4]), mdS) x.top.va)
      s1 () (σ2, s1.2) :=
    store_step F 0 i32 ptrT _ (EXP_Ident (ID_Local xId)) [al4] mdS x.top.va s1 _
      (addr, some [aid]) σ2 hv42 hlp (hal4 addr aid hdvd) hst
  have st2 := vstep6_instr (q := lower ptrint_okP) fr1 _ cP x.callers s1 (σ2, s1.2) log1 log1 rfl rfl hrunS rfl
    ⟨rfl, rfl⟩ rfl
  let s2 : FusedS := (σ2, s1.2)
  have hl2 : Maps.lookup xId (locals s2) = some pv := hlp
  have hR2 : Reach6 ptrint_okP F ⟨{ fr1 with code := cP }, x.callers, s2, log1⟩ :=
    Reach6.steps hR (.step st1 (.step st2 (.refl _)))
  have hev : EvalTo F (some ptrT) (EXP_Ident (ID_Local xId)) s2 pv := by
    intro T O r _ k
    exact VRun_atom r _ _ k _ pv hl2
  refine ⟨F, _, hR2, ⟨_, _, rfl⟩, ?_⟩
  rintro ⟨id, t, e, sz, md, c', a, hh, -, hev', hnr⟩
  simp only [cP, List.singleton_append, List.cons.injEq, Prod.mk.injEq, instr.INSTR_Op.injEq,
    exp.OP_Conversion.injEq] at hh
  obtain ⟨⟨⟨-, ⟨-, rfl, rfl, -⟩⟩, -⟩, -⟩ := hh
  have := Equiv.Whole.RunHypF3Reach.EvalTo.det hev hev'
  simp only [pv, dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq] at this
  subst this
  have h0 : (0 : Int) < addr.toInt := by rw [← haddr]; exact hnk.1
  exact hnr ⟨by dsimp only; omega, by dsimp only; omega⟩

/-! ## AddrAdmissible: `heap_gap.ll` -/

open Vellvm.Semantics.Handlers.Memory (next_key_with_alignment) in
/-- **The next key from the greatest key**: when `top` is a key and every key is at most `top`,
the next key at `al` is `top + 1` rounded up to `al`. -/
theorem nextKey_of_top {A : Type} (M : Vellvm.Utils.IntMaps.IM.t A) (al : N) (top : Z)
    (htop : Vellvm.Utils.IntMaps.IM.find top M ≠ none) (h0 : 0 ≤ top.toInt)
    (hle : ∀ k, Vellvm.Utils.IntMaps.IM.find k M ≠ none → k.toInt ≤ top.toInt) :
    (next_key_with_alignment M al).toInt = (LLVM2Lean.IR.alignTo (top.toInt.toNat + 1) al.toNat : Nat) := by
  obtain ⟨km, hg, hkm⟩ := Equiv.Sim.VMainF1.mem_of_find M top htop
  have hkey : Vellvm.Utils.IntMaps.IM.find km M ≠ none := by
    let T : Std.TreeMap Z A Vellvm.Utils.IntMaps.IM.cmp := M
    have hm : km ∈ T := Std.TreeMap.mem_iff_contains.2 (Std.TreeMap.contains_maxKey? hg)
    show T.get? km ≠ none
    rw [Std.TreeMap.get?_eq_getElem?]
    exact Option.isSome_iff_ne_none.1 (Std.TreeMap.mem_iff_isSome_getElem?.1 hm)
  have hk2 := hle km hkey
  unfold next_key_with_alignment
  rw [hg]
  simp only [Equiv.Bridge.Num.Z_of_N_toInt]
  have e : (Vellvm.Semantics.Handlers.Memory.pad_to al (1 + Z.to_N km)).toNat =
      LLVM2Lean.IR.alignTo (1 + Z.to_N km).toNat al.toNat := Equiv.Ops.pad_to_toNat _ _
  have h2 : (1 + Z.to_N km : N).toNat = 1 + km.toInt.toNat := by
    show (N.add _ _).toNat = _
    rw [Equiv.Bridge.Num.N_add_toNat, Equiv.Bridge.Num.Z_to_N_toNat]; rfl
  rw [e, h2, show 1 + km.toInt.toNat = top.toInt.toNat + 1 by omega]

section heapGap
open Equiv.Sim Equiv.Sim.Call
open Vellvm.Semantics.Handlers.Memory (next_key_with_alignment)

/-! The two library-call lemmas below are copies of `FreeF4Examples.runsTo_intrCall` and
`intr_malloc_run` (`FreeF4Run.lean`), whose module cannot be imported next to `F6`
(`Equiv.Ops.MemDiff` and `Equiv.Sim.InstrF3` both define `LLVM2Lean.IR.Mem.check.eq_1`). -/

/-- **A memory-intrinsic call instruction runs** (`RunsTo`): the call of `@s`, an intrinsic of a
`MemFam` family, with no attributes, whose handler returns `v` in `σ'`, goes to `σ'` with `v`
written to the instruction's local. -/
theorem runsTo_intrCall (F : FTab) (id : instr_id) (dt : dtyp) (s : string)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (md : List (metadata dtyp))
    (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)
    (fam : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_family)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s = some fam) (hfam : MemFam fam)
    (hpa : args.all (fun p => p.2.isEmpty) = true) (hmd : metadata_range md = none)
    (st : FusedS) (dvs : List dvalue)
    (hdvs : args.mapM (fun p => atomVal (locals st) (some p.1.1) p.1.2) = some dvs)
    (σ' : Equiv.Bridge.VState) (v : dvalue)
    (h : Equiv.Ops.runMemE (handle_intrinsicM (Intrinsic dt s (callArgs args dvs) va)) st.1 =
      .raise_ret (σ', .inr v)) :
    RunsTo F (denote_instr ((id, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name s))) args [] []), md) va)
      st () (callWrite id v (σ', st.2)) := by
  intro T O r _ k
  have hfa : ann_fun_attributes ([] : List (annotation dtyp)) = [] := rfl
  have e1 : TauTo (r.run (ITree.bind (denote_instr ((id, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name s)))
        args [] []), md) va) k) st)
      (r.run (Vis (intrE (Intrinsic dt s (callArgs args dvs) va))
        (fun y => ITree.bind (callPost id dt [] md y) k)) st) := by
    simp only [denote_instr, operand_bundles_nil, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp, hint,
      ITree.bind_eq, bind_bind, bind_ret_l, hfa, check_call_return_args]
    refine (VRun_call_args r _ args hpa _ st dvs hdvs).trans ?_
    simp only [intrinsic, ITree.trigger, bind_vis, bind_ret_l]
    refine .of_eq ?_
    simp only [callPost, hfa, bind_bind, intrE]
    congr 2; funext y; congr 1; funext res
    cases res <;> cases id <;> rfl
  refine e1.trans ?_
  refine (r.intr _ _ _ va fam hint hfam _ st σ' (.inr v) (by rw [Equiv.Ops.memM_interp_eq_runMemE, h]; rfl)).trans ?_
  exact VRun_call_post r id dt [] md hfa rfl hmd k _ v



/-- `malloc(n)` as an intrinsic event: a fresh block of `n` poison bytes at `next_key_with_alignment`
(`handle_intrinsicM`'s `Intr_malloc` arm, `runMemE_malloc_bytes`). -/
theorem intr_malloc_run (dt t : dtyp) (sz : positive) (x : Vellvm.Numeric.Integers.bit_int sz) (va)
    (σ : Equiv.Bridge.VState) :
    Equiv.Ops.runMemE (handle_intrinsicM (Intrinsic dt (string% "malloc") [(t, DVALUE_Base (DVALUE_I sz x))] va)) σ =
      let aid := Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance
      let addr := Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
        σ.state_memory_stack.Memory_stack_memory 8
      .raise_ret (Equiv.Bridge.VState.allocHeap { σ with state_provenance := aid } aid addr
        (generate_num_poison_bytes (Z.to_N (Vellvm.Numeric.Integers.unsigned sz x))),
        .inr (DVALUE_Base (DVALUE_Pointer (addr, some [aid])))) := by
  simp only [handle_intrinsicM, Equiv.Sim.memS_bind_eq, Equiv.Ops.runMemE_bind, Equiv.Ops.runMemE_lift,
    Equiv.Ops.heap_names_intrinsic.1]
  have : Vellvm.Utils.ListUtil.map_monad Vellvm.Semantics.DynamicValues.dvalue_to_dvalue_base
      (List.map Prod.snd [(t, DVALUE_Base (DVALUE_I sz x))]) = .raise_ret [DVALUE_I sz x] := rfl
  rw [this]
  show (Equiv.Ops.runMemE (handle_malloc [DVALUE_I sz x] 8) σ >>= _) = _
  rw [Equiv.Ops.handle_malloc_I, Equiv.Ops.runMemE_malloc_bytes]
  rfl


abbrev mallocE : exp dtyp := EXP_Ident (ID_Global (Name (string% "malloc")))
abbrev pId : raw_id := Name (string% "p")
abbrev qId : raw_id := Name (string% "q")

abbrev c8 : exp dtyp := EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D8))
def dv8 : dvalue := DVALUE_Base (DVALUE_I 64 (Vellvm.Semantics.VellvmIntegers.repr
  (Vellvm.Semantics.Attributes.denote_int_syntax (Number.IntDecimal (Decimal.Pos Decimal.Nil.D8)))))
theorem atom_c8 (l : Vellvm.Semantics.Handlers.Local.local_env) : atomVal l (some (DTYPE_Base (DTYPE_I 64))) c8 = some dv8 := rfl

/-- `%x = call ptr @malloc(i64 8)`. -/
abbrev mallocI8 (x : raw_id) (m : List (metadata dtyp)) : VInstrT :=
  ((IId x, INSTR_Call (DTYPE_Base DTYPE_Pointer, mallocE) [((DTYPE_Base (DTYPE_I 64), c8), [])] [] []), m)

abbrev bytes8 : List Vellvm.Semantics.MemoryBytes.memory_byte :=
  generate_num_poison_bytes (Z.to_N (Vellvm.Numeric.Integers.unsigned 64
    (Vellvm.Semantics.VellvmIntegers.repr
      (Vellvm.Semantics.Attributes.denote_int_syntax (Number.IntDecimal (Decimal.Pos Decimal.Nil.D8))))))

theorem bytes8_len : bytes8.length = 8 := by
  show (generate_num_poison_bytes _).length = 8
  rw [Equiv.Ops.generate_num_poison_bytes_eq, List.length_replicate]; with_unfolding_all decide

/-- Vellvm's address of the next `malloc` block (alignment 8). -/
abbrev nk8 (st : FusedS) : Z := next_key_with_alignment st.1.state_memory_stack.Memory_stack_memory 8
abbrev np8 (st : FusedS) : N := Vellvm.Semantics.Interfaces.Provenance.next_provenance st.1.state_provenance

abbrev malloc8St (st : FusedS) (x : raw_id) : FusedS :=
  Equiv.Sim.Call.callWrite (IId x) (DVALUE_Base (DVALUE_Pointer (nk8 st, some [np8 st])))
    (Equiv.Bridge.VState.allocHeap { st.1 with state_provenance := np8 st } (np8 st) (nk8 st) bytes8, st.2)

theorem malloc8_step (F : FTab) (x : raw_id) (m : List (metadata dtyp)) (hm : metadata_range m = none)
    (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr) (st : FusedS) :
    RunsTo F (denote_instr (mallocI8 x m) va) st () (malloc8St st x) :=
  runsTo_intrCall F (IId x) (DTYPE_Base DTYPE_Pointer) (string% "malloc") [((DTYPE_Base (DTYPE_I 64), c8), [])] m va
    .Intr_malloc Equiv.Ops.heap_names_intrinsic.1 (.inr (.inr (.inr (.inl rfl)))) rfl hm st [dv8]
    (by simp only [List.mapM_cons, List.mapM_nil, atom_c8]; rfl) _ _ (intr_malloc_run _ _ _ _ _ _)

theorem logAfter_malloc8 (F : FTab) (x : raw_id) (m : List (metadata dtyp)) (s s' : FusedS)
    (log : N → Option LogE) (base : Z) (aid : N)
    (hx : Maps.lookup x (locals s') = some (DVALUE_Base (DVALUE_Pointer (base, some [aid])))) :
    GlueF4.logAfterLib F (mallocI8 x m) s s' log
      (fun a => if a = aid then some ⟨base, Z.to_N (dvalue_base_int_unsigned (match dv8 with
        | DVALUE_Base b => b | _ => DVALUE_None)), GlueF4.mallocAlign⟩ else log a) := by
  have hM : GlueF4.isMallocExp mallocE = true := by decide +kernel
  unfold GlueF4.logAfterLib
  simp only
  rw [if_pos hM]
  exact ⟨dv8, _, _, base, aid, fun r _ k => VRun_atom r _ _ k _ _ (atom_c8 _), rfl, hx,
    by simp [ptrOf, Equiv.Bridge.VPtr.aid?], rfl⟩

/-- **A `malloc(8)` at the head of `x` whose Vellvm address is not 16-aligned is a `BadPlace`.** -/
theorem badPlace_malloc8 (F : FTab) (x : VPos) (y : raw_id) (m : List (metadata dtyp)) (c : code dtyp)
    (hc : x.top.code = mallocI8 y m :: c) (hal : ¬ (16 : Int) ∣ (nk8 x.st).toInt) : BadPlace F x := by
  refine .inr ⟨DTYPE_Base (DTYPE_I 64), c8, dv8, _, ?_, fun r _ k => VRun_atom r _ _ k _ _ (atom_c8 _), rfl, ?_⟩
  · simp only [GlueF4.headMalloc, hc]; rw [if_pos (by decide +kernel)]
  · intro ⟨h0, hS, _⟩
    have ha := hS.aligned
    have e : nextAddr x.st.1 GlueF4.mallocAlign.toNat = (nk8 x.st).toInt := rfl
    have e2 : mallocAlignL = 16 := rfl
    rw [e, e2] at ha
    rw [e] at h0
    exact hal (by omega)

/-- After `malloc(8)` at an 8-aligned `nk8 st`, the next block is at `nk8 st + 8`. -/
theorem nk8_after (st : FusedS) (x : raw_id) :
    (nk8 (malloc8St st x)).toInt = (nk8 st).toInt + 8 := by
  have hd : (8:Int) ∣ (nk8 st).toInt := Equiv.Whole.RunHypF3frExamples.nk_dvd8 _
  have hpos : 0 < (nk8 st).toInt := Equiv.Sim.VMainF1.next_key_pos _ _
  have hmem : (malloc8St st x).1.state_memory_stack.Memory_stack_memory =
      Equiv.Ops.memV (Equiv.Bridge.VState.allocHeap { st.1 with state_provenance := np8 st } (np8 st) (nk8 st) bytes8) := rfl
  have h7 : ((nk8 st).toInt + (7 : Nat)) = (Z.ofInt ((nk8 st).toInt + (7 : Nat))).toInt := by
    rw [Z.toInt_ofInt]
  have htop := Equiv.Bridge.read_allocHeap_in { st.1 with state_provenance := np8 st } (np8 st) (nk8 st) bytes8 7
    (by rw [bytes8_len]; omega)
  have hn : (8 : N).toNat = 8 := rfl
  show (next_key_with_alignment _ 8).toInt = _
  rw [hmem, nextKey_of_top _ 8 (Z.ofInt ((nk8 st).toInt + (7 : Nat)))]
  · rw [Z.toInt_ofInt, hn]; unfold LLVM2Lean.IR.alignTo; simp only [if_neg (by decide : (8:Nat) ≠ 0)]; omega
  · show read_byte_raw_mem _ _ ≠ none; rw [htop]; simp
  · rw [Z.toInt_ofInt]; omega
  · intro k hk
    rw [Z.toInt_ofInt]
    by_cases hin : ∃ j : Nat, j < bytes8.length ∧ k = Z.ofInt ((nk8 st).toInt + j)
    · obtain ⟨j, hj, rfl⟩ := hin
      rw [bytes8_len] at hj; rw [Z.toInt_ofInt]; omega
    · have hout := Equiv.Bridge.read_allocHeap_out { st.1 with state_provenance := np8 st } (np8 st) (nk8 st) bytes8 k
        (fun j hj he => hin ⟨j, hj, he⟩)
      have hk' : read_byte_raw_mem (Equiv.Ops.memV st.1) k ≠ none := by
        have : read_byte_raw_mem _ k ≠ none := hk
        rw [hout] at this; exact this
      have : k.toInt < (nk8 st).toInt := Equiv.Sim.VMainF1.lt_next_key (Equiv.Ops.memV st.1) 8 k hk'
      omega

def hgDf : definition dtyp (cfg dtyp) := heap_gapV.m_definitions[0]!
def hgB0 : block dtyp := (blks (df_instrs hgDf))[0]!

set_option maxRecDepth 10000 in
theorem hg_facts : heap_gapV.m_definitions = [hgDf] ∧ heap_gapV.m_globals = [] ∧
    RM.find (init (df_instrs hgDf)) (ocfg_map (blks (df_instrs hgDf))) = some hgB0 ∧
    df_args hgDf = [] ∧
    ∃ m1 m2 c, hgB0.blk_code = mallocI8 pId m1 :: mallocI8 qId m2 :: c ∧ metadata_range m1 = none := by
  refine ⟨by unfold hgDf heap_gapV; rfl, rfl, rfl, by unfold hgDf heap_gapV; rfl, _, _, _, rfl, ?_⟩
  with_unfolding_all rfl

set_option maxRecDepth 100000 in
theorem modF4_hg : Equiv.Ops.MemInvInitF4.ModF4 (lower heap_gapP) heap_gapM where
  globals := by rw [lower_heap_gap]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_heap_gap]; decide +kernel
  nodup := by rw [lower_heap_gap]; decide +kernel
  noKernel := by decide +kernel

set_option maxRecDepth 100000 in
/-- **Mutation** (AddrAdmissible, D-0039): on Vellvm's run of `heap_gap.ll`, one of the two
`malloc(8)` blocks is at an address that is not 16-aligned (`mallocAlignL`). Vellvm places them
8 bytes apart (alignment 8, `nk8_after`), so if the first is 16-aligned, the second is not. -/
theorem heap_gap_reach_bad : ∃ F x, Reach6 heap_gapP F x ∧ BadPlace F x := by
  obtain ⟨hdf, hgl, hfind, hargs, m1, m2, c, hcode, hm1⟩ := hg_facts
  obtain ⟨F, x, hR, hx, -, -, -⟩ := reach6_main0_entry heap_gapP heap_gapM hgDf hgB0
    modF4_hg (by rw [lower_heap_gap]; decide +kernel) (by rw [lower_heap_gap]; decide +kernel)
    (by rw [lower_heap_gap, hgl]; decide) (by rw [lower_heap_gap, hgl]; decide)
    (by rw [lower_heap_gap, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold hgDf heap_gapV; rfl) hargs hfind
  have hxc : x.top.code = mallocI8 pId m1 :: mallocI8 qId m2 :: c := by rw [hx, hcode]
  by_cases h16 : (16 : Int) ∣ (nk8 x.st).toInt
  · have r1 : RunsTo F _ x.st () (malloc8St x.st pId) := malloc8_step F pId m1 hm1 x.top.va x.st
    have st1 : VStep6 (lower heap_gapP) F x ⟨{ x.top with code := mallocI8 qId m2 :: c }, x.callers,
        malloc8St x.st pId, _⟩ :=
      ⟨.inr ⟨GlueF4.LibCallStep.intr x.top _ _ x.callers x.st _ x.log _ (string% "malloc") hxc rfl r1
        (logAfter_malloc8 F pId m1 x.st _ x.log (nk8 x.st) (np8 x.st) (Equiv.Sim.RMLaw.lookup_add_eq _ _ _)),
        GlueF4.LibHeadOK.of_intr hxc rfl⟩, rfl⟩
    refine ⟨F, _, Reach6.steps hR (.step st1 (.refl _)), badPlace_malloc8 F _ qId m2 c rfl ?_⟩
    show ¬ (16 : Int) ∣ (nk8 (malloc8St x.st pId)).toInt
    rw [nk8_after]; omega
  · exact ⟨F, x, hR, badPlace_malloc8 F x pId m1 _ hxc h16⟩

/-- **`heap_gap.ll` fails `AddrAdmissible`.** -/
theorem not_addrAdmissible_heap_gap : ¬ AddrAdmissible heap_gapP := fun h =>
  let ⟨F, x, hR, hB⟩ := heap_gap_reach_bad
  h.2 F x hR hB

end heapGap

/-! ## NoWildAccess: `wild_next.ll` -/

theorem ptrtoint_mem (σ : state) (a : Vellvm.Semantics.Interfaces.Pointer.ptr) :
    ∃ i, Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
      (handle_memoryM (Conv Ptrtoint (DTYPE_Base DTYPE_Pointer) (DVALUE_Base (DVALUE_Pointer a)) (DTYPE_Base (DTYPE_I 64)))) σ =
      Ret (σ, DVALUE_Base (DVALUE_I 64 i)) ∧ (dvalue_base_int_unsigned (DVALUE_I 64 i)).toInt = a.1.toInt % 2^64 :=
  ⟨_, rfl, Equiv.Bridge.Int.unsigned_repr_toInt 64 _⟩

/-- One `ptrtoint` step from a global pointer: the result is the `i64` of the address mod `2^64`. -/
theorem ptrtoint_step (F : FTab) (dst g : raw_id) (md : List (metadata dtyp)) (va : Option _)
    (s : FusedS) (a : Vellvm.Semantics.Interfaces.Pointer.ptr)
    (hg : Maps.lookup g (globals s) = some (DVALUE_Base (DVALUE_Pointer a))) :
    ∃ i, RunsTo F (denote_instr ((IId dst, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint)
        (DTYPE_Base DTYPE_Pointer) (EXP_Ident (ID_Global g)) (DTYPE_Base (DTYPE_I 64)))), md) va) s ()
      (withLocals s (Maps.add dst (DVALUE_Base (DVALUE_I 64 i)) (locals s))) ∧
      (dvalue_base_int_unsigned (DVALUE_I 64 i)).toInt = a.1.toInt % 2^64 := by
  obtain ⟨i, hi, hv⟩ := ptrtoint_mem s.1 a
  refine ⟨i, ?_, hv⟩
  intro T O r _ k
  rw [denote_instr_op, bind_bind, denote_exp'_convImpure, bind_bind, Equiv.Sim.Call.denote_exp'_global, bind_vis]
  simp only [bind_ret_l]
  refine (r.gread g _ s _ hg).trans ?_
  refine (Run_vis_mem r _ _ s _ _ hi).trans ?_
  rw [lwrite_eq, bind_vis, bind_vis]
  refine (r.write _ _ _ (s.1, s.2)).trans (.of_eq ?_)
  simp only [bind_ret_l]

abbrev c4 : exp dtyp := EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))

/-- `add i64 %x, n`: the result is `x + n` mod `2^64`. -/
theorem add64_val (l : Vellvm.Semantics.Handlers.Local.local_env) (x : raw_id) (n : int_syntax) (i : _)
    (hx : Maps.lookup x l = some (DVALUE_Base (DVALUE_I 64 i))) :
    ∃ j, opVal l (OP_IBinop (ibinop.Add false false) (DTYPE_Base (DTYPE_I 64)) (EXP_Ident (ID_Local x))
      (EXP_Integer n)) = some (Vellvm.Semantics.EOU.raise_ret (DVALUE_Base (DVALUE_I 64 j))) ∧
      (dvalue_base_int_unsigned (DVALUE_I 64 j)).toInt = ((dvalue_base_int_unsigned (DVALUE_I 64 i)).toInt +
        (Vellvm.Numeric.Integers.unsigned 64 (Vellvm.Numeric.Integers.repr 64
          (Vellvm.Semantics.Attributes.denote_int_syntax n))).toInt) % 2^64 := by
  simp only [opVal, atomVal, hx]
  refine ⟨_, rfl, ?_⟩
  show (Vellvm.Numeric.Integers.unsigned 64 (Vellvm.Numeric.Integers.repr 64
      (Z.add (Vellvm.Numeric.Integers.unsigned 64 i) (Vellvm.Numeric.Integers.unsigned 64 (Vellvm.Numeric.Integers.repr 64 _))))).toInt = _
  rw [Equiv.Bridge.Int.unsigned_repr_toInt, Equiv.Bridge.Num.Z_add_toInt]
  rfl

/-- **`inttoptr (ptrtoint @g + n)` then a load through it, on Vellvm's run** (`wild_next.ll`,
`wild_inside.ll`, `wild_inbounds.ll`): for a program whose `@main` entry block starts with that
sequence, a reached position has the `load` at its head, its pointer operand evaluates to the
wildcard-provenance pointer `(A, none)` with `A = (@g + n) mod 2^64`, and `@g`'s bytes are still
exactly its own (`GOwn`: the three steps write only locals). -/
theorem wild_g_reach (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (hM : Equiv.Ops.MemInvInitF4.ModF4 (lower p) m) (hba : mcfg_block_addresses (lower p) = [])
    (hni : ∀ d ∈ (lower p).m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false)
    (hal : ∀ g ∈ (lower p).m_globals, g.g_alias = false)
    (hv : ∀ g ∈ (lower p).m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false)
    (hmain : df ∈ (lower p).m_definitions) (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    (hargs : df_args df = [])
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (g : global dtyp) (hg : g ∈ (lower p).m_globals)
    (aId bId pId vId : raw_id) (n : int_syntax) (dt : dtyp) (anns : List (annotation dtyp))
    (md1 md2 md3 md4 : List (metadata dtyp)) (c : code dtyp)
    (hcode : b0.blk_code =
      ((IId aId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) (DTYPE_Base DTYPE_Pointer)
        (EXP_Ident (ID_Global g.g_ident)) (DTYPE_Base (DTYPE_I 64)))), md1) ::
      ((IId bId, INSTR_Op (OP_IBinop (ibinop.Add false false) (DTYPE_Base (DTYPE_I 64))
        (EXP_Ident (ID_Local aId)) (EXP_Integer n))), md2) ::
      ((IId pId, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) (DTYPE_Base (DTYPE_I 64))
        (EXP_Ident (ID_Local bId)) (DTYPE_Base DTYPE_Pointer))), md3) ::
      ((IId vId, INSTR_Load dt (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local pId)) anns), md4) :: c) :
    ∃ (F : FTab) (x : VPos) (ga : Z) (gaid : N) (A : Z), Reach6 p F x ∧
      x.top.code = ((IId vId, INSTR_Load dt (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local pId)) anns), md4) :: c ∧
      EvalTo F (some (DTYPE_Base DTYPE_Pointer)) (EXP_Ident (ID_Local pId)) x.st (DVALUE_Base (DVALUE_Pointer (A, none))) ∧
      A.toInt = (ga.toInt % 2^64 + (Vellvm.Numeric.Integers.unsigned 64 (Vellvm.Numeric.Integers.repr 64
          (Vellvm.Semantics.Attributes.denote_int_syntax n))).toInt) % 2^64 ∧
      0 < ga.toInt ∧ ga.toInt + Equiv.Ops.MainEntryF4.SS g.g_typ ≤ Equiv.Ops.MemInvInitF4.lowBound (lower p) ∧
      Equiv.Ops.MainEntryF4.Owns x.st.1 ga gaid (Equiv.Ops.MainEntryF4.SS g.g_typ) ∧
      (∀ z mb, read_byte_raw_mem (Equiv.Ops.memV x.st.1) z = some (mb, some gaid) →
        ga.toInt ≤ z.toInt ∧ z.toInt < ga.toInt + Equiv.Ops.MainEntryF4.SS g.g_typ) := by
  obtain ⟨F, x, hR, hx, hG, -, -, hO⟩ := reach6_main0_entry p m df b0 hM hba hni hal hv hmain hn hargs hb0
  obtain ⟨ga, gaid, hl, hpos, hlow⟩ := hG g hg
  obtain ⟨ga', gaid', hl', how, hrng⟩ := hO g hg
  rw [hl] at hl'
  cases hl'
  -- ptrtoint
  obtain ⟨i, r1, hi⟩ := ptrtoint_step F aId g.g_ident md1 x.top.va x.st _ hl
  let c2 := ((IId bId, INSTR_Op (OP_IBinop (ibinop.Add false false) (DTYPE_Base (DTYPE_I 64))
        (EXP_Ident (ID_Local aId)) (EXP_Integer n))), md2) ::
      ((IId pId, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) (DTYPE_Base (DTYPE_I 64))
        (EXP_Ident (ID_Local bId)) (DTYPE_Base DTYPE_Pointer))), md3) ::
      ((IId vId, INSTR_Load dt (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local pId)) anns), md4) :: c
  let s1 := withLocals x.st (Maps.add aId (DVALUE_Base (DVALUE_I 64 i)) (locals x.st))
  have st1 := vstep6_instr (q := lower p) x.top _ c2 x.callers x.st s1 x.log x.log
    (by rw [hx, hcode]) rfl r1 rfl ⟨rfl, rfl⟩ rfl
  -- add
  obtain ⟨j, hj, hjv⟩ := add64_val (locals s1) aId n i (Equiv.Sim.RMLaw.lookup_add_eq _ _ _)
  let c3 := ((IId pId, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) (DTYPE_Base (DTYPE_I 64))
        (EXP_Ident (ID_Local bId)) (DTYPE_Base DTYPE_Pointer))), md3) ::
      ((IId vId, INSTR_Load dt (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local pId)) anns), md4) :: c
  let s2 := withLocals s1 (Maps.add bId (DVALUE_Base (DVALUE_I 64 j)) (locals s1))
  have r2 : RunsTo F (denote_instr ((IId bId, INSTR_Op (OP_IBinop (ibinop.Add false false)
      (DTYPE_Base (DTYPE_I 64)) (EXP_Ident (ID_Local aId)) (EXP_Integer n))), md2) x.top.va) s1 () s2 :=
    fun r _ k => VRun_instr_op r _ _ _ _ k s1 _ hj
  have st2 := vstep6_instr (q := lower p) { x.top with code := c2 } _ c3 x.callers s1 s2 x.log x.log
    rfl rfl r2 rfl ⟨rfl, rfl⟩ rfl
  -- inttoptr
  let cL := ((IId vId, INSTR_Load dt (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local pId)) anns), md4) :: c
  let pv : dvalue := DVALUE_Base (DVALUE_Pointer (dvalue_base_int_unsigned (DVALUE_I 64 j), none))
  let s3 := withLocals s2 (Maps.add pId pv (locals s2))
  have st3 := vstep6_instr (q := lower p) { x.top with code := c3 } _ cL x.callers s2 s3 x.log x.log
    rfl rfl (inttoptr_step F pId (EXP_Ident (ID_Local bId)) md3 x.top.va s2 j
      (Equiv.Sim.RMLaw.lookup_add_eq _ _ _)) rfl ⟨rfl, rfl⟩ rfl
  have hR3 : Reach6 p F ⟨{ x.top with code := cL }, x.callers, s3, x.log⟩ :=
    Reach6.steps hR (.step st1 (.step st2 (.step st3 (.refl _))))
  refine ⟨F, _, ga, gaid, _, hR3, rfl, ?_, by rw [hjv, hi], hpos, hlow, how, hrng⟩
  intro T O r _ k
  exact VRun_atom r _ _ k _ pv (Equiv.Sim.RMLaw.lookup_add_eq _ _ _)

set_option maxRecDepth 100000 in
theorem modF4_wn : Equiv.Ops.MemInvInitF4.ModF4 (lower wild_nextP) wild_nextM where
  globals := by rw [lower_wild_next]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_wild_next]; decide +kernel
  nodup := by rw [lower_wild_next]; decide +kernel
  noKernel := by decide +kernel

def wnG : global dtyp := wild_nextV.m_globals[0]!
def wnDf : definition dtyp (cfg dtyp) := wild_nextV.m_definitions[0]!
def wnB0 : block dtyp := (blks (df_instrs wnDf))[0]!

set_option maxRecDepth 10000 in
theorem wn_facts : wnG ∈ wild_nextV.m_globals ∧ wild_nextV.m_definitions = [wnDf] ∧
    RM.find (init (df_instrs wnDf)) (ocfg_map (blks (df_instrs wnDf))) = some wnB0 ∧
    df_args wnDf = [] ∧
    ∃ aId bId pId vId anns md1 md2 md3 md4 c, wnB0.blk_code =
      ((IId aId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) (DTYPE_Base DTYPE_Pointer)
        (EXP_Ident (ID_Global wnG.g_ident)) (DTYPE_Base (DTYPE_I 64)))), md1) ::
      ((IId bId, INSTR_Op (OP_IBinop (ibinop.Add false false) (DTYPE_Base (DTYPE_I 64))
        (EXP_Ident (ID_Local aId)) c4)), md2) ::
      ((IId pId, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) (DTYPE_Base (DTYPE_I 64))
        (EXP_Ident (ID_Local bId)) (DTYPE_Base DTYPE_Pointer))), md3) ::
      ((IId vId, INSTR_Load (DTYPE_Base (DTYPE_I 64)) (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local pId)) anns), md4) :: c := by
  refine ⟨by unfold wnG wild_nextV; exact List.mem_cons_self .., by unfold wnDf wild_nextV; rfl, rfl,
    by unfold wnDf wild_nextV; rfl, _, _, _, _, _, _, _, _, _, _, rfl⟩

theorem wn_consts : Equiv.Ops.MainEntryF4.SS wnG.g_typ = 8 ∧
    Equiv.Ops.MemInvInitF4.lowBound (lower wild_nextP) < 2^62 ∧
    (Vellvm.Numeric.Integers.unsigned 64 (Vellvm.Numeric.Integers.repr 64
      (Vellvm.Semantics.Attributes.denote_int_syntax (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))))).toInt = 4 := by
  refine ⟨by decide +kernel, by rw [lower_wild_next]; decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
/-- **Mutation** (NoWildAccess, D-0038): `wild_next.ll`'s `load i64` through
`inttoptr (ptrtoint @g4 + 4)` is reached on Vellvm's run, with a wildcard-provenance pointer
(Vellvm reads 4 bytes past `@g4`, into `@g5`; LLVM2Lean's access is out of bounds). -/
theorem wild_next_reach_bad : ∃ F x, Reach6 wild_nextP F x ∧ BadWild F x := by
  obtain ⟨hg, hdf, hfind, hargs, aId, bId, pId, vId, anns, md1, md2, md3, md4, c, hcode⟩ := wn_facts
  obtain ⟨F, x, -, -, A, hR, hx, hev, -⟩ :=
    wild_g_reach wild_nextP wild_nextM wnDf wnB0 modF4_wn
    (by rw [lower_wild_next]; decide +kernel) (by rw [lower_wild_next]; decide +kernel)
    (by rw [lower_wild_next]; decide +kernel) (by rw [lower_wild_next]; decide +kernel)
    (by rw [lower_wild_next, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold wnDf wild_nextV; rfl) hargs hfind
    wnG (by rw [lower_wild_next]; exact hg) aId bId pId vId _ _ anns md1 md2 md3 md4 c hcode
  exact ⟨F, x, hR, badWild_load F x vId pId _ anns md4 c (A, none) hx hev rfl⟩

/-- **`wild_next.ll` fails `NoWildAccess`.** -/
theorem not_noWildAccess_wild_next : ¬ NoWildAccess wild_nextP := fun h =>
  let ⟨F, x, hR, hB⟩ := wild_next_reach_bad
  h F x hR hB


/-! ### Mutations: `wild_inside.ll` and `wild_inbounds.ll`

These two `inttoptr` round trips stay inside `@g4` and agree on both sides (ret 5). They are
nevertheless `BadWild`: the clause excludes every access through a pointer with no single
allocation id, because a Vellvm-side "inside one live block" exception would also admit
`inttoptr (ptrtoint a + k)` landing in another live block, which LLVM2Lean (resolving against the
contributor `a`) does not support (`F6.BadWild`). They are
the over-exclusion that a contributor-aware clause would recover. -/

set_option maxRecDepth 100000 in
theorem modF4_wi : Equiv.Ops.MemInvInitF4.ModF4 (lower wild_insideP) wild_insideM where
  globals := by rw [lower_wild_inside]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_wild_inside]; decide +kernel
  nodup := by rw [lower_wild_inside]; decide +kernel
  noKernel := by decide +kernel

def wiG : global dtyp := wild_insideV.m_globals[0]!
def wiDf : definition dtyp (cfg dtyp) := wild_insideV.m_definitions[0]!
def wiB0 : block dtyp := (blks (df_instrs wiDf))[0]!

set_option maxRecDepth 10000 in
theorem wi_facts : wiG ∈ wild_insideV.m_globals ∧ wild_insideV.m_definitions = [wiDf] ∧
    RM.find (init (df_instrs wiDf)) (ocfg_map (blks (df_instrs wiDf))) = some wiB0 ∧
    df_args wiDf = [] ∧
    ∃ aId bId pId vId anns md1 md2 md3 md4 c, wiB0.blk_code =
      ((IId aId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) (DTYPE_Base DTYPE_Pointer)
        (EXP_Ident (ID_Global wiG.g_ident)) (DTYPE_Base (DTYPE_I 64)))), md1) ::
      ((IId bId, INSTR_Op (OP_IBinop (ibinop.Add false false) (DTYPE_Base (DTYPE_I 64))
        (EXP_Ident (ID_Local aId)) c4)), md2) ::
      ((IId pId, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) (DTYPE_Base (DTYPE_I 64))
        (EXP_Ident (ID_Local bId)) (DTYPE_Base DTYPE_Pointer))), md3) ::
      ((IId vId, INSTR_Load (DTYPE_Base (DTYPE_I 32)) (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local pId)) anns), md4) :: c :=
  ⟨by unfold wiG wild_insideV; exact List.mem_cons_self .., by unfold wiDf wild_insideV; rfl, rfl,
    by unfold wiDf wild_insideV; rfl, _, _, _, _, _, _, _, _, _, _, rfl⟩

set_option maxRecDepth 100000 in
/-- **Mutation** (NoWildAccess, coarse): `wild_inside.ll`'s `load i32` through
`inttoptr (ptrtoint @g4 + 4)` is reached with a wildcard-provenance pointer. -/
theorem wild_inside_reach_bad : ∃ F x, Reach6 wild_insideP F x ∧ BadWild F x := by
  obtain ⟨hg, hdf, hfind, hargs, aId, bId, pId, vId, anns, md1, md2, md3, md4, c, hcode⟩ := wi_facts
  obtain ⟨F, x, -, -, A, hR, hx, hev, -⟩ :=
    wild_g_reach wild_insideP wild_insideM wiDf wiB0 modF4_wi
    (by rw [lower_wild_inside]; decide +kernel) (by rw [lower_wild_inside]; decide +kernel)
    (by rw [lower_wild_inside]; decide +kernel) (by rw [lower_wild_inside]; decide +kernel)
    (by rw [lower_wild_inside, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold wiDf wild_insideV; rfl) hargs hfind
    wiG (by rw [lower_wild_inside]; exact hg) aId bId pId vId _ _ anns md1 md2 md3 md4 c hcode
  exact ⟨F, x, hR, badWild_load F x vId pId _ anns md4 c (A, none) hx hev rfl⟩

/-- **`wild_inside.ll` fails `NoWildAccess`** (the coarse clause; both runners return 5). -/
theorem not_noWildAccess_wild_inside : ¬ NoWildAccess wild_insideP := fun h =>
  let ⟨F, x, hR, hB⟩ := wild_inside_reach_bad
  h F x hR hB

set_option maxRecDepth 100000 in
theorem modF4_wib : Equiv.Ops.MemInvInitF4.ModF4 (lower wild_inboundsP) wild_inboundsM where
  globals := by rw [lower_wild_inbounds]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_wild_inbounds]; decide +kernel
  nodup := by rw [lower_wild_inbounds]; decide +kernel
  noKernel := by decide +kernel

def wibG : global dtyp := wild_inboundsV.m_globals[0]!
def wibDf : definition dtyp (cfg dtyp) := wild_inboundsV.m_definitions[0]!
def wibB0 : block dtyp := (blks (df_instrs wibDf))[0]!

set_option maxRecDepth 10000 in
theorem wib_facts : wibG ∈ wild_inboundsV.m_globals ∧ wild_inboundsV.m_definitions = [wibDf] ∧
    RM.find (init (df_instrs wibDf)) (ocfg_map (blks (df_instrs wibDf))) = some wibB0 ∧
    df_args wibDf = [] ∧
    ∃ aId bId pId vId anns md1 md2 md3 md4 c, wibB0.blk_code =
      ((IId aId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) (DTYPE_Base DTYPE_Pointer)
        (EXP_Ident (ID_Global wibG.g_ident)) (DTYPE_Base (DTYPE_I 64)))), md1) ::
      ((IId bId, INSTR_Op (OP_IBinop (ibinop.Add false false) (DTYPE_Base (DTYPE_I 64))
        (EXP_Ident (ID_Local aId)) (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0))))), md2) ::
      ((IId pId, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) (DTYPE_Base (DTYPE_I 64))
        (EXP_Ident (ID_Local bId)) (DTYPE_Base DTYPE_Pointer))), md3) ::
      ((IId vId, INSTR_Load (DTYPE_Base (DTYPE_I 64)) (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local pId)) anns), md4) :: c :=
  ⟨by unfold wibG wild_inboundsV; exact List.mem_cons_self .., by unfold wibDf wild_inboundsV; rfl, rfl,
    by unfold wibDf wild_inboundsV; rfl, _, _, _, _, _, _, _, _, _, _, rfl⟩

set_option maxRecDepth 100000 in
/-- **Mutation** (NoWildAccess, coarse): `wild_inbounds.ll`'s `load i64` through
`inttoptr (ptrtoint @g4 + 0)` is reached with a wildcard-provenance pointer. -/
theorem wild_inbounds_reach_bad : ∃ F x, Reach6 wild_inboundsP F x ∧ BadWild F x := by
  obtain ⟨hg, hdf, hfind, hargs, aId, bId, pId, vId, anns, md1, md2, md3, md4, c, hcode⟩ := wib_facts
  obtain ⟨F, x, -, -, A, hR, hx, hev, -⟩ :=
    wild_g_reach wild_inboundsP wild_inboundsM wibDf wibB0 modF4_wib
    (by rw [lower_wild_inbounds]; decide +kernel) (by rw [lower_wild_inbounds]; decide +kernel)
    (by rw [lower_wild_inbounds]; decide +kernel) (by rw [lower_wild_inbounds]; decide +kernel)
    (by rw [lower_wild_inbounds, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold wibDf wild_inboundsV; rfl) hargs hfind
    wibG (by rw [lower_wild_inbounds]; exact hg) aId bId pId vId _ _ anns md1 md2 md3 md4 c hcode
  exact ⟨F, x, hR, badWild_load F x vId pId _ anns md4 c (A, none) hx hev rfl⟩

/-- **`wild_inbounds.ll` fails `NoWildAccess`** (the coarse clause; both runners return 5). -/
theorem not_noWildAccess_wild_inbounds : ¬ NoWildAccess wild_inboundsP := fun h =>
  let ⟨F, x, hR, hB⟩ := wild_inbounds_reach_bad
  h F x hR hB


/-- The bytes Vellvm's `store` writes for a base value. -/
abbrev baseBytes (dtb : dtyp_base) (dv : dvalue_base) : List Vellvm.Semantics.MemoryBytes.memory_byte :=
  (List.range (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (DTYPE_Base dtb)).toNat).map
    fun j => Equiv.Ops.baseGen dv (N.ofNat j)

/-- `store_base` with the resulting state. -/
theorem store_base_eq (dtb : dtyp_base) (dv : dvalue_base) (σ : state) (a : Z) (aid : N)
    (hown : ∀ i < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (DTYPE_Base dtb)).toNat,
      ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ) (Z.ofInt (a.toInt + i)) = some (mb, some aid)) :
    Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot) (handle_memoryM (Store (DTYPE_Base dtb) (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) (DVALUE_Base dv))) σ =
      Ret (Equiv.Ops.VState.setMem σ (Equiv.Ops.setRange (Equiv.Ops.memV σ) aid a.toInt (baseBytes dtb dv)), ()) := by
  rw [Equiv.Ops.memM_interp_eq_runMemE]
  have e : Equiv.Ops.runMemE (handle_memoryM (Store (DTYPE_Base dtb) (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) (DVALUE_Base dv))) σ =
      Equiv.Ops.runMemE (write_bytes (a, some [aid]) (baseBytes dtb dv)) σ := by
    simp only [handle_memoryM, write_dvalue, Equiv.Sim.memS_bind_eq, Equiv.Ops.runMemE_bind,
      Equiv.Ops.runMemE_lift, Equiv.Ops.base_to_bytes]
    rfl
  rw [e, Equiv.Ops.runMemE_write_bytes σ a aid _ (by simpa using hown)]
  rfl

/-- One `ptrtoint` step from a local pointer. -/
theorem ptrtoint_local_step (F : FTab) (dst x : raw_id) (md : List (metadata dtyp)) (va : Option _)
    (s : FusedS) (a : Vellvm.Semantics.Interfaces.Pointer.ptr)
    (hx : Maps.lookup x (locals s) = some (DVALUE_Base (DVALUE_Pointer a))) :
    ∃ i, RunsTo F (denote_instr ((IId dst, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint)
        (DTYPE_Base DTYPE_Pointer) (EXP_Ident (ID_Local x)) (DTYPE_Base (DTYPE_I 64)))), md) va) s ()
      (withLocals s (Maps.add dst (DVALUE_Base (DVALUE_I 64 i)) (locals s))) := by
  obtain ⟨i, hi, -⟩ := ptrtoint_mem s.1 a
  refine ⟨i, ?_⟩
  intro T O r _ k
  rw [denote_instr_op, bind_bind, denote_exp'_convImpure, bind_bind]
  refine (VRun_atom r _ (EXP_Ident (ID_Local x)) _ s _ hx).trans ?_
  refine (Run_vis_mem r _ _ s _ _ hi).trans ?_
  rw [lwrite_eq, bind_vis, bind_vis]
  refine (r.write _ _ _ (s.1, s.2)).trans (.of_eq ?_)
  simp only [bind_ret_l]

theorem ss_i64 : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (DTYPE_Base (DTYPE_I 64))).toNat = 8 := by
  decide +kernel
theorem ss_ptr : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (DTYPE_Base DTYPE_Pointer)).toNat = 8 := by
  decide +kernel

/-- **An `i64`'s bytes read back as a pointer** carry no provenance (`nil_prov`, Vellvm's
`memory_bytes_to_address_ptr`): their first byte is a `BYTE_I`. -/
theorem i64_bytes_ptr (i : _) : ∃ z, Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue
    (baseBytes (DTYPE_I 64) (DVALUE_I 64 i)) (DTYPE_Base DTYPE_Pointer) =
      Vellvm.Semantics.EOU.raise_ret (DVALUE_Base (DVALUE_Pointer (z, some []))) := by
  rw [baseBytes, ss_i64]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map, Equiv.Ops.baseGen,
    Vellvm.Semantics.MemoryBytes.memory_byte_of_dvalue_bv]
  rw [Equiv.Sim.memory_bytes_to_dvalue_base_eq]
  have h8 : (Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp (DTYPE_Base DTYPE_Pointer)).toNat = 8 := by
    decide +kernel
  simp only [Equiv.Ops.vtake_eq, h8, List.take, Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue_base,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_pointer, Vellvm.Semantics.MemoryBytes.memory_bytes_to_address_ptr]
  exact ⟨_, rfl⟩

theorem hal8 (addr : Z) (aid : N) (h : (8:Int) ∣ addr.toInt) (msg : string) :
    Vellvm.Semantics.Attributes.assert_alignment (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) [al8] msg = Vellvm.Semantics.EOU.raise_ret () := by
  have ha : Vellvm.Semantics.Interfaces.Pointer.ptr_aligned_to ((addr, some [aid]) : Vellvm.Semantics.Interfaces.Pointer.ptr) 8 = true := by
    unfold Vellvm.Semantics.Interfaces.Pointer.ptr_aligned_to
    simp only [Bool.or_eq_true]; right
    rw [Equiv.Bridge.Num.Z_eqb_toInt, beq_iff_eq, Equiv.Bridge.Num.Z_modulo_toInt_of_nonneg _ _ (by decide)]
    show addr.toInt % (Z.of_N 8).toInt = (0 : Z).toInt
    rw [Equiv.Bridge.Num.Z_of_N_toInt]
    exact Int.emod_eq_zero_of_dvd h
  unfold Vellvm.Semantics.Attributes.assert_alignment Vellvm.Semantics.Attributes.assert_aligned_to
  simp only [Vellvm.Utils.ListUtil.find_option, ann_align]
  show (if _ then _ else _) = _
  have e8 : (Vellvm.Semantics.Attributes.denote_int_syntax (Number.IntDecimal (Decimal.Pos Decimal.Nil.D8))).to_N = 8 := rfl
  rw [e8]; simp only [ha, ite_true]; rfl

/-- **Loading a `ptr` from the 8 bytes an `i64` store wrote** gives a pointer without provenance. -/
theorem load_i64_as_ptr (σ : state) (ab : Z) (aidb : N) (i : _) :
    ∃ z, Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
      (handle_memoryM (Load ptrT (DVALUE_Base (DVALUE_Pointer (ab, some [aidb])))))
      (Equiv.Ops.VState.setMem σ (Equiv.Ops.setRange (Equiv.Ops.memV σ) aidb ab.toInt (baseBytes (DTYPE_I 64) (DVALUE_I 64 i)))) =
      Ret (Equiv.Ops.VState.setMem σ (Equiv.Ops.setRange (Equiv.Ops.memV σ) aidb ab.toInt (baseBytes (DTYPE_I 64) (DVALUE_I 64 i))),
        DVALUE_Base (DVALUE_Pointer (z, some []))) := by
  generalize hbb : baseBytes (DTYPE_I 64) (DVALUE_I 64 i) = bb
  have hlen : bb.length = 8 := by rw [← hbb, baseBytes, List.length_map, List.length_range, ss_i64]
  generalize hσ7 : Equiv.Ops.VState.setMem σ (Equiv.Ops.setRange (Equiv.Ops.memV σ) aidb ab.toInt bb) = σ7
  have hrd : ∀ (k : Nat) (hk : k < 8), read_byte_raw_mem (Equiv.Ops.memV σ7) (Z.ofInt (ab.toInt + k)) =
      some (bb[k]'(by omega), some aidb) := by
    intro k hk
    rw [← hσ7]
    show read_byte_raw_mem (Equiv.Ops.setRange (Equiv.Ops.memV σ) aidb ab.toInt bb) _ = _
    rw [Equiv.Ops.find_setRange]
    split
    · simp only [Z.toInt_ofInt, Option.some.injEq, Prod.mk.injEq, and_true]
      congr 1; omega
    · rename_i hn
      exact absurd (by rw [Z.toInt_ofInt]; omega) hn
  obtain ⟨vbs, hl, hv, hr⟩ := Equiv.Ops.runMemE_read_bytes σ7 ab aidb
    (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp ptrT)
    (fun k hk => ⟨_, hrd k (by rw [ss_ptr] at hk; exact hk)⟩)
  have hvbs : vbs = bb := by
    apply List.ext_getElem (by rw [hl, ss_ptr, hlen])
    intro k h1 h2
    have h := hv k (by rw [← hl]; exact h1)
    rw [hrd k (by omega)] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact h.1.symm
  obtain ⟨z, hz⟩ := i64_bytes_ptr i
  rw [hbb] at hz
  refine ⟨z, ?_⟩
  rw [Equiv.Ops.memM_interp_eq_runMemE]
  show Vellvm.Semantics.LLVMEvents.EOU_to_itree (Equiv.Ops.runMemE (handle_memoryM (Load ptrT (Equiv.Ops.vptr (ab, some [aidb])))) σ7) = _
  rw [Equiv.Ops.load_run, hr, hvbs]
  show Vellvm.Semantics.LLVMEvents.EOU_to_itree ((fun v => (σ7, v)) <$> Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue bb ptrT) = _
  rw [hz]; rfl

/-! ## NoWildAccess: `pun_self.ll` (a pointer pun through memory, dereferenced) -/

set_option maxRecDepth 100000 in
theorem modF4_ps : Equiv.Ops.MemInvInitF4.ModF4 (lower pun_selfP) pun_selfM where
  globals := by rw [lower_pun_self]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_pun_self]; decide +kernel
  nodup := by rw [lower_pun_self]; decide +kernel
  noKernel := by decide +kernel

def psDf : definition dtyp (cfg dtyp) := pun_selfV.m_definitions[0]!
def psB0 : block dtyp := (blks (df_instrs psDf))[0]!
abbrev psA : raw_id := Name (string% "a")
abbrev psIa : raw_id := Name (string% "ia")
abbrev psV : raw_id := Name (string% "v")
abbrev c7 : exp dtyp := EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D7))
abbrev tI64 : dtyp := DTYPE_Base (DTYPE_I 64)

set_option maxRecDepth 10000 in
theorem ps_facts : pun_selfV.m_definitions = [psDf] ∧ pun_selfV.m_globals = [] ∧
    RM.find (init (df_instrs psDf)) (ocfg_map (blks (df_instrs psDf))) = some psB0 ∧
    df_args psDf = [] ∧
    ∃ mdA mdS mdA2 md3 mdS2 mdL mdL2 c, psB0.blk_code =
      [((IId psA, INSTR_Alloca i32 [al4]), mdA),
       ((IVoid 0, INSTR_Store (i32, c7) (ptrT, EXP_Ident (ID_Local psA)) [al4]), mdS),
       ((IId sId, INSTR_Alloca tI64 [al8]), mdA2),
       ((IId psIa, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (EXP_Ident (ID_Local psA)) tI64)), md3),
       ((IVoid 1, INSTR_Store (tI64, EXP_Ident (ID_Local psIa)) (ptrT, EXP_Ident (ID_Local sId)) [al8]), mdS2),
       ((IId pId, INSTR_Load ptrT (ptrT, EXP_Ident (ID_Local sId)) [al8]), mdL),
       ((IId psV, INSTR_Load i32 (ptrT, EXP_Ident (ID_Local pId)) [al4]), mdL2)] ++ c ∧
      Equiv.Corr.loadMdNone mdL = true := by
  refine ⟨by unfold psDf pun_selfV; rfl, rfl, rfl, by unfold psDf pun_selfV; rfl,
    _, _, _, _, _, _, _, _, rfl, ?_⟩
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- **Mutation** (NoWildAccess, pointer pun through memory, `pun_self.ll`): on Vellvm's run, `%a`'s
address is stored as an `i64` into `%s`, read back by `load ptr` as a pointer with no provenance
(Vellvm's `nil_prov`: `memory_bytes_to_dvalue` of integer bytes at `ptr` gives `some []`), and the
`load i32, ptr %p` through it is reached: `BadWild`. -/
theorem pun_self_reach_bad : ∃ F x, Reach6 pun_selfP F x ∧ BadWild F x := by
  obtain ⟨hdf, hgl, hfind, hargs, mdA, mdS, mdA2, md3, mdS2, mdL, mdL2, c, hcode, hmdL⟩ := ps_facts
  obtain ⟨F, x, hR, hx, -, -, -, -⟩ := reach6_main0_entry pun_selfP pun_selfM psDf psB0
    modF4_ps (by rw [lower_pun_self]; decide +kernel) (by rw [lower_pun_self]; decide +kernel)
    (by rw [lower_pun_self, hgl]; decide) (by rw [lower_pun_self, hgl]; decide)
    (by rw [lower_pun_self, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold psDf pun_selfV; rfl) hargs hfind
  let cL2 := ((IId psV, INSTR_Load i32 (ptrT, EXP_Ident (ID_Local pId)) [al4]), mdL2) :: c
  let cL := ((IId pId, INSTR_Load ptrT (ptrT, EXP_Ident (ID_Local sId)) [al8]), mdL) :: cL2
  let cS2 := ((IVoid 1, INSTR_Store (tI64, EXP_Ident (ID_Local psIa)) (ptrT, EXP_Ident (ID_Local sId)) [al8]), mdS2) :: cL
  let cP := ((IId psIa, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (EXP_Ident (ID_Local psA)) tI64)), md3) :: cS2
  let cA2 := ((IId sId, INSTR_Alloca tI64 [al8]), mdA2) :: cP
  let cS := ((IVoid 0, INSTR_Store (i32, c7) (ptrT, EXP_Ident (ID_Local psA)) [al4]), mdS) :: cA2
  have hxc : x.top.code = ((IId psA, INSTR_Alloca i32 [al4]), mdA) :: cS := by
    rw [hx, hcode]; rfl
  let s := x.st
  -- 1. `%a = alloca i32`
  have hAl := alloca_al i32 4 s.1 rfl
  generalize haddr : Vellvm.Semantics.Handlers.Memory.next_key_with_alignment s.1.state_memory_stack.Memory_stack_memory 4 = addr at hAl
  have hdvd : (4:Int) ∣ addr.toInt := haddr ▸ nk_dvd4 _
  generalize Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance = aid at hAl
  generalize hσ1 : Equiv.Bridge.VState.allocStack _ aid addr
    (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes i32))) = σ1 at hAl
  let pv : dvalue := DVALUE_Base (DVALUE_Pointer (addr, some [aid]))
  let s1 := withLocals (σ1, s.2) (Maps.add psA pv (locals s))
  have hrunA : RunsTo F (denote_instr ((IId psA, INSTR_Alloca i32 [al4]), mdA) x.top.va) s () s1 :=
    alloca_step F psA i32 [al4] mdA x.top.va rfl s σ1 pv hAl
  have hlp : Maps.lookup psA (locals s1) = some pv := Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  let le : LogE := ⟨addr, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32, declAlign i32 [al4]⟩
  let log1 : N → Option LogE := fun a => if a = aid then some le else x.log a
  have st1 := vstep6_instr (q := lower pun_selfP) x.top _ cS x.callers s s1 x.log log1
    hxc rfl hrunA ⟨1, pv, addr, aid, rfl, hlp, rfl, rfl⟩ ⟨rfl, rfl⟩ rfl
  let fr1 : VFrm := { x.top with code := cS }
  -- 2. `store i32 7, ptr %a`
  obtain ⟨dv7, hv7⟩ : ∃ dv, atomVal (locals s1) (some i32) c7 = some (DVALUE_Base dv) := ⟨_, rfl⟩
  have hown : ∀ i < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat,
      ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ1) (Z.ofInt (addr.toInt + i)) = some (mb, some aid) := by
    intro i hi
    rw [← hσ1, Equiv.Ops.MainEntryF4.read_alloc]
    split
    · exact ⟨_, rfl⟩
    · rename_i hn
      exact absurd (by rw [Z.toInt_ofInt, Equiv.Ops.MainEntryF4.alloc_bytes_len]; omega) hn
  obtain ⟨σ2, hst⟩ := store_base (DTYPE_I 32) dv7 σ1 addr aid hown
  have hrunS : RunsTo F (denote_instr ((IVoid 0, INSTR_Store (i32, c7) (ptrT, EXP_Ident (ID_Local psA)) [al4]), mdS) x.top.va)
      s1 () (σ2, s1.2) :=
    store_step F 0 i32 ptrT _ (EXP_Ident (ID_Local psA)) [al4] mdS x.top.va s1 _
      (addr, some [aid]) σ2 hv7 hlp (hal4 addr aid hdvd) hst
  have st2 := vstep6_instr (q := lower pun_selfP) fr1 _ cA2 x.callers s1 (σ2, s1.2) log1 log1 rfl rfl hrunS rfl
    ⟨rfl, rfl⟩ rfl
  let s2 : FusedS := (σ2, s1.2)
  have hl2 : Maps.lookup psA (locals s2) = some pv := hlp
  -- 3. `%s = alloca i64, align 8`
  have hAl2 := alloca_al tI64 8 s2.1 rfl
  generalize hab : Vellvm.Semantics.Handlers.Memory.next_key_with_alignment s2.1.state_memory_stack.Memory_stack_memory 8 = ab at hAl2
  have hdvd8 : (8:Int) ∣ ab.toInt := hab ▸ Equiv.Whole.RunHypF3frExamples.nk_dvd8 _
  generalize Vellvm.Semantics.Interfaces.Provenance.next_provenance s2.1.state_provenance = aidb at hAl2
  generalize hσ5 : Equiv.Bridge.VState.allocStack _ aidb ab
    (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes tI64))) = σ5 at hAl2
  let ps : dvalue := DVALUE_Base (DVALUE_Pointer (ab, some [aidb]))
  let s5 := withLocals (σ5, s2.2) (Maps.add sId ps (locals s2))
  have hrunA2 : RunsTo F (denote_instr ((IId sId, INSTR_Alloca tI64 [al8]), mdA2) x.top.va) s2 () s5 :=
    alloca_step F sId tI64 [al8] mdA2 x.top.va rfl s2 σ5 ps hAl2
  have hls : Maps.lookup sId (locals s5) = some ps := Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  have hpsb : ptrOf ps = some (ab, aidb) := by simp [ps, ptrOf, Equiv.Bridge.VPtr.aid?]
  let log2 : N → Option LogE := fun a => if a = aidb then some ⟨ab, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp tI64, declAlign tI64 [al8]⟩ else log1 a
  have st5 := vstep6_instr (q := lower pun_selfP) { fr1 with code := cA2 } _ cP x.callers s2 s5 log1 log2
    rfl rfl hrunA2 ⟨1, ps, ab, aidb, rfl, hls, hpsb, rfl⟩ ⟨rfl, rfl⟩ rfl
  have hl5 : Maps.lookup psA (locals s5) = some pv := by
    simp only [s5, locals_withLocals]
    rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide)]; exact hl2
  -- 4. `%ia = ptrtoint ptr %a to i64`
  obtain ⟨i, hrunP⟩ := ptrtoint_local_step F psIa psA md3 x.top.va s5 (addr, some [aid]) hl5
  let s6 := withLocals s5 (Maps.add psIa (DVALUE_Base (DVALUE_I 64 i)) (locals s5))
  have st6 := vstep6_instr (q := lower pun_selfP) { fr1 with code := cP } _ cS2 x.callers s5 s6 log2 log2
    rfl rfl hrunP rfl ⟨rfl, rfl⟩ rfl
  have hli : Maps.lookup psIa (locals s6) = some (DVALUE_Base (DVALUE_I 64 i)) :=
    Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  have hls6 : Maps.lookup sId (locals s6) = some ps := by
    simp only [s6, locals_withLocals]
    rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide)]; exact hls
  -- 5. `store i64 %ia, ptr %s, align 8`
  have hown8 : ∀ k < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp tI64).toNat,
      ∃ mb, read_byte_raw_mem (Equiv.Ops.memV s6.1) (Z.ofInt (ab.toInt + k)) = some (mb, some aidb) := by
    intro k hk
    show ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ5) _ = _
    rw [← hσ5, Equiv.Ops.MainEntryF4.read_alloc]
    split
    · exact ⟨_, rfl⟩
    · rename_i hn
      exact absurd (by rw [Z.toInt_ofInt, Equiv.Ops.MainEntryF4.alloc_bytes_len]; omega) hn
  have hst8 := store_base_eq (DTYPE_I 64) (DVALUE_I 64 i) s6.1 ab aidb hown8
  generalize hσ7 : Equiv.Ops.VState.setMem s6.1 (Equiv.Ops.setRange (Equiv.Ops.memV s6.1) aidb ab.toInt
    (baseBytes (DTYPE_I 64) (DVALUE_I 64 i))) = σ7 at hst8
  have hrunS2 : RunsTo F (denote_instr ((IVoid 1, INSTR_Store (tI64, EXP_Ident (ID_Local psIa)) (ptrT, EXP_Ident (ID_Local sId)) [al8]), mdS2) x.top.va)
      s6 () (σ7, s6.2) :=
    store_step F 1 tI64 ptrT (EXP_Ident (ID_Local psIa)) (EXP_Ident (ID_Local sId)) [al8] mdS2 x.top.va s6
      (DVALUE_Base (DVALUE_I 64 i))      (ab, some [aidb]) σ7 hli hls6 (hal8 ab aidb hdvd8) hst8
  have st7 := vstep6_instr (q := lower pun_selfP) { fr1 with code := cS2 } _ cL x.callers s6 (σ7, s6.2) log2 log2
    rfl rfl hrunS2 rfl ⟨rfl, rfl⟩ rfl
  let s7 : FusedS := (σ7, s6.2)
  -- 6. `%p = load ptr, ptr %s, align 8`: integer bytes read as a pointer, provenance `some []`
  obtain ⟨z, hld⟩ := load_i64_as_ptr s6.1 ab aidb i
  rw [hσ7] at hld
  have hrunL : RunsTo F (denote_instr ((IId pId, INSTR_Load ptrT (ptrT, EXP_Ident (ID_Local sId)) [al8]), mdL) x.top.va)
      s7 () (withLocals (σ7, s7.2) (Maps.add pId (DVALUE_Base (DVALUE_Pointer (z, some []))) (locals s7))) :=
    Equiv.Whole.RunHypF3frExamples.load_step F pId ptrT ptrT (EXP_Ident (ID_Local sId)) [al8] mdL
    x.top.va s7 ps (DVALUE_Base (DVALUE_Pointer (z, some []))) σ7 hmdL hls6 (hal8 ab aidb hdvd8 _) hld
  let s8 := withLocals (σ7, s7.2) (Maps.add pId (DVALUE_Base (DVALUE_Pointer (z, some []))) (locals s7))
  have st8 := vstep6_instr (q := lower pun_selfP) { fr1 with code := cL } _ cL2 x.callers s7 s8 log2 log2
    rfl rfl hrunL rfl ⟨rfl, rfl⟩ rfl
  have hR8 : Reach6 pun_selfP F ⟨{ fr1 with code := cL2 }, x.callers, s8, log2⟩ :=
    Reach6.steps hR (.step st1 (.step st2 (.step st5 (.step st6 (.step st7 (.step st8 (.refl _)))))))
  -- 7. `%v = load i32, ptr %p`: the accessed pointer has no allocation id
  refine ⟨F, _, hR8, badWild_load F _ psV pId i32 [al4] mdL2 c (z, some []) rfl ?_ rfl⟩
  intro T O r _ k
  exact VRun_atom r _ _ k _ _ (Equiv.Sim.RMLaw.lookup_add_eq _ _ _)

/-- **Mutation** (NoWildAccess, `pun_self.ll`): `NoWildAccess` fails (`pun_self_reach_bad`). -/
theorem not_noWildAccess_pun_self : ¬ NoWildAccess pun_selfP := fun h =>
  let ⟨F, x, hR, hB⟩ := pun_self_reach_bad
  h F x hR hB

end Equiv.Whole.F6Mutations
