import Equiv.Whole.RunHypG7wMallocF6
import Equiv.Whole.EntryF6PtrA
import Equiv.Whole.EntryF6PtrInit
import Equiv.Ops.MemInvInitF4Examples

/-!
# `EntryTop51`, proved: the exact entry memory of `g7w_memcpy.ll`

`RunHypG7wMallocF6.EntryTop51` says that at `@main`'s entry the
greatest key of Vellvm's memory is in 44..51 (`TopAt … 0`). This file proves it, exactly 51, in the
`MemF3InitF4ConstExamples.genv_C` style:

* `genv`: `build_global_environment g7wV` from any `AInv []` state `s1` runs to a state whose memory
  is `envD s1`'s (up to `VStores`): `malloc` and `llvm.memcpy` are intrinsics and skipped
  (`decl_skip`), `@main` gets an 8-byte pointer block (`decl_step`), then `@gd` its block
  (`allocate_global_step`), then `globals_init_run6` stores the initialisers (key-preserving).
* `top39`: on the concrete `main_args` state `s4`, the sorted key list of `envD s4` ends at 39
  (`decide +kernel` after `nextKey_eq`); `keyTop_of_last` turns this into `KeyTop … 39`.
* `keyTop_vpre`: every `VPre g7wV` state has greatest key 39 (`TopRet_det` pins `s1` and the genv
  run; `VStores.pres` keeps the key set).
* `keyTop_allocStack`: an `n > 0`-byte stack block right above the greatest key `t` makes `t + n`
  the greatest key.
* **`entryTop51 : EntryTop51`**: `VMainEntry`'s varargs `alloca` (struct `{i32, ptr}`, alignment 1,
  12 bytes) lands at `nextKey_of_top … = 40` and ends at 51; the varargs `store` keeps the key set
  (`KeepsOwn`, `keyTop_ownEq`). 51 is in `TopOk 0`.
* **`mallocAligned16 : RunHypG7wAddrF6.MallocAligned16`**: `AddrAdmissible`'s `malloc` arm on
  `g7w_memcpy.ll` with no premise (`mallocAligned16_of_entry entryTop51`): Vellvm's `malloc(8)` is
  at 64 and `16 ∣ 64`.

**Rule 6**: `top47_mut` / `not_topOk_mut`: one more 8-byte global (`@extra`, pointer type) puts the
genv top at 47 and the entry top at 59, outside `TopOk 0`, so `EntryTop51`'s range is not vacuous
for the real layout; `RunHypG7wMallocF6.badPlace_of_top55` shows a wrong top at the `malloc`
makes the position a `BadPlace`.
-/

namespace Equiv.Whole.RunHypG7wEntryTopF6
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.TopLevel Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Equiv.Whole.MemIntrReachedF6 Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitF4
open Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

def gD : global dtyp := g7wV.m_globals[0]!
def xM : raw_id := Name (string.ofString "main")
def pT : dtyp := DTYPE_Base DTYPE_Pointer
def dMl : declaration dtyp := (g7wV.m_declarations ++ g7wV.m_definitions.map df_prototype)[0]!
def dMc : declaration dtyp := (g7wV.m_declarations ++ g7wV.m_definitions.map df_prototype)[1]!
def dMn : declaration dtyp := (g7wV.m_declarations ++ g7wV.m_definitions.map df_prototype)[2]!
def s4 : FusedS := (Equiv.Ops.MemInvVOnlyExamples.a4, ((Build_stack_frame Maps.empty none none, []), Maps.empty))
def envD (s1 : FusedS) : FusedS := allocBind (allocBind s1 xM pT) gD.g_ident gD.g_typ

theorem globs : g7wV.m_globals = [gD] := by unfold gD g7wV; with_unfolding_all rfl
theorem eD : g7wV.m_declarations ++ g7wV.m_definitions.map df_prototype = [dMl, dMc, dMn] := by
  unfold dMl dMc dMn g7wV; with_unfolding_all rfl
theorem dMn_name : dc_name dMn = xM := by unfold dMn g7wV xM; with_unfolding_all rfl

set_option maxRecDepth 100000 in
theorem genv (s1 : FusedS) (h : AInv [] s1) :
    ∃ s3 ws, TopRet (build_global_environment g7wV) s1 s3 () ∧ VStores (envD s1).1 ws s3.1 := by
  have h2 := h.allocBind xM pT (by simp)
  have h3 := h2.allocBind gD.g_ident gD.g_typ (by decide +kernel)
  have hgi := Equiv.Whole.EntryF6PtrInit.globInitPtr6_of_F6 inF6_g7w corrP_g7w
  rw [lower_g7w] at hgi
  have hb : Equiv.Whole.EntryF6Defs.GenvBindsG g7wV (envD s1).2.2 :=
    Equiv.Whole.EntryF6PtrA.genvBindsG_of_AInv h3 (by rw [globs]; simp [globTab])
  obtain ⟨s3, r3, -, -, -, ws, -, hws⟩ := Equiv.Whole.EntryF6PtrA.globals_init_run6 [gD] _ (envD s1) h3
    (by simp [globTab]) (by decide +kernel) (by decide +kernel) _
    (fun g hg => hgi _ hb g (by rw [globs]; exact hg))
  refine ⟨s3, ws, ?_, hws⟩
  unfold build_global_environment
  rw [show mcfg_block_addresses g7wV = [] by decide +kernel, eD, globs]
  show TopRet (ITree.bind _ fun _ => ITree.bind _ fun _ => ITree.bind _ fun _ => _) _ _ _
  have r0 : TopRet (allocate_block_addresses (List.nodup block_address_eq_dec []))
      (allocBind s1 xM pT) (allocBind s1 xM pT) () := by
    unfold allocate_block_addresses; simp only [List.nodup, Vellvm.Utils.ListUtil.loop_monad]
    exact TopRet.ret () _
  have rG : TopRet (allocate_globals [gD]) (allocBind s1 xM pT) (envD s1) () := by
    unfold allocate_globals; simp only [Vellvm.Utils.ListUtil.loop_monad]
    exact TopRet.seq (allocate_global_step gD _ h2.1 (by decide +kernel) (by decide +kernel)).1
      (TopRet.ret () _)
  have rD : TopRet (allocate_declarations [dMl, dMc, dMn]) s1 (allocBind s1 xM pT) () := by
    unfold allocate_declarations; simp only [Vellvm.Utils.ListUtil.loop_monad]
    have := Equiv.Ops.MemInvInitF4Examples.decl_step dMn s1 (by rw [dMn_name]; decide +kernel)
    rw [dMn_name] at this
    exact TopRet.seq (Equiv.Ops.MemInvInitF4Examples.decl_skip dMl s1 (by decide +kernel))
      (TopRet.seq (Equiv.Ops.MemInvInitF4Examples.decl_skip dMc s1 (by decide +kernel))
        (TopRet.seq this (TopRet.ret () _)))
  exact TopRet.seq rD (TopRet.seq r0 (TopRet.seq rG r3))

set_option maxRecDepth 100000 in
theorem top39 : ((Vellvm.Utils.IntMaps.IM.elements (Equiv.Ops.memV (envD s4).1)).map Prod.fst).getLast? = some (Z.ofInt 39) := by
  unfold envD allocBind s4; simp only [← Equiv.Bridge.MemExamples.nextKey_eq]; decide +kernel

open Equiv.Whole.RunHypG7wMallocF6 in
/-- The greatest key from the sorted key list. -/
theorem keyTop_of_last (M : @memory ParamsV) (t : Int) (h0 : 0 ≤ t)
    (h : ((Vellvm.Utils.IntMaps.IM.elements M).map Prod.fst).getLast? = some (Z.ofInt t)) : KeyTop M t := by
  have hg : Vellvm.Utils.IntMaps.IM_greatest_key M = some (Z.ofInt t) := by
    have := @Std.TreeMap.maxKey?_eq_getLast?_keys Vellvm.Utils.IntMaps.IM.key _ Vellvm.Utils.IntMaps.IM.cmp M _
    rw [← @Std.TreeMap.map_fst_toList_eq_keys Vellvm.Utils.IntMaps.IM.key _ Vellvm.Utils.IntMaps.IM.cmp M] at this
    exact this.trans h
  refine ⟨?_, h0, fun k hk => ?_⟩
  · let T : Std.TreeMap Z _ Vellvm.Utils.IntMaps.IM.cmp := M
    have hm : Z.ofInt t ∈ T := Std.TreeMap.mem_iff_contains.2 (Std.TreeMap.contains_maxKey? hg)
    show T.get? (Z.ofInt t) ≠ none
    rw [Std.TreeMap.get?_eq_getElem?]
    exact Option.isSome_iff_ne_none.1 (Std.TreeMap.mem_iff_isSome_getElem?.1 hm)
  · obtain ⟨km, hg', hle⟩ := Equiv.Sim.VMainF1.mem_of_find M k hk
    rw [hg] at hg'; cases hg'
    rw [Z.toInt_ofInt] at hle; exact hle

open Equiv.Whole.RunHypG7wMallocF6 in
/-- **Greatest key 39 at every `VPre` state.** -/
theorem keyTop_vpre {s0 : FusedS} (hV : VPre g7wV s0) : KeyTop (Equiv.Ops.memV s0.1) 39 := by
  obtain ⟨s1, a, h1, hr⟩ := hV
  obtain ⟨s1', a', h1', hA, h4⟩ := main_args_a4
  obtain ⟨rfl, -⟩ := TopRet_det h1 h1'
  obtain ⟨s3, ws, r3, hws⟩ := genv s1 hA
  obtain ⟨rfl, -⟩ := TopRet_det hr r3
  have e : (envD s1).1 = (envD s4).1 := by
    unfold envD
    rw [Equiv.Ops.MemInvInitF4Examples.allocBind_fst (allocBind s1 _ _),
      Equiv.Ops.MemInvInitF4Examples.allocBind_fst s1, h4]; rfl
  have hT := keyTop_of_last _ 39 (by decide) top39
  rw [← e] at hT
  have hp := VStores.pres hws
  have ek : ∀ z, read_byte_raw_mem (Equiv.Ops.memV s0.1) z ≠ none ↔
      read_byte_raw_mem (Equiv.Ops.memV (envD s1).1) z ≠ none := by
    intro z
    have := (hp z).1
    constructor <;> intro hz hn
    · rw [hn, Option.map_none] at this; exact hz (Option.map_eq_none_iff.1 this)
    · rw [hn, Option.map_none] at this; exact hz (Option.map_eq_none_iff.1 this.symm)
  exact ⟨(ek _).2 hT.1, hT.2.1, fun k hk => hT.2.2 k ((ek k).1 hk)⟩

open Equiv.Whole.RunHypG7wMallocF6 in
/-- **A stack block of `n > 0` bytes right above the greatest key `t`** makes `t + n` the greatest key. -/
theorem keyTop_allocStack {σ : Equiv.Bridge.VState} {t : Int} (h : KeyTop (Equiv.Ops.memV σ) t) (aid : N)
    (addr : Z) (bytes : List Vellvm.Semantics.MemoryBytes.memory_byte) (n : Nat) (hn : bytes.length = n) (h0 : 0 < n)
    (ha : addr.toInt = t + 1) :
    KeyTop (Equiv.Ops.memV (Equiv.Bridge.VState.allocStack
      { state_memory_stack := σ.state_memory_stack, state_provenance := aid } aid addr bytes)) (t + n) := by
  have hr : ∀ z, read_byte_raw_mem (Equiv.Ops.memV (Equiv.Bridge.VState.allocStack
      { state_memory_stack := σ.state_memory_stack, state_provenance := aid } aid addr bytes)) z ≠ none →
      (addr.toInt ≤ z.toInt ∧ z.toInt < addr.toInt + n) ∨ read_byte_raw_mem (Equiv.Ops.memV σ) z ≠ none := by
    intro z hz
    rw [Equiv.Ops.MainEntryF4.read_alloc] at hz
    split at hz
    · rename_i hh; left; omega
    · exact .inr hz
  refine ⟨?_, by have := h.2.1; omega, fun k hk => ?_⟩
  · have e : Z.ofInt (t + n) = Z.ofInt (addr.toInt + ((n - 1 : Nat) : Int)) := by congr 1; omega
    rw [e, Equiv.Ops.MainEntryF4.read_alloc]
    split
    · simp
    · rename_i hh; exact absurd (by rw [Z.toInt_ofInt]; omega) hh
  · rcases hr k hk with hk | hk
    · omega
    · have := h.2.2 k hk; omega

open Equiv.Whole.RunHypG7wMallocF6 in
/-- **`EntryTop51`, proved**: at `@main`'s entry the greatest key is 51 (`@gd`'s block ends at 39, the
12-byte varargs block at alignment 1 is 40..51, and the varargs store keeps the key set). -/
theorem entryTop51 : EntryTop51 := by
  intro F fv a s0 x0 hVE hpa hP
  have hV := hP.1
  rw [lower_g7w] at hV
  have hT := keyTop_vpre hV
  obtain ⟨pa, rfl⟩ := hpa
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdf, -, -, -, hcomb, hA, hS, rfl⟩ := hVE
  rw [lower_g7w, g7w_facts.1] at hdf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdf
  subst df
  have hc : combine_lists_varargs (df_args g7wDf) (Equiv.Sim.VInstr.mainArgs pa) =
      Vellvm.Semantics.EOU.raise_ret ([], Equiv.Sim.VInstr.mainArgs pa) := by
    rw [g7w_facts.2.2.1]; rfl
  rw [hc] at hcomb; cases hcomb
  have hA' := Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hA
  rw [Equiv.Ops.AllocaAux.alloca_run _ _ _ _ rfl] at hA'
  injection hA' with hA'
  injection hA' with hσ1 hva
  have hS' := Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hS
  have hk : Equiv.Ops.KeepsOwn (handle_memoryM (Store (DTYPE_Struct true (List.map Prod.fst (Equiv.Sim.VInstr.mainArgs pa)))
      (DVALUE_Base (DVALUE_Pointer va)) (canonicalize_agg (DTYPE_Struct true (List.map Prod.fst (Equiv.Sim.VInstr.mainArgs pa)))
        (List.map Prod.snd (Equiv.Sim.VInstr.mainArgs pa))))) := by
    simp only [handle_memoryM]; keeps_own
  have hO := hk σ1 σ2 () hS'
  have hal : (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment
      (DTYPE_Struct true (List.map Prod.fst (Equiv.Sim.VInstr.mainArgs pa)))).preferred_alignment = 1 := by
    have e : List.map Prod.fst (Equiv.Sim.VInstr.mainArgs pa) = [DTYPE_Base (DTYPE_I 32), DTYPE_Base DTYPE_Pointer] := rfl
    rw [e]; decide +kernel
  have hlen12 : (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1
      (generate_poison_bytes (DTYPE_Struct true (List.map Prod.fst (Equiv.Sim.VInstr.mainArgs pa)))))).length = 12 := by
    have e : List.map Prod.fst (Equiv.Sim.VInstr.mainArgs pa) = [DTYPE_Base (DTYPE_I 32), DTYPE_Base DTYPE_Pointer] := rfl
    rw [Equiv.Ops.MainEntryF4.alloc_bytes_len, e]; decide +kernel
  rw [hal] at hσ1
  have hnk := Equiv.Whole.F6Mutations.nextKey_of_top (Equiv.Ops.memV s0.1) 1 (Z.ofInt 39) hT.1
    (by rw [Z.toInt_ofInt]; decide) (fun k hk => by rw [Z.toInt_ofInt]; exact hT.2.2 k hk)
  have h40 : LLVM2Lean.IR.alignTo ((Z.ofInt 39).toInt.toNat + 1) (1 : N).toNat = 40 := by
    rw [Z.toInt_ofInt]; decide
  rw [h40] at hnk
  have hT1 := keyTop_allocStack (σ := mkState (Equiv.Sim.VInstr.pushMS s0.1.state_memory_stack) s0.1.state_provenance) hT
    (Vellvm.Semantics.Interfaces.Provenance.next_provenance s0.1.state_provenance) _ _ 12 hlen12 (by decide)
    (by rw [show (39 : Int) + 1 = ((40 : Nat) : Int) from rfl, ← hnk])
  rw [show (39 : Int) + ((12 : Nat) : Int) = 51 from rfl] at hT1
  subst hσ1
  exact ⟨51, ⟨by decide, by decide⟩, keyTop_ownEq hO hT1⟩

/-- Mutation name: an extra global `@extra`. -/
def yM : raw_id := Name (string.ofString "extra")

set_option maxRecDepth 100000 in
/-- **Mutation (rule 6)**: one more 8-byte pointer global after `@gd` moves the genv's greatest key
from 39 to 47. -/
theorem top47_mut : ((Vellvm.Utils.IntMaps.IM.elements
    (Equiv.Ops.memV (allocBind (envD s4) yM pT).1)).map Prod.fst).getLast? = some (Z.ofInt 47) := by
  unfold envD allocBind s4; simp only [← Equiv.Bridge.MemExamples.nextKey_eq]; decide +kernel

open Equiv.Whole.RunHypG7wMallocF6 in
/-- **Mutation (rule 6)**: with that genv top (47), the 12-byte varargs block ends at 59, outside
`TopOk 0` (44..51), so `EntryTop51` would fail. -/
theorem not_topOk_mut : ¬ TopOk 0 (47 + 12) := by simp only [TopOk]; omega

/-- **`AddrAdmissible`'s `malloc` arm on `g7w_memcpy.ll`, with no premise.** -/
theorem mallocAligned16 : RunHypG7wAddrF6.MallocAligned16 :=
  RunHypG7wMallocF6.mallocAligned16_of_entry entryTop51

end Equiv.Whole.RunHypG7wEntryTopF6
