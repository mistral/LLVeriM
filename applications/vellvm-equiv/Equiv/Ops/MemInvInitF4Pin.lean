import Equiv.Ops.MemInvInitF4Low

/-!
# The F4 entry pin

F3's `RunHypF3.EntryPin` pins `@main`'s entry state through `MemInvInitMain.VEntryF3`, whose
`EntryBound` (keys below `16 · prov`, live bytes at most `8 · prov`) holds because every F3
allocation before `@main` is an 8-byte declaration slot. An F4 module also allocates its globals,
whose sizes are not bounded by the provenance counter, so the F4 pin bounds the keys and the live
bytes by the module-size bound `MemInvInitF4Low.lowBound q` instead:

* **`VEntryF4 q μ σ`**: `VEntryF3`'s fields, with `bound` replaced by `keys : KeysBelow (memV σ)
  (lowBound q)` (every key in `(0, lowBound q)`) and `live : VLive σ < lowBound q`;
* **`entryF4_of_vpre`**: on an F4 module (`ModF4 q m`, no block addresses), every `VPre q s0` state
  (`build_main_args`, then `build_global_environment q`) has `VEntryF4 q μ s0.1` for some `μ`, and
  provenance counter `2 + |declTab| + |globals| ≤ 2 + |defs| + |decls| + |globals|`.

The proof follows `vpre_split`'s decomposition of Vellvm's run (`VSplit`): `build_main_args`' state
`a4` (`entry_a4` at the empty padding), the declaration slots and the globals' allocations, all
Vellvm-only (`slots_vo`), then the initialiser stores through Vellvm-only pointers
(`VStores.inv_prov`). The keys bound is `globals_low`'s, carried through the stores
(`VStores.pres`); the live bound follows from it, since the keys are distinct positive integers
below the bound (`vlive_lt`). Each allocation adds one to the provenance counter
(`VAllocs.prov_eq`), and the stores keep it.
-/

namespace Equiv.Ops.MemInvInitF4

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Equiv.Bridge Equiv.Ops Equiv.Ops.LiveBound Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitMain
open Equiv.Corr (atomD2)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open LLVM2Lean FVM LLVM2Lean.IR
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-! ## Live bytes from the keys -/

/-- **Keys in `(0, B)` bound the live bytes**: Vellvm's bindings have distinct keys, so there are
at most `B - 1` of them. -/
theorem vlive_lt {σ : VState} {B : Nat} (hB : 1 ≤ B) (h : KeysBelow (memV σ) B) : VLive σ < B := by
  let T : Std.TreeMap Z _ Vellvm.Utils.IntMaps.IM.cmp := memV σ
  have hlen : VLive σ = T.keys.length := by
    unfold VLive
    show (Std.TreeMap.toList T).length = _
    rw [Std.TreeMap.length_toList, Std.TreeMap.length_keys]
  have hin : ∀ k ∈ T.keys, 0 < k.toInt ∧ k.toInt < B := by
    intro k hk
    have hm := Std.TreeMap.mem_of_mem_keys hk
    rw [Std.TreeMap.mem_iff_isSome_getElem?] at hm
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hm
    exact h k b hb
  have hnd : (T.keys.map (fun k => k.toInt.toNat)).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    refine (Std.TreeMap.ordered_keys (t := T)).imp_of_mem (fun {a b} ha hb hab => ?_)
    have e : Vellvm.Utils.IntMaps.IM.cmp a b = compareOn Z.toInt a b := by
      rw [Vellvm.Utils.IntMaps.IM.cmp_eq_compareOn]
    rw [e] at hab
    simp only [compareOn] at hab
    have h1 := Int.compare_eq_lt.1 hab
    have h2 := (hin a ha).1
    have h3 := (hin b hb).1
    omega
  have hsub : T.keys.map (fun k => k.toInt.toNat) ⊆ List.range' 1 (B - 1) := by
    intro n hn
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hn
    have := hin k hk
    rw [List.mem_range'_1]; omega
  have := hnd.length_le_of_subset hsub
  rw [List.length_map, List.length_range'] at this
  omega

/-! ## The provenance counter -/

/-- **Each allocation adds one to the provenance counter.** -/
theorem VAllocs.prov_eq {s ys s'} (h : VAllocs s ys s') :
    s'.state_provenance.toNat = s.state_provenance.toNat + ys.length := by
  induction h with
  | nil s => rfl
  | @cons s s1 s' v dt n align hv ys hrun rest ih =>
    rw [AllocaAux.alloca_run dt n align s hv] at hrun
    injection hrun with hrun; injection hrun with hs1
    subst hs1
    have hnx : (Vellvm.Semantics.Interfaces.Provenance.next_provenance s.state_provenance).toNat =
        s.state_provenance.toNat + 1 := Equiv.Bridge.Num.N_succ_toNat s.state_provenance
    rw [ih]
    show (Vellvm.Semantics.Interfaces.Provenance.next_provenance s.state_provenance).toNat + _ = _
    rw [hnx, List.length_cons]; omega

/-- **Stores through Vellvm-only pointers** keep `MemInv` and the provenance counter. -/
theorem VStores.inv_prov {μ : MemMap} {m : Mem} {σ σ' : VState} {ws}
    (h : MainEntryF4.VStores σ ws σ') (hI : MemInv μ σ m)
    (hvo : ∀ w ∈ ws, VOnly μ.ι μ.vo w.2.1.2) :
    MemInv μ σ' m ∧ σ'.state_provenance = σ.state_provenance := by
  induction h with
  | nil => exact ⟨hI, rfl⟩
  | @cons σ σ1 σ' dt a aid v rest hrun tl ih =>
    have hv := hvo _ List.mem_cons_self
    have h1 := hI.store_vonly dt a hv v hrun
    obtain ⟨bs, hw⟩ := runMemE_store_write σ dt a aid v hrun
    have hp := runMemE_write_bytes_prov σ hI.rel a aid bs σ1 () hw
    obtain ⟨h2, hp2⟩ := ih h1 (fun w hw => hvo w (List.mem_cons_of_mem _ hw))
    exact ⟨h2, hp2.trans hp⟩

/-! ## The allocations, Vellvm-only -/

/-- `MemInvInitF4.slots` with the allocations' Vellvm-only status. -/
theorem slots_vo {μ : MemMap} {s s' : VState} {m : Mem} {ys : List AllocE} (h : MemInv μ s m) {g}
    (hst : Memory_stack_frame_stack (state_memory_stack s) = .Singleton g) (hV : VAllocs s ys s') :
    ∃ μ', MemInv μ' s' m ∧ μ'.ι = μ.ι ∧ μ'.pad = μ.pad ∧ μ.Le μ' ∧
      (∀ y ∈ ys, VOnly μ'.ι μ'.vo y.1) ∧
      ∃ g', Memory_stack_frame_stack (state_memory_stack s') = .Singleton g' := by
  induction hV generalizing μ g with
  | nil s => exact ⟨μ, h, rfl, rfl, MemMap.Le.refl _, by simp, g, hst⟩
  | @cons s s1 s' v dt n align hv ys hrun rest ih =>
    obtain ⟨addr, aid, rfl, hle, h1, hvo⟩ := h.alloca_vonly_global dt n align hv hst hrun
    have hrun' := hrun
    rw [AllocaAux.alloca_run dt n align s hv] at hrun'
    injection hrun' with hrun'; injection hrun' with hs1 hv1
    cases hv1
    subst hs1
    have hg1 : ∃ g1, Memory_stack_frame_stack (state_memory_stack (VState.allocStack
        { state_memory_stack := s.state_memory_stack, state_provenance :=
          Vellvm.Semantics.Interfaces.Provenance.next_provenance s.state_provenance }
        (Vellvm.Semantics.Interfaces.Provenance.next_provenance s.state_provenance)
        (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment s.state_memory_stack.Memory_stack_memory
          (match align with
            | none => (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment dt).preferred_alignment
            | some a => a))
        (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN n (generate_poison_bytes dt))))) =
          .Singleton g1 := ⟨_, allocStack_frames_singleton _ _ _ _ hst⟩
    obtain ⟨g1, hg1⟩ := hg1
    obtain ⟨μ', h', e1, e2, hle', hvo', hs'⟩ := ih h1 hg1
    refine ⟨μ', h', e1, e2, hle.trans hle', ?_, hs'⟩
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hle'.vo _ hvo
    · exact hvo' y hy

/-! ## The entry pin -/

/-- **`@main`'s entry state, F4**: `VEntryF3`'s fields, with `bound`
(`EntryBound`, relative to the provenance counter) replaced by the module-size bound
`lowBound q`: every key is in `(0, lowBound q)` and there are fewer than `lowBound q` live bytes. -/
structure VEntryF4 (q : mcfg dtyp) (μ : MemMap) (σ : VState) : Prop where
  inv : MemInv μ σ Mem.empty
  unmapped : ∀ aid, μ.ι.blockOf aid = none
  single : ∃ g, Memory_stack_frame_stack (state_memory_stack σ) = .Singleton g
  vo1 : VOnly μ.ι μ.vo (N.ofNat 1)
  vo2 : VOnly μ.ι μ.vo (N.ofNat 2)
  args : ArgsBytes σ
  /-- No Vellvm byte at address `0`. -/
  zero : read_byte_raw_mem (Memory_stack_memory (state_memory_stack σ)) (Z.ofInt 0) = none
  /-- Every key is in `(0, lowBound q)`. -/
  keys : KeysBelow (memV σ) (lowBound q)
  /-- Fewer than `lowBound q` live bytes. -/
  live : VLive σ < lowBound q
  /-- No initialiser padding (`NoPad`): Vellvm's globals are Vellvm-only here. -/
  nopad : NoPad μ

/-- **The keys and the global environment of every `VPre` state are below `lowBound q`**
(`globals_low`'s bounds, carried through the initialiser stores, which keep the environment). -/
theorem keysGenv_of_vpre {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0) :
    KeysBelow (memV s0.1) (lowBound q) ∧
      ∀ g ∈ q.m_globals, ∃ a aid, Maps.lookup g.g_ident s0.2.2 = some (vptr (a, some [aid])) ∧
        0 < a.toInt ∧ a.toInt + MainEntryF4.SS g.g_typ ≤ lowBound q := by
  obtain ⟨s1, a, h1, h2⟩ := hV
  obtain ⟨s1', a', h1', hA, h4⟩ := main_args_a4
  obtain ⟨rfl, -⟩ := TopRet_det h1 h1'
  have hal : ∀ g ∈ q.m_globals, g.g_alias = false := fun g hg => by
    obtain ⟨gl, -, hr⟩ := forall2_exists_right hM.globals hg
    exact hr.2.2.2.1
  have hv : ∀ g ∈ q.m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false :=
    fun g hg => dtyp_eqb_void_of_ok (hM.ok g hg)
  have hsub : ((declTab (q.m_declarations ++ q.m_definitions.map df_prototype)).map Prod.fst).Sublist
      ((q.m_declarations ++ q.m_definitions.map df_prototype).map dc_name) := by
    simp only [declTab, List.map_map, Function.comp_def]
    exact (List.filter_sublist).map _
  have hnd2 : ((declTab (q.m_declarations ++ q.m_definitions.map df_prototype)).map Prod.fst ++
      q.m_globals.map (·.g_ident)).Nodup :=
    hM.nodup.sublist (hsub.append (List.Sublist.refl _))
  have hk0 : KeysBelow (memV s1.1) 21 := by rw [h4]; exact a4_keys
  obtain ⟨sD, rD, hD, kD⟩ := decls_low _ [] s1 hA
    (by simpa using hnd2.sublist (List.sublist_append_left _ _)) 21 (by omega) hk0
  obtain ⟨sG, rG, hG, kG, lG⟩ := globals_low q.m_globals _ sD hD hal hv (by simpa using hnd2) _ (by omega) kD
  obtain ⟨s3, r3, -, e3, -, ws, -, hws⟩ := globals_init_run q.m_globals _ sG hG (by simp) hal
    (hnd2.sublist (List.sublist_append_right _ _)) GInitF4.iniOf (GInitF4.ginit_iniOf hM.globals hM.ok)
  have hr : TopRet (build_global_environment q) s1 s3 () := by
    unfold build_global_environment
    rw [hba]
    have r0 : TopRet (allocate_block_addresses (List.nodup block_address_eq_dec [])) sD sD () := by
      unfold allocate_block_addresses; simp only [List.nodup, Vellvm.Utils.ListUtil.loop_monad]
      exact TopRet.ret () sD
    exact TopRet.seq rD (TopRet.seq r0 (TopRet.seq rG r3))
  obtain ⟨rfl, -⟩ := TopRet_det hr h2
  have hpres := VStores.pres hws
  refine ⟨fun z b hz => ?_, fun g hg => ?_⟩
  · have hm := (hpres z).1
    rw [hz] at hm
    obtain ⟨b', hb'⟩ : ∃ b', read_byte_raw_mem (memV sG.1) z = some b' := by
      cases e : read_byte_raw_mem (memV sG.1) z with
      | none => rw [e] at hm; cases hm
      | some b' => exact ⟨b', rfl⟩
    have := kG z b' hb'
    unfold lowBound
    omega
  · obtain ⟨a, aid, hl, -⟩ := hG.2.2.1 (g.g_ident, g.g_typ)
      (List.mem_append_right _ (List.mem_map.2 ⟨g, hg, rfl⟩))
    simp only at hl
    obtain ⟨hpos, hle⟩ := lG g hg a aid hl
    refine ⟨a, aid, by rw [e3]; exact hl, hpos, ?_⟩
    unfold lowBound
    push_cast at hle ⊢; omega

/-- **The keys of every `VPre` state are below `lowBound q`** (`keysGenv_of_vpre`'s first part). -/
theorem keysBelow_of_vpre {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0) :
    KeysBelow (memV s0.1) (lowBound q) :=
  (keysGenv_of_vpre hM hba hV).1

/-- **Every global of a `VPre` state is bound, to a one-provenance pointer below `lowBound q`** (`Tab`'s binding; `keysGenv_of_vpre`'s second
part: `globals_low`'s lookup bound; the initialiser stores keep the global environment). -/
theorem genv_of_vpre {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0) :
    ∀ g ∈ q.m_globals, ∃ a aid, Maps.lookup g.g_ident s0.2.2 = some (vptr (a, some [aid])) ∧
      0 < a.toInt ∧ a.toInt + MainEntryF4.SS g.g_typ ≤ lowBound q :=
  (keysGenv_of_vpre hM hba hV).2

/-- **`@main`'s entry pin for F4 modules**: every `VPre q s0` state has `VEntryF4 q μ s0.1` for
some `μ`, and provenance counter at most `2 + |defs| + |decls| + |globals|` (`EntryPin`'s bound). -/
theorem entryF4_of_vpre {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0) :
    (∃ μ, VEntryF4 q μ s0.1) ∧
      s0.1.state_provenance.toNat ≤
        2 + q.m_definitions.length + q.m_declarations.length + q.m_globals.length := by
  have hk := keysBelow_of_vpre hM hba hV
  obtain ⟨sD, sA, ysD, ysG, ws, hS⟩ := vpre_split hM hba hV
  obtain ⟨μ0, h0, hun0, hpad0, hv10, hv20, g0, hg0⟩ := entry_a4 (fun _ _ => false)
  obtain ⟨μ1, h1, ι1, pad1, le1, -, g1, hg1⟩ := slots_vo h0 hg0 hS.allocsD
  obtain ⟨μ2, h2, ι2, pad2, le2, vo2s, -, -⟩ := slots_vo h1 hg1 hS.allocsG
  have hvoW : ∀ w ∈ ws, VOnly μ2.ι μ2.vo w.2.1.2 := by
    intro w hw
    rw [hS.ws_eq] at hw
    obtain ⟨gy, hgy, rfl⟩ := List.mem_map.1 hw
    exact vo2s _ (List.of_mem_zip hgy).2
  obtain ⟨h3, hp3⟩ := VStores.inv_prov hS.stores h2 hvoW
  have pD := VAllocs.prov_eq hS.allocsD
  have pG := VAllocs.prov_eq hS.allocsG
  have pa4 : MemInvVOnlyExamples.a4.state_provenance.toNat = 2 := by decide +kernel
  have hlenD := hS.lenD
  have hlenG := hS.lenG
  have hdt : (declTab (q.m_declarations ++ q.m_definitions.map df_prototype)).length ≤
      q.m_declarations.length + q.m_definitions.length := by
    have := List.length_filter_le (fun d => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name d))
      (q.m_declarations ++ q.m_definitions.map df_prototype)
    simp only [declTab, List.length_map, List.length_append] at this ⊢
    omega
  have hE : VEntryF4 q μ2 s0.1 :=
    { inv := h3
      unmapped := fun aid => by rw [ι2, ι1]; exact hun0 aid
      single := hS.single
      vo1 := le2.vo _ (le1.vo _ hv10)
      vo2 := le2.vo _ (le1.vo _ hv20)
      args := hS.args
      zero := hS.zero
      keys := hk
      live := vlive_lt (by unfold lowBound; omega) hk
      nopad := fun b o => by rw [pad2, pad1, hpad0] }
  refine ⟨⟨μ2, hE⟩, ?_⟩
  rw [hp3, pG, pD, pa4, hlenD, hlenG]
  omega

end Equiv.Ops.MemInvInitF4
