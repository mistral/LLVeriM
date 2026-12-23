import Equiv.Whole.EntryF6Ptr
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation Vellvm.Semantics.Handlers.Intrinsics
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Sizeof Vellvm.Semantics.Interfaces.Params Vellvm.Semantics.Interfaces.Provenance Vellvm.Semantics.Interfaces.Pointer Vellvm.Utils.IntMaps
open Vellvm.Semantics.Handlers.Global Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Syntax.TypToDtyp Equiv.Sim Equiv.Sim.VInstr Equiv.Ops.MainEntryF4 Vellvm.Utils.ListUtil
open Vellvm.Syntax.RawIdMaps Equiv.Sim.VMainF1
open Equiv.Ops (VAllocs AllocE)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

namespace Equiv.Whole.EntryF6PtrA
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
open Equiv.Whole.EntryF6Defs

theorem globals_init_run6 (gs : List (global dtyp)) (L : List (raw_id × dtyp)) (s : FusedS) (h : AInv L s)
    (hL : globTab gs ⊆ L) (hal : ∀ g ∈ gs, g.g_alias = false)
    (hnd : (gs.map (·.g_ident)).Nodup)
    (ini : global dtyp → dvalue × List Vellvm.Semantics.MemoryBytes.memory_byte)
    (hgi : ∀ g ∈ gs, GInit6 s.2.2 g (ini g).1 (ini g).2) :
    ∃ s', TopRet (initialize_globals gs) s s' () ∧ AInv L s' ∧ s'.2 = s.2 ∧
      (∀ g ∈ gs, Holds s' g (ini g).2) ∧ ∃ ws, StoreTab s gs ini ws ∧ VStores s.1 ws s'.1 := by
  unfold initialize_globals
  refine TopRet.loop_pre initialize_global gs
    (fun pre s' => AInv L s' ∧ s'.2 = s.2 ∧ (∀ g ∈ pre, Holds s' g (ini g).2) ∧
      ∃ ws, StoreTab s pre ini ws ∧ VStores s.1 ws s'.1) ?_ s ⟨h, rfl, by simp, [], ⟨rfl, by simp⟩, VStores.nil _⟩
  intro pre g post he s1 ⟨hs, h2, hc, ws, hwt, hws⟩
  have hg : g ∈ gs := by rw [← he]; simp
  have hgL : (g.g_ident, g.g_typ) ∈ L := hL (List.mem_map.2 ⟨g, hg, rfl⟩)
  obtain ⟨a, aid, hl, -, -, -, how⟩ := hs.2.2.1 _ hgL
  obtain ⟨e, hge, hv, hser, hlen⟩ := hgi g hg
  obtain ⟨s', hrun, -, rfl⟩ := initialize_global_step g s1 hs.1 (hal g hg) a aid hl e hge _
    (hv s1 (by rw [h2])) _ hser
    (fun i hi => how i (by dsimp only; simp only [SS] at hlen; omega))
  refine ⟨_, (), hrun, ?_, h2, ?_, ws ++ [(g.g_typ, (a, aid), (ini g).1)], ?_, ?_⟩
  · exact hs.writeSt hgL hl _ (by omega)
  · intro g' hg'
    rcases List.mem_append.1 hg' with hg' | hg'
    · obtain ⟨a', aid', hl', hc'⟩ := hc g' hg'
      refine ⟨a', aid', hl', fun i hi => ?_⟩
      have := read_writeSt s1 a aid (ini g).2 (Z.ofInt (a'.toInt + i))
      change read_byte_raw_mem (Equiv.Ops.memV (writeSt s1 a aid (ini g).2).1) _ = _
      rw [this]
      split
      · rename_i hin
        exfalso
        obtain ⟨mb2, hmb2⟩ := own_before (n := SS g.g_typ) how hin.1 (by have := hin.2; omega)
        rw [hc' i hi] at hmb2; cases hmb2
        have hg'L : (g'.g_ident, g'.g_typ) ∈ L := hL (List.mem_map.2 ⟨g', by rw [← he]; simp [hg'], rfl⟩)
        have hid := hs.2.2.2.2.1 _ hg'L _ hgL a' a aid hl' hl
        rw [← he] at hnd
        simp only [List.map_append, List.map_cons] at hnd
        have hm : g'.g_ident ∈ pre.map (·.g_ident) := List.mem_map.2 ⟨g', hg', rfl⟩
        simp only at hid; rw [hid] at hm
        exact (List.nodup_append.1 hnd).2.2 _ hm _ (List.mem_cons_self) rfl
      · exact hc' i hi
    · obtain rfl : g' = g := by simpa using hg'
      refine ⟨a, aid, hl, fun i hi => ?_⟩
      change read_byte_raw_mem (Equiv.Ops.memV (writeSt s1 a aid (ini g').2).1) _ = _
      rw [read_writeSt]
      rw [dif_pos (by rw [Z.toInt_ofInt]; omega)]
      congr 3; rw [Z.toInt_ofInt]; omega
  · refine ⟨by simp [hwt.1], ?_⟩
    rw [List.zip_append hwt.1.symm]
    intro gw hgw
    rcases List.mem_append.1 hgw with hgw | hgw
    · exact hwt.2 gw hgw
    · simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hgw
      subst hgw
      exact ⟨rfl, by rw [← h2]; exact hl, rfl⟩
  · refine hws.append (VStores.cons _ a aid _ ?_ (VStores.nil _))
    exact store_run _ a aid _ s1.1 _ hser (fun i hi => how i (by dsimp only; simp only [SS] at hlen; omega))

/-- The allocation table binds every global to a pointer. -/
theorem genvBindsG_of_AInv {q : mcfg dtyp} {L : List (raw_id × dtyp)} {s : FusedS} (h : AInv L s)
    (hL : globTab q.m_globals ⊆ L) : GenvBindsG q s.2.2 := by
  intro g hg
  obtain ⟨a, aid, hl, -⟩ := h.2.2.1 _ (hL (List.mem_map.2 ⟨g, hg, rfl⟩))
  exact ⟨a, aid, hl⟩

/-- **`build_global_environment`, split, at F6** (`build_env_split` with `GInit6`): the
initialisers are read at the global environment the allocation loop leaves, which is also the
final one (`s'.2 = sA.2`), so `ini := iniOf6 s'.2.2`. -/
theorem build_env_split6 (q : mcfg dtyp) (hba : mcfg_block_addresses q = []) (s : FusedS)
    (hnd : ((q.m_declarations ++ q.m_definitions.map df_prototype).map dc_name ++ q.m_globals.map (·.g_ident)).Nodup)
    (hal : ∀ g ∈ q.m_globals, g.g_alias = false)
    (hv : ∀ g ∈ q.m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false)
    (hgi : GlobInitPtr6 q) (h : AInv [] s) :
    ∃ sA ys ws s', TopRet (build_global_environment q) s s' () ∧
      VAllocs s.1 ys sA.1 ∧ TabRun sA (declTab (q.m_declarations ++ q.m_definitions.map df_prototype) ++ globTab q.m_globals) ys ∧
      EntryInv sA ∧
      VStores sA.1 ws s'.1 ∧ StoreTab sA q.m_globals (iniOf6 s'.2.2) ws ∧ s'.2 = sA.2 ∧
      AInv (declTab (q.m_declarations ++ q.m_definitions.map df_prototype) ++ globTab q.m_globals) s' ∧
      (∀ g ∈ q.m_globals, Holds s' g (iniOf6 s'.2.2 g).2) ∧ GenvBindsG q s'.2.2 ∧
      ∀ g ∈ q.m_globals, GInit6 s'.2.2 g (iniOf6 s'.2.2 g).1 (iniOf6 s'.2.2 g).2 := by
  have hsub : ((declTab (q.m_declarations ++ q.m_definitions.map df_prototype)).map Prod.fst).Sublist ((q.m_declarations ++ q.m_definitions.map df_prototype).map dc_name) := by
    simp only [declTab, List.map_map, Function.comp_def]
    exact (List.filter_sublist).map _
  have hnd2 : ((declTab (q.m_declarations ++ q.m_definitions.map df_prototype)).map Prod.fst ++ q.m_globals.map (·.g_ident)).Nodup :=
    hnd.sublist (hsub.append (List.Sublist.refl _))
  obtain ⟨s1, r1, h1, ys1, t1, v1⟩ := decls_run _ [] s h (by simpa using hnd2.sublist (List.sublist_append_left _ _))
    (TabRun.nil s) (VAllocs.nil s.1)
  obtain ⟨s2, r2, h2, ys2, t2, v2⟩ := globals_alloc_run q.m_globals _ s1 h1 hal hv (by simpa using hnd2) t1 v1
  have hb2 : GenvBindsG q s2.2.2 := genvBindsG_of_AInv (L := [] ++ _ ++ _) h2 (by simp)
  obtain ⟨s3, r3, h3, e3, h3c, ws, wt, wv⟩ := globals_init_run6 q.m_globals _ s2 h2 (by simp)
    hal (hnd2.sublist (List.sublist_append_right _ _)) (iniOf6 s2.2.2) (hgi _ hb2)
  refine ⟨s2, ys2, ws, s3, ?_, v2, by simpa using t2, h2.1, wv, by rw [e3]; exact wt, e3,
    by simpa using h3, by rw [e3]; exact h3c, by rw [e3]; exact hb2, by rw [e3]; exact hgi _ hb2⟩
  unfold build_global_environment
  rw [hba]
  have r0 : TopRet (allocate_block_addresses (List.nodup block_address_eq_dec [])) s1 s1 () := by
    unfold allocate_block_addresses; simp only [List.nodup, Vellvm.Utils.ListUtil.loop_monad]; exact TopRet.ret () s1
  exact TopRet.seq r1 (TopRet.seq r0 (TopRet.seq r2 r3))

section Split
open Equiv.Bridge Equiv.Ops Equiv.Ops.LiveBound Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitMain
open Equiv.Ops.MemInvInitF4 Vellvm.Semantics.Implementations.Memory
open LLVM2Lean FVM LLVM2Lean.IR

theorem dtyp_eqb_void_of_memTyD6 {t : dtyp} (h : memTyD6 t = true) :
    dtyp_eqb t (DTYPE_Base DTYPE_Void) = false := by
  cases t with
  | DTYPE_Base b => cases b <;> first | rfl | simp [memTyD6] at h
  | _ => rfl

/-- **A global of `ModF6.ok` has a non-`void` type**, in each clause. -/
theorem dtyp_eqb_void_of_ok6 {q : mcfg dtyp} {g : global dtyp}
    (h : OkF4G q g ∨ OkF6 (q.m_globals.map (·.g_ident)) g) :
    dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false := by
  rcases h with (h | h) | h
  · exact Equiv.Ops.MemInvInitF4.dtyp_eqb_void_of_byteTy h.2
  · exact Equiv.Ops.GInitF5.dtyp_eqb_void_of_memTyD5' h.2
  · exact dtyp_eqb_void_of_memTyD6 h.2

/-- **`VSplitG` at F6**: its fields, with the stored values at `iniOf6` of the final global
environment, which binds every global (`GenvBindsG`) and gives every global's `GInit6`. -/
structure VSplitG6 (q : mcfg dtyp) (σs : VState) (s0 : FusedS) (sD sA : VState) (ysD ysG : List AllocE)
    (ws : List (dtyp × (Z × N) × dvalue)) : Prop where
  allocsD : VAllocs σs ysD sD
  allocsG : VAllocs sD ysG sA
  lenG : ysG.length = q.m_globals.length
  glob : ∀ j (hj : j < q.m_globals.length), ∃ y, ysG[j]? = some y ∧
    Maps.lookup q.m_globals[j].g_ident s0.2.2 = some (vptr (y.2.1, some [y.1])) ∧
    y.2.2 = MainEntryF4.SS q.m_globals[j].g_typ ∧ 0 < y.2.1.toInt
  stores : VStores sA ws s0.1
  ws_eq : ws = (q.m_globals.zip ysG).map fun gy => (gy.1.g_typ, (gy.2.2.1, gy.2.1), (iniOf6 s0.2.2 gy.1).1)
  zero : read_byte_raw_mem (memV s0.1) (Z.ofInt 0) = none
  single : ∃ g, Memory_stack_frame_stack (state_memory_stack s0.1) = .Singleton g
  lenD : ysD.length = (declTab (q.m_declarations ++ q.m_definitions.map df_prototype)).length
  binds : GenvBindsG q s0.2.2
  ginit : ∀ g ∈ q.m_globals, GInit6 s0.2.2 g (iniOf6 s0.2.2 g).1 (iniOf6 s0.2.2 g).2

/-- **`VSplit` at F6**: `VSplitG6` from `build_main_args`' state `a4`, ids 1 and 2 untouched. -/
structure VSplit6 (q : mcfg dtyp) (s0 : FusedS) (sD sA : VState) (ysD ysG : List AllocE)
    (ws : List (dtyp × (Z × N) × dvalue)) : Prop
    extends VSplitG6 q MemInvVOnlyExamples.a4 s0 sD sA ysD ysG ws where
  fresh : ∀ y ∈ ysD ++ ysG, 2 < y.1.toNat
  args : ArgsBytes s0.1

/-- **`vpre_splitG6` from the three facts of `ModF6` it reads** (the declarations' and globals'
names are distinct, no global is an alias, no global has type `void`), so that a caller without
`CorrP` (`InitLeaves6Stmt`) can use it. -/
theorem vpre_splitG6' {q : mcfg dtyp}
    (hnd : ((q.m_declarations ++ q.m_definitions.map df_prototype).map dc_name ++
      q.m_globals.map (·.g_ident)).Nodup)
    (hal : ∀ g ∈ q.m_globals, g.g_alias = false)
    (hv : ∀ g ∈ q.m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false)
    (hgi : GlobInitPtr6 q)
    (hba : mcfg_block_addresses q = []) {s1 s0 : FusedS} (hA : AInv [] s1)
    (h2 : TopRet (build_global_environment q) s1 s0 ())
    (hz1 : read_byte_raw_mem (memV s1.1) (Z.ofInt 0) = none) :
    ∃ sD sA ysD ysG ws, VSplitG6 q s1.1 s0 sD sA ysD ysG ws ∧
      (∀ y ∈ ysD ++ ysG, s1.1.state_provenance.toNat < y.1.toNat) ∧
      (∀ z mb (aid : N), aid.toNat ≤ s1.1.state_provenance.toNat →
        (read_byte_raw_mem (memV s0.1) z = some (mb, some aid) ↔
          read_byte_raw_mem (memV s1.1) z = some (mb, some aid))) := by
  obtain ⟨sA, ys, ws, s', hr, hva, htr, -, hvs, hst, hs2, hAI, -, hbind, hgin⟩ :=
    build_env_split6 q hba s1 hnd hal hv hgi hA
  obtain ⟨rfl, -⟩ := TopRet_det hr h2
  generalize hLD : declTab (q.m_declarations ++ q.m_definitions.map df_prototype) = LD at htr hAI
  have hlen : ys.length = LD.length + q.m_globals.length := by
    rw [htr.1]; simp [globTab]
  -- every allocation against its table entry
  have hall : ∀ k (hk : k < ys.length) (hk' : k < (LD ++ globTab q.m_globals).length),
      Maps.lookup (LD ++ globTab q.m_globals)[k].1 s'.2.2 = some (vptr (ys[k].2.1, some [ys[k].1])) ∧
      ys[k].2.2 = MainEntryF4.SS (LD ++ globTab q.m_globals)[k].2 ∧ 0 < ys[k].2.1.toInt := by
    intro k hk hk'
    have hm := mem_zip_getElem _ _ k hk' hk
    obtain ⟨e1, e2⟩ := htr.2 _ hm
    rw [hs2]
    refine ⟨e1, e2, ?_⟩
    obtain ⟨ad, aid, hl, hp, -⟩ := hAI.2.2.1 _ (List.getElem_mem hk')
    rw [hs2, e1] at hl
    cases vptr_inj hl; exact hp
  have hglob : ∀ j (hj : j < q.m_globals.length), ∃ y, (ys.drop LD.length)[j]? = some y ∧
      Maps.lookup q.m_globals[j].g_ident s'.2.2 = some (vptr (y.2.1, some [y.1])) ∧
      y.2.2 = MainEntryF4.SS q.m_globals[j].g_typ ∧ 0 < y.2.1.toInt := by
    intro j hj
    have hk : LD.length + j < ys.length := by omega
    have hk' : LD.length + j < (LD ++ globTab q.m_globals).length := by simp [globTab]; omega
    obtain ⟨e1, e2, e3⟩ := hall _ hk hk'
    have hgt : (LD ++ globTab q.m_globals)[LD.length + j] = (q.m_globals[j].g_ident, q.m_globals[j].g_typ) := by
      rw [List.getElem_append_right (by omega)]; simp [globTab]
    rw [hgt] at e1 e2
    refine ⟨ys[LD.length + j], ?_, e1, e2, e3⟩
    rw [List.getElem?_drop, List.getElem?_eq_getElem hk]
  have hsplit : ys = ys.take LD.length ++ ys.drop LD.length := (List.take_append_drop _ _).symm
  obtain ⟨sD, hD, hG⟩ := VAllocs.split _ _ (hsplit ▸ hva)
  have hsp := VAllocs.spec hva
  have hfresh : ∀ y ∈ ys, s1.1.state_provenance.toNat < y.1.toNat := fun y hy => (hsp.1 y hy).1
  have hlenG : (ys.drop LD.length).length = q.m_globals.length := by simp; omega
  have hws : ws = (q.m_globals.zip (ys.drop LD.length)).map fun gy =>
      (gy.1.g_typ, (gy.2.2.1, gy.2.1), (iniOf6 s'.2.2 gy.1).1) := by
    apply List.ext_getElem
    · simp [hst.1, hlenG]
    · intro i h1 h2
      have hi : i < q.m_globals.length := by rw [← hst.1]; exact h1
      obtain ⟨y, hy, e1, -, -⟩ := hglob i hi
      obtain ⟨f1, f2, f3⟩ := hst.2 _ (mem_zip_getElem _ _ i hi h1)
      rw [hs2, f2] at e1
      have hp := vptr_inj e1
      have hyi : (ys.drop LD.length)[i]'(by omega) = y := by
        rw [List.getElem?_eq_getElem (by omega)] at hy; exact Option.some.inj hy
      simp only [List.getElem_map, List.getElem_zip, hyi]
      simp only [Prod.mk.injEq, List.cons.injEq, Option.some.injEq, and_true] at hp
      simp only at f1 f3 ⊢
      rw [← f1, ← f3, ← hp.1, ← hp.2]
  have hwsid : ∀ x ∈ ws.map (·.2.1.2), s1.1.state_provenance.toNat < x.toNat := by
    intro x hx
    rw [hws] at hx
    simp only [List.map_map, List.mem_map, Function.comp_def] at hx
    obtain ⟨gy, hgy, rfl⟩ := hx
    exact hfresh _ (List.mem_of_mem_drop (List.of_mem_zip hgy).2)
  have hpres := VStores.pres hvs
  have hmemA : memV sA.1 = memV (VState.allocStacks s1.1 ys) := by
    show Memory_stack_memory (state_memory_stack sA.1) = _; rw [hsp.2.2.2.2.2]
  refine ⟨sD, sA.1, ys.take LD.length, ys.drop LD.length, ws,
    { allocsD := hD, allocsG := hG, lenG := hlenG, glob := hglob, stores := hvs, ws_eq := hws,
      zero := ?_, single := hAI.1.1, binds := hbind, ginit := hgin,
      lenD := by rw [hLD, List.length_take]; omega }, ?_, ?_⟩
  · have hA0 : read_byte_raw_mem (memV sA.1) (Z.ofInt 0) = none := by
      rw [hmemA, allocStacks_read_out]
      · exact hz1
      · rintro y hy ⟨i, -, e⟩
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
        have hk' : k < (LD ++ globTab q.m_globals).length := by rw [← htr.1]; exact hk
        have hp := (hall k hk hk').2.2
        have := congrArg Z.toInt e
        simp only [Z.toInt_ofInt] at this
        omega
    have hm := (hpres (Z.ofInt 0)).1
    rw [hA0] at hm
    exact Option.map_eq_none_iff.1 hm
  · intro y hy; rw [← hsplit] at hy; exact hfresh y hy
  · intro z mb aid haid
    have hnp : ¬ (aid ∈ ws.map (·.2.1.2)) := fun h => by have := hwsid _ h; omega
    have hny : ∀ y ∈ ys, y.1 ≠ aid := fun y hy e => by have := hfresh y hy; rw [e] at this; omega
    constructor
    · intro h
      have hm := (hpres z).1
      rw [h] at hm
      have e := (hpres z).2 aid hm.symm hnp
      rw [e, hmemA] at h
      exact allocStacks_read_aid z mb aid ys _ hny h
    · intro h
      have hout : read_byte_raw_mem (memV sA.1) z = some (mb, some aid) := by
        rw [hmemA, allocStacks_read_out z ys _ (fun y hy hin => by
          have := hsp.2.2.2.1 y hy z hin; rw [this] at h; cases h)]
        exact h
      show read_byte_raw_mem (memV s'.1) z = _
      rw [(hpres z).2 aid (by rw [hout]; rfl) hnp]; exact hout

theorem vpre_splitG6 {q : mcfg dtyp} {m : Module} (hM : ModF6 q m) (hgi : GlobInitPtr6 q)
    (hba : mcfg_block_addresses q = []) {s1 s0 : FusedS} (hA : AInv [] s1)
    (h2 : TopRet (build_global_environment q) s1 s0 ())
    (hz1 : read_byte_raw_mem (memV s1.1) (Z.ofInt 0) = none) :
    ∃ sD sA ysD ysG ws, VSplitG6 q s1.1 s0 sD sA ysD ysG ws ∧
      (∀ y ∈ ysD ++ ysG, s1.1.state_provenance.toNat < y.1.toNat) ∧
      (∀ z mb (aid : N), aid.toNat ≤ s1.1.state_provenance.toNat →
        (read_byte_raw_mem (memV s0.1) z = some (mb, some aid) ↔
          read_byte_raw_mem (memV s1.1) z = some (mb, some aid))) :=
  vpre_splitG6' hM.nodup
    (fun g hg => by obtain ⟨gl, -, hr⟩ := forall2_exists_right hM.globals hg; exact hr.2.2.2.1)
    (fun g hg => dtyp_eqb_void_of_ok6 (hM.ok g hg)) hgi hba hA h2 hz1

/-- **`vpre_split6` from `ModF6`'s three facts** (`vpre_splitG6'`). -/
theorem vpre_split6' {q : mcfg dtyp}
    (hnd : ((q.m_declarations ++ q.m_definitions.map df_prototype).map dc_name ++
      q.m_globals.map (·.g_ident)).Nodup)
    (hal : ∀ g ∈ q.m_globals, g.g_alias = false)
    (hv : ∀ g ∈ q.m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false)
    (hgi : GlobInitPtr6 q)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0) :
    ∃ sD sA ysD ysG ws, VSplit6 q s0 sD sA ysD ysG ws := by
  obtain ⟨s1, a, h1, h2⟩ := hV
  obtain ⟨s1', a', h1', hA, h4⟩ := main_args_a4
  obtain ⟨rfl, -⟩ := TopRet_det h1' h1
  have hz : read_byte_raw_mem (memV s1'.1) (Z.ofInt 0) = none := by
    rw [h4]; exact MemInvInitMain.a4_zero
  obtain ⟨sD, sA, ysD, ysG, ws, hS, hfr, hrd⟩ := vpre_splitG6' hnd hal hv hgi hba hA h2 hz
  have hprov : MemInvVOnlyExamples.a4.state_provenance.toNat = 2 := by decide +kernel
  rw [h4] at hS hfr hrd
  refine ⟨sD, sA, ysD, ysG, ws, { toVSplitG6 := hS, fresh := ?_, args := ?_ }⟩
  · intro y hy; have := hfr y hy; omega
  · intro z mb aid haid
    exact hrd z mb aid (by rcases haid with rfl | rfl <;> rw [hprov] <;> decide)

/-- **Vellvm's run to `@main`, cut into memory steps** (module docstring): `vpre_splitG` from
`build_main_args`' state `a4`. -/
theorem vpre_split6 {q : mcfg dtyp} {m : Module} (hM : ModF6 q m) (hgi : GlobInitPtr6 q)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0) :
    ∃ sD sA ysD ysG ws, VSplit6 q s0 sD sA ysD ysG ws :=
  vpre_split6' hM.nodup
    (fun g hg => by obtain ⟨gl, -, hr⟩ := forall2_exists_right hM.globals hg; exact hr.2.2.2.1)
    (fun g hg => dtyp_eqb_void_of_ok6 (hM.ok g hg)) hgi hba hV

end Split

end Equiv.Whole.EntryF6PtrA
