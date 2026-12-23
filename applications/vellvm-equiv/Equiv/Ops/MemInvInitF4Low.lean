import Equiv.Ops.MemInvInitF4

/-!
# `GlobalsLow` from a module-size bound

`memInv_init_F4_main0`/`_argc` take the premise `GlobalsLow q s0.2.2`: each global's Vellvm
address `a` has `a + 2·store size < 2^63`. Here it follows from a Boolean bound on the module,
`globalsSmall q`, which the kernel decides on a concrete module.

Vellvm places each `alloca` at `next_key_with_alignment` (Handlers/Memory.lean:71): the greatest
key plus one, padded to the alignment. So if every key is below `B` (`KeysBelow`), the new block
starts in `(0, B + al]` (`nextKey_le`), and after it every key is below `B + al + n`
(`keysBelow_allocBind`). Starting from `build_main_args`' state `a4` (keys in `[8, 20]`, so in
`(0, 21)`), each non-intrinsic declaration or definition slot (a pointer: alignment 8, 8 bytes)
adds 16 and each global `g` adds `gcost g` (its preferred alignment plus its store size). Their
sum is `lowBound q`. The bound is carried through Vellvm's real loops `allocate_declarations`
(`decls_low`) and `allocate_globals` (`globals_low`), with the same invariant `AInv` as
`MainEntryF4Alloc.decls_run`/`globals_alloc_run`. `initialize_globals` leaves the global
environment unchanged (`globals_init_run`), and Vellvm's run is deterministic (`TopRet_det`), so
every `VPre` state has each global at an address `a` with `0 < a` and
`a + store size ≤ lowBound q`.

* `globalsSmall q := decide (lowBound q < 2^62)`;
* **`globalsLow_of_small`**: `ModF4 q m`, `hba`, `VPre q s0` and `globalsSmall q = true` give
  `GlobalsLow q s0.2.2` (`a + 2·SS ≤ 2·lowBound q < 2^63`);
* **`memInv_init_F4_main0'`**, **`memInv_init_F4_argc'`**: `memInv_init_F4_main0`/`_argc` with
  `globalsSmall q = true` in place of `GlobalsLow`.

Rule 6 is in `MemInvInitF4LowExamples`.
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

set_option linter.unusedSimpArgs false

/-! ## The bound -/

/-- What one global adds to the bound: its preferred alignment (padding before the block) plus its
store size. -/
def gcost (g : global dtyp) : Nat :=
  (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment g.g_typ).preferred_alignment.toNat +
    MainEntryF4.SS g.g_typ

/-- What one declaration or definition slot (`alloca ptr`) adds: alignment 8 plus 8 bytes. -/
def slotCost : Nat :=
  (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment (DTYPE_Base DTYPE_Pointer)).preferred_alignment.toNat +
    MainEntryF4.SS (DTYPE_Base DTYPE_Pointer)

theorem slotCost_eq : slotCost = 16 := by decide +kernel

/-- **The module-size bound**: `build_main_args`' keys (below 21), 16 per non-intrinsic
declaration or definition slot, and `gcost` per global. -/
def lowBound (q : mcfg dtyp) : Nat :=
  21 + 16 * (declTab (q.m_declarations ++ q.m_definitions.map df_prototype)).length +
    (q.m_globals.map gcost).sum

/-- **The decidable premise**: the bound is below `2^62`. -/
def globalsSmall (q : mcfg dtyp) : Bool := decide (lowBound q < 2 ^ 62)

/-! ## Keys below a bound -/

/-- Every key of Vellvm's memory `M` is in `(0, B)`. -/
def KeysBelow (M : @memory Vellvm.Semantics.Implementations.ParamsV.ParamsV) (B : Nat) : Prop :=
  ∀ z b, read_byte_raw_mem M z = some b → 0 < z.toInt ∧ z.toInt < B

theorem alignTo_le_add (x a : Nat) : LLVM2Lean.IR.alignTo x a ≤ x + a := by
  unfold LLVM2Lean.IR.alignTo
  split
  · omega
  · have := Nat.div_mul_le_self (x + a - 1) a; omega

theorem pad_to_le (al x : N) :
    (Vellvm.Semantics.Handlers.Memory.pad_to al x).toNat ≤ x.toNat + al.toNat := by
  have e : (Vellvm.Semantics.Handlers.Memory.pad_to al x).toNat = LLVM2Lean.IR.alignTo x.toNat al.toNat :=
    Equiv.Ops.pad_to_toNat _ _
  rw [e]; exact alignTo_le_add _ _

/-- **The next key is in `(0, B + al]`** when every key is below `B ≥ 1`. -/
theorem nextKey_le {M : @memory Vellvm.Semantics.Implementations.ParamsV.ParamsV} {B : Nat}
    (hB : 1 ≤ B) (h : KeysBelow M B) (al : N) :
    0 < (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment M al).toInt ∧
      (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment M al).toInt ≤ B + al.toNat := by
  refine ⟨Equiv.Sim.VMainF1.next_key_pos M al, ?_⟩
  unfold Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
  cases hg : Vellvm.Utils.IntMaps.IM_greatest_key M with
  | none =>
    simp only [Equiv.Bridge.Num.Z_of_N_toInt]
    have := pad_to_le al 1
    have : (1 : N).toNat = 1 := rfl
    omega
  | some k =>
    simp only [Equiv.Bridge.Num.Z_of_N_toInt]
    let T : Std.TreeMap Z _ Vellvm.Utils.IntMaps.IM.cmp := M
    have hc : T.contains k = true := Std.TreeMap.contains_maxKey? hg
    rw [Std.TreeMap.contains_eq_isSome_getElem?, ← Std.TreeMap.get?_eq_getElem?] at hc
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hc
    have hk := (h k b hb).2
    have h1 := pad_to_le al (1 + Z.to_N k)
    have h2 : (1 + Z.to_N k : N).toNat = 1 + k.toInt.toNat := by
      show (N.add _ _).toNat = _
      rw [Equiv.Bridge.Num.N_add_toNat, Equiv.Bridge.Num.Z_to_N_toNat]; rfl
    omega

/-- The address `allocBind` binds (`next_key_with_alignment` at `dt`'s preferred alignment). -/
abbrev bindAddr (s : FusedS) (dt : dtyp) : Z :=
  Vellvm.Semantics.Handlers.Memory.next_key_with_alignment s.1.state_memory_stack.Memory_stack_memory
    (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment dt).preferred_alignment

/-- **One binding `alloca`**: the keys stay below `B + al + store size`. -/
theorem keysBelow_allocBind {s : FusedS} {B : Nat} (hB : 1 ≤ B) (h : KeysBelow (memV s.1) B)
    (x : raw_id) (dt : dtyp) :
    KeysBelow (memV (allocBind s x dt).1)
      (B + (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment dt).preferred_alignment.toNat + MainEntryF4.SS dt) := by
  have hn := nextKey_le hB h (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment dt).preferred_alignment
  have hlen := alloc_bytes_len dt
  have hSS : MainEntryF4.SS dt = (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat := rfl
  simp only [memV] at hn h ⊢
  intro z b hz
  unfold MainEntryF4.allocBind at hz
  simp only at hz
  rw [read_alloc] at hz
  split at hz
  · rename_i hh
    have : z.toInt < (bindAddr s dt).toInt + (MainEntryF4.SS dt : Int) := by
      have := hh.2; rw [hlen] at this; exact this
    have hn2 := hn.2
    have hn1 := hn.1
    have hge := hh.1
    simp only [bindAddr] at this hn1 hn2 hge
    omega
  · have := h z b hz; omega

theorem lookup_allocBind_self (s : FusedS) (x : raw_id) (dt : dtyp) :
    Maps.lookup x (allocBind s x dt).2.2 = some (vptr (bindAddr s dt,
      some [Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance])) :=
  lookup_add_self _ _ _

theorem lookup_allocBind_ne (s : FusedS) {x y : raw_id} (dt : dtyp) (h : x ≠ y) :
    Maps.lookup y (allocBind s x dt).2.2 = Maps.lookup y s.2.2 :=
  Equiv.Sim.RMLaw.lookup_add_ne _ _ h

/-! ## Vellvm's loops under the bound -/

/-- **`allocate_declarations`** keeps the keys below `B + 16` per non-intrinsic declaration
(`decls_run`'s invariant, plus the bound). -/
theorem decls_low (ds : List (declaration dtyp)) (L : List (raw_id × dtyp)) (s : FusedS) (h : AInv L s)
    (hnd : (L.map Prod.fst ++ (declTab ds).map Prod.fst).Nodup)
    (B : Nat) (hB : 1 ≤ B) (hk : KeysBelow (memV s.1) B) :
    ∃ s', TopRet (allocate_declarations ds) s s' () ∧ AInv (L ++ declTab ds) s' ∧
      KeysBelow (memV s'.1) (B + 16 * (declTab ds).length) := by
  unfold allocate_declarations
  refine TopRet.loop_pre allocate_declaration ds
    (fun pre s => AInv (L ++ declTab pre) s ∧ KeysBelow (memV s.1) (B + 16 * (declTab pre).length)) ?_ s
    (by simp only [declTab, List.filter_nil, List.map_nil, List.append_nil, List.length_nil];
        exact ⟨h, by simpa using hk⟩)
  intro pre d post he s ⟨hs, hks⟩
  unfold allocate_declaration
  cases hi : Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name d)
  · simp only [Bool.false_eq_true, ite_false]
    refine ⟨allocBind s (dc_name d) (DTYPE_Base DTYPE_Pointer), (), TopRet.seq (TopRet.alloca _ 1 none s rfl) (TopRet.gwrite _ _ _), ?_⟩
    have e : declTab (pre ++ [d]) = declTab pre ++ [(dc_name d, DTYPE_Base DTYPE_Pointer)] := by
      simp [declTab, List.filter_append, hi]
    rw [e, ← List.append_assoc]
    have hx : dc_name d ∉ (L ++ declTab pre).map Prod.fst := by
      intro hm
      have e2 : declTab ds = declTab pre ++ (dc_name d, DTYPE_Base DTYPE_Pointer) :: declTab post := by
        rw [← he]; simp [declTab, List.filter_append, hi]
      rw [e2] at hnd
      simp only [List.map_append, List.map_cons] at hnd hm
      rw [← List.append_assoc] at hnd
      exact not_mem_of_nodup_mid hnd hm
    refine ⟨hs.allocBind _ _ hx, ?_⟩
    have := keysBelow_allocBind (by omega) hks (dc_name d) (DTYPE_Base DTYPE_Pointer)
    have hc := slotCost_eq
    unfold slotCost at hc
    simp only [List.length_append, List.length_singleton]
    intro z b hz; have := this z b hz; push_cast at this ⊢; omega
  · simp only [ite_true]
    refine ⟨s, (), TopRet.ret () s, ?_⟩
    have e : declTab (pre ++ [d]) = declTab pre := by simp [declTab, List.filter_append, hi]
    rw [e]; exact ⟨hs, hks⟩

/-- **`allocate_globals`** keeps the keys below `B + Σ gcost`, and binds each global at an address
`a` with `0 < a` and `a + store size ≤ B + Σ gcost` (`globals_alloc_run`'s invariant, plus the
bound; the keys bound is exported for `EntryPinF4`). -/
theorem globals_low (gs : List (global dtyp)) (L : List (raw_id × dtyp)) (s : FusedS) (h : AInv L s)
    (hal : ∀ g ∈ gs, g.g_alias = false) (hv : ∀ g ∈ gs, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false)
    (hnd : (L.map Prod.fst ++ gs.map (·.g_ident)).Nodup)
    (B : Nat) (hB : 1 ≤ B) (hk : KeysBelow (memV s.1) B) :
    ∃ s', TopRet (allocate_globals gs) s s' () ∧ AInv (L ++ globTab gs) s' ∧
      KeysBelow (memV s'.1) (B + (gs.map gcost).sum) ∧ ∀ g ∈ gs, ∀ a aid, Maps.lookup g.g_ident s'.2.2 = some (vptr (a, some [aid])) →
        0 < a.toInt ∧ a.toInt + MainEntryF4.SS g.g_typ ≤ B + (gs.map gcost).sum := by
  unfold allocate_globals
  obtain ⟨s', hr, hA, hk', hl⟩ := TopRet.loop_pre allocate_global gs
    (fun pre s => AInv (L ++ globTab pre) s ∧ KeysBelow (memV s.1) (B + (pre.map gcost).sum) ∧
      ∀ g ∈ pre, ∀ a aid, Maps.lookup g.g_ident s.2.2 = some (vptr (a, some [aid])) →
        0 < a.toInt ∧ a.toInt + MainEntryF4.SS g.g_typ ≤ B + (pre.map gcost).sum) (by
      intro pre g post he s ⟨hs, hks, hlk⟩
      have hg : g ∈ gs := by rw [← he]; simp
      refine ⟨allocBind s g.g_ident g.g_typ, (), (allocate_global_step g s hs.1 (hal g hg) (hv g hg)).1, ?_⟩
      have e : globTab (pre ++ [g]) = globTab pre ++ [(g.g_ident, g.g_typ)] := by simp [globTab]
      rw [e, ← List.append_assoc]
      have hx : g.g_ident ∉ (L ++ globTab pre).map Prod.fst := by
        intro hm
        rw [← he] at hnd
        simp only [globTab, List.map_append, List.map_cons, List.map_map, Function.comp_def] at hnd hm
        rw [← List.append_assoc] at hnd
        exact not_mem_of_nodup_mid hnd hm
      have hsum : ((pre ++ [g]).map gcost).sum = (pre.map gcost).sum + gcost g := by simp
      rw [hsum]
      have hn := nextKey_le (by omega) hks (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment g.g_typ).preferred_alignment
      have hgc : gcost g = (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment g.g_typ).preferred_alignment.toNat +
          MainEntryF4.SS g.g_typ := rfl
      refine ⟨hs.allocBind _ _ hx, ?_, ?_⟩
      · have := keysBelow_allocBind (by omega) hks g.g_ident g.g_typ
        intro z b hz; have := this z b hz; push_cast at this ⊢; omega
      · intro g' hg' a aid hl
        rcases List.mem_append.1 hg' with hg' | hg'
        · have hne : g.g_ident ≠ g'.g_ident := by
            intro hq; apply hx; rw [hq]
            simp only [List.map_append, List.mem_append, globTab, List.map_map, Function.comp_def, List.mem_map]
            exact .inr ⟨g', hg', rfl⟩
          rw [lookup_allocBind_ne _ _ hne] at hl
          have := hlk g' hg' a aid hl
          omega
        · rw [List.mem_singleton] at hg'; subst hg'
          rw [lookup_allocBind_self] at hl
          have hp := congrArg Prod.fst (vptr_inj hl)
          simp only at hp; subst hp
          simp only [bindAddr, memV] at hn ⊢; omega)
    s
    (by simp only [globTab, List.map_nil, List.append_nil, List.sum_nil, Nat.add_zero]
        exact ⟨h, hk, by simp⟩)
  exact ⟨s', hr, hA, hk', hl⟩

/-! ## `build_main_args`' keys -/

theorem a4_keys : KeysBelow (memV MemInvVOnlyExamples.a4) 21 := by
  have hall : (Vellvm.Utils.IntMaps.IM.elements (memV MemInvVOnlyExamples.a4)).all
      (fun x => decide (0 < x.1.toInt ∧ x.1.toInt < 21)) = true := by decide +kernel
  intro z b hz
  have := List.all_eq_true.1 hall _ (IM_mem_elements hz)
  simpa using this

/-! ## The result -/

/-- **`GlobalsLow` from the module-size bound**: on an F4 module whose `lowBound` is below `2^62`,
every `VPre` state has each global at an address `a` with `a + 2·store size < 2^63`. -/
theorem globalsLow_of_small {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0)
    (hs : globalsSmall q = true) : GlobalsLow q s0.2.2 := by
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
  obtain ⟨sG, rG, hG, -, lG⟩ := globals_low q.m_globals _ sD hD hal hv (by simpa using hnd2) _ (by omega) kD
  obtain ⟨s3, r3, -, e3, -⟩ := globals_init_run q.m_globals _ sG hG (by simp) hal
    (hnd2.sublist (List.sublist_append_right _ _)) GInitF4.iniOf (GInitF4.ginit_iniOf hM.globals hM.ok)
  have hr : TopRet (build_global_environment q) s1 s3 () := by
    unfold build_global_environment
    rw [hba]
    have r0 : TopRet (allocate_block_addresses (List.nodup block_address_eq_dec [])) sD sD () := by
      unfold allocate_block_addresses; simp only [List.nodup, Vellvm.Utils.ListUtil.loop_monad]
      exact TopRet.ret () sD
    exact TopRet.seq rD (TopRet.seq r0 (TopRet.seq rG r3))
  obtain ⟨rfl, -⟩ := TopRet_det hr h2
  intro g hg b aid hl
  rw [e3] at hl
  obtain ⟨hpos, hle⟩ := lG g hg b aid hl
  have hlt : lowBound q < 2 ^ 62 := of_decide_eq_true hs
  unfold lowBound at hlt
  omega

/-- **`memInv_init_F4_main0` with the decidable bound** in place of `GlobalsLow`. -/
theorem memInv_init_F4_main0' {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0)
    (hs : globalsSmall q = true) (o : Orc) (sL : St)
    (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret [] (.ok (), sL)) :
    ∃ μ0, MemInv μ0 s0.1 sL.mem ∧ SizeBound μ0 sL.mem ∧ NoCopy sL.mem ∧
      PtrFragCanon μ0 s0.1 sL.mem ∧ VAddrBound μ0 s0.1 sL.mem ∧ NoStack sL.mem ∧
      PadG μ0 sL.mem ∧ GlobalsRel μ0 q s0.2.2 sL :=
  memInv_init_F4_main0 hM hba hV (globalsLow_of_small hM hba hV hs) o sL hrun

/-- **`memInv_init_F4_argc` with the decidable bound** in place of `GlobalsLow`. -/
theorem memInv_init_F4_argc' {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0)
    (hs : globalsSmall q = true)
    (f : FnId) (file : String) (hfile : file = "todo") (o : Orc) (pl : Ptr) (sL : St)
    (hrun : (Sim.L.mainSetupL m f file : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) :
    ∃ μ0, MemInv μ0 s0.1 sL.mem ∧ SizeBound μ0 sL.mem ∧ NoCopy sL.mem ∧
      PtrRel μ0.ι (Z.ofInt 8, some [N.ofNat 1]) (.val pl) ∧
      PtrFragCanon μ0 s0.1 sL.mem ∧ VAddrBound μ0 s0.1 sL.mem ∧ NoStack sL.mem ∧
      PadG μ0 sL.mem ∧ GlobalsRel μ0 q s0.2.2 sL :=
  memInv_init_F4_argc hM hba hV (globalsLow_of_small hM hba hV hs) f file hfile o pl sL hrun

end Equiv.Ops.MemInvInitF4
