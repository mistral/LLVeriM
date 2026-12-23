import Equiv.Whole.F6
import Equiv.Whole.GlueF4
import Equiv.Whole.UBFreeF4AidFreshEntry
import Equiv.Ops.MemInvInitF4Align
import Equiv.Ops.MemInvInitF4V
import Equiv.Whole.EntryF6VEntry

/-!
# A generic `¬ BadPlaceInit`

`AddrAdmissible`'s initialisation arm (`BadPlaceInit`) has been proved program by
program (`notBadPlaceInit_so`, `_cs`, `_cg`, `_g7`, `_g8`, `_r1`, `_inw_pin`, `_wr_pin`, `_a8`, …), each
time with the same argument. This file proves it once:

* `notBadPlaceInit_of_tab`: from Vellvm's slot table at the entry (`Tab`), its keys below a bound
  `B < argvLow`, every global bound below `B`, the intrinsic declarations unbound, and the
  per-global premise `GlobalsSized` (LLVM2Lean's alloc size is Vellvm's store size, and LLVM2Lean's
  global alignment divides Vellvm's preferred alignment). It is vacuous when there is no global.
* `notBadPlaceInit_gen`: the same at a pinned entry state (`GlueF4.PinF4`) of a `ModF4` module whose
  definitions are not intrinsics and which defines `@main`, with `B = lowBound q`;
  `notBadPlaceInit_tpl` is it in `runHypF6_of_tpl`'s `hInit` shape.
* `notBadPlaceInit_gen6`: the same at an F6 entry (`GlobInitPtr6`, pointer globals allowed).

`NotBadPlaceInitGenExamples` (8 existing copies re-derived; D-0026-b's `i24` global as the
mutation).

Standard axioms only. No `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.NotBadPlaceInitGen
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6
open Equiv.Ops.MainEntryF4 (Tab declTab globTab SS)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-- **The per-global premise**: for every global with an LLVM2Lean type, LLVM2Lean's alloc size is
Vellvm's store size, and LLVM2Lean's alignment (`globalAlignL`) divides Vellvm's (`declAlign t []`,
the preferred alignment). Vacuous when the module has no global. -/
def GlobalsSized (q : mcfg dtyp) : Prop :=
  ∀ g ∈ q.m_globals, ∀ tl, Equiv.Bridge.toTy? g.g_typ = some tl →
    tl.allocSize = SS g.g_typ ∧ globalAlignL g tl ∣ (declAlign g.g_typ []).toNat

theorem globalsSized_nil {q : mcfg dtyp} (h : q.m_globals = []) : GlobalsSized q := by
  intro g hg; rw [h] at hg; cases hg

/-- `ptrOf` of a one-provenance pointer. -/
theorem ptrOf_vptr {a c : Z} {aid aid' : N}
    (h : ptrOf (Equiv.Ops.vptr (a, some [aid])) = some (c, aid')) : c = a ∧ aid' = aid := by
  simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq,
    Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- `Tab`'s first clause at a known binding: positive, aligned, owning its store size. -/
theorem tab_at {s : FusedS} {L : List (raw_id × dtyp)} (hT : Tab s L) {x : raw_id} {t : dtyp}
    (hm : (x, t) ∈ L) {a : Z} {i : N} (hl : Maps.lookup x s.2.2 = some (Equiv.Ops.vptr (a, some [i]))) :
    0 < a.toInt ∧ Equiv.Ops.MainEntryF4.Aligned a t ∧ Equiv.Ops.MainEntryF4.Owns s.1 a i (SS t) := by
  obtain ⟨a', i', hl', hpos, hal, -, how⟩ := hT.1 _ hm
  rw [hl] at hl'
  cases hl'
  exact ⟨hpos, hal, how⟩

/-- **Two table entries with distinct names own disjoint ranges** (`Tab`'s distinct aids). -/
theorem tab_disjoint {s : FusedS} {L : List (raw_id × dtyp)} (hT : Tab s L) {x1 x2 : raw_id}
    {t1 t2 : dtyp} (h1 : (x1, t1) ∈ L) (h2 : (x2, t2) ∈ L) (hne : x1 ≠ x2) {a1 a2 : Z} {i1 i2 : N}
    (l1 : Maps.lookup x1 s.2.2 = some (Equiv.Ops.vptr (a1, some [i1])))
    (l2 : Maps.lookup x2 s.2.2 = some (Equiv.Ops.vptr (a2, some [i2]))) :
    LLVM2Lean.IR.Layout.Disjoint a2.toInt.toNat (SS t2) ⟨a1.toInt.toNat, SS t1⟩ := by
  obtain ⟨p1, -, o1⟩ := tab_at hT h1 l1
  obtain ⟨p2, -, o2⟩ := tab_at hT h2 l2
  unfold LLVM2Lean.IR.Layout.Disjoint LLVM2Lean.IR.Layout.Range.stop
  simp only
  apply Classical.byContradiction; intro hc
  have hz1 : (max a1.toInt a2.toInt - a1.toInt).toNat < SS t1 := by omega
  have hz2 : (max a1.toInt a2.toInt - a2.toInt).toNat < SS t2 := by omega
  obtain ⟨m1, e1⟩ := o1 _ hz1
  obtain ⟨m2, e2⟩ := o2 _ hz2
  have q1 : a1.toInt + ((max a1.toInt a2.toInt - a1.toInt).toNat : Int) = max a1.toInt a2.toInt := by omega
  have q2 : a2.toInt + ((max a1.toInt a2.toInt - a2.toInt).toNat : Int) = max a1.toInt a2.toInt := by omega
  rw [q1] at e1; rw [q2] at e2
  rw [e1] at e2
  simp only [Option.some.injEq, Prod.mk.injEq] at e2
  obtain ⟨-, rfl⟩ := e2
  exact hne (hT.2.2.1 _ h1 _ h2 a1 a2 i1 l1 l2)

set_option maxHeartbeats 800000 in
/-- **`¬ BadPlaceInit` from the entry's slot table.** The premises are on Vellvm's entry state `s0`
alone:
* `hT`: `build_global_environment`'s slot table (`Tab`, `tab_of_vpre`).
* `hK`, `hB`: Vellvm's keys are below `B < argvLow` (`keysBelow_of_vpre`, `B = lowBound q`).
* `hG`: every global's block ends at or below `B` (`genv_of_vpre`).
* `hU`: the intrinsic declarations are unbound (`interpreter_main_entry_F4_pre`).
* `hni`: no definition is an intrinsic.
* `hnd`: the names are distinct (`ModF4.nodup`).
* `hS`: `GlobalsSized`. -/
theorem notBadPlaceInit_of_tab {q : mcfg dtyp} {s0 : FusedS} {B : Nat}
    (hT : Tab s0 (declTab (q.m_declarations ++ q.m_definitions.map df_prototype) ++ globTab q.m_globals))
    (hK : Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV s0.1) B) (hB : B < argvLow)
    (hG : ∀ g ∈ q.m_globals, ∃ a aid, Maps.lookup g.g_ident s0.2.2 = some (Equiv.Ops.vptr (a, some [aid])) ∧
      0 < a.toInt ∧ a.toInt + SS g.g_typ ≤ B)
    (hU : ∀ d ∈ q.m_declarations, Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name d) = true →
      Maps.lookup (dc_name d) s0.2.2 = none)
    (hni : ∀ d ∈ q.m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false)
    (hnd : ((q.m_declarations ++ q.m_definitions.map df_prototype).map dc_name ++
      q.m_globals.map (·.g_ident)).Nodup)
    (hS : GlobalsSized q) : ¬ BadPlaceInit q s0 := by
  have htop : LLVM2Lean.IR.Mem.layout.top = 2 ^ 47 := by decide
  have hav : argvLow = 2 ^ 46 := rfl
  rintro (⟨pre, g, post, tl, gv, c, aid, hgs, htl, hl, hp, hbad⟩ | ⟨f, fv, c, aid, hf, hl, hp, hbad⟩)
  · -- a global `g`
    have hg : g ∈ q.m_globals := by rw [hgs]; simp
    obtain ⟨a, i, hla, hpos, hle⟩ := hG g hg
    rw [hla] at hl; cases hl
    obtain ⟨hca, -⟩ := ptrOf_vptr hp
    subst c
    obtain ⟨hsz, hdvd⟩ := hS g hg tl htl
    have hmg : (g.g_ident, g.g_typ) ∈ declTab (q.m_declarations ++ q.m_definitions.map df_prototype) ++
        globTab q.m_globals := List.mem_append_right _ (List.mem_map_of_mem hg)
    obtain ⟨-, hal, -⟩ := tab_at hT hmg hla
    have hd := Equiv.Ops.MemInvInitF4.dvd_of_aligned hpos hal
    rw [hsz] at hbad
    rcases hbad with h | h | h
    · exact h rfl
    · rw [hav] at h hB; omega
    · apply h
      refine ⟨⟨by omega, ?_, by rw [htop]; rw [hav] at hB; omega⟩, ?_⟩
      · have h2 : (globalAlignL g tl : Int) ∣ a.toInt :=
          Int.dvd_trans (Int.natCast_dvd_natCast.mpr hdvd) hd
        have h3 : ((a.toInt.toNat : Nat) : Int) = a.toInt := Int.toNat_of_nonneg (by omega)
        rw [← h3] at h2
        exact Nat.mod_eq_zero_of_dvd (Int.natCast_dvd_natCast.mp h2)
      · intro r hr
        obtain ⟨h0, h0m, hr⟩ := List.mem_filterMap.1 hr
        have h0g : h0 ∈ q.m_globals := by rw [hgs]; exact List.mem_append_left _ h0m
        obtain ⟨a0, i0, hl0, -, -⟩ := hG h0 h0g
        simp only [Option.bind_eq_bind, hl0, Option.bind_some] at hr
        cases ht0 : Equiv.Bridge.toTy? h0.g_typ with
        | none => rw [ht0] at hr; cases hr
        | some th =>
          rw [ht0] at hr
          simp only [Option.bind_some, ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some,
            Option.pure_def, Option.some.injEq] at hr
          subst hr
          rw [(hS h0 h0g th ht0).1]
          have hne : h0.g_ident ≠ g.g_ident := by
            have hn2 := (List.nodup_append.1 hnd).2.1
            rw [hgs, List.map_append, List.map_cons] at hn2
            exact (List.nodup_append.1 hn2).2.2 _ (List.mem_map_of_mem h0m) _ (List.mem_cons_self ..)
          exact tab_disjoint hT (List.mem_append_right _ (List.mem_map_of_mem h0g)) hmg hne hl0 hla
  · -- a function or declaration address
    have hm : (f, DTYPE_Base DTYPE_Pointer) ∈
        declTab (q.m_declarations ++ q.m_definitions.map df_prototype) ++ globTab q.m_globals := by
      apply List.mem_append_left
      rcases hf with hf | hf
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hf
        exact Equiv.Ops.MainEntryF4.mem_declTab (List.mem_append_right _ (List.mem_map_of_mem hd)) (hni d hd)
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hf
        cases hi : Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name d) with
        | true => rw [hU d hd hi] at hl; cases hl
        | false => exact Equiv.Ops.MainEntryF4.mem_declTab (List.mem_append_left _ hd) hi
    obtain ⟨c', aid', hl', hpos, -, -, how⟩ := hT.1 _ hm
    rw [hl'] at hl; cases hl
    obtain ⟨hca, -⟩ := ptrOf_vptr hp
    subst c
    obtain ⟨mb, hmb⟩ := how 0 (by
      show 0 < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (DTYPE_Base DTYPE_Pointer)).toNat
      decide +kernel)
    have hlt := (hK _ _ hmb).2
    simp only [Int.cast_ofNat_Int, Int.add_zero, Z.toInt_ofInt] at hlt
    rcases hbad with h | h
    · rw [hav] at h hB; omega
    · exact h ⟨by omega, Nat.mod_one _, by rw [htop]; rw [hav] at hB; omega⟩

/-- **The generic `¬ BadPlaceInit` at a pinned entry.** For a `ModF4` module without block
addresses whose definitions are not intrinsics, which defines `@main`, whose `lowBound` is below
`argvLow`, and whose globals are `GlobalsSized` (vacuous without globals): every entry state pinned
by `GlueF4.PinF4` satisfies `¬ BadPlaceInit`. -/
theorem notBadPlaceInit_gen {q : mcfg dtyp} {m : LLVM2Lean.IR.Module}
    (hM : Equiv.Ops.MemInvInitF4.ModF4 q m) (hba : mcfg_block_addresses q = [])
    (hni : ∀ d ∈ q.m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false)
    (prog : ll_toplevel_entities) (df : definition dtyp (cfg dtyp))
    (hq : Vellvm.Syntax.TypToDtyp.convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS prog)) = q)
    (hmain : df ∈ q.m_definitions) (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    (hlb : Equiv.Ops.MemInvInitF4.lowBound q < argvLow) (hS : GlobalsSized q)
    (F : FTab) (s0 : FusedS) (a : List (dtyp × dvalue)) (hP : GlueF4.PinF4 q F s0 a) :
    ¬ BadPlaceInit q s0 := by
  have hal : ∀ g ∈ q.m_globals, g.g_alias = false := fun g hg => by
    obtain ⟨gl, -, hr⟩ := Equiv.Ops.MemInvInitF4.forall2_exists_right hM.globals hg
    exact hr.2.2.2.1
  have hv : ∀ g ∈ q.m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false :=
    fun g hg => Equiv.Ops.MemInvInitF4.dtyp_eqb_void_of_ok (hM.ok g hg)
  obtain ⟨-, -, s1, -, -, -, -, -, hV, -, -, -, hU, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre prog q df hq hba hM.nodup hni hal hv
      Equiv.Ops.GInitF4.iniOf (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok) hmain hn
  obtain rfl := GlueF4.vpre_det hV hP.1
  exact notBadPlaceInit_of_tab (UBFreeF4AidFresh.tab_of_vpre hM hba hV)
    (Equiv.Ops.MemInvInitF4.keysBelow_of_vpre hM hba hV) hlb
    (Equiv.Ops.MemInvInitF4.genv_of_vpre hM hba hV) hU hni hM.nodup hS

/-- **`notBadPlaceInit_gen` in the `hInit` shape** of `RunHypTplF6.runHypF6_of_tpl` and
`RunHypTplF6AA.runHypF6X_AA_of_tpl`. -/
theorem notBadPlaceInit_tpl {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module}
    (hM : Equiv.Ops.MemInvInitF4.ModF4 (lower p) m) (hba : mcfg_block_addresses (lower p) = [])
    (hni : ∀ d ∈ (lower p).m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false)
    (prog : ll_toplevel_entities) (df : definition dtyp (cfg dtyp))
    (hq : Vellvm.Syntax.TypToDtyp.convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS prog)) = lower p)
    (hmain : df ∈ (lower p).m_definitions) (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    (hlb : Equiv.Ops.MemInvInitF4.lowBound (lower p) < argvLow) (hS : GlobalsSized (lower p)) :
    ∀ (F : FTab) (fv : dvalue) (a : List (dtyp × dvalue)) (s0 : FusedS) (x0 : RunHypF3.VPos),
      Equiv.Sim.VInstr.TauTo (Equiv.Whole.runV p)
        (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv a) s0) mainK) →
      VMainEntry (lower p) F fv a s0 x0 → GlueF4.PinF4 (lower p) F s0 a →
      ¬ BadPlaceInit (lower p) s0 :=
  fun F _ a s0 _ _ _ hP => notBadPlaceInit_gen hM hba hni prog df hq hmain hn hlb hS F s0 a hP

/-- **The generic `¬ BadPlaceInit` at a pinned F6 entry** (pointer globals allowed): as
`notBadPlaceInit_gen`, with `ModF4` replaced by F6's entry premises (`GlobInitPtr6`,
`EntryF6VEntry.interpreter_main_entry_runs6`, `EntryF6VEntryPin.entryPin4_F6`/`genvPin_F6`). -/
theorem notBadPlaceInit_gen6 {q : mcfg dtyp}
    (hnd : ((q.m_declarations ++ q.m_definitions.map df_prototype).map dc_name ++
      q.m_globals.map (·.g_ident)).Nodup)
    (hal : ∀ g ∈ q.m_globals, g.g_alias = false)
    (hv : ∀ g ∈ q.m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false)
    (hgi : Equiv.Whole.EntryF6Defs.GlobInitPtr6 q) (hba : mcfg_block_addresses q = [])
    (hni : ∀ d ∈ q.m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false)
    (prog : ll_toplevel_entities) (df : definition dtyp (cfg dtyp))
    (hq : Vellvm.Syntax.TypToDtyp.convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS prog)) = q)
    (hmain : df ∈ q.m_definitions) (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    (hlb : Equiv.Ops.MemInvInitF4.lowBound q < argvLow) (hS : GlobalsSized q)
    (F : FTab) (s0 : FusedS) (a : List (dtyp × dvalue)) (hP : GlueF4.PinF4 q F s0 a) :
    ¬ BadPlaceInit q s0 := by
  obtain ⟨-, -, a1, s1, -, -, -, -, -, -, -, -, -, hU, -, -, hA, s1', ra, rb⟩ :=
    Equiv.Whole.EntryF6VEntry.interpreter_main_entry_runs6 prog q df hq hba hnd hni hal hv hgi hmain hn
  have hV : Equiv.Ops.MemInvInitF4.VPre q s1 := ⟨s1', a1, ra, rb⟩
  obtain rfl := GlueF4.vpre_det hV hP.1
  exact notBadPlaceInit_of_tab hA.2.2
    (Equiv.Whole.EntryF6VEntryPin.entryPin4_F6 hnd hal hv hgi hba hV).1.choose_spec.keys hlb
    (Equiv.Whole.EntryF6VEntryPin.genvPin_F6 hnd hal hv hgi hba hV) hU hni hnd hS

end Equiv.Whole.NotBadPlaceInitGen
