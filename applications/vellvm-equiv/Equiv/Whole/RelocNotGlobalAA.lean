import Equiv.Whole.RelocFreshEntryAA
import Equiv.Whole.F6OracleGenv

/-!
# no relocated id is a global's

`AARelocObsLogged.RNotGlobal q R x := ∀ aid, R aid → GlueF4.globalLogE q x aid = none`
is the premise `hNG : ∀ x, Reach6 p F x → RNotGlobal (lower p) R x`. Here it is discharged at
the glue's set `R := relocR p (F0 p)`, at `F := F0 p` (`relocR_notGlobal_F0`), and per table at any
entry's table (`relocR_notGlobal`). The conclusions are `RNotGlobal`'s body, unfolded, so they are
`RNotGlobal` by `Iff.rfl`/definitional unfolding.

**Proof.**
* **Entry globals are below the entry counter** (`genvAidLe_of_vpre`): every pointer bound in
  Vellvm's entry global environment (`VPre`) has an allocation id at most `s0`'s counter. The
  invariant `GenvAidLe` holds after `build_main_args` (empty environment, `main_args_a4`). Each
  `allocate_declarations`/`allocate_globals` step is one binding `alloca` (`allocBind`), which binds
  `next_provenance` and raises the counter by one (`allocBind_prov`), so the old ids stay below it.
  The steps are pinned by `TopRet_det` along any returning run (`F6OracleGenv.loop_inv`), as in
  `F6OracleGenv.genvNeOne_of_vpre`. `initialize_globals` keeps the environment
  (`initialize_globals_genv`) and keeps or raises the counter (`topRet_prov_le`, from
  `ProvMonoF6.prov_le_interp_state`).
* **The environment is constant along the run** (`vsteps6_genv`): `VStep6` keeps `.st.2.2`, and
  `@main`'s entry position has `s0`'s environment (`callStV`).
* **Relocated ids are above it**: `relocR_gt_s0`. So a global's id at `x` is at most `s0`'s
  counter and is not in `relocR`.

Rule 6 is in `RelocNotGlobalAAExamples`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.InterpretationStack Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel
open Equiv.Whole.RunHypF3 (VPos FTab)
open Equiv.Whole.F6 (Reach6 Entry6 VSteps6 VStep6)
open Equiv.Ops.MainEntryF4 (TopRet EntryInv EntryInv.allocStack EntryInv.gwrite allocate_global_step
  allocBind allocBind_prov TopRet.ret TopRet.seq TopRet.alloca TopRet.gwrite)
open Equiv.Ops.MemInvInitF4 (VPre TopRet_det main_args_a4 lookup_allocBind_self lookup_allocBind_ne)
open Equiv.Whole.F6OracleGenv (loop_inv entry_hyps6 initialize_globals_genv)
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Handlers.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.RelocTestAA

/-! ## Entry globals are below the entry counter -/

/-- **Every pointer bound in the global environment has an id at most the counter.** -/
def GenvAidLe (s : FusedS) : Prop :=
  ∀ k v c aid, Maps.lookup k s.2.2 = some v → Equiv.Whole.RunHypF3.ptrOf v = some (c, aid) →
    aid.toNat ≤ s.1.state_provenance.toNat

/-- One binding `alloca` keeps `GenvAidLe`: the new id is the new counter. -/
theorem genvAidLe_allocBind {s : FusedS} (h : GenvAidLe s) (x : raw_id) (dt : dtyp) :
    GenvAidLe (allocBind s x dt) := by
  intro k v c aid hl hp
  rw [allocBind_prov]
  by_cases hk : x = k
  · subst hk
    rw [lookup_allocBind_self] at hl
    cases hl
    simp only [Equiv.Whole.RunHypF3.ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    exact Nat.le_of_eq (Equiv.Bridge.Num.N_succ_toNat _)
  · rw [lookup_allocBind_ne _ _ hk] at hl
    have := h k v c aid hl hp
    omega

/-- `EntryInv ∧ GenvAidLe`, carried through the allocation loops. -/
def InvA (s : FusedS) : Prop := EntryInv s ∧ GenvAidLe s

theorem invA_allocBind {s : FusedS} (h : InvA s) (x : raw_id) (dt : dtyp) : InvA (allocBind s x dt) :=
  ⟨EntryInv.gwrite (EntryInv.allocStack h.1 _ _ _ _ rfl) _ _, genvAidLe_allocBind h.2 x dt⟩

/-- **`allocate_declarations` keeps `InvA`** along any returning run. -/
theorem decls_invA (ds : List (declaration dtyp)) (s s' : FusedS) (hs : InvA s)
    (h : TopRet (allocate_declarations ds) s s' ()) : InvA s' := by
  unfold allocate_declarations at h
  refine loop_inv allocate_declaration InvA (fun _ => True) ?_ ds (fun _ _ => trivial) s s' hs h
  intro d _ s s' b hs h
  unfold allocate_declaration at h
  cases hi : Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name d)
  · simp only [hi, Bool.false_eq_true, ite_false] at h
    have hr : TopRet (do let v ← alloca (DTYPE_Base DTYPE_Pointer) 1 none; gwrite (dc_name d) v :
        MCFGtop Unit) s (allocBind s (dc_name d) (DTYPE_Base DTYPE_Pointer)) () :=
      TopRet.seq (TopRet.alloca _ 1 none s rfl) (TopRet.gwrite _ _ _)
    obtain ⟨rfl, -⟩ := TopRet_det h hr
    exact invA_allocBind hs _ _
  · simp only [hi, ite_true] at h
    obtain ⟨rfl, -⟩ := TopRet_det h (TopRet.ret () s)
    exact hs

/-- **`allocate_globals` keeps `InvA`** along any returning run (non-alias, non-void globals). -/
theorem globals_invA (gs : List (global dtyp)) (hal : ∀ g ∈ gs, g.g_alias = false)
    (hv : ∀ g ∈ gs, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false)
    (s s' : FusedS) (hs : InvA s) (h : TopRet (allocate_globals gs) s s' ()) : InvA s' := by
  unfold allocate_globals at h
  refine loop_inv allocate_global InvA (fun g => g.g_alias = false ∧
    dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false) ?_ gs (fun g hg => ⟨hal g hg, hv g hg⟩)
    s s' hs h
  intro g ⟨ha, hvg⟩ s s' b hs h
  have hr : TopRet (allocate_global g) s (allocBind s g.g_ident g.g_typ) () :=
    (allocate_global_step g s hs.1 ha hvg).1
  obtain ⟨rfl, -⟩ := TopRet_det h hr
  exact invA_allocBind hs _ _

/-- **A returning top-level run keeps or raises the counter.** -/
theorem topRet_prov_le {X : Type} {t : MCFGtop X} {s s' : FusedS} {x : X} (h : TopRet t s s' x) :
    s.1.state_provenance.toNat ≤ s'.1.state_provenance.toNat := by
  obtain ⟨n, hn⟩ := Equiv.Whole.PrefixLockLibBodyTail.OutToN.of_OutTo
    (Equiv.Whole.GlueF4.OutTo.of_TauTo h)
  exact Equiv.Whole.ProvMonoF6.prov_le_interp_state n _ s s' x _ hn

/-- **Vellvm's entry globals have ids at most the entry counter** on `InF6`. -/
theorem genvAidLe_of_vpre {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p) {s0 : FusedS}
    (hV : VPre (Equiv.Corr.lower p) s0) : GenvAidLe s0 := by
  obtain ⟨hal, hv⟩ := entry_hyps6 hp
  obtain ⟨s1, a, h1, h2⟩ := hV
  obtain ⟨s1', a', h1', hA, -⟩ := main_args_a4
  obtain ⟨rfl, -⟩ := TopRet_det h1 h1'
  have hI : InvA s1 := by
    refine ⟨hA.1, ?_⟩
    intro k v c aid hl
    rw [hA.2.2.2.1 k (by simp)] at hl
    cases hl
  have hba := Equiv.Whole.BaFX.mcfg_ba_FX (k := 6) (fr := false) hp
  unfold build_global_environment at h2
  rw [hba] at h2
  obtain ⟨sD, _, hD, h2⟩ := Equiv.Whole.F6OracleGenv.TopRet.bind_inv h2
  obtain ⟨sB, _, hB, h2⟩ := Equiv.Whole.F6OracleGenv.TopRet.bind_inv h2
  obtain ⟨sG, _, hG, h3⟩ := Equiv.Whole.F6OracleGenv.TopRet.bind_inv h2
  have iD := decls_invA _ s1 sD hI hD
  have r0 : TopRet (allocate_block_addresses (List.nodup block_address_eq_dec [])) sD sD () := by
    unfold allocate_block_addresses; simp only [List.nodup, Vellvm.Utils.ListUtil.loop_monad]
    exact TopRet.ret () sD
  obtain ⟨rfl, -⟩ := TopRet_det hB r0
  have iG := globals_invA _ hal hv sB sG iD hG
  have e3 := initialize_globals_genv _ hal h3
  have hle := topRet_prov_le h3
  intro k v c aid hl hp
  rw [e3] at hl
  have := iG.2 k v c aid hl hp
  omega

/-! ## The environment along the run -/

/-- **`VSteps6` keeps the global environment.** -/
theorem vsteps6_genv {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : VSteps6 q F x y) :
    y.st.2.2 = x.st.2.2 := by
  induction h with
  | refl => rfl
  | step hs _ ih => exact ih.trans hs.2

/-- **At a reached position, the global environment is the entry's.** -/
theorem reach6_genv {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p)
    {e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos} (he : Entry6 p e) {x : VPos}
    (hx : Reach6 p e.1 x) : x.st.2.2 = e.2.2.2.1.2.2 := by
  rw [vsteps6_genv (reach6_from_entry hp he hx)]
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, -, -, -, -, -, -, -, he0⟩ := he.2.1
  rw [he0]
  rfl

/-! ## `RNotGlobal` at `relocR` -/

/-- **A global's id at a reached position is at most the entry counter.** -/
theorem globalLogE_some_le {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p)
    {e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos} (he : Entry6 p e) {x : VPos}
    (hx : Reach6 p e.1 x) {aid : N}
    (h : Equiv.Whole.GlueF4.globalLogE (Equiv.Corr.lower p) x aid ≠ none) :
    aid.toNat ≤ e.2.2.2.1.1.state_provenance.toNat := by
  have hG := genvAidLe_of_vpre hp he.2.2.2.2.2.1
  have hg := reach6_genv hp he hx
  unfold Equiv.Whole.GlueF4.globalLogE at h
  obtain ⟨le, hle⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨g, -, hsome⟩ := List.exists_of_findSome?_eq_some hle
  split at hsome
  · rename_i gv hl
    split at hsome
    · rename_i addr aid' hpo
      split at hsome
      · rename_i heq
        subst heq
        have hl' : Maps.lookup g.g_ident e.2.2.2.1.2.2 = some gv := by
          rw [← hg]; exact hl
        exact hG _ _ _ _ hl' hpo
      · cases hsome
    · cases hsome
  · cases hsome

/-- **`RNotGlobal` per table** (`AARelocObsLogged.RNotGlobal (lower p) (relocR p e.1) x`,
unfolded): at any entry `e` of `p` and any reached position of its table, no id of `relocR p e.1` is a
global's. -/
theorem relocR_notGlobal {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p)
    {e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos} (he : Entry6 p e) {x : VPos}
    (hx : Reach6 p e.1 x) :
    ∀ aid, relocR p e.1 aid → Equiv.Whole.GlueF4.globalLogE (Equiv.Corr.lower p) x aid = none := by
  intro aid h
  cases hz : Equiv.Whole.GlueF4.globalLogE (Equiv.Corr.lower p) x aid with
  | none => rfl
  | some l =>
  exfalso
  have h1 := globalLogE_some_le hp he hx (by rw [hz]; exact Option.some_ne_none l)
  have h2 := relocR_gt_s0 hp he h
  omega

/-- **`RNotGlobal` at the glue's set** (`hNG` at `R := relocR p (F0 p)`, `F := F0 p`):
at every reached position of `F0 p`, no id of `relocR p (F0 p)` is a global's. -/
theorem relocR_notGlobal_F0 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p) :
    ∀ x, Reach6 p (F0 p) x →
      ∀ aid, relocR p (F0 p) aid → Equiv.Whole.GlueF4.globalLogE (Equiv.Corr.lower p) x aid = none := by
  intro x hx
  obtain ⟨fv, a, s0, x0, ht, hm, hs, hpe, hgp, ha, hpin⟩ := hx
  have he : Entry6 p (F0 p, fv, a, s0, x0) := ⟨ht, hm, hpe, hgp, ha, hpin⟩
  exact relocR_notGlobal hp he ⟨fv, a, s0, x0, ht, hm, hs, hpe, hgp, ha, hpin⟩

end Equiv.Whole.RelocTestAA
