import Equiv.Whole.MemInvInitF6BackCore
import Equiv.Whole.MemF6InitF6Null
import Equiv.Whole.MemF6InitF6NullCEval

/-!
# `NullBytesFrag` along `initModule`, at the loop's map

`MemInvInitF6Back.memInv_coreG6` builds the entry map `μ` of `initModule`'s end memory and proves
`MemInv` there, by the store loop `stores_loop6`. This file runs the same construction with the loop
also carrying `NullBytesFrag` (`MemF6InitF6Null.nullBytesFrag_init_store` at each initialiser):

* `stores_loop6N`: `stores_loop6` with `NullBytesFrag`, given that each initialiser returns no
  provenance-free pointer (`hnp`, from `MemF6InitF6NullCEval.constEval_noprov`).
* `memInv_coreG6N`: `memInv_coreG6` with `NullBytesFrag μ s0.1 mI` in its conclusion, starting from
  `nullBytesFrag_allocs` (before the stores Vellvm holds no `null` byte).
* `memInv_globalsBlk_null6`: with `GlobalsBlk` from the map description, as in `post_initG_back6`.

Axioms: `propext`, `Classical.choice`, `Quot.sound` (with `constEval_noprov` proved).
-/

namespace Equiv.Whole.MemInvInitF6Back

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Equiv.Bridge Equiv.Ops Equiv.Ops.LiveBound Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitMain
open Equiv.Ops.MemInvInitF4 Equiv.Ops.MemInvInitF6L Equiv.Whole.EntryF6PtrA
open Equiv.Whole.EntryF6Defs (ModF6 iniOf6)
open Equiv.Whole.MemF6InitF6Ptr (NullBytesFrag)
open Equiv.Whole.RelF3 (valNoprov)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open LLVM2Lean FVM LLVM2Lean.IR
open Vellvm.Semantics.Handlers.Global Vellvm.Semantics.Denotation
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

set_option autoImplicit false

section
variable [Who]

/-- **`stores_loop6` carrying `NullBytesFrag`** (module docstring). -/
theorem stores_loop6N {A : Addrs} {genv : global_env} {μ : MemMap} {m0 : Mem} :
    ∀ (xs : List (global dtyp × AllocE × Global × Ptr))
    {s s' : VState} {m m' : Mem}, MemInv μ s m → NullBytesFrag μ s m → m.blocks = m0.blocks →
    VStores s (xs.map fun x => (x.1.g_typ, (x.2.1.2.1, x.2.1.1), (iniOf6 genv x.1).1)) s' →
    IChain6 A m (xs.map (·.2.2)) m' → (∀ x ∈ xs, SCond6 A genv μ m0 x) →
    (∀ x ∈ xs, ∀ c, x.2.2.1.init = some c → Rets (fun w : Val => valNoprov w = false) (Const.eval c : M Val)) →
    MemInv μ s' m' ∧ NullBytesFrag μ s' m'
  | [], s, s', m, m', h, hN, _, hV, hI, _, _ => by
    cases hV; cases hI; exact ⟨h, hN⟩
  | x :: xs, s, s', m, m', h, hN, hb, hV, hI, hc, hnp => by
    obtain ⟨c, w, k, hc1, hev, hvr, hgood, hadm, hι, hk, hal, hkind, hsz, hksz, hpad⟩ :=
      hc x (List.mem_cons_self ..)
    obtain ⟨hto, -, hlo, hbv, hst⟩ := hgood
    have hk' : m.meta? x.2.2.2.blk = some k := by simp only [Mem.meta?, hb]; exact hk
    obtain ⟨s1, m1, hr, hL, h1⟩ := MemInv.init_store μ s m h x.1.g_typ x.2.2.1.ty ⟨hto, hlo⟩ hbv hst
      _ w hvr hadm _ _ _ hι hk' hal hkind hsz hksz hpad
    rw [List.map_cons] at hV hI
    obtain ⟨σ1, hrun, hV'⟩ := VStores.inv_cons hV
    have e1 := hr.symm.trans hrun
    injection e1 with e1; injection e1 with e1
    subst e1
    rcases IChain6.inv_cons hI with ⟨hn, -⟩ | ⟨c', v, m2, hc', ⟨o, st, st', l, hA, -, hv⟩, hw, hI'⟩
    · rw [hc1] at hn; cases hn
    · rw [hc1] at hc'; cases hc'
      have hnw : valNoprov w = false := by
        have := hnp x (List.mem_cons_self ..) c hc1 o st l v st' hv
        rw [hev o st hA] at hv
        injection hv with _ hv; injection hv with hv; injection hv with hv
        subst hv; exact this
      rw [hev o st hA] at hv
      injection hv with _ hv; injection hv with hv; injection hv with hv
      subst hv
      rw [hL] at hw; cases hw
      have hN1 := MemF6InitF6Null.nullBytesFrag_init_store μ s m h.rel hN x.1.g_typ x.2.2.1.ty
        ⟨hto, hlo⟩ hbv hst _ w hvr hnw _ _ _ hι (Nat.le_of_eq hsz) hr hL
      exact stores_loop6N xs h1 hN1 ((initGlobal_blocks hL).trans hb) hV' hI'
        (fun y hy => hc y (List.mem_cons_of_mem _ hy))
        (fun y hy => hnp y (List.mem_cons_of_mem _ hy))

end

/-- **`memInv_coreG6` with `NullBytesFrag`** (module docstring), from `build_main_args`' state `a4`. -/
theorem memInv_coreG6N {q : mcfg dtyp} {m : Module} (hM : ModF6 q m)
    (hGO : Equiv.Corr.GlobOnly m (q.m_globals.map (·.g_ident))) {μs : MemMap}
    (h0 : MemInv μs MemInvVOnlyExamples.a4 Mem.empty) (hun0 : ∀ aid, μs.ι.blockOf aid = none) (hpad0 : μs.pad = padF4 m)
    {g0} (hg0 : Memory_stack_frame_stack (state_memory_stack MemInvVOnlyExamples.a4) = .Singleton g0)
    {s0 : FusedS} {sD sA : VState}
    {ysD ysG : List AllocE} {ws : List (dtyp × (Z × N) × dvalue)}
    (hS : VSplitG6 q MemInvVOnlyExamples.a4 s0 sD sA ysD ysG ws) {ps : List Ptr} {mG mC mI : Mem} {A : Addrs}
    (hA : A.globals.toList = ps)
    (hG : GChain Mem.empty m.globals.toList ps mG) (hF : FChain mG mC)
    (hI : (letI : Who := Who.main; IChain6 A mC (m.globals.toList.zip ps) mI)) :
    ∃ μ, MemInv μ s0.1 mI ∧ MapDesc q ysG μ ∧ μ.pad = padF4 m ∧
      (∀ aid, VOnly μs.ι μs.vo aid → VOnly μ.ι μ.vo aid) ∧ NullBytesFrag μ s0.1 mI := by
  have hlenL : q.m_globals.length = m.globals.toList.length := Forall2_length hM.globals
  obtain ⟨hpl, -, -, -⟩ := hG.blocks
  -- step 1
  obtain ⟨μ1, h1, hι1, hpad1, hle1, g1, hg1⟩ := slots h0 hg0 hS.allocsD
  -- sizes
  have hy : ∀ (j : Nat) (y : AllocE) (gl : Global), ysG[j]? = some y → m.globals.toList[j]? = some gl →
      ∃ g, q.m_globals[j]? = some g ∧ y.2.2 = gl.ty.storeSize := by
    intro j y gl hyj hgl
    have hj : j < q.m_globals.length := by
      rw [← hS.lenG]; exact (List.getElem?_eq_some_iff.1 hyj).1
    obtain ⟨y', hy', -, hsz, -⟩ := hS.glob j hj
    rw [hyj] at hy'; cases hy'
    have hg : q.m_globals[j]? = some q.m_globals[j] := List.getElem?_eq_getElem hj
    have hgood := good_glob6 hM hg hgl
    exact ⟨_, hg, hsz.trans hgood.2.1.1⟩
  -- step 2
  have hGA : GAllocs Mem.empty ysG (ps.map (·.blk)) mG :=
    gallocs_of_gchain hG ysG (by rw [hS.lenG, hlenL]) fun j y gl hyj hgl => by
      obtain ⟨g, -, e⟩ := hy j y gl hyj hgl
      rw [e]; exact Ty.storeSize_le_allocSize _
  obtain ⟨hle2, h2⟩ := memInv_loops h1 hg1 hS.allocsG hGA (List.Perm.refl _)
  -- step 3
  obtain ⟨μ2, hμ2⟩ : ∃ μ2, μ2 = μ1.extendAll ysG (ps.map (·.blk)) := ⟨_, rfl⟩
  rw [← hμ2] at hle2 h2
  have h3 := fchain_inv h2 hF
  have hnd : (ysG.map (·.1)).Nodup := hS.allocsG.spec.2.2.1
  have hpad2 : μ2.pad = padF4 m := by rw [hμ2, extendAll_pad, hpad1, hpad0]
  -- the entry map's bindings (`const_top6'`'s `hb`)
  have hbind : ∀ j (hj : j < q.m_globals.length), ∃ a aid,
      Maps.lookup q.m_globals[j].g_ident s0.2.2 =
        some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧
      μ2.ι.blockOf aid = some (j + 1, a) ∧ A.globals[j]? = some ⟨j + 1, 0, []⟩ := by
    intro j hj
    obtain ⟨y, hyj, hlk, -, -⟩ := hS.glob j hj
    obtain ⟨gl, hgl⟩ : ∃ gl, m.globals.toList[j]? = some gl :=
      ⟨_, List.getElem?_eq_getElem (l := m.globals.toList) (i := j) (hlenL ▸ hj)⟩
    obtain ⟨hpj, -⟩ := global_block hG hF hgl
    obtain ⟨hι, -⟩ := extendAll_fwd (μ := μ1) (bs := ps.map (·.blk)) hnd hyj
      (by rw [List.getElem?_map, hpj]; rfl)
    rw [← hμ2] at hι
    exact ⟨y.2.1, y.1, hlk, hι, by rw [← Array.getElem?_toList, hA]; exact hpj⟩
  -- step 4
  have hsl : (q.m_globals.zip (ysG.zip (m.globals.toList.zip ps))).map (fun x =>
      (x.1.g_typ, (x.2.1.2.1, x.2.1.1), (iniOf6 s0.2.2 x.1).1)) = ws := by
    rw [hS.ws_eq, ← map_zip3_12 q.m_globals ysG (m.globals.toList.zip ps)
      (by simp [hS.lenG, hlenL, hpl]), List.map_map]; rfl
  have hsr : (q.m_globals.zip (ysG.zip (m.globals.toList.zip ps))).map (·.2.2) =
      m.globals.toList.zip ps := by
    rw [show (fun x : global dtyp × AllocE × Global × Ptr => x.2.2) =
      Prod.snd ∘ Prod.snd from rfl, ← List.map_map, List.map_snd_zip (by simp [hS.lenG, hlenL, hpl]),
      List.map_snd_zip (by simp [hS.lenG, hlenL, hpl])]
  letI : Who := Who.main
  have hN3 : NullBytesFrag μ2 sA mC := MemF6InitF6Null.nullBytesFrag_allocs hS.allocsD hS.allocsG
  obtain ⟨h4, hN4⟩ := stores_loop6N (A := A) (genv := s0.2.2) (μ := μ2) (m0 := mC) _ h3 hN3 rfl
    (by rw [hsl]; exact hS.stores)
    (by rw [hsr]; exact hI) (by
      rintro ⟨g, y, gl, p⟩ hx
      obtain ⟨j, hxj⟩ := List.mem_iff_getElem?.1 hx
      obtain ⟨hg, hyj, hgl, hpj⟩ := getElem?_zip3 hxj
      dsimp only at hg hyj hgl hpj ⊢
      obtain ⟨hpj', xk, hk⟩ := global_block hG hF hgl
      rw [hpj, Option.some.injEq] at hpj'; subst hpj'
      obtain ⟨g', hg', hsz⟩ := hy j _ _ hyj hgl
      rw [hg] at hg'; cases hg'
      obtain ⟨c, w, hc, hev, hvr, hgood, hadm⟩ :=
        global_init6 hM hGO hbind hg hgl (hS.ginit g (List.mem_of_getElem? hg))
      have hb : (ps.map (·.blk))[j]? = some (j + 1) := by
        rw [List.getElem?_map, hpj]; rfl
      obtain ⟨hι, hs⟩ := extendAll_fwd (μ := μ1) hnd hyj hb
      rw [← hμ2] at hι hs
      refine ⟨c, w, _, hc, hev, hvr, hgood, hadm, ?_, hk, rfl, ?_, ?_, ?_, ?_⟩
      · exact hι
      · dsimp only; split <;> simp
      · rw [hs, hsz]
      · exact Ty.storeSize_le_allocSize _
      · intro i hi hp
        rw [hpad2]
        show padF4 m (j + 1) i = true
        simp [padF4, hgl, hi, hp]) (by
      rintro ⟨g, y, gl, p⟩ hx c hc
      obtain ⟨j, hxj⟩ := List.mem_iff_getElem?.1 hx
      obtain ⟨hg, -, hgl, -⟩ := getElem?_zip3 hxj
      dsimp only at hg hgl hc ⊢
      obtain ⟨-, -, -, -, -, ⟨e, c', -, hc', hcr⟩, -⟩ := forall2_getElem? hM.globals hg hgl
      rw [hc] at hc'; cases hc'
      exact MemF6InitF6NullCEval.constEval_noprov hcr)
  refine ⟨μ2, h4, ⟨fun aid b base hab => ?_, fun j y hyj => ?_⟩, hpad2,
    fun aid hv => hle2.vo _ (hle1.vo _ hv), hN4⟩
  · rw [hμ2] at hab
    rcases extendAll_back hab with h | ⟨j, y, b', hyj, hbj, rfl, he⟩
    · rw [hι1, hun0] at h; cases h
    · have hj : j < q.m_globals.length := by
        rw [← hS.lenG]; exact (List.getElem?_eq_some_iff.1 hyj).1
      obtain ⟨gl, hgl⟩ : ∃ gl, m.globals.toList[j]? = some gl :=
        ⟨_, List.getElem?_eq_getElem (l := m.globals.toList) (i := j) (hlenL ▸ hj)⟩
      obtain ⟨hpj, -⟩ := global_block hG hF hgl
      rw [List.getElem?_map, hpj] at hbj; cases hbj
      cases he
      exact ⟨j, y, hj, hyj, rfl, rfl, rfl⟩
  · have hj : j < q.m_globals.length := by
      rw [← hS.lenG]; exact (List.getElem?_eq_some_iff.1 hyj).1
    obtain ⟨gl, hgl⟩ : ∃ gl, m.globals.toList[j]? = some gl :=
      ⟨_, List.getElem?_eq_getElem (l := m.globals.toList) (i := j) (hlenL ▸ hj)⟩
    obtain ⟨hpj, -⟩ := global_block hG hF hgl
    rw [hμ2]; exact extendAll_fwd hnd hyj (by rw [List.getElem?_map, hpj]; rfl)

/-- **`MemInv`, `GlobalsBlk` and `NullBytesFrag` at `initModule`'s end memory, one map** (module
docstring): `memInv_coreG6N`, with `GlobalsBlk` as in `post_initG_back6`. -/
theorem memInv_globalsBlk_null6 {q : mcfg dtyp} {m : Module} (hM : ModF6 q m)
    (hGO : Equiv.Corr.GlobOnly m (q.m_globals.map (·.g_ident))) {μs : MemMap}
    (h0 : MemInv μs MemInvVOnlyExamples.a4 Mem.empty) (hun0 : ∀ aid, μs.ι.blockOf aid = none)
    (hpad0 : μs.pad = padF4 m)
    {g0} (hg0 : Memory_stack_frame_stack (state_memory_stack MemInvVOnlyExamples.a4) = .Singleton g0)
    {s0 : FusedS} {sD sA : VState}
    {ysD ysG : List AllocE} {ws : List (dtyp × (Z × N) × dvalue)}
    (hS : VSplitG6 q MemInvVOnlyExamples.a4 s0 sD sA ysD ysG ws) {ps : List Ptr} {mG mC mI : Mem}
    {A : Addrs} (hA : A.globals.toList = ps)
    (hG : GChain Mem.empty m.globals.toList ps mG) (hF : FChain mG mC)
    (hI : (letI : Who := Who.main; IChain6 A mC (m.globals.toList.zip ps) mI)) :
    ∃ μ, MemInv μ s0.1 mI ∧ GlobalsBlk μ q m s0.2.2 mI ∧ NullBytesFrag μ s0.1 mI := by
  obtain ⟨μ, hInv, hD, -, -, hN⟩ := memInv_coreG6N hM hGO h0 hun0 hpad0 hg0 hS hA hG hF hI
  have hlen := forall2_length hM.globals
  refine ⟨μ, hInv, ?_, hN⟩
  intro i g hg
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hg
  obtain ⟨y, hy, hlk, hss, -⟩ := hS.glob i hi
  have hil : i < m.globals.toList.length := hlen ▸ hi
  obtain ⟨-, x, hx⟩ := global_block hG hF (List.getElem?_eq_getElem hil)
  obtain ⟨hb, hsz⟩ := hD.fwd i y hy
  refine ⟨y.1, y.2.1, _, _, hlk, hb, hsz.trans hss, List.getElem?_eq_getElem hil,
    by letI : Who := Who.main; rw [hI.meta?]; exact hx, rfl, rfl⟩

end Equiv.Whole.MemInvInitF6Back
