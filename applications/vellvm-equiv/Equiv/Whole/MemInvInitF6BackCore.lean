import Equiv.Whole.MemInvInitF6BackConst
import Equiv.Whole.EntryF6PtrA
import Equiv.Ops.MemInvInitF6L

/-!
# The entry map at `initModule`'s end, F6 (core)

`post_initG_back6` is `MemInvInitF4.post_initG_back` at `ModF6` (with `GlobOnly`), over
`EntryF6PtrA.VSplitG6` (stored values at `iniOf6`) and `MemInvInitF6L.IChain6` (initialisers
evaluated at the final address table `A`, whose globals are `ps`). `NoFrag` and `PtrFragCanon` are
dropped from the conclusion: a pointer global holds `.frag` bytes. `global_init6` is
`MemInvInitF4N.global_init` at the real map, from `const_top6'`.

The two headline theorems (`MemInvInitF6BackMain0`, `MemInvInitF6BackArgc`) consume
`post_initG_back6`; its statement is frozen.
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
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open LLVM2Lean FVM LLVM2Lean.IR
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

set_option autoImplicit false

open Equiv.Whole.EntryF6Defs (GInit6 memTyD6)
open Vellvm.Semantics.Handlers.Global Vellvm.Semantics.Denotation
open Equiv.Whole.EntryF6PtrInit (good6 memTyD6_tyD5)

/-- Global `j`'s LLVM2Lean type is a `Good` layout of its Vellvm type, at every clause of
`ModF6.ok`. -/
theorem good_glob6 {q : mcfg dtyp} {m : Module} (hM : ModF6 q m) {j : Nat}
    {g : global dtyp} {gl : Global} (hg : q.m_globals[j]? = some g)
    (hgl : m.globals.toList[j]? = some gl) : LayoutMemTy.Good g.g_typ gl.ty := by
  obtain ⟨-, hty, -⟩ := forall2_getElem? hM.globals hg hgl
  have hmem : g ∈ q.m_globals := List.mem_of_getElem? hg
  obtain ⟨t, hgood⟩ : ∃ t, LayoutMemTy.Good g.g_typ t := by
    rcases hM.ok g hmem with (⟨-, hb⟩ | ⟨-, hb⟩) | ⟨-, hb⟩
    · exact LayoutMemTy.good _ hb
    · exact GInitF5.good_of_memTyD5 _ hb
    · exact good6 _ hb
  have ht : t = gl.ty := TyRel.unique (toTy?_eq_some_iff.mp hgood.1) hty
  subst ht
  exact hgood

/-- **Global `j`'s initialiser at the entry map, F6** (`MemInvInitF4N.global_init` at `ModF6`):
LLVM2Lean's constant returns `w`, keeping the state, from every state whose address table is `A`,
and `w` is related at `ι` to Vellvm's stored value `(iniOf6 genv g).1`. `hb` is `const_top6'`'s. -/
theorem global_init6 {q : mcfg dtyp} {m : Module} (hM : ModF6 q m)
    (hGO : Equiv.Corr.GlobOnly m (q.m_globals.map (·.g_ident)))
    {genv : global_env} {ι : PtrMap} {A : Addrs}
    (hb : ∀ j (hj : j < q.m_globals.length), ∃ a aid,
      Maps.lookup q.m_globals[j].g_ident genv =
        some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧
      ι.blockOf aid = some (j + 1, a) ∧ A.globals[j]? = some ⟨j + 1, 0, []⟩)
    {j : Nat} {g : global dtyp} {gl : Global} (hg : q.m_globals[j]? = some g)
    (hgl : m.globals.toList[j]? = some gl)
    (hgi : GInit6 genv g (iniOf6 genv g).1 (iniOf6 genv g).2) :
    ∃ c w, gl.init = some c ∧
      (∀ (o : Orc) (st : St), st.addrs = A →
        (letI : Who := Who.main; (Const.eval c : M Val)).run o st = .ret [] (.ok w, st)) ∧
      ValRel ι g.g_typ (iniOf6 genv g).1 w ∧ LayoutMemTy.Good g.g_typ gl.ty ∧
      gl.ty.admits w = true := by
  have hgood := good_glob6 hM hg hgl
  obtain ⟨-, hty, -, -, -, ⟨e, c, he, hc, hcr⟩, -⟩ := forall2_getElem? hM.globals hg hgl
  have hmem : g ∈ q.m_globals := List.mem_of_getElem? hg
  obtain ⟨e', he', hr', -⟩ := hgi
  rw [he] at he'; cases he'
  letI : Who := Who.main
  let s : FusedS := (initial_state, ((Build_stack_frame Maps.empty none none, []), genv))
  obtain ⟨v, w, hrv, hrun, hvr⟩ : ∃ v w, TopRet (denote_exp (some g.g_typ) e) s s v ∧
      (∀ (o : Orc) (st : St), st.addrs = A → (Const.eval c : M Val).run o st = .ret [] (.ok w, st)) ∧
      ValRel ι g.g_typ v w := by
    rcases hM.ok g hmem with (⟨ha, hb'⟩ | ⟨ha, hb'⟩) | ⟨ha, hb'⟩
    · obtain ⟨v, bs, w, t, hgi, hev, hvr, -, -⟩ :=
        GInitF4.ginit_of_const (H := Mem) ι g e c he hcr (ha e he) hb'
      obtain ⟨e2, he2, hr2, -⟩ := hgi
      rw [he] at he2; cases he2
      exact ⟨v, w, hr2 s, fun o st _ => by rw [show (Const.eval c : M Val) = pure w from hev]; rfl,
        hvr⟩
    · obtain ⟨v, bs, w, t, hgi, hev, hvr, -, -⟩ :=
        GInitF5.ginit_of_const5 (H := Mem) ι g e c he hcr (ha e he) hb'
      obtain ⟨e2, he2, hr2, -⟩ := hgi
      rw [he] at he2; cases he2
      exact ⟨v, w, hr2 s, fun o st _ => by rw [show (Const.eval c : M Val) = pure w from hev]; rfl,
        hvr⟩
    · obtain ⟨dv, w, hr, hrun, hvr⟩ := const_top6' hM hGO hb hcr (ha e he) (memTyD6_tyD5 _ hb')
      exact ⟨dv, w, hr s rfl, hrun, hvr⟩
  have hv : v = (iniOf6 genv g).1 := (TopRet_det hrv (hr' s rfl)).2
  subst hv
  refine ⟨c, w, hc, hrun, hvr, hgood, ?_⟩
  obtain ⟨t', ht', hw⟩ := ValRel.hasTy hvr
  have := TyRel.unique ht' hty
  subst this
  exact LLVM2Lean.IR.Sound.admits_of_hasTy _ _ hw

section
variable [Who]

/-- What one global's store needs, F6 (`MemInvInitF4A.SCond` with the run at the table `A`). -/
def SCond6 (A : Addrs) (genv : global_env) (μ : MemMap) (m0 : Mem)
    (x : global dtyp × AllocE × Global × Ptr) : Prop :=
  ∃ c w k, x.2.2.1.init = some c ∧
    (∀ (o : Orc) (st : St), st.addrs = A → (Const.eval c : M Val).run o st = .ret [] (.ok w, st)) ∧
    ValRel μ.ι x.1.g_typ (iniOf6 genv x.1).1 w ∧ LayoutMemTy.Good x.1.g_typ x.2.2.1.ty ∧
    x.2.2.1.ty.admits w = true ∧ μ.ι.blockOf x.2.1.1 = some (x.2.2.2.blk, x.2.1.2.1) ∧
    m0.meta? x.2.2.2.blk = some k ∧ k.live = .alive ∧ (k.kind = .global ∨ k.kind = .const) ∧
    μ.size x.2.1.1 = x.2.2.1.ty.storeSize ∧ x.2.2.1.ty.storeSize ≤ k.size ∧
    ∀ i < x.2.2.1.ty.storeSize, x.2.2.1.ty.isPad i = true → μ.pad x.2.2.2.blk i = true

theorem IChain6.inv_cons {A : Addrs} {m m' : Mem} {gp : Global × Ptr} {rest}
    (h : IChain6 A m (gp :: rest) m') :
    (gp.1.init = Option.none ∧ ∃ ks m1, m.initGlobal gp.2.blk (.arr gp.1.ty.allocSize (.int 8))
      (Val.ofEnv gp.1.ty.allocSize ks) = .ok m1 ∧ IChain6 A m1 rest m') ∨ ∃ c v m1, gp.1.init = Option.some c ∧
      (∃ (o : Orc) (s s' : St) (l : List Event), s.addrs = A ∧ s.mem = m ∧
        (Const.eval c : M Val).run o s = .ret l (.ok v, s')) ∧
      m.initGlobal gp.2.blk gp.1.ty v = .ok m1 ∧ IChain6 A m1 rest m' := by
  cases h with
  | none h ks hw tl => exact .inl ⟨h, ks, _, hw, tl⟩
  | some c v h hv hw tl => exact .inr ⟨c, v, _, h, hv, hw, tl⟩

theorem stores_loop6 {A : Addrs} {genv : global_env} {μ : MemMap} {m0 : Mem} :
    ∀ (xs : List (global dtyp × AllocE × Global × Ptr))
    {s s' : VState} {m m' : Mem}, MemInv μ s m → m.blocks = m0.blocks →
    VStores s (xs.map fun x => (x.1.g_typ, (x.2.1.2.1, x.2.1.1), (iniOf6 genv x.1).1)) s' →
    IChain6 A m (xs.map (·.2.2)) m' → (∀ x ∈ xs, SCond6 A genv μ m0 x) → MemInv μ s' m'
  | [], s, s', m, m', h, _, hV, hI, _ => by
    cases hV; cases hI; exact h
  | x :: xs, s, s', m, m', h, hb, hV, hI, hc => by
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
      rw [hev o st hA] at hv
      injection hv with _ hv; injection hv with hv; injection hv with hv
      subst hv
      rw [hL] at hw; cases hw
      exact stores_loop6 xs h1 ((initGlobal_blocks hL).trans hb) hV' hI'
        fun y hy => hc y (List.mem_cons_of_mem _ hy)

end

/-- Global `j`'s block after `initModule`, F6 (`MemInvInitF4.meta_glob` over `IChain6`). -/
theorem meta_glob6 {m : Module} {ps : List Ptr} {mG mC mI : Mem} {A : Addrs}
    (hG : GChain Mem.empty m.globals.toList ps mG) (hF : FChain mG mC)
    (hI : (letI : Who := Who.main; IChain6 A mC (m.globals.toList.zip ps) mI)) {j : Nat}
    (hj : j < m.globals.toList.length) :
    ∃ k, mI.meta? (j + 1) = some k ∧ k.size = (m.globals.toList[j]).ty.allocSize ∧
      k.kind ≠ .stack ∧ ps[j]? = some ⟨j + 1, 0, []⟩ := by
  letI : Who := Who.main
  obtain ⟨-, hsz, -, hi⟩ := hG.blocks
  obtain ⟨hp, x, hpj, hmeta⟩ := hi j hj
  rw [empty_blocks_size] at hpj hmeta hsz
  have hF' := hF.meta?_old.2 (1 + j) (by rw [hsz]; omega)
  refine ⟨_, by rw [hI.meta?, Nat.add_comm, hF', hmeta], rfl, ?_, ?_⟩
  · dsimp only; split <;> simp
  · rw [List.getElem?_eq_getElem hp, hpj, Nat.add_comm]

/-- **`MemInv` after the module initialisation, F6** (`MemInvInitF4A.memInv_coreG` over
`VSplitG6` and `IChain6`). -/
theorem memInv_coreG6 {q : mcfg dtyp} {m : Module} (hM : ModF6 q m)
    (hGO : Equiv.Corr.GlobOnly m (q.m_globals.map (·.g_ident))) {σs : VState} {μs : MemMap}
    (h0 : MemInv μs σs Mem.empty) (hun0 : ∀ aid, μs.ι.blockOf aid = none) (hpad0 : μs.pad = padF4 m)
    {g0} (hg0 : Memory_stack_frame_stack (state_memory_stack σs) = .Singleton g0)
    {s0 : FusedS} {sD sA : VState}
    {ysD ysG : List AllocE} {ws : List (dtyp × (Z × N) × dvalue)}
    (hS : VSplitG6 q σs s0 sD sA ysD ysG ws) {ps : List Ptr} {mG mC mI : Mem} {A : Addrs}
    (hA : A.globals.toList = ps)
    (hG : GChain Mem.empty m.globals.toList ps mG) (hF : FChain mG mC)
    (hI : (letI : Who := Who.main; IChain6 A mC (m.globals.toList.zip ps) mI)) :
    ∃ μ, MemInv μ s0.1 mI ∧ MapDesc q ysG μ ∧ μ.pad = padF4 m ∧
      ∀ aid, VOnly μs.ι μs.vo aid → VOnly μ.ι μ.vo aid := by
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
  have h4 := stores_loop6 (A := A) (genv := s0.2.2) (μ := μ2) (m0 := mC) _ h3 rfl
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
        simp [padF4, hgl, hi, hp])
  refine ⟨μ2, h4, ⟨fun aid b base hab => ?_, fun j y hyj => ?_⟩, hpad2,
    fun aid hv => hle2.vo _ (hle1.vo _ hv)⟩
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

/-- **Everything at `initModule`'s end memory `mI`, F6** (module docstring): `post_initG_back`
without `NoFrag` and `PtrFragCanon`. -/
theorem post_initG_back6 {q : mcfg dtyp} {m : Module} (hM : ModF6 q m)
    (hGO : Equiv.Corr.GlobOnly m (q.m_globals.map (·.g_ident))) {σs : VState} {μs : MemMap}
    (h0 : MemInv μs σs Mem.empty) (hun0 : ∀ aid, μs.ι.blockOf aid = none) (hpad0 : μs.pad = padF4 m)
    {g0} (hg0 : Memory_stack_frame_stack (state_memory_stack σs) = .Singleton g0)
    {s0 : FusedS} {sD sA : VState} {ysD ysG : List AllocE} {ws : List (dtyp × (Z × N) × dvalue)}
    (hS : VSplitG6 q σs s0 sD sA ysD ysG ws)
    (hlow : GlobalsLow q s0.2.2) {ps : List Ptr} {mG mC mI : Mem} {A : Addrs}
    (hA : A.globals.toList = ps)
    (hG : GChain Mem.empty m.globals.toList ps mG) (hF : FChain mG mC)
    (hI : (letI : Who := Who.main; IChain6 A mC (m.globals.toList.zip ps) mI)) :
    ∃ μ, MemInv μ s0.1 mI ∧ SizeBound μ mI ∧ NoCopy mI ∧ NoStack mI ∧
      VAddrBound μ s0.1 mI ∧ PadG μ mI ∧
      (∀ (i : Nat) (g : global dtyp), q.m_globals[i]? = some g → ∃ pv pl,
        RM.find g.g_ident s0.2.2 = some (DVALUE_Base (DVALUE_Pointer pv)) ∧
        ps[i]? = some pl ∧ PtrRel μ.ι pv (.val pl)) ∧
      (∀ aid, VOnly μs.ι μs.vo aid → VOnly μ.ι μ.vo aid) ∧
      (∃ g, Memory_stack_frame_stack (state_memory_stack s0.1) = .Singleton g) ∧
      GlobalsBlk μ q m s0.2.2 mI ∧ μ.pad = padF4 m ∧
      (∀ aid b base, μ.ι.blockOf aid = some (b, base) → ∃ j, j < q.m_globals.length ∧ b = j + 1) := by
  obtain ⟨μ, hInv, hD, hpad, hvo⟩ := memInv_coreG6 hM hGO h0 hun0 hpad0 hg0 hS hA hG hF hI
  obtain ⟨hnc, hns⟩ := side_L6 hG hF hI
  have hlen := forall2_length hM.globals
  -- global `j`'s facts, for a mapped id
  have key : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → ∃ j y k,
      j < q.m_globals.length ∧ ysG[j]? = some y ∧ aid = y.1 ∧ b = j + 1 ∧ base = y.2.1 ∧
      mI.meta? b = some k ∧ k.kind ≠ .stack ∧ k.size ≤ 2 * μ.size aid ∧
      0 < base.toInt ∧ base.toInt + k.size < 2 ^ 63 := by
    intro aid b base hb
    obtain ⟨j, y, hj, hy, rfl, rfl, rfl⟩ := hD.back _ _ _ hb
    have hjl : j < m.globals.toList.length := hlen ▸ hj
    obtain ⟨k, hk, hks, hkk, -⟩ := meta_glob6 hG hF hI hjl
    have hgood := good_glob6 hM (List.getElem?_eq_getElem hj) (List.getElem?_eq_getElem hjl)
    obtain ⟨y', hy', hlk, hss, hpos⟩ := hS.glob j hj
    rw [hy] at hy'; cases hy'
    have h2 := allocSize_le_two_mul_storeSize (m.globals.toList[j]).ty
    have h3 := hgood.2.1.1
    have h4 := hlow _ (List.getElem_mem hj) _ _ hlk
    rw [(hD.fwd j y hy).2]
    refine ⟨j, y, k, hj, hy, rfl, rfl, rfl, hk, hkk, ?_, hpos, ?_⟩
    · rw [hks, hss]; simp only [MainEntryF4.SS] at *; omega
    · rw [hks]; simp only [MainEntryF4.SS] at *; omega
  refine ⟨μ, hInv, ?_, hnc, hns, ⟨?_, hS.zero⟩, ?_, ?_, hvo, hS.single, ?_, hpad,
    fun aid b base hb => ?_⟩
  · intro aid b base k hb hk _
    obtain ⟨j, y, k', -, -, -, -, -, hk', -, hs, -⟩ := key aid b base hb
    rw [hk'] at hk; cases hk; exact hs
  · intro aid b base k hb hk
    obtain ⟨j, y, k', -, -, -, -, -, hk', -, -, h1, h2⟩ := key aid b base hb
    rw [hk'] at hk; cases hk; exact ⟨h1, h2⟩
  · intro b o hb
    rw [hpad] at hb
    match b, hb with
    | 0, hb => simp [padF4] at hb
    | j + 1, hb =>
      simp only [padF4] at hb
      split at hb
      · rename_i gl hgl
        obtain ⟨hjl, -⟩ := List.getElem?_eq_some_iff.1 hgl
        obtain ⟨k, hk, -, hkk, -⟩ := meta_glob6 hG hF hI hjl
        exact ⟨k, hk, hkk⟩
      · cases hb
  · intro i g hg
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hg
    obtain ⟨y, hy, hlk, -, -⟩ := hS.glob i hi
    obtain ⟨-, -, -, -, hpi⟩ := meta_glob6 hG hF hI (hlen ▸ hi)
    refine ⟨_, _, hlk, hpi, ?_⟩
    have := PtrRel.alloc y.2.1 y.1 (i + 1) y.2.1 (hD.fwd i y hy).1
    simpa using this
  · intro i g hg
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hg
    obtain ⟨y, hy, hlk, hss, -⟩ := hS.glob i hi
    have hil : i < m.globals.toList.length := hlen ▸ hi
    obtain ⟨-, x, hx⟩ := global_block hG hF (List.getElem?_eq_getElem hil)
    obtain ⟨hb, hsz⟩ := hD.fwd i y hy
    refine ⟨y.1, y.2.1, _, _, hlk, hb, hsz.trans hss, List.getElem?_eq_getElem hil,
      by letI : Who := Who.main; rw [hI.meta?]; exact hx, rfl, rfl⟩
  · obtain ⟨j, _y, _k, hj, -, -, hbj, -⟩ := key aid b base hb
    exact ⟨j, hj, hbj⟩

end Equiv.Whole.MemInvInitF6Back
