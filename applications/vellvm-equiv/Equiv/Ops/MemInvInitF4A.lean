import Equiv.Ops.MemInvInitF4N

/-!
# `MemInv` across the F4 module initialisation

`memInv_core`: from `build_main_args`' state `a4` (`VEntryF3`, with `μ.pad = padF4 m`), the
declaration slots stay Vellvm-only (`MemInv.alloca_vonly_global`), the globals' allocations are
paired in order with LLVM2Lean's (`memInv_loops` on `GChain` read as `GAllocs`), LLVM2Lean's code
blocks stay unmapped (`MemInv.alloc_func_unmapped` along `FChain`), and the initialiser stores are
paired one by one (`MemInv.init_store` along `VStores` and `IChain`, with `global_init`).
-/

namespace Equiv.Ops.MemInvInitF4

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Equiv.Bridge Equiv.Ops Equiv.Ops.LiveBound Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitMain
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open LLVM2Lean FVM LLVM2Lean.IR
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV


/-! ## Step 0: `build_main_args`' state with the padding `padF4 m` -/

section Step0
open MemInvVOnlyExamples MemInvLateExamples

/-- `entryF3_a4` at any padding table. -/
theorem entry_a4 (pad : BlockId → Nat → Bool) : ∃ μ, MemInv μ MemInvVOnlyExamples.a4 Mem.empty ∧
    (∀ aid, μ.ι.blockOf aid = none) ∧ μ.pad = pad ∧
    VOnly μ.ι μ.vo (N.ofNat 1) ∧ VOnly μ.ι μ.vo (N.ofNat 2) ∧
    ∃ g, Memory_stack_frame_stack (state_memory_stack MemInvVOnlyExamples.a4) = .Singleton g := by
  have h0 := memInv_empty pad
  obtain ⟨ad1, id1, e1, -, h1, -⟩ := h0.alloca_vonly_global Equiv.Ops.ptrT (N.ofNat 1) none
    (by decide +kernel) rfl avRun
  obtain ⟨g1, hg1⟩ := a1_singleton
  obtain ⟨ad2, id2, e2, -, h2, hv2⟩ := h1.alloca_vonly_global i8T (N.ofNat 5) none
    (by decide +kernel) hg1 svRun
  have hav : ptrOf av = some (Z.ofInt 8, some [N.ofNat 1]) := by decide +kernel
  have hsv : ptrOf sv = some (Z.ofInt 16, some [N.ofNat 2]) := by decide +kernel
  rw [e1] at hav; rw [e2] at hsv
  simp only [ptrOf, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true] at hav hsv
  obtain ⟨-, rfl⟩ := hav; obtain ⟨-, rfl⟩ := hsv
  have hv1 : VOnly (((MemMap.empty pad).addVo (N.ofNat 1)).addVo (N.ofNat 2)).ι
      (((MemMap.empty pad).addVo (N.ofNat 1)).addVo (N.ofNat 2)).vo (N.ofNat 1) :=
    ⟨by simp [MemMap.addVo], rfl⟩
  have h3 := h2.store_vonly strT ad2 hv2 todoV (by rw [← e2]; exact s3Run)
  have h4 := h3.store_vonly argvT ad1 hv1 _ (by rw [← e1]; exact s4Run)
  exact ⟨_, h4, fun _ => rfl, rfl, hv1, hv2, singleton_of (by decide +kernel)⟩

end Step0

/-! ## Step 1: the declaration slots, Vellvm-only -/

theorem slots {μ : MemMap} {s s' : VState} {m : Mem} {ys : List AllocE} (h : MemInv μ s m) {g}
    (hst : Memory_stack_frame_stack (state_memory_stack s) = .Singleton g) (hV : VAllocs s ys s') :
    ∃ μ', MemInv μ' s' m ∧ μ'.ι = μ.ι ∧ μ'.pad = μ.pad ∧ μ.Le μ' ∧
      ∃ g', Memory_stack_frame_stack (state_memory_stack s') = .Singleton g' := by
  induction hV generalizing μ g with
  | nil s => exact ⟨μ, h, rfl, rfl, MemMap.Le.refl _, g, hst⟩
  | @cons s s1 s' v dt n align hv ys hrun rest ih =>
    obtain ⟨addr, aid, -, hle, h1, -⟩ := h.alloca_vonly_global dt n align hv hst hrun
    have hst1 : ∃ g1, Memory_stack_frame_stack (state_memory_stack s1) = .Singleton g1 := by
      rw [AllocaAux.alloca_run dt n align s hv] at hrun
      injection hrun with hrun; injection hrun with hs1
      subst hs1
      exact ⟨_, allocStack_frames_singleton _ _ _ _ hst⟩
    obtain ⟨g1, hg1⟩ := hst1
    obtain ⟨μ', h', e1, e2, hle', hs'⟩ := ih h1 hg1
    exact ⟨μ', h', e1, e2, hle.trans hle', hs'⟩

/-! ## Step 2: the globals' allocations -/

theorem gallocs_of_gchain {m m' : Mem} {gs : List Global} {ps : List Ptr} (h : GChain m gs ps m') :
    ∀ ys : List AllocE, ys.length = gs.length →
      (∀ (j : Nat) (y : AllocE) (gl : Global), ys[j]? = some y → gs[j]? = some gl → y.2.2 ≤ gl.ty.allocSize) →
      GAllocs m ys (ps.map (·.blk)) m' := by
  induction h with
  | nil m =>
    intro ys hl _
    cases ys with
    | nil => exact .nil _
    | cons => simp at hl
  | @cons m m1 m' g gs ps p c e tl ih =>
    intro ys hl hsz
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      unfold Mem.allocGlobal at e
      refine GAllocs.cons y e ?_ (.inl (hsz 0 y g rfl rfl))
        (ih ys (by simpa using hl) fun j y gl h1 h2 => hsz (j + 1) y gl h1 h2)
      split <;> simp

theorem extendAll_pad (μ : MemMap) (xs : List AllocE) (bs : List BlockId) :
    (μ.extendAll xs bs).pad = μ.pad := by
  induction xs generalizing μ bs with
  | nil => cases bs <;> rfl
  | cons x xs ih =>
    cases bs with
    | nil => rfl
    | cons b bs => simp only [MemMap.extendAll]; rw [ih]; rfl

theorem extendAll_back {μ : MemMap} {xs : List AllocE} {bs : List BlockId} {aid : N} {e : BlockId × Z}
    (h : (μ.extendAll xs bs).ι.blockOf aid = some e) :
    μ.ι.blockOf aid = some e ∨
      ∃ (j : Nat) (y : AllocE) (b : BlockId), xs[j]? = some y ∧ bs[j]? = some b ∧ aid = y.1 ∧ e = (b, y.2.1) := by
  induction xs generalizing μ bs with
  | nil => cases bs <;> exact .inl h
  | cons x xs ih =>
    cases bs with
    | nil => exact .inl h
    | cons b bs =>
      simp only [MemMap.extendAll] at h
      rcases ih h with h1 | ⟨j, y, b', h1, h2, h3, h4⟩
      · simp only [MemMap.extend] at h1
        split at h1
        · rename_i hx
          exact .inr ⟨0, x, b, rfl, rfl, hx, by cases h1; rfl⟩
        · exact .inl h1
      · exact .inr ⟨j + 1, y, b', h1, h2, h3, h4⟩

theorem extendAll_out {μ : MemMap} {xs : List AllocE} {bs : List BlockId} {aid : N}
    (hn : ∀ x ∈ xs, x.1 ≠ aid) :
    (μ.extendAll xs bs).ι.blockOf aid = μ.ι.blockOf aid ∧
      (μ.extendAll xs bs).size aid = μ.size aid := by
  induction xs generalizing μ bs with
  | nil => cases bs <;> exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    cases bs with
    | nil => exact ⟨rfl, rfl⟩
    | cons b bs =>
      simp only [MemMap.extendAll]
      have hx : aid ≠ x.1 := fun e => hn x (List.mem_cons_self ..) e.symm
      obtain ⟨h1, h2⟩ := ih (μ := μ.extend x.1 b x.2.1 x.2.2) (bs := bs)
        fun y hy => hn y (List.mem_cons_of_mem _ hy)
      rw [h1, h2]; simp [MemMap.extend, hx]

theorem extendAll_fwd {μ : MemMap} {xs : List AllocE} {bs : List BlockId}
    (hnd : (xs.map (·.1)).Nodup) {j : Nat} {y : AllocE} {b : BlockId}
    (hy : xs[j]? = some y) (hb : bs[j]? = some b) :
    (μ.extendAll xs bs).ι.blockOf y.1 = some (b, y.2.1) ∧ (μ.extendAll xs bs).size y.1 = y.2.2 := by
  induction xs generalizing μ bs j with
  | nil => simp at hy
  | cons x xs ih =>
    cases bs with
    | nil => simp at hb
    | cons b' bs =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      simp only [MemMap.extendAll]
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hy hb
        subst hy hb
        obtain ⟨h1, h2⟩ := extendAll_out (μ := μ.extend x.1 _ x.2.1 x.2.2) (bs := bs) (xs := xs)
          (aid := x.1) fun z hz e => hnd.1 ⟨z, hz, e⟩
        rw [h1, h2]; simp [MemMap.extend]
      | succ j =>
        simp only [List.getElem?_cons_succ] at hy hb
        exact ih hnd.2 hy hb

/-! ## Step 3: code blocks -/

theorem fchain_inv {μ : MemMap} {s : VState} {m m' : Mem} (h : MemInv μ s m) (hF : FChain m m') :
    MemInv μ s m' := by
  induction hF with
  | refl => exact h
  | step c u l p e _ ih => exact ih (h.alloc_func_unmapped e)

/-! ## Step 4: the initialiser stores -/

theorem M_pure_inj {α : Type} {a b : α} (h : (pure a : M α) = pure b) : a = b := by
  have := congrArg (fun x : M α => FVM.SemM.run x FVM.Orc.zero St.init) h
  simp only [FVM.SemM.run_pure] at this
  injection this with _ h2
  injection h2 with h3
  injection h3

theorem VStores.inv_cons {σ σ' : VState} {w : dtyp × (Z × N) × dvalue} {ws}
    (h : VStores σ (w :: ws) σ') : ∃ σ1,
      runMemE (handle_memoryM (Store w.1 (vptr (w.2.1.1, some [w.2.1.2])) w.2.2)) σ =
        .raise_ret (σ1, ()) ∧ VStores σ1 ws σ' := by
  cases h with
  | cons dt a aid v hrun tl => exact ⟨_, hrun, tl⟩

section
variable [Who]

theorem IChain.inv_cons {m m' : Mem} {gp : Global × Ptr} {rest} (h : IChain m (gp :: rest) m') :
    (gp.1.init = Option.none ∧ ∃ ks m1, m.initGlobal gp.2.blk (.arr gp.1.ty.allocSize (.int 8))
      (Val.ofEnv gp.1.ty.allocSize ks) = .ok m1 ∧ IChain m1 rest m') ∨ ∃ c v m1, gp.1.init = Option.some c ∧
      (Const.eval c : M Val) = pure v ∧ m.initGlobal gp.2.blk gp.1.ty v = .ok m1 ∧
      IChain m1 rest m' := by
  cases h with
  | none h ks hw tl => exact .inl ⟨h, ks, _, hw, tl⟩
  | some c v h hv hw tl => exact .inr ⟨c, v, _, h, hv, hw, tl⟩

/-- What one global's store needs (`MemInv.init_store`'s premises). -/
def SCond (μ : MemMap) (m0 : Mem) (x : global dtyp × AllocE × Global × Ptr) : Prop :=
  ∃ c w k, x.2.2.1.init = some c ∧ (Const.eval c : M Val) = pure w ∧
    ValRel μ.ι x.1.g_typ (GInitF4.iniOf x.1).1 w ∧ LayoutMemTy.Good x.1.g_typ x.2.2.1.ty ∧
    x.2.2.1.ty.admits w = true ∧ μ.ι.blockOf x.2.1.1 = some (x.2.2.2.blk, x.2.1.2.1) ∧
    m0.meta? x.2.2.2.blk = some k ∧ k.live = .alive ∧ (k.kind = .global ∨ k.kind = .const) ∧
    μ.size x.2.1.1 = x.2.2.1.ty.storeSize ∧ x.2.2.1.ty.storeSize ≤ k.size ∧
    ∀ i < x.2.2.1.ty.storeSize, x.2.2.1.ty.isPad i = true → μ.pad x.2.2.2.blk i = true

theorem stores_loop {μ : MemMap} {m0 : Mem} : ∀ (xs : List (global dtyp × AllocE × Global × Ptr))
    {s s' : VState} {m m' : Mem}, MemInv μ s m → m.blocks = m0.blocks →
    VStores s (xs.map fun x => (x.1.g_typ, (x.2.1.2.1, x.2.1.1), (GInitF4.iniOf x.1).1)) s' →
    IChain m (xs.map (·.2.2)) m' → (∀ x ∈ xs, SCond μ m0 x) → MemInv μ s' m'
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
    rcases IChain.inv_cons hI with ⟨hn, -⟩ | ⟨c', v, m2, hc', hv, hw, hI'⟩
    · rw [hc1] at hn; cases hn
    · rw [hc1] at hc'; cases hc'
      have := M_pure_inj (hev.symm.trans hv); subst this
      rw [hL] at hw; cases hw
      exact stores_loop xs h1 ((initGlobal_blocks hL).trans hb) hV' hI'
        fun y hy => hc y (List.mem_cons_of_mem _ hy)

end

/-! ## List facts -/

theorem Forall2_length {α β} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : Equiv.Corr.Forall2 R as bs) : as.length = bs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem map_zip3_12 {α β γ} : ∀ (a : List α) (b : List β) (c : List γ), b.length ≤ c.length →
    (a.zip (b.zip c)).map (fun x => (x.1, x.2.1)) = a.zip b
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | _ :: _, _ :: _, [], h => by simp at h
  | x :: a, y :: b, z :: c, h => by
    simp only [List.zip_cons_cons, List.map_cons]
    rw [map_zip3_12 a b c (by simpa using h)]

theorem getElem?_zip3 {α β γ δ} {a : List α} {b : List β} {c : List γ} {d : List δ} {j : Nat}
    {x : α × β × γ × δ} (h : (a.zip (b.zip (c.zip d)))[j]? = some x) :
    a[j]? = some x.1 ∧ b[j]? = some x.2.1 ∧ c[j]? = some x.2.2.1 ∧ d[j]? = some x.2.2.2 := by
  obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.1 h
  obtain ⟨h3, h4⟩ := List.getElem?_zip_eq_some.1 h2
  obtain ⟨h5, h6⟩ := List.getElem?_zip_eq_some.1 h4
  exact ⟨h1, h3, h5, h6⟩


/-- Global `j`'s pointer and block metadata after `GChain` from `Mem.empty` and `FChain`. -/
theorem global_block {gs : List Global} {ps : List Ptr} {mG mC : Mem}
    (hG : GChain Mem.empty gs ps mG) (hF : FChain mG mC) {j : Nat} {gl : Global}
    (hgl : gs[j]? = some gl) : ps[j]? = some ⟨j + 1, 0, []⟩ ∧ ∃ x, mC.meta? (j + 1) = some
      { size := gl.ty.allocSize, align := gl.blockAlign, addr := BitVec.ofNat 64 x,
        kind := (if gl.isConst then .const else .global), space := gl.space,
        region := .all, unnamed := gl.isConst && gl.unnamedAddr, label := false,
        copy := false, startsDead := false, live := .alive } := by
  obtain ⟨hl, hsz, -, hi⟩ := hG.blocks
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hgl
  obtain ⟨hp, x, hpj, hx⟩ := hi j hj
  have h1 : Mem.empty.blocks.size = 1 := rfl
  rw [h1, Nat.add_comm] at hpj hx
  refine ⟨by rw [List.getElem?_eq_getElem hp, hpj], x, ?_⟩
  rw [hF.meta?_old.2 _ (by rw [hsz, h1]; omega), hx]

/-- **`MemInv` after the module initialisation, from a start state `σs`**: `σs` is
paired with the empty memory by `μs`, which maps nothing and has the padding `padF4 m`. Then exactly
the globals are mapped (`MapDesc`), the padding is `padF4 m`, and every Vellvm-only id of `μs` stays
Vellvm-only. -/
theorem memInv_coreG {q : mcfg dtyp} {m : Module} (hM : ModF4 q m) {σs : VState} {μs : MemMap}
    (h0 : MemInv μs σs Mem.empty) (hun0 : ∀ aid, μs.ι.blockOf aid = none) (hpad0 : μs.pad = padF4 m)
    {g0} (hg0 : Memory_stack_frame_stack (state_memory_stack σs) = .Singleton g0)
    {s0 : FusedS} {sD sA : VState}
    {ysD ysG : List AllocE} {ws : List (dtyp × (Z × N) × dvalue)}
    (hS : VSplitG q σs s0 sD sA ysD ysG ws) {ps : List Ptr} {mG mC mI : Mem}
    (hG : GChain Mem.empty m.globals.toList ps mG) (hF : FChain mG mC)
    (hI : (letI : Who := Who.main; IChain mC (m.globals.toList.zip ps) mI)) :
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
    obtain ⟨c, w, -, -, -, hgood, -⟩ := global_init hM μ1.ι hg hgl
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
  -- step 4
  have hsl : (q.m_globals.zip (ysG.zip (m.globals.toList.zip ps))).map (fun x =>
      (x.1.g_typ, (x.2.1.2.1, x.2.1.1), (GInitF4.iniOf x.1).1)) = ws := by
    rw [hS.ws_eq, ← map_zip3_12 q.m_globals ysG (m.globals.toList.zip ps)
      (by simp [hS.lenG, hlenL, hpl]), List.map_map]; rfl
  have hsr : (q.m_globals.zip (ysG.zip (m.globals.toList.zip ps))).map (·.2.2) =
      m.globals.toList.zip ps := by
    rw [show (fun x : global dtyp × AllocE × Global × Ptr => x.2.2) =
      Prod.snd ∘ Prod.snd from rfl, ← List.map_map, List.map_snd_zip (by simp [hS.lenG, hlenL, hpl]),
      List.map_snd_zip (by simp [hS.lenG, hlenL, hpl])]
  letI : Who := Who.main
  have h4 := stores_loop (μ := μ2) (m0 := mC) _ h3 rfl (by rw [hsl]; exact hS.stores)
    (by rw [hsr]; exact hI) (by
      rintro ⟨g, y, gl, p⟩ hx
      obtain ⟨j, hxj⟩ := List.mem_iff_getElem?.1 hx
      obtain ⟨hg, hyj, hgl, hpj⟩ := getElem?_zip3 hxj
      dsimp only at hg hyj hgl hpj ⊢
      obtain ⟨hpj', xk, hk⟩ := global_block hG hF hgl
      rw [hpj, Option.some.injEq] at hpj'; subst hpj'
      obtain ⟨g', hg', hsz⟩ := hy j _ _ hyj hgl
      rw [hg] at hg'; cases hg'
      obtain ⟨c, w, hc, hev, hvr, hgood, hadm⟩ := global_init hM μ2.ι hg hgl
      have hb : (ps.map (·.blk))[j]? = some (j + 1) := by
        rw [List.getElem?_map, hpj]; rfl
      obtain ⟨hι, hs⟩ := extendAll_fwd (μ := μ1) hnd hyj hb
      rw [← hμ2] at hι hs
      refine ⟨c, w, _, hc, hev, hvr, hgood, hadm, ?_, hk, rfl, ?_, ?_, ?_, ?_⟩
      · rw [hpj] at hpj; exact hι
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

/-- **`MemInv` after the module initialisation** (module docstring): exactly the globals are
mapped (`MapDesc`), the padding is `padF4 m`, and `build_main_args`' ids 1 and 2 stay
Vellvm-only. `memInv_coreG` from `a4` (`entry_a4`). -/
theorem memInv_core {q : mcfg dtyp} {m : Module} (hM : ModF4 q m) {s0 : FusedS} {sD sA : VState}
    {ysD ysG : List AllocE} {ws : List (dtyp × (Z × N) × dvalue)}
    (hS : VSplit q s0 sD sA ysD ysG ws) {ps : List Ptr} {mG mC mI : Mem}
    (hG : GChain Mem.empty m.globals.toList ps mG) (hF : FChain mG mC)
    (hI : (letI : Who := Who.main; IChain mC (m.globals.toList.zip ps) mI)) :
    ∃ μ, MemInv μ s0.1 mI ∧ MapDesc q ysG μ ∧ μ.pad = padF4 m ∧
      VOnly μ.ι μ.vo (N.ofNat 1) ∧ VOnly μ.ι μ.vo (N.ofNat 2) := by
  obtain ⟨μ0, h0, hun0, hpad0, hv01, hv02, g0, hg0⟩ := entry_a4 (padF4 m)
  obtain ⟨μ, h1, h2, h3, h4⟩ := memInv_coreG hM h0 hun0 hpad0 hg0 hS.toVSplitG hG hF hI
  exact ⟨μ, h1, h2, h3, h4 _ hv01, h4 _ hv02⟩

end Equiv.Ops.MemInvInitF4
