import Equiv.Whole.PrefixLockExactThread
import Equiv.Whole.UBFreeF4VPOCtxReach
import Equiv.Whole.PrefixLockRealCallPrem
import Equiv.Whole.KVPostCallPost

/-!
# `ctxE_lock`: the E context at the lock's positions

Proves `PrefixLockExactThread.ctxE_lock_stmt`.
- **`VPOCtx`**: `vpoCtx_reach4` at the `Reach4` position `x`, moved across `SimPos`.
  `VPOCtx` reads only the top frame, the state and the callers' frames and states, and `SimPos`/`CallersSim`
  keep all of these.
- **`KVPostRet`** (from `KVPost` by `kvPostRet_of_kvPost`) of the lock's head caller: its continuation is *literally* the call instruction's `callPost`
  (`kont_eq_callPost`), so a run of it from `.inr v` is `callWrite` (`VRun_call_post`).
  `CallerSim` pins the caller's `kV` only through a `CallPrem`, i.e. a `TauTo` under every runner. To get
  the continuation itself, `GRunner` refines `NRunner`'s weight trick (`ghost_on_walk`). It gives `A + 1`
  extra silent steps at the one node `g = (Vis (Call …) K, s1)`, *including its continuation*, and also
  when `g` is stuck. A finite walk that misses `g` runs in `A` steps, so `g` is on the walk
  (`kont_on_walk`). At most one call node is on the walk (`call_unique`), so `g` is the call instruction's
  own node (`callInstr_callNode`) and `K = callPost`.

This file only imports `CallPremState.lean`, `PrefixLockDefBmap.lean` and
`PrefixLockRealCallPrem.lean`.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr
open Vellvm.Semantics.Handlers.Stack
open Vellvm.Semantics.Handlers.Memory (memM_interp)
open Equiv.Whole.RunHypF3 (FTab VPos VCaller isCall RunsTo)
open Equiv.Whole.VNormRunner
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

namespace Equiv.Whole.PrefixLockCtxELock

/-! ## A runner that sees one node's continuation -/

section G
variable (ctx : CallE ~> CFGtop) {R : Type} (g : CFGtop R × FusedS) (A : Nat)

open Classical in
/-- The weight: `NRunner`'s with call weight `0`, plus `A + 1` at `g`. -/
noncomputable def wtG (p : CFGtop R × FusedS) : Nat :=
  wt ctx (fun _ _ => 0) p + (if p = g then A + 1 else 0)

open Classical in
/-- The term: `NRunner`'s, but `A + 1` silent steps before `Ret none` at `g`. -/
noncomputable def termG (p : CFGtop R × FusedS) : MCFGbot NOut :=
  if p = g then taus (A + 1) (Ret none) else term p

/-- The run of the walk with `wtG` and `termG`. -/
noncomputable def grun (t : CFGtop R) (s : FusedS) : MCFGbot NOut :=
  runW (nx ctx) (wtG ctx g A) (termG g A) (t, s)

variable {ctx g A}

theorem ne_g_of_callData (hg : ∃ d, callData g.1 = some d) {p : CFGtop R × FusedS}
    (hc : callData p.1 = none) : p ≠ g := by
  rintro rfl; obtain ⟨d, hd⟩ := hg; rw [hc] at hd; cases hd

theorem grun_step (hg : ∃ d, callData g.1 = some d) {t t' : CFGtop R} {s s' : FusedS} {n : Nat}
    (h : nstep0 ctx (t, s) = some (n, (t', s'))) (hc : callData t = none) :
    grun ctx g A t s = taus n (grun ctx g A t' s') := by
  unfold grun
  rw [runW_step (nx ctx) (wtG ctx g A) (termG g A) (p' := (t', s')) (by simp [nx, h])]
  have hne := ne_g_of_callData hg (p := (t, s)) hc
  simp [wtG, wt, h, hc, hne]

theorem grun_stuck (hg : ∃ d, callData g.1 = some d) {t : CFGtop R} {s : FusedS}
    (h : nstep0 ctx (t, s) = none) (hc : callData t = none) :
    grun ctx g A t s = nrun ctx (fun _ _ => 0) t s := by
  unfold grun
  rw [runW_stuck (nx ctx) _ _ (by simp [nx, h]), nrun_stuck ctx _ h]
  simp [termG, ne_g_of_callData hg (p := (t, s)) hc]

theorem grun_call (c : CallE (exc ⊕ dvalue)) (k : exc ⊕ dvalue → CFGtop R) (s : FusedS) (y : exc ⊕ dvalue)
    (s' : FusedS) (h : CallSpec ctx c s y s') :
    TauTo (grun ctx g A (Vis (.inl1 c) k) s) (grun ctx g A (k y) s') := by
  cases c with
  | Call dt cc fv args =>
  have hex : ∃ p : (exc ⊕ dvalue) × FusedS, CallSpec ctx (Call dt cc fv args) s p.1 p.2 := ⟨(y, s'), h⟩
  have hst : nstep0 ctx (Vis (.inl1 (Call dt cc fv args)) k, s) = some (0, (k y, s')) := by
    rw [nstep0_vis]; simp only [evStep]; rw [dif_pos hex]
    obtain ⟨h1, h2⟩ := callSpec_det ctx (Classical.choose_spec hex) h
    rw [h1, h2]
  unfold grun
  rw [runW_step (nx ctx) _ _ (p' := (k y, s')) (by simp [nx, hst])]
  exact tauTo_taus _ _

end G

section GR
variable (ctx : CallE ~> CFGtop) {R : Type} (g : CFGtop R × FusedS) (A : Nat)

theorem nstep0_ub (m : string) (s : FusedS) : nstep0 ctx ((raiseUB m : CFGtop R), s) = none := by
  simp only [raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis]
  rw [nstep0_vis]; rfl

theorem callData_ub (m : string) : callData (raiseUB m : CFGtop R) = none := by
  simp only [raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis]
  rw [callData_vis]; rfl

/-- **The discriminating runner** (`NRunner` with `wtG`/`termG`). Its 11 fields hold as `NRunner`'s
for every node but the call node `g`, which only the call field (by `nstep0`) meets. -/
noncomputable def GRunner (hg : ∃ d, callData g.1 = some d) : Runner R NOut where
  run := grun ctx g A
  tau t s := grun_step hg (nstep0_tau ctx t s) (callData_tau t)
  read x k s v h := .of_eq (by
    refine (grun_step hg (n := 0) ?_ ?_)
    · rw [nstep0_vis]; simp [evStep, lrE, h]
    · rw [callData_vis]; rfl)
  write x v k s := .of_eq (by
    refine (grun_step hg (n := 0) ?_ ?_)
    · rw [nstep0_vis]; simp [evStep, lwE]
    · rw [callData_vis]; rfl)
  gread x k s v h := .of_eq (by
    refine (grun_step hg (n := 0) ?_ ?_)
    · rw [nstep0_vis]; simp [evStep, glE, h]
    · rw [callData_vis]; rfl)
  ub m s := by
    rw [grun_stuck hg (nstep0_ub ctx m s) (callData_ub m)]
    exact nrun_ub ctx _ m s
  ctx := ctx
  call c k s y s' h := grun_call c k s y s' h
  mem e k s σ' x h := .of_eq (by
    refine (grun_step hg (n := 0) ?_ ?_)
    · rw [nstep0_vis]; simp only [evStep, memE]
      rw [dif_pos ⟨(σ', x), h⟩, choose_ret _ h]
    · rw [callData_vis]; rfl)
  intr t f args va fam hf hfam k s σ' x h := .of_eq (by
    refine (grun_step hg (n := 0) ?_ ?_)
    · rw [nstep0_vis]; simp only [evStep, intrE]
      rw [dif_pos ⟨(σ', x), ⟨fam, hf, hfam⟩, h⟩, choose_ret' _ h]
    · rw [callData_vis]; rfl)
  stack e k s ls' x h := .of_eq (by
    refine (grun_step hg (n := 0) ?_ ?_)
    · rw [nstep0_vis]; simp only [evStep, stkE]
      rw [dif_pos ⟨(ls', x), h⟩, choose_ret _ h]
    · rw [callData_vis]; rfl)

end GR

/-! ## The ghost call node, with its continuation, is on the walk -/

section Walk
variable {ctx : CallE ~> CFGtop} {R : Type}

theorem runW_avoid (g : CFGtop R × FusedS) (A : Nat) {p : CFGtop R × FusedS} (h : WFin (nx ctx) p)
    (hav : ∀ r, Reach (nx ctx) p r → r ≠ g) :
    runW (nx ctx) (wtG ctx g A) (termG g A) p = runW (nx ctx) (wt ctx (fun _ _ => 0)) term p := by
  induction h with
  | stop h =>
    rw [runW_stuck (nx ctx) _ _ h, runW_stuck (nx ctx) _ _ h]
    simp [termG, hav _ (.refl _)]
  | step h _ ih =>
    rw [runW_step (nx ctx) _ _ h, runW_step (nx ctx) _ _ h, ih fun r hr => hav r (.step h hr)]
    simp [wtG, hav _ (.refl _)]

/-- `grun` at a call node `g` is at least `A + 1` silent steps. -/
theorem grun_at_g {dt : dtyp} {cc : cconv} {fv : dvalue} {args : List (dtyp × dvalue)}
    {K : exc ⊕ dvalue → CFGtop R} {s1 : FusedS} (A : Nat) :
    ∃ Y, grun ctx (Vis (.inl1 (Call dt cc fv args)) K, s1) A (Vis (.inl1 (Call dt cc fv args)) K) s1 =
      taus (A + 1) Y := by
  unfold grun
  cases hst : nstep0 ctx (Vis (.inl1 (Call dt cc fv args)) K, s1) with
  | none =>
    rw [runW_stuck (nx ctx) _ _ (by simp [nx, hst])]
    exact ⟨Ret none, by simp [termG]⟩
  | some a =>
    obtain ⟨n, q'⟩ := a
    have hn := nstep0_call_zero ctx hst
    subst hn
    rw [runW_step (nx ctx) _ _ (p' := q') (by simp [nx, hst])]
    have hw : wtG ctx (Vis (.inl1 (Call dt cc fv args)) K, s1) A (Vis (.inl1 (Call dt cc fv args)) K, s1) = A + 1 := by
      simp [wtG, wt, hst, callData_vis, callDataE]
    rw [hw]
    exact ⟨_, rfl⟩

/-- **The ghost's node is on the walk**, continuation included: if every runner with handler `ctx`
runs `(t, s)` through `Vis (Call …) K` at `s1`, and the walk is finite, that very node is on it. -/
theorem kont_on_walk {t : CFGtop R} {s s1 : FusedS} {dt : dtyp} {cc : cconv} {fv : dvalue}
    {args : List (dtyp × dvalue)} {K : exc ⊕ dvalue → CFGtop R} (hfin : WFin (nx ctx) (t, s))
    (h : ∀ (r : Runner R NOut), @Eq (CallE ~> CFGtop) r.ctx ctx →
      TauTo (r.run t s) (r.run (Vis (.inl1 (Call dt cc fv args)) K) s1)) :
    Reach (nx ctx) (t, s) (Vis (.inl1 (Call dt cc fv args)) K, s1) := by
  apply Classical.byContradiction
  intro hno
  let g : CFGtop R × FusedS := (Vis (.inl1 (Call dt cc fv args)) K, s1)
  have hg : ∃ d, callData g.1 = some d := ⟨(dt, cc, fv, args), by simp [g, callData_vis, callDataE]⟩
  obtain ⟨A, q, -, -, hrun0⟩ := runW_fin (nx ctx) (wt ctx (fun _ _ => 0)) term hfin
  have hav : ∀ r, Reach (nx ctx) (t, s) r → r ≠ g := fun r hr he => hno (by rw [he] at hr; exact hr)
  have hw := h (GRunner ctx g A hg) rfl
  change TauTo (grun ctx g A t s) (grun ctx g A _ s1) at hw
  obtain ⟨Y, hY⟩ := grun_at_g (ctx := ctx) (dt := dt) (cc := cc) (fv := fv) (args := args) (K := K)
    (s1 := s1) A
  have e0 : grun ctx g A t s = taus A (term q) := by
    unfold grun; rw [runW_avoid g A hfin hav, hrun0]
  rw [e0, hY] at hw
  have hX := term_ne_tau q
  obtain ⟨j, hj, e⟩ := tauTo_taus_inv hX hw
  exact taus_ne_taus_succ hX hj e.symm

end Walk

open Equiv.Whole.NWalkCall (vis_inj) in
/-- **Two call premises of one call share their continuation** when the walk visits at most one call node
(`vstep_call_real`, for `K` too). -/
theorem callPrem_kont_unique {F : FTab} {t : CFGtop Unit} {s s1 s1' : FusedS} {dt dt' : dtyp}
    {cc cc' : cconv} {fv fv' : dvalue} {args args' : List (dtyp × dvalue)} {K K' : exc ⊕ dvalue → CFGtop Unit}
    (hg : CallPrem F t s dt cc fv args K s1) (hr : CallPrem F t s dt' cc' fv' args' K' s1')
    (hfin : NWalkOneCall F t s) : K = K' := by
  have hw := wfin_of_walkLe _ hfin
  have h1 := kont_on_walk (K := K) (s1 := s1) hw fun r hc => by
    have := hg r hc Ret; simpa only [bind_ret_r] using this
  have h2 := kont_on_walk (K := K') (s1 := s1') hw fun r hc => by
    have := hr r hc Ret; simpa only [bind_ret_r] using this
  have he := call_unique (mcfg_ctx F) hfin h1 h2 ⟨_, _, _, rfl⟩ ⟨_, _, _, rfl⟩
  obtain ⟨-, -, hk⟩ := vis_inj (congrArg Prod.fst he)
  exact eq_of_heq hk

/-! ## `KVPost` of a `callPost` continuation -/

open Equiv.Sim.Call (callPost) in
/-- A run of `callPost` from `.inr v` is `callWrite`: the globals stay, and the only new local is `v`.
The caller-record form of `KVPostCallPost.kvPost_callPost`, whose proof it reuses. -/
theorem kVPost_callPost {F : FTab} {c : VCaller} (id : instr_id) (dt : dtyp) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (hK : c.kV = callPost id dt anns md) : Equiv.Whole.UBFreeF4VecPadOnly.KVPost F c := by
  obtain ⟨frm, kV, st⟩ := c
  cases hK
  exact Equiv.Whole.KVPostCallPost.kvPost_callPost F frm st id dt anns md hfa hra hmd

/-! ## A caller's continuation is its call instruction's `callPost` -/

open Equiv.Whole.PrefixLockRealCallPrem (reach_tauTo callInstr_callNode fnName_isName) in
/-- **The continuation pinned by a `CallPrem` of an F4 call instruction is its `callPost`**, given that the
walk of the instruction meets one call node. -/
theorem kont_eq_callPost {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module} {file : String}
    (hs : Equiv.Whole.UBFreeF4.Setting p m file) {F : FTab}
    {d : definition dtyp (cfg dtyp)} (hdm : d ∈ (Equiv.Corr.lower p).m_definitions)
    {vb : block dtyp} (hvb : vb ∈ blks (df_instrs d)) {i : Equiv.Whole.RunHypF3.VInstrT}
    (hiv : i ∈ vb.blk_code) (hi : isCall i = true) {va : Option ptr} {s s1 : FusedS} {dt : dtyp}
    {cc : cconv} {fv : dvalue} {args : List (dtyp × dvalue)} {K : exc ⊕ dvalue → CFGtop Unit}
    (hP : CallPrem F (denote_instr i va) s dt cc fv args K s1)
    (hNW : NWalkOneCall F (denote_instr i va) s) :
    ∃ (id : instr_id) (dt0 : dtyp) (anns : List (annotation dtyp)) (md : List (metadata dtyp)),
      ann_fun_attributes anns = [] ∧ (ann_ret_attributes anns).isEmpty = true ∧
      metadata_range md = none ∧ K = Equiv.Sim.Call.callPost id dt0 anns md := by
  have hD : Equiv.Corr.InF4D (Equiv.Corr.lower p) := Equiv.Corr.lower_F4 p hs.1
  obtain ⟨⟨id, ins⟩, md⟩ := i
  have hok4 := Equiv.Corr.defOkD4_of_f4frD hD hdm
  simp only [Equiv.Corr.defOkD4, Bool.and_eq_true, List.all_eq_true] at hok4
  have hb := hok4.1.1.2 vb hvb
  simp only [Equiv.Corr.blockOkD4, Bool.and_eq_true, List.all_eq_true] at hb
  have hmdp := (hb.1.2 _ hiv).2
  have hmd := Equiv.Whole.RelF4.LibInv.metadata_range_posOnly md hmdp
  cases ins with
  | INSTR_Call fn as anns obs =>
    have hok := Equiv.Corr.callOkD4_of_f4frD hD hdm hvb hiv ⟨fn, as, anns, obs, rfl⟩
    obtain ⟨q, hr, hcd, -⟩ := ghost_on_walk_of_prem (wfin_of_walkLe _ hNW) hP
    unfold Equiv.Corr.callOkD4 at hok
    split at hok
    · rename_i dt0 f args0 anns0 obs0 heq
      cases heq
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hok
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hnm, -⟩, rfl⟩, hargs⟩, hanns0⟩, -⟩, -⟩, -⟩, -⟩ := hok
      have hanns : anns.all (fun | ANN_tail Tail | ANN_tail Notail => true | _ => false) = true := by
        rw [List.all_eq_true] at hanns0 ⊢
        intro a ha; have h1 := hanns0 a ha
        cases a <;> first | rfl | (simp at h1) | skip
        all_goals (rename_i t; cases t <;> first | rfl | exact h1)
      have hfa := Equiv.Sim.Call.ann_fun_attributes_tail anns hanns
      have hra : (ann_ret_attributes anns).isEmpty = true := by
        rw [Equiv.Sim.Call.ann_ret_attributes_tail anns hanns]; rfl
      obtain ⟨sn, rfl⟩ := fnName_isName hs (List.contains_iff_mem.1 hnm)
      obtain ⟨c', hrc, hc2, fv', vs, -, hc1⟩ := callInstr_callNode (mcfg_ctx F) _ id dt0 (Name sn) as anns md
        va s hargs hfa q hr (callData_isCall hcd)
      refine ⟨id, dt0, anns, md, hfa, hra, hmd, ?_⟩
      have hP' : CallPrem F (denote_instr ((id, INSTR_Call (dt0, EXP_Ident (ID_Global (Name sn))) as anns []), md) va)
          s dt0 (anns_cconv anns) fv' vs (Equiv.Sim.Call.callPost id dt0 anns md) s := by
        intro T O r hctx k
        have := reach_tauTo r hctx k hrc
        rw [hc1, hc2, bind_vis] at this
        exact this
      exact callPrem_kont_unique hP hP' hNW
    · cases hok
  | _ => simp [isCall] at hi

/-! ## Moving `VPOCtx` across `SimPos` -/

open Equiv.Whole.UBFreePrefixLockProofF4 (CallerSim CallersSim SimPos)

theorem callersSim_frames {F : FTab} : ∀ {cs cs' : List VCaller}, CallersSim F cs cs' →
    cs.map (fun c => (c.frm, c.st)) = cs'.map (fun c => (c.frm, c.st))
  | [], [], _ => rfl
  | c :: cs, c' :: cs', h => by
    obtain ⟨⟨hf, hs, -⟩, h⟩ := h
    simp only [List.map_cons, hf, hs, callersSim_frames h]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem frames_eq {F : FTab} {x z : VPos} (h : SimPos F x z) :
    Equiv.Whole.UBFreeF4VecPadOnly.frames x = Equiv.Whole.UBFreeF4VecPadOnly.frames z := by
  obtain ⟨ht, hst, -, hc⟩ := h
  have := congrArg (List.map fun (a : Equiv.Whole.RunHypF3.VFrm × FusedS) => (a.1.bmap, a.2))
    (callersSim_frames hc)
  simp only [List.map_map] at this
  simp only [Equiv.Whole.UBFreeF4VecPadOnly.frames, ht, hst]
  exact congrArg _ this

theorem callersSim_mem {F : FTab} : ∀ {cs cs' : List VCaller}, CallersSim F cs cs' →
    ∀ c' ∈ cs', ∃ c ∈ cs, c.frm = c'.frm
  | [], [], _ => by simp
  | c :: cs, c' :: cs', h => by
    obtain ⟨⟨hf, -, -⟩, h⟩ := h
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨c, List.mem_cons_self, hf⟩
    · obtain ⟨a, ha, e'⟩ := callersSim_mem h e he
      exact ⟨a, List.mem_cons_of_mem _ ha, e'⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-- `VPOCtx` reads the top frame, the state and the callers' frames and states, which `SimPos` keeps. -/
theorem vpoCtx_simPos {q : mcfg dtyp} {F : FTab} {x z : VPos} (hv : Equiv.Whole.UBFreeF4VecPadOnly.VPOCtx q x)
    (h : SimPos F x z) : Equiv.Whole.UBFreeF4VecPadOnly.VPOCtx q z where
  f4 := hv.f4
  elem := hv.elem
  defs := by
    intro fs hfs; rw [← frames_eq h] at hfs; exact hv.defs fs hfs
  suffix := by
    refine ⟨h.1 ▸ hv.suffix.1, fun c' hc' => ?_⟩
    obtain ⟨c, hc, he⟩ := callersSim_mem h.2.2.2 c' hc'
    obtain ⟨b, pre, i, h1, h2, h3⟩ := hv.suffix.2 c hc
    exact ⟨b, pre, i, he ▸ h1, he ▸ h2, h3⟩
  globs := by
    intro g hg; rw [← h.2.1]; exact hv.globs g hg
  term := h.1 ▸ hv.term

/-! ## `ctxE_lock` -/

open Equiv.Whole.UBFreeF4VecPadOnly (vpoCtx_reach4 DefTerm) in
/-- **`ctxE_lock_stmt`**. -/
theorem ctxE_lock : Equiv.Whole.PrefixLockExactThread.ctxE_lock_stmt := by
  intro p m file F x z hs hK hx hsim
  have hE := hK.2.2.2.2.2.1
  refine ⟨vpoCtx_simPos (vpoCtx_reach4 hs hE hx) hsim, fun c' cs' hz => ?_, ?_⟩
  rotate_left
  · -- `LibTable` at `z.st = x.st`: `PinF4`'s, carried along `VSteps4` (`reach4_libTable`)
    rw [← hsim.2.1]
    obtain ⟨_, _, _, _, _, he, hvs, _, _, _, hP⟩ := hx
    rw [Equiv.Whole.GlueF4.VSteps4.genv_eq hvs |>.trans (Equiv.Whole.GlueF4.vMainEntry_genv_eq he)]
    exact hP.2.2.1
  obtain ⟨-, -, -, hcs⟩ := hsim
  rw [hz] at hcs
  rcases hxc : x.callers with _ | ⟨c, cs⟩
  · rw [hxc] at hcs; exact hcs.elim
  rw [hxc] at hcs
  obtain ⟨⟨hf, hst, b, pre, i, dt, cc, fv, args, hb, hbc, -, hP', hNW⟩, -⟩ := hcs
  have hcm : c ∈ x.callers := by rw [hxc]; exact List.mem_cons_self
  obtain ⟨d, hdm, hbm⟩ := ((Equiv.Whole.UBFreeF4VecPadOnly.Reach4.defTerm hx).2 c hcm).1
  obtain ⟨b', pre', i', hb', hbc', hi'⟩ := (Equiv.Whole.PrefixLockCodeSuffix.Reach4.codeSuffix hx).2 c hcm
  rw [hb] at hb'; cases hb'
  obtain ⟨rfl, -⟩ := Equiv.Whole.PrefixLockCodeSuffix.site_unique hbc hbc'
  rw [hbm] at hb
  have hvb := Equiv.Whole.RunHypF3NoMem.mem_of_find_ocfg_map hb
  have hiv : i ∈ b.blk_code := by rw [hbc]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨id, dt0, anns, md, hfa, hra, hmd, hK⟩ := kont_eq_callPost hs hdm hvb hiv hi' hP' hNW
  exact Equiv.Whole.UBFreeF4VecPadOnly.kvPostRet_of_kvPost _ _ (kVPost_callPost id dt0 anns md hfa hra hmd hK)

end Equiv.Whole.PrefixLockCtxELock
