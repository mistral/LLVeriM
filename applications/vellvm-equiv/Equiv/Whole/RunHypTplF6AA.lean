import Equiv.Whole.RunHypTplF6
import Equiv.Whole.AAStmtProvisional

/-!
# The run-invariant template at `AddrAdmissibleAA`

The template `RunHypTplF6` gives `RunHypF6 p` from a table and per-head clause facts `HeadOk`. The AA
headline's premise (`F6FullAA.RunHypF6AA`) has `RunHypF6X (AddrAdmissibleAA p) p` in place
of `RunHypF6 p`: the only change is `BadPlace` → `F6OracleAA.BadPlaceAA` (the `malloc` arm accepts a
relocated block). This file is the template's packing step at that premise, plus the head facts at
the library calls (`malloc`, `free`) that the witnesses of the AA route contain:

* `HeadOkAA`: `HeadOk` with `placeAA : ¬ BadPlaceAA` in place of `place`.
  `HeadOkAA.ofHeadOk` (`badPlaceAA_imp`) and `HeadOkAA.ofNoCall` (at a non-call head, `BadPlaceAA`
  and `BadPlace` agree: `headMalloc` is `none`).
* `HeadOkAA.ofLibCall`: at a call of a global `@s` that is not a memory intrinsic (`memIntr? s =
  none`) and is unbound in Vellvm's global environment (`build_global_environment` binds no
  intrinsic declaration: `IntrUnbound`), every clause but `BadPlaceAA`, `BadBoundMalloc` and
  `BadFree` holds outright: the access and op clauses need a `load`/`store`/`gep`/`alloca`/`ptrtoint`
  /`icmp` head, `BadIntrAccess` a memory intrinsic, and `BadPutsByte`/`BadUnnamedPuts` an
  evaluation of the callee (`not_evalTo_global`: reading an unbound global raises).
  `HeadOkAA.ofMalloc` (`free` arm outright) and `HeadOkAA.ofFree` (`malloc` arms outright) are its two
  instances.
* `unbound_of_reach6`: on a `Reach6` position, an intrinsic declaration of `lower p` is unbound,
  given `IntrUnbound` at the entry (`VPre`) state (`PrefixLockLegEntry.intrUnbound_of_vpre` gives it
  on F4 programs); `Reach6` keeps the global environment.
* `runHypF6X_AA_of_headOk`, `runHypF6X_AA_of_tpl`: `RunHypF6X (AddrAdmissibleAA p) p` from
  `HeadOkAA` at every reached position (resp. at every table position) and `AddrAdmissible`'s
  module-initialisation half (verbatim in `AddrAdmissibleAA`).

No shared statement changes. Standard axioms only.
-/

namespace Equiv.Whole.RunHypTplF6AA
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.RunHypTplF6
open Equiv.Whole.F6OracleAA (BadPlaceAA badPlaceAA_imp)
open Equiv.Whole.AAStmtProvisional (not_badPlace_of_not_badPlaceAA)
open Equiv.Whole.F6FullAA (AddrAdmissibleAA)
open Equiv.Whole.RunHypF3Ctl (not_badInbounds_of_head not_badBound_of_head not_badAlign_of_none
  not_badAccess_of_none)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-! ## `HeadOk` with `BadPlaceAA` -/

/-- **The run clauses at a head, AA form**: `RunHypTplF6.HeadOk` with `BadPlaceAA` (`placeAA`) in
place of `BadPlace`. -/
structure HeadOkAA (q : mcfg dtyp) (F : FTab) (x : VPos) : Prop where
  bad : ¬ RunHypF3.Bad F (GlueF4.withLogG q x)
  constWrite : ¬ GlueF4.BadConstWrite q F x
  placeAA : ¬ BadPlaceAA F x
  storeRange : ¬ BadStoreRange F x
  ptrIntRange : ¬ BadPtrIntRange F x
  wild : ¬ BadWild F x
  unnamed : ¬ BadUnnamedObs q F x
  dangling : ¬ BadDangling F x
  ptrMix : ¬ BadPtrMix F x
  inbWild : ¬ BadInboundsWild F x
  boundMalloc : ¬ GlueF4.BadBoundMalloc F x
  putsByte : ¬ GlueF4.BadPutsByte F x
  intrAccess : ¬ GlueF4.BadIntrAccess q F x
  free : ¬ GlueF4.BadFree F x

/-- `HeadOk` gives `HeadOkAA` (`BadPlaceAA` implies `BadPlace`). -/
theorem HeadOkAA.ofHeadOk {q : mcfg dtyp} {F : FTab} {x : VPos} (h : HeadOk q F x) :
    HeadOkAA q F x :=
  ⟨h.bad, h.constWrite, fun b => h.place (badPlaceAA_imp b), h.storeRange, h.ptrIntRange, h.wild,
    h.unnamed, h.dangling, h.ptrMix, h.inbWild, h.boundMalloc, h.putsByte, h.intrAccess, h.free⟩

/-- A non-call head has no `malloc` head. -/
theorem headMalloc_none_of_noCall {x : VPos} (h : ∀ i c, x.top.code = i :: c → isCall i = false) :
    GlueF4.headMalloc x = none := by
  unfold GlueF4.headMalloc
  split
  · rename_i heq; exact absurd heq (head_noCall h _ _ _ _ _ _ _ _)
  · rfl

/-- **`HeadOkAA` at a non-call head** from its ten non-call clauses (`HeadOk.ofNoCall`; at a non-call
head `BadPlaceAA` is `BadPlace`). -/
theorem HeadOkAA.ofNoCall {q : mcfg dtyp} {F : FTab} {x : VPos}
    (h : ∀ i c, x.top.code = i :: c → isCall i = false)
    (bad : ¬ RunHypF3.Bad F (GlueF4.withLogG q x)) (constWrite : ¬ GlueF4.BadConstWrite q F x)
    (placeAA : ¬ BadPlaceAA F x) (storeRange : ¬ BadStoreRange F x)
    (ptrIntRange : ¬ BadPtrIntRange F x) (wild : ¬ BadWild F x) (unnamed : ¬ BadUnnamedObs q F x)
    (dangling : ¬ BadDangling F x) (ptrMix : ¬ BadPtrMix F x) (inbWild : ¬ BadInboundsWild F x) :
    HeadOkAA q F x :=
  HeadOkAA.ofHeadOk (HeadOk.ofNoCall h bad constWrite
    (not_badPlace_of_not_badPlaceAA placeAA (headMalloc_none_of_noCall h)) storeRange ptrIntRange
    wild unnamed dangling ptrMix inbWild)

/-! ## Library-call heads -/

section Unbound
open Vellvm.Semantics.EOU Vellvm.Semantics.Handlers.Intrinsics

/-- A read of an unbound global is stuck (`handle_global` raises). The proof is
`FnF4AggI64RunHypPuts.VRun_gread_none`'s, restated here to keep this file's imports small. -/
theorem VRun_gread_none (ctx : CallE ~> CFGtop) {R : Type} (x : raw_id) (k : dvalue → CFGtop R)
    (s : FusedS) (h : Maps.lookup x (globals s) = none) :
    Equiv.Whole.FnF4Examples.RecurseRH.StuckV (VRun ctx (Vis (glE (GlobalRead x)) k) s) := by
  obtain ⟨m, ls, g⟩ := s
  simp only [globals] at h
  simp only [VRun, glE, interp_mcfg, interp_intrinsics, interp_mrec_vis_inr, interp_vis, interp_tau,
    interp_state_vis, interp_state_tau, subevent, ReSum.resum, interp_intrinsics_h, case_,
    Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, fused_global, on_genv,
    ITree.bind_eq, ITree.pure_eq, bind_ret_l, bind_vis, bind_bind, unfold_trigger]
  simp only [Vellvm.Semantics.Handlers.handle_global_debug, Vellvm.Semantics.Handlers.handle_global,
    Vellvm.Semantics.Handlers.update_globals_ref, h, ITree.pure_eq, ITree.bind_eq, bind_ret_l,
    ITree.stateT_bind_app, ITree.stateT_pure_app]
  simp only [raise, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis]
  refine ⟨_, _, _, ?_, rfl⟩; intro x; exact nomatch x

/-- **An unbound global evaluates to no value** (`FnF4AggI64RunHypPuts.not_evalTo_global`). -/
theorem not_evalTo_global {F : FTab} {s : FusedS} {x : raw_id} {v : dvalue}
    (h : Maps.lookup x (globals s) = none) : ¬ EvalTo F none (EXP_Ident (ID_Global x)) s v := by
  intro he
  have h1 := he (VRunner (mcfg_ctx F) Unit) rfl (fun _ => Ret ())
  simp only [VRunner, Equiv.Sim.Call.denote_exp'_global, bind_vis, bind_ret_l, VRun_ret] at h1
  obtain ⟨X, e, k, -, hst⟩ := VRun_gread_none (mcfg_ctx F) x (fun _ => Ret ()) s h
  rw [hst] at h1
  exact Equiv.Whole.GlueExamples.TauTo_ret_vis h1 (.refl _)

end Unbound

section LibCall
variable {q : mcfg dtyp} {F : FTab} {x : VPos} {iid : instr_id} {dt : dtyp} {s : string}
  {args : List ((dtyp × exp dtyp) × List param_attr)} {anns : List (annotation dtyp)}
  {obs : List (operand_bundle dtyp)} {md : List (metadata dtyp)} {c : code dtyp}

/-- **`HeadOkAA` at a library call** `call @s(args)`: if `@s` is not a memory intrinsic and is
unbound in Vellvm's global environment (an intrinsic declaration: `IntrUnbound`), every clause but
`BadPlaceAA`, `BadBoundMalloc` and `BadFree` holds outright. -/
theorem HeadOkAA.ofLibCall
    (hc : x.top.code = ((iid, INSTR_Call (dt, EXP_Ident (ID_Global (Name s))) args anns obs), md) :: c)
    (hg : Maps.lookup (Name s) (globals x.st) = none) (hmem : Equiv.Corr.memIntr? s = none)
    (placeAA : ¬ BadPlaceAA F x) (boundMalloc : ¬ GlueF4.BadBoundMalloc F x)
    (free : ¬ GlueF4.BadFree F x) : HeadOkAA q F x := by
  have hA : headAccess x = none := by unfold headAccess; rw [hc]; cases iid <;> rfl
  have hA' : headAccess (GlueF4.withLogG q x) = none := hA
  have hM : GlueF4.headMemIntr x = none := by unfold GlueF4.headMemIntr; rw [hc]; simp [hmem]
  have hS : GlueF4.headStore x = none := by unfold GlueF4.headStore; rw [hc]; cases iid <;> rfl
  have hO : headAccessOps x = [] := by unfold headAccessOps; rw [hA, hM]; rfl
  have hAO : headAddrObs x = [] := by unfold headAddrObs; rw [hc]
  have hnoF : ∀ (iid' : instr_id) (dt' : dtyp) (f' : exp dtyp) (t' : dtyp) (e' : exp dtyp)
      (pa' : List param_attr) (anns' : List (annotation dtyp)) (obs' : List (operand_bundle dtyp))
      (md' : List (metadata dtyp)) (c' : code dtyp) (fv : dvalue),
      x.top.code = ((iid', INSTR_Call (dt', f') [((t', e'), pa')] anns' obs'), md') :: c' →
      ¬ EvalTo F none f' x.st fv := by
    intro iid' dt' f' t' e' pa' anns' obs' md' c' fv hc' hf
    rw [hc] at hc'
    simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Call.injEq] at hc'
    obtain ⟨⟨⟨-, ⟨-, rfl⟩, -⟩, -⟩, -⟩ := hc'
    exact not_evalTo_global hg hf
  refine ⟨?_, ?_, placeAA, ?_, ?_, ?_, ?_, ?_, ?_, ?_, boundMalloc, ?_, ?_, free⟩
  · rintro (b | b | b | b)
    · exact not_badAccess_of_none hA' b
    · exact not_badInbounds_of_head (x := GlueF4.withLogG q x) hc (by intros; simp) b
    · exact not_badAlign_of_none hA' b
    · exact not_badBound_of_head (x := GlueF4.withLogG q x) hc (by intros; simp) b
  · rintro ⟨t, du, e, v, gv, addr, gaddr, aid, g, h1, -⟩; rw [hS] at h1; cases h1
  · rintro ⟨id, t, ev, pa, anns', md', c', v, a, h1, -⟩; rw [hc] at h1; simp at h1
  · rintro ⟨id, t, e, sz, md', c', a, h1, -⟩; rw [hc] at h1; simp at h1
  · rintro ⟨o, a, h1, -⟩; rw [hO] at h1; cases h1
  · rintro (⟨o, v, cc, aid, h1, -⟩ | ⟨t, k, du, e, v, a, j, mb, aid', pp, idx, cc, aid, h1, -⟩ |
      ⟨iid', dt', f', t', e', pa', anns', obs', md', cc, fv, sp, k, aid', pp, idx, c0, aid, h1, h2, -⟩)
    · rw [hAO] at h1; cases h1
    · rw [hA] at h1; cases h1
    · exact hnoF _ _ _ _ _ _ _ _ _ _ _ h1 h2
  · rintro ⟨o, v, cc, aid, h1, -⟩; rw [hO] at h1; cases h1
  · rintro (⟨bs, ⟨id, t, du, e, anns', md', cc, b, o, h1, -⟩, -⟩ |
      ⟨bs, ⟨id, t, du, e, anns', md', cc, b, o, h1, -⟩, -⟩) <;> rw [hc] at h1 <;> simp at h1
  · rintro ⟨id, fl, t, du, e, idxs, md', c', a, vs, steps, h1, -⟩; rw [hc] at h1; simp at h1
  · rintro ⟨iid', dt', f', t', e', pa', anns', obs', md', cc, fv, sp, k, d, h1, h2, -⟩
    exact hnoF _ _ _ _ _ _ _ _ _ _ _ h1 h2
  · rintro ⟨i, args', a, w, tl, el, lv, lb, v, addr, aid, h1, -⟩; rw [hM] at h1; cases h1

/-- **`HeadOkAA` at a `malloc` call**: `HeadOkAA.ofLibCall`, with `BadFree` outright (`malloc` is
not `free`). -/
theorem HeadOkAA.ofMalloc
    (hc : x.top.code = ((iid, INSTR_Call (dt, EXP_Ident (ID_Global (Name (string% "malloc")))) args
      anns obs), md) :: c)
    (hg : Maps.lookup (Name (string% "malloc")) (globals x.st) = none)
    (placeAA : ¬ BadPlaceAA F x) (boundMalloc : ¬ GlueF4.BadBoundMalloc F x) : HeadOkAA q F x := by
  refine HeadOkAA.ofLibCall hc hg (by decide +kernel) placeAA boundMalloc ?_
  rintro ⟨t, e, v, addr, h1, -⟩
  unfold GlueF4.headFree at h1
  rw [hc] at h1
  split at h1
  · rename_i heq
    simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Call.injEq] at heq
    obtain ⟨⟨⟨-, ⟨-, rfl⟩, -⟩, -⟩, -⟩ := heq
    have : GlueF4.isFreeExp (EXP_Ident (ID_Global (Name (string% "malloc")))) = false := by
      decide +kernel
    rw [this] at h1; cases h1
  · cases h1

/-- **`HeadOkAA` at a `free` call**: `HeadOkAA.ofLibCall`, with `BadPlaceAA` and `BadBoundMalloc`
outright (`free` is not `malloc`: no `malloc` head). -/
theorem HeadOkAA.ofFree
    (hc : x.top.code = ((iid, INSTR_Call (dt, EXP_Ident (ID_Global (Name (string% "free")))) args
      anns obs), md) :: c)
    (hg : Maps.lookup (Name (string% "free")) (globals x.st) = none)
    (free : ¬ GlueF4.BadFree F x) : HeadOkAA q F x := by
  have hm : GlueF4.headMalloc x = none := by
    unfold GlueF4.headMalloc
    rw [hc]
    split
    · rename_i heq
      simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Call.injEq] at heq
      obtain ⟨⟨⟨-, ⟨-, rfl⟩, -⟩, -⟩, -⟩ := heq
      have : GlueF4.isMallocExp (EXP_Ident (ID_Global (Name (string% "free")))) = false := by
        decide +kernel
      rw [this]; rfl
    · rfl
  refine HeadOkAA.ofLibCall hc hg (by decide +kernel) ?_ ?_ free
  · rintro (⟨id, t, anns', md', c', n, tl, al, h1, -⟩ | ⟨t, e, v, vb, h1, -⟩)
    · rw [hc] at h1; simp at h1
    · rw [hm] at h1; cases h1
  · rintro ⟨t, e, v, vb, h1, -⟩; rw [hm] at h1; cases h1

end LibCall

/-- **On a `Reach6` position, an intrinsic declaration of `lower p` is unbound**, given
`IntrUnbound` at the entry state (`VPre`; on F4 programs `PrefixLockLegEntry.intrUnbound_of_vpre`).
`Reach6`'s steps keep the global environment. -/
theorem unbound_of_reach6 {p : Equiv.Fragment.Prog}
    (hIU : ∀ s0, Equiv.Ops.MemInvInitF4.VPre (lower p) s0 →
      Equiv.Whole.UBFreeF4Converse4.IntrUnbound (lower p) s0.2.2)
    {F : FTab} {x : VPos} (hR : Reach6 p F x) {d : declaration dtyp} (hd : d ∈ (lower p).m_declarations)
    (hi : Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name d) = true) :
    Maps.lookup (dc_name d) (globals x.st) = none := by
  obtain ⟨fv, a, s0, x0, -, he, hs, -, -, -, hV, -⟩ := hR
  have hg : x.st.2.2 = s0.2.2 :=
    hs.vsteps4.genv_eq.trans (GlueF4.vMainEntry_genv_eq he)
  simp only [globals]; rw [hg]
  exact hIU s0 hV d hd hi

/-! ## Packing -/

/-- **`RunHypF6X (AddrAdmissibleAA p) p` from per-position head facts** (`runHypF6_of_headOk` at
`HeadOkAA`): `HeadOkAA` at every reached position and the module-initialisation half. -/
theorem runHypF6X_AA_of_headOk {p : Equiv.Fragment.Prog}
    (hok : ∀ F x, Reach6 p F x → HeadOkAA (lower p) F x)
    (hInit : ∀ F fv a s0 x0, TauTo (Equiv.Whole.runV p)
      (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv a) s0) mainK) →
      VMainEntry (lower p) F fv a s0 x0 → GlueF4.PinF4 (lower p) F s0 a →
      ¬ BadPlaceInit (lower p) s0) :
    RunHypF6X (AddrAdmissibleAA p) p :=
  ⟨⟨fun F x h => (hok F x h).bad, fun F x h => (hok F x h).constWrite,
      fun F x h => (hok F x h).boundMalloc, fun F x h => (hok F x h).putsByte,
      fun F x h => (hok F x h).intrAccess, fun F x h => (hok F x h).free⟩,
    ⟨hInit, fun F x h => (hok F x h).placeAA⟩,
    fun F x h => ⟨(hok F x h).storeRange, (hok F x h).ptrIntRange⟩,
    fun F x h => (hok F x h).wild, fun F x h => (hok F x h).unnamed, fun F x h => (hok F x h).dangling,
    fun F x h => (hok F x h).ptrMix, fun F x h => (hok F x h).inbWild⟩

/-- **`RunHypF6X (AddrAdmissibleAA p) p` from the template** (`runHypF6_of_tpl` at `HeadOkAA`). -/
theorem runHypF6X_AA_of_tpl {p : Equiv.Fragment.Prog} (L : Layout p)
    (I : block dtyp → Nat → VPos → Prop)
    (hR : ∀ F x, Reach6 p F x → TInv L I x)
    (hH : ∀ F x (b : block dtyp) (k : Nat), Reach6 p F x → b ∈ L.bs → x.callers = [] →
      x.top.code = b.blk_code.drop k → I b k x → HeadOkAA (lower p) F x)
    (hInit : ∀ F fv a s0 x0, TauTo (Equiv.Whole.runV p)
      (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv a) s0) mainK) →
      VMainEntry (lower p) F fv a s0 x0 → GlueF4.PinF4 (lower p) F s0 a →
      ¬ BadPlaceInit (lower p) s0) :
    RunHypF6X (AddrAdmissibleAA p) p :=
  runHypF6X_AA_of_headOk (fun F x hx =>
    let ⟨hc, _, b, hb, k, _, hcode, hIk⟩ := hR F x hx
    hH F x b k hx hb hc hcode hIk) hInit

end Equiv.Whole.RunHypTplF6AA
