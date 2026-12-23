import Equiv.Whole.CallPremState

/-!
# The call data of an F4 call head

For `callArity_reach4`.
`callPrem_data` strengthens `CallPremState.callPrem_state`: at a `Reach4` position whose head `i` is
a call, every `CallPrem` from `denote_instr i` and `x.st` has call-time state `x.st`, `i` is a direct
call `@f` without operand bundles, its arguments are `callArgs as dvs` with one value per argument,
and `fv` is `@f`'s global.

Proof. `SWQ ctx s Q t` is `CallPremState.SW` with a postcondition `Q` on the value `t` returns, and
a deterministic read (`det`, a global or local read returns the bound value) or a stuck event
(`stuck`). `SWQ.reach` gives a reached call node past the prefix together with `Q` of the prefix's
value. Then as `callPrem_state`, with `call_unique` identifying the call nodes.
-/
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr
open Equiv.Whole.RunHypF3 (FTab)
open Equiv.Whole.VNormRunner
open Equiv.Whole.NWalkCall (IsCall NFin isCall_call not_isCall_ret not_isCall_tau not_isCall_vis)
open Equiv.Whole.CallPremState (SW)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

namespace Equiv.Whole.CallPremData

section
variable (ctx : CallE ~> CFGtop) (s : FusedS)

/-- `SW` with a postcondition on the returned value. -/
inductive SWQ {X : Type} (Q : X → Prop) : CFGtop X → Prop where
  | ret (r : X) : Q r → SWQ Q (Ret r)
  | tau {t : CFGtop X} : SWQ Q t → SWQ Q (Tau t)
  | vis {Y : Type} (e : CFGEtop Y) (k : Y → CFGtop X) :
      (∀ c : CallE Y, e ≠ .inl1 c) →
      (∀ {R : Type} (k' : Y → CFGtop R) (n : Nat) (q : CFGtop R × FusedS),
        evStep ctx e k' s = some (n, q) → q.2 = s) →
      (∀ y, SWQ Q (k y)) → SWQ Q (Vis e k)
  | det {Y : Type} (e : CFGEtop Y) (k : Y → CFGtop X) (v : Y) :
      (∀ c : CallE Y, e ≠ .inl1 c) →
      (∀ {R : Type} (k' : Y → CFGtop R) (n : Nat) (q : CFGtop R × FusedS),
        evStep ctx e k' s = some (n, q) → q = (k' v, s)) →
      SWQ Q (k v) → SWQ Q (Vis e k)
  | stuck {Y : Type} (e : CFGEtop Y) (k : Y → CFGtop X) :
      (∀ c : CallE Y, e ≠ .inl1 c) →
      (∀ {R : Type} (k' : Y → CFGtop R), evStep ctx e k' s = none) → SWQ Q (Vis e k)

variable {ctx s}

theorem SWQ.of_SW {X : Type} {t : CFGtop X} (h : SW ctx s t) : SWQ ctx s (fun _ => True) t := by
  induction h with
  | ret r => exact .ret r trivial
  | tau _ ih => exact .tau ih
  | vis e k he hs _ ih => exact .vis e k he hs ih

theorem SWQ.bind {X Y : Type} {Q : X → Prop} {Q' : Y → Prop} {t : CFGtop X} {k : X → CFGtop Y}
    (ht : SWQ ctx s Q t) (hk : ∀ x, Q x → SWQ ctx s Q' (k x)) : SWQ ctx s Q' (ITree.bind t k) := by
  induction ht with
  | ret r hr => rw [bind_ret_l]; exact hk r hr
  | tau _ ih => rw [bind_tau]; exact .tau ih
  | vis e k' he hs _ ih => rw [bind_vis]; exact .vis _ _ he hs ih
  | det e k' v he hs _ ih => rw [bind_vis]; exact .det _ _ v he hs ih
  | stuck e k' he hn => rw [bind_vis]; exact .stuck _ _ he hn

/-- **The walk through an `SWQ` prefix**: a call node reached from `bind A k` at `s` is reached
from `k a` at `s`, for a value `a` with `Q a`. -/
theorem SWQ.reach {X R : Type} {Q : X → Prop} {A : CFGtop X} (hA : SWQ ctx s Q A)
    {k : X → CFGtop R} {q : CFGtop R × FusedS} (hr : Reach (nx ctx) (ITree.bind A k, s) q)
    (hq : IsCall q.1) :
    ∃ a, Q a ∧ Reach (nx ctx) (ITree.bind A k, s) (k a, s) ∧ Reach (nx ctx) (k a, s) q := by
  induction hA generalizing q with
  | ret r hr0 => rw [bind_ret_l] at hr ⊢; exact ⟨r, hr0, .refl _, hr⟩
  | @tau t _ ih =>
    rw [bind_tau] at hr ⊢
    cases hr with
    | refl => exact absurd hq (not_isCall_tau _)
    | step h hr' =>
      simp only [nx, nstep0_tau, Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨a, hQ, h1, h2⟩ := ih hr' hq
      exact ⟨a, hQ, .step (by simp [nx, nstep0_tau]) h1, h2⟩
  | @vis Y e k' he hs _ ih =>
    rw [bind_vis] at hr ⊢
    cases hr with
    | refl => exact absurd hq (not_isCall_vis _ _ he)
    | @step _ p' _ h hr' =>
      have h0 := h
      simp only [nx, nstep0_vis] at h
      cases hev : evStep ctx e (fun y => ITree.bind (k' y) k) s with
      | none => rw [hev] at h; cases h
      | some np =>
        rw [hev] at h
        simp only [Option.map_some, Option.some.injEq] at h
        obtain ⟨n, p⟩ := np
        simp only at h; subst h
        have hs2 := hs _ n p hev
        obtain ⟨y, hy⟩ := evStep_sub ctx e _ s hev
        obtain ⟨p1, p2⟩ := p
        simp only at hs2 hy; subst hs2 hy
        obtain ⟨a, hQ, h1, h2⟩ := ih y hr' hq
        exact ⟨a, hQ, .step h0 h1, h2⟩
  | @det Y e k' v he hs _ ih =>
    rw [bind_vis] at hr ⊢
    cases hr with
    | refl => exact absurd hq (not_isCall_vis _ _ he)
    | @step _ p' _ h hr' =>
      have h0 := h
      simp only [nx, nstep0_vis] at h
      cases hev : evStep ctx e (fun y => ITree.bind (k' y) k) s with
      | none => rw [hev] at h; cases h
      | some np =>
        rw [hev] at h
        simp only [Option.map_some, Option.some.injEq] at h
        obtain ⟨n, p⟩ := np
        simp only at h; subst h
        have hp := hs _ n p hev
        subst hp
        obtain ⟨a, hQ, h1, h2⟩ := ih hr' hq
        exact ⟨a, hQ, .step h0 h1, h2⟩
  | @stuck Y e k' he hn =>
    rw [bind_vis] at hr
    cases hr with
    | refl => exact absurd hq (not_isCall_vis _ _ he)
    | step h _ =>
      simp only [nx, nstep0_vis, hn, Option.map_none] at h
      cases h

/-- A global read returns the bound value. -/
theorem SWQ.gread (x : raw_id) :
    SWQ ctx s (fun v => Maps.lookup x (globals s) = some v) (Vis (glE (GlobalRead x)) Ret) := by
  cases hl : Maps.lookup x (globals s) with
  | none =>
    refine .stuck _ _ (fun c h => nomatch h) fun k' => ?_
    simp only [evStep, glE, hl]
  | some v =>
    refine .det _ _ v (fun c h => nomatch h) (fun k' n q h => ?_) (.ret v rfl)
    simp only [evStep, glE, hl, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h; rfl

/-- The arguments of an F4 call: one value per argument, `callArgs`'s shape. -/
theorem SWQ.callArgs (gl : List global_id) (msg : string) :
    ∀ (args : List ((dtyp × exp dtyp) × List param_attr)),
    args.all (fun p => Equiv.Corr.tatomD4 gl p.1 && p.2.all Equiv.Corr.immargD) = true →
    SWQ ctx s (fun vs => ∃ dvs, vs = Equiv.Sim.Call.callArgs args dvs ∧ dvs.length = args.length)
      (denote_call_args args msg)
  | [], _ => by
    simp only [denote_call_args, Vellvm.Utils.ListUtil.map_monad, ITree.pure_eq]
    exact .ret _ ⟨[], rfl, rfl⟩
  | ((t, e), at') :: args, hA => by
    simp only [List.all_cons, Bool.and_eq_true] at hA
    obtain ⟨⟨hte, hat⟩, hA⟩ := hA
    have hat' : at'.all Equiv.Corr.memIntrAttrOk = true := by
      rw [List.all_eq_true] at hat ⊢; intro a ha; have := hat a ha
      cases a <;> simp_all [Equiv.Corr.immargD, Equiv.Corr.memIntrAttrOk]
    have ih := SWQ.callArgs gl msg args hA
    simp only [denote_call_args] at ih
    simp only [denote_call_args, Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq, bind_bind,
      Equiv.Sim.VIntr.apply_attrs_immarg _ hat', bind_ret_l]
    refine SWQ.bind (SWQ.of_SW (Equiv.Whole.CallPremState.SW.atom4 gl t e
      (by simp only [Equiv.Corr.tatomD4, Bool.and_eq_true] at hte; exact hte.2))) fun v _ =>
      SWQ.bind ih fun vs hvs => .ret _ ?_
    obtain ⟨dvs, rfl, hl⟩ := hvs
    exact ⟨v :: dvs, rfl, by simp [hl]⟩
end

/-- **The call node of an F4 call instruction**: if the walk of the call instruction (callee `@f`,
F4 arguments, no operand bundles) from `s` meets a call node, it meets one in state `s` whose data
is `(dt0, anns_cconv anns, fv, callArgs args dvs)`, with `fv` the global `@f` and one value per
argument. -/
theorem callInstr_callData (ctx : CallE ~> CFGtop) (gl : List global_id) (id : instr_id) (dt0 : dtyp)
    (f : global_id) (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr) (s : FusedS)
    (hA : args.all (fun p => Equiv.Corr.tatomD4 gl p.1 && p.2.all Equiv.Corr.immargD) = true)
    (q : CFGtop Unit × FusedS)
    (hq : Reach (nx ctx) ((denote_instr ((id, INSTR_Call (dt0, EXP_Ident (ID_Global f)) args anns []), md) va : CFGtop Unit), s) q)
    (hc : IsCall q.1) :
    ∃ c fv dvs, Reach (nx ctx) ((denote_instr ((id, INSTR_Call (dt0, EXP_Ident (ID_Global f)) args anns []), md) va : CFGtop Unit), s) c ∧
      callData c.1 = some (dt0, anns_cconv anns, fv, Equiv.Sim.Call.callArgs args dvs) ∧ c.2 = s ∧
      dvs.length = args.length ∧ Maps.lookup f (globals s) = some fv := by
  revert q
  simp only [denote_instr, Equiv.Sim.Call.operand_bundles_nil, ITree.bind_eq, bind_ret_l]
  intro q hq hc
  cases hint : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp (EXP_Ident (ID_Global f)) with
  | some sn =>
    simp only [hint] at hq
    obtain ⟨vs, ⟨dvs, rfl, hlen⟩, h1, h2⟩ := SWQ.reach (SWQ.callArgs gl _ args hA) hq hc
    exact (Equiv.Whole.CallPremState.no_call_of_nfin0 ctx (by
      simp only [Vellvm.Semantics.LLVMEvents.intrinsic, ITree.trigger, bind_vis, bind_ret_l]
      refine (NFin.vis_inr _ _ fun r => ?_)
      refine .bind0 (Equiv.Whole.NWalkCall.nfin_check_call_return _ _ _ _ _ _ _) (fun res' => ?_)
      rcases res' with e | d
      · refine .bind0 (.raiseLLVM _) fun rv => ?_
        split
        · exact .ret 0 _
        · simp only [Vellvm.Semantics.LLVMEvents.lwrite, ITree.trigger]
          exact .vis_inr _ _ fun _ => .ret 0 _
      · refine .bind0 (.ret 0 _) fun rv => ?_
        split
        · exact .ret 0 _
        · simp only [Vellvm.Semantics.LLVMEvents.lwrite, ITree.trigger]
          exact .vis_inr _ _ fun _ => .ret 0 _) h2 hc).elim
  | none =>
    simp only [hint, Equiv.Sim.Call.denote_exp'_global] at hq ⊢
    obtain ⟨vs, ⟨dvs, rfl, hlen⟩, h1, h2⟩ := SWQ.reach (SWQ.callArgs gl _ args hA) hq hc
    obtain ⟨fv, hfv, h3, -⟩ := SWQ.reach (SWQ.gread f) h2 hc
    refine ⟨_, fv, dvs, Equiv.Whole.CallPremState.reach_trans' h1 h3, ?_, rfl, hlen, hfv⟩
    simp only [Equiv.Sim.Call.call_eq, bind_vis, callData_vis, callDataE]

open Equiv.Whole.RunHypF3 (VPos VFrm VCaller VInstrT VStep isCall)
open Equiv.Whole.GlueF4 (VStep4 VSteps4 LibCallStep Reach4)

/-- **The call data of an F4 call head** (`callArity_reach4`): at a `Reach4`
position whose head `i` is a call, every `CallPrem` from `x.st` is in state `x.st`, at a direct call
`@f` without operand bundles, with arguments `callArgs as dvs` (one value per argument) and `fv`
the global `@f`. -/
theorem callPrem_data {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module} {file : String}
    (hs : Equiv.Whole.UBFreeF4.Setting p m file) {F : FTab} {x : VPos} (hx : Reach4 p F x)
    {i : VInstrT} {c : code dtyp} (hc : x.top.code = i :: c) (hi : isCall i = true)
    {dt : dtyp} {cc : cconv} {fv : dvalue} {args : List (dtyp × dvalue)}
    {K : exc ⊕ dvalue → CFGtop Unit} {s1 : FusedS}
    (h : CallPrem F (denote_instr i x.top.va) x.st dt cc fv args K s1) :
    s1 = x.st ∧ ∃ id t f as anns md dvs,
      i = ((id, INSTR_Call (t, EXP_Ident (ID_Global f)) as anns []), md) ∧
      args = Equiv.Sim.Call.callArgs as dvs ∧ dvs.length = as.length ∧
      Maps.lookup f x.st.2.2 = some fv := by
  have hD : Equiv.Corr.InF4D (Equiv.Corr.lower p) := Equiv.Corr.lower_F4 p hs.1
  obtain ⟨d, hdm, vb, hvb, hiv⟩ := Equiv.Whole.CallPremState.Reach4.head_mem hx hc
  obtain ⟨⟨id, ins⟩, md⟩ := i
  cases ins with
  | INSTR_Call fn as anns obs =>
    have hok := Equiv.Corr.callOkD4_of_f4frD hD hdm hvb hiv ⟨fn, as, anns, obs, rfl⟩
    have hNW : NWalkOneCall F (denote_instr ((id, INSTR_Call fn as anns obs), md) x.top.va) x.st :=
      Equiv.Whole.UBFreePrefixLockCallRet.nwalkOneCall_of_okD4 F
        (fr := false) (names := _) (libs := _) (gl := _) (ha := Equiv.Corr.hasAllocaD d) hi hok _ _
    obtain ⟨q, hr, hcd, hq2⟩ := ghost_on_walk_of_prem (wfin_of_walkLe _ hNW) h
    unfold Equiv.Corr.callOkD4 at hok
    split at hok
    · rename_i dt0 f args0 anns0 obs0 heq
      cases heq
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hok
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, rfl⟩, hargs⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hok
      obtain ⟨c', fv', dvs, hrc, hcd', hc2, hlen, hfv⟩ := callInstr_callData (mcfg_ctx F) _ id dt0 f as anns
        md x.top.va x.st hargs q hr (callData_isCall hcd)
      have := call_unique (mcfg_ctx F) hNW hr hrc (callData_isCall hcd) (callData_isCall hcd')
      subst this
      rw [hcd] at hcd'
      simp only [Option.some.injEq, Prod.mk.injEq] at hcd'
      obtain ⟨-, -, rfl, rfl⟩ := hcd'
      exact ⟨hq2.symm.trans hc2, id, dt0, f, as, anns, md, dvs, rfl, rfl, hlen, hfv⟩
    · cases hok
  | _ => simp [isCall] at hi

end Equiv.Whole.CallPremData
