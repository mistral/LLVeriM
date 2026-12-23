import Equiv.Whole.VNormRunner
import Equiv.Sim.VIntr
import Equiv.Whole.UBFreePrefixLockCallRet
import Equiv.Whole.PrefixLockDefBmap
import Equiv.Whole.RunHypF3NoMem

/-!
# An F4 call head is called in the state it starts from

`callPrem_state`: at a `Reach4` position
whose head `i` is a call, every `CallPrem` from `denote_instr i` and the position's state `x.st`
has call-time state `x.st` (`call_case`'s `hS1`, and the state half of `pinned_callData`).

Proof.
* `SW ctx s t`: every walk step of `t` from `s` keeps `s` and meets no call node until `t` returns
  (reads of globals and locals, `EOU` results, F4 atoms, `denote_call_args` of F4 arguments).
  `SW.reach`: a call node reached from `bind A k` at `s`, with `SW … A`, is reached from some `k a`
  at `s`.
* `callInstr_callPos`: the walk of an F4 call instruction (callee `@f`, F4 arguments, no operand
  bundles) that meets a call node meets one in state `s`: the intrinsic branch has none
  (`NFin 0`), and the other branch reads `@f` and then is the `Call` node.
* `Reach4.head_mem`: a `Reach4` head is an instruction of a block of a definition
  (`PrefixLockDefBmap.Reach4.head_in_def`), so it is
  `callOkD4` (`callOkD4_of_f4frD`) and walks one call node.
* `ghost_on_walk_of_prem` puts the premise's call node on the walk, in state `s1`; `call_unique`
  makes it the one of `callInstr_callPos`, in state `x.st`.

Standard axioms only; no `sorry`.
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
open Equiv.Whole.NWalkCall (IsCall NFin isCall_call nfin_check_call_return not_isCall_ret not_isCall_tau not_isCall_vis)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

namespace Equiv.Whole.CallPremState

section
variable (ctx : CallE ~> CFGtop) (s : FusedS)

/-- Every walk step from `t` at `s` keeps `s` and meets no call node, until `t` returns. -/
inductive SW {X : Type} : CFGtop X → Prop where
  | ret (r : X) : SW (Ret r)
  | tau {t : CFGtop X} : SW t → SW (Tau t)
  | vis {Y : Type} (e : CFGEtop Y) (k : Y → CFGtop X) :
      (∀ c : CallE Y, e ≠ .inl1 c) →
      (∀ {R : Type} (k' : Y → CFGtop R) (n : Nat) (q : CFGtop R × FusedS),
        evStep ctx e k' s = some (n, q) → q.2 = s) →
      (∀ y, SW (k y)) → SW (Vis e k)

variable {ctx s}

theorem SW.bind {X Y : Type} {t : CFGtop X} {k : X → CFGtop Y} (ht : SW ctx s t)
    (hk : ∀ x, SW ctx s (k x)) : SW ctx s (ITree.bind t k) := by
  induction ht with
  | ret r => rw [bind_ret_l]; exact hk r
  | tau _ ih => rw [bind_tau]; exact .tau ih
  | vis e k' he hs _ ih => rw [bind_vis]; exact .vis _ _ he hs ih

/-- **The walk through an `SW` prefix**: a call node reached from `bind A k` at `s` is reached from
`k a` at `s`, which the walk visits. -/
theorem SW.reach {X R : Type} {A : CFGtop X} (hA : SW ctx s A) {k : X → CFGtop R}
    {q : CFGtop R × FusedS} (hr : Reach (nx ctx) (ITree.bind A k, s) q) (hq : IsCall q.1) :
    ∃ a, Reach (nx ctx) (ITree.bind A k, s) (k a, s) ∧ Reach (nx ctx) (k a, s) q := by
  induction hA generalizing q with
  | ret r => rw [bind_ret_l] at hr ⊢; exact ⟨r, .refl _, hr⟩
  | @tau t _ ih =>
    rw [bind_tau] at hr ⊢
    cases hr with
    | refl => exact absurd hq (not_isCall_tau _)
    | step h hr' =>
      simp only [nx, nstep0_tau, Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨a, h1, h2⟩ := ih hr' hq
      exact ⟨a, .step (by simp [nx, nstep0_tau]) h1, h2⟩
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
        obtain ⟨a, h1, h2⟩ := ih y hr' hq
        exact ⟨a, .step h0 h1, h2⟩

theorem SW.gread (x : raw_id) : SW ctx s (Vis (glE (GlobalRead x)) Ret) := by
  refine .vis _ _ (fun c h => nomatch h) (fun k' n q h => ?_) fun y => .ret y
  simp only [evStep, glE] at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]
  · cases h

theorem SW.lread (x : raw_id) : SW ctx s (Vis (lrE x) Ret) := by
  refine .vis _ _ (fun c h => nomatch h) (fun k' n q h => ?_) fun y => .ret y
  simp only [evStep, lrE] at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]
  · cases h

theorem SW.eou {X : Type} (r : Vellvm.Semantics.EOU.EOU X) : SW ctx s (EOU_to_itree r : CFGtop X) := by
  cases r <;>
    first
    | exact .ret _
    | (simp only [EOU_to_itree, raise, raiseOOM, raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast',
        ITree.trigger, bind_vis]
       exact .vis _ _ (fun c h => nomatch h) (fun k' n q h => by cases h) fun y => nomatch y)
end

section
variable {ctx : CallE ~> CFGtop} {s : FusedS}
open Equiv.Sim.InstrF2 in
mutual
theorem SW.atom4 (gl : List global_id) (dt : dtyp) (e : exp dtyp)
    (h : Equiv.Corr.atomD4 gl e = true) : SW ctx s (denote_exp' (some dt) e) := by
  cases e with
  | EXP_Ident i =>
    cases i with
    | ID_Global g => rw [Equiv.Sim.Call.denote_exp'_global]; exact SW.gread g
    | ID_Local x => rw [denote_exp'_local]; exact SW.lread x
  | EXP_Integer n => rw [denote_exp'_int]; exact SW.eou _
  | EXP_Bool b => cases b
                  · rw [denote_exp'_false]; exact .ret _
                  · rw [denote_exp'_true]; exact .ret _
  | EXP_Null => rw [Equiv.Sim.InstrF3.denote_exp'_null]; exact .ret _
  | EXP_Zero_initializer => rw [denote_exp'_zero]; exact SW.eou _
  | EXP_Undef => rw [denote_exp'_undef]; exact .ret _
  | EXP_Poison => rw [denote_exp'_poison]; exact .ret _
  | EXP_Struct es =>
    rw [denote_exp'_struct]
    exact SW.bind (SW.atom4L gl es (by simpa [Equiv.Corr.atomD4] using h)) fun _ => .ret _
  | EXP_Array es =>
    rw [denote_exp'_array]
    exact SW.bind (SW.atom4L gl es (by simpa [Equiv.Corr.atomD4] using h)) fun _ => .ret _
  | EXP_Vector es =>
    rw [denote_exp'_vector]
    exact SW.bind (SW.atom4L gl es (by simpa [Equiv.Corr.atomD4] using h)) fun _ => .ret _
  | EXP_Cstring es =>
    rw [denote_exp'_cstring]
    exact SW.bind (SW.atom4L gl es (by simpa [Equiv.Corr.atomD4] using h)) fun _ => .ret _
  | _ => simp [Equiv.Corr.atomD4, Equiv.Corr.atomD] at h
theorem SW.atom4L (gl : List global_id) (es : List (dtyp × exp dtyp))
    (h : Equiv.Corr.atomD4L gl es = true) :
    SW ctx s (Vellvm.Utils.ListUtil.map_monad (fun te => denote_exp' (some te.1) te.2) es) := by
  match es, h with
  | [], _ => simp only [Vellvm.Utils.ListUtil.map_monad, ITree.pure_eq]; exact .ret _
  | (t, e) :: es, h =>
    simp only [Equiv.Corr.atomD4L, Bool.and_eq_true] at h
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq]
    exact SW.bind (SW.atom4 gl t e h.1.2) fun _ =>
      SW.bind (SW.atom4L gl es h.2) fun _ => .ret _
end

theorem SW.callArgs (gl : List global_id) (msg : string) :
    ∀ (args : List ((dtyp × exp dtyp) × List param_attr)),
    args.all (fun p => Equiv.Corr.tatomD4 gl p.1 && p.2.all Equiv.Corr.immargD) = true →
    SW ctx s (denote_call_args args msg)
  | [], _ => by
    simp only [denote_call_args, Vellvm.Utils.ListUtil.map_monad, ITree.pure_eq]; exact .ret _
  | ((t, e), at') :: args, hA => by
    simp only [List.all_cons, Bool.and_eq_true] at hA
    obtain ⟨⟨hte, hat⟩, hA⟩ := hA
    have hat' : at'.all Equiv.Corr.memIntrAttrOk = true := by
      rw [List.all_eq_true] at hat ⊢; intro a ha; have := hat a ha
      cases a <;> simp_all [Equiv.Corr.immargD, Equiv.Corr.memIntrAttrOk]
    have ih := SW.callArgs gl msg args hA
    simp only [denote_call_args] at ih
    simp only [denote_call_args, Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq, bind_bind,
      Equiv.Sim.VIntr.apply_attrs_immarg _ hat', bind_ret_l]
    exact SW.bind (SW.atom4 gl t e (by simp only [Equiv.Corr.tatomD4, Bool.and_eq_true] at hte; exact hte.2))
      fun _ => SW.bind ih fun _ => .ret _
end

theorem reach_trans' {ctx : CallE ~> CFGtop} {R : Type} {a b c : CFGtop R × FusedS} (h1 : Reach (nx ctx) a b)
    (h2 : Reach (nx ctx) b c) : Reach (nx ctx) a c := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact .step h (ih h2)

theorem SW.callPos {ctx : CallE ~> CFGtop} {s : FusedS} {X R : Type} {A : CFGtop X} (hA : SW ctx s A)
    {k : X → CFGtop R}
    (hk : ∀ a q, Reach (nx ctx) (k a, s) q → IsCall q.1 → ∃ c, Reach (nx ctx) (k a, s) c ∧ IsCall c.1 ∧ c.2 = s)
    {q : CFGtop R × FusedS} (hq : Reach (nx ctx) (ITree.bind A k, s) q) (hc : IsCall q.1) :
    ∃ c, Reach (nx ctx) (ITree.bind A k, s) c ∧ IsCall c.1 ∧ c.2 = s := by
  obtain ⟨a, h1, h2⟩ := SW.reach hA hq hc
  obtain ⟨c, h3, h4, h5⟩ := hk a q h2 hc
  exact ⟨c, reach_trans' h1 h3, h4, h5⟩

theorem no_call_of_nfin0 (ctx : CallE ~> CFGtop) {R : Type} {t : CFGtop R} {s : FusedS}
    {q : CFGtop R × FusedS} (h0 : NFin 0 t) (hq : Reach (nx ctx) (t, s) q) (hc : IsCall q.1) : False := by
  obtain ⟨m, hm, hw⟩ := walkLe_reach ctx (Equiv.Whole.NWalkCall.walkLe_of_nfin (subtreeStep_NStep ctx) h0 s) hq
  cases hw with
  | node h1 _ => have := h1 hc; omega

theorem callInstr_callPos (ctx : CallE ~> CFGtop) (gl : List global_id) (id : instr_id) (dt0 : dtyp) (f : global_id)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr) (s : FusedS)
    (hA : args.all (fun p => Equiv.Corr.tatomD4 gl p.1 && p.2.all Equiv.Corr.immargD) = true)
    (q : CFGtop Unit × FusedS)
    (hq : Reach (nx ctx) ((denote_instr ((id, INSTR_Call (dt0, EXP_Ident (ID_Global f)) args anns []), md) va : CFGtop Unit), s) q)
    (hc : IsCall q.1) :
    ∃ c, Reach (nx ctx) ((denote_instr ((id, INSTR_Call (dt0, EXP_Ident (ID_Global f)) args anns []), md) va : CFGtop Unit), s) c ∧ IsCall c.1 ∧ c.2 = s := by
  revert q
  simp only [denote_instr, Equiv.Sim.Call.operand_bundles_nil, ITree.bind_eq, bind_ret_l]
  intro q hq hc
  refine SW.callPos (SW.callArgs gl _ args hA) (fun vs q hq hc => ?_) hq hc
  revert q
  split
  · intro q hq hc
    refine (no_call_of_nfin0 ctx ?_ hq hc).elim
    · simp only [Vellvm.Semantics.LLVMEvents.intrinsic, ITree.trigger, bind_vis, bind_ret_l]
      refine (NFin.vis_inr _ _ fun r => ?_)
      refine .bind0 (nfin_check_call_return _ _ _ _ _ _ _) (fun res' => ?_)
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
          exact .vis_inr _ _ fun _ => .ret 0 _
  · rw [Equiv.Sim.Call.denote_exp'_global]
    intro q hq hc
    refine SW.callPos (SW.gread f) (fun fv q hq hc => ?_) hq hc
    show ∃ c, Reach _ (ITree.bind (Vis _ Ret) _, s) c ∧ _
    rw [bind_vis]
    exact ⟨_, .refl _, isCall_call _ _, rfl⟩

open Equiv.Whole.RunHypF3 (VPos VFrm VCaller VInstrT VStep isCall)
open Equiv.Whole.GlueF4 (VStep4 VSteps4 LibCallStep Reach4)

/-- The head instruction at a `Reach4` position is an instruction of a block of a definition. -/
theorem Reach4.head_mem {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} (h : Reach4 p F x)
    {i : VInstrT} {c : code dtyp} (hc : x.top.code = i :: c) :
    ∃ d ∈ (Equiv.Corr.lower p).m_definitions, ∃ b ∈ blks (df_instrs d), i ∈ b.blk_code := by
  obtain ⟨d, hd, b, pre, hb, hbc⟩ := Equiv.Whole.PrefixLockDefBmap.Reach4.head_in_def h hc
  refine ⟨d, hd, b, Equiv.Whole.RunHypF3NoMem.mem_of_find_ocfg_map hb, ?_⟩
  rw [hbc]; exact List.mem_append_right _ List.mem_cons_self

theorem callPrem_state {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module} {file : String}
    (hs : Equiv.Whole.UBFreeF4.Setting p m file) {F : FTab} {x : VPos} (hx : Reach4 p F x)
    {i : VInstrT} {c : code dtyp} (hc : x.top.code = i :: c) (hi : isCall i = true)
    {dt : dtyp} {cc : cconv} {fv : dvalue} {args : List (dtyp × dvalue)}
    {K : exc ⊕ dvalue → CFGtop Unit} {s1 : FusedS}
    (h : CallPrem F (denote_instr i x.top.va) x.st dt cc fv args K s1) : s1 = x.st := by
  have hD : Equiv.Corr.InF4D (Equiv.Corr.lower p) := Equiv.Corr.lower_F4 p hs.1
  obtain ⟨d, hdm, vb, hvb, hiv⟩ := Reach4.head_mem hx hc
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
      obtain ⟨c', hrc, hcc, hc2⟩ := callInstr_callPos (mcfg_ctx F) _ id dt0 f as anns md x.top.va x.st
        hargs q hr (callData_isCall hcd)
      have := call_unique (mcfg_ctx F) hNW hr hrc (callData_isCall hcd) hcc
      rw [← hq2, this, hc2]
    · cases hok
  | _ => simp [isCall] at hi

end Equiv.Whole.CallPremState
