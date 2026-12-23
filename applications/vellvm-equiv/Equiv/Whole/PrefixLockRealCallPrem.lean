import Equiv.Whole.CallPremState
import Equiv.Whole.WalkLibF4

/-!
# The real call premise at a `Reach4` call head (`realCallPrem_reach4`)

Part of `PrefixLockCallSideKV.callSide_kV_locals`. Given any `CallPrem` at a `Reach4` call head
(the one `CallSide`/`KVAt` hands us, with its ghost `dt cc fv args kV s1`), it produces the *real*
one: the instruction is a direct call `@s` of a `Name`, with tail-only annotations and no
operand bundles; its metadata has no range; the walk is `NWalkOneCall`; and the walk of
`denote_instr i` from `x.st` reaches the node `Call dt' (anns_cconv anns) fv' (callArgs args' dvs)`
with continuation `callPost id dt' anns md` at state `x.st` itself.

Route: the head is a code instruction of a block of a definition (`Reach4.head_mem`), so F4's
`blockOkD4`/`callOkD4` give the shape, `mdPosOnly` and `NWalkOneCall` (`nwalkOneCall_of_okD4`);
`ghost_on_walk_of_prem` gives the walk prefix to a call node; `callInstr_callNode` computes that
the call instruction's walk reaches exactly the real node (arguments evaluated by `callArgs_reach`,
no state change); `reach_tauTo` transports the walk prefix to every runner.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr
open Vellvm.Semantics.Handlers.Memory (memM_interp)
open Equiv.Whole.RunHypF3 (FTab)
open Equiv.Whole.VNormRunner
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

namespace Equiv.Whole.PrefixLockRealCallPrem

theorem evStep_tauTo {ctx : CallE ~> CFGtop} {R T O : Type} (r : Runner T O)
    (hc : @Eq (CallE ~> CFGtop) r.ctx ctx) (k : R → CFGtop T) {X : Type} (e : CFGEtop X)
    (k0 : X → CFGtop R) (s : FusedS) {n : Nat} {q : CFGtop R × FusedS}
    (h : evStep ctx e k0 s = some (n, q)) :
    TauTo (r.run (Vis e fun x => ITree.bind (k0 x) k) s) (r.run (ITree.bind q.1 k) q.2) := by
  rw [← hc] at h
  unfold evStep at h
  split at h
  all_goals (try split at h)
  all_goals (try split at h)
  all_goals (try (simp at h; done))
  all_goals (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h)
  all_goals first
    | exact r.gread _ _ s _ ‹_›
    | exact r.read _ _ s _ ‹_›
    | exact r.write _ _ _ s
    | (rename_i hh; exact r.stack _ _ s _ _ (Classical.choose_spec hh))
    | (rename_i hh; exact r.mem _ _ s _ _ (Classical.choose_spec hh))
    | (rename_i hh; obtain ⟨⟨fam, hf, hm⟩, hs⟩ := Classical.choose_spec hh
       exact r.intr _ _ _ _ fam hf hm _ s _ _ hs)
    | (rename_i hh; exact r.call _ _ s _ _ (Classical.choose_spec hh))

theorem nstep0_tauTo {ctx : CallE ~> CFGtop} {R T O : Type} (r : Runner T O)
    (hc : @Eq (CallE ~> CFGtop) r.ctx ctx) (k : R → CFGtop T) {p : CFGtop R × FusedS} {n : Nat}
    {q : CFGtop R × FusedS} (h : nstep0 ctx p = some (n, q)) :
    TauTo (r.run (ITree.bind p.1 k) p.2) (r.run (ITree.bind q.1 k) q.2) := by
  obtain ⟨t, s⟩ := p
  unfold nstep0 at h
  simp only at h
  generalize ho : observe t = o at h
  cases o with
  | RetF r => simp at h
  | TauF u =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    simp only
    rw [observe_eq_TauF ho, bind_tau, r.tau]
    exact .tau (.refl _)
  | VisF e k0 =>
    have ht := observe_inj (ho.trans (observe_Vis e k0).symm)
    subst ht
    simp only
    rw [bind_vis]
    exact evStep_tauTo r hc k e k0 s h

/-- **The walk is run by every runner with its handler**: a position on the walk from `(t, s)` is
reached by the run of `bind t k` from `s`, through `Tau`s only. -/
theorem reach_tauTo {ctx : CallE ~> CFGtop} {R T O : Type} (r : Runner T O)
    (hc : @Eq (CallE ~> CFGtop) r.ctx ctx) (k : R → CFGtop T) {p q : CFGtop R × FusedS}
    (h : Reach (nx ctx) p q) : TauTo (r.run (ITree.bind p.1 k) p.2) (r.run (ITree.bind q.1 k) q.2) := by
  induction h with
  | refl => exact .refl _
  | step h _ ih =>
    obtain ⟨n, hn⟩ := nx_some ctx h
    exact (nstep0_tauTo r hc k hn).trans ih

open Equiv.Whole.CallPremState in
theorem SW.callPosP {ctx : CallE ~> CFGtop} {s : FusedS} {X R : Type} {A : CFGtop X} (hA : SW ctx s A)
    {k : X → CFGtop R} {P : CFGtop R × FusedS → Prop}
    (hk : ∀ a q, Reach (nx ctx) (k a, s) q → Equiv.Whole.NWalkCall.IsCall q.1 →
      ∃ c, Reach (nx ctx) (k a, s) c ∧ P c)
    {q : CFGtop R × FusedS} (hq : Reach (nx ctx) (ITree.bind A k, s) q)
    (hc : Equiv.Whole.NWalkCall.IsCall q.1) :
    ∃ c, Reach (nx ctx) (ITree.bind A k, s) c ∧ P c := by
  obtain ⟨a, h1, h2⟩ := SW.reach hA hq hc
  obtain ⟨c, h3, h4⟩ := hk a q h2 hc
  exact ⟨c, reach_trans' h1 h3, h4⟩

open Equiv.Whole.CallPremState in
/-- The walk through an F4 call's arguments: a call node reached from `bind (denote_call_args …) k`
is reached from `k vs`, where `vs` carries the arguments' types. -/
theorem callArgs_reach {ctx : CallE ~> CFGtop} {s : FusedS} {R : Type} (gl : List global_id) (msg : string) :
    ∀ (args : List ((dtyp × exp dtyp) × List param_attr)),
    args.all (fun p => Equiv.Corr.tatomD4 gl p.1 && p.2.all Equiv.Corr.immargD) = true →
    ∀ {k : List (dtyp × dvalue) → CFGtop R} {q : CFGtop R × FusedS},
    Reach (nx ctx) (ITree.bind (denote_call_args args msg) k, s) q → Equiv.Whole.NWalkCall.IsCall q.1 →
    ∃ vs : List (dtyp × dvalue), vs.map Prod.fst = args.map (fun p => p.1.1) ∧
      Reach (nx ctx) (ITree.bind (denote_call_args args msg) k, s) (k vs, s) ∧ Reach (nx ctx) (k vs, s) q
  | [], _, k, q, hq, _ => by
    simp only [denote_call_args, Vellvm.Utils.ListUtil.map_monad, ITree.pure_eq, bind_ret_l] at hq ⊢
    exact ⟨[], rfl, .refl _, hq⟩
  | ((t, e), at') :: args, hA, k, q, hq, hc => by
    simp only [List.all_cons, Bool.and_eq_true] at hA
    obtain ⟨⟨hte, hat⟩, hA⟩ := hA
    have hat' : at'.all Equiv.Corr.memIntrAttrOk = true := by
      rw [List.all_eq_true] at hat ⊢; intro a ha; have := hat a ha
      cases a <;> simp_all [Equiv.Corr.immargD, Equiv.Corr.memIntrAttrOk]
    have ih := @callArgs_reach ctx s R gl msg args hA
    simp only [denote_call_args, ITree.bind_eq, ITree.pure_eq] at ih
    simp only [denote_call_args, Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq, bind_bind,
      Equiv.Sim.VIntr.apply_attrs_immarg _ hat', bind_ret_l] at hq ⊢
    have hte' : Equiv.Corr.atomD4 gl e = true := by
      simp only [Equiv.Corr.tatomD4, Bool.and_eq_true] at hte; exact hte.2
    obtain ⟨v, h1, h2⟩ := SW.reach (SW.atom4 (ctx := ctx) (s := s) gl t e hte') hq hc
    obtain ⟨vs, hvs, h3, h4⟩ := ih (k := fun bs => k ((t, v) :: bs)) (by simpa only [bind_bind, bind_ret_l] using h2) hc
    refine ⟨(t, v) :: vs, by simp [hvs], reach_trans' h1 ?_, h4⟩
    simpa only [bind_bind, bind_ret_l] using h3

open Equiv.Whole.CallPremState in
theorem callArgs_posP {ctx : CallE ~> CFGtop} {s : FusedS} {R : Type} (gl : List global_id) (msg : string)
    (args : List ((dtyp × exp dtyp) × List param_attr))
    (hA : args.all (fun p => Equiv.Corr.tatomD4 gl p.1 && p.2.all Equiv.Corr.immargD) = true)
    {k : List (dtyp × dvalue) → CFGtop R} {P : CFGtop R × FusedS → Prop}
    (hk : ∀ vs : List (dtyp × dvalue), vs.map Prod.fst = args.map (fun p => p.1.1) → ∀ q,
      Reach (nx ctx) (k vs, s) q → Equiv.Whole.NWalkCall.IsCall q.1 → ∃ c, Reach (nx ctx) (k vs, s) c ∧ P c)
    {q : CFGtop R × FusedS} (hq : Reach (nx ctx) (ITree.bind (denote_call_args args msg) k, s) q)
    (hc : Equiv.Whole.NWalkCall.IsCall q.1) :
    ∃ c, Reach (nx ctx) (ITree.bind (denote_call_args args msg) k, s) c ∧ P c := by
  obtain ⟨vs, hvs, h1, h2⟩ := callArgs_reach gl msg args hA hq hc
  obtain ⟨c, h3, h4⟩ := hk vs hvs q h2 hc
  exact ⟨c, reach_trans' h1 h3, h4⟩

open Equiv.Whole.CallPremState in
open Equiv.Whole.NWalkCall (IsCall NFin isCall_call nfin_check_call_return) in
/-- `CallPremState.callInstr_callPos` with the call node itself: the walk of an F4 call instruction
that meets a call node meets the instruction's own call node, `Call dt0 (anns_cconv anns) fv vs`
with continuation `callPost`, in state `s`. -/
theorem callInstr_callNode (ctx : CallE ~> CFGtop) (gl : List global_id) (id : instr_id) (dt0 : dtyp)
    (f : global_id) (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr) (s : FusedS)
    (hA : args.all (fun p => Equiv.Corr.tatomD4 gl p.1 && p.2.all Equiv.Corr.immargD) = true)
    (hfa : ann_fun_attributes anns = [])
    (q : CFGtop Unit × FusedS)
    (hq : Reach (nx ctx) ((denote_instr ((id, INSTR_Call (dt0, EXP_Ident (ID_Global f)) args anns []), md) va : CFGtop Unit), s) q)
    (hc : IsCall q.1) :
    ∃ c, Reach (nx ctx) ((denote_instr ((id, INSTR_Call (dt0, EXP_Ident (ID_Global f)) args anns []), md) va : CFGtop Unit), s) c ∧
      c.2 = s ∧ ∃ fv vs, vs.map Prod.fst = args.map (fun p => p.1.1) ∧
        c.1 = Vis (.inl1 (Call dt0 (anns_cconv anns) fv vs)) (Equiv.Sim.Call.callPost id dt0 anns md) := by
  revert q
  simp only [denote_instr, Equiv.Sim.Call.operand_bundles_nil, ITree.bind_eq, bind_ret_l]
  intro q hq hc
  refine callArgs_posP gl _ args hA (fun vs hvs q hq hc => ?_) hq hc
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
    refine SW.callPosP (SW.gread f) (fun fv q hq hc => ?_) hq hc
    show ∃ c, Reach _ (ITree.bind (Vis _ Ret) _, s) c ∧ _
    rw [bind_vis]
    refine ⟨_, .refl _, rfl, fv, vs, hvs, ?_⟩
    simp only [hfa, bind_ret_l, Equiv.Sim.Call.check_call_return_args]
    congr 1; funext y; simp only [Equiv.Sim.Call.callPost, hfa]; congr 1; funext res
    cases res <;> cases id <;> rfl

/-- A name is a `Name`. -/
def isNameB : raw_id → Bool
  | Name _ => true
  | _ => false

theorem isNameB_eq {f : raw_id} (h : isNameB f = true) : ∃ s, f = Name s := by
  cases f <;> simp_all [isNameB]

theorem libDecls_names : (Equiv.FragX.libDecls.map (·.1)).all isNameB = true := by decide

theorem forall3_mem_left {α β γ : Type} {R : α → β → γ → Prop} {as : List α} {bs : List β} {cs : List γ}
    (h : Equiv.Corr.Forall3 R as bs cs) : ∀ a ∈ as, ∃ b c, R a b c := by
  induction h with
  | nil => simp
  | cons hr _ ih =>
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, _, hr⟩
    · exact ih a ha

/-- Every function name of an F4 program in `Setting` is a `Name`: a definition's by `FuncRel.name`,
a declaration's by `declOkD` (the library names). -/
theorem fnName_isName {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module} {file : String}
    (hs : Equiv.Whole.UBFreeF4.Setting p m file) {f : function_id}
    (hf : f ∈ Equiv.Corr.defNamesD (Equiv.Corr.lower p) ++ Equiv.Corr.declNamesD (Equiv.Corr.lower p)) :
    ∃ s, f = Name s := by
  have hD : Equiv.Corr.InF4D (Equiv.Corr.lower p) := Equiv.Corr.lower_F4 p hs.1
  rcases List.mem_append.1 hf with hf | hf
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hf
    obtain ⟨ws, hw⟩ := hs.2.2.1.1
    obtain ⟨fn, w, hr⟩ := forall3_mem_left hw.funcs d hd
    exact ⟨_, hr.name⟩
  · obtain ⟨vd, hvd, rfl⟩ := List.mem_map.1 hf
    have hok : Equiv.Corr.declOkD vd = true := List.all_eq_true.1 (Equiv.Corr.f4frD?_declOk hD) vd hvd
    simp only [Equiv.Corr.declOkD, Bool.and_eq_true] at hok
    exact isNameB_eq (List.all_eq_true.1 libDecls_names _ (List.contains_iff_mem.1 hok.1.1.1.1.1))

open Equiv.Whole.RunHypF3 (VPos isCall) in
open Equiv.Whole.CallPremState in
/-- **The real call premise at a `Reach4` call head** (part of
`callSide_kV_locals`). -/
theorem realCallPrem_reach4 {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module} {file : String}
    (hs : Equiv.Whole.UBFreeF4.Setting p m file) {F : FTab} {x : VPos} {i : Equiv.Whole.RunHypF3.VInstrT}
    {c : code dtyp} {s1 : FusedS} {dt : dtyp} {cc : cconv} {fv : dvalue}
    {args : List (dtyp × dvalue)} {kV : exc ⊕ dvalue → CFGtop Unit}
    (hx : Equiv.Whole.GlueF4.Reach4 p F x) (hc : x.top.code = i :: c) (hi : isCall i = true)
    (hP : CallPrem F (denote_instr i x.top.va) x.st dt cc fv args kV s1) :
    ∃ (id : instr_id) (dt' : dtyp) (s : string) (args' : List ((dtyp × exp dtyp) × List param_attr))
      (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (dvs : List dvalue) (fv' : dvalue),
      i = ((id, INSTR_Call (dt', EXP_Ident (ID_Global (Name s))) args' anns []), md) ∧
      ann_fun_attributes anns = [] ∧ (ann_ret_attributes anns).isEmpty = true ∧
      metadata_range md = none ∧
      NWalkOneCall F (denote_instr i x.top.va) x.st ∧
      CallPrem F (denote_instr i x.top.va) x.st dt' (anns_cconv anns) fv'
        (Equiv.Sim.Call.callArgs args' dvs) (Equiv.Sim.Call.callPost id dt' anns md) x.st := by
  have hD : Equiv.Corr.InF4D (Equiv.Corr.lower p) := Equiv.Corr.lower_F4 p hs.1
  obtain ⟨d, hdm, vb, hvb, hiv⟩ := Reach4.head_mem hx hc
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
    have hNW : NWalkOneCall F (denote_instr ((id, INSTR_Call fn as anns obs), md) x.top.va) x.st :=
      Equiv.Whole.UBFreePrefixLockCallRet.nwalkOneCall_of_okD4 F
        (fr := false) (names := _) (libs := _) (gl := _) (ha := Equiv.Corr.hasAllocaD d) hi hok _ _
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
      obtain ⟨c', hrc, hc2, fv', vs, hvs, hc1⟩ := callInstr_callNode (mcfg_ctx F) _ id dt0 (Name sn) as anns md
        x.top.va x.st hargs hfa q hr (callData_isCall hcd)
      refine ⟨id, dt0, sn, as, anns, md, vs.map Prod.snd, fv', rfl, hfa, hra, hmd, hNW, ?_⟩
      have hvs' : Equiv.Sim.Call.callArgs as (vs.map Prod.snd) = vs := by
        rw [Equiv.Sim.Call.callArgs, ← hvs, ← List.unzip_fst, ← List.unzip_snd, List.zip_unzip]
      rw [hvs']
      intro T O r hctx k
      have := reach_tauTo r hctx k hrc
      rw [hc1, hc2, bind_vis] at this
      exact this
    · cases hok
  | _ => simp [isCall] at hi

end Equiv.Whole.PrefixLockRealCallPrem
