import Equiv.Sim.TermF4Edge
import Equiv.Sim.TermF5
import Equiv.Corr.FragmentF5

/-!
# The terminator step of F5

`TermF4Edge`'s `opd_eval4`, `phis_sim4`, `jump_sim4` and `term_sim_edge4` with F5's atoms and
register types. F4's versions take `tyD3` for a `ret` operand and a φ (`termOkD4`, `phiOkD4`) and
read operands with `TermF4.atomValT4`, which has no floating-point literal; so a `ret double`, or a
φ at `float`/`double`, cannot use them. Here:

* `termOkD5 gl` (`ret` of a typed F5 atom, `tatomD5`) and `phiOkD5 gl` (`tyD5` type, `atomD5`
  operands) replace `termOkD4`/`phiOkD4` (`Corr.FragmentF5`);
* Vellvm's operand values are `TermF5.atomValT5` (= `OpdF5.atomVal5`) and `TermF5.phiVals5`;
* the `ret` value's empty attribute check (`checkAttrs_run_tyD5`) also passes at a `float`/`double`
  leaf, whose LLVM2Lean value is an integer of its width (`ValRel.float`/`ValRel.double`).

Every other premise is `term_sim_edge4`'s, and so is the conclusion (with `phiVals5`); `EvalsToL` and
`JumpSrc` are `TermF4Edge`'s. `br`, `condBr` and `switch` read only integer atoms (`termOkD true`).
The consumer is `WalkCallF5`.

Status: all proved (the proofs are `TermF4Edge`'s, with `opd_eval5` adding the F5 pointer-free constants
through `OpdF5.const_sim5`).
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr
open Equiv.Bridge (PtrMap TyRel ValRel MemMap)
open Equiv.Corr (ConstRel OpdRel TermRel PhiArgsRel PhiParamsRel codeSlots phiIds findBlock
  VPhis VBlock FnWit opdPtrOkD)
open Equiv.Sim.TermF5 (atomValT5 phiVals5)
open Equiv.Sim.TermF4Edge (EvalsToL JumpSrc)
open Equiv.Sim.InstrF4Mem (EvalsTo GlobalOpd)
open Equiv.Sim.LocalsLive4 (GlobalsLive4 GlobalPtr)
open LLVM2Lean.IR (Env Ctx Val Opd Term Block Func Module FnId Label Ret St termB leaveB M Who SemCfg
  CallTarget checkAttrs checkAttrs_empty_ptr getMem Mem)
open FVM (Orc blockStep)

set_option autoImplicit false

namespace Equiv.Sim.TermF5Edge

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

section Phi
variable [Who]

/-- **F5 operands** (`TermF4Edge.opd_eval4` at `atomD5`/`tyD5`): a φ or `ret` operand that is a
typed F5 atom passing `opdPtrOkD` evaluates on both sides (Vellvm by `atomValT5`, LLVM2Lean by
`EvalsTo`), to related values, with no provenance-free pointer. -/
theorem opd_eval5 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {genv : Vellvm.Semantics.Handlers.Global.global_env} {s : St} {o : Orc}
    {gl : List global_id} {dt : dtyp} {e : exp dtyp} {op : Opd}
    (hE : EnvRel μ.ι sc Γ l ρ) (hO : OpdRel m sc dt e op) (ha : Equiv.Corr.atomD5 gl e = true)
    (hty : Equiv.Corr.tyD5 dt = true) (hP : opdPtrOkD (dt, e) = true) (hG : GlobalsLive4 μ m genv s)
    (hGl : ∀ g ∈ gl, GlobalOpd m (EXP_Ident (ID_Global g))) :
    ∃ (dv : dvalue) (w : Val), atomValT5 l genv (some dt) e = some dv ∧ EvalsTo ρ op o s w ∧
      (∀ t, TyRel dt t → Opd.HasTy m Γ op t → ValRel μ.ι dt dv w) ∧
      ((∀ u ∈ ρ.toList, Equiv.Whole.RelF3.valNoprov u = false) →
        Equiv.Whole.RelF3.valNoprov w = false) := by
  by_cases hg : ∃ g, e = EXP_Ident (ID_Global g)
  · obtain ⟨g, rfl⟩ := hg
    have hgo := hGl g (by simpa [Equiv.Corr.atomD5] using ha)
    cases hO with
    | const hc =>
      have hdt : dt = .DTYPE_Base .DTYPE_Pointer := by cases hc <;> rfl
      subst hdt
      cases hc with
      | func hf hn => obtain ⟨_, hg⟩ := hgo rfl _ (.func hf hn); cases hg
      | decl hd hn hi => obtain ⟨_, hg⟩ := hgo rfl _ (.decl hd hn hi); cases hg
      | global hgi hn =>
        rename_i i' gl'
        subst hn
        obtain ⟨pv, pl, hv, hpl, hr, -⟩ := hG i' gl' hgi
        exact ⟨_, _, by simpa [atomValT5, Equiv.Sim.OpdF5.atomVal5] using hv,
          Equiv.Sim.InstrF4Mem.run_eval_global ρ i' pl o s hpl,
          fun _ _ _ => ValRel.ptr _ _ hr, fun _ => rfl⟩
  · cases hO with
    | loc hx =>
      rename_i x lvl
      obtain ⟨dv, w, t', hl, hρ, hΓ, dt', ht', hv⟩ := hE.2.2 lvl x hx
      refine ⟨dv, w, by simp [atomValT5, Equiv.Sim.OpdF5.atomVal5, Equiv.Sim.InstrF3.atomVal3,
          Equiv.Sim.InstrF2.atomVal2, atomVal, hl],
        EvalsTo.of_pure (Opd.eval_loc hρ), fun t ht hc => ?_,
        fun hN => hN w (Array.mem_toList_iff.2 (Array.mem_of_getElem? hρ))⟩
      have htt : t' = t := by
        have := hc.2; simp only [hΓ, Option.some.injEq] at this; exact this
      subst htt
      obtain rfl := TyRel.inj ht' ht
      exact hv
    | const hK =>
      simp only [opdPtrOkD, Bool.or_eq_true, Bool.and_eq_true] at hP
      rcases hP with (hp | hp) | ⟨hpf, -⟩
      · obtain rfl : dt = .DTYPE_Base .DTYPE_Pointer := by
          revert hp; unfold Equiv.Corr.ptrD; split <;> simp_all
        have ha4 : Equiv.Corr.atomD4 gl e = true := by
          cases hK <;> simp_all [Equiv.Corr.atomD4, Equiv.Corr.atomD5]
        obtain ⟨dv, w, h1, h2, h3, h4⟩ :=
          Equiv.Sim.TermF4Edge.opd_eval4 (o := o) hE (.const hK) ha4 rfl (by simp [opdPtrOkD, Equiv.Corr.ptrD]) hG hGl
        refine ⟨dv, w, ?_, h2, h3, h4⟩
        cases hK <;> simp_all [Equiv.Sim.TermF4.atomValT4, Equiv.Sim.AtomF3.atomValT3, atomValT5,
          Equiv.Sim.OpdF5.atomVal5, Equiv.Sim.InstrF3.atomVal3]
      · cases hK <;> simp [Equiv.Corr.isLocalD] at hp
      · obtain ⟨dv, w, h1, h2, h3⟩ :=
          Equiv.Sim.OpdF5.const_sim5 (H := LLVM2Lean.IR.Mem) (ι := μ.ι) (l := l) (genv := genv) hK ha hty hpf
        obtain ⟨t0, ht0, -⟩ := Equiv.Bridge.ValRel.hasTy h3
        exact ⟨dv, w, h1, EvalsTo.of_pure (by simpa [Opd.eval] using h2), fun _ _ _ => h3,
          fun _ => (Equiv.Sim.InstrF3.noPtr_of_valRel h3 ht0
            (Equiv.Sim.InstrF3.tyNoPtr_of_ptrFree ht0 hpf)).2⟩

/-- **φ-values across a jump, F5** (`TermF4Edge.phis_sim4` with `phiOkD5` and `phiVals5`). -/
theorem phis_sim5 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {genv : Vellvm.Semantics.Handlers.Global.global_env} {s : St} {o : Orc}
    {gl : List global_id} {src : block_id}
    (hE : EnvRel μ.ι sc Γ l ρ) (hG : GlobalsLive4 μ m genv s)
    (hGl : ∀ g ∈ gl, GlobalOpd m (EXP_Ident (ID_Global g))) :
    ∀ {phis : VPhis} {os : List Opd}, PhiArgsRel m sc src phis os →
    phis.all (fun p => Equiv.Corr.phiOkD5 gl p.1.2) = true →
    (∀ x fm t args md, ((x, Phi fm t args), md) ∈ phis → ∀ a ∈ args, opdPtrOkD (t, a.2) = true) →
    ∃ (vs : List (local_id × dvalue)) (ws : List Val),
      phiVals5 l genv src phis = some vs ∧ EvalsToL ρ os o s ws ∧
      vs.map Prod.fst = phiIds phis ∧ ws.length = os.length ∧ os.length = phis.length ∧
      ((∀ u ∈ ρ.toList, Equiv.Whole.RelF3.valNoprov u = false) →
        ∀ u ∈ ws, Equiv.Whole.RelF3.valNoprov u = false) ∧
      (∀ (ts : List LLVM2Lean.IR.Ty), PhiParamsRel phis ts →
        (∀ p ∈ os.zip ts, Opd.HasTy m Γ p.1 p.2) →
        ∀ (i : Nat) (x : local_id) (v : dvalue) (w : Val) (t : LLVM2Lean.IR.Ty),
          vs[i]? = some (x, v) → ws[i]? = some w → ts[i]? = some t →
          ∃ dt, TyRel dt t ∧ ValRel μ.ι dt v w) ∧
      (∀ (i : Nat) (x : local_id) fm (dt : dtyp) args md (y : local_id),
        phis[i]? = some ((x, Phi fm dt args), md) →
        Vellvm.Utils.Assoc.assoc src args = some (EXP_Ident (ID_Local y)) →
        ∃ lvl : Nat, sc[lvl]? = some (some y) ∧ ws[i]? = ρ[lvl]?) 
  | _, _, .nil, _, _ => ⟨[], [], rfl, fun k => by simp [Opd.evalList], rfl, rfl, rfl,
      fun _ _ h => by simp at h, fun _ _ _ i => by simp, fun i _ _ _ _ _ _ h => by simp at h⟩
  | _, _, @PhiArgsRel.cons _ _ _ x fm dt ins md e o rest os has ho _ hr, hF, hP => by
    simp only [List.all_cons, Bool.and_eq_true] at hF
    obtain ⟨hF1, hFr⟩ := hF
    simp only [Equiv.Corr.phiOkD5, Bool.and_eq_true, List.all_eq_true] at hF1
    obtain ⟨⟨-, hd⟩, hall⟩ := hF1
    obtain ⟨⟨b, e'⟩, hm, rfl⟩ := List.mem_map.1 (Equiv.Corr.assoc_mem has)
    have ha : Equiv.Corr.atomD5 gl e' = true := hall _ hm
    have hp : opdPtrOkD (dt, e') = true := hP x fm dt ins md List.mem_cons_self _ hm
    obtain ⟨dv, w, h1, h2, h3, h4⟩ := opd_eval5 hE ho ha hd hp hG hGl
    obtain ⟨vs, ws, g1, g2, g3, g4, g5, g7, g6, g8⟩ :=
      phis_sim5 hE hG hGl hr hFr (fun x fm t args md hm => hP x fm t args md (List.mem_cons_of_mem _ hm))
    refine ⟨(x, dv) :: vs, w :: ws, ?_, ?_, ?_, by simp [g4], by simp [g5],
      fun hN u hu => ?_, ?_, ?_⟩
    · simp [phiVals5, has, h1, g1]
    · intro β k
      simp only [Opd.evalList, List.mapM_cons, bind_assoc] at g2 ⊢
      rw [h2]
      simp only [pure_bind]
      exact g2 (fun vs => k (w :: vs))
    · simp [phiIds, g3]
    · rcases List.mem_cons.1 hu with rfl | hu
      · exact h4 hN
      · exact g7 hN u hu
    · intro ts hts hty i y v w' t hv hw ht
      cases hts with
      | @cons _ dt' _ _ t0 _ ts' htr hts' =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hv hw ht
        obtain ⟨-, rfl⟩ := hv; subst hw; subst ht
        exact ⟨dt, htr, h3 _ htr (hty (o, t0) (by simp))⟩
      | succ i =>
        simp only [List.getElem?_cons_succ] at hv hw ht
        exact g6 ts' hts' (fun p hp => hty p (by simp [hp])) i y v w' t hv hw ht
    · intro i y fm' dt' args' md' z hi hz
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq, phi.Phi.injEq] at hi
        obtain ⟨⟨-, -, -, rfl⟩, -⟩ := hi
        rw [has] at hz; cases hz
        cases ho with
        | @loc _ lvl hx =>
          obtain ⟨-, w0, -, -, hρ, -⟩ := hE.2.2 lvl z hx
          have hev := h2 (fun v => (pure v : M Val))
          rw [LLVM2Lean.IR.Opd.eval_loc hρ, pure_bind] at hev
          simp only [FVM.SemM.run_pure, FVM.T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at hev
          exact ⟨lvl, hx, by rw [hρ, hev.2.1]; rfl⟩
        | const hc => cases hc
      | succ i =>
        simp only [List.getElem?_cons_succ] at hi ⊢
        exact g8 i y fm' dt' args' md' z hi hz

end Phi

section Term
variable [Who] {cfg : SemCfg} {m : Module} {call : CallTarget → M Ret} {f : FnId} {fn : Func}

/-- **A jump, F5** (`TermF4Edge.jump_sim4` with `phiOkD5` and `phiVals5`). -/
theorem jump_sim5 {μ : MemMap} {fn : Func} {bs : List VBlock} {w : FnWit}
    {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env} {ρ : Env}
    {genv : Vellvm.Semantics.Handlers.Global.global_env} {gl : List global_id} {src tgt : block_id}
    {j : LLVM2Lean.IR.Jump} {lb : Label}
    (hE : EnvRel μ.ι sc Γ l ρ) (hJ : Equiv.Corr.JumpRel m bs w sc src tgt j)
    (hφ : ∀ vb ∈ bs, vb.blk_phis.all (fun p => Equiv.Corr.phiOkD5 gl p.1.2) = true)
    (hφP : ∀ vb ∈ bs, ∀ x fm t args md, ((x, Phi fm t args), md) ∈ vb.blk_phis →
      ∀ a ∈ args, opdPtrOkD (t, a.2) = true)
    (hGl : ∀ g ∈ gl, GlobalOpd m (EXP_Ident (ID_Global g)))
    (hw : LLVM2Lean.IR.Edge.wf m fn lb ⟨Γ, [], false, j⟩ = .ok ()) (o : Orc) (s : St)
    (hG : GlobalsLive4 μ m genv s) :
    ∃ (vb : VBlock) (tb : Block) (vs : List (local_id × dvalue)) (ρ' : Env),
      findBlock tgt bs = some vb ∧ w.labels[j.target]? = some tgt ∧ fn.blocks[j.target]? = some tb ∧
      (blockStep (LLVM2Lean.IR.jumpB fn ρ [] [] j : LLVM2Lean.IR.BMl Ret)).run o s =
        .ret [] (.ok (.inl (j.target, ρ')), s) ∧
      phiVals5 l genv src vb.blk_phis = some vs ∧
      (PhiParamsRel vb.blk_phis tb.params →
        ((sc.take tb.inherit).filterMap id ++ phiIds vb.blk_phis).Nodup →
        EnvRel μ.ι (sc.take tb.inherit ++ (phiIds vb.blk_phis).map some)
          (Γ.take tb.inherit ++ tb.params.toArray) (addAll l vs) ρ') ∧
      ((∀ u ∈ ρ.toList, Equiv.Whole.RelF3.valNoprov u = false) →
        ∀ u ∈ ρ'.toList, Equiv.Whole.RelF3.valNoprov u = false) ∧
      JumpSrc sc ρ src tb.inherit vb.blk_phis ρ' := by
  obtain ⟨-, hlab, vb, hfind, hpa⟩ := hJ
  obtain ⟨tb, htb, -, hlen, -, hty, -⟩ := LLVM2Lean.IR.Edge.wf_ok hw
  simp only [List.length_nil, Nat.zero_add, List.drop_zero] at hlen hty
  have hvb : vb ∈ bs := List.mem_of_find?_eq_some hfind
  obtain ⟨vs, ws, g1, g2, g3, g4, g5, g7, g6, g8⟩ :=
    phis_sim5 (o := o) hE hG hGl hpa (hφ vb hvb) (hφP vb hvb)
  refine ⟨vb, tb, vs, Env.jump ρ tb.inherit ws, hfind, hlab, htb, ?_, g1, fun hpp hN => ?_,
    fun hN u hu => ?_, ⟨ws, rfl, by omega, g8⟩⟩
  · simp only [LLVM2Lean.IR.jumpB, FVM.blockStep_lift_bind, LLVM2Lean.IR.block?_of htb, pure_bind]
    have : ρ ++ ([] : List Val).toArray = ρ := by simp
    rw [this, g2]
    simp [FVM.blockStep_jump]
  · have hvl : vs.length = vb.blk_phis.length := by
      rw [← List.length_map (f := Prod.fst), g3]; simp [phiIds]
    exact Equiv.Sim.Term.EnvRel.jump hE tb.inherit _ tb.params vs ws g3 (by omega)
      (by rw [Equiv.Sim.Term.PhiParamsRel.length hpp]; omega) (g6 tb.params hpp hty) hN
  · simp only [Env.jump, Array.toList_append, List.mem_append] at hu
    rcases hu with hu | hu
    · simp only [Array.toList_extract] at hu
      exact hN u (List.mem_of_mem_take hu)
    · exact g7 hN u (by simpa using hu)

omit [Who] in
/-- `TermF4Edge.VRun_term_ret4` for `atomValT5`. -/
theorem VRun_term_ret5 {R O : Type} (r : Runner R O) (iid : instr_id) (dt : dtyp) (op : exp dtyp)
    (md : List (metadata dtyp)) (k : block_id ⊕ dvalue → CFGtop R) (s : FusedS) (v : dvalue)
    (h : atomValT5 (locals s) (globals s) (some dt) op = some v) :
    TauTo (r.run (ITree.bind (denote_terminator ((iid, TERM_Ret (dt, op)), md)) k) s) (r.run (k (.inr v)) s) := by
  simp only [denote_terminator, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l]
  exact Equiv.Sim.TermF5.VRun_atomT5 r _ _ _ s v h

/-- **The return-attribute check of F5** (`TermF3.checkAttrs_run_tyD3` at `tyD5`): with no
attribute, `checkAttrs` leaves an F5 value as it is. A `float`/`double` leaf is an integer of its
width on LLVM2Lean's side (`ValRel.float`/`ValRel.double`, `poisonOf (.fp f)`), so it passes as an
integer does; a `ptr` leaf has an address (`hA`). -/
theorem checkAttrs_run_tyD5 {ι : PtrMap} {dt} {v} {w : Val} (h : ValRel ι dt v w)
    (hd : Equiv.Corr.tyD5 dt = true) (what : String) (o : Orc) (s : St)
    (hA : ∀ p q, Equiv.Bridge.PtrRel ι p q → (q.addr? s.mem).isSome = true) :
    (checkAttrs what {} w : M Val).run o s = .ret [] (.ok w, s) := by
  have hpure : ∀ {w' : Val}, (checkAttrs what {} w' : M Val) = pure w' →
      (checkAttrs what {} w' : M Val).run o s = .ret [] (.ok w', s) := fun e => by rw [e]; rfl
  cases h with
  | int sz x => exact hpure (Equiv.Sim.Term.checkAttrs_empty_int _ _ _)
  | float f => exact hpure (Equiv.Sim.Term.checkAttrs_empty_int _ _ _)
  | double f => exact hpure (Equiv.Sim.Term.checkAttrs_empty_int _ _ _)
  | struct => exact hpure (Equiv.Sim.InstrF2.checkAttrs_empty_agg _ _)
  | arr => exact hpure (Equiv.Sim.InstrF2.checkAttrs_empty_agg _ _)
  | ptr p q hp =>
    rw [checkAttrs_empty_ptr, FVM.SemM.run_bind]
    have : (getMem : M Mem).run o s = .ret [] (.ok s.mem, s) := rfl
    rw [this]; simp [hA p q hp]
  | vec n de t vs ws ht hl he =>
    obtain ⟨sz, rfl⟩ : ∃ sz, de = .DTYPE_Base (.DTYPE_I sz) := by
      revert hd; cases de <;> simp [Equiv.Corr.tyD5]
      rename_i b; cases b <;> simp <;> rfl
    exact hpure (Equiv.Sim.InstrF2.checkAttrs_empty_vec _ _ (Equiv.Sim.InstrF2.eltsInt he))
  | poison dt t ht =>
    cases dt with
    | DTYPE_Base b =>
      cases b with
      | DTYPE_I sz =>
        simp [Equiv.Bridge.toTy?] at ht; subst ht
        exact hpure (Equiv.Sim.Term.checkAttrs_empty_int _ _ _)
      | DTYPE_Pointer =>
        simp [Equiv.Bridge.toTy?] at ht; subst ht
        rw [Val.poisonOf, Val.fill, checkAttrs_empty_ptr, FVM.SemM.run_bind]
        have : (getMem : M Mem).run o s = .ret [] (.ok s.mem, s) := rfl
        rw [this]; simp
      | DTYPE_FP v =>
        cases v <;> simp [Equiv.Corr.tyD5] at hd <;>
        · simp [Equiv.Bridge.toTy?] at ht; obtain ⟨a, -, rfl⟩ := ht
          rw [Val.poisonOf, Val.fill]
          exact hpure (Equiv.Sim.Term.checkAttrs_empty_int _ _ _)
      | _ => simp [Equiv.Corr.tyD5] at hd
    | DTYPE_Array b n de =>
      cases b
      · simp [Equiv.Bridge.toTy?] at ht; obtain ⟨t', -, rfl⟩ := ht
        exact hpure (Equiv.Sim.InstrF2.checkAttrs_empty_agg _ _)
      · obtain ⟨sz, rfl⟩ : ∃ sz, de = .DTYPE_Base (.DTYPE_I sz) := by
          revert hd; cases de <;> simp [Equiv.Corr.tyD5]
          rename_i b; cases b <;> simp <;> rfl
        simp [Equiv.Bridge.toTy?] at ht; subst ht
        apply hpure; apply Equiv.Sim.InstrF2.checkAttrs_empty_vec
        intro w hw
        simp [Val.fill] at hw
        exact ⟨_, _, hw.2⟩
    | DTYPE_Struct pk dts =>
      simp [Equiv.Bridge.toTy?] at ht; obtain ⟨t', -, rfl⟩ := ht
      exact hpure (Equiv.Sim.InstrF2.checkAttrs_empty_agg _ _)
  | _ => simp [Equiv.Corr.tyD5] at hd

/-- **Terminators, F5** (`TermF4Edge.term_sim_edge4` with `termOkD5`, `phiOkD5` and `phiVals5`):
`ret` of a typed F5 atom (a `float`/`double` value or literal, `@g` included), `ret void`, UB, or a
jump along a well-formed edge. Vellvm's `ret` reads `genv` (`globals st = genv`). -/
theorem term_sim_edge5 {μ : MemMap} {bs : List VBlock} {w : FnWit} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {gl : List global_id} {src : block_id} {iid : instr_id} {md : List (metadata dtyp)}
    {vt : terminator dtyp} {t : Term} {lb : Label}
    (hE : EnvRel μ.ι sc Γ l ρ) (hT : TermRel m bs w sc src fn.ty.ret vt t)
    (hF : Equiv.Corr.termOkD5 gl vt = true)
    (hFP : (Equiv.Corr.termOpdsD vt).all opdPtrOkD = true)
    (hφ : ∀ vb ∈ bs, vb.blk_phis.all (fun p => Equiv.Corr.phiOkD5 gl p.1.2) = true)
    (hφP : ∀ vb ∈ bs, ∀ x fm t args md, ((x, Phi fm t args), md) ∈ vb.blk_phis →
      ∀ a ∈ args, opdPtrOkD (t, a.2) = true)
    (hGl : ∀ g ∈ gl, GlobalOpd m (EXP_Ident (ID_Global g)))
    (hra : fn.retAttrs = {})
    (hw : LLVM2Lean.IR.Term.wf m fn lb Γ t = .ok ()) (o : Orc) (s : St)
    (hG : GlobalsLive4 μ m genv s)
    (hA : ∀ p q, Equiv.Bridge.PtrRel μ.ι p q → (q.addr? s.mem).isSome = true) :
    (∃ (dt : dtyp) (v : dvalue) (x : Val), TyRel dt fn.ty.ret ∧ ValRel μ.ι dt v x ∧
      (∀ {T O : Type} (r : Runner T O) (k : block_id ⊕ dvalue → CFGtop T) (st : FusedS),
        locals st = l → globals st = genv →
        TauTo (r.run (ITree.bind (denote_terminator ((iid, vt), md)) k) st) (r.run (k (.inr v)) st)) ∧
      (blockStep (termB cfg m call f fn ρ t)).run o s = (blockStep (leaveB fn ρ (.ret x))).run o s) ∨
    (vt = TERM_Ret_void ∧ fn.ty.ret = .void ∧
      (∀ {T O : Type} (r : Runner T O) (k : block_id ⊕ dvalue → CFGtop T) (st : FusedS),
        TauTo (r.run (ITree.bind (denote_terminator ((iid, vt), md)) k) st)
          (r.run (k (.inr Vellvm.Semantics.Denotation.NONE)) st)) ∧
      t = .ret none) ∨
    (∃ (msg : string) (why : String),
      (∀ {T O : Type} (r : Runner T O) (k : block_id ⊕ dvalue → CFGtop T) (st : FusedS),
        locals st = l →
        TauTo (r.run (ITree.bind (denote_terminator ((iid, vt), md)) k) st) (raiseUB msg)) ∧
      (blockStep (termB cfg m call f fn ρ t)).run o s = .ret [] (.error (.ub why), s)) ∨
    (∃ (tgt : block_id) (vb : VBlock) (j : LLVM2Lean.IR.Jump) (tb : Block)
        (vs : List (local_id × dvalue)) (ρ' : Env),
      findBlock tgt bs = some vb ∧ w.labels[j.target]? = some tgt ∧ fn.blocks[j.target]? = some tb ∧
      (∀ {T O : Type} (r : Runner T O) (k : block_id ⊕ dvalue → CFGtop T) (st : FusedS),
        locals st = l →
        TauTo (r.run (ITree.bind (denote_terminator ((iid, vt), md)) k) st)
          (r.run (k (.inl tgt)) st)) ∧
      (blockStep (termB cfg m call f fn ρ t)).run o s = .ret [] (.ok (.inl (j.target, ρ')), s) ∧
      phiVals5 l genv src vb.blk_phis = some vs ∧
      (PhiParamsRel vb.blk_phis tb.params →
        ((sc.take tb.inherit).filterMap id ++ phiIds vb.blk_phis).Nodup →
        EnvRel μ.ι (sc.take tb.inherit ++ (phiIds vb.blk_phis).map some)
          (Γ.take tb.inherit ++ tb.params.toArray) (addAll l vs) ρ') ∧
      ((∀ u ∈ ρ.toList, Equiv.Whole.RelF3.valNoprov u = false) →
        ∀ u ∈ ρ'.toList, Equiv.Whole.RelF3.valNoprov u = false) ∧
      LLVM2Lean.IR.Edge.wf m fn lb ⟨Γ, [], false, j⟩ = .ok () ∧
      JumpSrc sc ρ src tb.inherit vb.blk_phis ρ') := by
  simp only [LLVM2Lean.IR.Term.wf, FVM.FrontendKit.Check.bind_eq_ok,
    LLVM2Lean.IR.Opd.checkAll_eq_ok, FVM.FrontendKit.Check.allOk_eq_ok] at hw
  obtain ⟨hops, -, hedges⟩ := hw
  cases hT with
  | @ret dt e op hty hO =>
    simp only [Equiv.Corr.termOkD5, Equiv.Corr.tatomD5, Bool.and_eq_true] at hF
    have hp : opdPtrOkD (dt, e) = true := by
      simpa [Equiv.Corr.termOpdsD] using hFP
    obtain ⟨dv, w', hav, hev, hrel, -⟩ := opd_eval5 (o := o) hE hO hF.2 hF.1 hp hG hGl
    have hv := hrel fn.ty.ret hty (hops (op, fn.ty.ret) (by simp [LLVM2Lean.IR.Term.opdTys]))
    refine .inl ⟨_, dv, w', hty, hv, fun r k st hst hgs => VRun_term_ret5 r iid _ e md k st dv
      (by rw [hst, hgs]; exact hav), ?_⟩
    have hca := checkAttrs_run_tyD5 hv hF.1 s!"return value of @{fn.name}" o s hA
    simp only [termB, FVM.blockStep_lift_bind, bind_assoc, hra]
    rw [hev]
    rw [FVM.SemM.run_bind, hca]
    simp only [FVM.T.ret_bind, FVM.T.prepend_nil]
  | retVoid h =>
    exact .inr (.inl ⟨rfl, h, fun r k st => .of_eq (VRun_term_ret_void r iid md k st), rfl⟩)
  | unreachable =>
    exact .inr (.inr (.inl ⟨_, "unreachable", fun r k st _ => .of_eq (Equiv.Sim.Term.VRun_term_unreachable' r iid md k st),
      Equiv.Sim.L.blockStep_unreachable ρ s⟩))
  | @br tgt j hJ =>
    have he := hedges ⟨Γ, [], false, j⟩ (by simp [LLVM2Lean.IR.Term.edges])
    obtain ⟨vb, tb, vs, ρ', h1, h2, h3, h4, h5, h6, h7, h8⟩ := jump_sim5 hE hJ hφ hφP hGl he o s hG
    exact .inr (.inr (.inr ⟨tgt, vb, j, tb, vs, ρ', h1, h2, h3,
      fun r k st _ => .of_eq (VRun_term_br1 r iid tgt md k st), by simpa [termB] using h4, h5, h6, h7, he, h8⟩))
  | @condBr e c b1 b2 j1 j2 hO hJ1 hJ2 =>
    simp only [Equiv.Corr.termOkD5, Equiv.Corr.termOkD, Bool.and_eq_true] at hF
    obtain ⟨dv, w', hav, hev, hrel⟩ := Equiv.Sim.Term.opd_eval hE hO hF.2
    have hv := hrel (.int 1) (TyRel.int .xH) (hops (c, .int 1) (by simp [LLVM2Lean.IR.Term.opdTys]))
    rcases Equiv.Sim.Term.ValRel.int_cases hv with ⟨x, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨b, hb⟩ : ∃ b : BitVec 1, Equiv.Bridge.Int.toBV .xH x = b := ⟨_, rfl⟩
      have heq : Vellvm.Semantics.VellvmIntegers.equ x Vellvm.Semantics.VellvmIntegers.one = true ↔
          b = 1#1 := by
        show Vellvm.Numeric.Integers.eq _ x (Vellvm.Numeric.Integers.one _) = true ↔ _
        rw [Equiv.Bridge.Int.eq_bits, Equiv.Bridge.Int.toBV_one, hb]; exact beq_iff_eq
      have hV := fun {T O : Type} (r : Runner T O) (k : block_id ⊕ dvalue → CFGtop T) (st : FusedS)
          (hst : locals st = l) => VRun_term_br r iid _ e b1 b2 md k st x (hst ▸ hav)
      have hL : (blockStep (termB cfg m call f fn ρ (.condBr c j1 j2))).run o s =
          (blockStep (if b = 1#1 then LLVM2Lean.IR.jumpB fn ρ [] [] j1
            else LLVM2Lean.IR.jumpB fn ρ [] [] j2 : LLVM2Lean.IR.BMl Ret)).run o s := by
        simp only [termB, FVM.blockStep_lift_bind, hev, pure_bind]
        erw [Equiv.Sim.Term.asCond_val]; rw [hb]; simp only [pure_bind, beq_iff_eq]
      by_cases hc : b = 1#1
      · have he := hedges ⟨Γ, [], false, j1⟩ (by simp [LLVM2Lean.IR.Term.edges])
        obtain ⟨vb, tb, vs, ρ', h1, h2, h3, h4, h5, h6, h7, h8⟩ := jump_sim5 hE hJ1 hφ hφP hGl he o s hG
        refine .inr (.inr (.inr ⟨b1, vb, j1, tb, vs, ρ', h1, h2, h3, fun r k st hst => ?_, ?_, h5, h6, h7, he, h8⟩))
        · have := hV r k st hst
          split at this
          · exact this
          · rename_i h; exact absurd (heq.2 hc) h
        · rw [hL, if_pos hc]; exact h4
      · have he := hedges ⟨Γ, [], false, j2⟩ (by simp [LLVM2Lean.IR.Term.edges])
        obtain ⟨vb, tb, vs, ρ', h1, h2, h3, h4, h5, h6, h7, h8⟩ := jump_sim5 hE hJ2 hφ hφP hGl he o s hG
        refine .inr (.inr (.inr ⟨b2, vb, j2, tb, vs, ρ', h1, h2, h3, fun r k st hst => ?_, ?_, h5, h6, h7, he, h8⟩))
        · have := hV r k st hst
          split at this
          · rename_i h; exact absurd (heq.1 h) hc
          · exact this
        · rw [hL, if_neg hc]; exact h4
    · refine .inr (.inr (.inl ⟨_, "br on poison",
        fun r k st hst => Equiv.Sim.Term.VRun_term_br_poison' r iid _ e b1 b2 md k st (hst ▸ hav), ?_⟩))
      simp only [termB, FVM.blockStep_lift_bind, hev, pure_bind]
      erw [Equiv.Sim.Term.asCond_poison]; rfl
  | @switch sz e c dflt jd brs cs hO hJd hC =>
    simp only [Equiv.Corr.termOkD5, Equiv.Corr.termOkD, Equiv.Corr.intAtomD, Bool.and_eq_true] at hF
    obtain ⟨dv, w', hav, hev, hrel⟩ := Equiv.Sim.Term.opd_eval hE hO hF.2
    have hv := hrel (.int sz.toNat) (TyRel.int sz)
      (hops (c, .int sz.toNat) (by simp [LLVM2Lean.IR.Term.opdTys]))
    rcases Equiv.Sim.Term.ValRel.int_cases hv with ⟨x, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hL : ∀ (jj : LLVM2Lean.IR.Jump),
          (cs.find? (fun p => p.1 == Equiv.Bridge.Int.toBV sz x) = none ∧ jj = jd) ∨
          (∃ p, cs.find? (fun p => p.1 == Equiv.Bridge.Int.toBV sz x) = some p ∧ jj = p.2) →
          (blockStep (termB cfg m call f fn ρ (.switch sz.toNat c jd cs))).run o s =
            (blockStep (LLVM2Lean.IR.jumpB fn ρ [] [] jj : LLVM2Lean.IR.BMl Ret)).run o s := by
        intro jj hjj
        simp only [termB, FVM.blockStep_lift_bind, hev, pure_bind]
        erw [Equiv.Sim.Term.asCond_val]; simp only [pure_bind]
        rcases hjj with ⟨hn, rfl⟩ | ⟨p, hs, rfl⟩
        · rw [hn]
        · rw [hs]
      have hV := fun {T O : Type} (r : Runner T O) (k : block_id ⊕ dvalue → CFGtop T) (st : FusedS)
          (hst : locals st = l) (b : block_id)
          (hb : switchTarget (DVALUE_Base (DVALUE_I sz x)) dflt brs = raise_ret b) =>
        VRun_term_switch r iid _ e dflt brs md k st _ b (hst ▸ hav) rfl hb
      rcases Equiv.Sim.Term.cases_sim x hC dflt with ⟨h1, h2⟩ | ⟨tgt, p, h1, hp, h2, hJ⟩
      · have he := hedges ⟨Γ, [], false, jd⟩ (by simp [LLVM2Lean.IR.Term.edges])
        obtain ⟨vb, tb, vs, ρ', g1, g2, g3, g4, g5, g6, g7, g8⟩ := jump_sim5 hE hJd hφ hφP hGl he o s hG
        exact .inr (.inr (.inr ⟨dflt, vb, jd, tb, vs, ρ', g1, g2, g3, fun r k st hst => hV r k st hst _ h2,
          by rw [hL jd (.inl ⟨h1, rfl⟩)]; exact g4, g5, g6, g7, he, g8⟩))
      · have he := hedges ⟨Γ, [], false, p.2⟩ (by simp [LLVM2Lean.IR.Term.edges]; exact .inr ⟨p.1, hp⟩)
        obtain ⟨vb, tb, vs, ρ', g1, g2, g3, g4, g5, g6, g7, g8⟩ := jump_sim5 hE hJ hφ hφP hGl he o s hG
        exact .inr (.inr (.inr ⟨tgt, vb, p.2, tb, vs, ρ', g1, g2, g3, fun r k st hst => hV r k st hst _ h2,
          by rw [hL p.2 (.inr ⟨p, h1, rfl⟩)]; exact g4, g5, g6, g7, he, g8⟩))
    · refine .inr (.inr (.inl ⟨_, "switch on poison",
        fun r k st hst => Equiv.Sim.Term.VRun_term_switch_poison' r iid _ e dflt brs md k st (hst ▸ hav), ?_⟩))
      simp only [termB, FVM.blockStep_lift_bind, hev, pure_bind]
      erw [Equiv.Sim.Term.asCond_poison]; rfl


end Term

end Equiv.Sim.TermF5Edge
