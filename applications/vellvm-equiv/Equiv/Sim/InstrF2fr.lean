import Equiv.Sim.InstrF2
import Equiv.Sim.CodeCallFr
import Equiv.Sim.FreezeF2

/-!
# A block's code up to its first call, F2 with `freeze`

`InstrF2`'s `prefix_sim2` / `code_call_sim2` / `code_first_call2` with `CodeCallFr`'s two changes
(`freeze` allowed, `instrOkD2 true`):

* the Vellvm facts are for runners with the draw law (`InstrFr.DrawLaw`), and are the runner
  statements themselves (`codeLocals2` has no `freeze` case);
* LLVM2Lean runs at `Orc.zero`, and its state after the prefix is `s.setTicks tk` (the choices
  drawn by the prefix's `freeze`s; at an aggregate or vector type one `freeze` draws one choice per
  scalar leaf, so only the ticks are stated).

`phis_sim2`, `term_sim_edge2` and `call_sim2` hold for every runner and every oracle, so F2fr uses
them unchanged.

* `prefix_sim2_fr`: `InstrF2`'s `prefix_sim2` with `CodeCallFr.prefix_sim_fr`'s `freeze` case, at
  every F2 register type, through `FreezeF2.frz_rel` and `FreezeF2.freezeVal_zero` (proved).
* `code_call_sim2_fr`: from `prefix_sim2_fr`, as `CodeCallFr.code_call_sim_fr` (proved).
* `code_first_call2_fr`: `CodeCallFr.code_first_call_fr` over `instrOkD2` (proved).
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr Equiv.Sim.InstrFr Equiv.Sim.CodeCall
open Equiv.Bridge (PtrMap TyRel ValRel)
open Equiv.Corr (OpdRel CodeRel InstRel ExpInstRel codeSlots instrOkD2 callOkD2)
open LLVM2Lean.IR (Env Ctx Val Opd Inst Term Block Func Module FnId Label Ret Outcome Who
  SemCfg CallTarget M St instsB termB)
open FVM (Orc blockStep)
open Equiv.Sim.FreezeF2
open Equiv.Corr (tyD2)

set_option autoImplicit false

namespace Equiv.Sim.InstrF2fr

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

section Block
variable [Who]

/-- **A call-free F2 code prefix with `freeze`** (`instrOkD2 true none`), at `Orc.zero` from state
`s`: `InstrF2.prefix_sim2` with `CodeCallFr.prefix_sim_fr`'s changes, for every call meaning,
terminator and rest of the block. -/
theorem prefix_sim2_fr {ι : PtrMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {pre : code dtyp} {isp : List Inst} (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label)
    (k : Nat) (hE : EnvRel ι sc Γ l ρ) (hC : CodeRel m sc pre isp)
    (hF : pre.all (fun p => instrOkD2 true none p.1) = true)
    (hN : ((sc ++ codeSlots pre).filterMap id).Nodup)
    (hw : LLVM2Lean.IR.Inst.wfList m Γ k isp = .ok ()) (s : St) :
    (∃ (l' : local_env) (ρ' : Env) (tk : FVM.Ticks),
      EnvRel ι (sc ++ codeSlots pre) (Γ ++ (isp.map Inst.resultTy).toArray) l' ρ' ∧
      (∀ {T O : Type} (r : Runner T O), DrawLaw r → ∀ (va : Option _) (kv : Unit → CFGtop T)
          (st : FusedS), locals st = l →
        TauTo (r.run (ITree.bind (denote_code pre va) kv) st) (r.run (kv ()) (withLocals st l'))) ∧
      ∀ (call : CallTarget → M Ret) (t : Term) (rest : List Inst),
        (blockStep (instsB cfg m call f fn lb t ρ (isp ++ rest))).run Orc.zero s =
          (blockStep (instsB cfg m call f fn lb t ρ' rest)).run Orc.zero (s.setTicks tk)) ∨
    (∃ (msg : string) (why : String) (tk : FVM.Ticks),
      (∀ {T O : Type} (r : Runner T O), DrawLaw r → ∀ (va : Option _) (kv : Unit → CFGtop T)
          (st : FusedS), locals st = l →
        TauTo (r.run (ITree.bind (denote_code pre va) kv) st) (raiseUB msg)) ∧
      ∀ (call : CallTarget → M Ret) (t : Term) (rest : List Inst),
        (blockStep (instsB cfg m call f fn lb t ρ (isp ++ rest))).run Orc.zero s =
          .ret [] (.error (.ub why), s.setTicks tk)) := by
  induction hC generalizing Γ l ρ k s with
  | nil =>
    left
    refine ⟨l, ρ, s.ticks, by simpa [codeSlots] using hE, fun r _ va kv st hst => ?_,
      fun _ _ _ => ?_⟩
    · subst hst; rw [denote_code_nil, bind_ret_l, withLocals_locals]; exact .refl _
    · cases s; rfl
  | @cons sc id ins md rest' i is hI _ hR ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hF
    obtain ⟨hF1, hFr⟩ := hF
    obtain ⟨hw1, hwr⟩ := wfList_cons hw
    cases hI with
    | call _ => simp [instrOkD2] at hF1
    | alloca => simp [instrOkD2] at hF1
    | load => simp [instrOkD2] at hF1
    | store => simp [instrOkD2] at hF1
    | @op x e _ _ hER =>
    simp only [instrOkD2] at hF1
    have hN' : ((sc ++ [some x]) ++ codeSlots rest').filterMap _root_.id |>.Nodup := by
      simpa [codeSlots, Equiv.Corr.slotOf] using hN
    have hx : x ∉ sc.filterMap _root_.id := by
      have := hN'; simp only [List.filterMap_append, List.append_assoc] at this
      exact fun hm => (List.nodup_append.1 this).2.2 x hm x (by simp) rfl
    have e1 : ∀ t : LLVM2Lean.IR.Ty, t = i.resultTy →
        Γ.push t ++ (is.map Inst.resultTy).toArray = Γ ++ ((i :: is).map Inst.resultTy).toArray := by
      intro t ht; subst ht; simp [← Array.append_singleton, Array.append_assoc]
    rcases opOkD2_fr hF1 with hF0 | ⟨dt, a, rfl⟩
    · -- an F2 operation without `freeze`: `prefix_sim2`'s step
      obtain ⟨sl, hst⟩ := Equiv.Sim.CodeCall.stepI_op' hER cfg f fn lb ρ
      obtain ⟨r, y, dt, hop, hex, hty, hrel, hoom⟩ :=
        Equiv.Sim.InstrF2.instr_sim2 (H := LLVM2Lean.IR.Mem) cfg.fp sl hE hER hF0 hw1
      have hstep : ∀ (v : Val), y = .ok v → ∀ (call : CallTarget → M Ret) (t : Term)
          (rest : List Inst),
          (blockStep (instsB cfg m call f fn lb t ρ ((i :: is) ++ rest))).run Orc.zero s =
            (blockStep (instsB cfg m call f fn lb t (ρ.push v) (is ++ rest))).run Orc.zero s := by
        intro v hy call t rest; subst hy
        simp only [List.cons_append, instsB, hst, LLVM2Lean.IR.execK, FVM.blockStep_lift_bind]
        rw [Equiv.Sim.Instr.exec_tgt_op hER ρ [] cfg.fp sl m.target, show (Inst.exec ρ i [] cfg.fp sl : M Val) = _ from hex]; simp
      cases hrel with
      | oom => exact absurd rfl hoom
      | ub msg why =>
        right
        refine ⟨msg, why, s.ticks, fun r _ va kv st hst' => ?_, fun call t rest => ?_⟩
        · rw [denote_code_cons, bind_bind, denote_instr_op, bind_bind]
          refine (Equiv.Sim.InstrF2.VRun_op2 r e _ st _ (hst' ▸ hop)).trans ?_
          rw [VRun_EOU_ub]; exact .refl _
        · simp only [List.cons_append, instsB, hst, LLVM2Lean.IR.execK, FVM.blockStep_lift_bind]
          rw [Equiv.Sim.Instr.exec_tgt_op hER ρ [] cfg.fp sl m.target, show (Inst.exec ρ i [] cfg.fp sl : M Val) = _ from hex]; cases s; simp; rfl
      | val v w hv =>
        have hE' := EnvRel.push hE hx hty hv
        have hl1 : Equiv.Sim.InstrF2.instrLocals2 l ((IId x, INSTR_Op e), md) = some (Maps.add x v l) := by
          simp [Equiv.Sim.InstrF2.instrLocals2, hop]
        rcases ih (Γ := Γ.push i.resultTy) (k := k + 1) hE' hFr hN' hwr s with
          ⟨l', ρ', tk, hE'', hV, hb⟩ | ⟨msg, why, tk, hV, hb⟩
        · left
          refine ⟨l', ρ', tk, ?_, fun r hD va kv st hst' => ?_,
            fun call t rest => (hstep w rfl call t rest).trans (hb call t rest)⟩
          · rw [← e1 _ rfl]; simpa [codeSlots, Equiv.Corr.slotOf] using hE''
          · rw [denote_code_cons, bind_bind]
            refine (Equiv.Sim.InstrF2.VRun_instr2 r _ va _ st _ (hst' ▸ hl1)).trans ?_
            subst hst'
            simpa using hV r hD va kv (withLocals st (Maps.add x v (locals st))) (by simp)
        · right
          refine ⟨msg, why, tk, fun r hD va kv st hst' => ?_,
            fun call t rest => (hstep w rfl call t rest).trans (hb call t rest)⟩
          rw [denote_code_cons, bind_bind]
          refine (Equiv.Sim.InstrF2.VRun_instr2 r _ va _ st _ (hst' ▸ hl1)).trans ?_
          subst hst'
          simpa using hV r hD va kv (withLocals st (Maps.add x v (locals st))) (by simp)
    · -- `freeze` at an F2 type
      cases hER with
      | @freeze _ _ ty a' ht ho =>
      simp only [Equiv.Corr.opOkD2, Equiv.Corr.opOkD, Equiv.Corr.intAtomD, Equiv.Corr.tatomD2,
        Bool.true_and, Bool.and_eq_true, Bool.or_eq_true] at hF1
      have hF1' : tyD2 dt = true ∧ Equiv.Corr.atomD2 a = true := by
        rcases hF1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨Equiv.Corr.tyD2_of_intTyD h1, Equiv.Corr.atomD2_of_atomD h2⟩
        · exact ⟨h1, h2⟩
      obtain ⟨hty, ha⟩ := hF1'
      obtain ⟨hops, -⟩ := Inst.wf_ok hw1
      have hc := hops (a', ty) (by simp [LLVM2Lean.IR.Inst.opdTys])
      obtain ⟨dv, w, hv, he, hr⟩ := Equiv.Sim.InstrF2.opd_sim2 (H := LLVM2Lean.IR.Mem) hE ho ha hty ht hc
      obtain ⟨rv, hz, hrel⟩ := frz_rel hr hty
      obtain ⟨tk0, hrunL⟩ := freezeVal_zero w s
      have hstep : ∀ (call : CallTarget → M Ret) (tm : Term) (rest : List Inst),
          (blockStep (instsB cfg m call f fn lb tm ρ ((.freeze ty a' :: is) ++ rest))).run Orc.zero s =
            (blockStep (instsB cfg m call f fn lb tm (ρ.push (w.freezeWith zc 0).1) (is ++ rest))).run
              Orc.zero (s.setTicks tk0) := by
        intro call tm rest
        obtain ⟨sl, hst⟩ := stepI_op (cfg := cfg) (call := call) (f := f) (fn := fn)
          (ExpInstRel.freeze (m := m) (sc := sc) ht ho) lb ρ
          (fun v => instsB cfg m call f fn lb tm (ρ.push v) (is ++ rest))
        have hex : (Inst.exec ρ (.freeze ty a') [] cfg.fp sl m.target : M Val) =
            LLVM2Lean.IR.freezeVal w := by
          simp only [LLVM2Lean.IR.Inst.exec, he, pure_bind]
        simp only [List.cons_append, instsB, hst, LLVM2Lean.IR.execK, FVM.blockStep_lift_bind]
        rw [hex, FVM.SemM.run_bind_ok hrunL]
        simp
      have hE' := EnvRel.push hE hx ht (hrel 0)
      rcases ih (Γ := Γ.push ty) (k := k + 1) hE' hFr hN' hwr (s.setTicks tk0) with
        ⟨l', ρ', tk, hE'', hV, hb⟩ | ⟨msg, why, tk, hV, hb⟩
      · left
        refine ⟨l', ρ', tk, ?_, fun r hD va kv st hst' => ?_,
          fun call t rest => (hstep call t rest).trans ?_⟩
        · rw [← e1 _ rfl]; simpa [codeSlots, Equiv.Corr.slotOf, Inst.resultTy] using hE''
        · rw [denote_code_cons, bind_bind]
          subst hst'
          refine (VRun_freeze2 r hD x dt a md va _ st hv hz).trans ?_
          simpa using hV r hD va kv (withLocals st (Maps.add x rv (locals st))) (by simp)
        · exact (hb call t rest).trans (by cases s; rfl)
      · right
        refine ⟨msg, why, tk, fun r hD va kv st hst' => ?_,
          fun call t rest => (hstep call t rest).trans ?_⟩
        · rw [denote_code_cons, bind_bind]
          subst hst'
          refine (VRun_freeze2 r hD x dt a md va _ st hv hz).trans ?_
          simpa using hV r hD va kv (withLocals st (Maps.add x rv (locals st))) (by simp)
        · exact (hb call t rest).trans (by cases s; rfl)

/-- **An F2fr block's code up to its first call**: `CodeCallFr.code_call_sim_fr` with
`prefix_sim2_fr`. -/
theorem code_call_sim2_fr {ι : PtrMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {pre rest : code dtyp} {id : instr_id} {ins : instr dtyp} {md : Equiv.Corr.VMd}
    {is : List Inst} (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (k : Nat)
    (hE : EnvRel ι sc Γ l ρ) (hC : CodeRel m sc (pre ++ ((id, ins), md) :: rest) is)
    (hF : pre.all (fun p => instrOkD2 true none p.1) = true)
    (hN : ((sc ++ codeSlots pre).filterMap _root_.id).Nodup)
    (hw : LLVM2Lean.IR.Inst.wfList m Γ k is = .ok ()) (s : St) :
    ∃ (isp : List Inst) (ic : Inst) (isr : List Inst),
      is = isp ++ ic :: isr ∧ CodeRel m sc pre isp ∧
      InstRel m (sc ++ codeSlots pre) id ins md ic ∧
      CodeRel m (sc ++ codeSlots pre ++ [Equiv.Corr.slotOf id]) rest isr ∧
      LLVM2Lean.IR.Inst.wf m (Γ ++ (isp.map Inst.resultTy).toArray) ic = .ok () ∧
      LLVM2Lean.IR.Inst.wfList m ((Γ ++ (isp.map Inst.resultTy).toArray).push ic.resultTy)
        (k + isp.length + 1) isr = .ok () ∧
      ((∃ (l' : local_env) (ρ' : Env) (tk : FVM.Ticks),
        EnvRel ι (sc ++ codeSlots pre) (Γ ++ (isp.map Inst.resultTy).toArray) l' ρ' ∧
        (∀ {T O : Type} (r : Runner T O), DrawLaw r → ∀ (va : Option _) (kv : Unit → CFGtop T)
            (st : FusedS), locals st = l →
          TauTo (r.run (ITree.bind (denote_code (pre ++ ((id, ins), md) :: rest) va) kv) st)
            (r.run (ITree.bind (denote_code (((id, ins), md) :: rest) va) kv) (withLocals st l'))) ∧
        ∀ (call : CallTarget → M Ret) (t : Term),
          (blockStep (instsB cfg m call f fn lb t ρ is)).run Orc.zero s =
            (blockStep (instsB cfg m call f fn lb t ρ' (ic :: isr))).run Orc.zero (s.setTicks tk)) ∨
      (∃ (msg : string) (why : String) (tk : FVM.Ticks),
        (∀ {T O : Type} (r : Runner T O), DrawLaw r → ∀ (va : Option _) (kv : Unit → CFGtop T)
            (st : FusedS), locals st = l →
          TauTo (r.run (ITree.bind (denote_code (pre ++ ((id, ins), md) :: rest) va) kv) st)
            (raiseUB msg)) ∧
        ∀ (call : CallTarget → M Ret) (t : Term),
          (blockStep (instsB cfg m call f fn lb t ρ is)).run Orc.zero s =
            .ret [] (.error (.ub why), s.setTicks tk))) := by
  obtain ⟨isp, is₂, rfl, hCp, hC2⟩ := codeRel_append hC
  cases hC2 with
  | @cons _ _ _ _ _ ic isr hI _ hR =>
  obtain ⟨hwp, hw2⟩ := wfList_append hw
  obtain ⟨hwc, hwr⟩ := wfList_cons hw2
  refine ⟨isp, ic, isr, rfl, hCp, hI, hR, hwc, hwr, ?_⟩
  rcases prefix_sim2_fr cfg f fn lb k hE hCp hF hN hwp s with
    ⟨l', ρ', tk, hE', hV, hL⟩ | ⟨msg, why, tk, hV, hL⟩
  · refine .inl ⟨l', ρ', tk, hE', fun r hD va kv st hst => ?_, fun call t => hL call t _⟩
    rw [denote_code_append, bind_bind]
    exact hV r hD va _ st hst
  · refine .inr ⟨msg, why, tk, fun r hD va kv st hst => ?_, fun call t => hL call t _⟩
    rw [denote_code_append, bind_bind]
    exact hV r hD va _ st hst

omit [Who] in
/-- **The first call of an F2fr code** (`instrOkD2 true (some defs)`): `CodeCallFr.code_first_call_fr`
over `instrOkD2`/`callOkD2`. -/
theorem code_first_call2_fr {defs : List function_id} :
    ∀ (c : code dtyp), c.all (fun p => instrOkD2 true (some defs) p.1) = true →
      c.all (fun p => instrOkD2 true none p.1) = true ∨
      ∃ (pre rest : code dtyp) (id : instr_id) (dt : dtyp) (fe : exp dtyp)
        (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
        (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd),
        c = pre ++ ((id, .INSTR_Call (dt, fe) args anns obs), md) :: rest ∧
        pre.all (fun p => instrOkD2 true none p.1) = true ∧
        callOkD2 defs id (.INSTR_Call (dt, fe) args anns obs) = true ∧
        rest.all (fun p => instrOkD2 true (some defs) p.1) = true
  | [], _ => .inl rfl
  | (((id, ins), md) :: c), h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have hsplit : (∃ (dt : dtyp) (fe : exp dtyp) (args : List ((dtyp × exp dtyp) × List param_attr))
        (anns : List (annotation dtyp)) (obs : List (operand_bundle dtyp)),
        ins = .INSTR_Call (dt, fe) args anns obs) ∨ instrOkD2 true none (id, ins) = true := by
      cases ins with
      | INSTR_Call fn args anns obs => exact .inl ⟨fn.1, fn.2, args, anns, obs, rfl⟩
      | _ => right; revert h1; cases id <;> simp [instrOkD2]
    rcases hsplit with ⟨dt, fe, args, anns, obs, rfl⟩ | h1'
    · exact .inr ⟨[], c, id, dt, fe, args, anns, obs, md, rfl, rfl, by simpa [instrOkD2] using h1, h2⟩
    · rcases code_first_call2_fr c h2 with h | ⟨pre, rest, id', dt, fe, args, anns, obs, md', rfl, hp, hc, hr⟩
      · exact .inl (by simp [h1', h])
      · exact .inr ⟨((id, ins), md) :: pre, rest, id', dt, fe, args, anns, obs, md', rfl,
          by simp [h1', hp], hc, hr⟩

end Block

end Equiv.Sim.InstrF2fr
