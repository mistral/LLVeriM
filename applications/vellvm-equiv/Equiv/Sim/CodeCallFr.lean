import Equiv.Sim.CodeCall
import Equiv.Sim.InstrFr

/-!
# A block's code up to its first call, with `freeze`

`CodeCall` (`prefix_sim`, `code_call_sim`, `code_first_call`) with `InstrFr.code_sim_fr`'s two
changes: the prefix may contain `freeze` (`instrOkD true none`), so

* the Vellvm statements are for runners with the draw law (`InstrFr.DrawLaw`), and are the runner
  statements themselves (`codeLocals` has no `freeze` case);
* LLVM2Lean runs at `Orc.zero`, and its state after the prefix is `s.setTicks tk` (one `.int`
  choice per `freeze`).

As in `CodeCall`, LLVM2Lean's statements hold for every call meaning, terminator and rest of the
block (the prefix has no call).

* `freeze_step_all`: `InstrFr.freeze_step` for every call meaning, terminator and rest.
* `prefix_sim_fr`, `code_call_sim_fr`, `code_first_call_fr`.
* `prefix_simG`, `code_call_simG`, `code_first_callG`: both in one, over the flag `fr`
  for `RelF1`'s code-step spine.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.VFreeze Equiv.Sim.Instr Equiv.Sim.InstrFr Equiv.Sim.CodeCall
open Equiv.Bridge (PtrMap TyRel ValRel)
open Equiv.Ops (ResultRel RetsTo vfreeze runMG)
open Equiv.Corr (OpdRel CodeRel InstRel ExpInstRel codeSlots atomD opOkD instrOkD callOkD)
open LLVM2Lean.IR (Env Ctx Val Opd Inst Term Block Func Module FnId Label Ret Outcome Who
  SemCfg CallTarget M St instsB termB)
open FVM (Orc blockStep)

set_option autoImplicit false

namespace Equiv.Sim.CodeCallFr

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

section Block
variable [Who]

/-- **`%x = freeze iN a`** (`InstrFr.freeze_step`) for every call meaning `call`, terminator and
rest of the block: the values do not depend on them. -/
theorem freeze_step_all {ι : PtrMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {sz : positive} {e : exp dtyp} {t : LLVM2Lean.IR.Ty} {a : Opd}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (hE : EnvRel ι sc Γ l ρ)
    (ht : TyRel (.DTYPE_Base (.DTYPE_I sz)) t) (ho : OpdRel m sc (.DTYPE_Base (.DTYPE_I sz)) e a)
    (ha : atomD e = true) (hw : LLVM2Lean.IR.Inst.wf m Γ (.freeze t a) = .ok ()) (s : St) :
    ∃ (dv : dvalue) (w : Val) (rv : dvalue) (x' : Val),
      atomVal l (some (.DTYPE_Base (.DTYPE_I sz))) e = some dv ∧
      ValRel ι (.DTYPE_Base (.DTYPE_I sz)) dv w ∧
      RetsTo (vfreeze (.DTYPE_Base (.DTYPE_I sz)) dv) rv ∧
      ValRel ι (.DTYPE_Base (.DTYPE_I sz)) rv x' ∧
      ∀ (call : CallTarget → M Ret) (tm : Term) (is : List Inst),
        (blockStep (instsB cfg m call f fn lb tm ρ (.freeze t a :: is))).run Orc.zero s =
          (blockStep (instsB cfg m call f fn lb tm (ρ.push x') is)).run Orc.zero
            (FVM.HasTicks.bump s .int) := by
  obtain ⟨hops, -⟩ := Inst.wf_ok hw
  cases ht
  have hc := hops (a, .int sz.toNat) (by simp [LLVM2Lean.IR.Inst.opdTys])
  obtain ⟨dv, w, hv, he, hr⟩ := opd_sim (H := LLVM2Lean.IR.Mem) hE ho ha (TyRel.int sz) hc
  obtain ⟨rv, x', hrt, hrun, hrel⟩ := Equiv.Ops.freeze_agree_zero ι (.int sz) hr s
  obtain ⟨p, rfl⟩ := ValRel.int_shape hr
  have hex : ∀ sl, (Inst.exec ρ (.freeze (.int sz.toNat) a) [] cfg.fp sl m.target : M Val) =
      LLVM2Lean.IR.freezeVal (.int sz.toNat p) := by
    intro sl; simp only [LLVM2Lean.IR.Inst.exec, he, pure_bind]
  have hrunL := Equiv.Ops.freezeVal_run_scalar (H := LLVM2Lean.IR.Mem) (.int sz.toNat p) rfl Orc.zero s
  have hx' : x' = ((Val.int sz.toNat p).freezeWith
      (LLVM2Lean.IR.FreezeChoice.ofList [Orc.zero.int (FVM.HasTicks.tick s .int)]) 0).1 := by
    have h2 := Equiv.Ops.runMG_freezeVal_scalar (H := LLVM2Lean.IR.Mem) (.int sz.toNat p) rfl Orc.zero s
    rw [h2] at hrun; cases hrun; rfl
  subst hx'
  refine ⟨dv, _, rv, _, hv, hr, hrt, hrel, fun call tm is => ?_⟩
  obtain ⟨sl, hst⟩ := stepI_op (cfg := cfg) (call := call) (f := f) (fn := fn)
    (ExpInstRel.freeze (m := m) (sc := sc) (TyRel.int sz) ho) lb ρ
    (fun v => instsB cfg m call f fn lb tm (ρ.push v) is)
  simp only [instsB, hst, LLVM2Lean.IR.execK, FVM.blockStep_lift_bind]
  rw [hex sl, FVM.SemM.run_bind_ok hrunL]
  simp

/-- **A call-free code prefix with `freeze`** (`instrOkD true none`), at `Orc.zero` from state `s`:
`CodeCall.prefix_sim` with `code_sim_fr`'s changes (module docstring). -/
theorem prefix_sim_fr {ι : PtrMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {pre : code dtyp} {isp : List Inst} (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label)
    (k : Nat) (hE : EnvRel ι sc Γ l ρ) (hC : CodeRel m sc pre isp)
    (hF : pre.all (fun p => instrOkD true none p.1) = true)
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
    | call _ => simp [instrOkD] at hF1
    | alloca => simp [instrOkD] at hF1
    | load => simp [instrOkD] at hF1
    | store => simp [instrOkD] at hF1
    | @op x e _ _ hER =>
    simp only [instrOkD] at hF1
    have hN' : ((sc ++ [some x]) ++ codeSlots rest').filterMap id |>.Nodup := by
      simpa [codeSlots, Equiv.Corr.slotOf] using hN
    have hx : x ∉ sc.filterMap id := by
      have := hN'; simp only [List.filterMap_append, List.append_assoc] at this
      exact fun hm => (List.nodup_append.1 this).2.2 x hm x (by simp) rfl
    have e1 : ∀ t : LLVM2Lean.IR.Ty, t = i.resultTy →
        Γ.push t ++ (is.map Inst.resultTy).toArray = Γ ++ ((i :: is).map Inst.resultTy).toArray := by
      intro t ht; subst ht; simp [← Array.append_singleton, Array.append_assoc]
    rcases opOkD_fr hF1 with hF0 | ⟨dt, a, rfl⟩
    · -- an F0 operation: `prefix_sim`'s step
      obtain ⟨sl, hst⟩ := stepI_op' hER cfg f fn lb ρ
      obtain ⟨r, y, dt, hop, hex, hty, hrel, hoom⟩ :=
        instr_sim (H := LLVM2Lean.IR.Mem) cfg.fp sl hE hER hF0 hw1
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
        · rw [denote_code_cons, bind_bind]
          exact VRun_instr_op_ub r x e md va _ st msg (hst' ▸ hop)
        · simp only [List.cons_append, instsB, hst, LLVM2Lean.IR.execK, FVM.blockStep_lift_bind]
          rw [Equiv.Sim.Instr.exec_tgt_op hER ρ [] cfg.fp sl m.target, show (Inst.exec ρ i [] cfg.fp sl : M Val) = _ from hex]; cases s; simp; rfl
      | val v w hv =>
        have hE' := EnvRel.push hE hx hty hv
        have hl1 : instrLocals l ((IId x, INSTR_Op e), md) = some (Maps.add x v l) := by
          simp [instrLocals, hop]
        rcases ih (Γ := Γ.push i.resultTy) (k := k + 1) hE' hFr hN' hwr s with
          ⟨l', ρ', tk, hE'', hV, hb⟩ | ⟨msg, why, tk, hV, hb⟩
        · left
          refine ⟨l', ρ', tk, ?_, fun r hD va kv st hst' => ?_,
            fun call t rest => (hstep w rfl call t rest).trans (hb call t rest)⟩
          · rw [← e1 _ rfl]; simpa [codeSlots, Equiv.Corr.slotOf] using hE''
          · rw [denote_code_cons, bind_bind]
            refine (VRun_instr r _ va _ st _ (hst' ▸ hl1)).trans ?_
            subst hst'
            simpa using hV r hD va kv (withLocals st (Maps.add x v (locals st))) (by simp)
        · right
          refine ⟨msg, why, tk, fun r hD va kv st hst' => ?_,
            fun call t rest => (hstep w rfl call t rest).trans (hb call t rest)⟩
          rw [denote_code_cons, bind_bind]
          refine (VRun_instr r _ va _ st _ (hst' ▸ hl1)).trans ?_
          subst hst'
          simpa using hV r hD va kv (withLocals st (Maps.add x v (locals st))) (by simp)
    · -- `freeze`
      cases hER with
      | @freeze _ _ ty a' ht ho =>
      simp only [opOkD, Equiv.Corr.intAtomD, Bool.true_and, Bool.and_eq_true] at hF1
      obtain ⟨hint, ha⟩ := hF1
      cases ht with
      | int sz => ?_
      | _ => simp [Equiv.Corr.intTyD] at hint
      obtain ⟨dv, w, rv, x', hv, hr, hrt, hrel, hstep⟩ :=
        freeze_step_all cfg f fn lb hE (TyRel.int sz) ho ha hw1 s
      have hE' := EnvRel.push hE hx (TyRel.int sz) hrel
      rcases ih (Γ := Γ.push (.int sz.toNat)) (k := k + 1) hE' hFr hN' hwr (FVM.HasTicks.bump s .int) with
        ⟨l', ρ', tk, hE'', hV, hb⟩ | ⟨msg, why, tk, hV, hb⟩
      · left
        refine ⟨l', ρ', tk, ?_, fun r hD va kv st hst' => ?_,
          fun call t rest => (hstep call t _).trans ?_⟩
        · rw [← e1 _ rfl]; simpa [codeSlots, Equiv.Corr.slotOf, Inst.resultTy] using hE''
        · rw [denote_code_cons, bind_bind]
          subst hst'
          refine (VRun_freeze r hD x sz a md va _ st hv hr hrt).trans ?_
          simpa using hV r hD va kv (withLocals st (Maps.add x rv (locals st))) (by simp)
        · exact (hb call t rest).trans (by cases s; rfl)
      · right
        refine ⟨msg, why, tk, fun r hD va kv st hst' => ?_,
          fun call t rest => (hstep call t _).trans ?_⟩
        · rw [denote_code_cons, bind_bind]
          subst hst'
          refine (VRun_freeze r hD x sz a md va _ st hv hr hrt).trans ?_
          simpa using hV r hD va kv (withLocals st (Maps.add x rv (locals st))) (by simp)
        · exact (hb call t rest).trans (by cases s; rfl)

/-- **A block's code up to its first call, with `freeze`**: `CodeCall.code_call_sim` with
`prefix_sim_fr`. -/
theorem code_call_sim_fr {ι : PtrMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {pre rest : code dtyp} {id : instr_id} {ins : instr dtyp} {md : Equiv.Corr.VMd}
    {is : List Inst} (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (k : Nat)
    (hE : EnvRel ι sc Γ l ρ) (hC : CodeRel m sc (pre ++ ((id, ins), md) :: rest) is)
    (hF : pre.all (fun p => instrOkD true none p.1) = true)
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
  rcases prefix_sim_fr cfg f fn lb k hE hCp hF hN hwp s with
    ⟨l', ρ', tk, hE', hV, hL⟩ | ⟨msg, why, tk, hV, hL⟩
  · refine .inl ⟨l', ρ', tk, hE', fun r hD va kv st hst => ?_, fun call t => hL call t _⟩
    rw [denote_code_append, bind_bind]
    exact hV r hD va _ st hst
  · refine .inr ⟨msg, why, tk, fun r hD va kv st hst => ?_, fun call t => hL call t _⟩
    rw [denote_code_append, bind_bind]
    exact hV r hD va _ st hst

omit [Who] in
/-- **The first call of an F1fr code** (`instrOkD true (some defs)`): `CodeCall.code_first_call`
with `freeze`. -/
theorem code_first_call_fr {defs : List function_id} :
    ∀ (c : code dtyp), c.all (fun p => instrOkD true (some defs) p.1) = true →
      c.all (fun p => instrOkD true none p.1) = true ∨
      ∃ (pre rest : code dtyp) (id : instr_id) (dt : dtyp) (fe : exp dtyp)
        (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
        (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd),
        c = pre ++ ((id, .INSTR_Call (dt, fe) args anns obs), md) :: rest ∧
        pre.all (fun p => instrOkD true none p.1) = true ∧
        callOkD defs id (.INSTR_Call (dt, fe) args anns obs) = true ∧
        rest.all (fun p => instrOkD true (some defs) p.1) = true
  | [], _ => .inl rfl
  | (((id, ins), md) :: c), h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have hsplit : (∃ (dt : dtyp) (fe : exp dtyp) (args : List ((dtyp × exp dtyp) × List param_attr))
        (anns : List (annotation dtyp)) (obs : List (operand_bundle dtyp)),
        ins = .INSTR_Call (dt, fe) args anns obs) ∨ instrOkD true none (id, ins) = true := by
      cases ins with
      | INSTR_Call fn args anns obs => exact .inl ⟨fn.1, fn.2, args, anns, obs, rfl⟩
      | _ => right; revert h1; cases id <;> simp [instrOkD]
    rcases hsplit with ⟨dt, fe, args, anns, obs, rfl⟩ | h1'
    · exact .inr ⟨[], c, id, dt, fe, args, anns, obs, md, rfl, rfl, by simpa [instrOkD] using h1, h2⟩
    · rcases code_first_call_fr c h2 with h | ⟨pre, rest, id', dt, fe, args, anns, obs, md', rfl, hp, hc, hr⟩
      · exact .inl (by simp [h1', h])
      · exact .inr ⟨((id, ins), md) :: pre, rest, id', dt, fe, args, anns, obs, md', rfl,
          by simp [h1', hp], hc, hr⟩

/-! ## With or without `freeze`

`CodeCall`'s and this file's statements in one, over the flag `fr` of `instrOkD`: the Vellvm
statements are for runners with the draw law when `fr = true` (for every runner otherwise), and
LLVM2Lean runs at an oracle `o` that is `Orc.zero` when `fr = true`, its state after the prefix
`s.setTicks tk` (`tk = s.ticks` when `fr = false`). `RelF1`'s code-step spine is stated over them. -/

omit [Who] in
theorem setTicks_ticks (s : St) : s.setTicks s.ticks = s := by cases s; rfl

/-- **A call-free code prefix, with `freeze` or not**: `CodeCall.prefix_sim` (`fr = false`) or
`prefix_sim_fr` (`fr = true`). -/
theorem prefix_simG {ι : PtrMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {pre : code dtyp} {isp : List Inst} (fr : Bool) (o : Orc) (ho : fr = true → o = Orc.zero)
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label)
    (k : Nat) (hE : EnvRel ι sc Γ l ρ) (hC : CodeRel m sc pre isp)
    (hF : pre.all (fun p => instrOkD fr none p.1) = true)
    (hN : ((sc ++ codeSlots pre).filterMap id).Nodup)
    (hw : LLVM2Lean.IR.Inst.wfList m Γ k isp = .ok ()) (s : St) :
    (∃ (l' : local_env) (ρ' : Env) (tk : FVM.Ticks),
      EnvRel ι (sc ++ codeSlots pre) (Γ ++ (isp.map Inst.resultTy).toArray) l' ρ' ∧
      (∀ {T O : Type} (r : Runner T O), (fr = true → DrawLaw r) → ∀ (va : Option _)
          (kv : Unit → CFGtop T) (st : FusedS), locals st = l →
        TauTo (r.run (ITree.bind (denote_code pre va) kv) st) (r.run (kv ()) (withLocals st l'))) ∧
      ∀ (call : CallTarget → M Ret) (t : Term) (rest : List Inst),
        (blockStep (instsB cfg m call f fn lb t ρ (isp ++ rest))).run o s =
          (blockStep (instsB cfg m call f fn lb t ρ' rest)).run o (s.setTicks tk)) ∨
    (∃ (msg : string) (why : String) (tk : FVM.Ticks),
      (∀ {T O : Type} (r : Runner T O), (fr = true → DrawLaw r) → ∀ (va : Option _)
          (kv : Unit → CFGtop T) (st : FusedS), locals st = l →
        TauTo (r.run (ITree.bind (denote_code pre va) kv) st) (raiseUB msg)) ∧
      ∀ (call : CallTarget → M Ret) (t : Term) (rest : List Inst),
        (blockStep (instsB cfg m call f fn lb t ρ (isp ++ rest))).run o s =
          .ret [] (.error (.ub why), s.setTicks tk)) := by
  cases fr with
  | false =>
    rcases prefix_sim cfg f fn lb k hE hC hF hN hw with
      ⟨l', ρ', -, hE', hV, hL⟩ | ⟨msg, why, -, hV, hL⟩
    · exact .inl ⟨l', ρ', s.ticks, hE', fun r _ => hV r,
        fun call t rest => (hL call t rest o s).trans (by rw [setTicks_ticks])⟩
    · exact .inr ⟨msg, why, s.ticks, fun r _ => hV r,
        fun call t rest => (hL call t rest o s).trans (by rw [setTicks_ticks])⟩
  | true =>
    obtain rfl := ho rfl
    rcases prefix_sim_fr cfg f fn lb k hE hC hF hN hw s with
      ⟨l', ρ', tk, hE', hV, hL⟩ | ⟨msg, why, tk, hV, hL⟩
    · exact .inl ⟨l', ρ', tk, hE', fun r hD => hV r (hD rfl), hL⟩
    · exact .inr ⟨msg, why, tk, fun r hD => hV r (hD rfl), hL⟩

/-- **A block's code up to its first call, with `freeze` or not**: `CodeCall.code_call_sim`
(`fr = false`) or `code_call_sim_fr` (`fr = true`). -/
theorem code_call_simG {ι : PtrMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {pre rest : code dtyp} {id : instr_id} {ins : instr dtyp} {md : Equiv.Corr.VMd}
    {is : List Inst} (fr : Bool) (o : Orc) (ho : fr = true → o = Orc.zero)
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (k : Nat)
    (hE : EnvRel ι sc Γ l ρ) (hC : CodeRel m sc (pre ++ ((id, ins), md) :: rest) is)
    (hF : pre.all (fun p => instrOkD fr none p.1) = true)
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
        (∀ {T O : Type} (r : Runner T O), (fr = true → DrawLaw r) → ∀ (va : Option _)
            (kv : Unit → CFGtop T) (st : FusedS), locals st = l →
          TauTo (r.run (ITree.bind (denote_code (pre ++ ((id, ins), md) :: rest) va) kv) st)
            (r.run (ITree.bind (denote_code (((id, ins), md) :: rest) va) kv) (withLocals st l'))) ∧
        ∀ (call : CallTarget → M Ret) (t : Term),
          (blockStep (instsB cfg m call f fn lb t ρ is)).run o s =
            (blockStep (instsB cfg m call f fn lb t ρ' (ic :: isr))).run o (s.setTicks tk)) ∨
      (∃ (msg : string) (why : String) (tk : FVM.Ticks),
        (∀ {T O : Type} (r : Runner T O), (fr = true → DrawLaw r) → ∀ (va : Option _)
            (kv : Unit → CFGtop T) (st : FusedS), locals st = l →
          TauTo (r.run (ITree.bind (denote_code (pre ++ ((id, ins), md) :: rest) va) kv) st)
            (raiseUB msg)) ∧
        ∀ (call : CallTarget → M Ret) (t : Term),
          (blockStep (instsB cfg m call f fn lb t ρ is)).run o s =
            .ret [] (.error (.ub why), s.setTicks tk))) := by
  cases fr with
  | false =>
    obtain ⟨isp, ic, isr, h1, h2, h3, h4, h5, h6, hcs⟩ := code_call_sim cfg f fn lb k hE hC hF hN hw
    refine ⟨isp, ic, isr, h1, h2, h3, h4, h5, h6, ?_⟩
    rcases hcs with ⟨l', ρ', -, hE', hV, hL⟩ | ⟨msg, why, -, hV, hL⟩
    · exact .inl ⟨l', ρ', s.ticks, hE', fun r _ => hV r,
        fun call t => (hL call t o s).trans (by rw [setTicks_ticks])⟩
    · exact .inr ⟨msg, why, s.ticks, fun r _ => hV r,
        fun call t => (hL call t o s).trans (by rw [setTicks_ticks])⟩
  | true =>
    obtain rfl := ho rfl
    obtain ⟨isp, ic, isr, h1, h2, h3, h4, h5, h6, hcs⟩ := code_call_sim_fr cfg f fn lb k hE hC hF hN hw s
    refine ⟨isp, ic, isr, h1, h2, h3, h4, h5, h6, ?_⟩
    rcases hcs with ⟨l', ρ', tk, hE', hV, hL⟩ | ⟨msg, why, tk, hV, hL⟩
    · exact .inl ⟨l', ρ', tk, hE', fun r hD => hV r (hD rfl), hL⟩
    · exact .inr ⟨msg, why, tk, fun r hD => hV r (hD rfl), hL⟩

omit [Who] in
/-- **The first call of a code, with `freeze` or not**: `CodeCall.code_first_call` or
`code_first_call_fr`. -/
theorem code_first_callG {defs : List function_id} (fr : Bool) :
    ∀ (c : code dtyp), c.all (fun p => instrOkD fr (some defs) p.1) = true →
      c.all (fun p => instrOkD fr none p.1) = true ∨
      ∃ (pre rest : code dtyp) (id : instr_id) (dt : dtyp) (fe : exp dtyp)
        (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
        (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd),
        c = pre ++ ((id, .INSTR_Call (dt, fe) args anns obs), md) :: rest ∧
        pre.all (fun p => instrOkD fr none p.1) = true ∧
        callOkD defs id (.INSTR_Call (dt, fe) args anns obs) = true ∧
        rest.all (fun p => instrOkD fr (some defs) p.1) = true := by
  cases fr
  · exact code_first_call
  · exact code_first_call_fr

end Block

end Equiv.Sim.CodeCallFr
