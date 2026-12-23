import Equiv.Sim.Call

/-!
# A block's code up to its first call

`code_call_sim`: in F1 a block's code is `pre ++ call :: rest`, with no call in `pre`. This file
relates the two sides' runs of `pre` and ends at the call site, in agreeing environments, with
`call_sim`'s premises available there (`InstRel` of the call at the extended scope, `Inst.wf` in
the extended context, and the well-formedness of the instructions after it).

* `codeRel_append`, `wfList_append`: `CodeRel` and `Inst.wfList` split along a concatenation.
* `prefix_sim`: `code_sim` for a code prefix, generic in what follows. Either every instruction
  of `pre` has a value, and then:
  - Vellvm's `denote_code pre` writes them (`codeLocals l pre = some l'`, for every `Runner` and
    every continuation);
  - LLVM2Lean's `instsB` over `isp ++ rest` steps to `instsB` over `rest` in the extended
    environment `ρ'`, for every configuration, **every call meaning `call`** (as in
    `blockStep_call_F1`: the prefix has no call, so it never consults it), label, terminator,
    oracle and state, with no event and no state change;
  - the environments agree at `sc ++ codeSlots pre`.

  Or some instruction of `pre` is undefined behaviour on both sides (and then
  `codeLocals l pre = none`).
* `code_call_sim`: the prefix up to the first call. LLVM2Lean's instructions split as
  `isp ++ ic :: isr`, the call is related (`InstRel`) to `ic` in the extended scope, and either
  the two runs reach the call in agreeing environments, or the prefix is undefined behaviour on
  both sides. At the call `call_sim` (Call.lean) applies with `hE := EnvRel …`, `hI`, `hw`.
* `code_first_call`: an F1 block's code (`instrOkD false (some defs)`) has no call
  (`instrOkD false none`, so `code_sim` applies), or it is `pre ++ call :: rest` with `pre`
  call-free and the call `callOkD`.

All Vellvm statements are for every `Runner`, so in particular for those whose call handler is
the program's `mcfg_ctx F` (`StepF1`, alternative 4).
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr
open Equiv.Bridge (PtrMap TyRel ValRel)
open Equiv.Corr (CodeRel InstRel ExpInstRel codeSlots instrOkD callOkD)
open LLVM2Lean.IR (Env Ctx Val Opd Inst Term Block Func Module FnId Label Ret Outcome Who
  SemCfg CallTarget M St instsB termB)
open FVM (Orc blockStep)

set_option autoImplicit false

namespace Equiv.Sim.CodeCall

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `CodeRel` of a concatenation: the second part is related in the scope extended by the
first's slots. -/
theorem codeRel_append {m : Module} :
    ∀ {sc : Equiv.Corr.Scope} {c₁ c₂ : code dtyp} {is : List Inst},
      CodeRel m sc (c₁ ++ c₂) is →
      ∃ is₁ is₂, is = is₁ ++ is₂ ∧ CodeRel m sc c₁ is₁ ∧ CodeRel m (sc ++ codeSlots c₁) c₂ is₂
  | sc, [], c₂, is, h => ⟨[], is, rfl, .nil, by simpa [codeSlots] using h⟩
  | sc, x :: c₁, c₂, is, h => by
    cases h with
    | @cons _ id ins md _ i is' hI hNA hR =>
      obtain ⟨is₁, is₂, rfl, h1, h2⟩ := codeRel_append hR
      exact ⟨i :: is₁, is₂, rfl, .cons hI hNA h1, by simpa [codeSlots, List.append_assoc] using h2⟩

/-- `Inst.wfList` of a concatenation. -/
theorem wfList_append {m : Module} :
    ∀ {Γ : Ctx} {k : Nat} {is₁ is₂ : List Inst},
      LLVM2Lean.IR.Inst.wfList m Γ k (is₁ ++ is₂) = .ok () →
      LLVM2Lean.IR.Inst.wfList m Γ k is₁ = .ok () ∧
        LLVM2Lean.IR.Inst.wfList m (Γ ++ (is₁.map Inst.resultTy).toArray) (k + is₁.length) is₂ = .ok ()
  | Γ, k, [], is₂, h => ⟨rfl, by simpa using h⟩
  | Γ, k, i :: is₁, is₂, h => by
    obtain ⟨h1, h2⟩ := wfList_cons (m := m) h
    obtain ⟨h3, h4⟩ := wfList_append h2
    refine ⟨?_, ?_⟩
    · simp only [LLVM2Lean.IR.Inst.wfList, h1, h3]; rfl
    · have e1 : Γ.push i.resultTy ++ (is₁.map Inst.resultTy).toArray =
          Γ ++ ((i :: is₁).map Inst.resultTy).toArray := by
        simp [← Array.append_singleton, Array.append_assoc]
      have e2 : k + 1 + is₁.length = k + (i :: is₁).length := by simp; omega
      rw [← e1, ← e2]; exact h4

section Block
variable [Who]

/-- `stepI_op`, with the slice chosen before the call meaning and the continuation. -/
theorem stepI_op' {m : Module} {sc : Equiv.Corr.Scope} {e : Equiv.Corr.VExp} {i : Inst}
    (hI : ExpInstRel m sc e i) (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (ρ : Env) :
    ∃ sl, ∀ (call : CallTarget → M Ret) (k : Val → LLVM2Lean.IR.BMl Ret),
      LLVM2Lean.IR.stepI cfg m call f fn lb ρ k i = LLVM2Lean.IR.execK cfg.fp m.target ρ i k sl := by
  cases hI <;> exact ⟨_, fun _ _ => rfl⟩

/-- **A call-free code prefix** (`instrOkD false none`, so no call and no `freeze`), generic in
what follows it on both sides (Vellvm's continuation, LLVM2Lean's remaining instructions `rest`
and terminator `t`) and in LLVM2Lean's call meaning `call`. See the module docstring. -/
theorem prefix_sim {ι : PtrMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {pre : code dtyp} {isp : List Inst} (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label)
    (k : Nat) (hE : EnvRel ι sc Γ l ρ) (hC : CodeRel m sc pre isp)
    (hF : pre.all (fun p => instrOkD false none p.1) = true)
    (hN : ((sc ++ codeSlots pre).filterMap id).Nodup)
    (hw : LLVM2Lean.IR.Inst.wfList m Γ k isp = .ok ()) :
    (∃ (l' : local_env) (ρ' : Env), codeLocals l pre = some l' ∧
      EnvRel ι (sc ++ codeSlots pre) (Γ ++ (isp.map Inst.resultTy).toArray) l' ρ' ∧
      (∀ {T O : Type} (r : Runner T O) (va : Option _) (kv : Unit → CFGtop T) (st : FusedS),
        locals st = l →
        TauTo (r.run (ITree.bind (denote_code pre va) kv) st) (r.run (kv ()) (withLocals st l'))) ∧
      ∀ (call : CallTarget → M Ret) (t : Term) (rest : List Inst) (o : Orc) (s : St),
        (blockStep (instsB cfg m call f fn lb t ρ (isp ++ rest))).run o s =
          (blockStep (instsB cfg m call f fn lb t ρ' rest)).run o s) ∨
    (∃ (msg : string) (why : String), codeLocals l pre = none ∧
      (∀ {T O : Type} (r : Runner T O) (va : Option _) (kv : Unit → CFGtop T) (st : FusedS),
        locals st = l → TauTo (r.run (ITree.bind (denote_code pre va) kv) st) (raiseUB msg)) ∧
      ∀ (call : CallTarget → M Ret) (t : Term) (rest : List Inst) (o : Orc) (s : St),
        (blockStep (instsB cfg m call f fn lb t ρ (isp ++ rest))).run o s =
          .ret [] (.error (.ub why), s)) := by
  induction hC generalizing Γ l ρ k with
  | nil =>
    left
    refine ⟨l, ρ, rfl, by simpa [codeSlots] using hE, fun r va kv st hst => ?_,
      fun _ _ _ _ _ => rfl⟩
    subst hst
    rw [denote_code_nil, bind_ret_l, withLocals_locals]
    exact TauTo.refl _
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
    obtain ⟨sl, hst⟩ := stepI_op' hER cfg f fn lb ρ
    obtain ⟨r, y, dt, hop, hex, hty, hrel, hoom⟩ :=
      instr_sim (H := LLVM2Lean.IR.Mem) cfg.fp sl hE hER hF1 hw1
    have hstep : ∀ (v : Val), y = .ok v → ∀ (call : CallTarget → M Ret) (t : Term)
        (rest : List Inst) (o : Orc) (s : St),
        (blockStep (instsB cfg m call f fn lb t ρ ((i :: is) ++ rest))).run o s =
          (blockStep (instsB cfg m call f fn lb t (ρ.push v) (is ++ rest))).run o s := by
      intro v hy call t rest o s; subst hy
      simp only [List.cons_append, instsB, hst, LLVM2Lean.IR.execK, FVM.blockStep_lift_bind]
      rw [Equiv.Sim.Instr.exec_tgt_op hER ρ [] cfg.fp sl m.target, show (Inst.exec ρ i [] cfg.fp sl : M Val) = _ from hex]; simp
    cases hrel with
    | oom => exact absurd rfl hoom
    | ub msg why =>
      right
      refine ⟨msg, why, by simp [codeLocals, instrLocals, hop], fun r va kv st hst' => ?_,
        fun call t rest o s => ?_⟩
      · rw [denote_code_cons, bind_bind]
        exact VRun_instr_op_ub r x e md va _ st msg (hst' ▸ hop)
      · simp only [List.cons_append, instsB, hst, LLVM2Lean.IR.execK, FVM.blockStep_lift_bind]
        rw [Equiv.Sim.Instr.exec_tgt_op hER ρ [] cfg.fp sl m.target, show (Inst.exec ρ i [] cfg.fp sl : M Val) = _ from hex]; simp
    | val v w hv =>
      have hE' := EnvRel.push hE hx hty hv
      have hl1 : instrLocals l ((IId x, INSTR_Op e), md) = some (Maps.add x v l) := by
        simp [instrLocals, hop]
      rcases ih (Γ := Γ.push i.resultTy) (k := k + 1) hE' hFr hN' hwr with
        ⟨l', ρ', hc, hE'', hV, hL⟩ | ⟨msg, why, hc, hv', hL⟩
      · left
        refine ⟨l', ρ', by simp [codeLocals, hl1, hc], ?_, fun r va kv st hst' => ?_,
          fun call t rest o s => (hstep w rfl call t rest o s).trans (hL call t rest o s)⟩
        · have e1 : Γ.push i.resultTy ++ (is.map Inst.resultTy).toArray =
              Γ ++ ((i :: is).map Inst.resultTy).toArray := by
            simp [← Array.append_singleton, Array.append_assoc]
          rw [← e1]; simpa [codeSlots, Equiv.Corr.slotOf] using hE''
        · rw [denote_code_cons, bind_bind]
          refine (VRun_instr r _ va _ st _ (hst' ▸ hl1)).trans ?_
          subst hst'
          simpa using hV r va kv (withLocals st (Maps.add x v (locals st))) (by simp)
      · right
        refine ⟨msg, why, by simp [codeLocals, hl1, hc], fun r va kv st hst' => ?_,
          fun call t rest o s => (hstep w rfl call t rest o s).trans (hL call t rest o s)⟩
        rw [denote_code_cons, bind_bind]
        refine (VRun_instr r _ va _ st _ (hst' ▸ hl1)).trans ?_
        subst hst'
        simpa using hv' r va kv (withLocals st (Maps.add x v (locals st))) (by simp)

/-- **A block's code up to its first call** `pre ++ ((id, ins), md) :: rest`, `pre` call-free
(see the module docstring). LLVM2Lean's instructions split as `isp ++ ic :: isr` along `CodeRel`;
the call is related to `ic` at the scope `sc ++ codeSlots pre` and is well formed in the context
`Γ'` of the prefix's end. Then either both sides reach the call, Vellvm with locals `l'`, LLVM2Lean
in environment `ρ'`, and `EnvRel` holds there (so `call_sim` applies with `hE := hE'`, `hI`, `hw`),
for every runner, continuation, call meaning `call`, oracle and state; or the prefix is undefined
behaviour on both sides. -/
theorem code_call_sim {ι : PtrMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {pre rest : code dtyp} {id : instr_id} {ins : instr dtyp} {md : Equiv.Corr.VMd}
    {is : List Inst} (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (k : Nat)
    (hE : EnvRel ι sc Γ l ρ) (hC : CodeRel m sc (pre ++ ((id, ins), md) :: rest) is)
    (hF : pre.all (fun p => instrOkD false none p.1) = true)
    (hN : ((sc ++ codeSlots pre).filterMap _root_.id).Nodup)
    (hw : LLVM2Lean.IR.Inst.wfList m Γ k is = .ok ()) :
    ∃ (isp : List Inst) (ic : Inst) (isr : List Inst),
      is = isp ++ ic :: isr ∧ CodeRel m sc pre isp ∧
      InstRel m (sc ++ codeSlots pre) id ins md ic ∧
      CodeRel m (sc ++ codeSlots pre ++ [Equiv.Corr.slotOf id]) rest isr ∧
      LLVM2Lean.IR.Inst.wf m (Γ ++ (isp.map Inst.resultTy).toArray) ic = .ok () ∧
      LLVM2Lean.IR.Inst.wfList m ((Γ ++ (isp.map Inst.resultTy).toArray).push ic.resultTy)
        (k + isp.length + 1) isr = .ok () ∧
      ((∃ (l' : local_env) (ρ' : Env), codeLocals l pre = some l' ∧
        EnvRel ι (sc ++ codeSlots pre) (Γ ++ (isp.map Inst.resultTy).toArray) l' ρ' ∧
        (∀ {T O : Type} (r : Runner T O) (va : Option _) (kv : Unit → CFGtop T) (st : FusedS),
          locals st = l →
          TauTo (r.run (ITree.bind (denote_code (pre ++ ((id, ins), md) :: rest) va) kv) st)
            (r.run (ITree.bind (denote_code (((id, ins), md) :: rest) va) kv) (withLocals st l'))) ∧
        ∀ (call : CallTarget → M Ret) (t : Term) (o : Orc) (s : St),
          (blockStep (instsB cfg m call f fn lb t ρ is)).run o s =
            (blockStep (instsB cfg m call f fn lb t ρ' (ic :: isr))).run o s) ∨
      (∃ (msg : string) (why : String), codeLocals l pre = none ∧
        (∀ {T O : Type} (r : Runner T O) (va : Option _) (kv : Unit → CFGtop T) (st : FusedS),
          locals st = l →
          TauTo (r.run (ITree.bind (denote_code (pre ++ ((id, ins), md) :: rest) va) kv) st)
            (raiseUB msg)) ∧
        ∀ (call : CallTarget → M Ret) (t : Term) (o : Orc) (s : St),
          (blockStep (instsB cfg m call f fn lb t ρ is)).run o s = .ret [] (.error (.ub why), s))) := by
  obtain ⟨isp, is₂, rfl, hCp, hC2⟩ := codeRel_append hC
  cases hC2 with
  | @cons _ _ _ _ _ ic isr hI _ hR =>
  obtain ⟨hwp, hw2⟩ := wfList_append hw
  obtain ⟨hwc, hwr⟩ := wfList_cons hw2
  refine ⟨isp, ic, isr, rfl, hCp, hI, hR, hwc, hwr, ?_⟩
  rcases prefix_sim cfg f fn lb k hE hCp hF hN hwp with
    ⟨l', ρ', hc, hE', hV, hL⟩ | ⟨msg, why, hc, hV, hL⟩
  · refine .inl ⟨l', ρ', hc, hE', fun r va kv st hst => ?_, fun call t o s => hL call t _ o s⟩
    rw [denote_code_append, bind_bind]
    exact hV r va _ st hst
  · refine .inr ⟨msg, why, hc, fun r va kv st hst => ?_, fun call t o s => hL call t _ o s⟩
    rw [denote_code_append, bind_bind]
    exact hV r va _ st hst

omit [Who] in
/-- **The first call of an F1 code** (`instrOkD false (some defs)`): either the code has no call
(`instrOkD false none`, `code_sim`'s hypothesis), or it is `pre ++ call :: rest` with `pre`
call-free and the call `callOkD defs` (`call_sim`'s hypothesis). -/
theorem code_first_call {defs : List function_id} :
    ∀ (c : code dtyp), c.all (fun p => instrOkD false (some defs) p.1) = true →
      c.all (fun p => instrOkD false none p.1) = true ∨
      ∃ (pre rest : code dtyp) (id : instr_id) (dt : dtyp) (fe : exp dtyp)
        (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
        (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd),
        c = pre ++ ((id, .INSTR_Call (dt, fe) args anns obs), md) :: rest ∧
        pre.all (fun p => instrOkD false none p.1) = true ∧
        callOkD defs id (.INSTR_Call (dt, fe) args anns obs) = true ∧
        rest.all (fun p => instrOkD false (some defs) p.1) = true
  | [], _ => .inl rfl
  | (((id, ins), md) :: c), h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have hsplit : (∃ (dt : dtyp) (fe : exp dtyp) (args : List ((dtyp × exp dtyp) × List param_attr))
        (anns : List (annotation dtyp)) (obs : List (operand_bundle dtyp)),
        ins = .INSTR_Call (dt, fe) args anns obs) ∨ instrOkD false none (id, ins) = true := by
      cases ins with
      | INSTR_Call fn args anns obs => exact .inl ⟨fn.1, fn.2, args, anns, obs, rfl⟩
      | _ => right; revert h1; cases id <;> simp [instrOkD]
    rcases hsplit with ⟨dt, fe, args, anns, obs, rfl⟩ | h1'
    · exact .inr ⟨[], c, id, dt, fe, args, anns, obs, md, rfl, rfl, by simpa [instrOkD] using h1, h2⟩
    · rcases code_first_call c h2 with h | ⟨pre, rest, id', dt, fe, args, anns, obs, md', rfl, hp, hc, hr⟩
      · exact .inl (by simp [h1', h])
      · exact .inr ⟨((id, ins), md) :: pre, rest, id', dt, fe, args, anns, obs, md', rfl,
          by simp [h1', hp], hc, hr⟩

end Block

end Equiv.Sim.CodeCall
