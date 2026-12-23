import Equiv.Sim.CallF4
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr Equiv.Sim.InstrF3
open Equiv.Sim.CallF3 (PlainVS plainVS_ptr plainVS_poison plainVS_of_plainV plainVS_of_checkAttrs
  checkAttrs_empty_tyD3 PtrShape beginCall3 run_resumeI3_ret anns_tail_of_D3)
open Equiv.Sim.InstrF4Mem (EvalsTo AddrCase4 LivePtrB GlobalOpd VRun_atom4)
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4 atomVal4 isGlobalD)
open Equiv.Bridge (PtrMap TyRel ValRel MemMap VState)
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Sim.L Equiv.Sim.Call
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-! # `call_sim4` with its continuation named (lock step 2, `CallPin` at the call leg)

`CallF4.call_sim4` with one more conjunct: the continuation `post` is `denote_instr`'s own,
`Call.callPost id dt anns md` (as `CallF3.call_sim3` states). The proof is `call_sim4`'s; the
continuation it builds is `callPost`. `ExactThread.step`'s `CallPin` premise needs it
(`PrefixLockGenCallStep`). No existing statement changes. Standard axioms only; no `sorry`.
-/

namespace Equiv.Sim.CallF4

section CallL
variable [Who] {o : Orc} {cfg : SemCfg} {m : Module}

/-- **`call_sim4` with its continuation named**: `call_sim4`'s conclusion and `post = callPost id dt anns md`
(`CallF3.call_sim3`'s last conjunct). `call_sim4` (`CallF3.call_sim3` with `callOkD4`): arguments
read by `atomVal4` (`@g` from Vellvm's global environment `genv`, related by `GlobalsLive4`),
related at `μ.ι`, evaluated on LLVM2Lean's side by `EvalsTo` with empty checks at the call state
(`CallF4`), each with its source (`ArgSrc4`). The callee is not a declaration (`hnd`) and not one of
Vellvm's intrinsics (`hni`). -/
theorem call_sim4_post {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {id : instr_id} {dt : dtyp} {fe : exp dtyp}
    {args : List ((dtyp × exp dtyp) × List param_attr)} {anns : List (annotation dtyp)}
    {obs : List (operand_bundle dtyp)} {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call}
    {names libs : List function_id} {gl : List global_id} {ha : Bool} {s₀ : St}
    {ex : Option local_id} {genv : Vellvm.Semantics.Handlers.Global.global_env}
    (hE : EnvRel μ.ι sc Γ l ρ) (hL : LocalsLive4 μ s₀.mem ex l ρ) (hG : GlobalsLive4 μ m genv s₀)
    (hwf : 0 < s₀.mem.blocks.size)
    (hI : Equiv.Corr.InstRel m sc id (.INSTR_Call (dt, fe) args anns obs) md (.call c))
    (hF : Equiv.Corr.callOkD4 names libs gl ha id (.INSTR_Call (dt, fe) args anns obs) = true)
    (hpo : ∀ p ∈ args, Equiv.Corr.opdPtrOkD p.1 = true) (hgo : ∀ p ∈ args, GlobalOpd m p.1.2)
    (hxa : ∀ p ∈ args, NotArgv ex p.1.2)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    (hM : ∀ (g : FnId) (fn : Func), m.funcs[g]? = some fn →
      fn.paramAttrs.all (· == {}) = true ∧ fn.retAttrs = {})
    (hnd : ∀ (d : LLVM2Lean.IR.DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc →
      fe ≠ .EXP_Ident (.ID_Global (.Name (string.ofString dc.name))))
    (hni : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp fe = none) :
    ∃ (s : string) (g : FnId) (fn : Func) (dvs : List dvalue) (ws : List Val)
      (post : exc ⊕ dvalue → CFGtop Unit),
      fe = .EXP_Ident (.ID_Global (.Name s)) ∧ obs = [] ∧
      c.callee = .defined g ∧ m.funcs[g]? = some fn ∧ string.ofString fn.name = s ∧
      TyRel dt c.fty.ret ∧ c.tail ≠ .musttail ∧ (c.tail = .tail → ha = false) ∧
      args.mapM (fun p => atomVal4 l genv (some p.1.1) p.1.2) = some dvs ∧
      dvs.length = args.length ∧ ws.length = c.args.length ∧
      fn.ty = c.fty ∧ c.fty.params = c.args.map (·.ty) ∧ c.fty.varargs = false ∧
      (∀ (j : Nat) (p : (dtyp × exp dtyp) × List param_attr) (a : LLVM2Lean.IR.Arg) (dv : dvalue)
          (w : Val),
        args[j]? = some p → c.args[j]? = some a → dvs[j]? = some dv → ws[j]? = some w →
        TyRel p.1.1 a.ty ∧ ValRel μ.ι p.1.1 dv w ∧ Equiv.Corr.OpdRel m sc p.1.1 p.1.2 a.val ∧
        atomVal4 l genv (some p.1.1) p.1.2 = some dv ∧ EvalsTo ρ a.val o s₀ w ∧
        PtrShape s₀ p.1.1 w ∧ ArgSrc4 μ s₀.mem l ρ p.1.1 p.1.2 dv w) ∧
      CallF4 (o := o) m ρ c g fn ws s₀ ∧
      -- Vellvm: up to the call event, and back
      (∀ {R O : Type} (r : Runner R O) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)
          (k : Unit → CFGtop R) (st : FusedS) (fv : dvalue),
        locals st = l → globals st = genv → Maps.lookup (Name s) (globals st) = some fv →
        TauTo (r.run (ITree.bind (denote_instr ((id, INSTR_Call (dt, fe) args anns obs), md) va) k) st)
          (r.run (Vis (.inl1 (Call dt (anns_cconv anns) fv (Equiv.Sim.Call.callArgs args dvs)))
            (fun y => ITree.bind (post y) k)) st)) ∧
      (∀ {R O : Type} (r : Runner R O) (k : Unit → CFGtop R) (st : FusedS) (v : dvalue),
        TauTo (r.run (ITree.bind (post (.inr v)) k) st) (r.run (k ()) (Equiv.Sim.Call.callWrite id v st))) ∧
      -- LLVM2Lean: around the callee's run, not `tail`
      (c.tail ≠ .tail → ∀ (cfg : SemCfg) (call : CallTarget → M Ret) (f : FnId) (caller : Func)
          (lb : Label) (k : Val → LLVM2Lean.IR.BMl Ret),
        ∃ kL : Ret → St → FVM.T LLVM2Lean.IR.Event (Except Outcome ((Label × Env) ⊕ Ret) × St),
          (blockStep (LLVM2Lean.IR.stepI cfg m call f caller lb ρ k (.call c))).run o s₀ =
            Equiv.Sim.Call.thenK ((call ⟨.fn g, ws, c.args.map (·.ty), {}⟩).run o s₀) kL ∧
          ∀ (w : Val) (s₂ : St), PlainVS (o := o) s₂ w →
            kL (.ret w) s₂ = (blockStep (k w)).run o s₂) ∧
      -- LLVM2Lean: `tail`
      (c.tail = .tail → ∀ (cfg : SemCfg) (call : CallTarget → M Ret) (f : FnId) (caller : Func)
          (lb : Label) (k : Val → LLVM2Lean.IR.BMl Ret),
        caller.paramAttrs.all (·.byval.isNone) = true →
        ∃ kL : Ret → St → FVM.T LLVM2Lean.IR.Event (Except Outcome ((Label × Env) ⊕ Ret) × St),
          (blockStep (LLVM2Lean.IR.stepI cfg m call f caller lb ρ k (.call c))).run o s₀ =
            Equiv.Sim.Call.thenK ((call ⟨.fn g, ws, c.args.map (·.ty), {}⟩).run o
              (s₀.setMem (s₀.hideMem true))) kL ∧
          ∀ (w : Val) (s₂ : St), PlainVS (o := o) (s₂.setMem (s₂.hideMem false)) w →
            kL (.ret w) s₂ = (blockStep (k w)).run o (s₂.setMem (s₂.hideMem false))) ∧
      -- the continuation is `denote_instr`'s own (`RunHypF3.CallPin`)
      post = Equiv.Sim.Call.callPost id dt anns md := by
  have hI' := hI
  cases hI' with
  | call hC =>
  obtain ⟨hops, hsh⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  obtain ⟨s, hfe, hint, hcal, hty, hA, hobs, -, hcc, hfaR, hrs, hmdv, hmd, htail⟩ := hC
  subst hfe hobs
  simp only [Equiv.Corr.callOkD4, Bool.and_eq_true] at hF
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hFa⟩, hann⟩, -⟩, -⟩, -⟩, -⟩ := hF
  obtain ⟨g, fn, hcg, hg, hnm⟩ : ∃ g fn, c.callee = .defined g ∧ m.funcs[g]? = some fn ∧
      string.ofString fn.name = s := by
    clear hA hrs hty hsh
    generalize c.callee = ce at hcal ⊢
    cases hcal with
    | defined hg hnm => exact ⟨_, _, rfl, hg, hnm⟩
    | external hd hn => exact absurd (by rw [hn]) (hnd _ _ hd)
    | intrinsic hi =>
      exfalso
      unfold Equiv.Corr.memIntr? at hi
      simp only [Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp] at hni
      split at hi <;> simp_all
  obtain ⟨hva, hret, hpar⟩ := Equiv.Sim.Call.callTyRel_defined hty hcg
  have hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s = none := by
    rw [hcg] at hint; exact Equiv.Corr.callNameOk_defined hint
  have hann' := anns_tail_of_D3 anns hann
  rw [hcg] at hA hrs
  have hpa0 : args.all (fun p => p.2.isEmpty) = true := by
    refine args_immarg_nil hA ?_
    rw [List.all_eq_true] at hFa ⊢
    intro p hp'
    have := hFa p hp'
    simp only [Bool.and_eq_true] at this
    exact this.2
  have hFt : args.all (fun p => Equiv.Corr.tatomD4 gl p.1 && Equiv.Corr.opdPtrOkD p.1) = true := by
    rw [List.all_eq_true] at hFa ⊢
    intro p hp'
    have := hFa p hp'
    simp only [Bool.and_eq_true] at this ⊢
    exact ⟨this.1, hpo p hp'⟩
  have hc : ∀ a ∈ c.args, Opd.check m Γ a.val a.ty = .ok () := fun a ha =>
    hops (a.val, a.ty) (by simp [LLVM2Lean.IR.Inst.opdTys, LLVM2Lean.IR.Call.opdTys]; exact .inr ⟨a, ha, rfl, rfl⟩)
  obtain ⟨dvs, ws, hvs, hl1, hl2, hp⟩ := args_sim4 (o := o) hE hL hG hwf hA hFt hgo hxa hc
  obtain ⟨hpa, hat, hlen⟩ := Equiv.Sim.Call.ArgsRel.attrs hA hpa0
  have hra0 : ann_ret_attributes anns = [] := Equiv.Sim.Call.ann_ret_attributes_tail anns hann'
  have hfa : ann_fun_attributes anns = [] := Equiv.Sim.Call.ann_fun_attributes_tail anns hann'
  have hattrs : c.attrs = {} := by
    rw [hfa] at hfaR; exact Equiv.Corr.FnAttrRel.nil_call_eq hfaR
  have hra : (ann_ret_attributes anns).isEmpty = true := by simp [hra0]
  rw [hra0] at hrs
  have hrattrs : c.retAttrs = {} := hrs.nil_eq.1
  have hmt : c.tail ≠ .musttail := htail ▸ Equiv.Sim.Call.tailTr_ne_musttail anns hann'
  have htha : c.tail = .tail → ha = false := by
    intro ht
    rcases Equiv.Corr.tail_ok3 hann with h | ⟨_, h⟩ | h
    · first | (rw [← htail, h] at ht; cases ht) | (rw [htail, h] at ht; cases ht)
    · exact h
    · first | (rw [← htail, h] at ht; cases ht) | (rw [htail, h] at ht; cases ht)
  have hfty : fn.ty = c.fty := by
    simp only [LLVM2Lean.IR.Inst.shapeOk, LLVM2Lean.IR.Call.shapeOk, hcg, hg, FVM.FrontendKit.req] at hsh
    cases hne : (fn.ty == c.fty)
    · simp [hne, Bind.bind, Except.bind] at hsh
    · exact beq_iff_eq.1 hne
  obtain ⟨hfp, hfr⟩ := hM g fn hg
  have hplain : ∀ w ∈ ws, PlainVS (o := o) s₀ w := by
    intro w hw'
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hw'
    have hja : j < args.length := by omega
    have hjc : j < c.args.length := by omega
    have hjd : j < dvs.length := by omega
    exact (hp j _ _ _ _ (List.getElem?_eq_getElem hja) (List.getElem?_eq_getElem hjc)
      (List.getElem?_eq_getElem hjd) (List.getElem?_eq_getElem hj)).2.2.2.1
  have hCF : CallF4 (o := o) m ρ c g fn ws s₀ :=
    { callee := hcg, func := hg, fty := hfty, varargs := hva, argAttrs := hat, attrs := hattrs,
      retAttrs := hrattrs, md := hmd, cc := hcc, fnParams := hfp, fnRet := hfr, len := hl2,
      eval := fun j a w ha hw' => by
        have hja : j < c.args.length := (List.getElem?_eq_some_iff.1 ha).1
        have hjd : j < dvs.length := by omega
        have hjv : j < args.length := by omega
        intro β k
        exact (hp j _ a _ w (List.getElem?_eq_getElem hjv) ha (List.getElem?_eq_getElem hjd) hw').1 k,
      plain := hplain }
  refine ⟨s, g, fn, dvs, ws, Equiv.Sim.Call.callPost id dt anns md, rfl, rfl, hcg, hg, hnm, hret, hmt,
    htha, hvs, hl1, hl2, hfty, hpar, hva, fun j p a dv w h1 h2 h3 h4 => ?_, hCF, ?_, ?_, ?_, ?_, rfl⟩
  · obtain ⟨e1, e2, e3, -, e5, e6, e7, e8⟩ := hp j p a dv w h1 h2 h3 h4
    exact ⟨e2, e3, e5, e6, e1, e7, e8⟩
  · intro R O r va k st fv hl hgv hfv
    subst hl hgv
    exact VRun_call_to_event4 r id dt s args anns md va hint hpa hfa k st dvs fv hvs hfv
  · intro R O r k st v
    exact Equiv.Sim.Call.VRun_call_post r id dt anns md hfa hra hmdv k st v
  · intro htl cfg call f caller lb k
    exact blockStep_call4 (cfg := cfg) (call := call) (f := f) (caller := caller) (lb := lb) (k := k)
      hCF htl hmt
  · intro htl cfg call f caller lb k hcb
    exact blockStep_call4_tail (cfg := cfg) (call := call) (f := f) (caller := caller) (lb := lb)
      (k := k) hCF htl hcb


end CallL

end Equiv.Sim.CallF4
