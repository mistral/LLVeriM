import Equiv.Sim.NoFrag4Sites
import Equiv.Sim.MemIntrSim4Dispatch

open LLVM2Lean FVM LLVM2Lean.IR

namespace Equiv.Sim.FreePoison
variable [Who]
open Equiv.Ops.HeapSite

theorem checkArgs_poison (o : Orc) (s : St) :
    (checkArgs "library call argument" Libc.builtinChecks [] [Val.ptr .poison] :
      M (List Val)).run o s = .ret [] (.ok [.ptr .poison], s) := by
  have ha : paramAt [] 0 = {} := rfl
  simp [checkArgs, checkAttrs, List.zipIdx, ha, Libc.builtinChecks, ParamAttrs.unchecked,
    ValMd.applyPoison, Val.noFPClass]
  all_goals rfl

theorem free_prelude_poison (e : EnvFrame) (dc : Decl) (o : Orc) (s : St)
    (hargs : e.args = [.ptr .poison]) (hpa : ∀ a ∈ dc.paramAttrs, a = {}) :
    (Libc.prelude .free e dc : M (List Val)).run o s =
      .ret [] (.error (.ub "poison argument to a library function"), s) := by
  simp [Libc.prelude, hargs, checkArgs_empty _ _ hpa, SemM.run_bind, checkArgs_poison]
  rfl


/-- **`free(poison)`'s environment step** raises UB (`Libc.prelude`'s poison check). -/
theorem free_env_poison (m : Module) (e : EnvFrame) (dc : Decl) (o : Orc) (s : St)
    (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .free)
    (hst : e.started = false) (hex : e.exit = none)
    (hargs : e.args = [.ptr .poison]) (hpa : ∀ a ∈ dc.paramAttrs, a = {}) :
    (envStep {} m e : M StepRes).run o s =
      .ret [] (.error (.ub "poison argument to a library function"), s) := by
  simp [envStep, hex, Module.decl?, hd, hb, hst, SemM.run_bind,
    free_prelude_poison e dc o s hargs hpa]

/-- `Module.call` passes `envStep`'s error through (`HeapCallSiteExamples.call_env_err`). -/
theorem call_env_err (m : Module) (d : DeclId) (dc : Decl) (vs : List Val) (tys : List Ty)
    (site : FnAttrs) (o : Orc) (s s' : St) (es : List Event) (e : Outcome)
    (hd : m.decls[d]? = some dc)
    (hs : (envStep {} m { decl := d, args := vs, argTys := tys, attrs := dc.attrs.meet site } :
        M StepRes).run o s = .ret es (.error e, s')) :
    (Module.call {} m ⟨.decl d, vs, tys, site⟩ : M Ret).run o s = .ret es (.error e, s') := by
  unfold Module.call
  rw [callBig_unfold]
  simp only [sem]
  simp [init, Module.decl?, hd]
  rw [iter_unfold]
  simp [bigStep, SemM.run_bind]
  rw [hs]
  simp [bigK, kont]

/-- **A call of `@free(ptr poison)`** raises UB. -/
theorem freeSite_poison (m : Module) (d : DeclId) (dc : Decl) (tys : List Ty) (site : FnAttrs)
    (o : Orc) (s : St) (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .free)
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) :
    (Module.call {} m ⟨.decl d, [.ptr .poison], tys, site⟩ : M Ret).run o s =
      .ret [] (.error (.ub "poison argument to a library function"), s) :=
  call_env_err m d dc _ tys site o s s _ _ hd
    (free_env_poison m _ dc o s hd hb rfl rfl rfl hpa)


/-- **A block step whose call errors** (the error direction of `LRun.run_blockStep_call`). -/
theorem run_blockStep_call_err {cfg : SemCfg} {m : Module} {call : CallTarget → M Ret} {f : FnId}
    {fn : Func} {lb : Label} {ρ : Env} {k : Val → BMl Ret} {c : Call} {tgt : CallTarget}
    {cra : ParamAttrs} {o : Orc} {s s₁ : St} {l : List Event} {e : Outcome}
    (hb : (beginCall cfg m fn ρ c : M _).run o s = .ret [] (.ok (.inl tgt), s))
    (htl : (c.tail == .tail || c.tail == .musttail) = false)
    (hra : (CallTarget.retAttrs m tgt : M _).run o s = .ret [] (.ok cra, s))
    (hc : (call tgt).run o s = .ret l (.error e, s₁)) :
    (blockStep (stepI cfg m call f fn lb ρ k (.call c))).run o s = .ret l (.error e, s₁) := by
  obtain ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ := c
  obtain ⟨code, vs, tys, site⟩ := tgt
  simp only at htl
  simp only [stepI, blockStep_lift_bind, htl, Bool.false_eq_true, ↓reduceIte]
  rw [run_bind_ret hb]
  simp only [blockStep_lift_bind]
  rw [run_bind_ret hra, SemM.run_bind, hc]
  simp only [T.ret_bind]
  show T.prepend l (T.ret [] _) = _
  simp


end Equiv.Sim.FreePoison

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr Equiv.Sim.InstrF3 Equiv.Sim.CodeSim4
open Equiv.Sim.LocalsLive4 (LocalsLive4)
open Equiv.Bridge (PtrMap TyRel ValRel MemMap VState)
open Equiv.Corr (CodeRel InstRel ExpInstRel codeSlots slotOf)
open LLVM2Lean.IR (Env Ctx Val Inst Func Module FnId Label Ret M St Who SemCfg DeclId)
open FVM (Orc)
open Equiv.Sim.FreeSim4 Equiv.Sim.MallocSim4

namespace Equiv.Sim.FreePoison

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

variable [Who]

open LLVM2Lean.IR (FnTy Arg CallConv TailKind Decl CallTarget) in
/-- **`free(poison)`: UB on both sides** (`CodeSim4X`'s UB alternative, any `P`): Vellvm's
`handle_free [poison]` raises UB (`MemHeap.free_poison`), and LLVM2Lean's call of the `free`
declaration with `.ptr .poison` stops in `Libc.prelude`'s poison check (`freeSite_poison`). -/
theorem freeSite_poison4X {P : MemMap → local_env → St → Prop} {cfg : SemCfg} {m : Module}
    {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St}
    -- Vellvm's call
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some .Intr_free)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hl : args.length = 1)
    (hdvs : args.mapM (fun p => atomVal l (some p.1.1) p.1.2) = some [.DVALUE_Base .DVALUE_Poison])
    -- LLVM2Lean's call
    (d : DeclId) (dc : Decl) (fty : FnTy) (largs : List Arg) (cc : Option CallConv) {tk : TailKind}
    (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .free)
    (hpa0 : ∀ a ∈ dc.paramAttrs, a = {})
    (hty : dc.ty = fty) (hva : fty.varargs = false)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    (hra' : dc.retAttrs = {}) (hrt : dc.attrs.returnsTwice = false)
    (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = 1)
    (hev : ∀ p ∈ largs.zip [.ptr .poison], (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s)) :
    CodeSim4X P cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.external d, fty, largs, {}, {}, tk, {}, cc⟩] := by
  obtain ⟨⟨msg, hR⟩, -⟩ := Equiv.Ops.free_poison σ s.mem
  refine .inr (.inl ⟨msg, "poison argument to a library function", s, ?_, ?_⟩)
  · intro T O r _ hlaw va kv st hs1 hs2 _
    rw [denote_code_cons, bind_bind]
    simp only [denote_code_nil, bind_ret_l]
    exact Equiv.Sim.HeapCallVRun.VRun_free_ub r hlaw (.IVoid n) dt fname args anns md va hint hpa hfa
      (fun _ => kv ()) st [.DVALUE_Poison] hl (by rw [hs2]; exact hdvs) msg (by rw [hs1]; exact hR)
  · intro call hc t rest
    simp only [List.singleton_append, LLVM2Lean.IR.instsB]
    have hpa' : dc.paramAttrs.all (· == {}) = true :=
      List.all_eq_true.2 fun a ha => by simp [hpa0 a ha]
    have hev' : ∀ p ∈ largs.zip [Val.ptr .poison],
        (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧
          Equiv.Sim.HeapCallSim4.PlainVAt o s p.2 := by
      intro p hp'
      refine ⟨hev p hp', ?_⟩
      have h2 : p.2 ∈ [Val.ptr .poison] := (List.of_mem_zip hp').2
      rw [List.mem_singleton.1 h2]
      exact Equiv.Sim.MemIntrSim4.plainVAt_ptrPoison o s
    have htl : (tk == .tail || tk == .musttail) = false := by rcases htk with rfl | rfl <;> rfl
    have hR' : (CallTarget.retAttrs m ⟨.decl d, [.ptr .poison], largs.map (·.ty), {}⟩ : M _).run o s =
        .ret [] (.ok {}, s) := by
      simp only [CallTarget.retAttrs, LLVM2Lean.IR.Code.retAttrs,
        Equiv.Sim.HeapCallSim4.decl?_of hd, pure_bind, hra']; rfl
    exact run_blockStep_call_err
      (Equiv.Sim.HeapCallSim4.beginCall_decl hd hty hva hat hpa' hra' hrt (by simp [hlen]) hev')
      htl hR' ((hc _ _ _ _ _).trans (freeSite_poison m d dc _ {} o s hd hb hpa0))

open LLVM2Lean.IR (FnTy Arg CallConv TailKind Decl CallTarget) in
/-- **`free(poison)` at a real call site** (`freeCall_sim4X`'s premises, with the freed local's
value poison in place of `FreeRoot`): both sides raise UB, so `CodeSim4X` holds for any ok
predicate `P` through its UB alternative. -/
theorem freeCall_poison4X {P : MemMap → local_env → St → Prop}
    {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {σ : VState} {s : St} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call} (cfg : SemCfg) (f : FnId) (fn : Func)
    (lb : Label) (o : Orc) (genv : Vellvm.Semantics.Handlers.Global.global_env)
    {ex : Option local_id}
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : InstRel m sc id ins md (.call c))
    (hlib : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some (string.ofString "free"))
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    (hdc : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → Equiv.Corr.heapDeclOk dc = true)
    (hok : freeCallOk (id, ins) = true)
    (hdecl : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → dc.builtin? = some .free →
      Equiv.Ops.HeapSite.EnvPlain dc.attrs ∧ dc.attrs.nofree = false ∧ ∀ a ∈ dc.paramAttrs, a = {})
    (hpois : ∃ x, freeArg? ins = some x ∧ Maps.lookup x l = some (DVALUE_Base DVALUE_Poison)) :
    CodeSim4X P cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [.call c] := by
  obtain ⟨n, fname, x, anns, pa, rfl, rfl, han, hpaI⟩ := freeCallOk_parts hok
  obtain ⟨x', hx', hlx⟩ := hpois
  simp only [freeArg?, Option.some.injEq] at hx'
  subst hx'
  have hfn : fname = string.ofString "free" := by
    simp only [Equiv.Whole.GlueF4.libIntr?, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp] at hlib
    revert hlib
    cases Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname <;> simp
  subst hfn
  have hint := lookup_free
  obtain ⟨callee, fty, largs, cattrs, crattrs, tk, cmd, cc⟩ := c
  cases hI with
  | call hC =>
  obtain ⟨hops, hsh⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  obtain ⟨fs, hfe, hcn, hcal, hty, hA, hobs, -, hcc, hfaR, hrs, hmdv, hmd, htail⟩ := hC
  cases hfe
  simp only at hcn hcal hty hA hfaR hrs hmd htail hcc
  obtain ⟨d, dc, rfl, hd, hnm⟩ : ∃ d dc, callee = .external d ∧ m.decls[d]? = some dc ∧
      string.ofString dc.name = string.ofString "free" := by
    cases hcal with
    | defined _ _ =>
      have := Equiv.Corr.callNameOk_defined hcn; rw [hint] at this; cases this
    | external hd hnm => exact ⟨_, _, rfl, hd, hnm⟩
    | intrinsic hmi =>
      have h0 : Equiv.Corr.memIntr? (string.ofString "free") = none := by
        unfold Equiv.Corr.memIntr?; rw [hint]
      rw [h0] at hmi; cases hmi
  have hname : dc.name = "free" := Equiv.Corr.ofString_inj hnm
  have hb : dc.builtin? = some .free := by
    have := hdc d dc hd
    unfold Equiv.Corr.heapDeclOk at this
    rw [hname, show Equiv.Corr.pinnedFn? "free" = some .free by decide] at this
    exact of_decide_eq_true this
  have hdty : dc.ty = ⟨[.ptr], .void, false⟩ := builtin?_ty hb
  have hfty : dc.ty = fty := by
    simp only [LLVM2Lean.IR.Inst.shapeOk, LLVM2Lean.IR.Call.shapeOk, hd, FVM.FrontendKit.req] at hsh
    cases hne : (dc.ty == fty)
    · simp [hne, Bind.bind, Except.bind] at hsh
    · exact beq_iff_eq.1 hne
  subst hfty
  obtain ⟨hin, hnf, hpa0⟩ := hdecl d dc hd hb
  have hrt : dc.attrs.returnsTwice = false := hin.returnsTwice
  have hfa := Equiv.Corr.memIntrAnnOk_fun han
  have hra := Equiv.Corr.memIntrAnnOk_ret han
  have hra0 : ann_ret_attributes anns = [] := List.isEmpty_iff.1 hra
  have htk : tk = .none ∨ tk = .notail := htail ▸ Equiv.Corr.memIntrAnnOk_tailTr han
  rw [hfa] at hfaR
  have hcattrs : cattrs = {} := Equiv.Corr.FnAttrRel.nil_call_eq hfaR
  rw [hra0] at hrs
  simp only [Equiv.Corr.calleeAttrs, hd] at hrs hA
  obtain ⟨hcr, hra'⟩ := hrs.nil_eq
  subst hcattrs hcr hmd
  cases hA with
  | @cons _ _ _ _ a _ as hps _ hta hO hA' =>
  cases hA'
  obtain ⟨hpsa, -⟩ := hps.immarg_eq hpaI
  generalize hav : a.val = av at hO
  cases hO with
  | const hc => cases hc
  | loc hsc =>
  rename_i lvl
  obtain ⟨dv, w, t', hl, hρ, hΓ, dt', ht', hv⟩ := hE.2.2 lvl x hsc
  have hlx0 := hlx
  rw [hlx] at hl; cases hl
  refine freeSite_poison4X n (.DTYPE_Base .DTYPE_Void) (string.ofString "free")
    _ anns md hint (by simpa using hpaI) hfa rfl (by rw [List.mapM_cons]; simp [atomVal, hlx0])
    d dc _ [a] cc hd hb hpa0 rfl (by rw [hdty]) (by simp [hpsa]) hra' hrt htk rfl ?_
  intro p hp
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
  subst hp
  cases hv with
  | poison _ t h =>
  have hat : a.ty = .ptr 0 := by generalize a.ty = u at hta; cases hta; rfl
  have hck := hops (a.val, a.ty) (by
    simp [LLVM2Lean.IR.Inst.opdTys, LLVM2Lean.IR.Call.opdTys])
  rw [hav, hat] at hck
  simp only [LLVM2Lean.IR.Opd.check, hΓ, FVM.FrontendKit.req] at hck
  have ht'0 : t' = .ptr 0 := by
    cases hq : (t' == LLVM2Lean.IR.Ty.ptr 0)
    · simp [hq] at hck
    · exact beq_iff_eq.1 hq
  subst ht'0
  obtain rfl := Equiv.Sim.MemIntrSim4.tyRel_ptr_inv ht' rfl
  rw [Equiv.Bridge.toTy?_complete ht'] at h
  cases h
  have hρ' : ρ[lvl]? = some (.ptr .poison) := hρ
  simp only [hav, LLVM2Lean.IR.Opd.eval_loc hρ']
  rfl
end Equiv.Sim.FreePoison
