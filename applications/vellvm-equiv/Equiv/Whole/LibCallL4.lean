import Equiv.Sim.InstrF2
import Equiv.Sim.LRun
import Equiv.Sim.LCfg
import Equiv.Ops.HeapCallClose
import Equiv.Sim.HeapCallSim4

/-!
# LLVM2Lean's block step through a library-declaration call (F4)

Helpers for `RelF4.call_step4_putchar`/`call_step4_puts`: a call
`%x = call @d(args)` of a `Code.decl` with plain attributes runs, inside `blockStep`, as the
abstract call `⟨.decl d, vs, tys, {}⟩` followed by the rest of the block
(`blockStep_declCall`). The `HeapCallSim4` helpers check arguments under plain attributes and
use `beginCall`/`resumeI` on a `.decl` target.
-/

open LLVM2Lean FVM LLVM2Lean.IR

namespace Equiv.Whole.LibCallL4
open Equiv.Sim.InstrF2 (PlainV)
open Equiv.Sim

section L
variable [Who] {cfg : SemCfg} {m : Module} {o : Orc}

omit [Who] in
/-- `HeapCallSim4.argsRefusal_plain'` (itself `MemIntrSite.argsRefusal_plain`; dedupe). -/
theorem argsRefusal_plain' {ps : List ParamAttrs} (hps : ∀ i, ps.getD i {} = {}) :
    ∀ (i : Nat) (args : List Arg), args.all (fun a => a.attrs == {}) = true →
      argsRefusal? ps i args = none :=
  HeapCallSim4.argsRefusal_plain' hps

omit [Who] in
/-- `HeapCallSim4.abiMismatchArgs_plain'` (dedupe). -/
theorem abiMismatchArgs_plain' {ps : List ParamAttrs} (hps : ∀ i, ps.getD i {} = {}) :
    ∀ (i : Nat) (site : List ParamAttrs), site.all (· == {}) = true →
      abiMismatchArgs ps i site = none :=
  HeapCallSim4.abiMismatchArgs_plain' hps

omit [Who] in
theorem decl?_of {d : DeclId} {dc : Decl} (hd : m.decls[d]? = some dc) :
    (m.decl? d : M Decl) = pure dc := by
  simp [Module.decl?, hd]

/-- `PlainV` at one state: the empty attribute checks return `w` unchanged and quietly from `s`. A
pointer's check reads its block's address, so it holds only at a state where the block is mapped. -/
def PlainVAt (o : Orc) (s : St) (w : Val) : Prop :=
  ∀ (what : String) (pend : Bool),
    (checkAttrsAll what [({} : ParamAttrs), {}] {} w pend : M Val).run o s = .ret [] (.ok w, s)

theorem plainVAt_of {w : Val} (hw : PlainV w) (o : Orc) (s : St) : PlainVAt o s w := fun what pend => by
  rw [hw what pend]; rfl

theorem run_applyLeaf_ptr {q : Ptr} {s : St} {a : BitVec 64} (ha : s.mem.addrOf q = some a) :
    (({} : ValMd).applyLeaf (.ptr (.val q)) : M Val).run o s = .ret [] (.ok (.ptr (.val q)), s) := by
  rw [ValMd.applyLeaf_ptr_mem, SemM.run_bind, run_getMem, T.ret_bind]
  simp only [PPtr.addr?_val, ha]
  rfl

/-- A pointer whose block is mapped at `s` passes the empty attribute checks unchanged (`malloc`'s
result, `free`'s argument). -/
theorem plainVAt_ptr {q : Ptr} {s : St} (hq : (s.mem.addrOf q).isSome) :
    PlainVAt o s (.ptr (.val q)) := fun what pend => by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hq
  have hl := run_applyLeaf_ptr (o := o) ha
  unfold checkAttrsAll
  simp [ValMd.applyPoison, checkDeref, show ({} : ParamAttrs).unchecked = none from rfl,
    show ({} : ParamAttrs).derefBytes = 0 from rfl]
  rw [run_bind_ret hl]
  simp only []
  rw [run_bind_ret hl]
  exact hl

theorem run_checkArg_plainVAt (what : String) {v : Val} {s : St} (hv : PlainVAt o s v) :
    (checkArg what [{}, {}] v : M ArgPre).run o s = .ret [] (.ok (.val v), s) := by
  unfold checkArg
  rw [run_bind_ret (hv what true)]
  unfold checkAbi
  simp only [List.any_cons, List.any_nil]
  rw [argPre_eq_val (by decide)]
  rfl

theorem run_checkCallArgs_at {ρ : Env} {ps : List ParamAttrs} {s : St}
    (hps : ∀ i, ps.getD i {} = {}) :
    ∀ (i : Nat) (args : List Arg) (vs : List Val), args.length = vs.length →
      args.all (fun a => a.attrs == {}) = true →
      (∀ p ∈ args.zip vs, (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧
        PlainVAt o s p.2) →
      (checkCallArgs ρ ps i args : M _).run o s = .ret [] (.ok (vs.map .val), s)
  | _, [], [], _, _, _ => rfl
  | i, a :: as, v :: vs, hl, ha, hev => by
    obtain ⟨t, op, at'⟩ := a
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at ha
    obtain ⟨rfl, ha⟩ := ha
    obtain ⟨he, hpv⟩ := hev _ List.mem_cons_self
    have ih := run_checkCallArgs_at hps (i + 1) as vs (by simpa using hl) ha
      fun p hp => hev p (List.mem_cons_of_mem _ hp)
    simp only [checkCallArgs, hps i]
    rw [run_bind_ret he, run_bind_ret (run_checkArg_plainVAt _ hpv), run_bind_ret ih]
    rfl
  | _, [], _ :: _, hl, _, _ => by simp at hl
  | _, _ :: _, [], hl, _, _ => by simp at hl

theorem beginCall_decl {caller : Func} {ρ : Env} {d : DeclId} {dc : Decl} {fty : FnTy}
    {args : List Arg} {tk : TailKind} {cc : Option CallConv} {vs : List Val} {s : St}
    (hd : m.decls[d]? = some dc) (hty : dc.ty = fty) (hva : fty.varargs = false)
    (hat : args.all (fun a => a.attrs == {}) = true)
    (hpa : dc.paramAttrs.all (· == {}) = true) (hra : dc.retAttrs = {})
    (hrt : dc.attrs.returnsTwice = false)
    (hlen : args.length = vs.length)
    (hev : ∀ p ∈ args.zip vs, (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧
      PlainVAt o s p.2) :
    (beginCall cfg m caller ρ ⟨.external d, fty, args, {}, {}, tk, {}, cc⟩ : M _).run o s =
      .ret [] (.ok (.inl ⟨.decl d, vs, args.map (·.ty), {}⟩), s) := by
  have hps : ∀ i, (dc.paramAttrs.map ParamAttrs.valueChecks).getD i {} = {} := by
    intro i
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases hi : dc.paramAttrs[i]? with
    | none => rfl
    | some a =>
      have := List.all_eq_true.1 hpa a (List.mem_of_getElem? hi)
      simp only [beq_iff_eq] at this
      subst this; rfl
  have hsite : (args.map (·.attrs)).all (· == {}) = true := by simpa [List.all_map] using hat
  have hmis : abiMismatch (args.map (·.attrs)) {} (dc.paramAttrs.map ParamAttrs.valueChecks) {}
      fty.params.length = none := by
    simp only [abiMismatch]
    rw [abiMismatchArgs_plain' hps 0 _ (by
      simp only [List.all_eq_true] at hsite ⊢
      exact fun x hx => hsite x (List.mem_of_mem_take hx))]
    rfl
  have hrd := abiMismatchReads_none hmis
  have href := argsRefusal_plain' hps 0 args hat
  have hini : args.any (fun a => !a.attrs.initializes.isEmpty) = false := by
    simp only [List.all_eq_true, beq_iff_eq] at hat
    exact List.any_eq_false.mpr fun a ha => by simp [hat a ha]
  have hch : Call.copyCharge ⟨.external d, fty, args, {}, {}, tk, {}, cc⟩ cfg = 0 := by
    simp only [Call.copyCharge, byvalBytes]
    refine L.byvalBytes_plain _ _ 0 ?_
    simpa [List.all_map] using hat
  have hE : (evalCallArgs cfg 0 ρ (dc.paramAttrs.map ParamAttrs.valueChecks) 0 args none : M (List Val)).run o s
      = .ret [] (.ok vs, s) := by
    simp only [evalCallArgs, chargeCopies_zero]
    rw [run_bind_ret (run_checkCallArgs_at hps 0 args vs hlen hat hev)]
    simp only [L.checkStoreBacks_vals, L.raiseRefused_vals, L.makeCopies_vals, pure_bind]
    rfl
  subst hty
  simp only [beginCall, Callee.resolve, codeTy, Code.paramAttrs, Code.retAttrs, decl?_of hd,
    pure_bind, beq_self_eq_true, Bool.true_or, ↓reduceIte, hra, hrd, hmis, href, hva,
    Bool.false_eq_true, Option.orElse_none, Call.targetRefusal?, Call.refusal?, hini,
    bne_self_eq_false, Bool.false_and, Code.returnsTwice, hd, Option.map_some, Option.getD_some, hrt,
    Bool.or_false, hch, Code.declParams]
  have hu : ({} : ParamAttrs).unchecked = none := rfl
  simp only [hu, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  rw [Equiv.Sim.L.siteDeadRefusal_plain _ _ hpa 0 args hat, run_bind_ret hE]
  simp only [vaNoteCall, hva, Bool.false_eq_true, ↓reduceIte, pure_bind]
  rfl

omit [Who] in
theorem returnedParams_plain {t : FnTy} {args : List Val} :
    ∀ (ps : List ParamAttrs) (i : Nat), ps.all (· == {}) = true → returnedParams t args ps i = []
  | [], _, _ => rfl
  | a :: as, i, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [returnedParams]
    exact returnedParams_plain as (i + 1) h

omit [Who] in
theorem calleeLate_decl {d : DeclId} {dc : Decl} {vs : List Val} (hd : m.decls[d]? = some dc)
    (hpa : dc.paramAttrs.all (· == {}) = true) : CalleeLate.of m vs false (.decl d) = {} := by
  simp only [CalleeLate.of, hd, returnedParams_plain _ 0 hpa, List.isEmpty_nil, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]

/-- The callee's `ret w` back into the calling block, for a declaration's call of the plain shape
(no attribute, not `tail`, a plain result `w`): the block goes on with `w`. -/
theorem resumeI_decl_ret {caller : Func} {ρ : Env} {d : DeclId} {fty : FnTy} {args : List Arg}
    {tk : TailKind} {cc : Option CallConv} {vs : List Val} {w : Val} {s₁ : St}
    (hat : args.all (fun a => a.attrs == {}) = true) (hw : PlainVAt o s₁ w) :
    (resumeI caller ρ ⟨.external d, fty, args, {}, {}, tk, {}, cc⟩ {} vs {}
      false (Call.copyCharge ⟨.external d, fty, args, {}, {}, tk, {}, cc⟩ cfg)
      (.ret w) : M _).run o s₁ = .ret [] (.ok (.inl w), s₁) := by
  have hch : Call.copyCharge ⟨.external d, fty, args, {}, {}, tk, {}, cc⟩ cfg = 0 := by
    simp only [Call.copyCharge, byvalBytes]
    refine L.byvalBytes_plain _ _ 0 ?_
    simpa [List.all_map] using hat
  simp only [resumeI, callResult, hch, releaseCopies_zero, L.checkReturnedArgs_plain _ _ hat,
    L.returnedArgsBad_plain _ _ hat, Bool.false_eq_true, ↓reduceIte, pure_bind]
  have h1 : ({} : CalleeLate).retdBad w = false := rfl
  have h2 : ({} : CalleeLate).why? w = none := rfl
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, bind_pure, SemM.run_bind]
  rw [hw "call result" false, T.ret_bind]
  rfl

/-- **The block step of a plain call to a declaration** (`stepI .call` with callee `.external d`,
no attribute, not `tail`): the arguments evaluate quietly to `vs`, the callee `call` runs the
declaration as LLVM2Lean's module does (`hc`, from `CodeSim4.DeclCallOk`) and returns a plain
`w`; the block goes on with `w` from the callee's final state. -/
theorem blockStep_declCall {call : CallTarget → M Ret} {f : FnId} {caller : Func} {lb : Label}
    {ρ : Env} {k : Val → BMl Ret} {d : DeclId} {dc : Decl} {fty : FnTy} {args : List Arg}
    {tk : TailKind} {cc : Option CallConv} {vs : List Val} {s s₁ : St} {l : List Event} {w : Val}
    (hd : m.decls[d]? = some dc) (hty : dc.ty = fty) (hva : fty.varargs = false)
    (hat : args.all (fun a => a.attrs == {}) = true)
    (hpa : dc.paramAttrs.all (· == {}) = true) (hra : dc.retAttrs = {})
    (hrt : dc.attrs.returnsTwice = false)
    (htk : tk = .none ∨ tk = .notail)
    (hlen : args.length = vs.length)
    (hev : ∀ p ∈ args.zip vs, (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧
      PlainVAt o s p.2)
    (hc : (call ⟨.decl d, vs, args.map (·.ty), {}⟩).run o s = .ret l (.ok (.ret w), s₁))
    (hw : PlainVAt o s₁ w) :
    (blockStep (stepI cfg m call f caller lb ρ k
        (.call ⟨.external d, fty, args, {}, {}, tk, {}, cc⟩))).run o s =
      T.prepend l ((blockStep (k w)).run o s₁) := by
  have htl : (tk == .tail || tk == .musttail) = false := by rcases htk with rfl | rfl <;> rfl
  have hR : (CallTarget.retAttrs m ⟨.decl d, vs, args.map (·.ty), {}⟩ : M _).run o s =
      .ret [] (.ok {}, s) := by
    simp only [CallTarget.retAttrs, Code.retAttrs, decl?_of hd, pure_bind, hra]; rfl
  refine L.run_blockStep_call (beginCall_decl hd hty hva hat hpa hra hrt hlen hev) htl hR hc ?_
  simp only [calleeLate_decl hd hpa]
  exact resumeI_decl_ret hat hw

/-- **`blockStep_declCall` around the callee's run** (`CallF4.blockStep_call4`'s shape): the call
instruction of a declaration, `tail` or not, is the callee's run `call ⟨.decl d, …⟩` followed by a
continuation `kL` that, on a plain result `w`, is the rest of the block. A `tail` call needs the
caller's frame empty before and after (`TopFrameEmpty`), so hiding it changes nothing. -/
theorem blockStep_declCall_k {call : CallTarget → M Ret} {f : FnId} {caller : Func} {lb : Label}
    {ρ : Env} {k : Val → BMl Ret} {d : DeclId} {dc : Decl} {fty : FnTy} {args : List Arg}
    {tk : TailKind} {cc : Option CallConv} {vs : List Val} {s : St}
    (hd : m.decls[d]? = some dc) (hty : dc.ty = fty) (hva : fty.varargs = false)
    (hat : args.all (fun a => a.attrs == {}) = true)
    (hpa : dc.paramAttrs.all (· == {}) = true) (hra : dc.retAttrs = {})
    (hrt : dc.attrs.returnsTwice = false) (hmt : tk ≠ .musttail)
    (htl : tk = .tail → caller.paramAttrs.all (·.byval.isNone) = true ∧ TopFrameEmpty s.mem)
    (hlen : args.length = vs.length)
    (hev : ∀ p ∈ args.zip vs, (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧
      PlainVAt o s p.2) :
    ∃ kL : Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St),
      (blockStep (stepI cfg m call f caller lb ρ k
        (.call ⟨.external d, fty, args, {}, {}, tk, {}, cc⟩))).run o s =
        Equiv.Sim.Call.thenK ((call ⟨.decl d, vs, args.map (·.ty), {}⟩).run o s) kL ∧
      ∀ (w : Val) (s₂ : St), PlainVAt o s₂ w → (tk = .tail → TopFrameEmpty s₂.mem) →
        kL (.ret w) s₂ = (blockStep (k w)).run o s₂ := by
  have hb := beginCall_decl (cfg := cfg) (o := o) (caller := caller) (ρ := ρ) (tk := tk) (cc := cc)
    hd hty hva hat hpa hra hrt hlen hev
  have hR : (CallTarget.retAttrs m ⟨.decl d, vs, args.map (·.ty), {}⟩ : M _) = pure {} := by
    simp only [CallTarget.retAttrs, Code.retAttrs, decl?_of hd, pure_bind, hra]
  have hcl := calleeLate_decl (vs := vs) hd hpa
  by_cases ht : tk = .tail
  · subst ht
    obtain ⟨hcb, hte⟩ := htl rfl
    have hs : s.setMem (s.hideMem true) = s := by rw [St.hideMem_of_empty hte]; rfl
    have htlb : (TailKind.tail == .tail || TailKind.tail == .musttail) = true := rfl
    simp only [stepI, FVM.blockStep_lift_bind, htlb, ↓reduceIte]
    rw [run_bind_ret hb]
    simp only [FVM.blockStep_lift_bind]
    rw [run_bind_ret (L.run_hideFrame hcb s), hs, hR, pure_bind]
    refine ⟨fun r s₂ => (resumeI caller ρ ⟨.external d, fty, args, {}, {}, .tail, {}, cc⟩ {} vs
        (CalleeLate.of m vs false (.decl d)) true
        (Call.copyCharge ⟨.external d, fty, args, {}, {}, .tail, {}, cc⟩ cfg) r
        >>= fun a => blockStep (match a with | .inl v => k v | .inr r => pure r)).run o s₂, ?_, ?_⟩
    · rw [FVM.SemM.run_bind]; unfold Equiv.Sim.Call.thenK; congr 1; funext p; rcases p with ⟨_ | _, _⟩ <;> rfl
    · intro w s₂ hw ht2
      have hs2 : s₂.setMem (s₂.hideMem false) = s₂ := by rw [St.hideMem_of_empty (ht2 (by first | trivial | rfl))]; rfl
      show FVM.SemM.run (_ >>= _) o s₂ = _
      have hch : Call.copyCharge ⟨.external d, fty, args, {}, {}, .tail, {}, cc⟩ cfg = 0 := by
        simp only [Call.copyCharge, byvalBytes]
        refine L.byvalBytes_plain _ _ 0 ?_
        simpa [List.all_map] using hat
      have h0 := resumeI_decl_ret (cfg := cfg) (caller := caller) (ρ := ρ) (d := d) (fty := fty)
        (tk := .tail) (cc := cc) (vs := vs) hat hw
      simp only [resumeI, hch, releaseCopies_zero, ↓reduceIte, Bool.false_eq_true, pure_bind] at h0 ⊢
      rw [hcl, FVM.SemM.run_bind, FVM.SemM.run_bind, L.run_hideFrame hcb s₂, hs2]
      simp only [FVM.T.ret_bind, FVM.T.prepend_nil]
      rw [← FVM.SemM.run_bind, run_bind_ret h0]
  · have htlb : (tk == .tail || tk == .musttail) = false := by
      cases tk <;> simp_all
    simp only [stepI, FVM.blockStep_lift_bind, htlb, Bool.false_eq_true, ↓reduceIte]
    rw [run_bind_ret hb]
    simp only [FVM.blockStep_lift_bind]
    rw [hR, pure_bind]
    refine ⟨fun r s₂ => (resumeI caller ρ ⟨.external d, fty, args, {}, {}, tk, {}, cc⟩ {} vs
        (CalleeLate.of m vs false (.decl d)) false
        (Call.copyCharge ⟨.external d, fty, args, {}, {}, tk, {}, cc⟩ cfg) r
        >>= fun a => blockStep (match a with | .inl v => k v | .inr r => pure r)).run o s₂, ?_, ?_⟩
    · rw [FVM.SemM.run_bind]; unfold Equiv.Sim.Call.thenK; congr 1; funext p; rcases p with ⟨_ | _, _⟩ <;> rfl
    · intro w s₂ hw _
      show FVM.SemM.run (_ >>= _) o s₂ = _
      rw [hcl, run_bind_ret (resumeI_decl_ret hat hw)]

theorem plainV_int (nb : BitVec 64) : PlainV (.int 64 (.val nb)) := fun what _ => by
  unfold checkAttrsAll
  simp [ValMd.applyPoison, checkDeref, show ({} : ParamAttrs).unchecked = none from rfl,
    ValMd.applyLeaf]
  intro h; exact absurd rfl h


end L

end Equiv.Whole.LibCallL4
