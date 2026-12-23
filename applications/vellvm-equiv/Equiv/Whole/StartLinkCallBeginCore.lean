import Equiv.Whole.StartLinkCallArgsRen

/-!
# `beginCall` under the renaming (A3's core)

`rrAt_beginCall`: at an F4 call (`callL4`) whose callee is a
definition or a declaration of `m` at the call's own type (`CalleeOk`), `beginCall {} m fn ρ cl` and
`beginCall {} lm fn (ρ renamed) cl` are related (`RRAt`) under the invariant that the linked
activations stay as they were (`ActsKeep`), with the results related by `BeginRel`: two call targets
related by `CallRel` whose code is the call's callee (`CodeOf`).

Interface: `ActsKeep`,
`CodeOf`, `BeginRel`, `CalleeOk`, `rrAt_beginCall`.
`BeginCallArm_stmt` is proved from it.

No statement is changed and no premise is added. Std-3; no `sorry`.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.StartLinkRen Equiv.Whole.StartLinkRel

namespace Equiv.Whole.StartLinkCallBeginCore
open Equiv.Whole.StartLinkRelCtlStep (TopNP)
open Equiv.Whole.UBFreeOracleIndepB (DeclAttrsNilL)
set_option autoImplicit false

/-- The linked activations are those of `sL`. -/
def ActsKeep (sL : St) : SInv := fun _ _ t' => t'.acts = sL.acts

/-- The code `code` is the callee of the call `cl`. -/
def CodeOf (cl : Call) : Code → Prop
  | .fn g => cl.callee = .defined g
  | .decl d => cl.callee = .external d
  | _ => False

/-- **`beginCall`'s results related**: two call targets related by `CallRel`, whose code is the
call's callee. -/
def BeginRel (c : Cut) (cl : Call) : (CallTarget ⊕ Val) → (CallTarget ⊕ Val) → Prop :=
  fun r r' => ∃ t t', r = .inl t ∧ r' = .inl t' ∧ CallRel c.ren t t' ∧ CodeOf cl t.code

/-- **The callee of `cl` is a definition or a declaration of `m` at the call's own type.** -/
def CalleeOk (m : Module) (cl : Call) : Prop :=
  (∃ g fn', cl.callee = .defined g ∧ m.funcs[g]? = some fn' ∧ fn'.ty = cl.fty) ∨
  (∃ d dc, cl.callee = .external d ∧ m.decls[d]? = some dc ∧ dc.ty = cl.fty)

/-- `checkCallArgs` reads the callee side only through `ps.getD i {}`. -/
theorem checkCallArgs_plain [Who] {ps : List ParamAttrs} (hps : ∀ i, ps.getD i {} = {}) (ρ : Env) :
    ∀ (i : Nat) (args : List Arg),
      (checkCallArgs ρ ps i args : M (List ArgPre)) = checkCallArgs ρ [] i args
  | _, [] => by simp only [checkCallArgs]
  | i, ⟨_, _, _⟩ :: as => by
    simp only [checkCallArgs, hps i, checkCallArgs_plain hps ρ (i + 1) as]
    rfl

/-- `evalCallArgs` at a plain callee side is its run at `[]`. -/
theorem evalCallArgs_plain [Who] {ps : List ParamAttrs} (hps : ∀ i, ps.getD i {} = {}) (ρ : Env)
    (args : List Arg) (pend : Option String) :
    (evalCallArgs {} 0 ρ ps 0 args pend : M (List Val)) = evalCallArgs {} 0 ρ [] 0 args pend := by
  simp only [evalCallArgs, checkCallArgs_plain hps]

theorem getD_nil {ps : List ParamAttrs} (h : ∀ x ∈ ps, x = {}) (i : Nat) : ps.getD i {} = {} := by
  simp only [List.getD_eq_getElem?_getD]
  cases hi : ps[i]? with
  | none => rfl
  | some a => exact h a (List.mem_of_getElem? hi)

/-- A call site without attributes is refused by no `Call.refusal?`. -/
theorem refusal_plain (callee : Callee) (fty : FnTy) (tk : TailKind) (args : List Arg)
    (h : ∀ a ∈ args, a.attrs = {}) :
    Call.refusal? ⟨callee, fty, args, {}, {}, tk, {}, none⟩ = none := by
  have h1 : args.any (fun a => !a.attrs.initializes.isEmpty) = false := by
    rw [List.any_eq_false]
    intro a ha
    rw [h a ha]
    decide
  simp only [Call.refusal?, h1, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem rrAt_beginCall [Who] {c : Cut} {k : Off} {δ : Nat} {startFn : FnId} {oU oL : Orc}
    {m lm : Module} (hext : StartLinkWf.Ext m lm) (hm : Equiv.Corr.InF4L m)
    (hdecl : DeclAttrsNilL m) (fn : Func) {ρU : Env}
    (hnp : ∀ (l : Nat) (v : Val), ρU[l]? = some v → TopNP v) {cl : Call} {ha : Bool}
    (hc : Equiv.Corr.callL4 ha cl = true) (hcal : CalleeOk m cl)
    (hG : ∀ a ∈ cl.args, opdG c.g a.val = true) {Z : List (BlockId × Nat)} {sU sL : St}
    (hs : StRen c k δ Z startFn sU sL) :
    RRAt (ActsKeep sL) c k δ startFn oU oL (BeginRel c cl)
      (beginCall {} m fn ρU cl : M (CallTarget ⊕ Val))
      (beginCall {} lm fn (ρU.map (renVal c.ren)) cl) Z sU sL := by
  obtain ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ := cl
  simp only [Equiv.Corr.callL4, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Option.isNone_iff_eq_none, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcal', hargs⟩, hat⟩, hra⟩, hmd⟩, hcc⟩, htk⟩, hva⟩, hps⟩, hret⟩, hin⟩ := hc
  subst hat hra hmd hcc
  rcases hcal with ⟨g, g', hcl, hg, hgt⟩ | ⟨d, dc, hcl, hg, hgt⟩
  · simp only at hcl hgt; subst hcl hgt
    have hgL := hext.f _ _ hg
    simp only [beginCall, Callee.resolve, pure_bind, codeTy, Code.paramAttrs, Code.retAttrs,
      Module.func?, hg, hgL, beq_self_eq_true, Bool.true_or, ↓reduceIte, Call.targetRefusal?,
      Code.isBuiltin, Code.returnsTwice, Code.declName, Code.envDecl, Code.declParams,
      Code.siteAttrs, bne_self_eq_false, Bool.false_and]
    have hgm : g' ∈ m.funcs := Array.mem_of_getElem? hg
    obtain ⟨hpa, hgr, -⟩ := UBFreeOracleIndepAFnStep.attrs_of hm hgm
    have hpa : ∀ x ∈ g'.paramAttrs, x = {} := fun x hx => by
      simpa using List.all_eq_true.mp hpa x hx
    have hat : args.all (fun a => a.attrs == {}) = true := by
      simp only [List.all_eq_true, beq_iff_eq]; exact fun a ha => (hargs a ha).2
    have hsite : (args.map (·.attrs)).all (· == {}) = true := by simpa [List.all_map] using hat
    have hps' : ∀ i, (g'.paramAttrs.map ParamAttrs.valueChecks).getD i {} = {} := by
      refine getD_nil fun x hx => ?_
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      rw [hpa y hy]; rfl
    have hmis : abiMismatch (args.map (·.attrs)) {} (g'.paramAttrs.map ParamAttrs.valueChecks) {}
        g'.ty.params.length = none := by
      simp only [abiMismatch]
      rw [Equiv.Sim.HeapCallSim4.abiMismatchArgs_plain' hps' 0 _ (by
        simp only [List.all_eq_true] at hsite ⊢
        exact fun x hx => hsite x (List.mem_of_mem_take hx))]
      rfl
    have hrd := abiMismatchReads_none hmis
    have href := Equiv.Sim.HeapCallSim4.argsRefusal_plain' hps' 0 args hat
    have hch : Call.copyCharge ⟨.defined g, g'.ty, args, {}, {}, tk, {}, none⟩ {} = 0 := by
      simp only [Call.copyCharge, byvalBytes]
      refine Equiv.Sim.L.byvalBytes_plain _ _ 0 ?_
      simpa [List.all_map] using hat
    have hdead := Equiv.Sim.Call.siteDeadRefusal_nil g'.paramAttrs 0 args hat
    have hrf := refusal_plain (.defined g) g'.ty tk args fun a ha => (hargs a ha).2
    simp only [hrd, hmis, hgr, href, hva, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      Option.orElse_none, Equiv.Sim.Call.siteAddrRefusal_nil 0 args hat, hch, hrf, hdead,
      evalCallArgs_plain hps', vaNoteCall, Bool.not_false, Option.map_some, Option.getD_some]
    have harg : ∀ a ∈ args, a.attrs = {} ∧ Equiv.Corr.opdL4 a.val = true ∧ opdG c.g a.val = true :=
      fun a ha => ⟨(hargs a ha).2, (hargs a ha).1.2, hG a ha⟩
    refine RRAt.bind (StartLinkCallArgsRen.rrAt_evalCallArgs (I := ActsKeep sL) rfl hnp args harg
      Z sU sL hs rfl) fun vs vs' Z' t t' hv hs' hI' => ?_
    obtain ⟨rfl, -⟩ := hv
    simp only [pure_bind]
    refine RRAt.pure ⟨_, _, rfl, rfl, ⟨rfl, rfl, rfl, trivial⟩, rfl⟩ hs' hI'
  · simp only at hcl hgt; subst hcl hgt
    have hgL := hext.d _ _ hg
    obtain ⟨hpa, hgr⟩ := hdecl dc (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hg))
    have hat : args.all (fun a => a.attrs == {}) = true := by
      simp only [List.all_eq_true, beq_iff_eq]; exact fun a ha => (hargs a ha).2
    have hsite : (args.map (·.attrs)).all (· == {}) = true := by simpa [List.all_map] using hat
    have hps0 : ∀ x ∈ dc.paramAttrs.map ParamAttrs.valueChecks, x = {} := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      rw [hpa a ha]; rfl
    have hps' := getD_nil hps0
    have hpsV : ∀ i, (if dc.ty.varargs = true then
        varargSources dc.ty.params.length (dc.paramAttrs.map ParamAttrs.valueChecks) args
        else dc.paramAttrs.map ParamAttrs.valueChecks).getD i {} = {} := by
      split
      · refine getD_nil fun x hx => ?_
        simp only [varargSources, List.mem_append, List.mem_replicate, List.mem_map] at hx
        rcases hx with (hx | ⟨_, rfl⟩) | ⟨a, ha, rfl⟩
        · exact hps0 x (List.mem_map.mpr hx)
        · rfl
        · rw [(hargs a (List.mem_of_mem_drop ha)).2]
      · exact hps'
    have hmis : abiMismatch (args.map (·.attrs)) {} (dc.paramAttrs.map ParamAttrs.valueChecks) {}
        dc.ty.params.length = none := by
      simp only [abiMismatch]
      rw [Equiv.Sim.HeapCallSim4.abiMismatchArgs_plain' hps' 0 _ (by
        simp only [List.all_eq_true] at hsite ⊢
        exact fun x hx => hsite x (List.mem_of_mem_take hx))]
      rfl
    have hrd := abiMismatchReads_none hmis
    have href := Equiv.Sim.HeapCallSim4.argsRefusal_plain' hpsV 0 args hat
    have hch : Call.copyCharge ⟨.external d, dc.ty, args, {}, {}, tk, {}, none⟩ {} = 0 := by
      simp only [Call.copyCharge, byvalBytes]
      refine Equiv.Sim.L.byvalBytes_plain _ _ 0 ?_
      simpa [List.all_map] using hat
    have hpd : dc.paramAttrs.all (· == {}) = true := by
      simp only [List.all_eq_true, beq_iff_eq]; exact hpa
    have hdead := fun u b => Equiv.Sim.L.siteDeadRefusal_plain u b hpd 0 args hat
    have hrf := refusal_plain (.external d) dc.ty tk args fun a ha => (hargs a ha).2
    simp only [beginCall, Callee.resolve, pure_bind, codeTy, Code.paramAttrs, Code.retAttrs,
      Module.decl?, hg, hgL, Call.targetRefusal?, Code.isBuiltin, Code.returnsTwice,
      Code.declName, Code.envDecl, Code.declParams, Code.siteAttrs, bne_self_eq_false,
      beq_self_eq_true, Bool.true_or, Bool.false_and, hgr, hrd, hmis, href, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      Option.orElse_none, hch, hrf, hdead, Option.map_some, Option.getD_some]
    have harg : ∀ a ∈ args, a.attrs = {} ∧ Equiv.Corr.opdL4 a.val = true ∧ opdG c.g a.val = true :=
      fun a ha => ⟨(hargs a ha).2, (hargs a ha).1.2, hG a ha⟩
    split
    · rw [checkCallArgs_plain hpsV, checkCallArgs_plain hpsV]
      refine RRAt.bind (StartLinkCallArgsRen.rr_checkCallArgs (I := ActsKeep sL) rfl hnp 0 args
        harg Z sU sL hs rfl) fun pre pre' Z' t t' hpre hs' hI' => ?_
      obtain ⟨vs, rfl, rfl, -⟩ := hpre
      simp only [Equiv.Sim.L.checkStoreBacks_vals, pure_bind, unsupported]
      exact RRAt.throw _ hs' hI'
    · simp only [evalCallArgs_plain hpsV]
      refine RRAt.bind (StartLinkCallArgsRen.rrAt_evalCallArgs (I := ActsKeep sL) rfl hnp args
        harg Z sU sL hs rfl) fun vs vs' Z' t t' hv hs' hI' => ?_
      obtain ⟨rfl, -⟩ := hv
      simp only [vaNoteCall, hva, Bool.false_eq_true, ↓reduceIte, pure_bind]
      exact RRAt.pure ⟨_, _, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩ hs' hI'

end Equiv.Whole.StartLinkCallBeginCore
