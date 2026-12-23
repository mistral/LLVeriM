import Equiv.Whole.UBFreeOracleIndepBInit
import Equiv.Sim.LCfg

/-!
# Oracle independence (B), M3 share K, the resume half: `resume_ok`

Proof of `ResumeStmt` (`UBFreeOracleIndepBShares`): resuming a caller frame `fr` with a result
`r` that avoids the argv blocks `A` is blind to the layout under `MemJ A`, and its result avoids `A`.
The frame's F4 shape is the `FrameF4` conjunct of `CFAvoid m A (.fn fr)` (no separate premise):

* the frame is not an `invoke`, its call site has empty attributes, metadata and argument
  attributes, no byval copies (`copyCharge = 0`, so `releaseCopies` is `pure ()`), and empty
  callee return/late attributes; so the returned value is checked by `checkAttrsAll` at `{}`,
  which only poisons by `addr?.isSome` (`R.selfA_checkAttrsAll`), and is pushed onto the
  frame's environment, which keeps `EnvAvoidL` (`EnvAvoidL.push`);
* `hideFrame` on a tail frame changes no memory under `MemJ.noFrame` (`R.hideMem_eq`);
* an unwind leaves through `vaExit` (not reached: an F4 definition is not variadic),
  `exitParams` (no byval parameters, `paramAttrs_of_InF4L`) and the frame pop, the pop half of
  share H's frame leaf, taken here as the premise `hF : FrameLeafStmt`;
* a missing callee throws.
-/

namespace Equiv.Whole.UBFreeOracleIndepB
open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM
set_option autoImplicit false

section
variable [Who] {A : List BlockId}

theorem R.checkAttrsAll_empty (what : String) (v : Val) :
    (checkAttrsAll what [{}, {}] {} v : M Val) =
      (do let a ← ValMd.applyPoison {} v; let b ← ValMd.applyPoison {} a; ValMd.applyPoison {} b) := by
  unfold checkAttrsAll
  simp [show ParamAttrs.unchecked {} = none from rfl, checkDeref,
    show ({} : ParamAttrs).derefBytes = 0 from rfl]

theorem R.selfA_applyPoison {v : Val} (hv : VAvoid A v) :
    SelfA A (VAvoid A) (ValMd.applyPoison {} v : M Val) := by
  cases v with
  | vec vs =>
    simp only [ValMd.applyPoison]
    cases hv with
    | vec _ hvs =>
      refine SelfA.bind' (SelfA.mapM' (fun a ha => selfA_applyLeaf ha) vs hvs) fun ws hws => ?_
      exact SelfA.pure' (.vec _ hws)
  | _ => exact selfA_applyLeaf hv

theorem R.selfA_checkAttrsAll {v : Val} (hv : VAvoid A v) (what : String) :
    SelfA A (VAvoid A) (checkAttrsAll what [{}, {}] {} v : M Val) := by
  rw [R.checkAttrsAll_empty]
  exact SelfA.bind' (R.selfA_applyPoison hv) fun a ha =>
    SelfA.bind' (R.selfA_applyPoison ha) fun b hb => R.selfA_applyPoison hb

omit [Who] in
theorem R.hideMem_eq {s : St} (hJ : ∀ fr ∈ s.mem.frames, fr.blks = []) (h : Bool) :
    s.hideMem h = s.mem := by
  cases hf : s.mem.frames with
  | nil =>
    have e1 : s.mem.setFrameHidden h = s.mem := by simp [Mem.setFrameHidden, hf]
    unfold St.hideMem
    simp only [e1]
    have e2 : (s.mem.stack.tailAllocas s.acts) = [] ∧ s.mem.stack.topBlks = [] := by
      simp [Stack.tailAllocas, Stack.topBlks, Mem.stack, hf]
    simp only [e2.1, e2.2, ite_self]; rfl
  | cons fr frs =>
    exact St.hideMem_of_empty ⟨fr, frs, hf, hJ fr (by simp [hf])⟩ h

theorem R.selfR_hideFrame {fn : Func} (hb : fn.paramAttrs.all (·.byval.isNone) = true) (ρ : Env)
    (h : Bool) : SelfR (MemJ A) (hideFrame fn ρ h : M Unit) := by
  intro o o' s s' l r t _ hI hI' hs hx
  rw [Equiv.Sim.L.run_hideFrame hb, R.hideMem_eq hI.noFrame] at hx
  cases hx
  refine .inr (.inr ⟨.ok (), _, by rw [Equiv.Sim.L.run_hideFrame hb, R.hideMem_eq hI'.noFrame], rfl, ?_, ?_, ?_⟩)
  · exact hs
  · exact hI
  · exact hI'

theorem R.unwindArgs_plain :
    ∀ (args : List Arg) (vs : List Val), (∀ a ∈ args, a.attrs = {}) →
      (unwindArgs args vs : M Unit) = pure ()
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | ⟨t, op, a⟩ :: as, x :: xs, h => by
    have ha : a = {} := h _ List.mem_cons_self
    subst ha
    simp only [unwindArgs, R.unwindArgs_plain as xs (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    rfl

theorem R.unwindCopies_plain :
    ∀ (args : List Arg) (vs : List Val), (∀ a ∈ args, a.attrs = {}) →
      (unwindCopies args vs : M Unit) = pure ()
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | ⟨t, op, a⟩ :: as, x :: xs, h => by
    have ha : a = {} := h _ List.mem_cons_self
    subst ha
    simp only [unwindCopies, R.unwindCopies_plain as xs (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    rfl

omit [Who] in
theorem R.args_plain {args : List Arg} (h : ∀ a ∈ args, a.attrs = {}) :
    args.all (fun a => a.attrs == {}) = true :=
  List.all_eq_true.mpr fun a ha => by simp [h a ha]

/-- `callResult` at an F4 call site (no attributes or metadata) and an F4 callee (no return
attributes, no late claims) is `checkAttrsAll` at empty attributes. -/
theorem R.callResult_plain {c : Call} {args : List Val} (v : Val) (hsa : c.attrs = {})
    (hsr : c.retAttrs = {}) (hmd : c.md = {}) (harg : ∀ a ∈ c.args, a.attrs = {}) :
    (callResult c {} args v {} : M Val) = checkAttrsAll "call result" [{}, {}] {} v := by
  unfold callResult
  rw [hsa, hsr, hmd, Equiv.Sim.L.checkReturnedArgs_plain _ _ (R.args_plain harg),
    Equiv.Sim.L.returnedArgsBad_plain _ _ (R.args_plain harg)]
  simp [CalleeLate.retdBad, CalleeLate.why?]

private theorem R.selfR_exitParams (fin unw : Bool) (arg : Nat → Option Val) :
    ∀ (ps : List ParamAttrs), (∀ x ∈ ps, x = {}) → ∀ i,
      SelfR (MemJ A) (exitParams fin unw arg ps i : M Unit)
  | [], _, _ => SelfR.pure' _
  | a :: as, h, i => by
    have ha : a = {} := h a List.mem_cons_self
    subst ha
    unfold exitParams
    simp only [Bool.or_self, Bool.false_eq_true,
      ite_false, List.isEmpty_nil, Bool.not_true, Bool.and_false]
    exact R.selfR_exitParams fin unw arg as (fun x hx => h x (List.mem_cons_of_mem _ hx)) (i + 1)

private theorem R.selfR_popFrame (hF : FrameLeafStmt) : SelfR (MemJ A) (popFrame : M Unit) := by
  rw [popFrame_mem]
  exact SelfR.bind (SelfR.memWrite' (hF A {} 0).2) fun _ =>
    SelfR.modify' (fun _ => rfl) (fun _ => rfl)

omit [Who] in
private theorem R.selfR_vaExit {fn : Func} (hv : fn.ty.varargs = false) :
    SelfR (MemJ A) (vaExit fn : M Unit) := by
  unfold vaExit; rw [hv]; exact SelfR.pure' _

omit [Who] in
theorem R.selfA_ite_bind {α : Type} {P : α → Prop} {c : Prop} [Decidable c] {x : M PUnit} {k : M α}
    (hx : SelfR (MemJ A) x) (hk : SelfA A P k) :
    SelfA A P (if c then x >>= (fun _ => k) else k) := by
  split
  · exact SelfA.bindR hx fun _ => hk
  · exact hk

/-- **Share K, the resume: `fnResume` is blind, and its result avoids `A`** (given share H's frame
leaf, for the pop of an unwound frame). -/
theorem resume_ok (hF : FrameLeafStmt) : ResumeStmt := by
  intro m A hm _ fr r hf hr
  simp only [CFAvoid, FrameF4] at hf
  obtain ⟨henv, -, hk, hsa, hsr, hmd, harg, hcc, hcr, hcl⟩ := hf
  have hk' : fr.k = .inst := by
    cases h : fr.k with
    | inst => rfl
    | invoke n u => exact absurd h (hk n u)
  unfold fnResume
  rw [hcc, releaseCopies_zero, pure_bind]
  unfold Module.func?
  split
  · rename_i fn hfn
    rw [pure_bind]
    have hfn' : fn ∈ m.funcs := Array.mem_of_getElem? hfn
    have hpa := paramAttrs_of_InF4L hm hfn'
    have hbv : fn.paramAttrs.all (·.byval.isNone) = true :=
      List.all_eq_true.mpr fun a ha => by rw [hpa a ha]; rfl
    dsimp only
    refine R.selfA_ite_bind (R.selfR_hideFrame hbv _ _) ?_
    cases r with
    | ret v =>
      dsimp only
      rw [hcr, hcl, R.callResult_plain v hsa hsr hmd harg, hk']
      refine SelfA.bind' (R.selfA_checkAttrsAll (by simpa [RetAvoid] using hr) _) fun w hw => ?_
      refine SelfA.pure' ⟨fun fn' hfn'' => (henv fn' hfn'').push hw, by simp,
        FrameF4.of_default _ ?_ rfl rfl rfl rfl⟩
      intro n u h; simp at h
    | unwind e =>
      dsimp only
      rw [hsa, R.unwindArgs_plain _ _ harg, R.unwindCopies_plain _ _ harg, hk']
      simp only [Bool.false_eq_true, ite_false, padFor, pure_bind]
      refine SelfA.bindR (R.selfR_vaExit (varargs_of_InF4L hm hfn')) fun _ => ?_
      have hrest : SelfA A (fun x : CallFrame ⊕ Ret => match x with
          | .inl f => CFAvoid m A f | .inr r => RetAvoid A r) (do
          exitParams true true (fun x => fr.env[x]?) fn.paramAttrs 0
          popFrame
          pure (Sum.inr (Ret.unwind e)) : M (CallFrame ⊕ Ret)) :=
        SelfA.bindR (R.selfR_exitParams _ _ _ _ hpa 0) fun _ =>
          SelfA.bindR (R.selfR_popFrame hF) fun _ => SelfA.pure' hr
      split
      · exact SelfA.bindR (SelfR.ub' _) fun _ => hrest
      · exact hrest
  · exact SelfA.throw_bind _

end
end Equiv.Whole.UBFreeOracleIndepB
