import Equiv.Whole.UBFreeOracleIndepARootOffFnCallSlot
import Equiv.Whole.UBFreeOracleIndepARootOffFnInstSlot
import Equiv.Whole.UBFreeOracleIndepABeginCall
import Equiv.Whole.UBFreeOracleIndepAEnvAvoidProof
import Equiv.Whole.UBFreeOracleIndepAStepMemAddrs
import Equiv.Whole.UBFreeOracleIndepAStepMemArgv
import Equiv.Whole.UBFreeOracleIndepARootOffFnExamples

/-!
# `CallArm0`

The call arm of `UBFreeOracleIndepARootOffFn`'s `FnStepCase0` dispatcher, under the name
`UBFreeOracleIndepARootOffFnCall.callArm0`.

**An intrinsic call** (`beginCall` returns `.inr`): an F4 memory intrinsic is a copy whose result
is `unit` (`UBFreeOracleIndepAEnvAvoid.copyRun_beginCall_intr_av`, from the proved `EnvAvoidReach`
and `AddrsReach`). The frame pushes `unit`, a root value (`frRootOff0_push`, `rootVal0_unit`).

**A call out** (`.inl tgt`): the caller's frame is suspended with its function, block and
environment unchanged (`hideFrame` touches memory only), so `FrRootOff0` carries over. `RetOk` is
vacuous at a `.call` state. `CallOk`: a target `.decl d` comes only from a callee `.external d`
(`rets_beginCall_out`); when `d` is `free`, `freeSlot_root` makes the first argument
a level whose slot names a `malloc` root, so `FrRootOff0` gives its value a `RootVal0`, and the
argument passes (`checkCallArgs`: `checkArg` at `[{}, {}]`, three `applyPoison {}`,
`rets_checkArg0`) as a root value (`rets_evalCallArgs0`).

**Rule 6.** Instance: `callArm0_inst`, `callArm0` at the reached call of `recurse.ll`
(`UBFreeOracleIndepARootOffFnExamples.callArm0_reached`, `@main` at `call @f(1000)`, every premise
of `ArmCase0` met) gives `RootOff0W` of the successor. Mutation: `mut_gep`, `rootoff_gep.ll` (`free`
of `getelementptr i8, ptr %p, i64 8`) is outside F4 (D-0042's `freeOkD`, the premise
`freeSlot_root` reads), and its run reaches `free`'s frame with the argument at offset 8, so the
`CallOk` clause fails without it; `mut_val`, that argument is not a `RootVal0`.

Standard axioms only; no `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.UBFreeOracleIndepARootOffFnCall

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole Equiv.Whole.UBFreeOracleIndepARoute
open Equiv.Whole.UBFreeOracleIndepAFrame Equiv.Whole.UBFreeOracleIndepAReach
open Equiv.Whole.UBFreeOracleIndepAOps Equiv.Whole.UBFreeOracleIndepAMem FVM.SemM
open Equiv.Whole.UBFreeOracleIndepAFnStep Equiv.Whole.UBFreeOracleIndepARootOff
open Equiv.Whole.UBFreeOracleIndepARootOffFn
open Equiv.Whole.UBFreeOracleIndepABeginCall (checkAttrsAll_empty_pend)
open Equiv.Whole.UBFreeOracleIndepB (DeclAttrsNilL declAttrsNilL_of_setting)

set_option autoImplicit false

section
variable [Who]

/-- `checkArg` at `[{}, {}]` keeps a root value a root value. -/
theorem rets_checkArg0 (what : String) (v : Val) :
    Rets (fun x => ∃ w, x = ArgPre.val w ∧ (RootVal0 v → RootVal0 w))
      (checkArg what [{}, {}] v : M ArgPre) := by
  unfold checkArg
  rw [checkAttrsAll_empty_pend]
  refine Rets.bind_of (Q := fun w => RootVal0 v → RootVal0 w)
    (Rets.bind_of (rets_applyPoison0 v) fun v1 h1 =>
      Rets.bind_of (rets_applyPoison0 v1) fun v2 h2 => fun o s l c s' h hv =>
        rets_applyPoison0 v2 o s l c s' h (h2 (h1 hv))) fun w hw => ?_
  unfold checkAbi
  have h0 : ([{}, {}] : List ParamAttrs).any (·.abiAction) = false := rfl
  simp only [h0, Bool.false_eq_true, ↓reduceIte]
  rw [argPre_eq_val (by decide)]
  exact Rets.pure ⟨w, rfl, hw⟩

omit [Who] in
/-- A computation's value has every property every value of it has. -/
theorem rets_self {α : Type} (x : M α) (P : α → Prop) : Rets (fun a => Rets P x → P a) x :=
  fun o s l a s₁ h hP => hP o s l a s₁ h

/-- **The check pass of plain arguments** (no attributes, a callee side without attributes): plain
values, the first a root value when the first operand's values are. -/
theorem rets_checkCallArgs0 {ρ : Env} {ps : List ParamAttrs} (hps : ∀ i, ps.getD i {} = {}) :
    ∀ (i : Nat) (args : List Arg), (∀ x ∈ args, x.attrs = {}) →
      Rets (fun pre => ∃ vs : List Val, pre = vs.map ArgPre.val ∧
        ((∀ a rest, args = a :: rest → Rets RootVal0 (Opd.eval ρ a.val : M Val)) →
          ∀ v, vs.head? = some v → RootVal0 v))
        (checkCallArgs ρ ps i args : M (List ArgPre))
  | _, [], _ => by
    unfold checkCallArgs
    exact Rets.pure ⟨[], rfl, fun _ v hv => by cases hv⟩
  | i, ⟨t, o, at'⟩ :: as, h => by
    have hat : at' = {} := h _ List.mem_cons_self
    subst hat
    unfold checkCallArgs
    rw [hps i]
    refine Rets.bind_of (rets_self (Opd.eval ρ o : M Val) RootVal0) fun v hv => ?_
    refine Rets.bind_of (rets_checkArg0 _ v) fun x hx => ?_
    refine Rets.bind_of (rets_checkCallArgs0 hps (i + 1) as fun y hy =>
      h y (List.mem_cons_of_mem _ hy)) fun xs hxs => ?_
    obtain ⟨w, rfl, hw⟩ := hx
    obtain ⟨ws, rfl, -⟩ := hxs
    refine Rets.pure ⟨w :: ws, rfl, fun hR u hu => ?_⟩
    cases hu
    exact hw (hv (hR _ _ rfl))

/-- **`evalCallArgs` of plain arguments without copies**: the first value is a root value when
the first operand's values are. -/
theorem rets_evalCallArgs0 (cfg : SemCfg) {ρ : Env} {ps : List ParamAttrs}
    (hps : ∀ i, ps.getD i {} = {}) (args : List Arg) (h : ∀ x ∈ args, x.attrs = {})
    (pend : Option String) :
    Rets (fun vs => (∀ a rest, args = a :: rest → Rets RootVal0 (Opd.eval ρ a.val : M Val)) →
        ∀ v, vs.head? = some v → RootVal0 v)
      (evalCallArgs cfg 0 ρ ps 0 args pend : M (List Val)) := by
  unfold evalCallArgs
  refine Rets.bind_of (rets_checkCallArgs0 hps 0 args h) fun pre hpre => ?_
  obtain ⟨vs, rfl, hvs⟩ := hpre
  rw [Equiv.Sim.L.checkStoreBacks_vals, pure_bind]
  refine Rets.bind fun _ => ?_
  rw [chargeCopies_zero, pure_bind, Equiv.Sim.L.makeCopies_vals]
  exact Rets.pure hvs

/-- The end of `beginCall`'s callee arm, once the callee's attributes are plain: the target
refusal, or a call target at `code` whose first argument is a root value when the first operand's
values are. -/
theorem rets_beginTail0 (cfg : SemCfg) {ρ : Env} {ps : List ParamAttrs}
    (hps : ∀ i, ps.getD i {} = {}) {args : List Arg} (h : ∀ x ∈ args, x.attrs = {})
    (tr : Option String) (code : Code) (pend : Option String)
    (k : List Val → M Unit) (hk : ∀ vs, k vs = pure ()) :
    Rets (fun r : CallTarget ⊕ Val => ∃ tgt, r = .inl tgt ∧ tgt.code = code ∧
        ((∀ a rest, args = a :: rest → Rets RootVal0 (Opd.eval ρ a.val : M Val)) →
          ∀ v, tgt.args.head? = some v → RootVal0 v))
      (match tr with
        | some why => do
          let pre ← checkCallArgs ρ ps 0 args
          checkStoreBacks pre
          unsupported why
        | none => do
          let vs ← evalCallArgs cfg 0 ρ ps 0 args pend
          k vs
          pure (Sum.inl { code := code, args := vs, argTys := args.map (·.ty) }) :
        M (CallTarget ⊕ Val)) := by
  cases tr with
  | some why => exact Rets.bind fun _ => Rets.bind fun _ => Rets.throw _
  | none =>
    refine Rets.bind_of (rets_evalCallArgs0 cfg hps args h pend) fun vs hvs => ?_
    rw [hk, pure_bind]
    exact Rets.pure ⟨_, rfl, rfl, hvs⟩

/-- **`beginCall` at a defined or declared callee** (F4, `callL4`): a call target; a target
`.decl d` comes from the callee `.external d`; its first argument is a root value when the first
operand's values are. -/
theorem rets_beginCall_out (cfg : SemCfg) (m : Module) (hm : Equiv.Corr.InF4L m)
    (hdecl : DeclAttrsNilL m) (fn : Func) {ρ : Env} (c : Call) (ha : Bool)
    (hc : Equiv.Corr.callL4 ha c = true) (hci : ∀ i, c.callee ≠ .intrinsic i) :
    Rets (fun r : CallTarget ⊕ Val => ∃ tgt, r = .inl tgt ∧
        (∀ d, tgt.code = .decl d → c.callee = .external d) ∧
        ((∀ a rest, c.args = a :: rest → Rets RootVal0 (Opd.eval ρ a.val : M Val)) →
          ∀ v, tgt.args.head? = some v → RootVal0 v))
      (beginCall cfg m fn ρ c : M (CallTarget ⊕ Val)) := by
  obtain ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ := c
  simp only [Equiv.Corr.callL4, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Option.isNone_iff_eq_none, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcal, hargs⟩, hat⟩, hra⟩, hmd⟩, hcc⟩, htk⟩, hva⟩, hps⟩, hret⟩, hin⟩ := hc
  subst hat hra hmd hcc
  have hat' : ∀ x ∈ args, x.attrs = {} := fun a ha => (hargs a ha).2
  have hat : args.all (fun a => a.attrs == {}) = true := by
    simp only [List.all_eq_true, beq_iff_eq]; exact hat'
  have hgetD : ∀ {ps : List ParamAttrs}, (∀ x ∈ ps, x = {}) → ∀ i, ps.getD i {} = {} := by
    intro ps h i
    simp only [List.getD_eq_getElem?_getD]
    cases hi : ps[i]? with
    | none => rfl
    | some a => exact h a (List.mem_of_getElem? hi)
  have hsite : (args.map (·.attrs)).all (· == {}) = true := by simpa [List.all_map] using hat
  have hfin : ∀ (code : Code), (∀ d, code = .decl d → callee = .external d) →
      ∀ {x : M (CallTarget ⊕ Val)},
      Rets (fun r : CallTarget ⊕ Val => ∃ tgt, r = .inl tgt ∧ tgt.code = code ∧
        ((∀ a rest, args = a :: rest → Rets RootVal0 (Opd.eval ρ a.val : M Val)) →
          ∀ v, tgt.args.head? = some v → RootVal0 v)) x →
      Rets (fun r : CallTarget ⊕ Val => ∃ tgt, r = .inl tgt ∧
        (∀ d, tgt.code = .decl d → callee = .external d) ∧
        ((∀ a rest, args = a :: rest → Rets RootVal0 (Opd.eval ρ a.val : M Val)) →
          ∀ v, tgt.args.head? = some v → RootVal0 v)) x := by
    intro code hcode x hx
    refine Equiv.Whole.UBFreeOracleIndepAStack.rets_mono hx fun r ⟨tgt, h1, h2, h3⟩ => ⟨tgt, h1, ?_, h3⟩
    intro d hd; rw [h2] at hd; exact hcode d hd
  have hthrow : ∀ {β γ δ : Type} (e : Outcome) (f1 : β → M γ) (f2 : γ → M δ)
      (f3 : δ → M (CallTarget ⊕ Val)) (P : CallTarget ⊕ Val → Prop),
      Rets P (((throw e : M β) >>= f1) >>= f2 >>= f3) := by
    intro β γ δ e f1 f2 f3 P
    exact Rets.bind_of (Q := fun _ => False) (Rets.bind_of (Q := fun _ => False)
      (Rets.bind_of (Q := fun _ => False) (Rets.throw _) fun _ h => h.elim) fun _ h => h.elim)
      fun _ h => h.elim
  cases callee with
  | intrinsic i => exact absurd rfl (hci i)
  | indirect _ => simp at hcal
  | defined f =>
    refine hfin (.fn f) (fun d h => by cases h) ?_
    simp only [beginCall, Callee.resolve, pure_bind]
    cases hg : m.funcs[f]? with
    | none =>
      simp only [codeTy, Module.func?, hg]
      exact Rets.bind_of (Q := fun _ => False) (Rets.bind_of (Q := fun _ => False)
        (Rets.bind_of (Q := fun _ => False) (Rets.throw _) fun _ h => h.elim) fun _ h => h.elim)
        fun _ h => h.elim
    | some g =>
      have hgm : g ∈ m.funcs := Array.mem_of_getElem? hg
      obtain ⟨hpa, hgr, -⟩ := UBFreeOracleIndepAFnStep.attrs_of hm hgm
      have hpa : ∀ x ∈ g.paramAttrs, x = {} := fun x hx => by
        simpa using List.all_eq_true.mp hpa x hx
      have hgv := UBFreeOracleIndepAFnStep.varargs_of hm hgm
      simp only [codeTy, Code.paramAttrs, Code.retAttrs, Module.func?, hg, pure_bind]
      split
      · simp only [pure_bind, hg, hgr, hgv, Bool.false_eq_true, ↓reduceIte]
        have hps' : ∀ i, (g.paramAttrs.map ParamAttrs.valueChecks).getD i {} = {} := by
          refine hgetD fun x hx => ?_
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          rw [hpa y hy]; rfl
        have hmis : abiMismatch (args.map (·.attrs)) {} (g.paramAttrs.map ParamAttrs.valueChecks) {}
            g.ty.params.length = none := by
          simp only [abiMismatch]
          rw [Equiv.Sim.HeapCallSim4.abiMismatchArgs_plain' hps' 0 _ (by
            simp only [List.all_eq_true] at hsite ⊢
            exact fun x hx => hsite x (List.mem_of_mem_take hx))]
          rfl
        have hrd := abiMismatchReads_none hmis
        have href := Equiv.Sim.HeapCallSim4.argsRefusal_plain' hps' 0 args hat
        have hch : Call.copyCharge ⟨.defined f, fty, args, {}, {}, tk, {}, none⟩ cfg = 0 := by
          simp only [Call.copyCharge, byvalBytes]
          refine Equiv.Sim.L.byvalBytes_plain _ _ 0 ?_
          simpa [List.all_map] using hat
        simp only [hrd, hmis, href, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          Option.orElse_none, Equiv.Sim.Call.siteAddrRefusal_nil 0 args hat, hch]
        exact rets_beginTail0 cfg hps' hat' _ _ _ _ fun _ => by
          simp only [vaNoteCall, hgv, Bool.false_eq_true, ↓reduceIte]
      · simp only [pure_bind]
        exact Rets.bind fun _ => Rets.bind fun _ => Rets.throw _
  | external d =>
    refine hfin (.decl d) (fun d' h => by cases h; rfl) ?_
    simp only [beginCall, Callee.resolve, pure_bind]
    cases hg : m.decls[d]? with
    | none =>
      simp only [codeTy, Module.decl?, hg]
      exact Rets.bind_of (Q := fun _ => False) (Rets.bind_of (Q := fun _ => False)
        (Rets.bind_of (Q := fun _ => False) (Rets.throw _) fun _ h => h.elim) fun _ h => h.elim)
        fun _ h => h.elim
    | some dc =>
      obtain ⟨hpa, hgr⟩ := hdecl dc (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hg))
      simp only [codeTy, Code.paramAttrs, Code.retAttrs, Module.decl?, hg, pure_bind]
      split
      · simp only [pure_bind, hg, hgr]
        have hps0 : ∀ x ∈ dc.paramAttrs.map ParamAttrs.valueChecks, x = {} := by
          intro x hx
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
          rw [hpa a ha]; rfl
        have hps' := hgetD hps0
        have hpsV : ∀ i, (if dc.ty.varargs = true then
            varargSources dc.ty.params.length (dc.paramAttrs.map ParamAttrs.valueChecks) args
            else dc.paramAttrs.map ParamAttrs.valueChecks).getD i {} = {} := by
          split
          · refine hgetD fun x hx => ?_
            simp only [varargSources, List.mem_append, List.mem_replicate, List.mem_map] at hx
            rcases hx with (hx | ⟨_, rfl⟩) | ⟨a, ha, rfl⟩
            · exact hps0 x (List.mem_map.mpr hx)
            · rfl
            · rw [hat' a (List.mem_of_mem_drop ha)]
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
        have hch : Call.copyCharge ⟨.external d, fty, args, {}, {}, tk, {}, none⟩ cfg = 0 := by
          simp only [Call.copyCharge, byvalBytes]
          refine Equiv.Sim.L.byvalBytes_plain _ _ 0 ?_
          simpa [List.all_map] using hat
        simp only [hrd, hmis, href, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          Option.orElse_none, hch]
        have hva' : ∀ vs : List Val, (fun _ : List Val => vaNoteCall dc.ty (Code.decl d) args) vs =
            (pure () : M Unit) := fun _ => by
          unfold vaNoteCall; split <;> rfl
        exact rets_beginTail0 cfg hpsV hat' _ _ _ _ hva'
      · simp only [pure_bind]
        exact Rets.bind fun _ => Rets.bind fun _ => Rets.throw _

end

/-- **`CallArm0`**: the call arm of `FnStepCase0`. -/
theorem callArm0 : CallArm0 := by
  intro p ws m f0 args o hC0 fr st s hx hI fn b hfe hb hs l0 y s' hrun x' hk
  letI : Who := Who.main
  obtain ⟨c, hc⟩ := hs
  obtain ⟨file, hset, hst0, hlib, hws⟩ := id hC0
  have hC : InSetting m f0 args o := ⟨p, file, hset, hst0, hlib⟩
  have hm := UBFreeOracleIndepAReachInit.inF4L_of_setting hC
  have hfr : FrRootOff0 (Equiv.Corr.lower p) ws fr := hI.1 (.fn fr) (List.mem_cons_self ..)
  have hst : ∀ c ∈ st, FrOk (Equiv.Corr.lower p) ws m c :=
    fun c h => hI.1 c (List.mem_cons_of_mem _ h)
  unfold fnStep at hrun
  obtain ⟨_, fn', s1, _, h1, hr1⟩ := run_bind_ok_inv hrun
  obtain ⟨hfe', e1⟩ := func?_run h1
  rw [hfe] at hfe'; cases hfe'
  obtain ⟨_, b', s2, l2, h2, hr2⟩ := run_bind_ok_inv hr1
  obtain ⟨hb', e2⟩ := block?_run h2
  rw [hb] at hb'; cases hb'
  rw [e2, e1] at hr2
  simp only [hc] at hr2
  have hfn : fn ∈ m.funcs := Array.mem_of_getElem? hfe
  have hbm : b ∈ fn.blocks := Array.mem_of_getElem? hb
  obtain ⟨hins, -⟩ := blockL4_of hm hfn hbm
  have hiL : Equiv.Corr.callL4 (Equiv.Corr.hasAllocaL fn) c = true :=
    List.all_eq_true.mp hins _ (List.mem_of_getElem? hc)
  obtain ⟨_, r, s3, _, h3, h4⟩ := run_bind_ok_inv hr2
  by_cases hci : ∃ i, c.callee = .intrinsic i
  · -- An intrinsic: `unit` is pushed.
    obtain ⟨A, hB⟩ := UBFreeOracleIndepAStepMem.argvStart p m file hset f0 args hst0
    have hρ := UBFreeOracleIndepAEnvAvoid.envAvoidReach m f0 args o A hC hB fr st s hx fn hfe
    have hA := UBFreeOracleIndepAStepMem.addrsReach m f0 args o A hC hB _ hx
    have hu := UBFreeOracleIndepB.instUsesLoc_argv hm (Array.mem_toList_iff.mpr hfn)
      (Array.mem_toList_iff.mpr hbm) (List.mem_of_getElem? hc)
    have hok := UBFreeOracleIndepAEnvAvoid.argOK_of_callL4 hiL hu
    obtain ⟨-, -, hr⟩ := UBFreeOracleIndepAEnvAvoid.copyRun_beginCall_intr_av (a := s.addrs)
      (mm := s.mem) {} rfl m fn c _ hiL hci hρ hA hok o s _ _ s3 rfl rfl h3
    cases hr _ rfl
    dsimp only at h4; rw [SemM.run_pure] at h4; cases h4
    simp only [FVM.execK_inl, Sum.inl.injEq] at hk; subst hk
    refine ⟨fun c' hcm => ?_, trivial, trivial⟩
    rcases List.mem_cons.1 hcm with rfl | hcm
    · exact frRootOff0_push hfr rfl rfl rfl fun _ _ _ _ _ => rootVal0_unit
    · exact hst c' hcm
  · -- A call out: the caller's frame is suspended unchanged.
    have hdecl : DeclAttrsNilL m := declAttrsNilL_of_setting hset
    obtain ⟨tgt, rfl, hcd, hhead⟩ := rets_beginCall_out {} m hm hdecl fn c _ hiL
      (fun i h => hci ⟨i, h⟩) o s _ _ _ h3
    have hcall : ∀ d, tgt.code = .decl d → ∀ dc, m.decls[d]? = some dc → dc.name = "free" →
        ∀ v, tgt.args.head? = some v → RootVal0 v := by
      intro d htd dc hdc hn v hv
      obtain ⟨a, rest, lvl, yl, d', hargs, hav, hsl, hd', hy⟩ :=
        UBFreeOracleIndepARootOffFnCallSlot.freeSlot_root hset hws hfe hb hc (hcd d htd) hdc hn
      refine hhead (fun a' rest' h => ?_) v hv
      rw [hargs] at h; cases h
      rw [hav]
      exact Equiv.Whole.UBFreeOracleIndepAStack.rets_mono
        (UBFreeOracleIndepARootOffFnInst.rets_evalLoc fr.env lvl)
        fun w hw => hfr d' hd' lvl yl hsl hy w hw
    have hfin : ∀ (fr' : FnFrame) (s'' : St), fr'.fn = fr.fn → fr'.blk = fr.blk →
        fr'.env = fr.env → RootOff0W (Equiv.Corr.lower p) ws m (.call tgt (.fn fr' :: st), s'') := by
      intro fr' s'' e1 e2 e3
      refine ⟨fun c' hcm => ?_, hcall, trivial⟩
      rcases List.mem_cons.1 hcm with rfl | hcm
      · show FrRootOff0 _ _ fr'
        intro d hd n i hn hi v hv
        rw [e1] at hd; rw [e1, e2] at hn; rw [e3] at hv
        exact hfr d hd n i hn hi v hv
      · exact hst c' hcm
    obtain ⟨-, -, hbv⟩ := attrs_of hm hfn
    dsimp only at h4
    split at h4
    · obtain ⟨_, _, s4, _, h5, h6⟩ := run_bind_ok_inv h4
      rw [Equiv.Sim.L.run_hideFrame hbv] at h5; cases h5
      obtain ⟨_, cr, s5, _, h7, h8⟩ := run_bind_ok_inv h6
      cases retAttrs_run h7
      rw [SemM.run_pure] at h8; cases h8
      simp only [FVM.execK_call, Sum.inl.injEq] at hk; subst hk
      exact hfin _ _ rfl rfl rfl
    · obtain ⟨_, cr, s5, _, h7, h8⟩ := run_bind_ok_inv h4
      cases retAttrs_run h7
      rw [SemM.run_pure] at h8; cases h8
      simp only [FVM.execK_call, Sum.inl.injEq] at hk; subst hk
      exact hfin _ _ rfl rfl rfl

/-! ## Rule 6 -/

open UBFreeOracleIndepARootOffFnExamples in
/-- **Instance**: `callArm0` at the reached call of `recurse.ll` (`@main` at `call @f(1000)`,
`Orc.zero`): the successor configuration satisfies `RootOff0W`. -/
theorem callArm0_inst :
    ∃ x', RootOff0W (Equiv.Corr.lower Equiv.Corr.FragmentExamples.recurseP)
      Equiv.Whole.RelEntryExamples.recurseW Equiv.Corr.Examples.recurseM x' := by
  obtain ⟨hC0, fr, st, s, hx, hI, fn, b, hfe, hb, hs, l, y, s', hrun, x', hk⟩ := callArm0_reached
  exact ⟨(x', s'), callArm0 _ _ _ _ _ _ hC0 fr st s hx hI fn b hfe hb hs l y s' hrun x' hk⟩

/-- **Mutation**: without F4's `freeOkD` (the premise `freeSlot_root` reads), `free`'s argument is
not at offset 0 on a reached run (`rootoff_gep.ll`, `UBFreeOracleIndepARootOff.rootoff_gep_mut`). -/
theorem mut_gep : ¬ Equiv.Fragment.InF4 UBFreeOracleIndepARootOffExamples.gepP ∧
    LibOk UBFreeOracleIndepARootOffExamples.gepM "rootoff_gep.ll" Orc.zero ∧
    ¬ ∀ x, ReachL UBFreeOracleIndepARootOffExamples.gepM 0 (pure []) Orc.zero x →
      FreeArgOff0 UBFreeOracleIndepARootOffExamples.gepM x :=
  UBFreeOracleIndepARootOffExamples.rootoff_gep_mut

/-- **Mutation**: a pointer at offset 8 is not a root value. -/
theorem mut_val : ¬ RootVal0 (.ptr (.val ⟨1, 8, []⟩)) := fun h => absurd (h.1 _ rfl) (by decide)

end Equiv.Whole.UBFreeOracleIndepARootOffFnCall

