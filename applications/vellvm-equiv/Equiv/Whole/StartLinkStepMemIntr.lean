import Equiv.Whole.StartLinkIntrExecRenProof
import Equiv.Whole.StartLinkStoreArm
import Equiv.Whole.StartLinkCallArgsRen
import Equiv.Whole.StartLinkIntrReach
import Equiv.Whole.StartLinkReadOffZIntr
import Equiv.Whole.StartLinkAccessFreeL
import Equiv.Whole.StartLinkRelPlaced
import Equiv.Whole.ArgvStrStepMemIntr
import Equiv.Whole.StartLinkStepRetFn

/-!
# `MemCase QIntr`: the `memcpy`/`memmove`/`memset` arm of `stepSim_stmt .mem` (option (4))

`memCase_intr` is the glue, in the shape of `StartLinkStoreArm.memCase_store`:

* static facts at the call site from `ArgvStrEq.memIntrSite_F6` (callee `.intrinsic i` with `i`
  one of the three, four plain arguments without attributes, the 4th the literal `i1 0`);
* `fnStep_intr`: the step is `evalCallArgs`, then `Intrinsic.exec`, then `callResult`, then the
  push of the result and `pc + 1`, on both sides;
* the arguments: `StartLinkCallArgsRen.rrAt_evalCallArgs` (renamed values, every value `TopNP`),
  bound with `StartLinkLoadBody.RRAt.bind_keep`: `evalCallArgs` keeps the state
  (`ArgvStrEq.sk_evalCallArgs`), so accessFree (`accessFree_pair`, the linked half from
  `accessFreeL_stmt`), `Placed` (`StartLinkRel.placedU` / `placedL`, unconditional) and S1
  (`StartLinkIntrReach.callArg_notDead`) are facts at the reached states themselves;
* the values read back (`ArgBack`, `run_evalCallArgs_back`): a defined pointer or an integer
  passed to the intrinsic is the operand's own value, so S1 at `d`/`s` and the source's cells off
  `Z` (`ReadOffZ RdIntr` at `args[1]`, with the length from `args[2]`'s evaluation, the same
  `nb` `intrExecRen` consumes) apply; the volatile flag is `i1 0` by `argRun_falseLit`;
* the exec step: `StartLinkIntrExecRen.intrExecRen` (`StRen` at `Z' ⊆ Z`, `zArgv` kept);
* the result: `callResult_plain` on both sides (`.unit`), `rrAt_callResult_plain`.

`memCase_intr_closed` plugs `StartLinkAFL.accessFreeL` and
`StartLinkReadOffZIntr.offZ_rdIntr` in: no open input. No statement is changed and no premise
is added.
-/

open LLVM2Lean LLVM2Lean.IR FVM FVM.SemM Equiv.Whole.StartLinkRen Equiv.Whole.StartLinkRel

namespace Equiv.Whole.StartLinkStepMemIntr
open Equiv.Whole.StartLinkRelCtlStep (TopNP)
open Equiv.Whole.StartLinkPrologue (polP leafP run_applyPoison_empty)
set_option autoImplicit false

/-! ## The arguments' values, read back -/

/-- What the check pass keeps of an argument's value, read back from the checked value `w`: a
defined pointer or an integer was the operand's value already (`ArgvStrEq.ArgKeep`'s converse
on those two shapes). -/
def ArgBack (v w : Val) : Prop :=
  (∀ q, w = .ptr (.val q) → v = .ptr (.val q)) ∧ (∀ n y, w = .int n y → v = .int n y)

theorem argBack_trans {u v w : Val} (h1 : ArgBack u v) (h2 : ArgBack v w) : ArgBack u w :=
  ⟨fun q h => h1.1 q (h2.1 q h), fun n y h => h1.2 n y (h2.2 n y h)⟩

theorem argBack_polP (mem : Mem) (v : Val) : ArgBack v (polP mem v) := by
  cases v with
  | ptr p =>
    refine ⟨fun q h => ?_, fun n y h => ?_⟩
    · simp only [polP, leafP] at h
      split at h
      · exact h
      · cases h
    · simp only [polP, leafP] at h
      split at h <;> cases h
  | vec vs => exact ⟨fun q h => by simp [polP] at h, fun n y h => by simp [polP] at h⟩
  | _ => exact ⟨fun q h => h, fun n y h => h⟩

section
variable [Who]

theorem rets_applyPoison_back (v : Val) : Rets (ArgBack v) (ValMd.applyPoison {} v : M Val) := by
  intro o s l a s₁ h
  rw [run_applyPoison_empty] at h
  cases h
  exact argBack_polP _ _

theorem rets_checkArg_back (what : String) (v : Val) :
    Rets (fun x => ∃ w, x = ArgPre.val w ∧ ArgBack v w) (checkArg what [{}, {}] v : M ArgPre) := by
  unfold checkArg
  rw [UBFreeOracleIndepABeginCall.checkAttrsAll_empty_pend]
  refine Rets.bind_of (Q := ArgBack v) (Rets.bind_of (rets_applyPoison_back v) fun v1 h1 =>
    Rets.bind_of (rets_applyPoison_back v1) fun v2 h2 => fun o s l c s' h =>
      argBack_trans h1 (argBack_trans h2 (rets_applyPoison_back v2 o s l c s' h))) fun w hw => ?_
  unfold checkAbi
  have h0 : ([{}, {}] : List ParamAttrs).any (·.abiAction) = false := rfl
  simp only [h0, Bool.false_eq_true, ↓reduceIte]
  rw [argPre_eq_val (by decide)]
  exact Rets.pure ⟨w, rfl, hw⟩

/-- An argument's value read back to its operand's run at `s` (`ArgBack`). -/
def ArgRunB (o : Orc) (s : St) (ρ : Env) (a : Arg) (w : Val) : Prop :=
  ∃ v l' s', (Opd.eval ρ a.val : M Val).run o s = .ret l' (.ok v, s') ∧ ArgBack v w

/-- The arguments' values, position by position (`ArgRunB`). -/
inductive ArgsRunB (o : Orc) (s : St) (ρ : Env) : List Arg → List Val → Prop
  | nil : ArgsRunB o s ρ [] []
  | cons {a : Arg} {w : Val} {as : List Arg} {ws : List Val} :
    ArgRunB o s ρ a w → ArgsRunB o s ρ as ws → ArgsRunB o s ρ (a :: as) (w :: ws)

theorem run_checkCallArgs_back {ρ : Env} {o : Orc} {s : St} :
    ∀ (i : Nat) (args : List Arg), (∀ a ∈ args, a.attrs = {} ∧ ArgvStrEq.OpdPlain a.val) →
    ∀ {l : List Event} {pre : List ArgPre} {t : St},
      (checkCallArgs ρ [] i args : M (List ArgPre)).run o s = .ret l (.ok pre, t) →
      ∃ vs : List Val, pre = vs.map .val ∧ ArgsRunB o s ρ args vs
  | _, [], _, _, _, _, h => by
    unfold checkCallArgs at h; rw [run_pure] at h; cases h; exact ⟨[], rfl, .nil⟩
  | i, ⟨ty, a, at'⟩ :: as, h, l, pre, t, hr => by
    obtain ⟨hat, ha⟩ := h _ List.mem_cons_self
    simp only at ha hat; subst hat
    have hs : ∀ y ∈ as, y.attrs = {} ∧ ArgvStrEq.OpdPlain y.val :=
      fun y hy => h y (List.mem_cons_of_mem _ hy)
    unfold checkCallArgs at hr
    rw [show ([] : List ParamAttrs).getD i {} = {} from rfl] at hr
    obtain ⟨l1, v, s1, l2, h1, hr⟩ := run_bind_ok_inv hr
    have e1 : s1 = s := (ArgvStrEq.MemFree.opdEval ρ ha).keepsSt.post h1
    subst s1
    obtain ⟨l3, x, s3, l4, h3, hr⟩ := run_bind_ok_inv hr
    have e3 : s3 = s := (ArgvStrEq.sk_checkArg (sb := 0) (o := o) _ v).2.post h3
    subst s3
    obtain ⟨w, rfl, hw⟩ := rets_checkArg_back _ v o s l3 x s h3
    obtain ⟨l5, xs, s5, l6, h5, hr⟩ := run_bind_ok_inv hr
    have e5 : s5 = s := (ArgvStrEq.sk_checkCallArgs (sb := 0) (o := o) (ps := []) (fun _ => rfl)
      (i + 1) as hs).2.post h5
    subst s5
    obtain ⟨ws, rfl, hws⟩ := run_checkCallArgs_back (i + 1) as hs h5
    rw [run_pure] at hr; cases hr
    exact ⟨w :: ws, rfl, .cons ⟨v, l1, s, h1, hw⟩ hws⟩

/-- **`evalCallArgs`' values read back** at a call site without attributes and copies. -/
theorem run_evalCallArgs_back {ρ : Env} {o : Orc} {s : St} (args : List Arg)
    (h : ∀ a ∈ args, a.attrs = {} ∧ ArgvStrEq.OpdPlain a.val) {l : List Event}
    {vs : List Val} {t : St}
    (hr : (evalCallArgs {} 0 ρ [] 0 args none : M (List Val)).run o s = .ret l (.ok vs, t)) :
    ArgsRunB o s ρ args vs := by
  unfold evalCallArgs at hr
  obtain ⟨l1, pre, s1, l2, h1, hr⟩ := run_bind_ok_inv hr
  obtain ⟨ws, rfl, hws⟩ := run_checkCallArgs_back 0 args h h1
  rw [Equiv.Sim.L.checkStoreBacks_vals, pure_bind] at hr
  obtain ⟨l3, u, s3, l4, h3, hr⟩ := run_bind_ok_inv hr
  rw [chargeCopies_zero, pure_bind, Equiv.Sim.L.makeCopies_vals, run_pure] at hr
  cases hr
  exact hws

end

/-- `fnStep` at a plain call of a memory intrinsic. -/
theorem fnStep_intr {m : Module} {fr : FnFrame} {fn : Func} {b : Block} {i : Intrinsic}
    {fty : FnTy} {args : List Arg} {tk : TailKind}
    (hf : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some (.call ⟨.intrinsic i, fty, args, {}, {}, tk, {}, none⟩))
    (hat : ∀ a ∈ args, a.attrs = {}) (htk : tk = .none ∨ tk = .notail) :
    (letI : Who := Who.main; (fnStep {} m fr : M StepRes)) =
      (fun v => .inl (.fn { fr with pc := fr.pc + 1, env := fr.env.push v })) <$>
        (letI : Who := Who.main
         (evalCallArgs {} 0 fr.env [] 0 args none >>= fun vs =>
            Intrinsic.exec i vs fty {} >>= fun v =>
              callResult ⟨.intrinsic i, fty, args, {}, {}, tk, {}, none⟩ {} vs v : M Val)) := by
  letI : Who := Who.main
  simp only [fnStep, func?_of hf, block?_of hb, hi, pure_bind]
  rw [ArgvStrEq.beginCall_memIntr m fn fr.env i fty args tk hat htk]
  simp only [map_eq_pure_bind, bind_assoc, pure_bind]

/-- **Every argument of a call of `m` names only `m`'s globals** (`opdG`, from `Func.wf`). -/
theorem opdG_callArg {p : Equiv.Fragment.Prog} {m : Module} (hc : Equiv.Corr.CorrP p m)
    {g : FnId} {fn : Func} (hg : m.funcs[g]? = some fn) {l : Nat} {b : Block}
    (hb : fn.blocks[l]? = some b) {pc : Nat} {c : Call} (hi : b.insts[pc]? = some (.call c))
    {a : Arg} (ha : a ∈ c.args) : opdG m.globals.size a.val = true := by
  obtain ⟨ws, hCW⟩ := hc.1
  obtain ⟨-, -, -, -, -, hW⟩ := Equiv.Whole.Scope.of_corrWith hCW hg
  obtain ⟨Γ, hw⟩ := StartLinkLoadArm.inst_wf_at hW hb hi
  exact StartLinkStoreArm.opdG_of_check ((Equiv.Sim.Instr.Inst.wf_ok hw).1 (a.val, a.ty) (by
    simp only [Inst.opdTys, Call.opdTys, List.mem_append, List.mem_map]
    exact Or.inr ⟨a, ha, rfl⟩))

/-! ## The arm -/

open StartLinkStepMem in
/-- **`MemCase QIntr`** (the `memcpy`/`memmove`/`memset` arm, option (4)) from the fast path
(`accessFreeL_stmt`) and the source's read cells off `Z` (`ReadOffZ RdIntr`). -/
theorem memCase_intr (hAF : accessFreeL_stmt)
    (hz : StartLinkByteReadReach.ReadOffZ StartLinkIntrReach.RdIntr) : MemCase QIntr := by
  intro p m lm file f args o h hAc δ Z sf xU xL fr st fn b i hP _hIn hx hfn hb hi _hl4 hQ _hO hR
  letI : Who := Who.main
  obtain ⟨c, x, rfl, hcal, hx3⟩ := hQ
  have hp6 : Equiv.Fragment.InF6 p := Equiv.Fragment.InF5.inF6 (Equiv.Fragment.InF4.inF5 h.inF4)
  have hk : ArgvStrEq.strInstKind (.call c) = .mem := by
    rcases hx3 with rfl | rfl | rfl <;> simp [ArgvStrEq.strInstKind, hcal]
  obtain ⟨ii, fty, la0, la1, la2, la3, tk, rfl, hii, htk, harg, hvol⟩ :=
    ArgvStrEq.memIntrSite_F6 hp6 h.corr hfn hb hi hk
  have hat : ∀ a ∈ [la0, la1, la2, la3], a.attrs = {} := fun a ha => (harg a ha).1
  have hext : StartLinkWf.Ext m lm := ext_of_F4 h.inF4 h.corr h.link
  obtain ⟨hU, hL⟩ := accessFree_pair hAF h hP hR
  have hC := StartLinkByteReadReach.inSetting_of_hyp h hAc
  have hPU := StartLinkRel.placedU m f args o hC xU hP.1.1
  have hPL := StartLinkRel.placedL p m lm file o h.inF4 h.corr h.link xL hP.1.2
  have hnp := StartLinkRelCtlArms.topNP_env (StartLinkByteReadReach.topNPReachU h hAc) hP.1.1 hx
  have hm4 := UBFreeOracleIndepAReachInit.inF4L_of_setting hC
  have harg' : ∀ a ∈ [la0, la1, la2, la3], a.attrs = {} ∧ Equiv.Corr.opdL4 a.val = true ∧
      opdG (Cut.ofLink m lm).g a.val = true := fun a ha =>
    ⟨(harg a ha).1, (StartLinkIntrReach.call_opd hm4 hfn hb hi ha).1,
      opdG_callArg h.corr hfn hb hi ha⟩
  have hS1 : ∀ a ∈ [la0, la1, la2, la3], ∀ q l s1,
      (a.val.eval fr.env : M Val).run o xU.2 = .ret l (.ok (.ptr (.val q)), s1) →
      PNotDead xU.2.mem (.val q) := fun a ha q l s1 hr =>
    StartLinkIntrReach.callArg_notDead h hAc hP hx hfn hb hi ha hr
  have hZ : ∀ a ∈ [la0, la1, la2, la3], ∀ q l s1 w (nb : BitVec w) l2 s2,
      (a.val.eval fr.env : M Val).run o xU.2 = .ret l (.ok (.ptr (.val q)), s1) →
      (la2.val.eval fr.env : M Val).run o xU.2 = .ret l2 (.ok (.int w (.val nb)), s2) →
      ∀ j < nb.toNat, (q.blk, q.off.toNat + j) ∉ Z := fun a ha q l s1 w nb l2 s2 hr hr2 j hj =>
    hz p m lm file f args o h hAc δ Z sf xU xL hP hR q nb.toNat
      ⟨fr, st, fn, b, _, ii, a, la2, w, nb, l, s1, l2, s2, hx, hfn, hb, hi, rfl, hii, ha, hr, rfl,
        hr2, rfl⟩ j hj
  obtain ⟨xUc, sU⟩ := xU
  obtain ⟨xLc, sL⟩ := xL
  obtain ⟨hst, hcfg⟩ := hR
  change xUc = _ at hx
  subst hx
  cases xLc with
  | exec frL stL =>
    obtain ⟨rfl, hstk⟩ := hcfg
    refine StartLinkRelCtlArms.stepSim_of_RRAt (I := SInv.top) (Z := Z) hstk ?_
    rw [fnStep_intr hfn hb hi hat htk, fnStep_intr (fr := renFnFrame _ fr) (hext.f _ _ hfn) hb hi hat htk]
    refine StartLinkGenericArm.RRAt.map (Rv := fun v v' => v' = renVal (Cut.ofLink m lm).ren v)
      ?_ fun v v' hv => ?_
    · refine StartLinkLoadBody.RRAt.bind_keep
        (StartLinkCallArgsRen.rrAt_evalCallArgs rfl hnp _ harg' Z sU sL hst trivial)
        (fun l a t hr => (ArgvStrEq.sk_evalCallArgs (sb := 0) (o := o) {} (ps := [])
          (fun _ => rfl) _ harg none).2.post hr)
        (fun l a t hr => (ArgvStrEq.sk_evalCallArgs (sb := 0) (o := o) {} (ps := [])
          (fun _ => rfl) _ harg none).2.post hr) fun vs vs' l hvs hrun => ?_
      obtain ⟨rfl, hvnp⟩ := hvs
      have hB := run_evalCallArgs_back _ harg hrun
      have hK := ArgvStrEq.run_evalCallArgs_keep {} _ harg none hrun
      obtain ⟨w0, w1, w2, w3, rfl, h0, h1, h2, h3⟩ : ∃ w0 w1 w2 w3, vs = [w0, w1, w2, w3] ∧
          ArgRunB o sU fr.env la0 w0 ∧ ArgRunB o sU fr.env la1 w1 ∧
          ArgRunB o sU fr.env la2 w2 ∧ ArgvStrEq.ArgRun o sU fr.env la3 w3 := by
        rcases hB with _ | ⟨h0, _ | ⟨h1, _ | ⟨h2, _ | ⟨_, _ | _⟩⟩⟩⟩
        rcases hK with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨h3, _ | _⟩⟩⟩⟩
        exact ⟨_, _, _, _, rfl, h0, h1, h2, h3⟩
      have e3 := ArgvStrEq.argRun_falseLit hvol h3
      subst e3
      simp only [List.map_cons, List.map_nil, renVal_int]
      refine RRAt.bind (Rv := fun v v' => v = .unit ∧ v' = .unit)
        (StartLinkIntrExecRen.intrExecRen _ _ _ _ _ _ ii fty w0 w1 w2 Z sU sL hii hst hU hL hPU hPL
          (hvnp w0 (by simp)) (hvnp w1 (by simp)) ?_ ?_ ?_) fun v v' Z' t t' hv hs _ => ?_
      · intro q hq
        obtain ⟨v0, l0, s0, hr0, hb0⟩ := h0
        rw [hb0.1 q hq] at hr0
        exact hS1 la0 (by simp) q l0 s0 hr0
      · intro _ q hq
        obtain ⟨v1, l1, s1, hr1, hb1⟩ := h1
        rw [hb1.1 q hq] at hr1
        exact hS1 la1 (by simp) q l1 s1 hr1
      · intro _ q w nb hq hn j hj
        obtain ⟨v1, l1, s1, hr1, hb1⟩ := h1
        obtain ⟨v2, l2, s2, hr2, hb2⟩ := h2
        rw [hb1.1 q hq] at hr1
        rw [hb2.2 w _ hn] at hr2
        exact hZ la1 (by simp) q l1 s1 w nb l2 s2 hr1 hr2 j hj
      · obtain ⟨rfl, rfl⟩ := hv
        rw [UBFreeOracleIndepB.R.callResult_plain .unit rfl rfl rfl hat,
          UBFreeOracleIndepB.R.callResult_plain .unit rfl rfl rfl hat]
        have := StartLinkStepRetFn.rrAt_callResult_plain (oU := o)
          (oL := StartLinkStepMem.oL m lm file o) .unit hs
        simpa only [renVal_unit] using this
    · subst hv
      simp [StartLinkRelCtlArms.SR, renCallFrame, renFnFrame, Array.map_push]
  | call _ _ => exact hcfg.elim
  | ret _ _ => exact hcfg.elim

/-- **`MemCase QIntr`, closed**: `accessFreeL` and `offZ_rdIntr`
plugged in. No open input. -/
theorem memCase_intr_closed : StartLinkStepMem.MemCase StartLinkStepMem.QIntr :=
  memCase_intr StartLinkAFL.accessFreeL StartLinkReadOffZIntr.offZ_rdIntr

end Equiv.Whole.StartLinkStepMemIntr
