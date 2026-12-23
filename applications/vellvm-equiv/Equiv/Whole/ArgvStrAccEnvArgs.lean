import Equiv.Whole.ArgvStrAccEnv
import Equiv.Whole.ArgvStrBundles
import Equiv.Whole.UBFreeOracleIndepARootOffFnCall
import Equiv.Whole.CallStepF6
import Equiv.Whole.InF5Facts
import Equiv.Whole.WalkLibLocalsF6

/-!
# Trap (a) of F3.env: `beginCall` keeps the first argument

`callArgKeep : CallArgKeepStmt` (ArgvStrAccEnv): at a reached call of `free`
or `puts` whose `beginCall {}` returned the target `tgt`, `tgt`'s first argument `v` comes from the
call's first operand, whose raw value `w` at the same state is `FreeArgOk sb w` only if `v` is
(`EnvQ`). With `envArgs_callSite`, `strAccEnv_of_call_of` gives F3.env.

| step of `beginCall` (`IR/Sem/Step.lean:883`) at `call @free/@puts(a, …)` | F6 | why |
|---|---|---|
| `Callee.resolve`, `codeTy`, `Code.paramAttrs`/`retAttrs` | `.external d`, a declaration | module lookups |
| the ABI and argument refusals | the declaration's attributes are `{}` (`declAttrsNil_F6A`), the call site's and its arguments' too (`callSite_F6A`, `CorrP`'s `CallRel` with `callOkD5`) | `none` (`abiMismatchArgs_plain'`, `argsRefusal_plain'`) |
| `Call.targetRefusal?`, a mismatched type | either | the refused tail ends in `unsupported` (`refused_noRet`) |
| `checkCallArgs` | `a.attrs = {}`, the callee side `{}` | `Opd.eval` at the state `beginCall` starts from, then `checkArg` at `[{}, {}]`: `applyPoison {}` three times, which returns the pointer or poison (`rets_applyPoisonQ`); `argPre` a plain value |
| `checkStoreBacks`, `raiseRefused`, `chargeCopies`, `makeCopies` | plain values, `copyCharge = 0` | `makeCopies` returns the checked values |

The first operand's evaluation is the first step `beginCall` runs past the lookups, which read no
state, so its run is at `s0` itself (`run_checkCallArgsQ` splits the run with `run_bind_ok_inv`).
No mappedness is needed: an unmapped pointer becomes poison, which is in `AccOffP`. A value that is
not a pointer is never `EnvQ`, so `applyPoison`'s other arms are vacuous.

Rule 6 is in `ArgvStrAccEnvArgsExamples`. Standard axioms only; no `sorry`.
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM
set_option autoImplicit false
namespace Equiv.Whole.ArgvStrEq
open Equiv.Whole.UBFreeOracleIndepB (DeclAttrsNilL)

/-- F3.env's conclusion on one value: `FreeArgOk` (`AccOffP`, null, or `noprov` at `0`). -/
abbrev EnvQ (sb : BlockId) (v : Val) : Prop := FreeArgOk sb v

theorem envQ_poison (sb : BlockId) : EnvQ sb (.ptr .poison) := .inl (.inr rfl)

theorem envQ_ptr {sb : BlockId} {v : Val} (h : EnvQ sb v) : ∃ p, v = .ptr p := by
  rcases h with (⟨r, rfl, -⟩ | rfl) | rfl | ⟨r, s, st, rfl⟩ <;> exact ⟨_, rfl⟩

section
/-! The proofs below use only two facts of `EnvQ sb`: poison satisfies it, and it implies a pointer.
They are stated for any such `Q`, so a weaker F3.env conclusion (e.g. with a `.noprov 0` disjunct)
instantiates them unchanged. -/
variable [Who] {Q : Val → Prop} (hQp : Q (.ptr .poison)) (hQptr : ∀ v, Q v → ∃ p, v = .ptr p)
include hQp hQptr

theorem rets_applyPoisonQ (v : Val) :
    Rets (fun w => Q v → Q w) (ValMd.applyPoison {} v : M Val) := by
  cases v with
  | ptr p =>
    simp only [ValMd.applyPoison]
    rw [Equiv.Whole.UBFreeOracleIndepB.applyLeaf_empty_ptr]
    intro o s l a s' h hv
    rw [run_memRead] at h
    cases h
    split
    · exact hv
    · exact hQp
  | _ => exact fun _ _ _ _ _ _ hv => by obtain ⟨_, h⟩ := hQptr _ hv; cases h

theorem rets_checkArgQ (what : String) (v : Val) :
    Rets (fun x => ∃ w, x = ArgPre.val w ∧ (Q v → Q w))
      (checkArg what [{}, {}] v : M ArgPre) := by
  unfold checkArg
  rw [Equiv.Whole.UBFreeOracleIndepABeginCall.checkAttrsAll_empty_pend]
  refine Rets.bind_of (Q := fun w => Q v → Q w)
    (Rets.bind_of (rets_applyPoisonQ hQp hQptr v) fun v1 h1 =>
      Rets.bind_of (rets_applyPoisonQ hQp hQptr v1) fun v2 h2 => fun o s l c s' h hv =>
        rets_applyPoisonQ hQp hQptr v2 o s l c s' h (h2 (h1 hv))) fun w hw => ?_
  unfold checkAbi
  have h0 : ([{}, {}] : List ParamAttrs).any (·.abiAction) = false := rfl
  simp only [h0, Bool.false_eq_true, ↓reduceIte]
  rw [argPre_eq_val (by decide)]
  exact Rets.pure ⟨w, rfl, hw⟩

omit [Who] hQp hQptr in
/-- The first operand's value at `(o, s)`, and its tie to the first value `vs` heads. -/
def HeadFrom (Q : Val → Prop) (o : Orc) (s : St) (ρ : Env) (args : List Arg) (vs : List Val) : Prop :=
  ∀ v, vs.head? = some v → ∃ a w, args.head? = some a ∧
    (∃ l s', (Opd.eval ρ a.val : M Val).run o s = .ret l (.ok w, s')) ∧ (Q w → Q v)

/-- **The check pass of plain arguments, run from `s`**: plain values, the first tied to the first
operand's value at `s`. -/
theorem run_checkCallArgsQ {ρ : Env} {ps : List ParamAttrs} (hps : ∀ i, ps.getD i {} = {})
    (o : Orc) (s : St) :
    ∀ (i : Nat) (args : List Arg), (∀ x ∈ args, x.attrs = {}) → ∀ l pre s',
      (checkCallArgs ρ ps i args : M (List ArgPre)).run o s = .ret l (.ok pre, s') →
      ∃ vs : List Val, pre = vs.map ArgPre.val ∧ HeadFrom Q o s ρ args vs
  | _, [], _, l, pre, s', h => by
    unfold checkCallArgs at h
    rw [run_pure] at h; cases h
    exact ⟨[], rfl, fun _ hv => by cases hv⟩
  | i, ⟨t, op, at'⟩ :: as, h, l, pre, s', hr => by
    have hat : at' = {} := h _ List.mem_cons_self
    subst hat
    unfold checkCallArgs at hr
    rw [hps i] at hr
    obtain ⟨l1, w, s1, l2, h1, h2⟩ := run_bind_ok_inv hr
    obtain ⟨l3, x, s3, l4, h3, h4⟩ := run_bind_ok_inv h2
    obtain ⟨l5, xs, s5, l6, h5, h6⟩ := run_bind_ok_inv h4
    rw [run_pure] at h6; cases h6
    obtain ⟨v, rfl, hv⟩ := rets_checkArgQ hQp hQptr _ w o s1 l3 x s3 h3
    obtain ⟨vs, rfl, -⟩ := run_checkCallArgsQ hps o s3 (i + 1) as
      (fun y hy => h y (List.mem_cons_of_mem _ hy)) l5 xs _ h5
    refine ⟨v :: vs, rfl, fun u hu => ?_⟩
    cases hu
    exact ⟨_, w, rfl, ⟨l1, s1, h1⟩, hv⟩

/-- **`evalCallArgs` of plain arguments without copies, run from `s`.** -/
theorem run_evalCallArgsQ (cfg : SemCfg) {ρ : Env} {ps : List ParamAttrs}
    (hps : ∀ i, ps.getD i {} = {}) (args : List Arg) (h : ∀ x ∈ args, x.attrs = {})
    (pend : Option String) (o : Orc) (s : St) (l : List Event) (vs : List Val) (s' : St)
    (hr : (evalCallArgs cfg 0 ρ ps 0 args pend : M (List Val)).run o s = .ret l (.ok vs, s')) :
    HeadFrom Q o s ρ args vs := by
  unfold evalCallArgs at hr
  obtain ⟨l1, pre, s1, l2, h1, h2⟩ := run_bind_ok_inv hr
  obtain ⟨ws, rfl, hws⟩ := run_checkCallArgsQ hQp hQptr hps o s 0 args h l1 pre s1 h1
  rw [Equiv.Sim.L.checkStoreBacks_vals, pure_bind] at h2
  obtain ⟨l3, u, s3, l4, h3, h4⟩ := run_bind_ok_inv h2
  rw [chargeCopies_zero, pure_bind, Equiv.Sim.L.makeCopies_vals, run_pure] at h4
  cases h4
  exact hws

omit [Who] hQp hQptr in
theorem getD_nil_ofQ {ps : List ParamAttrs} (h : ∀ x ∈ ps, x = {}) (i : Nat) : ps.getD i {} = {} := by
  simp only [List.getD_eq_getElem?_getD]
  cases hi : ps[i]? with
  | none => rfl
  | some a => exact h a (List.mem_of_getElem? hi)

omit hQp hQptr in
/-- A refused target never returns. -/
theorem refused_noRet {β : Type} {ρ : Env} {ps : List ParamAttrs} (args : List Arg) (why : String)
    (o : Orc) (s : St) (l : List Event) (b : β) (s' : St)
    (hr : (do
      let pre ← checkCallArgs ρ ps 0 args
      checkStoreBacks pre
      unsupported why : M β).run o s = .ret l (.ok b, s')) : False := by
  obtain ⟨_, _, _, _, -, h2⟩ := run_bind_ok_inv hr
  obtain ⟨_, _, _, _, -, h4⟩ := run_bind_ok_inv h2
  exact Rets.throw (P := fun _ => False) _ _ _ _ _ _ h4

/-- **`beginCall` of a declared callee at plain attributes, run from `s`**: the first argument of
the target is tied to the first operand's value at `s`. -/
theorem run_beginCallQ (cfg : SemCfg) (m : Module) (hdecl : DeclAttrsNilL m) (fn : Func) (ρ : Env)
    (c : Call) (d : DeclId) (hcal : c.callee = .external d) (hsa : c.attrs = {})
    (hsr : c.retAttrs = {}) (harg : ∀ a ∈ c.args, a.attrs = {}) (o : Orc) (s : St)
    (l : List Event) (tgt : CallTarget) (s' : St)
    (hr : (beginCall cfg m fn ρ c : M (CallTarget ⊕ Val)).run o s = .ret l (.ok (.inl tgt), s')) :
    HeadFrom Q o s ρ c.args tgt.args := by
  obtain ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ := c
  simp only at hsa hsr harg hcal
  subst hsa hsr hcal
  have hat : args.all (fun a => a.attrs == {}) = true := by
    simp only [List.all_eq_true, beq_iff_eq]; exact harg
  have hsite : (args.map (·.attrs)).all (· == {}) = true := by simpa [List.all_map] using hat
  have hch : Call.copyCharge ⟨.external d, fty, args, {}, {}, tk, md, cc⟩ cfg = 0 :=
    UBFreeOracleIndepAStack.copyCharge_zero cfg harg
  simp only [beginCall, Callee.resolve, pure_bind] at hr
  cases hg : m.decls[d]? with
  | none =>
    simp only [codeTy, Module.decl?, hg, throwIllFormed, bind_assoc] at hr
    obtain ⟨_, _, _, _, h1, -⟩ := run_bind_ok_inv hr
    exact (Rets.throw (P := fun _ => False) _ _ _ _ _ _ h1).elim
  | some dc =>
    obtain ⟨hpa, hgr⟩ := hdecl dc (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hg))
    simp only [codeTy, Code.paramAttrs, Code.retAttrs, Module.decl?, hg, pure_bind] at hr
    split at hr
    · simp only [pure_bind, hg, hgr] at hr
      have hps0 : ∀ x ∈ dc.paramAttrs.map ParamAttrs.valueChecks, x = {} := by
        intro x hx
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
        rw [hpa a ha]; rfl
      have hps' := getD_nil_ofQ hps0
      have hpsV : ∀ i, (if dc.ty.varargs = true then
          varargSources dc.ty.params.length (dc.paramAttrs.map ParamAttrs.valueChecks) args
          else dc.paramAttrs.map ParamAttrs.valueChecks).getD i {} = {} := by
        split
        · refine getD_nil_ofQ fun x hx => ?_
          simp only [varargSources, List.mem_append, List.mem_replicate, List.mem_map] at hx
          rcases hx with (hx | ⟨_, rfl⟩) | ⟨a, ha, rfl⟩
          · exact hps0 x (List.mem_map.mpr hx)
          · rfl
          · rw [harg a (List.mem_of_mem_drop ha)]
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
      simp only [hrd, hmis, href, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        Option.orElse_none, hch] at hr
      split at hr
      · exact (refused_noRet args _ o s l _ s' hr).elim
      · obtain ⟨l1, vs, s1, l2, h1, h2⟩ := run_bind_ok_inv hr
        obtain ⟨_, _, _, _, h3, h4⟩ := run_bind_ok_inv h2
        rw [run_pure] at h4
        cases h4
        exact run_evalCallArgsQ hQp hQptr cfg hpsV args harg _ o s l1 vs s1 h1
    · simp only [pure_bind] at hr
      exact (refused_noRet args _ o s l _ s' hr).elim

end

/-! ## Static facts of a related F6 module -/

/-- The declarations of a related F6 module have no parameter or return attributes. -/
theorem declAttrsNil_F6A {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) : DeclAttrsNilL m := by
  have hdo := Equiv.Whole.WalkLibLocalsF6.declOkD_of_inF6 hp
  obtain ⟨ws, hC⟩ := hc.1
  intro dc hm
  obtain ⟨vd, hvd, hr⟩ := Equiv.Sim.HeapEnvF4.forall2_mem_right hC.decls hm
  have hok := List.all_eq_true.1 hdo vd (List.mem_filter.1 hvd).1
  refine ⟨Equiv.Sim.HeapDeclF4.paramAttrs_empty hr hok, ?_⟩
  have hnil : vd.dc_param_attrs.1 = [] := by
    simp only [Equiv.Corr.declOkD, Bool.and_eq_true, List.isEmpty_iff] at hok
    exact hok.1.1.1.1.2
  have h2 := hr.2.1
  rw [hnil] at h2
  exact Equiv.Corr.PAttrRel.nil_eq h2

/-- **A call of a related F6 module** has no function or return attributes, and its arguments
none. -/
theorem callSite_F6A {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) {g : FnId} {fn : Func} (hg : m.funcs[g]? = some fn) {l : Nat}
    {b : Block} (hb : fn.blocks[l]? = some b) {pc : Nat} {c : Call}
    (hi : b.insts[pc]? = some (.call c)) :
    c.attrs = {} ∧ c.retAttrs = {} ∧ ∀ a ∈ c.args, a.attrs = {} := by
  obtain ⟨⟨ws, hCW⟩, -⟩ := hc
  obtain ⟨d, w, hd, -, hR, -⟩ := Equiv.Whole.Scope.of_corrWith hCW hg
  obtain ⟨bid, vb, -, hf, hB⟩ := hR.blocks l b hb
  obtain ⟨sc0, -, -, -, hCode, -, -⟩ := hB
  obtain ⟨id, ins, md, sc', hcode, hI, -⟩ :=
    Equiv.Whole.UBFreeOracleIndepARootOffFnCallSlot.codeRel_at hCode hi
  cases hI with
  | op h => nomatch h
  | @call _ dt fe args anns obs _ _ hC =>
  obtain ⟨s, hfe, -, -, -, hA, -, -, -, hfaR, hrs, -, -, -⟩ := hC
  subst hfe
  have hvb : vb ∈ d.df_instrs.blks := List.mem_of_find?_eq_some hf
  have hdm : d ∈ (Equiv.Corr.lower p).m_definitions := List.mem_of_getElem? hd
  have hci := List.mem_of_getElem? hcode
  have hparts := Equiv.Whole.InF5Facts.callOkD5_parts
    (Equiv.Whole.CallStepF6.callOkD5_of_inF6 hp hdm hvb hci ⟨_, _, _, _, rfl⟩)
  have hann' := Equiv.Sim.CallF3.anns_tail_of_D3 anns hparts.annsOk
  have hpa0 : args.all (fun p => p.2.isEmpty) = true := by
    refine Equiv.Sim.CallF4.args_immarg_nil hA ?_
    have hFa := hparts.argsOk
    rw [List.all_eq_true] at hFa ⊢
    intro p hp'
    have := hFa p hp'
    simp only [Bool.and_eq_true] at this
    exact this.2
  obtain ⟨-, hat, -⟩ := Equiv.Sim.Call.ArgsRel.attrs hA hpa0
  rw [Equiv.Sim.Call.ann_fun_attributes_tail anns hann'] at hfaR
  rw [Equiv.Sim.Call.ann_ret_attributes_tail anns hann'] at hrs
  refine ⟨Equiv.Corr.FnAttrRel.nil_call_eq hfaR, hrs.nil_eq.1, fun a ha => ?_⟩
  have := List.all_eq_true.1 hat a ha
  simpa using this

/-! ## The theorem -/

open Equiv.Whole (ReachL)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.F6 (oracleOf6)

/-- **Trap (a) at one call**, for any oracle and state and any `Q` that poison satisfies and that
implies a pointer (`EnvQ sb` is one): in a related F6 module, a call of a
declaration whose `beginCall {}` returned `tgt` ties `tgt`'s first argument to the first operand's
raw value at the same state. `callArgKeep` is this at a reached call; rule 6 uses it at the stand-in
oracles of `ArgvStrAccEnvArgsExamples`. -/
theorem callArgKeepQ_of {Q : Val → Prop} (hQp : Q (.ptr .poison))
    (hQptr : ∀ v, Q v → ∃ p, v = .ptr p) {p : Equiv.Fragment.Prog} {m : Module}
    (hp : Equiv.Fragment.InF6 p) (hc : Equiv.Corr.CorrP p m) (o : Orc) (s0 : St) (fr0 : FnFrame) (c : Call)
    (d : DeclId) (fnc : Func) (tgt : CallTarget) (hh : headInst m fr0 = some (.call c))
    (hcal : c.callee = .external d) (hfn : m.funcs[fr0.fn]? = some fnc)
    (hbc : BeginCallTo m fnc fr0.env c o s0 tgt) (v : Val) (hv : tgt.args.head? = some v) :
    ∃ a w, c.args.head? = some a ∧ OpdVal o s0 fr0.env a.val w ∧ (Q w → Q v) := by
  simp only [headInst] at hh
  rw [hfn] at hh
  simp only [Option.bind_eq_bind, Option.bind_some] at hh
  cases hb : fnc.blocks[fr0.blk]? with
  | none => rw [hb] at hh; cases hh
  | some b =>
    rw [hb] at hh
    obtain ⟨hsa, hsr, harg⟩ := callSite_F6A hp hc hfn hb hh
    obtain ⟨l', s', hr⟩ := hbc
    exact (letI : Who := Who.main;
      run_beginCallQ hQp hQptr {} m (declAttrsNil_F6A hp hc) fnc fr0.env c d hcal
        hsa hsr harg _ s0 l' tgt s' hr) v hv

/-- **Trap (a), `callArgKeep`**: at a reached call of `free` or `puts` whose `beginCall` returned
`tgt`, `tgt`'s first argument is tied to the first operand's raw value. -/
theorem callArgKeep : CallArgKeepStmt := by
  intro p m f fn l s1 hctx fr0 st s0 _ c d dc fnc tgt hh hcal _ _ hfn hbc v hv
  exact callArgKeepQ_of (envQ_poison _) (fun _ => envQ_ptr) hctx.1 hctx.2.1 _ s0 fr0 c d fnc tgt hh hcal hfn hbc v hv

end Equiv.Whole.ArgvStrEq
