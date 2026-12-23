import Equiv.Whole.ArgvStrAvoidStore

/-!
# The L-side half of the `argv` lock: a call's arguments

The arguments of an F6 call evaluate off the `argv` blocks: `checkCallArgs`/`evalCallArgs` against
a callee side without attributes (`ps.getD i {} = {}`), at operands that are `OpdOff` (no
`@main`'s `argv` register: `argvUnusedD` of F6) and arguments without attributes (`callL5`), keep
the state and return values off `A` (`keeps_evalCallArgs_off`).

Port of `UBFreeOracleIndepAEnvAvoid.keeps_checkCallArgs_av`/`keeps_evalCallArgs_av` (and
`ANoFragIntr.keeps_checkArg_avoid`) from `VAvoid A` registers to `OpdOff`/`ValOff`. Both arms of
`callCase` (the intrinsic arm, `ArgvStrAvoidCallIntr`, and the callee arm, `ArgvStrAvoidCallStep`)
read it.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Whole.UBFreeOracleIndepAOps Equiv.Whole.UBFreeOracleIndepAMem FVM.SemM

/-- A run that keeps the state (`Keeps … True`) and whose values satisfy `R` (`Rets`). -/
theorem Keeps.of_rets {a : Addrs} {mm : Mem} {α : Type} {R : α → Prop} {x : M α}
    (hk : Keeps a mm (fun _ => True) x) (hr : Rets R x) : Keeps a mm R x :=
  fun o s l r s₁ ha hm hx =>
    let ⟨h1, h2, _⟩ := hk o s l r s₁ ha hm hx
    ⟨h1, h2, fun v hv => by subst hv; exact hr o s l v s₁ hx⟩

section
variable [Who] {sb : BlockId} {a : Addrs} {mm : Mem}

/-- `applyPoison {}` keeps the state and `ValOff`. -/
theorem keeps_applyPoison_off {v : Val} (hv : ValOff (argvBlks sb) v) :
    Keeps a mm (ValOff (argvBlks sb)) (ValMd.applyPoison {} v : M Val) :=
  (Keeps.of_rets (Keeps.ofFixes (Equiv.Ops.AddrsKeep.akeeps_mdApplyPoison {} v)
    (mfix_applyPoison v)) (rets_applyPoison_off (argvBlks sb) v)).mono fun _ h => h hv

/-- `checkArg` without attributes keeps the state and `ValOff`. -/
theorem keeps_checkArg_off (what : String) {v : Val} (hv : ValOff (argvBlks sb) v) :
    Keeps a mm (fun x => ∃ w, x = ArgPre.val w ∧ ValOff (argvBlks sb) w)
      (checkArg what [{}, {}] v : M ArgPre) := by
  have e : (checkAttrsAll what [{}, {}] {} v true : M Val) = (do
      let v1 ← ValMd.applyPoison {} v
      let v2 ← ValMd.applyPoison {} v1
      ValMd.applyPoison {} v2) := by
    unfold checkAttrsAll
    simp [show ({} : ParamAttrs).unchecked = none from rfl, checkDeref,
      show ({} : ParamAttrs).derefBytes = 0 from rfl]
  unfold checkArg
  rw [e]
  refine Keeps.bind' (Keeps.bind' (keeps_applyPoison_off hv) fun v1 h1 =>
    Keeps.bind' (keeps_applyPoison_off h1) fun v2 h2 => keeps_applyPoison_off h2) fun w hw => ?_
  unfold checkAbi
  simp only [List.any_cons, List.any_nil]
  rw [argPre_eq_val (by decide)]
  exact Keeps.pure' ⟨w, rfl, hw⟩

/-- **The check pass of a call's arguments** against a callee side without attributes, at
`OpdOff` operands without attributes: plain values off `A`. -/
theorem keeps_checkCallArgs_off (h1 : 1 ≤ sb) (ha : StrAddrs sb a) {ρ : Env}
    {ps : List ParamAttrs} (hps : ∀ i, ps.getD i {} = {}) :
    ∀ (i : Nat) (args : List Arg), (∀ x ∈ args, OpdOff sb ρ x.val ∧ x.attrs = {}) →
      Keeps a mm (fun pre => ∃ vs : List Val, pre = vs.map ArgPre.val ∧
          ∀ v ∈ vs, ValOff (argvBlks sb) v)
        (checkCallArgs ρ ps i args : M (List ArgPre))
  | _, [], _ => by unfold checkCallArgs; exact Keeps.pure' ⟨[], rfl, by simp⟩
  | i, ⟨t, o, at'⟩ :: as, h => by
    obtain ⟨ho, hat⟩ := h _ List.mem_cons_self
    simp only at ho hat; subst hat
    unfold checkCallArgs
    rw [hps i]
    refine Keeps.bind' (keeps_opdEval_off h1 ha ho) fun v hv => ?_
    refine Keeps.bind' (keeps_checkArg_off _ hv) fun x hx => ?_
    refine Keeps.bind' (keeps_checkCallArgs_off h1 ha hps (i + 1) as fun y hy =>
      h y (List.mem_cons_of_mem _ hy)) fun xs hxs => ?_
    obtain ⟨w, rfl, hw⟩ := hx
    obtain ⟨ws, rfl, hws⟩ := hxs
    exact Keeps.pure' ⟨w :: ws, rfl, fun u hu => by
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hw
      · exact hws u hu⟩

/-- **`evalCallArgs` of a call without copies**, at any pending refusal: values off `A`. -/
theorem keeps_evalCallArgs_off (cfg : SemCfg) (h1 : 1 ≤ sb) (ha : StrAddrs sb a) {ρ : Env}
    {ps : List ParamAttrs} (hps : ∀ i, ps.getD i {} = {}) (args : List Arg)
    (h : ∀ x ∈ args, OpdOff sb ρ x.val ∧ x.attrs = {}) (pend : Option String) :
    Keeps a mm (fun vs => ∀ v ∈ vs, ValOff (argvBlks sb) v)
      (evalCallArgs cfg 0 ρ ps 0 args pend : M (List Val)) := by
  unfold evalCallArgs
  refine Keeps.bind' (keeps_checkCallArgs_off h1 ha hps 0 args h) fun pre hpre => ?_
  obtain ⟨vs, rfl, hvs⟩ := hpre
  rw [Equiv.Sim.L.checkStoreBacks_vals, pure_bind]
  refine Keeps.bind' (Keeps.ofFixes (Equiv.Ops.AddrsKeep.akeeps_raiseRefused _ _)
    (mkeeps_raiseRefused _ _)) fun _ _ => ?_
  rw [chargeCopies_zero, pure_bind, Equiv.Sim.L.makeCopies_vals]
  exact Keeps.pure' hvs

/-- A refused call: the arguments' check pass, then `unsupported` (no value). -/
theorem keeps_refusedTail_off (h1 : 1 ≤ sb) (ha : StrAddrs sb a) {ρ : Env}
    {β : Type} {P : β → Prop} {ps : List ParamAttrs} (hps : ∀ i, ps.getD i {} = {})
    (args : List Arg) (h : ∀ x ∈ args, OpdOff sb ρ x.val ∧ x.attrs = {}) (why : String) :
    Keeps a mm P (do
      let pre ← checkCallArgs ρ ps 0 args
      checkStoreBacks pre
      unsupported why : M β) := by
  refine Keeps.bind' (keeps_checkCallArgs_off h1 ha hps 0 args h) fun pre hpre => ?_
  obtain ⟨vs, rfl, _⟩ := hpre
  rw [Equiv.Sim.L.checkStoreBacks_vals, pure_bind]
  exact Keeps.throw' _

end

end Equiv.Whole.ArgvStrEq
