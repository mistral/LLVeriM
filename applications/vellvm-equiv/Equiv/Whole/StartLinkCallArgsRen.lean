import Equiv.Whole.StartLinkRelCtlArms
import Equiv.Whole.UBFreeOracleIndepABeginCall
import Equiv.Sim.LCfg

/-!
# A call's arguments under the renaming (option (4))

`rrAt_evalCallArgs`: at a call site whose arguments have no attributes and are F4 operands
(`opdL4`, globals below `c.g`), in an environment and its renaming whose registers hold no
`.noprov` pointer at the top, `evalCallArgs {} 0 ρ [] 0 args none` is related on both sides: the
linked values are the unlinked ones renamed, and none is a `.noprov` pointer.

Route: `evalCallArgs` reduces to `checkCallArgs` (`checkStoreBacks_vals`, `raiseRefused_vals`,
`chargeCopies_zero`, `makeCopies_vals`, as `ArgvStrEq.run_evalCallArgs_keep`). Per argument:
`rr_opdEval_np`, then `checkArg` at `[{}, {}]` is three `ValMd.applyPoison {}`
(`checkAttrsAll_empty_pend`), each related by `RRAt.of_run` with `run_applyPoison_empty` and
`polP_ren` (and keeping `TopNP`: `polP` leaves a pointer or makes it `.poison`), then `checkAbi`
is `pure (.val _)` (no ABI action, `argPre_eq_val`).

No new premise, no `sorry`; `#print axioms` is the standard three.
-/

open LLVM2Lean LLVM2Lean.IR FVM Equiv.Whole.StartLinkRen Equiv.Whole.StartLinkRel

namespace Equiv.Whole.StartLinkCallArgsRen
open Equiv.Whole.StartLinkRelCtlStep (TopNP rr_opdEval_np)
open Equiv.Whole.StartLinkRelCtlArms (RRAt.of_run polP_ren)
open Equiv.Whole.StartLinkPrologue (leafP polP run_applyPoison_empty)
set_option autoImplicit false

/-- `polP` keeps "no `.noprov` pointer at the top". -/
theorem topNP_polP (mem : Mem) (v : Val) (hv : TopNP v) : TopNP (polP mem v) := by
  cases v with
  | ptr p =>
    intro a r s st h
    simp only [polP, leafP] at h
    split at h
    · exact hv a r s st h
    · cases h
  | vec vs => intro a r s st h; simp [polP] at h
  | _ => simpa [polP, leafP] using hv

section
variable [Who] {I : SInv} {c : Cut} {k : Off} {δ : Nat} {startFn : FnId} {oU oL : Orc}

/-- **`ValMd.applyPoison {}` under the renaming**, keeping `TopNP`. -/
theorem rr_applyPoison (v : Val) (hv : TopNP v) :
    RR I c k δ startFn oU oL (fun a a' => a' = renVal c.ren a ∧ TopNP a)
      (({} : ValMd).applyPoison v : M Val) (({} : ValMd).applyPoison (renVal c.ren v)) :=
  fun _ sU sL hs hI => RRAt.of_run (run_applyPoison_empty sU v) (run_applyPoison_empty sL _)
    ⟨polP_ren hs.mem v, topNP_polP _ v hv⟩ hs hI

/-- **One argument's check at `[{}, {}]` under the renaming**: a value, renamed. -/
theorem rr_checkArg (what : String) (v : Val) (hv : TopNP v) :
    RR I c k δ startFn oU oL
      (fun x x' => ∃ w, x = .val w ∧ x' = .val (renVal c.ren w) ∧ TopNP w)
      (checkArg what [{}, {}] v : M ArgPre) (checkArg what [{}, {}] (renVal c.ren v)) := by
  unfold checkArg
  simp only [UBFreeOracleIndepABeginCall.checkAttrsAll_empty_pend, bind_assoc]
  refine RR.bind (rr_applyPoison v hv) fun a a' ha => ?_
  obtain ⟨rfl, ha⟩ := ha
  refine RR.bind (rr_applyPoison a ha) fun b b' hb => ?_
  obtain ⟨rfl, hb⟩ := hb
  refine RR.bind (rr_applyPoison b hb) fun w w' hw => ?_
  obtain ⟨rfl, hw⟩ := hw
  unfold checkAbi
  have h0 : ([{}, {}] : List ParamAttrs).any (·.abiAction) = false := rfl
  simp only [h0, Bool.false_eq_true, ↓reduceIte]
  rw [argPre_eq_val (by decide), argPre_eq_val (by decide)]
  exact RR.pure ⟨w, rfl, rfl, hw⟩

/-- **The check pass under the renaming**, from any position `i`. -/
theorem rr_checkCallArgs {ρU ρL : Env} (hρ : ρL = ρU.map (renVal c.ren))
    (hnp : ∀ (l : Nat) (v : Val), ρU[l]? = some v → TopNP v) :
    ∀ (i : Nat) (args : List Arg),
      (∀ a ∈ args, a.attrs = {} ∧ Equiv.Corr.opdL4 a.val = true ∧ opdG c.g a.val = true) →
      RR I c k δ startFn oU oL
        (fun pre pre' => ∃ vs : List Val, pre = vs.map .val ∧
          pre' = (vs.map (renVal c.ren)).map .val ∧ ∀ v ∈ vs, TopNP v)
        (checkCallArgs ρU [] i args : M (List ArgPre)) (checkCallArgs ρL [] i args)
  | _, [], _ => by
    unfold checkCallArgs
    exact RR.pure ⟨[], rfl, rfl, fun _ h => by cases h⟩
  | i, ⟨ty, a, at'⟩ :: as, h => by
    obtain ⟨hat, h4, hg⟩ := h _ List.mem_cons_self
    simp only at hat h4 hg; subst hat
    have hs : ∀ y ∈ as, y.attrs = {} ∧ Equiv.Corr.opdL4 y.val = true ∧ opdG c.g y.val = true :=
      fun y hy => h y (List.mem_cons_of_mem _ hy)
    unfold checkCallArgs
    rw [show ([] : List ParamAttrs).getD i {} = {} from rfl]
    refine RR.bind (rr_opdEval_np hρ hnp a h4 hg) fun v v' hv => ?_
    obtain ⟨rfl, hv⟩ := hv
    refine RR.bind (rr_checkArg _ v hv) fun x x' hx => ?_
    obtain ⟨w, rfl, rfl, hw⟩ := hx
    refine RR.bind (rr_checkCallArgs hρ hnp (i + 1) as hs) fun xs xs' hxs => ?_
    obtain ⟨ws, rfl, rfl, hws⟩ := hxs
    refine RR.pure ⟨w :: ws, rfl, rfl, ?_⟩
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact hw
    · exact hws u hu

/-- **A call's arguments under the renaming** (no attributes, F4 operands): the linked values are
the unlinked ones renamed, and none is a `.noprov` pointer. -/
theorem rrAt_evalCallArgs {ρU ρL : Env} (hρ : ρL = ρU.map (renVal c.ren))
    (hnp : ∀ (l : Nat) (v : Val), ρU[l]? = some v → TopNP v) (args : List Arg)
    (harg : ∀ a ∈ args, a.attrs = {} ∧ Equiv.Corr.opdL4 a.val = true ∧ opdG c.g a.val = true) :
    RR I c k δ startFn oU oL (fun vs vs' => vs' = vs.map (renVal c.ren) ∧ ∀ v ∈ vs, TopNP v)
      (evalCallArgs {} 0 ρU [] 0 args none : M (List Val)) (evalCallArgs {} 0 ρL [] 0 args none) := by
  unfold evalCallArgs
  refine RR.bind (rr_checkCallArgs hρ hnp 0 args harg) fun pre pre' hpre => ?_
  obtain ⟨vs, rfl, rfl, hvs⟩ := hpre
  simp only [Equiv.Sim.L.checkStoreBacks_vals, Equiv.Sim.L.raiseRefused_vals, chargeCopies_zero,
    Equiv.Sim.L.makeCopies_vals, pure_bind]
  exact RR.pure ⟨rfl, hvs⟩

end

end Equiv.Whole.StartLinkCallArgsRen
