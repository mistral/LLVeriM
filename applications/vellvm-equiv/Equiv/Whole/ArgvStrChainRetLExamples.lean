import Equiv.Whole.ArgvStrChainRetL
import Equiv.Whole.ExamplesRunF1

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

/-!
# argc-drop C, case 5: rule 6 for the L bridge

Kernel evaluation of LLVM2Lean's own run of callchain.ll (`ExamplesRunF1.callchainM`, from
`@main`'s call at the zero oracle).

* **Instance** `cc_ret_fn`: after 7 machine steps, `@g`'s result returns into `@f`, suspended at
  its `call`. The frame is `callSusp {} fr fr.site fr.callArgs false`, `CallF4`'s premises and
  `PlainVS` hold there, so `machineT_ret_fn` applies and gives the machine's step.
* **Mutation** `ccRetd_not_resumed`: the same module with `@g`'s parameter `returned`. At the same
  return `CallF4.fnParams` fails, and the machine's step is an error (`returned`: the result is not
  the argument), not a continuing `.inl` step.

Axioms: `propext`, `Classical.choice`, `Quot.sound` (`decide +kernel`, no `ofReduceBool`).
-/

namespace Equiv.Whole.ArgvStrEq.ChainRetExamples

open Equiv.Whole.ArgvStrEq.ChainRet
open Equiv.Sim.CallF4 (CallF4)
open Equiv.Sim.CallF3 (PlainVS)

/-- The zero oracle. -/
def o0 : Orc := ⟨fun _ => 0, fun _ => 0⟩

/-- LLVM2Lean's set-up of a function `f` with no arguments: `initModule`, then the call. -/
def setupOf (m : Module) (f : FnId) : M CallTarget := letI : Who := Who.main; do
  initModule m
  return { code := .fn f, args := [] }

/-- callchain.ll's LLVM2Lean module (`@g` = 0, `@f` = 1, `@main` = 2). -/
abbrev ccM : Module := Equiv.Whole.ExamplesRunF1.callchainM

section
variable [Who]

/-- An integer that is not poison passes the plain checks of a result. -/
theorem plainV_intv {n : Nat} (nb : BitVec n) : Equiv.Sim.InstrF2.PlainV (.int n (.val nb)) :=
  fun what _ => by
    unfold checkAttrsAll
    simp [ValMd.applyPoison, checkDeref, show ({} : ParamAttrs).unchecked = none from rfl,
      ValMd.applyLeaf]
    intro h; exact absurd rfl h

end

/-- An integer value that is not poison. -/
def intvB : Val → Bool
  | .int _ (.val _) => true
  | _ => false

theorem plainVS_of_intvB {o : Orc} {s : St} {w : Val} (h : intvB w = true) :
    haveI : Who := Who.main; PlainVS (o := o) s w := by
  letI : Who := Who.main
  match w, h with
  | .int _ (.val nb), _ => intro what pend; rw [plainV_intv nb what pend]; rfl

/-- The arguments are locals bound in `ρ` to `ws`, pairwise. -/
def argsLocB (ρ : Env) : List Arg → List Val → Bool
  | [], [] => true
  | a :: as, w :: ws => (match a.val with
      | .loc l => decide (ρ[l]? = some w)
      | _ => false) && argsLocB ρ as ws
  | _, _ => false

theorem evalsTo_of_argsLocB {o : Orc} {s : St} {ρ : Env} :
    ∀ {as : List Arg} {ws : List Val}, argsLocB ρ as ws = true →
      ∀ (j : Nat) (a : Arg) (w : Val), as[j]? = some a → ws[j]? = some w →
        haveI : Who := Who.main; Equiv.Sim.InstrF4Mem.EvalsTo ρ a.val o s w
  | [], [], _, j, a, w, ha, _ => by simp at ha
  | a0 :: as, w0 :: ws, h, j, a, w, ha, hw => by
    letI : Who := Who.main
    simp only [argsLocB, Bool.and_eq_true] at h
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hw
      subst ha hw
      split at h
      · rename_i l hl
        rw [hl]
        exact Equiv.Sim.InstrF4Mem.EvalsTo.of_pure (Opd.eval_loc (of_decide_eq_true h.1))
      · simp at h
    | succ j =>
      simp only [List.getElem?_cons_succ] at ha hw
      exact evalsTo_of_argsLocB h.2 j a w ha hw
  | [], _ :: _, h, _, _, _, _, _ => by simp [argsLocB] at h
  | _ :: _, [], h, _, _, _, _, _ => by simp [argsLocB] at h

/-- `CallF4`'s premises at a suspended call site, with local arguments and non-poison integers. -/
def callF4B (m : Module) (ρ : Env) (c : Call) (ws : List Val) : Bool :=
  match c.callee with
  | .defined g => match m.funcs[g]? with
    | some fn => decide (fn.ty = c.fty) && !c.fty.varargs && c.args.all (fun a => a.attrs == {}) &&
        decide (c.attrs = {}) && decide (c.retAttrs = {}) && decide (c.md = {}) && c.cc.isNone &&
        fn.paramAttrs.all (· == {}) && decide (fn.retAttrs = {}) && argsLocB ρ c.args ws &&
        ws.all intvB
    | none => false
  | _ => false

theorem argsLocB_len {ρ : Env} : ∀ {as : List Arg} {ws : List Val}, argsLocB ρ as ws = true →
    ws.length = as.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [argsLocB, Bool.and_eq_true] at h
    simp [argsLocB_len h.2]
  | [], _ :: _, h => by simp [argsLocB] at h
  | _ :: _, [], h => by simp [argsLocB] at h

theorem of_callF4B {o : Orc} {s : St} {m : Module} {ρ : Env} {c : Call} {ws : List Val}
    (h : callF4B m ρ c ws = true) :
    ∃ g fn, haveI : Who := Who.main; CallF4 (o := o) m ρ c g fn ws s := by
  unfold callF4B at h
  split at h
  · rename_i g hg
    split at h
    · rename_i fn hfn
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        Option.isNone_iff_eq_none] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hty, hva⟩, hat⟩, hattrs⟩, hra⟩, hmd⟩, hcc⟩, hfp⟩, hfr⟩, hloc⟩, hpl⟩ := h
      letI : Who := Who.main
      exact ⟨g, fn, ⟨hg, hfn, hty, hva, hat, hattrs, hra, hmd, hcc, hfp, hfr, argsLocB_len hloc,
        evalsTo_of_argsLocB hloc, fun w hw => plainVS_of_intvB (List.all_eq_true.1 hpl w hw)⟩⟩
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- After `n` machine steps from `@main`'s call, a non-poison integer result `w` returns into a
suspended function frame that is `callSusp {} fr fr.site fr.callArgs false` (a non-`tail` direct
call, no claims, no copies), its function exists, and `CallF4`'s premises hold at its call site. -/
def retFnB (m : Module) (n : Nat) : Bool :=
  match Exec.run {} m (setupOf m 2) o0 (fun _ _ _ => ()) n () with
  | (.outOfFuel _ (.ret (.ret w) (.fn fr :: _), _), _) =>
    intvB w && (match fr.k with | .inst => true | _ => false) && !fr.tail &&
      decide (fr.calleeRet = {}) && decide (fr.calleeLate = {}) &&
      decide (fr.copyCharge = fr.site.copyCharge {}) && (m.funcs[fr.fn]?).isSome &&
      callF4B m fr.env fr.site fr.callArgs
  | _ => false

theorem callSusp_self {fr : FnFrame} (hk : fr.k = .inst) (ht : fr.tail = false)
    (hr : fr.calleeRet = {}) (hl : fr.calleeLate = {}) (hc : fr.copyCharge = fr.site.copyCharge {}) :
    (haveI : Who := Who.main; callSusp {} fr fr.site fr.callArgs false) = fr := by
  cases fr; simp_all [callSusp]

theorem of_retFnB {m : Module} {n : Nat} (h : retFnB m n = true) :
    ∃ evs w fr st s caller,
      Exec.run {} m (setupOf m 2) o0 (fun _ _ _ => ()) n () =
        (.outOfFuel evs (.ret (.ret w) (.fn fr :: st), s), ()) ∧
      m.funcs[fr.fn]? = some caller ∧ intvB w = true ∧
      (haveI : Who := Who.main; callSusp {} fr fr.site fr.callArgs false) = fr ∧
      callF4B m fr.env fr.site fr.callArgs = true := by
  unfold retFnB at h
  split at h
  · rename_i evs w fr st s u hr
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, Option.isSome_iff_exists] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hw, hk⟩, ht⟩, hcr⟩, hcl⟩, hcc⟩, ⟨caller, hf⟩⟩, hC⟩ := h
    have hk' : fr.k = .inst := by
      revert hk; cases fr.k <;> simp
    exact ⟨evs, w, fr, st, s, caller, by cases u; exact hr, hf, hw, callSusp_self hk' ht hcr hcl hcc, hC⟩
  · cases h

theorem cc_retFnB : retFnB ccM 7 = true := by decide +kernel

/-- **Instance** (`machineT_ret_fn` on callchain.ll): after 7 machine steps, `@g`'s result 12
returns into `@f`, suspended at `%a = call i32 @g(i32 %x)`. The suspended frame is
`callSusp {} fr fr.site fr.callArgs false`, `CallF4`'s premises and `PlainVS` hold there, and
`machineT_ret_fn` gives the machine's next configuration: `@f` resumed after the call, with the
result bound, the state unchanged and no events. -/
theorem cc_ret_fn : ∃ evs w fr st s caller g fn,
    Exec.run {} ccM (setupOf ccM 2) o0 (fun _ _ _ => ()) 7 () =
      (.outOfFuel evs (.ret (.ret w) (.fn fr :: st), s), ()) ∧
    ccM.funcs[fr.fn]? = some caller ∧
    (haveI : Who := Who.main; CallF4 (o := o0) ccM fr.env fr.site g fn fr.callArgs s) ∧
    (haveI : Who := Who.main; PlainVS (o := o0) s w) ∧
    machineT {} ccM o0 (.ret (.ret w) (.fn fr :: st), s) =
      .ret [] (.inl (.exec (.fn (resumeFr fr w)) st, s)) := by
  obtain ⟨evs, w, fr, st, s, caller, hr, hf, hw, hfr, hC⟩ := of_retFnB cc_retFnB
  obtain ⟨g, fn, hC4⟩ := of_callF4B (o := o0) (s := s) hC
  have hpw := plainVS_of_intvB (o := o0) (s := s) hw
  have hM := machineT_ret_fn (st := st) hf hC4 hpw
  rw [hfr] at hM
  exact ⟨evs, w, fr, st, s, caller, g, fn, hr, hf, hC4, hpw, hM⟩

/-! ## Mutation: a `returned` parameter of the callee -/

/-- callchain.ll with `@g`'s parameter marked `returned`: `CallF4`'s `fnParams` fails, and `@g`'s
result 12 is not its argument 4. -/
def ccRetdM : Module :=
  { ccM with funcs := ccM.funcs.modify 0 (fun fn => { fn with paramAttrs := [{ returned := true }] }) }

/-- After `n` steps, a result returns into a function frame, the callee `@g` has a parameter
attribute (so `CallF4`'s `fnParams` fails), and the machine's resume step is an error. -/
def retdUbB (m : Module) (n : Nat) : Bool :=
  match Exec.run {} m (setupOf m 2) o0 (fun _ _ _ => ()) n () with
  | (.outOfFuel _ (.ret r (.fn fr :: st), s), _) =>
    (match fr.site.callee with
     | .defined g => (m.funcs[g]?.map (fun fn => fn.paramAttrs.all (· == {}))) == some false
     | _ => false) &&
    (match machineT {} m o0 (.ret r (.fn fr :: st), s) with
     | .ret _ (.inr (.error _, _)) => true
     | _ => false)
  | _ => false

theorem ccRetd_retdUbB : retdUbB ccRetdM 7 = true := by decide +kernel

/-- **Mutation** (`CallF4.fnParams` is load-bearing): in callchain.ll with `@g`'s parameter
`returned`, at the same resume after 7 steps, `CallF4`'s `fnParams` fails at the call site and the
machine's step is not a continuing one: the resume is UB ("the result is not the argument"). -/
theorem ccRetd_not_resumed : ∃ evs r fr st s g fn,
    Exec.run {} ccRetdM (setupOf ccRetdM 2) o0 (fun _ _ _ => ()) 7 () =
      (.outOfFuel evs (.ret r (.fn fr :: st), s), ()) ∧
    fr.site.callee = .defined g ∧ ccRetdM.funcs[g]? = some fn ∧ fn.paramAttrs.all (· == {}) = false ∧
    ∀ l x', machineT {} ccRetdM o0 (.ret r (.fn fr :: st), s) ≠ .ret l (.inl x') := by
  have h := ccRetd_retdUbB
  unfold retdUbB at h
  split at h
  · rename_i evs r fr st s u hr
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    split at h1
    · rename_i g hg
      cases hfn : ccRetdM.funcs[g]? with
      | none => rw [hfn] at h1; cases h1
      | some fn =>
        rw [hfn] at h1
        simp only [Option.map_some, beq_iff_eq, Option.some.injEq] at h1
        refine ⟨evs, r, fr, st, s, g, fn, by cases u; exact hr, hg, hfn, h1, fun l x' he => ?_⟩
        rw [he] at h2; cases h2
    · cases h1
  · cases h

end Equiv.Whole.ArgvStrEq.ChainRetExamples
