import Equiv.Whole.StartLinkOptnoneArms
import Equiv.Whole.StartLinkOptnoneResumeUnwind

/-! # startlink: the arms `EnvExitArm` and `FnResumeArm`

The two arms of `allOptnone_step4_stmt` (`StartLinkOptnoneProof`) at exit processing and at a
return into a function frame, by the walk kit `StartLinkOptnoneArms` (`OptC`, `owalk`).

* `EnvExitArm`: a frame in exit processing steps by `exitStep`, which pops the latest exit handler
  (a `modify` of the handlers) and resolves its pointer by the code table (`Addrs.codeAt`), never
  by exposure: it commutes with `withOpt b` from every state (`optC_exitStep`).
* `FnResumeArm`: a return into a function frame steps by `fnResume` (`optC_fnResume`). On the
  `.ret` path the only pointer resolution is `callResult`'s `dereferenceable` check
  (`checkAttrsAll` → `checkDeref` → `resolveP`), taken at the returned value, which has no
  top-level stamp (`TopNS`): it is the head `retVal r` of the configuration's values, so `NoStamp`
  gives it. `rets_foldlM`/`rets_applyPoison` keep `TopNS` through the attribute fold. The `.unwind`
  path resolves no pointer (the leaves, `StartLinkOptnoneResumeUnwind`).
-/

open LLVM2Lean LLVM2Lean.IR FVM

namespace Equiv.Whole.StartLinkOptnone
set_option autoImplicit false

open Equiv.Whole.StateMapComm

/-! ## Leaves -/

@[semwalk] theorem optC_codeTy [Who] (m : Module) (c : Code) {b : Bool} :
    OptC b (codeTy m c : M FnTy) := by
  cases c <;> unfold codeTy <;> owalk

/-! ## `EnvExitArm` -/

/-- **Exit processing commutes with `withOpt b`**, from every state: it reads the exit handlers,
the code table and the active call stack, none of which is the flag. -/
theorem optC_exitStep [Who] (m : Module) (e : EnvFrame) (how : EnvExit) {b : Bool} :
    OptC b (exitStep m e how : M StepRes) := by
  unfold exitStep
  simp only [getAddrs, bind_assoc, pure_bind]
  owalk

/-- **(c4) arm exit processing**, proved: it needs no premise (`optC_exitStep`). -/
theorem envExitArm : EnvExitArm := by
  intro p m file f args o e st s b _ hx
  obtain ⟨how, he⟩ := Option.isSome_iff_exists.mp hx
  have h : (haveI : Who := Who.main; (envStep {} m e : M StepRes)) =
      (haveI : Who := Who.main; exitStep m e how) := by
    simp only [envStep, he]
  rw [h]
  haveI : Who := Who.main
  exact (optC_exitStep m e how).at o s

/-! ## `FnResumeArm` -/

/-- `List.foldlM` keeps an invariant `P` of its accumulator when each step does. -/
theorem rets_foldlM {α γ : Type} {P : γ → Prop} {f : γ → α → M γ}
    (hf : ∀ c a, P c → Rets P (f c a)) :
    ∀ (l : List α) (c : γ), P c → Rets P (l.foldlM f c)
  | [], c, hc => by simp only [List.foldlM]; exact Rets.pure hc
  | a :: l, c, hc => by
    simp only [List.foldlM]
    exact Rets.bind_of (hf c a hc) fun c' hc' => rets_foldlM hf l c' hc'

/-- **`checkDeref` at a value without a top-level stamp**: its only resolution is a pointer
without provenance's (`optC_resolveP`). -/
theorem optC_checkDeref [Who] (what : String) (deref orNull : Nat) {v : Val} (hv : TopNS v)
    (as : List ParamAttrs) (pend : Bool) {b : Bool} :
    OptC b (checkDeref what deref orNull v as pend : M Val) := by
  unfold checkDeref
  owalk
  all_goals exact optC_resolveP _ (by simp only [TopNS] at hv; simp [Val.noStamp, hv]) _ _

/-- **`checkAttrsAll` at a value without a top-level stamp**: the attribute and metadata checks keep
the value stamp-free (`rets_applyPoison`), so the final `checkDeref` commutes
(`optC_checkDeref`). -/
theorem optC_checkAttrsAll [Who] (what : String) (as : List ParamAttrs) (md : ValMd) {v : Val}
    (hv : TopNS v) (pend : Bool) {b : Bool} :
    OptC b (checkAttrsAll what as md v pend : M Val) := by
  unfold checkAttrsAll
  refine optC_bind (by owalk) fun _ => ?_
  refine optC_bind_of (by owalk)
    (rets_foldlM (P := TopNS) (fun c a hc => rets_applyPoison _ (topNS_prep _ _ hc)) as v hv)
    fun va hva => ?_
  refine optC_bind_of (optC_applyPoison _ _) (rets_applyPoison _ hva) fun vm hvm => ?_
  owalk
  all_goals exact optC_checkDeref _ _ _ hvm _ _

/-- A call-site attribute's exit action on an argument (`freeCopy`, `poisonArg`): heap requests
only. -/
@[semwalk] theorem optC_argAtExit [Who] (a : ParamAttrs) (u : Bool) (x : Val) {b : Bool} :
    OptC b (argAtExit a u x : M Unit) := by
  unfold argAtExit freeCopy poisonArg; owalk

/-- The exit actions of a call's arguments (`checkReturnedArgs`). -/
@[semwalk] theorem optC_checkReturnedArgs [Who] (t : Ty) (v : Val) {b : Bool} :
    ∀ (as : List Arg) (xs : List Val), OptC b (checkReturnedArgs t v as xs : M Unit)
  | [], _ => by unfold checkReturnedArgs; owalk
  | _ :: _, [] => by unfold checkReturnedArgs; owalk
  | _ :: as, _ :: xs => by
    unfold checkReturnedArgs
    exact optC_bind (optC_argAtExit _ _ _) fun _ => optC_checkReturnedArgs t v as xs

/-- **A call's result checks** at a value without a top-level stamp (`callResult`). -/
theorem optC_callResult [Who] (c : Call) (callee : ParamAttrs) (args : List Val) {v : Val}
    (hv : TopNS v) (late : CalleeLate) {b : Bool} :
    OptC b (callResult c callee args v late : M Val) := by
  unfold callResult
  owalk
  all_goals exact optC_checkAttrsAll _ _ _ hv _

/-- Releasing the `byval` copy charge (`releaseCopies`). -/
@[semwalk] theorem optC_releaseCopies [Who] (n : Nat) {b : Bool} :
    OptC b (releaseCopies n : M Unit) := by
  unfold releaseCopies; owalk

/-- Revealing a `tail` caller's frame (`hideFrame`, `hideByval`, `markNoModRef`). -/
@[semwalk] theorem optC_hideFrame [Who] (fn : Func) (ρ : Env) (h : Bool) {b : Bool} :
    OptC b (hideFrame fn ρ h : M Unit) := by
  unfold hideFrame hideByval markNoModRef; owalk

/-- A jump to a block: its phi operands are evaluated (the kit's `optC_evalList`). -/
theorem optC_takeJump [Who] {b : Bool}
    (fn : Func) (fr : FnFrame) (ρ : Env) (vs : List Val) (es : List Val) (l : Jump) :
    OptC b (takeJump fn fr ρ vs es l : M CallFrame) := by
  unfold takeJump Func.block?
  owalk

/-- **Returning into a function frame commutes with `withOpt b`** when the returned value has no
top-level stamp: the only pointer resolution is the call result's `dereferenceable` check
(`optC_callResult`); the unwind path resolves none (`StartLinkOptnoneResumeUnwind`). -/
theorem optC_fnResume [Who] {b : Bool} (m : Module) (fr : FnFrame) (r : Ret)
    (hr : ∀ v, r = .ret v → TopNS v) :
    OptC b (fnResume m fr r : M (CallFrame ⊕ Ret)) := by
  cases r with
  | ret v =>
    have hv := hr v rfl
    unfold fnResume
    dsimp only
    owalk
    all_goals first
      | exact optC_callResult _ _ _ hv _
      | exact optC_takeJump _ _ _ _ _ _
  | unwind e =>
    unfold fnResume
    dsimp only
    owalk
    all_goals exact optC_takeJump _ _ _ _ _ _

/-- **(c4) arm `fnResume`**, proved: the returned value of a reached `.ret` holds no stamp
(`NoStamp`'s `cfgVals` head), so `callResult`'s `dereferenceable` check resolves through
`optC_resolveP`. -/
theorem fnResumeArm : FnResumeArm := by
  intro p m file f args o r fr st s b hx
  exact (@optC_fnResume Who.main b m fr r fun v hv => by
    subst hv; exact topNS_of_noStamp (hx.2.2.2.2.1 v (List.mem_cons_self ..))).at o s

end Equiv.Whole.StartLinkOptnone
