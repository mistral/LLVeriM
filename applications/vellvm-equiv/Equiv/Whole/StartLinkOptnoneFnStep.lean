import Equiv.Whole.StartLinkOptnoneStepCall
import Equiv.Whole.StartLinkOptnoneStepProof
import Equiv.Whole.StartLinkNoStampFnStep

/-! # startlink: `FnStepArm`, and `allOptnone_step4_stmt` from the call path

`fnStep` commutes with `withOpt b` (`OptC b`, every oracle, every state) in an F4 module
(`InF4B`), for a frame whose registers hold no stamp (`NoStamp`'s first conjunct):

* **Operands.** An F4 operand (`opdL4`) evaluates to a value without a top-level stamp
  (`rets_opdEval_topNS`). A local comes from the stamp-free registers. An F4 constant is an integer,
  `null`, a global's address (`addrOf`, a `.val` pointer), a filled poison/zero value, or a vector or
  aggregate (`TopNS` reads only the top level).
* **Memory accesses.** F4's `load`/`store` (non-volatile, not atomic) resolve their pointer
  (`PPtr.resolveR`, the only reader of `allOptnone`) at such a value, so at a stamp-free pointer
  (`optC_resolveR_of`, the kit's `optC_resolveR`). This holds in `checkInstEffect` and in `Inst.exec`.
  F4 has no `cmpxchg`, `atomicrmw` or `fence` (`instL4`). Every other instruction's `Inst.exec` is
  premise-free (`optC_exec_other`, with the value leaves of `StartLinkOptnoneStepInst`).
* **Calls.** `beginCall` is the call path (`BeginCallC`,
  `StartLinkOptnoneStepCall.optC_beginCall`). It is fed the call arguments' `Rets TopNS` from
  `rets_opdEval_topNS` (`callL4`: F4 operands). `hideFrame` and the callee's return attributes are
  premise-free. `alloca` is `optC_allocaStep`.
* **Terminators.** `br`/`condBr`/`switch` go through `asCond` and `takeJump`, and `ret none` through
  `leave`. `ret (some o)`'s `checkAttrs` gets `TopNS` of `o.eval`. `unreachable` is `ub`.
  `termL4` excludes `resume`/`indirectbr`/`invoke`.

`fnStepArm_of` is the arm at a reached configuration (`Reached4`: `inF4B_of` and `NoStamp`).
`allOptnone_step4_of` follows from the five arms and step 3 (`StepProof.allOptnone_envStep`), given
`BeginCallC`. `beginCallC` discharges it (`optC_beginCall`), so `fnStepArm : FnStepArm` and
**`allOptnone_step4 : allOptnone_step4_stmt`** are proved. Axioms: the standard three.
-/

open LLVM2Lean LLVM2Lean.IR FVM

namespace Equiv.Whole.StartLinkOptnone
set_option autoImplicit false

open Equiv.Whole.StateMapComm

variable {b : Bool}

theorem topNS_poisonOf (t : Ty) : TopNS (Val.poisonOf t) := by
  cases t <;> trivial
theorem topNS_zeroOf (t : Ty) : TopNS (Val.zeroOf t) := by
  cases t <;> trivial

theorem rets_constEval_topNS [Who] (c : Const) (hc : Equiv.Corr.constL4 c = true) :
    Rets TopNS (c.eval : M Val) := by
  match c, hc with
  | .int _ _, _ => exact Rets.pure trivial
  | .null 0, _ => exact Rets.pure trivial
  | .global _ 0, _ =>
    unfold Const.eval
    refine Rets.bind fun _ => ?_
    unfold addrOf; split
    · exact Rets.pure trivial
    · exact Rets.throw _
  | .undef t, _ => simp only [Const.eval]; exact Rets.pure (topNS_poisonOf t)
  | .poison t, _ => simp only [Const.eval]; exact Rets.pure (topNS_poisonOf t)
  | .zero t, _ => simp only [Const.eval]; exact Rets.pure (topNS_zeroOf t)
  | .vec _ _, _ => unfold Const.eval; exact Rets.bind fun _ => Rets.pure trivial
  | .arr _ _, _ => unfold Const.eval; exact Rets.bind fun _ => Rets.pure trivial
  | .struct false _, _ => unfold Const.eval; exact Rets.bind fun _ => Rets.pure trivial

theorem rets_opdEval_topNS [Who] (ρ : Env) (hρ : ∀ v ∈ ρ.toList, Val.noStamp v = true) (o : Opd)
    (ho : Equiv.Corr.opdL4 o = true) : Rets TopNS (o.eval ρ : M Val) := by
  cases o with
  | loc l =>
    cases hv : ρ[l]? with
    | some v =>
      rw [Opd.eval_loc hv]
      exact Rets.pure (topNS_of_noStamp (hρ v (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hv))))
    | none => simp only [Opd.eval, hv]; exact Rets.throw _
  | const c => exact rets_constEval_topNS c ho

/-- `asPtr` of a value without a top-level stamp returns a stamp-free pointer. -/
theorem rets_asPtr_topNS {v : Val} (hv : TopNS v) :
    Rets (fun q : PPtr => Val.noStamp (.ptr q) = true) (v.asPtr : M PPtr) := by
  cases v with
  | ptr q =>
    refine Rets.pure ?_
    cases q with
    | noprov _ _ _ st => simp only [TopNS] at hv; simp [Val.noStamp, hv]
    | _ => simp [Val.noStamp]
  | _ => exact Rets.throw _

/-- **The pointer of a memory access** (`(← (← p.eval ρ).asPtr).resolveR ..`), at an F4 operand in
a stamp-free environment. -/
theorem optC_resolveR_of [Who] (ρ : Env) (hρ : ∀ v ∈ ρ.toList, Val.noStamp v = true) (p : Opd)
    (hp : Equiv.Corr.opdL4 p = true) {β : Type} (n al : Nat) (call : Bool)
    (k : PPtr × Nat → M β) (hk : ∀ x, OptC b (k x)) :
    OptC b (do let v ← p.eval ρ; let q ← v.asPtr; let r ← q.resolveR n al call; k r) :=
  optC_bind_of (optC_opdEval ρ p) (rets_opdEval_topNS ρ hρ p hp) fun _ hv =>
    optC_bind_of (optC_asPtr _) (rets_asPtr_topNS hv) fun q hq =>
      optC_bind (optC_resolveR q hq n al call) hk

@[semwalk] theorem optC_checkRead [Who] (q : PPtr) (n : Nat) : OptC b (checkRead q n : M _) := by
  unfold checkRead; owalk
@[semwalk] theorem optC_checkWrite [Who] (q : PPtr) (n : Nat) : OptC b (checkWrite q n : M _) := by
  unfold checkWrite; owalk
@[semwalk] theorem optC_poisonInits [Who] (pz : Option InitPz) : OptC b (poisonInits pz : M Unit) := by
  unfold poisonInits; owalk
@[semwalk] theorem optC_nosyncLate [Who] (m : Module) (i : Inst) : OptC b (nosyncLate m i : M Unit) := by
  unfold nosyncLate; owalk

/-- `checkInstEffect` of an F4 `load`. -/
theorem optC_checkInstEffect_load [Who] (ρ : Env) (hρ : ∀ v ∈ ρ.toList, Val.noStamp v = true)
    (t : Ty) (p : Opd) (al : Nat) (vol : Bool) (md sp) (hp : Equiv.Corr.opdL4 p = true) :
    OptC b (checkInstEffect ρ (.load t p al vol md none sp) : M _) := by
  unfold checkInstEffect
  refine optC_get_bind (fun _ => rfl) fun s => ?_
  split
  · exact optC_pure _
  · refine optC_resolveR_of ρ hρ p hp _ _ _ _ fun r => ?_
    owalk

/-- `checkInstEffect` of an F4 `store`. -/
theorem optC_checkInstEffect_store [Who] (ρ : Env) (hρ : ∀ v ∈ ρ.toList, Val.noStamp v = true)
    (t : Ty) (v p : Opd) (al : Nat) (sp) (hp : Equiv.Corr.opdL4 p = true) :
    OptC b (checkInstEffect ρ (.store t v p al false none sp) : M _) := by
  unfold checkInstEffect
  refine optC_get_bind (fun _ => rfl) fun s => ?_
  split
  · exact optC_pure _
  · refine optC_resolveR_of ρ hρ p hp _ _ _ _ fun r => ?_
    owalk

/-- `Inst.exec` of an F4 `load`. -/
theorem optC_exec_load [Who] (ρ : Env) (hρ : ∀ v ∈ ρ.toList, Val.noStamp v = true)
    (t : Ty) (p : Opd) (al : Nat) (vol : Bool) (md ao sp) (ur fp sl tgt)
    (hp : Equiv.Corr.opdL4 p = true) :
    OptC b ((Inst.load t p al vol md ao sp).exec ρ ur fp sl tgt : M Val) := by
  unfold Inst.exec
  refine optC_resolveR_of ρ hρ p hp _ _ _ _ fun r => ?_
  owalk

/-- `Inst.exec` of an F4 `store`. -/
theorem optC_exec_store [Who] (ρ : Env) (hρ : ∀ v ∈ ρ.toList, Val.noStamp v = true)
    (t : Ty) (v p : Opd) (al : Nat) (vol : Bool) (ao sp) (ur fp sl tgt)
    (hp : Equiv.Corr.opdL4 p = true) :
    OptC b ((Inst.store t v p al vol ao sp).exec ρ ur fp sl tgt : M Val) := by
  unfold Inst.exec
  refine optC_bind (optC_opdEval ρ v) fun x => ?_
  refine optC_resolveR_of ρ hρ p hp _ _ _ _ fun r => ?_
  owalk

/-- `Inst.exec` of an instruction other than a memory access. -/
theorem optC_exec_other [Who] (ρ : Env) (i : Inst) (ur fp sl tgt)
    (hi : ∀ t p al vol md ao sp, i ≠ .load t p al vol md ao sp)
    (hs : ∀ t v p al vol ao sp, i ≠ .store t v p al vol ao sp)
    (hc : ∀ t p c n al w vol so fo sc sp, i ≠ .cmpxchg t p c n al w vol so fo sc sp)
    (ha : ∀ op t p v al vol a sp, i ≠ .atomicrmw op t p v al vol a sp) :
    OptC b (i.exec ρ ur fp sl tgt : M Val) := by
  cases i
  case load => exact absurd rfl (hi _ _ _ _ _ _ _)
  case store => exact absurd rfl (hs _ _ _ _ _ _ _)
  case cmpxchg => exact absurd rfl (hc _ _ _ _ _ _ _ _ _ _ _)
  case atomicrmw => exact absurd rfl (ha _ _ _ _ _ _ _ _)
  all_goals (unfold Inst.exec; owalk)

theorem rets_func? [Who] (m : Module) (f : FnId) : Rets (· ∈ m.funcs) (m.func? f : M Func) := by
  unfold Module.func?; split
  · exact Rets.pure (Array.mem_of_getElem? ‹_›)
  · exact Rets.throw _

theorem rets_block? [Who] (fn : Func) (l : Label) : Rets (· ∈ fn.blocks) (fn.block? l : M Block) := by
  unfold Func.block?; split
  · exact Rets.pure (Array.mem_of_getElem? ‹_›)
  · exact Rets.throw _

@[semwalk] theorem optC_codeRetAttrs [Who] (m : Module) (c : Code) :
    OptC b (c.retAttrs m : M ParamAttrs) := by
  unfold Code.retAttrs; owalk
@[semwalk] theorem optC_targetRetAttrs [Who] (m : Module) (t : CallTarget) :
    OptC b (t.retAttrs m : M ParamAttrs) := by
  unfold CallTarget.retAttrs; owalk

/-- The instruction step of an F4 instruction other than a call or an `alloca`. -/
theorem optC_instStep [Who] (cfg : SemCfg) (m : Module) (fn : Func) (fr : FnFrame) (ρ : Env)
    (hρ : ∀ v ∈ ρ.toList, Val.noStamp v = true) (i : Inst) (ha : Bool)
    (hi : Equiv.Corr.instL4 false ha i = true) :
    OptC b (do
      let (ur, pz) ← checkInstEffect ρ i
      let v ← i.exec ρ ur cfg.fp (i.i2pSlice fn fr.blk) m.target
      checkCasWrite ρ i v
      poisonInits pz
      nosyncLate m i
      return (.inl (.fn { fr with pc := fr.pc + 1, env := ρ.push v }) : StepRes) : M StepRes) := by
  cases i
  case load t p al vol md atm sp =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true, Option.isNone_iff_eq_none] at hi
    obtain ⟨⟨⟨⟨⟨-, hp⟩, -⟩, -⟩, hatm⟩, -⟩ := hi
    subst hatm
    refine optC_bind (optC_checkInstEffect_load ρ hρ t p al vol md sp hp) fun x => ?_
    obtain ⟨ur, pz⟩ := x
    refine optC_bind (optC_exec_load ρ hρ t p al vol md none sp _ _ _ _ hp) fun v => ?_
    unfold checkCasWrite; owalk
  case store t v p al vol atm sp =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true']
      at hi
    obtain ⟨⟨⟨⟨⟨-, -⟩, hp⟩, hvol⟩, hatm⟩, -⟩ := hi
    subst hatm hvol
    refine optC_bind (optC_checkInstEffect_store ρ hρ t v p al sp hp) fun x => ?_
    obtain ⟨ur, pz⟩ := x
    refine optC_bind (optC_exec_store ρ hρ t v p al false none sp _ _ _ _ hp) fun w => ?_
    unfold checkCasWrite; owalk
  case cmpxchg => simp [Equiv.Corr.instL4] at hi
  case atomicrmw => simp [Equiv.Corr.instL4] at hi
  case fence => simp [Equiv.Corr.instL4] at hi
  all_goals
    refine optC_bind (by unfold checkInstEffect; owalk) fun x => ?_
    obtain ⟨ur, pz⟩ := x
    refine optC_bind (optC_exec_other ρ _ _ _ _ _ (by intros; intro h; cases h)
      (by intros; intro h; cases h) (by intros; intro h; cases h) (by intros; intro h; cases h))
      fun w => ?_
    unfold checkCasWrite; owalk

/-- The call path's statement (`StartLinkOptnoneStepCall.optC_beginCall`). -/
def BeginCallC : Prop :=
  ∀ (b : Bool) [Who] (cfg : SemCfg) (m : Module) (fn : Func) (ρ : Env) (c : Call) (ha : Bool),
    Equiv.Corr.callL4 ha c = true → (∀ a ∈ c.args, Rets TopNS (a.val.eval ρ : M Val)) →
      OptC b (beginCall cfg m fn ρ c : M (CallTarget ⊕ Val))

attribute [local semwalk] optC_takeJump in
theorem optC_fnStep_of (hbc : BeginCallC) [Who] (m : Module)
    (hm : Equiv.Whole.StartLinkNoStampProof.InF4B m) (fr : FnFrame)
    (hρ : ∀ v ∈ fr.env.toList, Val.noStamp v = true) :
    OptC b (fnStep {} m fr : M StepRes) := by
  unfold fnStep
  refine optC_bind_of (optC_func? m fr.fn) (rets_func? m fr.fn) fun fn hfn => ?_
  refine optC_bind_of (optC_block? fn fr.blk) (rets_block? fn fr.blk) fun bl hbl => ?_
  obtain ⟨hins, hterm⟩ := hm.blockL4 hfn hbl
  dsimp only
  split
  · rename_i c hc
    have hi := List.all_eq_true.mp hins _ (List.mem_of_getElem? hc)
    simp only [Equiv.Corr.instL4] at hi
    refine optC_bind (hbc b {} m fn fr.env c _ hi fun a ha => ?_) fun r => ?_
    · have := List.all_eq_true.mp (by simp only [Equiv.Corr.callL4, Bool.and_eq_true] at hi; exact hi.1.1.1.1.1.1.1.1.1.2) a ha
      simp only [Bool.and_eq_true] at this
      exact rets_opdEval_topNS fr.env hρ a.val this.1.2
    · owalk
  · owalk
  · rename_i i hnc hna hi'
    have hi := List.all_eq_true.mp hins _ (List.mem_of_getElem? hi')
    exact optC_instStep {} m fn fr fr.env hρ i _ hi
  · split
    case h_5 o ho =>
      rw [ho] at hterm
      simp only [Equiv.Corr.termL4] at hterm
      refine optC_bind_of (optC_opdEval _ o) (rets_opdEval_topNS fr.env hρ o hterm) fun v hv => ?_
      exact optC_bind (optC_checkAttrs _ _ hv) fun w => by owalk
    all_goals first
      | (rename_i heq; rw [heq] at hterm; simp [Equiv.Corr.termL4] at hterm; done) | owalk

/-- **(c4) arm `fnStep`**, from the call path (`BeginCallC`). -/
theorem fnStepArm_of (hbc : BeginCallC) : FnStepArm := by
  intro p m file f args o fr st s b hx
  exact (@optC_fnStep_of b hbc Who.main m (Equiv.Whole.StartLinkNoStampProof.inF4B_of hx.1 hx.2.1) fr
    fun v hv => hx.2.2.2.2.1 v (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hv)))).at o s

/-- **(c4)**: `allOptnone_step4_stmt`, from the call path. -/
theorem allOptnone_step4_of (hbc : BeginCallC) : allOptnone_step4_stmt :=
  allOptnone_step4_of_arms StepProof.allOptnone_envStep callArm (fnStepArm_of hbc) envExitArm
    fnResumeArm envResumeArm

/-- The call path, proved (`StartLinkOptnoneStepCall.optC_beginCall`). -/
theorem beginCallC : BeginCallC := fun b _ cfg m fn ρ c ha hc hargs =>
  optC_beginCall (b := b) cfg m fn ρ c ha hc hargs

/-- **(c4) arm `fnStep`.** -/
theorem fnStepArm : FnStepArm := fnStepArm_of beginCallC

/-- **(c4) `allOptnone_step4_stmt`, proved**: the five arms, step 3 and the call path. -/
theorem allOptnone_step4 : allOptnone_step4_stmt := allOptnone_step4_of beginCallC

end Equiv.Whole.StartLinkOptnone
