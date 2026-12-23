import Equiv.Whole.UBFreeOracleIndepBShares
import Equiv.Whole.UBFreeOracleIndepBInit
import Equiv.Whole.UBFreeOracleIndepBAddrs
import Equiv.Sim.LCfg
import Equiv.Whole.UBFreeOracleIndepBIntrX

/-!
# Oracle independence (B): control steps

The control steps of `FVM.SemM` keep the renaming invariant `SelfA`/`SelfAA`
(`UBFreeOracleIndepBShares`):

* `leave_ok` : `LeaveStmt` (from H's `FrameLeafStmt`);
* `jump_ok` : `JumpStmt` (phi/jump arguments are `opdL4`, avoiding `A` by `AddrsA`);
* `beginCall_at cfg : IntrExecAt cfg → BeginCallAt cfg` (`BeginCallStmt = ∀ cfg, BeginCallAt cfg`),
  from the memory intrinsics' run at `cfg` on arguments that avoid `A` and end in `i1 0`
  (`VolFalseC`). Its two closures:
  * `beginCall_ok_nocap cfg : cfg.bulkLimit = none → BeginCallAt cfg`, with no hypothesis: the run
    is `UBFreeOracleIndepBIntrX.intrExec_ok` (at the final theorem's `SemCfg := {}`);
  * `beginCall_closed : BeginCallStmt`, with no hypothesis.

`resume_ok` (`ResumeStmt`) is not in this file.
-/

namespace Equiv.Whole.UBFreeOracleIndepB
open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM
set_option autoImplicit false

section
variable [Who] {A : List BlockId}

omit [Who] in
private theorem K.selfA_pure {α : Type} {P : α → Prop} {a : α} (h : P a) :
    SelfA A P (Pure.pure a : M α) := RSI.pure ⟨rfl, h⟩

omit [Who] in
private theorem K.selfA_bindR {α β : Type} {Q : β → Prop} {x : M α} {f : α → M β}
    (hx : SelfR (MemJ A) x) (hf : ∀ a, SelfA A Q (f a)) : SelfA A Q (x >>= f) :=
  RSI.bind hx fun a _ h => h ▸ hf a

omit [Who] in
private theorem K.funcL4_of {m : Module} (hm : Equiv.Corr.InF4L m) {fn : Func} (hfn : fn ∈ m.funcs) :
    Equiv.Corr.funcL4 false fn = true := by
  have h := hm.1
  simp only [Equiv.Corr.bodyL4?, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem] at h
  exact h.2 fn hfn

private theorem K.selfR_exitParams (fin unw : Bool) (arg : Nat → Option Val) :
    ∀ (ps : List ParamAttrs), (∀ x ∈ ps, x = {}) → ∀ i,
      SelfR (MemJ A) (exitParams fin unw arg ps i : M Unit)
  | [], _, _ => SelfR.pure' _
  | a :: as, h, i => by
    have ha : a = {} := h a List.mem_cons_self
    subst ha
    unfold exitParams
    simp only [Bool.or_self, Bool.false_eq_true,
      ite_false, List.isEmpty_nil, Bool.not_true, Bool.and_false]
    exact K.selfR_exitParams fin unw arg as (fun x hx => h x (List.mem_cons_of_mem _ hx)) (i + 1)

theorem K.selfR_popFrame (hF : FrameLeafStmt) : SelfR (MemJ A) (popFrame : M Unit) := by
  rw [popFrame_mem]
  exact SelfR.bind (SelfR.memWrite' (hF A {} 0).2) fun _ =>
    SelfR.modify' (fun _ => rfl) (fun _ => rfl)

omit [Who] in
private theorem K.varargs_of {m : Module} (hm : Equiv.Corr.InF4L m) {fn : Func} (hfn : fn ∈ m.funcs) :
    fn.ty.varargs = false := by
  have h := hm.2
  simp only [Equiv.Corr.sigL4?, Equiv.Corr.sigL3?, Bool.and_eq_true,
    Array.all_eq_true_iff_forall_mem] at h
  have h2 := h.2 fn hfn
  split at h2
  · simp only [Equiv.Corr.mainSigL, decide_eq_true_eq] at h2
    rcases h2 with h2 | h2 <;> rw [h2]
  · simp only [Bool.not_eq_true', Bool.and_eq_true] at h2
    exact h2.1.1

omit [Who] in
private theorem K.paramAttrs_of {m : Module} (hm : Equiv.Corr.InF4L m) {fn : Func} (hfn : fn ∈ m.funcs) :
    ∀ x ∈ fn.paramAttrs, x = {} := by
  have h := K.funcL4_of hm hfn
  simp only [Equiv.Corr.funcL4, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2

omit [Who] in
private theorem K.retAttrs_of {m : Module} (hm : Equiv.Corr.InF4L m) {fn : Func} (hfn : fn ∈ m.funcs) :
    fn.retAttrs = {} := by
  have h := K.funcL4_of hm hfn
  simp only [Equiv.Corr.funcL4, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.2

omit [Who] in
private theorem K.selfR_vaExit {fn : Func} (hv : fn.ty.varargs = false) :
    SelfR (MemJ A) (vaExit fn : M Unit) := by
  unfold vaExit; rw [hv]; exact SelfR.pure' _

omit [Who] in
private theorem K.retViol_empty (t : FnTy) (ρ : Env) (v : Val) :
    ∀ (ps : List ParamAttrs), (∀ x ∈ ps, x = {}) → ∀ i, retViol t ρ v ps i = false
  | [], _, _ => rfl
  | a :: as, h, i => by
    have ha : a = {} := h a List.mem_cons_self
    subst ha
    simp only [retViol, Bool.false_and, Bool.false_or]
    exact K.retViol_empty t ρ v as (fun x hx => h x (List.mem_cons_of_mem _ hx)) (i + 1)

omit [Who] in
private theorem K.outerWhy_none {fn : Func} (hpa : ∀ x ∈ fn.paramAttrs, x = {})
    (hra : fn.retAttrs = {}) (ρ : Env) (v : Val) : fn.outerWhy? ρ v = none := by
  simp only [Func.outerWhy?, K.retViol_empty fn.ty ρ v fn.paramAttrs hpa 0, hra,
    show ({} : ParamAttrs).noalias = false from rfl, Bool.false_and, Bool.false_eq_true, ite_false]

omit [Who] in
/-- v0.3.1: no F4 parameter restricts `captures` (every attribute set is `{}`, whose `captures` is
`all`), so `leave`'s `ret` capture check is off. -/
private theorem K.capRestr_empty : ∀ (ps : List ParamAttrs), (∀ x ∈ ps, x = {}) → capRestr ps = false
  | [], _ => rfl
  | a :: as, h => by
    have ha : a = {} := h a List.mem_cons_self
    subst ha
    simp only [capRestr_cons]
    exact K.capRestr_empty as (fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- **Share K: `leave` is blind, and its result avoids `A`.** -/
theorem leave_ok (hF : FrameLeafStmt) : LeaveStmt := by
  intro m A hm _ fn ρ r hfn _ hr
  generalize hQ : (fun x : StepRes => match x with
      | .inl f => CFAvoid m A f | .inr (.inl r) => RetAvoid A r
      | .inr (.inr (t, f)) => CTAvoidM m A t ∧ CFAvoid m A f) = Q
  have hfn' : fn ∈ m.funcs := Array.mem_toList_iff.mp hfn
  have hpa := K.paramAttrs_of hm hfn'
  unfold leave
  refine K.selfA_bindR (K.selfR_vaExit (K.varargs_of hm hfn')) fun _ => ?_
  cases r with
  | unwind e =>
    dsimp only
    have hk : SelfA A Q (do
        exitParams true true (fun x => ρ[x]?) fn.paramAttrs 0
        popFrame
        pure (Sum.inr (Sum.inl (Ret.unwind e))) : M StepRes) :=
      K.selfA_bindR (K.selfR_exitParams _ _ _ _ hpa 0) fun _ =>
        K.selfA_bindR (K.selfR_popFrame hF) fun _ => K.selfA_pure (by subst hQ; exact hr)
    split
    · exact K.selfA_bindR (SelfR.ub' _) fun _ => hk
    · exact hk
  | ret v =>
    dsimp only
    simp only [K.outerWhy_none hpa (K.retAttrs_of hm hfn') ρ v, Option.isSome_none,
      K.capRestr_empty _ hpa, K.retAttrs_of hm hfn', Bool.false_and, Bool.false_eq_true, ite_false]
    simp only [show ({} : ParamAttrs).noalias = false from rfl, Bool.false_and, Bool.false_eq_true,
      ite_false, pure_bind]
    have hk : SelfA A Q (do
        exitParams true false (fun x => ρ[x]?) fn.paramAttrs 0
        popFrame
        pure (Sum.inr (Sum.inl (Ret.ret v))) : M StepRes) :=
      K.selfA_bindR (K.selfR_exitParams _ _ _ _ hpa 0) fun _ =>
        K.selfA_bindR (K.selfR_popFrame hF) fun _ => K.selfA_pure (by subst hQ; exact hr)
    split
    · exact K.selfA_bindR (SelfR.ub' _) fun _ => hk
    · exact hk

/-! ## The walk under `MemJ A ∧ AddrsA A` (`SelfAA`) -/

omit [Who] in
private theorem K.aa_pure {α : Type} {P : α → Prop} {a : α}
    (h : ∀ s : St, MemJ A s.mem → AddrsA A s.addrs → P a) : SelfAA A P (Pure.pure a : M α) := by
  intro o o' s s' l r t he hI hI' hs hx
  rw [run_pure] at hx; cases hx
  exact .inr (.inr ⟨_, _, run_pure _ _ _, ⟨rfl, h s hI.1 hI.2⟩, hs, hI, hI'⟩)

omit [Who] in
private theorem K.aa_throw {α : Type} {P : α → Prop} (e : Outcome) : SelfAA A P (throw e : M α) :=
  RSI.throw e

omit [Who] in
private theorem K.aa_bind {α β : Type} {P : α → Prop} {Q : β → Prop} {x : M α} {f : α → M β}
    (hx : SelfAA A P x) (hf : ∀ a, P a → SelfAA A Q (f a)) : SelfAA A Q (x >>= f) :=
  RSI.bind hx fun a _ h => h.1 ▸ hf a h.2

omit [Who] in
private theorem K.aa_mono {α : Type} {P Q : α → Prop} {x : M α} (h : SelfAA A P x)
    (hPQ : ∀ a, P a → Q a) : SelfAA A Q x :=
  RSI.mono h fun a _ h => ⟨h.1, hPQ a h.2⟩

omit [Who] in
private theorem K.aa_mapM {α β : Type} {Pa : α → Prop} {Pb : β → Prop} {g : α → M β}
    (hg : ∀ a, Pa a → SelfAA A Pb (g a)) :
    ∀ xs : List α, (∀ a ∈ xs, Pa a) → SelfAA A (fun ys => ∀ b ∈ ys, Pb b) (xs.mapM g)
  | [], _ => K.aa_pure fun _ _ _ => by simp
  | a :: as, h => by
    rw [List.mapM_cons]
    refine K.aa_bind (hg a (h a List.mem_cons_self)) fun b hb => ?_
    refine K.aa_bind (K.aa_mapM hg as fun x hx => h x (List.mem_cons_of_mem _ hx)) fun bs hbs => ?_
    exact K.aa_pure fun _ _ _ y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hb
      · exact hbs y hy

omit [Who] in
/-- `getAddrs` at two renamed states: the same table, which avoids `A`. -/
private theorem K.aa_getAddrs : SelfAA A (AddrsA A) (getAddrs : M Addrs) := by
  intro o o' s s' l r t he hI hI' hs hx
  have h1 : ∀ s : St, (getAddrs : M Addrs).run o s = .ret [] (.ok s.addrs, s) := fun _ => rfl
  rw [h1] at hx; cases hx
  exact .inr (.inr ⟨.ok s'.addrs, s', h1 _, ⟨hs.addrs, hI.2⟩, hs, hI, hI'⟩)

omit [Who] in
mutual
private theorem K.fill_avoid (l : Leaves) (hp : PAvoid A l.ptr) : ∀ t : Ty, VAvoid A (Val.fill l t)
  | .void => .unit
  | .int w => .int _ _
  | .byte w => .byte _
  | .fp f => .int _ _
  | .ptr _ => .ptr _ hp
  | .vec n t => .vec _ fun v hv => by
      rw [List.eq_of_mem_replicate hv]; exact K.fill_avoid l hp t
  | .arr n t => .agg _ fun v hv => by
      rw [List.eq_of_mem_replicate hv]; exact K.fill_avoid l hp t
  | .struct _ ts => .agg _ (K.fillList_avoid l hp ts)
private theorem K.fillList_avoid (l : Leaves) (hp : PAvoid A l.ptr) :
    ∀ (ts : List Ty), ∀ v ∈ Val.fillList l ts, VAvoid A v
  | [] => by simp [Val.fillList]
  | t :: ts => fun v hv => by
    simp only [Val.fillList, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact K.fill_avoid l hp t
    · exact K.fillList_avoid l hp ts v hv
end

omit [Who] in
private theorem K.addrOf_avoid {x : Option Ptr} (h : ∀ p, x = some p → p.blk ∉ A) :
    SelfAA A (VAvoid A) (addrOf "global" x : M Val) := by
  cases x with
  | none => exact K.aa_throw _
  | some p =>
    exact K.aa_pure fun _ _ _ => .ptr _ ⟨fun q hq => (by cases hq; exact h p rfl), fun _ _ _ _ h => (by cases h)⟩

omit [Who] in
private theorem K.globals_get {A : List BlockId} {a : Addrs} (ha : AddrsA A a) (g : GlobalId) :
    ∀ p, a.globals[g]? = some p → p.blk ∉ A := fun p hp =>
  ha.globals p (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hp))

mutual
private theorem K.aa_constEval : ∀ c : Const, Equiv.Corr.constL4 c = true →
    SelfAA A (VAvoid A) (c.eval : M Val)
  | .int w k, _ => by rw [Const.eval_int]; exact K.aa_pure fun _ _ _ => .int _ _
  | .null as, _ => by
    rw [Const.eval_null]
    exact K.aa_pure fun _ _ ha => .ptr _ ⟨fun q hq => (by cases hq; exact ha.null), fun _ _ _ _ h => (by cases h)⟩
  | .poison t, _ => by
    rw [Const.eval_poison]
    exact K.aa_pure fun _ _ _ => K.fill_avoid _ ⟨fun q hq => (by cases hq), fun _ _ _ _ h => (by cases h)⟩ t
  | .undef t, _ => by
    rw [Const.eval_undef]
    exact K.aa_pure fun _ _ _ => K.fill_avoid _ ⟨fun q hq => (by cases hq), fun _ _ _ _ h => (by cases h)⟩ t
  | .zero t, _ => by
    rw [Const.eval_zero]
    exact K.aa_pure fun _ _ ha => K.fill_avoid _ ⟨fun q hq => (by cases hq; exact ha.null), fun _ _ _ _ h => (by cases h)⟩ t
  | .global g as, _ => by
    rw [Const.eval]
    exact K.aa_bind K.aa_getAddrs fun a ha => K.addrOf_avoid (K.globals_get ha g)
  | .vec t cs, h => by
    simp only [Equiv.Corr.constL4, Bool.and_eq_true] at h
    rw [Const.eval]
    exact K.aa_bind (K.aa_constEvalList cs h.2) fun vs hvs => K.aa_pure fun _ _ _ => .vec _ hvs
  | .arr t cs, h => by
    simp only [Equiv.Corr.constL4, Bool.and_eq_true] at h
    rw [Const.eval]
    exact K.aa_bind (K.aa_constEvalList cs h.2) fun vs hvs => K.aa_pure fun _ _ _ => .agg _ hvs
  | .struct p cs, h => by
    cases p
    · simp only [Equiv.Corr.constL4] at h
      rw [Const.eval]
      exact K.aa_bind (K.aa_constEvalList cs h) fun vs hvs => K.aa_pure fun _ _ _ => .agg _ hvs
    · simp [Equiv.Corr.constL4] at h
  | .func _, h | .extern _, h | .blockaddr _ _, h => by simp [Equiv.Corr.constL4] at h
  | .bin .., h | .cast .., h | .gep .., h => by simp [Equiv.Corr.constL4] at h
private theorem K.aa_constEvalList : ∀ cs : List Const, Equiv.Corr.constL4L cs = true →
    SelfAA A (fun vs => ∀ v ∈ vs, VAvoid A v) (Const.evalList cs : M (List Val))
  | [], _ => by rw [Const.evalList]; exact K.aa_pure fun _ _ _ => by simp
  | c :: cs, h => by
    simp only [Equiv.Corr.constL4L, Bool.and_eq_true] at h
    rw [Const.evalList]
    exact K.aa_bind (K.aa_constEval c h.1) fun v hv =>
      K.aa_bind (K.aa_constEvalList cs h.2) fun vs hvs => K.aa_pure fun _ _ _ w hw => by
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hv
        · exact hvs w hw
end

/-- An F4 operand that does not read `@main`'s `argv`, in registers that avoid `A` but for `argv`
(`EnvAvoidL`). -/
private theorem K.aa_opdEval {fn : Func} {ρ : Env} (hρ : EnvAvoidL A fn ρ) :
    ∀ o : Opd, Equiv.Corr.opdL4 o = true → (∀ k, ArgvL fn k → Equiv.Corr.opdIsLoc k o = false) →
      SelfAA A (VAvoid A) (o.eval ρ : M Val)
  | .loc lvl, _, hu => by
    cases hv : ρ[lvl]? with
    | some v =>
      rw [Opd.eval_loc hv]
      exact K.aa_pure fun _ _ _ => hρ.get hv fun hk => by
        have := hu lvl hk
        simp [Equiv.Corr.opdIsLoc] at this
    | none =>
      simp only [Opd.eval, hv]
      exact K.aa_throw _
  | .const c, h, _ => by rw [Opd.eval_const]; exact K.aa_constEval c h

omit [Who] in
/-- The register invariant of the registers followed by values that avoid `A` (a jump's visible
payloads): their levels are past the registers', and they avoid `A`. -/
private theorem K.envAvoidL_append {fn : Func} {ρ : Env} (hρ : EnvAvoidL A fn ρ) {vs : List Val}
    (hvs : ∀ v ∈ vs, VAvoid A v) : EnvAvoidL A fn (ρ ++ vs.toArray) := by
  intro k v hv
  rw [Array.getElem?_append] at hv
  split at hv
  · exact hρ k v hv
  · exact .inl (hvs v (List.mem_of_getElem? (by simpa using hv)))

/-- **Share K: a jump is blind, and its frame avoids `A`.** -/
theorem jump_ok : JumpStmt := by
  intro m A hm fn fr ρ vis pushed j hfn hj hρ hu hvis hpushed
  have hρ' := K.envAvoidL_append hρ hvis
  unfold takeJump
  have hb : SelfAA A (fun _ => True) (fn.block? j.target : M Block) := by
    unfold Func.block?
    split
    · exact K.aa_pure fun _ _ _ => trivial
    · exact K.aa_throw _
  refine K.aa_bind hb fun tgt _ => ?_
  have hj' : ∀ o ∈ j.args, Equiv.Corr.opdL4 o = true := by
    simpa [Equiv.Corr.jumpL4, List.all_eq_true] using hj
  have hargs := K.aa_mapM (Pa := fun o => Equiv.Corr.opdL4 o = true ∧
      ∀ k, ArgvL fn k → Equiv.Corr.opdIsLoc k o = false)
    (fun o ho => K.aa_opdEval hρ' o ho.1 ho.2) j.args fun o ho =>
      ⟨hj' o ho, fun k hk => by
        have := hu k hk
        rw [List.any_eq_false] at this
        simpa using this o ho⟩
  refine K.aa_bind hargs fun args hargs => K.aa_pure fun _ _ _ => ?_
  refine ⟨fun fn' hfn' => ?_, by simp,
    FrameF4.of_default _ (fun _ _ h => by cases h) rfl rfl rfl rfl⟩
  have e : fn' = fn := by
    simp only at hfn'; rw [hfn] at hfn'; exact (Option.some.inj hfn').symm
  subst e
  exact hρ.jump _ fun v hv => by
    rcases List.mem_append.mp hv with hv | hv
    · exact hpushed v hv
    · exact hargs v hv

/-! ## `beginCall` -/

private theorem K.selfA_applyPoison {v : Val} (hv : VAvoid A v) :
    SelfA A (VAvoid A) (ValMd.applyPoison {} v : M Val) := by
  cases v with
  | vec vs =>
    simp only [ValMd.applyPoison]
    cases hv with
    | vec _ hvs =>
      refine SelfA.bind' (SelfA.mapM' (fun a ha => selfA_applyLeaf ha) vs hvs) fun ws hws => ?_
      exact SelfA.pure' (.vec _ hws)
  | _ => simp only [ValMd.applyPoison]; exact selfA_applyLeaf hv

private theorem K.selfA_checkArg (what : String) {v : Val} (hv : VAvoid A v) :
    SelfA A (fun x => ∃ w, x = ArgPre.val w ∧ VAvoid A w) (checkArg what [{}, {}] v : M ArgPre) := by
  have e : (checkAttrsAll what [{}, {}] {} v true : M Val) = (do
      let v1 ← ValMd.applyPoison {} v
      let v2 ← ValMd.applyPoison {} v1
      ValMd.applyPoison {} v2) := by
    unfold checkAttrsAll
    simp [show ({} : ParamAttrs).unchecked = none from rfl, checkDeref,
      show ({} : ParamAttrs).derefBytes = 0 from rfl]
  unfold checkArg
  rw [e]
  refine SelfA.bind' (SelfA.bind' (K.selfA_applyPoison hv) fun v1 h1 =>
    SelfA.bind' (K.selfA_applyPoison h1) fun v2 h2 => K.selfA_applyPoison h2) fun w hw => ?_
  unfold checkAbi
  simp only [List.any_cons, List.any_nil]
  rw [argPre_eq_val (by decide)]
  exact SelfA.pure' ⟨w, rfl, hw⟩

/-- An F4 call argument (`opdL4`, no attributes) that does not read `@main`'s `argv`. -/
private def K.ArgOK (fn : Func) (a : Arg) : Prop :=
  Equiv.Corr.opdL4 a.val = true ∧ a.attrs = {} ∧ ∀ k, ArgvL fn k → Equiv.Corr.opdIsLoc k a.val = false

/-- The value `v` of the argument `a`: an integer constant evaluates to itself. -/
private def K.ArgV (a : Arg) (v : Val) : Prop := ∀ w k, a.val = .const (.int w k) → v = .int w (.val k)

/-- `K.ArgV` pointwise. -/
private def K.ArgVs : List Arg → List Val → Prop
  | [], [] => True
  | a :: as, v :: vs => K.ArgV a v ∧ K.ArgVs as vs
  | _, _ => False

omit [Who] in
private theorem K.getLast_argV : ∀ {args : List Arg} {vs : List Val}, K.ArgVs args vs →
    ∀ {w : Nat} {k : BitVec w}, args.getLast?.map (·.val) = some (.const (.int w k)) →
      vs.getLast? = some (.int w (.val k))
  | [], [], _, _, _, h => by simp at h
  | [_], [_], ⟨hav, _⟩, _, _, h => by
    simp only [List.getLast?_singleton, Option.map_some, Option.some.injEq] at h ⊢
    exact hav _ _ h
  | _ :: _ :: _, _ :: _ :: _, ⟨_, hr⟩, _, _, h => by
    simp only [List.getLast?_cons_cons] at h ⊢
    exact K.getLast_argV hr h
  | [], _ :: _, h, _, _, _ | _ :: _, [], h, _, _, _ => h.elim
  | [_], _ :: _ :: _, ⟨_, h⟩, _, _, _ | _ :: _ :: _, [_], ⟨_, h⟩, _, _, _ => h.elim

/-- `checkArg` of an integer without attributes: the integer. -/
private theorem K.checkArg_int (what : String) (n : Nat) (x : PVal n) :
    (checkArg what [{}, {}] (.int n x) : M ArgPre) = pure (.val (.int n x)) := by
  have e : (checkAttrsAll what [{}, {}] {} (.int n x) true : M Val) = (do
      let v1 ← ValMd.applyPoison {} (.int n x)
      let v2 ← ValMd.applyPoison {} v1
      ValMd.applyPoison {} v2) := by
    unfold checkAttrsAll
    simp [show ({} : ParamAttrs).unchecked = none from rfl, checkDeref,
      show ({} : ParamAttrs).derefBytes = 0 from rfl]
  unfold checkArg
  rw [e]
  simp only [ValMd.applyPoison, applyLeaf_empty_int', pure_bind]
  unfold checkAbi
  simp only [List.any_cons, List.any_nil]
  rw [argPre_eq_val (by decide)]
  rfl

private theorem K.aa_checkCallArgs {fn : Func} {ρ : Env} (hρ : EnvAvoidL A fn ρ) {ps : List ParamAttrs}
    (hps : ∀ i, ps.getD i {} = {}) :
    ∀ (i : Nat) (args : List Arg), (∀ a ∈ args, K.ArgOK fn a) →
      SelfAA A (fun pre => ∃ vs : List Val, pre = vs.map ArgPre.val ∧ (∀ v ∈ vs, VAvoid A v) ∧
          K.ArgVs args vs)
        (checkCallArgs ρ ps i args : M (List ArgPre))
  | _, [], _ => by
    unfold checkCallArgs; exact K.aa_pure fun _ _ _ => ⟨[], rfl, by simp, trivial⟩
  | i, ⟨t, o, a⟩ :: as, h => by
    obtain ⟨ho, ha, hu⟩ := h _ List.mem_cons_self
    simp only at ho ha hu; subst ha
    unfold checkCallArgs
    rw [hps i]
    have hev : SelfAA A (fun v => VAvoid A v ∧ ∀ w k, o = .const (.int w k) → v = .int w (.val k))
        (o.eval ρ : M Val) := by
      by_cases hi : ∃ w k, o = .const (.int w k)
      · obtain ⟨w, k, rfl⟩ := hi
        rw [Opd.eval_const, Const.eval_int]
        exact K.aa_pure fun _ _ _ => ⟨.int _ _, fun w' k' h => by cases h; rfl⟩
      · exact K.aa_mono (K.aa_opdEval hρ o ho hu) fun v hv => ⟨hv, fun w k h => absurd ⟨w, k, h⟩ hi⟩
    refine K.aa_bind hev fun v hv => ?_
    have hca : SelfAA A (fun x => ∃ w, x = ArgPre.val w ∧ VAvoid A w ∧ ∀ n y, v = .int n y → w = v)
        (checkArg s!"argument {i}" [{}, {}] v : M ArgPre) := by
      by_cases hvi : ∃ n y, v = .int n y
      · obtain ⟨n, y, rfl⟩ := hvi
        rw [K.checkArg_int]
        exact K.aa_pure fun _ _ _ => ⟨_, rfl, hv.1, fun _ _ _ => rfl⟩
      · exact K.aa_mono (SelfA.toAA (K.selfA_checkArg _ hv.1)
          (Equiv.Ops.AddrsKeep.akeeps_checkArg _ _ _)) fun x ⟨w, h1, h2⟩ =>
          ⟨w, h1, h2, fun n y h => absurd ⟨n, y, h⟩ hvi⟩
    refine K.aa_bind hca fun x hx => ?_
    obtain ⟨w, rfl, hw, hwv⟩ := hx
    refine K.aa_bind (K.aa_checkCallArgs hρ hps (i + 1) as fun b hb =>
      h b (List.mem_cons_of_mem _ hb)) fun xs hxs => ?_
    obtain ⟨ws, rfl, hws, hr⟩ := hxs
    exact K.aa_pure fun _ _ _ => ⟨w :: ws, rfl, by
      intro v hv; rcases List.mem_cons.mp hv with rfl | hv
      · exact hw
      · exact hws v hv, ⟨fun w' k' h => by
          have := hv.2 w' k' h
          rw [hwv _ _ this, this], hr⟩⟩

private theorem K.aa_evalCallArgs (cfg : SemCfg) {fn : Func} {ρ : Env} (hρ : EnvAvoidL A fn ρ)
    {ps : List ParamAttrs} (hps : ∀ i, ps.getD i {} = {}) (i : Nat) (args : List Arg)
    (h : ∀ a ∈ args, K.ArgOK fn a) (pend : Option String) :
    SelfAA A (fun vs => (∀ v ∈ vs, VAvoid A v) ∧ K.ArgVs args vs)
      (evalCallArgs cfg 0 ρ ps i args pend : M (List Val)) := by
  unfold evalCallArgs
  refine K.aa_bind (K.aa_checkCallArgs hρ hps i args h) fun pre hpre => ?_
  obtain ⟨vs, rfl, hvs, hr⟩ := hpre
  rw [Equiv.Sim.L.checkStoreBacks_vals, pure_bind]
  cases pend with
  | some why =>
    have e : (raiseRefused (some why) (vs.map ArgPre.val) : M Unit) = unsupported why := by
      clear hr
      induction vs with
      | nil => rfl
      | cons v vs ih => simp only [List.map_cons, raiseRefused]; exact ih (fun x hx => hvs x (List.mem_cons_of_mem _ hx))
    rw [e]; exact RSI.bind (RSI.throw (Rv := fun (_ _ : Unit) => False) _) fun _ _ h => h.elim
  | none =>
    rw [Equiv.Sim.L.raiseRefused_vals, pure_bind, chargeCopies_zero, pure_bind,
      Equiv.Sim.L.makeCopies_vals]
    exact K.aa_pure fun _ _ _ => ⟨hvs, hr⟩
end
end Equiv.Whole.UBFreeOracleIndepB

namespace Equiv.Whole.UBFreeOracleIndepB
open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM
section
variable [Who]

variable {A : List BlockId}

private theorem K.selfA_callResult {callee : Callee} {fty : FnTy} {args : List Arg} {tk : TailKind}
    {cc : Option CallConv} (hat : args.all (fun a => a.attrs == {}) = true) (vs : List Val)
    {v : Val} (hv : VAvoid A v) :
    SelfA A (VAvoid A) (callResult ⟨callee, fty, args, {}, {}, tk, {}, cc⟩ {} vs v : M Val) := by
  have e : (checkAttrsAll "call result" [{}, {}] {} v : M Val) = (do
      let v1 ← ValMd.applyPoison {} v
      let v2 ← ValMd.applyPoison {} v1
      ValMd.applyPoison {} v2) := by
    unfold checkAttrsAll
    simp [show ({} : ParamAttrs).unchecked = none from rfl, checkDeref,
      show ({} : ParamAttrs).derefBytes = 0 from rfl]
  simp only [callResult, Equiv.Sim.L.checkReturnedArgs_plain _ _ hat,
    Equiv.Sim.L.returnedArgsBad_plain _ _ hat, Bool.false_eq_true, ↓reduceIte, pure_bind,
    show ({} : CalleeLate).retdBad v = false from rfl, show ({} : CalleeLate).why? v = none from rfl,
    e, bind_assoc]
  exact SelfA.bind' (K.selfA_applyPoison hv) fun v1 h1 =>
    SelfA.bind' (K.selfA_applyPoison h1) fun v2 h2 =>
      SelfA.bind' (K.selfA_applyPoison h2) fun w hw => SelfA.pure' hw

/-- The end of `beginCall`'s callee arm, once the callee's attributes are plain: the target
refusal, or the arguments' evaluation, which give a call target whose arguments avoid `A`. -/
private theorem K.aa_beginTail (cfg : SemCfg) {m : Module} {fn : Func} {ρ : Env} (hρ : EnvAvoidL A fn ρ)
    {ps : List ParamAttrs} (hps : ∀ i, ps.getD i {} = {}) {args : List Arg}
    (h : ∀ a ∈ args, K.ArgOK fn a) (tr : Option String)
    (code : Code) (hcode : ∀ d, code = .decl d → NotMallocD m d) (pend : Option String)
    (k : List Val → M Unit) (hk : ∀ vs, k vs = pure ()) :
    SelfAA A (fun r => match r with
        | .inl t => CTAvoid A t ∧ ∀ d, t.code = .decl d → NotMallocD m d
        | .inr v => VAvoid A v)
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
  | some why =>
    refine K.aa_bind (K.aa_checkCallArgs hρ hps 0 args h) fun pre hpre => ?_
    obtain ⟨vs, rfl, _⟩ := hpre
    rw [Equiv.Sim.L.checkStoreBacks_vals, pure_bind]
    exact K.aa_throw _
  | none =>
    refine K.aa_bind (K.aa_evalCallArgs cfg hρ hps 0 args h pend) fun vs hvs => ?_
    rw [hk, pure_bind]
    exact K.aa_pure fun _ _ _ => ⟨hvs.1, hcode⟩

/-- The memory intrinsics' run at one configuration, on arguments that avoid `A` and end in the
non-volatile `i1 0` (`VolFalseC`): the intrinsic arm of `beginCall` at `cfg`. `intrExec_ok`
(`UBFreeOracleIndepBIntrX`) gives it at a `cfg` without the interpreter cap
(`cfg.bulkLimit = none`). -/
def IntrExecAt (cfg : SemCfg) : Prop :=
  ∀ (A : List BlockId) (i : Intrinsic) (args : List Val) (fty : FnTy),
    (i = .memcpy ∨ i = .memmove ∨ i = .memset) → (∀ v ∈ args, VAvoid A v) →
    args.getLast? = some (.int 1 (.val 0)) →
    SelfA A (VAvoid A) (Intrinsic.exec i args fty cfg : M Val)

/-- `BeginCallStmt` at one configuration (`BeginCallStmt = ∀ cfg, cfg.bulkLimit = none →
BeginCallAt cfg`). -/
def BeginCallAt (cfg : SemCfg) : Prop :=
  ∀ (m : Module) (A : List BlockId), Equiv.Corr.InF4L m → NoDynAllocL m →
    DeclAttrsNilL m →
    ∀ (fn : Func) (ρ : Env) (c : Call), fn ∈ m.funcs.toList → Equiv.Corr.callL4 false c = true →
      (∀ d, c.callee = .external d → NotMallocD m d) → VolFalseC c →
      EnvAvoidL A fn ρ → (∀ k, ArgvL fn k → Equiv.Corr.instUsesLoc k (.call c) = false) →
      SelfAA A (fun r => match r with
          | .inl t => CTAvoid A t ∧ ∀ d, t.code = .decl d → NotMallocD m d
          | .inr v => VAvoid A v)
        (beginCall cfg m fn ρ c : M (CallTarget ⊕ Val))

theorem beginCallStmt_iff :
    BeginCallStmt ↔ ∀ cfg : SemCfg, cfg.bulkLimit = none → BeginCallAt cfg := Iff.rfl

/-- **`beginCall` keeps the renaming invariant at `cfg`** (share K, `BeginCallStmt`), given the
memory intrinsics' run at `cfg` (`IntrExecAt`). The intrinsic arm evaluates plain arguments
(`opdL4`, no attributes), whose last is the literal `i1 0` (`VolFalseC`), and runs
`Intrinsic.exec` and `callResult`. A defined or external callee's attributes are plain (`InF4L`,
`DeclAttrsNilL`), so every refusal is decided before any memory write, and the call target carries
the evaluated arguments. -/
theorem beginCall_at (cfg : SemCfg) (hX : IntrExecAt cfg) : BeginCallAt cfg := by
  intro m A hm hd hdecl fn ρ c hfn hc hnm hvol hρ hu
  obtain ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ := c
  simp only [Equiv.Corr.callL4, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Option.isNone_iff_eq_none, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcal, hargs⟩, hat⟩, hra⟩, hmd⟩, hcc⟩, htk⟩, hva⟩, hps⟩, hret⟩, hin⟩ := hc
  subst hat hra hmd hcc
  have hat : args.all (fun a => a.attrs == {}) = true := by
    simp only [List.all_eq_true, beq_iff_eq]; exact fun a ha => (hargs a ha).2
  have hargs' : ∀ a ∈ args, K.ArgOK fn a := fun a ha => ⟨(hargs a ha).1.2, (hargs a ha).2,
    fun k hk => by
      have := hu k hk
      simp only [Equiv.Corr.instUsesLoc, Inst.opdTys, Call.opdTys, List.any_append, List.any_map,
        Bool.or_eq_false_iff, List.any_eq_false] at this
      simpa using this.2 a ha⟩
  cases callee with
  | intrinsic i =>
    have hi : i = .memcpy ∨ i = .memmove ∨ i = .memset := by
      cases i <;> simp at hcal ⊢
    have htb : (tk == TailKind.tail || tk == TailKind.musttail) = false := by
      simp only [decide_eq_true_eq] at hin
      rcases htk with rfl | ⟨rfl, _⟩ | rfl
      · decide
      · exact absurd rfl hin
      · decide
    have hsite : (args.map (·.attrs)).all (· == {}) = true := by simpa [List.all_map] using hat
    have hmis : abiMismatch (args.map (·.attrs)) {} [] {} fty.params.length = none := by
      simp only [abiMismatch]
      rw [Equiv.Sim.MemIntrSite.abiMismatchArgs_plain 0 _ (by
        simp only [List.all_eq_true] at hsite ⊢
        exact fun x hx => hsite x (List.mem_of_mem_take hx))]
      rfl
    have hrd := abiMismatchReads_none hmis
    have href := Equiv.Sim.MemIntrSite.argsRefusal_plain [] (fun _ => rfl) 0 args hat
    have hbv : args.any (·.attrs.byval.isSome) = false := by
      simp only [List.all_eq_true, beq_iff_eq] at hat
      exact List.any_eq_false.mpr fun a ha => by simp [hat a ha]
    have hR : (⟨.intrinsic i, fty, args, {}, {}, tk, {}, none⟩ : Call).intrinsicRefusal? = none := by
      simp only [List.all_eq_true, beq_iff_eq] at hat
      have h1 : args.any (fun a => a.attrs.writable || a.attrs.byval.isSome) = false :=
        List.any_eq_false.mpr fun a ha => by simp [hat a ha]
      have h2 : args.any (fun a => !a.attrs.initializes.isEmpty) = false :=
        List.any_eq_false.mpr fun a ha => by simp [hat a ha]
      simp only [Call.intrinsicRefusal?, Call.intrinsicWriteRefusal?, Call.refusal?, h1, h2]
      rfl
    simp only [beginCall, hrd, hmis, href, hbv, htb, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      hR, vaTailTag, pure_bind]
    refine K.aa_bind (K.aa_evalCallArgs cfg hρ (fun _ => rfl) 0 args hargs' none) fun vs hvs => ?_
    have hlast : vs.getLast? = some (.int 1 (.val 0)) := K.getLast_argV hvs.2 (hvol i rfl)
    refine K.aa_bind (SelfA.toAA (hX A i vs fty hi hvs.1 hlast)
      (Equiv.Ops.AddrsKeep.akeeps_intrinsicExec ..)) fun v hv => ?_
    refine K.aa_bind (SelfA.toAA (K.selfA_callResult hat vs hv)
      (Equiv.Ops.AddrsKeep.akeeps_callResult ..)) fun w hw => ?_
    exact K.aa_pure fun _ _ _ => hw
  | defined f =>
    simp only [beginCall, Callee.resolve, pure_bind]
    cases hg : m.funcs[f]? with
    | none =>
      simp only [codeTy, Module.func?, hg]
      exact K.aa_bind (P := fun _ => False) (K.aa_bind (P := fun _ => False)
        (K.aa_bind (P := fun _ => False) (K.aa_throw _) fun _ h => h.elim) fun _ h => h.elim)
        fun _ h => h.elim
    | some g =>
      have hgm : g ∈ m.funcs := Array.mem_of_getElem? hg
      have hpa := K.paramAttrs_of hm hgm
      have hgr := K.retAttrs_of hm hgm
      have hgv := K.varargs_of hm hgm
      simp only [codeTy, Code.paramAttrs, Code.retAttrs, Module.func?, hg, pure_bind]
      split
      · simp only [pure_bind, hg, hgr, hgv, Bool.false_eq_true, ↓reduceIte]
        have hps' : ∀ i, (g.paramAttrs.map ParamAttrs.valueChecks).getD i {} = {} := by
          intro i
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
          cases hi : g.paramAttrs[i]? with
          | none => rfl
          | some a => rw [hpa a (List.mem_of_getElem? hi)]; rfl
        have hsite : (args.map (·.attrs)).all (· == {}) = true := by simpa [List.all_map] using hat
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
        exact K.aa_beginTail cfg hρ hps' hargs' _ _ (fun _ h => by cases h) _ _ fun _ => by
          simp only [vaNoteCall, hgv, Bool.false_eq_true, ↓reduceIte]
      · simp only [pure_bind]
        refine K.aa_bind (K.aa_checkCallArgs hρ (fun _ => rfl) 0 args hargs') fun pre hpre => ?_
        obtain ⟨vs, rfl, _⟩ := hpre
        rw [Equiv.Sim.L.checkStoreBacks_vals, pure_bind]
        exact K.aa_throw _
  | indirect _ => simp at hcal
  | external d =>
    simp only [beginCall, Callee.resolve, pure_bind]
    cases hg : m.decls[d]? with
    | none =>
      simp only [codeTy, Module.decl?, hg]
      exact K.aa_bind (P := fun _ => False) (K.aa_bind (P := fun _ => False)
        (K.aa_bind (P := fun _ => False) (K.aa_throw _) fun _ h => h.elim) fun _ h => h.elim)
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
        have hgetD : ∀ {ps : List ParamAttrs}, (∀ x ∈ ps, x = {}) → ∀ i, ps.getD i {} = {} := by
          intro ps h i
          simp only [List.getD_eq_getElem?_getD]
          cases hi : ps[i]? with
          | none => rfl
          | some a => exact h a (List.mem_of_getElem? hi)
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
            · rw [(hargs' a (List.mem_of_mem_drop ha)).2.1]
          · exact hps'
        have hsite : (args.map (·.attrs)).all (· == {}) = true := by simpa [List.all_map] using hat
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
        split
        · refine K.aa_bind (K.aa_checkCallArgs hρ hpsV 0 args hargs') fun pre hpre => ?_
          obtain ⟨vs, rfl, _⟩ := hpre
          rw [Equiv.Sim.L.checkStoreBacks_vals, pure_bind]
          exact K.aa_throw _
        · refine K.aa_bind (K.aa_evalCallArgs cfg hρ hpsV 0 args hargs' _) fun vs hvs => ?_
          have hva' : vaNoteCall dc.ty (Code.decl d) args = (pure () : M Unit) := by
            unfold vaNoteCall; split <;> rfl
          rw [hva', pure_bind]
          exact K.aa_pure fun _ _ _ => ⟨hvs.1, fun d' h => by cases h; exact hnm d rfl⟩
      · simp only [pure_bind]
        refine K.aa_bind (K.aa_checkCallArgs hρ (fun _ => rfl) 0 args hargs') fun pre hpre => ?_
        obtain ⟨vs, rfl, _⟩ := hpre
        rw [Equiv.Sim.L.checkStoreBacks_vals, pure_bind]
        exact K.aa_throw _

/-- **`BeginCallStmt` at a `cfg` without the interpreter cap**, with no hypothesis
(`cfg.bulkLimit = none`, which holds at the final theorem's `SemCfg := {}`). -/
theorem beginCall_ok_nocap (cfg : SemCfg) (hb : cfg.bulkLimit = none) : BeginCallAt cfg :=
  beginCall_at cfg fun A i vs fty hi hvs hl => intrExec_ok cfg A i vs fty hb hi hvs hl

/-- **`BeginCallStmt`, closed**: with `cfg.bulkLimit = none` as a premise, `beginCall_ok_nocap`
proves it with no hypothesis. -/
theorem beginCall_closed : BeginCallStmt := fun cfg hb => beginCall_ok_nocap cfg hb
end
end Equiv.Whole.UBFreeOracleIndepB
