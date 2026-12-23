import Equiv.Whole.UBFreeOracleIndepBRun
import Equiv.Whole.UBFreeOracleIndepBAddrs
import Equiv.Whole.UBFreeOracleIndepBInit
import Equiv.Sim.LCfg

/-!
# Oracle independence (B): the `fnStep` dispatch

A function frame's step `fnStep cfg m fr` of an F4 module without dynamic allocation, from a frame
whose registers (but `@main`'s `argv`) avoid the argv blocks `A`, is blind to the layout under
`MemJ A ∧ AddrsA A` (`SelfAA`), and what it returns avoids `A` (`StepResAvoid m A`):

* `fnStep_selfAA (hI hJ hB hL)`: the dispatch: `InstStmt` for a non-call instruction,
  `BeginCallStmt` for a call, `JumpStmt` for a jump and `LeaveStmt` (lifted by
  `leave_selfAA`) for a `ret`.

The rest of `fnStep` is proved here:
* the lookups `m.func?` and `fn.block?` are `pure` or `illFormed`;
* an `alloca` is excluded by `NoDynAllocL` (`hasAllocaL fn = false`);
* the condition of `condBr`/`switch` is an `opdL` operand (`opdL4`: a constant avoids `A` by
  `AddrsA`, a register by `EnvAvoidL` since it is not `argv`), read by `asCond` (`pure` or UB);
* a `tail` call's `hideFrame` is the identity under `MemJ A`: no memory frame owns a block
  (`MemJ.noFrame`) and an F4 definition has no `byval` parameter (`funcL4`), so it changes nothing
  (`Equiv.Sim.L.run_hideFrame`, `St.hideMem_of_empty`);
* the callee's return attributes (`CallTarget.retAttrs`) are a lookup;
* the return value of `ret` is checked at F4's empty return attributes (`checkAttrs … {}`, as
  `selfA_checkAttrs_empty` for parameters);
* `unreachable` is UB, and `resume`, `indirectbr` and `invoke` are not F4 terminators (`termL4`).

`FnStepStmt` with `SelfA` and invariant `MemJ A` only is not provable: a `ret ptr @g` reads the
address table. The restatement at `SelfAA` with `NoWrapGepL`/`DeclAttrsNilL` is proved by
`fnStep_selfAA`. The suspended frame of a call is `FrameF4`: its site
is a `callL4` one, `copyCharge = 0` (no `byval`), and `calleeRet`/`calleeLate` are `{}` for an
F4 callee (`funcL4`, `DeclAttrsNilL`).

With `CFAvoid m A`, the frame's registers satisfy `EnvAvoidL A fn` (all levels
but `@main`'s `argv`, `ArgvL`), with `fn` the frame's function (`m.funcs[fr.fn]?`). No instruction
or terminator of an F4 block reads `argv` (`instUsesLoc_argv`/`termUsesLoc_argv`, from
`argvUnusedL`), which makes `condBr`/`switch`/`ret`
operands avoid `A` (`D.term_opd`); a call's external callee is not `malloc` (`NoDynAllocL.2`), and a
call target is `CTAvoidM` by `CTAvoidM.of`. A call's memory intrinsic is not
volatile (`VolFalseC`, from the module's `VolFalseL`), passed to `BeginCallStmt`.
-/

namespace Equiv.Whole.UBFreeOracleIndepB
open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM
set_option autoImplicit false

section
variable [Who] {A : List BlockId}

/-! ## The `SelfAA` kit (as share K's private one in `UBFreeOracleIndepBCtl`) -/

omit [Who] in
private theorem D.aa_pure {α : Type} {P : α → Prop} {a : α}
    (h : ∀ s : St, MemJ A s.mem → AddrsA A s.addrs → P a) : SelfAA A P (Pure.pure a : M α) := by
  intro o o' s s' l r t he hI hI' hs hx
  rw [run_pure] at hx; cases hx
  exact .inr (.inr ⟨_, _, run_pure _ _ _, ⟨rfl, h s hI.1 hI.2⟩, hs, hI, hI'⟩)

omit [Who] in
private theorem D.aa_throw {α : Type} {P : α → Prop} (e : Outcome) : SelfAA A P (throw e : M α) :=
  RSI.throw e

omit [Who] in
private theorem D.aa_bind {α β : Type} {P : α → Prop} {Q : β → Prop} {x : M α} {f : α → M β}
    (hx : SelfAA A P x) (hf : ∀ a, P a → SelfAA A Q (f a)) : SelfAA A Q (x >>= f) :=
  RSI.bind hx fun a _ h => h.1 ▸ hf a h.2

omit [Who] in
private theorem D.aa_mono {α : Type} {P Q : α → Prop} {x : M α} (h : SelfAA A P x)
    (hPQ : ∀ a, P a → Q a) : SelfAA A Q x :=
  RSI.mono h fun a _ h => ⟨h.1, hPQ a h.2⟩

omit [Who] in
private theorem D.aa_getAddrs : SelfAA A (AddrsA A) (getAddrs : M Addrs) := by
  intro o o' s s' l r t he hI hI' hs hx
  have h1 : ∀ s : St, (getAddrs : M Addrs).run o s = .ret [] (.ok s.addrs, s) := fun _ => rfl
  rw [h1] at hx; cases hx
  exact .inr (.inr ⟨.ok s'.addrs, s', h1 _, ⟨hs.addrs, hI.2⟩, hs, hI, hI'⟩)

omit [Who] in
mutual
private theorem D.fill_avoid (l : Leaves) (hp : PAvoid A l.ptr) : ∀ t : Ty, VAvoid A (Val.fill l t)
  | .void => .unit
  | .int w => .int _ _
  | .byte w => .byte _
  | .fp f => .int _ _
  | .ptr _ => .ptr _ hp
  | .vec n t => .vec _ fun v hv => by
      rw [List.eq_of_mem_replicate hv]; exact D.fill_avoid l hp t
  | .arr n t => .agg _ fun v hv => by
      rw [List.eq_of_mem_replicate hv]; exact D.fill_avoid l hp t
  | .struct _ ts => .agg _ (D.fillList_avoid l hp ts)
private theorem D.fillList_avoid (l : Leaves) (hp : PAvoid A l.ptr) :
    ∀ (ts : List Ty), ∀ v ∈ Val.fillList l ts, VAvoid A v
  | [] => by simp [Val.fillList]
  | t :: ts => fun v hv => by
    simp only [Val.fillList, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact D.fill_avoid l hp t
    · exact D.fillList_avoid l hp ts v hv
end

omit [Who] in
private theorem D.addrOf_avoid {x : Option Ptr} (h : ∀ p, x = some p → p.blk ∉ A) :
    SelfAA A (VAvoid A) (addrOf "global" x : M Val) := by
  cases x with
  | none => exact D.aa_throw _
  | some p =>
    exact D.aa_pure fun _ _ _ => .ptr _ (PAvoid.val (h p rfl))

omit [Who] in
private theorem D.globals_get {a : Addrs} (ha : AddrsA A a) (g : GlobalId) :
    ∀ p, a.globals[g]? = some p → p.blk ∉ A := fun p hp =>
  ha.globals p (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hp))

mutual
private theorem D.aa_constEval : ∀ c : Const, Equiv.Corr.constL4 c = true →
    SelfAA A (VAvoid A) (c.eval : M Val)
  | .int w k, _ => by rw [Const.eval_int]; exact D.aa_pure fun _ _ _ => .int _ _
  | .null as, _ => by
    rw [Const.eval_null]
    exact D.aa_pure fun _ _ ha => .ptr _ (PAvoid.val ha.null)
  | .poison t, _ => by
    rw [Const.eval_poison]
    exact D.aa_pure fun _ _ _ => D.fill_avoid _ (PAvoid.poison A) t
  | .undef t, _ => by
    rw [Const.eval_undef]
    exact D.aa_pure fun _ _ _ => D.fill_avoid _ (PAvoid.poison A) t
  | .zero t, _ => by
    rw [Const.eval_zero]
    exact D.aa_pure fun _ _ ha => D.fill_avoid _ (PAvoid.val ha.null) t
  | .global g as, _ => by
    rw [Const.eval]
    exact D.aa_bind D.aa_getAddrs fun a ha => D.addrOf_avoid (D.globals_get ha g)
  | .vec t cs, h => by
    simp only [Equiv.Corr.constL4, Bool.and_eq_true] at h
    rw [Const.eval]
    exact D.aa_bind (D.aa_constEvalList cs h.2) fun vs hvs => D.aa_pure fun _ _ _ => .vec _ hvs
  | .arr t cs, h => by
    simp only [Equiv.Corr.constL4, Bool.and_eq_true] at h
    rw [Const.eval]
    exact D.aa_bind (D.aa_constEvalList cs h.2) fun vs hvs => D.aa_pure fun _ _ _ => .agg _ hvs
  | .struct p cs, h => by
    cases p
    · simp only [Equiv.Corr.constL4] at h
      rw [Const.eval]
      exact D.aa_bind (D.aa_constEvalList cs h) fun vs hvs => D.aa_pure fun _ _ _ => .agg _ hvs
    · simp [Equiv.Corr.constL4] at h
  | .func _, h | .extern _, h | .blockaddr _ _, h => by simp [Equiv.Corr.constL4] at h
  | .bin .., h | .cast .., h | .gep .., h => by simp [Equiv.Corr.constL4] at h
private theorem D.aa_constEvalList : ∀ cs : List Const, Equiv.Corr.constL4L cs = true →
    SelfAA A (fun vs => ∀ v ∈ vs, VAvoid A v) (Const.evalList cs : M (List Val))
  | [], _ => by rw [Const.evalList]; exact D.aa_pure fun _ _ _ => by simp
  | c :: cs, h => by
    simp only [Equiv.Corr.constL4L, Bool.and_eq_true] at h
    rw [Const.evalList]
    exact D.aa_bind (D.aa_constEval c h.1) fun v hv =>
      D.aa_bind (D.aa_constEvalList cs h.2) fun vs hvs => D.aa_pure fun _ _ _ w hw => by
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hv
        · exact hvs w hw
end

/-- An F4 operand whose register, if any, avoids `A`. -/
private theorem D.aa_opdEval {ρ : Env} :
    ∀ o : Opd, (∀ l v, o = .loc l → ρ[l]? = some v → VAvoid A v) → Equiv.Corr.opdL4 o = true →
      SelfAA A (VAvoid A) (o.eval ρ : M Val)
  | .loc lvl, hρ, _ => by
    cases hv : ρ[lvl]? with
    | some v =>
      rw [Opd.eval_loc hv]
      exact D.aa_pure fun _ _ _ => hρ lvl v rfl hv
    | none =>
      simp only [Opd.eval, hv]
      exact D.aa_throw _
  | .const c, _, h => by rw [Opd.eval_const]; exact D.aa_constEval c h

omit [Who] in
/-- A terminator operand's register avoids `A`: the terminator does not read `@main`'s `argv`
(`termUsesLoc`). -/
private theorem D.term_opd {fn : Func} {ρ : Env} (h : EnvAvoidL A fn ρ) {t : Term}
    (hu : ∀ k, ArgvL fn k → Equiv.Corr.termUsesLoc k t = false) {o : Opd} {ty : Ty}
    (ho : (o, ty) ∈ t.opdTys .void) : ∀ l v, o = .loc l → ρ[l]? = some v → VAvoid A v := by
  rintro l v rfl hv
  refine h.get hv fun hk => ?_
  have h1 := hu l hk
  unfold Equiv.Corr.termUsesLoc at h1
  have h2 := List.any_eq_false.mp (Bool.or_eq_false_iff.mp h1).1 _ ho
  simp [Equiv.Corr.opdIsLoc] at h2

omit [Who] in
/-- A jump of a terminator that does not read `@main`'s `argv` does not read it either. -/
private theorem D.term_jump {fn : Func} {t : Term}
    (hu : ∀ k, ArgvL fn k → Equiv.Corr.termUsesLoc k t = false) {j : Jump} (hj : j ∈ t.jumps) :
    ∀ k, ArgvL fn k → j.args.any (Equiv.Corr.opdIsLoc k) = false := by
  intro k hk
  have h1 := hu k hk
  unfold Equiv.Corr.termUsesLoc at h1
  exact Bool.eq_false_iff.mpr (List.any_eq_false.mp (Bool.or_eq_false_iff.mp h1).2 j hj)

/-! ## The leaves of `fnStep` -/

omit [Who] in
private theorem D.aa_throwIF {α : Type} {P : α → Prop} (w : String) :
    SelfAA A P (throwIllFormed w : M α) :=
  RSI.throw _

omit [Who] in
private theorem D.aa_func? (m : Module) (f : FnId) :
    SelfAA A (fun fn => fn ∈ m.funcs) (m.func? f : M Func) := by
  unfold Module.func?
  split
  next fn h => exact D.aa_pure fun _ _ _ => Array.mem_of_getElem? h
  next => exact D.aa_throwIF _

omit [Who] in
private theorem D.aa_funcEq (m : Module) (f : FnId) :
    SelfAA A (fun fn => m.funcs[f]? = some fn) (m.func? f : M Func) := by
  unfold Module.func?
  split
  next fn h => exact D.aa_pure fun _ _ _ => h
  next => exact D.aa_throwIF _

omit [Who] in
private theorem D.aa_decl? (m : Module) (d : DeclId) :
    SelfAA A (fun _ => True) (m.decl? d : M Decl) := by
  unfold Module.decl?
  split
  · exact D.aa_pure fun _ _ _ => trivial
  · exact D.aa_throwIF _

omit [Who] in
private theorem D.aa_block? (fn : Func) (l : Label) :
    SelfAA A (fun b => b ∈ fn.blocks) (fn.block? l : M Block) := by
  unfold Func.block?
  split
  next b h => exact D.aa_pure fun _ _ _ => Array.mem_of_getElem? h
  next => exact D.aa_throwIF _

omit [Who] in
private theorem D.aa_retAttrs (m : Module) (t : CallTarget) :
    SelfAA A (fun _ => True) (t.retAttrs m : M ParamAttrs) := by
  unfold CallTarget.retAttrs Code.retAttrs
  split
  · exact D.aa_bind (D.aa_func? m _) fun _ _ => D.aa_pure fun _ _ _ => trivial
  · exact D.aa_bind (D.aa_decl? m _) fun _ _ => D.aa_pure fun _ _ _ => trivial
  · exact D.aa_pure fun _ _ _ => trivial

omit [Who] in
private theorem D.aa_asCond (w : Nat) (why : String) (v : Val) :
    SelfAA A (fun _ => True) (v.asCond w why : M (BitVec w)) := by
  unfold Val.asCond
  refine D.aa_bind (P := fun _ => True) ?_ fun x _ => ?_
  · unfold Val.asInt
    split
    · split
      · exact D.aa_pure fun _ _ _ => trivial
      · exact D.aa_throwIF _
    · exact D.aa_throwIF _
  · unfold PVal.getDefined
    split
    · exact D.aa_pure fun _ _ _ => trivial
    · exact RSI.throw _

omit [Who] in
/-- `ub` is a throw. -/
private theorem D.aa_ub {α : Type} {P : α → Prop} (why : String) : SelfAA A P (ub why : M α) :=
  RSI.throw _

omit [Who] in
/-- The memory of a state none of whose memory frames owns a block is unchanged by a hide or a
reveal (`St.hideMem`). -/
private theorem D.hideMem_id {s : St} (h : ∀ fr ∈ s.mem.frames, fr.blks = []) (b : Bool) :
    s.hideMem b = s.mem := by
  cases hf : s.mem.frames with
  | nil =>
    have h1 : s.mem.setFrameHidden b = s.mem := by
      unfold Mem.setFrameHidden; rw [hf]
    unfold St.hideMem
    simp only [h1]
    have h2 : (if b then s.mem.stack.tailAllocas s.acts else s.mem.stack.topBlks) = [] := by
      have hk : s.mem.stack.frames = [] := hf
      split
      · unfold Stack.tailAllocas; rw [hk]; split <;> rfl
      · unfold Stack.topBlks; rw [hk]
    rw [h2]; rfl
  | cons fr frs => exact St.hideMem_of_empty ⟨fr, frs, hf, h fr (by simp [hf])⟩ b

/-- **A `tail` call's hide is the identity** under `MemJ A`, for a function without `byval`
parameter. -/
private theorem D.aa_hideFrame {fn : Func} {ρ : Env} {h : Bool}
    (hb : fn.paramAttrs.all (·.byval.isNone) = true) :
    SelfAA A (fun _ => True) (hideFrame fn ρ h : M Unit) := by
  intro o o' s s' l r t he hI hI' hs hx
  have e : ∀ (o : Orc) (s : St), MemJ A s.mem →
      (hideFrame fn ρ h : M Unit).run o s = .ret [] (.ok (), s) := by
    intro o s hJ
    rw [Equiv.Sim.L.run_hideFrame hb, D.hideMem_id hJ.noFrame]
    rfl
  rw [e o s hI.1] at hx; cases hx
  exact .inr (.inr ⟨.ok (), s', e o' s' hI'.1, ⟨rfl, trivial⟩, hs, hI, hI'⟩)

/-- `checkAttrs` at the empty attributes (F4's), whatever the message: share C's
`selfA_checkAttrs_empty` (stated there at `"parameter"`). -/
private theorem D.selfA_checkAttrs_empty (what : String) {v : Val} (hv : VAvoid A v) :
    SelfA A (VAvoid A) (checkAttrs what {} v : M Val) := by
  have e : (checkAttrs what {} v : M Val) = ValMd.applyPoison {} v := by
    simp only [checkAttrs, show ParamAttrs.unchecked {} = none from rfl]
    simp
  rw [e]
  cases v with
  | vec vs =>
    simp only [ValMd.applyPoison]
    cases hv with
    | vec _ hvs =>
      refine SelfA.bind' (SelfA.mapM' (fun a ha => selfA_applyLeaf ha) vs hvs) fun ws hws => ?_
      exact SelfA.pure' (.vec _ hws)
  | _ => exact selfA_applyLeaf hv

private theorem D.aa_checkAttrs_empty (what : String) {v : Val} (hv : VAvoid A v) :
    SelfAA A (VAvoid A) (checkAttrs what {} v : M Val) :=
  (D.selfA_checkAttrs_empty what hv).toAA (Equiv.Ops.AddrsKeep.akeeps_checkAttrs what {} v)

/-! ## F4 facts -/

omit [Who] in
private theorem D.funcL4_of {m : Module} (hm : Equiv.Corr.InF4L m) {fn : Func} (hfn : fn ∈ m.funcs) :
    Equiv.Corr.funcL4 false fn = true := by
  have h := hm.1
  simp only [Equiv.Corr.bodyL4?, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem] at h
  exact h.2 fn hfn

omit [Who] in
private theorem D.retAttrs_of {m : Module} (hm : Equiv.Corr.InF4L m) {fn : Func} (hfn : fn ∈ m.funcs) :
    fn.retAttrs = {} := by
  have h := D.funcL4_of hm hfn
  simp only [Equiv.Corr.funcL4, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.2

omit [Who] in
private theorem D.byval_of {m : Module} (hm : Equiv.Corr.InF4L m) {fn : Func} (hfn : fn ∈ m.funcs) :
    fn.paramAttrs.all (·.byval.isNone) = true := by
  have h := D.funcL4_of hm hfn
  simp only [Equiv.Corr.funcL4, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  simp only [List.all_eq_true]
  intro x hx
  rw [h.1.1.2 x hx]; rfl

omit [Who] in
/-- A block of an F4 definition is an F4 block (at its own `hasAllocaL`). -/
private theorem D.blockL4_of {m : Module} (hm : Equiv.Corr.InF4L m) {fn : Func} (hfn : fn ∈ m.funcs)
    {b : Block} (hb : b ∈ fn.blocks) :
    b.insts.all (Equiv.Corr.instL4 false (Equiv.Corr.hasAllocaL fn)) = true ∧
      Equiv.Corr.termL4 b.term = true := by
  have h := D.funcL4_of hm hfn
  simp only [Equiv.Corr.funcL4, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨k, hk⟩ := Equiv.Corr.mem_zipIdx_of_mem (Array.mem_toList_iff.mpr hb)
  have h2 := h.1.2 _ hk
  simp only [Equiv.Corr.blockL4, Bool.and_eq_true] at h2
  exact ⟨h2.1.2, h2.2⟩

omit [Who] in
/-- An `opdL` operand (`condBr`'s, `switch`'s) is an `opdL4` one. -/
private theorem D.opdL4_of_opdL : ∀ o : Opd, Equiv.Corr.opdL o = true → Equiv.Corr.opdL4 o = true
  | .loc _, _ => rfl
  | .const (.int _ _), _ => rfl
  | .const (.undef (.int _)), _ => rfl
  | .const (.poison (.int _)), _ => rfl
  | .const (.undef (.ptr _)), h | .const (.undef (.void)), h | .const (.undef (.byte _)), h
  | .const (.undef (.fp _)), h | .const (.undef (.vec _ _)), h | .const (.undef (.arr _ _)), h
  | .const (.undef (.struct _ _)), h => by simp [Equiv.Corr.opdL] at h
  | .const (.poison (.ptr _)), h | .const (.poison (.void)), h | .const (.poison (.byte _)), h
  | .const (.poison (.fp _)), h | .const (.poison (.vec _ _)), h | .const (.poison (.arr _ _)), h
  | .const (.poison (.struct _ _)), h => by simp [Equiv.Corr.opdL] at h
  | .const (.null _), h | .const (.zero _), h | .const (.global _ _), h | .const (.vec _ _), h
  | .const (.arr _ _), h | .const (.struct _ _), h | .const (.func _), h | .const (.extern _), h
  | .const (.blockaddr _ _), h | .const (.bin ..), h | .const (.cast ..), h
  | .const (.gep ..), h => by simp [Equiv.Corr.opdL] at h

/-- `leave` (share J's `leave_selfAA`) with `StepResAvoid` as its postcondition. -/
private theorem D.aa_leave (hL : LeaveStmt) {m : Module} (hm : Equiv.Corr.InF4L m)
    (hd : NoDynAllocL m) {fn : Func} {ρ : Env} {r : Ret} (hfn : fn ∈ m.funcs.toList)
    (hρ : EnvAvoidL A fn ρ) (hr : RetAvoid A r) :
    SelfAA A (StepResAvoid m A) (leave fn ρ r : M StepRes) :=
  D.aa_mono (leave_selfAA hL m A hm hd fn ρ r hfn hρ hr) fun x hx => by
    rcases x with f | r | ⟨t, f⟩ <;> exact hx

/-! ## The suspended frame of a call is `FrameF4` -/

omit [Who] in
/-- An F4 call site (`callL4`): no function, return or argument attributes, no metadata. -/
private theorem D.site_of_callL4 {c : Call} (h : Equiv.Corr.callL4 false c = true) :
    c.attrs = {} ∧ c.retAttrs = {} ∧ c.md = {} ∧ ∀ a ∈ c.args, a.attrs = {} := by
  simp only [Equiv.Corr.callL4, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, fun a ha => (h.1.1.1.1.1.1.1.1.1.2 a ha).2⟩

omit [Who] in
private theorem D.byvalBytes_zero (cost : FrameCost) :
    ∀ (ps : List ParamAttrs), (∀ a ∈ ps, a = {}) → ∀ n,
      ps.foldl (fun n a => n + (a.byval.map fun t => cost.alloca true t.allocSize).getD 0) n = n
  | [], _, _ => rfl
  | a :: as, h, n => by
    rw [List.foldl_cons, h a List.mem_cons_self]
    exact D.byvalBytes_zero cost as (fun b hb => h b (List.mem_cons_of_mem _ hb)) _

omit [Who] in
/-- An F4 call site charges no `byval` copy. -/
private theorem D.copyCharge_zero {c : Call} (cfg : SemCfg) (h : ∀ a ∈ c.args, a.attrs = {}) :
    c.copyCharge cfg = 0 := by
  unfold Call.copyCharge byvalBytes
  exact D.byvalBytes_zero _ _ (fun a ha => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha; exact h x hx) 0

omit [Who] in
private theorem D.returnedParams_nil (t : FnTy) (args : List Val) :
    ∀ (ps : List ParamAttrs) (i : Nat), (∀ a ∈ ps, a = {}) → returnedParams t args ps i = []
  | [], _, _ => rfl
  | a :: as, i, h => by
    rw [returnedParams, h a List.mem_cons_self]
    exact D.returnedParams_nil t args as (i + 1) (fun b hb => h b (List.mem_cons_of_mem _ hb))

omit [Who] in
private theorem D.paramAttrs_of {m : Module} (hm : Equiv.Corr.InF4L m) {fn : Func}
    (hfn : fn ∈ m.funcs) : ∀ a ∈ fn.paramAttrs, a = {} := by
  have h := D.funcL4_of hm hfn
  simp only [Equiv.Corr.funcL4, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2

omit [Who] in
/-- An F4 callee makes no late claims: no `returned` parameter (`funcL4`, `DeclAttrsNilL`), no
`noalias` result (`funcL4`). -/
private theorem D.calleeLate_empty {m : Module} (hm : Equiv.Corr.InF4L m) (hde : DeclAttrsNilL m)
    {site : Bool} (hsite : site = false) (args : List Val) (code : Code) :
    CalleeLate.of m args site code = {} := by
  subst hsite
  unfold CalleeLate.of
  split
  · split
    · rename_i fn hf
      have hfn : fn ∈ m.funcs := Array.mem_of_getElem? hf
      rw [D.returnedParams_nil _ _ _ _ (D.paramAttrs_of hm hfn), D.retAttrs_of hm hfn]; rfl
    · rfl
  · split
    · rename_i dc hd
      have := hde dc (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hd))
      rw [D.returnedParams_nil _ _ _ _ this.1]; rfl
    · rfl
  · rfl

omit [Who] in
/-- An F4 callee's return attributes are empty (`funcL4`, `DeclAttrsNilL`). -/
private theorem D.aa_retAttrs_empty {m : Module} (hm : Equiv.Corr.InF4L m) (hde : DeclAttrsNilL m)
    (t : CallTarget) : SelfAA A (fun r => r = {}) (t.retAttrs m : M ParamAttrs) := by
  unfold CallTarget.retAttrs Code.retAttrs
  split
  · exact D.aa_bind (D.aa_func? m _) fun _ hfn => D.aa_pure fun _ _ _ => D.retAttrs_of hm hfn
  · unfold Module.decl?
    split
    · rename_i dc hd
      have := hde dc (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hd))
      exact D.aa_bind (D.aa_pure (P := fun d => d.retAttrs = {}) fun _ _ _ => this.2)
        fun _ h => D.aa_pure fun _ _ _ => h
    · exact D.aa_bind (D.aa_throwIF _) fun _ h => D.aa_pure fun _ _ _ => (h : _ = _)
  · exact D.aa_pure fun _ _ _ => rfl

/-! ## Share D -/

/-- **Share D: the `fnStep` dispatch** keeps `MemJ A ∧ AddrsA A`, is blind to the layout, and its
result avoids `A`: `FnStepStmt` at `SelfAA`, from shares I, J, K and L as hypotheses. -/
theorem fnStep_selfAA (hI : InstStmt) (hJ : JumpStmt) (hB : BeginCallStmt) (hL : LeaveStmt) :
    FnStepStmt := by
  intro cfg hbl m A hm hd hg hde hv fr hfr
  unfold fnStep
  refine D.aa_bind (D.aa_funcEq m fr.fn) fun fn hfe => ?_
  refine D.aa_bind (D.aa_block? fn fr.blk) fun b hb => ?_
  have hfn : fn ∈ m.funcs := Array.mem_of_getElem? hfe
  have hfnL : fn ∈ m.funcs.toList := Array.mem_toList_iff.mpr hfn
  have hbL : b ∈ fn.blocks.toList := Array.mem_toList_iff.mpr hb
  have hρ : EnvAvoidL A fn fr.env := hfr.1 fn hfe
  -- the frame keeps its function, so a new register file of `fn` is the frame's
  have henv : ∀ ρ', EnvAvoidL A fn ρ' → ∀ fn', m.funcs[fr.fn]? = some fn' → EnvAvoidL A fn' ρ' :=
    fun ρ' h fn' h' => by rw [hfe] at h'; cases h'; exact h
  have hna : Equiv.Corr.hasAllocaL fn = false := hd.1 fn hfnL
  have htu := termUsesLoc_argv hm hfnL hbL
  obtain ⟨hins, hterm⟩ := D.blockL4_of hm hfn hb
  rw [hna] at hins
  split
  · -- a call
    rename_i c hc
    have hcin : Inst.call c ∈ b.insts := List.mem_of_getElem? hc
    have hcall : Equiv.Corr.callL4 false c = true := by
      have := List.all_eq_true.mp hins _ hcin
      simpa [Equiv.Corr.instL4] using this
    have hs := D.site_of_callL4 hcall
    refine D.aa_bind (hB cfg hbl m A hm hd hde fn fr.env c hfnL hcall (hd.2 fn hfnL b hbL c hcin)
      (hv fn hfnL b hbL c hcin) hρ
      (instUsesLoc_argv hm hfnL hbL hcin)) fun r hr => ?_
    split
    · rename_i v
      exact D.aa_pure fun _ _ _ => ⟨henv _ (hρ.push hr), hfr.2⟩
    · rename_i tgt
      dsimp only
      split
      · exact D.aa_bind (D.aa_hideFrame (D.byval_of hm hfn)) fun _ _ =>
          D.aa_bind (D.aa_retAttrs_empty hm hde tgt) fun cr hcr => D.aa_pure fun _ _ _ =>
            ⟨CTAvoidM.of hr.1 hr.2, henv _ hρ, hr.1, (by intro _ _ h; cases h), hs.1, hs.2.1,
              hs.2.2.1, hs.2.2.2, D.copyCharge_zero cfg hs.2.2.2, hcr, D.calleeLate_empty hm hde (by rw [hs.2.1]) _ _⟩
      · exact D.aa_bind (D.aa_retAttrs_empty hm hde tgt) fun cr hcr => D.aa_pure fun _ _ _ =>
          ⟨CTAvoidM.of hr.1 hr.2, henv _ hρ, hr.1, (by intro _ _ h; cases h), hs.1, hs.2.1,
            hs.2.2.1, hs.2.2.2, D.copyCharge_zero cfg hs.2.2.2, hcr, D.calleeLate_empty hm hde (by rw [hs.2.1]) _ _⟩
  · -- an `alloca`: excluded by `NoDynAllocL`
    rename_i t cw count align sd hc
    exfalso
    have : Equiv.Corr.hasAllocaL fn = true := by
      simp only [Equiv.Corr.hasAllocaL, List.any_eq_true]
      exact ⟨b, hbL, _, List.mem_of_getElem? hc, rfl⟩
    rw [hna] at this; cases this
  · -- a non-call, non-`alloca` instruction: share I
    rename_i i hnc _ hc
    have hiin : i ∈ b.insts := List.mem_of_getElem? hc
    have hiL : Equiv.Corr.instL4 false false i = true := List.all_eq_true.mp hins _ hiin
    have hgep : gepOkL i = true := hg fn hfnL b hbL i hiin
    have hx := D.aa_bind (hI cfg m A hm hd fn fr.blk fr.env i hfnL hiL
      (fun c h => hnc c h) hgep hρ (instUsesLoc_argv hm hfnL hbL hiin)) fun v hv =>
        D.aa_pure (A := A) (P := StepResAvoid m A)
          (a := (.inl (.fn { fr with pc := fr.pc + 1, env := fr.env.push v }) : StepRes))
          fun _ _ _ => ⟨henv _ (hρ.push hv), hfr.2⟩
    simpa only [bind_assoc, pure_bind] using hx
  · -- the terminator
    dsimp only
    split
    next j ht =>
      rw [ht] at hterm htu
      have hj : Equiv.Corr.jumpL4 j = true := by simpa [Equiv.Corr.termL4] using hterm
      exact D.aa_bind (hJ m A hm fn fr fr.env [] [] j hfe hj hρ
          (D.term_jump htu (by simp [Term.jumps])) (by simp) (by simp))
        fun f hf => D.aa_pure fun _ _ _ => hf
    next c j1 j2 ht =>
      rw [ht] at hterm htu
      simp only [Equiv.Corr.termL4, Bool.and_eq_true] at hterm
      refine D.aa_bind (D.aa_opdEval c (D.term_opd hρ htu (ty := .int 1) (by simp [Term.opdTys]))
        (D.opdL4_of_opdL c hterm.1.1)) fun v _ => ?_
      refine D.aa_bind (D.aa_asCond 1 _ v) fun cv _ => ?_
      have hj : Equiv.Corr.jumpL4 (if (cv == 1#1) = true then j1 else j2) = true := by
        split
        · exact hterm.1.2
        · exact hterm.2
      have hjm : (if (cv == 1#1) = true then j1 else j2) ∈ (Term.condBr c j1 j2).jumps := by
        split <;> simp [Term.jumps]
      exact D.aa_bind (hJ m A hm fn fr fr.env [] [] _ hfe hj hρ (D.term_jump htu hjm)
          (by simp) (by simp))
        fun f hf => D.aa_pure fun _ _ _ => hf
    next w c dflt cases ht =>
      rw [ht] at hterm htu
      simp only [Equiv.Corr.termL4, Bool.and_eq_true, List.all_eq_true] at hterm
      refine D.aa_bind (D.aa_opdEval c (D.term_opd hρ htu (ty := .int w) (by simp [Term.opdTys]))
        (D.opdL4_of_opdL c hterm.1.1)) fun v _ => ?_
      refine D.aa_bind (D.aa_asCond w _ v) fun cv _ => ?_
      have hj : Equiv.Corr.jumpL4 (((cases.find? (·.1 == cv)).map (·.2)).getD dflt) = true := by
        cases hf : cases.find? (·.1 == cv) with
        | none => exact hterm.1.2
        | some p => exact hterm.2 p (List.mem_of_find?_eq_some hf)
      have hjm : ((cases.find? (·.1 == cv)).map (·.2)).getD dflt ∈
          (Term.switch w c dflt cases).jumps := by
        cases hf : cases.find? (·.1 == cv) with
        | none => simp [Term.jumps]
        | some p =>
          simp only [Term.jumps, Option.map_some, Option.getD_some, List.mem_cons, List.mem_map]
          exact .inr ⟨p, List.mem_of_find?_eq_some hf, rfl⟩
      exact D.aa_bind (hJ m A hm fn fr fr.env [] [] _ hfe hj hρ (D.term_jump htu hjm)
          (by simp) (by simp))
        fun f hf => D.aa_pure fun _ _ _ => hf
    next ht =>
      exact D.aa_leave hL hm hd hfnL hρ (.unit)
    next o ht =>
      rw [ht] at hterm htu
      have ho : Equiv.Corr.opdL4 o = true := by simpa [Equiv.Corr.termL4] using hterm
      refine D.aa_bind (D.aa_opdEval o (D.term_opd hρ htu (ty := .void) (by simp [Term.opdTys]))
        ho) fun v hv => ?_
      rw [D.retAttrs_of hm hfn]
      exact D.aa_bind (D.aa_checkAttrs_empty _ hv) fun w hw => D.aa_leave hL hm hd hfnL hρ hw
    next ht =>
      exact D.aa_ub _
    all_goals
      rename_i ht
      rw [ht] at hterm
      simp [Equiv.Corr.termL4] at hterm

end

end Equiv.Whole.UBFreeOracleIndepB
