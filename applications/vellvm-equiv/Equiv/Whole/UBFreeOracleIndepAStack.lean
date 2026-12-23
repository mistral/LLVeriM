import Equiv.Whole.UBFreeOracleIndepAReachResume
import Equiv.Whole.UBFreeOracleIndepAEnvCase

/-!
# `ResumeF4Stmt`, by a second `ReachL` induction

`UBFreeOracleIndepAReachResume`'s `fnResumeCase_of` takes the named hypothesis
`UBFreeOracleIndepAReachResume.ResumeF4Stmt`: at a reached `.ret r (.fn fr :: st)`, the caller `fr`
is `FrameF4` and `r` is not an unwind. This file proves it, and changes no definition.

* `StackOkL x` (on the machine state): every suspended function frame is `FrameF4`
  (`SuspF4`), and a returned result is not an unwind.
* `stackOkL_of_reach`: `StackOkL` along `ReachL`, by induction:

| step | why `StackOkL` is kept |
|---|---|
| set-up (`rootStack`) | one environment frame, no function frame |
| `init` | the stack is unchanged |
| `fnStep` (`rets_fnStep`) | a call suspends `{fr with k := .inst, site := c, ..}`: `FrameF4` for a `callL4` site (`site_of_callL4`, `copyCharge_zero`, `retAttrs` and `CalleeLate` empty in F4); a return is `leave … (.ret v)`; `resume`/`invoke` are not F4 terminators (`termL4`) |
| `envStep` (`rets_envStep`) | `DeclsBuiltin`: only the built-in arm runs, which returns a value, itself or `beginExit`; exit processing returns a value or suspends an environment frame |
| `fnResume`, `EnvFrame.resume` (`rets_fnResume`, `rets_envResume`) | the result is not an unwind (IH), so both return `.inl` |

* `resumeF4_of_reach : ResumeF4Stmt`, no `sorry`.
-/

namespace Equiv.Whole.UBFreeOracleIndepAStack

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole Equiv.Whole.UBFreeOracleIndepARoute
  Equiv.Whole.UBFreeOracleIndepAReach Equiv.Whole.UBFreeOracleIndepAReachInit
  Equiv.Whole.UBFreeOracleIndepAReachResume
open Equiv.Whole.UBFreeOracleIndepB (FrameF4 DeclAttrsNilL)

set_option autoImplicit false

/-! ## The invariant -/

/-- A suspended machine frame of F4's shape: a function frame is `FrameF4`; an environment frame
is unconstrained. -/
def SuspF4 : CallFrame → Prop
  | .fn fr => FrameF4 fr
  | .env _ => True

/-- **The machine stack of an F4 run**: every suspended frame is `SuspF4`, and a result being
returned is not an unwind. -/
def StackOkL : MState CallTarget CallFrame Ret → Prop
  | .call _ st => ∀ c ∈ st, SuspF4 c
  | .exec _ st => ∀ c ∈ st, SuspF4 c
  | .ret r st => (∀ c ∈ st, SuspF4 c) ∧ ∀ e, r ≠ .unwind e

/-- What a frame step may return in an F4 run: a returned result is not an unwind, and a call
suspends a `SuspF4` frame. -/
def StepOk : StepRes → Prop
  | .inl _ => True
  | .inr (.inl r) => ∀ e, r ≠ .unwind e
  | .inr (.inr (_, f)) => SuspF4 f

theorem rets_mono {α : Type} {P Q : α → Prop} {x : M α} (h : Rets P x)
    (hPQ : ∀ a, P a → Q a) : Rets Q x :=
  fun o s l a s1 hr => hPQ a (h o s l a s1 hr)

/-! ## F4 facts (as `UBFreeOracleIndepBFnStep`'s private `D.*`) -/

theorem funcL4_of {m : Module} (hm : Equiv.Corr.InF4L m) {fn : Func} (hfn : fn ∈ m.funcs) :
    Equiv.Corr.funcL4 false fn = true := by
  have h := hm.1
  simp only [Equiv.Corr.bodyL4?, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem] at h
  exact h.2 fn hfn

theorem retAttrs_of {m : Module} (hm : Equiv.Corr.InF4L m) {fn : Func} (hfn : fn ∈ m.funcs) :
    fn.retAttrs = {} := by
  have h := funcL4_of hm hfn
  simp only [Equiv.Corr.funcL4, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.2

theorem paramAttrs_of {m : Module} (hm : Equiv.Corr.InF4L m) {fn : Func}
    (hfn : fn ∈ m.funcs) : ∀ a ∈ fn.paramAttrs, a = {} := by
  have h := funcL4_of hm hfn
  simp only [Equiv.Corr.funcL4, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2

/-- A block of an F4 definition is an F4 block (at its own `hasAllocaL`). -/
theorem blockL4_of {m : Module} (hm : Equiv.Corr.InF4L m) {fn : Func} (hfn : fn ∈ m.funcs)
    {b : Block} (hb : b ∈ fn.blocks) :
    b.insts.all (Equiv.Corr.instL4 false (Equiv.Corr.hasAllocaL fn)) = true ∧
      Equiv.Corr.termL4 b.term = true := by
  have h := funcL4_of hm hfn
  simp only [Equiv.Corr.funcL4, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨k, hk⟩ := Equiv.Corr.mem_zipIdx_of_mem (Array.mem_toList_iff.mpr hb)
  have h2 := h.1.2 _ hk
  simp only [Equiv.Corr.blockL4, Bool.and_eq_true] at h2
  exact ⟨h2.1.2, h2.2⟩

/-- An F4 call site (`callL4`): no function, return or argument attributes, no metadata. -/
theorem site_of_callL4 {ha : Bool} {c : Call} (h : Equiv.Corr.callL4 ha c = true) :
    c.attrs = {} ∧ c.retAttrs = {} ∧ c.md = {} ∧ ∀ a ∈ c.args, a.attrs = {} := by
  simp only [Equiv.Corr.callL4, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2,
    fun a ha => (h.1.1.1.1.1.1.1.1.1.2 a ha).2⟩

theorem byvalBytes_zero (cost : FrameCost) :
    ∀ (ps : List ParamAttrs), (∀ a ∈ ps, a = {}) → ∀ n,
      ps.foldl (fun n a => n + (a.byval.map fun t => cost.alloca true t.allocSize).getD 0) n = n
  | [], _, _ => rfl
  | a :: as, h, n => by
    rw [List.foldl_cons, h a List.mem_cons_self]
    exact byvalBytes_zero cost as (fun b hb => h b (List.mem_cons_of_mem _ hb)) _

/-- An F4 call site charges no `byval` copy. -/
theorem copyCharge_zero {c : Call} (cfg : SemCfg) (h : ∀ a ∈ c.args, a.attrs = {}) :
    c.copyCharge cfg = 0 := by
  unfold Call.copyCharge byvalBytes
  exact byvalBytes_zero _ _ (fun a ha => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha; exact h x hx) 0

theorem returnedParams_nil (t : FnTy) (args : List Val) :
    ∀ (ps : List ParamAttrs) (i : Nat), (∀ a ∈ ps, a = {}) → returnedParams t args ps i = []
  | [], _, _ => rfl
  | a :: as, i, h => by
    rw [returnedParams, h a List.mem_cons_self]
    exact returnedParams_nil t args as (i + 1) (fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- An F4 callee makes no late claims. -/
theorem calleeLate_empty {m : Module} (hm : Equiv.Corr.InF4L m) (hde : DeclAttrsNilL m)
    {site : Bool} (hsite : site = false) (args : List Val) (code : Code) :
    CalleeLate.of m args site code = {} := by
  subst hsite
  unfold CalleeLate.of
  split
  · split
    · rename_i fn hf
      have hfn : fn ∈ m.funcs := Array.mem_of_getElem? hf
      rw [returnedParams_nil _ _ _ _ (paramAttrs_of hm hfn), retAttrs_of hm hfn]; rfl
    · rfl
  · split
    · rename_i dc hd
      have := hde dc (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hd))
      rw [returnedParams_nil _ _ _ _ this.1]; rfl
    · rfl
  · rfl

section
variable [Who]

omit [Who] in
theorem rets_func? (m : Module) (f : FnId) : Rets (· ∈ m.funcs) (m.func? f : M Func) := by
  unfold Module.func?
  split
  · rename_i fn hf; exact Rets.pure (Array.mem_of_getElem? hf)
  · exact Rets.throw _

omit [Who] in
theorem rets_block? (fn : Func) (l : Label) : Rets (· ∈ fn.blocks) (fn.block? l : M Block) := by
  unfold Func.block?
  split
  · rename_i b hb; exact Rets.pure (Array.mem_of_getElem? hb)
  · exact Rets.throw _

omit [Who] in
/-- An F4 callee's return attributes are empty. -/
theorem rets_retAttrs {m : Module} (hm : Equiv.Corr.InF4L m) (hde : DeclAttrsNilL m)
    (t : CallTarget) : Rets (fun r => r = {}) (t.retAttrs m : M ParamAttrs) := by
  unfold CallTarget.retAttrs Code.retAttrs
  split
  · exact Rets.bind_of (rets_func? m _) fun _ hfn => Rets.pure (retAttrs_of hm hfn)
  · unfold Module.decl?
    split
    · rename_i dc hd
      have := hde dc (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hd))
      simp only [pure_bind]
      exact Rets.pure this.2
    · exact Rets.bind_of (Q := fun _ => False) (Rets.throw _) fun _ h => h.elim
  · exact Rets.pure rfl

/-- `leave` returns the result it is given. -/
theorem rets_leave (fn : Func) (ρ : Env) (r : Ret) :
    Rets (fun y : StepRes => y = .inr (.inl r)) (leave fn ρ r : M StepRes) := by
  unfold leave
  repeat (first
    | exact Rets.throw _
    | exact Rets.pure rfl
    | (refine Rets.bind fun _ => ?_)
    | split
    | (dsimp only))

/-- The `.inl` arms of a frame step: whatever they run, they continue the frame. -/
macro "inl_walk" : tactic => `(tactic| repeat (first
    | exact Rets.throw _
    | exact Rets.pure trivial
    | (refine Rets.bind fun _ => ?_)
    | split
    | (dsimp only)))

/-- **An F4 frame step** returns no unwind, and a call suspends an F4 frame. -/
theorem rets_fnStep (cfg : SemCfg) {m : Module} (hm : Equiv.Corr.InF4L m) (hde : DeclAttrsNilL m)
    (fr : FnFrame) : Rets StepOk (fnStep cfg m fr : M StepRes) := by
  unfold fnStep
  refine Rets.bind_of (rets_func? m fr.fn) fun fn hfn => ?_
  refine Rets.bind_of (rets_block? fn fr.blk) fun b hb => ?_
  obtain ⟨hins, hterm⟩ := blockL4_of hm hfn hb
  dsimp only
  split
  · -- a call
    rename_i c hc
    have hcin : Inst.call c ∈ b.insts := List.mem_of_getElem? hc
    have hcall : Equiv.Corr.callL4 (Equiv.Corr.hasAllocaL fn) c = true := by
      have := List.all_eq_true.mp hins _ hcin
      simpa [Equiv.Corr.instL4] using this
    obtain ⟨hsa, hsr, hmd, harg⟩ := site_of_callL4 hcall
    refine Rets.bind fun r => ?_
    split
    · exact Rets.pure trivial
    · rename_i tgt
      split
      all_goals
        first
        | (refine Rets.bind_of (rets_retAttrs hm hde tgt) fun cr hcr => Rets.pure ?_)
        | (refine Rets.bind fun _ => Rets.bind_of (rets_retAttrs hm hde tgt) fun cr hcr =>
            Rets.pure ?_)
        exact ⟨(by intro _ _ h; cases h), hsa, hsr, hmd, harg, copyCharge_zero cfg harg, hcr,
          calleeLate_empty hm hde (by rw [hsr]) _ _⟩
  · -- an `alloca`
    inl_walk
  · -- another instruction
    inl_walk
  · -- the terminator
    split
    next => inl_walk
    next => inl_walk
    next => inl_walk
    next => exact rets_mono (rets_leave fn _ _) fun y hy => by subst hy; intro e h; cases h
    next o ht =>
      refine Rets.bind fun v => ?_
      refine Rets.bind fun w => ?_
      exact rets_mono (rets_leave fn _ _) fun y hy => by subst hy; intro e h; cases h
    next => exact Rets.throw _
    all_goals
      rename_i ht
      rw [ht] at hterm
      simp [Equiv.Corr.termL4] at hterm

/-- A walk proving `StepOk` of every returned value. -/
macro "ok_walk" : tactic => `(tactic| repeat (first
    | exact Rets.throw _
    | exact Rets.pure (by simp [StepOk, SuspF4])
    | (refine Rets.bind fun _ => ?_)
    | split
    | (dsimp only)))

omit [Who] in
/-- Exit processing returns the entry function's value, or suspends an environment frame for a
handler. -/
theorem rets_exitStep (m : Module) (e : EnvFrame) (how : EnvExit) :
    Rets StepOk (exitStep m e how : M StepRes) := by
  unfold exitStep
  ok_walk

/-- **An F4 environment step** (`DeclsBuiltin`: only the built-in arm runs) returns no unwind,
and suspends only an environment frame. -/
theorem rets_envStep (cfg : SemCfg) {m : Module} (hdb : Equiv.Corr.DeclsBuiltin m)
    (e : EnvFrame) : Rets StepOk (envStep cfg m e : M StepRes) := by
  unfold envStep
  cases he : e.exit with
  | some how => exact rets_exitStep m e how
  | none =>
    dsimp only
    cases hd : m.decls[e.decl]? with
    | none =>
      have : m.decl? e.decl = throwIllFormed "call: no such declaration" := by
        unfold Module.decl?; rw [hd]
      rw [this]
      exact Rets.bind_of (Q := fun _ => False) (Rets.throw _) fun _ h => h.elim
    | some dc =>
      obtain ⟨f, hb, -⟩ := hdb _ _ hd
      have : m.decl? e.decl = pure dc := by unfold Module.decl?; rw [hd]
      rw [this, pure_bind, hb]
      dsimp only
      repeat (first
        | exact Rets.throw _
        | exact Rets.pure (by simp [StepOk])
        | exact rets_mono (UBFreeOracleIndepAEnvCase.rets_beginExit _ _)
            fun y hy => by subst hy; trivial
        | (refine Rets.bind fun _ => ?_)
        | split
        | (dsimp only))

/-- A walk proving that every returned value continues a frame. -/
macro "inl_ret_walk" : tactic => `(tactic| repeat (first
    | exact Rets.throw _
    | contradiction
    | exact Rets.pure ⟨_, rfl⟩
    | (refine Rets.bind fun _ => ?_)
    | split
    | (dsimp only)))

/-- A value returned to a function frame continues it. -/
theorem rets_fnResume (m : Module) (fr : FnFrame) (v : Val) :
    Rets (fun y : CallFrame ⊕ Ret => ∃ c, y = .inl c) (fnResume m fr (.ret v) : M _) := by
  unfold fnResume
  inl_ret_walk

omit [Who] in
/-- A value returned to an environment frame continues it. -/
theorem rets_envResume (e : EnvFrame) (v : Val) :
    Rets (fun y : CallFrame ⊕ Ret => ∃ c, y = .inl c) (EnvFrame.resume e (.ret v) : M _) := by
  unfold EnvFrame.resume
  inl_ret_walk

end

/-! ## The induction -/

/-- **`StackOkL` along `ReachL`**: in an F4 run, every suspended function frame is `FrameF4`, and
no unwind is ever returned. -/
theorem stackOkL_of_reach {m : Module} {f : FnId} {args : M (List Val)} {o : Orc}
    (hC : InSetting m f args o) {x : MCfg} (hx : ReachL m f args o x) : StackOkL x.1 := by
  have hm := inF4L_of_setting hC
  obtain ⟨p, file, hs, hst, -⟩ := hC
  have hde : DeclAttrsNilL m := UBFreeOracleIndepB.declAttrsNilL_of_setting hs
  obtain ⟨hp4, -, hc, -, -⟩ := hs
  have hdb : Equiv.Corr.DeclsBuiltin m :=
    Equiv.Corr.declsBuiltin_of_corr hc.1 (Equiv.Corr.lower_F4 p hp4)
  induction hx with
  | start h => simp [StackOkL, rootStack, SuspF4]
  | @step x x' l hx hmt ih =>
    letI : Who := Who.main
    have h := machineT_inl hmt
    obtain ⟨c, s⟩ := x
    obtain ⟨c', s'⟩ := x'
    simp only at h ih ⊢
    match c, h with
    | .call cc st, h =>
      obtain ⟨_, -, he⟩ := run_map_ok h
      cases he
      exact ih
    | .exec (.fn fr) st, h =>
      obtain ⟨y, h1, he⟩ := run_map_ok h
      have hy : StepOk y := rets_fnStep {} hm hde fr _ _ _ _ _ h1
      rcases y with fr' | r | ⟨cc, susp⟩ <;> cases he
      · exact ih
      · exact ⟨ih, hy⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hy
        · exact ih c hc
    | .exec (.env e) st, h =>
      obtain ⟨y, h1, he⟩ := run_map_ok h
      have hy : StepOk y := rets_envStep {} hdb e _ _ _ _ _ h1
      rcases y with fr' | r | ⟨cc, susp⟩ <;> cases he
      · exact ih
      · exact ⟨ih, hy⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hy
        · exact ih c hc
    | .ret r [], h =>
      simp [mstep, SemM.run_pure] at h
    | .ret r (susp :: st), h =>
      obtain ⟨ih1, ih2⟩ := ih
      obtain ⟨y, h1, he⟩ := run_map_ok h
      cases r with
      | unwind e => exact absurd rfl (ih2 e)
      | ret v =>
        have hy : ∃ c, y = .inl c := by
          cases susp with
          | fn fr => exact rets_fnResume m fr v _ _ _ _ _ h1
          | env e => exact rets_envResume e v _ _ _ _ _ h1
        obtain ⟨c, rfl⟩ := hy
        cases he
        exact fun c hc => ih1 c (List.mem_cons_of_mem _ hc)

/-- **`ResumeF4Stmt`**, proved: at a reached `.ret r (.fn fr :: st)`, `fr` is `FrameF4` and `r`
is not an unwind (`stackOkL_of_reach`). -/
theorem resumeF4_of_reach : ResumeF4Stmt :=
  fun _ _ _ _ hC _ _ _ _ hx =>
    let h := stackOkL_of_reach hC hx
    ⟨h.1 _ List.mem_cons_self, h.2⟩

end Equiv.Whole.UBFreeOracleIndepAStack
