import Equiv.Whole.ArgvStrChain
import Equiv.Whole.ArgvStrShape
import Equiv.Whole.UBFreeOracleIndepARootOff
import Equiv.Whole.PutsF4Examples

/-!
# argc-drop C, case 6: environment frames

The chain invariant `ChainF6` (`ArgvStrChain`) relates each ReachL function frame
to an F6 block position (`ArgvStrAccInst.MidBlockF6At` / `AtBlockF6At`). Case 6 is every machine
step that starts at an environment frame or enters one.

**The cut**:

* Case 4: `.call c st` with `c.code = .fn _`; the fn-frame suspend at a `.call` of a defined
  or external callee
* Case 5: `.ret r (.fn fr :: st)` (`fnResume`, for any producer of `r`)
* Case 6: `.call c st` with `c.code = .decl _`; every `.exec (.env e) st` (acting, and in exit
  processing); every `.ret r (.env e :: st)`, `[.env start]` included

A `.ret r []` has no successor. The interface with case 5 is `ChainF6`'s ret-state clause: case 6
produces the return `.ret r st` (`EnvChain.done`), and case 5 consumes it.

## 1. The L side: the stack below is kept

* `machineT_init_decl` / `machineT_init_decl_inv`: the pending call of a declaration steps, with
  no event and at the same state, to its environment frame `envOf c d dc` above the same stack.
* `envStep_stack`: under `DeclsBuiltin` (F6), an environment frame's step gives an environment
  frame or a return above the same stack, or (in exit processing only) a callback above the same
  frame. `envStep_stack_nh`: with no exit handler (every ReachL state,
  `UBFreeOracleIndepAEnvFacts.handlers_of_reach`) there is no callback (`envStep_noCallback`), so
  every suspended function frame below (block, registers, pc, the stack under it) is unchanged.
* `envResume_stack`: resuming an environment frame gives an environment frame (in exit
  processing if the resumed one was) or a return above the same stack.

## 2. The Vellvm side: the suspended caller's entry

The suspended caller's entry `MidBlockF6At … s0` reads the state `s0` at the call, and its L run
`cl.run X` evaluates the pending `.decl` call under `GlueF4.declFix m X`, i.e. by
`Module.call {} m c` at `s0`. So the caller's entry itself is unchanged across the environment
frame's steps; what changes is how far the pending call has run.

* `EnvPending m o c s0 l e s`: `Module.call {} m c` at `s0` is the trace `l` followed by the rest
  of the environment frame `e`'s activation from `s` (`envPending_init`, `envPending_step`).
* `envPending_ret`: when the environment frame returns `r` at `s'`, `Module.call {} m c` at `s0`
  returned `r` at `s'` with the whole trace. `thenL_callDone`: the caller's continuation then
  runs from `(r, s')`.
* `EnvChain m o c s0 st`: case 6's chain entry for the pending call (the call, its environment
  frame with `EnvPending`, its return). `envChain_step`: every continuing machine step from a
  non-return `EnvChain` configuration stays in `EnvChain`, with its events appended.
* **The memory fact the environment arms provide** is `EnvCallF6 m o c s0 R`: a fact `R` about
  every result of the pending call at the caller's state `s0`. `envChain_done_of` applies it at
  the return. At F6 it is what the library steps already state at `s0` (`GlueF6Step.LibStep6`'s
  call run for `puts`/`putchar`, `LibCallStep.intr`'s run for `malloc`/`free`/`llvm.mem*`), so the
  μ-chain needs no fact about the environment frame's intermediate states. `envChain_done_eq`
  identifies the return with the result such a step names.
* **Producers** (every `InF6` declaration: `malloc`, `free`, `puts`, `putchar`): `envCallF6_run`
  gives `EnvCallF6` at the run equation itself with no premise, so case 6 has no hidden
  hypothesis. The named results: `envCallF6_of_libStep6` (`puts`/`putchar`, from
  `GlueF6Step.LibStep6`), `envCallF6_malloc`, `envCallF6_free`, `envCallF6_free_null`
  (`HeapSite`'s site runs).

## 3. Exit processing (`ChainAt`'s exit disjunct: the stack `[.env e]`, `e.exit.isSome`)

* `exitEnv_step`: with no handler, the step returns at once (no event, same state) on the empty
  stack.
* `exitEnv_resume`: resuming `[.env e]` in exit processing gives an environment frame in exit
  processing or a return, on the empty stack.

## Rule 6

Reached instances and firing mutations (kernel evaluation on LLVM2Lean runs) are in
`ArgvStrChainEnvExamples`: `puts_global`, `malloc_dangle`, `free_dangle`, `exit_global`;
`ax_exit_callback`, `malloc_not_frozen`, `malloc_dangle_no_decl`. In this file:

* Instances: `declsBuiltin_globalM` (`putsglobal.ll` is `DeclsBuiltin`, the premise of
  `envStep_stack_nh`/`envChain_step`), and `globalM_decl0` (its declaration 0 is `puts`, so its
  call is case 6).
* Mutations: `not_declsBuiltin_axM` (`atexit_handler.ll` declares `__cxa_atexit`, which may
  register a handler that exit processing calls back above the frame, `envStep_stack`'s third
  alternative); `no_decl_empty` (the empty module has no declaration 0; the reached form, where the pending
  call does not continue, is `ArgvStrChainEnvExamples.malloc_dangle_no_decl`,
  `machineT_init_decl_inv`).

## 4. Case 6 of `ChainF6` (`ArgvStrChain`)

* **`chainStep6_of (hL : ∀ p m, CallF6DeclLink p m (oracleOf6 p m "todo")) (hR : RetF6OfCallDecl) :
  ChainStep6`**, and its corollary **`chainStep6_of' (hR : RetF6OfCallDecl) : ChainStep6`**, which
  discharges `hL` by `ArgvStrChain.callF6DeclLink`; `CallF6DeclLink` is `ArgvStrChain`'s def:
  * `CallF6DeclLink` (**proved**, `callF6DeclLink`): a pending call of a declaration carries a link
    `.decl c s sv sl dt fc` (`sv`, `sl`, `dt`: the caller segment's `s0`/`dt`; `fc`: the suspended
    caller frame);
  * `RetF6OfCallDecl` (**proved**: `retF6OfCallDecl` in `ArgvStrChainPinDeclFreePin`):
    `retF6_of_callF6_decl_of_arms` over the malloc, free and puts/putchar arms folded by
    `declResumeArm_or`): a declaration's call related by
    `CallF6 … (.decl c s0 sv sl dt fc) c s0` that returned `r` at `s'` gives
    `RetF6 … (.decl c s0 sv sl dt fc) r s'` at some `μ' x'`, with `StackF6 … (.decl c s0 sv sl dt fc) st`
    moved there and `ChainCtx` kept. At F6 the result is the one `EnvCallF6`'s producers name at
    `s0`.
* **Arms:**
  * `.call c st`, `c.code = .decl d`: `init` → `.exec (.env (envOf c d dc)) st`. The env clause
    holds with the call's own `CallF6` at `s0`, its link `.decl c s0 sv sl dt fc` (`callF6DeclLink`)
    and `envPending_init`.
  * acting env frame: env → env keeps `CallF6`, `μ`, `x`, the link and `StackF6 st`
    (`envPending_step`).
    env → `.ret r st` uses `envPending_ret` and then `RetF6OfCallDecl`.
  * exit processing (`st = []`): → `.ret r []`, which is `ChainAt`'s terminal disjunct
    (`exitEnv_step`), at any link.
  * `.ret r (.env e :: st)`: `StackF6`'s only environment frame is the start frame in exit
    processing on `[]` (`stackF6_env`), so `exitEnv_resume` gives the exit-processing disjunct
    or the terminal one.
* **`handlers = []`** at every reached configuration is `handlers_of_reachStr`, at `StrCtx`.
  It is `UBFreeOracleIndepAEnvFacts.handlers_of_reach`'s induction with
  `DeclsBuiltin` from `InF6`/`CorrP` and the argc set-up, so `InSetting`'s F4 premises are not
  needed.
* **Mutation:** `not_stackF6_env_acting`. An acting environment frame is never suspended, so the
  callback-return case is excluded by `ChainF6` itself.

`actLoop` and `EnvPending` are `ArgvStrChain`'s.

Axioms: `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Whole.UBFreeOracleIndepAReach Equiv.Whole.UBFreeOracleIndepAStack
  Equiv.Whole.UBFreeOracleIndepARootOff

/-! ## 1. The pending call of a declaration enters an environment frame -/

section Init
local instance : Who := Who.main

/-- `init` at a call target of declaration `d`. -/
theorem init_decl (cfg : SemCfg) (m : Module) (c : CallTarget) (d : DeclId)
    (hc : c.code = .decl d) :
    (init cfg m c : M CallFrame) = (m.decl? d : M Decl) >>= fun dc => pure (CallFrame.env
      { decl := d, args := c.args, argTys := c.argTys, attrs := dc.attrs.meet c.site }) := by
  unfold init; rw [hc]

/-- The environment frame `init` sets up for a call `c` of declaration `d` (declaration `dc`). -/
def envOf (c : CallTarget) (d : DeclId) (dc : Decl) : EnvFrame :=
  { decl := d, args := c.args, argTys := c.argTys, attrs := dc.attrs.meet c.site }

theorem init_decl_run (cfg : SemCfg) {m : Module} {c : CallTarget} {d : DeclId} {dc : Decl}
    (hc : c.code = .decl d) (hd : m.decls[d]? = some dc) (o : Orc) (s : St) :
    (init cfg m c : M CallFrame).run o s = .ret [] (.ok (.env (envOf c d dc)), s) := by
  rw [init_decl cfg m c d hc]
  have : m.decl? d = (pure dc : M Decl) := by unfold Module.decl?; rw [hd]
  rw [this, pure_bind]; rfl
end Init

/-- **The pending call of a declaration** steps, with no event and at the same state, to its
environment frame above the same stack. -/
theorem machineT_init_decl {m : Module} {o : Orc} {c : CallTarget} {d : DeclId} {dc : Decl}
    {st : List CallFrame} {s : St} (hc : c.code = .decl d) (hd : m.decls[d]? = some dc) :
    machineT {} m o (.call c st, s) = .ret [] (.inl (.exec (.env (envOf c d dc)) st, s)) := by
  letI : Who := Who.main
  unfold machineT SemM.cstep
  simp only [mstep_call, SemM.run_map]
  change route <$> (fun p => (Except.map (fun fr => (.inl (.exec fr st) : MState _ _ _ ⊕ _)) p.fst,
    p.snd)) <$> (init {} m c : M CallFrame).run o s = _
  rw [init_decl_run {} hc hd o s]
  rfl

/-- The converse: a machine step from the pending call of declaration `d` that continues is
`machineT_init_decl`'s (the declaration exists: otherwise `init` fails). -/
theorem machineT_init_decl_inv {m : Module} {o : Orc} {c : CallTarget} {d : DeclId}
    {st : List CallFrame} {s : St} {l : List Event} {x' : MCfg} (hc : c.code = .decl d)
    (h : machineT {} m o (.call c st, s) = .ret l (.inl x')) :
    ∃ dc, m.decls[d]? = some dc ∧ l = [] ∧ x' = (.exec (.env (envOf c d dc)) st, s) := by
  cases hd : m.decls[d]? with
  | some dc => rw [machineT_init_decl hc hd] at h; cases h; exact ⟨dc, rfl, rfl, rfl⟩
  | none =>
    exfalso
    letI : Who := Who.main
    have h1 := machineT_inl h
    simp only [mstep_call] at h1
    obtain ⟨a, ha, -⟩ := run_map_ok h1
    change (init {} m c : M CallFrame).run o s = _ at ha
    rw [init_decl {} m c d hc] at ha
    have : m.decl? d = (throwIllFormed "call: no such declaration" : M Decl) := by
      unfold Module.decl?; rw [hd]
    rw [this] at ha
    cases ha

/-! ## 2. An environment frame's step keeps the stack below it (L side) -/

/-- The results an environment frame's step can have at F6 (`DeclsBuiltin`): another environment
frame, a return, or (in exit processing only) a callback above the same frame. -/
def EnvRes (e : EnvFrame) : StepRes → Prop
  | .inl f => ∃ e', f = .env e'
  | .inr (.inl _) => True
  | .inr (.inr (_, f)) => f = .env e ∧ e.exit.isSome

section Rets
variable [Who]

theorem rets_envStep6 (cfg : SemCfg) {m : Module} (hdb : Equiv.Corr.DeclsBuiltin m)
    (e : EnvFrame) : Rets (EnvRes e) (envStep cfg m e : M StepRes) := by
  unfold envStep
  cases he : e.exit with
  | some how =>
    dsimp only
    refine rets_mono (rets_exitStepNL m e how) fun y hy => ?_
    rcases y with f | r | ⟨c, f⟩
    · exact absurd rfl (hy.1 f)
    · trivial
    · exact ⟨hy.2 c f rfl, by simp [he]⟩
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
        | exact Rets.pure (by simp [EnvRes])
        | exact rets_mono (UBFreeOracleIndepAEnvCase.rets_beginExit _ _)
            fun y hy => by subst hy; exact ⟨_, rfl⟩
        | (refine Rets.bind fun _ => ?_)
        | split
        | (dsimp only))

omit [Who] in
/-- Exit processing with no handler returns at once (`.ret v`) or fails, with no event and at the
same state. -/
theorem exitStep_nh_run [Who] (m : Module) (e : EnvFrame) (how : EnvExit) {o : Orc} {s s' : St}
    {l : List Event} {y : StepRes} (hs : s.atexit.handlers = [])
    (h : (exitStep m e how : M StepRes).run o s = .ret l (.ok y, s')) :
    l = [] ∧ s' = s ∧ ∃ r, y = .inr (.inl r) := by
  unfold exitStep at h
  rw [run_bind_ret (run_get o s)] at h
  simp only [hs] at h
  cases how with
  | main => cases h
  | ret v => cases h; exact ⟨rfl, rfl, _, rfl⟩
  | status c => cases h

/-- **With no exit handler, an environment frame calls nothing back** (F6: `DeclsBuiltin`): the
only callback of `envStep` is an exit handler's. -/
theorem envStep_noCallback {m : Module} (hdb : Equiv.Corr.DeclsBuiltin m) {e : EnvFrame}
    {o : Orc} {s s' : St} {l : List Event} {c : CallTarget} {f : CallFrame}
    (hs : s.atexit.handlers = [])
    (h : (envStep {} m e : M StepRes).run o s = .ret l (.ok (.inr (.inr (c, f))), s')) :
    False := by
  obtain ⟨-, hx⟩ := rets_envStep6 {} hdb e o s l _ s' h
  cases he : e.exit with
  | none => rw [he] at hx; cases hx
  | some how =>
    unfold envStep at h
    rw [he] at h
    obtain ⟨-, -, r, hr⟩ := exitStep_nh_run m e how hs h
    cases hr

/-- In exit processing with no handler, an environment frame's step returns (no event, same
state). -/
theorem envStep_exit_nh {m : Module} {e : EnvFrame} {how : EnvExit} (he : e.exit = some how)
    {o : Orc} {s s' : St} {l : List Event} {y : StepRes} (hs : s.atexit.handlers = [])
    (h : (envStep {} m e : M StepRes).run o s = .ret l (.ok y, s')) :
    l = [] ∧ s' = s ∧ ∃ r, y = .inr (.inl r) := by
  unfold envStep at h
  rw [he] at h
  exact exitStep_nh_run m e how hs h

omit [Who] in
theorem rets_envResume6 (e : EnvFrame) (r : Ret) :
    Rets (fun y : CallFrame ⊕ Ret => ∀ c, y = .inl c →
        ∃ e', c = .env e' ∧ (e.exit.isSome → e'.exit.isSome))
      (EnvFrame.resume e r : M _) := by
  unfold EnvFrame.resume
  cases r with
  | ret v =>
    dsimp only
    repeat (first
      | exact Rets.throw _
      | exact Rets.pure (fun c hc => by cases hc; exact ⟨_, rfl, by simp_all⟩)
      | (refine Rets.bind fun _ => ?_)
      | split
      | (dsimp only))
  | unwind q =>
    dsimp only
    repeat (first
      | exact Rets.throw _
      | exact Rets.pure (fun c hc => by cases hc)
      | (refine Rets.bind fun _ => ?_)
      | split
      | (dsimp only))
end Rets

/-- **An environment frame's machine step keeps the stack below it** (F6: `DeclsBuiltin`): the
next configuration is an environment frame or a return above the same stack `st`, or (in exit
processing) a callback above the same frame; `envStep`'s run gives it, with the step's events and
state. -/
theorem envStep_stack {m : Module} (hdb : Equiv.Corr.DeclsBuiltin m) {o : Orc} {e : EnvFrame}
    {st : List CallFrame} {s : St} {x' : MCfg} {l : List Event}
    (h : machineT {} m o (.exec (.env e) st, s) = .ret l (.inl x')) :
    ∃ y, (haveI : Who := Who.main; (envStep {} m e : M StepRes)).run o s = .ret l (.ok y, x'.2) ∧
      ((∃ e', y = .inl (.env e') ∧ x'.1 = .exec (.env e') st) ∨
       (∃ r, y = .inr (.inl r) ∧ x'.1 = .ret r st) ∨
       (∃ c, e.exit.isSome ∧ y = .inr (.inr (c, .env e)) ∧ x'.1 = .call c (.env e :: st))) := by
  letI : Who := Who.main
  have h1 := machineT_inl h
  obtain ⟨y, hy, hk⟩ := run_map_ok h1
  refine ⟨y, hy, ?_⟩
  have hR := rets_envStep6 {} hdb e o s l y x'.2 hy
  rcases y with f | r | ⟨c, f⟩
  · obtain ⟨e', rfl⟩ := hR
    exact .inl ⟨e', rfl, by simp [FVM.execK] at hk; exact hk.symm⟩
  · exact .inr (.inl ⟨r, rfl, by simp [FVM.execK] at hk; exact hk.symm⟩)
  · obtain ⟨rfl, hx⟩ := hR
    exact .inr (.inr ⟨c, hx, rfl, by simp [FVM.execK] at hk; exact hk.symm⟩)

/-- **`envStep_stack` with no exit handler**: no callback, so the stack below is kept exactly. -/
theorem envStep_stack_nh {m : Module} (hdb : Equiv.Corr.DeclsBuiltin m) {o : Orc}
    {e : EnvFrame} {st : List CallFrame} {s : St} {x' : MCfg} {l : List Event}
    (hs : s.atexit.handlers = [])
    (h : machineT {} m o (.exec (.env e) st, s) = .ret l (.inl x')) :
    ∃ y, (haveI : Who := Who.main; (envStep {} m e : M StepRes)).run o s = .ret l (.ok y, x'.2) ∧
      ((∃ e', y = .inl (.env e') ∧ x'.1 = .exec (.env e') st) ∨
       (∃ r, y = .inr (.inl r) ∧ x'.1 = .ret r st)) := by
  letI : Who := Who.main
  obtain ⟨y, hy, h3⟩ := envStep_stack hdb h
  refine ⟨y, hy, ?_⟩
  rcases h3 with h3 | h3 | ⟨c, -, rfl, -⟩
  · exact .inl h3
  · exact .inr h3
  · exact (envStep_noCallback hdb hs hy).elim

/-- **Resuming an environment frame keeps the stack below it**: the next configuration is an
environment frame (in exit processing if the resumed one was) or a return, above the same
stack. -/
theorem envResume_stack {m : Module} {o : Orc} {e : EnvFrame} {r : Ret}
    {st : List CallFrame} {s : St} {x' : MCfg} {l : List Event}
    (h : machineT {} m o (.ret r (.env e :: st), s) = .ret l (.inl x')) :
    (∃ e', x'.1 = .exec (.env e') st ∧ (e.exit.isSome → e'.exit.isSome)) ∨
      (∃ r', x'.1 = .ret r' st) := by
  letI : Who := Who.main
  have h1 := machineT_inl h
  obtain ⟨y, hy, hk⟩ := run_map_ok h1
  have hR := rets_envResume6 e r o s l y x'.2 hy
  rcases y with c | r'
  · obtain ⟨e', rfl, he'⟩ := hR _ rfl
    exact .inl ⟨e', by simp [FVM.retK] at hk; exact hk.symm, he'⟩
  · exact .inr ⟨r', by simp [FVM.retK] at hk; exact hk.symm⟩

/-! ## 3. The suspended caller's call, as the environment frame runs (Vellvm side) -/

section Pending
local instance : Who := Who.main

-- `actLoop` and `EnvPending` are `ArgvStrChain`'s.

theorem envPending_init {m : Module} {o : Orc} {c : CallTarget} {d : DeclId} {dc : Decl}
    (hc : c.code = .decl d) (hd : m.decls[d]? = some dc) (s : St) :
    EnvPending m o c s [] (envOf c d dc) s := by
  unfold EnvPending Module.call
  rw [callBig_unfold]
  show (init {} m c >>= _).run o s = _
  rw [SemM.run_bind_ok (init_decl_run {} hc hd o s)]

theorem actLoop_env_run (m : Module) (e : EnvFrame) {o : Orc} {s s' : St} {l : List Event}
    {y : StepRes} (h : (envStep {} m e : M StepRes).run o s = .ret l (.ok y, s')) :
    (actLoop m (.env e)).run o s =
      T.prepend l ((bigK (sem {} m) (callBig (sem {} m)) y >>= kont (actLoop m)).run o s') := by
  unfold actLoop
  rw [iter_unfold, bigStep, bind_assoc]
  exact SemM.run_bind_ok h

theorem envPending_step {m : Module} {o : Orc} {c : CallTarget} {s0 s s' : St}
    {l l1 : List Event} {e e' : EnvFrame} (hP : EnvPending m o c s0 l e s)
    (h : (envStep {} m e : M StepRes).run o s = .ret l1 (.ok (.inl (.env e')), s')) :
    EnvPending m o c s0 (l ++ l1) e' s' := by
  unfold EnvPending at hP ⊢
  rw [hP, actLoop_env_run m e h, T.prepend_prepend]
  simp [bigK, kont]

theorem envPending_ret {m : Module} {o : Orc} {c : CallTarget} {s0 s s' : St}
    {l l1 : List Event} {e : EnvFrame} {r : Ret} (hP : EnvPending m o c s0 l e s)
    (h : (envStep {} m e : M StepRes).run o s = .ret l1 (.ok (.inr (.inl r)), s')) :
    (Module.call {} m c : M Ret).run o s0 = .ret (l ++ l1) (.ok r, s') := by
  unfold EnvPending at hP
  rw [hP, actLoop_env_run m e h, T.prepend_prepend]
  simp [bigK, kont]
end Pending

/-- **The suspended caller's continuation at the call's return**: a caller run that is the call
`c` at `s0` followed by `kL` (the `LibStep6`/`MidBlockF6At` shape, under `declFix`) is, once the
call returned `r` at `s`, the call's trace followed by `kL r s`. -/
theorem thenL_callDone {α : Type} {m : Module} {o : Orc} {c : CallTarget} {s0 s : St}
    {l : List Event} {r : Ret} (hD : (haveI : Who := Who.main; Module.call {} m c).run o s0 =
      .ret l (.ok r, s))
    (kL : Ret → St → FVM.T Event (Except Outcome α × St)) :
    Equiv.Whole.GlueF1.thenL ((haveI : Who := Who.main; Module.call {} m c).run o s0) kL =
      T.prepend l (kL r s) := by
  rw [hD]; simp only [Equiv.Whole.GlueF1.thenL, T.ret_bind]

/-! ## 4. Case 6 for a suspended caller: the pending call's chain -/

/-- **Case 6's chain entry for the pending call `c` of a declaration**, made at state `s0` above
the stack `st`: the pending call
itself; its environment frame, with `EnvPending` (trace `l` so far); or the call's return above
`st` (`RetF6`'s data for case 5: `Module.call` at `s0` returned `r` at `s`). The suspended
caller's own entry (`MidBlockF6At` at `s0`, with `cl.run` the call under `declFix`) is unchanged:
it reads `s0`, not the current state. -/
inductive EnvChain (m : Module) (o : Orc) (c : CallTarget) (s0 : St) (st : List CallFrame) :
    MCfg → List Event → Prop
  | call : EnvChain m o c s0 st (.call c st, s0) []
  | env {e : EnvFrame} {s : St} {l : List Event} :
      EnvPending m o c s0 l e s → EnvChain m o c s0 st (.exec (.env e) st, s) l
  | done {r : Ret} {s : St} {l : List Event} :
      (haveI : Who := Who.main; Module.call {} m c).run o s0 = .ret l (.ok r, s) →
      EnvChain m o c s0 st (.ret r st, s) l

/-- **Case 6, the pending call's steps**: from a non-`done` `EnvChain` configuration with no exit
handler, a machine step that continues stays in `EnvChain`, with the step's events appended. The
stack `st` below is not touched (`envStep_stack_nh`), so every suspended function frame in it
(block, registers, pc, the stack below) is kept. -/
theorem envChain_step {m : Module} (hdb : Equiv.Corr.DeclsBuiltin m) {o : Orc}
    {c : CallTarget} {d : DeclId} (hc : c.code = .decl d) {s0 : St} {st : List CallFrame}
    {x x' : MCfg} {l l1 : List Event} (hx : EnvChain m o c s0 st x l)
    (hnd : ∀ r, x.1 ≠ .ret r st) (hs : x.2.atexit.handlers = [])
    (h : machineT {} m o x = .ret l1 (.inl x')) :
    EnvChain m o c s0 st x' (l ++ l1) := by
  cases hx with
  | call =>
    obtain ⟨dc, hd, rfl, rfl⟩ := machineT_init_decl_inv hc h
    exact .env (envPending_init hc hd s0)
  | @env e s l hP =>
    obtain ⟨y, hy, hcase⟩ := envStep_stack_nh hdb hs h
    obtain ⟨c', s'⟩ := x'
    rcases hcase with ⟨e', rfl, h1⟩ | ⟨r, rfl, h1⟩
    · simp only at h1; subst h1
      exact .env (envPending_step hP hy)
    · simp only at h1; subst h1
      exact .done (envPending_ret hP hy)
  | done _ => exact absurd rfl (hnd _)

/-- The pending call itself is in `EnvChain`. -/
theorem envChain_start {m : Module} {o : Orc} {c : CallTarget} {s0 : St} {st : List CallFrame} :
    EnvChain m o c s0 st (.call c st, s0) [] := .call

/-- **The memory fact case 6 needs from the environment arms** (the μ-chain side): a property `R`
of every result `(l, r, s)` of the pending call `c` at the suspended caller's state `s0`, i.e. of
`(Module.call {} m c).run o s0`. Since the suspended caller's `MidBlockF6At` entry runs the call
under `declFix` exactly as `Module.call {} m c` at `s0` (`thenL_callDone`), this is all the
caller's chain entry asks of the environment frame: at F6 it is `LibStep6`'s `hcall` and `R`
(`puts`/`putchar`, `GlueF6Step`) or `LibCallStep.intr`'s run (`malloc`/`free`/`llvm.mem*`), stated
at `s0`, with no fact about the environment frame's intermediate states. -/
def EnvCallF6 (m : Module) (o : Orc) (c : CallTarget) (s0 : St)
    (R : List Event → Ret → St → Prop) : Prop :=
  ∀ l r s, (haveI : Who := Who.main; Module.call {} m c).run o s0 = .ret l (.ok r, s) → R l r s

/-- **At the call's return, the environment arms' fact applies**: an `EnvChain` return
configuration is a result of the pending call at `s0`, so `EnvCallF6`'s `R` holds of it. -/
theorem envChain_done_of {m : Module} {o : Orc} {c : CallTarget} {s0 : St} {st : List CallFrame}
    {R : List Event → Ret → St → Prop} (hR : EnvCallF6 m o c s0 R) {r : Ret} {s : St}
    {l : List Event} (hx : EnvChain m o c s0 st (.ret r st, s) l) : R l r s := by
  cases hx with
  | done h => exact hR _ _ _ h

/-- The pending call's result is determined: an `EnvChain` return configuration is the one a
per-call fact (`LibStep6`'s `hcall`) names. -/
theorem envChain_done_eq {m : Module} {o : Orc} {c : CallTarget} {s0 : St} {st : List CallFrame}
    {r r' : Ret} {s s' : St} {l l' : List Event} (hx : EnvChain m o c s0 st (.ret r st, s) l)
    (h : (haveI : Who := Who.main; Module.call {} m c).run o s0 = .ret l' (.ok r', s')) :
    l = l' ∧ r = r' ∧ s = s' := by
  cases hx with
  | done h0 => rw [h0] at h; cases h; exact ⟨rfl, rfl, rfl⟩

/-! ### The producers of `EnvCallF6` (every `InF6` declaration)

`DeclsBuiltin m` (at `InF6`) leaves four declarations: `malloc`, `free`, `puts`, `putchar`
(`llvm.mem*` are `.intrinsic` callees run inline by `beginCall`, never a `.decl` frame, so case 6
never sees them). `EnvCallF6` at its strongest `R` (the run equation itself) holds with **no
premise** (`envCallF6_run`), so case 6 gains no hypothesis from it: the return configuration of
`EnvChain` is *the* result of `Module.call` at `s0`. The per-declaration producers below name the
result where the library steps state it: `puts`/`putchar` from `GlueF6Step.LibStep6`'s call run
(`envCallF6_of_libStep6`), `malloc`/`free` from `HeapSite.mallocSite_run` / `freeSite_run` /
`freeSite_null_run` (`envCallF6_malloc`, `envCallF6_free`, `envCallF6_free_null`). -/

/-- **The premise-free producer**: every pending call satisfies `EnvCallF6` at its own run
equation. -/
theorem envCallF6_run (m : Module) (o : Orc) (c : CallTarget) (s0 : St) :
    EnvCallF6 m o c s0 (fun l r s =>
      (haveI : Who := Who.main; Module.call {} m c).run o s0 = .ret l (.ok r, s)) :=
  fun _ _ _ h => h

/-- `EnvCallF6` is monotone in `R`. -/
theorem EnvCallF6.mono {m : Module} {o : Orc} {c : CallTarget} {s0 : St}
    {R R' : List Event → Ret → St → Prop} (h : EnvCallF6 m o c s0 R)
    (hR : ∀ l r s, R l r s → R' l r s) : EnvCallF6 m o c s0 R' :=
  fun l r s h0 => hR l r s (h l r s h0)

/-- **From a stated run**: a library step that names the call's result `(l', r', s')` gives
`EnvCallF6` at "the result is that one". -/
theorem envCallF6_of_run {m : Module} {o : Orc} {c : CallTarget} {s0 s' : St} {l' : List Event}
    {r' : Ret} (h : (haveI : Who := Who.main; Module.call {} m c).run o s0 = .ret l' (.ok r', s')) :
    EnvCallF6 m o c s0 (fun l r s => l = l' ∧ r = r' ∧ s = s') := by
  intro l r s h0; rw [h0] at h; cases h; exact ⟨rfl, rfl, rfl⟩

/-- **`puts`/`putchar`**: `GlueF6Step.LibStep6` (the F6 library step, from `CallStepF6.CallPuts6`
/ `CallPutchar6`, proved by `CallStepWildF6.callPuts6W` / `callPutchar6W`) names the call's run,
so `EnvCallF6` holds at its output event, return value and state. -/
theorem envCallF6_of_libStep6 {q : Vellvm.Syntax.CFG.mcfg Vellvm.Syntax.DynamicTypes.dtyp}
    {F : Equiv.Whole.RunHypF3.FTab} {m : Module} {o : Orc}
    {R : Equiv.Bridge.MemMap → Equiv.Whole.RunHypF3.VPos → Equiv.Whole.GlueF1.SegV →
      Equiv.Whole.GlueF1.SegL → Prop} {μ : Equiv.Bridge.MemMap} {x : Equiv.Whole.RunHypF3.VPos}
    {cv : Equiv.Whole.GlueF1.SegV} {cl : Equiv.Whole.GlueF1.SegL}
    (h : Equiv.Whole.GlueF6Step.LibStep6 q F m o R μ x cv cl) :
    ∃ (d : DeclId) (dc : Decl) (vs : List Val) (tys : List Ty) (site : FnAttrs) (s1 s2 : St)
      (bs : List Vellvm.Semantics.VellvmIntegers.int8) (w : Val),
      m.decls[d]? = some dc ∧ (dc.builtin? = some .puts ∨ dc.builtin? = some .putchar) ∧
      EnvCallF6 m o ⟨.decl d, vs, tys, site⟩ s1 (fun l r s =>
        l = [Event.out 1 (Equiv.V.bytes bs)] ∧ r = .ret w ∧ s = s2) := by
  obtain ⟨_, _, _, _, _, _, _, _, bs, _, d, dc, vs, tys, site, w, s1, s2, _, _, _, _, hd, hb, _,
    hrun, _⟩ := h
  exact ⟨d, dc, vs, tys, site, s1, s2, bs, w, hd, hb, envCallF6_of_run hrun⟩

/-- **`malloc`**: `HeapSite.mallocSite_run`'s run, under its own premises. -/
theorem envCallF6_malloc (m : Module) (d : DeclId) (dc : Decl) (nb : BitVec 64) (tys : List Ty)
    (site : FnAttrs) (o : Orc) (s : St) (q : Ptr) (m' : Mem)
    (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .malloc)
    (hrep : m.replaces? .malloc = none) (hat : Equiv.Ops.HeapSite.EnvPlain (dc.attrs.meet site))
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hK : s.acts.all (·.kindsFree) = true)
    (ht : m.mayRunThreads = false)
    (hok : o.int (HasTicks.tick s .int) ≠ 1) (hmax : nb.toNat < Mem.maxAlloc)
    (hb0 : 0 < s.mem.blocks.size)
    (hr : s.mem.malloc .malloc nb.toNat 16 true
      (o.int (HasTicks.tick (HasTicks.bump s .int) .int)) = .ok (q, m')) :
    ∃ s', EnvCallF6 m o ⟨.decl d, [.int 64 (.val nb)], tys, site⟩ s
      (fun l r s1 => l = [] ∧ r = .ret (.ptr (.val q)) ∧ s1 = s') ∧ s'.mem = m' ∧
      s'.acts = s.acts ∧ s'.active = s.active ∧ s'.atexit = s.atexit ∧ s'.tagged = s.tagged := by
  obtain ⟨s', hs, h1⟩ := (haveI : Who := Who.main;
    Equiv.Ops.HeapSite.mallocSite_run m d dc nb tys site o s q m' hd hb hrep hat hpa hK ht hok
      hmax hb0 hr)
  exact ⟨s', envCallF6_of_run hs, h1⟩

/-- **`free`** of a live non-null pointer: `HeapSite.freeSite_run`'s run. -/
theorem envCallF6_free (m : Module) (d : DeclId) (dc : Decl) (q : Ptr) (a : BitVec 64)
    (tys : List Ty) (site : FnAttrs) (o : Orc) (s : St) (m' : Mem)
    (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .free)
    (hrep : m.replaces? .free = none) (hat : Equiv.Ops.HeapSite.EnvPlain (dc.attrs.meet site))
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hK : s.acts.all (·.kindsFree) = true)
    (ht : m.mayRunThreads = false) (hp : (PPtr.val q).addr? s.mem = some a) (ha0 : a ≠ 0)
    (hq : q ≠ Ptr.null)
    (hff : (Equiv.Ops.HeapSite.pushed (dc.attrs.meet site) s).freeForbiddenVia q.blk (some q) =
      false)
    (hcut : ∀ m : Mem,
      ((Equiv.Ops.HeapSite.pushed (dc.attrs.meet site) s).setMem m).extFreeCut? q.blk = none)
    (hfam : ∀ k fam, s.mem.fixedOf q.blk = some k → k.kind = .heap fam → fam = .malloc)
    (hr : s.mem.free .malloc (.val q) = .ok m') :
    ∃ s', EnvCallF6 m o ⟨.decl d, [.ptr (.val q)], tys, site⟩ s
      (fun l r s1 => l = [] ∧ r = .ret .unit ∧ s1 = s') ∧ s'.mem = m' ∧
      s'.acts = s.acts ∧ s'.active = s.active ∧ s'.atexit = s.atexit ∧ s'.tagged = s.tagged := by
  obtain ⟨s', hs, h1⟩ := (haveI : Who := Who.main;
    Equiv.Ops.HeapSite.freeSite_run m d dc q a tys site o s m' hd hb hrep hat hpa hK ht hp ha0 hq
      hff hcut hfam hr)
  exact ⟨s', envCallF6_of_run hs, h1⟩

/-- **`free(null)`**: `HeapSite.freeSite_null_run`'s run (memory unchanged). -/
theorem envCallF6_free_null (m : Module) (d : DeclId) (dc : Decl) (a : BitVec 64)
    (tys : List Ty) (site : FnAttrs) (o : Orc) (s : St)
    (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .free)
    (hrep : m.replaces? .free = none) (hat : Equiv.Ops.HeapSite.EnvPlain (dc.attrs.meet site))
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hK : s.acts.all (·.kindsFree) = true)
    (ht : m.mayRunThreads = false) (hp : (PPtr.val Ptr.null).addr? s.mem = some a) :
    ∃ s', EnvCallF6 m o ⟨.decl d, [.ptr (.val Ptr.null)], tys, site⟩ s
      (fun l r s1 => l = [] ∧ r = .ret .unit ∧ s1 = s') ∧ s'.mem = s.mem ∧
      s'.acts = s.acts ∧ s'.active = s.active ∧ s'.atexit = s.atexit ∧ s'.tagged = s.tagged := by
  obtain ⟨s', hs, h1⟩ := (haveI : Who := Who.main;
    Equiv.Ops.HeapSite.freeSite_null_run m d dc a tys site o s hd hb hrep hat hpa hK ht hp)
  exact ⟨s', envCallF6_of_run hs, h1⟩

/-! ## 5. Exit processing (the stack `[.env e]`, `e.exit.isSome`) -/

/-- **Exit processing with no handler stays in `ChainAt`'s exit-processing shape**: from
`[.env e]` with
`e.exit.isSome`, an environment step returns (`.ret r []`, the run's end), and resuming an
environment frame in exit processing gives an environment frame in exit processing or a return,
on the empty stack. -/
theorem exitEnv_step {m : Module} {o : Orc} {e : EnvFrame} {s : St} {x' : MCfg}
    {l : List Event} (hex : e.exit.isSome) (hs : s.atexit.handlers = [])
    (h : machineT {} m o (.exec (.env e) [], s) = .ret l (.inl x')) :
    l = [] ∧ x'.2 = s ∧ ∃ r, x'.1 = .ret r [] := by
  letI : Who := Who.main
  obtain ⟨how, he⟩ := Option.isSome_iff_exists.mp hex
  have h1 := machineT_inl h
  obtain ⟨y, hy, hk⟩ := run_map_ok h1
  obtain ⟨rfl, hs', r, rfl⟩ := envStep_exit_nh he hs hy
  refine ⟨rfl, hs', r, ?_⟩
  simp [FVM.execK] at hk; exact hk.symm

theorem exitEnv_resume {m : Module} {o : Orc} {e : EnvFrame} {r : Ret} {s : St} {x' : MCfg}
    {l : List Event} (hex : e.exit.isSome)
    (h : machineT {} m o (.ret r [.env e], s) = .ret l (.inl x')) :
    (∃ e', x'.1 = .exec (.env e') [] ∧ e'.exit.isSome) ∨ (∃ r', x'.1 = .ret r' []) := by
  rcases envResume_stack h with ⟨e', h1, h2⟩ | h1
  · exact .inl ⟨e', h1, h2 hex⟩
  · exact .inr h1

/-! ## 6. Case 6 of `ChainF6` (`ChainStep6`) -/

section Case6
open Equiv.Bridge (MemMap)
open Equiv.Whole.RunHypF3 (VPos)
open Equiv.Corr (FnWit)
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory
open Vellvm.Semantics.DynamicValues (dvalue)
open Vellvm.Semantics.InterpretationStack (FusedS)
open Vellvm.Syntax.DynamicTypes (dtyp)
open Equiv.Whole.F6 (oracleOf6)
open Equiv.Whole.GlueF6Full (argcArgsL)

/-- `main`'s argc set-up is `mainArgsL`'s first branch at `StrCtx`'s `main` type. -/
theorem mainArgsL_argc {fn : Func} (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩) :
    Equiv.Whole.mainArgsL (H := Mem) "todo" fn = .ok (argcArgsL "todo") := by
  simp [Equiv.Whole.mainArgsL, hty]

/-- **No exit handler at a reached configuration of the `"todo"` run** (`StrCtx`):
`UBFreeOracleIndepAEnvFacts.handlers_of_reach`'s induction, with `DeclsBuiltin` from `InF6` and
`CorrP` (`declsBuiltin_of_ctx`) and the set-up from `StrCtx`'s `main` type, so it needs none of
`InSetting`'s F4 premises. -/
theorem handlers_of_reachStr {p : Equiv.Fragment.Prog} {m : Module} {f : FnId} {fn : Func}
    {l : List Event} {s1 : St} (hS : StrCtx p m f fn l s1) {o : Orc} {x : MCfg}
    (hx : ReachL m f (argcArgsL "todo") o x) : x.2.atexit.handlers = [] := by
  have hdb : Equiv.Corr.DeclsBuiltin m := declsBuiltin_of_ctx hS.1 hS.2.1
  induction hx with
  | start h =>
    have := (UBFreeOracleIndepB.setup_code m f (mainArgsL_argc hS.2.2.2.2.2.1)).run (o := o)
      (s := St.init) rfl
    rw [h] at this
    simp only at this ⊢
    rw [this.2]; rfl
  | @step x x' l hx hm ih =>
    letI : Who := Who.main
    have h := machineT_inl hm
    obtain ⟨c, s⟩ := x
    obtain ⟨c', s'⟩ := x'
    simp only at h ih ⊢
    have P := fun {α : Type} (x : M α) (hP : Preserves (fun s => s.atexit.handlers = []) x)
      {a : α} {l} (hr : x.run o s = .ret l (.ok a, s')) =>
        UBFreeOracleIndepAEnvFacts.Preserves.ok hP ih hr
    match c, h with
    | .call cc st, h =>
      obtain ⟨_, h1, -⟩ := run_map_ok h
      exact P _ (preserves_of_fixes (keeps_init {} m cc) (fun a => a.handlers = [])) h1
    | .exec (.fn fr) st, h =>
      obtain ⟨_, h1, -⟩ := run_map_ok h
      exact P _ (preserves_of_fixes (keeps_fnStep {} m fr) (fun a => a.handlers = [])) h1
    | .exec (.env e) st, h =>
      obtain ⟨_, h1, -⟩ := run_map_ok h
      exact P _ (UBFreeVCNoHandlers.envStep_noHandlersLib {} hdb e) h1
    | .ret r [], h =>
      simp [mstep, SemM.run_pure] at h
    | .ret r (.fn fr :: st), h =>
      obtain ⟨_, h1, -⟩ := run_map_ok h
      exact P _ (preserves_of_fixes (keeps_fnResume m fr r) (fun a => a.handlers = [])) h1
    | .ret r (.env e :: st), h =>
      obtain ⟨_, h1, -⟩ := run_map_ok h
      exact P _ (envResume_noHandlers e r) h1

/-- **The return of a declaration's call is related** (named `Prop`; **proved** as
`retF6OfCallDecl` (in `ArgvStrChainPinDeclFreePin`):
`retF6_of_callF6_decl_of_arms` over the malloc, free and puts/putchar arms, folded by
`declResumeArm_or`, with `CallF6`'s and `RetF6`'s pinning): a pending call `c` of a
declaration, related by `CallF6` at `μ`, `x` and the call's state `s0`, that returned `r` at `s'`
(`Module.call {} m c` at `s0`, the run `EnvPending` ends in, `envPending_ret`) gives `RetF6` at
some `μ' x'`, with the same suspended callers (`StackF6 st` moved) and `ChainCtx` kept. At F6 the
result is the one the library steps name at `s0` (`EnvCallF6`'s producers: `LibStep6` for
`puts`/`putchar`, `HeapSite.mallocSite_run` / `freeSite_run` for `malloc`/`free`),
so it asks nothing about the environment frame's intermediate states. -/
def RetF6OfCallDecl : Prop :=
  ∀ p ws m F genv f fn l1 s1, ChainSetting p ws m F genv f fn l1 s1 →
    ∀ (μ : MemMap) (x : VPos) (c : CallTarget) (d : DeclId) (s0 s' : St) (l : List Event)
      (r : Ret) (st : List CallFrame) (sv : FusedS) (sl : St) (dt : dtyp) (fc : FnFrame),
      ChainCtx p ws m μ s1.mem.blocks.size → c.code = .decl d →
      CallF6 p ws m F genv (oracleOf6 p m "todo") μ x (.decl c s0 sv sl dt fc) c s0 →
      (haveI : Who := Who.main; Module.call {} m c).run (oracleOf6 p m "todo") s0 =
        .ret l (.ok r, s') →
      StackF6 p ws m F genv (oracleOf6 p m "todo") μ x (.decl c s0 sv sl dt fc) st →
      ∃ (μ' : MemMap) (x' : VPos), ChainCtx p ws m μ' s1.mem.blocks.size ∧
        RetF6 p ws m F genv (oracleOf6 p m "todo") μ' x' (.decl c s0 sv sl dt fc) r s' ∧
        StackF6 p ws m F genv (oracleOf6 p m "todo") μ' x' (.decl c s0 sv sl dt fc) st

/-- An environment frame above a suspended stack is the bottom: `StackF6`'s only environment frame
is the start frame, in exit processing. -/
theorem stackF6_env {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap Vellvm.Semantics.Denotation.function_denotation}
    {genv : Vellvm.Syntax.RawIdMaps.rmap dvalue} {o : Orc}
    {μ : MemMap} {x : VPos} {lk : Link} {e : EnvFrame} {st : List CallFrame}
    (h : StackF6 p ws m F genv o μ x lk (.env e :: st)) :
    st = [] ∧ e.exit.isSome = true := by
  cases h with
  | bottom he => exact ⟨rfl, he⟩

/-- **Case 6 of chain invariant C** (`ChainStep6`), from `CallF6DeclLink` and `RetF6OfCallDecl`
(`chainStep6_of'` discharges the first by `callF6DeclLink`):
* `.call c st` with `c.code = .decl d`: `init` enters `envOf c d dc` (`machineT_init_decl_inv`);
  the env arm holds with the call's `CallF6` at `s0` (the same state), its link `.decl c s0 sv sl dt fc`
  (`hL`) and `envPending_init`;
* `.exec (.env e) st` acting (`EnvPending`): with no exit handler (`handlers_of_reachStr`) the step
  is to an environment frame (`envPending_step`, `CallF6`, `μ`, `x` and `StackF6 st` kept) or to a
  return `.ret r st` (`envPending_ret`, then `RetF6OfCallDecl`); `envStep_stack_nh`;
* `.exec (.env e) []` in exit processing: a return `.ret r []` (`exitEnv_step`), the run's end;
* `.ret r (.env e :: st)`: `StackF6` makes `e` the start frame in exit processing on `st = []`
  (`stackF6_env`), so the resume gives an environment frame in exit processing on `[]` or a return
  on `[]` (`exitEnv_resume`). A callback's return into an acting environment frame does not occur. -/
theorem chainStep6_of (hL : ∀ p m, CallF6DeclLink p m (oracleOf6 p m "todo"))
    (hR : RetF6OfCallDecl) : ChainStep6 := by
  intro p ws m F genv f fn l1 s1 hS y y' l' hy hC _ hK hst
  have hdb : Equiv.Corr.DeclsBuiltin m := declsBuiltin_of_ctx hS.1.1 hS.1.2.1
  have hs : y.2.atexit.handlers = [] := handlers_of_reachStr hS.1 hy
  obtain ⟨μ, x, lk, hctx, hat⟩ := hC
  obtain ⟨yc, ys⟩ := y
  obtain ⟨yc', ys'⟩ := y'
  simp only at hs hK
  rcases hK with ⟨c, st, d, rfl, hc⟩ | ⟨e, st, rfl⟩ | ⟨r, e, st, rfl⟩
  · -- the pending call of a declaration
    obtain ⟨h1, h2⟩ := hat
    obtain ⟨sv, sl, dt, fc, rfl⟩ := hL p m ws F genv μ x lk c ys d h1 hc
    obtain ⟨dc, hd, -, hx'⟩ := machineT_init_decl_inv hc hst
    cases hx'
    exact ⟨μ, x, _, hctx, .inl ⟨c, ys, [], d, sv, sl, dt, fc, hc, rfl, h1, envPending_init hc hd ys, h2⟩⟩
  · rcases hat with ⟨c, s0, l, d, sv, sl, dt, fc, hc, rfl, hcall, hP, hst6⟩ | ⟨rfl, hex⟩
    · -- an acting environment frame
      obtain ⟨y, hy, hcase⟩ := envStep_stack_nh hdb hs hst
      rcases hcase with ⟨e', rfl, h1⟩ | ⟨r, rfl, h1⟩
      · simp only at h1 hy; subst h1
        exact ⟨μ, x, _, hctx, .inl ⟨c, s0, l ++ l', d, sv, sl, dt, fc, hc, rfl, hcall, envPending_step hP hy, hst6⟩⟩
      · simp only at h1 hy; subst h1
        obtain ⟨μ', x', hctx', hret, hst'⟩ :=
          hR p ws m F genv f fn l1 s1 hS μ x c d s0 ys' (l ++ l') r st sv sl dt fc hctx hc hcall
            (envPending_ret hP hy) hst6
        exact ⟨μ', x', _, hctx', .inl ⟨hret, hst'⟩⟩
    · -- exit processing
      obtain ⟨-, -, r, hr⟩ := exitEnv_step hex hs hst
      simp only at hr; subst hr
      exact ⟨μ, x, lk, hctx, .inr rfl⟩
  · -- a return into an environment frame
    rcases hat with ⟨-, hst6⟩ | hnil
    · obtain ⟨rfl, hex⟩ := stackF6_env hst6
      rcases exitEnv_resume hex hst with ⟨e', h1, he'⟩ | ⟨r', h1⟩
      · simp only at h1; subst h1
        exact ⟨μ, x, lk, hctx, .inr ⟨rfl, he'⟩⟩
      · simp only at h1; subst h1
        exact ⟨μ, x, lk, hctx, .inr rfl⟩
    · cases hnil


/-- **Case 6 of chain invariant C** (`ChainStep6`) from `RetF6OfCallDecl` alone: `chainStep6_of` with
its link premise discharged by `ArgvStrChain.callF6DeclLink`. -/
theorem chainStep6_of' (hR : RetF6OfCallDecl) : ChainStep6 :=
  chainStep6_of (fun p m => callF6DeclLink p m _) hR

/-- Mutation (`stackF6_env`'s content): an acting environment frame (`exit = none`) is never a
suspended frame of `StackF6`, so a return into one has no `ChainF6` clause to come from. -/
theorem not_stackF6_env_acting {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap Vellvm.Semantics.Denotation.function_denotation}
    {genv : Vellvm.Syntax.RawIdMaps.rmap dvalue} {o : Orc}
    {μ : MemMap} {x : VPos} {lk : Link} {e : EnvFrame} {st : List CallFrame} (he : e.exit = none) :
    ¬ StackF6 p ws m F genv o μ x lk (.env e :: st) := fun h => by
  have := (stackF6_env h).2; rw [he] at this; cases this

end Case6

/-! ## Rule 6 -/

/-- Instance: `putsglobal.ll` (`PutsF4Examples.globalM`, `puts` only) is `DeclsBuiltin`, the
premise of `envStep_stack`, `envStep_noCallback` and `envChain_step`. -/
theorem declsBuiltin_globalM : Equiv.Corr.DeclsBuiltin Equiv.Whole.PutsF4Examples.globalM :=
  Equiv.Corr.declsBuiltin_of_corr Equiv.Whole.PutsF4Examples.corrP_global.1
    (Equiv.Corr.lower_F4 _ Equiv.Whole.PutsF4Examples.inF4_global)

/-- Instance: its declaration 0 is `puts`, so a call of it is case 6 and enters an environment
frame (`machineT_init_decl`). -/
theorem globalM_decl0 :
    (Equiv.Whole.PutsF4Examples.globalM.decls[0]?.map (·.builtin?)) = some (some .puts) := by
  decide +kernel

/-- Mutation: `atexit_handler.ll` declares `__cxa_atexit`, not a built-in, so it is not
`DeclsBuiltin`: there an environment frame's step may register a handler, and exit processing may
call it back above the frame (`envStep_stack`'s third alternative), which `envStep_stack_nh`
excludes. -/
theorem not_declsBuiltin_axM : ¬ Equiv.Corr.DeclsBuiltin UBFreeVCNoHandlers.axM :=
  UBFreeVCNoHandlers.ax_not_builtin

/-- Mutation: without a declaration, the pending call does not continue
(`machineT_init_decl_inv`'s first conclusion): a module with no declaration has none at `0`. -/
theorem no_decl_empty : ({ } : Module).decls[0]? = none := rfl

end Equiv.Whole.ArgvStrEq
