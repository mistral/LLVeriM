import Equiv.Whole.ArgvStrAccEnv
import Equiv.Whole.ArgvStrShape
import Equiv.Whole.ArgvStrAvoidCallStep

/-!
# The call site of a reached `free`/`puts` frame

Proves `envArgs_callSite : EnvArgsCallSiteStmt` (`ArgvStrAccEnv`, the first half of
`strAccEnv_of_call_of`), by a `ReachL` induction on `SiteInv`:

* a pending call (`.call tgt st`) to a declaration's code has its call site (`CallSiteOf`): the
  frame on top of `st` is the caller suspended at its call instruction, which was reached there,
  calls `.external d`, and whose `beginCall` returned `tgt`. Only `fnStep`'s call arm makes a
  `.call` (`fnStep_call_run`; `invoke` is excluded by `CorrP`, `NoInvoke`), and its callee is
  direct (`callL5_of_ctx`, `ArgvStrAvoidCallStep`: F6's `callOkD5`), so a declaration's code comes from `.external d`
  (`beginCall_code`, `resolve_code`). `mainSetupG`'s call is to `main`'s function.
* an acting environment frame (`e.exit = none`) has the call site of the call `init` started it
  from, with `tgt.args = e.args` (`init_env`); its step keeps `args` and `decl`
  (`envStep_keep`, in a module of built-in declarations) and suspends nothing; a function frame's
  resumption makes no environment frame (`fnResume_noEnv`); a suspended environment frame is in
  exit processing (`ShapeMS`), so its resumption is too (`envResume_shape`).

Nothing is assumed: `InF6` and `CorrP` from `StrCtx` give every static fact used.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Whole (ReachL mainIdx mainSetupG)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Corr (DeclsBuiltin)
open FVM.SemM

/-! ## Static facts from `InF6` and `CorrP` -/

/-- No block of a function of `m` ends in `invoke`. -/
def NoInvoke (m : Module) : Prop :=
  ∀ (f : FnId) (fn : Func) (l : Label) (b : Block), m.funcs[f]? = some fn →
    fn.blocks[l]? = some b → ∀ c n u, b.term ≠ Term.invoke c n u

/-- `TermRel` relates no `invoke`. -/
theorem noInvoke_of_corrP {p : Equiv.Fragment.Prog} {m : Module} (hc : Equiv.Corr.CorrP p m) :
    NoInvoke m := by
  intro f fn l b hf hb c n u h
  obtain ⟨⟨ws, hw⟩, -⟩ := hc
  obtain ⟨d, w, -, -, hR, -⟩ := Equiv.Whole.Scope.of_corrWith hw hf
  obtain ⟨bid, vb, -, -, hB⟩ := hR.blocks l b hb
  obtain ⟨sc0, -, -, -, -, -, hT⟩ := hB
  rw [h] at hT
  generalize vb.blk_term.1.2 = t at hT
  cases hT

/-- A `callL5` call is not indirect. -/
theorem callee_of_callL5 {c : Call} (h : Equiv.Corr.callL5 false c = true) :
    ∀ q, c.callee ≠ .indirect q := by
  intro q hq
  simp [Equiv.Corr.callL5, hq] at h

/-! ## What each piece of `sem` returns -/

section Pieces
variable [Who]

/-- `Callee.resolve` of a direct callee: a declaration's code only for an external callee of that
declaration. -/
theorem resolve_code (m : Module) (ρ : Env) (c : Call) (callee : Callee)
    (hni : ∀ q, callee ≠ .indirect q) :
    Rets (fun r : Code ⊕ String => ∀ code d, r = .inl code → code = .decl d →
      callee = .external d) (Callee.resolve m ρ c callee : M _) := by
  unfold Callee.resolve
  cases callee with
  | defined g =>
    simp only [pure_bind]
    refine Rets.bind fun _ => ?_
    split
    · exact Rets.pure fun code d h hd => by cases h; cases hd
    · exact Rets.pure fun code d h => nomatch h
  | external d' =>
    simp only [pure_bind]
    refine Rets.bind fun _ => ?_
    split
    · exact Rets.pure fun code d h hd => by cases h; cases hd; rfl
    · exact Rets.pure fun code d h => nomatch h
  | intrinsic i =>
    refine Rets.bind_of (Q := fun _ => False) (fun _ _ _ _ _ h => ?_) fun _ h => h.elim
    unfold throwIllFormed at h; cases h
  | indirect q => exact absurd rfl (hni q)

/-- **`beginCall` to a declaration's code** comes from an external callee of that declaration:
an intrinsic returns its value (`.inr`), a defined callee resolves to its function. -/
theorem beginCall_code (cfg : SemCfg) (m : Module) (fn : Func) (ρ : Env) (c : Call)
    (hni : ∀ q, c.callee ≠ .indirect q) :
    Rets (fun r : CallTarget ⊕ Val => ∀ tgt d, r = .inl tgt → tgt.code = .decl d →
      c.callee = .external d) (beginCall cfg m fn ρ c : M _) := by
  unfold beginCall
  split
  · repeat (first
      | exact Rets.throw _
      | exact Rets.pure fun tgt d h => nomatch h
      | (refine Rets.bind fun _ => ?_)
      | split
      | (dsimp only))
  · rename_i callee _
    refine Rets.bind_of (resolve_code m ρ c c.callee hni) fun r hr => ?_
    split
    · exact Rets.bind fun _ => Rets.bind fun _ => Rets.throw _
    · rename_i code
      have hcd := fun d => hr code d rfl
      refine Rets.bind fun _ => Rets.bind fun _ => Rets.bind fun _ => ?_
      dsimp only
      split
      · refine Rets.bind fun _ => ?_
        split
        · exact Rets.bind fun _ => Rets.bind fun _ => Rets.throw _
        · exact Rets.bind fun _ => Rets.bind fun _ =>
            Rets.pure fun tgt d h hd => by cases h; exact hcd d hd
      · split
        · exact Rets.bind fun _ => Rets.bind fun _ => Rets.throw _
        · exact Rets.bind fun _ => Rets.bind fun _ =>
            Rets.pure fun tgt d h hd => by cases h; exact hcd d hd

/-- `init` starts an environment frame only for a declaration's call target, with its arguments,
not in exit processing. -/
theorem init_env (cfg : SemCfg) (m : Module) (c : CallTarget) :
    Rets (fun fr => ∀ e, fr = CallFrame.env e → c.code = .decl e.decl ∧ e.args = c.args ∧
      e.exit = none) (init cfg m c : M CallFrame) := by
  unfold init
  split
  · repeat (first
      | exact Rets.throw _
      | exact Rets.pure fun e h => nomatch h
      | (refine Rets.bind fun _ => ?_)
      | split
      | (dsimp only))
  · rename_i d hd
    exact Rets.bind fun dc => Rets.pure fun e h => by cases h; exact ⟨hd, rfl, rfl⟩
  · exact Rets.throw _

/-- What an acting environment frame `e`'s step keeps: an acting environment frame it continues
with has `e`'s arguments and declaration, and it suspends nothing. -/
def EnvKeep (e : EnvFrame) : StepRes → Prop
  | .inl (.env e') => e'.exit = none → e'.args = e.args ∧ e'.decl = e.decl
  | .inl (.fn _) => True
  | .inr (.inl _) => True
  | .inr (.inr _) => False

/-- `beginExit` puts the frame in exit processing. -/
theorem beginExit_keep (e e0 : EnvFrame) (how : EnvExit) :
    Rets (EnvKeep e0) (beginExit e how : M StepRes) := by
  unfold beginExit
  repeat (first
    | exact Rets.throw _
    | exact Rets.pure fun h => nomatch h
    | (refine Rets.bind fun _ => ?_)
    | split
    | (dsimp only))

-- The case split over `envStep`'s built-in arm exceeds the default budget.
set_option maxHeartbeats 1000000 in
/-- **An acting environment frame's step** keeps its arguments and declaration (`EnvKeep`), in a
module whose declarations are built-ins: it stays (`started`, `hang`), starts exit processing,
returns, or fails. -/
theorem envStep_keep (cfg : SemCfg) {m : Module} (hd : DeclsBuiltin m) (e : EnvFrame)
    (he : e.exit = none) : Rets (EnvKeep e) (envStep cfg m e : M StepRes) := by
  unfold envStep
  split
  · rename_i how he'
    rw [he] at he'; cases he'
  refine Rets.bind_of (decl?_shape m e.decl) fun dc hdc => ?_
  obtain ⟨f, hf, -⟩ := hd _ _ hdc
  split
  · repeat (first
      | exact Rets.throw _
      | exact Rets.pure trivial
      | exact Rets.pure fun _ => ⟨rfl, rfl⟩
      | exact Rets.bind_of (beginExit_keep _ e _ _) fun _ h => Rets.pure h
      | exact beginExit_keep _ e _ _
      | (refine Rets.bind fun _ => ?_)
      | split
      | (dsimp only))
  · rename_i hn
    rw [hf] at hn
    exact absurd hn (by simp)

/-- A function frame's resumption continues no environment frame. -/
theorem fnResume_noEnv (m : Module) (fr : FnFrame) (r : Ret) :
    Rets (fun y : CallFrame ⊕ Ret => ∀ e, y ≠ .inl (.env e)) (fnResume m fr r : M _) := by
  unfold fnResume
  repeat (first
    | exact Rets.throw _
    | exact Rets.pure fun e h => nomatch h
    | exact Rets.bind_of (takeJump_shape _ _ _ _ _ _) fun _ ⟨_, hx⟩ =>
        Rets.pure fun e h => by subst hx; exact nomatch h
    | (refine Rets.bind fun _ => ?_)
    | split
    | (dsimp only))

end Pieces

/-! ## A function frame's call -/

/-- **A function frame's step that suspends it** ran a `call` head: the frame's function and
block, the call instruction at its position, `beginCall` at the step's state returned the target,
and the suspended frame keeps the function, block, position and registers. In a module with no
`invoke`. -/
theorem fnStep_call_run {m : Module} (hni : NoInvoke m) {fr : FnFrame} {o : Orc} {s s' : St}
    {l : List Event} {tgt : CallTarget} {susp : CallFrame}
    (h : (letI : Who := Who.main; (fnStep {} m fr : M StepRes)).run o s =
      .ret l (.ok (.inr (.inr (tgt, susp))), s')) :
    ∃ fn b c, m.funcs[fr.fn]? = some fn ∧ fn.blocks[fr.blk]? = some b ∧
      b.insts[fr.pc]? = some (.call c) ∧ BeginCallTo m fn fr.env c o s tgt ∧
      ∃ fr', susp = .fn fr' ∧ fr'.fn = fr.fn ∧ fr'.blk = fr.blk ∧ fr'.pc = fr.pc ∧
        fr'.env = fr.env := by
  letI : Who := Who.main
  unfold fnStep at h
  obtain ⟨_, fn, s1', _, h1a, hr1⟩ := run_bind_ok_inv h
  obtain ⟨hfe, e1⟩ := UBFreeOracleIndepAFnStep.func?_run h1a
  obtain ⟨_, b, s2, l2, h2a, hr2⟩ := run_bind_ok_inv hr1
  obtain ⟨hb, e2⟩ := UBFreeOracleIndepAFnStep.block?_run h2a
  rw [e2, e1] at hr2
  split at hr2
  · rename_i c0 hc1
    obtain ⟨_, r, s3, _, h3, h4⟩ := run_bind_ok_inv hr2
    cases r with
    | inr v => dsimp only at h4; rw [SemM.run_pure] at h4; cases h4
    | inl tgt' =>
      have key : tgt' = tgt ∧ ∃ fr', susp = .fn fr' ∧ fr'.fn = fr.fn ∧ fr'.blk = fr.blk ∧
          fr'.pc = fr.pc ∧ fr'.env = fr.env := by
        dsimp only at h4
        split at h4
        · obtain ⟨_, _, s4, _, -, h6⟩ := run_bind_ok_inv h4
          obtain ⟨_, cr, s5, _, -, h8⟩ := run_bind_ok_inv h6
          rw [SemM.run_pure] at h8; cases h8
          exact ⟨rfl, _, rfl, rfl, rfl, rfl, rfl⟩
        · obtain ⟨_, cr, s5, _, -, h8⟩ := run_bind_ok_inv h4
          rw [SemM.run_pure] at h8; cases h8
          exact ⟨rfl, _, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨rfl, hfr⟩ := key
      exact ⟨fn, b, c0, hfe, hb, hc1, ⟨_, _, h3⟩, hfr⟩
  · obtain ⟨_, _, _, _, -, h5⟩ := run_bind_ok_inv hr2
    rw [SemM.run_pure] at h5; cases h5
  · refine absurd rfl ((?_ : Rets (fun y : StepRes => ∀ t u, y ≠ .inr (.inr (t, u))) _)
      o s _ _ _ hr2 tgt susp)
    repeat (first
      | exact Rets.throw _
      | exact Rets.pure fun t u h => nomatch h
      | (refine Rets.bind fun _ => ?_)
      | split
      | (dsimp only))
  · refine absurd rfl ((?_ : Rets (fun y : StepRes => ∀ t u, y ≠ .inr (.inr (t, u))) _)
      o s _ _ _ hr2 tgt susp)
    split
    all_goals repeat (first
      | (exfalso; exact hni _ _ _ _ hfe hb _ _ _ ‹_›)
      | exact Rets.throw _
      | exact Rets.pure fun t u h => nomatch h
      | exact Rets.bind_of (takeJump_shape _ _ _ _ _ _) fun _ ⟨_, hx⟩ =>
          Rets.pure fun t u h => by subst hx; exact nomatch h
      | exact rets_mono (leave_shape _ _ _) fun _ hx t u h => by subst hx; exact nomatch h
      | (refine Rets.bind fun _ => ?_)
      | split
      | (dsimp only))

/-- `mainSetupG` calls `main`'s function. -/
theorem mainSetup_code {m : Module} {f : FnId} {args : M (List Val)} {o : Orc} {s s' : St}
    {l : List Event} {c : CallTarget} (h : (mainSetupG m f args).run o s = .ret l (.ok c, s')) :
    c.code = .fn f := by
  have : Rets (fun c : CallTarget => c.code = .fn f) (mainSetupG m f args) := by
    unfold mainSetupG
    exact Rets.bind fun _ => Rets.bind fun _ => Rets.pure rfl
  exact this o s l c s' h

/-! ## The invariant along the run -/

/-- **The call site of a call to declaration `d`** with target `tgt`, below which is `st`: the
frame on top of `st` is the caller, suspended; it was reached at its call instruction as `fr0`
(same function, block, position and registers) at state `s0`; the call's callee is `.external d`,
and its `beginCall` at `s0` returned `tgt`. -/
def CallSiteOf (m : Module) (f : FnId) (o : Orc) (tgt : CallTarget) (st : List CallFrame)
    (d : DeclId) : Prop :=
  ∃ fr st' fr0 s0 c fn, st = .fn fr :: st' ∧
    ReachL m f (argcArgsL "todo") o (.exec (.fn fr0) st', s0) ∧
    fr0.fn = fr.fn ∧ fr0.blk = fr.blk ∧ fr0.pc = fr.pc ∧ fr0.env = fr.env ∧
    headInst m fr0 = some (.call c) ∧ c.callee = .external d ∧
    m.funcs[fr0.fn]? = some fn ∧ BeginCallTo m fn fr0.env c o s0 tgt

/-- **The invariant**: a pending call to a declaration has its call site, and an acting
environment frame (not in exit processing) has the call site of the call that started it, whose
target's arguments are the frame's. -/
def SiteInv (m : Module) (f : FnId) (o : Orc) (x : MCfg) : Prop :=
  (∀ tgt st d, x.1 = .call tgt st → tgt.code = .decl d → CallSiteOf m f o tgt st d) ∧
  (∀ e st, x.1 = .exec (.env e) st → e.exit = none →
    ∃ tgt, CallSiteOf m f o tgt st e.decl ∧ tgt.args = e.args)

-- The case split over the machine's six transitions exceeds the default budget.
set_option maxHeartbeats 1000000 in
/-- **`SiteInv` at every `ReachL` configuration** of the `"todo"` run of an F6 module. -/
theorem siteInv_reach {p : Equiv.Fragment.Prog} {m : Module} {f : FnId} {o : Orc}
    (hp : Equiv.Fragment.InF6 p) (hc : Equiv.Corr.CorrP p m) {x : MCfg}
    (hx : ReachL m f (argcArgsL "todo") o x) : SiteInv m f o x := by
  have hd := declsBuiltin_of_ctx hp hc
  have hnr := noResume_of_corrP hc
  have hni := noInvoke_of_corrP hc
  induction hx with
  | @start l c s h =>
    refine ⟨fun tgt st d hx hcd => ?_, fun e st hx _ => by cases hx⟩
    cases hx
    rw [mainSetup_code h] at hcd; cases hcd
  | @step x x' l hx hm ih =>
    letI : Who := Who.main
    have hS := shapeMS_reach hnr hd hx
    have hhd := handlers_reachL hd hx
    have h := machineT_inl hm
    obtain ⟨c, s⟩ := x
    obtain ⟨c', s'⟩ := x'
    simp only at h ih hS hhd ⊢
    have none_call : ∀ (P : Prop), (∀ tgt st, c' ≠ .call tgt st) → P →
        (∀ tgt st d, c' = .call tgt st → tgt.code = .decl d → CallSiteOf m f o tgt st d) ∧ P :=
      fun _ hn hP => ⟨fun tgt st _ h0 => absurd h0 (hn tgt st), hP⟩
    rcases c with ⟨cc, st⟩ | ⟨fr0, st⟩ | ⟨r, st⟩
    · -- `init`
      obtain ⟨y, h1, h2⟩ := run_map_ok h
      simp only [Sum.inl.injEq] at h2; subst h2
      refine none_call _ (fun _ _ h0 => nomatch h0) fun e st0 h0 hex => ?_
      cases h0
      obtain ⟨hcd, hargs, -⟩ := init_env {} m cc o s _ _ _ h1 e rfl
      exact ⟨cc, ih.1 cc st e.decl rfl hcd, hargs.symm⟩
    · cases fr0 with
      | fn fr =>
        obtain ⟨y, h1, h2⟩ := run_map_ok h
        have hF := fnStep_shape {} hnr fr o s _ _ _ h1
        rcases y with fr' | r | ⟨tgt, susp⟩
        · simp only [FVM.execK_inl, Sum.inl.injEq] at h2; subst h2
          cases fr' with
          | fn _ => exact none_call _ (fun _ _ h0 => nomatch h0) fun _ _ h0 => nomatch h0
          | env _ => exact hF.elim
        · simp only [FVM.execK_ret, Sum.inl.injEq] at h2; subst h2
          exact none_call _ (fun _ _ h0 => nomatch h0) fun _ _ h0 => nomatch h0
        · simp only [FVM.execK_call, Sum.inl.injEq] at h2; subst h2
          refine ⟨fun tgt0 st0 d h0 hcd => ?_, fun _ _ h0 => nomatch h0⟩
          cases h0
          obtain ⟨fn, b, c0, hfn, hb, hi, hbc, fr', rfl, h1', h2', h3', h4'⟩ := fnStep_call_run hni h1
          have hL := callL5_of_ctx hp hc hfn hb hi
          obtain ⟨l0, s0', hrun⟩ := hbc
          have hcl := beginCall_code {} m fn fr.env c0 (callee_of_callL5 hL) o s l0 _ s0' hrun
            _ d rfl hcd
          exact ⟨fr', st, fr, s, c0, fn, rfl, hx, h1'.symm, h2'.symm, h3'.symm, h4'.symm,
            by simp [headInst, hfn, hb, hi], hcl, hfn, ⟨l0, s0', hrun⟩⟩
      | env e =>
        obtain ⟨y, h1, h2⟩ := run_map_ok h
        simp only [sem] at h1
        cases hex : e.exit with
        | some how =>
          have hE' : (envStep {} m e : M StepRes) = exitStep m e how := by
            unfold envStep; simp only [hex]
          rw [hE'] at h1
          unfold exitStep at h1
          obtain ⟨_, a, sA, _, hA, hB2⟩ := run_bind_ok_inv h1
          rw [IR.run_get] at hA; cases hA
          simp only [hhd] at hB2
          cases how with
          | main =>
            simp only [throwIllFormed] at hB2
            exact absurd (show (throw _ : M StepRes).run o s = _ from hB2)
              (by rw [SemM.run_throw]; simp)
          | status c0 =>
            simp only at hB2; exact absurd hB2 (by rw [SemM.run_throw]; simp)
          | ret v =>
            rw [SemM.run_pure] at hB2; cases hB2
            simp only [FVM.execK_ret, Sum.inl.injEq] at h2; subst h2
            exact none_call _ (fun _ _ h0 => nomatch h0) fun _ _ h0 => nomatch h0
        | none =>
          obtain ⟨tgt, hsite, hargs⟩ := ih.2 e st rfl hex
          have hK := envStep_keep {} hd e hex o s _ _ _ h1
          rcases y with fr' | r | ⟨tgt', susp⟩
          · simp only [FVM.execK_inl, Sum.inl.injEq] at h2; subst h2
            refine none_call _ (fun _ _ h0 => nomatch h0) fun e' st0 h0 hex' => ?_
            cases h0
            obtain ⟨ha, hdcl⟩ := hK hex'
            exact ⟨tgt, by rw [hdcl]; exact hsite, hargs.trans ha.symm⟩
          · simp only [FVM.execK_ret, Sum.inl.injEq] at h2; subst h2
            exact none_call _ (fun _ _ h0 => nomatch h0) fun _ _ h0 => nomatch h0
          · exact hK.elim
    · cases st with
      | nil => simp [mstep, SemM.run_pure] at h
      | cons susp st =>
        cases susp with
        | fn fr =>
          obtain ⟨y, h1, h2⟩ := run_map_ok h
          have hK := fnResume_noEnv m fr r o s _ _ _ h1
          rcases y with fr' | r'
          · simp only [FVM.retK_inl, Sum.inl.injEq] at h2; subst h2
            refine none_call _ (fun _ _ h0 => nomatch h0) fun e' st0 h0 _ => ?_
            cases h0; exact absurd rfl (hK e')
          · simp only [FVM.retK_inr, Sum.inl.injEq] at h2; subst h2
            exact none_call _ (fun _ _ h0 => nomatch h0) fun _ _ h0 => nomatch h0
        | env e =>
          obtain ⟨⟨v, rfl⟩, hsusp⟩ := hS
          have he : e.exit ≠ none := hsusp (.env e) List.mem_cons_self
          obtain ⟨y, h1, h2⟩ := run_map_ok h
          obtain ⟨e', rfl, he'⟩ := envResume_shape he v o s _ _ _ h1
          simp only [FVM.retK_inl, Sum.inl.injEq] at h2; subst h2
          refine none_call _ (fun _ _ h0 => nomatch h0) fun e'' st0 h0 hex => ?_
          cases h0; exact absurd hex he'

/-- **Lemma 2 (`envArgs_callSite`), proved**: every reached acting environment frame of the
`"todo"` run has its call site (`SiteInv`'s second half), for `free` and `puts` in particular. -/
theorem envArgs_callSite : EnvArgsCallSiteStmt := by
  intro p m f fn l s1 hctx x hx e st dc hxe hex hdc hname
  obtain ⟨tgt, ⟨fr, st', fr0, s0, c, fnc, rfl, hr0, h1, h2, h3, h4, hh, hcal, hfn, hbc⟩, hargs⟩ :=
    (siteInv_reach hctx.1 hctx.2.1 hx).2 e st hxe hex
  exact ⟨fr, st', fr0, s0, c, fnc, tgt, rfl, hr0, h1, h2, h3, h4, hh, hcal, hfn, hbc, hargs⟩

end Equiv.Whole.ArgvStrEq
