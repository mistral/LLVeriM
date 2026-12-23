import Equiv.Whole.ArgvStrLinkVMalloc
import Equiv.Whole.ArgvStrAccEnvSite

/-!
# The call site of an unstarted `malloc` frame

Proves `mallocCallSite_of_keep (hK : MallocBeginKeep) : MallocCallSiteStmt` (`MallocCallSiteStmt`
in `ArgvStrLinkV`, `MallocBeginKeep` in `ArgvStrLinkVMalloc`, neither
redefined here), by a `ReachL` induction on `MallocInv`, the `malloc` analogue of
`ArgvStrAccEnvSite.SiteInv`:

* a pending call (`.call tgt st`) to the `malloc` declaration's code has its call site in the
  **same state** (`MallocSiteOf`): a function frame `fr0` reached at the configuration's own state,
  whose head calls `.external d` and whose `beginCall` there returned `tgt`. Only `fnStep`'s call
  arm makes a `.call` (`fnStep_call_state`, from `ArgvStrAccEnvSite.fnStep_call_run`'s walk; no
  `invoke`, `NoInvoke`); its callee is `.external d` (`beginCall_code`, `callL5_of_ctx`); and at
  `malloc`, `MallocBeginKeep` gives `beginCall`'s state unchanged and no `tail`, so `fnStep` runs no
  `hideFrame` and returns in the state it started from (`retAttrs` reads only).
* an unstarted, acting `malloc` environment frame (`e.exit = none`, `e.started = false`) has the
  call site of the call `init` started it from, in the same state, with `tgt.args = e.args`:
  `init` at a declaration only looks it up (`init_decl_state`), and no other transition makes such
  a frame: an acting frame's step continues with a started or exiting frame
  (`envStep_noFresh`, in a module of built-in declarations), a function frame's resumption makes
  no environment frame (`fnResume_noEnv`), and a suspended environment frame is exiting
  (`ShapeMS`, `envResume_shape`).

The state equality gives `MallocCallSiteStmt`'s `ticks.int` and `occupied` equalities by `rfl`, and
`MallocBeginKeep` at the call head gives the first operand's value. Nothing else is assumed:
`InF6` and `CorrP` come from `StrCtx`. `mallocCallSite : MallocCallSiteStmt` closes it at
`mallocBeginKeep`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Whole (ReachL mainIdx mainSetupG)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.F6 (oracleOf6)
open Equiv.Corr (DeclsBuiltin)
open FVM.SemM

/-! ## The pieces -/

section Pieces
variable [Who]

/-- What an environment frame's step continues with: a frame that is not both acting and
unstarted; it suspends nothing. -/
def EnvNoFresh : StepRes → Prop
  | .inl (.env e') => e'.exit = none → e'.started = true
  | .inl (.fn _) => True
  | .inr (.inl _) => True
  | .inr (.inr _) => False

/-- `beginExit` continues with an exiting frame. -/
theorem beginExit_noFresh (e : EnvFrame) (how : EnvExit) :
    Rets EnvNoFresh (beginExit e how : M StepRes) := by
  unfold beginExit
  repeat (first
    | exact Rets.throw _
    | exact Rets.pure fun h => nomatch h
    | (refine Rets.bind fun _ => ?_)
    | split
    | (dsimp only))

/-- `withLimits` returns what its body returns. -/
theorem rets_withLimits {α : Type} {P : α → Prop} (e : EnvFrame) {x : M α} (st : α → Bool)
    (hx : Rets P x) : Rets P (withLimits e x st : M α) := by
  unfold withLimits
  exact Rets.bind fun _ => Rets.bind fun _ => Rets.bind_of hx fun r hr =>
    Rets.bind fun _ => Rets.pure hr

/-- An output built-in's end (`Libc.outEnd?`) is a trap, a hang or none: never a system call's next
phase. -/
theorem outEnd_notNext (e : EnvFrame) :
    Rets (fun x : Option Libc.Res => ∀ r, x = some r → ∀ c, r ≠ .next c)
      (Libc.outEnd? e : M (Option Libc.Res)) := by
  unfold Libc.outEnd?
  refine Rets.bind fun _ => ?_
  split <;> exact Rets.pure (by intro r hr c h; subst h; cases hr)

/-- **The F4 built-ins never return a system call's next phase** (`Libc.Res.next`): only
the `.posix`/`.syscall` built-ins make one (`IR/Sem/Sys`); `malloc`/`free` (`execAlloc`) return
a value, and `puts`/`putchar` (`execStdio`) a value or `outEnd?`'s trap or hang. -/
theorem libcExec_notNext (cfg : SemCfg) (m : Module) {f : Libc.Fn}
    (hf : f = .malloc ∨ f = .free ∨ f = .puts ∨ f = .putchar) (e : EnvFrame) (dc : Decl)
    (args : List Val) :
    Rets (fun r : Libc.Res => ∀ c, r ≠ .next c) (Libc.exec cfg m f e dc args : M Libc.Res) := by
  rcases hf with rfl | rfl | rfl | rfl
  · show Rets _ (Libc.execAlloc cfg .malloc e dc args : M Libc.Res)
    unfold Libc.execAlloc
    split
    all_goals first
      | (exfalso; contradiction)
      | exact Rets.throw _
      | exact Rets.bind fun _ => Rets.bind fun _ => Rets.bind fun _ =>
          Rets.pure fun _ h => nomatch h
  · show Rets _ (Libc.execAlloc cfg .free e dc args : M Libc.Res)
    unfold Libc.execAlloc
    split
    all_goals first
      | (exfalso; contradiction)
      | exact Rets.throw _
      | exact Rets.bind fun _ => Rets.bind fun _ => Rets.pure fun _ h => nomatch h
  all_goals
    show Rets _ (Libc.execStdio cfg _ e dc args : M Libc.Res)
    unfold Libc.execStdio
    split
    · refine Rets.bind fun _ => Rets.bind fun _ => Rets.bind_of (outEnd_notNext e) fun x hx => ?_
      cases x with
      | some r => exact Rets.pure (hx r rfl)
      | none =>
        refine Rets.bind fun y => ?_
        split
        · exact Rets.pure fun _ h => nomatch h
        · exact Rets.bind fun _ => Rets.pure fun _ h => nomatch h
    · refine Rets.bind fun _ => Rets.bind_of (outEnd_notNext e) fun x hx => ?_
      cases x with
      | some r => exact Rets.pure (hx r rfl)
      | none =>
        refine Rets.bind fun y => ?_
        split
        · exact Rets.pure fun _ h => nomatch h
        · exact Rets.bind fun _ => Rets.pure fun _ h => nomatch h
    all_goals first | exact Rets.throw _ | (exfalso; simp_all) | skip

-- The case split over `envStep`'s built-in arm exceeds the default budget.
set_option maxHeartbeats 1000000 in
/-- **An acting environment frame's step** never continues with an acting, unstarted frame, and
suspends nothing, in a module whose declarations are built-ins: it continues started (`started`,
`hang`), starts exit processing, returns, or fails. -/
theorem envStep_noFresh (cfg : SemCfg) {m : Module} (hd : DeclsBuiltin m) (e : EnvFrame)
    (he : e.exit = none) : Rets EnvNoFresh (envStep cfg m e : M StepRes) := by
  unfold envStep
  split
  · rename_i how he'
    rw [he] at he'; cases he'
  refine Rets.bind_of (decl?_shape m e.decl) fun dc hdc => ?_
  obtain ⟨f, hf, hf4⟩ := hd _ _ hdc
  split
  · rename_i f' hf'
    rw [hf] at hf'; cases hf'
    repeat (first
      | exact Rets.throw _
      | (refine Rets.bind_of (rets_withLimits e _ (libcExec_notNext cfg m hf4 e dc _))
          fun r hr => ?_)
      | exact absurd rfl (hr _)
      | exact Rets.pure trivial
      | exact Rets.pure fun _ => rfl
      | exact Rets.pure fun _ => by assumption
      | exact Rets.bind_of (beginExit_noFresh _ _) fun _ h => Rets.pure h
      | exact beginExit_noFresh _ _
      | (refine Rets.bind fun _ => ?_)
      | split
      | (dsimp only))
  · rename_i hn
    rw [hf] at hn
    exact absurd hn (by simp)

end Pieces

/-- **`init` at a declaration's code keeps the state**: it only looks the declaration up. -/
theorem init_decl_state {m : Module} {c : CallTarget} {d : DeclId} (hcd : c.code = .decl d)
    {o : Orc} {s s' : St} {l : List Event} {y : CallFrame}
    (h : (letI : Who := Who.main; (init {} m c : M CallFrame)).run o s = .ret l (.ok y, s')) :
    s' = s := by
  letI : Who := Who.main
  unfold init at h
  simp only [hcd] at h
  obtain ⟨_, dc, s1, _, h1, h2⟩ := run_bind_ok_inv h
  cases UBFreeOracleIndepAFnStep.decl?_run h1
  rw [SemM.run_pure] at h2; cases h2; rfl

/-- **A function frame's step that suspends it** ran a `call` head, whose `beginCall` at the step's
state returned the target in some state `s1`; if the call is not `tail`/`musttail`, the step ends
in `s1` (no `hideFrame`; `retAttrs` reads only). In a module with no `invoke`. -/
theorem fnStep_call_state {m : Module} (hni : NoInvoke m) {fr : FnFrame} {o : Orc} {s s' : St}
    {l : List Event} {tgt : CallTarget} {susp : CallFrame}
    (h : (letI : Who := Who.main; (fnStep {} m fr : M StepRes)).run o s =
      .ret l (.ok (.inr (.inr (tgt, susp))), s')) :
    ∃ fn b c l0 s1, m.funcs[fr.fn]? = some fn ∧ fn.blocks[fr.blk]? = some b ∧
      b.insts[fr.pc]? = some (.call c) ∧
      (letI : Who := Who.main; (beginCall {} m fn fr.env c : M (CallTarget ⊕ Val))).run o s =
        .ret l0 (.ok (.inl tgt), s1) ∧
      ((c.tail == .tail || c.tail == .musttail) = false → s' = s1) := by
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
      have key : tgt' = tgt ∧ ((c0.tail == .tail || c0.tail == .musttail) = false → s' = s3) := by
        dsimp only at h4
        split at h4
        · rename_i htl
          obtain ⟨_, _, s4, _, -, h6⟩ := run_bind_ok_inv h4
          obtain ⟨_, cr, s5, _, -, h8⟩ := run_bind_ok_inv h6
          rw [SemM.run_pure] at h8; cases h8
          exact ⟨rfl, fun hf => by simp_all⟩
        · obtain ⟨_, cr, s5, _, h7, h8⟩ := run_bind_ok_inv h4
          rw [SemM.run_pure] at h8; cases h8
          exact ⟨rfl, fun _ => UBFreeOracleIndepAFnStep.retAttrs_run h7⟩
      obtain ⟨rfl, hs⟩ := key
      exact ⟨fn, b, c0, _, s3, hfe, hb, hc1, h3, hs⟩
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

/-! ## The invariant along the run -/

/-- **The call site of a call to declaration `d` with target `tgt`, in state `s`**: a function
frame `fr0` reached in state `s` whose head calls `.external d`, and whose `beginCall` in `s`
returned `tgt`. -/
def MallocSiteOf (m : Module) (f : FnId) (o : Orc) (tgt : CallTarget) (d : DeclId) (s : St) :
    Prop :=
  ∃ fr0 st0 c fn, ReachL m f (argcArgsL "todo") o (.exec (.fn fr0) st0, s) ∧
    headInst m fr0 = some (.call c) ∧ c.callee = .external d ∧
    m.funcs[fr0.fn]? = some fn ∧ BeginCallTo m fn fr0.env c o s tgt

/-- **The invariant**: a pending call to the `malloc` declaration, and an acting, unstarted
`malloc` environment frame, have their call site in the configuration's own state; the frame's
arguments are the call target's. -/
def MallocInv (m : Module) (f : FnId) (o : Orc) (x : MCfg) : Prop :=
  (∀ tgt st d dc, x.1 = .call tgt st → tgt.code = .decl d → m.decls[d]? = some dc →
    dc.name = "malloc" → MallocSiteOf m f o tgt d x.2) ∧
  (∀ e st dc, x.1 = .exec (.env e) st → e.exit = none → e.started = false →
    m.decls[e.decl]? = some dc → dc.name = "malloc" →
    ∃ tgt, MallocSiteOf m f o tgt e.decl x.2 ∧ tgt.args = e.args)

-- The case split over the machine's six transitions exceeds the default budget.
set_option maxHeartbeats 1000000 in
/-- **`MallocInv` at every `ReachL` configuration** of the `"todo"` run of an F6 module, given
`MallocBeginKeep`. -/
theorem mallocInv_reach (hK : MallocBeginKeep) {p : Equiv.Fragment.Prog} {m : Module} {f : FnId}
    {o : Orc} (hp : Equiv.Fragment.InF6 p) (hc : Equiv.Corr.CorrP p m) {x : MCfg}
    (hx : ReachL m f (argcArgsL "todo") o x) : MallocInv m f o x := by
  have hd := declsBuiltin_of_ctx hp hc
  have hnr := noResume_of_corrP hc
  have hni := noInvoke_of_corrP hc
  induction hx with
  | @start l c s h =>
    refine ⟨fun tgt st d dc hx hcd _ _ => ?_, fun e st _ hx => by cases hx⟩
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
        (∀ tgt st d dc, c' = .call tgt st → tgt.code = .decl d → m.decls[d]? = some dc →
          dc.name = "malloc" → MallocSiteOf m f o tgt d s') ∧ P :=
      fun _ hn hP => ⟨fun tgt st _ _ h0 => absurd h0 (hn tgt st), hP⟩
    rcases c with ⟨cc, st⟩ | ⟨fr0, st⟩ | ⟨r, st⟩
    · -- `init`
      obtain ⟨y, h1, h2⟩ := run_map_ok h
      simp only [Sum.inl.injEq] at h2; subst h2
      refine none_call _ (fun _ _ h0 => nomatch h0) fun e st0 dc h0 hex _ hdc hname => ?_
      cases h0
      obtain ⟨hcd, hargs, -⟩ := init_env {} m cc o s _ _ _ h1 e rfl
      rw [init_decl_state hcd h1]
      exact ⟨cc, ih.1 cc st e.decl dc rfl hcd hdc hname, hargs.symm⟩
    · cases fr0 with
      | fn fr =>
        obtain ⟨y, h1, h2⟩ := run_map_ok h
        have hF := fnStep_shape {} hnr fr o s _ _ _ h1
        rcases y with fr' | r | ⟨tgt, susp⟩
        · simp only [FVM.execK_inl, Sum.inl.injEq] at h2; subst h2
          cases fr' with
          | fn _ => exact none_call _ (fun _ _ h0 => nomatch h0) fun _ _ _ h0 => nomatch h0
          | env _ => exact hF.elim
        · simp only [FVM.execK_ret, Sum.inl.injEq] at h2; subst h2
          exact none_call _ (fun _ _ h0 => nomatch h0) fun _ _ _ h0 => nomatch h0
        · simp only [FVM.execK_call, Sum.inl.injEq] at h2; subst h2
          refine ⟨fun tgt0 st0 d dc h0 hcd hdc hname => ?_, fun _ _ _ h0 => nomatch h0⟩
          cases h0
          obtain ⟨fn, b, c0, l0, s1, hfn, hb, hi, hrun, hs⟩ := fnStep_call_state hni h1
          have hL := callL5_of_ctx hp hc hfn hb hi
          have hcl := beginCall_code {} m fn fr.env c0 (callee_of_callL5 hL) o s l0 _ s1 hrun
            _ d rfl hcd
          obtain ⟨hs1, htl, -⟩ := hK p m hp hc fr.fn fn fr.blk fr.pc b c0 d dc fr.env o s s1 l0
            _ hfn hb hi hcl hdc hname hrun
          rw [hs htl, hs1]
          exact ⟨fr, st, c0, fn, hx, by simp [headInst, hfn, hb, hi], hcl, hfn, ⟨l0, s1, hrun⟩⟩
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
            exact none_call _ (fun _ _ h0 => nomatch h0) fun _ _ _ h0 => nomatch h0
        | none =>
          have hK' := envStep_noFresh {} hd e hex o s _ _ _ h1
          rcases y with fr' | r | ⟨tgt', susp⟩
          · simp only [FVM.execK_inl, Sum.inl.injEq] at h2; subst h2
            refine none_call _ (fun _ _ h0 => nomatch h0) fun e' st0 _ h0 hex' hst _ _ => ?_
            cases h0
            rw [hK' hex'] at hst; cases hst
          · simp only [FVM.execK_ret, Sum.inl.injEq] at h2; subst h2
            exact none_call _ (fun _ _ h0 => nomatch h0) fun _ _ _ h0 => nomatch h0
          · exact hK'.elim
    · cases st with
      | nil => simp [mstep, SemM.run_pure] at h
      | cons susp st =>
        cases susp with
        | fn fr =>
          obtain ⟨y, h1, h2⟩ := run_map_ok h
          have hK' := fnResume_noEnv m fr r o s _ _ _ h1
          rcases y with fr' | r'
          · simp only [FVM.retK_inl, Sum.inl.injEq] at h2; subst h2
            refine none_call _ (fun _ _ h0 => nomatch h0) fun e' st0 _ h0 _ _ _ _ => ?_
            cases h0; exact absurd rfl (hK' e')
          · simp only [FVM.retK_inr, Sum.inl.injEq] at h2; subst h2
            exact none_call _ (fun _ _ h0 => nomatch h0) fun _ _ _ h0 => nomatch h0
        | env e =>
          obtain ⟨⟨v, rfl⟩, hsusp⟩ := hS
          have he : e.exit ≠ none := hsusp (.env e) List.mem_cons_self
          obtain ⟨y, h1, h2⟩ := run_map_ok h
          obtain ⟨e', rfl, he'⟩ := envResume_shape he v o s _ _ _ h1
          simp only [FVM.retK_inl, Sum.inl.injEq] at h2; subst h2
          refine none_call _ (fun _ _ h0 => nomatch h0) fun e'' st0 _ h0 hex _ _ _ => ?_
          cases h0; exact absurd hex he'

/-- **`MallocCallSiteStmt` from `MallocBeginKeep`**: the reached call head is the one `MallocInv`
keeps, in the frame's own state (so the `ticks.int` and `occupied` equalities are `rfl`), and
`MallocBeginKeep` at that head gives the first operand's value, the frame's size argument. -/
theorem mallocCallSite_of_keep (hK : MallocBeginKeep) : MallocCallSiteStmt := by
  intro p m f fn l s1 hctx x hx e st dc k hxe hex hst hdc hname harg
  obtain ⟨tgt, ⟨fr0, st0, c, fnc, hr0, hh, hcal, hfn, ⟨l0, s', hrun⟩⟩, hargs⟩ :=
    (mallocInv_reach hK hctx.1 hctx.2.1 hx).2 e st dc hxe hex hst hdc hname
  obtain ⟨b, hb, hi⟩ := headInst_someLV hfn hh
  obtain ⟨-, -, a, k', ha, htk, hov⟩ := hK p m hctx.1 hctx.2.1 fr0.fn fnc fr0.blk fr0.pc b c
    e.decl dc fr0.env _ x.2 s' l0 tgt hfn hb hi hcal hdc hname hrun
  rw [hargs, harg] at htk
  cases htk
  exact ⟨fr0, st0, x.2, c, a, hr0, hh, hcal, ha, hov, rfl, rfl⟩

/-- **`MallocCallSiteStmt`, proved**: `mallocCallSite_of_keep` at `mallocBeginKeep`. It is
`strLinkV_of_chain`'s
`hMal`. -/
theorem mallocCallSite : MallocCallSiteStmt := mallocCallSite_of_keep mallocBeginKeep

end Equiv.Whole.ArgvStrEq
