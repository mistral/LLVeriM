import Equiv.Whole.StartLinkMallocRoomUExtract
import Equiv.Whole.UBFreeOracleIndepARootOff
import Equiv.Whole.ArgvStrLinkVMallocSite

/-!
# `sysNone_of_reachL : SysNoneMalloc`

`StartLinkMallocRoomUExtract.SysNoneMalloc`:
at a reached configuration, an environment frame of the built-in `malloc` has no pending system
call (`e.sys = none`).

**Invariant** (`SysInv`): every frame of the configuration (`UBFreeOracleIndepARootOff.frames`:
the running one and the suspended ones) is `SysOk`: a function frame always, an environment frame
whose declaration is the built-in `malloc` when its `sys` is `none`. By induction on `ReachL`,
following `UBFreeOracleIndepARootOff.botL_of_reach`:

* **start**: `rootStack = [.env EnvFrame.start]`, whose `sys` is the default `none`.
* **`init`** (`init_sys`): a declaration's frame is built with the default `sys := none`.
* **`fnStep`** (`fnStep_noEnv`): a function frame's step continues with or suspends a function frame,
  never an environment frame.
* **`envStep`, acting** (`e.exit = none`): every environment frame it continues with or suspends has
  `e`'s declaration (`envStep_decl`: `beginExit`, `hang`, `Libc.Res.next`, `firstChecks`/`elide`
  and the callback's suspended frame keep `decl`). At a `malloc` frame it also keeps `sys`
  (`envStep_mallocSys`): the built-in arm's frames are `e`, `{e with exit}` and
  `{e with started := true}`; the `.next` arm (`{e with sys := some c}`) is unreachable, since
  `malloc`'s `Libc.exec` (`execAlloc`) never returns `Libc.Res.next`
  (`ArgvStrEq.libcExec_notNext` under `withLimits`).
* **`envStep`, exiting** (`exitStep`): continues with nothing and suspends `.env e` itself
  (`UBFreeOracleIndepARootOff.rets_exitStepNL`).
* **`fnResume`**: continues with no environment frame (`ArgvStrEq.fnResume_noEnv`).
* **`EnvFrame.resume`** (`envResume_sys`): continues with `e` or `{e with exit}`.

No premise beyond `ReachL`: no `LibOk`, no `DeclsBuiltin`, no setting. Axioms: the standard three.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.StartLinkMallocSysNone

open Equiv.Whole (ReachL)
open Equiv.Whole.UBFreeOracleIndepARootOff (frames rets_exitStepNL)
open Equiv.Whole.UBFreeOracleIndepAReach (machineT_inl run_map_ok)
open Equiv.Whole.ArgvStrEq (rets_mono decl?_shape takeJump_shape leave_shape fnResume_noEnv
  rets_withLimits libcExec_notNext)
open Equiv.Whole.UBFreeOracleIndepAEnvCase (rets_beginExit)

/-- **A frame's clause**: an environment frame of the built-in `malloc` has no pending system
call. -/
def SysOk (m : Module) : CallFrame → Prop
  | .fn _ => True
  | .env e => ∀ dc, m.decls[e.decl]? = some dc → dc.builtin? = some .malloc → e.sys = none

/-- **The invariant**: every frame of the configuration is `SysOk`. -/
def SysInv (m : Module) (x : MCfg) : Prop :=
  ∀ fr ∈ frames x.1, SysOk m fr

/-- What a step continues with or suspends: every environment frame among them satisfies `P`. -/
def EnvKeepP (P : EnvFrame → Prop) : StepRes → Prop
  | .inl (.env e') => P e'
  | .inl (.fn _) => True
  | .inr (.inl _) => True
  | .inr (.inr (_, .env e')) => P e'
  | .inr (.inr (_, .fn _)) => True

/-- A function frame's step continues with or suspends no environment frame. -/
def NoEnv : StepRes → Prop
  | .inl (.env _) => False
  | .inl (.fn _) => True
  | .inr (.inl _) => True
  | .inr (.inr (_, .env _)) => False
  | .inr (.inr (_, .fn _)) => True

theorem EnvKeepP.mono2 {P Q R : EnvFrame → Prop} {y : StepRes} (hp : EnvKeepP P y)
    (hq : EnvKeepP Q y) (h : ∀ e', P e' → Q e' → R e') : EnvKeepP R y := by
  rcases y with (f | f) | r | ⟨cc, f | f⟩
  all_goals first | trivial | exact h _ hp hq

section Pieces
variable [Who]

/-- `init` starts a declaration's frame with no pending system call. -/
theorem init_sys (cfg : SemCfg) (m : Module) (c : CallTarget) :
    Rets (SysOk m) (init cfg m c : M CallFrame) := by
  unfold init
  repeat (first
    | exact Rets.throw _
    | exact Rets.pure trivial
    | exact Rets.pure (fun _ _ _ => rfl)
    | (refine Rets.bind fun _ => ?_)
    | split
    | (dsimp only))

/-- **A function frame's step** continues with or suspends a function frame. -/
theorem fnStep_noEnv (cfg : SemCfg) (m : Module) (fr : FnFrame) :
    Rets NoEnv (fnStep cfg m fr : M StepRes) := by
  unfold fnStep
  repeat (first
    | exact Rets.throw _
    | exact Rets.pure trivial
    | exact Rets.bind_of (takeJump_shape _ _ _ _ _ _) fun _ ⟨_, h⟩ => h ▸ Rets.pure trivial
    | exact rets_mono (leave_shape _ _ _) fun _ h => h ▸ trivial
    | (refine Rets.bind fun _ => ?_)
    | split
    | (dsimp only))

/-- The first step's checks keep the frame's declaration. -/
theorem firstChecks_decl (dc : Decl) (e : EnvFrame) :
    Rets (fun e' : EnvFrame => e'.decl = e.decl) (e.firstChecks dc : M EnvFrame) := by
  unfold EnvFrame.firstChecks EnvFrame.elide
  repeat (first
    | exact Rets.throw _
    | exact Rets.pure rfl
    | (refine Rets.bind fun _ => ?_)
    | split
    | (dsimp only))

/-- A walk proving `EnvKeepP (·.decl = e.decl)` once the frame `e'` with `he' : e'.decl = e.decl`
is bound. -/
macro "env_decl_walk" : tactic => `(tactic| repeat (first
    | exact Rets.throw _
    | exact Rets.pure trivial
    | exact Rets.pure ‹_›
    | exact Rets.bind_of (rets_beginExit _ _) fun y hy => Rets.pure (by subst hy; assumption)
    | exact rets_mono (rets_beginExit _ _) fun y hy => by subst hy; assumption
    | (refine Rets.bind fun _ => ?_)
    | split
    | (dsimp only)))

-- The walk over the environment model's actions exceeds the default budget.
set_option maxHeartbeats 4000000 in
/-- **The environment's step** (`EnvFrame.step`) continues with or suspends frames of `e`'s
declaration. -/
theorem envFrameStep_decl (cfg : SemCfg) (m : Module) (dc : Decl) (e : EnvFrame) :
    Rets (EnvKeepP fun e' => e'.decl = e.decl) (EnvFrame.step cfg m dc e : M StepRes) := by
  unfold EnvFrame.step
  dsimp only
  split
  · refine Rets.bind_of (Q := fun e' : EnvFrame => e'.decl = e.decl) (Rets.pure rfl)
      fun e' he' => ?_
    env_decl_walk
  · refine Rets.bind_of (firstChecks_decl dc e) fun e' he' => ?_
    env_decl_walk

-- The case split over `envStep`'s built-in arm exceeds the default budget.
set_option maxHeartbeats 1000000 in
/-- **An acting environment frame's step** continues with or suspends frames of its declaration. -/
theorem envStep_decl (cfg : SemCfg) (m : Module) (e : EnvFrame) (hex : e.exit = none) :
    Rets (EnvKeepP fun e' => e'.decl = e.decl) (envStep cfg m e : M StepRes) := by
  unfold envStep
  split
  · rename_i how he'
    rw [hex] at he'; cases he'
  refine Rets.bind_of (decl?_shape m e.decl) fun dc _ => ?_
  repeat (first
    | exact Rets.throw _
    | exact Rets.pure trivial
    | exact Rets.pure rfl
    | exact envFrameStep_decl cfg m dc e
    | exact Rets.bind_of (rets_beginExit _ _) fun y hy => Rets.pure (by subst hy; rfl)
    | exact rets_mono (rets_beginExit _ _) fun y hy => by subst hy; rfl
    | (refine Rets.bind fun _ => ?_)
    | split
    | (dsimp only))

-- The case split over `envStep`'s built-in arm exceeds the default budget.
set_option maxHeartbeats 1000000 in
/-- **An acting `malloc` frame's step** keeps the frame's `sys`: `malloc` never returns a system
call's next phase. -/
theorem envStep_mallocSys (cfg : SemCfg) (m : Module) (e : EnvFrame) (dc : Decl)
    (hex : e.exit = none) (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .malloc) :
    Rets (EnvKeepP fun e' => e'.sys = e.sys) (envStep cfg m e : M StepRes) := by
  unfold envStep
  split
  · rename_i how he'
    rw [hex] at he'; cases he'
  refine Rets.bind_of (decl?_shape m e.decl) fun dc' hdc' => ?_
  rw [hd] at hdc'
  cases hdc'
  split
  · rename_i f' hf'
    rw [hb] at hf'; cases hf'
    repeat (first
      | exact Rets.throw _
      | (refine Rets.bind_of (rets_withLimits e _ (libcExec_notNext cfg m (Or.inl rfl) e dc _))
          fun r hr => ?_)
      | exact absurd rfl (hr _)
      | exact Rets.pure trivial
      | exact Rets.pure rfl
      | exact Rets.bind_of (rets_beginExit _ _) fun y hy => Rets.pure (by subst hy; rfl)
      | exact rets_mono (rets_beginExit _ _) fun y hy => by subst hy; rfl
      | (refine Rets.bind fun _ => ?_)
      | split
      | (dsimp only))
  · rename_i hn
    rw [hb] at hn
    exact absurd hn (by simp)

omit [Who] in
/-- **`EnvFrame.resume`** continues with `e` or `{e with exit}`. -/
theorem envResume_sys (m : Module) (e : EnvFrame) (r : Ret) (hok : SysOk m (.env e)) :
    Rets (fun y : CallFrame ⊕ Ret => ∀ c, y = .inl c → SysOk m c)
      (EnvFrame.resume e r : M _) := by
  unfold EnvFrame.resume
  cases r with
  | ret v =>
    dsimp only
    repeat (first
      | exact Rets.throw _
      | exact Rets.pure (fun c hc => by cases hc; exact hok)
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

end Pieces

theorem sysOk_cons {m : Module} {fr : CallFrame} {st : List CallFrame} (h : SysOk m fr)
    (hst : ∀ g ∈ st, SysOk m g) : ∀ g ∈ fr :: st, SysOk m g :=
  List.forall_mem_cons.2 ⟨h, hst⟩

/-- A step result whose environment frames are `SysOk` keeps the invariant. -/
theorem sysInv_execK {m : Module} {st : List CallFrame} {y : StepRes}
    {c' : MState CallTarget CallFrame Ret}
    (hy : EnvKeepP (fun e' => SysOk m (.env e')) y) (hst : ∀ g ∈ st, SysOk m g)
    (he : execK st y = .inl c') : ∀ g ∈ frames c', SysOk m g := by
  rcases y with (f | f) | r | ⟨cc, f | f⟩ <;> cases he
  · exact sysOk_cons trivial hst
  · exact sysOk_cons hy hst
  · exact hst
  · exact sysOk_cons trivial hst
  · exact sysOk_cons hy hst

/-- **`SysInv` along `ReachL`.** -/
theorem sysInv_of_reach {m : Module} {f : FnId} {args : M (List Val)} {o : Orc} {x : MCfg}
    (hx : ReachL m f args o x) : SysInv m x := by
  induction hx with
  | start h =>
    intro fr hfr
    simp only [frames, rootStack, List.mem_singleton] at hfr
    subst hfr
    exact fun _ _ _ => rfl
  | @step x x' l hx hmt ih =>
    letI : Who := Who.main
    have h := machineT_inl hmt
    obtain ⟨c, s⟩ := x
    obtain ⟨c', s'⟩ := x'
    unfold SysInv at ih ⊢
    simp only at h ih ⊢
    match c, h, ih with
    | .call cc st, h, ih =>
      obtain ⟨fr, h1, he⟩ := run_map_ok h
      cases he
      exact sysOk_cons (init_sys {} m cc _ _ _ _ _ h1) ih
    | .exec (.fn fr) st, h, ih =>
      obtain ⟨y, h1, he⟩ := run_map_ok h
      have hy : NoEnv y := fnStep_noEnv {} m fr _ _ _ _ _ h1
      refine sysInv_execK ?_ (fun g hg => ih g (List.mem_cons_of_mem _ hg)) he
      rcases y with (f | f) | r | ⟨cc, f | f⟩
      all_goals first | trivial | exact hy.elim
    | .exec (.env e) st, h, ih =>
      obtain ⟨y, h1, he⟩ := run_map_ok h
      change (envStep {} m e : M StepRes).run _ _ = _ at h1
      have hok : SysOk m (.env e) := ih _ List.mem_cons_self
      have hst : ∀ g ∈ st, SysOk m g := fun g hg => ih g (List.mem_cons_of_mem _ hg)
      cases hex : e.exit with
      | some how =>
        have hE : (envStep {} m e : M StepRes) = exitStep m e how := by
          unfold envStep; simp only [hex]
        rw [hE] at h1
        have hy := rets_exitStepNL m e how _ _ _ _ _ h1
        rcases y with fr' | r | ⟨cc, susp⟩ <;> cases he
        · exact absurd rfl (hy.1 fr')
        · exact hst
        · rw [hy.2 cc susp rfl]; exact sysOk_cons hok hst
      | none =>
        have hd := envStep_decl {} m e hex _ _ _ _ _ h1
        refine sysInv_execK ?_ hst he
        cases hdc : m.decls[e.decl]? with
        | none =>
          refine EnvKeepP.mono2 hd hd fun e' hde _ dc' hdc' _ => ?_
          rw [hde, hdc] at hdc'; cases hdc'
        | some dc =>
          by_cases hb : dc.builtin? = some .malloc
          · have hs := envStep_mallocSys {} m e dc hex hdc hb _ _ _ _ _ h1
            refine EnvKeepP.mono2 hd hs fun e' hde hse dc' hdc' hb' => ?_
            rw [hse]; rw [hde] at hdc'; exact hok dc' hdc' hb'
          · refine EnvKeepP.mono2 hd hd fun e' hde _ dc' hdc' hb' => ?_
            rw [hde, hdc] at hdc'; cases hdc'; exact absurd hb' hb
    | .ret r [], h, _ =>
      simp [mstep, SemM.run_pure] at h
    | .ret r (.fn fr :: st), h, ih =>
      obtain ⟨y, h1, he⟩ := run_map_ok h
      have hy := fnResume_noEnv m fr r _ _ _ _ _ h1
      have hst : ∀ g ∈ st, SysOk m g := fun g hg => ih g (List.mem_cons_of_mem _ hg)
      rcases y with c | r' <;> cases he
      · cases c with
        | fn fr' => exact sysOk_cons trivial hst
        | env e' => exact absurd rfl (hy e')
      · exact hst
    | .ret r (.env e :: st), h, ih =>
      obtain ⟨y, h1, he⟩ := run_map_ok h
      have hok : SysOk m (.env e) := ih _ List.mem_cons_self
      have hst : ∀ g ∈ st, SysOk m g := fun g hg => ih g (List.mem_cons_of_mem _ hg)
      have hy := envResume_sys m e r hok _ _ _ _ _ h1
      rcases y with c | r' <;> cases he
      · exact sysOk_cons (hy c rfl) hst
      · exact hst

/-- **`SysNoneMalloc`**: a reached environment frame of the built-in `malloc` has no pending
system call. -/
theorem sysNone_of_reachL : StartLinkMallocRoomUExtract.SysNoneMalloc := by
  intro m f args oU xU e st dc hR hx hd hb
  have h := sysInv_of_reach hR (.env e) (by rw [hx]; exact List.mem_cons_self)
  exact h dc hd hb

end Equiv.Whole.StartLinkMallocSysNone
