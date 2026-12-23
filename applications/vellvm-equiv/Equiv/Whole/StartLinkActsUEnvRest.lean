import Equiv.Whole.StartLinkActsUEnvStep
import Equiv.Whole.UBFreeOracleIndepARootOff
import Equiv.Whole.ArgvStrAccEnvSite

/-!
# The start link: `activeActsU`'s `envStep` arm, the rest and the assembly

Arm `EnvStepArm` (:91) of `StartLinkActsU`:
`StartLinkActsUEnvStep.envStepBuiltinArm` proves the acting built-in call (`e.exit = none`,
`e.started = false`). This file proves the other cases of `envStep` and assembles
`envStepArm : EnvStepArm`:

* **exit processing** (`e.exit = some how`, `exitStep`): a reached state has no exit handler
  (`UBFreeOracleIndepAEnvFacts.handlers_of_reach`). So `.main` and `.status` throw, and `.ret v`
  returns `.inr (.inl (.ret v))` with the state unchanged. `DepthInv`'s `.ret` row needs
  `acts = fnCount st`. The `.env` row gives `fnCount st + (if e.started then 1 else 0)`, so the
  frame must be unstarted. That is the reach fact `exitUns_of_reach`, below.
* **a started frame** (`e.exit = none`, `e.started = true`): at a built-in, `envStep` returns
  `.inl (.env e)` with the state unchanged, so `DepthInv` is kept.
* `m.decl?` failing throws. A declaration that is not a built-in cannot occur, by `DeclsBuiltin`
  (from `InSetting`'s setting, as in `UBFreeOracleIndepARootOff.botL_of_reach`). This is a fact
  of the proof, not a binder of any Prop.

**`exitUns_of_reach`** is internal to the proof. It is a theorem, not a new Prop and not a
premise. At every `ReachL` configuration, every frame of `UBFreeOracleIndepARootOff.frames`
(the running frame and the suspended ones) that is an environment frame in exit processing is
unstarted (`ExitUns`). The proof is by induction on `ReachL`:

* the start: `EnvFrame.start` is unstarted;
* `init`: a declaration's frame has `exit = none` (`ArgvStrEq.init_env`);
* `fnStep`: it makes no environment frame (`fnStep_noEnv`);
* exit processing: it suspends only `e` itself (`rets_exitStepNL`);
* an acting `envStep` at a built-in (`envStep_exitUns`): the frames it continues with are `e`,
  `{e with started := true}` and `{e with sys}`, all acting, and `beginExit`'s
  `{e with exit := some _}` taken from the unstarted branch. It suspends nothing;
* `fnResume`: no environment frame (`ArgvStrEq.fnResume_noEnv`);
* `EnvFrame.resume`: `e` or `{e with exit := some (.ret v)}`, where `e`'s exit was `some .main`,
  so by the invariant `e` is unstarted (`envResume_exitUns`).

Axioms: the standard three.
-/

namespace Equiv.Whole.StartLinkActsU

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole
open Equiv.Whole.UBFreeOracleIndepARoute (fnCount)
open Equiv.Whole.UBFreeOracleIndepAReach (InSetting machineT_inl run_map_ok)
open Equiv.Whole.UBFreeOracleIndepARootOff (frames rets_exitStepNL)
open Equiv.Whole.ArgvStrEq (decl?_shape takeJump_shape leave_shape fnResume_noEnv init_env)
open Equiv.Whole.UBFreeOracleIndepAEnvCase (rets_beginExit)

set_option autoImplicit false

/-- A frame's clause: an environment frame in exit processing is unstarted. -/
def ExitUns : CallFrame → Prop
  | .fn _ => True
  | .env e => e.exit.isSome = true → e.started = false

/-- What an acting environment frame's step gives: an `ExitUns` frame to continue with, a
result, never a suspension. -/
def StepExitUns : StepRes → Prop
  | .inl fr => ExitUns fr
  | .inr (.inl _) => True
  | .inr (.inr _) => False

/-- A function frame's step continues with or suspends no environment frame. -/
def NoEnvR : StepRes → Prop
  | .inl (.env _) => False
  | .inl (.fn _) => True
  | .inr (.inl _) => True
  | .inr (.inr (_, .env _)) => False
  | .inr (.inr (_, .fn _)) => True

section Pieces
variable [Who]

/-- **A function frame's step** continues with or suspends a function frame. -/
theorem fnStep_noEnvR (cfg : SemCfg) (m : Module) (fr : FnFrame) :
    Rets NoEnvR (fnStep cfg m fr : M StepRes) := by
  unfold fnStep
  repeat (first
    | exact Rets.throw _
    | exact Rets.pure trivial
    | exact Rets.bind_of (takeJump_shape _ _ _ _ _ _) fun _ ⟨_, h⟩ => h ▸ Rets.pure trivial
    | exact ArgvStrEq.rets_mono (leave_shape _ _ _) fun _ h => h ▸ trivial
    | (refine Rets.bind fun _ => ?_)
    | split
    | (dsimp only))

-- The case split over `envStep`'s built-in arm exceeds the default budget.
set_option maxHeartbeats 1000000 in
/-- **An acting environment frame's step**, at a module of built-ins: every frame it continues
with is `ExitUns`, and it suspends nothing. -/
theorem envStep_exitUns (cfg : SemCfg) {m : Module} (hd : Equiv.Corr.DeclsBuiltin m)
    (e : EnvFrame) (he : e.exit = none) : Rets StepExitUns (envStep cfg m e : M StepRes) := by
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
      | exact Rets.pure (fun h => by simp [he] at h)
      | exact Rets.bind_of (rets_beginExit _ _) fun y hy =>
          Rets.pure (by subst hy; exact fun _ => by simp_all)
      | exact ArgvStrEq.rets_mono (rets_beginExit _ _) fun y hy => by
          subst hy; exact fun _ => by simp_all
      | (refine Rets.bind fun _ => ?_)
      | split
      | (dsimp only))
  · rename_i hn
    rw [hf] at hn
    exact absurd hn (by simp)

omit [Who] in
/-- **`EnvFrame.resume`** continues with `e` or `{e with exit := some (.ret v)}` from
`exit = some .main`. -/
theorem envResume_exitUns (e : EnvFrame) (r : Ret) (hok : ExitUns (.env e)) :
    Rets (fun y : CallFrame ⊕ Ret => ∀ c, y = .inl c → ExitUns c)
      (EnvFrame.resume e r : M _) := by
  unfold EnvFrame.resume
  cases r with
  | ret v =>
    dsimp only
    cases hx : e.exit with
    | none =>
      dsimp only
      repeat (first
        | exact Rets.throw _
        | exact Rets.pure (fun c hc => by cases hc; exact hok)
        | (refine Rets.bind fun _ => ?_)
        | split
        | (dsimp only))
    | some h =>
      cases h with
      | main =>
        exact Rets.bind fun _ => Rets.pure fun c hc => by
          cases hc; exact fun _ => hok (by simp [hx])
      | ret w => exact Rets.pure fun c hc => by cases hc; exact hok
      | status w => exact Rets.pure fun c hc => by cases hc; exact hok
  | unwind q =>
    dsimp only
    repeat (first
      | exact Rets.throw _
      | exact Rets.pure (fun c hc => by cases hc)
      | (refine Rets.bind fun _ => ?_)
      | split
      | (dsimp only))

end Pieces

theorem exitUns_cons {fr : CallFrame} {st : List CallFrame} (h : ExitUns fr)
    (hst : ∀ g ∈ st, ExitUns g) : ∀ g ∈ fr :: st, ExitUns g :=
  List.forall_mem_cons.2 ⟨h, hst⟩

/-- **The reach fact**: at every `ReachL` configuration, an environment frame in exit processing
is unstarted. -/
theorem exitUns_of_reach {m : Module} {f : FnId} {args : M (List Val)} {o : Orc}
    (hC : InSetting m f args o) {x : MCfg} (hx : ReachL m f args o x) :
    ∀ fr ∈ frames x.1, ExitUns fr := by
  obtain ⟨p, file, hs, -, -⟩ := hC
  obtain ⟨hp4, -, hc, -, -⟩ := hs
  have hdb : Equiv.Corr.DeclsBuiltin m :=
    Equiv.Corr.declsBuiltin_of_corr hc.1 (Equiv.Corr.lower_F4 p hp4)
  induction hx with
  | start h =>
    intro fr hfr
    simp only [frames, rootStack, List.mem_singleton] at hfr
    subst hfr
    exact fun _ => rfl
  | @step x x' l hx hmt ih =>
    letI : Who := Who.main
    have h := machineT_inl hmt
    obtain ⟨c, s⟩ := x
    obtain ⟨c', s'⟩ := x'
    simp only at h ih ⊢
    match c, h, ih with
    | .call cc st, h, ih =>
      obtain ⟨fr, h1, he⟩ := run_map_ok h
      cases he
      have hi := init_env {} m cc _ _ _ _ _ h1
      refine exitUns_cons ?_ ih
      cases fr with
      | fn _ => trivial
      | env e => exact fun hs => by simp [(hi e rfl).2.2] at hs
    | .exec (.fn fr) st, h, ih =>
      obtain ⟨y, h1, he⟩ := run_map_ok h
      have hy : NoEnvR y := fnStep_noEnvR {} m fr _ _ _ _ _ h1
      have hst : ∀ g ∈ st, ExitUns g := fun g hg => ih g (List.mem_cons_of_mem _ hg)
      rcases y with (f | f) | r | ⟨cc, f | f⟩ <;> cases he
      · exact exitUns_cons trivial hst
      · exact hy.elim
      · exact hst
      · exact exitUns_cons trivial hst
      · exact hy.elim
    | .exec (.env e) st, h, ih =>
      obtain ⟨y, h1, he⟩ := run_map_ok h
      change (envStep {} m e : M StepRes).run _ _ = _ at h1
      have hok : ExitUns (.env e) := ih _ List.mem_cons_self
      have hst : ∀ g ∈ st, ExitUns g := fun g hg => ih g (List.mem_cons_of_mem _ hg)
      cases hex : e.exit with
      | some how =>
        have hE : (envStep {} m e : M StepRes) = exitStep m e how := by
          unfold envStep; simp only [hex]
        rw [hE] at h1
        have hy := rets_exitStepNL m e how _ _ _ _ _ h1
        rcases y with fr' | r | ⟨cc, susp⟩ <;> cases he
        · exact absurd rfl (hy.1 fr')
        · exact hst
        · rw [hy.2 cc susp rfl]; exact exitUns_cons hok hst
      | none =>
        have hy := envStep_exitUns {} hdb e hex _ _ _ _ _ h1
        rcases y with fr' | r | ⟨cc, susp⟩ <;> cases he
        · exact exitUns_cons hy hst
        · exact hst
        · exact hy.elim
    | .ret r [], h, _ =>
      simp [mstep, SemM.run_pure] at h
    | .ret r (.fn fr :: st), h, ih =>
      obtain ⟨y, h1, he⟩ := run_map_ok h
      have hy := fnResume_noEnv m fr r _ _ _ _ _ h1
      have hst : ∀ g ∈ st, ExitUns g := fun g hg => ih g (List.mem_cons_of_mem _ hg)
      rcases y with c | r' <;> cases he
      · cases c with
        | fn fr' => exact exitUns_cons trivial hst
        | env e' => exact absurd rfl (hy e')
      · exact hst
    | .ret r (.env e :: st), h, ih =>
      obtain ⟨y, h1, he⟩ := run_map_ok h
      have hok : ExitUns (.env e) := ih _ List.mem_cons_self
      have hst : ∀ g ∈ st, ExitUns g := fun g hg => ih g (List.mem_cons_of_mem _ hg)
      have hy := envResume_exitUns e r hok _ _ _ _ _ h1
      rcases y with c | r' <;> cases he
      · exact exitUns_cons (hy c rfl) hst
      · exact hst

/-- **`EnvStepArm` from its acting built-in case** (`EnvStepBuiltinArm`). -/
theorem envStepArm_of (hB : EnvStepBuiltinArm) : EnvStepArm := by
  intro m f args o hC e st s hR hD l y s' hrun x' hk
  letI : Who := Who.main
  cases hex : e.exit with
  | some how =>
    have hE : (envStep {} m e : M StepRes) = exitStep m e how := by
      unfold envStep; simp only [hex]
    rw [hE] at hrun
    unfold exitStep at hrun
    obtain ⟨_, a, s1, _, h1, h2⟩ := run_bind_ok_inv hrun
    rw [run_get] at h1; cases h1
    have hh : s.atexit.handlers = [] := UBFreeOracleIndepAEnvFacts.handlers_of_reach hC hR
    simp only [hh] at h2
    cases how with
    | main =>
      simp only [throwIllFormed] at h2
      exact absurd (show (throw _ : M StepRes).run o s = _ from h2) (by rw [SemM.run_throw]; simp)
    | status c => simp only at h2; exact absurd h2 (by rw [SemM.run_throw]; simp)
    | ret v =>
      rw [SemM.run_pure] at h2; cases h2
      simp only [FVM.execK_ret, Sum.inl.injEq] at hk; subst hk
      have hu : e.started = false :=
        exitUns_of_reach hC hR (.env e) List.mem_cons_self (by simp [hex])
      simp only [DepthInv, hu, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hD
      exact hD
  | none =>
    cases hst : e.started with
    | false => exact hB m f args o hC e st s hR hD hex hst l y s' hrun x' hk
    | true =>
      obtain ⟨p, file, hS, -, -⟩ := hC
      obtain ⟨hp4, -, hc, -, -⟩ := hS
      have hdb : Equiv.Corr.DeclsBuiltin m :=
        Equiv.Corr.declsBuiltin_of_corr hc.1 (Equiv.Corr.lower_F4 p hp4)
      cases hd : m.decls[e.decl]? with
      | none =>
        exfalso
        simp only [envStep, hex, Module.decl?, hd] at hrun
        obtain ⟨_, _, _, _, h1, -⟩ := run_bind_ok_inv hrun
        exact absurd (show (throw _ : M Decl).run o s = _ from h1) (by rw [SemM.run_throw]; simp)
      | some dc =>
        obtain ⟨fn, hb, -⟩ := hdb _ _ hd
        simp only [envStep, hex, Module.decl?, hd, hb, pure_bind, hst, ↓reduceIte] at hrun
        rw [SemM.run_pure] at hrun; cases hrun
        simp only [FVM.execK_inl, Sum.inl.injEq] at hk; subst hk
        exact hD

/-- **`EnvStepArm`** (`StartLinkActsU.lean:91`), proved. -/
theorem envStepArm : EnvStepArm := envStepArm_of envStepBuiltinArm

end Equiv.Whole.StartLinkActsU
