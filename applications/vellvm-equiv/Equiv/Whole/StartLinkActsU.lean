import Equiv.Whole.UBFreeOracleIndepAEnvFacts
import Equiv.Whole.EntryF6LSet
import Equiv.Whole.UBFreeOracleIndepBM4

/-!
# The start link: the depth invariant of the unlinked run (`activeActsU`'s core)

`StartLinkStepCtl.ActsU_stmt` asks, at every reached configuration `.exec (.fn fr) st` of the unlinked run, for an active
function and an activation: `s.active ≠ [] ∧ s.acts ≠ []`. Bare non-emptiness is not inductive
across a return, so this file states the **exact** depth invariant
`DepthInv` and proves it over `ReachL` from one named Prop per machine transition, in the shape
of `UBFreeOracleIndepAReach` (`InitCase` … `EnvResumeCase`).

`DepthInv (x, s)`, with `n := fnCount st` the number of function frames suspended in `st`:

| configuration | `s.active.length` | `s.acts.length` |
|---|---|---|
| `.call c st` | `n` | `n` |
| `.exec (.fn _) st` | `n + 1` | `n + 1` |
| `.exec (.env e) st` | `n` | `n + (if e.started then 1 else 0)` |
| `.ret r st` | `n` | `n` |

and every suspended environment frame of `st` is unstarted (`SuspOk`). The `.env` row's extra
activation is a hanging output call's: `withLimits` keeps its activation open when the built-in's
result ends the run (`Libc.Res.endsRun`, `.hang`), and `envStep` then returns the frame with
`started := true`, which steps silently for ever.

* `lenP s := (s.active.length, s.acts.length)`, the measure the per-writer pieces
  (`StartLinkActsUPieces`, `StartLinkActsUPush`, `StartLinkActsUWalk`) state their deltas on.
* `depth_start` (proved): the set-up `mainSetupG` returns with no active function and no
  activation, above `rootStack` (whose only frame `EnvFrame.start` is unstarted).
* The five arm Props (none is a binder of `activeActsU`, `ActsU_stmt` or
  the pieces; each is proved in its own file before `activeActsU` closes):
  `InitArm` (`init`), `FnStepArm` (`fnStep`), `EnvStepArm` (`envStep`), `FnResumeArm`
  (`fnResume`), `EnvResumeArm` (`EnvFrame.resume`).
* `depthInv_of_arms` (proved): the five arms give `DepthInv` at every `ReachL` configuration.
* `activeActs_of_arms` (proved): `ActsU_stmt`'s conclusion from the arms.
* `depth_of_arms` (proved): the shared depth lemma (`lastNF`): `DepthInv` and no exit
  handler (`UBFreeOracleIndepAEnvFacts.handlers_of_reach`).
-/

namespace Equiv.Whole.StartLinkActsU

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.CallKept Equiv.Whole
open Equiv.Whole.UBFreeOracleIndepARoute (fnCount)
open Equiv.Whole.UBFreeOracleIndepAReach (InSetting machineT_inl run_map_ok)

set_option autoImplicit false

/-- The two lengths the invariant counts: active functions and activations. -/
def lenP (s : St) : Nat × Nat := (s.active.length, s.acts.length)

/-- Every suspended environment frame is unstarted. -/
def SuspOk : List CallFrame → Prop
  | [] => True
  | .fn _ :: st => SuspOk st
  | .env e :: st => e.started = false ∧ SuspOk st

/-- **The depth invariant** of a machine configuration of the unlinked run (module docstring). -/
def DepthInv : MCfg → Prop
  | (.call _ st, s) => SuspOk st ∧ lenP s = (fnCount st, fnCount st)
  | (.exec (.fn _) st, s) => SuspOk st ∧ lenP s = (fnCount st + 1, fnCount st + 1)
  | (.exec (.env e) st, s) =>
      SuspOk st ∧ lenP s = (fnCount st, fnCount st + (if e.started then 1 else 0))
  | (.ret _ st, s) => SuspOk st ∧ lenP s = (fnCount st, fnCount st)

/-! ## The arms (internal named Props) -/

/-- **`init`**: a call sets up its callee's frame (`initFn`/`vaInit` push one active function and
one activation; a declaration's environment frame pushes nothing and is unstarted). -/
def InitArm : Prop :=
  ∀ m f args o, InSetting m f args o →
    ∀ c st s, ReachL m f args o (.call c st, s) → DepthInv (.call c st, s) →
      ∀ l fr s', (haveI : Who := Who.main; (init {} m c : M CallFrame)).run o s =
          .ret l (.ok fr, s') →
        DepthInv (.exec fr st, s')

/-- **`fnStep`**: a defined function's frame continues (lengths kept), returns (`leave` pops one
active function and one activation), or suspends itself at a call (lengths kept). -/
def FnStepArm : Prop :=
  ∀ m f args o, InSetting m f args o →
    ∀ fr st s, ReachL m f args o (.exec (.fn fr) st, s) → DepthInv (.exec (.fn fr) st, s) →
      ∀ l y s', (haveI : Who := Who.main; (fnStep {} m fr : M StepRes)).run o s =
          .ret l (.ok y, s') →
        ∀ x', FVM.execK st y = .inl x' → DepthInv (x', s')

/-- **`envStep`**: an F4 built-in under `withLimits` (net zero, or one activation left open by a
hanging output call, which marks the frame `started`), a started frame stepping silently, or exit
processing with no handler. -/
def EnvStepArm : Prop :=
  ∀ m f args o, InSetting m f args o →
    ∀ e st s, ReachL m f args o (.exec (.env e) st, s) → DepthInv (.exec (.env e) st, s) →
      ∀ l y s', (haveI : Who := Who.main; (envStep {} m e : M StepRes)).run o s =
          .ret l (.ok y, s') →
        ∀ x', FVM.execK st y = .inl x' → DepthInv (x', s')

/-- **`fnResume`**: a result comes back to a defined function's frame (lengths kept, the frame
runs again), or an exception with no landing pad pops it (`popFrame`: one active function and one
activation less). -/
def FnResumeArm : Prop :=
  ∀ m f args o, InSetting m f args o →
    ∀ r fr st s, ReachL m f args o (.ret r (.fn fr :: st), s) →
      DepthInv (.ret r (.fn fr :: st), s) →
      ∀ l y s', (haveI : Who := Who.main; (fnResume m fr r : M (CallFrame ⊕ Ret))).run o s =
          .ret l (.ok y, s') →
        ∀ x', FVM.retK st y = .inl x' → DepthInv (x', s')

/-- **`EnvFrame.resume`**: a result comes back to a suspended environment frame (the start frame
takes `main`'s result and begins exit processing; the lists are untouched). -/
def EnvResumeArm : Prop :=
  ∀ m f args o, InSetting m f args o →
    ∀ r e st s, ReachL m f args o (.ret r (.env e :: st), s) →
      DepthInv (.ret r (.env e :: st), s) →
      ∀ l y s', (haveI : Who := Who.main; (EnvFrame.resume e r : M (CallFrame ⊕ Ret))).run o s =
          .ret l (.ok y, s') →
        ∀ x', FVM.retK st y = .inl x' → DepthInv (x', s')

/-! ## The start -/

section Start
open Equiv.Whole.EntryF6LSet (initModule_keeps initFixesId_of_corr)

/-- No active function and no activation. -/
def Empty0 (s : St) : Prop := s.active = [] ∧ s.acts = []

theorem kt_argvSetupL_empty0 (file : String) :
    (letI : Who := Who.main; KT Empty0 (Equiv.Sim.L.argvSetupL file : M Val) (fun _ => Empty0)) := by
  letI : Who := Who.main
  have kc : KT Empty0 (chooseInt : M Nat) (fun _ => Empty0) :=
    Equiv.Ops.MemInvInitF4.KT.chooseInt'.conseq (fun _ h => h) fun _ _ ⟨s₀, h₀, e⟩ => by
      subst e; simpa [Empty0, HasTicks.bump, HasTicks.setTicks] using h₀
  have kl : ∀ {α : Type} {g : Mem → Except Outcome (α × Mem)},
      KT Empty0 (IR.liftMem g) (fun _ => Empty0) :=
    KT.liftMem fun _ hs _ _ _ => by simpa [Empty0] using hs
  have kw : ∀ {g : Mem → Except Outcome Mem}, KT Empty0 (IR.memWrite g) (fun _ => Empty0) :=
    KT.memWrite fun _ hs _ _ => by simpa [Empty0] using hs
  unfold Equiv.Sim.L.argvSetupL
  exact kc.bind fun _ => kl.bind fun _ => kw.bind fun _ => kc.bind fun _ => kl.bind fun _ =>
    kw.bind fun _ => KT.pure _ fun _ h => h

theorem kt_mainArgsL_empty0 {file : String} {fn : Func} {args : M (List Val)}
    (h : mainArgsL file fn = .ok args) :
    (letI : Who := Who.main; KT Empty0 args (fun _ => Empty0)) := by
  letI : Who := Who.main
  unfold mainArgsL at h
  split at h
  · cases h
    exact (kt_argvSetupL_empty0 file).bind fun v => KT.pure _ fun _ h => h
  · revert h
    generalize (List.mapM (m := Except String) _ fn.ty.params : Except String (List Val)) = r
    cases r with
    | error _ => intro h; cases h
    | ok vs => intro h; cases h; exact KT.pure _ fun _ h => h

/-- **The set-up** returns its call above `rootStack` with no active function and no activation. -/
theorem depth_start {m : Module} {f : FnId} {args : M (List Val)} {o : Orc}
    (hC : InSetting m f args o) {l : List Event} {c : CallTarget} {s : St}
    (h : (mainSetupG m f args).run o St.init = .ret l (.ok c, s)) :
    DepthInv (.call c rootStack, s) := by
  letI : Who := Who.main
  obtain ⟨p, file, hs, hst, -⟩ := hC
  obtain ⟨-, -, hc, -, -⟩ := hs
  obtain ⟨fn, -, -, ha⟩ := UBFreeOracleIndepB.startL_inv hst
  have hk : KT Empty0 (mainSetupG m f args : M CallTarget) (fun _ => Empty0) := by
    unfold mainSetupG
    refine (initModule_keeps Empty0 (initFixesId_of_corr hc)
      (fun s k h => by simpa [Empty0, HasTicks.bump, HasTicks.setTicks] using h)
      (fun s _ h => by simpa [Empty0] using h)
      (fun s _ h => by simpa [Empty0, StG.setAddrs] using h)).bind fun _ => ?_
    exact (kt_mainArgsL_empty0 ha).bind fun _ => KT.pure _ fun _ h => h
  have := hk.run (o := o) (s := St.init) ⟨rfl, rfl⟩
  rw [h] at this
  obtain ⟨h1, h2⟩ := this
  refine ⟨⟨rfl, trivial⟩, ?_⟩
  simp [lenP, h1, h2, rootStack, fnCount]

end Start

/-! ## The assembly -/

/-- **`DepthInv` at every reached configuration**, from the five arms (induction on `ReachL`, as
`UBFreeOracleIndepAReach.invOwn4_of_reach`). -/
theorem depthInv_of_arms (hI : InitArm) (hF : FnStepArm) (hE : EnvStepArm) (hR : FnResumeArm)
    (hER : EnvResumeArm) {m : Module} {f : FnId} {args : M (List Val)} {o : Orc}
    (hC : InSetting m f args o) {x : MCfg} (hx : ReachL m f args o x) : DepthInv x := by
  induction hx with
  | start h => exact depth_start hC h
  | @step x x' l hx hm ih =>
    have h := machineT_inl hm
    obtain ⟨c, s⟩ := x
    obtain ⟨c', s'⟩ := x'
    simp only at h
    match c, hx, ih, h with
    | .call cc st, hx, ih, h =>
      obtain ⟨fr, h1, h2⟩ := run_map_ok h
      cases h2
      exact hI m f args o hC cc st s hx ih l fr s' h1
    | .exec (.fn fr) st, hx, ih, h =>
      obtain ⟨y, h1, h2⟩ := run_map_ok h
      exact hF m f args o hC fr st s hx ih l y s' h1 c' h2
    | .exec (.env e) st, hx, ih, h =>
      obtain ⟨y, h1, h2⟩ := run_map_ok h
      exact hE m f args o hC e st s hx ih l y s' h1 c' h2
    | .ret r [], hx, ih, h =>
      simp [mstep, SemM.run_pure] at h
    | .ret r (.fn fr :: st), hx, ih, h =>
      obtain ⟨y, h1, h2⟩ := run_map_ok h
      exact hR m f args o hC r fr st s hx ih l y s' h1 c' h2
    | .ret r (.env e :: st), hx, ih, h =>
      obtain ⟨y, h1, h2⟩ := run_map_ok h
      exact hER m f args o hC r e st s hx ih l y s' h1 c' h2

/-- **`ActsU_stmt`'s conclusion from the arms**: a reached function frame has an active function
and an activation (both lengths are `fnCount st + 1`). -/
theorem activeActs_of_arms (hI : InitArm) (hF : FnStepArm) (hE : EnvStepArm) (hR : FnResumeArm)
    (hER : EnvResumeArm) {m : Module} {f : FnId} {args : M (List Val)} {o : Orc}
    (hC : InSetting m f args o) {fr : FnFrame} {st : List CallFrame} {s : St}
    (h : ReachL m f args o (.exec (.fn fr) st, s)) : s.active ≠ [] ∧ s.acts ≠ [] := by
  obtain ⟨-, hl⟩ := depthInv_of_arms hI hF hE hR hER hC h
  simp only [lenP, Prod.mk.injEq] at hl
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · rw [h0] at hl; simp at hl
  · rw [h0] at hl; simp at hl

/-- **The shared depth lemma** (`lastNF` for `StartActPlain`): at every reached
configuration, `DepthInv` and no exit handler. -/
theorem depth_of_arms (hI : InitArm) (hF : FnStepArm) (hE : EnvStepArm) (hR : FnResumeArm)
    (hER : EnvResumeArm) {m : Module} {f : FnId} {args : M (List Val)} {o : Orc}
    (hC : InSetting m f args o) {x : MCfg} (hx : ReachL m f args o x) :
    DepthInv x ∧ x.2.atexit.handlers = [] :=
  ⟨depthInv_of_arms hI hF hE hR hER hC hx, UBFreeOracleIndepAEnvFacts.handlers_of_reach hC hx⟩

end Equiv.Whole.StartLinkActsU
