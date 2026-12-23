import Equiv.Whole.UBFreeOracleIndepAFrame

/-!
# `invOwn4_stmt` by induction on `ReachL`

The induction on `ReachL` (`LibOkExact.lean:57`) gives `invOwn4_stmt`
(`UBFreeOracleIndepARoute.lean`) from one statement per machine transition. The file defines no
second form of `InvOwn4`; it imports only the case files.

`ReachL` has two constructors: the set-up (`mainSetupG` returns the call above `rootStack`) and one
`machineT {} m o` step. `machineT` is `SemM.cstep (mstep (sem {} m))`, so a step that continues
(`.inl`) is one of four frame operations of `sem {} m` (`IR/Sem/Env.lean:185`), whose result the
machine rearranges with `execK`/`retK` (`FVM/Core/Machine/Frame.lean:156-188`):

| machine state | operation | case statement |
|---|---|---|
| set-up | `mainSetupG m f args` from `St.init` | `StartCase` |
| `.call c st` | `init {} m c` (`IR/Sem/Frame.lean:1444`) | `InitCase` |
| `.exec (.fn fr) st` | `fnStep {} m fr` (`IR/Sem/Step.lean:1225`) | `FnStepCase` |
| `.exec (.env e) st` | `envStep {} m e` (`IR/Sem/Env.lean:105`) | `EnvStepCase` |
| `.ret r (.fn fr :: st)` | `fnResume m fr r` (`IR/Sem/Step.lean:1334`) | `FnResumeCase` |
| `.ret r (.env e :: st)` | `EnvFrame.resume e r` (`IR/Sem/Callback.lean:2199`) | `EnvResumeCase` |

`StartCase` uses `argvSetup`'s global blocks, `InitCase` uses `invOwn4_enterFn`/`_enterEnv`,
`FnStepCase` uses `invOwn4_alloca`/`_callOut`/`_leave`, and `FnResumeCase` uses
`invOwn4_resume`/`_unwindPop`.

`.ret r []` ends the run (`.inr`), and an operation that fails (`.error`) ends it too (`route`), so
neither continues and neither has a case. Each case is stated at a reached configuration
(`ReachL`) of a run in `invOwn4_stmt`'s setting (`InSetting`) where `InvOwn4` holds, and asks
`InvOwn4` of the configuration the machine continues with, for every run of the operation that
returns.

* `invOwn4_of_reach`: the six cases give `invOwn4_stmt`.
* `noDangling4_of_reach`: with `InvOwn4 x → NoDangling4 x` (`noDangling4_of_inv`), they give
  `noDangling4_stmt`.
* `machineT_inl`: the decomposition of a continuing `machineT` step that the induction uses.

**Status:** `invOwn4_of_reach`, `noDangling4_of_reach` and `machineT_inl` are proved, with no
`sorry`, from the six cases, which stay named hypotheses here.
-/

namespace Equiv.Whole.UBFreeOracleIndepAReach

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole Equiv.Whole.UBFreeOracleIndepARoute

set_option autoImplicit false

/-- **The setting of `invOwn4_stmt`** for the run of `main` (index `f`, set-up `args`) of `m` at
the oracle `o`: some program `p` and file name `file` with `UBFreeF4.Setting p m file`, `startL`
choosing `f` and `args`, and `LibOk m file o`. -/
def InSetting (m : Module) (f : FnId) (args : M (List Val)) (o : Orc) : Prop :=
  ∃ p file, UBFreeF4.Setting p m file ∧ startL m file = some (f, args) ∧ LibOk m file o

/-! ## The cases -/

/-- **The set-up**: the call `mainSetupG` returns, above the start frame, satisfies `InvOwn4`. -/
def StartCase : Prop :=
  ∀ m f args o, InSetting m f args o →
    ∀ l c s, (mainSetupG m f args).run o St.init = .ret l (.ok c, s) →
      InvOwn4 (.call c rootStack, s)

/-- **A call starts** (`init`): a defined function's frame (`initFn`, `vaInit`) or a
declaration's environment frame. -/
def InitCase : Prop :=
  ∀ m f args o, InSetting m f args o →
    ∀ c st s, ReachL m f args o (.call c st, s) → InvOwn4 (.call c st, s) →
      ∀ l fr s', (haveI : Who := Who.main; (init {} m c : M CallFrame)).run o s = .ret l (.ok fr, s') →
        InvOwn4 (.exec fr st, s')

/-- **A defined function's frame steps** (`fnStep`): continue, return, or suspend at a call. -/
def FnStepCase : Prop :=
  ∀ m f args o, InSetting m f args o →
    ∀ fr st s, ReachL m f args o (.exec (.fn fr) st, s) → InvOwn4 (.exec (.fn fr) st, s) →
      ∀ l y s', (haveI : Who := Who.main; (fnStep {} m fr : M StepRes)).run o s = .ret l (.ok y, s') →
        ∀ x', FVM.execK st y = .inl x' → InvOwn4 (x', s')

/-- **An environment frame steps** (`envStep`): the F4 declarations malloc/free/puts/putchar and
exit processing. -/
def EnvStepCase : Prop :=
  ∀ m f args o, InSetting m f args o →
    ∀ e st s, ReachL m f args o (.exec (.env e) st, s) → InvOwn4 (.exec (.env e) st, s) →
      ∀ l y s', (haveI : Who := Who.main; (envStep {} m e : M StepRes)).run o s = .ret l (.ok y, s') →
        ∀ x', FVM.execK st y = .inl x' → InvOwn4 (x', s')

/-- **A result comes back to a defined function's frame** (`fnResume`). -/
def FnResumeCase : Prop :=
  ∀ m f args o, InSetting m f args o →
    ∀ r fr st s, ReachL m f args o (.ret r (.fn fr :: st), s) →
      InvOwn4 (.ret r (.fn fr :: st), s) →
      ∀ l y s', (haveI : Who := Who.main; (fnResume m fr r : M (CallFrame ⊕ Ret))).run o s =
          .ret l (.ok y, s') →
        ∀ x', FVM.retK st y = .inl x' → InvOwn4 (x', s')

/-- **A result comes back to an environment frame** (`EnvFrame.resume`): the start frame takes
`main`'s result and begins exit processing. -/
def EnvResumeCase : Prop :=
  ∀ m f args o, InSetting m f args o →
    ∀ r e st s, ReachL m f args o (.ret r (.env e :: st), s) →
      InvOwn4 (.ret r (.env e :: st), s) →
      ∀ l y s', (haveI : Who := Who.main; (EnvFrame.resume e r : M (CallFrame ⊕ Ret))).run o s =
          .ret l (.ok y, s') →
        ∀ x', FVM.retK st y = .inl x' → InvOwn4 (x', s')

/-! ## A continuing machine step is one frame operation -/

/-- `route` continues only from a returned `.inl`. -/
theorem route_inl {S R ε σ : Type} {r : Except ε (S ⊕ R)} {s' : σ} {x' : S × σ}
    (h : FVM.route (r, s') = .inl x') : r = .ok (.inl x'.1) ∧ s' = x'.2 := by
  rcases r with e | (a | b)
  · simp [FVM.route] at h
  · simp only [FVM.route, Sum.inl.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  · simp [FVM.route] at h

/-- **A continuing `machineT` step** is a returned run of `mstep (sem {} m)` at the same oracle
and state, which continues with the new machine state. -/
theorem machineT_inl {m : Module} {o : Orc} {x x' : MCfg} {l : List Event}
    (h : machineT {} m o x = .ret l (.inl x')) :
    (haveI : Who := Who.main;
      (mstep (sem {} m) x.1 : M (MState CallTarget CallFrame Ret ⊕ Ret))).run o x.2 =
      .ret l (.ok (.inl x'.1), x'.2) := by
  unfold machineT SemM.cstep at h
  generalize (haveI : Who := Who.main;
    (mstep (sem {} m) x.1 : M (MState CallTarget CallFrame Ret ⊕ Ret))).run o x.2 = r at h ⊢
  cases r with
  | div d => cases h
  | ret l0 p =>
    obtain ⟨r, s'⟩ := p
    rw [T.map_ret] at h
    injection h with hl hr
    obtain ⟨rfl, rfl⟩ := route_inl hr
    subst hl; rfl

/-- The run of a mapped computation that returned `.ok b`: the computation returned some `a`
with `g a = b`, at the same trace and state. -/
theorem run_map_ok {α β : Type} {g : α → β} {x : M α} {o : Orc} {s s' : St} {l : List Event}
    {b : β} (h : (g <$> x).run o s = .ret l (.ok b, s')) :
    ∃ a, x.run o s = .ret l (.ok a, s') ∧ g a = b := by
  rw [SemM.run_map] at h
  generalize x.run o s = r at h ⊢
  cases r with
  | div d => cases h
  | ret l0 p =>
    obtain ⟨r, s0⟩ := p
    rw [T.map_ret] at h
    cases r with
    | error e => simp [Except.map] at h
    | ok a =>
      simp [Except.map] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨a, rfl, rfl⟩

/-! ## The assembly -/

/-- **(a), assembled**: the six cases give `invOwn4_stmt`, by induction on `ReachL`. -/
theorem invOwn4_of_reach (hS : StartCase) (hI : InitCase) (hF : FnStepCase) (hE : EnvStepCase)
    (hR : FnResumeCase) (hER : EnvResumeCase) : invOwn4_stmt := by
  intro p m file hset f args hst o hlib x hx
  have hC : InSetting m f args o := ⟨p, file, hset, hst, hlib⟩
  induction hx with
  | start h => exact hS m f args o hC _ _ _ h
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

/-- **(a) and (b), assembled**: with `InvOwn4 x → NoDangling4 x`, the six cases give
`noDangling4_stmt`. -/
theorem noDangling4_of_reach (hS : StartCase) (hI : InitCase) (hF : FnStepCase)
    (hE : EnvStepCase) (hR : FnResumeCase) (hER : EnvResumeCase)
    (hb : ∀ x, InvOwn4 x → NoDangling4 x) : noDangling4_stmt :=
  fun p m file hset f args hst o hlib x hx =>
    hb x (invOwn4_of_reach hS hI hF hE hR hER p m file hset f args hst o hlib x hx)

/-! ## The cases lose nothing -/

/-- A returned run of `g <$> x` from a returned run of `x`. -/
theorem run_map_of_ok {α β : Type} (g : α → β) {x : M α} {o : Orc} {s s' : St} {l : List Event}
    {a : α} (h : x.run o s = .ret l (.ok a, s')) : (g <$> x).run o s = .ret l (.ok (g a), s') := by
  rw [SemM.run_map, h, T.map_ret]; rfl

/-- A returned run of `mstep` that continues is a continuing `machineT` step. -/
theorem machineT_of_mstep {m : Module} {o : Orc} {c c' : MState CallTarget CallFrame Ret}
    {s s' : St} {l : List Event}
    (h : (haveI : Who := Who.main;
      (mstep (sem {} m) c : M (MState CallTarget CallFrame Ret ⊕ Ret))).run o s =
      .ret l (.ok (.inl c'), s')) :
    machineT {} m o (c, s) = .ret l (.inl (c', s')) := by
  unfold machineT SemM.cstep
  simp only at h ⊢
  rw [h, T.map_ret]; rfl

/-- **The six cases are consequences of `invOwn4_stmt`**: each asks `InvOwn4` only of a
configuration `ReachL` reaches, so the decomposition of `invOwn4_of_reach` is lossless. -/
theorem cases_of_invOwn4 (h : invOwn4_stmt) :
    StartCase ∧ InitCase ∧ FnStepCase ∧ EnvStepCase ∧ FnResumeCase ∧ EnvResumeCase := by
  have H : ∀ m f args o, InSetting m f args o → ∀ x, ReachL m f args o x → InvOwn4 x :=
    fun m f args o ⟨p, file, hset, hst, hlib⟩ x hx => h p m file hset f args hst o hlib x hx
  refine ⟨fun m f args o hC l c s hr => H m f args o hC _ (.start hr), ?_, ?_, ?_, ?_, ?_⟩
  · intro m f args o hC c st s hx _ l fr s' h1
    exact H m f args o hC _ (.step hx (machineT_of_mstep (run_map_of_ok _ h1)))
  · intro m f args o hC fr st s hx _ l y s' h1 x' h2
    have h1' := run_map_of_ok (FVM.execK st) h1
    rw [h2] at h1'
    exact H m f args o hC _ (.step hx (machineT_of_mstep (c := .exec (.fn fr) st) h1'))
  · intro m f args o hC e st s hx _ l y s' h1 x' h2
    have h1' := run_map_of_ok (FVM.execK st) h1
    rw [h2] at h1'
    exact H m f args o hC _ (.step hx (machineT_of_mstep (c := .exec (.env e) st) h1'))
  · intro m f args o hC r fr st s hx _ l y s' h1 x' h2
    have h1' := run_map_of_ok (FVM.retK (C := CallTarget) st) h1
    rw [h2] at h1'
    exact H m f args o hC _ (.step hx (machineT_of_mstep (c := .ret r (.fn fr :: st)) h1'))
  · intro m f args o hC r e st s hx _ l y s' h1 x' h2
    have h1' := run_map_of_ok (FVM.retK (C := CallTarget) st) h1
    rw [h2] at h1'
    exact H m f args o hC _ (.step hx (machineT_of_mstep (c := .ret r (.env e :: st)) h1'))

end Equiv.Whole.UBFreeOracleIndepAReach
