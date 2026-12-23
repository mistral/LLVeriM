import LLVM2Lean.IR.Progress.Violation

/-!
# The modular `mustprogress` rule on the LLVM machine

(docs: termination and progress, "The modular rule")

The per-activation rule itself (`TStep.activation_ok`, its obligations `TStep.ActivationPremises`, the
carve-out dischargers, `MakesProgress`) is generic, in `FVM/Core/Trace/StepActivation.lean`, and so is
`UpByOne` on the machine of every frame semantics (`SemT.machineStep_upByOne`,
`FVM/Core/Trace/Adequacy.lean`, at one oracle; at every oracle through `SemM.machineStep_at`,
`FVM/Core/Effects/Adequacy.lean`). Here the rule is specialised to
`SemM.machineStep (sem cfg m) o` (`llvm_activation_ok`), `noMPViol_of_frameOK` glues per-activation
results into `¬ MPViol`, and `llvm_callee_nonMP` is the carve-out.

For a loop that owes progress (`LoopMPViol`), `noLoopMPViol_of_measure` is the measure rule
(`blocked_of_silentIn_measure`, `IR/Progress/Loop.lean`), with the call obligation of `Contract`:
each call made inside the loop returns to the loop's depth with the measure decreased, or is a
callee that is not `mustprogress` and never returns. A loop that ends, beside a silent spin
elsewhere that owes nothing, is no violation, which the progress `wp` cannot show.
`noLoopMPViol_of_measure_noCalls` is its form for call-free loop bodies.
-/

namespace LLVM2Lean.IR
open FVM

section
variable [Who]

/-- The obligations of the activation at depth `k` on the LLVM machine. -/
abbrev Contract (cfg : SemCfg) (m : Module) (o : Orc) (rd : Excuse) {α : Type}
    (r : α → α → Prop) (k : Nat) (Inv : MCfg → Prop) (μ : MCfg → α) : Prop :=
  (SemM.machineStep (sem cfg m) o).ActivationPremises cfgDepth r (mpAt m · · = false) rd k Inv μ

end

section
variable {w : Who}

/-- **The per-activation rule on the LLVM machine**: `activation_ok` with `UpByOne`
discharged. Every state reached within the activation, its callees' included, is OK for it. -/
theorem llvm_activation_ok {cfg : SemCfg} {m : Module} {o : Orc} {rd : Excuse}
    {α : Type} {r : α → α → Prop} (wf : WellFounded r) {k : Nat} {Inv : MCfg → Prop}
    {μ : MCfg → α} (hc : Contract cfg m o rd r k Inv μ) {x₀ : MCfg} (h₀ : Inv x₀)
    (hk₀ : cfgDepth x₀ = k) :
    ∀ t u, (SemM.machineStep (sem cfg m) o).StarAbove cfgDepth k x₀ t u →
      (SemM.machineStep (sem cfg m) o).FrameOK cfgDepth (mpAt m · · = false) rd k u :=
  TStep.activation_ok wf (SemT.machineStep_upByOne _) hc h₀ hk₀

/-- **Gluing activations into safety** (`not_actSilentDiv_iff`): if every live activation that owes
progress is OK at every reachable state, the run has no violation. -/
theorem noMPViol_of_frameOK {cfg : SemCfg} {m : Module} {o : Orc} {rd : Excuse}
    {x₀ : MCfg}
    (h : ∀ t x k, (SemM.machineStep (sem cfg m) o).Star x₀ t x → k ≤ cfgDepth x → mpAt m k x = true →
      (SemM.machineStep (sem cfg m) o).FrameOK cfgDepth (mpAt m · · = false) rd k x) :
    ¬ MPViol cfg m o rd x₀ :=
  fun hv => TStep.not_actSilentDiv_iff.mpr h hv.actSilentDiv

/-- The carve-out on the LLVM machine: the direct callee, at depth `k + 1` of the state `z` where
the silence starts, is not `mustprogress` and never returns. -/
theorem llvm_callee_nonMP {cfg : SemCfg} {m : Module} {o : Orc} {rd : Excuse} {k : Nat}
    {z : MCfg} (hc : mpAt m (k + 1) z = false) (hd : k + 1 ≤ cfgDepth z)
    (hs : (SemM.machineStep (sem cfg m) o).SilentAbove cfgDepth (k + 1) z) :
    (SemM.machineStep (sem cfg m) o).Excused cfgDepth (mpAt m · · = false) rd k z :=
  TStep.callee_exempt hc hd hs

/-- **The measure rule for loops that owe progress** (docs: termination and progress, "The modular
rule"): for the activation at depth `k` in the loop of header `h` under the reading (`loopAtR`:
under `.direct` an open loop too), on the reachable states,
* `hown`: each silent own step that stays in the loop decreases a measure `μ h k`;
* `hcall`: each call made inside the loop returns to the loop's depth, or is excused: at every state
  above `k` whose activation at `k` is in the loop, a run that stays silent above `k + 1` is
  `Excused`, by the carve-out (`llvm_callee_nonMP`: the direct callee is not `mustprogress` and
  never returns) or because it cannot happen;
* `hret`: a silent call that returns into the loop decreases the measure across it.
Then no loop of the run is in violation. A call whose callee emits an event (`putchar`) puts no
constraint on `μ`; for such a loop body, `hcall` and `hret` hold because the callee is never silent,
which still has to be shown of the callee's steps. -/
theorem noLoopMPViol_of_measure {cfg : SemCfg} {m : Module} {o : Orc} {rd : Excuse}
    {x₀ : MCfg} (μ : Label → Nat → MCfg → Nat)
    (hown : ∀ h k t x x', (SemM.machineStep (sem cfg m) o).Star x₀ t x → cfgDepth x = k →
      loopAtR rd m h k x = true → SemM.machineStep (sem cfg m) o x = ([], .inl x') → cfgDepth x' = k →
      loopAtR rd m h k x' = true → μ h k x' < μ h k x)
    (hcall : ∀ h k t x, (SemM.machineStep (sem cfg m) o).Star x₀ t x → k + 1 ≤ cfgDepth x →
      loopAtR rd m h k x = true → (SemM.machineStep (sem cfg m) o).SilentAbove cfgDepth (k + 1) x →
      (SemM.machineStep (sem cfg m) o).Excused cfgDepth (mpAt m · · = false) rd k x)
    (hret : ∀ h k t x y z z', (SemM.machineStep (sem cfg m) o).Star x₀ t x → cfgDepth x = k →
      loopAtR rd m h k x = true → SemM.machineStep (sem cfg m) o x = ([], .inl y) → cfgDepth y = k + 1 →
      loopAtR rd m h k y = true → (SemM.machineStep (sem cfg m) o).StarAbove cfgDepth (k + 1) y [] z →
      SemM.machineStep (sem cfg m) o z = ([], .inl z') → cfgDepth z' = k → loopAtR rd m h k z' = true →
      μ h k z' < μ h k x) :
    ¬ LoopMPViol cfg m o rd x₀ := by
  rintro ⟨h, k, t, x, hs, hk, hsil, hnb⟩
  exact hnb (blocked_of_silentIn_measure (SemT.machineStep_upByOne _)
    (fun y => ∃ t, (SemM.machineStep (sem cfg m) o).Star x₀ t y) (μ h k)
    (fun y y' es ⟨u, hu⟩ hy => ⟨_, hu.trans (TStep.Star.single hy)⟩)
    (fun y y' ⟨u, hu⟩ hdy hy hst hdy' hy' => hown h k u y y' hu hdy hy hst hdy' hy')
    (fun y ⟨u, hu⟩ hky hy hst => hcall h k u y hu hky hy hst)
    (fun y y' z z' ⟨u, hu⟩ hdy hy hst hdy' hy' hz hs' hdz hz' =>
      hret h k u y y' z z' hu hdy hy hst hdy' hy' hz hs' hdz hz')
    x ⟨t, hs⟩ hk (hsil.mono fun _ hy => hy.1))

/-- **The measure rule for call-free loop bodies** (`noLoopMPViol_of_measure` without calls): at
every reachable state whose activation at depth `k` is in the loop of header `h`, that activation
is the running one (no callee runs inside the loop), and each silent step from such a state that
stays in the loop decreases a measure `μ h k`. -/
theorem noLoopMPViol_of_measure_noCalls {cfg : SemCfg} {m : Module} {o : Orc} {rd : Excuse}
    {x₀ : MCfg} (μ : Label → Nat → MCfg → Nat)
    (hstay : ∀ h k t x, (SemM.machineStep (sem cfg m) o).Star x₀ t x → k ≤ cfgDepth x →
      loopAtR rd m h k x = true → cfgDepth x = k)
    (hdec : ∀ h k t x x', (SemM.machineStep (sem cfg m) o).Star x₀ t x → cfgDepth x = k →
      loopAtR rd m h k x = true → SemM.machineStep (sem cfg m) o x = ([], .inl x') →
      loopAtR rd m h k x' = true → μ h k x' < μ h k x) :
    ¬ LoopMPViol cfg m o rd x₀ :=
  noLoopMPViol_of_measure μ
    (fun h k t x x' hs hd hx hst _ hx' => hdec h k t x x' hs hd hx hst hx')
    (fun h k t x hs hk hx _ => absurd (hstay h k t x hs (by omega) hx) (by omega))
    (fun h k t x y _ _ hs _ hx hst hdy hy _ _ _ _ =>
      absurd (hstay h k _ y (hs.trans (TStep.Star.single hst)) (by omega) hy) (by omega))

end

end LLVM2Lean.IR
