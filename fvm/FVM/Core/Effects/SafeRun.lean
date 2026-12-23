import FVM.Core.Effects.Adequacy
import FVM.Core.Trace.Activation
import FVM.Core.Trace.StepQuietProgress

/-!
# A safe run, and the routes from a triple to it (docs: effects layer, "FVM.Core.Effects.SafeRun")

`SafeRun F bad owes owesReturn leaves x₀ prog stay exempt` (docs: effects layer, "Safe runs"): at
every oracle, the machine of the frame semantics `F` run from the configuration `x₀`

* never halts with an outcome that `bad` picks (the language's undefined behaviour, and whatever
  else it counts as an error);
* lets no activation that owes progress (`owes k x`) diverge quietly in the region of that
  requirement (`stay`), under the direct reading of the excuse: run silently forever above its
  depth, without leaving the region and without a step that `prog` picks
  (`TStep.ActQuietDivIn`). An activation that `exempt` picks may run forever, and its never
  returning excuses its caller;
* lets no activation that owes a return (`owesReturn k x`) fail to return, and ends with no end that
  leaves live activations (`leaves`, an exit or a trap) while one is live (`TStep.ActNoReturn`).

The requirements are read per depth, on the machine's step sequence at fixed oracles
(`SemM.machineStep`; docs: trace layer, "Requirements of activations"). A language's safety claim
is an instance: it names its bad outcomes, the requirements of its activations and the ends that
leave live activations.

**Three choices with defaults** (docs: trace layer, "Silent divergence of an activation"), each
default named:

* `prog`, the steps that the language counts as progress though they emit nothing. By default
  (`SafeRun.defaultProg`) none does, and every silent divergence is a quiet one
  (`safeRun_prog_default_iff`). The more steps count, the weaker the requirement
  (`SafeRun.mono_prog`);
* `stay`, the region of a progress requirement: `stay k x y` says that the requirement owed at `x`
  by the activation at depth `k` still binds at `y`, so that a language can require one loop to
  make progress rather than the whole activation. By default (`SafeRun.defaultStay`) the region is
  the whole activation. The narrower the region, the weaker the requirement (`SafeRun.mono_stay`);
* `exempt`, the activations whose never returning excuses their direct caller. By default
  (`SafeRun.defaultExempt`) those that do not owe progress (`owes k x = false`). The fewer are
  exempt, the stronger the claim (`SafeRun.mono_exempt`).

The other four, `bad`, `owes`, `owesReturn` and `leaves`, have no default, since they are the
language's safety claim itself.

A language whose own safety claim reads one of these otherwise passes its own, so that its claim
can be equivalent to a safe run, not only implied by one. Under the defaults of `stay` and `exempt`,
a safe run is one with no quiet divergence of an activation that owes progress, which binds it
until it returns (`safeRun_default_iff`).

**Routes from a triple**, for every `prog`, `stay` and `exempt`, since a quiet divergence in a
region is a silent one (`TStep.ActQuietDivIn.actSilentDiv`). With primitives that never diverge
(`FrameSem.PrimsNoDivAll`):

* **total correctness** (`SafeRun.of_wp_total`): a total-correctness `wp` on the big step whose
  outcome postcondition excludes the bad outcomes and the leaving ends makes the run halt
  (`SemT.callBig_halts_of_wp_total` at each oracle), so it neither diverges nor leaves an
  activation;
* **no silent divergence** (`SafeRun.of_wp`): a `wp` with divergence postcondition
  `DivPost.eventful` (a diverging run has an infinite trace) rules out silent divergence of the run,
  which every silent divergence of an activation implies; it accepts runs that never return, so the
  return requirement is a separate hypothesis.

Safety is stated at every oracle, as a triple is: the internal choices and the environment's
answers are any (docs: effects layer, "Internal choices and environment answers").
-/

open Std.WP

namespace FVM

section SafeRun

variable {ε σ E C Fr R : Type} {F : FrameSem (SemM ε σ E) C Fr R}

/-- **FVM's default for `SafeRun`'s `prog`**: no step without an event counts as progress, so
that every silent divergence of an activation is a quiet one (`safeRun_prog_default_iff`). -/
abbrev SafeRun.defaultProg : MState C Fr R × σ → Prop := fun _ => False

/-- **FVM's default for `SafeRun`'s `stay`**: the region of a progress requirement is the whole
activation, so that the requirement binds the activation until it returns
(`safeRun_default_iff`). -/
abbrev SafeRun.defaultStay : Nat → MState C Fr R × σ → MState C Fr R × σ → Prop :=
  fun _ _ _ => True

/-- **FVM's default for `SafeRun`'s `exempt`**: the activations that owe no progress
(`owes k x = false`), whose never returning excuses their caller (`safeRun_default_iff`). -/
abbrev SafeRun.defaultExempt (owes : Nat → MState C Fr R × σ → Bool) :
    Nat → MState C Fr R × σ → Prop :=
  fun k x => owes k x = false

/-- **A safe run** of the machine of `F` from `x₀`, at every oracle: no halt with an outcome that
`bad` picks, no quiet divergence of an activation that owes progress (`owes`) in the region of
that requirement (`stay`), under the direct reading of the excuse, and no activation that owes a
return (`owesReturn`) and does not return, `leaves` being the ends that leave live activations.
`prog` picks the steps that count as progress though they emit nothing, by default none
(`SafeRun.defaultProg`); `stay k x y` says that the requirement owed at `x` by the activation at
depth `k` still binds at `y`, by default until it returns (`SafeRun.defaultStay`); `exempt` picks
the activations whose never returning excuses their caller, by default those that owe no progress
(`SafeRun.defaultExempt`). `bad`, `owes`, `owesReturn` and `leaves` have **no default**, since they
are the language's safety claim itself: what it counts as an error, which activations owe progress
or a return, and which ends leave live activations. -/
def SafeRun (F : FrameSem (SemM ε σ E) C Fr R) (bad : ε → Prop)
    (owes owesReturn : Nat → MState C Fr R × σ → Bool) (leaves : Except ε R × σ → Prop)
    (x₀ : MState C Fr R × σ) (prog : MState C Fr R × σ → Prop := SafeRun.defaultProg)
    (stay : Nat → MState C Fr R × σ → MState C Fr R × σ → Prop := SafeRun.defaultStay)
    (exempt : Nat → MState C Fr R × σ → Prop := SafeRun.defaultExempt owes) : Prop :=
  ∀ o, (¬ ∃ t e s, (SemM.machineStep F o).Halts x₀ t (.error e, s) ∧ bad e) ∧
    ¬ (SemM.machineStep F o).ActQuietDivIn (·.1.depth) prog (owes · · = true) stay exempt .direct
      x₀ ∧
    ¬ (SemM.machineStep F o).ActNoReturn (·.1.depth) (owesReturn · · = true) leaves x₀

variable {bad : ε → Prop} {owes owesReturn : Nat → MState C Fr R × σ → Bool}
  {leaves : Except ε R × σ → Prop} {x₀ : MState C Fr R × σ} {prog : MState C Fr R × σ → Prop}
  {stay : Nat → MState C Fr R × σ → MState C Fr R × σ → Prop}
  {exempt : Nat → MState C Fr R × σ → Prop}

/-- **At the defaults of the region and the exemption** (`SafeRun.defaultStay`,
`SafeRun.defaultExempt`), whatever steps count as progress (`prog`), a safe run lets no activation
that owes progress diverge quietly (`TStep.ActQuietDiv`): its requirement binds it until it
returns, and an activation that owes no progress excuses its caller. -/
theorem safeRun_default_iff :
    SafeRun F bad owes owesReturn leaves x₀ prog ↔
      ∀ o, (¬ ∃ t e s, (SemM.machineStep F o).Halts x₀ t (.error e, s) ∧ bad e) ∧
        ¬ (SemM.machineStep F o).ActQuietDiv (·.1.depth) prog (owes · · = true) (owes · · = false)
          .direct x₀ ∧
        ¬ (SemM.machineStep F o).ActNoReturn (·.1.depth) (owesReturn · · = true) leaves x₀ :=
  forall_congr' fun _ => and_congr_right' (and_congr_left' (not_congr TStep.actQuietDivIn_top_iff))

/-- **At the defaults of all three choices** (`SafeRun.defaultProg`, `SafeRun.defaultStay`,
`SafeRun.defaultExempt`): when no step without an event counts as progress, a safe run lets no
activation that owes progress diverge silently (`TStep.ActSilentDiv`). -/
theorem safeRun_prog_default_iff :
    SafeRun F bad owes owesReturn leaves x₀ ↔
      ∀ o, (¬ ∃ t e s, (SemM.machineStep F o).Halts x₀ t (.error e, s) ∧ bad e) ∧
        ¬ (SemM.machineStep F o).ActSilentDiv (·.1.depth) (owes · · = true) (owes · · = false)
          .direct x₀ ∧
        ¬ (SemM.machineStep F o).ActNoReturn (·.1.depth) (owesReturn · · = true) leaves x₀ :=
  safeRun_default_iff.trans <|
    forall_congr' fun _ => and_congr_right' (and_congr_left' (not_congr TStep.actQuietDiv_bot_iff))

/-- **The more steps count as progress, the weaker the requirement**: a safe run when the steps of
`prog` count is one when those of `prog'`, which include them, count. -/
theorem SafeRun.mono_prog {prog' : MState C Fr R × σ → Prop} (hp : ∀ x, prog x → prog' x)
    (h : SafeRun F bad owes owesReturn leaves x₀ prog stay exempt) :
    SafeRun F bad owes owesReturn leaves x₀ prog' stay exempt :=
  fun o => ⟨(h o).1, fun hv => (h o).2.1 (hv.anti hp), (h o).2.2⟩

/-- **The narrower the region of a requirement, the weaker it is**: a safe run when the
requirements bind the region `stay'` is one when they bind `stay`, inside it. Under the default, the
whole activation, the claim is the strongest. -/
theorem SafeRun.mono_stay {stay' : Nat → MState C Fr R × σ → MState C Fr R × σ → Prop}
    (hs : ∀ k x y, stay k x y → stay' k x y)
    (h : SafeRun F bad owes owesReturn leaves x₀ prog stay' exempt) :
    SafeRun F bad owes owesReturn leaves x₀ prog stay exempt :=
  fun o => ⟨(h o).1, fun hv => (h o).2.1 (hv.mono_stay hs), (h o).2.2⟩

/-- **The fewer activations are exempt, the stronger the claim**: a safe run when the activations of
`exempt'` excuse their caller is one when those of `exempt`, which include them, do. -/
theorem SafeRun.mono_exempt {exempt' : Nat → MState C Fr R × σ → Prop}
    (he : ∀ k x, exempt' k x → exempt k x)
    (h : SafeRun F bad owes owesReturn leaves x₀ prog stay exempt') :
    SafeRun F bad owes owesReturn leaves x₀ prog stay exempt :=
  fun o => ⟨(h o).1, fun hv => (h o).2.1 (hv.mono_exempt he), (h o).2.2⟩

/-- **Safety from one total-correctness `wp`**: at every oracle the big step halts, and its
outcome postcondition excludes the bad outcomes and the ends that leave live activations, so no
activation fails to return. It holds whichever steps count as progress (`prog`), whatever the
regions of the requirements (`stay`) and whichever activations are exempt (`exempt`). -/
theorem SafeRun.of_wp_total (hF : F.PrimsNoDivAll) {c : C} {s₀ : σ} {EU : ε → σ → List E → Prop}
    (hEU : ∀ e s t, EU e s t → ¬ bad e ∧ ¬ leaves (.error e, s))
    (hok : ∀ r s, ¬ leaves (.ok r, s))
    (h : ∀ o, wp (callBig F c) (fun _ _ _ _ => True) (EU, DivPost.total) o s₀ []) :
    SafeRun F bad owes owesReturn leaves (.call c [], s₀) prog stay exempt := by
  intro o
  have h' : wp (callBig (F.at o) c) (fun _ _ _ => True) (EU, DivPost.total) s₀ [] := by
    rw [← callBig_run_reader]; exact h o
  obtain ⟨t, r, hh, hr⟩ := SemT.callBig_halts_of_wp_total (hF.at o) h'
  have hleaves : ¬ leaves r := by
    rcases r with ⟨e | a, s⟩
    · exact (hEU e s t (hr e s rfl)).2
    · exact hok a s
  refine ⟨fun ⟨t', e, s, hh', hb⟩ => ?_, fun hv => ?_, fun hw => ?_⟩
  · cases TStep.halts_unique _ hh hh'
    exact (hEU e s t (hr e s rfl)).1 hb
  · obtain ⟨t', ht⟩ := TStep.ActSilentDiv.run_div hv.actSilentDiv
    rw [TStep.run_of_halts _ hh] at ht; cases ht
  · exact TStep.not_actNoReturn_of_halts hh hleaves hw

/-- **Safety from one `wp` without silent divergence**: at every oracle the big step never ends with
a bad outcome and never diverges with a finite trace, for every `prog`, `stay` and `exempt`. The
return requirement is separate (`hwr`): a `wp` with divergence postcondition `DivPost.eventful`
accepts runs that never return. -/
theorem SafeRun.of_wp (hF : F.PrimsNoDivAll) {c : C} {s₀ : σ} {EU : ε → σ → List E → Prop}
    (hEU : ∀ e s t, EU e s t → ¬ bad e)
    (h : ∀ o, wp (callBig F c) (fun _ _ _ _ => True) (EU, DivPost.eventful) o s₀ [])
    (hwr : ∀ o, ¬ (SemM.machineStep F o).ActNoReturn (·.1.depth) (owesReturn · · = true) leaves
      (.call c [], s₀)) :
    SafeRun F bad owes owesReturn leaves (.call c [], s₀) prog stay exempt := by
  intro o
  have hw : wp (callBig (F.at o) c) (fun _ _ _ => True) (EU, DivPost.eventful) s₀ [] := by
    rw [← callBig_run_reader]; exact h o
  rw [SemT.wp_eq, SemT.callBig_run_eq (hF.at o)] at hw
  refine ⟨fun ⟨t, e, s, hh, hb⟩ => ?_, fun hv => ?_, hwr o⟩
  · rw [TStep.run_of_halts _ hh] at hw
    exact hEU e s _ hw hb
  · obtain ⟨t, ht⟩ := TStep.ActSilentDiv.run_div hv.actSilentDiv
    rw [ht] at hw
    exact DivPost.not_eventful_ofList t (by simpa [Str.prepend] using hw)

end SafeRun

end FVM
