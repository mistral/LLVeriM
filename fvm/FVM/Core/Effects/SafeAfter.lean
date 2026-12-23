import FVM.Core.Effects.BudgetRel
import FVM.Core.Trace.StepSafety

/-!
# Safety after a setup (docs: effects layer, "Safety after a setup")

Provisional: a tool that may change in a minor release, without a deprecated alias.

`SafeAfter F G setup st₀ s₀`: a program that first runs a setup computation `setup` from the state
`s₀`, then the machine of the frame semantics `F` from the call that the setup returns, above the
start stack `st₀`, reaches only configurations that meet `G`, at every oracle. At each oracle `o`,
from each call `c` and state `s` that the setup returns there, the machine's step sequence at `o`
from `(.call c st₀, s)` is safe for `G o` (`TStep.Always` on `SemM.machineStep F o`). The setup is
the program's initialisation, as for termination after a setup (docs: effects layer, "Proving
termination"); its outcomes and its divergence reach no configuration, so the judgement says
nothing of them, and a claim about them is a triple of the setup beside it. `G o` may read the step
at `o` from a configuration, and so speak of the outcomes that the machine halts with. The start
stack is a parameter: a language whose machine starts above frames of its own, such as a root
frame that receives the entry's result, names them.

* **The invariant rule** (`SafeAfter.of_inv`): a property of the configurations, at each oracle,
  that holds at every configuration that the setup starts, is kept by every machine step that
  continues and implies `G`. A step that continues is the machine's step, or a diverging
  primitive's silent step that keeps the configuration (`SemM.machineStep_inl_iff`), which keeps
  every property, so the second premise asks it of the machine's steps only. The rule is exact
  (`safeAfter_iff_inv`); a triple of the setup whose postcondition gives safety from each call it
  returns proves the judgement too (`SafeAfter.of_triple`), and a claim with several parts splits
  (`safeAfter_and`).
* **A setup that only returns a call** (`safeAfter_pure`): safety of each oracle's step sequence
  from that call.
* **Runs within a budget** (`SemM.runWithin_iff_always`): the effects layer's `SemM.RunWithin`, a
  run that stays within a budget, is a case of safety, safety for the property that a configuration,
  and the end that its step halts with, have a peak within the budget.
* **Refuting it** needs one oracle (`not_safeAfter_of_star`): there, a call that the setup returns
  and a configuration that the step sequence from it reaches and that breaks `G`. `findReachAfter`
  runs the setup at one oracle, then the trace layer's search from the call it returns; a hit
  refutes the judgement (`not_safeAfter_of_findReachAfter`), and searches that are clear at every
  oracle prove it (`SafeAfter.of_findReachAfter`).
-/

open Std.WP

namespace FVM

section SafeAfter

variable {ε σ E C Fr R : Type}

variable {F : FrameSem (SemM ε σ E) C Fr R}

/-! ## A step that continues -/

/-- **A machine step that continues is a step of the machine, or a diverging primitive's silent
step** that keeps the configuration: the event step at fixed oracles reads a step whose run
diverges as a silent step to the same configuration (`toTStep`). -/
theorem SemM.machineStep_inl_iff {o : Orc} {x y : MState C Fr R × σ} {es : List E} :
    SemM.machineStep F o x = (es, .inl y) ↔ SemM.cstep (mstep F) o x = .ret es (.inl y) ∨
      ((∃ u, SemM.cstep (mstep F) o x = .div u) ∧ es = [] ∧ y = x) := by
  rw [SemM.machineStep_at, SemT.machineStep, ← SemM.cstep_mstep_at, toTStep]
  cases SemM.cstep (mstep F) o x with
  | ret l r => simp
  | div u => simp [eq_comm]

/-! ## The judgement -/

variable (F) in
/-- **Safety after a setup**: at every oracle `o`, from each call `c` and state `s` that the run of
`setup` from `s₀` returns, the machine's step sequence at `o` from `c` above the start stack `st₀`,
in `s`, reaches only configurations that meet `G o`. It says nothing of a setup that ends with an
outcome or diverges at `o`: a claim about those is a triple of the setup beside it. -/
def SafeAfter (G : Orc → MState C Fr R × σ → Prop) (setup : SemM ε σ E C) (st₀ : List Fr)
    (s₀ : σ) : Prop :=
  ∀ o t c s, setup.run o s₀ = .ret t (.ok c, s) →
    (SemM.machineStep F o).Always (G o) (.call c st₀, s)

variable {G G' : Orc → MState C Fr R × σ → Prop} {setup : SemM ε σ E C} {st₀ : List Fr} {s₀ : σ}

/-- **A setup that only returns a call gives safety from that call**, at every oracle. -/
theorem safeAfter_pure {c : C} :
    SafeAfter F G (pure c) st₀ s₀ ↔ ∀ o, (SemM.machineStep F o).Always (G o) (.call c st₀, s₀) := by
  refine ⟨fun h o => h o [] c s₀ (SemM.run_pure c o s₀), fun h o t c' s hr => ?_⟩
  rw [SemM.run_pure] at hr
  cases hr
  exact h o

/-- Safety after a setup for a property gives it for every weaker one. -/
theorem SafeAfter.mono (hG : ∀ o x, G o x → G' o x) (h : SafeAfter F G setup st₀ s₀) :
    SafeAfter F G' setup st₀ s₀ :=
  fun o t c s hr => (h o t c s hr).mono (hG o)

/-- **The invariant rule for safety after a setup**: a property `Inv o` of the configurations at
each oracle `o` that holds at every configuration that the setup starts there, is kept by every
step of the machine that continues (`SemM.cstep` of `mstep F`) and implies `G o`. -/
theorem SafeAfter.of_inv (Inv : Orc → MState C Fr R × σ → Prop)
    (h₀ : ∀ o t c s, setup.run o s₀ = .ret t (.ok c, s) → Inv o (.call c st₀, s))
    (hstep : ∀ o x y es, Inv o x → SemM.cstep (mstep F) o x = .ret es (.inl y) → Inv o y)
    (hG : ∀ o x, Inv o x → G o x) : SafeAfter F G setup st₀ s₀ := by
  refine fun o t c s hr => TStep.Always.of_inv (Inv o) (h₀ o t c s hr) (fun x y es hx hs => ?_)
    (hG o)
  rcases SemM.machineStep_inl_iff.mp hs with hc | ⟨-, -, rfl⟩
  · exact hstep o x y es hx hc
  · exact hx

/-- **The invariant rule is exact**: safety after a setup holds exactly when some property of the
configurations at each oracle holds at every configuration that the setup starts there, is kept by
every step of the machine that continues and implies `G`, such as being reached from one of them. -/
theorem safeAfter_iff_inv :
    SafeAfter F G setup st₀ s₀ ↔ ∃ Inv : Orc → MState C Fr R × σ → Prop,
      (∀ o t c s, setup.run o s₀ = .ret t (.ok c, s) → Inv o (.call c st₀, s)) ∧
      (∀ o x y es, Inv o x → SemM.cstep (mstep F) o x = .ret es (.inl y) → Inv o y) ∧
      ∀ o x, Inv o x → G o x := by
  refine ⟨fun h => ⟨fun o x => ∃ t c s u, setup.run o s₀ = .ret t (.ok c, s) ∧
      (SemM.machineStep F o).Star (.call c st₀, s) u x, ?_, ?_, ?_⟩,
    fun ⟨Inv, h₀, hs, hG⟩ => SafeAfter.of_inv Inv h₀ hs hG⟩
  · exact fun o t c s hr => ⟨t, c, s, [], hr, .refl _⟩
  · rintro o x y es ⟨t, c, s, u, hr, hx⟩ hc
    exact ⟨t, c, s, _, hr,
      hx.trans (TStep.Star.single (SemM.machineStep_inl_iff.mpr (.inl hc)))⟩
  · rintro o x ⟨t, c, s, u, hr, hx⟩
    exact h o t c s hr u x hx

/-- **Safety after a setup from a triple of the setup**: a triple whose precondition holds at the
start state at every oracle and whose postcondition gives safety from the call it returns above
`st₀`, in the state it reached. Its outcome and divergence postconditions may be any: a setup that
ends with an outcome or diverges reaches no configuration. -/
theorem SafeAfter.of_triple {P : SemM.Assn σ E} {Q : C → SemM.Assn σ E}
    {EU : ε → σ → List E → Prop} {D : DivPost E} (hs : Triple setup P Q (EU, D))
    (hP : ∀ o, P o s₀ [])
    (hQ : ∀ c o s t, Q c o s t → (SemM.machineStep F o).Always (G o) (.call c st₀, s)) :
    SafeAfter F G setup st₀ s₀ := by
  intro o t c s hr
  have hw := hs.le_wp o s₀ [] (hP o)
  rw [SemM.wp_eq, hr] at hw
  exact hQ c o s _ hw

/-- Safety after a setup for two properties is safety for both at once. -/
theorem safeAfter_and :
    SafeAfter F (fun o x => G o x ∧ G' o x) setup st₀ s₀ ↔
      SafeAfter F G setup st₀ s₀ ∧ SafeAfter F G' setup st₀ s₀ :=
  ⟨fun h => ⟨h.mono fun _ _ h => h.1, h.mono fun _ _ h => h.2⟩,
    fun ⟨h, h'⟩ o t c s hr => TStep.always_and.mpr ⟨h o t c s hr, h' o t c s hr⟩⟩

/-! ## Runs within a budget -/

/-- **A run within the budget is a safe one**: the run of `F` from `x₀` at `o` stays within the
budget `b` exactly when its step sequence is safe for the property that a configuration has a peak
within `b`, and so has every end that its step halts with. -/
theorem SemM.runWithin_iff_always {peak : σ → Nat} {b : Nat} {o : Orc}
    {x₀ : MState C Fr R × σ} :
    SemM.RunWithin peak b F o x₀ ↔ (SemM.machineStep F o).Always
      (fun x => peak x.2 ≤ b ∧
        ∀ es r, SemM.machineStep F o x = (es, .inr r) → peak r.2 ≤ b) x₀ := by
  rw [TStep.always_and]
  exact ⟨fun h => ⟨h.reach, TStep.always_end_iff.mpr h.halts⟩,
    fun ⟨h, h'⟩ => ⟨h, TStep.always_end_iff.mp h'⟩⟩

/-! ## Refuting it at one oracle -/

/-- **A configuration that breaks `G`, reached after the setup at one oracle, refutes safety after
it.** -/
theorem not_safeAfter_of_star {o : Orc} {t t' : List E} {c : C} {s : σ}
    {y : MState C Fr R × σ} (h : setup.run o s₀ = .ret t (.ok c, s))
    (hs : (SemM.machineStep F o).Star (.call c st₀, s) t' y) (hG : ¬ G o y) :
    ¬ SafeAfter F G setup st₀ s₀ :=
  fun hsafe => TStep.not_always_of_star hs hG (hsafe o t c s h)

/-! ## The search -/

variable (F) in
/-- **The search after a setup, at one oracle**: the setup's run at `o` from `s₀`, then the trace
layer's search, for `fuel` steps that continue at most, of the machine's step sequence at `o` from
the call that the setup returns, above `st₀`, for a configuration that `p o` picks. A setup that
ends with an outcome reaches no configuration and ends the run: its verdict is `clear` with that
end, as the check after a setup reports it. A setup that diverges gives `unknown` in the logic, but
compiled code (`#guard`, `#eval`) runs the setup whole and does not return on a loop that never
ends. -/
def findReachAfter (p : Orc → MState C Fr R × σ → Bool) (setup : SemM ε σ E C) (o : Orc)
    (fuel : Nat) (st₀ : List Fr) (s₀ : σ) :
    TStep.ReachVerdict E (MState C Fr R × σ) (Except ε R × σ) :=
  match setup.run o s₀ with
  | .ret _ (.ok c, s) => (SemM.machineStep F o).findReach (p o) fuel (.call c st₀, s)
  | .ret _ (.error e, s) => .clear (.error e, s)
  | .div _ => .unknown

variable {p : Orc → MState C Fr R × σ → Bool}

/-- **A search after a setup that hits refutes safety after it**, for every `G` that the
configurations `p` picks break. -/
theorem not_safeAfter_of_findReachAfter {o : Orc} {fuel : Nat} {t : List E}
    {y : MState C Fr R × σ} (h : findReachAfter F p setup o fuel st₀ s₀ = .hit t y)
    (hG : ∀ x, G o x → p o x = false) : ¬ SafeAfter F G setup st₀ s₀ := by
  unfold findReachAfter at h
  split at h
  · rename_i t₀ c s hr
    obtain ⟨hs, hp⟩ := TStep.findReach_hit h
    exact not_safeAfter_of_star hr hs fun hy => by rw [hG y hy] at hp; cases hp
  · cases h
  · cases h

/-- **Searches after a setup that are clear at every oracle prove safety after it**, for the
configurations that `p` does not pick. Like the judgement, it says nothing of a setup that ends
with an outcome or diverges: a clear verdict with the setup's outcome as its end is clear for the
judgement. A search at one oracle proves nothing for the others; a
program that reads no oracle takes the same steps at every one, so its search can be evaluated with
the oracle left as a variable, when its setup runs no loop and no call (`iter`, `callBig`), which
the kernel cannot evaluate. -/
theorem SafeAfter.of_findReachAfter
    (h : ∀ o, ∃ fuel r, findReachAfter F p setup o fuel st₀ s₀ = .clear r) :
    SafeAfter F (fun o x => p o x = false) setup st₀ s₀ := by
  intro o t c s hr
  obtain ⟨fuel, r, hf⟩ := h o
  unfold findReachAfter at hf
  rw [hr] at hf
  exact TStep.always_of_findReach hf

end SafeAfter

end FVM
