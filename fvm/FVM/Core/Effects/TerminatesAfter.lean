import FVM.Core.Effects.Terminates

/-!
# Termination after a setup (docs: effects layer, "Proving termination")

Provisional: a tool that may change in a minor release, without a deprecated alias.

`TerminatesAfter F bad setup s₀`: a program that first runs a setup computation `setup` from the
state `s₀`, then the machine of the frame semantics `F` from the call that the setup returns, on
the empty stack, terminates at every oracle. The setup is the program's initialisation (its
globals, constructors or start function, and the construction of its first call), a computation
of the semantic monad run at the same oracles as the machine, as in the executable run
(`Exec.runCall`): it may make choices and change the state, an outcome of it ends the run, and a
setup that diverges makes the run diverge. At each oracle `o`, the setup's run ends, with an
outcome that `bad` does not pick or with a call, and the machine's step sequence at `o` from that
call, in the state the setup reached, terminates (`TStep.Terminates` on `SemM.machineStep F o`).

**Its relation to the other judgements:**

* **termination from a configuration** (`terminatesAfter_iff`, `terminatesAfter_pure`,
  `TerminatesAfter.of_terminates`): at every oracle, the setup ends with no bad outcome, and the
  step sequence at that oracle terminates from the call and state that the setup reaches there. A
  setup that only returns a call gives `Terminates` from that call back; a total-correctness triple
  of the setup whose precondition holds at the start state at every oracle, whose outcome
  postcondition excludes the bad outcomes, and whose postcondition gives `Terminates` from each
  call it returns, in the state it reached, proves the judgement;
* **total correctness** (with primitives that never diverge, `FrameSem.PrimsNoDivAll`;
  `TerminatesAfter.of_triple`, `terminatesAfter_iff_wp_total`): a total-correctness triple of the
  setup whose precondition holds at the start state at every oracle and whose outcome
  postcondition excludes the bad outcomes, and a total-correctness triple of each call from the
  setup's postcondition that excludes them too, prove it; it is exactly a total-correctness `wp`
  of the setup followed by the big-step call, at every oracle, whose outcome postcondition is
  `¬ bad e`.

**Refuting it** needs one oracle: there, a setup that diverges or ends with a bad outcome, or a
step sequence from the call it returns that halts with a bad outcome or diverges. `checkAfter`
runs the setup at one oracle, then the trace layer's check from the call it returns; its verdicts
refute the judgement as the check refutes `Terminates`, and checks that halt with no bad outcome
at every oracle prove it (`TerminatesAfter.of_check`).

**From a given start stack** (`TerminatesAfterFrom`, `checkAfterFrom`): the judgement and the
check with the machine started from the call above frames `st₀`, for a language whose machine
starts above frames of its own. `TerminatesAfter` and `checkAfter` are their forms on the empty
stack, by definition, and every theorem but the total-correctness ones is stated from a start stack
and read on the empty one. The total-correctness forms are on the empty stack only: they read the
machine's run from the call as the big-step call, which returns to no frame
(`machineStep_terminates_of_wp_total`).
-/

open Std.WP

namespace FVM

section TerminatesAfter

variable {ε σ E C Fr R : Type}

variable {F : FrameSem (SemM ε σ E) C Fr R} {bad : ε → Prop}

/-! ## The judgement -/

variable (F bad) in
/-- **Termination after a setup, from a start stack**: at every oracle `o`, the run of `setup` from
`s₀` ends, with an outcome that `bad` does not pick or with a call `c` in a state `s`, and the
machine's step sequence at `o` from `c` above the frames `st₀`, in `s`, terminates. Stated as a
total-correctness `wp` of the setup at every oracle, whose postcondition is that termination;
`terminatesAfterFrom_iff` reads it on the setup's run. -/
def TerminatesAfterFrom (setup : SemM ε σ E C) (st₀ : List Fr) (s₀ : σ) : Prop :=
  ∀ o, wp setup (fun c o s _ => (SemM.machineStep F o).Terminates (BadOutcome bad) (.call c st₀, s))
    ((fun e _ _ => ¬ bad e), DivPost.total) o s₀ []

variable (F bad) in
/-- **Termination after a setup**: `TerminatesAfterFrom` on the empty stack, the machine started
from the call that the setup returns with no frame below it. -/
def TerminatesAfter (setup : SemM ε σ E C) (s₀ : σ) : Prop :=
  TerminatesAfterFrom F bad setup [] s₀

variable {setup : SemM ε σ E C} {st₀ : List Fr} {s₀ : σ}

/-- **On the empty stack, termination from a start stack is termination after a setup**, by
definition. -/
theorem terminatesAfterFrom_nil :
    TerminatesAfterFrom F bad setup [] s₀ ↔ TerminatesAfter F bad setup s₀ := Iff.rfl

/-- **Termination from a start stack, on the setup's run**: at every oracle, the setup ends with no
bad outcome, and from each call and state that it reaches there, the machine's step sequence at
that oracle from the call above `st₀` terminates. -/
theorem terminatesAfterFrom_iff :
    TerminatesAfterFrom F bad setup st₀ s₀ ↔ ∀ o,
      (∃ t y, setup.run o s₀ = .ret t y ∧ ¬ BadOutcome bad y) ∧
      ∀ t c s, setup.run o s₀ = .ret t (.ok c, s) →
        (SemM.machineStep F o).Terminates (BadOutcome bad) (.call c st₀, s) := by
  refine forall_congr' fun o => ?_
  rw [SemM.wp_eq]
  cases setup.run o s₀ with
  | div u => simp [DivPost.total]
  | ret l p =>
    obtain ⟨_ | c, s⟩ := p
    · exact ⟨fun hb => ⟨⟨l, _, rfl, hb⟩, fun _ _ _ h => by cases h⟩,
        fun ⟨⟨_, _, hy, hb⟩, _⟩ => by cases hy; exact hb⟩
    · exact ⟨fun ht => ⟨⟨l, _, rfl, id⟩, fun _ _ _ h => by cases h; exact ht⟩,
        fun ⟨_, h⟩ => h l c s rfl⟩

/-- **Termination after a setup, on the setup's run**: at every oracle, the setup ends with no bad
outcome, and from each call and state that it reaches there, the machine's step sequence at that
oracle terminates. -/
theorem terminatesAfter_iff :
    TerminatesAfter F bad setup s₀ ↔ ∀ o,
      (∃ t y, setup.run o s₀ = .ret t y ∧ ¬ BadOutcome bad y) ∧
      ∀ t c s, setup.run o s₀ = .ret t (.ok c, s) →
        (SemM.machineStep F o).Terminates (BadOutcome bad) (.call c [], s) :=
  terminatesAfterFrom_iff

/-- **A setup that only returns a call gives termination from that call above the start stack
back.** -/
theorem terminatesAfterFrom_pure {c : C} :
    TerminatesAfterFrom F bad (pure c) st₀ s₀ ↔ Terminates F bad (.call c st₀, s₀) := by
  refine forall_congr' fun o => ?_
  rw [SemM.wp_eq, SemM.run_pure]

/-- **A setup that only returns a call gives termination from that call back.** -/
theorem terminatesAfter_pure {c : C} :
    TerminatesAfter F bad (pure c) s₀ ↔ Terminates F bad (.call c [], s₀) :=
  terminatesAfterFrom_pure

/-- Termination from a start stack with more outcomes counted bad gives it with fewer. -/
theorem TerminatesAfterFrom.mono {bad' : ε → Prop} (hb : ∀ e, bad' e → bad e)
    (h : TerminatesAfterFrom F bad setup st₀ s₀) : TerminatesAfterFrom F bad' setup st₀ s₀ :=
  fun o => SemM.wp_mono_at (fun _ _ _ ht => ht.mono (BadOutcome.mono hb))
    (fun e _ _ hn hb' => hn (hb e hb')) (h o)

/-- Termination after a setup with more outcomes counted bad gives it with fewer. -/
theorem TerminatesAfter.mono {bad' : ε → Prop} (hb : ∀ e, bad' e → bad e)
    (h : TerminatesAfter F bad setup s₀) : TerminatesAfter F bad' setup s₀ :=
  TerminatesAfterFrom.mono hb h

/-- **Termination from a start stack from termination from each call the setup returns**: a
total-correctness triple of the setup whose precondition holds at the start state at every oracle,
whose outcome postcondition excludes the bad outcomes, and whose postcondition gives `Terminates`
from the call it returns above `st₀`, in the state it reached. -/
theorem TerminatesAfterFrom.of_terminates {P : SemM.Assn σ E} {Q : C → SemM.Assn σ E}
    {EU : ε → σ → List E → Prop} (hs : Triple setup P Q (EU, DivPost.total))
    (hP : ∀ o, P o s₀ []) (hEU : ∀ e s t, EU e s t → ¬ bad e)
    (hQ : ∀ c o s t, Q c o s t → Terminates F bad (.call c st₀, s)) :
    TerminatesAfterFrom F bad setup st₀ s₀ :=
  fun o => SemM.wp_mono_at (fun c s t hq => hQ c o s t hq o) hEU (hs.le_wp o s₀ [] (hP o))

/-- **Termination after a setup from termination from each call it returns**: a
total-correctness triple of the setup whose precondition holds at the start state at every oracle,
whose outcome postcondition excludes the bad outcomes, and whose postcondition gives `Terminates`
from the call it returns, in the state it reached. -/
theorem TerminatesAfter.of_terminates {P : SemM.Assn σ E} {Q : C → SemM.Assn σ E}
    {EU : ε → σ → List E → Prop} (hs : Triple setup P Q (EU, DivPost.total))
    (hP : ∀ o, P o s₀ []) (hEU : ∀ e s t, EU e s t → ¬ bad e)
    (hQ : ∀ c o s t, Q c o s t → Terminates F bad (.call c [], s)) :
    TerminatesAfter F bad setup s₀ :=
  TerminatesAfterFrom.of_terminates hs hP hEU hQ

/-! ## Total correctness -/

/-- **Termination after a setup from two total-correctness triples**, with primitives that never
diverge: one of the setup, whose precondition holds at the start state at every oracle and whose
outcome postcondition excludes the bad outcomes, and one of each call `c` from the setup's
postcondition `Q c`, whose outcome postcondition excludes them too. -/
theorem TerminatesAfter.of_triple (hF : F.PrimsNoDivAll) {P : SemM.Assn σ E}
    {Q : C → SemM.Assn σ E} {EU₀ : ε → σ → List E → Prop} {Q' : R → SemM.Assn σ E}
    {EU : ε → σ → List E → Prop} (hs : Triple setup P Q (EU₀, DivPost.total))
    (hP : ∀ o, P o s₀ []) (hEU₀ : ∀ e s t, EU₀ e s t → ¬ bad e)
    (hc : ∀ c, Triple (callBig F c) (Q c) Q' (EU, DivPost.total))
    (hEU : ∀ e s t, EU e s t → ¬ bad e) : TerminatesAfter F bad setup s₀ :=
  fun o => SemM.wp_mono_at
    (fun c s t hq => machineStep_terminates_of_wp_total hF hEU ((hc c).le_wp o s t hq)) hEU₀
    (hs.le_wp o s₀ [] (hP o))

/-- **Termination after a setup is total correctness of the setup followed by the big-step call**,
when the primitives never diverge: at every oracle, the `wp` with the divergence postcondition
`DivPost.total` and the outcome postcondition `¬ bad e`. -/
theorem terminatesAfter_iff_wp_total (hF : F.PrimsNoDivAll) :
    TerminatesAfter F bad setup s₀ ↔
      ∀ o, wp (setup >>= callBig F) (fun _ _ _ _ => True)
        ((fun e _ _ => ¬ bad e), DivPost.total) o s₀ [] := by
  unfold TerminatesAfter TerminatesAfterFrom
  refine forall_congr' fun o => ?_
  rw [SemM.wp_eq, SemM.wp_eq, SemM.run_bind]
  cases setup.run o s₀ with
  | div u => simp
  | ret l p =>
    obtain ⟨_ | c, s⟩ := p
    · simp
    · simp only [T.ret_bind]
      rw [machineStep_terminates_iff_wp_total hF l, SemM.wp_eq]
      cases (callBig F c).run o s with
      | div u => simp
      | ret l' y => obtain ⟨_ | _, _⟩ := y <;> simp

/-! ## Refuting it at one oracle -/

/-- **A setup that diverges at one oracle refutes termination after it**, from any start stack. -/
theorem not_terminatesAfterFrom_of_setup_div {o : Orc} {u : Str E}
    (h : setup.run o s₀ = .div u) : ¬ TerminatesAfterFrom F bad setup st₀ s₀ := by
  intro ht
  have hw := ht o
  rw [SemM.wp_eq, h] at hw
  exact hw

/-- **A setup that diverges at one oracle refutes termination after it.** -/
theorem not_terminatesAfter_of_setup_div {o : Orc} {u : Str E} (h : setup.run o s₀ = .div u) :
    ¬ TerminatesAfter F bad setup s₀ :=
  not_terminatesAfterFrom_of_setup_div h

/-- **A setup that ends with a bad outcome at one oracle refutes termination after it**, from any
start stack. -/
theorem not_terminatesAfterFrom_of_setup_bad {o : Orc} {t : List E} {e : ε} {s : σ}
    (h : setup.run o s₀ = .ret t (.error e, s)) (hb : bad e) :
    ¬ TerminatesAfterFrom F bad setup st₀ s₀ := by
  intro ht
  have hw := ht o
  rw [SemM.wp_eq, h] at hw
  exact hw hb

/-- **A setup that ends with a bad outcome at one oracle refutes termination after it.** -/
theorem not_terminatesAfter_of_setup_bad {o : Orc} {t : List E} {e : ε} {s : σ}
    (h : setup.run o s₀ = .ret t (.error e, s)) (hb : bad e) :
    ¬ TerminatesAfter F bad setup s₀ :=
  not_terminatesAfterFrom_of_setup_bad h hb

/-- **A run at one oracle that halts with a bad outcome after the setup, above the start stack,
refutes termination from it.** -/
theorem not_terminatesAfterFrom_of_halts {o : Orc} {t t' : List E} {c : C} {s s' : σ} {e : ε}
    (h : setup.run o s₀ = .ret t (.ok c, s))
    (hh : (SemM.machineStep F o).Halts (.call c st₀, s) t' (.error e, s')) (hb : bad e) :
    ¬ TerminatesAfterFrom F bad setup st₀ s₀ := by
  intro ht
  have hw := ht o
  rw [SemM.wp_eq, h] at hw
  exact hw.not_bad hh hb

/-- **A run at one oracle that halts with a bad outcome after the setup refutes termination after
it.** -/
theorem not_terminatesAfter_of_halts {o : Orc} {t t' : List E} {c : C} {s s' : σ} {e : ε}
    (h : setup.run o s₀ = .ret t (.ok c, s))
    (hh : (SemM.machineStep F o).Halts (.call c [], s) t' (.error e, s')) (hb : bad e) :
    ¬ TerminatesAfter F bad setup s₀ :=
  not_terminatesAfterFrom_of_halts h hh hb

/-- **A run at one oracle that diverges after the setup, above the start stack, refutes termination
from it**, silently or with events. -/
theorem not_terminatesAfterFrom_of_diverges {o : Orc} {t : List E} {c : C} {s : σ}
    (h : setup.run o s₀ = .ret t (.ok c, s))
    (hd : (SemM.machineStep F o).Diverges (.call c st₀, s)) :
    ¬ TerminatesAfterFrom F bad setup st₀ s₀ := by
  intro ht
  have hw := ht o
  rw [SemM.wp_eq, h] at hw
  exact hw.not_diverges hd

/-- **A run at one oracle that diverges after the setup refutes termination after it**, silently
or with events. -/
theorem not_terminatesAfter_of_diverges {o : Orc} {t : List E} {c : C} {s : σ}
    (h : setup.run o s₀ = .ret t (.ok c, s))
    (hd : (SemM.machineStep F o).Diverges (.call c [], s)) :
    ¬ TerminatesAfter F bad setup s₀ :=
  not_terminatesAfterFrom_of_diverges h hd

/-! ## The check -/

variable (F) in
/-- **The check after a setup, from a start stack, at one oracle**: the setup's run at `o` from
`s₀`, then the trace layer's check, for at most `fuel` steps, of the machine's step sequence at `o`
from the call that the setup returns, above `st₀`. An outcome of the setup is the verdict `halts`,
with that outcome; a setup that diverges gives `unknown` in the logic, but compiled code (`#guard`,
`#eval`) runs the setup whole and does not return on a loop that never ends. -/
def checkAfterFrom [DecidableEq (MState C Fr R × σ)] (setup : SemM ε σ E C) (o : Orc) (fuel : Nat)
    (st₀ : List Fr) (s₀ : σ) : TStep.Verdict (Except ε R × σ) :=
  match setup.run o s₀ with
  | .ret _ (.ok c, s) => (SemM.machineStep F o).check fuel (.call c st₀, s)
  | .ret _ (.error e, s) => .halts (.error e, s)
  | .div _ => .unknown

variable (F) in
/-- **The check after a setup, at one oracle**: `checkAfterFrom` on the empty stack. -/
def checkAfter [DecidableEq (MState C Fr R × σ)] (setup : SemM ε σ E C) (o : Orc) (fuel : Nat)
    (s₀ : σ) : TStep.Verdict (Except ε R × σ) :=
  checkAfterFrom F setup o fuel [] s₀

variable [DecidableEq (MState C Fr R × σ)]

/-- On the empty stack, the check from a start stack is the check after a setup, by definition. -/
theorem checkAfterFrom_nil {o : Orc} {fuel : Nat} :
    checkAfterFrom F setup o fuel [] s₀ = checkAfter F setup o fuel s₀ := rfl

/-- **A check from a start stack that halts with a bad outcome refutes termination from it**,
whether the setup or the step sequence after it ended so. -/
theorem not_terminatesAfterFrom_of_check_bad {o : Orc} {fuel : Nat} {e : ε} {s : σ}
    (h : checkAfterFrom F setup o fuel st₀ s₀ = .halts (.error e, s)) (hb : bad e) :
    ¬ TerminatesAfterFrom F bad setup st₀ s₀ := by
  unfold checkAfterFrom at h
  revert h
  cases hr : setup.run o s₀ with
  | div u => intro h; cases h
  | ret t p =>
    obtain ⟨_ | c, s'⟩ := p
    · intro h
      cases h
      exact not_terminatesAfterFrom_of_setup_bad hr hb
    · intro h
      obtain ⟨t', hh⟩ := TStep.check_halts h
      exact not_terminatesAfterFrom_of_halts hr hh hb

/-- **A check after a setup that halts with a bad outcome refutes termination after it**, whether
the setup or the step sequence after it ended so. -/
theorem not_terminatesAfter_of_check_bad {o : Orc} {fuel : Nat} {e : ε} {s : σ}
    (h : checkAfter F setup o fuel s₀ = .halts (.error e, s)) (hb : bad e) :
    ¬ TerminatesAfter F bad setup s₀ :=
  not_terminatesAfterFrom_of_check_bad h hb

/-- **A check from a start stack that finds a lasso refutes termination from it.** -/
theorem not_terminatesAfterFrom_of_check_lasso {o : Orc} {fuel lead n : Nat}
    (h : checkAfterFrom F setup o fuel st₀ s₀ = .lasso lead n) :
    ¬ TerminatesAfterFrom F bad setup st₀ s₀ := by
  unfold checkAfterFrom at h
  revert h
  cases hr : setup.run o s₀ with
  | div u => intro h; cases h
  | ret t p =>
    obtain ⟨_ | c, s'⟩ := p
    · intro h; cases h
    · intro h
      exact not_terminatesAfterFrom_of_diverges hr (TStep.check_lasso h)

/-- **A check after a setup that finds a lasso refutes termination after it.** -/
theorem not_terminatesAfter_of_check_lasso {o : Orc} {fuel lead n : Nat}
    (h : checkAfter F setup o fuel s₀ = .lasso lead n) : ¬ TerminatesAfter F bad setup s₀ :=
  not_terminatesAfterFrom_of_check_lasso h

/-- **Checks from a start stack that halt with no bad outcome at every oracle prove termination
from it.** A check at one oracle proves nothing for the others; a program that reads no oracle takes
the same steps at every one, so its check can be evaluated with the oracle left as a variable, when
its setup runs no loop and no call (`iter`, `callBig`), which the kernel cannot evaluate. -/
theorem TerminatesAfterFrom.of_check
    (h : ∀ o, ∃ fuel r, checkAfterFrom F setup o fuel st₀ s₀ = .halts r ∧ ¬ BadOutcome bad r) :
    TerminatesAfterFrom F bad setup st₀ s₀ := by
  intro o
  obtain ⟨fuel, r, hc, hr⟩ := h o
  unfold checkAfterFrom at hc
  rw [SemM.wp_eq]
  revert hc
  cases setup.run o s₀ with
  | div u => intro hc; cases hc
  | ret t p =>
    obtain ⟨_ | c, s⟩ := p
    · intro hc
      cases hc
      exact hr
    · intro hc
      exact TStep.terminates_of_check hc hr

/-- **Checks after a setup that halt with no bad outcome at every oracle prove termination after
it**, as `TerminatesAfterFrom.of_check` from a start stack. -/
theorem TerminatesAfter.of_check
    (h : ∀ o, ∃ fuel r, checkAfter F setup o fuel s₀ = .halts r ∧ ¬ BadOutcome bad r) :
    TerminatesAfter F bad setup s₀ :=
  TerminatesAfterFrom.of_check h

end TerminatesAfter

end FVM
