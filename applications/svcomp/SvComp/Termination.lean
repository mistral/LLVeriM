import SvComp.Adapter
import FVM.Core.Effects.Terminates
import LLVM2Lean.IR.Progress.CfgEq

/-!
# SV-COMP `termination`: every run of `main` ends, without a bad outcome

SV-COMP's `CHECK( init(main()), LTL(F end) )`. A proof of `Terminates` gives an expected-`true`
verdict; a refutation (`¬ Terminates`, below) gives an expected-`false` one. The claim is
**total correctness of `main` from the initial state, for every oracle**: the adapter's machine
reaches an end after finitely many steps, and that end is not bad for termination.

**Which ends count** (`Outcome.termBad`). A normal return of `main`, `exit` and `abort` (`trap`)
end the run. Undefined behaviour, an unsupported construct and an ill-formed step are bad, as for
every property (`Outcome.isBad`). **Out-of-memory is bad too, for this property only.** Every
allocation, an `alloca` included, ends the run in `oom` when no address below the target's bound
is free (`Mem.alloc_oom`), and the reference semantics has no stack budget (`semCfg`). So a
non-terminating recursion or a loop that allocates on each iteration runs out of addresses after
finitely many steps: counting `oom` as an allowed end would turn it into a terminating run.
`stackOverflow` is not raised without a budget (`unbounded_no_overflow`); it is bad here as well,
and so is a run cut by an environment assumption (`Outcome.cut`).
A proof therefore shows that the program's live blocks stay few enough to fit (`Mem.AliveWithin`,
`Mem.alloca_ok_of_aliveWithin`, `LLVM2Lean/IR/Memory/Room.lean`).

**No `mustprogress` assumption.** The adapter's semantics does not make a side-effect-free infinite
loop UB unless the module says so (a `mustprogress` or `willreturn` attribute); the admitted
SV-COMP inputs are compiled with `-fno-finite-loops`. A nonterminating loop is therefore a
divergence, never a bad end, and cannot satisfy `Terminates`.

`Terminates` is stated on the machine at every oracle, like `UnreachCall` and `ValidMemSafety`
(`SvComp/Adapter.lean`), with `TermInitialized` ruling out `termBad` outcomes (including `oom`,
`stackOverflow`, and `cut`) during initialisation as well as during `main`'s run; the big-step
bridge is `terminates_of_bigStep` (`SvComp/BigStepTotal.lean`).

The run mode of `svcomp-check` runs one oracle with fuel through FVM's `TStep.check` and reports
`terminated`, `bad-outcome`, `lasso` or `fuel-exhausted`. A bad outcome (during initialisation or
execution) or a lasso refutes the property (`Terminates.not_of_setup_bad`,
`Terminates.not_of_check_bad`, `Terminates.not_of_check_lasso`); exhausted fuel is inconclusive and
one terminated run proves nothing about other oracles.
-/

namespace SvComp
open LLVM2Lean FVM LLVM2Lean.IR

/-- **The ends that termination rules out**: the bad outcomes of every property, running out of
memory, and a run cut by an environment assumption (`Outcome.cut`), which is no run of the program
and so no evidence that it ends. -/
def Outcome.termBad (e : Outcome) : Bool :=
  e.isBad || match e with
    | .oom | .stackOverflow | .cut _ => true
    | _ => false

theorem Outcome.termBad_of_isBad {e : Outcome} (h : e.isBad = true) : Outcome.termBad e = true := by
  simp [Outcome.termBad, h]

/-- The termination configuration: no monitored call. -/
def termConfig : Config := { property := .termination, target := "" }

/-- Every setup returns or ends with an outcome that termination allows (`Outcome.termBad e = false`).
Unlike `Initialized` for safety properties, out-of-memory, stack overflow, and environment cuts
during initialisation are bad outcomes and cannot satisfy `Terminates` vacuously. -/
def TermInitialized (m : Module) (main : FnId) : Prop :=
  ∀ o, ∃ es r s, (setup m main).run o St.init = .ret es (r, s) ∧
    ∀ e, r = .error e → Outcome.termBad e = false

theorem TermInitialized.initialized {m : Module} {main : FnId} (h : TermInitialized m main) :
    Initialized m main := by
  intro o
  obtain ⟨es, r, s, hrun, herr⟩ := h o
  refine ⟨es, r, s, hrun, fun e he => ?_⟩
  have hb := herr e he
  simp only [Outcome.termBad, Bool.or_eq_false_iff] at hb
  exact hb.1

/-- **Termination**: admitted for termination, initialisation never ends in a `termBad` outcome at
any oracle (`TermInitialized`), and from every initialised state the run of `main` halts at an
allowed end, at every oracle. -/
def Terminates (m : Module) : Prop :=
  ∃ main, admitModule termConfig m = .ok main ∧ TermInitialized m main ∧
    ∀ o c s events, (setup m main).run o St.init = .ret events (.ok c, s) →
      (SemM.machineStep (sem termConfig m) o).Terminates
        (BadOutcome fun e => Outcome.termBad e = true) (.call c rootStack, s)

/-- **A terminating program has no bad prefix step**, initialisation and every step of `main`'s run
included. -/
theorem Terminates.goodStep {m : Module} (h : Terminates m) :
    ∃ main, admitModule termConfig m = .ok main ∧
      ∀ o c s events, (setup m main).run o St.init = .ret events (.ok c, s) →
        ∀ t x, TStep.Star (SemM.machineStep (sem termConfig m) o) (.call c rootStack, s) t x →
          GoodStep termConfig m o x := by
  obtain ⟨main, ha, -, hrun⟩ := h
  refine ⟨main, ha, fun o c s events hs t x hp => ?_⟩
  obtain ⟨u, y, hh, hnb⟩ := (hrun o c s events hs).of_star hp
  cases hm : machine termConfig m o x with
  | div _ =>
    have hiter := iter_of_halts_toTStep (machineStep_eq termConfig m o ▸ hh)
    rw [iter_unfold, hm] at hiter
    cases hiter
  | ret es r =>
    refine ⟨es, r, hm, fun e s' he => ?_⟩
    subst he
    have hyeq : y = (.error e, s') := TStep.Halts.eq_of_step hh (machineStep_of_machine hm)
    subst hyeq
    cases hb : Outcome.termBad e with
    | true => exact absurd hb hnb
    | false =>
      simp only [Outcome.termBad, Bool.or_eq_false_iff] at hb
      exact hb.1

/-- **A `termBad` outcome during initialisation at one oracle refutes termination.** -/
theorem Terminates.not_of_setup_bad {m : Module} {main : FnId} {o : Orc} {events : List Event}
    {e : Outcome} {s : St}
    (ha : admitModule termConfig m = .ok main)
    (hs : (setup m main).run o St.init = .ret events (.error e, s))
    (hbad : Outcome.termBad e = true) : ¬ Terminates m := by
  rintro ⟨main', ha', hinit, -⟩
  have hmain : main = main' := by rw [ha] at ha'; exact Except.ok.inj ha'
  subst main'
  obtain ⟨es, r, s', hrun, herr⟩ := hinit o
  rw [hs] at hrun
  cases hrun
  have := herr e rfl
  rw [hbad] at this
  cases this

/-- **A bad outcome found by `TStep.check` at one oracle refutes termination.** -/
theorem Terminates.not_of_check_bad {m : Module} {main : FnId} {o : Orc} {c : CallTarget}
    {s : St} {events : List Event} {fuel : Nat} {e : Outcome} {s' : St}
    (ha : admitModule termConfig m = .ok main)
    (hs : (setup m main).run o St.init = .ret events (.ok c, s))
    (hchk : (SemM.machineStep (sem termConfig m) o).check fuel (.call c rootStack, s) =
      .halts (.error e, s'))
    (hbad : Outcome.termBad e = true) : ¬ Terminates m := by
  rintro ⟨main', ha', -, hrun⟩
  have hmain : main = main' := by rw [ha] at ha'; exact Except.ok.inj ha'
  subst main'
  exact TStep.not_terminates_of_check_bad (bad := BadOutcome fun e => Outcome.termBad e = true)
    hchk hbad (hrun o c s events hs)

/-- **A lasso found by `TStep.check` at one oracle refutes termination.** -/
theorem Terminates.not_of_check_lasso {m : Module} {main : FnId} {o : Orc} {c : CallTarget}
    {s : St} {events : List Event} {fuel lead n : Nat}
    (ha : admitModule termConfig m = .ok main)
    (hs : (setup m main).run o St.init = .ret events (.ok c, s))
    (hchk : (SemM.machineStep (sem termConfig m) o).check fuel (.call c rootStack, s) =
      .lasso lead n) : ¬ Terminates m := by
  rintro ⟨main', ha', -, hrun⟩
  have hmain : main = main' := by rw [ha] at ha'; exact Except.ok.inj ha'
  subst main'
  exact TStep.not_terminates_of_check_lasso hchk (hrun o c s events hs)

end SvComp
