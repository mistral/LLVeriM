import FVM.Core.Effects.Exec

/-!
# Runs of a frame semantics, evaluated in the kernel: what a finished run proves

What a prover gets, for any frame semantics `F : FrameSem (SemM ε σ E) C Fr R` whose primitives
never diverge at any oracle (`F.PrimsNoDivAll`, the half of rule 2 that adequacy uses): claims
about one run of a call at one oracle, which the kernel proves by running the
fuelled driver, carried to the machine's step sequence. The driver (`Exec.loop` over the machine's
configuration step) is closed and computable; a test of how it ended is a `Bool` the kernel
computes (`by decide +kernel`).

* `driveCall F c s o fuel`: the machine from the call `c` above an empty stack in state `s`, at
  oracle `o`, at most `fuel` steps, the configuration the safety facade judges.
* Tests of a finished run: `endP` (an end that a `Bool` test accepts), `retP` (a result),
  `errP` (an outcome).
* Adequacy: a run that finished is a halting run of the step sequence with that end
  (`halts_of_endP`, `returns_of_retP`, `fails_of_errP`); a run out of fuel is a finite run of it to
  where it stopped (`star_of_outOfFuel`), from which a progress detector can start.

An instance keeps what reads its own types (LLVM: `LLVM2Lean/Kit/Eval/Run.lean`, its start state, the UB
reason of an outcome, its progress verdict) and the one-line forms at its semantics.
-/

namespace ProofKit.Eval

open FVM

/-! ## The driver -/

section
variable {ε σ E C Fr R : Type}

/-- **The driver**: the machine of `F` from the call `c` above an empty stack in state `s`, at
oracle `o`, at most `fuel` steps (`Exec.loop` over `SemM.cstep (mstep F) o`). -/
def driveCall (F : FrameSem (SemM ε σ E) C Fr R) (c : C) (s : σ) (o : Orc) (fuel : Nat) :
    Exec.Halt E (MState C Fr R × σ) (Except ε R × σ) × Unit :=
  Exec.loop (SemM.cstep (mstep F) o) id (fun _ _ _ => ()) fuel #[] () (.call c [], s)

end

/-! ## Tests of a finished run -/

section
variable {E X Y O : Type}

/-- **Whether a run finished with an end that `p` accepts.** -/
def endP (p : Y → Bool) : Exec.Halt E X Y × O → Bool
  | (.done _ y, _) => p y
  | _ => false

variable {ε σ R : Type}

/-- **Whether a run finished with a result that `p` accepts.** -/
def retP (p : R → Bool) : Exec.Halt E X (Except ε R × σ) × O → Bool :=
  endP fun
    | (.ok r, _) => p r
    | _ => false

/-- **Whether a run finished with an outcome that `p` accepts.** -/
def errP (p : ε → Bool) : Exec.Halt E X (Except ε R × σ) × O → Bool :=
  endP fun
    | (.error e, _) => p e
    | _ => false

end

/-! ## Adequacy -/

section
variable {ε σ E C Fr R : Type} {F : FrameSem (SemM ε σ E) C Fr R} {c : C} {s : σ} {o : Orc}
  {fuel : Nat}

/-- **A finished run of `driveCall` is a halting run of the step sequence** with that end, when
`F`'s primitives never diverge (`F.PrimsNoDivAll`; `Exec.loop_done`, `SemM.runM_run_eq`,
`SemM.run_iter`, `TStep.halts_of_run`). -/
theorem halts_of_done (hF : F.PrimsNoDivAll) {out : Array E} {y : Except ε R × σ} {o' : Unit}
    (h : driveCall F c s o fuel = (.done out y, o')) :
    ∃ t, (SemM.machineStep F o).Halts (.call c [], s) t y := by
  obtain ⟨t, -, hi⟩ := Exec.loop_done _ _ _ _ _ _ _ _ _ _ h
  refine ⟨t, TStep.halts_of_run _ _ _ _ ?_⟩
  have hrun : (runM F (.call c [])).run o s = (SemM.machineStep F o).run (.call c [], s) := by
    rw [SemM.machineStep_at, SemM.run_eq_semB, runM_run_reader]
    exact SemT.runM_run_eq (hF.at o) _ s
  rw [← hrun, runM, SemM.run_iter]; exact hi

/-- **A run of `driveCall` that finished with an end `p` accepts is a halting run** with that
end. -/
theorem halts_of_endP (hF : F.PrimsNoDivAll) {p : Except ε R × σ → Bool}
    (h : endP p (driveCall F c s o fuel) = true) :
    ∃ t y, p y = true ∧ (SemM.machineStep F o).Halts (.call c [], s) t y := by
  unfold endP at h
  split at h
  · rename_i out y o' hx
    obtain ⟨t, ht⟩ := halts_of_done hF hx
    exact ⟨t, y, h, ht⟩
  · cases h

/-- **A run of `driveCall` that returned a result `p` accepts is a halting run with that
result.** -/
theorem returns_of_retP (hF : F.PrimsNoDivAll) {p : R → Bool}
    (h : retP p (driveCall F c s o fuel) = true) :
    ∃ t r s', p r = true ∧ (SemM.machineStep F o).Halts (.call c [], s) t (.ok r, s') := by
  obtain ⟨t, ⟨r, s'⟩, hy, hh⟩ := halts_of_endP hF h
  cases r with
  | error e => simp at hy
  | ok r => exact ⟨t, r, s', hy, hh⟩

/-- **A run of `driveCall` that ended in an outcome `p` accepts is a halting run with that
outcome.** -/
theorem fails_of_errP (hF : F.PrimsNoDivAll) {p : ε → Bool}
    (h : errP p (driveCall F c s o fuel) = true) :
    ∃ t e s', p e = true ∧ (SemM.machineStep F o).Halts (.call c [], s) t (.error e, s') := by
  obtain ⟨t, ⟨r, s'⟩, hy, hh⟩ := halts_of_endP hF h
  cases r with
  | error e => exact ⟨t, e, s', hy, hh⟩
  | ok r => simp at hy

/-- **A run of `driveCall` out of fuel is a finite run of the step sequence** to the
configuration where it stopped (`Exec.loop_outOfFuel`), from which a progress detector can
start. -/
theorem star_of_outOfFuel {evs : Array E} {x : MState C Fr R × σ} {o' : Unit}
    (h : driveCall F c s o fuel = (.outOfFuel evs x, o')) :
    ∃ t, (SemM.machineStep F o).Star (.call c [], s) t x := by
  obtain ⟨t, -, hstar⟩ := Exec.loop_outOfFuel _ _ _ _ _ _ _ _ _ _ h
  rw [SemM.cstep_mstep_at] at hstar; exact ⟨t, hstar⟩

end

end ProofKit.Eval
