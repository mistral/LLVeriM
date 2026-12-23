import LLVM2Lean.IR.Progress.Violation

/-!
# UB presence from one `wp`

A proved bug of the kind *UB presence*, at **every** oracle, by the program logic rather than
by evaluation at one oracle (`Kit/Eval/Eval.lean`): a total-correctness `wp` of the call whose
return postcondition is `False` and whose outcome postcondition admits only `ub` makes the run halt
in UB (`HasUB`), so the safety facade `SafeCallAt` fails from that state.

* `NoRet`, `UBOnly`: the return postcondition `False`, and the outcome postcondition "the outcome is `ub`".
* `hasUB_of_wp`: such a `wp` at oracle `o` is `HasUB` at `o` (as `SemT.callBig_halts_of_wp_total`, with
  the return case refuted by the postcondition).
* `not_safeCallAt_of_wp`: one oracle where it holds refutes `SafeCallAt`.
-/

namespace CaseStudies.Kit.FloatConv

open Std.WP LLVM2Lean FVM LLVM2Lean.IR

/-- The return postcondition of a proved bug: no return. -/
abbrev NoRet [Who] : Ret → SemM.Assn St Event := fun _ _ _ _ => False

/-- The outcome postcondition of a proved bug: the run ends in `ub`. -/
def UBOnly : Outcome → St → List Event → Prop := fun e _ _ => ∃ why, e = .ub why

/-- Total correctness whose only outcome is `ub` (as `ET`, `IR/Spec/Call.lean`, with `UBOnly`). -/
abbrev EU : SemM.EPost Outcome St Event := (UBOnly, DivPost.total)

section
variable {w : Who} {cfg : SemCfg} {m : Module}

/-- **A `wp` that only UB satisfies is a run with UB**: total correctness with return
postcondition `False` and outcome postcondition `UBOnly` makes the run halt, in `ub`. -/
theorem hasUB_of_wp {c : CallTarget} {s₀ : St} {o : Orc} (rd : Excuse)
    (h : wp (callBig (sem cfg m) c) NoRet EU o s₀ []) :
    HasUB cfg m o rd (.call c [], s₀) := by
  rw [SemM.wp_eq, ← Module.call, llvm_callBig_run_eq] at h
  revert h
  cases hrun : (SemM.machineStep (sem cfg m) o).run (.call c [], s₀) with
  | ret l p =>
    obtain ⟨r, s⟩ := p
    intro h
    cases r with
    | ok v => simp at h
    | error e =>
      obtain ⟨why, rfl⟩ : ∃ why, e = .ub why := by simpa [UBOnly] using h
      exact .inl ⟨l, why, s, TStep.halts_of_run _ _ _ _ hrun⟩
  | div u => intro h; simp at h

/-- **The facade fails**: one oracle where only UB satisfies the `wp` refutes `SafeCallAt`. -/
theorem not_safeCallAt_of_wp {c : CallTarget} {s₀ : St} (o : Orc)
    (h : wp (callBig (sem cfg m) c) NoRet EU o s₀ []) :
    ¬ SafeCallAt cfg m c s₀ :=
  fun hs => (hs o).1 (hasUB_of_wp .direct h)

end

end CaseStudies.Kit.FloatConv
