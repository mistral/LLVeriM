import LLVM2Lean.Tests.Bench.B1.Common
import LLVM2Lean.IR.Progress.Violation
import LLVM2Lean.IR.Progress.Rule2

/-!
# UB presence by the program logic

A proved bug of the kind *UB presence*, as a total-correctness triple whose normal
postcondition is `False` and whose outcome postcondition is "UB, with this reason" (`UBE`): every
run of the call, at every oracle, halts in that UB.

* `UBE why`: the outcome postcondition.
* `call_of_unrooted_body_E`: `BenchProofs.B1.call_of_unrooted_body` with any outcome
  postcondition (that one fixes `ET`), from `Module.call_of_body_unrooted`.
* `halts_ub_of_wp`, `hasUB_of_triple`, `not_safeCallAt_of_triple`: such a triple makes the machine
  run of the call halt in that UB at every oracle (`callBig_run_eq`, `TStep.halts_of_run`), so
  `HasUB` holds and `SafeCallAt` fails.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR

namespace CaseStudies.Kit.Eval

/-- The outcome postcondition of a proved bug: the run ends in UB with reason `why`, and does not
diverge. -/
abbrev UBE (why : String) : SemM.EPost Outcome St Event := ((fun e _ _ => e = .ub why), DivPost.total)

variable {w : Who}

/-- `call_of_unrooted_body` (`LLVM2Lean/Tests/Bench/B1/Common.lean`) with any outcome postcondition. -/
theorem call_of_unrooted_body_E {mdl : Module} {g : FnId} {fn : Func} {args : List Val}
    {tys : List Ty} (hg : mdl.funcs[g]? = some fn) (hok : entryOKr {} fn args {} = true)
    (hnr : rootsNeeded {} fn {} args = false)
    (hargs : ∀ mem, ArgsOKr mem (argPairs fn.paramAttrs args)) (s₀ : St)
    {Q : Ret → SemM.Assn St Event} {E : SemM.EPost Outcome St Event}
    (hbody : Triple (runBM (fnBody {} mdl (Module.call {} mdl) g fn) (0, args.toArray))
      (fun _ s _ => TopFrameEmpty s.mem ∧ InCall s₀ s ∧ InCallR g s₀ s) Q E) :
    Triple (Module.call {} mdl ⟨.fn g, args, tys, {}⟩)
      (fun _ s _ => s = s₀ ∧ g ∉ s.active) Q E :=
  ⟨fun o s h ⟨hs, hna⟩ =>
    (Module.call_of_body_unrooted (A := fun _ => True) (C := fun _ => True) (tys := tys)
      hg hok (by trivial) hnr (fun _ h => h) (fun mem _ => hargs mem) s₀
      (fun _ => ⟨fun o s h ⟨_, ht, hi, hir, _⟩ => hbody.le_wp o s h ⟨ht, hi, hir⟩⟩)).le_wp
      o s h ⟨hs, NorecOK.of_not_mem hna, trivial, trivial⟩⟩

/-- **A `wp` with normal postcondition `False` and outcome postcondition `UBE why`** makes the
machine run of the call halt in that UB. -/
theorem halts_ub_of_wp {cfg : SemCfg} {m : Module} {c : CallTarget} {s₀ : St} {o : Orc}
    {why : String} (h : wp (callBig (sem cfg m) c) (fun _ _ _ _ => False) (UBE why) o s₀ []) :
    ∃ t s, (SemM.machineStep (sem cfg m) o).Halts (.call c [], s₀) t (.error (.ub why), s) := by
  rw [SemM.wp_eq, ← Module.call, llvm_callBig_run_eq] at h
  revert h
  cases hrun : (SemM.machineStep (sem cfg m) o).run (.call c [], s₀) with
  | ret l p =>
    obtain ⟨r, s⟩ := p
    cases r with
    | ok a => intro h; simp at h
    | error e =>
      intro h
      have he : e = .ub why := by simpa using h
      subst he
      exact ⟨l, s, TStep.halts_of_run _ _ _ _ hrun⟩
  | div u => intro h; simp at h

/-- **A proved bug is `HasUB` at every oracle**, from every state the triple's precondition
admits. -/
theorem hasUB_of_triple {cfg : SemCfg} {m : Module} {c : CallTarget} {s₀ : St} {P : St → Prop}
    {why : String} (h : Triple (Module.call cfg m c) (fun _ s _ => s = s₀ ∧ P s)
      (fun _ _ _ _ => False) (UBE why)) (hP : P s₀) (rd : Excuse) (o : Orc) :
    HasUB cfg m o rd (.call c [], s₀) :=
  have ⟨t, s, hh⟩ := halts_ub_of_wp (h.le_wp o s₀ [] ⟨rfl, hP⟩)
  .inl ⟨t, why, s, hh⟩

/-- **A proved bug refutes the facade** from every state the triple's precondition admits. -/
theorem not_safeCallAt_of_triple {cfg : SemCfg} {m : Module} {c : CallTarget} {s₀ : St}
    {P : St → Prop} {why : String} (h : Triple (Module.call cfg m c) (fun _ s _ => s = s₀ ∧ P s)
      (fun _ _ _ _ => False) (UBE why)) (hP : P s₀) : ¬ SafeCallAt cfg m c s₀ :=
  fun hs => (hs Orc.zero).1 (hasUB_of_triple h hP .direct Orc.zero)

end CaseStudies.Kit.Eval
