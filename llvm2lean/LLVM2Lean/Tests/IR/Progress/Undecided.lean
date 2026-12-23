import LLVM2Lean.Tests.IR.Progress.Chain

/-!
# The chain the `mustprogress` carve-out's text does not decide, decided by LLVM

(docs: readings of LangRef, "The two readings of the mustprogress carve-out"; readings of LangRef,
"willreturn inferred past the carve-out")

The chain `mp → mp → non-mp spin` of `LLVM2Lean/Tests/IR/Progress/Chain.lean`: `f` (`mustprogress`) calls
`g` (`mustprogress`), which calls `h`, which spins and is not `mustprogress`. LangRef's carve-out
("If a `mustprogress` function calls a function not marked `mustprogress`, and that function never
returns, the program is well-defined", `LangRef c46feed:2969-2972`) excuses `g`; whether it excuses
`f`, whose direct callee is `g`, the text does not say. The literal reading blames `f`; under the
transitive one the run has no UB at all: it never halts, and no activation owes `willreturn`. So
the readings disagree on it. LLVM 23.1.6 decides it: FunctionAttrs marks `f` `willreturn`, being
`mustprogress` and only reading memory, and `-O2` deletes the call
(`corpus/llvm-readings/c04a-mp-transitive-noinline.ll`). The semantics follows it (`MPInfViol`,
docs: readings of LangRef, "willreturn inferred past the carve-out"): the run has UB under both
readings (`chain_ub`), so it is no longer `MPUndecided` (`chain_not_undecided`), and no `SafeCallAt`
claim covers it (`chain_not_safe`). A chain whose `f` LLVM does not infer `willreturn` for stays a
run the readings leave undecided (`noMPInfViol_of_not_inferred`; the inference's cases in
`LLVM2Lean/Tests/IR/Progress/WillReturnInfer.lean`).
-/

namespace LLVM2Lean.Tests.IR.Progress.Undecided

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Tests.IR.Progress LLVM2Lean.Tests.IR.Progress.Chain

/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-- **The chain never halts**: every reachable configuration steps to another one. -/
theorem chain_no_halt (o : Orc) {x : MCfg} {t : List Event} {r : MEnd}
    (h : (stepOf chain o).Halts x t r) (hx : Reach x) : False := by
  induction h with
  | ret s es r hst =>
    obtain ⟨sh, σ⟩ := s
    obtain ⟨hsh, ha⟩ := hx
    simp only at hsh ha
    rcases hsh with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨σ', h', -⟩ := step0 o σ ha; rw [h'] at hst; cases hst
    · rw [step1] at hst; cases hst
    · obtain ⟨σ', h', -⟩ := step2 o σ ha; rw [h'] at hst; cases hst
    · rw [step3] at hst; cases hst
    · obtain ⟨σ', h', -⟩ := step4 o σ ha; rw [h'] at hst; cases hst
    · rw [step5] at hst; cases hst
    · rw [step6] at hst; cases hst
  | next s s' es t r hst _ ih => exact ih (reach (TStep.Star.single hst) hx)

/-- **No activation of the chain owes `willreturn`**. -/
theorem chain_wr {s : MState CallTarget CallFrame Ret} (σ : St) (hs : Shape s) {k : Nat}
    (hk : k ≤ s.depth) : wrAt chain k (s, σ) = false := by
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hk <;>
    obtain _ | _ | _ | _ | k := k <;> first | omega | rfl | decide

/-- **LLVM marks `f` `willreturn`** (`Module.wrInferred`): it is `mustprogress` and only reads
memory, as `g` and `h` do. -/
theorem chain_inferred : chain.wrInferred 0 = true := by decide

/-- **The literal reading's violation of `f`, which LLVM marks `willreturn`** (`MPInfViol`): `f`'s
activation at depth 1, quiet forever, not excused by its direct callee `g`. -/
theorem chain_inf (o : Orc) (σ : St) (hσ : σ.active = []) : MPInfViol {} chain o (C0, σ) := by
  obtain ⟨σ₁, h₀, ha⟩ := step0 o σ hσ
  have hr₁ : Reach (C1, σ₁) := ⟨.inr (.inl rfl), ha⟩
  exact ⟨1, [], (C1, σ₁), TStep.Star.single h₀, Nat.le_refl _, ⟨rfl, chain_inferred⟩,
    quietAbove_of_noProg rfl (f_silent o σ₁ ha), f_not_blocked_literal o hr₁⟩

/-- **The chain has UB under both readings** (`HasUB` at `.transitive`), though the transitive
reading finds no `mustprogress` violation of its own (`chain_ok_trans`). -/
theorem chain_ub (o : Orc) (σ : St) (hσ : σ.active = []) :
    HasUB {} chain o .transitive (C0, σ) :=
  .inr (.inr (.inr (.inr (chain_inf o σ hσ))))

/-- **So it is no longer a run the readings leave undecided.** -/
theorem chain_not_undecided (o : Orc) (σ : St) (hσ : σ.active = []) :
    ¬ MPUndecided {} chain o (C0, σ) :=
  fun h => h.2 (chain_ub o σ hσ)

/-- **Without the inference, the readings disagree on it**: UB under the literal reading, and under
the transitive one no immediate UB, no `mustprogress` violation of its own and no `willreturn`
violation; LLVM's inference (`MPInfViol`) is the only UB the transitive reading finds. -/
theorem chain_only_inf (o : Orc) (σ : St) (hσ : σ.active = []) :
    HasUB {} chain o .direct (C0, σ) ∧
      ¬ ((∃ t why s, (stepOf chain o).Halts (C0, σ) t (.error (.ub why), s)) ∨
        MPViol {} chain o .transitive (C0, σ) ∨ LoopMPViol {} chain o .transitive (C0, σ) ∨
        WillRetViol {} chain o (C0, σ)) := by
  have h0 : Reach (C0, σ) := ⟨.inl rfl, hσ⟩
  refine ⟨.inr (.inl (chain_blame_literal o σ hσ).1), ?_⟩
  rintro (⟨t, why, s, hh⟩ | h | h | h)
  · exact chain_no_halt o hh h0
  · exact chain_ok_trans o σ hσ h
  · exact noLoopMPViol_of_noLoops (by decide) h
  · exact noWillRetViol_of_not_wr (fun _ x _ hs hk => chain_wr x.2 (reach hs h0).1 hk) h

/-- **No claim covers it**: the call of `f` is not `SafeCallAt`, since the run has UB
(`safeCallAt_iff_exact`). -/
theorem chain_not_safe (o : Orc) (σ : St) (hσ : σ.active = []) :
    ¬ SafeCallAt {} chain (callOf 0) σ :=
  fun h => (safeCallAt_iff_exact.mp h o).1 (chain_ub o σ hσ)

end LLVM2Lean.Tests.IR.Progress.Undecided
