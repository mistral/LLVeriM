import LLVM2Lean.Tests.CaseStudies.F4.FactRec

/-!
# Red team, target 3: proved statements against their UB mutants

**`fact_stack`** (`LLVM2Lean/Tests/CaseStudies/F4/FactRec.lean`, card `fact_rec`): `fact(x)` is safe within any
budget `b` that holds the caller's usage plus `depth x` frames, under any cost model, from any state
whose memory is well formed and whose active functions exist. Its mutant `fact_rec_frame` keeps a
64-byte `alloca` live across the recursive call (insufficient stack is UB,
`LangRef c46feed:12322-12323`). The same statement for the mutant's `fact` (`f1` of `frameMod`) is
false: at IR costs a frame push charges nothing, so the hypothesis allows `b = 0` from the empty
state, whose memory is well formed (`Mem.Wf.empty`), where the first `alloca` overflows
(`fact_stack_fails_on_mutant`, from the case study's `frame_not_within`). The hypotheses are not too
strong: they hold at the mutant's failing instance. No strengthening that keeps the original's
witness (the empty state, `b = 0`, IR costs) can save the mutant.

**`at_safe`** (`LLVM2Lean/Tests/CaseStudies/F2/Matmul2d.lean`, card `matmul_2d`, `-O2nv`): the mutant
`matmul_2d_past` changes `main`'s call to `at(a, 1, 3)` and leaves `at` as it is (its text is the same
in both modules at `-O2nv`), so `at_safe`, stated for any module holding `matMod.f1`, holds of the
mutant's module too; what the mutant breaks is its index hypothesis at the call
(`past_call_indices`, proved in the case study). Saved by a hypothesis whose negation is proved; not
restated here.
-/

open LLVM2Lean FVM LLVM2Lean.IR BenchProofs.B1 CaseStudies.F4.FactRec

namespace CaseStudies.RedTeam.Mutants

section
variable {w : Who}

/-- **`fact_stack`'s statement, for the mutant's `fact`, is false.** -/
theorem fact_stack_fails_on_mutant :
    ¬ ∀ (cfg : SemCfg) (b : Nat) (x : BitVec 32) (tys : List Ty) (s₀ : St),
      s₀.mem.Wf → activeOK frameMod s₀ → s₀.mem.used + depth x * cfg.cost.push 1 ≤ b →
      SafeCallWithinAt cfg b frameMod ⟨.fn 1, [.int 32 (.val x)], tys, {}⟩ s₀ :=
  fun h => frame_not_within (T := {}) (.of_strip rfl (h {} 0 1#32 [] stEmpty Mem.Wf.empty
    (fun _ hg => by simp [stEmpty] at hg)
    (by simp [stEmpty, FrameCost.push, FrameCost.ir, Mem.empty])))

end

end CaseStudies.RedTeam.Mutants
