import Equiv.Whole.GlueF6AA
import Equiv.Whole.F6NonMallocAA
import Equiv.Whole.F6FullAAExamples
import Equiv.Whole.GlueF6FullExamples

/-!
# Rule 6 for `GlueF6AA`

Rule 6 for the AA glue (`GlueF6AA`).

* **Instance, end to end** (`equiv_F6F_aa_ret1`): every premise of `GlueF6AA.equiv_F6F_aa_at` is
  discharged for `ret1.ll` (`define i32 @main() { ret i32 1 }`), against LLVM2Lean's `ret1.ll`, so
  `equiv_F6F_aa_stmt`'s conclusion holds there at `oracleOf6AA` with no open premise:
  * `RunHypF6AA`: `F6FullAAExamples.runHypF6AA_ret1`;
  * `hNB6`: `GlueF6Step.runHypF6_not_bad6` at `GlueF6FullRet1.runHypF6_ret1`;
  * the block lock at `Rq6AA`: `GlueF6Full.blockLockF6F_of_parts` with a `StepParts6F … Rq6AA` whose
    terminator field is `F6NonMallocAA.termStep6W_AA` and whose eight code and
    call fields are void: every reached position has empty code (`code_nil_r1`, from the template
    invariant `GlueF6FullRet1.reach_r1_tpl`), so no head instruction exists.

  The instance checks the seam (entry keys, `LibOk` at `oracleOf6AA`, `AddrAdmissibleAA`'s two
  arms, `OracleFrom6` at `Rq6AA`, `RunHypF6X`'s shape) on a real program, not only the composition.
* **Mutation, the `hNB6` seam** (`not_noBad6_heap_gap`): `equiv_F6F_aa_at`'s premise `hNB6`
  (`¬ Bad6` along the run) fails on `heap_gap.ll`, at a reached `malloc` head where `BadPlace` holds
  and `BadPlaceAA` does not (`AAStmtProvisional.heap_gap_badPlace_not_AA`). So `hNB6` at `Bad6`
  refuses exactly the relocated heads the AA route admits, and has to become `Bx := Bad6AA`.
  `heap_gap.ll` is itself outside `RunHypF6AA`, because it
  observes the relocated address (`F6FullAAExamples.not_noRelocObs_heap_gap`): an `InF6` program
  under `RunHypF6AA` with a reached relocated head is not built here (that needs `RunHypF6X` on a
  `malloc` program).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Equiv.Whole.GlueF6AAExamples

open Equiv.Whole.ExamplesRunF1 (ret1P ret1M)
open Equiv.Whole.F6 (Reach6)
open Equiv.Whole.F6OracleAA (Rq6AA oracleOf6AA)

set_option autoImplicit false

/-- **Every reached position of `ret1.ll` has empty code** (the template invariant). -/
theorem code_nil_r1 {F : Equiv.Whole.RunHypF3.FTab} {x : Equiv.Whole.RunHypF3.VPos}
    (h : Reach6 ret1P F x) : x.top.code = [] := by
  obtain ⟨-, -, b, hb, k, -, hc, -⟩ := Equiv.Whole.GlueF6FullRet1.reach_r1_tpl F x h
  have hb : b ∈ [Equiv.Whole.GlueF6FullRet1.r1B0] := hb
  rw [List.mem_singleton] at hb; subst hb
  rw [hc, Equiv.Whole.GlueF6FullRet1.r1_facts.2.1]; exact List.drop_nil

/-- **The full-F6 step parts of `ret1.ll` at `Rq6AA`**: the terminator by `termStep6W_AA`, every
other field void (no reached head instruction). -/
theorem stepParts6F_ret1_AA (ws : List Equiv.Corr.FnWit) (m : LLVM2Lean.IR.Module)
    (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower ret1P) m) :
    Equiv.Whole.GlueF6Full.StepParts6F ret1P ws m Rq6AA where
  op := fun _ _ _ _ => by
    intro _ _ _ _ _ _ _ _ _ _ _ hR _ _ _ hc; rw [code_nil_r1 hR] at hc; cases hc
  ptrOp := fun _ _ _ _ => by
    intro _ _ _ _ _ _ _ _ _ _ _ hR _ _ _ hc; rw [code_nil_r1 hR] at hc; cases hc
  alloca := fun _ _ _ _ => by
    intro _ _ _ _ _ _ _ _ _ _ _ hR _ _ _ hc; rw [code_nil_r1 hR] at hc; cases hc
  load := fun _ _ _ _ => by
    intro _ _ _ _ _ _ _ _ _ _ _ hR _ _ _ hc; rw [code_nil_r1 hR] at hc; cases hc
  store := fun _ _ _ _ => by
    intro _ _ _ _ _ _ _ _ _ _ _ hR _ _ _ hc; rw [code_nil_r1 hR] at hc; cases hc
  memIntr := fun _ _ _ _ => by
    intro _ _ _ _ _ _ _ _ _ _ _ hR _ _ _ hc; rw [code_nil_r1 hR] at hc; cases hc
  otherIntr := fun _ _ _ _ => by
    intro _ _ _ _ _ _ _ _ _ _ _ hR _ _ _ hc; rw [code_nil_r1 hR] at hc; cases hc
  callStep := fun _ _ _ _ => by
    intro _ _ _ _ _ _ _ _ _ _ _ hR _ _ _ _ _ _ _ _ _ hc; rw [code_nil_r1 hR] at hc; cases hc
  termStep := fun F genv o _ =>
    Equiv.Whole.F6NonMallocAA.termStep6W_AA ret1P ws m F genv o hC
      Equiv.Whole.GlueF6FullExamples.inF6_ret1

theorem argcFileOk_ret1 : Equiv.Whole.GlueF3.ArgcFileOk ret1M "ret1.ll" :=
  Equiv.Whole.GlueF3.argcFileOk_of_main0 (f := 0) (fn := ret1M.funcs[0]) _ (by decide +kernel)
    (by rfl) (by rfl)

/-- **Instance (rule 6), end to end**: `equiv_F6F_aa_stmt`'s conclusion on `ret1.ll` at
`oracleOf6AA`, through `GlueF6AA.equiv_F6F_aa_at` with every premise discharged. -/
theorem equiv_F6F_aa_ret1 (ι : Equiv.Bridge.PtrMap) :
    ∃ f args, Equiv.Whole.startL ret1M "ret1.ll" = some (f, args) ∧
      ∃ oV, Equiv.ObsV (Equiv.Whole.runV ret1P) oV ∧
        Equiv.Agree (Equiv.Whole.RetRel ι) oV
          (Equiv.ObsL (Equiv.Whole.runL ret1M f args (oracleOf6AA ret1P ret1M "ret1.ll"))) :=
  Equiv.Whole.GlueF6AA.equiv_F6F_aa_at ret1P
    (fun _ _ hx => Equiv.Whole.GlueF6Step.runHypF6_not_bad6
      Equiv.Whole.GlueF6FullRet1.runHypF6_ret1 hx)
    (fun ws m _ hcw => Equiv.Whole.GlueF6Full.blockLockF6F_of_parts ret1P ws m hcw
      (stepParts6F_ret1_AA ws m hcw))
    ι ret1M "ret1.ll" Equiv.Whole.GlueF6FullExamples.inF6_ret1 Equiv.Whole.ExamplesRunF1.corrP_ret1
    Equiv.Whole.ExamplesRunF1.fileOk_ret1 argcFileOk_ret1
    Equiv.Whole.F6FullAAExamples.runHypF6AA_ret1

/-- **Mutation (rule 6), the `hNB6` seam**: on `heap_gap.ll`, `equiv_F6F_aa_at`'s premise `hNB6`
fails at a reached `malloc` head that is `BadPlace` but not `BadPlaceAA`. -/
theorem not_noBad6_heap_gap :
    (∃ F x, Reach6 Equiv.Whole.F6Corpus.heap_gapP F x ∧
      Equiv.Whole.GlueF6Step.Bad6 (Equiv.Corr.lower Equiv.Whole.F6Corpus.heap_gapP) F x ∧
      ¬ Equiv.Whole.F6OracleAA.BadPlaceAA F x) ∧
    ¬ ∀ F x, Reach6 Equiv.Whole.F6Corpus.heap_gapP F x →
      ¬ Equiv.Whole.GlueF6Step.Bad6 (Equiv.Corr.lower Equiv.Whole.F6Corpus.heap_gapP) F x :=
  let ⟨F, x, hR, hBA, hB, _⟩ := Equiv.Whole.AAStmtProvisional.heap_gap_badPlace_not_AA
  ⟨⟨F, x, hR, .inr (.inl hB), hBA⟩, fun h => h F x hR (.inr (.inl hB))⟩

end Equiv.Whole.GlueF6AAExamples
