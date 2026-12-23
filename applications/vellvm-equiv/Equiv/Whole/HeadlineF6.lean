import Equiv.Whole.EntryF6
import Equiv.Whole.EntryF6Examples
import Equiv.Whole.GlueF6OracleParts

/-! # The F6a headline statement, `equiv_F6a_noPtrGlob_stmt`

The statement of the F6a headline at the scope premise `NoPtrGlob6`. It is `F6.equiv_F6a_stmt`
(F6.lean) with the one extra premise `EntryF6.NoPtrGlob6 p = true` (no global of `p` has a pointer
leaf). This is the type of `p4_example`.

The premise order is that of `GlueF6OracleParts.equiv_F6a_noPtrGlob_of_stepPartsS`: `NoPtrGlob6`
first, then `equiv_F6a_stmt`'s premises in `equiv_F6a_stmt`'s order. Neither has a
`scalarParamsD6` premise.

**Scope cost.** `NoPtrGlob6` held on every `InF6` program of the corpus tap (and so on every F6a
program there). It fails on the probes `entry_f4_ptrinit` and `global_ptr_init` (EntryF6.lean's
`NoPtrGlob6` docstring). The general-F6a
form, with no `NoPtrGlob6`, is `equiv_F6a_of_general'`.

**Proof.** This file has the statement and two links only. The headline theorem is
`GlueF6OracleParts.equiv_F6a_noPtrGlob_of_stepPartsS`, applied to
`fun _ _ _ => StepPartsF6.stepParts6_of_F6a`.
- `of_equiv_F6a`: `equiv_F6a_stmt` implies it (the premise only narrows the scope).
- `of_stepPartsS`: `equiv_F6a_noPtrGlob_of_stepPartsS` concludes it for any `hS`. This checks that the
  statement is the assembly's conclusion exactly (definitional unfolding, no rewriting).

**Rule 6** (`HeadlineF6Examples` below, same file).
- Instance: `entry_f4_align.ll` (`PA`, `@g = global i32 7`) meets `NoPtrGlob6` together with
  `InF6a`, `CorrP PA mA`, `FileOk` and `ArgcFileOk` (all by kernel evaluation).
  `RunHypF6` is a run-level clause; as for `equiv_F6a_stmt`, it is not proved here for a concrete
  program (F6Examples, F6Cover's rule-6 notes).
- Mutation: `entry_f4_ptrinit.ll` (`PB`, `@p = global ptr @g`) meets the same four premises, but
  `NoPtrGlob6 PB = false`. So the premise excludes a program that `equiv_F6a_stmt`'s decidable
  premises admit, and it is not implied by them. -/

namespace Equiv.Whole.HeadlineF6

open Equiv Equiv.Corr Equiv.Whole Equiv.Bridge

/-- **The P4 headline statement**: `equiv_F6a_stmt` at `NoPtrGlob6` programs. -/
def equiv_F6a_noPtrGlob_stmt : Prop :=
  ∀ (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String),
    EntryF6.NoPtrGlob6 p = true → F6.InF6a p → CorrP p m →
    FileOk file → GlueF3.ArgcFileOk m file → F6.RunHypF6 p →
    ∃ f args, startL m file = some (f, args) ∧
      ∃ oV, ObsV (runV p) oV ∧ Agree (RetRel ι) oV (ObsL (runL m f args (F6.oracleOf6 p m file)))

/-- The general F6a statement gives the scoped one. -/
theorem of_equiv_F6a (h : F6.equiv_F6a_stmt) : equiv_F6a_noPtrGlob_stmt :=
  fun ι p m file _ => h ι p m file

/-- **The assembly concludes exactly this statement**, for any step parts `hS`. -/
theorem of_stepPartsS
    (hS : ∀ p ws m, F6.InF6a p → CorrP p m → CorrWith ws (lower p) m → F6.RunHypF6 p →
      ArgvSealedF6.EntrySealedP p → GlueF6.StepParts6 p ws m) :
    equiv_F6a_noPtrGlob_stmt :=
  GlueF6OracleParts.equiv_F6a_noPtrGlob_of_stepPartsS hS

end Equiv.Whole.HeadlineF6

namespace Equiv.Whole.HeadlineF6Examples

open Equiv Equiv.Corr Equiv.Whole Equiv.Whole.EntryF6Examples Equiv.Ops.MemInvInitF4ModExamples

/-! ## Rule 6: instance `PA` (entry_f4_align.ll), mutation `PB` (entry_f4_ptrinit.ll) -/

theorem inF6a_PA : F6.InF6a PA := ⟨inF6_PA, by decide +kernel⟩
theorem fileOk_PA : FileOk "entry_f4_align.ll" := by unfold FileOk; decide +kernel
theorem argc_PA : GlueF3.ArgcFileOk mA "entry_f4_align.ll" :=
  GlueF3.argcFileOk_of_main0 (f := 0) (fn := mA.funcs[0]) _ (by decide +kernel) (by rfl) (by rfl)

/-- **Instance**: `PA` meets the scope premise and every decidable premise of the headline. -/
theorem instance_PA : EntryF6.NoPtrGlob6 PA = true ∧ F6.InF6a PA ∧
    CorrP PA mA ∧ FileOk "entry_f4_align.ll" ∧ GlueF3.ArgcFileOk mA "entry_f4_align.ll" :=
  ⟨noPtrGlob6_PA, inF6a_PA, corrP_PA, fileOk_PA, argc_PA⟩

theorem inF6a_PB : F6.InF6a PB := ⟨inF6_PB, by decide +kernel⟩
theorem fileOk_PB : FileOk "entry_f4_ptrinit.ll" := by unfold FileOk; decide +kernel
theorem argc_PB : GlueF3.ArgcFileOk mB "entry_f4_ptrinit.ll" :=
  GlueF3.argcFileOk_of_main0 (f := 0) (fn := mB.funcs[0]) _ (by decide +kernel) (by rfl) (by rfl)

/-- **Mutation**: `PB` meets every decidable premise of `equiv_F6a_stmt`, and the scope premise
fails on it. So `NoPtrGlob6` is not implied by the other premises. -/
theorem mutation_PB : F6.InF6a PB ∧ CorrP PB mB ∧
    FileOk "entry_f4_ptrinit.ll" ∧ GlueF3.ArgcFileOk mB "entry_f4_ptrinit.ll" ∧
    EntryF6.NoPtrGlob6 PB = false :=
  ⟨inF6a_PB, corrP_PB, fileOk_PB, argc_PB, not_noPtrGlob6_PB⟩

end Equiv.Whole.HeadlineF6Examples
