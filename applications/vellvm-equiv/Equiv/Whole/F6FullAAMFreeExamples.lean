import Equiv.Whole.F6FullAAMFree
import Equiv.Whole.F6FullAAMExamples

/-!
# rule 6 for `F6FullAAMFree`

`alloca8_mis16.ll` (`%b = alloca i64, align 8` at a base `8 mod 16`, then `ptrtoint ptr %b`) is the
program where `MallocAid` and `RelocAid` differ. `%b` is a `RelocAid` whose address is read, so
`NoRelocObs` fails (`F6FullAAMExamples.not_noRelocObs_alloca8_mis16`). No `malloc` head is reached, so
`MallocMade` is empty and `NoRelocObsM` holds (`noRelocObsM_alloca8_mis16`).

* **Instance (`M ≠ RA`)**: `freeZeroOk_RM_a8`. On `alloca8_mis16.ll` at the table `F0 a8P` and
  set `relocR a8P (F0 a8P)`, `freeZeroOk_RM` gives `FreeZeroOk`'s `R` half from `NoRelocObsM`, the
  link `freeLinkHead_relocR_F0 inF6_a8` and `relocR_mallocMade`. The `NoRelocObs` form
  (`ReadersAALift.freeZeroOk_AA`) cannot be applied here, because its premise fails
  (`not_noRelocObs_a8`). `freeZeroOk_AAM_F0_a8` is the full exemption `ArgvAid ∨ relocR` from
  `ArgvSealedOpd a8P (F0 a8P)`, which stays a premise.
  No `malloc` is reached, so `relocR a8P (F0 a8P)` is empty and `FreeZeroOk`'s `R` half holds there
  with nothing to check: the instance shows the premises are met where `NoRelocObs` fails, not that a
  relocated block is freed.
* **Mutation (`hR`)**: `a8_relocAid_not_mallocMade`. At a reached position of `alloca8_mis16.ll`,
  some id is `RelocAid` but not `MallocMade`. `mut_hR_a8`: there `NoRelocObsM` holds, and the
  position is still the sink at `RelocAid x`. So `NoRelocObsM` excludes no sink outside `MallocAid`,
  and `hR : R ⊆ MallocMade` is what lets the adapter use it.
* **Mutation (`NoRelocObsM`)**: `not_noRelocObsM_heap_gap_free`. On `heap_gap.ll` the relocated
  `malloc` block's address is read, so `NoRelocObsM` fails and the adapter does not apply. The premise
  is not trivially true.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open Equiv.Whole.RunHypF3 (VPos FTab)
open Equiv.Whole.F6 (Reach6)
open Equiv.Whole.F6FullAA (RelocAid BadAddrObsAA NoRelocObs)
open Equiv.Whole.RelocTestAA (relocR F0)
open Equiv.Whole.F6FullAAMExamples (a8P inF6_a8 noRelocObsM_alloca8_mis16 not_noRelocObs_alloca8_mis16
  alloca8_mis16_reach_relocObs headMalloc_a8 not_badAddrObs_empty)

set_option autoImplicit false

namespace Equiv.Whole.F6FullAAM.FreeExamples

/-- **Instance (`M ≠ RA`)**: `FreeZeroOk`'s `R` half on `alloca8_mis16.ll` at the glue's
`R := relocR a8P (F0 a8P)`, from `NoRelocObsM` (which holds there) and the proved link. -/
theorem freeZeroOk_RM_a8 (Bx : VPos → Prop) :
    FreeSiteF6.FreeZeroOk a8P (F0 a8P) (relocR a8P (F0 a8P)) Bx :=
  freeZeroOk_RM noRelocObsM_alloca8_mis16 (freeLinkHead_relocR_F0 inF6_a8) (fun _ => relocR_mallocMade)

/-- **Instance (full exemption)**: `freeZeroOk_AAM_F0` on `alloca8_mis16.ll`, with `ArgvSealedOpd` as
the only premise. -/
theorem freeZeroOk_AAM_F0_a8 (hAS : PtrOpStepF6.ArgvSealedOpd a8P (F0 a8P)) (Bx : VPos → Prop) :
    FreeSiteF6.FreeZeroOk a8P (F0 a8P) (fun a => RelF6.ArgvAid a ∨ relocR a8P (F0 a8P) a) Bx :=
  freeZeroOk_AAM_F0 inF6_a8 hAS noRelocObsM_alloca8_mis16

/-- The `NoRelocObs` form's premise fails on `alloca8_mis16.ll`, so `freeZeroOk_AA` does not apply. -/
theorem not_noRelocObs_a8 : ¬ NoRelocObs a8P :=
  not_noRelocObs_alloca8_mis16

/-- **Mutation (`hR`)**: on `alloca8_mis16.ll` a reached position has an id that is `RelocAid` there
and not `MallocMade` (`%b`). -/
theorem a8_relocAid_not_mallocMade : ∃ (F : FTab) (x : VPos) (aid : N),
    Reach6 a8P F x ∧ RelocAid x aid ∧ ¬ MallocMade a8P F aid := by
  obtain ⟨F, x, hR, hB⟩ := alloca8_mis16_reach_relocObs
  have : ∃ aid, RelocAid x aid :=
    Classical.byContradiction fun hn => not_badAddrObs_empty (fun aid h => hn ⟨aid, h⟩) hB
  obtain ⟨aid, ha⟩ := this
  refine ⟨F, x, aid, hR, ha, fun ⟨y, hy, hm, _⟩ => ?_⟩
  rw [headMalloc_a8 F y hy] at hm
  cases hm

/-- **Mutation (`hR`), the sink**: on `alloca8_mis16.ll` `NoRelocObsM` holds, and a reached position is
the sink at `RelocAid x`. So `NoRelocObsM` does not exclude the sink at a set beyond `MallocAid`, and
the adapter's `R ⊆ MallocMade` premise is what lets it read `NoRelocObsM`. -/
theorem mut_hR_a8 : NoRelocObsM a8P ∧
    ∃ (F : FTab) (x : VPos), Reach6 a8P F x ∧ BadAddrObsAA (RelocAid x) F x :=
  ⟨noRelocObsM_alloca8_mis16, alloca8_mis16_reach_relocObs⟩

/-- **Mutation (`NoRelocObsM`)**: on `heap_gap.ll` the premise fails. -/
theorem not_noRelocObsM_heap_gap_free : ¬ NoRelocObsM Equiv.Whole.F6Corpus.heap_gapP :=
  F6FullAAMExamples.not_noRelocObsM_heap_gap

end Equiv.Whole.F6FullAAM.FreeExamples
