import Equiv.Whole.RelocTestAA

/-!
# Rule 6 for `relocR` on heap_gap.ll

`heap_gap.ll`'s two `malloc(8)` heads are reached at Vellvm addresses `c` and `c + 8`, so exactly
one is relocated (`OtherIntrMallocAA.heap_gap_both_branches`: `RelocHead` / `PlainHead`).

* Instance: `heap_gap_relocR`: at the reached table `F`, `relocR` contains the relocated head's next
  id, not the plain head's, and `RelocTest heap_gapP F (relocR heap_gapP F)` holds
  (`relocTest_relocR` at `inF6_heap_gap`).
* Mutations: `mut_relocTest_empty`: `RelocTest` fails at `R := ∅` (a reached head is `8 mod 16`);
  `mut_relocTest_plain`: it fails at `R := (· = np8 z)`, the plain head's id (the relocated set
  must not contain it).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Equiv.Whole.RunHypF3 (VPos FTab nextAddr)
open Equiv.Whole.F6 (Reach6)
open Equiv.Whole.F6Mutations (mallocI8 nk8 np8)
open Equiv.Whole.F6Corpus (heap_gapP inF6_heap_gap)
open Equiv.Whole.OtherIntrMallocAA (RelocTest RelocHead PlainHead heap_gap_both_branches)

set_option autoImplicit false

namespace Equiv.Whole.RelocTestAA.Examples

/-- A `malloc(8)` head is a `headMalloc` head. -/
theorem headMalloc_mallocI8 {y : VPos} {i : raw_id} {mi : List (metadata dtyp)} {ci : code dtyp}
    (hyc : y.top.code = mallocI8 i mi :: ci) : (GlueF4.headMalloc y).isSome = true := by
  simp only [GlueF4.headMalloc, hyc]; rw [if_pos (by decide +kernel)]; rfl

/-- **Instance (rule 6).** On heap_gap.ll, at the reached table `F`: `relocR` holds at the relocated
head's next id and not at the plain head's, and `relocTest_relocR` applies. -/
theorem heap_gap_relocR : ∃ F y z, RelocHead heap_gapP F y ∧ PlainHead heap_gapP F z ∧
    relocR heap_gapP F (np8 y.st) ∧ ¬ relocR heap_gapP F (np8 z.st) ∧
    RelocTest heap_gapP F (relocR heap_gapP F) := by
  obtain ⟨F, y, z, hy, hz, -⟩ := heap_gap_both_branches
  have hT := relocTest_relocR inF6_heap_gap (F := F)
  obtain ⟨i, mi, ci, hyc⟩ := hy.2.1
  obtain ⟨j, mj, cj, hzc⟩ := hz.2.1
  have ey : nextAddr y.st.1 8 = (nk8 y.st).toInt := rfl
  have ez : nextAddr z.st.1 8 = (nk8 z.st).toInt := rfl
  refine ⟨F, y, z, hy, hz, ⟨y, hy.1, headMalloc_mallocI8 hyc, rfl, ?_⟩, fun h => ?_, hT⟩
  · rw [ey]; exact hy.2.2.1
  · have h8 := (hT z hz.1 (headMalloc_mallocI8 hzc)).1 h
    rw [ez] at h8
    have := hz.2.2.1
    omega

/-- **Mutation: `RelocTest` fails at `R := ∅`** on heap_gap.ll: the relocated head is reached and
its address is `8 mod 16`, so its id must be in `R`. -/
theorem mut_relocTest_empty : ∃ F, ¬ RelocTest heap_gapP F (fun _ => False) := by
  obtain ⟨F, y, -, hy, -, -⟩ := heap_gap_both_branches
  obtain ⟨i, mi, ci, hyc⟩ := hy.2.1
  refine ⟨F, fun hT => (hT y hy.1 (headMalloc_mallocI8 hyc)).2 ?_⟩
  show (nk8 y.st).toInt % 16 = 8
  exact hy.2.2.1

/-- **Mutation: `RelocTest` fails at the plain head's id** `R := (· = np8 z)` on heap_gap.ll: the
plain head is reached at a `0 mod 16` address, so its id must not be in `R`. -/
theorem mut_relocTest_plain : ∃ F z, PlainHead heap_gapP F z ∧
    ¬ RelocTest heap_gapP F (· = np8 z.st) := by
  obtain ⟨F, -, z, -, hz, -⟩ := heap_gap_both_branches
  obtain ⟨j, mj, cj, hzc⟩ := hz.2.1
  refine ⟨F, z, hz, fun hT => ?_⟩
  have h8 := (hT z hz.1 (headMalloc_mallocI8 hzc)).1 rfl
  have ez : nextAddr z.st.1 8 = (nk8 z.st).toInt := rfl
  rw [ez] at h8
  have := hz.2.2.1
  omega

end Equiv.Whole.RelocTestAA.Examples
