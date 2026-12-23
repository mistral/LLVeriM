import Equiv.Whole.F6OracleAAMallocExamples
import Equiv.Whole.PlaceInvRelocExamples

/-!
# `band_of_relocOk` and `PlaceInvR` at heap_gap's relocated `malloc`

`PlaceInvRelocExamples` reaches its
relocated state with `hnewR` taken from the instance's own band, not from `band_of_relocOk`. Here
`band_of_relocOk` runs on a `RelocOk` that is not made up: the one `mallocOk_AA_malloc8` gives at
the reached relocated `malloc(8)` head of `heap_gap.ll` (`heap_gap_hok_reloc`).

* `heap_gap_band`: at that head, a block of LLVM2Lean's at the relocated answer
  `c.toNat + relocK` with the head's 8 bytes is in the relocated band (`band_of_relocOk`).
* `heap_gap_placeInvR`: `PlaceInvR` after the relocated `malloc`, reached through
  `PlaceInvR.extend` from the empty state, with `hnewR` discharged by `band_of_relocOk` at that
  `RelocOk`. Only that `RelocOk` (and so the band) comes from the reached run. The `PlaceInvR`
  state is illustrative: the id `3`, the map `μ0.extend 3 1 c 8` and `R := (· = 3)` are chosen, not
  heap_gap's actual next provenance or `MemF6` state. The LLVM2Lean memory holds just the
  relocated block (`relocMem c`); heap_gap's other `malloc` block is not modelled.
* **Mutation**: the same block placed at Vellvm's own address `c` (no relocation) is not in the band
  (`band_fails_unrelocated`), so the `hnewR` premise is not vacuous at that head.
-/

namespace Equiv.Whole.F6OracleAAMalloc.PlaceInvExamples

open Equiv.Bridge (MemMap)
open Equiv.Ops.MemF3Examples (mem1 blk)
open Equiv.Whole.RelF6.Reloc
open Equiv.Whole.RelF6.PlaceInvRelocExamples (μ0 placeInvR_empty not_argv3)
open Equiv.Whole.F6OracleAAMalloc.Examples (heap_gap_hok_reloc)
open Equiv.Whole.F6Corpus (heap_gapP)
open Equiv.Whole.F6 (Reach6)
open Equiv.Whole.F6OracleAA (BadPlaceAA)
open Equiv.Whole.RunHypF3 (FTab VPos nextAddr)
open Equiv.Whole.GlueF4 (mallocAlign)
open LLVM2Lean.IR (Mem BlockMeta)

set_option autoImplicit false

/-- LLVM2Lean's block of heap_gap's relocated `malloc(8)`: 8 bytes at the relocated answer. -/
def relocBlk (c : Int) : BlockMeta :=
  { blk (.heap .malloc) with size := 8, addr := BitVec.ofNat 64 (c.toNat + relocK) }

/-- LLVM2Lean's memory holding just that block (block `1`). -/
def relocMem (c : Int) : Mem := mem1 (relocBlk c)

/-- The relocated allocation of the example: allocation `3`. -/
def R (a : N) : Prop := a = N.ofNat 3

theorem meta_relocMem {c : Int} {k : BlockMeta} (hk : (relocMem c).meta? 1 = some k) :
    k = relocBlk c := by
  simp only [relocMem, mem1, Mem.meta?] at hk; cases hk; rfl

/-- **`band_of_relocOk` at a reached head**: at heap_gap's relocated `malloc(8)` head, LLVM2Lean's
block at the relocated answer is in the relocated band. -/
theorem heap_gap_band : ∃ (F : FTab) (y : VPos), Reach6 heap_gapP F y ∧ ¬ BadPlaceAA F y ∧
    RelocOk y.st.1 8 (nextAddr y.st.1 mallocAlign.toNat) ∧
    F6.argvLow + 2 ^ 34 ≤ (relocBlk (nextAddr y.st.1 mallocAlign.toNat)).addr.toNat ∧
    (relocBlk (nextAddr y.st.1 mallocAlign.toNat)).addr.toNat +
      (relocBlk (nextAddr y.st.1 mallocAlign.toNat)).size ≤ 2 ^ 47 := by
  obtain ⟨F, y, hR, hB, -, hok, -⟩ := heap_gap_hok_reloc
  exact ⟨F, y, hR, hB, hok, band_of_relocOk hok rfl rfl⟩

/-- **`PlaceInvR` after heap_gap's relocated `malloc`**, through `PlaceInvR.extend` from the empty
state with `hnewR` from `band_of_relocOk` at the head's `RelocOk`. The id, map and `R` are
illustrative (not heap_gap's reached `MemF6` state); only the `RelocOk` is reached. -/
theorem heap_gap_placeInvR : ∃ (F : FTab) (y : VPos), Reach6 heap_gapP F y ∧
    RelocOk y.st.1 8 (nextAddr y.st.1 mallocAlign.toNat) ∧
    PlaceInvR R (μ0.extend (N.ofNat 3) 1 (Z.ofInt (nextAddr y.st.1 mallocAlign.toNat)) 8)
      (relocMem (nextAddr y.st.1 mallocAlign.toNat)) := by
  obtain ⟨F, y, hR, -, -, hok, -⟩ := heap_gap_hok_reloc
  refine ⟨F, y, hR, hok, ?_⟩
  exact placeInvR_empty.extend not_argv3 (fun _ _ h => by cases h)
    (fun k hk => by rw [meta_relocMem hk]; rfl)
    (fun b hb => by
      rcases b with _ | _ | b
      · rfl
      · exact absurd rfl hb
      · simp [relocMem, mem1, Mem.meta?, Mem.empty])
    (fun hnR => absurd rfl hnR)
    (fun _ k hk => band_of_relocOk hok (by rw [meta_relocMem hk]; rfl) (by rw [meta_relocMem hk]; rfl))

/-- **Mutation**: at the same reached head, the block at Vellvm's own address `c` (unrelocated) is
below the band: `c < argvLow + 2^34`. -/
theorem band_fails_unrelocated : ∃ (F : FTab) (y : VPos), Reach6 heap_gapP F y ∧
    RelocOk y.st.1 8 (nextAddr y.st.1 mallocAlign.toNat) ∧
    ¬ F6.argvLow + 2 ^ 34 ≤ (BitVec.ofNat 64 (nextAddr y.st.1 mallocAlign.toNat).toNat).toNat := by
  obtain ⟨F, y, hR, -, -, hok, -⟩ := heap_gap_hok_reloc
  refine ⟨F, y, hR, hok, ?_⟩
  have hcap := hok.2.2.2
  have hk := relocK_eq
  have ha : F6.argvLow = 2 ^ 46 := rfl
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ha]
  omega

end Equiv.Whole.F6OracleAAMalloc.PlaceInvExamples
