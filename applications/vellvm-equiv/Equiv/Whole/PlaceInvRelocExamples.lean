import Equiv.Whole.PlaceInvReloc
import Equiv.Ops.MemF3Examples

/-!
# Rule 6 for `PlaceInvR`

One relocated `malloc`: allocation `3` (not `argv`'s) at Vellvm base `24` (`≡ 8 mod 16`), `4` bytes,
placed by LLVM2Lean at `24 + relocK` (`RelocK.relocK`); the relocated set is `R := (· = 3)`.

* Instance: `PlaceInvR R` holds there (`placeInvR_one`). It is also reached through the
  interface: `PlaceInvR.extend` from the empty state, with `hnewR` discharged by the instance's own
  band (`placeInvR_one.reloc`; at a real `malloc` arm it comes from `RelocOk` by `band_of_relocOk`,
  which this file does not exercise) (`placeInvR_one_extend`). `reloc_disjoint_low_block` then keeps
  any range below `argvLow + 2^34` (e.g. a stack block at `4096`) off the relocated block.
* Mutations:
  - the relocated block placed **below `argvLow`** (at Vellvm's base `24`): the relocated band
    (`RelocBand`, "RelocLow": a relocated block is at or above `argvLow + 2^34`) fails
    (`band_fails_low`);
  - the same block at the relocated address but **not in `R`**: `RelocK.RelocLow` (a non-relocated
    alive block ends at or below `argvLow`) fails (`low_fails_unrelocated`).
-/

namespace Equiv.Whole.RelF6.PlaceInvRelocExamples
open Equiv.Bridge Equiv.Ops Equiv.Ops.MemF3Examples Equiv.Whole.RelF6.Reloc
open LLVM2Lean.IR (Mem BlockMeta)

set_option autoImplicit false

/-- The relocated allocations of the example: only `3`. -/
def R (a : N) : Prop := a = N.ofNat 3

/-- Allocation `3` at block `1`, Vellvm base `24`, Vellvm size `4`. -/
def μR : MemMap := MemMap.ofList [(3, 1, Z.ofInt 24)] [(3, 4)] []

/-- A `4`-byte alive `malloc` block at LLVM2Lean address `a`. -/
def heapAt (a : Int) : Mem := mem1 { blk (.heap .malloc) with addr := BitVec.ofInt 64 a }

/-- The relocated answer for Vellvm base `24`. -/
def relocAddr : Int := 24 + (relocK : Int)

theorem blockOf_μR {aid : N} {b : LLVM2Lean.IR.BlockId} {base : Z}
    (h : μR.ι.blockOf aid = some (b, base)) : aid = N.ofNat 3 ∧ b = 1 ∧ base = Z.ofInt 24 := by
  simp only [μR, MemMap.ofList, PtrMap.ofList, List.find?] at h
  split at h
  · rename_i he
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp at he; exact ⟨by subst he; rfl, rfl, rfl⟩
  · cases h

theorem not_argv3 : ¬ ArgvAid (N.ofNat 3) := by unfold ArgvAid; decide

theorem meta_heapAt {a : Int} {k : BlockMeta} (hk : (heapAt a).meta? 1 = some k) :
    k = { blk (.heap .malloc) with addr := BitVec.ofInt 64 a } := by
  simp only [heapAt, mem1, Mem.meta?] at hk; cases hk; rfl

theorem relocAddr_toNat : (BitVec.ofInt 64 relocAddr).toNat = 24 + relocK := by
  rw [relocAddr, relocK_eq]; decide

/-- **Instance**: one relocated `malloc` satisfies `PlaceInvR`. -/
theorem placeInvR_one : PlaceInvR R μR (heapAt relocAddr) where
  size aid b base k _ hb hk _ := by
    obtain ⟨rfl, rfl, rfl⟩ := blockOf_μR hb
    rw [meta_heapAt hk]; decide
  argv aid b base k hA hb _ := by
    obtain ⟨rfl, -, -⟩ := blockOf_μR hb; exact absurd hA not_argv3
  low aid b base k _ hR hb _ _ := by
    obtain ⟨rfl, -, -⟩ := blockOf_μR hb; exact absurd rfl hR
  band aid b base k hA hb _ _ := by
    obtain ⟨rfl, -, -⟩ := blockOf_μR hb; exact absurd hA not_argv3
  reloc aid b base k _ hb hk := by
    obtain ⟨rfl, rfl, rfl⟩ := blockOf_μR hb
    rw [meta_heapAt hk]
    show F6.argvLow + 2 ^ 34 ≤ (BitVec.ofInt 64 relocAddr).toNat ∧
      (BitVec.ofInt 64 relocAddr).toNat + 4 ≤ 2 ^ 47
    rw [relocAddr_toNat]
    have := argv_le_relocK; have := relocK_lt; rw [relocK_eq] at *
    simp only [F6.argvLow]; omega

/-- The empty start: nothing mapped, only the null block. -/
def μ0 : MemMap := MemMap.ofList [] [] []

theorem placeInvR_empty : PlaceInvR R μ0 Mem.empty where
  size _ _ _ _ _ hb := by cases hb
  argv _ _ _ _ _ hb := by cases hb
  low _ _ _ _ _ _ hb := by cases hb
  band _ _ _ _ _ hb := by cases hb
  reloc _ _ _ _ _ hb := by cases hb

/-- **Instance through the agreed interface**: `PlaceInvR.extend` from the empty state reaches the
relocated state, with `hnew` vacuous (`3 ∈ R`) and `hnewR` the band of the relocated answer,
taken from `placeInvR_one.reloc` (not from `band_of_relocOk`). -/
theorem placeInvR_one_extend :
    PlaceInvR R (μ0.extend (N.ofNat 3) 1 (Z.ofInt 24) 4) (heapAt relocAddr) :=
  placeInvR_empty.extend not_argv3 (fun _ _ h => by cases h)
    (fun k hk => by rw [meta_heapAt hk]; rfl)
    (fun b hb => by
      rcases b with _ | _ | b
      · rfl
      · exact absurd rfl hb
      · simp [heapAt, mem1, Mem.meta?, Mem.empty])
    (fun hnR => absurd rfl hnR)
    (fun _ k hk => (placeInvR_one.reloc (N.ofNat 3) 1 (Z.ofInt 24) k rfl (by decide +kernel) hk))

/-- `reloc_disjoint_low_block` at the instance: a stack range at `4096` stays off the relocated
block. -/
theorem stack_disjoint {k : BlockMeta} (hk : (heapAt relocAddr).meta? 1 = some k) :
    LLVM2Lean.IR.Layout.Disjoint 4096 4 k.range :=
  reloc_disjoint_low_block placeInvR_one (aid := N.ofNat 3) (base := Z.ofInt 24) rfl
    (by decide +kernel) hk (by simp only [F6.argvLow]; omega)

/-- **Mutation**: the relocated block placed below `argvLow` (at Vellvm's base `24`) breaks the
relocated band. -/
theorem band_fails_low : ¬ RelocBand R μR (heapAt 24) := fun h => by
  have := (h (N.ofNat 3) 1 (Z.ofInt 24) _ rfl (by decide +kernel) rfl).1
  revert this; simp only [F6.argvLow]; decide

/-- **Mutation**: the block at the relocated address but outside `R` breaks `RelocLow` (an alive
non-relocated block must end at or below `argvLow`). -/
theorem low_fails_unrelocated : ¬ RelocLow (fun _ => False) μR (heapAt relocAddr) := fun h => by
  have := h (N.ofNat 3) 1 (Z.ofInt 24) _ not_argv3 id (by decide +kernel) rfl rfl
  revert this
  show ¬ (BitVec.ofInt 64 relocAddr).toNat + 4 ≤ F6.argvLow
  rw [relocAddr_toNat, relocK_eq]; simp only [F6.argvLow]; omega

end Equiv.Whole.RelF6.PlaceInvRelocExamples
