import Equiv.Whole.RelocRegions
import Equiv.Whole.PlaceInvRelocExamples
import Equiv.Whole.HeapF6StepExamples

/-!
# Rule 6 for `RegionsR`

`PlaceInvRelocExamples`' state: allocation `3` relocated (`R := (· = 3)`), Vellvm base `24`, `4`
bytes, at LLVM2Lean address `24 + relocK` (`heapAt relocAddr`).

* Instances:
  - `regionsR_one`: `RegionsR` holds there, and `PlaceInvR.of_regions` gives back
    `PlaceInvR` (`placeInvR_of_regions`);
  - `regionsR_one_extend`: the same state reached by `RegionsR.extend_map` from the empty start, with
    `hnewR` discharged by `band_of_relocOk` at a concrete `RelocOk` (`relocOk_24`: Vellvm's initial
    state, `c = 24`, `n = 4`), which is the real `malloc` arm's discharge;
  - `regionsR_one_alive`: carried through `setLive … .alive` (a `lifetime.start`).
* Mutations:
  - `gated_not_carried`: the gated `RelocK.RelocLow` holds at a **dead** block above `argvLow`
    outside `R`, and fails once `setLive … .alive` makes it alive. A gated region is not an
    `AdCarry.of_addr` carry; `RegionsR` is.
  - `regions_fails_dead`: `RegionsR` rejects that dead block already.
-/

namespace Equiv.Whole.RelF6.RelocRegionsExamples
open Equiv.Bridge Equiv.Ops Equiv.Ops.MemF3Examples Equiv.Whole.RelF6.Reloc
open Equiv.Whole.RelF6.PlaceInvRelocExamples
open LLVM2Lean.IR (Mem BlockMeta)
open Vellvm.Semantics.Interfaces.Memory (initial_state)
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Memory
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Implementations.IPtrInfinite

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

theorem relocAddr_band :
    F6.argvLow + 2 ^ 34 ≤ (BitVec.ofInt 64 relocAddr).toNat ∧
      (BitVec.ofInt 64 relocAddr).toNat + 4 ≤ 2 ^ 47 := by
  rw [relocAddr_toNat]
  have := argv_le_relocK; have := relocK_lt; rw [relocK_eq] at *
  simp only [F6.argvLow]; omega

/-- **Instance**: the relocated `malloc` state satisfies the ungated regions. -/
theorem regionsR_one : RegionsR R μR.ι (heapAt relocAddr) where
  low aid b base k _ hR hb _ := by
    obtain ⟨rfl, -, -⟩ := blockOf_μR hb; exact absurd rfl hR
  band aid b base k hA hb _ := by
    obtain ⟨rfl, -, -⟩ := blockOf_μR hb; exact absurd hA not_argv3
  reloc aid b base k _ hb hk := by
    obtain ⟨rfl, rfl, rfl⟩ := blockOf_μR hb
    rw [meta_heapAt hk]; exact relocAddr_band

/-- `PlaceInvR` back from `MemF6.place`'s `PlaceInv` and the regions. -/
theorem placeInvR_of_regions : PlaceInvR R μR (heapAt relocAddr) :=
  PlaceInvR.of_regions placeInvR_one.toPlaceInv regionsR_one

/-- **A concrete `RelocOk`**: a `4`-byte `malloc` at Vellvm address `24` from Vellvm's initial
state (`24 ≡ 8 mod 16`, nothing live, fits under `2^47 - relocK`). -/
theorem relocOk_24 : RelocOk (initial_state : Equiv.Bridge.VState) 4 24 :=
  ⟨by decide, by decide, HeapF6StepExamples.noLive_initial 24 4,
    by rw [relocK_eq]; decide⟩

theorem relocAddr_eq_ofNat : BitVec.ofInt 64 relocAddr = BitVec.ofNat 64 ((24 : Int).toNat + relocK) := by
  apply BitVec.eq_of_toNat_eq
  rw [relocAddr_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := relocK_lt; omega)]
  rfl

/-- **Instance through `extend_map`**, with `hnewR` from `RelocOk` by `band_of_relocOk`. -/
theorem regionsR_one_extend :
    RegionsR R (μ0.extend (N.ofNat 3) 1 (Z.ofInt 24) 4).ι (heapAt relocAddr) :=
  (RegionsR.of_empty (R := R) (ι := μ0.ι) (m := Mem.empty) (fun _ => rfl)).extend_map
    not_argv3 (fun _ _ h => by cases h)
    (fun b hb => by
      rcases b with _ | _ | b
      · rfl
      · exact absurd rfl hb
      · simp [heapAt, mem1, Mem.meta?, Mem.empty])
    (fun hnR => absurd rfl hnR)
    (fun _ k hk => by
      rw [meta_heapAt hk]
      exact band_of_relocOk relocOk_24 relocAddr_eq_ofNat rfl)

/-- The same fresh block's `NewR` from `RelocOk` (`AdCarry.extend`'s form). -/
theorem newR_3 : NewR R (N.ofNat 3) { blk (.heap .malloc) with addr := BitVec.ofInt 64 relocAddr } :=
  newR_of_relocOk not_argv3 rfl relocOk_24 relocAddr_eq_ofNat rfl

/-- **Carried through `lifetime.start`'s `setLive … .alive`.** -/
theorem regionsR_one_alive : RegionsR R μR.ι ((heapAt relocAddr).setLive 1 .alive) :=
  regionsR_one.setLive 1 .alive

/-- The relocated address, held by a **dead** block. -/
def deadAt (a : Int) : Mem :=
  mem1 { blk (.heap .malloc) with addr := BitVec.ofInt 64 a, live := .dead }

theorem deadAt_setLive (a : Int) : (deadAt a).setLive 1 .alive = heapAt a := by
  simp only [deadAt, heapAt, mem1, Mem.setLive, Mem.modifyMeta]
  rfl

/-- **Mutation**: the gated `RelocLow` holds at the dead block outside `R` but is not carried by
`setLive … .alive`; it fails afterwards (`low_fails_unrelocated`). -/
theorem gated_not_carried :
    RelocLow (fun _ => False) μR (deadAt relocAddr) ∧
      ¬ RelocLow (fun _ => False) μR ((deadAt relocAddr).setLive 1 .alive) := by
  refine ⟨fun aid b base k _ _ hb hk hl => ?_, ?_⟩
  · obtain ⟨rfl, rfl, rfl⟩ := blockOf_μR hb
    simp only [deadAt, mem1, Mem.meta?] at hk; cases hk; cases hl
  · rw [deadAt_setLive]; exact low_fails_unrelocated

/-- **Mutation**: the ungated `RegionsR` already rejects the dead block above `argvLow`. -/
theorem regions_fails_dead : ¬ RegionsR (fun _ => False) μR.ι (deadAt relocAddr) := fun h => by
  have := h.low (N.ofNat 3) 1 (Z.ofInt 24) _ not_argv3 id (by decide +kernel) rfl
  revert this
  show ¬ (BitVec.ofInt 64 relocAddr).toNat + 4 ≤ F6.argvLow
  rw [relocAddr_toNat, relocK_eq]; simp only [F6.argvLow]; omega

end Equiv.Whole.RelF6.RelocRegionsExamples
