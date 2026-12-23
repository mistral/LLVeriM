import Equiv.Whole.RelF6AdCarry
import Equiv.Whole.RelF6AddrExceptExamples
import Equiv.Whole.RelocRegionsExamples

/-!
# Rule 6 for `AdCarry`

The relocated state of `RelF6AddrExceptExamples`: allocation `3` (a `malloc` block, not `argv`'s) at
Vellvm base `24`, placed by LLVM2Lean at `24 + K` (`heapAt (24 + K)`), with `R := (· = 3)`. `K` is
`relocK` (`K_eq_relocK`), so this is the shape of `heap_gap.ll`'s relocated `malloc`: a Vellvm
address `≡ 8 mod 16` answered at `c + relocK` (`RelocOk`), here `c = 24`, `4` bytes. The reached
`heap_gap.ll` state is `F6OracleAA.heap_gap_reloc_reach`, which this file does not import.

* Instance: `adCarry_AA R K` holds there (`aa_ok`, with the placement regions from
  `RelocRegionsExamples.regionsR_one`), carries through a byte write (`aa_writeBytes`, the `of_addr`
  field via `AdCarry.writeBytes`), and the relocated address reads back at `24 + K` after the write
  (`aa_reloc_after_write`); `PlaceInvR` is read back from it (`aa_placeInvR`). The new block's
  placement fact `NewAA` holds for it (`newAA_ok`), its `NewR` from the concrete `RelocOk` at
  Vellvm's initial state (`newR_of_relocOk`, `RelocRegionsExamples.relocOk_24`).
* Mutations: at the same state the default instance's pointwise read fails
  (`default_read_fails`: `adCarry_default.read_at` would put the block at `24`), and so does its
  placement fact (`default_new_fails`). A block outside its region breaks `NewAA` while the address
  conjuncts (the previous `NewAA`) hold: a relocated block whose end passes `2^47`
  (`newAA_fails_past_band`) and an unrelocated block at `argvLow` (`newAA_fails_above_low`). The
  entry map `adAA_of_noArgv` needs its premise (no mapped id relocated): at `R := ArgvAid`,
  `AddrAgreeNoArgv` holds of an `argv` block at Vellvm's own base, but `AdAA` does not
  (`entry_needs_unmapped_R`).
-/

namespace Equiv.Whole.RelF6.AdCarryExamples
open Equiv.Bridge Equiv.Ops Equiv.Ops.MemF3Examples Equiv.Whole.RelF6.AddrExceptExamples
open LLVM2Lean.IR (Mem BlockMeta)

set_option autoImplicit false

attribute [local instance] adCarry_AA

open Equiv.Whole.RelF6.Reloc (RegionsR NewR PlaceInvR relocK relocK_eq newR_of_relocOk)

theorem K_eq_relocK : K = (relocK : Int) := by rw [relocK_eq]; rfl

theorem heapAt_eq : heapAt (24 + K) = PlaceInvRelocExamples.heapAt PlaceInvRelocExamples.relocAddr := by
  rw [PlaceInvRelocExamples.relocAddr, ← K_eq_relocK]; rfl

/-- The placement regions at the relocated state (`RelocRegionsExamples.regionsR_one`). -/
theorem regions_ok : RegionsR R μR.ι (heapAt (24 + K)) := by
  rw [heapAt_eq]; exact RelocRegionsExamples.regionsR_one

/-- **Instance**: the AA address agreement at the relocated state. -/
theorem aa_ok : AdAA R K μR.ι (heapAt (24 + K)) := ⟨route_ok.1, route_ok.2, regions_ok⟩

/-- **Instance, read**: `PlaceInvR` from `AdAA` and `PlaceInv` (`PlaceInvRelocExamples`). -/
theorem aa_placeInvR : PlaceInvR R μR (heapAt (24 + K)) := by
  have := aa_ok.placeInvR (μ := μR) (by
    rw [heapAt_eq]; exact PlaceInvRelocExamples.placeInvR_one.toPlaceInv)
  exact this

/-- **Instance, carry**: a byte write keeps it, through the interface. -/
theorem aa_writeBytes (o : Nat) (bs : List LLVM2Lean.IR.Byte) :
    AdAA R K μR.ι ((heapAt (24 + K)).writeBytes 1 o bs) :=
  AdCarry.writeBytes aa_ok 1 o bs

/-- **Instance, read**: after the write, block `1` is still at Vellvm's base plus `K`. -/
theorem aa_reloc_after_write (o : Nat) (bs : List LLVM2Lean.IR.Byte) {k : BlockMeta}
    (hk : ((heapAt (24 + K)).writeBytes 1 o bs).meta? 1 = some k) :
    k.addr = BitVec.ofInt 64 ((Z.ofInt 24).toInt + K) :=
  (aa_writeBytes o bs).reloc (aid := N.ofNat 3) rfl (by decide +kernel) hk

/-- **Instance, placement**: the relocated block satisfies the AA placement fact. -/
theorem newAA_ok {k : BlockMeta} (hk : (heapAt (24 + K)).meta? 1 = some k) :
    NewAA R K (N.ofNat 3) (Z.ofInt 24) k := by
  rw [heapAt_eq] at hk
  rw [PlaceInvRelocExamples.meta_heapAt hk]
  refine ⟨fun h => absurd (.inr rfl) h, fun _ => ?_,
    newR_of_relocOk not_argv3 rfl RelocRegionsExamples.relocOk_24
      RelocRegionsExamples.relocAddr_eq_ofNat rfl⟩
  rw [PlaceInvRelocExamples.relocAddr, ← K_eq_relocK]; rfl

/-- A relocated base whose block, at base plus `K`, ends past `2^47`. -/
def bTop : Int := 2 ^ 47 - K

/-- **Mutation (`NewAA`'s `NewR`)**: a relocated block at Vellvm's base plus `K` (the address
conjuncts, the previous `NewAA`, hold) whose end is past `2^47`, outside the band, fails `NewAA`. -/
theorem newAA_fails_past_band :
    let k : BlockMeta := { blk (.heap .malloc) with addr := BitVec.ofInt 64 (bTop + K) }
    ((¬ (ArgvAid (N.ofNat 3) ∨ R (N.ofNat 3)) → k.addr = BitVec.ofInt 64 (Z.ofInt bTop).toInt) ∧
      (R (N.ofNat 3) → k.addr = BitVec.ofInt 64 ((Z.ofInt bTop).toInt + K))) ∧
    ¬ NewAA R K (N.ofNat 3) (Z.ofInt bTop) k := by
  refine ⟨⟨fun h => absurd (.inr rfl) h, fun _ => rfl⟩, fun h => ?_⟩
  have := (h.2.2.2.2 rfl).2
  revert this; decide +kernel

/-- **Mutation (`NewAA`'s `NewR`)**: an unrelocated, non-`argv` block at Vellvm's address `argvLow`
(the address conjuncts hold) is above the low region and fails `NewAA`. -/
theorem newAA_fails_above_low :
    let k : BlockMeta := { blk (.heap .malloc) with addr := BitVec.ofInt 64 (2 ^ 46) }
    ((¬ (ArgvAid (N.ofNat 4) ∨ R (N.ofNat 4)) → k.addr = BitVec.ofInt 64 (Z.ofInt (2 ^ 46)).toInt) ∧
      (R (N.ofNat 4) → k.addr = BitVec.ofInt 64 ((Z.ofInt (2 ^ 46)).toInt + K))) ∧
    ¬ NewAA R K (N.ofNat 4) (Z.ofInt (2 ^ 46)) k := by
  have hA : ¬ ArgvAid (N.ofNat 4) := by unfold ArgvAid; decide
  have hR : ¬ R (N.ofNat 4) := by unfold R; decide
  refine ⟨⟨fun _ => rfl, fun h => absurd h hR⟩, fun h => ?_⟩
  have := h.2.2.1 hA hR
  revert this; decide +kernel

/-- **Mutation**: the default instance's pointwise read is false at the relocated state: it would
put block `1` at Vellvm's base `24`. -/
theorem default_read_fails :
    ¬ ∀ {k : BlockMeta}, (heapAt (24 + K)).meta? 1 = some k →
      k.addr = BitVec.ofInt 64 (Z.ofInt 24).toInt := fun h => by
  have := h (k := { blk (.heap .malloc) with addr := BitVec.ofInt 64 (24 + K) }) rfl
  revert this; decide +kernel

/-- So `AddrAgreeNoArgv` (the default `Ad`) fails there, through `adCarry_default.read_at`. -/
theorem default_ad_fails : ¬ AddrAgreeNoArgv μR.ι (heapAt (24 + K)) := fun h =>
  default_read_fails fun hk =>
    adCarry_default.read_at h (aid := N.ofNat 3) not_argv3 (by decide +kernel) hk

/-- **Mutation**: the default placement fact fails for the relocated block. -/
theorem default_new_fails :
    ¬ (¬ ArgvAid (N.ofNat 3) →
      ({ blk (.heap .malloc) with addr := BitVec.ofInt 64 (24 + K) } : BlockMeta).addr =
        BitVec.ofInt 64 (Z.ofInt 24).toInt) := fun h => by
  have := h not_argv3
  revert this; decide +kernel

/-- `argv`'s array, allocation `1`, at block `1`, Vellvm base `24`. -/
def μA : MemMap := MemMap.ofList [(1, 1, Z.ofInt 24)] [(1, 4)] []

theorem blockOf_μA {aid : N} {b : LLVM2Lean.IR.BlockId} {base : Z}
    (h : μA.ι.blockOf aid = some (b, base)) : aid = N.ofNat 1 ∧ b = 1 ∧ base = Z.ofInt 24 := by
  simp only [μA, MemMap.ofList, PtrMap.ofList, List.find?] at h
  split at h
  · rename_i he
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp at he; exact ⟨by subst he; rfl, rfl, rfl⟩
  · cases h

/-- **Mutation (`adAA_of_noArgv`'s premise)**: with a mapped relocated id (`R := ArgvAid`, id `1`
mapped), `AddrAgreeNoArgv` holds but `AdAA` does not: `argv`'s block, at Vellvm's base, is not at
base plus `K`. -/
theorem entry_needs_unmapped_R :
    AddrAgreeNoArgv μA.ι (heapAt 24) ∧ ¬ AdAA ArgvAid K μA.ι (heapAt 24) := by
  refine ⟨fun aid b base k hA hb _ => ?_, fun h => ?_⟩
  · obtain ⟨rfl, -, -⟩ := blockOf_μA hb
    exact absurd (.inl rfl) hA
  · have := h.reloc (aid := N.ofNat 1) (b := 1) (base := Z.ofInt 24) (.inl rfl) (by decide +kernel) rfl
    revert this; decide +kernel

/-- The entry's regions: `argv`'s block (`4` bytes at `24`) is below `argvLow + 2^34`. -/
theorem entry_regions : RegionsR R μA.ι (heapAt 24) where
  low aid _ _ _ hA _ hb _ := by
    obtain ⟨rfl, -, -⟩ := blockOf_μA hb; exact absurd (.inl rfl) hA
  band aid b _ k _ hb hk := by
    obtain ⟨rfl, rfl, -⟩ := blockOf_μA hb
    simp only [heapAt, mem1, Mem.meta?] at hk; cases hk
    decide +kernel
  reloc aid _ _ _ hr hb _ := by
    obtain ⟨rfl, -, -⟩ := blockOf_μA hb; exact absurd hr (by decide)

/-- **Instance (entry map)**: with nothing relocated mapped (`R` at the relocated set `(· = 3)` and
only `argv`'s id `1` mapped) and `argv`'s band, `adAA_of_noArgv` gives `AdAA` at the same state. -/
theorem entry_ok : AdAA R K μA.ι (heapAt 24) :=
  adAA_of_noArgv (fun aid _ hb hr => by
      obtain ⟨rfl, -, -⟩ := blockOf_μA hb
      exact absurd hr (by decide))
    entry_needs_unmapped_R.1 entry_regions

end Equiv.Whole.RelF6.AdCarryExamples
