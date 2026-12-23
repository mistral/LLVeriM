import Equiv.Whole.AllocaF6AA
import Equiv.Whole.RelF6AdCarryExamples
import Equiv.Whole.HeapF6StepExamples

/-!
# Rule 6 for the alloca class at `AdAA`

`RelF6AdCarryExamples`' relocated state: allocation `3`, a `malloc` block at Vellvm base `24`
(`≡ 8 mod 16`), placed by LLVM2Lean at `24 + K` (`K = relocK`), `R := (· = 3)`. Next to it, an
`alloca` of `4` bytes at alignment `4` from Vellvm's initial state at address `32` (allocation `4`,
block `2`, kind `stack`, at Vellvm's address).

* Instance:
  - `placeOk_32`: the `alloca`'s placement satisfies `PlaceOk` (nothing live, `32 + 4 < argvLow`);
  - `newAA_stk`: the new stack block satisfies `NewAA R K` by `newAA_alloca` (the premise
    `allocaStep6W_AA` discharges `hNew` with), its id being neither `argv`'s nor in `R`;
  - `aa_alloca`: `AdAA R K` holds after the `alloca`, by `AdCarry.extend` at `adCarry_AA` with
    `newAA_stk` as the new block's fact (the carry `memF6_alloca_at` uses);
  - `heapLogAlign_alloca_ex`: `HeapLogAlign` holds after it, by `HeapLogAlign.extend_nonmalloc` from
    the relocated block logged with `mallocAlign` (the `alloca` is logged at alignment `4`).
* Mutations:
  - `newAA_fails_alloca_in_band`: a stack block at Vellvm's address in the relocated band (`16`
    above the relocated block) keeps `NewAA`'s address conjuncts but fails `NewAA`, and its
    placement is not `PlaceOk` (`c + size < argvLow` fails), so `PlaceOk` is what excludes it;
  - `newAA_fails_alloca_in_R`: with the `alloca`'s id in the relocated set (`R4 := (· = 4)`), the
    same stack block at Vellvm's address fails `NewAA` (an `R` block must be at base plus `K`). This
    is why `allocaStep6W_AA` needs `hnR` (no reached `alloca` allocates an `R` id).
-/

namespace Equiv.Whole.RelF6.AllocaAAExamples
open Equiv.Bridge Equiv.Ops Equiv.Ops.MemF3Examples Equiv.Whole.RelF6.AddrExceptExamples
open Equiv.Whole.RelF6.AdCarryExamples (K_eq_relocK aa_ok)
open Equiv.Whole.RelF6.Reloc (relocK relocK_eq newAA_alloca HeapLogAlign)
open Equiv.Whole.RunHypF3 (VPos LogE)
open LLVM2Lean.IR (Mem BlockMeta)
open Vellvm.Semantics.Interfaces.Memory (initial_state)
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Implementations.IPtrInfinite

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
attribute [local instance] adCarry_AA

set_option autoImplicit false

/-- The `alloca`'s stack block: `4` bytes at LLVM2Lean address `32`. -/
def stk : BlockMeta := { blk .stack with addr := BitVec.ofInt 64 32 }

/-- The relocated state with the `alloca`'s block appended as block `2`. -/
def memS : Mem := { heapAt (24 + K) with blocks := (heapAt (24 + K)).blocks.push stk }

/-- The map with allocation `4` at block `2`, Vellvm base `32`. -/
def μS : MemMap := μR.extend (N.ofNat 4) 2 (Z.ofInt 32) 4

theorem memS_meta2 : memS.meta? 2 = some stk := rfl

theorem memS_meta_ne {b : LLVM2Lean.IR.BlockId} (hb : b ≠ 2) :
    memS.meta? b = (heapAt (24 + K)).meta? b := by
  simp only [memS, Mem.meta?, Array.getElem?_push]
  rw [ite_eq_right_iff.2 (fun h => absurd h (by simpa [heapAt, mem1] using hb))]

theorem not_argv4 : ¬ ArgvAid (N.ofNat 4) := by unfold ArgvAid; decide
theorem not_R4 : ¬ R (N.ofNat 4) := by unfold R; decide

/-- **Instance**: a `4`-byte `alloca` at alignment `4` from Vellvm's initial state at `32`. -/
theorem placeOk_32 : F6.PlaceOk (initial_state : VState) 4 4 32 :=
  ⟨by decide, by decide +kernel, HeapF6StepExamples.noLive_initial 32 4, by decide, by decide⟩

/-- **Instance (`hNew`)**: the new stack block satisfies the AA placement fact. -/
theorem newAA_stk : NewAA R K (N.ofNat 4) (Z.ofInt 32) stk := by
  rw [K_eq_relocK]
  exact newAA_alloca not_argv4 not_R4 placeOk_32 (Z.toInt_ofInt _) rfl rfl

theorem blockOf_μS {aid : N} {b : LLVM2Lean.IR.BlockId} {base : Z}
    (h : μS.ι.blockOf aid = some (b, base)) :
    (aid = N.ofNat 4 ∧ b = 2 ∧ base = Z.ofInt 32) ∨ (aid ≠ N.ofNat 4 ∧ μR.ι.blockOf aid = some (b, base)) := by
  simp only [μS, MemMap.extend] at h
  by_cases ha : aid = N.ofNat 4
  · rw [ite_eq_left ha] at h; cases h; exact .inl ⟨ha, rfl, rfl⟩
  · rw [ite_eq_right ha] at h; exact .inr ⟨ha, h⟩

/-- **Instance (carry)**: `AdAA R K` after the `alloca`, through `AdCarry.extend`. -/
theorem aa_alloca : AdAA R K μS.ι memS := by
  refine AdCarry.extend (bn := 2) aa_ok (fun b hb k' hk' => ⟨k', ?_, rfl, rfl⟩)
    (fun aid b base hy hb => ?_) (fun aid base k' hy hk' => ?_)
  · rwa [memS_meta_ne hb] at hk'
  · rcases blockOf_μS hy with ⟨-, rfl, -⟩ | ⟨-, h⟩
    · exact absurd rfl hb
    · exact h
  · rcases blockOf_μS hy with ⟨rfl, -, rfl⟩ | ⟨-, h⟩
    · rw [memS_meta2] at hk'; cases hk'; exact newAA_stk
    · obtain ⟨-, h2, -⟩ := blockOf_μR h; cases h2

/-- The log before the `alloca`: allocation `3` logged at base `24`, `4` bytes, `mallocAlign`. -/
def log0 : N → Option LogE :=
  fun a => if a = N.ofNat 3 then some ⟨Z.ofInt 24, 4, GlueF4.mallocAlign⟩ else none

/-- The log after it: allocation `4` logged at base `32`, `4` bytes, alignment `4`. -/
def log1 : N → Option LogE :=
  fun a => if a = N.ofNat 4 then some ⟨Z.ofInt 32, 4, 4⟩ else log0 a

theorem heapLogAlign_0 (x : VPos) : HeapLogAlign μR { x with log := log0 } (heapAt (24 + K)) := by
  intro aid b base k le hb _ _ hl
  obtain ⟨rfl, -, -⟩ := blockOf_μR hb
  simp only [log0, ite_true, Option.some.injEq] at hl
  rw [← hl]

/-- **Instance (carry)**: `HeapLogAlign` after the `alloca`, through `extend_nonmalloc`. -/
theorem heapLogAlign_alloca_ex (x : VPos) :
    HeapLogAlign μS { x with log := log1 } memS := by
  refine (heapLogAlign_0 x).extend_nonmalloc (aid := N.ofNat 4) (b := 2) (base := Z.ofInt 32) (n := 4)
    (by decide +kernel) (by decide +kernel)
    (fun aid b base hb => by obtain ⟨-, rfl, -⟩ := blockOf_μR hb; exact ⟨_, rfl⟩)
    (fun b k hk => ⟨k, ?_, rfl⟩) (fun k hk => ?_) (fun a ha => ?_) (fun a le hl => ?_)
  · have hb : b ≠ 2 := by
      intro h; subst h; simp [heapAt, mem1, Mem.meta?] at hk
    rw [memS_meta_ne hb]; exact hk
  · rw [memS_meta2] at hk; cases hk; exact fun h => nomatch h
  · show log1 a = log0 a; simp only [log1, ha, ite_false]
  · show log1 a = some le
    have h4 : a ≠ N.ofNat 4 := by
      intro h; subst h; simp [log0] at hl; exact absurd hl.1 (by decide)
    simp only [log1, h4, ite_false]; exact hl

/-- **Mutation (`NewR`)**: a stack block at Vellvm's address `24 + K + 16`, inside the relocated
band, keeps the address conjuncts but fails `NewAA`; and that placement is not `PlaceOk`. -/
theorem newAA_fails_alloca_in_band :
    let c : Int := 24 + K + 16
    let k : BlockMeta := { blk .stack with addr := BitVec.ofInt 64 c }
    ((¬ (ArgvAid (N.ofNat 4) ∨ R (N.ofNat 4)) → k.addr = BitVec.ofInt 64 (Z.ofInt c).toInt) ∧
      (R (N.ofNat 4) → k.addr = BitVec.ofInt 64 ((Z.ofInt c).toInt + K))) ∧
    ¬ NewAA R K (N.ofNat 4) (Z.ofInt c) k ∧ ¬ F6.PlaceOk (initial_state : VState) 4 4 c := by
  refine ⟨⟨fun _ => by rw [Z.toInt_ofInt], fun h => absurd h not_R4⟩, fun h => ?_, fun h => ?_⟩
  · have := h.2.2.1 not_argv4 not_R4
    revert this; decide +kernel
  · have := h.2.2.2.1
    revert this; decide +kernel

/-- The relocated set with the `alloca`'s id in it. -/
def R4 (a : N) : Prop := a = N.ofNat 4

/-- **Mutation (`hnR`)**: if the `alloca`'s id were relocated, its block at Vellvm's address would
fail `NewAA` (the relocated conjunct asks for base plus `K`). -/
theorem newAA_fails_alloca_in_R : ¬ NewAA R4 K (N.ofNat 4) (Z.ofInt 32) stk := fun h => by
  have := h.2.1 rfl
  revert this; rw [Z.toInt_ofInt]; decide +kernel

end Equiv.Whole.RelF6.AllocaAAExamples
