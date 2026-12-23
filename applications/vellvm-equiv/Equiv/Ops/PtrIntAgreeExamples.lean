import Equiv.Ops.PtrIntAgree
import Equiv.Ops.MemF3Examples

/-!
# `ptrtoint_agree` / `icmp_ptr_agree`: rule-6 examples

The state is `MemF3Examples`' toy: LLVM2Lean memory `mem1 (blk .stack)` (the null block `0` at address
0, block `1` alive at address 4096, size 4, neither `unnamed_addr` nor a label) and the map `μAt b0`
(Vellvm allocation `1` to block `1`, base `b0`).

* **Instances** (`.ok` arm), at `μAt 4096`, where every premise holds (`AddrAgree`, `NullBlk`,
  `mapped`, `hlab`, `hw`):
  - `ptrtoint_inst`: `ptrtoint ptr %p to i64` of allocation 1's base: Vellvm gives `4096`, LLVM2Lean
    `.ok 4096` (`ptrtoint_ok`, run by `castVal_ptrtoint_val_run`) and exposes block 1;
  - `icmp_inst`: `icmp eq ptr %p, null`: both give `false`, LLVM2Lean in the `.ok` arm (`icmp_ok`).
* **Mutation of `AddrAgreeAt`** (`ptrtoint_addr_mut`): at `μAt 8` (`RelF6Examples.addr_fails`'
  state), Vellvm's base is 8 and LLVM2Lean's block address 4096. Every other premise of
  `ptrtoint_agree` holds, `AddrAgree` and `AddrAgreeAt` at the operand fail, and the conclusion is false: Vellvm gives 8, LLVM2Lean `.ok 4096`.
* **Mutation of `hw`** (`ptrtoint_hw_mut`): `ptrtoint ptr %g to i128` of
  `%g = getelementptr i8, ptr null, i64 -1`, Vellvm's `(-1, some [])`, LLVM2Lean's null-block pointer at
  offset `2^64 - 1`. Every other premise holds (`AddrAgree` at `μAt 4096`), the width is 128 and the
  address is outside `[0, 2^64)`, and the conclusion is false: Vellvm gives `2^128 - 1`, LLVM2Lean
  `2^64 - 1` zero-extended.

`ptrtoint_step`/`icmpPtr_step` (`Sim/InstrF6Ptr.lean`) add only `opd_sim5`'s premises to these.
-/

namespace Equiv.Ops.PtrIntAgree.Examples

open Equiv.Bridge Equiv.Ops Equiv.Ops.MemF3Examples Equiv.Ops.PtrIntAgree
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.DynamicValues Vellvm.Syntax.DynamicTypes
open Vellvm.Syntax.LLVMAst (icmp Ptrtoint)
open Vellvm.Numeric
open LLVM2Lean.IR
open FVM
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

set_option autoImplicit false

local instance : Who := Who.main

/-- LLVM2Lean's state: the toy memory. -/
def sT : St := { mem := mem1 (blk .stack) }

/-- The null block is block 0 at address 0, not `unnamed_addr`, not a label. -/
theorem nullBlk_sT : NullBlk sT.mem := ⟨BlockMeta.null, rfl, rfl, rfl, rfl⟩

/-- Allocation 1's block is block 1 at base `b0`. -/
theorem blockOf_μAt (b0 : Int) : (μAt b0).ι.blockOf 1 = some (1, Z.ofInt b0) := by
  simp [μAt, MemMap.ofList, PtrMap.ofList, List.find?]

theorem blockOf_μAt_inv {b0 : Int} {aid : N} {b : BlockId} {base : Z}
    (h : (μAt b0).ι.blockOf aid = some (b, base)) : b = 1 ∧ base = Z.ofInt b0 := by
  simp only [μAt, MemMap.ofList, PtrMap.ofList, List.find?] at h
  split at h
  · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨h.1.symm, h.2.symm⟩
  · cases h

/-- Every mapped block is present (`MemRel.mapped`). -/
theorem mapped_sT (b0 : Int) :
    ∀ aid b base, (μAt b0).ι.blockOf aid = some (b, base) → ∃ k, sT.mem.meta? b = some k := by
  intro aid b base h
  obtain ⟨rfl, -⟩ := blockOf_μAt_inv h
  exact ⟨_, rfl⟩

/-- No mapped block is a label (`hlab`). -/
theorem hlab_sT (b0 : Int) :
    ∀ aid b base, (μAt b0).ι.blockOf aid = some (b, base) → sT.mem.labelAt b = false := by
  intro aid b base h
  obtain ⟨rfl, -⟩ := blockOf_μAt_inv h
  rfl

/-- `AddrAgree` at base 4096. -/
theorem addr_sT : AddrAgree (μAt 4096).ι sT.mem := by
  intro aid b base k h hk
  obtain ⟨rfl, rfl⟩ := blockOf_μAt_inv h
  cases hk; decide +kernel

/-- `AddrAgree` fails at base 8 (`RelF6Examples.addr_fails`' state). -/
theorem not_addr_sT8 : ¬ AddrAgree (μAt 8).ι sT.mem := fun h => by
  have := h 1 1 (Z.ofInt 8) _ (blockOf_μAt 8) rfl
  revert this; decide +kernel

/-- Vellvm's pointer to allocation 1 at `b0`. -/
def pV (b0 : Int) : VPtr := (Z.ofInt b0, some [1])

/-- `AddrAgreeAt` fails at base 8 at the pointer into allocation 1. -/
theorem not_addrAt_sT8 : ¬ AddrAgreeAt (μAt 8).ι sT.mem (pV 8) := fun h => by
  have := h 1 1 (Z.ofInt 8) _ rfl (blockOf_μAt 8) rfl
  revert this; decide +kernel
/-- LLVM2Lean's pointer to block 1, offset 0. -/
def pL : Ptr := ⟨1, 0, []⟩

theorem valRel_p (b0 : Int) :
    ValRel (μAt b0).ι (DTYPE_Base DTYPE_Pointer) (DVALUE_Base (DVALUE_Pointer (pV b0))) (.ptr (.val pL)) := by
  have h := PtrRel.alloc (Z.ofInt b0) 1 1 (Z.ofInt b0) (blockOf_μAt b0)
  have h0 : BitVec.ofInt 64 ((Z.ofInt b0).toInt - (Z.ofInt b0).toInt) = 0 := by simp
  rw [h0] at h
  exact .ptr _ _ h

/-! ## Instances -/

/-- LLVM2Lean's `ptrtoint ptr %p to i64` of block 1: `.ok 4096`, exposing block 1. -/
theorem ptrtoint_ok (o : Orc) (fl : CastFlags) :
    (castVal .ptrtoint fl .ptr (.int 64) (.ptr (.val pL)) : M Val).run o sT =
      .ret [] (.ok (.int 64 (.val 4096)), sT.expose pL) := by
  rw [castVal_ptrtoint_val_run]; rfl

/-- **Instance of `ptrtoint_agree`** at `μAt 4096`: every premise holds, and the result is the `.ok`
arm (`ptrtoint_ok`), related to Vellvm's `4096`. -/
theorem ptrtoint_inst (o : Orc) (fl : CastFlags) :
    ∃ vres, convert_impure Ptrtoint (DTYPE_Base DTYPE_Pointer)
        (DVALUE_Base (DVALUE_Pointer (pV 4096))) (DTYPE_Base (DTYPE_I 64)) = pure vres ∧
      ∃ x s', (castVal .ptrtoint fl .ptr (.int (64 : positive).toNat) (.ptr (.val pL)) : M Val).run o sT =
          .ret [] (x, s') ∧ OkOrNoClaim (μAt 4096).ι (DTYPE_Base (DTYPE_I 64)) vres x ∧
        (s' = sT ∨ ∃ q, PPtr.val pL = .val q ∧ s' = sT.expose q) :=
  ptrtoint_agree 64 fl o sT (fun p _ => AddrAgree.addrAt addr_sT p) nullBlk_sT (mapped_sT 4096) (valRel_p 4096) (.inl (by decide))

/-- The instance is in the `.ok` arm: Vellvm's value is `4096` and LLVM2Lean's is the related `.ok`. -/
theorem ptrtoint_inst_ok :
    convert_impure Ptrtoint (DTYPE_Base DTYPE_Pointer) (DVALUE_Base (DVALUE_Pointer (pV 4096)))
        (DTYPE_Base (DTYPE_I 64)) = pure (DVALUE_Base (DVALUE_I 64 (Integers.repr 64 (Z.ofInt 4096)))) ∧
      ValRel (μAt 4096).ι (DTYPE_Base (DTYPE_I 64))
        (DVALUE_Base (DVALUE_I 64 (Integers.repr 64 (Z.ofInt 4096)))) (.int 64 (.val 4096)) :=
  ⟨conv_ptrtoint 64 (pV 4096), by decide +kernel⟩

/-- Vellvm's null pointer and LLVM2Lean's (`PtrRel.nullBlock`). -/
def nV : VPtr := (Z.ofInt 0, some [])

theorem valRel_null (b0 : Int) :
    ValRel (μAt b0).ι (DTYPE_Base DTYPE_Pointer) (DVALUE_Base (DVALUE_Pointer nV)) (.ptr (.val ⟨0, 0, []⟩)) :=
  .ptr _ _ (PtrRel.nullBlock (Z.ofInt 0))

/-- LLVM2Lean's `icmp eq ptr %p, null`: `.ok false`, state unchanged. -/
theorem icmp_ok (o : Orc) :
    (icmpVal (icmpPred .Eq) false .ptr (.ptr (.val pL)) (.ptr (.val ⟨0, 0, []⟩)) : M Val).run o sT =
      .ret [] (.ok (.int 1 (.val 0)), sT) := by
  have hP := ptrIcmp_run_plain (icmpPred .Eq) false (.val pL) (.val ⟨0, 0, []⟩) o sT rfl rfl rfl rfl
  have hpu : ∀ (x : PPtr) (s : St), (pure x : M PPtr).run o s = .ret [] (.ok x, s) := fun _ _ => rfl
  have hpv : ∀ (x : Val) (s : St), (pure x : M Val).run o s = .ret [] (.ok x, s) := fun _ _ => rfl
  simp only [icmpVal, Val.asPtr, SemM.run_bind, hpu, hpv, T.ret_bind, hP]
  rfl

/-- **Instance of `icmp_ptr_agree`** at `μAt 4096`, `icmp eq ptr %p, null`: every premise holds
(`hlab` included), and the result is the `.ok` arm (`icmp_ok`). -/
theorem icmp_inst (o : Orc) :
    ∃ vres, Vellvm.Semantics.Operations.Compare.eval_icmp false icmp.Eq (DTYPE_Base DTYPE_Pointer)
        (DVALUE_Base (DVALUE_Pointer (pV 4096))) (DVALUE_Base (DVALUE_Pointer nV)) = pure vres ∧
      ∃ x, (icmpVal (icmpPred .Eq) false .ptr (.ptr (.val pL)) (.ptr (.val ⟨0, 0, []⟩)) : M Val).run o sT =
          .ret [] (x, sT) ∧ OkOrNoClaim (μAt 4096).ι (DTYPE_Base (DTYPE_I 1)) vres x :=
  icmp_ptr_agree .Eq false o sT (fun p _ => AddrAgree.addrAt addr_sT p)
    (fun p _ => AddrAgree.addrAt addr_sT p) nullBlk_sT (mapped_sT 4096) (hlab_sT 4096) (valRel_p 4096)
    (valRel_null 4096)

/-! ## Mutations -/

/-- **Mutation of `AddrAgreeAt`**: at `μAt 8`, every other premise of `ptrtoint_agree` holds
(`NullBlk`, `mapped`, the related operand, `hw` at width 64), `AddrAgree` fails, and so does
`AddrAgreeAt` at the operand, and the conclusion
is false: Vellvm's `ptrtoint` gives 8, LLVM2Lean's `.ok 4096`. -/
theorem ptrtoint_addr_mut (o : Orc) (fl : CastFlags) :
    NullBlk sT.mem ∧ (∀ aid b base, (μAt 8).ι.blockOf aid = some (b, base) → ∃ k, sT.mem.meta? b = some k) ∧
      ValRel (μAt 8).ι (DTYPE_Base DTYPE_Pointer) (DVALUE_Base (DVALUE_Pointer (pV 8))) (.ptr (.val pL)) ∧
      ¬ AddrAgree (μAt 8).ι sT.mem ∧ ¬ AddrAgreeAt (μAt 8).ι sT.mem (pV 8) ∧
      ¬ ∃ vres, convert_impure Ptrtoint (DTYPE_Base DTYPE_Pointer)
          (DVALUE_Base (DVALUE_Pointer (pV 8))) (DTYPE_Base (DTYPE_I 64)) = pure vres ∧
        ∃ x s', (castVal .ptrtoint fl .ptr (.int (64 : positive).toNat) (.ptr (.val pL)) : M Val).run o sT =
            .ret [] (x, s') ∧ OkOrNoClaim (μAt 8).ι (DTYPE_Base (DTYPE_I 64)) vres x := by
  refine ⟨nullBlk_sT, mapped_sT 8, valRel_p 8, not_addr_sT8, not_addrAt_sT8, ?_⟩
  rintro ⟨vres, hc, x, s', hr, hok⟩
  rw [conv_ptrtoint] at hc
  cases hc
  have hr' := (ptrtoint_ok o fl).symm.trans hr
  cases hr'
  simp only [OkOrNoClaim] at hok
  revert hok; decide +kernel

/-- Vellvm's `getelementptr i8, ptr null, i64 -1`: address `-1`, empty provenance. -/
def mV : VPtr := (Z.ofInt (-1), some [])
/-- LLVM2Lean's: the null block at offset `2^64 - 1` (`PtrRel.nullBlock`). -/
def mL : Ptr := ⟨0, BitVec.ofInt 64 (-1), []⟩

/-- LLVM2Lean's `ptrtoint ptr %g to i128`: `.ok (2^64 - 1)`. -/
theorem ptrtoint128_ok (o : Orc) (fl : CastFlags) :
    (castVal .ptrtoint fl .ptr (.int 128) (.ptr (.val mL)) : M Val).run o sT =
      .ret [] (.ok (.int 128 (.val (BitVec.ofNat 128 (2 ^ 64 - 1)))), sT.expose mL) := by
  rw [castVal_ptrtoint_val_run]; rfl

/-- **Mutation of `hw`**: `ptrtoint` to `i128` of an address outside `[0, 2^64)`.
Every other premise holds (`AddrAgree` at `μAt 4096`, `NullBlk`, `mapped`, the related operand), `hw`
fails, and the conclusion is false: Vellvm gives `2^128 - 1`, LLVM2Lean `.ok (2^64 - 1)`. -/
theorem ptrtoint_hw_mut (o : Orc) (fl : CastFlags) :
    AddrAgree (μAt 4096).ι sT.mem ∧ NullBlk sT.mem ∧
      (∀ aid b base, (μAt 4096).ι.blockOf aid = some (b, base) → ∃ k, sT.mem.meta? b = some k) ∧
      ValRel (μAt 4096).ι (DTYPE_Base DTYPE_Pointer) (DVALUE_Base (DVALUE_Pointer mV)) (.ptr (.val mL)) ∧
      ¬ ((128 : positive).toNat ≤ 64 ∨
        ∀ p, DVALUE_Base (DVALUE_Pointer mV) = DVALUE_Base (DVALUE_Pointer p) → InRange64 p) ∧
      ¬ ∃ vres, convert_impure Ptrtoint (DTYPE_Base DTYPE_Pointer)
          (DVALUE_Base (DVALUE_Pointer mV)) (DTYPE_Base (DTYPE_I 128)) = pure vres ∧
        ∃ x s', (castVal .ptrtoint fl .ptr (.int (128 : positive).toNat) (.ptr (.val mL)) : M Val).run o sT =
            .ret [] (x, s') ∧ OkOrNoClaim (μAt 4096).ι (DTYPE_Base (DTYPE_I 128)) vres x := by
  refine ⟨addr_sT, nullBlk_sT, mapped_sT 4096, .ptr _ _ (PtrRel.nullBlock (Z.ofInt (-1))), ?_, ?_⟩
  · rintro (h | h)
    · revert h; decide
    · have := (h mV rfl).1
      revert this; decide +kernel
  · rintro ⟨vres, hc, x, s', hr, hok⟩
    rw [conv_ptrtoint] at hc
    cases hc
    have hr' := (ptrtoint128_ok o fl).symm.trans hr
    cases hr'
    simp only [OkOrNoClaim] at hok
    revert hok; decide +kernel

end Equiv.Ops.PtrIntAgree.Examples
