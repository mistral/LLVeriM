import Equiv.Ops.MemLoadSub
import Equiv.Ops.MemLoadExamples

/-!
# Examples for `MemLoadSub`

Concrete sub-byte loads, decided by the kernel, on the states of `MemLoadExamples`' pattern:
`MemPush`, `alloca`, `store`, then `load iN` with `N % 8 ≠ 0`.

* `store i4 5, p; load i4 p`: `MemRel` holds, every hypothesis of `load_agree_subbyte` holds
  (`ExcessZero` included: a store of an `i4` zero-extends), and LLVM2Lean reads 5.
* `store i8 5, p; load i4 p`: the same, through an `i8` store whose top bits are zero.
* `store i4 poison, p; load i4 p`: `ExcessZero` holds (a mask bit below 4 is set), and both
  sides read poison.
* Mutation (D-0016): a byte with defined low bits and excess poison bits fails `ExcessZero`.
* Mutation, `store i8 245, p; load i4 p` (D-0012): `ExcessZero` fails (245 = 0xF5 has excess
  bits), and LLVM2Lean reads poison (`load_subbyte_excess_poison`), while Vellvm reads
  `245 mod 16 = 5` (`mixed_val`).
* `hex` from the store: `ld_i4_enc` and `ld_i4p_enc` take `ExcessZero` from
  `ExcessZero.encode_int` (the bytes are an `i4` store's encoding), and `ExcessZero.of_store`
  applies to a real `store i3 7`; mutation: an `i8` encoding of 245 is not `ExcessZero 4`.
-/

namespace Equiv.Ops.LoadSubExamples

open Equiv.Bridge Equiv.Ops Equiv.Bridge.MemExamples Equiv.Ops.LoadExamples
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (handle_memoryM MemoryModelPrimitivesV)
open Vellvm.Semantics.Interfaces.Memory (memM initial_state)
open Vellvm.Semantics.LLVMEvents (MemPush Alloca Store Load)
open Vellvm.Syntax.DynamicTypes (dtyp)
open Vellvm.Semantics.DynamicValues (dvalue)
open LLVM2Lean.IR (Mem Ptr Byte BlockMeta Ty)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- `ExcessZero`, by a Boolean check of the raw view. -/
theorem excessZero_of (w : Nat) (bs : List Byte)
    (h : (match LLVM2Lean.IR.Bytes.raw bs with
      | some (d, pm) => !decide (pm % 2 ^ w = 0) || (decide (d < 2 ^ w) && decide (pm < 2 ^ w))
      | none => true) = true) : ExcessZero w bs := by
  intro d pm hr h0
  rw [hr] at h
  simp_all

/-- `¬ ExcessZero`, by a Boolean check of the raw view. -/
theorem not_excessZero_of (w : Nat) (bs : List Byte) (d pm : Nat) (hr : LLVM2Lean.IR.Bytes.raw bs = some (d, pm))
    (h0 : pm % 2 ^ w = 0) (h : (decide (d < 2 ^ w) && decide (pm < 2 ^ w)) = false) :
    ¬ ExcessZero w bs := by
  intro hx
  have := hx d pm hr h0
  simp_all

private def iN (n : positive) : dtyp := .DTYPE_Base (.DTYPE_I n)
private def ivN (n : positive) (v : Int) : dvalue :=
  .DVALUE_Base (.DVALUE_I n (Vellvm.Numeric.Integers.repr n (Z.ofInt v)))

/-- Vellvm: `MemPush`, `p = alloca iS`, `store iS v, p`. -/
def stV (n : positive) (v : Int) : memM dvalue := do
  handle_memoryM MemPush
  let p ← handle_memoryM (Alloca (iN n) (N.ofNat 1) none)
  handle_memoryM (Store (iN n) p (ivN n v))
  pure p

/-- LLVM2Lean: the frame, `alloca 1 1`, `store iS v`. -/
def stL (w : Nat) (v : Nat) : Mem := ok do
  let (p, m) ← Mem.empty.pushFrame.alloca 1 1 false 0
  m.store (.int w) (.val p) (.int w (.val (BitVec.ofNat w v))) 1

def tab1 : List (N × Nat × Z) := [(N.ofNat 1, 1, Z.ofInt 1)]
def size1 : List (N × Nat) := [(N.ofNat 1, 1)]
abbrev μ1 : MemMap := MemMap.ofList tab1 size1 []

/-- The pointer: allocation 1 at address 1. -/
example : (runMem (stV 4 5) initial_state).map (fun r => match r.2 with
    | .DVALUE_Base (.DVALUE_Pointer p) => some (p.1.toInt, (p.2 : Option (List N)).map (List.map N.toNat))
    | _ => none) = some (some (1, some [1])) := by
  decide +kernel

/-! ## `store i4 5, p; load i4 p` -/

theorem i4_rel : MemRel μ1 (final (stV 4 5)) (stL 4 5) :=
  (memRel?_sound (gs := []) (by decide +kernel)).1

/-- Mutation: LLVM2Lean stored 6. -/
example : memRel? tab1 size1 [] [] (final (stV 4 5)) (stL 4 6) = false := by decide +kernel

/-- **`load_agree_subbyte` applies** to `load i4 p` after `store i4 5, p`. -/
theorem ld_i4 : LoadStrict μ1 (.DTYPE_I 4) (.int 4) (final (stV 4 5)) (stL 4 5) (Z.ofInt 1)
    (N.ofNat 1) 1 (Z.ofInt 1) 1 :=
  load_agree_subbyte μ1 (final (stV 4 5)) (stL 4 5) i4_rel 4 (by decide) (Z.ofInt 1) (N.ofNat 1) 1
    (Z.ofInt 1) (by decide +kernel) (by decide +kernel) 1
    (accessOk_of _ _ _ _ _ _ _ rfl (by decide +kernel)) (fun _ _ => rfl)
    (noFrag_of _ (by decide +kernel)) (excessZero_of _ _ (by decide +kernel))

/-- LLVM2Lean reads 5. -/
example : lInt (Mem.loadU (stL 4 5) (.int 4) (.val (blockPtr 1 (Z.ofInt 1) (Z.ofInt 1))) 1) = some 5 := by
  decide +kernel

/-! ## `store i8 5, p; load i4 p` -/

theorem i8_5_rel : MemRel μ1 (final (stV 8 5)) (stL 8 5) :=
  (memRel?_sound (gs := []) (by decide +kernel)).1

theorem ld_i8_i4 : LoadStrict μ1 (.DTYPE_I 4) (.int 4) (final (stV 8 5)) (stL 8 5) (Z.ofInt 1)
    (N.ofNat 1) 1 (Z.ofInt 1) 1 :=
  load_agree_subbyte μ1 (final (stV 8 5)) (stL 8 5) i8_5_rel 4 (by decide) (Z.ofInt 1) (N.ofNat 1) 1
    (Z.ofInt 1) (by decide +kernel) (by decide +kernel) 1
    (accessOk_of _ _ _ _ _ _ _ rfl (by decide +kernel)) (fun _ _ => rfl)
    (noFrag_of _ (by decide +kernel)) (excessZero_of _ _ (by decide +kernel))

example : lInt (Mem.loadU (stL 8 5) (.int 4) (.val (blockPtr 1 (Z.ofInt 1) (Z.ofInt 1))) 1) = some 5 := by
  decide +kernel

/-! ## Mutation (D-0012): `store i8 245, p; load i4 p` -/

theorem i8_245_rel : MemRel μ1 (final (stV 8 245)) (stL 8 245) :=
  (memRel?_sound (gs := []) (by decide +kernel)).1

/-- `ExcessZero` fails: the byte is `0xF5`. -/
theorem i8_245_excess : ¬ ExcessZero 4 ((stL 8 245).readBytes 1 0 1) :=
  not_excessZero_of _ _ 245 0 (by decide +kernel) (by decide) (by decide +kernel)

/-- LLVM2Lean reads poison. Vellvm reads `245 mod 16 = 5` (`mixed_val`): D-0012. -/
example : Mem.loadU (stL 8 245) (.int 4) (.val (blockPtr 1 (Z.ofInt 1) (Z.ofInt 1))) 1 =
    .ok (.int 4 .poison) := by
  decide +kernel

/-! ## `store i4 poison, p; load i4 p`: both sides poison -/

/-- Vellvm: `MemPush`, `p = alloca i4`, `store i4 poison, p`. -/
def stPV : memM dvalue := do
  handle_memoryM MemPush
  let p ← handle_memoryM (Alloca (iN 4) (N.ofNat 1) none)
  handle_memoryM (Store (iN 4) p (.DVALUE_Base .DVALUE_Poison))
  pure p

/-- LLVM2Lean: the frame, `alloca 1 1`, `store i4 poison`. -/
def stPL : Mem := ok do
  let (p, m) ← Mem.empty.pushFrame.alloca 1 1 false 0
  m.store (.int 4) (.val p) (.int 4 .poison) 1

theorem i4p_rel : MemRel μ1 (final stPV) stPL :=
  (memRel?_sound (gs := []) (by decide +kernel)).1

/-- The stored byte is all poison (`Byte.poisons`): mask `0xFF`, so a mask bit below 4 is set and
`ExcessZero` holds vacuously. -/
example : LLVM2Lean.IR.Bytes.raw (stPL.readBytes 1 0 1) = some (0, 255) := by decide +kernel

/-- **`load_agree_subbyte` applies** to `load i4 p` after `store i4 poison, p`. -/
theorem ld_i4p : LoadStrict μ1 (.DTYPE_I 4) (.int 4) (final stPV) stPL (Z.ofInt 1)
    (N.ofNat 1) 1 (Z.ofInt 1) 1 :=
  load_agree_subbyte μ1 (final stPV) stPL i4p_rel 4 (by decide) (Z.ofInt 1) (N.ofNat 1) 1
    (Z.ofInt 1) (by decide +kernel) (by decide +kernel) 1
    (accessOk_of _ _ _ _ _ _ _ rfl (by decide +kernel)) (fun _ _ => rfl)
    (noFrag_of _ (by decide +kernel)) (excessZero_of _ _ (by decide +kernel))

/-- LLVM2Lean reads poison. -/
example : Mem.loadU stPL (.int 4) (.val (blockPtr 1 (Z.ofInt 1) (Z.ofInt 1))) 1 =
    .ok (.int 4 .poison) := by
  decide +kernel

/-- Vellvm reads a value `ValRel`-related to LLVM2Lean's poison, through `ld_i4p`. -/
example : ∃ s' v, runMemE (handle_memoryM (Load (iN 4) (vptr (Z.ofInt 1, some [N.ofNat 1])))) (final stPV)
      = .raise_ret (s', v) ∧ ValRel μ1.ι (iN 4) v (.int 4 .poison) := by
  have h := ld_i4p; unfold LoadStrict at h
  rw [show Mem.loadU stPL (.int 4) (.val (blockPtr 1 (Z.ofInt 1) (Z.ofInt 1))) 1 =
    .ok (.int 4 .poison) by decide +kernel] at h
  obtain ⟨⟨s', v⟩, hr, -, -, hv⟩ := strict_val h
  exact ⟨s', v, hr, hv⟩

/-! ## Mutation (D-0016): an excess poison bit with the low bits defined -/

/-- A top byte with data 5 and poison only in its excess bits (mask `0xF0`): `ExcessZero 4`
fails, LLVM2Lean reads poison, and the low mask is zero, so Vellvm's `mixed_val` reads 5. -/
example : ¬ ExcessZero 4 [Byte.bits 5 0xF0] :=
  not_excessZero_of _ _ 5 0xF0 (by decide +kernel) (by decide) (by decide +kernel)

example : LLVM2Lean.IR.decode (.int 4) [Byte.bits 5 0xF0] = .int 4 .poison := by decide +kernel

/-! ## `hex` from the store (`ExcessZero.encode_int`, `ExcessZero.of_store`)

The loads above discharge `ExcessZero` by deciding it on the read bytes. Here it comes from the
store-side lemmas instead: the bytes read are those an `i4` store encoded, so `ExcessZero 4` holds
by `ExcessZero.encode_int`, for the value store and for the poison store alike. -/

/-- `ExcessZero` from bytes known to be an `iN` store's encoding. -/
theorem excessZero_of_enc {w : Nat} (hw : 0 < w) (v : LLVM2Lean.IR.Val) {bs : List Byte}
    (h : bs = LLVM2Lean.IR.encode (.int w) v) : ExcessZero w bs :=
  h ▸ ExcessZero.encode_int hw v

/-- `store i4 5, p; load i4 p` with `hex` from the store. -/
theorem ld_i4_enc : LoadStrict μ1 (.DTYPE_I 4) (.int 4) (final (stV 4 5)) (stL 4 5) (Z.ofInt 1)
    (N.ofNat 1) 1 (Z.ofInt 1) 1 :=
  load_agree_subbyte μ1 (final (stV 4 5)) (stL 4 5) i4_rel 4 (by decide) (Z.ofInt 1) (N.ofNat 1) 1
    (Z.ofInt 1) (by decide +kernel) (by decide +kernel) 1
    (accessOk_of _ _ _ _ _ _ _ rfl (by decide +kernel)) (fun _ _ => rfl)
    (noFrag_of _ (by decide +kernel))
    (excessZero_of_enc (by decide) (.int 4 (.val (BitVec.ofNat 4 5))) (by decide +kernel))

/-- `store i4 poison, p; load i4 p` with `hex` from the store. -/
theorem ld_i4p_enc : LoadStrict μ1 (.DTYPE_I 4) (.int 4) (final stPV) stPL (Z.ofInt 1)
    (N.ofNat 1) 1 (Z.ofInt 1) 1 :=
  load_agree_subbyte μ1 (final stPV) stPL i4p_rel 4 (by decide) (Z.ofInt 1) (N.ofNat 1) 1
    (Z.ofInt 1) (by decide +kernel) (by decide +kernel) 1
    (accessOk_of _ _ _ _ _ _ _ rfl (by decide +kernel)) (fun _ _ => rfl)
    (noFrag_of _ (by decide +kernel))
    (excessZero_of_enc (by decide) (.int 4 .poison) (by decide +kernel))

/-- `ExcessZero.of_store` at `i3` on the real store of `stL`'s pattern: the stored range of a
successful `store i3 7` satisfies `ExcessZero 3`. -/
example : ExcessZero 3 ((stL 3 7).readBytes 1 0 1) := by
  have h : (Mem.empty.pushFrame.alloca 1 1 false 0).bind (fun r =>
      r.2.store (.int 3) (.val r.1) (.int 3 (.val (BitVec.ofNat 3 7))) 1) = .ok (stL 3 7) := by
    decide +kernel
  cases ha : Mem.empty.pushFrame.alloca 1 1 false 0 with
  | error e => rw [ha] at h; cases h
  | ok r =>
    rw [ha] at h
    obtain ⟨q, hq, hz⟩ := ExcessZero.of_store (by decide) h
    cases hq
    have hb : (r.1.blk, r.1.off.toNat) = (1, 0) := by
      have : (Mem.empty.pushFrame.alloca 1 1 false 0).map (fun r => (r.1.blk, r.1.off.toNat)) =
          .ok (1, 0) := by decide +kernel
      rw [ha] at this; injection this
    simp only [Prod.mk.injEq] at hb
    rw [hb.1, hb.2] at hz
    exact hz

/-- Mutation: an `i8` store does not give `ExcessZero 4` (`i8_245_excess`); the widths differ, so
`ExcessZero.of_store` (same width) does not apply, as D-0012 requires. -/
example : ¬ ExcessZero 4 (LLVM2Lean.IR.encode (.int 8) (.int 8 (.val (BitVec.ofNat 8 245)))) :=
  not_excessZero_of _ _ 245 0 (by decide +kernel) (by decide) (by decide +kernel)

end Equiv.Ops.LoadSubExamples
