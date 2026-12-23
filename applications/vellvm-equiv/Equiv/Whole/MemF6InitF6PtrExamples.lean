import Equiv.Whole.MemF6InitF6Ptr
import Equiv.Ops.PtrFragCanonRangeExamples
import Equiv.Whole.EntryF6PtrExamples

/-!
# Rule 6

* **Instance** (`ptrBytesP_PB`): on `entry_f4_ptrinit.ll` (`@g = global i32 7`, `@p = global ptr
  @g`), which is `InF6` and where `ModF4` fails, every Vellvm pointer byte at the entry is
  `PtrOkN` under `GlobInitPtr6` (conditional on it, as `ArgvSealedF6.Examples.entrySealedP_PB`).
* **Why `PtrOkN` and not `PtrOk`** (`leafP_null`): a `null` initialiser (`@q = global ptr null`)
  has the pointer leaf `(0, some [])`, which is `PtrOkN` but not `PtrOk`, so `hini` stated at
  `PtrOk` (`MemF6InitF6`'s form) is false for it.
* **Why `NullBytesFrag` is a premise** (a Vellvm `null` stored in an `alloca`, `nullV`): with
  LLVM2Lean storing `.val Ptr.null` (`nullL`), `MemRel` and `PtrBytesFrag` hold
  (`null_rel`, `null_ptrBytesFrag`). **Mutation**: LLVM2Lean stores `.noprov 0` (`nullLNoprov`).
  `MemRel` still holds (`nullNoprov_rel`, `PtrRel.noprovNil`), and so does `PtrBytesP PtrOkN`, but
  `NullBytesFrag` fails (`not_nullBytesFrag_noprov`): `MemRel` and the Vellvm side do not give it.
-/

namespace Equiv.Whole.MemF6InitF6Ptr.Examples

open Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Equiv.Bridge Equiv.Ops Equiv.Bridge.MemExamples
open Equiv.Whole.PtrBytesInitF6 Equiv.Whole.MemF6InitF6
open Equiv.Ops.MemInvInitF4ModExamples (PB mB not_modF4_PB)
open Equiv.Whole.EntryF6Defs (GlobInitPtr6)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (handle_memoryM MemoryModelPrimitivesV read_byte_raw_mem)
open Vellvm.Semantics.Interfaces.Memory (memM initial_state)
open Vellvm.Semantics.LLVMEvents (MemPush Alloca Store)
open LLVM2Lean.IR (Mem Ptr)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- **Instance**: the entry's pointer bytes on the pointer-global probe, where `ModF4` fails. -/
theorem ptrBytesP_PB (hgi : GlobInitPtr6 (Equiv.Corr.lower PB)) {s0}
    (hV : Equiv.Ops.MemInvInitF4.VPre (Equiv.Corr.lower PB) s0) :
    PtrBytesP PtrOkN (memV s0.1) ∧ ¬ Equiv.Ops.MemInvInitF4.ModF4 (Equiv.Corr.lower PB) mB :=
  ⟨ptrBytesP_F6 Equiv.Whole.EntryF6Examples.inF6_PB hgi hV, not_modF4_PB⟩

/-- Vellvm's `null`. -/
abbrev nullP : VPtr := (Z.ofInt 0, some [])

/-- **`PtrOkN` is needed**: a `null` initialiser's leaf is `PtrOkN`, not `PtrOk`. -/
theorem leafP_null : LeafP PtrOkN (vptr nullP) ∧ ¬ LeafP PtrOk (vptr nullP) := by
  refine ⟨.inr rfl, fun h => h.2.2 rfl⟩

private def pT : dtyp := .DTYPE_Base .DTYPE_Pointer

/-- Vellvm: `q = alloca ptr` (allocation 1, address 8), `store ptr null, q`. -/
def nullV : memM dvalue := do
  handle_memoryM MemPush
  let q ← handle_memoryM (Alloca pT (N.ofNat 1) none)
  handle_memoryM (Store pT q (vptr nullP))
  pure q

/-- LLVM2Lean: the same, storing `Ptr.null`'s fragments. -/
def nullL : Mem := ok do
  let (q, m) ← Mem.empty.pushFrame.alloca 8 8 false 0
  m.store (.ptr 0) (.val q) (.ptr (.val Ptr.null)) 8

/-- LLVM2Lean storing address `0` without provenance: 8 `.bits` bytes. -/
def nullLNoprov : Mem := ok do
  let (q, m) ← Mem.empty.pushFrame.alloca 8 8 false 0
  m.store (.ptr 0) (.val q) (.ptr (.noprov 0)) 8

abbrev μN : MemMap := MemMap.ofList [(N.ofNat 1, 1, Z.ofInt 8)] [(N.ofNat 1, 8)] []

theorem null_rel : MemRel μN (final nullV) nullL := (memRel?_sound (gs := []) (by decide +kernel)).1

theorem null_ptrBytesFrag : PtrBytesFrag μN (final nullV) nullL :=
  Equiv.Ops.PtrFragCanonRangeExamples.ptrBytesFrag?_sound (by decide +kernel)

theorem null_nullBytesFrag : NullBytesFrag μN (final nullV) nullL :=
  NullBytesFrag.of_ptrBytesFrag null_ptrBytesFrag

/-- `MemRel` holds against the provenance-free store too (`ByteRel.noprov`, `PtrRel.noprovNil`). -/
theorem nullNoprov_rel : MemRel μN (final nullV) nullLNoprov :=
  (memRel?_sound (gs := []) (by decide +kernel)).1

/-- A Vellvm pointer byte, read as data (`memory_byte` has no decidable equality). -/
def ptrByte? : Option (Vellvm.Semantics.MemoryBytes.memory_byte × Option N) → Option (VPtr × N × Option N)
  | some (.BYTE_Pointer p i, o) => some (p, i, o)
  | _ => none

theorem ptrByte?_eq {r : Option (Vellvm.Semantics.MemoryBytes.memory_byte × Option N)} {p : VPtr} {i : N}
    {o : Option N} (h : ptrByte? r = some (p, i, o)) : r = some (.BYTE_Pointer p i, o) := by
  unfold ptrByte? at h
  split at h
  · cases h; rfl
  · cases h

/-- Vellvm's byte 0 of the stored `null`, owned by allocation 1. -/
theorem nullV_byte : read_byte_raw_mem (memV (final nullV)) (Z.ofInt 8) =
    some (.BYTE_Pointer nullP (N.ofNat 0), some (N.ofNat 1)) :=
  ptrByte?_eq (by decide +kernel)

/-- **Mutation**: `NullBytesFrag` fails against the provenance-free store, while `MemRel` holds. -/
theorem not_nullBytesFrag_noprov : ¬ NullBytesFrag μN (final nullV) nullLNoprov := by
  intro h
  have hk : (nullLNoprov.meta? 1).map (fun k => decide (k.live = .alive)) = some true := by
    decide +kernel
  obtain ⟨k, hk1, hal⟩ : ∃ k, nullLNoprov.meta? 1 = some k ∧ k.live = .alive := by
    revert hk; cases nullLNoprov.meta? 1 <;> simp
  obtain ⟨q, j, as, hq⟩ := h (Z.ofInt 8) (N.ofNat 0) (N.ofNat 1) 1 (Z.ofInt 8) k nullV_byte
    (by decide +kernel) hk1 hal
  have hb : (match nullLNoprov.byteAt 1 ((Z.ofInt 8).toInt - (Z.ofInt 8).toInt).toNat with
      | .frag .. => true | _ => false) = false := by decide +kernel
  rw [hq] at hb; cases hb

/-- With `PtrBytesP PtrOkN` and `MemRel`, `PtrBytesFrag` fails there too (`ptrBytesFrag_of_PN`'s
`NullBytesFrag` premise is what decides it). -/
theorem not_ptrBytesFrag_noprov : ¬ PtrBytesFrag μN (final nullV) nullLNoprov :=
  fun h => not_nullBytesFrag_noprov (NullBytesFrag.of_ptrBytesFrag h)

end Equiv.Whole.MemF6InitF6Ptr.Examples
