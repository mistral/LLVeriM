import Equiv.Ops.PtrFragCanonPres
import Equiv.Ops.PtrRunExamples

/-!
# `PtrFragCanon` across a real `store ptr` (rule 6)

The states are `MemLoadExamples`' `ptrV` / `ptrL 0 0` (`p = alloca i32`, `q = alloca ptr`,
`store ptr p, q`), taken before the store (`preV`, `preL`).

* `pre_canon`: the invariant holds before the store (no fragment at all).
* `store_canon`: `PtrFragCanon.store_ptr` applies to the store with every hypothesis discharged.
  `hold` holds because no fragment of `p`'s LLVM2Lean pointer is in memory yet. Vellvm's store
  succeeds (through `store_agree`), and the invariant holds afterwards.
* Mutation (`null2_not_canon`): the side condition `hold` is needed.
  Store Vellvm's `(0, some [])` into one slot and `(0, none)` into another. Both are related to
  LLVM2Lean's block-0 null `⟨0, 0, []⟩` (`PtrRel.nullBlock`, `PtrRel.nullBlockWild`), and
  `MemRel` holds. But `PtrFragCanon` fails: one `q` has two Vellvm sources. At the second store,
  `hold` is false.
-/

namespace Equiv.Ops.PtrFragCanonPresExamples

open Equiv.Bridge Equiv.Ops Equiv.Ops.LoadExamples Equiv.Bridge.MemExamples Equiv.Ops.PtrRunExamples
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (handle_memoryM MemoryModelPrimitivesV read_byte_raw_mem)
open Vellvm.Semantics.Interfaces.Memory (memM initial_state)
open Vellvm.Semantics.LLVMEvents (MemPush Alloca Store Load)
open Vellvm.Syntax.DynamicTypes (dtyp)
open Vellvm.Semantics.DynamicValues (dvalue)
open LLVM2Lean.IR (Mem Ptr)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

private def i32 : dtyp := .DTYPE_Base (.DTYPE_I 32)
private def ptrT : dtyp := .DTYPE_Base .DTYPE_Pointer

/-- Before the store: `p = alloca i32` (allocation 1, address 4), `q = alloca ptr` (allocation 2,
address 8). -/
def preV : memM dvalue := do
  handle_memoryM MemPush
  let _ ← handle_memoryM (Alloca i32 (N.ofNat 1) none)
  handle_memoryM (Alloca ptrT (N.ofNat 1) none)

def preL : Mem := ok do
  let (_, m) ← Mem.empty.pushFrame.alloca 4 4 false 0
  let (_, m) ← m.alloca 8 8 false 0
  pure m

theorem pre_rel : MemRel μP (final preV) preL := (memRel?_sound (gs := []) (by decide +kernel)).1

/-- No fragment is in memory before the store. -/
theorem pre_noFrag : fragPairs μP (final preV) preL = [] := by decide +kernel

theorem pre_canon : PtrFragCanon μP (final preV) preL := ptrFragCanon?_sound (by decide +kernel)

/-- The stored pointer: Vellvm's `p`, LLVM2Lean's block 1 at offset 0. -/
abbrev pV : VPtr := (Z.ofInt 4, some [N.ofNat 1])
abbrev pL : Ptr := ⟨1, 0, []⟩

/-- LLVM2Lean's store gives `ptrL 0 0`. -/
theorem storeL : Mem.store preL (.ptr 0) (.val (blockPtr 2 (Z.ofInt 8) (Z.ofInt 8))) (.ptr (.val pL)) 8
    = .ok (ptrL 0 0) := by decide +kernel

/-- `store_agree` gives Vellvm's store succeeding. -/
theorem storeV : ∃ s', runMemE (handle_memoryM (Store ptrT (vptr (Z.ofInt 8, some [N.ofNat 2]))
    (.DVALUE_Base (.DVALUE_Pointer pV)))) (final preV) = .raise_ret (s', ()) := by
  have h := store_agree μP (final preV) preL pre_rel ptrT (.ptr 0) ⟨by decide +kernel, by decide +kernel⟩
    (by simp [ByteVecs]) (by decide) (by decide) (.DVALUE_Base (.DVALUE_Pointer pV)) (.ptr (.val pL)) (valRel?_sound (by decide +kernel))
    (by decide +kernel) (Z.ofInt 8) (N.ofNat 2) 2 (Z.ofInt 8) (by decide +kernel) (by decide +kernel) 8
    (accessOk_of _ _ _ _ _ _ _ rfl (by decide +kernel))
  rw [storeL] at h
  obtain ⟨⟨s', u⟩, hr, -⟩ := strict_val h
  exact ⟨s', by cases u; exact hr⟩

/-- **The instance**: `PtrFragCanon.store_ptr` on the real store, every hypothesis discharged. -/
theorem store_canon : ∃ s', runMemE (handle_memoryM (Store ptrT (vptr (Z.ofInt 8, some [N.ofNat 2]))
    (.DVALUE_Base (.DVALUE_Pointer pV)))) (final preV) = .raise_ret (s', ()) ∧
    PtrFragCanon μP s' (ptrL 0 0) := by
  obtain ⟨s', hr⟩ := storeV
  refine ⟨s', hr, PtrFragCanon.store_ptr μP (final preV) preL pre_rel pre_canon pV pL
    (ptrRel?_sound (by decide +kernel)) (fun x p' hf => ?_) (Z.ofInt 8) (N.ofNat 2) 2 (Z.ofInt 8)
    (by decide +kernel) (by decide +kernel) hr storeL⟩
  have := fragAt_mem hf
  rw [pre_noFrag] at this
  cases this

/-- After the store, the invariant has eight pairs to check (`ptr_canon` on `final ptrV`). -/
example : (fragPairs μP (final ptrV) (ptrL 0 0)).length = 8 := by decide +kernel

/-! ## Mutation: two Vellvm nulls with one LLVM2Lean null -/

def nullV : memM dvalue := do
  handle_memoryM MemPush
  let a ← handle_memoryM (Alloca ptrT (N.ofNat 1) none)
  let b ← handle_memoryM (Alloca ptrT (N.ofNat 1) none)
  handle_memoryM (Store ptrT a (.DVALUE_Base (.DVALUE_Pointer (Z.ofInt 0, some []))))
  handle_memoryM (Store ptrT b (.DVALUE_Base (.DVALUE_Pointer (Z.ofInt 0, none))))
  pure b

def nullL : Mem := ok do
  let (a, m) ← Mem.empty.pushFrame.alloca 8 8 false 0
  let (b, m) ← m.alloca 8 8 false 0
  let m ← m.store (.ptr 0) (.val a) (.ptr (.val ⟨0, 0, []⟩)) 8
  m.store (.ptr 0) (.val b) (.ptr (.val ⟨0, 0, []⟩)) 8

def tabN : List (N × Nat × Z) := [(N.ofNat 1, 1, Z.ofInt 8), (N.ofNat 2, 2, Z.ofInt 16)]
def sizeN : List (N × Nat) := [(N.ofNat 1, 8), (N.ofNat 2, 8)]
abbrev μN : MemMap := MemMap.ofList tabN sizeN []

/-- `MemRel` holds: each Vellvm null is related to LLVM2Lean's block-0 null. -/
theorem null_rel : MemRel μN (final nullV) nullL := (memRel?_sound (gs := []) (by decide +kernel)).1

/-- **`PtrFragCanon` fails**, so `MemRel` alone does not give it: `hold` is a real hypothesis. -/
theorem null2_not_canon : ptrFragCanon? μN (final nullV) nullL = false := by decide +kernel

/-- Both stores wrote fragments: sixteen pairs, with two different Vellvm pointers. -/
example : (fragPairs μN (final nullV) nullL).length = 16 := by decide +kernel

end Equiv.Ops.PtrFragCanonPresExamples
