import Equiv.Ops.MemInvInit
import Equiv.Ops.MemInitStore
import Equiv.Ops.MemAllocaExamples

/-!
# `MemInv` at the program entry on real states (rule 6)

* `memInv_empty` is the base: Vellvm's `initial_state` against `Mem.empty`.
* `MemInv.alloc_global` applies from there to the first allocations of `gep2.ll`'s module
  initialisation: `@main`'s code block (Vellvm's pointer-sized `alloca ptr` against LLVM2Lean's
  `allocFunc`, a `.func` block of size 0) and `@tmp` (`alloca [5 x i64]` against `allocGlobal 40
  16`). The LLVM2Lean allocations are decided by the kernel.
* Mutation: a global block of 32 bytes for `[5 x i64]`'s 40 is outside `hsize` (Vellvm's bytes
  would have no LLVM2Lean byte), and on the states themselves `memRel?` is false.
* **A global's allocation, then its initialiser** (`MemInv.alloc_global_ext`, then
  `MemInv.init_store`), chained from the empty states:
  * `tmp_init`: gep2's `@tmp = global [5 x i64] [1, 2, 3, 4, 5]`;
  * `agg_init`: global.ll's `@aggregate = global { i32, [2 x i8] } { 7, c"hi" }`, whose bytes 6
    and 7 are padding: poison in Vellvm, zero in LLVM2Lean (`encodeInit`), related through the
    module's padding table (D-0027). Mutation: without the table, `hpad` fails.
* gep2's whole initialisation ending at `MemAllocaExamples.sPre`/`mPre` needs loop composition:
  the two sides allocate in different orders (Vellvm: `@main`'s slot, then `@tmp`; LLVM2Lean:
  `@tmp`, block 1, then `@main`'s code block, block 2), so step-by-step pairing cannot reach
  `mPre`'s numbering.
-/

namespace Equiv.Ops.MemInvInitExamples

open Equiv.Bridge Equiv.Ops Equiv.Ops.MemAllocaExamples
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (handle_memoryM MemoryModelPrimitivesV)
open Vellvm.Semantics.Interfaces.Memory (initial_state)
open Vellvm.Semantics.LLVMEvents (Alloca)
open LLVM2Lean.IR (Mem)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- gep2's padding table: `@tmp : [5 x i64]` has none. -/
def gep2Pad : LLVM2Lean.IR.BlockId → Nat → Bool := fun _ _ => false

private def arr5 : Vellvm.Syntax.DynamicTypes.dtyp := .DTYPE_Array false (N.ofNat 5) i64

/-- `@main`'s code block: Vellvm's `alloca ptr` against LLVM2Lean's `allocFunc 0`. -/
theorem main_func :
    ∃ s' v μ', runMemE (handle_memoryM (Alloca ptrT (N.ofNat 1) none)) initial_state =
        .raise_ret (s', v) ∧ (MemMap.empty gep2Pad).Le μ' ∧
        MemInv μ' s' (Mem.empty.allocFunc 0 |>.toOption.get!).2 ∧
        ValRel μ'.ι ptrT v (.ptr (.val (Mem.empty.allocFunc 0 |>.toOption.get!).1)) :=
  MemInv.alloc_global (MemMap.empty gep2Pad) initial_state Mem.empty (memInv_empty gep2Pad) rfl ptrT (N.ofNat 1) none
    rfl (size := 0) (al := 1) (c := 0) (u := false) (l := false) (sp := 0) (r := .all)
    (by decide +kernel) (Or.inr (Or.inr rfl)) (Or.inr rfl)

/-- `@tmp = global [5 x i64]`: Vellvm's `alloca [5 x i64]` against `allocGlobal 40 16`. -/
theorem tmp_global :
    ∃ s' v μ', runMemE (handle_memoryM (Alloca arr5 (N.ofNat 1) none)) initial_state =
        .raise_ret (s', v) ∧ (MemMap.empty gep2Pad).Le μ' ∧
        MemInv μ' s' (Mem.empty.allocGlobal 40 16 false 0 |>.toOption.get!).2 ∧
        ValRel μ'.ι ptrT v (.ptr (.val (Mem.empty.allocGlobal 40 16 false 0 |>.toOption.get!).1)) :=
  MemInv.alloc_global (MemMap.empty gep2Pad) initial_state Mem.empty (memInv_empty gep2Pad) rfl arr5 (N.ofNat 1) none
    rfl (size := 40) (al := 16) (c := 0) (u := false) (l := false) (sp := 0) (r := .all)
    (by decide +kernel) (Or.inl rfl) (Or.inl (by decide +kernel))

/-- Mutation: a 32-byte global block for `[5 x i64]` violates `hsize`. -/
example : ¬ ((N.ofNat 1).toNat *
    (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp arr5).toNat ≤ 32 ∨
      (LLVM2Lean.IR.Kind.global : LLVM2Lean.IR.Kind) = .func) := by decide +kernel

/-- Mutation, on the states (N2): Vellvm's `alloca [5 x i64]` against a 32-byte global block.
Vellvm's bytes 32..39 have no LLVM2Lean byte, so `MemRel` fails; with 40 bytes it holds. -/
example : memRel? [(N.ofNat 1, 1, Z.ofInt 8)] [(N.ofNat 1, 40)] [] []
    (Equiv.Bridge.MemExamples.final (handle_memoryM (Alloca arr5 (N.ofNat 1) none)))
    (Mem.empty.allocGlobal 32 16 false 0 |>.toOption.get!).2 = false := by decide +kernel
example : memRel? [(N.ofNat 1, 1, Z.ofInt 8)] [(N.ofNat 1, 40)] [] []
    (Equiv.Bridge.MemExamples.final (handle_memoryM (Alloca arr5 (N.ofNat 1) none)))
    (Mem.empty.allocGlobal 40 16 false 0 |>.toOption.get!).2 = true := by decide +kernel

/-! ### A global's allocation, then its initialiser store -/

section InitStore
open Vellvm.Semantics.LLVMEvents (Store)
open Vellvm.Syntax.DynamicTypes (dtyp)
open Vellvm.Semantics.DynamicValues (dvalue)
open LLVM2Lean.IR (Ty Val)

private def ivw (w : positive) (n : Int) : dvalue :=
  .DVALUE_Base (.DVALUE_I w (Vellvm.Numeric.Integers.repr w (Z.ofInt n)))

/-- `@tmp`'s block in LLVM2Lean. -/
def rT := (Mem.empty.allocGlobal 40 16 false 0).toOption.get!
private def arr5L : Ty := .arr 5 (.int 64)
private def tmpV : dvalue := .DVALUE_Array false [ivw 64 1, ivw 64 2, ivw 64 3, ivw 64 4, ivw 64 5]
private def tmpW : Val := .agg ([1, 2, 3, 4, 5].map fun x => .int 64 (.val (BitVec.ofNat 64 x)))

/-- **gep2's `@tmp`**: allocated, then initialised; `MemInv` holds after both. -/
theorem tmp_init : ∃ s1 s2 v μ m2,
    runMemE (handle_memoryM (Alloca arr5 (N.ofNat 1) none)) initial_state = .raise_ret (s1, v) ∧
    runMemE (handle_memoryM (Store arr5 v tmpV)) s1 = .raise_ret (s2, ()) ∧
    rT.2.initGlobal rT.1.blk arr5L tmpW = .ok m2 ∧ (MemMap.empty gep2Pad).Le μ ∧ MemInv μ s2 m2 := by
  obtain ⟨s1, aid, addr, hr, haid, hvo, -, hinv⟩ := MemInv.alloc_global_ext (MemMap.empty gep2Pad)
    initial_state Mem.empty (memInv_empty gep2Pad) rfl arr5 (N.ofNat 1) none rfl
    (q := rT.1) (m' := rT.2) (size := 40) (al := 16) (c := 0) (u := false) (l := false) (sp := 0)
    (r := .all) (by decide +kernel) (Or.inl rfl) (Or.inl (by decide +kernel))
  have hsz : (N.ofNat 1).toNat * (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp arr5).toNat
      = arr5L.storeSize := by decide +kernel
  rw [hsz] at hinv
  obtain ⟨s2, m2, h2, h3, h4⟩ := MemInv.init_store _ s1 rT.2 hinv arr5 arr5L
    ⟨by decide +kernel, by decide +kernel⟩ (by simp [arr5L, ByteVecs]) (by decide +kernel)
    tmpV tmpW (valRel?_sound (by rfl)) (by decide +kernel) aid rT.1.blk addr (by simp [MemMap.extend])
    (k := (rT.2.meta? rT.1.blk).getD LLVM2Lean.IR.BlockMeta.null) (by decide +kernel)
    (by decide +kernel) (.inl (by decide +kernel)) (by simp [MemMap.extend]) (by decide +kernel)
    (fun i hi hp => by
      have : ∀ i < arr5L.storeSize, arr5L.isPad i = false := by decide +kernel
      rw [this i hi] at hp; cases hp)
  exact ⟨s1, s2, _, _, m2, hr, h2, h3, MemMap.le_extend haid hvo _ _ _, h4⟩

private def i32 : dtyp := .DTYPE_Base (.DTYPE_I 32)
private def i8 : dtyp := .DTYPE_Base (.DTYPE_I 8)
private def aggT : dtyp := .DTYPE_Struct false [i32, .DTYPE_Array false (N.ofNat 2) i8]
private def aggL : Ty := .struct false [.int 32, .arr 2 (.int 8)]
private def aggV : dvalue := .DVALUE_Struct false [ivw 32 7, .DVALUE_Array false [ivw 8 104, ivw 8 105]]
private def aggW : Val := .agg [.int 32 (.val 7), .agg [.int 8 (.val 104), .int 8 (.val 105)]]
/-- The module's padding table: `@aggregate` (block 1 here) has padding bytes 6 and 7. -/
def aggPad : LLVM2Lean.IR.BlockId → Nat → Bool := fun b o => b == 1 && (o == 6 || o == 7)
/-- `@aggregate`'s block in LLVM2Lean. -/
def rA := (Mem.empty.allocGlobal 8 4 false 0).toOption.get!

/-- The padding is real: LLVM2Lean's initialiser writes zero at bytes 6 and 7, where Vellvm's
serialisation has poison. -/
example : (List.range 8).filter aggL.isPad = [6, 7] := by decide +kernel
example : ((rA.2.initGlobal rA.1.blk aggL aggW).toOption.map
    fun m => m.readBytes rA.1.blk 6 2) = some [.bits 0 0, .bits 0 0] := by decide +kernel

/-- **A padded global** (global.ll's `@aggregate`): allocated, then initialised; `MemInv` holds
after both, Vellvm's poison padding against LLVM2Lean's zero through the padding table. -/
theorem agg_init : ∃ s1 s2 v μ m2,
    runMemE (handle_memoryM (Alloca aggT (N.ofNat 1) none)) initial_state = .raise_ret (s1, v) ∧
    runMemE (handle_memoryM (Store aggT v aggV)) s1 = .raise_ret (s2, ()) ∧
    rA.2.initGlobal rA.1.blk aggL aggW = .ok m2 ∧ (MemMap.empty aggPad).Le μ ∧ MemInv μ s2 m2 := by
  obtain ⟨s1, aid, addr, hr, haid, hvo, -, hinv⟩ := MemInv.alloc_global_ext (MemMap.empty aggPad)
    initial_state Mem.empty (memInv_empty aggPad) rfl aggT (N.ofNat 1) none rfl
    (q := rA.1) (m' := rA.2) (size := 8) (al := 4) (c := 0) (u := false) (l := false) (sp := 0)
    (r := .all) (by decide +kernel) (Or.inl rfl) (Or.inl (by decide +kernel))
  have hsz : (N.ofNat 1).toNat * (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp aggT).toNat
      = aggL.storeSize := by decide +kernel
  rw [hsz] at hinv
  obtain ⟨s2, m2, h2, h3, h4⟩ := MemInv.init_store _ s1 rA.2 hinv aggT aggL
    ⟨by decide +kernel, by decide +kernel⟩ (by simp [aggL, ByteVecs, ByteVecsList]) (by decide +kernel)
    aggV aggW (valRel?_sound (by rfl)) (by decide +kernel) aid rA.1.blk addr (by simp [MemMap.extend])
    (k := (rA.2.meta? rA.1.blk).getD LLVM2Lean.IR.BlockMeta.null) (by decide +kernel)
    (by decide +kernel) (.inl (by decide +kernel)) (by simp [MemMap.extend]) (by decide +kernel)
    (fun i hi hp => by
      simp only [MemMap.extend]
      have : ∀ i < aggL.storeSize, aggL.isPad i = true → aggPad rA.1.blk i = true := by decide +kernel
      exact this i hi hp)
  exact ⟨s1, s2, _, _, m2, hr, h2, h3, MemMap.le_extend haid hvo _ _ _, h4⟩

/-- Mutation: without the padding table (`gep2Pad`, none), `init_store`'s `hpad` fails at
`@aggregate`'s byte 6. -/
example : ¬ (∀ i < aggL.storeSize, aggL.isPad i = true → gep2Pad rA.1.blk i = true) := by
  intro h; have := h 6 (by decide +kernel) (by decide +kernel); cases this

end InitStore

end Equiv.Ops.MemInvInitExamples
