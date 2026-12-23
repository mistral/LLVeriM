import Equiv.Sim.InstrF6Mem
import Equiv.Ops.PtrFragCanonRangeExamples

/-!
# `load_valNoprov6` on real pairs of states (rule 6)

* **Instance**: `MemLoadExamples`' `store ptr p, q; load ptr q` (`ptrV`, `ptrL 0 0`, `μP`). Every
  premise of `load_valNoprov6` holds (`load_valNoprov6_ptr`): `MemRel` (`ptr_rel0`),
  `PtrBytesFrag` (`ptrBytesFrag_ptr`), `PtrLeavesOne` (from `ptr_run`), the block facts and
  LLVM2Lean's load result, the pointer `⟨1, 0, []⟩`.
* **Mutation**: Vellvm stores the provenance-free pointer `(4, some [])` at `q`. LLVM2Lean stores
  the same address without provenance (`.noprov 4`), so its bytes are `.bits` (`ByteRel.noprov`).
  `MemRel` still holds (`nil_rel`), the bytes are still one pointer's (`nil_one`), and every other
  premise holds as well. Only `PtrBytesFrag` fails (`not_ptrBytesFrag_nil`), and the conclusion
  fails too: the `ptr` load returns `.noprov 4` (`nil_load`, `valNoprov = true`). So `hPF` is
  needed.
-/

namespace Equiv.Sim.InstrF6LoadNoprovExamples

open Equiv.Bridge Equiv.Ops Equiv.Ops.LoadExamples Equiv.Bridge.MemExamples
open Equiv.Ops.PtrFragCanonRangeExamples
open Equiv.Sim.InstrF6Mem (PtrLeavesOne)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (handle_memoryM MemoryModelPrimitivesV read_byte_raw_mem)
open Vellvm.Semantics.Interfaces.Memory (memM)
open Vellvm.Semantics.LLVMEvents (MemPush Alloca Store)
open Vellvm.Syntax.DynamicTypes (dtyp)
open Vellvm.Semantics.DynamicValues (dvalue)
open LLVM2Lean.IR (Mem)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- One pointer's eight bytes in order at `addr` (`PtrRun`) give `PtrLeavesOne` at `ptr`. -/
theorem ptrLeavesOne_of_run {σ : VState} {addr : Z} {p : VPtr} (h : PtrRun (memV σ) addr p) :
    PtrLeavesOne σ (.DTYPE_Base .DTYPE_Pointer) addr := by
  intro o ho bs hbs
  simp only [Equiv.Whole.F6.ptrOffs, List.mem_singleton] at ho
  subst ho
  have h0 : ((0 : N).toNat : Int) = 0 := rfl
  simp only [h0, Int.add_zero] at hbs
  obtain ⟨bs', hbs', hl, hbi⟩ := Equiv.Sim.InstrF6Load.mapM_some_of
    (fun j : Nat => (read_byte_raw_mem (memV σ) (Z.ofInt (addr.toInt + j))).map Prod.fst)
    (List.range 8) (by
      intro x hx
      obtain ⟨y, hy⟩ := h x (List.mem_range.mp hx)
      exact ⟨.BYTE_Pointer p (N.ofNat x), by simp [hy]⟩)
  have he : bs = bs' := Option.some.inj (hbs.symm.trans hbs')
  subst he
  refine ⟨p, List.ext_getElem (by simpa using hl) fun j h1 h2 => ?_⟩
  have hj : j < 8 := by simpa using h2
  obtain ⟨y, hy⟩ := h j hj
  have := hbi j (by simpa using hj) h1
  simp only [List.getElem_range, hy, Option.map_some, Option.some.injEq] at this
  simp [← this]

/-- The block of `q` in both `ptrL 0 0` and `nilL` (below): alive, 8 bytes. -/
theorem meta2 (m : Mem) (h : (m.meta? 2).map (fun k => decide (k.live = .alive)) = some true) :
    ∃ k, m.meta? 2 = some k ∧ k.live = .alive := by
  revert h; cases m.meta? 2 <;> simp

/-! ## Instance -/

/-- **Instance**: every premise of `load_valNoprov6` holds at `ptrV`'s `load ptr q`. -/
theorem load_valNoprov6_ptr :
    Equiv.Whole.RelF3.valNoprov (.ptr (.val ⟨1, 0, []⟩)) = false := by
  obtain ⟨k, hk, hal⟩ := meta2 (ptrL 0 0) (by decide +kernel)
  exact Equiv.Sim.InstrF6LoadNoprov.load_valNoprov6 ptr_rel0 ptrBytesFrag_ptr TyRel.ptr
    (by decide) (ptrLeavesOne_of_run ptr_run) (by decide +kernel : μP.ι.blockOf (N.ofNat 2) = some (2, Z.ofInt 8))
    hk hal (fun _ => rfl) (by decide +kernel) (by decide +kernel) (a := 8) (by decide +kernel)

/-! ## Mutation: a provenance-free pointer stored as bits -/

private def ptrTy : dtyp := .DTYPE_Base .DTYPE_Pointer
private def i32Ty : dtyp := .DTYPE_Base (.DTYPE_I 32)

/-- Vellvm: `p = alloca i32`, `q = alloca ptr`, `store ptr (4, nil provenance), q`. -/
def nilV : memM dvalue := do
  handle_memoryM MemPush
  let _ ← handle_memoryM (Alloca i32Ty (N.ofNat 1) none)
  let q ← handle_memoryM (Alloca ptrTy (N.ofNat 1) none)
  handle_memoryM (Store ptrTy q (.DVALUE_Base (.DVALUE_Pointer (Z.ofInt 4, some []))))
  pure q

/-- LLVM2Lean: the same blocks, `q` holding the address 4 without provenance (`.bits`). -/
def nilL : Mem := ok do
  let (_, m) ← Mem.empty.pushFrame.alloca 4 4 false 0
  let (q, m) ← m.alloca 8 8 false 0
  m.store (.ptr 0) (.val q) (.ptr (.noprov (BitVec.ofNat 64 4) none false)) 8

/-- `MemRel` holds: Vellvm's `(4, some [])` bytes against LLVM2Lean's `.bits` (`ByteRel.noprov`). -/
theorem nil_rel : MemRel μP (final nilV) nilL := (memRel?_sound (gs := []) (by decide +kernel)).1

/-- Whether a Vellvm byte is the `j`-th fragment of a pointer at `a` with provenance `[]`. -/
def isNilPtrByte (a : Int) (j : Nat) : Vellvm.Semantics.MemoryBytes.memory_byte → Bool
  | .BYTE_Pointer (x, some []) i => x.toInt == a && i.toNat == j
  | _ => false

theorem isNilPtrByte_eq {a : Int} {j : Nat} {mb : Vellvm.Semantics.MemoryBytes.memory_byte}
    (h : isNilPtrByte a j mb = true) : mb = .BYTE_Pointer (Z.ofInt a, some []) (N.ofNat j) := by
  unfold isNilPtrByte at h
  split at h
  · rename_i x i
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hx, hi⟩ := h
    rw [← hx, ← hi, Equiv.Bridge.Num.Z_ofInt_toInt, Equiv.Bridge.Num.N_ofNat_toNat]
  · cases h

/-- Vellvm's eight bytes at `q` are one pointer's, `(4, some [])`. -/
theorem nil_run : PtrRun (memV (final nilV)) (Z.ofInt 8) (Z.ofInt 4, some []) := by
  have h : (List.range 8).all (fun j => (Vellvm.Utils.IntMaps.IM.elements (memV (final nilV))).any
      (fun e => e.1 == Z.ofInt (8 + j) && isNilPtrByte 4 j e.2.1)) = true := by
    decide +kernel
  intro j hj
  have := List.all_eq_true.1 h j (List.mem_range.2 hj)
  obtain ⟨⟨a, mb, o⟩, hm, he⟩ := List.any_eq_true.1 this
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  obtain ⟨rfl, he⟩ := he
  rw [isNilPtrByte_eq he] at hm
  refine ⟨o, ?_⟩
  exact (Std.TreeMap.mem_toList_iff_getElem?_eq_some
    (t := ((memV (final nilV)) : Std.TreeMap Vellvm.Utils.IntMaps.IM.key _ Vellvm.Utils.IntMaps.IM.cmp))).mp
    (by rw [show (Z.ofInt 8).toInt = 8 from rfl]; exact hm)

/-- `PtrLeavesOne` holds at the mutation: one pointer's bytes, so `¬ BadPtrMix`'s arm 1 is met. -/
theorem nil_one : PtrLeavesOne (final nilV) (.DTYPE_Base .DTYPE_Pointer) (Z.ofInt 8) :=
  ptrLeavesOne_of_run nil_run

/-- LLVM2Lean's `load ptr q` returns the provenance-free address. -/
theorem nil_load : Mem.loadU nilL (.ptr 0) (.val (blockPtr 2 (Z.ofInt 8) (Z.ofInt 8))) 8 =
    .ok (.ptr (.noprov (BitVec.ofNat 64 4) none false none)) := by decide +kernel

/-- **The mutation fails `PtrBytesFrag`**: Vellvm's pointer bytes in a mapped, alive block face
LLVM2Lean's `.bits`, not fragments. -/
theorem not_ptrBytesFrag_nil : ¬ PtrBytesFrag μP (final nilV) nilL := fun h =>
  absurd (ptrBytesFrag?_complete h) (by decide +kernel)

/-- **`hPF` is needed**: at the mutation every other premise of `load_valNoprov6` holds and the
loaded value has a `noprov` leaf. -/
theorem nil_needs_hPF :
    MemRel μP (final nilV) nilL ∧ ¬ PtrBytesFrag μP (final nilV) nilL ∧
    PtrLeavesOne (final nilV) (.DTYPE_Base .DTYPE_Pointer) (Z.ofInt 8) ∧
    μP.ι.blockOf (N.ofNat 2) = some (2, Z.ofInt 8) ∧
    (∃ k, nilL.meta? 2 = some k ∧ k.live = .alive) ∧ (∀ o, μP.pad 2 o = false) ∧
    (0 ≤ (Z.ofInt 8).toInt - (Z.ofInt 8).toInt ∧ (Z.ofInt 8).toInt - (Z.ofInt 8).toInt < 2 ^ 64) ∧
    (blockPtr 2 (Z.ofInt 8) (Z.ofInt 8)).off.toNat + (LLVM2Lean.IR.Ty.ptr 0).storeSize ≤ μP.size (N.ofNat 2) ∧
    (∃ w, Mem.loadU nilL (.ptr 0) (.val (blockPtr 2 (Z.ofInt 8) (Z.ofInt 8))) 8 = .ok w ∧
      Equiv.Whole.RelF3.valNoprov w = true) :=
  ⟨nil_rel, not_ptrBytesFrag_nil, nil_one, by decide +kernel, meta2 nilL (by decide +kernel),
    fun _ => rfl, by decide +kernel, by decide +kernel, ⟨_, nil_load, rfl⟩⟩

end Equiv.Sim.InstrF6LoadNoprovExamples
