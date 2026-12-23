import Equiv.Sim.InstrF6LoadNoprovExamples
import Equiv.Whole.RelF6Examples
import Equiv.Whole.RelF3Excused

/-!
# Rule 6 for `InstrF6Mem`'s load/store premises

`PtrLeavesOne`'s instance is already in
`InstrF6LoadNoprovExamples` (`ptrLeavesOne_of_run`, `nil_one`).

* **`memTyD6`**: true at `ptr` (`memTyD6_ptr`) and `{i32, ptr}` (`memTyD6_i32_ptr`). False at a
  vector of `ptr` (`not_memTyD6_vecPtr`) and at the empty struct (`not_memTyD6_empty`).
* **`PtrLeavesOne` mutation** (`not_one_int`): the shape of `foreign_int.ll` / `nullpun.ll`. Vellvm
  stores `i64 4` into an 8-byte slot (`intV`), and then a `load ptr` from it reads eight integer
  bytes, which are not one pointer's (`OnePtrBytes`). So the premise fails exactly where
  `¬ BadPtrMix`'s arm 2 (`BadIntPtrLoad`) fires.
* **`hfrag` mutation** (`not_hfrag_uL`, `uL_concl_fails`): the arm-2 shape of `unnamed_load`.
  LLVM2Lean's `uL` stores a pointer to an `unnamed_addr` constant (block 1) into a stack slot
  (block 2), and the program then loads it back as `i64`. The slot's first byte is a fragment of the
  `unnamed` block, so `hfrag` fails. `load_core6`'s conclusion fails too, whatever Vellvm does:
  LLVM2Lean refuses the load (`unsupported`, `Fixed.loadRefusal`'s `leafHidesAddr`), so the `Strict`
  disjunct is impossible, and the other disjunct needs `dt = ptr`. This mutation is on LLVM2Lean's
  side only: it does not build the paired `MemF6` state.

* **`StackAt` mutation** (`not_stackAt_dead`): the load's `hnex` route
  (`ExcusedF6.load_excused_bad4`) reads `StackAt` at the address operand from the walk's liveness
  (`LivePtr4` / `¬ BadDangling`). At the popped frame of
  `RelF6Examples.stackSized_dead` (allocation 3 at a dead 4-byte stack block, which satisfies
  `StackSized`), `StackAt` fails for any local holding a pointer to allocation 3, at any position.
  So the liveness fact is needed, not implied by the block being mapped and sized.

Still open: a whole-premise instance of `load_core6` / `store_core6` (every premise,
`MemF6` included, at one pair of states).
-/

namespace Equiv.Sim.InstrF6MemExamples

open Equiv.Sim.InstrF6Mem (memTyD6 PtrLeavesOne)
open Equiv.Bridge.MemExamples (final ok)
open Equiv.Ops (memV)
open Vellvm.Syntax.DynamicTypes (dtyp)
open Vellvm.Semantics.DynamicValues (dvalue)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (handle_memoryM MemoryModelPrimitivesV read_byte_raw_mem)
open Vellvm.Semantics.Interfaces.Memory (memM)
open Vellvm.Semantics.LLVMEvents (MemPush Alloca Store Load)
open LLVM2Lean.IR (Mem)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-! ## `memTyD6` -/

theorem memTyD6_ptr : memTyD6 (.DTYPE_Base .DTYPE_Pointer) = true := by decide

theorem memTyD6_i32_ptr :
    memTyD6 (.DTYPE_Struct false [.DTYPE_Base (.DTYPE_I 32), .DTYPE_Base .DTYPE_Pointer]) = true := by
  decide

/-- A vector of `ptr` (`<2 x ptr>`) is not an F6 memory type: only integer vectors are. -/
theorem not_memTyD6_vecPtr : memTyD6 (.DTYPE_Array true (N.ofNat 2) (.DTYPE_Base .DTYPE_Pointer)) = false := by
  decide

/-- The empty struct has size 0 (D-0044). -/
theorem not_memTyD6_empty : memTyD6 (.DTYPE_Struct false []) = false := by decide

/-! ## `PtrLeavesOne` mutation: a `load ptr` over integer bytes -/

def i64T : dtyp := .DTYPE_Base (.DTYPE_I 64)

/-- Vellvm: `p = alloca i64` (allocation 1 at address 8), `store i64 4, p`. -/
def intV : memM dvalue := do
  handle_memoryM MemPush
  let p ← handle_memoryM (Alloca i64T (N.ofNat 1) none)
  handle_memoryM (Store i64T p (.DVALUE_Base (.DVALUE_I 64 (Vellvm.Numeric.Integers.repr 64 (Z.ofInt 4)))))
  pure p

/-- Whether a Vellvm byte is not a pointer fragment. -/
def notPtrB : Vellvm.Semantics.MemoryBytes.memory_byte → Bool
  | .BYTE_Pointer _ _ => false
  | _ => true

/-- Vellvm's eight bytes at `p` are present and none is a pointer fragment. -/
theorem int_bytes : (List.range 8).all (fun j => (Vellvm.Utils.IntMaps.IM.elements (memV (final intV))).any
      (fun e => e.1 == Z.ofInt (8 + j) && notPtrB e.2.1)) = true := by
  decide +kernel

/-- **Mutation**: `PtrLeavesOne` fails for a `load ptr` from `p`. Its eight bytes are an integer's. -/
theorem not_one_int : ¬ PtrLeavesOne (final intV) (.DTYPE_Base .DTYPE_Pointer) (Z.ofInt 8) := by
  have hread : ∀ j : Nat, j < 8 → ∃ y, read_byte_raw_mem (memV (final intV))
      (Z.ofInt ((Z.ofInt 8).toInt + (j : Nat))) = some y ∧ notPtrB y.1 = true := by
    intro j hj
    have := List.all_eq_true.1 int_bytes j (List.mem_range.2 hj)
    obtain ⟨⟨a, mb, o⟩, hm, he⟩ := List.any_eq_true.1 this
    simp only [Bool.and_eq_true, beq_iff_eq] at he
    obtain ⟨rfl, he⟩ := he
    refine ⟨(mb, o), ?_, he⟩
    exact (Std.TreeMap.mem_toList_iff_getElem?_eq_some
      (t := ((memV (final intV)) : Std.TreeMap Vellvm.Utils.IntMaps.IM.key _ Vellvm.Utils.IntMaps.IM.cmp))).mp
      (by rw [show (Z.ofInt 8).toInt = 8 from rfl]; exact hm)
  intro h
  obtain ⟨bs, hbs, -, hbi⟩ := Equiv.Sim.InstrF6Load.mapM_some_of
    (fun j : Nat => (read_byte_raw_mem (memV (final intV))
      (Z.ofInt ((Z.ofInt 8).toInt + ((0 : N).toNat : Int) + j))).map Prod.fst)
    (List.range 8) (by
      intro x hx
      obtain ⟨y, hy, -⟩ := hread x (List.mem_range.mp hx)
      exact ⟨y.1, by simp [hy]⟩)
  obtain ⟨pp, rfl⟩ := h 0 (by simp [Equiv.Whole.F6.ptrOffs]) _ hbs
  obtain ⟨y, hy, hn⟩ := hread 0 (by decide)
  have := hbi 0 (by simp) (by simp)
  simp only [List.getElem_range, List.getElem_map] at this
  simp at this
  obtain ⟨x, hx⟩ := this
  have hy' : read_byte_raw_mem (memV (final intV)) (Z.ofInt (Z.ofInt 8).toInt) = some y := by
    simpa using hy
  rw [hy'] at hx
  cases hx
  simp [notPtrB] at hn

/-! ## `hfrag` mutation: an `i64` load of a pointer to an `unnamed_addr` constant -/

/-- LLVM2Lean: `@g = unnamed_addr constant i32` (block 1), `%s = alloca ptr` (block 2 at 32),
`store ptr @g, ptr %s`. -/
def uL : Mem := ok do
  let (g, m) ← Mem.empty.allocGlobal 4 4 true 0 true
  let (q, m) ← m.pushFrame.alloca 8 8 false 0
  m.store (.ptr 0) (.val q) (.ptr (.val g)) 8

theorem uL_unnamed : uL.unnamedAt 1 = true := by decide +kernel

theorem uL_frag : uL.byteAt 2 ((Equiv.Ops.blockPtr 2 (Z.ofInt 32) (Z.ofInt 32)).off.toNat + 0) =
    .frag ⟨1, 0, []⟩ 0 0 := by decide +kernel

/-- **`hfrag` fails** at `load i64, ptr %s`: the slot's first byte is a fragment of the `unnamed`
block 1. -/
theorem not_hfrag_uL (μ : Equiv.Bridge.MemMap) :
    ¬ ((.DTYPE_Base (.DTYPE_I 64) : dtyp) ≠ .DTYPE_Base .DTYPE_Pointer →
      ∀ i < (LLVM2Lean.IR.Ty.int 64).storeSize, ∀ q j as,
      uL.byteAt 2 ((Equiv.Ops.blockPtr 2 (Z.ofInt 32) (Z.ofInt 32)).off.toNat + i) = .frag q j as →
      uL.unnamedAt q.blk = false ∧
      ∀ aid' base', μ.ι.blockOf aid' = some (q.blk, base') → ¬ Equiv.Whole.RelF6.ArgvAid aid') := by
  intro h
  have := (h (by decide) 0 (by decide) _ _ _ uL_frag).1
  rw [uL_unnamed] at this
  cases this

/-- Whether an LLVM2Lean result is an `unsupported` refusal. -/
def unsup? {X : Type} : Except LLVM2Lean.IR.Outcome X → Bool
  | .error (.unsupported _) => true
  | _ => false

theorem uL_unsup :
    unsup? (Mem.loadU uL (.int 64) (.val (Equiv.Ops.blockPtr 2 (Z.ofInt 32) (Z.ofInt 32))) 8) = true := by
  decide +kernel

/-- LLVM2Lean refuses `load i64, ptr %s` (`Fixed.loadRefusal`: the bytes hide an `unnamed_addr`
object's address). -/
theorem uL_load_err : ∃ s, Mem.loadU uL (.int 64) (.val (Equiv.Ops.blockPtr 2 (Z.ofInt 32) (Z.ofInt 32))) 8 =
    .error (.unsupported s) := by
  have h := uL_unsup
  revert h
  cases Mem.loadU uL (.int 64) (.val (Equiv.Ops.blockPtr 2 (Z.ofInt 32) (Z.ofInt 32))) 8 with
  | ok _ => simp [unsup?]
  | error e => cases e <;> simp [unsup?]

theorem strict_unsup {X Y : Type} {R : Equiv.Bridge.VState × X → Y × Mem → Prop} {r} {s : String} :
    ¬ Equiv.Ops.MemResultRel.Strict R r (.error (.unsupported s)) := fun h => by cases h

/-- **`load_core6`'s conclusion fails** at the `hfrag` mutation, for every map, Vellvm state and
allocation. The `Strict` disjunct meets LLVM2Lean's refusal, and the second disjunct needs
`dt = ptr`. -/
theorem uL_concl_fails (μ : Equiv.Bridge.MemMap) (σ : Equiv.Bridge.VState) (aid : N) :
    ¬ (Equiv.Ops.MemResultRel.Strict
        (fun (s', v) (w, m') => s' = σ ∧ m' = uL ∧ Equiv.Bridge.ValRel μ.ι (.DTYPE_Base (.DTYPE_I 64)) v w)
        (Equiv.Ops.runMemE (handle_memoryM (Load (.DTYPE_Base (.DTYPE_I 64))
          (Equiv.Ops.vptr (Z.ofInt 32, some [aid])))) σ)
        ((Mem.loadU uL (.int 64) (.val (Equiv.Ops.blockPtr 2 (Z.ofInt 32) (Z.ofInt 32))) 8).map (·, uL)) ∨
      (∀ dtb, (.DTYPE_Base (.DTYPE_I 64) : dtyp) = .DTYPE_Base dtb → dtb = .DTYPE_Pointer) ∧
      LLVM2Lean.IR.Fixed.loadRefusal uL.fixedOf (.int 64)
        (uL.readBytes 2 (Equiv.Ops.blockPtr 2 (Z.ofInt 32) (Z.ofInt 32)).off.toNat 8) ≠ none ∧
      Equiv.Ops.MemResultRel
        (fun (s', v) (w, m') => s' = σ ∧ m' = uL ∧ Equiv.Bridge.ValRel μ.ι (.DTYPE_Base (.DTYPE_I 64)) v w)
        (Equiv.Ops.runMemE (handle_memoryM (Load (.DTYPE_Base (.DTYPE_I 64))
          (Equiv.Ops.vptr (Z.ofInt 32, some [aid])))) σ)
        ((Mem.loadU uL (.int 64) (.val (Equiv.Ops.blockPtr 2 (Z.ofInt 32) (Z.ofInt 32))) 8).map (·, uL))) := by
  obtain ⟨s, hs⟩ := uL_load_err
  rintro (h | ⟨h, -, -⟩)
  · rw [hs] at h
    exact strict_unsup h
  · cases h _ rfl

/-- **Mutation of `StackAt`'s liveness half**: at the popped frame of `RelF6Examples.stackSized_dead`
(allocation 3 mapped to a dead 4-byte stack block), no position whose local `x` holds a pointer to
allocation 3 satisfies `StackAt` at `x`, so the walk's liveness fact (`LivePtr4` / `¬ BadDangling`)
is needed for the load's `hnex` route. -/
theorem not_stackAt_dead (y : Equiv.Whole.RunHypF3.VPos) (x : Vellvm.Syntax.LLVMAst.raw_id) (addr : Z)
    (hx : Maps.lookup x (Equiv.Sim.VInstr.locals y.st) = some (Equiv.Ops.vptr (addr, some [3]))) :
    ¬ Equiv.Whole.RelF3Excused.StackAt (Equiv.Whole.RelF6.Examples.μ3At 4096) y
      (Equiv.Ops.MemF3Examples.mem1 (Equiv.Whole.RelF6.Examples.deadStk 4))
      (.EXP_Ident (.ID_Local x)) := by
  intro h
  obtain ⟨le, b, k, -, hb, hk, hl, -⟩ := h x addr 3 rfl hx
  simp only [Equiv.Whole.RelF6.Examples.μ3At, Equiv.Bridge.MemMap.ofList, Equiv.Bridge.PtrMap.ofList,
    List.find?] at hb
  split at hb
  · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    cases hk; revert hl; decide +kernel
  · cases hb

end Equiv.Sim.InstrF6MemExamples
