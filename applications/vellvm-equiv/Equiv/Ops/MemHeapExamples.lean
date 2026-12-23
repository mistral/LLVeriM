import Equiv.Ops.MemDiff
import Equiv.Bridge.MemExamples
import Equiv.Ops.HeapNotDead

/-!
# Examples for `MemHeap` and `MemDiff`

Concrete runs of the two sides' heap operations from the initial states:
that the hypotheses of `malloc_agree`/`free_agree` are met by an ordinary `malloc(16)`/`free` pair
(so the statements are not vacuous), and that the D-entries' cases do happen (D-0004, D-0005,
D-0039, and the `free` by address, D-0042).
-/

namespace Equiv.Ops.HeapExamples

open Equiv.Bridge Equiv.Ops Equiv.Bridge.MemExamples
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (handle_malloc handle_free MemoryModelPrimitivesV)
open Vellvm.Semantics.Interfaces.Memory (memM initial_state)
open LLVM2Lean.IR (Mem Ptr)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

private def i64v (n : Int) : Vellvm.Semantics.DynamicValues.dvalue_base :=
  .DVALUE_I 64 (Vellvm.Numeric.Integers.repr 64 (Z.ofInt n))

/-- The address of a Vellvm pointer, as an `Int`. -/
private def addrOf (p : VPtr) : Int := p.1.toInt

/-! ## Vellvm -/

/-- `malloc(n); malloc(n')`: the two addresses. -/
def twoMallocs (n n' : Int) : memM (Int × Int) := do
  let p ← handle_malloc [i64v n] 8
  let q ← handle_malloc [i64v n'] 8
  pure (addrOf p, addrOf q)

/-- **`malloc_agree`'s case**: two `malloc(16)` give two distinct, nonzero addresses. -/
example : (runMem (twoMallocs 16 16) initial_state).map (·.2) = some (8, 24) := by
  decide +kernel

/-- **D-0005**: two `malloc(0)` give the same address. -/
example : (runMem (twoMallocs 0 0) initial_state).map (·.2) = some (8, 8) := by
  decide +kernel

/-- **D-0039**: after `malloc(16)` at 8, the next block is at 24, 8 mod 16: Vellvm's 8-alignment. -/
example : (runMem (twoMallocs 16 16) initial_state).map (fun r => r.2.2 % 16) = some 8 := by
  decide +kernel

/-- `malloc(n); free(p)`: whether it succeeds (`runMem` is `none` on UB). -/
def mallocFree (n : Int) : memM Unit := do
  let p ← handle_malloc [i64v n] 8
  handle_free [.DVALUE_Pointer p]

/-- **`free_agree`'s case**: `free(malloc(16))` succeeds. -/
example : (runMem (mallocFree 16) initial_state).isSome = true := by decide +kernel

/-- **D-0004**: `free(malloc(0))` does not (UB). -/
example : (runMem (mallocFree 0) initial_state).isSome = false := by decide +kernel

/-- **D-0042 (`free` by address)**: `p = malloc(16); q = malloc(16); free(p + 16)`, the
pointer with `p`'s provenance at `q`'s address 24, succeeds and frees `q`. -/
def freeInterior : memM Unit := do
  let p ← handle_malloc [i64v 16] 8
  let _ ← handle_malloc [i64v 16] 8
  handle_free [.DVALUE_Pointer (Z.ofInt (p.1.toInt + 16), p.2)]

example : (runMem freeInterior initial_state).isSome = true := by decide +kernel

/-! ## LLVM2Lean -/

/-- `malloc(n); malloc(n')` from the empty memory with a pushed frame, all-zero oracle answers. -/
def twoMallocsL (n n' : Nat) : Except LLVM2Lean.IR.Outcome (Ptr × Ptr × Mem) := do
  let m := Mem.empty.pushFrame
  let (p, m) ← m.malloc .malloc n 16 true 0
  let (q, m) ← m.malloc .malloc n' 16 true 0
  return (p, q, m)

/-- **D-0005**: two `malloc(0)` are two blocks. -/
example : (twoMallocsL 0 0).toOption.map (fun (p, q, _) => decide (p.blk ≠ q.blk)) = some true := by
  decide +kernel

/-- **D-0039**: both `malloc(16)` blocks are at multiples of 16. -/
example : (twoMallocsL 16 16).toOption.map
    (fun (p, q, m) => ((m.addrOf p).map (·.toNat % 16), (m.addrOf q).map (·.toNat % 16))) =
    some (some 0, some 0) := by
  decide +kernel

/-- **D-0004**: `free(malloc(0))` is defined. -/
example : ((twoMallocsL 0 0).toOption.map fun (p, _, m) => (m.free .malloc (.val p)).toOption.isSome)
    = some true := by
  decide +kernel

/-- **D-0042 (`free` by address)**: `free` of the first block's pointer at offset 16 is UB. -/
example : ((twoMallocsL 16 16).toOption.map fun (p, _, m) =>
    match m.free .malloc (.val { p with off := 16 }) with
    | .error (.ub w) => w == "free of a pointer that is not the start of its block"
    | _ => false) = some true := by
  decide +kernel

/-- **`malloc_fail`'s case is reachable**: the oracle's `false` gives null. -/
example : (Mem.empty.malloc .malloc 16 16 false 0).toOption.map (·.1) = some Ptr.null := by
  decide +kernel

/-! ## `free_agree`'s hypotheses on a related pair of states (review N4)

`p = malloc(16)` from the initial states: Vellvm's allocation 1 at address 8, LLVM2Lean's block 1.
The states are related by `μ = {1 ↦ (1, 8)}`, and every hypothesis of `free_agree` holds at `p`, so
`hroot` in particular is satisfiable on a real `free(malloc(16))`; after the two `free`s the states
are related again by the same `μ`. -/

/-- Vellvm's `malloc(16)`. -/
def malloc16V : memM Vellvm.Semantics.Interfaces.Pointer.ptr := handle_malloc [i64v 16] 8
/-- LLVM2Lean's `malloc(16)`, its memory. -/
def malloc16L : Mem := ok ((Mem.empty.malloc .malloc 16 16 true 0).map (·.2))
/-- The map: allocation 1 to block 1, from address 8. -/
def free16Tab : List (N × Nat × Z) := [(N.ofNat 1, 1, Z.ofInt 8)]
def free16Size : List (N × Nat) := [(N.ofNat 1, 16)]
/-- `μ` for the example. -/
abbrev free16μ : MemMap := MemMap.ofList free16Tab free16Size []

/-- The pointers: Vellvm's at address 8 with allocation 1's provenance, LLVM2Lean's block 1. -/
example : (runMem malloc16V initial_state).map (fun r => (r.2.1.toInt, r.2.2.map (·.map (·.toNat))))
    = some (8, some [1]) := by
  decide +kernel

/-- `MemRel` before the `free`. -/
theorem free16_pre : MemRel free16μ (final malloc16V) malloc16L ∧ free16μ.PadOf [] :=
  memRel?_sound (by decide +kernel)

/-- `hι`. -/
example : free16μ.ι.blockOf (N.ofNat 1) = some (1, Z.ofInt 8) := by decide +kernel

/-- `hroot`: the one heap root at address 8 is allocation 1's. -/
example : ∀ ps, Vellvm.Utils.IntMaps.lookup (Z.ofInt 8) (heapV (final malloc16V)) = some ps →
    ∀ p ∈ ps, VPtr.aid? p = some (N.ofNat 1) := by
  have h : (Vellvm.Utils.IntMaps.lookup (Z.ofInt 8) (heapV (final malloc16V))).map
      (·.all (VPtr.aid? · == some (N.ofNat 1))) = some true := by decide +kernel
  intro ps hps p hp
  rw [hps] at h
  simp only [Option.map_some, Option.some.injEq, List.all_eq_true, beq_iff_eq] at h
  exact h p hp

/-- `hD4` and `hfam`: block 1 is an alive `malloc` block of 16 bytes. -/
example : (malloc16L.meta? 1).map (fun k => (k.size, decide (k.kind = .heap .malloc),
    decide (k.live = .alive))) = some (16, true, true) := by
  decide +kernel

/-- Mutation of `hroot`: at address 24 (`p + 16`) there is no root of allocation 1. -/
example : (Vellvm.Utils.IntMaps.lookup (Z.ofInt 24) (heapV (final malloc16V))).isSome = false := by
  decide +kernel

/-- The conclusion's case: both `free`s succeed, and the states after them are related by `μ`. -/
def free16V : memM Unit := do
  let p ← malloc16V
  handle_free [.DVALUE_Pointer p]

example : (runMem free16V initial_state).isSome = true ∧
    (malloc16L.free .malloc (.val (blockPtr 1 (Z.ofInt 8) (Z.ofInt 8)))).toOption.isSome = true := by
  decide +kernel

theorem free16_post : MemRel free16μ (final free16V)
    (ok (malloc16L.free .malloc (.val (blockPtr 1 (Z.ofInt 8) (Z.ofInt 8))))) ∧ free16μ.PadOf [] :=
  memRel?_sound (by decide +kernel)

/-- **D-0042 at address 0** (review H2): after `p = malloc(16)`, `p - 8` is allocation 1's pointer
at address 0 (`PtrRel.alloc`, the reason `free_null` takes `hpr`). Vellvm's `free` of it is a no-op;
LLVM2Lean's is UB (block 1 at offset `-8`). -/
def freeAtZeroV : memM Unit := do
  let p ← malloc16V
  handle_free [.DVALUE_Pointer ((0 : Z), p.2)]

example : (runMem freeAtZeroV initial_state).isSome = true ∧
    (match malloc16L.free .malloc (.val (blockPtr 1 (0 : Z) (Z.ofInt 8))) with
     | .error (.ub w) => w == "free of a pointer that is not the start of its block"
     | _ => false) = true := by
  decide +kernel

/-! ## The side conditions `hq` and `hin` hold on real states (review, result round)

`D0004_llvm2lean_malloc0_free` and `D0039_llvm2lean_malloc16` take `hq : q ≠ Ptr.null`, the
oracle's success; `D0007_llvm2lean_poison` takes `hin : q.off.toNat ≤ k.size`, a pointer into its
block. Each holds on a concrete run, and there the conclusion is the difference itself. -/

/-- `hq` for `malloc(0)` from the empty memory: block 1, not null; and `free` of it is defined
(**D-0004**, against Vellvm's UB, `D0004_vellvm_free_noroot`). -/
example : (Mem.empty.malloc .malloc 0 16 true 0).toOption.map
    (fun (q, m') => (decide (q ≠ Ptr.null), (m'.free .malloc (.val q)).toOption.isSome)) =
    some (true, true) := by
  decide +kernel

/-- `hq` for `malloc(16)` (**D-0039**): not null, and the block is 16-aligned at its start. -/
example : (Mem.empty.malloc .malloc 16 16 true 0).toOption.map
    (fun (q, m') => (decide (q ≠ Ptr.null), (m'.addrOf q).map (·.toNat % 16))) =
    some (true, some 0) := by
  decide +kernel

/-- `hk`, `hq`, `hout`, `hpos` and `hin` of `D0007_llvm2lean_poison` on `malloc16L`'s block 1 at
offset 0, `i = 17` (one past the end of the 16 bytes plus one): **D-0007**'s case. -/
example : ∃ k, malloc16L.meta? 1 = some k ∧ (1 : LLVM2Lean.IR.BlockId) ≠ 0 ∧
    k.size < (0 : BitVec 64).toNat + (17 : BitVec 64).toNat ∧
    ((0 : BitVec 64) + 17).toNat = (0 : BitVec 64).toNat + (17 : BitVec 64).toNat ∧
    (0 : BitVec 64).toNat ≤ k.size := by
  refine ⟨_, rfl, ?_⟩
  decide +kernel

/-- Mutation of `hin`: `i = 16`, one past the end, is within `[0, size]` and so not poison;
`hout` fails there (`16 < 0 + 16` is false), so the theorem does not apply. -/
example : ∃ k, malloc16L.meta? 1 = some k ∧
    ¬ k.size < (0 : BitVec 64).toNat + (16 : BitVec 64).toNat := by
  refine ⟨_, rfl, ?_⟩
  decide +kernel

/-! ## `VHeapBytes` on a real state (review H3) -/

/-- Vellvm's heap invariant holds after `malloc(16)`: `free_agree`'s `hvh` is met. -/
theorem malloc16_vheap : VHeapBytes (final malloc16V) := vHeapBytes?_sound (by decide +kernel)

/-- ... and after `free(malloc(16))`, with an empty heap. -/
theorem free16_vheap : VHeapBytes (final free16V) := vHeapBytes?_sound (by decide +kernel)

/-! ## `HeapNotDead` on a real state (review H4) -/

/-- `free_agree`'s `hdead` on `malloc16L`, from the invariant (`HeapNotDead.malloc`). -/
theorem malloc16_heapNotDead : HeapNotDead malloc16L := by
  unfold malloc16L
  cases h : Mem.empty.malloc .malloc 16 16 true 0 with
  | error e => exact HeapNotDead.empty
  | ok r => exact HeapNotDead.malloc HeapNotDead.empty (p := r.1) (m' := r.2) h

example : ∀ k fam, malloc16L.meta? 1 = some k → k.kind = .heap fam → k.live ≠ .dead :=
  malloc16_heapNotDead.hdead 1

end Equiv.Ops.HeapExamples
