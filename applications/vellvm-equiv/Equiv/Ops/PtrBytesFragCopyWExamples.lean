import Equiv.Ops.PtrBytesFragCopyW
import Equiv.Ops.PtrFragCanonRangeWildExamples
import Equiv.Whole.RelF6

/-!
# Rule 6 for `PtrBytesFrag.copy_coreW`: a `memcpy` of a stored wildcard pointer

A reached instance in which a `memcpy` copies a stored
`(a, none)` byte. An `inttoptr` of a stack address is stored to a stack slot and
copied by `llvm.memcpy` into a `malloc` block, with 8 wildcard cells after the copy. A related shape
copies through a global first; here the copy is direct, from the stack slot to the heap block.

* **The pair** (`sPre`/`mPre`, the states at the call; runs `preV`/`preRun`): `a = alloca i32`, `s = alloca ptr`,
  `store ptr (inttoptr (ptrtoint a)), s`, `h = malloc(8)`. Vellvm: allocations 1, 2, 3 at 4, 8, 16,
  and `s` holds `BYTE_Pointer (4, none) i`. LLVM2Lean: blocks 1, 2, 3 at the same addresses (oracle
  answers 4, 8, 16), and `s` holds the eight `.bits` bytes of `.noprov 4`. `MemRel` holds before
  and after (`pre_rel`, `post_rel`); LLVM2Lean's layout is `preL_ok`.
* **The step**: Vellvm's `handle_memcpy [h, s, 8, 0]` returns (`postV_ok`) and LLVM2Lean's
  `Mem.memcpy h s 8` succeeds (`postL_ok`).
* **Instance (`copy_coreW`)**: `PtrBytesFrag … true` before the call (checker) gives it after the
  call by `PtrBytesFrag.copy_coreW`, with `memcpy_okV`/`memcpy_okL` as the step premises
  (`post_ptrBytesFragW`). The lock `LockF6 … true` holds after the copy (`post_lockW`). It is not
  vacuous: the heap block's 8 bytes are Vellvm wildcard pointer bytes, owned by the mapped alive
  heap block, facing LLVM2Lean `.bits` (`post_heap_wild`).
* **Mutation (the flag)**: at `wild := false` the post-state fails `PtrBytesFrag`
  (`not_post_ptrBytesFrag_false`), so `copy_core` does not cover this step.
* **Mutation (the copied cell)**: if LLVM2Lean's heap block held the fragments of a
  provenance-carrying pointer (`mFrag`: `a`'s pointer stored to `h`) instead of the copied `.bits`,
  `PtrBytesFrag … true` fails against Vellvm's copied bytes (`not_ptrBytesFragW_frag`). So the
  conclusion depends on LLVM2Lean's copy moving the source cell.

**How the pair is built**. Both runs call the memory handlers
directly, not the instruction semantics. The stored values are the `inttoptr` results by
construction, not by a run: Vellvm's `(4, none)` is written by hand from `a`'s address, and
LLVM2Lean's is `.noprov 4` with `res`/`sole` at their defaults, not the stamped `inttoptr` result.
The bytes are the same either way. LLVM2Lean's `PPtr.encode` writes `.noprov a ..` as
`Bytes.ofRaw 8 a` and ignores the stamp fields (LLVM2Lean `LLVM2Lean/IR/Memory/Encode.lean`).
So the instance is exact for the byte clause that `copy_coreW` concerns.

Not covered: `memIntr_sim6EW` at `true` on a reached program site. That needs the program-level
`R_F6` state of a whole run.
-/

namespace Equiv.Ops.PtrBytesFragCopyWExamples
set_option autoImplicit false

open Equiv.Bridge Equiv.Ops Equiv.Bridge.MemExamples
open Equiv.Ops.PtrFragCanonRangeWildExamples (ptrBytesOkW? ptrBytesFragW? ptrBytesOkW?_sound
  ptrBytesFragW?_sound ptrBytesFragW?_complete)
open Equiv.Ops.PtrFragCanonRangeExamples (fragsIn? fragsIn?_sound ptrBytesFrag?_complete)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (handle_memoryM MemoryModelPrimitivesV handle_memcpy
  handle_malloc)
open Vellvm.Semantics.Interfaces.Memory (memM initial_state)
open Vellvm.Semantics.LLVMEvents (MemPush Alloca Store)
open Vellvm.Syntax.DynamicTypes (dtyp)
open Vellvm.Semantics.DynamicValues (dvalue dvalue_base)
open LLVM2Lean.IR (Mem Ptr Outcome)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

private def i32 : dtyp := .DTYPE_Base (.DTYPE_I 32)
private def i64v (n : Int) : dvalue_base := .DVALUE_I 64 (Vellvm.Numeric.Integers.repr 64 (Z.ofInt n))
private def i1v : dvalue_base := .DVALUE_I 1 (Vellvm.Numeric.Integers.repr 1 (Z.ofInt 0))

/-! ## The pair at the call -/

/-- Vellvm up to the call: `a` (allocation 1 at 4), `s` (allocation 2 at 8), the store of
`inttoptr (ptrtoint a)` (address 4, wildcard provenance) to `s`, `h = malloc(8)` (allocation 3
at 16). -/
def preV : memM Unit := do
  handle_memoryM MemPush
  let a ← handle_memoryM (Alloca i32 (N.ofNat 1) none)
  let s ← handle_memoryM (Alloca ptrT (N.ofNat 1) none)
  match a with
  | .DVALUE_Base (.DVALUE_Pointer (x, _)) =>
    handle_memoryM (Store ptrT s (.DVALUE_Base (.DVALUE_Pointer (x, none))))
  | _ => pure ()
  let _ ← handle_malloc [i64v 8] 8
  pure ()

/-- Vellvm's state at the call. -/
def sPre : VState := final preV

/-- LLVM2Lean up to the call: blocks 1, 2 (stack) and 3 (heap) at oracle answers 4, 8, 16, and the
store of `.noprov 4` to `s`. Returns `s`, `h` and the memory. -/
def preRun : Except Outcome (Ptr × Ptr × Mem) := do
  let (_, m) ← Mem.empty.pushFrame.alloca 4 4 false 4
  let (s, m) ← m.alloca 8 8 false 8
  let m ← m.store (.ptr 0) (.val s) (.ptr (.noprov (BitVec.ofNat 64 4))) 8
  let (h, m) ← m.malloc .malloc 8 8 true 16
  return (s, h, m)

/-- LLVM2Lean's memory at the call. -/
def mPre : Mem := match preRun with | .ok (_, _, m) => m | .error _ => Mem.empty

def tabW : List (N × Nat × Z) :=
  [(N.ofNat 1, 1, Z.ofInt 4), (N.ofNat 2, 2, Z.ofInt 8), (N.ofNat 3, 3, Z.ofInt 16)]
def sizeW : List (N × Nat) := [(N.ofNat 1, 4), (N.ofNat 2, 8), (N.ofNat 3, 8)]
abbrev μW : MemMap := MemMap.ofList tabW sizeW []

/-- Where LLVM2Lean's run puts `s` and `h`: blocks, offsets, block addresses, and `h`'s kind. -/
def preShape : Nat × Nat × Nat × Nat × Option Nat × Option Nat × Option Bool :=
  match preRun with
  | .ok (s, h, m) => (s.blk, s.off.toNat, h.blk, h.off.toNat,
      (m.meta? 2).map (·.addr.toNat), (m.meta? 3).map (·.addr.toNat),
      (m.meta? 3).map (·.kind == .heap .malloc))
  | .error _ => (0, 0, 0, 0, none, none, none)

/-- LLVM2Lean's run reaches the call, with `s` in block 2 and `h` in the `malloc` heap block 3, both
at offset 0 and at Vellvm's addresses 8 and 16. -/
theorem preL_ok : (preShape == (2, 0, 3, 0, some 8, some 16, some true)) = true := by
  decide +kernel

/-- `MemRel` at the call. -/
theorem pre_rel : MemRel μW sPre mPre := (memRel?_sound (gs := []) (by decide +kernel)).1

/-- The lock's byte clause at `wild := true` at the call: `s`'s 8 wildcard bytes face `.bits`. -/
theorem pre_ptrBytesFragW : PtrBytesFrag μW sPre mPre true := ptrBytesFragW?_sound (by decide +kernel)

/-! ## The step -/

/-- Vellvm's `memcpy(h, s, 8)`. -/
def stepV : Vellvm.Semantics.EOU.EOU (VState × Unit) :=
  runMemE (handle_memcpy [.DVALUE_Pointer (Z.ofInt 16, some [N.ofNat 3]),
    .DVALUE_Pointer (Z.ofInt 8, some [N.ofNat 2]), i64v 8, i1v]) sPre

/-- Vellvm's state after the call. -/
def sPost : VState := match stepV with | .raise_ret (s, _) => s | _ => sPre

def stepVRet : Bool := match stepV with | .raise_ret _ => true | _ => false

/-- Vellvm's `memcpy` returns (no UB, no overlap). -/
theorem postV_ok : stepV = .raise_ret (sPost, ()) := by
  have h : stepVRet = true := by decide +kernel
  unfold sPost
  revert h
  unfold stepVRet
  cases stepV with
  | raise_ret x => intro _; rfl
  | _ => intro h; cases h

/-- LLVM2Lean's memory after the call. -/
def mPost : Mem := ok (mPre.memcpy (.val (blockPtr 3 (Z.ofInt 16) (Z.ofInt 16)))
  (.val (blockPtr 2 (Z.ofInt 8) (Z.ofInt 8))) 8)

theorem postL_ok : mPre.memcpy (.val (blockPtr 3 (Z.ofInt 16) (Z.ofInt 16)))
    (.val (blockPtr 2 (Z.ofInt 8) (Z.ofInt 8))) 8 = .ok mPost := by
  decide +kernel

/-- `MemRel` after the call. -/
theorem post_rel : MemRel μW sPost mPost := (memRel?_sound (gs := []) (by decide +kernel)).1

/-! ## Instance -/

/-- **`copy_coreW` on the reached `memcpy`**: `PtrBytesFrag … true` after the copy of the stored
wildcard pointer, from the one before it. -/
theorem post_ptrBytesFragW : PtrBytesFrag μW sPost mPost true :=
  pre_ptrBytesFragW.copy_coreW pre_rel (Z.ofInt 16) (N.ofNat 3) 3 (Z.ofInt 16) (by decide +kernel)
    (by decide) (by decide) (Z.ofInt 8) (N.ofNat 2) 2 (Z.ofInt 8) (by decide +kernel) (by decide)
    (by decide) 8
    (memcpy_okV pre_rel _ _ _ _ 64 _ 1 _ 8 (by decide +kernel) postV_ok)
    (fun ks hk => by
      have : (mPre.meta? 2).map (·.live) = some .alive := by decide +kernel
      rw [hk] at this
      simp only [Option.map_some, Option.some.injEq] at this
      rw [this]; decide)
    (memcpy_okL postL_ok)

/-- **Instance**: the lock `LockF6 … true` after the copy. -/
theorem post_lockW : Equiv.Whole.RelF6.LockF6 μW sPost mPost true :=
  ⟨ptrBytesOkW?_sound (by decide +kernel), fragsIn?_sound (by decide +kernel), post_ptrBytesFragW⟩

/-- Not vacuous: after the copy, the 8 bytes of the heap allocation 3 are Vellvm wildcard pointer
bytes, owned by the mapped alive heap block, facing LLVM2Lean `.bits`. -/
theorem post_heap_wild : ((Vellvm.Utils.IntMaps.IM.elements (memV sPost)).filter fun e =>
    match e.2.1, e.2.2 with
    | .BYTE_Pointer (_, none) _, some aid => aid == N.ofNat 3 && match μW.ι.blockOf aid with
      | some (b, base) => match mPost.meta? b with
        | some k => decide (k.live = .alive) && k.kind == .heap .malloc &&
            (match mPost.byteAt b (e.1.toInt - base.toInt).toNat with
              | .bits .. => true
              | _ => false)
        | none => false
      | none => false
    | _, _ => false).length = 8 := by decide +kernel

/-! ## Mutations -/

/-- **Mutation (the flag)**: at `wild := false` the post-state fails `PtrBytesFrag` (a wildcard
byte faces `.bits`, not a fragment). -/
theorem not_post_ptrBytesFrag_false : ¬ PtrBytesFrag μW sPost mPost := fun h =>
  absurd (ptrBytesFrag?_complete h) (by decide +kernel)

/-- LLVM2Lean's heap block holding the fragments of a provenance-carrying pointer to block 1,
in place of the copied `.bits`. -/
def mFrag : Mem := ok (mPre.store (.ptr 0) (.val (blockPtr 3 (Z.ofInt 16) (Z.ofInt 16)))
  (.ptr (.val (blockPtr 1 (Z.ofInt 4) (Z.ofInt 4)))) 8)

/-- **Mutation (the copied cell)**: Vellvm's copied wildcard bytes against fragments fail
`PtrBytesFrag … true`. -/
theorem not_ptrBytesFragW_frag : ¬ PtrBytesFrag μW sPost mFrag true := fun h =>
  absurd (ptrBytesFragW?_complete h) (by decide +kernel)

end Equiv.Ops.PtrBytesFragCopyWExamples
