import Equiv.Sim.MemIntrF6Set
import Equiv.Sim.MemIntrF6CopyExamples

/-!
# Rule 6 for `MemIntrF6Set`: a `memset` over a stored pointer in a stack block

* **Instance** (`setV`/`setL`): `p = alloca i32`, `q = alloca ptr`, `store ptr p, ptr q`,
  `memset(q, 0, 8)`, run on both sides. Vellvm and LLVM2Lean both succeed (`setV_ok`, `setL_ok`).
  Before the call `q`'s bytes are pointer fragments (`setPre_frags`); after it they are not
  (`setL_noFrags`), `MemRel` holds (`set_rel`) and `LockF6` holds (`set_lock`). So `MemF6.fill`'s
  case "a pointer is overwritten" is met, and the lock is kept there.
* **Mutation of the size bound** (`copyL_memset`, read off LLVM2Lean's write check): `memset` at
  `q + 4` for 8 bytes is UB in LLVM2Lean (`memset_overrun_ub`), so `CopyL`'s bound is the one the
  semantics enforces (the `FragsIn` failure without it is `MemIntrF6CopyExamples.not_fragsIn_overrun`).
* **Mutation of the fill bytes** (`MemF6.fill`'s `hbs`): a Vellvm pointer byte with wildcard
  provenance breaks `PtrBytesOk` (`PtrFragCanonRangeExamples.not_ptrBytesOk_V2`); `memset` writes
  only `BYTE_I`/poison bytes (`MemF6.memset`/`memset_poison` discharge `hbs`), so it cannot write one.
-/

namespace Equiv.Sim.MemIntrF6SetExamples
set_option autoImplicit false

open Equiv.Bridge Equiv.Ops Equiv.Bridge.MemExamples
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (handle_memoryM MemoryModelPrimitivesV handle_memset)
open Vellvm.Semantics.Interfaces.Memory (memM initial_state)
open Vellvm.Semantics.LLVMEvents (MemPush Alloca Store)
open Vellvm.Syntax.DynamicTypes (dtyp)
open Vellvm.Semantics.DynamicValues (dvalue dvalue_base)
open LLVM2Lean.IR (Mem Ptr Outcome)
open Equiv.Ops.PtrFragCanonRangeExamples (fragsIn? ptrBytesOk? fragsIn?_sound ptrBytesOk?_sound
  ptrBytesFrag?_sound)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

private def i32 : dtyp := .DTYPE_Base (.DTYPE_I 32)
private def ptrT : dtyp := .DTYPE_Base .DTYPE_Pointer
private def i64v (n : Int) : dvalue_base := .DVALUE_I 64 (Vellvm.Numeric.Integers.repr 64 (Z.ofInt n))
private def i8v (n : Int) : dvalue_base := .DVALUE_I 8 (Vellvm.Numeric.Integers.repr 8 (Z.ofInt n))
private def i1v : dvalue_base := .DVALUE_I 1 (Vellvm.Numeric.Integers.repr 1 (Z.ofInt 0))

/-! ## The instance -/

/-- Vellvm: `p`, `q` (allocations 1, 2 at 4, 8), `store ptr p, ptr q`, `memset(q, 0, 8)`. -/
def setV : memM dvalue := do
  handle_memoryM MemPush
  let p ← handle_memoryM (Alloca i32 (N.ofNat 1) none)
  let q ← handle_memoryM (Alloca ptrT (N.ofNat 1) none)
  handle_memoryM (Store ptrT q p)
  match q with
  | .DVALUE_Base qb => handle_memset [qb, i8v 0, i64v 8, i1v]
  | _ => pure ()
  pure q

/-- LLVM2Lean up to the call: blocks 1, 2 and `store ptr p, ptr q`. -/
def setPre : Except Outcome (Ptr × Mem) := do
  let (p, m) ← Mem.empty.pushFrame.alloca 4 4 false 0
  let (q, m) ← m.alloca 8 8 false 0
  let m ← m.store (.ptr 0) (.val q) (.ptr (.val p)) 8
  return (q, m)

def memSetPre : Mem := match setPre with | .ok (_, m) => m | .error _ => Mem.empty

/-- LLVM2Lean's `memset(q, 0, 8)` at the call. -/
def setRun : Except Outcome Mem := do
  let (q, m) ← setPre
  m.memset (.val q) (.val 0) 8

def setL : Mem := ok setRun

def tabS : List (N × Nat × Z) := [(N.ofNat 1, 1, Z.ofInt 4), (N.ofNat 2, 2, Z.ofInt 8)]
def sizeS : List (N × Nat) := [(N.ofNat 1, 4), (N.ofNat 2, 8)]
abbrev μS : MemMap := MemMap.ofList tabS sizeS []

/-- Vellvm's run succeeds. -/
theorem setV_ok : (runMem setV initial_state).isSome = true := by decide +kernel

def setPtr : Nat × Nat := match setPre with | .ok (q, _) => (q.blk, q.off.toNat) | .error _ => (0, 0)
def setRunOk : Bool := match setRun with | .ok _ => true | .error _ => false

/-- LLVM2Lean's run succeeds, with `q` in block 2 at offset 0. -/
theorem setL_ok : setRunOk = true ∧ setPtr = (2, 0) := by decide +kernel

/-- Before the call, `q`'s 8 bytes are pointer fragments in a stack block. -/
theorem setPre_frags : (memSetPre.meta? 2).map (·.kind) = some .stack ∧
    (memSetPre.readBytes 2 0 8).all (fun b => match b with | .frag .. => true | _ => false) = true := by
  decide +kernel

/-- After the call, none of them is. -/
theorem setL_noFrags :
    (setL.readBytes 2 0 8).all (fun b => match b with | .frag .. => false | _ => true) = true := by
  decide +kernel

/-- `MemRel` after the `memset`. -/
theorem set_rel : MemRel μS (final setV) setL := (memRel?_sound (gs := []) (by decide +kernel)).1

/-- **Instance: `LockF6` after a `memset` over a stored pointer in a stack block.** -/
theorem set_lock : Equiv.Whole.RelF6.LockF6 μS (final setV) setL :=
  ⟨ptrBytesOk?_sound (by decide +kernel), fragsIn?_sound (by decide +kernel),
    ptrBytesFrag?_sound (by decide +kernel)⟩

/-! ## Mutation: the destination size bound -/

/-- LLVM2Lean's `memset` of 8 bytes at `q + 4` (an 8-byte block) is UB: the write check is where
`copyL_memset`'s bound comes from. -/
def setOverrunUB : Bool :=
  match memSetPre.memset (.val { blk := 2, off := 4 }) (.val 0) 8 with
  | .error (.ub _) => true
  | _ => false

theorem memset_overrun_ub : setOverrunUB = true := by decide +kernel

end Equiv.Sim.MemIntrF6SetExamples
