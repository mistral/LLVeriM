import Equiv.Sim.MemIntrF6Copy
import Equiv.Ops.PtrFragCanonRangeExamples
import Equiv.Sim.MemIntrCopySiteExamples

/-!
# Rule 6 for `MemIntrF6Copy`: a copy of a stored pointer into a stack block

`MemIntrF6Copy.memcpy_step6` has no premise on the source bytes. F4's `memcpySite_sim3/4X` had one,
`hsrc` (`MemIntrCopySiteExamples.HSrc`): no source fragment when the destination is a stack block.

* **Instance** (`cpyV`/`cpyL`): `p = alloca i32`, `q = alloca ptr`, `r = alloca ptr`,
  `store ptr p, ptr q`, `memcpy(r, q, 8)`, run on both sides. Vellvm and LLVM2Lean both succeed
  (`cpyV_ok`, `cpyL_ok`); `MemRel` holds after the copy (`cpy_rel`). `r`'s 8 bytes are now
  pointer fragments in a stack block (`cpyL_frags`), and `LockF6` holds there (`cpy_lock`). F4's
  `hsrc` is false at the call (`not_hsrc_cpyPre`), so this copy is one F6 covers and F4 did not.
* **Mutation of the size bound** (`fragsIn_copy`'s `hsz`, which `memcpy_okLD` reads off LLVM2Lean's
  write check): the same fragments written at offset 4 of the 8-byte block `r` break `FragsIn`
  (`not_fragsIn_overrun`), and LLVM2Lean's `memcpy` there is UB (`memcpy_overrun_ub`). So the bound
  is needed and is the one the semantics enforces.
* **Mutation of the source owner** (`ptrBytesOk_copy`'s `hsι`/`hV`): a Vellvm byte forged with
  wildcard provenance (`PtrRunExamples.ptrV2`) breaks `PtrBytesOk`
  (`PtrFragCanonRangeExamples.not_ptrBytesOk_V2`), so a copy of it could not keep `LockF6`;
  `MemF6` at the source rules it out (`RelF6Examples.lock_fails`).
-/

namespace Equiv.Sim.MemIntrF6CopyExamples
set_option autoImplicit false

open Equiv.Bridge Equiv.Ops Equiv.Bridge.MemExamples
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (handle_memoryM MemoryModelPrimitivesV handle_memcpy)
open Vellvm.Semantics.Interfaces.Memory (memM initial_state)
open Vellvm.Semantics.LLVMEvents (MemPush Alloca Store)
open Vellvm.Syntax.DynamicTypes (dtyp)
open Vellvm.Semantics.DynamicValues (dvalue dvalue_base)
open LLVM2Lean.IR (Mem Ptr Outcome)
open Equiv.Ops.PtrFragCanonRangeExamples (fragsIn? ptrBytesOk? fragsIn?_sound ptrBytesOk?_sound
  ptrBytesFrag?_sound)
open Equiv.Sim.MemIntrCopySiteExamples (HSrc)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

private def i32 : dtyp := .DTYPE_Base (.DTYPE_I 32)
private def i64v (n : Int) : dvalue_base := .DVALUE_I 64 (Vellvm.Numeric.Integers.repr 64 (Z.ofInt n))
private def i1v : dvalue_base := .DVALUE_I 1 (Vellvm.Numeric.Integers.repr 1 (Z.ofInt 0))

/-! ## The instance -/

/-- Vellvm: `p`, `q`, `r` (allocations 1, 2, 3 at 4, 8, 16), `store ptr p, ptr q`,
`memcpy(r, q, 8)`. -/
def cpyV : memM dvalue := do
  handle_memoryM MemPush
  let p ← handle_memoryM (Alloca i32 (N.ofNat 1) none)
  let q ← handle_memoryM (Alloca ptrT (N.ofNat 1) none)
  let r ← handle_memoryM (Alloca ptrT (N.ofNat 1) none)
  handle_memoryM (Store ptrT q p)
  match q, r with
  | .DVALUE_Base qb, .DVALUE_Base rb => handle_memcpy [rb, qb, i64v 8, i1v]
  | _, _ => pure ()
  pure r

/-- LLVM2Lean up to the call: blocks 1, 2, 3 and `store ptr p, ptr q`. -/
def cpyPre : Except Outcome (Ptr × Ptr × Mem) := do
  let (p, m) ← Mem.empty.pushFrame.alloca 4 4 false 0
  let (q, m) ← m.alloca 8 8 false 0
  let (r, m) ← m.alloca 8 8 false 0
  let m ← m.store (.ptr 0) (.val q) (.ptr (.val p)) 8
  return (q, r, m)

def memPre : Mem := match cpyPre with | .ok (_, _, m) => m | .error _ => Mem.empty

/-- LLVM2Lean's `memcpy(r, q, 8)` at the call. -/
def cpyRun : Except Outcome Mem := do
  let (q, r, m) ← cpyPre
  m.memcpy (.val r) (.val q) 8

def cpyL : Mem := ok cpyRun

def tabC : List (N × Nat × Z) :=
  [(N.ofNat 1, 1, Z.ofInt 4), (N.ofNat 2, 2, Z.ofInt 8), (N.ofNat 3, 3, Z.ofInt 16)]
def sizeC : List (N × Nat) := [(N.ofNat 1, 4), (N.ofNat 2, 8), (N.ofNat 3, 8)]
abbrev μC : MemMap := MemMap.ofList tabC sizeC []

/-- Vellvm's run succeeds (no UB, no overlap). -/
theorem cpyV_ok : (runMem cpyV initial_state).isSome = true := by decide +kernel

/-- LLVM2Lean's run succeeds, with `q` in block 2 and `r` in block 3, both at offset 0. -/
def cpyPtrs : Nat × Nat × Nat × Nat :=
  match cpyPre with
  | .ok (q, r, _) => (q.blk, q.off.toNat, r.blk, r.off.toNat)
  | .error _ => (0, 0, 0, 0)

def cpyRunOk : Bool := match cpyRun with | .ok _ => true | .error _ => false

theorem cpyL_ok : cpyRunOk = true ∧ cpyPtrs = (2, 0, 3, 0) := by
  decide +kernel

/-- `MemRel` after the copy. -/
theorem cpy_rel : MemRel μC (final cpyV) cpyL := (memRel?_sound (gs := []) (by decide +kernel)).1

/-- The destination `r` is a stack block, and after the copy its 8 bytes are pointer fragments. -/
theorem cpyL_frags : (cpyL.meta? 3).map (·.kind) = some .stack ∧
    (cpyL.readBytes 3 0 8).all (fun b => match b with | .frag .. => true | _ => false) = true := by
  decide +kernel

/-- **Instance: `LockF6` after copying a stored pointer into a stack block.** -/
theorem cpy_lock : Equiv.Whole.RelF6.LockF6 μC (final cpyV) cpyL :=
  ⟨ptrBytesOk?_sound (by decide +kernel), fragsIn?_sound (by decide +kernel),
    ptrBytesFrag?_sound (by decide +kernel)⟩

/-- **F4's `hsrc` is false at this call**: `r` is a stack block and `q`'s byte 0 is a fragment. So
`memcpy_step6` covers a step that `memcpySite_sim4X` excluded. -/
theorem not_hsrc_cpyPre : ¬ HSrc memPre 3 2 0 8 := by
  intro h
  obtain ⟨k, hk⟩ : ∃ k, memPre.meta? 3 = some k := by
    cases h' : memPre.meta? 3 with
    | none => have : (memPre.meta? 3).isSome = true := by decide +kernel
              rw [h'] at this; cases this
    | some k => exact ⟨k, rfl⟩
  have hkind : k.kind = .stack := by
    have : (memPre.meta? 3).map (·.kind) = some .stack := by decide +kernel
    rw [hk] at this; simpa using this
  exact h k hk hkind 0 (by decide) ⟨1, 0, []⟩ 0 0 (by decide +kernel)

/-! ## Mutation: the destination size bound -/

/-- `q`'s 8 bytes written at offset 4 of the 8-byte block `r`, with no check. -/
def memOverrun : Mem := memPre.writeBytes 3 4 (memPre.readBytes 2 0 8)

/-- **Mutation: without the size bound, `FragsIn` fails** (fragments at offsets 8 to 11 of `r`). -/
theorem not_fragsIn_overrun : ¬ FragsIn memOverrun := by
  intro h
  have hk : ∃ k, memOverrun.meta? 3 = some k ∧ k.size = 8 := by
    cases h' : memOverrun.meta? 3 with
    | none => have : (memOverrun.meta? 3).isSome = true := by decide +kernel
              rw [h'] at this; cases this
    | some k =>
      have : (memOverrun.meta? 3).map (·.size) = some 8 := by decide +kernel
      rw [h'] at this; exact ⟨k, rfl, by simpa using this⟩
  obtain ⟨k, hk, hs⟩ := hk
  have := h 3 k 8 ⟨1, 0, []⟩ 4 0 hk (by decide +kernel)
  omega

/-- LLVM2Lean's `memcpy` to `r + 4` is UB: its write check is where `memcpy_okLD`'s bound comes
from. -/
def overrunUB : Bool :=
  match memPre.memcpy (.val { blk := 3, off := 4 }) (.val { blk := 2, off := 0 }) 8 with
  | .error (.ub _) => true
  | _ => false

theorem memcpy_overrun_ub : overrunUB = true := by
  decide +kernel

end Equiv.Sim.MemIntrF6CopyExamples
