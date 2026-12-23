import Equiv.Ops.PtrBytesFragStep
import Equiv.Ops.PtrFragCanonPresExamples
import Equiv.Sim.MemIntrF6CopyExamples

/-!
# Rule 6 for `PtrBytesFragStep`

`Ops/PtrBytesFragStep.lean` proves that a store and a copy keep `PtrBytesFrag`. Here both lemmas
are applied to real runs, with every premise discharged, and one mutation shows that the copy's
`hsd` (the source block is not `dead`) is needed.

* **Store instance** (`store_frag`): `PtrFragCanonPresExamples`' `store ptr p, q` (`preV`/`preL`,
  `μP`), the twin of `store_canon`. `PtrBytesFrag.store_ptr` gives the invariant after the store.
  `PtrFragCanonRangeExamples`' count shows it has content there: 8 mapped, alive pointer bytes.
* **Copy instance** (`memcpy_frag`): `MemIntrF6CopyExamples`' `memcpy(r, q, 8)` after
  `store ptr p, q` (`cpyPreV`/`memPre`, `μC`). `PtrBytesFrag.memcpy` gives the invariant after the
  copy, at `cpyL`, whose block `r` holds 8 fragments (`cpyL_frags`). Here too it has content:
  16 mapped, alive pointer bytes (`memcpy_frag_count`).
* **Mutation of `hsd`** (`not_ptrBytesFrag_deadSrc`): the same copy with `q`'s block marked `dead`
  on the LLVM2Lean side (`memDead`). Every other premise of `PtrBytesFrag.memcpy` still holds:
  `MemRel` (`deadSrc_rel`), `PtrBytesFrag` before the copy (`deadSrc_pre`, vacuously at the dead
  block), and LLVM2Lean's `memcpy` succeeds (`deadSrc_run`), since a dead block may be read.
  But `bytesOf` reads a dead block as poison, while Vellvm copies the pointer bytes, so
  `PtrBytesFrag` fails after the copy. The `hfr` side of the store is already witnessed by
  `PtrFragCanonRangeExamples.not_ptrBytesFrag_noprov`.
-/

namespace Equiv.Sim.PtrBytesFragStepExamples
set_option autoImplicit false

open Equiv.Bridge Equiv.Ops Equiv.Bridge.MemExamples
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (handle_memoryM MemoryModelPrimitivesV handle_memcpy)
open Vellvm.Semantics.Interfaces.Memory (memM initial_state)
open Vellvm.Semantics.LLVMEvents (MemPush Alloca Store)
open Vellvm.Syntax.DynamicTypes (dtyp)
open Vellvm.Semantics.DynamicValues (dvalue dvalue_base)
open LLVM2Lean.IR (Mem Ptr)
open Equiv.Ops.PtrFragCanonRangeExamples (ptrBytesFrag?_sound ptrBytesFrag?_complete)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-! ## Store -/

section Store
open Equiv.Ops.PtrFragCanonPresExamples
open Equiv.Ops.LoadExamples (μP)

/-- `PtrBytesFrag` before the store (no pointer byte at all). -/
theorem pre_frag : PtrBytesFrag μP (final preV) preL := ptrBytesFrag?_sound (by decide +kernel)

/-- **Store instance**: `PtrBytesFrag.store_ptr` on the real `store ptr p, q`, every premise
discharged. -/
theorem store_frag : ∃ s', runMemE (handle_memoryM (Store ptrT (vptr (Z.ofInt 8, some [N.ofNat 2]))
    (.DVALUE_Base (.DVALUE_Pointer pV)))) (final preV) = .raise_ret (s', ()) ∧
    PtrBytesFrag μP s' (Equiv.Ops.LoadExamples.ptrL 0 0) := by
  obtain ⟨s', hr⟩ := storeV
  exact ⟨s', hr, PtrBytesFrag.store_ptr μP (final preV) preL pre_rel pre_frag pV pL
    (ptrRel?_sound (by decide +kernel)) (Z.ofInt 8) (N.ofNat 2) 2 (Z.ofInt 8)
    (by decide +kernel) (by decide +kernel) hr storeL⟩

end Store

/-! ## Copy -/

section Copy
open Equiv.Sim.MemIntrF6CopyExamples

private def i32 : dtyp := .DTYPE_Base (.DTYPE_I 32)

/-- Vellvm up to the call: `p`, `q`, `r` (allocations 1, 2, 3 at 4, 8, 16), `store ptr p, ptr q`. -/
def cpyPreV : memM dvalue := do
  handle_memoryM MemPush
  let p ← handle_memoryM (Alloca i32 (N.ofNat 1) none)
  let q ← handle_memoryM (Alloca ptrT (N.ofNat 1) none)
  let r ← handle_memoryM (Alloca ptrT (N.ofNat 1) none)
  handle_memoryM (Store ptrT q p)
  pure r

abbrev len8 : Vellvm.Numeric.Integers.bit_int 64 := Vellvm.Numeric.Integers.repr 64 (Z.ofInt 8)
abbrev vol0 : Vellvm.Numeric.Integers.bit_int 1 := Vellvm.Numeric.Integers.repr 1 (Z.ofInt 0)

/-- Vellvm's `memcpy(r, q, 8)` at the call. -/
abbrev cpyCall : memM Unit :=
  handle_memcpy [.DVALUE_Pointer (Z.ofInt 16, some [N.ofNat 3]),
    .DVALUE_Pointer (Z.ofInt 8, some [N.ofNat 2]), .DVALUE_I 64 len8, .DVALUE_I 1 vol0]

/-- The state after Vellvm's `memcpy` (`initial_state` if it failed; `cpyCall_ok` says it did not). -/
def cpyPostV : VState :=
  match runMemE cpyCall (final cpyPreV) with
  | .raise_ret (s, _) => s
  | _ => initial_state

def cpyCallOk : Bool :=
  match runMemE cpyCall (final cpyPreV) with
  | .raise_ret _ => true
  | _ => false

theorem cpyCallOk_eq : cpyCallOk = true := by decide +kernel

theorem cpyCall_ok : runMemE cpyCall (final cpyPreV) = .raise_ret (cpyPostV, ()) := by
  have h := cpyCallOk_eq
  unfold cpyCallOk at h
  unfold cpyPostV
  split at h
  · rename_i a ha
    rw [ha]
  · cases h

theorem cpyPre_rel : MemRel μC (final cpyPreV) memPre :=
  (memRel?_sound (gs := []) (by decide +kernel)).1

theorem cpyPre_frag : PtrBytesFrag μC (final cpyPreV) memPre := ptrBytesFrag?_sound (by decide +kernel)

/-- `q`'s block is alive on the LLVM2Lean side. -/
theorem cpyPre_src_alive : ∀ ks, memPre.meta? 2 = some ks → ks.live ≠ .dead := by
  intro ks hks
  have : (memPre.meta? 2).map (·.live) = some .alive := by decide +kernel
  rw [hks] at this
  simp at this
  rw [this]; decide

/-- LLVM2Lean's `memcpy(r, q, 8)`, through `blockPtr`, gives `cpyL`. -/
theorem cpyL_run : memPre.memcpy (.val (blockPtr 3 (Z.ofInt 16) (Z.ofInt 16)))
    (.val (blockPtr 2 (Z.ofInt 8) (Z.ofInt 8))) 8 = .ok cpyL := by decide +kernel

/-- **Copy instance**: `PtrBytesFrag.memcpy` on the real `memcpy(r, q, 8)`, every premise
discharged. -/
theorem memcpy_frag : PtrBytesFrag μC cpyPostV cpyL :=
  PtrBytesFrag.memcpy cpyPre_rel cpyPre_frag (Z.ofInt 16) (N.ofNat 3) 3 (Z.ofInt 16)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Z.ofInt 8) (N.ofNat 2) 2 (Z.ofInt 8) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    cpyPre_src_alive 64 len8 1 vol0 8 (by decide +kernel) cpyCall_ok cpyL_run

/-- Not vacuous: after the copy, 16 Vellvm pointer bytes (`q`'s and `r`'s) have a mapped, alive
owner, so each must face a fragment. -/
theorem memcpy_frag_count : ((Vellvm.Utils.IntMaps.IM.elements (memV cpyPostV)).filter fun e =>
    match e.2.1, e.2.2 with
    | .BYTE_Pointer _ _, some aid => match μC.ι.blockOf aid with
      | some (b, _) => match cpyL.meta? b with
        | some k => decide (k.live = .alive)
        | none => false
      | none => false
    | _, _ => false).length = 16 := by decide +kernel

/-! ### Mutation: a dead source block -/

/-- `memPre` with `q`'s block (2) dead on the LLVM2Lean side. -/
def memDead : Mem := memPre.setLive 2 .dead

/-- `MemRel` does not see liveness, so it still holds. -/
theorem deadSrc_rel : MemRel μC (final cpyPreV) memDead :=
  (memRel?_sound (gs := []) (by decide +kernel)).1

/-- `PtrBytesFrag` holds before the copy: `q`'s pointer bytes face a dead block, which it exempts. -/
theorem deadSrc_pre : PtrBytesFrag μC (final cpyPreV) memDead := ptrBytesFrag?_sound (by decide +kernel)

/-- LLVM2Lean's `memcpy` from the dead block succeeds, writing poison (`Mem.bytesOf`). -/
def memDeadOut : Mem :=
  ok (memDead.memcpy (.val (blockPtr 3 (Z.ofInt 16) (Z.ofInt 16)))
    (.val (blockPtr 2 (Z.ofInt 8) (Z.ofInt 8))) 8)

theorem deadSrc_run : memDead.memcpy (.val (blockPtr 3 (Z.ofInt 16) (Z.ofInt 16)))
    (.val (blockPtr 2 (Z.ofInt 8) (Z.ofInt 8))) 8 = .ok memDeadOut := by decide +kernel

/-- `hsd` is false here. -/
theorem not_hsd_deadSrc : ¬ ∀ ks, memDead.meta? 2 = some ks → ks.live ≠ .dead := by
  intro h
  cases hks : memDead.meta? 2 with
  | none =>
    have : (memDead.meta? 2).isSome = true := by decide +kernel
    rw [hks] at this; cases this
  | some ks =>
    have : (memDead.meta? 2).map (·.live) = some .dead := by decide +kernel
    rw [hks] at this
    simp at this
    exact h ks hks this

/-- **Mutation: without `hsd`, `PtrBytesFrag` fails after the copy.** Vellvm's `r` holds `p`'s
pointer bytes (owner `r`, mapped, alive), and LLVM2Lean's `r` holds poison. -/
theorem not_ptrBytesFrag_deadSrc : ¬ PtrBytesFrag μC cpyPostV memDeadOut := fun h =>
  absurd (ptrBytesFrag?_complete h) (by decide +kernel)

end Copy

end Equiv.Sim.PtrBytesFragStepExamples
