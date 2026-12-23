import Equiv.Whole.F6TypingProof

/-!
# Rule 6 for the shared `StoreNoBV` and `fitsD_noBV`

* **Instance.** The value an F6 `store ptr %p, ptr %slot` writes when `%p` holds a pointer (the shape
  of `f6-heapx/heapx_slot.ll`'s `store ptr %m, ptr %slot`, a heap pointer stored into a caller's
  slot): it fits `ptr`, it has a pointer leaf, so `noPtr_of_fits` does not apply (no `noPtrTy`), and
  `fitsD_noBV` still gives `noBV` (`heapPtr_fits`, `heapPtr_leaf`, `heapPtr_noBV`). The same for a
  `{ i32, ptr }` aggregate (`agg_noBV`).
* **Mutation.** A `DVALUE_B` value holding a pointer byte (`BYTE_Pointer`) is not `noBV`
  (`not_noBV_ptrByte`), and it fits no type (`not_fitsD_ptrByte`), so `fitsD_noBV` excludes exactly
  the leaf `StoreNoBV` forbids. `StoreNoBVAt` fails at a position whose head stores it whenever the
  operand evaluates to it (`not_storeNoBVAt`).
-/

namespace Equiv.Whole.F6TypingStoreNoBVExamples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Equiv.Whole.F6Typing
open Equiv.Whole.RunHypF3 (FTab VPos EvalTo)
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- A heap pointer: address 4096, provenance the single aid 3. -/
abbrev heapPtr : dvalue := DVALUE_Base (DVALUE_Pointer (Z.ofInt 4096, some [N.ofNat 3]))

theorem heapPtr_fits : fitsD (DTYPE_Base DTYPE_Pointer) heapPtr = true := rfl
theorem heapPtr_leaf : Equiv.Whole.F6.ptrLeaves heapPtr ≠ [] := by decide
theorem heapPtr_noBV : noBV heapPtr = true := fitsD_noBV _ _ heapPtr_fits

/-- `{ i32 7, ptr heapPtr }` at `{ i32, ptr }`. -/
abbrev aggV : dvalue :=
  DVALUE_Struct false [DVALUE_Base (DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 7)), heapPtr]
theorem agg_noBV :
    noBV aggV = true :=
  fitsD_noBV (DTYPE_Struct false [DTYPE_Base (DTYPE_I 32), DTYPE_Base DTYPE_Pointer]) aggV
    (by decide)

/-- A byte-type value holding byte 0 of `heapPtr`'s pointer. -/
abbrev ptrByte : dvalue := DVALUE_Base (DVALUE_B 8 (BYTE_Pointer (Z.ofInt 4096, some [N.ofNat 3]) 0))

theorem not_noBV_ptrByte : noBV ptrByte = false := rfl
theorem not_fitsD_ptrByte (t : dtyp) : fitsD t ptrByte = false := by
  cases t with
  | DTYPE_Base b => cases b <;> rfl
  | _ => rfl

/-- **`StoreNoBVAt` fails** at a position whose head stores an operand evaluating to `ptrByte`. -/
theorem not_storeNoBVAt {F : FTab} {x : VPos} {id : instr_id} {t : dtyp} {ev : exp dtyp}
    {pa : dtyp × exp dtyp} {anns : List (annotation dtyp)} {md : List (metadata dtyp)}
    {c : code dtyp} (hc : x.top.code = ((id, INSTR_Store (t, ev) pa anns), md) :: c)
    (hev : EvalTo F (some t) ev x.st ptrByte) : ¬ StoreNoBVAt F x := fun h => by
  have := h id t ev pa anns md c ptrByte hc hev
  rw [not_noBV_ptrByte] at this; cases this

end Equiv.Whole.F6TypingStoreNoBVExamples
