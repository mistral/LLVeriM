import Equiv.Sim.InstrF6StoreNoBV

/-!
# Rule 6 for `InstrF6StoreNoBV`

`storeNoBVAt_of_rel` derives `noBV` of a stored value from its `ValRel` relation to the
LLVM2Lean-side operand (`noBV_of_valRel`).

* **Instance.** A heap pointer (address 4096, provenance the single aid 3) related by `PtrRel` to an
  LLVM2Lean pointer, the value `f6-heapx/heapx_slot.ll`'s `store ptr %m, ptr %slot` writes, is
  `ValRel`-related at `ptr` and so `noBV` (`heapPtr_noBV_of_ptrRel`). The same holds for a
  `{ i32, ptr }` aggregate carrying it (`agg_noBV_of_ptrRel`).
* **Mutation.** A `DVALUE_B` value holding a pointer byte is not `noBV` (`not_noBV_ptrByte`), and
  no `ValRel` relates it at any type (`not_valRel_ptrByte`): the relation is exactly what rules it
  out. `StoreNoBVAt` fails at any position whose `store` head's operand evaluates to it
  (`not_storeNoBVAt`).
-/

namespace Equiv.Sim.InstrF6StoreNoBVExamples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Equiv.Sim.InstrF6StoreNoBV
open Equiv.Bridge (PtrMap PtrRel ValRel ValRelFields)
open Equiv.Whole.RunHypF3 (FTab VPos EvalTo)
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- A heap pointer: address 4096, provenance the single aid 3. -/
abbrev heapP : Equiv.Bridge.VPtr := (Z.ofInt 4096, some [N.ofNat 3])
abbrev heapPtr : dvalue := DVALUE_Base (DVALUE_Pointer heapP)

/-- **Instance**: a `PtrRel`-related heap pointer is `noBV` through `ValRel.ptr`. -/
theorem heapPtr_noBV_of_ptrRel {ι : PtrMap} {q : LLVM2Lean.IR.PPtr} (h : PtrRel ι heapP q) :
    Equiv.Sim.InstrF6Store.noBV heapPtr = true :=
  Equiv.Sim.InstrF6Store.noBV_of_valRel (ValRel.ptr heapP q h)

/-- **Instance** (aggregate): `{ i32 7, ptr heapP }` at `{ i32, ptr }`. -/
theorem agg_noBV_of_ptrRel {ι : PtrMap} {q : LLVM2Lean.IR.PPtr} (h : PtrRel ι heapP q) :
    Equiv.Sim.InstrF6Store.noBV
      (DVALUE_Struct false [DVALUE_Base (DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 7)), heapPtr])
      = true :=
  Equiv.Sim.InstrF6Store.noBV_of_valRel
    (ValRel.struct false _ _ _ (.cons (ValRel.int 32 _) (.cons (ValRel.ptr heapP q h) .nil)))

/-- A byte-type value holding byte 0 of `heapP`. -/
abbrev ptrByte : dvalue := DVALUE_Base (DVALUE_B 8 (BYTE_Pointer heapP 0))

/-- **Mutation**: the pointer byte is not `noBV`. -/
theorem not_noBV_ptrByte : Equiv.Sim.InstrF6Store.noBV ptrByte = false := rfl

/-- **Mutation**: no `ValRel` relates the pointer byte, so `storeNoBVAt_of_rel` never meets it. -/
theorem not_valRel_ptrByte {ι : PtrMap} {dt : dtyp} {w : LLVM2Lean.IR.Val} :
    ¬ ValRel ι dt ptrByte w := fun h => by
  have := Equiv.Sim.InstrF6Store.noBV_of_valRel h
  rw [not_noBV_ptrByte] at this; cases this

/-- **Mutation**: `StoreNoBVAt` fails at a position whose head stores an operand evaluating to
`ptrByte`. -/
theorem not_storeNoBVAt {F : FTab} {x : VPos} {id : instr_id} {t : dtyp} {ev : exp dtyp}
    {pa : dtyp × exp dtyp} {anns : List (annotation dtyp)} {md : List (metadata dtyp)}
    {c : code dtyp} (hc : x.top.code = ((id, INSTR_Store (t, ev) pa anns), md) :: c)
    (hev : EvalTo F (some t) ev x.st ptrByte) : ¬ StoreNoBVAt F x := fun h => by
  have := h id t ev pa anns md c ptrByte hc hev
  rw [not_noBV_ptrByte] at this; cases this

end Equiv.Sim.InstrF6StoreNoBVExamples
