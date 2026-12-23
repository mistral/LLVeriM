import Equiv.Whole.StoreNoBVF6W

/-!
# Rule 6 for `StoreNoBVF6W`

`storeNoBVAt_of_relW` derives `noBV` of a stored value from its `ValRel` relation to the
LLVM2Lean-side operand, at every `wild`.

* **Instance (what `wild := true` adds).** A constructed wildcard value
  (`%p = inttoptr i64 4096 to ptr`, then `store ptr %p, ptr %arr`): the stored local holds
  Vellvm's wildcard `(4096, none)`, related by `PtrRel.noprovWild` to an LLVM2Lean `noprov`
  pointer. Its value is `noBV` through `ValRel.ptr` (`wildPtr_noBV`). An environment holding
  that LLVM2Lean pointer fails F6a's `NoprovOk6 false` (`not_noprovOk6_false_wild`), so
  `InstrF6Mem.opd_val6`'s `hL`, and with it the `false`-only route of
  `InstrF6StoreNoBV.storeNoBVAt_of_rel`, does not apply there; `NoprovOk6 true` holds
  (`noprovOk6_true_wild`), and the `ValRel` route of `opd_valW` needs neither. The same holds for
  a `{ i32, ptr }` aggregate carrying it (`wildAgg_noBV`).
* **Mutation.** A `DVALUE_B` value holding byte 0 of the wildcard pointer is not `noBV`
  (`not_noBV_wildByte`), no `ValRel` relates it at any type (`not_valRel_wildByte`), and
  `StoreNoBVAt` fails at a position whose `store` head's operand evaluates to it
  (`not_storeNoBVAt_wildByte`).
-/

namespace Equiv.Whole.StoreNoBVF6WExamples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Equiv.Sim.InstrF6StoreNoBV (StoreNoBVAt)
open Equiv.Bridge (PtrMap PtrRel ValRel ValRelFields)
open Equiv.Whole.RunHypF3 (FTab VPos EvalTo)
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- Vellvm's wildcard pointer at address 4096 (`inttoptr i64 4096`). -/
abbrev wildP : Equiv.Bridge.VPtr := (Z.ofInt 4096, none)
abbrev wildPtr : dvalue := DVALUE_Base (DVALUE_Pointer wildP)

/-- LLVM2Lean's `noprov` pointer at address 4096 (unresolved, not sole). -/
abbrev noprovW : LLVM2Lean.IR.Val := .ptr (.noprov (BitVec.ofInt 64 (Z.ofInt 4096).toInt) none false)

/-- `PtrRel.noprovWild` relates them. -/
theorem valRel_wild (ι : PtrMap) : ValRel ι (.DTYPE_Base .DTYPE_Pointer) wildPtr noprovW :=
  ValRel.ptr wildP _ (PtrRel.noprovWild _ none false)

/-- **Instance**: the stored wildcard pointer is `noBV`, through `ValRel.ptr`. -/
theorem wildPtr_noBV (ι : PtrMap) : Equiv.Sim.InstrF6Store.noBV wildPtr = true :=
  Equiv.Sim.InstrF6Store.noBV_of_valRel (valRel_wild ι)

/-- **Instance** (aggregate): `{ i32 7, ptr wildP }` at `{ i32, ptr }`. -/
theorem wildAgg_noBV (ι : PtrMap) :
    Equiv.Sim.InstrF6Store.noBV
      (DVALUE_Struct false [DVALUE_Base (DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 7)), wildPtr])
      = true :=
  Equiv.Sim.InstrF6Store.noBV_of_valRel
    (ValRel.struct false _ _ _ (.cons (ValRel.int 32 _) (.cons (valRel_wild ι) .nil)))

/-- **Control**: an environment holding the `noprov` pointer fails F6a's locals clause
`NoprovOk6 false` (so `opd_val6`'s `hL` is unavailable there) ... -/
theorem not_noprovOk6_false_wild : ¬ Equiv.Whole.RelF6.NoprovOk6 false #[noprovW] := fun h => by
  have := h noprovW (by simp)
  simp [Equiv.Whole.RelF3.valNoprov] at this

/-- ... and satisfies it at `wild := true`, where `storeNoBVAt_of_relW` applies. -/
theorem noprovOk6_true_wild : Equiv.Whole.RelF6.NoprovOk6 true #[noprovW] := trivial

/-- A byte-type value holding byte 0 of the wildcard pointer. -/
abbrev wildByte : dvalue := DVALUE_Base (DVALUE_B 8 (BYTE_Pointer wildP 0))

/-- **Mutation**: the wildcard pointer byte is not `noBV`. -/
theorem not_noBV_wildByte : Equiv.Sim.InstrF6Store.noBV wildByte = false := rfl

/-- **Mutation**: no `ValRel` relates it, so `storeNoBVAt_of_relW` never meets it. -/
theorem not_valRel_wildByte {ι : PtrMap} {dt : dtyp} {w : LLVM2Lean.IR.Val} :
    ¬ ValRel ι dt wildByte w := fun h => by
  have := Equiv.Sim.InstrF6Store.noBV_of_valRel h
  rw [not_noBV_wildByte] at this; cases this

/-- **Mutation**: `StoreNoBVAt` fails at a position whose head stores an operand evaluating to
`wildByte`; hence `R_F6 … true` cannot relate such a position (`storeNoBVAt_of_relW`). -/
theorem not_storeNoBVAt_wildByte {F : FTab} {x : VPos} {id : instr_id} {t : dtyp} {ev : exp dtyp}
    {pa : dtyp × exp dtyp} {anns : List (annotation dtyp)} {md : List (metadata dtyp)}
    {c : code dtyp} (hc : x.top.code = ((id, INSTR_Store (t, ev) pa anns), md) :: c)
    (hev : EvalTo F (some t) ev x.st wildByte) : ¬ StoreNoBVAt F x := fun h => by
  have := h id t ev pa anns md c wildByte hc hev
  rw [not_noBV_wildByte] at this; cases this

/-- The mutation at the relation: no `R_F6 … true` at such a position, for any F6 program. -/
theorem not_R_F6_wildByte {p : Equiv.Fragment.Prog} {ws : List Equiv.Corr.FnWit} {m : LLVM2Lean.IR.Module}
    (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    {F : FTab} {genv : Vellvm.Syntax.RawIdMaps.rmap dvalue} {o : FVM.Orc} {μ : Equiv.Bridge.MemMap}
    {x : VPos} {cv : Equiv.Whole.GlueF1.SegV} {cl : Equiv.Whole.GlueF1.SegL}
    {id : instr_id} {t : dtyp} {ev : exp dtyp}
    {pa : dtyp × exp dtyp} {anns : List (annotation dtyp)} {md : List (metadata dtyp)}
    {c : code dtyp} (hc : x.top.code = ((id, INSTR_Store (t, ev) pa anns), md) :: c)
    (hev : EvalTo F (some t) ev x.st wildByte) :
    ¬ Equiv.Whole.RelF6.R_F6 (Equiv.Corr.lower p) ws m F genv o μ x cv cl true := fun hR =>
  not_storeNoBVAt_wildByte hc hev
    (Equiv.Whole.StoreNoBVF6W.storeNoBVAt_of_relW p ws m F genv o hC hp hR)

end Equiv.Whole.StoreNoBVF6WExamples
