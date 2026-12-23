import Equiv.Whole.FnF4AggI64RunHypMem912

/-!
# `@h0`'s instruction 6 with its metadata (`mem_step_4..6`)

Helper for `FnF4AggI64RunHypInv.mem_step_6` (part of `H0Mem`):
`h0_drop6` is `@h0`'s code from instruction 6, `%v5 = load i8, ptr %p4`, with that load's
metadata plain (`loadMdNone`), as `FnF4AggI64RunHypMem912.h0_drop` gives it for `%v9`.
-/

namespace Equiv.Whole.FnF4AggI64RunHypMem456

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Equiv.Whole Equiv.Whole.FnF4AggI64RunHypPos
open Vellvm.Syntax.CFG
open Equiv.Whole.RunHypF3
set_option autoImplicit false

set_option maxRecDepth 100000 in
/-- The code of `@h0` from instruction 6 (`%v5 = load i8, ptr %p4, align 1`), with its metadata plain. -/
theorem h0_drop6 {va : Option _} {fr : VFrm}
    (hc : fr.code = (entryFrm h0Df h0B0 va).code.drop 6) :
    ∃ m7 c, fr.code = ((IId (Name (string% "v5")), INSTR_Load i8 (ptrT, EXP_Ident (ID_Local (Name (string% "p4"))))
      [al Decimal.Nil.D1]), m7) :: c ∧ Equiv.Corr.loadMdNone m7 = true := by
  rw [hc, show (entryFrm h0Df h0B0 va).code = h0B0.blk_code from rfl]
  exact ⟨_, _, rfl, by decide +kernel⟩

end Equiv.Whole.FnF4AggI64RunHypMem456
