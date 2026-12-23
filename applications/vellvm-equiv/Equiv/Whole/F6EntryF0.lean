import Equiv.Whole.F6Oracle
import Equiv.Whole.F6OracleAADefs
import Equiv.Whole.RelocTestAA

/-!
# The chosen entry's table `F0`

`F0 p` is the table of the chosen entry
`Classical.choose (∃ e, Entry6 p e)`, the entry that `oracleOf6` / `oracleOf6R Rq` (so `oracleOf6AA`)
read. Entry tables are *not* unique (`PinF4` pins `F` at bound names only), so `F0` is a choice,
not a uniqueness fact. The glue (`GlueF6Full.equiv_F6_of_lock_gen` / `equiv_F6_of_parts_gen`) takes
the block lock at `F0 p` only, and its oracle premise `hO` names the chosen entry by `e.1 = F0 p`.

* `F0`, `F0_spec`, `F0_entry`: aliases (`export`) of `RelocTestAA.F0` / `F0_spec` /
  `F0_entry`, so there is one definition of the chosen entry's table and
  `F6EntryF0.F0 p` *is* `RelocTestAA.F0 p`.
* `oracleFrom6_oracleOf6R_F0` / `oracleFrom6_oracleOf6_F0` / `oracleFrom6_oracleOf6AA_F0`:
  `F6Oracle.oracleFrom6_oracleOf6` and `F6OracleAA.oracleFrom6_oracleOf6R`/`_oracleOf6AA` with the
  chosen entry exposed (`e.1 = F0 p`). The witnesses read `Classical.choose`, so this is a
  conclusion strengthening of the same proof.

Axioms: every declaration here uses only `propext`, `Classical.choice`, `Quot.sound`.
-/

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.InterpretationStack
open Equiv.Whole.RunHypF3 (VPos FTab)
open Equiv.Whole.F6 (Reach6 VSteps6 VStep6 Entry6 Rq6 Req6 OracleFrom6 initAns6 runAns6 oracleOf6
  oracleFrom6_runAns6 readsDet6_VStep6)

open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.F6EntryF0

-- The chosen entry's table and its two facts are `RelocTestAA`'s (one definition, three aliases).
export Equiv.Whole.RelocTestAA (F0 F0_spec F0_entry)

open Equiv.Whole.F6OracleAA (oracleOf6R Rq6AA oracleOf6AA)

/-- **`oracleOf6R Rq` answers F6's run from the chosen entry, which has table `F0 p`**
(`F6OracleAA.oracleFrom6_oracleOf6R` with `e.1 = F0 p` exposed). -/
theorem oracleFrom6_oracleOf6R_F0 (Rq : VPos → List Req6) {p : Equiv.Fragment.Prog}
    (hp : Equiv.Fragment.InF6 p) (m : LLVM2Lean.IR.Module) (file : String) (h : ∃ e, Entry6 p e) :
    ∃ e, Entry6 p e ∧ e.1 = F0 p ∧
      (∀ j (hj : j < (initAns6 m e.2.2.2.1).length),
        (oracleOf6R Rq p m file).int j = (initAns6 m e.2.2.2.1)[j]) ∧
      OracleFrom6 (VStep6 (Equiv.Corr.lower p) e.1) Rq (oracleOf6R Rq p m file) e.2.2.2.2
        (initAns6 m e.2.2.2.1).length := by
  have hint : ∀ n, (oracleOf6R Rq p m file).int n =
      if n < (initAns6 m (Classical.choose h).2.2.2.1).length then
        (initAns6 m (Classical.choose h).2.2.2.1).getD n 0
      else runAns6 (VStep6 (Equiv.Corr.lower p) (Classical.choose h).1) Rq (Classical.choose h).2.2.2.2
        (n - (initAns6 m (Classical.choose h).2.2.2.1).length) := fun n => by
    simp only [oracleOf6R, h, ↓reduceDIte]
    by_cases hn : n < (initAns6 m (Classical.choose h).2.2.2.1).length <;> simp only [hn, ↓reduceIte]
  refine ⟨Classical.choose h, (F0_spec h).1, (F0_spec h).2, fun j hj => ?_,
    oracleFrom6_runAns6 (readsDet6_VStep6 hp _ _) fun j => ?_⟩
  · rw [hint, if_pos hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  · rw [hint, if_neg (by omega), Nat.add_sub_cancel_left]

/-- **`oracleOf6` at the chosen entry, table `F0 p`** (`F6.oracleFrom6_oracleOf6` with `e.1 = F0 p`):
`oracleOf6R_F0` at `Rq6`, since `oracleOf6R Rq6` is `oracleOf6` by `rfl`. -/
theorem oracleFrom6_oracleOf6_F0 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p)
    (m : LLVM2Lean.IR.Module) (file : String) (h : ∃ e, Entry6 p e) :
    ∃ e, Entry6 p e ∧ e.1 = F0 p ∧
      (∀ j (hj : j < (initAns6 m e.2.2.2.1).length),
        (oracleOf6 p m file).int j = (initAns6 m e.2.2.2.1)[j]) ∧
      OracleFrom6 (VStep6 (Equiv.Corr.lower p) e.1) Rq6 (oracleOf6 p m file) e.2.2.2.2
        (initAns6 m e.2.2.2.1).length :=
  oracleFrom6_oracleOf6R_F0 Rq6 hp m file h

/-- **`oracleOf6AA` at the chosen entry, table `F0 p`** (`F6OracleAA.oracleFrom6_oracleOf6AA` with
`e.1 = F0 p`). -/
theorem oracleFrom6_oracleOf6AA_F0 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p)
    (m : LLVM2Lean.IR.Module) (file : String) (h : ∃ e, Entry6 p e) :
    ∃ e, Entry6 p e ∧ e.1 = F0 p ∧
      (∀ j (hj : j < (initAns6 m e.2.2.2.1).length),
        (oracleOf6AA p m file).int j = (initAns6 m e.2.2.2.1)[j]) ∧
      OracleFrom6 (VStep6 (Equiv.Corr.lower p) e.1) Rq6AA (oracleOf6AA p m file) e.2.2.2.2
        (initAns6 m e.2.2.2.1).length :=
  oracleFrom6_oracleOf6R_F0 Rq6AA hp m file h

end Equiv.Whole.F6EntryF0
