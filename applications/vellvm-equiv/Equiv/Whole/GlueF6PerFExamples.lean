import Equiv.Whole.GlueF6FullParts
import Equiv.Whole.RunHypG8retF6State
import Equiv.Whole.RelF6AdCarry
import Equiv.Whole.AAStmtProvisional

/-!
# Rule 6 for the per-table lock and step parts

`GlueF6.BlockLock6At p ws m F …` and `GlueF6Full.StepParts6FAt p ws m F …` are `BlockLock6`'s and
`StepParts6F`'s bodies at one table `F`. `BlockLock6 = ∀ F, BlockLock6At … F` (`blockLock6_iff_at`,
`Iff.rfl`) and `StepParts6F ↔ ∀ F, StepParts6FAt … F` (`stepParts6F_iff_at`).
`blockLock6At_of_partsAt` is `blockLockF6F_of_parts` at one table.

* **Instance (default, real pair).** On g8_ret (`ReachTwoFrameF6.g8retP`/`g8retM`: `InF6`, `CorrP`,
  `RunHypF6` all proved), `stepParts6F_of_F6W` at a table `F`, through `StepParts6F.at` and
  `blockLock6At_of_partsAt`, gives `BlockLock6At g8retP ws g8retM F true` at every `F`. That
  includes the table of g8_ret's reached `@main` entry (`ReachTwoFrameF6.g8_main_entry`)
  (`g8ret_blockLock6At_entry`).
* **AA shape (not an instance).** At `Rq6AA`, `Ad := AdAA R relocK` and `Bx := Bad6AA`, per-table
  parts (a hypothesis here) give the per-table lock at that table (`blockLock6At_AA`). This fixes
  the shape only; the inhabited AA parts are owed by `stepParts6F_AA_at`.
* **Mutation: a lock at one table says nothing about another.** Every `Reach6 p F x` has
  `lookup (ptr_to_int null) F = none` (`PinF4`'s `FunTable`, `reach6_null`). So at a table `F'`
  that binds the null address, `R_F6R` never holds and `BlockLock6At p ws m F' …` is **vacuously
  true** at every `wild`, `Rq`, `Ad` and `Bx`, including `Bx := fun _ _ => False`
  (`blockLock6At_of_null`). The two-table pair is g8_ret's entry table `F` (reached, null unbound)
  and `F' := add (ptr_to_int null) f F` (`g8ret_two_tables`). At `F'` the per-table lock holds and
  has no content. At `F` there is a reached position, so the lock there is not vacuous. Therefore
  `BlockLock6At` at one table cannot replace it at another. A glue that runs from an entry must
  take the lock at that entry's table (`F0 p`, with `hO` exposing the chosen entry), not at an
  arbitrary one.

Axioms: `propext`, `Classical.choice`, `Quot.sound`; no `sorry`.
-/

namespace Equiv.Whole.GlueF6PerFExamples

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer
open Equiv.Whole.RunHypF3 (FTab VPos)
open Equiv.Whole.F6 (Reach6 Req6 Rq6)
open Equiv.Whole.GlueF6 (BlockLock6At)
open Equiv.Whole.GlueF6Full (StepParts6FAt blockLock6At_of_partsAt)
open Equiv.Whole.ReachTwoFrameF6 (g8retP g8retM inF6_g8ret corrP_g8ret g8_main_entry)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## Instance (default, real pair): g8_ret -/

/-- **g8_ret's per-table lock at every table**, from the default parts (`stepParts6F_of_F6W`)
taken at that table. -/
theorem g8ret_blockLock6At (F : FTab) :
    ∃ ws, BlockLock6At g8retP ws g8retM F true := by
  obtain ⟨ws, hC⟩ := corrP_g8ret.1
  exact ⟨ws, blockLock6At_of_partsAt g8retP ws g8retM hC
    ((Equiv.Whole.GlueF6FullParts.stepParts6F_of_F6W inF6_g8ret corrP_g8ret hC
      Equiv.Whole.RunHypG8retF6State.runHypF6_g8ret).at F)⟩

/-- **At the table of g8_ret's reached `@main` entry**, the per-table lock holds and is not
vacuous: a position is reached under that table. -/
theorem g8ret_blockLock6At_entry :
    ∃ F x ws, Reach6 g8retP F x ∧ BlockLock6At g8retP ws g8retM F true := by
  obtain ⟨F, x, -, hx, -⟩ := g8_main_entry
  obtain ⟨ws, h⟩ := g8ret_blockLock6At F
  exact ⟨F, x, ws, hx, h⟩

/-! ## AA shape -/

/-- **The AA per-table lock from the AA per-table parts** (`blockLock6At_of_partsAt` at `Rq6AA`,
`AdAA R relocK`, `Bad6AA`), at one table `F`. A typed pass-through: the AA parts are a hypothesis
here, inhabited by `stepParts6F_AA_at`. -/
theorem blockLock6At_AA (p : Equiv.Fragment.Prog) (ws : List Equiv.Corr.FnWit) (m : LLVM2Lean.IR.Module)
    (F : FTab) (R : N → Prop) (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    (hS : StepParts6FAt p ws m F (Rq := Equiv.Whole.F6OracleAA.Rq6AA)
      (Ad := Equiv.Whole.RelF6.AdAA R Equiv.Whole.RelF6.Reloc.relocK)
      (Bx := fun F => Equiv.Whole.AAStmtProvisional.Bad6AA (Equiv.Corr.lower p) F)) :
    BlockLock6At p ws m F true (Rq := Equiv.Whole.F6OracleAA.Rq6AA)
      (Ad := Equiv.Whole.RelF6.AdAA R Equiv.Whole.RelF6.Reloc.relocK)
      (Bx := fun F => Equiv.Whole.AAStmtProvisional.Bad6AA (Equiv.Corr.lower p) F) :=
  blockLock6At_of_partsAt p ws m hC hS

/-! ## Mutation: two tables -/

/-- Every reached position's table leaves the null address unbound (`PinF4`'s `FunTable`). -/
theorem reach6_null {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} (h : Reach6 p F x) :
    Vellvm.Utils.IntMaps.lookup (ptr_to_int null) F = none := by
  obtain ⟨_, _, _, _, -, -, -, -, -, -, hP⟩ := h
  exact hP.2.1.1

/-- **At a table binding the null address, the per-table lock is vacuous**: no `R_F6R` holds
there (it contains `Reach6`), so `BlockLock6At` holds at every `wild`, `Rq`, `Ad` and `Bx`. -/
theorem blockLock6At_of_null {p : Equiv.Fragment.Prog} {ws : List Equiv.Corr.FnWit}
    {m : LLVM2Lean.IR.Module} {F : FTab}
    (hF : Vellvm.Utils.IntMaps.lookup (ptr_to_int null) F ≠ none) (wild : Bool)
    (Rq : VPos → List Req6) (Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop) (Bx : FTab → VPos → Prop) :
    BlockLock6At p ws m F wild (Rq := Rq) (Ad := Ad) (Bx := Bx) :=
  fun _ _ _ _ _ _ _ hR => absurd (reach6_null hR.2) hF

/-- Adding the null address to a table binds it. -/
theorem lookup_null_add (F : FTab) (f : function_denotation) :
    Vellvm.Utils.IntMaps.lookup (ptr_to_int null) (Vellvm.Utils.IntMaps.add (ptr_to_int null) f F) =
      some f := by
  have := Std.TreeMap.getElem?_insert (t := F) (k := ptr_to_int null) (a := ptr_to_int null) (v := f)
  simp only [Equiv.Corr.Lower.im_cmp_eq] at this
  exact this.trans (if_pos trivial)

/-- **The two-table pair** on g8_ret. At the reached entry's table `F`, the lock holds and a
position is reached. At `F' := add (ptr_to_int null) f F` no position is reached, and the lock
holds even at `Bx := fun _ _ => False`, the excuse predicate that excuses nothing, and at any
`Ad`. -/
theorem g8ret_two_tables (f : function_denotation) :
    ∃ F x ws, Reach6 g8retP F x ∧ BlockLock6At g8retP ws g8retM F true ∧
      (∀ y, ¬ Reach6 g8retP (Vellvm.Utils.IntMaps.add (ptr_to_int null) f F) y) ∧
      ∀ (Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop),
        BlockLock6At g8retP ws g8retM (Vellvm.Utils.IntMaps.add (ptr_to_int null) f F) true
          (Rq := Rq6) (Ad := Ad) (Bx := fun _ _ => False) := by
  obtain ⟨F, x, ws, hx, hL⟩ := g8ret_blockLock6At_entry
  have hF' := lookup_null_add F f
  refine ⟨F, x, ws, hx, hL, fun y hy => by simpa [hF'] using reach6_null hy, fun Ad => ?_⟩
  exact blockLock6At_of_null (by simp [hF']) true Rq6 Ad _

end Equiv.Whole.GlueF6PerFExamples
