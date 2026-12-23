import Equiv.Whole.F6EntryF0
import Equiv.Whole.GlueF6PerFExamples

/-!
# Rule 6 for the chosen entry's table `F0`

`GlueF6Full.equiv_F6_of_lock_gen` / `equiv_F6_of_parts_gen` take the lock (`BlockLock6At`) or the
step parts (`StepParts6FAt`) at `F6EntryF0.F0 p` only, and their oracle premise `hO` returns an
entry `e` with `e.1 = F0 p`.

* **Instance.** `F0 p` is the table of an entry (`F0_entry`). That entry's position is reached under
  `F0 p` (`reach6_F0`), so the lock at `F0 p` is not vacuous. On g8_ret (`InF6`, `CorrP`, `RunHypF6`
  proved) `F0 g8retP` has a reached position, and the default lock holds there (`g8ret_F0`). `hO` at
  `oracleOf6` is `oracleFrom6_oracleOf6_F0`, which forgets to `F6.oracleFrom6_oracleOf6`'s shape (the
  `example` below).
* **Mutation: the lock at another table.** A table that binds the null address reaches nothing, so
  the lock there holds vacuously, even at `Bx := fun _ _ => False`
  (`GlueF6PerFExamples.blockLock6At_of_null`). `F0 p` never binds it (`F0_null`). On g8_ret, the
  table `add (ptr_to_int null) f (F0 g8retP)` is different from `F0 g8retP` and its lock is vacuous
  (`g8ret_not_F0`). A glue taking the lock at an arbitrary table, instead of at `F0 p` with `hO`
  naming that entry, would accept this vacuous lock.

Axioms: `propext`, `Classical.choice`, `Quot.sound`; no `sorry`.
-/

namespace Equiv.Whole.F6EntryF0Examples

open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Semantics.Denotation
open Equiv.Whole.RunHypF3 (FTab VPos)
open Equiv.Whole.F6 (Reach6 Entry6 Rq6 VStep6 OracleFrom6 initAns6 oracleOf6)
open Equiv.Whole.GlueF6 (BlockLock6At)
open Equiv.Whole.F6EntryF0 (F0 F0_spec)
open Equiv.Whole.GlueF6PerFExamples (reach6_null blockLock6At_of_null lookup_null_add g8ret_blockLock6At)
open Equiv.Whole.ReachTwoFrameF6 (g8retP g8retM g8_main_entry)

open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## Instance -/

/-- An entry's position is reached under the entry's table. -/
theorem reach6_of_entry6 {p : Equiv.Fragment.Prog} {e} (he : Entry6 p e) : Reach6 p e.1 e.2.2.2.2 :=
  ⟨e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2, he.1, he.2.1, .refl _, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1,
    he.2.2.2.2.2⟩

/-- A reached position gives an entry at its table. -/
theorem entry6_of_reach6 {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} (h : Reach6 p F x) :
    ∃ e, Entry6 p e ∧ e.1 = F := by
  obtain ⟨fv, a, s0, x0, hT, hV, -, hE, hG, hA, hP⟩ := h
  exact ⟨(F, fv, a, s0, x0), ⟨hT, hV, hE, hG, hA, hP⟩, rfl⟩

/-- **`F0 p` has a reached position** when `p`'s run has an entry: the chosen entry's own. -/
theorem reach6_F0 {p : Equiv.Fragment.Prog} (h : ∃ e, Entry6 p e) : ∃ x, Reach6 p (F0 p) x := by
  obtain ⟨he, hF⟩ := F0_spec h
  exact ⟨_, hF ▸ reach6_of_entry6 he⟩

/-- `F0 p` leaves the null address unbound when `p`'s run has an entry. -/
theorem F0_null {p : Equiv.Fragment.Prog} (h : ∃ e, Entry6 p e) :
    Vellvm.Utils.IntMaps.lookup (ptr_to_int null) (F0 p) = none :=
  let ⟨_, hx⟩ := reach6_F0 h; reach6_null hx

/-- `hO` at `oracleOf6`: `oracleFrom6_oracleOf6_F0` gives `F6.oracleFrom6_oracleOf6`'s conclusion
once `e.1 = F0 p` is dropped. -/
example (p : Equiv.Fragment.Prog) (hp : Equiv.Fragment.InF6 p) (m : LLVM2Lean.IR.Module) (file : String)
    (hE : ∃ e, Entry6 p e) :
    ∃ e, Entry6 p e ∧ GlueF6.StartsInit6 m e.2.2.2.1 (oracleOf6 p m file) ∧
      OracleFrom6 (VStep6 (Equiv.Corr.lower p) e.1) Rq6 (oracleOf6 p m file) e.2.2.2.2
        (initAns6 m e.2.2.2.1).length :=
  let ⟨e, he, _, hI, hOF⟩ := F6EntryF0.oracleFrom6_oracleOf6_F0 hp m file hE
  ⟨e, he, hI, hOF⟩

/-- **Instance on g8_ret**: `F0 g8retP` has a reached position, and the default lock holds at
`F0 g8retP` (the premise `hBL` of `equiv_F6_of_lock_gen` at g8_ret). -/
theorem g8ret_F0 : (∃ x, Reach6 g8retP (F0 g8retP) x) ∧ ∃ ws, BlockLock6At g8retP ws g8retM (F0 g8retP) true := by
  obtain ⟨F, x, -, hx, -⟩ := g8_main_entry
  obtain ⟨e, he, -⟩ := entry6_of_reach6 hx
  exact ⟨reach6_F0 ⟨e, he⟩, g8ret_blockLock6At _⟩

/-! ## Mutation: the lock at a table other than `F0 p` -/

/-- **Mutation on g8_ret**: the table `F' := add (ptr_to_int null) f (F0 g8retP)` is not
`F0 g8retP`, reaches nothing, and carries the lock vacuously, even at `Bx := fun _ _ => False` and
any `Ad`. A lock premise at an arbitrary table is therefore dischargeable without content; at `F0 p`
(`g8ret_F0`) it is not vacuous. -/
theorem g8ret_not_F0 (f : function_denotation) :
    Vellvm.Utils.IntMaps.add (ptr_to_int null) f (F0 g8retP) ≠ F0 g8retP ∧
      (∀ y, ¬ Reach6 g8retP (Vellvm.Utils.IntMaps.add (ptr_to_int null) f (F0 g8retP)) y) ∧
      ∀ ws (Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop),
        BlockLock6At g8retP ws g8retM (Vellvm.Utils.IntMaps.add (ptr_to_int null) f (F0 g8retP)) true
          (Rq := Rq6) (Ad := Ad) (Bx := fun _ _ => False) := by
  obtain ⟨F, x, -, hx, -⟩ := g8_main_entry
  obtain ⟨e, he, -⟩ := entry6_of_reach6 hx
  have h0 := F0_null (p := g8retP) ⟨e, he⟩
  have hF' := lookup_null_add (F0 g8retP) f
  refine ⟨fun heq => ?_, fun y hy => by simpa [hF'] using reach6_null hy, fun ws Ad =>
    blockLock6At_of_null (by simp [hF']) true Rq6 Ad _⟩
  rw [heq, h0] at hF'
  cases hF'

/-! ## The `F0` dedup

`F6EntryF0.F0` / `F0_spec` / `F0_entry` are aliases of `RelocTestAA`'s. The old names still
elaborate, and they are the same constants: the two `F0`s agree by `rfl`, so `GlueF6AALeaves.RA p`
(`relocR p (F6EntryF0.F0 p)`) is `relocR p (RelocTestAA.F0 p)`. -/

example (p : Equiv.Fragment.Prog) : Equiv.Whole.F6EntryF0.F0 p = Equiv.Whole.RelocTestAA.F0 p := rfl

example : @Equiv.Whole.F6EntryF0.F0 = @Equiv.Whole.RelocTestAA.F0 := rfl

example {p : Equiv.Fragment.Prog} (h : ∃ e, Entry6 p e) :
    Entry6 p (Classical.choose h) ∧ (Classical.choose h).1 = Equiv.Whole.F6EntryF0.F0 p :=
  Equiv.Whole.F6EntryF0.F0_spec h

example {p : Equiv.Fragment.Prog} (h : ∃ e, Entry6 p e) :
    ∃ e, Entry6 p e ∧ e.1 = Equiv.Whole.RelocTestAA.F0 p :=
  Equiv.Whole.F6EntryF0.F0_entry h

end Equiv.Whole.F6EntryF0Examples
