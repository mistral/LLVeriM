import Equiv.Whole.ReachDriverF6
import Equiv.Whole.LdstReachedF6

/-!
# Rule 6 for the per-head driver

**Instance.** `g7_roundtrip.ll`'s entry block (`LdstReachedF6.g7B0`) up to and including its `load`:
`alloca i32`, `alloca ptr`, `ptrtoint`, `inttoptr`, `store ptr`, `load ptr`. Its six heads are of class
`alloca`, `ptrOp`, `store` or `load` (`g7_pre6_cls`, by evaluation), so `PreSteps6 … true` holds of
them from `AllocaStep6`, `PtrOpStep6`, `StoreStep6` and `LoadStep6` alone (`preSteps6_of_four`).
`g7_load_reached_pre` carries `R_F6R … true` over them with `ReachDriverF6.reach_driver6_pre`, citing
only those four class steps and `RunHypF6 g7P`: no `OpStep6` and no `IntrStep6`, so not `WalkStep6`.
The four class steps have producers on full.walk with their own named premises
(`OpStepWildF6.allocaStep6W`, `PtrOpI2PSimF6.ptrOpStep6W'`, `Sim.LdStStepW6.storeStep6W`/`loadStep6W`);
this instance keeps them as premises.

**Mutation.** Two more heads (`take 8`) add `%y = ptrtoint ptr %q to i64` (`ptrOp`) and
`%c = icmp eq i64 %y, %x`, which is of class `op` (`g7_head8_op`). No class among the four holds of it
(`g7_pre8_not_cls`), so the four steps do not give `PreSteps6` past the `load` this way: the `icmp`
needs `OpStep6`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Bridge (MemMap)
open Equiv.Corr (CorrWith FnWit VDef VBlock)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.F6 (Reach6 VSteps6 VStep6 RunHypF6)
open Equiv.Whole.GlueF6Step (R_F6R ExcusedV6)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.WalkStepF6 (WalkStep6On)
open Equiv.Whole.RelF6Lock (Mid6 WalkStep6)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.WalkStepF6 (cls6 Cls6 AllocaStep6 PtrOpStep6 StoreStep6 LoadStep6)
open Equiv.Whole.ReachDriverF6 (PreSteps6 reach_driver6_pre)
open Equiv.Whole.LdstReachedF6 (g7P g7B0)

set_option autoImplicit false

namespace Equiv.Whole.ReachDriverF6PerHeadExamples

/-- The four classes of `g7_roundtrip.ll`'s prefix up to its `load`. -/
def Cls4 (i : Equiv.Whole.RunHypF3.VInstrT) : Prop :=
  cls6 i.1.2 = .alloca ∨ cls6 i.1.2 = .ptrOp ∨ cls6 i.1.2 = .store ∨ cls6 i.1.2 = .load

instance (i : Equiv.Whole.RunHypF3.VInstrT) : Decidable (Cls4 i) := by unfold Cls4; infer_instance

/-- A head of one of the four classes is not a call, so not a user call. -/
theorem isUCall_of_cls4 {i : Equiv.Whole.RunHypF3.VInstrT} (h : Cls4 i) :
    Equiv.Whole.RelF4.isUCall i = false := by
  obtain ⟨⟨id, ins⟩, md⟩ := i
  cases ins <;> first | rfl | simp [Cls4, cls6] at h

section Steps
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)

/-- **`PreSteps6` from four class steps**: a prefix whose heads are all `alloca`, `ptrOp`, `store` or
`load` needs only `AllocaStep6`, `PtrOpStep6`, `StoreStep6` and `LoadStep6`. -/
theorem preSteps6_of_four {wild : Bool} (hAl : AllocaStep6 p ws m F genv o wild)
    (hPtr : PtrOpStep6 p ws m F genv o wild) (hSt : StoreStep6 p ws m F genv o wild)
    (hLd : LoadStep6 p ws m F genv o wild) (pre : code dtyp) (hcls : ∀ i ∈ pre, Cls4 i) :
    PreSteps6 p ws m F genv o wild pre := by
  intro i hi
  have h := hcls i hi
  refine ⟨isUCall_of_cls4 h, ?_⟩
  rcases h with h | h | h | h
  · exact ⟨_, hAl, h⟩
  · exact ⟨_, hPtr, h⟩
  · exact ⟨_, hSt, h⟩
  · exact ⟨_, hLd, h⟩

end Steps

/-! ## Instance: `g7_roundtrip.ll` through its `load` -/

/-- `g7_roundtrip.ll`'s six heads up to its `load` are of the four classes. -/
theorem g7_pre6_cls : ∀ i ∈ g7B0.blk_code.take 6, Cls4 i := by decide +kernel

/-- **`g7_roundtrip.ll` past its `load`, through the per-head driver** (rule-6 instance). From
`R_F6R … true` at a position whose code is the entry block's, the four class steps `AllocaStep6`,
`PtrOpStep6`, `StoreStep6` and `LoadStep6` at `wild := true`, and `RunHypF6 g7P`, F6's machine reaches
a position after the `load` (code `drop 6`) where `R_F6R … true` holds, unless LLVM2Lean's rest of the
block is UB. -/
theorem g7_load_reached_pre (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
    (genv : rmap dvalue) (o : Orc)
    (hrun : RunHypF6 g7P)
    (hAl : AllocaStep6 g7P ws m F genv o true) (hPtr : PtrOpStep6 g7P ws m F genv o true)
    (hSt : StoreStep6 g7P ws m F genv o true) (hLd : LoadStep6 g7P ws m F genv o true)
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL}
    (hR : R_F6R g7P ws m F genv o μ x cv cl true) (hx : x.top.code = g7B0.blk_code) :
    (∃ μ' x', μ.Le μ' ∧ VSteps6 (Equiv.Corr.lower g7P) F x x' ∧ x'.callers = x.callers ∧
      x'.top.code = g7B0.blk_code.drop 6 ∧ R_F6R g7P ws m F genv o μ' x' cv cl true) ∨
    (∃ (msg' : String) (s' : St), ∀ X, cl.run X = .ret [] (.error (.ub msg'), s')) :=
  reach_driver6_pre g7P ws m F genv o hrun hR _ _ (by rw [hx, List.take_append_drop])
    (preSteps6_of_four g7P ws m F genv o hAl hPtr hSt hLd _ g7_pre6_cls)

/-! ## Mutation: one `icmp` further -/

/-- The eighth head of `g7_roundtrip.ll`'s entry block, `%c = icmp eq i64 %y, %x`, is of class `op`. -/
theorem g7_head8_op : (g7B0.blk_code[7]?).map (fun i => cls6 i.1.2) = some .op := by decide +kernel

/-- **Mutation**: past the `icmp` (`take 8`) some head has none of the four classes, so the four class
steps do not cover the prefix; it needs `OpStep6`. -/
theorem g7_pre8_not_cls : ¬ ∀ i ∈ g7B0.blk_code.take 8, Cls4 i := by decide +kernel

end Equiv.Whole.ReachDriverF6PerHeadExamples
