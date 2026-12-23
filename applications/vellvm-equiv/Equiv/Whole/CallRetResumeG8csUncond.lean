import Equiv.Whole.CallRetResumeG8csF6
import Equiv.Whole.RunHypG8csF6State
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr
open LLVM2Lean.IR FVM
open Equiv.Bridge (PtrMap ValRel MemMap PtrRel)
open Equiv.Corr (CorrWith CorrP FnWit VDef)
open Equiv.Whole.GlueF1 (SegV SegL entryV FunTable entryMainV)
open Equiv.Whole.GlueF3 (mainPos0 mainPosArgc ArgcFileOk PadG)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.RunHypF3 (FTab VPos)
open Equiv.Whole.F6 (Entry6 initAns6 oracleOf6 Reach6 RunHypF6 AddrAdmissible VStep6 VSteps6 Rq6 OracleFrom6)
open Equiv.Whole.RelF6 (MemF6)
open Equiv.Whole.GlueF6Step (StepF6 R_F6R)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-!
# g8_callee_store: the resume into @main at `wild := true`, with `hI` discharged

`CallRetResumeG8csF6.g8cs_resume_rf6_reached` takes `hI : ∀ F x, Reach6 csP F x → G8csFacts x`.
`G8csFacts x` is `G8csShape x ∧ G8csState x`, and both halves hold at every reached position
with no premise: `RunHypG8csF6.g8csShape_of_reach` and `RunHypG8csF6State.g8csState_of_reach`.
So `g8cs_resume_rf6_reached_full` has the same conclusion and no premise apart from the
file name. This is the g8cs counterpart of `ReachRF6G7Uncond.g7_rf6_reached_full`.

What stays open is what the conclusion discloses: the LLVM2Lean UB/`ok` disjuncts.
-/

namespace Equiv.Whole.CallRetResumeG8csUncond
open Equiv.Whole.RunHypG8csF6 (csP csM csMainB0 G8csFacts g8csShape_of_reach)
open Equiv.Whole.RunHypG8csF6State (g8csState_of_reach)
open Equiv.Whole.CallRetResumeG8csF6 (g8cs_resume_rf6_reached)

/-- **`hI` for g8_callee_store**, with no premise: `G8csFacts` at every reached position. -/
theorem g8csFacts_of_reach : ∀ F x, Reach6 csP F x → G8csFacts x :=
  fun _ _ h => ⟨g8csShape_of_reach h, g8csState_of_reach h⟩

/-- **The resume into @main, with no premise** (`g8cs_resume_rf6_reached` at
`g8csFacts_of_reach`). The real `initModule` and @main run reach the call position `y`
(`csMainB0.blk_code.drop 3`), step through a position `x1` one frame deep (@put) and back to a
position `x2` in @main after @put's `ret void`, with `R_F6R … true` at `x2`; or one of the
disclosed LLVM2Lean alternatives holds. -/
theorem g8cs_resume_rf6_reached_full (file : String) :
    ∃ (ws : List FnWit) (F : FTab) (genv : rmap dvalue) (f : FnId) (fn : Func) (s1 : St) (n : Nat),
      mainIdx csM = some f ∧ csM.funcs[f]? = some fn ∧
      (letI : Who := Who.main; (initModule csM : M Unit)).run (oracleOf6 csP csM file)
        { mem := Mem.empty } = .ret [] (.ok (), s1) ∧
      ((∃ (μ2 : MemMap) (y x1 x2 : VPos) (cv2 : SegV) (cl2 : SegL),
        y.callers = [] ∧ y.top.code = csMainB0.blk_code.drop 3 ∧
        VSteps6 (Equiv.Corr.lower csP) F y x1 ∧ x1.callers.length = 1 ∧
        VSteps6 (Equiv.Corr.lower csP) F x1 x2 ∧ x2.callers = [] ∧
        R_F6R csP ws csM F genv (oracleOf6 csP csM file) μ2 x2 cv2 cl2 true) ∨
      (∃ (msg' : String) (s' : St), ∀ X,
        (GlueF4.entryL4 csM (oracleOf6 csP csM file) f fn [] s1 n).run X =
          .ret [] (.error (.ub msg'), s')) ∨
      (∃ (r : (Label × Env) ⊕ LLVM2Lean.IR.Ret) (s' : St), ∀ X,
        (GlueF4.entryL4 csM (oracleOf6 csP csM file) f fn [] s1 n).run X = .ret [] (.ok r, s')) ∨
      (∃ (μ1 : MemMap) (x1 : VPos) (cv1 : SegV) (cl1 : SegL), x1.callers.length = 1 ∧
        R_F6R csP ws csM F genv (oracleOf6 csP csM file) μ1 x1 cv1 cl1 true ∧
        ((∃ (msg' : String) (s' : St), ∀ X, cl1.run X = .ret [] (.error (.ub msg'), s')) ∨
         (∃ (r : (Label × Env) ⊕ LLVM2Lean.IR.Ret) (s' : St), ∀ X, cl1.run X = .ret [] (.ok r, s'))))) :=
  g8cs_resume_rf6_reached file g8csFacts_of_reach

end Equiv.Whole.CallRetResumeG8csUncond
