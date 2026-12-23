import Equiv.Whole.LibOkExactF4Closed

/-!
# Rule 6 for `LibOkExactF4Closed`

* **Instance** `putchar_lockMain0F4'_closed`: the lock for `i32 main()` at `LibOk'` at the corpus
  file `data/p3d-programs/F4/putchar.ll` and oracle `o2` (`libOk'_putchar_o2`, start `start_putchar`),
  with the leaves `LibOkExactF4Closed.pinLeavesF4`: unconditional.
* **Mutation at the relation's closure**, `not_curOk_putchar_oC`: the
  instance's relation is `RPin … 0 (pure [])`, closed under `StepF4'` by
  `LibOkExactLockGlue.lockF4'_pinF4 pinLeavesF4 … (hOk : CurOk F4_putcharM 0 (pure []) o)`. At `o2` its
  closure premise holds (`curOk_putchar_o2`). At `oC` (`abort` from the fifth environment answer on) it
  fails at a cursor that the same run reaches: the third `putchar` call (`curC_oC`, nine machine steps
  from `main`'s start that `o2` and `oC` share), where `LibCallOkAt` is false
  (`LibOkExactLockGlueExamples.not_libCallOkAt_cM`). Unlike the entry-premise mutation
  (`LibOkExactLockMain0Examples.not_libOk'_putchar_oC`), this refutes the closure premise per cursor.
  The two oracles also separate LLVM2Lean's run there: at `oC` the third call's environment step has no
  successor (`stuck_putchar_oC`, step 11), and at `o2` it continues (`step_putchar_o2`).

Standard axioms only; no `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.LibOkExactF4ClosedExamples

open Equiv.Bridge (PtrMap MemMap)
open Equiv.Corr (CorrWith FnWit VDef InF4D InF4L)
open Equiv.Ops (MemF3)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr LLVM2Lean.IR FVM
open Equiv.Whole.GlueF1 (entryMainV SegV SegL)
open Equiv.Whole.GlueF3 (mainPos0)
open Equiv.Whole.RunHypF3 (VPos)
open Equiv.Whole.ExamplesRunF4 (F4_putcharP F4_putcharV F4_putcharM inF4_F4_putchar lower_F4_putchar
  corrP_F4_putchar scalarParams_F4_putchar)
open Equiv.Whole.PrefixLockLibIoExamples (putcharW corrWith_putchar mainDef b0 mainFn mainDef_get hb0)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **Instance** at `putchar.ll`'s `@main` and `o2`, unconditional: the lock's relation holds at the
real entry pair and is closed under `StepF4'`. -/
theorem putchar_lockMain0F4'_closed :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS) (σ2 : state) (va : ptr)
      (s1 : St) (μ0 : MemMap),
      (haveI : Who := Who.main; (initModule F4_putcharM : M Unit).run LibOkExactF4StmtExamples.o2
        { mem := Mem.empty } = .ret [] (.ok (), s1)) ∧
      ∃ R : MemMap → VPos → SegV → SegL → Prop,
        (∃ n, R μ0 (mainPos0 mainDef b0 s0 σ2 va) (entryMainV mainDef b0 s0 σ2 va)
          (GlueF4.entryL4 F4_putcharM LibOkExactF4StmtExamples.o2 0 mainFn [] s1 n)) ∧
        ∀ μ x cv cl, R μ x cv cl →
          GlueF4.StepF4' F F4_putcharM LibOkExactF4StmtExamples.o2 F4_putcharV R μ x cv cl :=
  LibOkExactLockMain0Examples.putchar_lockMain0F4' LibOkExactF4Closed.pinLeavesF4

/-- The closure premise of the instance's relation at `o2`: `CurOk` from `LibOk'` (`lockF4'_pinF4`'s
`hOk` as `lockMain0F4'` supplies it). -/
theorem curOk_putchar_o2 :
    LibOkExactLockGlue.CurOk F4_putcharM 0 (pure []) LibOkExactF4StmtExamples.o2 :=
  LibOkExactLockGlue.curOk_of_libOk' LibOkExactLockMain0Examples.libOk'_putchar_o2
    LibOkExactLockMain0Examples.start_putchar

/-- **Mutation** (relation-level): at `oC` the closure premise of the instance's relation fails at
the reached third `putchar` call (`LibOkExactLockGlueExamples.curC_oC`), so `lockF4'_pinF4` does not
close `RPin F4_putcharV putcharW F4_putcharM _ _ oC 0 (pure [])`. `LibOkExactLockGlueExamples.cM` is
`F4_putcharM` (the same `ll_file%` of `data/p3d-programs/F4/putchar.ll`). -/
theorem not_curOk_putchar_oC :
    ¬ LibOkExactLockGlue.CurOk F4_putcharM 0 (pure []) LibOkExactLockGlueExamples.oC :=
  LibOkExactLockGlueExamples.not_curOk_cM

/-- At `oC`, LLVM2Lean's run from `main`'s start stops at the third `putchar`'s environment step
(machine step 11: the `abort` answer ends the run). -/
theorem stuck_putchar_oC :
    LibOkExact.stepL F4_putcharM LibOkExactLockGlueExamples.oC
      (LibOkExactLockGlueExamples.y LibOkExactLockGlueExamples.oC 11) = none := by
  decide +kernel

/-- At `o2`, the same step continues. -/
theorem step_putchar_o2 :
    LibOkExact.stepL F4_putcharM LibOkExactF4StmtExamples.o2
        (LibOkExactLockGlueExamples.y LibOkExactF4StmtExamples.o2 11) =
      some (LibOkExactLockGlueExamples.y LibOkExactF4StmtExamples.o2 12) := by
  decide +kernel

end Equiv.Whole.LibOkExactF4ClosedExamples
