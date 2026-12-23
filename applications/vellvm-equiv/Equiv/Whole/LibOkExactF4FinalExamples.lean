import Equiv.Whole.LibOkExactF4Final
import Equiv.Whole.LibOkExactLockMain0Examples

/-!
# Rule 6 for `LibOkExactF4Final`

`pinLeavesF4_of_lib` only wires closed families into `pinLeavesF4_of`, so its instances are the
wired parts' own (`TermPin4Examples`, `RelF4LockPinExamples`, `LibOkExactLockGlueExamples`). The
lock instance at `putchar.ll` is restated here with `hLv := pinLeavesF4_of_lib hPc hPs`, so it now
rests on the two library-call leaves alone:

* **Instance** `putchar_lockMain0F4'_lib`: `LibOkExactLockMain0Examples.putchar_lockMain0F4'` at
  `o2` (`libOk'_putchar_o2`), given `LeafF4 PinPutchar4` and `LeafF4 PinPuts4`.
* **Mutation**: `LibOkExactLockMain0Examples.not_libOk'_putchar_oC`, at the same program and start
  (`start_putchar`), refutes the entry premise `LibOk'` at `oC`.

Once both leaves are proved, the instance is restated with them, unconditionally.
Standard axioms only; no `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.LibOkExactF4FinalExamples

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
open Equiv.Whole.LibOkExactLockGlue (LeafF4)
open Equiv.Whole.LibCallPin4 (PinPutchar4 PinPuts4)
open Equiv.Whole.ExamplesRunF4 (F4_putcharP F4_putcharV F4_putcharM inF4_F4_putchar lower_F4_putchar
  corrP_F4_putchar scalarParams_F4_putchar)
open Equiv.Whole.PrefixLockLibIoExamples (putcharW corrWith_putchar mainDef b0 mainFn mainDef_get hb0)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **Instance** at `putchar.ll`'s `@main` and `o2`, given only the two library-call leaves. -/
theorem putchar_lockMain0F4'_lib (hPc : LeafF4 PinPutchar4) (hPs : LeafF4 PinPuts4) :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS) (σ2 : state) (va : ptr)
      (s1 : St) (μ0 : MemMap),
      (haveI : Who := Who.main; (initModule F4_putcharM : M Unit).run LibOkExactF4StmtExamples.o2
        { mem := Mem.empty } = .ret [] (.ok (), s1)) ∧
      ∃ R : MemMap → VPos → SegV → SegL → Prop,
        (∃ n, R μ0 (mainPos0 mainDef b0 s0 σ2 va) (entryMainV mainDef b0 s0 σ2 va)
          (GlueF4.entryL4 F4_putcharM LibOkExactF4StmtExamples.o2 0 mainFn [] s1 n)) ∧
        ∀ μ x cv cl, R μ x cv cl →
          GlueF4.StepF4' F F4_putcharM LibOkExactF4StmtExamples.o2 F4_putcharV R μ x cv cl :=
  LibOkExactLockMain0Examples.putchar_lockMain0F4' (LibOkExactF4Final.pinLeavesF4_of_lib hPc hPs)

end Equiv.Whole.LibOkExactF4FinalExamples
