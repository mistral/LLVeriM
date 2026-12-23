import Equiv.Whole.CallDefF6
import Equiv.Whole.CallDefF6RetProof

/-!
# `CallDef6` with its parts discharged

`CallDefF6.callDef6` proves `CallStepF6.CallDef6` from `CorrWith`, `InF6` and two named `Prop`s:
part (a), `CalleeEntryF6.CalleeEntry6`, and part (c), `CallDefF6Ret.CallDef6Resume`. Both are
proved: (a) by `CalleeEntryF6.calleeEntry6`, (c) by `CallDefF6Ret.callDef6Resume`
(`CallDefF6RetProof`). `callDef6_closed` applies `callDef6` to these two proofs, so the call of a
definition at F6 holds under `CorrWith` and `InF6` alone.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Corr (CorrWith FnWit)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.CallDefF6


section Wire
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)

/-- **The call of a definition, F6, with parts (a) and (c) discharged** (`callDef6` at
`CalleeEntryF6.calleeEntry6` and `CallDefF6Ret.callDef6Resume`). -/
theorem callDef6_closed (hC : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p) :
    CallStepF6.CallDef6 p ws m F genv o :=
  callDef6 p ws m F genv o hC hp CalleeEntryF6.calleeEntry6 CallDefF6Ret.callDef6Resume

end Wire

end Equiv.Whole.CallDefF6
