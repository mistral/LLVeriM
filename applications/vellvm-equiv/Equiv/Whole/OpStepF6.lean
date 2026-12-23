import Equiv.Whole.OpSimF6

/-!
# `opStep6`/`allocaStep6` by `OpSimF6`'s dispatch

`WalkOkF6` states the two class lemmas `opSim6`/`allocaSim6` (`CodeStep6` at
`cls6 = op`/`alloca`), and the `WalkStepF6` hypotheses `opStep6`/`allocaStep6` they give through
`walkStep6On_of_sim`. `OpSimF6` imports `WalkOkF6` and proves the class lemmas from named per-head
helpers (`opSim6'`/`allocaSim6'`), so the four declarations live here, after `OpSimF6`, under their
original names in namespace `Equiv.Whole.WalkOkF6`. The statements are `WalkOkF6`'s.

Status: the four are proved from `OpSimF6`'s helpers. They inherit the helpers' remaining `sorry`s
(`op_sim6_ptrFree`, `select_sim6`, `extract_sim6`, `insert_sim6`, `fop_sim6`, `gep_sim6`,
`alloca_sim6`).
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Bridge (MemMap VState)
open Equiv.Corr (CorrWith FnWit VDef VBlock InstRel)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF4 (RootsF4 ActsF4 LocalsInLogG maskSc LeafConcl4)
open Equiv.Whole.RelF6 (MemF6 InvF6 MidBlockF6)
open Equiv.Whole.F6 (Reach6 VSteps6 VStep6 Rq6 OracleFrom6)
open Equiv.Whole.GlueF6Step (ExcusedV6 Bad6 CodeKeep6)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.RelF6Lock (Mid6 WalkStep6)
open Equiv.Whole.WalkStepF6
open Equiv.Sim.InstrF3 (PtrIn NoNoprov)
open Equiv.Sim.LocalsLive4 (HeapPtr GlobalPtr GlobalsLive4)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.WalkOkF6

section Classes
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)

/-- **The per-instruction simulation of an operation** (`cls6 = op`; `InstrF5`'s op case at F6):
`OpSimF6.opSim6'`, the dispatch on the op head. -/
theorem opSim6 (hC : CorrWith ws (Equiv.Corr.lower p) m) (hP : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p) :
    CodeStep6 p ws m F genv o (fun i => cls6 i.1.2 = .op) :=
  OpSimF6.opSim6' p ws m F genv o hC hP hF6 hrun

/-- **The per-instruction simulation of an `alloca`** (`cls6 = alloca`; `InstrF5`'s alloca case at
F6, with the placement read from the oracle, `Rq6`'s `.place`): `OpSimF6.alloca_sim6`. -/
theorem allocaSim6 (hC : CorrWith ws (Equiv.Corr.lower p) m) (hP : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p) :
    CodeStep6 p ws m F genv o (fun i => cls6 i.1.2 = .alloca) :=
  OpSimF6.allocaSim6' p ws m F genv o hC hP hF6 hrun

/-- **`OpStep6` holds on F6** (`WalkStepF6`'s named hypothesis, discharged). -/
theorem opStep6 (hC : CorrWith ws (Equiv.Corr.lower p) m) (hP : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p)
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F)
    (hSBR : Equiv.Whole.MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o) :
    OpStep6 p ws m F genv o :=
  walkStep6On_of_sim p ws m F genv o hC hP hF6 hrun hMPS hSBR (fun _ h => libIntr_none_of_cls h (by decide))
    (opSim6 p ws m F genv o hC hP hF6 hrun)

/-- **`AllocaStep6` holds on F6** (`WalkStepF6`'s named hypothesis, discharged). -/
theorem allocaStep6 (hC : CorrWith ws (Equiv.Corr.lower p) m) (hP : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p)
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F)
    (hSBR : Equiv.Whole.MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o) :
    AllocaStep6 p ws m F genv o :=
  walkStep6On_of_sim p ws m F genv o hC hP hF6 hrun hMPS hSBR (fun _ h => libIntr_none_of_cls h (by decide))
    (allocaSim6 p ws m F genv o hC hP hF6 hrun)

end Classes

end Equiv.Whole.WalkOkF6
