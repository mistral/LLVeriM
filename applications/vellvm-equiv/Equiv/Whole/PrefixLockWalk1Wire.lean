import Equiv.Whole.PrefixLockWalk1
import Equiv.Whole.UBFreeF4ConverseWalk
import Equiv.Whole.UBFreeF4ConverseLib

/-!
# walk1 and the single-step converse wrappers

`PrefixLockWalk1.walkStep4X1` proves `walkStep4X1_stmt` from two premises, `WalkOk4X1` and
`WalkLib4X1`. This file discharges them:

* `walkOk4X1`: `WalkOk4X1` is `UBFreeF4Converse4.walk_ok4_exact1`.
* `walkLib4X1`: `WalkLib4X1` is `RelF4.walk_step4_lib_exact1`. It has no site
  premise: `LibSiteMemX` is discharged (`llvm.mem*` by `memIntr_sim4E`'s `MetaSame`).
* `walkStep4X1_wired`: `walkStep4X1_stmt`, unconditionally.
* `walkOk4X1At`, `walkLib4X1Os`, `walkStep4X1Os_wired`: the same on `MidBlockF4Os` (the OS state
  unstarted at the block state), from `walk_ok4_exact1_at` and `walk_step4_lib_exact1_os`.
-/

namespace Equiv.Whole.PrefixLockWalk1Wire

open Equiv.Whole.PrefixLockWalk1
open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel)
open Equiv.Corr (CorrWith FuncRel FnWit VDef VBlock InF4D InF4L codeSlots slotOf CodeRel InstRel
  ExpInstRel)
open Equiv.Ops (MemInv PtrFragCanon)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.Scope (vblockOf)
open Equiv.Sim.InstrF3 (CodeSim3 NotArgv)
open Equiv.Sim.InstrF4Mem (CodeSim4A CodeOk4A NoFrag4 GlobalOpd)
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RelF4
open Equiv.Whole.RelF3Excused (StackAt)
open Equiv.Whole.RelF3 (LogMatch)

/-- `WalkOk4X1` is `walk_ok4_exact1`. -/
theorem walkOk4X1 : WalkOk4X1 := by
  intro q ws m F genv o hC hD hL μ x w d cv cl hH hS hG hGLog hLib
  exact Equiv.Whole.UBFreeF4Converse4.walk_ok4_exact1 q ws m F genv o hC hD hL hH hS hG hGLog hLib

/-- `WalkLib4X1` is `walk_step4_lib_exact1`. -/
theorem walkLib4X1 : WalkLib4X1 := by
  intro q ws m F genv o hC hD hL μ x w d cv cl hH hS hG hGLog hLib hM i c hcode hnc n hli hLO
  exact walk_step4_lib_exact1 q ws m F genv o hC hD hL hH hS hG hGLog hLib hM i c hcode hnc n hli hLO

/-- **walk1, wired**: `walkStep4X1_stmt`, with no premise left. -/
theorem walkStep4X1_wired : Equiv.Whole.PrefixLockInstrLeg.walkStep4X1_stmt :=
  walkStep4X1 walkOk4X1 walkLib4X1

/-- `WalkOk4X1At` is `walk_ok4_exact1_at`. -/
theorem walkOk4X1At : WalkOk4X1At := by
  intro q ws m F genv o hC hD hL μ x w d cv cl hH hS hG hGLog hLib
  exact Equiv.Whole.UBFreeF4Converse4.walk_ok4_exact1_at q ws m F genv o hC hD hL hH hS hG hGLog hLib

/-- `WalkLib4X1Os` is `walk_step4_lib_exact1_os`. -/
theorem walkLib4X1Os : WalkLib4X1Os := by
  intro q ws m F genv o hC hD hL μ x w d cv cl hH hS hG hGLog hLib hM i c hcode hnc n hli hLO
  exact walk_step4_lib_exact1_os q ws m F genv o hC hD hL hH hS hG hGLog hLib hM i c hcode hnc n hli hLO

/-- **walk1 on `MidBlockF4Os`, wired**: `walkStep4X1Os_stmt`, with no premise left. -/
theorem walkStep4X1Os_wired : Equiv.Whole.PrefixLockInstrLeg.walkStep4X1Os_stmt :=
  walkStep4X1Os walkOk4X1At walkLib4X1Os

end Equiv.Whole.PrefixLockWalk1Wire
