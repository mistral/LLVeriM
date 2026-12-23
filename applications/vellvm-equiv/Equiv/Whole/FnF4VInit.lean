import Equiv.Whole.FnF4Defs
import Equiv.Ops.MemInvInitF4Call

/-!
# `FnF4.VPreCall`

`Ops.MemInvInitF4.VPreC` is `FnF4.VPreCall` word for word (`vPreCall_eq`, `rfl`). The two leaves
for (`∃ μ0, EntryMap p m o μ0`), restated at `VPreCall`: `memInv_init_F4_call_pad` and
`globalsLow_call`.
-/

namespace Equiv.Whole.FnF4

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Equiv.Bridge Equiv.Ops Equiv.Ops.LiveBound Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitMain
open Equiv.Ops.MemInvInitF4
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open LLVM2Lean FVM LLVM2Lean.IR
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

theorem vPreCall_eq (q : mcfg dtyp) (s0 : FusedS) : VPreCall q s0 = VPreC q s0 := rfl

/-- **`memInv_init_F4_call_pad` at `VPreCall`**. -/
theorem memInv_init_F4_call_pad {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPreCall q s0)
    (hlow : GlobalsLow q s0.2.2) (o : Orc) (sL : St)
    (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret [] (.ok (), sL)) :
    ∃ μ0, MemInv μ0 s0.1 sL.mem ∧ SizeBound μ0 sL.mem ∧ NoCopy sL.mem ∧
      PtrFragCanon μ0 s0.1 sL.mem ∧ VAddrBound μ0 s0.1 sL.mem ∧ NoStack sL.mem ∧
      PadG μ0 sL.mem ∧ GlobalsRel μ0 q s0.2.2 sL ∧ GlobalsBlk μ0 q m s0.2.2 sL.mem ∧
      μ0.pad = padF4 m :=
  MemInvInitF4.memInv_init_F4_call_pad hM hba hV hlow o sL hrun

/-- **`GlobalsLow` at `VPreCall` from `InF4D`**. -/
theorem globalsLow_call {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPreCall q s0)
    (hD : Equiv.Corr.InF4D q) : GlobalsLow q s0.2.2 :=
  MemInvInitF4.globalsLow_call hM hba hV hD

end Equiv.Whole.FnF4
