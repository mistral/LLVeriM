import Equiv.Ops.MemEntryMain
import Equiv.Ops.MemInvInitF4Low
import Equiv.Ops.MemInvInitF4Free

/-!
# `memInv_init` for F4 in `MemF3` form (the F4 locks' entry premises)

`RelF4.lock_main0_F4` and `RelF4.lock_main_argc_F4` take the entry memory as
`MemF3` (`Ops/MemF3.lean`), plus `accessFree`, `NoStack`, `PadG` and the globals' pointers
(`GlueF4.GlobalsInv`). This file states F4's entry results in that form, as
`MemInvInitMain.memF3_init_main0_pushed` / `memF3_init_argc` do for F3:

* **`memF3_of_initF4`**: `MemInv`, `SizeBound`, `NoCopy`, `PtrFragCanon`, `VAddrBound`, `NoStack`
  and `PadG` assemble `MemF3` (`nofrag` from `NoStack.nofrag`; `padG` is `PadG`). F3's
  `memF3_of_init` takes `NoPad` instead, which fails with globals (their initialiser padding).
* **`memF3_init_F4_main0_pushed`** (`i32 @main()`, `lock_main0_F4`): from
  `MemEntryMain.memInv_init_F4_main0_pushed`, at Vellvm's `σ2` (after `@main`'s push and the
  varargs `alloca`/store) against `sL.mem.pushFrame`.
* **`memF3_init_F4_argc`** (`i32 @main(i32, ptr)`, file `"todo"`, `lock_main_argc_F4`): from
  `MemInvInitF4.memInv_init_F4_argc'`, at `s0.1` against `sL.mem` (the argc lock pushes itself,
  `R_F4_callee_entry`), with `argv`'s `PtrRel`.

Both take `hs : globalsSmall q = true` in place of `GlobalsLow` (`globalsLow_of_small`), so the
glue discharges the size premise with one citation from `InF4D` (`globalsSmall_of_inF4D`),
and both also conclude `sL.accessFree = true` (`MemInvInitF4Free`) and `NoStack sL.mem`,
`PadG μ0 sL.mem` and `GlobalsRel μ0 q s0.2.2 sL` (`GlueF4.GlobalsInv`'s statement) at the
unpushed memory, as the locks take them. Rule 6 is in `MemF3InitF4Examples`.
-/

namespace Equiv.Ops.MemF3InitF4

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Equiv.Bridge Equiv.Ops Equiv.Ops.LiveBound Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitMain
open Equiv.Ops.MemInvInitF4 Equiv.Ops.MemEntryMain
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open LLVM2Lean FVM LLVM2Lean.IR
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- **`MemF3` from F4's entry conjuncts**: `NoStack` gives `nofrag`, `PadG` is `padG`. -/
theorem memF3_of_initF4 {μ : MemMap} {σ : VState} {m : Mem} (h1 : MemInv μ σ m)
    (h2 : SizeBound μ m) (h3 : NoCopy m) (h4 : PtrFragCanon μ σ m) (h5 : VAddrBound μ σ m)
    (h6 : NoStack m) (h7 : PadG μ m) : MemF3 μ σ m :=
  ⟨h1, h2, h3, h4, h5, h6.nofrag, h7⟩

/-- **`memInv_init` for F4 in `lock_main0_F4`'s form** (`i32 @main()`). -/
theorem memF3_init_F4_main0_pushed {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0)
    (hs : globalsSmall q = true) (o : Orc) (sL : St)
    (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret [] (.ok (), sL))
    (dt : Vellvm.Syntax.DynamicTypes.dtyp) (n : N) (align : Option N)
    (hv : Vellvm.Syntax.DynamicTypes.dtyp_eqb dt (.DTYPE_Base .DTYPE_Void) = false)
    {σ1 : VState} {va}
    (hr1 : runMemE (handle_memoryM (Alloca dt n align)) (VState.push s0.1) = .raise_ret (σ1, va))
    (v : Vellvm.Semantics.DynamicValues.dvalue) {σ2 : VState} {u : Unit}
    (hr2 : runMemE (handle_memoryM (Store dt va v)) σ1 = .raise_ret (σ2, u)) :
    ∃ μ0, MemF3 μ0 σ2 sL.mem.pushFrame ∧ sL.accessFree = true ∧ NoStack sL.mem ∧
      PadG μ0 sL.mem ∧ GlobalsRel μ0 q s0.2.2 sL := by
  obtain ⟨μ0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := memInv_init_F4_main0_pushed hM hba hV
    (globalsLow_of_small hM hba hV hs) o sL hrun dt n align hv hr1 v hr2
  have hP : PadG μ0 sL.mem := by
    intro b o' hp; simpa [LLVM2Lean.IR.Mem.meta?_pushFrame] using h7 b o' hp
  exact ⟨μ0, memF3_of_initF4 h1 h2 h3 h4 h5 h6 h7, initModule_accessFree (heval_of hM) hrun,
    h6, hP, h8⟩

/-- **`memInv_init` for F4 in `lock_main_argc_F4`'s form** (`i32 @main(i32, ptr)`, file
`"todo"`), with `argv` related. -/
theorem memF3_init_F4_argc {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0)
    (hs : globalsSmall q = true)
    (f : FnId) (file : String) (hfile : file = "todo") (o : Orc) (pl : Ptr) (sL : St)
    (hrun : (Sim.L.mainSetupL m f file : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) :
    ∃ μ0, MemF3 μ0 s0.1 sL.mem ∧ PtrRel μ0.ι (Z.ofInt 8, some [N.ofNat 1]) (.val pl) ∧
      sL.accessFree = true ∧ NoStack sL.mem ∧ PadG μ0 sL.mem ∧ GlobalsRel μ0 q s0.2.2 sL := by
  obtain ⟨μ0, h1, h2, h3, hp, h4, h5, h6, h7, h8⟩ :=
    memInv_init_F4_argc' hM hba hV hs f file hfile o pl sL hrun
  exact ⟨μ0, memF3_of_initF4 h1 h2 h3 h4 h5 h6 h7, hp, mainSetupL_accessFree (heval_of hM) hrun,
    h6, h7, h8⟩

end Equiv.Ops.MemF3InitF4
