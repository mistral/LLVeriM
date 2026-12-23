import Equiv.Ops.MemInvInitF4

/-!
# `MemInv` across `@main`'s push for F4 modules

`memInv_init_F4_main0`/`_argc` relate Vellvm's state after
`build_main_args` and `build_global_environment` (`s0`) to LLVM2Lean's after `initModule` (or
`mainSetupL`). The F4 lock (`GlueF4.e1ok_main0_F4`'s `hlock`) takes the relation one
step later, after `@main`'s call has started on both sides:

* **Vellvm** pushes `@main`'s frame, then makes the main-only varargs `alloca` and its store
  (`σ1`, `σ2`); the varargs block is **Vellvm-only** (`MemInv.push_vonly`), so it adds no mapped
  block and no fragment;
* **LLVM2Lean** pushes a frame (`Mem.pushFrame`), and allocates nothing.

This is `MemInvInitMain.main_varargs_F3` (F3's slice) applied to F4's end state. The F4-only
conjuncts carry over unchanged:
* `GlobalsRel`: the map's `ι` is unchanged (`main_varargs_F3` gives `μ'.ι = μ.ι`), Vellvm's global
  environment is not touched by the push, and LLVM2Lean's address table is the same `St`;
* `PadG`: `μ'.pad = μ.pad` (`MemMap.Le.pad`), and `pushFrame` changes no block record
  (`Mem.meta?_pushFrame`).

Results:
* `PadG.push`, `GlobalsRel.of_ι`: the two carry lemmas.
* **`memInv_init_F4_main0_pushed`** (`i32 @main()`).
* **`memInv_init_F4_argc_pushed`** (`i32 @main(i32, ptr)`, file `"todo"`, H13), with `argv`'s
  `PtrRel` carried at the same `ι`.
-/

namespace Equiv.Ops.MemEntryMain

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

/-- `PadG` survives a map extension that keeps `pad` (`MemMap.Le`) and a frame push. -/
theorem PadG.push {μ μ' : MemMap} {m : Mem} (h : PadG μ m) (hle : μ.Le μ') :
    PadG μ' m.pushFrame := by
  intro b o hp
  rw [hle.pad] at hp
  simpa [LLVM2Lean.IR.Mem.meta?_pushFrame] using h b o hp

/-- `GlobalsRel` depends on the map only through `ι`. -/
theorem GlobalsRel.of_ι {μ μ' : MemMap} {q : mcfg dtyp} {genv : rmap dvalue} {s : St}
    (h : GlobalsRel μ q genv s) (hι : μ'.ι = μ.ι) : GlobalsRel μ' q genv s := by
  intro i g hg
  obtain ⟨pv, pl, h1, h2, h3⟩ := h i g hg
  exact ⟨pv, pl, h1, h2, hι ▸ h3⟩

/-- **`memInv_init` for F4 in the lock's form, `i32 @main()`** (`GlueF4.e1ok_main0_F4`'s
`hlock`): `memInv_init_F4_main0`, then `main_varargs_F3` on Vellvm's push, varargs `alloca` and
store from `s0.1`, against LLVM2Lean's `sL.mem.pushFrame`. -/
theorem memInv_init_F4_main0_pushed {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0)
    (hlow : GlobalsLow q s0.2.2) (o : Orc) (sL : St)
    (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret [] (.ok (), sL))
    (dt : Vellvm.Syntax.DynamicTypes.dtyp) (n : N) (align : Option N)
    (hv : Vellvm.Syntax.DynamicTypes.dtyp_eqb dt (.DTYPE_Base .DTYPE_Void) = false)
    {σ1 : VState} {va}
    (hr1 : runMemE (handle_memoryM (Alloca dt n align)) (VState.push s0.1) = .raise_ret (σ1, va))
    (v : Vellvm.Semantics.DynamicValues.dvalue) {σ2 : VState} {u : Unit}
    (hr2 : runMemE (handle_memoryM (Store dt va v)) σ1 = .raise_ret (σ2, u)) :
    ∃ μ0, MemInv μ0 σ2 sL.mem.pushFrame ∧ SizeBound μ0 sL.mem.pushFrame ∧
      NoCopy sL.mem.pushFrame ∧ PtrFragCanon μ0 σ2 sL.mem.pushFrame ∧
      VAddrBound μ0 σ2 sL.mem.pushFrame ∧ NoStack sL.mem.pushFrame ∧
      PadG μ0 sL.mem.pushFrame ∧ GlobalsRel μ0 q s0.2.2 sL := by
  obtain ⟨μ0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := memInv_init_F4_main0 hM hba hV hlow o sL hrun
  obtain ⟨μ', hle, hι, i1, i2, i3, i4⟩ := main_varargs_F3 h1 h2 h4 h5 dt n align hv hr1 v hr2
  exact ⟨μ', i1, i2, NoCopy.push h3, i3, i4, NoStack.push h6, PadG.push h7 hle, GlobalsRel.of_ι h8 hι⟩

/-- **`memInv_init` for F4 in the lock's form, `i32 @main(i32, ptr)`**, file `"todo"` (H13):
`memInv_init_F4_argc`, then `main_varargs_F3`; `argv`'s `PtrRel` holds at the same `ι`. -/
theorem memInv_init_F4_argc_pushed {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0)
    (hlow : GlobalsLow q s0.2.2) (f : FnId) (file : String) (hfile : file = "todo") (o : Orc) (pl : Ptr) (sL : St)
    (hrun : (Sim.L.mainSetupL m f file : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL))
    (dt : Vellvm.Syntax.DynamicTypes.dtyp) (n : N) (align : Option N)
    (hv : Vellvm.Syntax.DynamicTypes.dtyp_eqb dt (.DTYPE_Base .DTYPE_Void) = false)
    {σ1 : VState} {va}
    (hr1 : runMemE (handle_memoryM (Alloca dt n align)) (VState.push s0.1) = .raise_ret (σ1, va))
    (v : Vellvm.Semantics.DynamicValues.dvalue) {σ2 : VState} {u : Unit}
    (hr2 : runMemE (handle_memoryM (Store dt va v)) σ1 = .raise_ret (σ2, u)) :
    ∃ μ0, MemInv μ0 σ2 sL.mem.pushFrame ∧ SizeBound μ0 sL.mem.pushFrame ∧
      NoCopy sL.mem.pushFrame ∧ PtrRel μ0.ι (Z.ofInt 8, some [N.ofNat 1]) (.val pl) ∧
      PtrFragCanon μ0 σ2 sL.mem.pushFrame ∧ VAddrBound μ0 σ2 sL.mem.pushFrame ∧
      NoStack sL.mem.pushFrame ∧ PadG μ0 sL.mem.pushFrame ∧ GlobalsRel μ0 q s0.2.2 sL := by
  obtain ⟨μ0, h1, h2, h3, hp, h4, h5, h6, h7, h8⟩ :=
    memInv_init_F4_argc hM hba hV hlow f file hfile o pl sL hrun
  obtain ⟨μ', hle, hι, i1, i2, i3, i4⟩ := main_varargs_F3 h1 h2 h4 h5 dt n align hv hr1 v hr2
  exact ⟨μ', i1, i2, NoCopy.push h3, hι ▸ hp, i3, i4, NoStack.push h6, PadG.push h7 hle, GlobalsRel.of_ι h8 hι⟩

end Equiv.Ops.MemEntryMain
