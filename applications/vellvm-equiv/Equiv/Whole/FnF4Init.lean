import Equiv.Whole.FnF4Defs
import Equiv.Ops.InitModuleNoOomF4
import Equiv.Whole.FnF4VInit
import Equiv.Whole.BaFX

/-!
# Entry maps exist (`∃ μ0, EntryMap p m o μ0`)

For `p` in F4 corresponding to `m`, at every oracle `o` there is an entry map (`FnF4.EntryMap`):
LLVM2Lean's `initModule` returns at `o` (`initModule_ret_inF4`, no oom under F4's globals clause),
and the memory facts at the call's entry state come from the call-entry twin of
`memInv_init_F4_main0_pad`, taken here as the hypotheses `CallInitFacts`.
The reduction `entryMap_of_facts` is proved.
-/

namespace Equiv.Whole.FnF4Init

open Vellvm.Syntax.CFG Vellvm.Syntax.DynamicTypes Vellvm.Semantics.InterpretationStack
open Equiv.Whole.FnF4
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **The facts needed from the Vellvm side**: the call's entry
state exists, and at any such state the initialised memories are related with the globals at their
blocks and the padding `padF4 m` (`memInv_init_F4_main0_pad` with `VPreCall` for `VPre`). -/
structure CallInitFacts (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) : Prop where
  pre : ∃ s0 : FusedS, VPreCall (Equiv.Corr.lower p) s0
  mem : ∀ (s0 : FusedS) (o : FVM.Orc) (sL : LLVM2Lean.IR.St), VPreCall (Equiv.Corr.lower p) s0 →
    (letI : LLVM2Lean.IR.Who := LLVM2Lean.IR.Who.main;
      (LLVM2Lean.IR.initModule m : LLVM2Lean.IR.M Unit)).run o LLVM2Lean.IR.St.init = .ret [] (.ok (), sL) →
    ∃ μ0, Equiv.Ops.MemInv μ0 s0.1 sL.mem ∧
      Equiv.Ops.MemInvInitF4.GlobalsRel μ0 (Equiv.Corr.lower p) s0.2.2 sL ∧
      Equiv.Ops.MemInvInitF4.GlobalsBlk μ0 (Equiv.Corr.lower p) m s0.2.2 sL.mem ∧
      μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m

/-- **Reduced**: under F4 and the Vellvm-side facts, an entry map exists at every
oracle. -/
theorem entryMap_of_facts {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module}
    (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m) (hF : CallInitFacts p m) (o : FVM.Orc) :
    ∃ μ0, EntryMap p m o μ0 := by
  obtain ⟨s0, hV⟩ := hF.pre
  obtain ⟨sL, hrun⟩ := Equiv.Ops.InitModuleNoOomF4.initModule_ret_inF4 hp hc
    (Equiv.Corr.lower_F4 p hp) o
  obtain ⟨μ0, hI, hG, hB, hP⟩ := hF.mem s0 o sL hV hrun
  exact ⟨μ0, s0, sL, hV, hrun, hI, hG, hB, hP⟩

/-- **`CallInitFacts.mem` holds under F4** (from `memInv_init_F4_call_pad` with
`globalsLow_call`). -/
theorem callInitFacts_mem {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module}
    (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m) (s0 : FusedS) (o : FVM.Orc)
    (sL : LLVM2Lean.IR.St) (hV : VPreCall (Equiv.Corr.lower p) s0)
    (hrun : (letI : LLVM2Lean.IR.Who := LLVM2Lean.IR.Who.main;
      (LLVM2Lean.IR.initModule m : LLVM2Lean.IR.M Unit)).run o LLVM2Lean.IR.St.init = .ret [] (.ok (), sL)) :
    ∃ μ0, Equiv.Ops.MemInv μ0 s0.1 sL.mem ∧
      Equiv.Ops.MemInvInitF4.GlobalsRel μ0 (Equiv.Corr.lower p) s0.2.2 sL ∧
      Equiv.Ops.MemInvInitF4.GlobalsBlk μ0 (Equiv.Corr.lower p) m s0.2.2 sL.mem ∧
      μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m := by
  have hM := Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc
  have hba := Equiv.Whole.BaFX.mcfg_ba_F4 p hp
  have hlow := globalsLow_call hM hba hV (Equiv.Corr.lower_F4 p hp)
  obtain ⟨μ0, hI, -, -, -, -, -, -, hG, hB, hP⟩ := memInv_init_F4_call_pad hM hba hV hlow o sL hrun
  exact ⟨μ0, hI, hG, hB, hP⟩

/-- **Given the call's entry state** (`∃ s0, VPreCall`): an entry
map exists at every oracle. -/
theorem entryMap_of_pre {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module}
    (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m)
    (hpre : ∃ s0 : FusedS, VPreCall (Equiv.Corr.lower p) s0) (o : FVM.Orc) :
    ∃ μ0, EntryMap p m o μ0 :=
  entryMap_of_facts hp hc ⟨hpre, fun s0 o sL hV hrun => callInitFacts_mem hp hc s0 o sL hV hrun⟩ o

end Equiv.Whole.FnF4Init
