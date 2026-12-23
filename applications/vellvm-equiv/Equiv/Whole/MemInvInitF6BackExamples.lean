import Equiv.Whole.MemInvInitF6Back
import Equiv.Whole.EntryF6PtrExamples
import Equiv.Whole.MemInvInitF6BackMain0
import Equiv.Whole.EntryF6PtrLow
import Equiv.Ops.MemInvInitF6LExamples

/-! # Rule-6 instance of `MemInvInitF6Back`'s `GlobOnly` premise

On `entry_f4_ptrinit.ll` (`@p = global ptr @g`, where `ModF6` holds and `ModF4` fails,
`EntryF6PtrExamples.modF6_PB_not_modF4`), the `GlobOnly` premise of both `MemInvInitBack6` statements
holds, discharged by `globOnly_of_corrWith` from `corrP_PB`. So adding it does not make the
statements vacuous at the pointer-global probe.

**Instance** (`memInv_init_F6_main0_back_PB`): `memInv_init_F6_main0_back` applied there with every
premise discharged: `modF6_PB`, `GlobInitPtr6` (`globInitPtr6_of_F6`), `globOnly_PB`, `hba_PB`
(`mcfg_ba_F6`), a Vellvm entry state `vpre_PB` (`main_args_a4` then `build_env_split6`; the bound
from `globalsLow6At`), and the actual run of `initModule mB` at the zero oracle, which returns with
no output (`initModule_PB_o0'`, kernel evaluation).
`#print axioms memInv_init_F6_main0_back_PB`: propext, Classical.choice, Quot.sound. -/

namespace Equiv.Whole.MemInvInitF6BackExamples

open Equiv.Ops.MemInvInitF4ModExamples

/-- **`GlobOnly` at the pointer-global probe**, from its correspondence. -/
theorem globOnly_PB :
    Equiv.Corr.GlobOnly mB ((Equiv.Corr.lower PB).m_globals.map (·.g_ident)) := by
  obtain ⟨⟨ws, hw⟩, -⟩ := corrP_PB
  exact MemInvInitF6Back.globOnly_of_corrWith hw

/-- The premises `ModF6` and `GlobOnly` hold together there. -/
theorem modF6_globOnly_PB :
    EntryF6Defs.ModF6 (Equiv.Corr.lower PB) mB ∧
      Equiv.Corr.GlobOnly mB ((Equiv.Corr.lower PB).m_globals.map (·.g_ident)) :=
  ⟨EntryF6PtrExamples.modF6_PB, globOnly_PB⟩

/-! ## Instance of `memInv_init_F6_main0_back` on a real run -/

section Instance
open Vellvm.Syntax.CFG Vellvm.Semantics.TopLevel
open Equiv.Bridge Equiv.Ops Equiv.Ops.LiveBound Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitMain
open Equiv.Ops.MemInvInitF4 Equiv.Ops.MemEntryMain
open LLVM2Lean FVM LLVM2Lean.IR

/-- `GlobInitPtr6` at the probe, from `InF6` and the correspondence. -/
theorem globInitPtr6_PB : EntryF6Defs.GlobInitPtr6 (Equiv.Corr.lower PB) :=
  EntryF6PtrInit.globInitPtr6_of_F6 EntryF6Examples.inF6_PB corrP_PB

theorem hba_PB : mcfg_block_addresses (Equiv.Corr.lower PB) = [] :=
  BaFX.mcfg_ba_F6 PB EntryF6Examples.inF6_PB

/-- **A Vellvm entry state of the probe**: `build_main_args` then `build_global_environment`
(`build_env_split6`), with the globals' address bound (`globalsLow6At`). -/
theorem vpre_PB : ∃ s0, VPre (Equiv.Corr.lower PB) s0 ∧ GlobalsLow (Equiv.Corr.lower PB) s0.2.2 := by
  have hM := EntryF6PtrExamples.modF6_PB
  obtain ⟨s1, a, h1, hA, -⟩ := main_args_a4
  obtain ⟨-, -, -, s0, r0, -⟩ := EntryF6PtrA.build_env_split6 _ hba_PB s1 hM.nodup
    (fun g hg => by
      obtain ⟨gl, -, hr⟩ := forall2_exists_right hM.globals hg; exact hr.2.2.2.1)
    (fun g hg => EntryF6PtrA.dtyp_eqb_void_of_ok6 (hM.ok g hg)) globInitPtr6_PB hA
  have hV : VPre (Equiv.Corr.lower PB) s0 := ⟨s1, a, h1, r0⟩
  exact ⟨s0, hV, EntryF6PtrLow.globalsLow6At EntryF6Examples.inF6_PB globInitPtr6_PB s0 hV⟩

/-- `initModule mB` at the zero oracle returns with no output (kernel evaluation). -/
theorem initModule_PB_o0' : ∃ sL,
    (letI : Who := Who.main; (IR.initModule mB : M Unit)).run Equiv.Ops.MemInvInitF6LExamples.o0 St.init =
      .ret [] (.ok (), sL) := by
  have h : (match (letI : Who := Who.main; (IR.initModule mB : M Unit)).run
      Equiv.Ops.MemInvInitF6LExamples.o0 St.init with
      | .ret [] (.ok (), _) => true | _ => false) = true := by decide +kernel
  split at h
  · rename_i heq; exact ⟨_, heq⟩
  · cases h

/-- **The instance**: `memInv_init_F6_main0_back` at the pointer-global probe
(`@p = global ptr @g`, outside `ModF4`), every premise discharged and the LLVM2Lean run real. -/
theorem memInv_init_F6_main0_back_PB : ∃ s0 sL μ0, VPre (Equiv.Corr.lower PB) s0 ∧
    (letI : Who := Who.main; (IR.initModule mB : M Unit)).run Equiv.Ops.MemInvInitF6LExamples.o0 St.init =
      .ret [] (.ok (), sL) ∧
    MemInv μ0 s0.1 sL.mem ∧ SizeBound μ0 sL.mem ∧ NoCopy sL.mem ∧
      VAddrBound μ0 s0.1 sL.mem ∧ NoStack sL.mem ∧
      PadG μ0 sL.mem ∧ GlobalsRel μ0 (Equiv.Corr.lower PB) s0.2.2 sL ∧
      GlobalsBlk μ0 (Equiv.Corr.lower PB) mB s0.2.2 sL.mem ∧ μ0.pad = padF4 mB := by
  obtain ⟨s0, hV, hlow⟩ := vpre_PB
  obtain ⟨sL, hrun⟩ := initModule_PB_o0'
  obtain ⟨μ0, i1, i2, i3, i4, i5, i6, i7, i8, i9, -⟩ :=
    MemInvInitF6Back.memInv_init_F6_main0_back EntryF6PtrExamples.modF6_PB globInitPtr6_PB globOnly_PB
      hba_PB hV hlow _ sL hrun
  exact ⟨s0, sL, μ0, hV, hrun, i1, i2, i3, i4, i5, i6, i7, i8, i9⟩

end Instance

end Equiv.Whole.MemInvInitF6BackExamples
