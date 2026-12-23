import Equiv.Whole.StartLinkRoomUChain
import Equiv.Whole.EntryPinReal
import Equiv.Whole.F4

/-!
# `EntryExists4`

`StartLinkRoomUChain.EntryExists4`: under `RoomU`'s premises (`Hyp` and `ArgcFileOk`), some setting
`ChainSetting4`, i.e. Vellvm's `@main` entry of `p` exists with its pins. The entry is the
interpreter's own (`MemInvInitF4.interpreter_main_entry_F4_pre`, at `mainArgs (8, some [1])`), and
the position is `@main`'s `VMainEntry` position:

* `i32 main()`: the varargs `alloca`/`store` of `{i32, ptr}` succeed (`VInstr.va_ok`), as in
  `BadLogGlobalsReach.reach4_main0_entry`;
* `i32 main(i32, ptr)`: `GlueF3.vMainEntry_argc` (empty varargs struct).

Either way `GlueF4.reach4_entry` gives a `Reach4` position, and its pins are `ChainSetting4`'s
conjuncts (the `VSteps4` part is dropped), at `genv := s0.2.2`. `CorrWith ws` is `Hyp.corr`'s
witness. No premise beyond `Hyp`; `ArgcFileOk` is carried, not used.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.StartLinkRoomUEntry

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr
open Equiv.Whole.RunHypF3 (FTab VPos VMainEntry)
open Equiv.Whole.GlueF4 (Reach4)
open Equiv.Whole.StartLinkStepMem (Hyp)
open Equiv.Whole.StartLinkRoomUChain (ChainSetting4 EntryExists4)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **`@main`'s entry is a `Reach4` position** on an F4 program (both `@main` shapes). -/
theorem reach4_main_entry {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF4 p)
    (hc : Equiv.Corr.CorrP p m) : ∃ (F : FTab) (x0 : VPos), Reach4 p F x0 := by
  have hd := Equiv.Corr.lower_F4 p hp
  obtain ⟨df, _f, _fn, _hdf, hmain, _hnd, hn, hba, _hcc, _hra, _hpa, _hfa, _hmi, _hfn, _hk, ⟨b0, hb0⟩,
    hcase⟩ :=
    Equiv.Whole.entry_of_F4 p m hp hc hd
  obtain ⟨hM, hal, hv⟩ := Equiv.Whole.EntryPinReal.entry_hyps hp hc
  have hni := Equiv.Whole.HniFX.hni_of_F4 p hp
  obtain ⟨F, fv, s0, h1, hfv, -, -, -, hV, hnull, htab, hlib, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [p] []) (Equiv.Corr.lower p) df rfl
      hba hM.nodup hni hal hv Equiv.Ops.GInitF4.iniOf
      (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok) hmain hn
  have hrv : Equiv.Whole.runV p = interpreter [string.ofString "todo"] (link_all [p] []) :=
    congrArg (fun a => interpreter [a] (link_all [p] [])) (by decide +kernel)
  have hE : ∃ x0, VMainEntry (Equiv.Corr.lower p) F fv (mainArgs (Z.ofInt 8, some [N.ofNat 1])) s0 x0 := by
    rcases hcase with ⟨hargs, -, -⟩ | ⟨hlen, -⟩
    · obtain ⟨σ1, va, hal', σ2, hst, -⟩ := va_ok
        (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) (Z.ofInt 8, some [N.ofNat 1])
        s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
      have hcomb : combine_lists_varargs (df_args df) (mainArgs (Z.ofInt 8, some [N.ofNat 1])) =
          Vellvm.Semantics.EOU.raise_ret ([], mainArgs (Z.ofInt 8, some [N.ofNat 1])) := by
        rw [hargs]; rfl
      exact ⟨_, df, b0, [], mainArgs (Z.ofInt 8, some [N.ofNat 1]), σ1, σ2, va, hmain, hn, hfv, hb0,
        hcomb, hal', hst, rfl⟩
    · exact ⟨_, Equiv.Whole.GlueF3.vMainEntry_argc _ F fv s0 _ df b0 hmain hn hfv hb0 hlen⟩
  obtain ⟨x0, he⟩ := hE
  exact ⟨F, x0, Equiv.Whole.GlueF4.reach4_entry hM hba (hrv ▸ h1) he hV ⟨hnull, htab⟩ hlib rfl⟩

/-- **`EntryExists4`** (split of `ChainStart4`'s setting). -/
theorem entryExists4 : EntryExists4 := by
  intro p m lm file f args o h hA
  obtain ⟨ws, hcw⟩ := h.corr.1
  obtain ⟨F, x0, hR⟩ := reach4_main_entry h.inF4 h.corr
  obtain ⟨fv, a, s0, x1, ht, he, -, hE, hG, hAP, hP⟩ := hR
  exact ⟨ws, F, s0.2.2, h, hA, hcw, fv, a, s0, x1, ht, he, hE, hG, hAP, hP, rfl⟩

end Equiv.Whole.StartLinkRoomUEntry
