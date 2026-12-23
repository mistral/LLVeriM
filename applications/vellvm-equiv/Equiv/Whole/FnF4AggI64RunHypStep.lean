import Equiv.Whole.FnF4AggI64RunHypRun
import Equiv.Whole.FnF4ExamplesRecurse

/-!
# One `VStep4` at an ordinary instruction of `@h0`

`vstep4_inv_rs` generalizes `FnF4Examples.vstep4_inv_ret`: at a non-call, non-intrinsic head
`i`, a `VStep4` is a `VStep` running `i`, provided `i`'s run either returns or gets stuck (a `Vis`
with an empty answer type, `StuckV`). Either way it cannot emit the `IO_stdout` event of a
`LibCallStep.io`. Shared by the `mem_step_k` / `ptr_step_k` lemmas of `FnF4AggI64RunHypInv`.
-/

namespace Equiv.Whole.FnF4AggI64RunHypStep

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.LLVMEvents Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV
open ITree Vellvm.Syntax.CFG
open Equiv.Whole.RunHypF3 Equiv.Whole.GlueF4 Equiv.Sim.VInstr
attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-- `i`'s run from `s` returns, or reaches a stuck tree. -/
def RetOrStuck (F : FTab) (i : VInstrT) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr) (s : FusedS) : Prop :=
  (∃ s1, TauTo (VRun (mcfg_ctx F) (denote_instr i va) s) (Ret (s1, ()))) ∨
    (∃ t, FnF4Examples.RecurseRH.StuckV t ∧ TauTo (VRun (mcfg_ctx F) (denote_instr i va) s) t)

/-- **A `VStep4` at an ordinary head whose run returns or is stuck is a `VStep`.** -/
theorem vstep4_inv_rs {q : mcfg dtyp} {F : FTab} {fr : VFrm} {i : VInstrT} {c : code dtyp}
    {cs : List VCaller} {s : FusedS} {log : N → Option LogE} {y : VPos}
    (hc : fr.code = i :: c) (hnc : isCall i = false) (hrs : RetOrStuck F i fr.va s)
    (h : VStep4 q F ⟨fr, cs, s, log⟩ y) :
    ∃ s' log', y = ⟨{ fr with code := c }, cs, s', log'⟩ ∧ RunsTo F (denote_instr i fr.va) s () s' ∧
      logAfter F i s s' log log' := by
  rcases h with ⟨⟨hv, -⟩ | ⟨hl, -⟩, -⟩
  · exact RunHypF3Ctl.vstep_instr_inv hc hnc hv
  · cases hl with
    | intr _ i' c' _ _ _ _ _ _ hc' hn =>
      rw [hc] at hc'; cases hc'
      exfalso; unfold isCall at hnc; unfold GlueF4.libIntr? at hn
      split at hn
      · rename_i h; rw [h] at hnc; cases hnc
      · cases hn
    | io _ i' c' _ _ s1 _ _ dt cc fv args kV ld bs hc' hr =>
      rw [hc] at hc'; cases hc'
      exfalso
      obtain ⟨h1, k', h3, -⟩ := hr (VRunner (mcfg_ctx F) Unit) rfl
        (Equiv.Sim.VInstr.libCallLaw_VRunner _ _) Ret
      have hv := h1.trans h3
      simp only [bind_ret_r, VRunner] at hv
      rcases hrs with ⟨s2, h2⟩ | ⟨t, hst, h2⟩
      · exact Equiv.Whole.GlueExamples.TauTo_ret_vis h2 hv
      · obtain ⟨X, e, k, hX, rfl⟩ := hst
        have := Equiv.Whole.GlueExamples.TauTo_det h2 hv (Equiv.Whole.GlueExamples.vis_ne_tau _ _)
          (Equiv.Whole.GlueExamples.vis_ne_tau _ _)
        exact FnF4Examples.RecurseRH.stuck_ne_io ⟨X, e, k, hX, rfl⟩ _ _ this

end Equiv.Whole.FnF4AggI64RunHypStep
