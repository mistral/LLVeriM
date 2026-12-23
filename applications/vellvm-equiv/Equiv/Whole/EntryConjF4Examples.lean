import Equiv.Whole.EntryConjF4
import Equiv.Ops.MemF3InitF4ConstExamples

/-!
# Rule 6 for `GlueF4.ConstGlobals` on a real run

`argc_const_f4.ll` (`@c = constant i32 7`, `i32 @main(i32, ptr)`), its zero-oracle `mainSetupL` run:

* **Instance** `constGlobals_C_real`: `constGlobals_entry_argc` gives `ConstGlobals μ0 qC s0.2.2
  sL.mem` (`hCG` at the lock's state), and `μ0` maps an aid to `@c`'s `.const` block, so
  the premise is realised and its `∃ g` is reached with `g_constant = true`.
* **Mutation** `not_constGlobals_Cm`: the same `μ0`/memory with `@c` non-constant (`qCm`) fail
  `ConstGlobals` (transported from `not_constBlocksGlobal_Cm` by `cbgE_of_constGlobals`).
-/

namespace Equiv.Whole.EntryConjF4Examples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel
open Vellvm.Syntax.RawIdMaps
open Equiv.Bridge Equiv.Ops Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitF4
open Equiv.Ops.MemF3InitF4Const Equiv.Ops.MemF3InitF4ConstExamples Equiv.Whole.EntryConjF4
open Equiv.Ops.MemInvInitF4Examples
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open LLVM2Lean FVM LLVM2Lean.IR
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- **Instance on the real entry**: `hCG` holds, and its premise is realised (a mapped `.const`
block). -/
theorem constGlobals_C_real : ∃ s0 pl sL μ0, VPre qC s0 ∧
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mC 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL) ∧
    GlueF4.ConstGlobals μ0 qC s0.2.2 sL.mem ∧
    (∃ aid b r k, μ0.ι.blockOf aid = some (b, r) ∧ sL.mem.meta? b = some k ∧ k.kind = .const) := by
  obtain ⟨s0, pl, sL, μ0, hV, hrun, -, -, hK, hc, -⟩ := memF3_C_const
  exact ⟨s0, pl, sL, μ0, hV, hrun, constGlobals_of_cbgE hK, hc⟩

/-- **Mutation on the same state**: with `@c` non-constant, `ConstGlobals` fails. -/
theorem not_constGlobals_Cm : ∃ s0 pl sL μ0, VPre qC s0 ∧
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mC 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL) ∧
    GlueF4.ConstGlobals μ0 qC s0.2.2 sL.mem ∧ ¬ GlueF4.ConstGlobals μ0 qCm s0.2.2 sL.mem := by
  obtain ⟨s0, pl, sL, μ0, hV, hrun, hK, hn⟩ := not_constBlocksGlobal_Cm
  exact ⟨s0, pl, sL, μ0, hV, hrun, constGlobals_of_cbgE hK, fun h => hn (cbgE_of_constGlobals h)⟩

/-! ## `MemInLogG`, `LocalsInLogG` and the pad equation on the same run -/

/-- **`hMLG` on the real entry**, and its premise's logged-block half is realised: `@c`'s aid has a
`logG` entry at the entry position (its `genv` pointer), so the lemma is not vacuous in `logG`. -/
theorem memInLogG_C_real (df : definition dtyp (cfg dtyp))
    (b0 : Vellvm.Syntax.LLVMAst.block dtyp) (pv : Vellvm.Semantics.Interfaces.Pointer.ptr) :
    ∃ s0, VPre qC s0 ∧ GlueF4.MemInLogG qC (Equiv.Whole.GlueF3.mainPosArgc df b0 s0 pv) ∧
      ∃ aid, (GlueF4.logG qC (Equiv.Whole.GlueF3.mainPosArgc df b0 s0 pv) aid).isSome = true := by
  obtain ⟨s0, pl, sL, μ0, hV, hrun, -, -, -, -, ⟨g, gv, gaddr, aid, hg, -, hl, hp⟩⟩ := memF3_C_const
  refine ⟨s0, hV, memInLogG_entry_argc modF4_C hba_C hV globalsSmall_C 0 "todo" rfl o0 pl sL hrun
    df b0 pv, aid, ?_⟩
  rw [qC_globals] at hg
  simp only [List.mem_singleton] at hg
  subst hg
  have hl' : Maps.lookup gC.g_ident
      (Equiv.Sim.VInstr.globals (Equiv.Whole.GlueF3.mainPosArgc df b0 s0 pv).st) = some gv := hl
  simp [GlueF4.logG, GlueF4.globalLogE, qC_globals, hl', hp]

/-- **The pad equation on the real entry** (`argc_const_f4.ll`: `@c : i32` has no padding, so
`μ0.pad` is empty). -/
theorem entry_pad_C_real : ∃ s0 pl sL μ0, VPre qC s0 ∧
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mC 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL) ∧
    GlueF4.ConstGlobals μ0 qC s0.2.2 sL.mem ∧ μ0.pad = padF4 mC := by
  obtain ⟨s0, hV⟩ := vpre_C
  obtain ⟨pl, sL, -, -, hrun, -⟩ := mainSetup_C_o0
  obtain ⟨μ0, -, -, -, -, -, -, -, -, -, -, -, -, hc, hp⟩ :=
    entry_argc_pad modF4_C hba_C hV globalsSmall_C noInitPad_C 0 "todo" rfl o0 pl sL hrun
  exact ⟨s0, pl, sL, μ0, hV, hrun, hc, hp⟩

/-- **`hLG` on `argc_const_f4.ll`'s `@main(i32 %0, ptr %1)`**: its arguments are two, so
`localsInLogG_entry_argc` applies with `v = %1`; the exemption is needed
(`LocalsInLogGExamples.not_localsInLogG_argv_none`: without `ex`, an unlogged `argv` fails). -/
theorem localsInLogG_C_real (b0 : Vellvm.Syntax.LLVMAst.block dtyp) (s0 : Vellvm.Semantics.InterpretationStack.FusedS)
    (pv : Vellvm.Semantics.Interfaces.Pointer.ptr) :
    ∃ c v, (qC.m_definitions[0]!).df_args = [c, v] ∧
      Equiv.Whole.RelF4.LocalsInLogG qC
        (Equiv.Whole.GlueF3.mainPosArgc (qC.m_definitions[0]!) b0 s0 pv) (some v) := by
  have h : ∃ c v, (qC.m_definitions[0]!).df_args = [c, v] := by
    unfold qC; exact ⟨_, _, by with_unfolding_all rfl⟩
  obtain ⟨c, v, hargs⟩ := h
  exact ⟨c, v, hargs, localsInLogG_entry_argc qC _ b0 s0 c v hargs pv⟩

end Equiv.Whole.EntryConjF4Examples
