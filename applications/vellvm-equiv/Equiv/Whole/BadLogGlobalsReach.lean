import Equiv.Whole.BadLogGlobalsExamples
import Equiv.Ops.MemInvInitF4V
import Equiv.Ops.GInitF4
import Equiv.Corr.Sound

/-!
# Rule 6 for `logG` on the real entry

`BadLogGlobalsExamples` states the rule-6 pair at a position given by hypotheses (`@main`'s first
instruction, `@g` bound in range, an empty log). Here those hypotheses are discharged on Vellvm's
actual run, so the pair holds without assumption:

* `reach4_main0_entry` (generic): on an F4 module (`ModF4`) with `i32 @main()`, `@main`'s entry
  position is a `GlueF4.Reach4` position, built from `interpreter_main_entry_F4_pre` (the run up to
  `@main`'s call, with `VPre`), `va_ok` (the varargs allocation) and `GlueF4.reach4_entry`
  (`EntryPin4`, `GenvPin`, `ArgsPin`). Its code is the entry block's, its log is empty and its
  global environment is the entry's, so `GenvPin` holds at it.
* **Mutation** `not_runF3On4_gP`: `global_i8arr_i32.ll` does not satisfy the new `RunF3On4`,
  outright (`runF3On4_excludes_gP` at the entry; `@g` at `0 < a`, `a + 4 ≤ lowBound = 42`).
* **Control** `reach4_rP_not_bad`: on `global_rw.ll`, the entry is a `Reach4` position at which
  `Bad` over `logG` fails (`not_bad_logG_rP`), so the overlay does not exclude its first load.

The entry lemmas consumed by the `LogMatch` side are `GlobalsLog` and
`GlobalsAidInj`, conjuncts of `memInv_init_F4_main0_log`/`_argc_log`; they are not needed
for this pair, which is about Vellvm's run only. Standard axioms only.
-/

namespace Equiv.Whole.BadLogGlobalsReach

open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.BadLogGlobalsExamples
open Equiv.Whole.GlueF4 (logG withLogG RunF3On4 Reach4 GenvPin)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-- **`@main`'s entry is a `Reach4` position** on an F4 module with `i32 @main()`: the entry
block's code, an empty log, and the entry's global environment (so `GenvPin` holds there). -/
theorem reach4_main0_entry (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (hM : Equiv.Ops.MemInvInitF4.ModF4 (lower p) m) (hba : mcfg_block_addresses (lower p) = [])
    (hni : ∀ d ∈ (lower p).m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false)
    (hal : ∀ g ∈ (lower p).m_globals, g.g_alias = false)
    (hv : ∀ g ∈ (lower p).m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false)
    (hmain : df ∈ (lower p).m_definitions) (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    (hargs : df_args df = [])
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0) :
    ∃ F x, Reach4 p F x ∧ x.top.code = b0.blk_code ∧ GenvPin (lower p) x.st ∧ ∀ aid, x.log aid = none := by
  obtain ⟨F, fv, s0, h1, hfv, -, -, -, hV, hnull_, htab_, hlib_, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [p] []) (lower p) df rfl hba
      hM.nodup hni hal hv Equiv.Ops.GInitF4.iniOf
      (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok) hmain hn
  obtain ⟨σ1, va, hal', σ2, hst, -⟩ := va_ok
    (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) (Z.ofInt 8, some [N.ofNat 1])
    s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  have hrv : runV p = interpreter [string.ofString "todo"] (link_all [p] []) :=
    congrArg (fun a => interpreter [a] (link_all [p] [])) (by decide +kernel)
  have hcomb : combine_lists_varargs (df_args df) (mainArgs (Z.ofInt 8, some [N.ofNat 1])) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs (Z.ofInt 8, some [N.ofNat 1])) := by
    rw [hargs]; rfl
  let x0 : VPos := ⟨entryFrm df b0 (some va), [], callStV s0 σ2 [], fun _ => none⟩
  have he : VMainEntry (lower p) F fv (mainArgs (Z.ofInt 8, some [N.ofNat 1])) s0 x0 :=
    ⟨df, b0, [], mainArgs (Z.ofInt 8, some [N.ofNat 1]), σ1, σ2, va, hmain, hn, hfv, hb0, hcomb,
      hal', hst, rfl⟩
  have hR : Reach4 p F x0 :=
    Equiv.Whole.GlueF4.reach4_entry hM hba (hrv ▸ h1) he hV ⟨hnull_, htab_⟩ hlib_ rfl
  have hG : GenvPin (lower p) s0 := Equiv.Whole.GlueF4.genvPin_F4 hM hba hV
  exact ⟨F, x0, hR, rfl, hG, fun _ => rfl⟩

/-! ## The two programs as F4 modules -/

set_option maxRecDepth 10000 in
theorem gV_defs : gV.m_definitions = [gV.m_definitions[0]!] := by unfold gV; rfl
set_option maxRecDepth 10000 in
theorem rV_defs : rV.m_definitions = [rV.m_definitions[0]!] := by unfold rV; rfl

def gM : LLVM2Lean.IR.Module := ll_file% "fixtures/f34probe/global_i8arr_i32.ll"
def rM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F4/global_rw.ll"

set_option maxRecDepth 100000 in
theorem modF4_gP : Equiv.Ops.MemInvInitF4.ModF4 (lower gP) gM where
  globals := by rw [lower_gP]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_gP, gV_globals]; intro g hg; rw [List.mem_singleton.1 hg]; decide +kernel
  nodup := by rw [lower_gP]; decide +kernel
  noKernel := by decide +kernel

set_option maxRecDepth 100000 in
theorem modF4_rP : Equiv.Ops.MemInvInitF4.ModF4 (lower rP) rM where
  globals := by rw [lower_rP]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_rP, rV_globals]; intro g hg; rw [List.mem_singleton.1 hg]; decide +kernel
  nodup := by rw [lower_rP]; decide +kernel
  noKernel := by decide +kernel

theorem lowBound_gP : Equiv.Ops.MemInvInitF4.lowBound (lower gP) = 42 := by rw [lower_gP]; decide +kernel
theorem lowBound_rP : Equiv.Ops.MemInvInitF4.lowBound (lower rP) = 45 := by rw [lower_rP]; decide +kernel

set_option maxRecDepth 100000 in
/-- `global_i8arr_i32.ll`'s entry: a `Reach4` position at `%v = load i32, ptr @g, align 4`. -/
theorem entry_gP : ∃ F x md c, Reach4 gP F x ∧ x.top.code = (ldG vId, md) :: c ∧
    GenvPin (lower gP) x.st ∧ ∀ aid, x.log aid = none := by
  obtain ⟨md, c, hc⟩ := gV_head
  obtain ⟨F, x, hR, hx, hG, hl⟩ := reach4_main0_entry gP gM gV.m_definitions[0]!
    (blks (df_instrs gV.m_definitions[0]!))[0]! modF4_gP
    (by rw [lower_gP]; decide +kernel) (by rw [lower_gP]; decide +kernel)
    (by rw [lower_gP, gV_globals]; decide +kernel) (by rw [lower_gP, gV_globals]; decide +kernel)
    (by rw [lower_gP, gV_defs]; exact List.mem_singleton_self _) (by rw [Equiv.Sim.VMainF1.main_str]; unfold gV; rfl) (by unfold gV; rfl) (by unfold gV; rfl)
  exact ⟨F, x, md, c, hR, hx.trans hc, hG, hl⟩

set_option maxRecDepth 100000 in
/-- `global_rw.ll`'s entry: a `Reach4` position at `%x = load i32, ptr @g, align 4`. -/
theorem entry_rP : ∃ F x md c, Reach4 rP F x ∧ x.top.code = (ldG xId, md) :: c ∧
    GenvPin (lower rP) x.st ∧ ∀ aid, x.log aid = none := by
  obtain ⟨md, c, hc⟩ := rV_head
  obtain ⟨F, x, hR, hx, hG, hl⟩ := reach4_main0_entry rP rM rV.m_definitions[0]!
    (blks (df_instrs rV.m_definitions[0]!))[0]! modF4_rP
    (by rw [lower_rP]; decide +kernel) (by rw [lower_rP]; decide +kernel)
    (by rw [lower_rP, rV_globals]; decide +kernel) (by rw [lower_rP, rV_globals]; decide +kernel)
    (by rw [lower_rP, rV_defs]; exact List.mem_singleton_self _) (by rw [Equiv.Sim.VMainF1.main_str]; unfold rV; rfl) (by unfold rV; rfl) (by unfold rV; rfl)
  exact ⟨F, x, md, c, hR, hx.trans hc, hG, hl⟩

/-- `@g`'s binding at a `GenvPin` state, in the range `bad_ldG_iff` asks for. -/
theorem g_bound (p : Equiv.Fragment.Prog) (g : global dtyp) (hg : g ∈ (lower p).m_globals)
    (hid : g.g_ident = gName) (hss : Equiv.Ops.MainEntryF4.SS g.g_typ = 4)
    (hlb : Equiv.Ops.MemInvInitF4.lowBound (lower p) < 2 ^ 64) (s : FusedS) (h : GenvPin (lower p) s) :
    ∃ addr aid, Maps.lookup gName (globals s) = some (Equiv.Ops.vptr (addr, some [aid])) ∧
      0 ≤ addr.toInt ∧ addr.toInt + 4 ≤ 2 ^ 64 := by
  obtain ⟨a, aid, hl, h0, h1⟩ := h g hg
  rw [hid] at hl; rw [hss] at h1
  exact ⟨a, aid, hl, by omega, by omega⟩

/-- **Mutation, outright**: `global_i8arr_i32.ll` fails the new `RunF3On4`. -/
theorem not_runF3On4_gP : ¬ RunF3On4 gP := by
  obtain ⟨F, x, md, c, hR, hc, hG, hl⟩ := entry_gP
  have hg : gG ∈ (lower gP).m_globals := by rw [lower_gP, gV_globals]; exact List.mem_singleton_self _
  obtain ⟨addr, aid, hb, h0, h1⟩ := g_bound gP gG hg gG_facts.1
    (by rw [gG_facts.2]; exact congrArg N.toNat ss_a4i8) (by rw [lowBound_gP]; decide) x.st hG
  exact runF3On4_excludes_gP F x md c addr aid hR hc hb (hl aid) ⟨h0, h1⟩

/-- **Control, on the real entry**: `global_rw.ll`'s entry is a `Reach4` position where `Bad` over
`logG` fails. -/
theorem reach4_rP_not_bad : ∃ F x, Reach4 rP F x ∧ ¬ Bad F (withLogG (lower rP) x) := by
  obtain ⟨F, x, md, c, hR, hc, hG, hl⟩ := entry_rP
  have hg : rG ∈ (lower rP).m_globals := by rw [lower_rP, rV_globals]; exact List.mem_singleton_self _
  obtain ⟨addr, aid, hb, h0, h1⟩ := g_bound rP rG hg rG_facts.1
    (by rw [rG_facts.2]; exact ss_i32) (by rw [lowBound_rP]; decide) x.st hG
  exact ⟨F, x, hR, not_bad_logG_rP F x md c addr aid hc hb (hl aid) ⟨h0, h1⟩⟩

end Equiv.Whole.BadLogGlobalsReach
