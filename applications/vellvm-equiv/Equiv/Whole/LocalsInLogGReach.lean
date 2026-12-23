import Equiv.Whole.BadLogGlobalsReach
import Equiv.Whole.LocalsInLogGExamples
import Equiv.Examples.P3dF4
import Equiv.Ops.MemInvInitF4AlignExamples
import Equiv.Ops.MemInvInitF4Mod
import Equiv.Ops.MemInvInitF4LogExamples

/-!
# Rule 6 for `LocalsInLogG` and `GlobalsLogInv` on real runs

* `localsInLogG_aP`: on `data/p3d-programs/F4/global_array.ll`, the `Reach4` position after
  `%q = getelementptr inbounds [3 x i32], ptr @a, i64 0, i64 1`. `%q` carries `@a`'s aid, which
  Vellvm's log never records. `LocalsInLogG` holds there through `logG`'s overlay (instance), and
  fails without the overlay (mutation: the module with `m_globals := []`).
* `globalsLogInv_P`: `GlueF4.GlobalsLogInv` at `entry_f4.ll`'s real entry (Vellvm's `VPre`,
  LLVM2Lean's `initModule`), from `memInv_init_F4_log_P_o0` and `globalsAligned_of_vpre`.

All theorems here use only `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace Equiv.Whole.LocalsInLogGReach

open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps Vellvm.Semantics.EOU
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Examples.P3dF4
open Equiv.Whole.GlueF4 (logG Reach4 GenvPin)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

abbrev aP := F4_global_arrayP
abbrev aV := F4_global_arrayV
def aG : global dtyp := aV.m_globals[0]!
set_option maxRecDepth 10000 in
theorem aV_globals : aV.m_globals = [aG] := by unfold aG aV F4_global_arrayV; rfl
set_option maxRecDepth 10000 in
theorem aV_defs : aV.m_definitions = [aV.m_definitions[0]!] := by unfold aV F4_global_arrayV; rfl
abbrev i64 : dtyp := DTYPE_Base (DTYPE_I 64)
abbrev arrT : dtyp := DTYPE_Array false 3 (DTYPE_Base (DTYPE_I 32))
abbrev aName : raw_id := Name (string% "a")
abbrev qId : raw_id := Name (string% "q")
abbrev c0 : exp dtyp := EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D0 Decimal.Nil)))
abbrev c1 : exp dtyp := EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D1 Decimal.Nil)))
abbrev gfl : gep_flags := mk_gep_flags true false false
/-- `%q = getelementptr inbounds [3 x i32], ptr @a, i64 0, i64 1`. -/
abbrev gepA : instr_id × instr dtyp :=
  (IId qId, INSTR_Op (OP_GetElementPtr gfl arrT (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global aName))
    [(i64, c0), (i64, c1)]))
theorem aG_facts : aG.g_ident = aName ∧ aG.g_typ = arrT := ⟨rfl, rfl⟩
set_option maxRecDepth 10000 in
theorem aV_head : ∃ md c, (blks (df_instrs aV.m_definitions[0]!))[0]!.blk_code = (gepA, md) :: c :=
  ⟨_, _, rfl⟩

/-! ## The `gep` step -/

def dv0 : dvalue := DVALUE_Base (DVALUE_I 64 (Vellvm.Semantics.VellvmIntegers.repr
  (Vellvm.Semantics.Attributes.denote_int_syntax (Number.IntDecimal (Decimal.Pos (Decimal.D0 Decimal.Nil))))))
def dv1 : dvalue := DVALUE_Base (DVALUE_I 64 (Vellvm.Semantics.VellvmIntegers.repr
  (Vellvm.Semantics.Attributes.denote_int_syntax (Number.IntDecimal (Decimal.Pos (Decimal.D1 Decimal.Nil))))))
theorem atom_c0 (l : Vellvm.Semantics.Handlers.Local.local_env) : atomVal l (some i64) c0 = some dv0 := rfl
theorem atom_c1 (l : Vellvm.Semantics.Handlers.Local.local_env) : atomVal l (some i64) c1 = some dv1 := rfl

open Vellvm.Semantics.Operations.Gep in
def isStepsA : EOUP (List (Z × Z)) → Bool
  | raise_ret (some [(k0, s0), (k1, s1)]) => k0.toInt == 0 && s0.toInt == 12 && k1.toInt == 1 && s1.toInt == 4
  | _ => false
open Vellvm.Semantics.Operations.Gep in
theorem stepsA_chk : isStepsA (gep_steps arrT [dv0, dv1]) = true := by decide +kernel
open Vellvm.Semantics.Operations.Gep in
theorem stepsA : gep_steps arrT [dv0, dv1] = raise_ret (some [(0, 12), (1, 4)]) := by
  have h := stepsA_chk
  revert h
  generalize gep_steps arrT [dv0, dv1] = r
  intro h
  match r, h with
  | raise_ret (some [(k0, s0), (k1, s1)]), h =>
    simp only [isStepsA, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have e1 : k0 = 0 := Equiv.Bridge.Num.Z_toInt_inj (by rw [h1]; rfl)
    have e2 : s0 = 12 := Equiv.Bridge.Num.Z_toInt_inj (by rw [h2]; rfl)
    have e3 : k1 = 1 := Equiv.Bridge.Num.Z_toInt_inj (by rw [h3]; rfl)
    have e4 : s1 = 4 := Equiv.Bridge.Num.Z_toInt_inj (by rw [h4]; rfl)
    subst e1 e2 e3 e4; rfl

open Vellvm.Semantics.Operations.Gep in
/-- The `gep` from `@a`'s address `addr ∈ (0, 2^62]`: `addr + 4`, same provenance (no flag violated). -/
theorem gepA_eval (addr : Z) (pr : _) (h0 : 0 < addr.toInt) (h1 : addr.toInt ≤ 2 ^ 62) :
    ∃ a', a'.toInt = addr.toInt + 4 ∧
      eval_gep gfl arrT (DVALUE_Base (DVALUE_Pointer (addr, pr))) [dv0, dv1] =
        raise_ret (DVALUE_Base (DVALUE_Pointer (a', pr))) := by
  have e := Equiv.Ops.eval_gep_steps gfl arrT (addr, pr) [dv0, dv1] _ stepsA
  have ht : gep_trunc_violated gfl [dv0, dv1] = false := by decide +kernel
  have ham : addr % Z.pow 2 gep_index_bits = addr := by
    apply Equiv.Bridge.Num.Z_toInt_inj
    have e : addr % Z.pow 2 gep_index_bits = Z.modulo addr (Z.pow 2 gep_index_bits) := rfl
    rw [e, Equiv.Bridge.Num.Z_modulo_toInt_of_nonneg _ _ (by rw [Equiv.Ops.pow64_toInt']; omega), Equiv.Ops.pow64_toInt']
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hsA : ∀ s ∈ ([(0, 12), (1, 4)] : List (Z × Z)), 0 ≤ s.1.toInt ∧ s.1.toInt ≤ 1 := by
    intro s hs; simp at hs; rcases hs with rfl | rfl <;> decide
  have hp : ∀ j ≤ ([(0, 12), (1, 4)] : List (Z × Z)).length,
      (0:Int) ≤ (0 : Z).toInt + Equiv.Ops.vsum (([(0, 12), (1, 4)] : List (Z × Z)).take j) ∧
      (0 : Z).toInt + Equiv.Ops.vsum (([(0, 12), (1, 4)] : List (Z × Z)).take j) ≤ 4 := by
    intro j hj
    simp only [List.length_cons, List.length_nil] at hj
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide +kernel
  have hnusw := Equiv.Ops.nusw_ok_true [(0, 12), (1, 4)] addr 0 0 4
    (fun s hs => by have := hsA s hs; omega) hp (by omega) (by omega) (by omega) (by omega) (by omega)
  have hviol : gep_flags_violated gfl addr [(0, 12), (1, 4)] = false := by
    have hne : Z.eqb addr 0 = false := by
      rw [Equiv.Bridge.Num.Z_eqb_toInt]; simp only [beq_eq_false_iff_ne]; show addr.toInt ≠ 0; omega
    simp only [gep_flags_violated, ham, hnusw, hne, Bool.not_true, Bool.and_false, Bool.or_false]
    rfl
  rw [hviol, ht] at e
  refine ⟨_, ?_, e⟩
  show (addr + gep_offset [(0, 12), (1, 4)]).toInt = _
  rw [Z.toInt_add', Equiv.Ops.gep_offset_toInt]; rfl

/-- One `gepA` step from a state where `@a` is bound to `(addr, pr)`. -/
theorem gepA_run (F : FTab) (md : List (metadata dtyp)) (va : Option _) (s : FusedS)
    (addr : Z) (pr : _) (hg : Maps.lookup aName (globals s) = some (DVALUE_Base (DVALUE_Pointer (addr, pr))))
    (h0 : 0 < addr.toInt) (h1 : addr.toInt ≤ 2 ^ 62) :
    ∃ a', a'.toInt = addr.toInt + 4 ∧
      RunsTo F (denote_instr (gepA, md) va) s ()
        (withLocals s (Maps.add qId (DVALUE_Base (DVALUE_Pointer (a', pr))) (locals s))) := by
  obtain ⟨a', ha', hg'⟩ := gepA_eval addr pr h0 h1
  refine ⟨a', ha', ?_⟩
  intro T O r _ k
  rw [denote_instr_op, bind_bind, Equiv.Whole.RunHypF3Reach.denote_exp'_gep, bind_bind,
    Equiv.Sim.Call.denote_exp'_global, bind_vis]
  refine (r.gread aName _ s _ hg).trans ?_
  simp only [bind_ret_l, Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq, bind_bind]
  refine (VRun_atom r _ _ _ s _ (atom_c0 _)).trans ?_
  try simp only [bind_ret_l, bind_bind, ITree.bind_eq, ITree.pure_eq, Vellvm.Utils.ListUtil.map_monad]
  refine (VRun_atom r _ _ _ s _ (atom_c1 _)).trans ?_
  try simp only [bind_ret_l, bind_bind, ITree.bind_eq, ITree.pure_eq, Vellvm.Utils.ListUtil.map_monad]
  rw [hg', VRun_EOU_ret, lwrite_eq, bind_vis]
  refine (r.write _ _ _ s).trans (.of_eq ?_)
  simp only [bind_ret_l]

/-! ## `@main`'s entry, with its locals -/

/-- `BadLogGlobalsReach.reach4_main0_entry`, also giving that the entry has no locals (`@main` has
no parameters). -/
theorem reach4_main0_entry_nolocals (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (hM : Equiv.Ops.MemInvInitF4.ModF4 (lower p) m) (hba : mcfg_block_addresses (lower p) = [])
    (hni : ∀ d ∈ (lower p).m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false)
    (hal : ∀ g ∈ (lower p).m_globals, g.g_alias = false)
    (hv : ∀ g ∈ (lower p).m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false)
    (hmain : df ∈ (lower p).m_definitions) (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    (hargs : df_args df = [])
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0) :
    ∃ F x, Reach4 p F x ∧ x.top.code = b0.blk_code ∧ GenvPin (lower p) x.st ∧ (∀ aid, x.log aid = none) ∧
      ∀ i, Maps.lookup i (locals x.st) = none := by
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
  exact ⟨F, x0, hR, rfl, hG, fun _ => rfl, fun _ => rfl⟩

/-! ## `global_array.ll` -/

theorem modF4_aP : Equiv.Ops.MemInvInitF4.ModF4 (lower aP) F4_global_arrayM :=
  Equiv.Ops.MemInvInitF4.modF4_of_inF4 inF4_F4_global_array corrP_F4_global_array

theorem lowBound_aP : Equiv.Ops.MemInvInitF4.lowBound (lower aP) = 53 := by
  rw [lower_F4_global_array]; decide +kernel

set_option maxRecDepth 100000 in
/-- `global_array.ll`'s entry: a `Reach4` position at the `gep`, with no locals and an empty log. -/
theorem entry_aP : ∃ F x md c, Reach4 aP F x ∧ x.top.code = (gepA, md) :: c ∧
    GenvPin (lower aP) x.st ∧ (∀ aid, x.log aid = none) ∧ ∀ i, Maps.lookup i (locals x.st) = none := by
  obtain ⟨md, c, hc⟩ := aV_head
  obtain ⟨F, x, hR, hx, hG, hl, hL⟩ := reach4_main0_entry_nolocals aP F4_global_arrayM aV.m_definitions[0]!
    (blks (df_instrs aV.m_definitions[0]!))[0]! modF4_aP
    (by rw [lower_F4_global_array]; decide +kernel) (by rw [lower_F4_global_array]; decide +kernel)
    (by rw [lower_F4_global_array, aV_globals]; decide +kernel)
    (by rw [lower_F4_global_array, aV_globals]; decide +kernel)
    (by rw [lower_F4_global_array, aV_defs]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold aV F4_global_arrayV; rfl)
    (by unfold aV F4_global_arrayV; rfl) (by unfold aV F4_global_arrayV; rfl)
  exact ⟨F, x, md, c, hR, hx.trans hc, hG, hl, hL⟩

/-- **`LocalsInLogG` on a real run, through a global**. After
`global_array.ll`'s first instruction, `%q = getelementptr inbounds [3 x i32], ptr @a, i64 0, i64 1`,
the position is in `aP`'s run (`Reach4`), its only local `%q` points 4 bytes into `@a` (with `@a`'s
aid), and Vellvm's log is empty:
* **instance**: `LocalsInLogG (lower aP) y none` holds, `@a`'s aid having its `logG` entry;
* **mutation**: without the globals' overlay (the module with `m_globals := []`, so `logG` is the
  plain log), it fails. -/
theorem localsInLogG_aP : ∃ F y a aid, Reach4 aP F y ∧
    Maps.lookup qId (locals y.st) = some (Equiv.Ops.vptr (a, some [aid])) ∧
    (∃ a0, Maps.lookup aName (globals y.st) = some (Equiv.Ops.vptr (a0, some [aid])) ∧
      a.toInt = a0.toInt + 4) ∧
    y.log aid = none ∧
    RelF4.LocalsInLogG (lower aP) y none ∧
    ¬ RelF4.LocalsInLogG { lower aP with m_globals := [] } y none := by
  obtain ⟨F, x, md, c, hR, hc, hG, hl, hL⟩ := entry_aP
  have hg : aG ∈ (lower aP).m_globals := by
    rw [lower_F4_global_array, aV_globals]; exact List.mem_singleton_self _
  obtain ⟨a0, aid, hb, h0, h1⟩ := hG aG hg
  rw [lowBound_aP] at h1
  have hb' : Maps.lookup aName (globals x.st) = some (DVALUE_Base (DVALUE_Pointer (a0, some [aid]))) := hb
  obtain ⟨a', ha', hrun⟩ := gepA_run F md x.top.va x.st a0 (some [aid]) hb' h0 (by omega)
  let y : VPos := ⟨{ x.top with code := c }, x.callers,
    withLocals x.st (Maps.add qId (DVALUE_Base (DVALUE_Pointer (a', some [aid]))) (locals x.st)), x.log⟩
  have hstep : GlueF4.VSteps4 (lower aP) F x y := by
    obtain ⟨fr, cs, s0, lg⟩ := x
    have hNL : GlueF4.NoLibHead (lower aP) ⟨fr, cs, s0, lg⟩ := fun i c' h => by
      rw [hc] at h; cases h; exact ⟨rfl, rfl⟩
    exact .step ⟨.inl ⟨VStep.instr fr (gepA, md) c cs s0 _ lg lg hc rfl hrun rfl, hNL⟩, rfl⟩ (.refl _)
  have hRy : Reach4 aP F y := hR.steps hstep
  have hly : ∀ i v, Maps.lookup i (locals y.st) = some v → v = Equiv.Ops.vptr (a', some [aid]) := by
    intro i v hv
    change Maps.lookup i (Maps.add qId _ (locals x.st)) = some v at hv
    rw [Equiv.Sim.RMLaw.lookup_add] at hv
    split at hv
    · exact (Option.some.inj hv).symm
    · rw [hL] at hv; cases hv
  have hgy : Maps.lookup aG.g_ident (globals y.st) = some (Equiv.Ops.vptr (a0, some [aid])) := hb
  have hqy : Maps.lookup qId (locals y.st) = some (Equiv.Ops.vptr (a', some [aid])) :=
    Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  refine ⟨F, y, a', aid, hRy, hqy, ⟨a0, hb, ha'⟩, hl aid, ?_, ?_⟩
  · exact LocalsInLogGExamples.localsInLogG_global (lower aP) y none aG
      (by rw [lower_F4_global_array, aV_globals]) a0 aid hgy (fun i v hv => ⟨a', hly i v hv⟩)
  · exact LocalsInLogGExamples.not_localsInLogG_unlogged _ y none rfl qId (by simp) a' aid hqy (hl aid)

/-! ## `GlobalsLogInv` at a real entry (`entry_f4.ll`) -/

section EntryP
open Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local Vellvm.Semantics.LLVMEvents
open Equiv.Bridge Equiv.Ops Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitF4
open Equiv.Ops.MainEntryF4Examples Equiv.Ops.MemInvInitF4Examples
open LLVM2Lean FVM LLVM2Lean.IR

/-- **`GlobalsLogInv` holds at `entry_f4.ll`'s entry**: `GlobalsLog` and `GlobalsAidInj`
(`memInv_init_F4_log_P_o0`) with `GlobalsAligned` (`globalsAligned_of_vpre`), at the same `μ0`,
Vellvm's global environment after `VPre` and LLVM2Lean's memory after `initModule`. -/
theorem globalsLogInv_P : ∃ s0 sL μ0, VPre qP s0 ∧
    (letI : Who := Who.main; (IR.initModule mP : M Unit)).run o0 St.init = .ret [] (.ok (), sL) ∧
    GlueF4.GlobalsLogInv μ0 qP s0.2.2 sL.mem := by
  obtain ⟨s0, sL, μ0, hV, hrun, -, hL, hI⟩ := Equiv.Ops.MemInvInitF4LogExamples.memInv_init_F4_log_P_o0
  exact ⟨s0, sL, μ0, hV, hrun, hL, globalsAligned_of_vpre modF4_P hba_P hV, hI⟩

end EntryP

end Equiv.Whole.LocalsInLogGReach
