import Equiv.Whole.IntrF4Examples
import Equiv.Ops.GInitF4
import Equiv.Ops.MainEntryF4Main
import Equiv.Sim.Call
import Equiv.Ops.MemInvInitF4V
import Equiv.Ops.MemInvInitMain
import Equiv.Whole.RunHypF3Reach
/-!
# `memsetconst.ll`'s real entry is `BadIntrAccess`

The mutation side of `GlueF4.IntrAccessOk` on
`docs/hypotheses/f4-examples/memsetconst.ll` (`@c = constant [4 x i8] zeroinitializer`,
`@main`'s first instruction `call void @llvm.memset.p0.i64(ptr @c, i8 7, i64 4, i1 false)`):

* `bad_const_at`: at any position whose head is that `memset` and whose global environment binds
  `@c` to a pointer into allocation `aid`, `BadIntrAccess` holds by its D-0008 disjunct (`@c` is
  `constant`, `memset` writes its destination, the length `4` is positive).
* `const_entry_bad`: Vellvm's own run of the program (`interpreter_main_entry_F4` on the dump, with
  `@c`'s initialiser premise from `Corr`'s `GlobalRel` through `GInitF4.ginit_iniOf`) reaches
  `@main`'s entry (`VMainEntry`, `ArgsPin`), and there `@c`'s pointer comes from the entry's table
  invariant (`AInv`): the entry is `BadIntrAccess`. Nothing about the run is assumed.
* `const_reach_bad` / `not_intrAccessOk_const`: the unconditional mutation. The entry state is a
  `VPre` state (`interpreter_main_entry_F4_pre`), so `GlueF4.reach4_entry` builds the `Reach4`
  position, pins included; there `bad_const_at` applies.

Standard axioms only.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.EOU
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.RawIdMaps
open Equiv Equiv.Corr Equiv.Whole
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3
attribute [local instance] IPZ IPZTheory
set_option autoImplicit false

namespace Equiv.Whole.IntrF4Examples

def constDf : definition dtyp (cfg dtyp) := constV.m_definitions[0]!
def constB0 : block dtyp := (blks (df_instrs constDf))[0]!
def constG : global dtyp := constV.m_globals[0]!
set_option maxRecDepth 10000 in
theorem const_defs : constV.m_definitions = [constDf] := by unfold constDf constV; rfl
set_option maxRecDepth 10000 in
theorem const_globs : constV.m_globals = [constG] := by unfold constG constV; rfl
abbrev cId : raw_id := Name (string% "c")
abbrev i8 : dtyp := DTYPE_Base (DTYPE_I 8)
abbrev c4T : dtyp := DTYPE_Array false 4 i8
set_option maxRecDepth 10000 in
theorem constG_facts : constG.g_ident = cId ∧ constG.g_typ = c4T ∧ constG.g_constant = true := ⟨rfl, rfl, rfl⟩
set_option maxRecDepth 10000 in
theorem const_facts : RM.find (init (df_instrs constDf)) (ocfg_map (blks (df_instrs constDf))) = some constB0 ∧
    (df_args constDf).length = 0 := ⟨rfl, rfl⟩

abbrev memsetArgs : List (dtyp × exp dtyp) :=
  [(DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global cId)),
   (i8, EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D7 Decimal.Nil)))),
   (DTYPE_Base (DTYPE_I 64), EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D4 Decimal.Nil)))),
   (DTYPE_Base (DTYPE_I 1), EXP_Bool false)]

set_option maxRecDepth 10000 in
theorem const_head (x : VPos) (h : x.top.code = constB0.blk_code) :
    GlueF4.headMemIntr x = some (.memset, memsetArgs) := by
  unfold GlueF4.headMemIntr; rw [h]; with_unfolding_all rfl

def len4 : dvalue := DVALUE_Base (DVALUE_I 64 (Integers.repr 64 4))

theorem atom_len4 (l) : atomVal l (some (DTYPE_Base (DTYPE_I 64)))
    (EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D4 Decimal.Nil)))) = some len4 := by
  with_unfolding_all rfl

/-- **The mutation's core**: at any position whose head is `memsetconst.ll`'s `memset` and whose
global environment binds `@c` to a pointer into allocation `aid`, the call is `BadIntrAccess`
(D-0008 disjunct: `@c` is `constant`, `memset` writes it, `n = 4 > 0`). -/
theorem bad_const_at (F : FTab) (x : VPos) (h : x.top.code = constB0.blk_code) (addr : Z) (aid : N)
    (hg : Maps.lookup cId (globals x.st) = some (DVALUE_Base (DVALUE_Pointer (addr, some [aid])))) :
    GlueF4.BadIntrAccess (lower constP) F x := by
  refine ⟨.memset, memsetArgs, (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global cId)), true,
    DTYPE_Base (DTYPE_I 64), _, len4, _, DVALUE_Base (DVALUE_Pointer (addr, some [aid])), addr, aid,
    const_head x h, by simp [GlueF4.intrAccesses], rfl, ?_, rfl, by decide +kernel, ?_, rfl, ?_⟩
  · intro T O r _ k
    exact VRun_atom r _ _ k _ _ (atom_len4 _)
  · intro T O r _ k
    rw [Equiv.Sim.Call.denote_exp'_global, ITree.bind_vis]
    refine (r.gread _ _ _ _ hg).trans (.of_eq ?_)
    simp only [ITree.bind_ret_l]
  · refine Or.inr (Or.inr ⟨rfl, constG, DVALUE_Base (DVALUE_Pointer (addr, some [aid])), addr, ?_, constG_facts.2.2, ?_, rfl⟩)
    · rw [lower_const, const_globs]; exact List.mem_singleton_self _
    · rw [constG_facts.1]; exact hg

set_option maxRecDepth 10000 in
theorem constG_exp : constG.g_exp = some EXP_Zero_initializer := rfl
set_option maxRecDepth 10000 in
theorem const_hgi : ∀ g ∈ constV.m_globals,
    Equiv.Ops.MainEntryF4.GInit g (Equiv.Ops.GInitF4.iniOf g).1 (Equiv.Ops.GInitF4.iniOf g).2 := by
  have hr := (corrP_const.1.choose_spec).globals
  rw [lower_const] at hr
  refine Equiv.Ops.GInitF4.ginit_iniOf (gl := []) hr ?_
  rw [const_globs]; intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg
  refine .inl ⟨fun e he => ?_, by decide +kernel⟩
  rw [constG_exp] at he; cases he; decide +kernel
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Handlers.Memory (memM_interp)
open Vellvm.Semantics.Interfaces.Memory
attribute [local instance] Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- **`memsetconst.ll`'s real entry is `BadIntrAccess`**: Vellvm's own run of `constP`
(`interpreter_main_entry_F4`) reaches `@main`'s entry `x0` (`VMainEntry`, at `interpreter`'s
arguments), and there the head `memset` writes `@c`'s allocation (`bad_const_at`). Everything of
`Reach4` but the entry pins are built here; `const_reach_bad` is the full `Reach4` form. -/
theorem const_entry_bad : ∃ F fv a s0 x0,
    TauTo (Equiv.Whole.runV constP)
      (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv a) s0) mainK) ∧
    VMainEntry (lower constP) F fv a s0 x0 ∧ ArgsPin a ∧
    GlueF4.BadIntrAccess (lower constP) F x0 := by
  have hrv : Equiv.Whole.runV constP = interpreter [string.ofString "todo"] (link_all [constP] []) :=
    congrArg (fun a => interpreter [a] (link_all [constP] [])) (by decide +kernel)
  obtain ⟨F, fv, a, s0, h1, hfv, -, -, -, ⟨pa, rfl, -⟩, -, -, -, -, -, -, hAI, -⟩ :=
    Equiv.Ops.MainEntryF4.interpreter_main_entry_F4 (link_all [constP] []) constV constDf lower_const
      (by decide +kernel) (by decide +kernel)
      (by rw [const_defs]; intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd; decide +kernel)
      (by rw [const_globs]; intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg; rfl)
      (by rw [const_globs]; intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg; rfl)
      (fun g => Equiv.Ops.GInitF4.iniOf g) const_hgi
      (by rw [const_defs]; simp) (by rw [Equiv.Sim.VMainF1.main_str]; rfl)
  obtain ⟨hfind, hlen⟩ := const_facts
  have hcL : (cId, c4T) ∈ Equiv.Ops.MainEntryF4.declTab (constV.m_declarations ++ constV.m_definitions.map df_prototype) ++
      Equiv.Ops.MainEntryF4.globTab constV.m_globals := by
    rw [const_globs]; exact List.mem_append_right _ (by rw [← constG_facts.1, ← constG_facts.2.1]; simp [Equiv.Ops.MainEntryF4.globTab])
  obtain ⟨addr, aid, hgl, -⟩ := hAI.2.2.1 _ hcL
  obtain ⟨σ1, va, hal, σ2, hst, -, -⟩ := va_ok
    (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) pa
    s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  have hcomb : combine_lists_varargs (df_args constDf) (mainArgs pa) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs pa) := by
    generalize df_args constDf = l at hlen
    match l, hlen with
    | [], _ => rfl
  let x0 : VPos := ⟨entryFrm constDf constB0 (some va), [], callStV s0 σ2 [], fun _ => none⟩
  refine ⟨F, fv, mainArgs pa, s0, x0, hrv ▸ h1, ?_, ⟨pa, rfl⟩, ?_⟩
  · rw [lower_const]
    exact ⟨constDf, constB0, [], mainArgs pa, σ1, σ2, va, by rw [const_defs]; simp,
      by rw [Equiv.Sim.VMainF1.main_str]; rfl, hfv, hfind, hcomb, hal, hst, rfl⟩
  · exact bad_const_at F x0 rfl addr aid hgl

theorem hba_const : mcfg_block_addresses (lower constP) = [] := by rw [lower_const]; decide +kernel

set_option maxRecDepth 100000 in
theorem modF4_const : Equiv.Ops.MemInvInitF4.ModF4 (lower constP) constM where
  globals := lower_const ▸ Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_const]; decide +kernel
  nodup := by rw [lower_const]; decide +kernel
  noKernel := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- **`memsetconst.ll`'s real entry is a `Reach4` position that is `BadIntrAccess`**: Vellvm's own
run of `constP` reaches `@main`'s entry `x0` (`interpreter_main_entry_F4_pre`, then
`GlueF4.reach4_entry`, which builds `EntryPinF4`/`GenvPin` from `VPre`), and there `@c`'s binding
makes the head `memset` `BadIntrAccess` (`bad_const_at`). -/
theorem const_reach_bad : ∃ F x, GlueF4.Reach4 constP F x ∧ GlueF4.BadIntrAccess (lower constP) F x := by
  have hrv : Equiv.Whole.runV constP = interpreter [string.ofString "todo"] (link_all [constP] []) :=
    congrArg (fun a => interpreter [a] (link_all [constP] [])) (by decide +kernel)
  obtain ⟨F, fv, s0, h1, hfv, -, -, -, hV, hnull_, htab_, hlib_, -, -, -, -, hgl⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [constP] []) constV constDf lower_const
      (by rw [← lower_const]; exact hba_const) (by decide +kernel)
      (by rw [const_defs]; intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd; decide +kernel)
      (by rw [const_globs]; intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg; rfl)
      (by rw [const_globs]; intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg; rfl)
      (fun g => Equiv.Ops.GInitF4.iniOf g) const_hgi
      (by rw [const_defs]; simp) (by rw [Equiv.Sim.VMainF1.main_str]; rfl)
  obtain ⟨hfind, hlen⟩ := const_facts
  obtain ⟨addr, aid, hsl, -⟩ := hgl constG (by rw [const_globs]; exact List.mem_singleton_self _)
  let pa : Vellvm.Semantics.Interfaces.Pointer.ptr := (Z.ofInt 8, some [N.ofNat 1])
  obtain ⟨σ1, va, hal, σ2, hst, -, -⟩ := va_ok
    (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) pa
    s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  have hcomb : combine_lists_varargs (df_args constDf) (mainArgs pa) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs pa) := by
    generalize df_args constDf = l at hlen
    match l, hlen with
    | [], _ => rfl
  let x0 : VPos := ⟨entryFrm constDf constB0 (some va), [], callStV s0 σ2 [], fun _ => none⟩
  have he : VMainEntry (lower constP) F fv (mainArgs pa) s0 x0 := by
    rw [lower_const]
    exact ⟨constDf, constB0, [], mainArgs pa, σ1, σ2, va, by rw [const_defs]; simp,
      by rw [Equiv.Sim.VMainF1.main_str]; rfl, hfv, hfind, hcomb, hal, hst, rfl⟩
  have hR : GlueF4.Reach4 constP F x0 :=
    GlueF4.reach4_entry modF4_const hba_const (hrv ▸ h1) he (lower_const ▸ hV) (lower_const ▸ ⟨hnull_, htab_⟩) (lower_const ▸ hlib_) rfl
  exact ⟨F, x0, hR, bad_const_at F x0 rfl addr aid (constG_facts.1 ▸ hsl)⟩

/-- **Mutation** (rule 6): `memsetconst.ll` violates `IntrAccessOk`. Its `memset` is `main`'s first
instruction, reachable at `VSteps4.refl` from the real entry, and its destination is the `constant`
`@c`'s allocation (`BadIntrAccess`, the D-0008 disjunct). -/
theorem not_intrAccessOk_const : ¬ GlueF4.IntrAccessOk constP := fun h =>
  let ⟨F, x, hR, hB⟩ := const_reach_bad
  h F x hR hB
end Equiv.Whole.IntrF4Examples
