import Equiv.Whole.LocalsInLogGReach
import Equiv.Whole.ResumeMemLogExamples
import Equiv.Bridge.MemHeapLemmas
import Equiv.Whole.HeapLoggedRetExamples
import Equiv.Whole.ConstGlobalsExamples

/-!
# Rule 6 for `GlueF4.RetMemInLogG` at a real reached `ret`

The program is `data/decltype/uncalled.ll`
(`define i32 @main() { ret i32 0 }`, no globals; `puts`/`putchar` declared, not called).

* `reach4_main0_entry_term`: `LocalsInLogGReach.reach4_main0_entry_nolocals`, also giving the
  entry block's terminator.
* **Instance** `retMemInLogG_u`: at `main`'s `Reach4` entry, whose terminator is `ret i32 0`, the
  `ret` runs (`ResumeMemLogExamples.runsTo_ret`) and `RetMemInLogG` holds: the log is empty and
  the module has no globals, so no block is in `logG`.
* **Mutation** `not_retMemInLogG_u_mut`: the same reached position with `mutY` (block `7` logged,
  and a pointer byte to the unlogged block `8` stored in it) fails `RetMemInLogG`.
* **Instance/mutation pair with a pointer byte in memory** `retMemInLogG_u_ptr`: at the same reached
  `ret`, block `7` holds a pointer byte to block `8`. With every aid logged, the `ret` runs and
  `RetMemInLogG` holds. With only aid `8` unlogged, it fails.
* `heapRetLog4_u`: F4's whole `logK` (`HeapRetLog4`, with a heap block) at that reached `ret`,
  with one mutation each for `RetMemInLogG` and `HeapLogged` (`RetConstGlobals`' mutation is
  `RetConstGlobalsReach.heapRetLog4_u_const`).

`#print axioms`: propext, Classical.choice, Quot.sound.
-/

namespace Equiv.Whole.ResumeMemLogReach

open Equiv.Corr
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs Vellvm.Syntax.RawIdMaps Vellvm.Semantics.TopLevel
def uP : Equiv.Fragment.Prog := vellvm_ast% "data/decltype/uncalled.ll.v.ast"
def uV : VProg := vellvm_prog% "data/decltype/uncalled.ll.v.ast"
def uM : LLVM2Lean.IR.Module := ll_file% "data/decltype/uncalled.ll"
theorem inF4_u : Equiv.Fragment.InF4 uP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_u : lower uP = uV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [uP, uV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> (rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option])
theorem corrP_u : CorrP uP uM :=
  ⟨lower_u ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩
set_option maxRecDepth 10000 in
theorem uV_globals : uV.m_globals = [] := by unfold uV; rfl
set_option maxRecDepth 10000 in
theorem uV_defs : uV.m_definitions = [uV.m_definitions[0]!] := by unfold uV; rfl
set_option maxRecDepth 10000 in
example : (blks (df_instrs uV.m_definitions[0]!))[0]!.blk_code = [] := rfl
set_option maxRecDepth 10000 in
example : ∃ md, (blks (df_instrs uV.m_definitions[0]!))[0]!.blk_term = ((IVoid 0, TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D0 Decimal.Nil))))), md) := ⟨_, rfl⟩

open ITree Equiv.Whole Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Equiv.Whole.RunHypF3
open Equiv.Whole.GlueF4 (Reach4 GenvPin)
open Vellvm.Semantics.EOU Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

abbrev c0 : exp dtyp := EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D0 Decimal.Nil)))

set_option maxRecDepth 10000 in
theorem uV_term : ∃ md, (blks (df_instrs uV.m_definitions[0]!))[0]!.blk_term =
    ((IVoid 0, TERM_Ret (DTYPE_Base (DTYPE_I 32), c0)), md) := ⟨_, rfl⟩

/-- `LocalsInLogGReach.reach4_main0_entry_nolocals`, also giving the entry's terminator. -/
theorem reach4_main0_entry_term (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (hM : Equiv.Ops.MemInvInitF4.ModF4 (lower p) m) (hba : mcfg_block_addresses (lower p) = [])
    (hni : ∀ d ∈ (lower p).m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false)
    (hal : ∀ g ∈ (lower p).m_globals, g.g_alias = false)
    (hv : ∀ g ∈ (lower p).m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false)
    (hmain : df ∈ (lower p).m_definitions) (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    (hargs : df_args df = [])
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0) :
    ∃ F x, Reach4 p F x ∧ x.top.code = b0.blk_code ∧ x.top.term = b0.blk_term ∧
      (∀ aid, x.log aid = none) ∧ ∀ i, Maps.lookup i (locals x.st) = none := by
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
  exact ⟨F, x0, hR, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

set_option maxRecDepth 100000 in
theorem retMemInLogG_u : ∃ F y v st', Reach4 uP F y ∧
    RunsTo F (denote_terminator y.top.term) y.st (.inr v) st' ∧
    GlueF4.RetMemInLogG (lower uP) F y := by
  obtain ⟨md, hmd⟩ := uV_term
  obtain ⟨F, x, hR, -, ht, hl, -⟩ := reach4_main0_entry_term uP uM uV.m_definitions[0]!
    (blks (df_instrs uV.m_definitions[0]!))[0]!
    (Equiv.Ops.MemInvInitF4.modF4_of_inF4 inF4_u corrP_u)
    (by rw [lower_u]; decide +kernel) (by rw [lower_u]; decide +kernel)
    (by rw [lower_u, uV_globals]; decide +kernel) (by rw [lower_u, uV_globals]; decide +kernel)
    (by rw [lower_u, uV_defs]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold uV; rfl) (by unfold uV; rfl) (by unfold uV; rfl)
  rw [hmd] at ht
  obtain ⟨v, hv⟩ : ∃ v, Equiv.Sim.TermF4.atomValT4 (locals x.st) (globals x.st)
      (some (DTYPE_Base (DTYPE_I 32))) c0 = some v := ⟨_, rfl⟩
  refine ⟨F, x, _, x.st, hR, ht ▸ ResumeMemLogExamples.runsTo_ret F _ _ _ _ x.st _ hv, ?_⟩
  refine (ResumeMemLogExamples.retMemInLogG_iff _ F x _ _ _ _ _ ht hv).2 ?_
  intro a mb aid0 _ h0
  simp [GlueF4.logG, GlueF4.globalLogE, hl, lower_u, uV_globals] at h0

open Vellvm.Semantics.Implementations.Memory in
/-- The mutation: log block `7` and store into it, at address `0`, a pointer byte to block `8`,
which is neither logged nor a global's. -/
def mutY (y : VPos) : VPos :=
  { y with log := fun a => if a = 7 then some ⟨Z.ofInt 0, 1, 1⟩ else none,
           st := ({ y.st.1 with state_memory_stack := { y.st.1.state_memory_stack with
              Memory_stack_memory := set_byte_raw_mem y.st.1.state_memory_stack.Memory_stack_memory
                (Z.ofInt 0) (BYTE_Pointer ((Z.ofInt 0 : Z), some [8]) 0, some 7) } }, y.st.2) }

open Vellvm.Semantics.Implementations.Memory in
set_option maxRecDepth 100000 in
/-- Mutation at the same reached `ret`: `mutY` breaks `RetMemInLogG`. -/
theorem not_retMemInLogG_u_mut : ∃ F y, Reach4 uP F y ∧
    ¬ GlueF4.RetMemInLogG (lower uP) F (mutY y) := by
  obtain ⟨md, hmd⟩ := uV_term
  obtain ⟨F, x, hR, -, ht, -, -⟩ := reach4_main0_entry_term uP uM uV.m_definitions[0]!
    (blks (df_instrs uV.m_definitions[0]!))[0]!
    (Equiv.Ops.MemInvInitF4.modF4_of_inF4 inF4_u corrP_u)
    (by rw [lower_u]; decide +kernel) (by rw [lower_u]; decide +kernel)
    (by rw [lower_u, uV_globals]; decide +kernel) (by rw [lower_u, uV_globals]; decide +kernel)
    (by rw [lower_u, uV_defs]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold uV; rfl) (by unfold uV; rfl) (by unfold uV; rfl)
  rw [hmd] at ht
  obtain ⟨v, hv⟩ : ∃ v, Equiv.Sim.TermF4.atomValT4 (locals (mutY x).st) (globals (mutY x).st)
      (some (DTYPE_Base (DTYPE_I 32))) c0 = some v := ⟨_, rfl⟩
  refine ⟨F, x, hR, ResumeMemLogExamples.not_retMemInLogG_unlogged _ F _ (by rw [lower_u, uV_globals])
    _ _ _ _ v ht hv (Z.ofInt 0) (Z.ofInt 0) 0 7 8 ?_ (by simp [mutY]) (by simp only [mutY]; rw [ite_eq_right (by decide)])⟩
  simp only [mutY, read_byte_raw_mem, set_byte_raw_mem, Equiv.Bridge.IM_find_add', if_true]

open Vellvm.Semantics.Implementations.Memory in
/-- `y`'s memory with a pointer byte to block `8` stored at address `0`, in block `7`, and the log
`lg`. -/
def ptrY (lg : N → Option LogE) (y : VPos) : VPos :=
  { y with log := lg,
           st := ({ y.st.1 with state_memory_stack := { y.st.1.state_memory_stack with
              Memory_stack_memory := set_byte_raw_mem y.st.1.state_memory_stack.Memory_stack_memory
                (Z.ofInt 0) (BYTE_Pointer ((Z.ofInt 0 : Z), some [8]) 0, some 7) } }, y.st.2) }

open Vellvm.Semantics.Implementations.Memory in
set_option maxRecDepth 100000 in
/-- **Instance/mutation pair with a pointer byte in memory**:
at the reached `ret i32 0`, memory holds a pointer byte (block `7` to
block `8`). With every aid logged, the `ret` runs and `RetMemInLogG` holds. With only aid `8`
unlogged, it fails. The two positions differ in one log entry. -/
theorem retMemInLogG_u_ptr : ∃ F y v st', Reach4 uP F y ∧
    RunsTo F (denote_terminator (ptrY (fun _ => some ⟨Z.ofInt 0, 1, 1⟩) y).top.term)
      (ptrY (fun _ => some ⟨Z.ofInt 0, 1, 1⟩) y).st (.inr v) st' ∧
    read_byte_raw_mem (ptrY (fun _ => some ⟨Z.ofInt 0, 1, 1⟩) y).st.1.state_memory_stack.Memory_stack_memory
      (Z.ofInt 0) = some (BYTE_Pointer ((Z.ofInt 0 : Z), some [8]) 0, some 7) ∧
    GlueF4.RetMemInLogG (lower uP) F (ptrY (fun _ => some ⟨Z.ofInt 0, 1, 1⟩) y) ∧
    ¬ GlueF4.RetMemInLogG (lower uP) F
      (ptrY (fun a => if a = 8 then none else some ⟨Z.ofInt 0, 1, 1⟩) y) := by
  obtain ⟨md, hmd⟩ := uV_term
  obtain ⟨F, x, hR, -, ht, -, -⟩ := reach4_main0_entry_term uP uM uV.m_definitions[0]!
    (blks (df_instrs uV.m_definitions[0]!))[0]!
    (Equiv.Ops.MemInvInitF4.modF4_of_inF4 inF4_u corrP_u)
    (by rw [lower_u]; decide +kernel) (by rw [lower_u]; decide +kernel)
    (by rw [lower_u, uV_globals]; decide +kernel) (by rw [lower_u, uV_globals]; decide +kernel)
    (by rw [lower_u, uV_defs]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold uV; rfl) (by unfold uV; rfl) (by unfold uV; rfl)
  rw [hmd] at ht
  have hrd : ∀ lg, read_byte_raw_mem (ptrY lg x).st.1.state_memory_stack.Memory_stack_memory
      (Z.ofInt 0) = some (BYTE_Pointer ((Z.ofInt 0 : Z), some [8]) 0, some 7) := fun lg => by
    simp only [ptrY, read_byte_raw_mem, set_byte_raw_mem, Equiv.Bridge.IM_find_add', if_true]
  have hv : ∀ lg, Equiv.Sim.TermF4.atomValT4 (locals (ptrY lg x).st) (globals (ptrY lg x).st)
      (some (DTYPE_Base (DTYPE_I 32))) c0 =
      Equiv.Sim.TermF4.atomValT4 (locals x.st) (globals x.st) (some (DTYPE_Base (DTYPE_I 32))) c0 :=
    fun _ => rfl
  obtain ⟨v, hv0⟩ : ∃ v, Equiv.Sim.TermF4.atomValT4 (locals x.st) (globals x.st)
      (some (DTYPE_Base (DTYPE_I 32))) c0 = some v := ⟨_, rfl⟩
  let l1 : N → Option LogE := fun _ => some ⟨Z.ofInt 0, 1, 1⟩
  let l2 : N → Option LogE := fun a => if a = 8 then none else some ⟨Z.ofInt 0, 1, 1⟩
  have ht1 : (ptrY l1 x).top.term = _ := ht
  have ht2 : (ptrY l2 x).top.term = _ := ht
  have hrun : RunsTo F (denote_terminator (ptrY l1 x).top.term) (ptrY l1 x).st (.inr v)
      (ptrY l1 x).st := by
    rw [ht1]; exact ResumeMemLogExamples.runsTo_ret F _ _ _ _ _ _ ((hv l1).trans hv0)
  refine ⟨F, x, v, _, hR, hrun, hrd _,
    ResumeMemLogExamples.retMemInLogG_logged _ F _ _ _ _ _ v ht1 ((hv l1).trans hv0)
      (fun _ _ _ _ _ _ => rfl),
    ResumeMemLogExamples.not_retMemInLogG_unlogged _ F _ (by rw [lower_u, uV_globals])
      _ _ _ _ v ht2 ((hv l2).trans hv0) (Z.ofInt 0) (Z.ofInt 0) 0 7 8 (hrd _) rfl ?_⟩
  simp only [ptrY]; exact if_pos trivial

/-- `HeapRetLog4`'s fourth part (`BlockSane4`) on a heap
block: aid 0's `malloc`'d block 1 has alignment 16, is visible and is `.heap .malloc`. -/
theorem blockSane4_μH :
    Equiv.Sim.BlockSane4.BlockSane4 HeapLoggedRetExamples.μH HeapLoggedRetExamples.memH := by
  intro aid b base k hb hk
  by_cases ha : aid = 0
  · subst ha; simp only [HeapLoggedRetExamples.μH] at hb; cases hb
    rw [HeapLoggedRetExamples.meta_one] at hk; cases hk
    exact ⟨by decide, fun _ _ => rfl, fun _ hf => by cases hf; rfl⟩
  · simp [HeapLoggedRetExamples.μH, ha] at hb

/-- **Mutation** of the fourth part: the same block hidden (`memHid`) is not `BlockSane4`. -/
theorem not_blockSane4_μH_hidden :
    ¬ Equiv.Sim.BlockSane4.BlockSane4 HeapLoggedRetExamples.μH HeapLoggedRetExamples.memHid := by
  intro h
  have := (h 0 1 16 _ (by simp [HeapLoggedRetExamples.μH]) rfl).2.1 .malloc rfl
  exact absurd this (by decide)

set_option maxRecDepth 100000 in
/-- **`HeapRetLog4` (F4's `logK`) as a whole at the reached `ret`**,
with a heap block (`HeapLoggedRetExamples.μH`/`memH`: aid 0 mapped to the `malloc`'d block 1).
* `ptrY l1`, which logs every aid, satisfies both conjuncts.
* Two mutations break one conjunct each:
  * the same position with aid 8 unlogged breaks `RetMemInLogG`;
  * the same position with aid 0 unlogged breaks `HeapLogged`. -/
theorem heapRetLog4_u : ∃ F y, Reach4 uP F y ∧
    GlueF4.HeapRetLog4 (lower uP) F HeapLoggedRetExamples.μH
      (ptrY (fun _ => some ⟨Z.ofInt 0, 1, 1⟩) y) HeapLoggedRetExamples.memH ∧
    ¬ GlueF4.HeapRetLog4 (lower uP) F HeapLoggedRetExamples.μH
      (ptrY (fun a => if a = 8 then none else some ⟨Z.ofInt 0, 1, 1⟩) y) HeapLoggedRetExamples.memH ∧
    ¬ GlueF4.HeapRetLog4 (lower uP) F HeapLoggedRetExamples.μH
      (ptrY (fun a => if a = 0 then none else some ⟨Z.ofInt 0, 1, 1⟩) y) HeapLoggedRetExamples.memH := by
  obtain ⟨F, y, -, -, hR, -, -, hK, hN⟩ := retMemInLogG_u_ptr
  refine ⟨F, y, hR, ⟨HeapLoggedRetExamples.heapLogged_logged _ _ rfl, hK,
      fun _ _ _ => Equiv.Whole.ConstGlobalsExamples.constGlobals_noConst _ _ _ _
        (fun aid b r k hb hk => by
          by_cases ha : aid = 0
          · subst ha; simp only [HeapLoggedRetExamples.μH] at hb; cases hb
            rw [HeapLoggedRetExamples.meta_one] at hk; cases hk; decide
          · simp [HeapLoggedRetExamples.μH, ha] at hb),
      blockSane4_μH⟩, fun h => hN h.2.1,
    fun h => HeapLoggedRetExamples.not_heapLogged_unlogged _ ?_ h.1⟩
  simp only [ptrY]; exact if_pos trivial

end Equiv.Whole.ResumeMemLogReach
