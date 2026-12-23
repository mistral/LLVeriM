import Equiv.Whole.F6TypingExamples
import Equiv.Whole.F6Mutations
import Equiv.Whole.RunHypF3Agg
import Equiv.Whole.F6TypingProof

/-!
# `localsFit_reach6_stmt` needs `CorrP`

`data/f6-cov/dup_local.ll` (not valid LLVM) defines `%x` twice in `@main`'s entry block: first
`%x = alloca i64` (a `ptr`), then `%x = add i64 1, 2`. `f4?`/`f5?` do not check that locals are
distinct, so it is in F4 and F5 (`inF4_dup`, `inF5_dup`). `tyEnv` lists both entries and `envTy`
takes the first, `ptr`; every operand is a literal, so `TyOkD` holds (`tyOk_dup`). On Vellvm's run,
after the `add`, `%x` holds `DVALUE_I 64 3`, which does not fit `ptr`: `LocalsFit` fails at a
`Reach6` position, so `localsFit_reach6_stmt`, without `CorrP`
(`LocalsFitNoCorrStmt`), is false (`not_localsFit_reach6_noCorr`). `Corr`'s `defsNodup` excludes the
program (`not_corrP_dup`), so the statement takes `CorrP p m`; `FrmTyped`'s
`frmTyped_reach6_stmt` (`F6TypingProof.lean`) has the same premise for the same reason.
-/

namespace Equiv.Whole.F6TypingLocalsFitCex

open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
  Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Typing
open Equiv.Whole.F6Mutations (reach6_main0_entry vstep6_instr Reach6.steps)
open Equiv.Whole.RunHypF3Reach (al8 alloca_step alloca_al)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function

def dupP : Equiv.Fragment.Prog := vellvm_ast% "data/f6-cov/dup_local.ll.v.ast"
def dupV : VProg := vellvm_prog% "data/f6-cov/dup_local.ll.v.ast"

ll_def dupM "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main() {
entry:
  ret i32 0
}
"

theorem inF4_dup : Equiv.Fragment.InF4 dupP := by decide +kernel
theorem inF5_dup : Equiv.Fragment.InF5 dupP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_dup : lower dupP = dupV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [dupP, dupV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil]

set_option maxRecDepth 100000 in
/-- `dup_local.ll` passes `TyOkD`: its operands are literals. -/
theorem tyOk_dup : TyOkD (lower dupP) = true := by
  rw [lower_dup]; decide +kernel

def dupDf : definition dtyp (cfg dtyp) := dupV.m_definitions[0]!
def dupB0 : block dtyp := (blks (df_instrs dupDf))[0]!
abbrev xId : raw_id := Name (string% "x")
abbrev i64D : dtyp := DTYPE_Base (DTYPE_I 64)

set_option maxRecDepth 100000 in
/-- `%x`'s static type in `@main` is `ptr`: `tyEnv`'s first entry for `%x` is the `alloca`'s. -/
theorem envTy_dup : envTy (tyEnv (lower dupP) dupDf) xId = some (DTYPE_Base DTYPE_Pointer) := by
  rw [lower_dup]; decide +kernel

set_option maxRecDepth 10000 in
theorem dup_facts : dupV.m_definitions = [dupDf] ∧ dupV.m_globals = [] ∧
    RM.find (init (df_instrs dupDf)) (ocfg_map (blks (df_instrs dupDf))) = some dupB0 ∧
    df_args dupDf = [] ∧
    ∃ mdA mdO e1 e2 c, dupB0.blk_code =
      ((IId xId, INSTR_Alloca i64D [al8]), mdA) ::
      ((IId xId, INSTR_Op (OP_IBinop (ibinop.Add false false) i64D e1 e2)), mdO) :: c ∧
      ∃ v, (∀ l, Equiv.Sim.InstrF2.opVal2 l (OP_IBinop (ibinop.Add false false) i64D e1 e2) =
        some (Vellvm.Semantics.EOU.raise_ret v)) ∧ fitsD (DTYPE_Base DTYPE_Pointer) v = false :=
  ⟨by unfold dupDf dupV; rfl, rfl, rfl, by unfold dupDf dupV; rfl, _, _, _, _, _, rfl, _, fun _ => rfl,
    by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem modF4_dup : Equiv.Ops.MemInvInitF4.ModF4 (lower dupP) dupM where
  globals := by rw [lower_dup]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_dup]; decide +kernel
  nodup := by rw [lower_dup]; decide +kernel
  noKernel := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- **On Vellvm's run of `dup_local.ll`, `LocalsFit` fails**: after the `alloca` and the `add`,
`%x` holds the `add`'s `i64` value, and `envTy` gives `%x` the type `ptr`. -/
theorem dup_reach_bad : ∃ F x, Reach6 dupP F x ∧ ¬ LocalsFit (lower dupP) x := by
  obtain ⟨hdf, hgl, hfind, hargs, mdA, mdO, e1, e2, c, hcode, v, hv, hfit⟩ := dup_facts
  obtain ⟨F, x, hR, hx, -⟩ := reach6_main0_entry dupP dupM dupDf dupB0
    modF4_dup (by rw [lower_dup]; decide +kernel) (by rw [lower_dup]; decide +kernel)
    (by rw [lower_dup, hgl]; decide) (by rw [lower_dup, hgl]; decide)
    (by rw [lower_dup, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold dupDf dupV; rfl) hargs hfind
  let opI : exp dtyp := OP_IBinop (ibinop.Add false false) i64D e1 e2
  let cO := ((IId xId, INSTR_Op opI), mdO) :: c
  have hxc : x.top.code = ((IId xId, INSTR_Alloca i64D [al8]), mdA) :: cO := by
    rw [hx, hcode]
  -- the `alloca` of `%x`
  let s := x.st
  have hAl := alloca_al i64D 8 s.1 rfl
  generalize Vellvm.Semantics.Handlers.Memory.next_key_with_alignment s.1.state_memory_stack.Memory_stack_memory 8 = addr at hAl
  generalize Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance = aid at hAl
  generalize Equiv.Bridge.VState.allocStack _ _ _ _ = σ1 at hAl
  let pv : dvalue := DVALUE_Base (DVALUE_Pointer (addr, some [aid]))
  let s1 := withLocals (σ1, s.2) (Maps.add xId pv (locals s))
  have hrunA : RunsTo F (denote_instr ((IId xId, INSTR_Alloca i64D [al8]), mdA) x.top.va) s () s1 :=
    alloca_step F xId i64D [al8] mdA x.top.va rfl s σ1 pv hAl
  have hlp : Maps.lookup xId (locals s1) = some pv := Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  let log1 : N → Option LogE := fun a => if a = aid then
    some ⟨addr, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i64D, declAlign i64D [al8]⟩ else x.log a
  have st1 := vstep6_instr (q := lower dupP) x.top _ cO x.callers s s1 x.log log1
    hxc rfl hrunA ⟨1, pv, addr, aid, rfl, hlp, rfl, rfl⟩ ⟨rfl, rfl⟩ rfl
  -- the `add`, which rebinds `%x`
  let s2 := withLocals s1 (Maps.add xId v (locals s1))
  have hrunO : RunsTo F (denote_instr ((IId xId, INSTR_Op opI), mdO) x.top.va) s1 () s2 :=
    op2_run F xId opI mdO x.top.va s1 v (hv _)
  have st2 := vstep6_instr (q := lower dupP) { x.top with code := cO } _ c x.callers s1 s2 log1 log1
    rfl rfl hrunO rfl ⟨rfl, rfl⟩ rfl
  have hR2 : Reach6 dupP F ⟨{ x.top with code := c }, x.callers, s2, log1⟩ :=
    Reach6.steps hR (.step st1 (.step st2 (.refl _)))
  refine ⟨F, _, hR2, fun hLF => ?_⟩
  obtain ⟨⟨d, hd, -, hE⟩, -⟩ := hLF
  rw [lower_dup, hdf, List.mem_singleton] at hd
  subst hd
  have hl2 : Maps.lookup xId (locals s2) = some v := by
    simp only [s2, locals_withLocals]; exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  have := hE xId v _ hl2 envTy_dup
  rw [hfit] at this; cases this

/-- **`localsFit_reach6_stmt` as first stated**, without `CorrP` (kept as the text that
`not_localsFit_reach6_noCorr` refutes; the statement now takes `CorrP p m`). -/
def LocalsFitNoCorrStmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (F : FTab) (x : VPos),
    (Equiv.Fragment.InF4 p ∨ Equiv.Fragment.InF5 p) → TyOkD (Equiv.Corr.lower p) = true →
    Reach6 p F x → LocalsFit (Equiv.Corr.lower p) x

/-- **`localsFit_reach6_stmt` without `CorrP` (as first stated) is false**: `dup_local.ll`
is in F4 and passes `TyOkD`, and its run reaches a position where `LocalsFit` fails. -/
theorem not_localsFit_reach6_noCorr : ¬ LocalsFitNoCorrStmt := fun h =>
  let ⟨F, x, hR, hB⟩ := dup_reach_bad
  hB (h dupP F x (.inl inF4_dup) tyOk_dup hR)

/-- `Corr` forces SSA: in every definition, the arguments and the locals the blocks define are
distinct (`FuncRel.defsNodup`). -/
theorem corr_defsNodup {q : VProg} {m : LLVM2Lean.IR.Module} (h : Corr q m) :
    ∀ d ∈ q.m_definitions, (d.df_args ++ d.df_instrs.blks.flatMap blockDefs).Nodup := by
  obtain ⟨ws, -, -, -, -, -, -, -, -, -, h, -⟩ := h
  generalize q.m_definitions = ds at h
  generalize m.funcs.toList = fns at h
  induction h with
  | nil => simp
  | cons hf _ ih =>
    intro d hd
    rcases List.mem_cons.1 hd with rfl | hd
    · exact hf.defsNodup
    · exact ih d hd

set_option maxRecDepth 100000 in
/-- **`dup_local.ll` is related to no module**: `@main` defines `%x` twice, and `Corr`'s
`defsNodup` forbids it. So the `CorrP` premise of `localsFit_reach6_stmt` excludes it. -/
theorem not_corrP_dup (m : LLVM2Lean.IR.Module) : ¬ CorrP dupP m := fun h => by
  have hn := corr_defsNodup h.1 dupDf (by rw [lower_dup]; exact List.mem_singleton_self _)
  revert hn; decide +kernel

/-! ## Rule 6: a true instance under `CorrP` -/

set_option maxRecDepth 100000 in
/-- `callchain.ll` has a live definition (its `@main`) with no parameters. -/
theorem callchain_main :
    ((lower ExamplesRunF1.callchainP).m_definitions.any fun d =>
      liveD (lower ExamplesRunF1.callchainP) d && (df_args d).isEmpty &&
        decide (init (df_instrs d) ∈ reachIds (blks (df_instrs d)) (init (df_instrs d)))) = true := by
  rw [ExamplesRunF1.lower_callchain]; decide +kernel

/-- **Instance** (rule 6): at the entry of `callchain.ll`'s `@main` (no
parameters, so no locals), the frame is typed: `FrmTyped` holds for a program with `CorrP`, as
`frmTyped_reach6_stmt` claims. -/
theorem frmTyped_callchain_entry :
    CorrP ExamplesRunF1.callchainP ExamplesRunF1.callchainM ∧
      ∃ d b0 va, FrmTyped (lower ExamplesRunF1.callchainP) (entryFrm d b0 va) RM.empty := by
  obtain ⟨d, hm, hd⟩ := List.any_eq_true.1 callchain_main
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
  exact ⟨ExamplesRunF1.corrP_callchain, d, default, none, d, hm, rfl, hd.1.1, hd.2,
    fun _ _ _ h _ => by cases h⟩

end Equiv.Whole.F6TypingLocalsFitCex
