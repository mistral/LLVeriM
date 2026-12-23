import Equiv.Whole.BadLogGlobalsReach
import Equiv.Whole.RunHypF3Reach
import Equiv.Whole.IntrF4VarRun
import Equiv.Whole.UBFreeF4

/-!
# `intrrange_wrap.ll`: a `BadIntrRange` position on Vellvm's run, the rule-6 pair of `IntrRange64`

`D-0045-b.ll` is not in F4, so `docs/hypotheses/ubfree/intrrange_wrap.ll` is a new F4 program:
`%x = alloca i32, align 4; %w1 = gep i8 %x, -2^63; %w = gep i8 %w1, -2^63;
call @llvm.memcpy.p0.p0.i64(ptr %w, ptr %x, i64 4, i1 false); ret i32 0`. It is in F4
(`inF4_wr`, kernel). Vellvm's `vellvm -i` gives UB "Writing to unallocated memory": the
destination `%w` is `&x - 2^64`. LLVM2Lean wraps the offsets and returns `i32 0`
(`wr_ret`, kernel at `Orc.zero`).

**Mutation** `not_intrRange64_wr : ¬ UBFreeF4.IntrRange64 wrP`. The positions start at `@main`'s
real entry (`BadLogGlobalsReach.reach4_main0_entry`, so they carry the pins) and continue by three
`VStep4` instruction steps (`VStep` with `NoLibHead`: `alloca` and the two flagless `gep`s, as in
`AccessRangeReach.d45_reach_bad`). At the `memcpy` head the call reads `4` bytes through `%x` and
writes `4` bytes through `%w`. If `&x + 4 > 2^64` the source access leaves `[0, 2^64)`, otherwise the
destination `&x - 2^64` is negative. No bound on `&x` is assumed.

**Instance** `intrRange64_var : UBFreeF4.IntrRange64 varP` on `memsetvar.ll` (`memset` of the
mutable 4-byte `@c`): `BadIntrRange` is a `BadIntrAccess` position (`badIntrAccess_of_range`), and
`IntrF4VarRun.intrAccessOk_var` excludes those at every `Reach4` position.

Standard axioms only.
-/

namespace Equiv.Whole.IntrRangeReach

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel
open Vellvm.Semantics.Handlers.Memory (memM_interp next_key_with_alignment)
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.EOU
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs Vellvm.Syntax.RawIdMaps
open Equiv Equiv.Corr Equiv.Whole
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3
open Equiv.Whole.GlueF4 (Reach4)
open Equiv.Whole.RunHypF3Reach (xId w1Id wId ptrT gepI i32 al4 alloca_step alloca_al gep_step)
open Equiv.Whole.IntrF4Examples (len4 atom_len4)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false
set_option linter.unusedSimpArgs false

@[local simp] theorem t2d_I (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Function (env) (r ps va) :
    typ_to_dtyp env (TYPE_Function r ps va) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Pointer (env) (a) :
    typ_to_dtyp env (TYPE_Pointer a) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Void (env) : typ_to_dtyp env TYPE_Void = DTYPE_Base DTYPE_Void := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]

def wrP : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/ubfree/intrrange_wrap.v.ast"
def wrM : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/ubfree/intrrange_wrap.ll"
def wrV : VProg := vellvm_prog% "docs/hypotheses/ubfree/intrrange_wrap.v.ast"

/-- **intrrange_wrap.ll is in F4**, by the kernel. -/
theorem inF4_wr : Equiv.Fragment.InF4 wrP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_wr : lower wrP = wrV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs wrP) = some ([], []) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "llvm.memcpy.p0.p0.i64")) (callee_attrs wrP) =
      some ([], [[], [], [], []]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs wrP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, wrP, wrV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in,
    List.any_nil, List.filter_cons]

set_option maxRecDepth 100000 in
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Differences.MemKit in
/-- LLVM2Lean at `Orc.zero`: offsets wrap mod `2^64`, so `%w` is `%x`, the `memcpy` copies `%x`
onto itself and `main` returns `i32 0` (D-0045 for the intrinsics: no UB in LLVM2Lean). -/
theorem wr_ret : retOf (Exec.run {} wrM (Exec.callSetup wrM 0 []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 0)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem modF4_wr : Equiv.Ops.MemInvInitF4.ModF4 (lower wrP) wrM where
  globals := by rw [lower_wr]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_wr]; decide +kernel
  nodup := by rw [lower_wr]; decide +kernel
  noKernel := by decide +kernel

def wrDf : definition dtyp (cfg dtyp) := wrV.m_definitions[0]!
def wrB0 : block dtyp := (blks (df_instrs wrDf))[0]!
/-- The `memcpy` call, `wrB0`'s fourth instruction. -/
def wrCall : VInstrT := (blk_code wrB0)[3]!
set_option maxRecDepth 10000 in
theorem wr_defs : wrV.m_definitions = [wrDf] := by unfold wrDf wrV; rfl
set_option maxRecDepth 10000 in
theorem wr_facts : RM.find (init (df_instrs wrDf)) (ocfg_map (blks (df_instrs wrDf))) = some wrB0 ∧
    (df_args wrDf).length = 0 ∧ ∃ mdA mdG1 mdG2,
    blk_code wrB0 = [((IId xId, INSTR_Alloca i32 [al4]), mdA), ((IId w1Id, gepI xId), mdG1),
      ((IId wId, gepI w1Id), mdG2), wrCall] :=
  ⟨rfl, rfl, _, _, _, rfl⟩

/-- `memcpy`'s operands: destination `%w`, source `%x`, length `i64 4`, `i1 false`. -/
abbrev mcArgs : List (dtyp × exp dtyp) :=
  [(ptrT, EXP_Ident (ID_Local wId)), (ptrT, EXP_Ident (ID_Local xId)),
   (DTYPE_Base (DTYPE_I 64), EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D4 Decimal.Nil)))),
   (DTYPE_Base (DTYPE_I 1), EXP_Bool false)]

set_option maxRecDepth 10000 in
theorem wr_head (x : VPos) (c : code dtyp) (h : x.top.code = wrCall :: c) :
    GlueF4.headMemIntr x = some (.memcpy, mcArgs) := by
  unfold GlueF4.headMemIntr; rw [h]; with_unfolding_all rfl

theorem len4_toInt : (dvalue_base_int_unsigned (DVALUE_I 64 (Integers.repr 64 4))).toInt = 4 := by
  decide +kernel

/-- A `memcpy` head reading `4` bytes at `xa` (through `%x`) and writing `4` bytes at `wa` (through
`%w`) is `BadIntrRange` when either range leaves `[0, 2^64)`. -/
theorem bad_at (F : FTab) (x : VPos) (c : code dtyp) (h : x.top.code = wrCall :: c) (xa wa : Z) (aid : N)
    (hx : Maps.lookup xId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (xa, some [aid]))))
    (hw : Maps.lookup wId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (wa, some [aid]))))
    (hr : ¬ (0 ≤ xa.toInt ∧ xa.toInt + 4 ≤ 2 ^ 64) ∨ ¬ (0 ≤ wa.toInt ∧ wa.toInt + 4 ≤ 2 ^ 64)) :
    UBFreeF4.BadIntrRange F x := by
  have hl : EvalTo F (some (DTYPE_Base (DTYPE_I 64)))
      (EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D4 Decimal.Nil)))) x.st len4 :=
    fun r _ k => VRun_atom r _ _ k _ _ (atom_len4 _)
  rcases hr with hr | hr
  · refine ⟨.memcpy, mcArgs, (ptrT, EXP_Ident (ID_Local xId)), false, DTYPE_Base (DTYPE_I 64), _, len4, _,
      _, xa, aid, wr_head x c h, by simp [GlueF4.intrAccesses], rfl, hl, rfl, by rw [len4_toInt]; decide,
      fun r _ k => VRun_atom r _ _ k _ _ hx, rfl, ?_⟩
    rw [len4_toInt]; exact hr
  · refine ⟨.memcpy, mcArgs, (ptrT, EXP_Ident (ID_Local wId)), true, DTYPE_Base (DTYPE_I 64), _, len4, _,
      _, wa, aid, wr_head x c h, by simp [GlueF4.intrAccesses], rfl, hl, rfl, by rw [len4_toInt]; decide,
      fun r _ k => VRun_atom r _ _ k _ _ hw, rfl, ?_⟩
    rw [len4_toInt]; exact hr

set_option maxRecDepth 100000 in
/-- **intrrange_wrap.ll reaches a `BadIntrRange` position on Vellvm's run**: the `memcpy` head,
after the `alloca` and the two `gep`s. -/
theorem wr_reach_bad : ∃ F x, Reach4 wrP F x ∧ UBFreeF4.BadIntrRange F x := by
  obtain ⟨hfind, hlen, mdA, mdG1, mdG2, hcode⟩ := wr_facts
  obtain ⟨F, x, hR, hx, -, -⟩ := BadLogGlobalsReach.reach4_main0_entry wrP wrM wrDf wrB0 modF4_wr
    (by rw [lower_wr]; decide +kernel) (by rw [lower_wr]; decide +kernel)
    (by rw [lower_wr]; decide +kernel) (by rw [lower_wr]; decide +kernel)
    (by rw [lower_wr, wr_defs]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; rfl) (List.eq_nil_of_length_eq_zero hlen) hfind
  let cC : code dtyp := [wrCall]
  let cG2 := ((IId wId, gepI w1Id), mdG2) :: cC
  let cG1 := ((IId w1Id, gepI xId), mdG1) :: cG2
  have hxc : x.top.code = ((IId xId, INSTR_Alloca i32 [al4]), mdA) :: cG1 := by
    rw [hx, hcode]
  -- the alloca
  let s := x.st
  have hAl := alloca_al i32 4 s.1 rfl
  generalize next_key_with_alignment s.1.state_memory_stack.Memory_stack_memory 4 = addr at hAl
  generalize Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance = aid at hAl
  generalize Equiv.Bridge.VState.allocStack _ aid addr
    (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes i32))) = σ1 at hAl
  let pv : dvalue := DVALUE_Base (DVALUE_Pointer (addr, some [aid]))
  let s1 := withLocals (σ1, s.2) (Maps.add xId pv (locals s))
  let le : LogE := ⟨addr, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32, declAlign i32 [al4]⟩
  let log1 : N → Option LogE := fun a => if a = aid then some le else x.log a
  have hrunA : RunsTo F (denote_instr ((IId xId, INSTR_Alloca i32 [al4]), mdA) x.top.va) s () s1 :=
    alloca_step F xId i32 [al4] mdA x.top.va rfl s σ1 pv hAl
  have hlp : Maps.lookup xId (locals s1) = some pv := RMLaw.lookup_add_eq _ _ _
  have st1 := VStep.instr (q := lower wrP) (F := F) x.top _ _ x.callers s s1 x.log log1
    hxc rfl hrunA ⟨1, pv, addr, aid, rfl, hlp, rfl, rfl⟩
  have hn0 : GlueF4.NoLibHead (lower wrP) ⟨x.top, x.callers, x.st, x.log⟩ := by
    intro i c' h
    have h' : x.top.code = i :: c' := h
    rw [hxc] at h'
    injection h' with h1; subst h1; exact ⟨rfl, by rw [lower_wr]; with_unfolding_all rfl⟩
  let fr1 : VFrm := { x.top with code := cG1 }
  -- the two `getelementptr`s
  obtain ⟨a1, ha1, hg1⟩ := gep_step F w1Id xId mdG1 x.top.va s1 addr (some [aid]) hlp
  let s2 := withLocals s1 (Maps.add w1Id (DVALUE_Base (DVALUE_Pointer (a1, some [aid]))) (locals s1))
  have st2 := VStep.instr (q := lower wrP) (F := F) fr1 _ _ x.callers s1 s2 log1 log1 rfl rfl hg1 rfl
  have hn1 : GlueF4.NoLibHead (lower wrP) ⟨fr1, x.callers, s1, log1⟩ := by
    intro i c' h
    injection h with h1; subst h1; exact ⟨rfl, by rw [lower_wr]; with_unfolding_all rfl⟩
  have hl2 : Maps.lookup w1Id (locals s2) = some (DVALUE_Base (DVALUE_Pointer (a1, some [aid]))) := by
    simp only [s2, locals_withLocals]; exact RMLaw.lookup_add_eq _ _ _
  have hx2 : Maps.lookup xId (locals s2) = some pv := by
    simp only [s2, locals_withLocals]; rw [RMLaw.lookup_add_ne _ _ (by decide)]; exact hlp
  obtain ⟨a2, ha2, hg2⟩ := gep_step F wId w1Id mdG2 x.top.va s2 a1 (some [aid]) hl2
  let pw : dvalue := DVALUE_Base (DVALUE_Pointer (a2, some [aid]))
  let s3 := withLocals s2 (Maps.add wId pw (locals s2))
  have st3 := VStep.instr (q := lower wrP) (F := F) { fr1 with code := cG2 } _ _ x.callers s2 s3 log1 log1
    rfl rfl hg2 rfl
  have hn2 : GlueF4.NoLibHead (lower wrP) ⟨{ fr1 with code := cG2 }, x.callers, s2, log1⟩ := by
    intro i c' h
    injection h with h1; subst h1; exact ⟨rfl, by rw [lower_wr]; with_unfolding_all rfl⟩
  have hw3 : Maps.lookup wId (locals s3) = some pw := by
    simp only [s3, locals_withLocals]; exact RMLaw.lookup_add_eq _ _ _
  have hx3 : Maps.lookup xId (locals s3) = some pv := by
    simp only [s3, locals_withLocals]; rw [RMLaw.lookup_add_ne _ _ (by decide)]; exact hx2
  have hR3 : Reach4 wrP F ⟨{ fr1 with code := cC }, x.callers, s3, log1⟩ :=
    hR.steps (.step ⟨.inl ⟨st1, hn0⟩, rfl⟩ (.step ⟨.inl ⟨st2, hn1⟩, rfl⟩
      (.step ⟨.inl ⟨st3, hn2⟩, rfl⟩ (.refl _))))
  refine ⟨F, _, hR3, bad_at F _ [] rfl addr a2 aid hx3 hw3 ?_⟩
  by_cases hin : 0 ≤ addr.toInt ∧ addr.toInt + 4 ≤ 2 ^ 64
  · right; intro ⟨h, _⟩; omega
  · left; exact hin

/-- **Mutation** (rule 6): `intrrange_wrap.ll`, a real F4 program, violates `IntrRange64`. -/
theorem not_intrRange64_wr : ¬ UBFreeF4.IntrRange64 wrP := fun h =>
  let ⟨F, x, hR, hB⟩ := wr_reach_bad
  h F x hR hB

/-- **Instance** (rule 6): `IntrRange64` holds on `memsetvar.ll` (`memset` of the mutable 4-byte
`@c` at `GenvPin`'s address): a `BadIntrRange` position is `BadIntrAccess`
(`badIntrAccess_of_range`), which `IntrF4VarRun.intrAccessOk_var` excludes. -/
theorem intrRange64_var : UBFreeF4.IntrRange64 IntrF4Examples.varP := fun F x hR hB =>
  IntrF4Examples.intrAccessOk_var F x hR (UBFreeF4.badIntrAccess_of_range hB)

end Equiv.Whole.IntrRangeReach
