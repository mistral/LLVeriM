import Equiv.Whole.PrefixLockWalk1
import Equiv.Whole.PrefixLockLkExamples
import Equiv.Whole.UBFreeF4ConverseStmt
import Equiv.Whole.UBFreeF4Examples
import Equiv.Whole.UBFreeF4ConverseAllocSize
import Equiv.Whole.ExamplesRunF3Corpus
import Equiv.Whole.RunHypF3Flags23
import Equiv.Examples.P3d

/-!
# Rule-6 file for `PrefixLockWalk1` (leg I instance)

A real `lk_instr` instance at `main0`.

* `ret_lk_main0`: `Lk` at `ret.ll`'s real `@main` entry, at every oracle (`lockAt_main0_real`).
* `instrStep_main0`: an `InstrStep` (`%a = add i32 40, 2`) leaves that position, and it is not `Bad4`.
* `ret_lk_instr_main0` / `ret_lk_instr_main0'`: `lk_instr`, fed by `walkStep4X1Os_stmt` (resp.
  `PrefixLockWalk1.walkStep4X1Os` from `WalkOk4X1At`/`WalkLib4X1Os`) and `converse4`, gives `DoneL` or `Lk`
  at the successor. Every other premise (`CorrWith`, `InF4D`, `InF4L`, `AllocSzOk`) is discharged on
  the real program.
* `v3_allocSz_mutation`: `allocend_v3i8.ll` (D-0026) is in F4 and `AllocSzOk (lower v3P)` is false
  (`not_allocSzOk_v3`: its `%p = alloca <3 x i8>` has alloc size 4, store size 3), so `lk_instr`'s
  `hAS` premise is needed.

Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`); no `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.PrefixLockWalk1Examples

open Equiv.Corr (CorrWith FnWit VDef InF4D InF4L inferWits corrWith? corrWith?_sound)
open Equiv.Examples.P3d (s0_fidelity_retP s0_fidelity_retV s0_fidelity_retM lower_s0_fidelity_ret
  corrP_s0_fidelity_ret)

def retW : List FnWit :=
  match inferWits s0_fidelity_retV s0_fidelity_retM with
  | .ok ws => ws
  | .error _ => []

theorem corrWith_ret : CorrWith retW s0_fidelity_retV s0_fidelity_retM :=
  corrWith?_sound (by
    have h : (corrWith? retW s0_fidelity_retV s0_fidelity_retM).toBool = true := by decide +kernel
    revert h; cases corrWith? retW s0_fidelity_retV s0_fidelity_retM <;> simp [Except.toBool])

theorem inF4_ret : Equiv.Fragment.InF4 s0_fidelity_retP := by decide +kernel
theorem allocEndVec_ret : UBFreeF4.AllocEndVec s0_fidelity_retP := by
  unfold UBFreeF4.AllocEndVec; decide +kernel


open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.DynamicValues
open Equiv.Examples.P3d (s0_fidelity_retV s0_fidelity_retM)

theorem defs_length : s0_fidelity_retV.m_definitions.length = 1 := by decide +kernel
def mainDef : Equiv.Corr.VDef := s0_fidelity_retV.m_definitions[0]'(by rw [defs_length]; decide)
def mainB0 : block dtyp := (blks (df_instrs mainDef))[0]!
abbrev aI : raw_id := Name (string% "a")
abbrev addOp : exp dtyp := OP_IBinop (ibinop.Add false false) (DTYPE_Base (DTYPE_I 32))
  (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0.D4))) (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D2)))
set_option maxRecDepth 10000 in
theorem main_facts : RM.find (init (df_instrs mainDef)) (ocfg_map (blks (df_instrs mainDef))) = some mainB0 ∧
    df_args mainDef = [] ∧ ∃ md, blk_code mainB0 = [((IId aI, INSTR_Op addOp), md)] :=
  ⟨rfl, rfl, _, rfl⟩
theorem decls_nil : s0_fidelity_retV.m_declarations = [] := by decide +kernel

open ITree Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr LLVM2Lean.IR FVM
open Equiv.Whole.GlueF1 (entryMainV)
open Equiv.Whole.GlueF3 (mainPos0)
open Equiv.Whole.RunHypF3 (VPos VStep FTab)
open Equiv.Whole.GlueF4 (Bad4 NoLibHead)
open Equiv.Whole.UBFreePrefixLockProofF4 (LockAt InstrStep DoneL)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

theorem funcs_size : s0_fidelity_retM.funcs.size = 1 := by decide +kernel
def mainFn : Func := s0_fidelity_retM.funcs[0]'(by rw [funcs_size]; decide)
theorem mainDef_get : s0_fidelity_retV.m_definitions[0]? = some mainDef := List.getElem?_eq_getElem _
theorem mainFn_get : s0_fidelity_retM.funcs[0]? = some mainFn := Array.getElem?_eq_getElem _

/-- `ret.ll`'s `add i32 40, 2` is `42`, in any local environment. -/
theorem addOp_val (l : Vellvm.Semantics.Handlers.Local.local_env) :
    opVal l addOp = some (Vellvm.Semantics.EOU.raise_ret (DVALUE_Base (DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 42)))) :=
  rfl

/-- **An `InstrStep` from `ret.ll`'s `@main` entry**, with no `Bad4` at its head: one `VStep.instr`
over `%a = add i32 40, 2` (no library head: `ret.ll` declares nothing). -/
theorem instrStep_main0 (F : FTab) (s0 : FusedS) (σ2 : state) (va : ptr) :
    ∃ x1, InstrStep s0_fidelity_retV F (mainPos0 mainDef mainB0 s0 σ2 va) x1 ∧
      ¬ Bad4 s0_fidelity_retV F (mainPos0 mainDef mainB0 s0 σ2 va) := by
  obtain ⟨-, -, md, hc⟩ := main_facts
  let x0 := mainPos0 mainDef mainB0 s0 σ2 va
  have hcode : x0.top.code = [((IId aI, INSTR_Op addOp), md)] := hc
  have hrun : Equiv.Whole.RunHypF3.RunsTo F (denote_instr ((IId aI, INSTR_Op addOp), md) x0.top.va) x0.st ()
      (withLocals x0.st (Maps.add aI _ (locals x0.st))) :=
    Equiv.Whole.RunHypF3Flags23.op_run F aI addOp md x0.top.va x0.st _ (addOp_val _)
  have hst := VStep.instr (q := s0_fidelity_retV) (F := F) x0.top ((IId aI, INSTR_Op addOp), md) [] []
    x0.st _ x0.log x0.log hcode rfl hrun rfl
  have hcode0 : (mainPos0 mainDef mainB0 s0 σ2 va).top.code = [((IId aI, INSTR_Op addOp), md)] := hc
  refine ⟨_, ⟨hst, ?_, _, _, hcode, rfl⟩, ?_⟩
  · exact NoLibHead.of_noIntr decls_nil (fun i c h => by rw [hcode] at h; cases h; rfl)
  · have hq : ∀ i c, x0.top.code = i :: c → Equiv.Whole.RunHypF3Reach.quietI i = true := by
      intro i c h; rw [hcode] at h; cases h; rfl
    rintro (hB | ⟨_, _, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩)
    · exact Equiv.Whole.RunHypF3Reach.not_bad_of_quiet hq hB
    · unfold Equiv.Whole.GlueF4.headStore at h; rw [hcode0] at h; cases h
    · unfold Equiv.Whole.GlueF4.headMalloc at h; rw [hcode0] at h; cases h
    · rw [hcode0] at h; cases h
    · unfold Equiv.Whole.GlueF4.headMemIntr at h; rw [hcode0] at h; cases h
    · unfold Equiv.Whole.GlueF4.headFree at h; rw [hcode0] at h; cases h


open Equiv.Whole.PrefixLockL4 (Lk)
open Equiv.Whole.PrefixLockInstrLeg (walkStep4X1Os_stmt lk_instr)

/-- **`Lk` at `ret.ll`'s real `@main` entry**, at every oracle (`lockAt_main0_real`; no caller, so
`ResumeOK` is `True`). -/
theorem ret_lk_main0 (o : Orc) :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS) (σ2 : state) (va : ptr),
      Lk s0_fidelity_retV retW s0_fidelity_retM F s0.2.2 o 0 (pure []) (mainPos0 mainDef mainB0 s0 σ2 va) := by
  obtain ⟨hb0, hargs, -⟩ := main_facts
  have h := Equiv.Whole.PrefixLockLkExamples.lockAt_main0_real s0_fidelity_retP s0_fidelity_retM inF4_ret
    Equiv.Whole.ExamplesRunF3Corpus.scalarParams_s0_fidelity_ret corrP_s0_fidelity_ret retW
    (lower_s0_fidelity_ret ▸ corrWith_ret) mainDef 0 mainFn
    (by rw [lower_s0_fidelity_ret]; exact mainDef_get)
    (by rw [lower_s0_fidelity_ret]; exact List.mem_of_getElem? mainDef_get)
    (by rw [lower_s0_fidelity_ret]; decide +kernel) (by decide +kernel)
    (by rw [lower_s0_fidelity_ret]; decide +kernel)
    (by decide +kernel) mainFn_get (by decide +kernel) mainB0 hb0 hargs (by decide +kernel)
    (by decide +kernel) o
  rw [lower_s0_fidelity_ret] at h
  obtain ⟨F, fv, pa, s0, σ1, σ2, va, -, -, -, -, μ, cv, cl, hR, evs, K, hK, hrunL⟩ := h
  exact ⟨F, s0, σ2, va, μ, cv, cl, evs, K, hR, hK, hrunL, trivial⟩

/-- **Rule-6 instance of leg I**: at `ret.ll`'s real `@main`
entry, at every oracle without the `int = 1` answer, `Lk` holds, an `InstrStep` leaves it
(`%a = add i32 40, 2`), and `lk_instr` (from `walkStep4X1Os_stmt` and `converse4`) gives `DoneL` or
`Lk` at the successor. `hK` is discharged by `instrStep_main0`'s `¬ Bad4`. -/
theorem ret_lk_instr_main0 (hW : walkStep4X1Os_stmt) (o : Orc) (hLO : ∀ n, o.int n ≠ 1) :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS) (σ2 : state) (va : ptr) (x1 : VPos),
      Lk s0_fidelity_retV retW s0_fidelity_retM F s0.2.2 o 0 (pure []) (mainPos0 mainDef mainB0 s0 σ2 va) ∧
      InstrStep s0_fidelity_retV F (mainPos0 mainDef mainB0 s0 σ2 va) x1 ∧
      (DoneL s0_fidelity_retM 0 (pure []) o ∨ Lk s0_fidelity_retV retW s0_fidelity_retM F s0.2.2 o 0 (pure []) x1) := by
  obtain ⟨F, s0, σ2, va, hz⟩ := ret_lk_main0 o
  obtain ⟨x1, hs, hnb⟩ := instrStep_main0 F s0 σ2 va
  have hd : InF4D s0_fidelity_retV := lower_s0_fidelity_ret ▸ Equiv.Corr.lower_F4 _ inF4_ret
  have hL : InF4L s0_fidelity_retM := Equiv.Corr.inF4L_of_corrP (lower_s0_fidelity_ret ▸ hd) inF4_ret
    Equiv.Whole.ExamplesRunF3Corpus.scalarParams_s0_fidelity_ret corrP_s0_fidelity_ret
  have hAS : Equiv.Whole.UBFreeF4Converse4.AllocSzOk s0_fidelity_retV :=
    lower_s0_fidelity_ret ▸ Equiv.Whole.UBFreeF4Converse4.allocSzOk_lower inF4_ret allocEndVec_ret
  exact ⟨F, s0, σ2, va, x1, hz, hs, lk_instr hW Equiv.Whole.UBFreeF4Converse4.converse4 _ retW _ F _ o 0 _
    corrWith_ret hd hL hAS hLO hz hs (fun hb => absurd hb hnb)⟩

/-- The same instance through `PrefixLockWalk1.walkStep4X1Os`, from its two single-step premises. -/
theorem ret_lk_instr_main0' (hOk : Equiv.Whole.PrefixLockWalk1.WalkOk4X1At)
    (hLibW : Equiv.Whole.PrefixLockWalk1.WalkLib4X1Os) (o : Orc) (hLO : ∀ n, o.int n ≠ 1) :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS) (σ2 : state) (va : ptr) (x1 : VPos),
      Lk s0_fidelity_retV retW s0_fidelity_retM F s0.2.2 o 0 (pure []) (mainPos0 mainDef mainB0 s0 σ2 va) ∧
      InstrStep s0_fidelity_retV F (mainPos0 mainDef mainB0 s0 σ2 va) x1 ∧
      (DoneL s0_fidelity_retM 0 (pure []) o ∨ Lk s0_fidelity_retV retW s0_fidelity_retM F s0.2.2 o 0 (pure []) x1) :=
  ret_lk_instr_main0 (Equiv.Whole.PrefixLockWalk1.walkStep4X1Os hOk hLibW) o hLO

/-! ## Mutation: `AllocSzOk` (from `Kept`'s `AllocEndVec`) is needed -/

section V3

open Equiv Equiv.Corr Vellvm.Numeric Vellvm.Semantics.DynamicValues
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite

attribute [local instance] IPZ IPZTheory

@[local simp] private theorem typ_to_dtyp_I (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] private theorem typ_to_dtyp_Pointer (env) (t) :
    typ_to_dtyp env (TYPE_Pointer t) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] private theorem typ_to_dtyp_Function (env) (r ps va) :
    typ_to_dtyp env (TYPE_Function r ps va) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] private theorem typ_to_dtyp_Vector_I (env) (n sz) :
    typ_to_dtyp env (TYPE_Vector n (TYPE_I sz)) = DTYPE_Array true n (DTYPE_Base (DTYPE_I sz)) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option, vector_dtyp_base_dec]
@[local simp] private theorem typ_to_dtyp_Void (env) : typ_to_dtyp env TYPE_Void = DTYPE_Base DTYPE_Void := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]

set_option linter.unusedSimpArgs false
/-- `allocend_v3i8.ll` lowered (Vellvm's `mcfg`), for the alloca membership. -/
def v3V : VProg := vellvm_prog% "docs/hypotheses/ubfree/allocend_v3i8.v.ast"
set_option maxRecDepth 10000 in
/-- `lower v3P = v3V`, as `lower_s0_fidelity_ret`. -/
theorem lower_v3 : lower Equiv.Whole.UBFreeF4Examples.v3P = v3V := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [Equiv.Whole.UBFreeF4Examples.v3P, v3V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
/-- The alloca test at the head of `blk_code` (a decidable form of the membership). -/
def headAlloca (t0 : dtyp) : List ((instr_id × instr dtyp) × List (metadata dtyp)) → Bool
  | ((_, INSTR_Alloca t _), _) :: _ => decide (t = t0)
  | _ => false
theorem mem_of_headAlloca {t0 : dtyp} {c : List ((instr_id × instr dtyp) × List (metadata dtyp))}
    (h : headAlloca t0 c = true) : ∃ (iid : instr_id) (anns : List (annotation dtyp)) (md : List (metadata dtyp)),
      ((iid, INSTR_Alloca t0 anns), md) ∈ c := by
  match c, h with
  | [], h => simp [headAlloca] at h
  | ((iid, i), md) :: _, h =>
      cases i with
      | INSTR_Alloca t anns =>
          simp only [headAlloca, decide_eq_true_eq] at h; subst h; exact ⟨iid, anns, md, List.mem_cons_self ..⟩
      | _ => simp [headAlloca] at h
/-- `v3V`'s `@main` has `%p = alloca <3 x i8>` in its entry block. -/
theorem v3_alloca_mem : ∃ d ∈ v3V.m_definitions, ∃ blk ∈ (df_instrs d).blks, ∃ (iid : instr_id)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)),
    ((iid, INSTR_Alloca (.DTYPE_Array true 3 (.DTYPE_Base (.DTYPE_I 8))) anns), md) ∈ blk.blk_code := by
  have key : (v3V.m_definitions.any fun d => (df_instrs d).blks.any fun b =>
      headAlloca (.DTYPE_Array true 3 (.DTYPE_Base (.DTYPE_I 8))) b.blk_code) = true := by decide +kernel
  simp only [List.any_eq_true] at key
  obtain ⟨d, hd, b, hb, h⟩ := key
  exact ⟨d, hd, b, hb, mem_of_headAlloca h⟩
/-- **`AllocSzOk` fails on `allocend_v3i8.ll`**: its `%p = alloca <3 x i8>`
with `T := <3 x i8>` (`TyRel`, sized) has LLVM2Lean alloc size 4 against Vellvm store size 3. -/
theorem not_allocSzOk_v3 :
    ¬ Equiv.Whole.UBFreeF4Converse4.AllocSzOk (lower Equiv.Whole.UBFreeF4Examples.v3P) := by
  rw [lower_v3]
  intro h
  obtain ⟨d, hd, blk, hb, iid, anns, md, hi⟩ := v3_alloca_mem
  exact (by decide +kernel : (LLVM2Lean.IR.Ty.vec 3 (.int 8)).allocSize ≠
      (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp
        (.DTYPE_Array true 3 (.DTYPE_Base (.DTYPE_I 8)))).toNat)
    (h d hd blk hb iid _ anns md hi _ (Equiv.Bridge.tyRel?_sound (by decide +kernel)) (by decide +kernel))
/-- **Mutation (rule 6).** `allocend_v3i8.ll` (`alloca <3 x i8>`, D-0026) is an F4 program on which
`AllocSzOk` is false (`not_allocSzOk_v3`), and so is its sufficient condition `AllocEndVec`. Without
`lk_instr`'s `hAS` premise (discharged above by `allocSzOk_lower` from `AllocEndVec`), `lk_instr`
would be applied to a program where `AllocSzOk` is false; there the step's alloc size (4) differs
from Vellvm's logged store size (3). -/
theorem v3_allocSz_mutation :
    Equiv.Fragment.InF4 Equiv.Whole.UBFreeF4Examples.v3P ∧ ¬ UBFreeF4.AllocEndVec Equiv.Whole.UBFreeF4Examples.v3P ∧
      ¬ Equiv.Whole.UBFreeF4Converse4.AllocSzOk (Equiv.Corr.lower Equiv.Whole.UBFreeF4Examples.v3P) :=
  ⟨Equiv.Whole.UBFreeF4Examples.inF4_v3, Equiv.Whole.UBFreeF4Examples.not_allocEndVec_v3, not_allocSzOk_v3⟩

end V3

end Equiv.Whole.PrefixLockWalk1Examples
