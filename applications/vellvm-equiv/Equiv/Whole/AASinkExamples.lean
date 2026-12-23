import Equiv.Whole.AASink

/-!
# Rule 6 for the address-reading sink (`AASink`)

On Vellvm's runs of the heap programs, reached by `Reach6`:

- `heap_gap_reach_addrObs` (mutation, `S = Mis16Aid`): `heap_gap.ll` takes two `malloc(8)`s, which
  Vellvm places 8 bytes apart, then `ptrtoint`s both. One of the two blocks is not 16-aligned, and
  its `ptrtoint` is the sink.
- `heap_gap_reach_noAddrObs` (instance, `S = Mis16Aid`): the `ptrtoint` of the other, 16-aligned
  block is reached and is not the sink.
- `heap_low4_reach_addrObs` (mutation, every `S` holding `%q`'s block): `heap_low4.ll`'s
  `ptrtoint ptr %q` (Vellvm returns 8, LLVM2Lean 0: `D0039.D0039_llvm2lean_low4`). The poison form
  (`lshr exact (ptrtoint q), 4`) is the same read: the sink sits at the `ptrtoint`.

All proofs use the three standard axioms.
-/
namespace Equiv.Whole.AASinkExamples
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps Vellvm.Semantics.Interfaces.Pointer
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus Equiv.Whole.F6Mutations Equiv.Whole.AASink
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
  ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array ExamplesRunCommon.t2d_Struct ExamplesRunCommon.t2d_Vector_I
  ExamplesRunCommon.t2d_FP

abbrev ptrT : dtyp := DTYPE_Base DTYPE_Pointer
abbrev aId : raw_id := Name (string% "a")
abbrev bId : raw_id := Name (string% "b")
/-- `%d = ptrtoint ptr %y to i64`. -/
abbrev p2i (d y : raw_id) (m : List (metadata dtyp)) : VInstrT :=
  ((IId d, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (EXP_Ident (ID_Local y)) (DTYPE_Base (DTYPE_I 64)))), m)

/-- The log entry of a `malloc(8)` block at `base` (`logAfter_malloc8`). -/
abbrev mLog (base : Z) : LogE :=
  ⟨base, Z.to_N (dvalue_base_int_unsigned (match dv8 with | DVALUE_Base b => b | _ => DVALUE_None)), GlueF4.mallocAlign⟩

/-- The position after `%y = malloc(8)` at `x`, with `c` left: the block is logged at its base. -/
abbrev mallocPos (x : VPos) (y : raw_id) (c : code dtyp) : VPos :=
  ⟨{ x.top with code := c }, x.callers, malloc8St x.st y,
    fun a => if a = np8 x.st then some (mLog (nk8 x.st)) else x.log a⟩

/-- **A `malloc(8)` step** of the F6 machine, with its log entry. -/
theorem vstep6_malloc8 (q : mcfg dtyp) (F : FTab) (x : VPos) (y : raw_id) (m : List (metadata dtyp))
    (hm : metadata_range m = none) (c : code dtyp) (hxc : x.top.code = mallocI8 y m :: c) :
    VStep6 q F x (mallocPos x y c) :=
  ⟨.inr ⟨GlueF4.LibCallStep.intr x.top _ _ x.callers x.st _ x.log _ (string% "malloc") hxc rfl
    (malloc8_step F y m hm x.top.va x.st)
    (logAfter_malloc8 F y m x.st _ x.log (nk8 x.st) (np8 x.st) (Equiv.Sim.RMLaw.lookup_add_eq _ _ _)),
    GlueF4.LibHeadOK.of_intr hxc rfl⟩, rfl⟩

theorem lookup_malloc8 (st : FusedS) (y : raw_id) :
    Maps.lookup y (locals (malloc8St st y)) = some (DVALUE_Base (DVALUE_Pointer (nk8 st, some [np8 st]))) :=
  Equiv.Sim.RMLaw.lookup_add_eq _ _ _

theorem lookup_malloc8_ne (st : FusedS) (y z : raw_id) (h : y ≠ z) :
    Maps.lookup z (locals (malloc8St st y)) = Maps.lookup z (locals st) :=
  Equiv.Sim.RMLaw.lookup_add_ne _ _ h

theorem np8_malloc8 (st : FusedS) (y : raw_id) : np8 (malloc8St st y) ≠ np8 st := by
  intro h
  have := Equiv.Ops.next_provenance_toNat_gt (np8 st)
  have e : np8 (malloc8St st y) = Vellvm.Semantics.Interfaces.Provenance.next_provenance (np8 st) := rfl
  rw [e] at h; rw [h] at this; omega

/-- **A `ptrtoint` of a local pointer into an allocation of `S` is the sink.** -/
theorem p2i_addrObs {S : N → Prop} (F : FTab) (x : VPos) (d y : raw_id) (m : List (metadata dtyp)) (c : code dtyp)
    (hc : x.top.code = p2i d y m :: c) (a : Z) (aid : N)
    (hy : Maps.lookup y (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))))
    (hS : S aid) : BadAddrObs S F x :=
  .inl ⟨(ptrT, EXP_Ident (ID_Local y)), _, a, aid, by simp [headAddrObs, hc],
    fun r _ k => VRun_atom r _ _ k _ _ hy, by simp [ptrOf, Equiv.Bridge.VPtr.aid?], hS,
    not_headICmpSelf_of_code hc (by intros; simp)⟩

set_option maxRecDepth 10000 in
theorem hg_code : ∃ m1 m2 m3 m4 c, hgB0.blk_code = mallocI8 pId m1 :: mallocI8 qId m2 ::
    p2i aId pId m3 :: p2i bId qId m4 :: c ∧ metadata_range m1 = none ∧ metadata_range m2 = none := by
  refine ⟨_, _, _, _, _, rfl, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem qId_ne_pId : qId ≠ pId := by decide +kernel
theorem aId_ne_qId : aId ≠ qId := by decide +kernel

set_option maxRecDepth 100000 in
/-- **Mutation** (the sink at `Mis16Aid`, D-0039): on Vellvm's run of `heap_gap.ll`, one of the
two `ptrtoint`s reads the address of a `malloc(8)` block whose base is not 16-aligned. Vellvm places
the two blocks 8 bytes apart (`nk8_after`): if `%p`'s base is not 16-aligned, `ptrtoint %p` fires;
otherwise `%q`'s is not, and `ptrtoint %q` fires one step later. -/
theorem heap_gap_reach_addrObs : ∃ F x, Reach6 heap_gapP F x ∧ BadAddrObs (Mis16Aid x) F x := by
  obtain ⟨hdf, hgl, hfind, hargs, -⟩ := hg_facts
  obtain ⟨m1, m2, m3, m4, c, hcode, hm1, hm2⟩ := hg_code
  obtain ⟨F, x, hR, hx, -, -, -⟩ := reach6_main0_entry heap_gapP heap_gapM hgDf hgB0
    modF4_hg (by rw [lower_heap_gap]; decide +kernel) (by rw [lower_heap_gap]; decide +kernel)
    (by rw [lower_heap_gap, hgl]; decide) (by rw [lower_heap_gap, hgl]; decide)
    (by rw [lower_heap_gap, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold hgDf heap_gapV; rfl) hargs hfind
  have hxc : x.top.code = mallocI8 pId m1 :: mallocI8 qId m2 :: p2i aId pId m3 :: p2i bId qId m4 :: c := by
    rw [hx, hcode]
  have st1 := vstep6_malloc8 (lower heap_gapP) F x pId m1 hm1 _ hxc
  let x1 := mallocPos x pId (mallocI8 qId m2 :: p2i aId pId m3 :: p2i bId qId m4 :: c)
  have st2 := vstep6_malloc8 (lower heap_gapP) F x1 qId m2 hm2 _ rfl
  let x2 := mallocPos x1 qId (p2i aId pId m3 :: p2i bId qId m4 :: c)
  have hR2 : Reach6 heap_gapP F x2 := Reach6.steps hR (.step st1 (.step st2 (.refl _)))
  have hp2 : Maps.lookup pId (locals x2.st) = some (DVALUE_Base (DVALUE_Pointer (nk8 x.st, some [np8 x.st]))) := by
    show Maps.lookup pId (locals (malloc8St (malloc8St x.st pId) qId)) = _
    rw [lookup_malloc8_ne _ _ _ qId_ne_pId, lookup_malloc8]
  by_cases h16 : (16 : Int) ∣ (nk8 x.st).toInt
  · -- `%q`'s base is `nk8 + 8`: step over `ptrtoint %p`, fire at `ptrtoint %q`.
    obtain ⟨i, hr⟩ := ptrtoint_local_step F aId pId m3 x2.top.va x2.st _ hp2
    have st3 := vstep6_instr (q := lower heap_gapP) x2.top _ (p2i bId qId m4 :: c) x2.callers x2.st _ x2.log x2.log
      rfl rfl hr rfl ⟨rfl, rfl⟩ rfl
    refine ⟨F, _, Reach6.steps hR2 (.step st3 (.refl _)), p2i_addrObs F _ bId qId m4 c rfl
      (nk8 (malloc8St x.st pId)) (np8 (malloc8St x.st pId)) ?_ ⟨mLog (nk8 (malloc8St x.st pId)), ?_, ?_⟩⟩
    · show Maps.lookup qId (Maps.add aId _ (locals x2.st)) = _
      rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ aId_ne_qId]
      exact lookup_malloc8 _ _
    · show (if _ = _ then _ else _) = _
      rw [if_pos rfl]
    · show ¬ (16 : Int) ∣ (nk8 (malloc8St x.st pId)).toInt
      rw [nk8_after]; omega
  · refine ⟨F, x2, hR2, p2i_addrObs F x2 aId pId m3 _ rfl _ _ hp2 ⟨mLog (nk8 x.st), ?_, h16⟩⟩
    show (if np8 x.st = np8 (malloc8St x.st pId) then _ else if np8 x.st = np8 x.st then _ else _) = _
    rw [if_neg (Ne.symm (np8_malloc8 _ _)), if_pos rfl]


/-- **A `ptrtoint` of a local pointer into a 16-aligned logged block is not the sink at
`Mis16Aid`**: the head is neither a load, a `puts` call nor a `free`, and the one operand it observes
is the pointer, whose allocation is logged at a 16-aligned base. -/
theorem p2i_not_addrObs (F : FTab) (x : VPos) (d y : raw_id) (m : List (metadata dtyp)) (c : code dtyp)
    (hc : x.top.code = p2i d y m :: c) (a : Z) (aid : N)
    (hy : Maps.lookup y (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))))
    (le : LogE) (hl : x.log aid = some le) (h16 : (16 : Int) ∣ le.base.toInt) :
    ¬ BadAddrObs (Mis16Aid x) F x := by
  have hev : EvalTo F (some ptrT) (EXP_Ident (ID_Local y)) x.st (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) :=
    fun r _ k => VRun_atom r _ _ k _ _ hy
  rintro (⟨o, v, c', aid', ho, hv, hp, ⟨le', hl', hn⟩, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hh, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hh, -⟩ | ⟨_, _, _, _, hh, -⟩)
  · simp only [headAddrObs, hc, List.mem_singleton] at ho
    subst ho
    have := Equiv.Whole.RunHypF3Reach.EvalTo.det hev hv
    subst this
    simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    rw [hl] at hl'; cases hl'
    exact hn h16
  · simp [headAccess, hc] at hh
  · rw [hc] at hh; cases hh
  · simp [GlueF4.headFree, hc] at hh

set_option maxRecDepth 100000 in
/-- **Instance** (control): on Vellvm's run of `heap_gap.ll`, the `ptrtoint` of the `malloc(8)`
block whose base is 16-aligned is reached and is not the sink at `Mis16Aid`. -/
theorem heap_gap_reach_noAddrObs : ∃ F x, Reach6 heap_gapP F x ∧
    (∃ d y m c, x.top.code = p2i d y m :: c) ∧ ¬ BadAddrObs (Mis16Aid x) F x := by
  obtain ⟨hdf, hgl, hfind, hargs, -⟩ := hg_facts
  obtain ⟨m1, m2, m3, m4, c, hcode, hm1, hm2⟩ := hg_code
  obtain ⟨F, x, hR, hx, -, -, -⟩ := reach6_main0_entry heap_gapP heap_gapM hgDf hgB0
    modF4_hg (by rw [lower_heap_gap]; decide +kernel) (by rw [lower_heap_gap]; decide +kernel)
    (by rw [lower_heap_gap, hgl]; decide) (by rw [lower_heap_gap, hgl]; decide)
    (by rw [lower_heap_gap, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold hgDf heap_gapV; rfl) hargs hfind
  have hxc : x.top.code = mallocI8 pId m1 :: mallocI8 qId m2 :: p2i aId pId m3 :: p2i bId qId m4 :: c := by
    rw [hx, hcode]
  have st1 := vstep6_malloc8 (lower heap_gapP) F x pId m1 hm1 _ hxc
  let x1 := mallocPos x pId (mallocI8 qId m2 :: p2i aId pId m3 :: p2i bId qId m4 :: c)
  have st2 := vstep6_malloc8 (lower heap_gapP) F x1 qId m2 hm2 _ rfl
  let x2 := mallocPos x1 qId (p2i aId pId m3 :: p2i bId qId m4 :: c)
  have hR2 : Reach6 heap_gapP F x2 := Reach6.steps hR (.step st1 (.step st2 (.refl _)))
  have hp2 : Maps.lookup pId (locals x2.st) = some (DVALUE_Base (DVALUE_Pointer (nk8 x.st, some [np8 x.st]))) := by
    show Maps.lookup pId (locals (malloc8St (malloc8St x.st pId) qId)) = _
    rw [lookup_malloc8_ne _ _ _ qId_ne_pId, lookup_malloc8]
  have hlp : x2.log (np8 x.st) = some (mLog (nk8 x.st)) := by
    show (if np8 x.st = np8 (malloc8St x.st pId) then _ else if np8 x.st = np8 x.st then _ else _) = _
    rw [if_neg (Ne.symm (np8_malloc8 _ _)), if_pos rfl]
  by_cases h16 : (16 : Int) ∣ (nk8 x.st).toInt
  · exact ⟨F, x2, hR2, ⟨_, _, _, _, rfl⟩, p2i_not_addrObs F x2 aId pId m3 _ rfl _ _ hp2 _ hlp h16⟩
  · obtain ⟨i, hr⟩ := ptrtoint_local_step F aId pId m3 x2.top.va x2.st _ hp2
    have st3 := vstep6_instr (q := lower heap_gapP) x2.top _ (p2i bId qId m4 :: c) x2.callers x2.st _ x2.log x2.log
      rfl rfl hr rfl ⟨rfl, rfl⟩ rfl
    have hd : (8:Int) ∣ (nk8 x.st).toInt := Equiv.Whole.RunHypF3frExamples.nk_dvd8 _
    refine ⟨F, _, Reach6.steps hR2 (.step st3 (.refl _)), ⟨_, _, _, _, rfl⟩,
      p2i_not_addrObs F _ bId qId m4 c rfl (nk8 (malloc8St x.st pId)) (np8 (malloc8St x.st pId)) ?_
        (mLog (nk8 (malloc8St x.st pId))) ?_ ?_⟩
    · show Maps.lookup qId (Maps.add aId _ (locals x2.st)) = _
      rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ aId_ne_qId]
      exact lookup_malloc8 _ _
    · show (if _ = _ then _ else _) = _
      rw [if_pos rfl]
    · show (16 : Int) ∣ (nk8 (malloc8St x.st pId)).toInt
      rw [nk8_after]; omega

end Equiv.Whole.AASinkExamples

namespace Equiv.Whole.AASinkExamples
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs Vellvm.Numeric
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Mutations Equiv.Whole.AASink
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
  ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array ExamplesRunCommon.t2d_Struct ExamplesRunCommon.t2d_Vector_I
  ExamplesRunCommon.t2d_FP

/-! ## `fixtures/f6/heap_low4.ll` -/

def heap_low4P : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f6/heap_low4.v.ast"
def heap_low4V : VProg := vellvm_prog% "fixtures/f6/heap_low4.v.ast"
def heap_low4M : LLVM2Lean.IR.Module := ll_file% "fixtures/f6/heap_low4.ll"
theorem inF6_heap_low4 : Equiv.Fragment.InF6 heap_low4P := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_heap_low4 : lower heap_low4P = heap_low4V := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc")) (callee_attrs heap_low4P) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs heap_low4P) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs heap_low4P = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, heap_low4P, heap_low4V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_heap_low4 : CorrP heap_low4P heap_low4M :=
  ⟨lower_heap_low4 ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

set_option maxRecDepth 100000 in
theorem modF4_hl4 : Equiv.Ops.MemInvInitF4.ModF4 (lower heap_low4P) heap_low4M where
  globals := by rw [lower_heap_low4]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_heap_low4]; decide +kernel
  nodup := by rw [lower_heap_low4]; decide +kernel
  noKernel := by decide +kernel

def hl4Df : definition dtyp (cfg dtyp) := heap_low4V.m_definitions[0]!
def hl4B0 : block dtyp := (blks (df_instrs hl4Df))[0]!

set_option maxRecDepth 10000 in
theorem hl4_facts : heap_low4V.m_definitions = [hl4Df] ∧ heap_low4V.m_globals = [] ∧
    RM.find (init (df_instrs hl4Df)) (ocfg_map (blks (df_instrs hl4Df))) = some hl4B0 ∧
    df_args hl4Df = [] ∧
    ∃ m1 m2 m3 c, hl4B0.blk_code = mallocI8 pId m1 :: mallocI8 qId m2 :: p2i aId qId m3 :: c ∧
      metadata_range m1 = none ∧ metadata_range m2 = none := by
  refine ⟨by unfold hl4Df heap_low4V; rfl, rfl, rfl, by unfold hl4Df heap_low4V; rfl, _, _, _, _, rfl, ?_, ?_⟩ <;>
    with_unfolding_all rfl

set_option maxRecDepth 100000 in
/-- **Mutation** (the sink, any `S` that contains `%q`'s block; d0039's E3 program):
on Vellvm's run of `heap_low4.ll`, `ptrtoint ptr %q` is reached and reads the address of the
second `malloc(8)` block, logged at its Vellvm base. The sink fires at every `S` that holds that
block. The theorem leaves the base existential: that `%q`'s base is 8 mod 16 on the concrete run
(where Vellvm returns `8` and LLVM2Lean `0`, `D0039.D0039_llvm2lean_low4`) is the diff harness's
observation, not part of this statement, so membership in `Mis16Aid` or in the relocated set is
the caller's `S aid`. `heap_gap_reach_addrObs` is the `Mis16Aid` mutation proved outright. -/
theorem heap_low4_reach_addrObs : ∃ F x aid, Reach6 heap_low4P F x ∧
    (∃ base, x.log aid = some (mLog base)) ∧ ∀ S : N → Prop, S aid → BadAddrObs S F x := by
  obtain ⟨hdf, hgl, hfind, hargs, m1, m2, m3, c, hcode, hm1, hm2⟩ := hl4_facts
  obtain ⟨F, x, hR, hx, -, -, -⟩ := reach6_main0_entry heap_low4P heap_low4M hl4Df hl4B0
    modF4_hl4 (by rw [lower_heap_low4]; decide +kernel) (by rw [lower_heap_low4]; decide +kernel)
    (by rw [lower_heap_low4, hgl]; decide) (by rw [lower_heap_low4, hgl]; decide)
    (by rw [lower_heap_low4, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold hl4Df heap_low4V; rfl) hargs hfind
  have hxc : x.top.code = mallocI8 pId m1 :: mallocI8 qId m2 :: p2i aId qId m3 :: c := by rw [hx, hcode]
  have st1 := vstep6_malloc8 (lower heap_low4P) F x pId m1 hm1 _ hxc
  let x1 := mallocPos x pId (mallocI8 qId m2 :: p2i aId qId m3 :: c)
  have st2 := vstep6_malloc8 (lower heap_low4P) F x1 qId m2 hm2 _ rfl
  let x2 := mallocPos x1 qId (p2i aId qId m3 :: c)
  refine ⟨F, x2, np8 x1.st, Reach6.steps hR (.step st1 (.step st2 (.refl _))), ⟨nk8 x1.st, ?_⟩, fun S hS =>
    p2i_addrObs F x2 aId qId m3 c rfl _ _ (lookup_malloc8 _ _) hS⟩
  show (if _ = _ then _ else _) = _
  rw [if_pos rfl]

end Equiv.Whole.AASinkExamples
