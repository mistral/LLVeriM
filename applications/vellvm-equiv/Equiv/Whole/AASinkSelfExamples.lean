import Equiv.Whole.AASinkExamples

/-!
# Rule 6 for the `icmp x, x` exemption of `BadAddrObsHead`

An `icmp` of an operand with itself is exempt from the sink's head arm
(`AASink.HeadICmpSelf`). On Vellvm's runs, reached by `Reach6`:

- `icmp_self_reach_not_addrObs` (instance): `icmp_self.ll` (reloc suite, sinkctl;
  `i32 3` on Vellvm and on LLVM2Lean at both oracles) reaches `%c1 = icmp eq ptr %q, %q`, whose
  operand `%q` has the provenance of the second `malloc(8)` block, logged at its Vellvm base. The
  operand is in `headAddrObs`, yet the position is not the sink at any `S`.
- `icmp_self_gep0_reach_addrObs` (mutation): `aa-sink-self/icmp_self_gep0.ll` replaces the second
  operand by `%e = getelementptr i8, ptr %q, i64 0`, the same Vellvm value under another name.
  The `icmp eq ptr %q, %e` is reached and is the sink at every `S` holding `%q`'s block: the
  exemption is syntactic (the same expression), not semantic.

All proofs use the three standard axioms.
-/

namespace Equiv.Whole.AASinkSelfExamples
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs Vellvm.Numeric
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps Vellvm.Semantics.EOU
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Mutations Equiv.Whole.AASink
open Equiv.Whole.AASinkExamples (ptrT mLog mallocPos vstep6_malloc8 lookup_malloc8)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
  ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array ExamplesRunCommon.t2d_Struct ExamplesRunCommon.t2d_Vector_I
  ExamplesRunCommon.t2d_FP
set_option autoImplicit false

abbrev eId : raw_id := Name (string% "e")
abbrev c1Id : raw_id := Name (string% "c1")
abbrev cId : raw_id := Name (string% "c")
/-- `%c1 = icmp eq ptr %q, %q`. -/
abbrev icmpQQ (m : List (metadata dtyp)) : VInstrT :=
  ((IId c1Id, INSTR_Op (OP_ICmp false icmp.Eq ptrT (EXP_Ident (ID_Local qId)) (EXP_Ident (ID_Local qId)))), m)
/-- `0`. -/
abbrev n0 : int_syntax := Number.IntDecimal (Decimal.Pos (Decimal.D0 Decimal.Nil))
/-- `%e = getelementptr i8, ptr %q, i64 0`. -/
abbrev gepQ0 (m : List (metadata dtyp)) : VInstrT :=
  ((IId eId, INSTR_Op (OP_GetElementPtr gep_no_flags (DTYPE_Base (DTYPE_I 8)) (ptrT, EXP_Ident (ID_Local qId))
    [(DTYPE_Base (DTYPE_I 64), EXP_Integer n0)])), m)
/-- `%c = icmp eq ptr %q, %e`. -/
abbrev icmpQE (m : List (metadata dtyp)) : VInstrT :=
  ((IId cId, INSTR_Op (OP_ICmp false icmp.Eq ptrT (EXP_Ident (ID_Local qId)) (EXP_Ident (ID_Local eId)))), m)

/-! ## `fixtures/d0039-reloc-suite/icmp_self.ll` -/

def icmp_selfP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/d0039-reloc-suite/icmp_self.v.ast"
def icmp_selfV : VProg := vellvm_prog% "fixtures/d0039-reloc-suite/icmp_self.v.ast"
def icmp_selfM : LLVM2Lean.IR.Module := ll_file% "fixtures/d0039-reloc-suite/icmp_self.ll"
theorem inF6_icmp_self : Equiv.Fragment.InF6 icmp_selfP := by decide +kernel

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 10000 in
theorem lower_icmp_self : lower icmp_selfP = icmp_selfV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc")) (callee_attrs icmp_selfP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs icmp_selfP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs icmp_selfP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, icmp_selfP, icmp_selfV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_icmp_self : CorrP icmp_selfP icmp_selfM :=
  ⟨lower_icmp_self ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

set_option maxRecDepth 100000 in
theorem modF4_icmp_self : Equiv.Ops.MemInvInitF4.ModF4 (lower icmp_selfP) icmp_selfM where
  globals := by rw [lower_icmp_self]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_icmp_self]; decide +kernel
  nodup := by rw [lower_icmp_self]; decide +kernel
  noKernel := by decide +kernel

def icmp_selfDf : definition dtyp (cfg dtyp) := icmp_selfV.m_definitions[0]!
def icmp_selfB0 : block dtyp := (blks (df_instrs icmp_selfDf))[0]!

set_option maxRecDepth 10000 in
theorem icmp_self_facts : icmp_selfV.m_definitions = [icmp_selfDf] ∧ icmp_selfV.m_globals = [] ∧
    RM.find (init (df_instrs icmp_selfDf)) (ocfg_map (blks (df_instrs icmp_selfDf))) = some icmp_selfB0 ∧
    df_args icmp_selfDf = [] ∧
    ∃ m1 m2 mC c, icmp_selfB0.blk_code = mallocI8 pId m1 :: mallocI8 qId m2 :: icmpQQ mC :: c ∧
      metadata_range m1 = none ∧ metadata_range m2 = none := by
  refine ⟨by unfold icmp_selfDf icmp_selfV; rfl, rfl, rfl, by unfold icmp_selfDf icmp_selfV; rfl,
    _, _, _, _, rfl, ?_, ?_⟩ <;> with_unfolding_all rfl

set_option maxRecDepth 100000 in
/-- **Instance** (the `icmp x, x` exemption; `icmp_self.ll`): on Vellvm's run,
`%c1 = icmp eq ptr %q, %q` is reached. Its operand `%q` is in `headAddrObs` and evaluates to a
pointer with the provenance of the second `malloc(8)` block, logged at its Vellvm base, so without
the exemption the head arm would fire at every `S` holding that block. With it, the position is not
the sink at any `S`. -/
theorem icmp_self_reach_not_addrObs : ∃ F x aid, Reach6 icmp_selfP F x ∧
    (∃ base, x.log aid = some (mLog base)) ∧
    (∃ (o : dtyp × exp dtyp) (v : dvalue) (c : Z), o ∈ headAddrObs x ∧
      EvalTo F (some o.1) o.2 x.st v ∧ ptrOf v = some (c, aid)) ∧
    HeadICmpSelf x ∧ ∀ S : N → Prop, ¬ BadAddrObs S F x := by
  obtain ⟨hdf, hgl, hfind, hargs, m1, m2, mC, c, hcode, hm1, hm2⟩ := icmp_self_facts
  obtain ⟨F, x, hR, hx, -, -, -⟩ := reach6_main0_entry icmp_selfP icmp_selfM icmp_selfDf icmp_selfB0
    modF4_icmp_self (by rw [lower_icmp_self]; decide +kernel) (by rw [lower_icmp_self]; decide +kernel)
    (by rw [lower_icmp_self, hgl]; decide) (by rw [lower_icmp_self, hgl]; decide)
    (by rw [lower_icmp_self, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold icmp_selfDf icmp_selfV; rfl) hargs hfind
  have hxc : x.top.code = mallocI8 pId m1 :: mallocI8 qId m2 :: icmpQQ mC :: c := by rw [hx, hcode]
  have st1 := vstep6_malloc8 (lower icmp_selfP) F x pId m1 hm1 _ hxc
  let x1 := mallocPos x pId (mallocI8 qId m2 :: icmpQQ mC :: c)
  have st2 := vstep6_malloc8 (lower icmp_selfP) F x1 qId m2 hm2 _ rfl
  let x2 := mallocPos x1 qId (icmpQQ mC :: c)
  have hs : HeadICmpSelf x2 := ⟨_, _, _, _, _, _, _, rfl⟩
  refine ⟨F, x2, np8 x1.st, Reach6.steps hR (.step st1 (.step st2 (.refl _))), ⟨nk8 x1.st, ?_⟩,
    ⟨(ptrT, EXP_Ident (ID_Local qId)), _, nk8 x1.st, by simp [headAddrObs, x2],
      fun r _ k => VRun_atom r _ _ k _ _ (lookup_malloc8 _ _), by simp [ptrOf, Equiv.Bridge.VPtr.aid?]⟩,
    hs, fun _ => not_badAddrObs_of_icmpSelf hs⟩
  show (if _ = _ then _ else _) = _
  simp only [↓reduceIte]

/-! ## `docs/hypotheses/aa-sink-self/icmp_self_gep0.ll` -/

def icmp_self_gep0P : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/aa-sink-self/icmp_self_gep0.v.ast"
def icmp_self_gep0V : VProg := vellvm_prog% "docs/hypotheses/aa-sink-self/icmp_self_gep0.v.ast"
def icmp_self_gep0M : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/aa-sink-self/icmp_self_gep0.ll"
theorem inF6_icmp_self_gep0 : Equiv.Fragment.InF6 icmp_self_gep0P := by decide +kernel

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 10000 in
theorem lower_icmp_self_gep0 : lower icmp_self_gep0P = icmp_self_gep0V := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc")) (callee_attrs icmp_self_gep0P) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs icmp_self_gep0P) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs icmp_self_gep0P = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, icmp_self_gep0P, icmp_self_gep0V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_icmp_self_gep0 : CorrP icmp_self_gep0P icmp_self_gep0M :=
  ⟨lower_icmp_self_gep0 ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

set_option maxRecDepth 100000 in
theorem modF4_icmp_self_gep0 : Equiv.Ops.MemInvInitF4.ModF4 (lower icmp_self_gep0P) icmp_self_gep0M where
  globals := by rw [lower_icmp_self_gep0]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_icmp_self_gep0]; decide +kernel
  nodup := by rw [lower_icmp_self_gep0]; decide +kernel
  noKernel := by decide +kernel

def icmp_self_gep0Df : definition dtyp (cfg dtyp) := icmp_self_gep0V.m_definitions[0]!
def icmp_self_gep0B0 : block dtyp := (blks (df_instrs icmp_self_gep0Df))[0]!

set_option maxRecDepth 10000 in
theorem icmp_self_gep0_facts : icmp_self_gep0V.m_definitions = [icmp_self_gep0Df] ∧
    icmp_self_gep0V.m_globals = [] ∧
    RM.find (init (df_instrs icmp_self_gep0Df)) (ocfg_map (blks (df_instrs icmp_self_gep0Df))) =
      some icmp_self_gep0B0 ∧
    df_args icmp_self_gep0Df = [] ∧
    ∃ m1 m2 mG mC c, icmp_self_gep0B0.blk_code =
      mallocI8 pId m1 :: mallocI8 qId m2 :: gepQ0 mG :: icmpQE mC :: c ∧
      metadata_range m1 = none ∧ metadata_range m2 = none := by
  refine ⟨by unfold icmp_self_gep0Df icmp_self_gep0V; rfl, rfl, rfl,
    by unfold icmp_self_gep0Df icmp_self_gep0V; rfl, _, _, _, _, _, rfl, ?_, ?_⟩ <;> with_unfolding_all rfl

open Vellvm.Semantics.Operations.Gep (gep_steps) in
def stepsN0 : EOUP (List (Z × Z)) → Bool
  | raise_ret (some [(k, sz)]) => k.toInt * sz.toInt == 0
  | _ => false
def dvN0 : dvalue :=
  match Vellvm.Semantics.Denotation.denote_int_syntax_as_int (DTYPE_Base (DTYPE_I 64)) n0 with
  | raise_ret v => v
  | _ => DVALUE_Base DVALUE_Poison
theorem n0_ret : RunHypF3Reach.isRetM63 (Vellvm.Semantics.Denotation.denote_int_syntax_as_int (DTYPE_Base (DTYPE_I 64)) n0) = true := by
  decide +kernel
theorem n0_steps : stepsN0 (Vellvm.Semantics.Operations.Gep.gep_steps (DTYPE_Base (DTYPE_I 8)) [dvN0]) = true := by
  decide +kernel
theorem atom_n0 (l : _) : atomVal l (some (DTYPE_Base (DTYPE_I 64))) (EXP_Integer n0) = some dvN0 := by
  have h := n0_ret
  show (match Vellvm.Semantics.Denotation.denote_int_syntax_as_int (DTYPE_Base (DTYPE_I 64)) n0 with
      | raise_ret v => some v
      | _ => none) = some dvN0
  unfold dvN0
  revert h
  generalize Vellvm.Semantics.Denotation.denote_int_syntax_as_int (DTYPE_Base (DTYPE_I 64)) n0 = r
  cases r <;> simp [RunHypF3Reach.isRetM63]
theorem gep_n0 (a : Z) (pr : _) : ∃ a',
    Vellvm.Semantics.Operations.Gep.eval_gep gep_no_flags (DTYPE_Base (DTYPE_I 8)) (DVALUE_Base (DVALUE_Pointer (a, pr)))
      [dvN0] = raise_ret (DVALUE_Base (DVALUE_Pointer (a', pr))) ∧ a'.toInt = a.toInt := by
  rw [Equiv.Ops.eval_gep_noflags]
  have h := n0_steps
  revert h
  generalize Vellvm.Semantics.Operations.Gep.gep_steps (DTYPE_Base (DTYPE_I 8)) [dvN0] = r
  intro h
  match r, h with
  | raise_ret (some [(k, sz)]), h =>
    simp only [stepsN0, beq_iff_eq] at h
    refine ⟨_, rfl, ?_⟩
    show (a + _).toInt = _
    rw [Z.toInt_add', Equiv.Ops.gep_offset_toInt]
    simp [Equiv.Ops.vsum, h]

/-- **`%e = getelementptr i8, ptr %q, i64 0`**: `%q`'s address and provenance. -/
theorem gepQ0_step (F : FTab) (md : List (metadata dtyp)) (va : Option _) (s : FusedS)
    (a : Z) (pr : _) (hx : Maps.lookup qId (locals s) = some (DVALUE_Base (DVALUE_Pointer (a, pr)))) :
    ∃ a', a'.toInt = a.toInt ∧
      RunsTo F (denote_instr (gepQ0 md) va) s ()
        (withLocals s (Maps.add eId (DVALUE_Base (DVALUE_Pointer (a', pr))) (locals s))) := by
  obtain ⟨a', hg, ha'⟩ := gep_n0 a pr
  refine ⟨a', ha', ?_⟩
  intro T O r _ k
  rw [denote_instr_op, bind_bind, RunHypF3Reach.denote_exp'_gep, bind_bind]
  refine (VRun_atom r (some ptrT) (EXP_Ident (ID_Local qId)) _ s _ hx).trans ?_
  simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l]
  refine (VRun_atom r _ _ _ s _ (atom_n0 _)).trans ?_
  rw [hg, VRun_EOU_ret, lwrite_eq, bind_vis]
  refine (r.write _ _ _ s).trans (.of_eq ?_)
  simp only [bind_ret_l]

theorem eId_ne_qId : eId ≠ qId := by decide +kernel
theorem qe_ne : (EXP_Ident (ID_Local qId) : exp dtyp) ≠ EXP_Ident (ID_Local eId) := by
  intro h; cases h

set_option maxRecDepth 100000 in
/-- **Mutation** (the exemption is syntactic): on Vellvm's run of `icmp_self_gep0.ll`,
`%c = icmp eq ptr %q, %e` is reached, where `%e = getelementptr i8, ptr %q, i64 0` holds `%q`'s
own address and provenance. The two operands are different expressions, so the head is not
`HeadICmpSelf`, and the sink fires at every `S` holding `%q`'s block (the second `malloc(8)`,
logged at its Vellvm base). -/
theorem icmp_self_gep0_reach_addrObs : ∃ F x aid, Reach6 icmp_self_gep0P F x ∧
    (∃ base, x.log aid = some (mLog base)) ∧ ¬ HeadICmpSelf x ∧
    ∀ S : N → Prop, S aid → BadAddrObs S F x := by
  obtain ⟨hdf, hgl, hfind, hargs, m1, m2, mG, mC, c, hcode, hm1, hm2⟩ := icmp_self_gep0_facts
  obtain ⟨F, x, hR, hx, -, -, -⟩ := reach6_main0_entry icmp_self_gep0P icmp_self_gep0M icmp_self_gep0Df
    icmp_self_gep0B0 modF4_icmp_self_gep0 (by rw [lower_icmp_self_gep0]; decide +kernel)
    (by rw [lower_icmp_self_gep0]; decide +kernel)
    (by rw [lower_icmp_self_gep0, hgl]; decide) (by rw [lower_icmp_self_gep0, hgl]; decide)
    (by rw [lower_icmp_self_gep0, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold icmp_self_gep0Df icmp_self_gep0V; rfl) hargs hfind
  have hxc : x.top.code = mallocI8 pId m1 :: mallocI8 qId m2 :: gepQ0 mG :: icmpQE mC :: c := by
    rw [hx, hcode]
  have st1 := vstep6_malloc8 (lower icmp_self_gep0P) F x pId m1 hm1 _ hxc
  let x1 := mallocPos x pId (mallocI8 qId m2 :: gepQ0 mG :: icmpQE mC :: c)
  have st2 := vstep6_malloc8 (lower icmp_self_gep0P) F x1 qId m2 hm2 _ rfl
  let x2 := mallocPos x1 qId (gepQ0 mG :: icmpQE mC :: c)
  have hq2 : Maps.lookup qId (locals x2.st) = some (DVALUE_Base (DVALUE_Pointer (nk8 x1.st, some [np8 x1.st]))) :=
    lookup_malloc8 _ _
  have hlog : x2.log (np8 x1.st) = some (mLog (nk8 x1.st)) := by
    show (if _ = _ then _ else _) = _
    simp only [↓reduceIte]
  have hR2 : Reach6 icmp_self_gep0P F x2 := Reach6.steps hR (.step st1 (.step st2 (.refl _)))
  have hc2 : x2.top.code = gepQ0 mG :: icmpQE mC :: c := rfl
  clear_value x2
  generalize x1.st = st1 at hq2 hlog
  generalize nk8 st1 = base at hq2 hlog
  generalize np8 st1 = aid at hq2 hlog ⊢
  obtain ⟨top, cs, s, log⟩ := x2
  obtain ⟨a', -, hrG⟩ := gepQ0_step F mG top.va s base (some [aid]) hq2
  let s3 := withLocals s (Maps.add eId (DVALUE_Base (DVALUE_Pointer (a', some [aid]))) (locals s))
  have st3 := vstep6_instr (q := lower icmp_self_gep0P) top _ (icmpQE mC :: c) cs s s3
    log log hc2 rfl hrG rfl ⟨rfl, rfl⟩ rfl
  let x3 : VPos := ⟨{ top with code := icmpQE mC :: c }, cs, s3, log⟩
  have hR3 : Reach6 icmp_self_gep0P F x3 := Reach6.steps hR2 (.step st3 (.refl _))
  have hq3 : Maps.lookup qId (locals s3) = some (DVALUE_Base (DVALUE_Pointer (base, some [aid]))) := by
    show Maps.lookup qId (Maps.add eId _ (locals s)) = _
    rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ eId_ne_qId]; exact hq2
  have hns : ¬ HeadICmpSelf x3 := not_headICmpSelf_icmp (x := x3) rfl qe_ne
  refine ⟨F, x3, aid, hR3, ⟨_, hlog⟩, hns, fun S hS => .inl
    ⟨(ptrT, EXP_Ident (ID_Local qId)), _, base, aid, ?_,
      fun r _ k => VRun_atom r _ _ k _ _ hq3, by simp [ptrOf, Equiv.Bridge.VPtr.aid?], hS, hns⟩⟩
  show (ptrT, EXP_Ident (ID_Local qId)) ∈ headAddrObs x3
  simp [headAddrObs, x3]

end Equiv.Whole.AASinkSelfExamples
