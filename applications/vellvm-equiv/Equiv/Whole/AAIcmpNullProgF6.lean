import Equiv.Whole.AARelocSinkF6

/-!
# `icmp eq p, null` on a wrapped pointer reaches the sink

Whole-program rule-6 evidence that the head sink must keep `icmp` against `null`.
`icmp_null_wrap.ll` runs
`malloc(8)` twice (`%p`, `%q`; `%q` at 8 mod 16 on Vellvm's run). It then takes two flagless
`getelementptr i8`s off `%q`, by `2^63 - 1` and by
`9223301650930728897 = 2^64 - relocK - 56 - (2^63 - 1)`
(with `%q` at Vellvm `56` they put `%g2` at Vellvm address `2^64 - relocK`,
`relocK = 2^46 + 2^34 + 8`), and
compares `%g2` with `null`.
Vellvm returns `0`. Under the relocation `c + relocK`, LLVM2Lean's address is `0`, so it returns `1`
(`icmp_null_wrap`: "fails"). The state-level form is
`AAIcmpNullExamples.icmp_eq_null_reloc`.

- `icmp_null_wrapP`/`V`/`M`, `inF6_icmp_null_wrap`, `lower_icmp_null_wrap`, `corrP_icmp_null_wrap`,
  `start_icmp_null_wrap`, `icmp_null_wrap_facts` and `modF4_icmp_null_wrap` load the program, in
  `AARelocWitnessF6`/`AARelocWitnessF6Adm`'s pattern.
- `not_addrAdmissible_icmp_null_wrap`: `AddrAdmissible` fails (`reach_bad_two_malloc8`), so
  `equiv_F6F` is silent on the program. It is one of the programs `NoRelocObs` must decide.
- **`icmp_null_wrap_reach_addrObs`**: Vellvm's real run (`Reach6`) reaches `%c = icmp eq ptr %g2, null`.
  `%g2` carries the provenance of `%q`'s block, which is logged at its Vellvm base, and its address is
  `base(%q) + 2^63 - 1 + 9223301650930728897`. `headAddrObs` keeps `%g2` (only the `null` operand is
  dropped), so `BadAddrObsHead` fires at every `S` that holds `%q`'s allocation, in particular at
  `S = RelocAid`. A `null` exemption from the sink would remove this position, and with it the only
  sink that rejects the program.

No `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.AAIcmpNullProgF6
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Numeric Vellvm.Semantics.DynamicValues
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

open Equiv.Whole.ExamplesRunCommon (vagg map_In_const EOU_map_ret)
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
  ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array ExamplesRunCommon.t2d_Struct ExamplesRunCommon.t2d_Vector_I
  ExamplesRunCommon.t2d_FP

/-! ## `fixtures/d0039-reloc-suite/icmp_null_wrap.ll` -/

def icmp_null_wrapP : Equiv.Fragment.Prog :=
  vellvm_ast% "fixtures/d0039-reloc-suite/icmp_null_wrap.v.ast"
def icmp_null_wrapV : VProg := vellvm_prog% "fixtures/d0039-reloc-suite/icmp_null_wrap.v.ast"
def icmp_null_wrapM : LLVM2Lean.IR.Module :=
  ll_file% "fixtures/d0039-reloc-suite/icmp_null_wrap.ll"
theorem inF6_icmp_null_wrap : Equiv.Fragment.InF6 icmp_null_wrapP := by decide +kernel

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 10000 in
theorem lower_icmp_null_wrap : lower icmp_null_wrapP = icmp_null_wrapV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc")) (callee_attrs icmp_null_wrapP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs icmp_null_wrapP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs icmp_null_wrapP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, icmp_null_wrapP, icmp_null_wrapV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_icmp_null_wrap : CorrP icmp_null_wrapP icmp_null_wrapM :=
  ⟨lower_icmp_null_wrap ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_icmp_null_wrap : startL icmp_null_wrapM "icmp_null_wrap.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := icmp_null_wrapM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

end Equiv.Whole.AAIcmpNullProgF6

namespace Equiv.Whole.AAIcmpNullProgF6
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps Vellvm.Semantics.EOU
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Mutations Equiv.Whole.AASink
open Equiv.Whole.AASinkExamples (mLog mallocPos vstep6_malloc8 lookup_malloc8 lookup_malloc8_ne np8_malloc8)
open Equiv.Whole.AARelocWitnessF6 Equiv.Whole.AARelocWitnessF6Adm
open Equiv.Whole.AARelocSinkF6 (ptrT cId)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

def icmp_null_wrapDf : definition dtyp (cfg dtyp) := icmp_null_wrapV.m_definitions[0]!
def icmp_null_wrapB0 : block dtyp := (blks (df_instrs icmp_null_wrapDf))[0]!

set_option maxRecDepth 10000 in
theorem icmp_null_wrap_facts : icmp_null_wrapV.m_definitions = [icmp_null_wrapDf] ∧
    RM.find (init (df_instrs icmp_null_wrapDf)) (ocfg_map (blks (df_instrs icmp_null_wrapDf))) = some icmp_null_wrapB0 ∧
    df_args icmp_null_wrapDf = [] ∧
    ∃ m1 m2 c, icmp_null_wrapB0.blk_code = mallocI8 pId m1 :: mallocI8 qId m2 :: c ∧ metadata_range m1 = none := by
  refine ⟨by unfold icmp_null_wrapDf icmp_null_wrapV; rfl, rfl, by unfold icmp_null_wrapDf icmp_null_wrapV; rfl,
    _, _, _, rfl, ?_⟩
  with_unfolding_all rfl

set_option maxRecDepth 100000 in
theorem modF4_icmp_null_wrap : Equiv.Ops.MemInvInitF4.ModF4 (lower icmp_null_wrapP) icmp_null_wrapM where
  globals := by rw [lower_icmp_null_wrap]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_icmp_null_wrap]; decide +kernel
  nodup := by rw [lower_icmp_null_wrap]; decide +kernel
  noKernel := by decide +kernel

set_option maxRecDepth 100000 in
/-- **`icmp_null_wrap` fails `AddrAdmissible`**: one of its two leading `malloc(8)` blocks is not
16-aligned on Vellvm's run (`reach_bad_two_malloc8`). -/
theorem not_addrAdmissible_icmp_null_wrap : ¬ AddrAdmissible icmp_null_wrapP := fun h =>
  have ⟨hdf, hfind, hargs, m1, m2, c, hcode, hm1⟩ := icmp_null_wrap_facts
  let ⟨F, x, hR, hB⟩ := reach_bad_two_malloc8 icmp_null_wrapP icmp_null_wrapM icmp_null_wrapDf icmp_null_wrapB0
    modF4_icmp_null_wrap
    (by rw [lower_icmp_null_wrap]; decide +kernel) (by rw [lower_icmp_null_wrap]; decide +kernel)
    (by rw [lower_icmp_null_wrap]; decide +kernel) (by rw [lower_icmp_null_wrap]; decide +kernel)
    (by rw [lower_icmp_null_wrap, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold icmp_null_wrapDf icmp_null_wrapV; rfl) hargs hfind m1 m2 c hcode hm1
  h.2 F x hR hB

/-! ## The two flagless `getelementptr i8`s and the `icmp` -/

abbrev g1Id : raw_id := Name (string% "g1")
abbrev g2Id : raw_id := Name (string% "g2")
/-- `9223372036854775807` (`2^63 - 1`). -/
abbrev nA : int_syntax := Number.IntDecimal (Decimal.Pos (Decimal.D9 (Decimal.D2 (Decimal.D2 (Decimal.D3 (Decimal.D3
  (Decimal.D7 (Decimal.D2 (Decimal.D0 (Decimal.D3 (Decimal.D6 (Decimal.D8 (Decimal.D5 (Decimal.D4 (Decimal.D7
  (Decimal.D7 (Decimal.D5 (Decimal.D8 (Decimal.D0 (Decimal.D7 Decimal.Nil))))))))))))))))))))
/-- `9223301650930728897`. -/
abbrev nB : int_syntax := Number.IntDecimal (Decimal.Pos (Decimal.D9 (Decimal.D2 (Decimal.D2 (Decimal.D3 (Decimal.D3
  (Decimal.D0 (Decimal.D1 (Decimal.D6 (Decimal.D5 (Decimal.D0 (Decimal.D9 (Decimal.D3 (Decimal.D0 (Decimal.D7
  (Decimal.D2 (Decimal.D8 (Decimal.D8 (Decimal.D9 (Decimal.D7 Decimal.Nil))))))))))))))))))))
abbrev offA : Int := 9223372036854775807
abbrev offB : Int := 9223301650930728897

/-- `%y = getelementptr i8, ptr %x, i64 n` (no flags). -/
abbrev gepI (y x : raw_id) (n : int_syntax) (m : List (metadata dtyp)) : VInstrT :=
  ((IId y, INSTR_Op (OP_GetElementPtr gep_no_flags (DTYPE_Base (DTYPE_I 8)) (ptrT, EXP_Ident (ID_Local x))
    [(DTYPE_Base (DTYPE_I 64), EXP_Integer n)])), m)
/-- `%c = icmp eq ptr %g2, null`. -/
abbrev icmpG2N (m : List (metadata dtyp)) : VInstrT :=
  ((IId cId, INSTR_Op (OP_ICmp false icmp.Eq ptrT (EXP_Ident (ID_Local g2Id)) EXP_Null)), m)

def dvOf (n : int_syntax) : dvalue :=
  match Vellvm.Semantics.Denotation.denote_int_syntax_as_int (DTYPE_Base (DTYPE_I 64)) n with
  | raise_ret v => v
  | _ => DVALUE_Base DVALUE_Poison
def stepsIs (N : Int) : EOUP (List (Z × Z)) → Bool
  | raise_ret (some [(k, sz)]) => k.toInt * sz.toInt == N
  | _ => false

theorem atom_lit (n : int_syntax) (h : RunHypF3Reach.isRetM63
      (Vellvm.Semantics.Denotation.denote_int_syntax_as_int (DTYPE_Base (DTYPE_I 64)) n) = true) (l : _) :
    atomVal l (some (DTYPE_Base (DTYPE_I 64))) (EXP_Integer n) = some (dvOf n) := by
  show (match Vellvm.Semantics.Denotation.denote_int_syntax_as_int (DTYPE_Base (DTYPE_I 64)) n with
      | raise_ret v => some v
      | _ => none) = some (dvOf n)
  unfold dvOf
  revert h
  generalize Vellvm.Semantics.Denotation.denote_int_syntax_as_int (DTYPE_Base (DTYPE_I 64)) n = r
  cases r <;> simp [RunHypF3Reach.isRetM63]

theorem gep_lit (n : int_syntax) (N : Int)
    (hs : stepsIs N (Vellvm.Semantics.Operations.Gep.gep_steps (DTYPE_Base (DTYPE_I 8)) [dvOf n]) = true)
    (a : Z) (pr : _) : ∃ a',
    Vellvm.Semantics.Operations.Gep.eval_gep gep_no_flags (DTYPE_Base (DTYPE_I 8)) (DVALUE_Base (DVALUE_Pointer (a, pr)))
      [dvOf n] = raise_ret (DVALUE_Base (DVALUE_Pointer (a', pr))) ∧ a'.toInt = a.toInt + N := by
  rw [Equiv.Ops.eval_gep_noflags]
  revert hs
  generalize Vellvm.Semantics.Operations.Gep.gep_steps (DTYPE_Base (DTYPE_I 8)) [dvOf n] = r
  intro h
  match r, h with
  | raise_ret (some [(k, sz)]), h =>
    simp only [stepsIs, beq_iff_eq] at h
    refine ⟨_, rfl, ?_⟩
    show (a + _).toInt = _
    rw [Z.toInt_add', Equiv.Ops.gep_offset_toInt]
    simp [Equiv.Ops.vsum, h]

/-- **`%y = getelementptr i8, ptr %x, i64 n`** (flagless) at a literal whose `gep` step is `N`:
`%x`'s address plus `N`, `%x`'s provenance. -/
theorem gepI_step (y x : raw_id) (n : int_syntax) (N : Int)
    (hr : RunHypF3Reach.isRetM63
      (Vellvm.Semantics.Denotation.denote_int_syntax_as_int (DTYPE_Base (DTYPE_I 64)) n) = true)
    (hs : stepsIs N (Vellvm.Semantics.Operations.Gep.gep_steps (DTYPE_Base (DTYPE_I 8)) [dvOf n]) = true)
    (F : FTab) (md : List (metadata dtyp)) (va : Option _) (s : FusedS)
    (a : Z) (pr : _) (hx : Maps.lookup x (locals s) = some (DVALUE_Base (DVALUE_Pointer (a, pr)))) :
    ∃ a', a'.toInt = a.toInt + N ∧
      RunsTo F (denote_instr (gepI y x n md) va) s ()
        (withLocals s (Maps.add y (DVALUE_Base (DVALUE_Pointer (a', pr))) (locals s))) := by
  obtain ⟨a', hg, ha'⟩ := gep_lit n N hs a pr
  refine ⟨a', ha', ?_⟩
  intro T O r _ k
  rw [denote_instr_op, bind_bind, RunHypF3Reach.denote_exp'_gep, bind_bind]
  refine (VRun_atom r (some ptrT) (EXP_Ident (ID_Local x)) _ s _ hx).trans ?_
  simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l]
  refine (VRun_atom r _ _ _ s _ (atom_lit n hr _)).trans ?_
  rw [hg, VRun_EOU_ret, lwrite_eq, bind_vis]
  refine (r.write _ _ _ s).trans (.of_eq ?_)
  simp only [bind_ret_l]

theorem nA_ret : RunHypF3Reach.isRetM63
    (Vellvm.Semantics.Denotation.denote_int_syntax_as_int (DTYPE_Base (DTYPE_I 64)) nA) = true := by
  decide +kernel
theorem nB_ret : RunHypF3Reach.isRetM63
    (Vellvm.Semantics.Denotation.denote_int_syntax_as_int (DTYPE_Base (DTYPE_I 64)) nB) = true := by
  decide +kernel
theorem nA_steps : stepsIs offA (Vellvm.Semantics.Operations.Gep.gep_steps (DTYPE_Base (DTYPE_I 8)) [dvOf nA]) = true := by
  decide +kernel
theorem nB_steps : stepsIs offB (Vellvm.Semantics.Operations.Gep.gep_steps (DTYPE_Base (DTYPE_I 8)) [dvOf nB]) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem icmp_null_wrap_code : ∃ m1 m2 mA mB mC c, icmp_null_wrapB0.blk_code =
    mallocI8 pId m1 :: mallocI8 qId m2 :: gepI g1Id qId nA mA :: gepI g2Id g1Id nB mB :: icmpG2N mC :: c ∧
    metadata_range m1 = none ∧ metadata_range m2 = none := by
  refine ⟨_, _, _, _, _, _, rfl, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem g1_ne_q : g1Id ≠ qId := by decide +kernel
theorem g2_ne_g1 : g2Id ≠ g1Id := by decide +kernel

set_option maxRecDepth 100000 in
/-- **Mutation** (arm 1 `BadAddrObsHead`, pointer `icmp` against `null`;
`icmp_null_wrap.ll`, reloc suite). On Vellvm's run, `%c = icmp eq ptr %g2, null` is
reached. `%g2` has the provenance of `%q`'s `malloc(8)` block, which is logged at its Vellvm base, and its
address is that base plus `2^63 - 1 + 9223301650930728897`, past the block. The sink fires at the `icmp`,
on its non-null operand, at every `S` that holds `%q`'s block. Vellvm returns `0`; LLVM2Lean, at
`c + relocK`, returns `1`. -/
theorem icmp_null_wrap_reach_addrObs : ∃ F x aid base a, Reach6 icmp_null_wrapP F x ∧
    x.log aid = some (mLog base) ∧ a.toInt = base.toInt + offA + offB ∧
    EvalTo F (some ptrT) (EXP_Ident (ID_Local g2Id)) x.st (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧
    ∀ S : N → Prop, S aid → BadAddrObs S F x := by
  obtain ⟨hdf, hfind, hargs, -⟩ := icmp_null_wrap_facts
  obtain ⟨m1, m2, mA, mB, mC, c, hcode, hm1, hm2⟩ := icmp_null_wrap_code
  obtain ⟨F, x, hR, hx, -, -, -⟩ := reach6_main0_entry icmp_null_wrapP icmp_null_wrapM icmp_null_wrapDf
    icmp_null_wrapB0 modF4_icmp_null_wrap
    (by rw [lower_icmp_null_wrap]; decide +kernel) (by rw [lower_icmp_null_wrap]; decide +kernel)
    (by rw [lower_icmp_null_wrap]; decide +kernel) (by rw [lower_icmp_null_wrap]; decide +kernel)
    (by rw [lower_icmp_null_wrap, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold icmp_null_wrapDf icmp_null_wrapV; rfl) hargs hfind
  have hxc : x.top.code =
      mallocI8 pId m1 :: mallocI8 qId m2 :: gepI g1Id qId nA mA :: gepI g2Id g1Id nB mB :: icmpG2N mC :: c := by
    rw [hx, hcode]
  have st1 := vstep6_malloc8 (lower icmp_null_wrapP) F x pId m1 hm1 _ hxc
  let x1 := mallocPos x pId (mallocI8 qId m2 :: gepI g1Id qId nA mA :: gepI g2Id g1Id nB mB :: icmpG2N mC :: c)
  have st2 := vstep6_malloc8 (lower icmp_null_wrapP) F x1 qId m2 hm2 _ rfl
  let x2 := mallocPos x1 qId (gepI g1Id qId nA mA :: gepI g2Id g1Id nB mB :: icmpG2N mC :: c)
  have hq2 : Maps.lookup qId (locals x2.st) = some (DVALUE_Base (DVALUE_Pointer (nk8 x1.st, some [np8 x1.st]))) :=
    lookup_malloc8 _ _
  have hlog : x2.log (np8 x1.st) = some (mLog (nk8 x1.st)) := by
    show (if _ = _ then _ else _) = _
    simp only [↓reduceIte]
  have hR2 : Reach6 icmp_null_wrapP F x2 := Reach6.steps hR (.step st1 (.step st2 (.refl _)))
  have hc2 : x2.top.code = gepI g1Id qId nA mA :: gepI g2Id g1Id nB mB :: icmpG2N mC :: c := rfl
  clear_value x2
  generalize x1.st = st1 at hq2 hlog
  generalize nk8 st1 = base at hq2 hlog
  generalize np8 st1 = aid at hq2 hlog ⊢
  obtain ⟨top, cs, s, log⟩ := x2
  -- `%g1 = getelementptr i8, ptr %q, i64 2^63 - 1`
  obtain ⟨a1, ha1, hr1⟩ := gepI_step g1Id qId nA offA nA_ret nA_steps F mA top.va s base (some [aid]) hq2
  let s3 := withLocals s (Maps.add g1Id (DVALUE_Base (DVALUE_Pointer (a1, some [aid]))) (locals s))
  have st3 := vstep6_instr (q := lower icmp_null_wrapP) top _ (gepI g2Id g1Id nB mB :: icmpG2N mC :: c) cs s s3
    log log hc2 rfl hr1 rfl ⟨rfl, rfl⟩ rfl
  let x3 : VPos := ⟨{ top with code := gepI g2Id g1Id nB mB :: icmpG2N mC :: c }, cs, s3, log⟩
  have hR3 : Reach6 icmp_null_wrapP F x3 := Reach6.steps hR2 (.step st3 (.refl _))
  have hg1 : Maps.lookup g1Id (locals s3) = some (DVALUE_Base (DVALUE_Pointer (a1, some [aid]))) :=
    Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  -- `%g2 = getelementptr i8, ptr %g1, i64 9223301650930728897`
  obtain ⟨a2, ha2, hr2⟩ := gepI_step g2Id g1Id nB offB nB_ret nB_steps F mB top.va s3 a1 (some [aid]) hg1
  let s4 := withLocals s3 (Maps.add g2Id (DVALUE_Base (DVALUE_Pointer (a2, some [aid]))) (locals s3))
  have st4 := vstep6_instr (q := lower icmp_null_wrapP) { top with code := gepI g2Id g1Id nB mB :: icmpG2N mC :: c }
    _ (icmpG2N mC :: c) cs s3 s4 log log rfl rfl hr2 rfl ⟨rfl, rfl⟩ rfl
  let x4 : VPos := ⟨{ top with code := icmpG2N mC :: c }, cs, s4, log⟩
  have hR4 : Reach6 icmp_null_wrapP F x4 := Reach6.steps hR3 (.step st4 (.refl _))
  have hg2 : Maps.lookup g2Id (locals s4) = some (DVALUE_Base (DVALUE_Pointer (a2, some [aid]))) :=
    Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  have hev : EvalTo F (some ptrT) (EXP_Ident (ID_Local g2Id)) x4.st (DVALUE_Base (DVALUE_Pointer (a2, some [aid]))) :=
    fun r _ k => VRun_atom r _ _ k _ _ hg2
  refine ⟨F, x4, aid, base, a2, hR4, hlog, by rw [ha2, ha1], hev, fun S hS => .inl
    ⟨(ptrT, EXP_Ident (ID_Local g2Id)), _, a2, aid, ?_, hev, by simp [ptrOf, Equiv.Bridge.VPtr.aid?], hS,
      not_headICmpSelf_icmp (x := x4) rfl (fun h => by cases h)⟩⟩
  show (ptrT, EXP_Ident (ID_Local g2Id)) ∈ headAddrObs x4
  simp [headAddrObs, x4]

/-- The `null` operand is not in `headAddrObs`: the sink fires on `%g2` alone. -/
theorem headAddrObs_icmpG2N (fr : VFrm) (mC : List (metadata dtyp)) (c : code dtyp) (cs : List VCaller)
    (s : FusedS) (log : N → Option LogE) (h : fr.code = icmpG2N mC :: c) :
    headAddrObs ⟨fr, cs, s, log⟩ = [(ptrT, EXP_Ident (ID_Local g2Id))] := by
  simp [headAddrObs, h]

end Equiv.Whole.AAIcmpNullProgF6
