import Equiv.Whole.F6Dangle
import Equiv.Whole.AAIcmpNullProgF6
import Equiv.Whole.F6PtrMixRun
import Equiv.Whole.F6CorpusRun

/-!
# A call-boundary `StoreInRange` failure the taps miss

The adversarial tap audit uses **`sir_callee_ptrint_i65.ll`**.

```
define i65 @f(ptr %p) { %v = ptrtoint ptr %p to i65  ret i65 %v }
define i32 @main() { %a = alloca i8, align 1
  %q = getelementptr i8, ptr %a, i64 -9223372036854775807
  %q2 = getelementptr i8, ptr %q, i64 -9223372036854775807
  %v = call i65 @f(ptr %q2)  %h = lshr i65 %v, 64  %r = trunc i65 %h to i32  ret i32 %r }
```

The taps give `all_premises=1` (the out-of-range pointer crosses the call as an argument, and
the wide `ptrtoint` is in the callee). On Vellvm's run, `%q2`'s address is `a - 2 (2^63 - 1)`, below
`0` (`a`, the `alloca`'s address, is small), and the callee's head `ptrtoint ptr %p to i65` is
`BadPtrIntRange` (`F6.lean:340`), StoreInRange's `ptrtoint` arm (clause 2). Hence `¬ StoreInRange`
and `¬ RunHypF6` (`sic_reach_bad`, `not_storeInRange_sic`, `not_runHypF6_sic`): the Lean premise
excludes the call-boundary route, so the miss is a tap gap, not a theorem problem.

Vellvm returns `i32 1` (`obs_sic`, the 65th bit of the address modulo `2^65`); LLVM2Lean returns
`i32 0` under the list-oracle replay (executable evidence; no error, so no `¬ E3` lemma here).

Standard axioms only; no `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.F6TapAuditCall

open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Numeric Vellvm.Semantics.DynamicValues
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.EOU
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Mutations
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

open Equiv.Whole.ExamplesRunCommon (vagg map_In_const EOU_map_ret)
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
  ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array ExamplesRunCommon.t2d_Struct ExamplesRunCommon.t2d_Vector_I
  ExamplesRunCommon.t2d_FP

open Equiv.Whole.AAIcmpNullProgF6 (gepI gepI_step dvOf stepsIs)
open Equiv.Whole.F6Dangle (hint_f hni_f)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

abbrev ptrT : dtyp := DTYPE_Base DTYPE_Pointer
abbrev i8T : dtyp := DTYPE_Base (DTYPE_I 8)
abbrev i65T : dtyp := DTYPE_Base (DTYPE_I 65)
abbrev aId : raw_id := Name (string% "a")
abbrev qId : raw_id := Name (string% "q")
abbrev q2Id : raw_id := Name (string% "q2")
abbrev vId : raw_id := Name (string% "v")
abbrev pId : raw_id := Name (string% "p")
abbrev fS : string := string% "f"
abbrev al1 : annotation dtyp := ANN_align (Number.IntDecimal (Decimal.Pos (Decimal.D1 Decimal.Nil)))

def sicP : Equiv.Fragment.Prog :=
  vellvm_ast% "docs/hypotheses/f6-tap-audit-adv/sir_callee_ptrint_i65.ll.v.ast"
def sicV : VProg := vellvm_prog% "docs/hypotheses/f6-tap-audit-adv/sir_callee_ptrint_i65.ll.v.ast"
def sicM : LLVM2Lean.IR.Module :=
  ll_file% "docs/hypotheses/f6-tap-audit-adv/sir_callee_ptrint_i65.ll"
theorem inF6_sic : Equiv.Fragment.InF6 sicP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_sic : lower sicP = sicV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "f")) (callee_attrs sicP) =
      some ([], [[]]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs sicP = C at h0 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0
  simp [h0, sicP, sicV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_sic : CorrP sicP sicM :=
  ⟨lower_sic ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_sic : startL sicM "sir_callee_ptrint_i65.ll" = some (1, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := sicM.funcs[1]) (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 100000 in
theorem modF4_sic : Equiv.Ops.MemInvInitF4.ModF4 (lower sicP) sicM where
  globals := by rw [lower_sic]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_sic]; decide +kernel
  nodup := by rw [lower_sic]; decide +kernel
  noKernel := by decide +kernel

theorem lowBound_sic : Equiv.Ops.MemInvInitF4.lowBound (lower sicP) < 100 := by
  rw [lower_sic]; decide +kernel

def sicF : definition dtyp (cfg dtyp) := sicV.m_definitions[0]!
def sicMn : definition dtyp (cfg dtyp) := sicV.m_definitions[1]!
def sicFB0 : block dtyp := (blks (df_instrs sicF))[0]!
def sicMB0 : block dtyp := (blks (df_instrs sicMn))[0]!

/-- `-9223372036854775807` (`-(2^63 - 1)`), both geps' index. -/
abbrev nM : int_syntax := Number.IntDecimal (Decimal.Neg (Decimal.D9 (Decimal.D2 (Decimal.D2 (Decimal.D3 (Decimal.D3
  (Decimal.D7 (Decimal.D2 (Decimal.D0 (Decimal.D3 (Decimal.D6 (Decimal.D8 (Decimal.D5 (Decimal.D4 (Decimal.D7
  (Decimal.D7 (Decimal.D5 (Decimal.D8 (Decimal.D0 (Decimal.D7 Decimal.Nil))))))))))))))))))))
abbrev offM : Int := -9223372036854775807

theorem nM_ret : RunHypF3Reach.isRetM63
    (Vellvm.Semantics.Denotation.denote_int_syntax_as_int (DTYPE_Base (DTYPE_I 64)) nM) = true := by
  decide +kernel
theorem nM_steps : stepsIs offM (Vellvm.Semantics.Operations.Gep.gep_steps (DTYPE_Base (DTYPE_I 8)) [dvOf nM]) = true := by
  decide +kernel

/-- The call's argument list. -/
abbrev cArgs : List ((dtyp × exp dtyp) × List param_attr) := [((ptrT, EXP_Ident (ID_Local q2Id)), [])]
/-- `%v = call i65 @f(ptr %q2)`. -/
abbrev callI (m : List (metadata dtyp)) : VInstrT :=
  ((IId vId, INSTR_Call (i65T, EXP_Ident (ID_Global (Name fS))) cArgs [] []), m)
/-- `%v = ptrtoint ptr %p to i65` (the callee's head). -/
abbrev p2i65 : instr dtyp :=
  INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (EXP_Ident (ID_Local pId)) i65T)

set_option maxRecDepth 10000 in
theorem sic_facts : sicV.m_definitions = [sicF, sicMn] ∧ sicV.m_globals = [] ∧
    sicV.m_declarations = [] ∧
    RM.find (init (df_instrs sicF)) (ocfg_map (blks (df_instrs sicF))) = some sicFB0 ∧
    RM.find (init (df_instrs sicMn)) (ocfg_map (blks (df_instrs sicMn))) = some sicMB0 ∧
    df_args sicMn = [] ∧ df_args sicF = [pId] ∧ dc_name (df_prototype sicF) = Name fS ∧
    dc_name (df_prototype sicMn) = Name (string.ofString "main") ∧
    (∃ mdV cF, sicFB0.blk_code = ((IId vId, p2i65), mdV) :: cF) ∧
    ∃ mdA mdQ mdQ2 mdC c, sicMB0.blk_code =
      ((IId aId, INSTR_Alloca i8T [al1]), mdA) :: gepI qId aId nM mdQ :: gepI q2Id qId nM mdQ2 ::
        callI mdC :: c :=
  ⟨by unfold sicF sicMn sicV; rfl, rfl, rfl, rfl, rfl, by unfold sicMn sicV; rfl,
    by unfold sicF sicV; rfl, by unfold sicF sicV; rfl,
    by rw [Equiv.Sim.VMainF1.main_str]; unfold sicMn sicV; rfl,
    ⟨_, _, rfl⟩, _, _, _, _, _, rfl⟩

set_option maxRecDepth 100000 in
/-- `@main`'s entry of `sir_callee_ptrint_i65.ll` is reached, with `@f` bound in the global
environment, and the memory's keys below `lowBound + 13` (`F6Mutations.reach6_main0_entry`'s bound). -/
theorem sic_entry : ∃ F x fv, Reach6 sicP F x ∧ x.top.code = sicMB0.blk_code ∧
    Maps.lookup (Name fS) (globals x.st) = some fv ∧
    Vellvm.Semantics.Denotation.lookup_defn fv F = some (denote_function sicF) ∧
    Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1)
      (Equiv.Ops.MemInvInitF4.lowBound (lower sicP) + 13) := by
  obtain ⟨hdf, hgl, -, -, hfM, hargs, -, hnF, hnM, -⟩ := sic_facts
  have hM := modF4_sic
  have hba : mcfg_block_addresses (lower sicP) = [] := by rw [lower_sic]; decide +kernel
  have hmain : sicMn ∈ (lower sicP).m_definitions := by rw [lower_sic, hdf]; simp
  have hfmem : sicF ∈ (lower sicP).m_definitions := by rw [lower_sic, hdf]; simp
  obtain ⟨F, fv, s0, h1, hfv, -, -, -, hV, hnull_, htab_, hlib_, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [sicP] []) (lower sicP) sicMn rfl hba
      hM.nodup (by rw [lower_sic]; decide +kernel) (by rw [lower_sic, hgl]; decide)
      (by rw [lower_sic, hgl]; decide) Equiv.Ops.GInitF4.iniOf
      (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok) hmain hnM
  obtain ⟨fvf, hfvf, hlkf⟩ := htab_ sicF hfmem
  obtain ⟨σ1, va, hal', σ2, hst, -⟩ := va_ok
    (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) (Z.ofInt 8, some [N.ofNat 1])
    s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  have hrv : runV sicP = interpreter [string.ofString "todo"] (link_all [sicP] []) :=
    congrArg (fun a => interpreter [a] (link_all [sicP] [])) (by decide +kernel)
  have hcomb : combine_lists_varargs (df_args sicMn) (mainArgs (Z.ofInt 8, some [N.ofNat 1])) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs (Z.ofInt 8, some [N.ofNat 1])) := by
    rw [hargs]; rfl
  let x0 : VPos := ⟨entryFrm sicMn sicMB0 (some va), [], callStV s0 σ2 [], fun _ => none⟩
  have he : VMainEntry (lower sicP) F fv (mainArgs (Z.ofInt 8, some [N.ofNat 1])) s0 x0 :=
    ⟨sicMn, sicMB0, [], mainArgs (Z.ofInt 8, some [N.ofNat 1]), σ1, σ2, va, hmain, hnM, hfv, hfM, hcomb,
      hal', hst, rfl⟩
  have hG : GlueF4.GenvPin (lower sicP) s0 := Equiv.Whole.GlueF4.genvPin_F4 hM hba hV
  have hR : Reach6 sicP F x0 :=
    ⟨fv, _, s0, x0, hrv ▸ h1, he, .refl _, .inr ⟨Equiv.Whole.GlueF4.entryPin4_F4 hM hba hV, hV⟩, hG,
      ⟨_, rfl⟩, hV, ⟨hnull_, htab_⟩, hlib_, rfl⟩
  have hK := Equiv.Ops.MemInvInitF4.keysBelow_of_vpre hM hba hV
  exact ⟨F, x0, fvf, hR, rfl, by rw [← hnF]; exact hfvf, hlkf,
    keysBelow_va (by unfold Equiv.Ops.MemInvInitF4.lowBound; omega) _ hK hal' hst⟩

set_option maxRecDepth 100000 in
/-- **`sir_callee_ptrint_i65.ll`** (rule 6, StoreInRange's `ptrtoint` arm, across a call): on
Vellvm's run, `%a = alloca i8` is at a small address `A`; the two geps by `-(2^63 - 1)` give `%q2`
the address `A - 2 (2^63 - 1) < 0`; `call @f(ptr %q2)` enters `@f` with `%p` bound to it, and
`@f`'s head `ptrtoint ptr %p to i65` is `BadPtrIntRange`. -/
theorem sic_reach_bad : ∃ F x, Reach6 sicP F x ∧ BadPtrIntRange F x := by
  obtain ⟨hdf, -, hdecl, hfF, -, -, hpargs, hnF, -, ⟨mdV, cF, hcF⟩, mdA, mdQ, mdQ2, mdC, c, hcM⟩ := sic_facts
  obtain ⟨F, x, fv, hR, hx, hfv, hlk, hK⟩ := sic_entry
  have hfmem : sicF ∈ (lower sicP).m_definitions := by rw [lower_sic, hdf]; simp
  have hdecl' : (lower sicP).m_declarations = [] := by rw [lower_sic]; exact hdecl
  -- the alloca of `%a`
  obtain ⟨log1, hR1⟩ := F6PtrMixRun.alloca_reach hR aId i8T [al1] 1 mdA _ (by rw [hx, hcM]) rfl rfl rfl
  let s1 := F6PtrMixRun.allocSt x.st aId i8T 1
  let A : Z := Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
    x.st.1.state_memory_stack.Memory_stack_memory 1
  have hA : 0 < A.toInt ∧ A.toInt ≤ Equiv.Ops.MemInvInitF4.lowBound (lower sicP) + 13 + 1 :=
    Equiv.Ops.MemInvInitF4.nextKey_le (by omega) hK 1
  have hLB := lowBound_sic
  let aid1 := Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance
  have ha : Maps.lookup aId (locals s1) = some (DVALUE_Base (DVALUE_Pointer (A, some [aid1]))) :=
    Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  -- `%q = getelementptr i8, ptr %a, i64 -(2^63 - 1)`
  obtain ⟨a1, ha1, hr1⟩ := gepI_step qId aId nM offM nM_ret nM_steps F mdQ x.top.va s1 A (some [aid1]) ha
  let s2 := withLocals s1 (Maps.add qId (DVALUE_Base (DVALUE_Pointer (a1, some [aid1]))) (locals s1))
  let c1 : code dtyp := gepI qId aId nM mdQ :: gepI q2Id qId nM mdQ2 :: callI mdC :: c
  have st2 := vstep6_instr (q := lower sicP) { x.top with code := c1 } _
    (gepI q2Id qId nM mdQ2 :: callI mdC :: c) x.callers s1 s2 log1 log1 rfl rfl hr1 rfl ⟨rfl, rfl⟩ rfl
  have hq : Maps.lookup qId (locals s2) = some (DVALUE_Base (DVALUE_Pointer (a1, some [aid1]))) :=
    Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  -- `%q2 = getelementptr i8, ptr %q, i64 -(2^63 - 1)`
  obtain ⟨a2, ha2, hr2⟩ := gepI_step q2Id qId nM offM nM_ret nM_steps F mdQ2 x.top.va s2 a1 (some [aid1]) hq
  let pv : dvalue := DVALUE_Base (DVALUE_Pointer (a2, some [aid1]))
  let s3 := withLocals s2 (Maps.add q2Id pv (locals s2))
  have st3 := vstep6_instr (q := lower sicP) { x.top with code := gepI q2Id qId nM mdQ2 :: callI mdC :: c } _
    (callI mdC :: c) x.callers s2 s3 log1 log1 rfl rfl hr2 rfl ⟨rfl, rfl⟩ rfl
  have hR3 := Reach6.steps hR1 (.step st2 (.step st3 (.refl _)))
  -- the call of `@f`
  let x3 : VPos := ⟨{ x.top with code := callI mdC :: c }, x.callers, s3, log1⟩
  have hq2 : Maps.lookup q2Id (locals s3) = some pv := Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  have hdvs : cArgs.mapM (fun p => Equiv.Sim.InstrF3.atomVal3 (Equiv.Sim.VInstr.locals x3.st) (some p.1.1) p.1.2) =
      some [pv] := by
    have h1 : Equiv.Sim.InstrF3.atomVal3 (locals s3) (some ptrT) (EXP_Ident (ID_Local q2Id)) = some pv := hq2
    simp only [cArgs, List.mapM_cons, List.mapM_nil]
    show (do let a ← Equiv.Sim.InstrF3.atomVal3 (locals s3) (some ptrT) (EXP_Ident (ID_Local q2Id))
             let as ← pure []
             pure (a :: as)) = _
    rw [h1]; rfl
  have hfv3 : Maps.lookup (Name fS) (globals x3.st) = some fv := hfv
  have hc := Equiv.Whole.RelF3.vstepN_real_call (lower sicP) F x3 (IId vId) i65T cArgs [] mdC
    c sicF sicFB0 fS fv [pv] rfl hnF hint_f rfl rfl hdvs hfv3 hlk hfmem hfF
  have st4 := (⟨.inl ⟨hc.1, fun i' c' h => by
      have h' : callI mdC :: c = i' :: c' := h
      injection h' with h1; subst h1
      exact ⟨hni_f, GlueF4.libIO?_nil hdecl' _⟩, hc.2⟩, rfl⟩ :
    VStep6 (lower sicP) F x3 _)
  have hR4 := Reach6.steps hR3 (.step st4 (.refl _))
  -- `@f`'s head: `ptrtoint ptr %p to i65`, `%p` bound to `%q2`
  have hp : Maps.lookup pId (locals (callSt s3 sicF (Equiv.Sim.Call.callArgs cArgs [pv]))) = some pv :=
    Equiv.Whole.RelEntry.lookup_argFrame s3 sicF (Equiv.Sim.Call.callArgs cArgs [pv]) (by rw [hpargs]; decide)
      (by rw [hpargs]; rfl) (j := 0) (by rw [hpargs]; rfl) (by rfl)
  refine ⟨F, _, hR4, IId vId, ptrT, EXP_Ident (ID_Local pId), 65, mdV, cF, (a2, some [aid1]),
    by show sicFB0.blk_code = _; exact hcF, by decide, ?_, ?_⟩
  · intro T O r _ k
    exact VRun_atom r _ _ k _ pv hp
  · intro ⟨h, _⟩
    change 0 ≤ a2.toInt at h
    have e1 : a1.toInt = A.toInt - 9223372036854775807 := ha1
    have e2 : a2.toInt = a1.toInt - 9223372036854775807 := ha2
    omega

/-- **`sir_callee_ptrint_i65.ll` fails `StoreInRange`** (its `ptrtoint` arm, clause 2, in the callee). -/
theorem not_storeInRange_sic : ¬ StoreInRange sicP := fun h =>
  let ⟨F, x, hR, hB⟩ := sic_reach_bad
  (h F x hR).2 hB

/-- `RunHypF6` fails on `sir_callee_ptrint_i65.ll` through clause 2. -/
theorem not_runHypF6_sic : ¬ RunHypF6 sicP := fun h => not_storeInRange_sic h.2.2.1

/-! ## Vellvm's observation for `sir_callee_ptrint_i65.ll` -/

/-- Vellvm returns `i32 1`: the `i65` zero-extension modulo `2^65` of the negative address has bit 64 set. -/
def sicObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 1)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_sic : ObsV (runV sicP) sicObs := by
  unfold runV sicObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [sicP] []))) = sicV from lower_sic, sicV, vagg,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind, id_eq]
  all_goals try change ObsV (ITree.Tau _) _
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

end Equiv.Whole.F6TapAuditCall
