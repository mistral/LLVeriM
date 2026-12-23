import Equiv.Whole.ArgvStrAccInstReached
import Equiv.Whole.ArgvStrChainCaller
import Equiv.Whole.ArgvStrChainCall

/-!
# A reached `CallerF6` at a defined call

The rule-6 instance of `CallerF6`'s `fn` arm (ArgvStrChain) at a reached position. Every premise of
`callerF6_fn_intro_at` is discharged from
the real run, and `RunHypF6` is the only hypothesis.

The program is `docs/hypotheses/argc-drop-ltapcov/deep_ptr_slots.ll`: `i32 @main(i32 %argc, ptr
%argv)` whose only instruction before `ret` is `%r = call i32 @d0(i32 %argc)`, a call to a
defined function (L function 3; `@main` is L function 4). It is in F6 (`inF6_dp`), and
`corrP_dp` relates it to its L module.

* `dp_callerF6_reached`: from `RunHypF6 dpP`, the main entry `x` is reached (`Reach6`) with
  `HeadF1` and `MidBlockF6At` at `wild := true` (the entry chain of
  `ArgvStrAccInstReached.as_strAcc_inst_reached`: `R_F6_entry_argc`, weakened, `atBlock_mid6`).
  Its head is the call of `@d0`, so `ArgvStrEq.callF6At_of_mid`
  gives `CallF6AtG`, and `callF6AtG_split` gives the callee's entry `x1` (`VSteps6 x x1`, one more
  caller) at `μ1 ≥ μ` with the resume closure `CallResumeF6 … (CallerRr … fr isp c)`. The
  suspended frame `fr = callSusp {} {fn := 4, blk := lb, pc := isp.length, env := ρ} c vs false`
  is `CallSuspPin` (the call instruction and `CallF4` come from `callF6At_of_mid`), and
  `callerF6_fn_intro_at` gives `CallerF6 … μ1 x1 x (.fn st1 s dt') .base fr`, linked at `.base`
  (`@main` has no caller).
* **Mutation** (`dp_not_callerF6_next`, also the last conjunct of `dp_callerF6_reached`): the
  same frame one instruction on (`pc := isp.length + 1`) is `CallerF6` at **no** link `lkc`, because
  `@main`'s blocks have at most one instruction (`dp_main_short`), so `CallSuspPin`'s pin at
  `fr.pc` fails (`dp_not_pin_next`). This is the clause case 5's `machineT_ret_fn` reads.

**The premise `RunHypF6 dpP`.** The instance is conditional on it, and its Lean proof is not
pursued: `deep_ptr_slots.ll` runs 5 nested frames, so a proof would need an
N-frame `RunHypF6` invariant (beyond `RunHypF6Mainargs.runHypF6_mainargs`'s one-frame template
`RunHypTplF6.runHypF6_of_tpl`). The harness evidence that it holds on the run is
`all_premises = 1` for `deep_ptr_slots.ll`. The second reached instance, at `ptr_callee_out.ll`'s
`call @get` (hypothesis `RunHypF6 pcoP`).

`dp_callerF6_reached` depends on the axioms `propext`, `Classical.choice` and `Quot.sound`.
-/

open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Syntax.CFG
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps Vellvm.Syntax.TypToDtyp
open Vellvm.Syntax.Traversal
open Vellvm.Syntax.ModuleRefs Vellvm.Numeric Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.LLVMEvents Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer

set_option autoImplicit false

attribute [local instance] IPZ IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

namespace Equiv.Whole.ArgvStrChainCallerReached

def dpP : Equiv.Fragment.Prog :=
  vellvm_ast% "docs/hypotheses/argc-drop-ltapcov/deep_ptr_slots.ll.v.ast"
def dpV : VProg :=
  vellvm_prog% "docs/hypotheses/argc-drop-ltapcov/deep_ptr_slots.ll.v.ast"
def dpM : LLVM2Lean.IR.Module :=
  ll_file% "docs/hypotheses/argc-drop-ltapcov/deep_ptr_slots.ll"

theorem inF6_dp : Equiv.Fragment.InF6 dpP := by decide +kernel

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 10000 in
theorem lower_dp : lower dpP = dpV := by
  have h0 : rid_lookup (Name (string% "d0")) (callee_attrs dpP) = some ([], [[]]) := rfl
  have h1 : rid_lookup (Name (string% "d1")) (callee_attrs dpP) = some ([], [[]]) := rfl
  have h2 : rid_lookup (Name (string% "d2")) (callee_attrs dpP) = some ([], [[], []]) := rfl
  have h3 : rid_lookup (Name (string% "d3")) (callee_attrs dpP) = some ([], [[], []]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs dpP = C at h0 h1 h2 h3 ⊢
  simp only [rid_lookup, RM.find] at h0 h1 h2 h3
  simp [h0, h1, h2, h3, dpP, dpV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups,
    callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, rid_lookup,
    RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
  repeat' apply And.intro
  all_goals (rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option])

theorem corrP_dp : CorrP dpP dpM :=
  ⟨lower_dp ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

def dpDf : definition dtyp (cfg dtyp) := dpV.m_definitions[4]!
def dpB0 : block dtyp := (blks (df_instrs dpDf))[0]!

set_option maxRecDepth 10000 in
theorem dp_facts : dpV.m_definitions[4]? = some dpDf ∧ dpV.m_definitions.length = 5 ∧
    RM.find (init (df_instrs dpDf)) (ocfg_map (blks (df_instrs dpDf))) = some dpB0 ∧
    (df_args dpDf).length = 2 ∧
    ∃ r dt args anns obs md c, dpB0.blk_code =
      ((r, INSTR_Call (dt, EXP_Ident (ID_Global (Name (string% "d0")))) args anns obs), md) :: c :=
  ⟨by unfold dpDf dpV; rfl, by unfold dpV; rfl, rfl, by unfold dpDf dpV; rfl,
    _, _, _, _, _, _, _, rfl⟩

theorem mainIdx_dp : Equiv.Whole.mainIdx dpM = some 4 := by decide +kernel

theorem hf_d0 : Name (string% "d0") ∈ Equiv.Corr.defNamesD (lower dpP) := by
  rw [lower_dp]; decide +kernel

open LLVM2Lean.IR FVM Equiv.Whole.ArgvStrEq

/-- Every block of `@main` (L function 4) has at most one instruction (its `call @d0`). -/
theorem dp_main_short : ∀ (fn : Func), dpM.funcs[4]? = some fn → ∀ (l : Label) (b : Block),
    fn.blocks[l]? = some b → b.insts.length ≤ 1 := by
  intro fn hfn l b hb
  have hall : (dpM.funcs[4]!).blocks.all (·.insts.length ≤ 1) = true := by decide +kernel
  have hfn' : dpM.funcs[4]! = fn := by simp [getElem!_def, hfn]
  rw [hfn'] at hall
  have := Array.all_eq_true.1 hall l (Array.getElem?_eq_some_iff.1 hb).1
  simp only [decide_eq_true_eq] at this
  rwa [(Array.getElem?_eq_some_iff.1 hb).2] at this

/-- **The pin moved one instruction on fails** (rule 6 for `CallSuspPin`'s `pc` pin): a `@main`
frame pinned at a call is pinned at no call one instruction later. -/
theorem dp_not_pin_next [Who] {o : Orc} {fr : FnFrame} {c c' : Call} (hfn : fr.fn = 4)
    (h : CallSuspPin o dpM fr c) : ¬ CallSuspPin o dpM { fr with pc := fr.pc + 1 } c' := by
  intro h'
  obtain ⟨caller, b, hf, hb, hi⟩ := h.inst
  obtain ⟨caller', b', hf', hb', hi'⟩ := h'.inst
  simp only at hf' hb' hi'
  rw [hfn] at hf hf'
  rw [hf] at hf'; cases hf'
  rw [hb] at hb'; cases hb'
  have hlen := dp_main_short _ hf _ _ hb
  have h1 := (List.getElem?_eq_some_iff.1 hi).1
  have h2 := (List.getElem?_eq_some_iff.1 hi').1
  omega

/-- **The `CallerF6` mutation**: the reached caller frame moved one instruction on is the suspended
caller of no defined call (`CallerF6`'s `fn` arm needs `CallSuspPin`, `dp_not_pin_next`). -/
theorem dp_not_callerF6_next {ws : List FnWit} {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {genv : rmap dvalue} {o : Orc} {μ : Equiv.Bridge.MemMap} {x xc : Equiv.Whole.RunHypF3.VPos}
    {st1 : FusedS} {s1 : St} {dt' : dtyp} {lkc : Link} {fr : FnFrame} {c : Call} (hfn : fr.fn = 4)
    (h : haveI : Who := Who.main; CallSuspPin o dpM fr c) :
    ¬ CallerF6 dpP ws dpM F genv o μ x xc (.fn st1 s1 dt') lkc { fr with pc := fr.pc + 1 } := by
  letI : Who := Who.main
  rintro ⟨-, -, -, -, -, -, -, -, -, -, -, c', -, -, -, -, -, hS, -⟩
  exact dp_not_pin_next hfn h hS

open LLVM2Lean.IR FVM Equiv.Whole.ArgvStrEq
open Equiv.Whole.ArgvStrAccInstReached (ext6Argc_high)
open Equiv.Whole.F6 (Reach6 RunHypF6 oracleOf6 Rq6 OracleFrom6 VStep6 VSteps6)
open Equiv.Whole.GlueF3 (mainPosArgc)
open Equiv.Whole.RelF1 (HeadF1) in
set_option maxHeartbeats 2000000 in
theorem dp_callerF6_reached (hrun : RunHypF6 dpP) :
    ∃ (ws : List FnWit) (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
      (genv : rmap Vellvm.Semantics.DynamicValues.dvalue) (μ μ1 : Equiv.Bridge.MemMap)
      (x x1 : Equiv.Whole.RunHypF3.VPos) (w : FnWit) (d : VDef) (cv : Equiv.Whole.GlueF1.SegV)
      (cl : Equiv.Whole.GlueF1.SegL) (lb : Label) (isp : List Inst) (ρ : Env) (s : St) (c : Call)
      (vs : List Val) (st1 : FusedS) (dt' : dtyp),
      CorrWith ws (lower dpP) dpM ∧ Reach6 dpP F x ∧ HeadF1 (lower dpP) ws dpM F genv w d cv cl ∧
      cl.f = 4 ∧
      MidBlockF6At (lower dpP) μ F dpM (oracleOf6 dpP dpM "todo") genv w d
        (Equiv.Corr.deadF4 (lower dpP) d) cv cl
        (OracleFrom6 (VStep6 (lower dpP) F) Rq6 (oracleOf6 dpP dpM "todo") x)
        (fun ρ mem => Equiv.Whole.RelF6.InvF6 μ (Equiv.Corr.argvOf d) x cl ρ mem true) (some x) true
        lb isp ρ s ∧
      VSteps6 (lower dpP) F x x1 ∧ x1.callers.length = x.callers.length + 1 ∧ μ.Le μ1 ∧
      (letI : Who := Who.main; CallSuspPin (oracleOf6 dpP dpM "todo") dpM
        (callSusp {} { fn := cl.f, blk := lb, pc := isp.length, env := ρ } c vs false) c) ∧
      CallerF6 dpP ws dpM F genv (oracleOf6 dpP dpM "todo") μ1 x1 x (.fn st1 s dt') .base
        (letI : Who := Who.main;
          callSusp {} { fn := cl.f, blk := lb, pc := isp.length, env := ρ } c vs false) ∧
      ∀ lkc, ¬ CallerF6 dpP ws dpM F genv (oracleOf6 dpP dpM "todo") μ1 x1 x (.fn st1 s dt') lkc
        (letI : Who := Who.main;
          { callSusp {} { fn := cl.f, blk := lb, pc := isp.length, env := ρ } c vs false with
            pc := isp.length + 1 }) := by
  letI : Who := Who.main
  have hp := inF6_dp
  have hc := corrP_dp
  obtain ⟨ws, hC⟩ := hc.1
  have ha := hrun.2.1
  obtain ⟨hE, df, f, fn, hdf, -, -, hn, -, -, -, -, hmi, hf, -, ⟨b0, hb0⟩, hcase⟩ :=
    (Equiv.Whole.EntryF6Ptr.entryOf_scopedP
      (Equiv.Whole.GlueF6GeneralAssembly.partsN
        Equiv.Whole.GlueF6GeneralAssembly.lRet6_leaf).vEntry dpP dpM trivial hp hc ha)
  obtain ⟨hdfs, -, hfind, hargs2, r0, dt0, args0, anns0, obs0, md0, c0, hcodeB⟩ := dp_facts
  have hf4 : f = 4 := by rw [mainIdx_dp] at hmi; exact (Option.some.inj hmi).symm
  subst hf4
  have hdf' := hdf
  rw [lower_dp, hdfs] at hdf'
  have hdfe : df = dpDf := (Option.some.inj hdf').symm
  subst hdfe
  have hb0e : b0 = dpB0 := by rw [hfind] at hb0; exact (Option.some.inj hb0).symm
  subst hb0e
  have hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ := by
    rcases hcase with ⟨h0, -, -⟩ | ⟨-, hty, -⟩
    · rw [h0] at hargs2; simp at hargs2
    · exact hty
  have hEnt := Equiv.Whole.GlueF6General.entryArgcF6_of_partsI
    (Equiv.Whole.GlueF6GeneralAssembly.partsN Equiv.Whole.GlueF6GeneralAssembly.lRet6_leaf)
    dpP dpM "todo" hp hc ha.1
    (Equiv.Whole.MemPtrsEntry6Init.memF6InitArgc_of_ext6 dpP dpM hp hc
      (Equiv.Whole.EntryF6PtrInit.globInitPtr6_of_F6 hp hc) (ext6Argc_high dpP dpM hp hc))
  obtain ⟨⟨F, fv, pa, s0, x0⟩, he, hstart, hOF⟩ := F6.oracleFrom6_oracleOf6 hp dpM "todo" hE
  obtain ⟨pl, s1, μ0, hx0, hfv, hchk, hpa', hs1, hFT, hfs0, hls0, hh1, ha1, hac1, hm1, hkind,
    hlive, htg,
    hM, hAF, hNS, hNH, hPG, hpad, hpr, hLT, hGI, hGL, hLogI, hMLG, hCG, hUO, hBK, hpadF, hMP⟩ :=
    hEnt dpDf dpB0 4 fn hdf hf hmi rfl hb0 hargs2 hty _ he (oracleOf6 dpP dpM "todo") hstart
  obtain ⟨h1, hVE, hpin4, hgenv, hap, hP4⟩ := he
  simp only at hx0 hfv hchk hpa' h1 hVE hpin4 hgenv hap hP4 hOF hFT hLT hGI hGL
  simp only at hLogI hMLG hCG hfs0 hls0
  subst hx0 hpa'
  have hT1 := Equiv.Whole.GlueF6OracleParts.tickSetup6Stmt dpM 4 fn hmi hf hty "todo" s0
    (oracleOf6 dpP dpM "todo") s1 [] _ hs1
  rw [← hT1] at hOF
  have hReach : Reach6 dpP F (mainPosArgc dpDf dpB0 s0 (Z.ofInt 8, some [N.ofNat 1])) :=
    ⟨fv, _, s0, _, h1, hVE, .refl _, hpin4, hgenv, hap, hP4⟩
  obtain ⟨n0, hR0⟩ := RelF6EntryProof.R_F6_entry_argc (Rq := Rq6)
    (Ad := Equiv.Whole.RelF6.AddrAgreeNoArgv)
    dpP ws dpM hC hp dpDf dpB0 4 fn hdf hf hb0 hargs2 hty
    (Equiv.Whole.EntryF6.main_name_F6 hp hc hdf hmi)
    (oracleOf6 dpP dpM "todo") F s0 _ pl s1 μ0 hFT hfs0 hls0 hh1 ha1 hac1 hm1 hkind hlive
    ⟨_, _, rfl⟩ htg
    (Equiv.Whole.RelF6.MemF6.mapAd hM (fun _ _ h => h.1)) hAF hNS hNH hPG hpad hpr hLT hGI hGL
    hLogI hMLG hCG hUO hBK hpadF hMP hOF
    (Equiv.Whole.RelF4.os_of_run (Equiv.Whole.RelF6EntryProof.keepsOs_mainSetupL _ _ _) hs1 rfl)
  obtain ⟨hS, d, w, hH, hG, hGLog, hLib, hAM⟩ := hR0.weaken
  have hMid := hAM.elim (fun hA => Equiv.Whole.RelF6Lock.atBlock_mid6Os _ ws dpM F _ _ hH hA) id
  obtain ⟨lb, isp, ρ, s, hMA, hos⟩ := hMid
  have hx : (mainPosArgc dpDf dpB0 s0 (Z.ofInt 8, some [N.ofNat 1])).top.code =
      ((r0, INSTR_Call (dt0, EXP_Ident (ID_Global (Name (string% "d0")))) args0 anns0 obs0), md0)
        :: c0 := by
    show dpB0.blk_code = _; rw [hcodeB]
  obtain ⟨c, g, fng, vs, ⟨b, hb, hi⟩, hCF, -, -, -, -, hCA⟩ :=
    callF6At_of_mid dpP ws dpM F _ (oracleOf6 dpP dpM "todo") F6.rqStd_rq6 hC hp hH hS hG hGLog hLib
      hReach hMA r0 dt0 _ args0 anns0 obs0 md0 c0 hx rfl hf_d0 hos
  obtain ⟨dt', -, -, -, kV, st1, -, -, μ1, kL, x1, -, hle, hxx1, hcl1, hlc, -, hRes⟩ :=
    callF6AtG_split hCA
  have hPin : CallSuspPin (oracleOf6 dpP dpM "todo") dpM
      (callSusp {} { fn := _, blk := lb, pc := isp.length, env := ρ } c vs false) c :=
    ⟨_, g, fng, vs, false, _, b, s, rfl, hH.1, hb, hi, hCF, by simp, by simp⟩
  exact ⟨ws, F, _, _, μ1, _, x1, w, d, _, _, lb, isp, ρ, s, c, vs, st1, dt', hC, hReach, hH, rfl,
    hMA,
    hxx1, hcl1, hle, hPin, callerF6_fn_intro_at hxx1 hlc trivial rfl rfl hPin hRes,
    fun _ => dp_not_callerF6_next rfl hPin⟩

end Equiv.Whole.ArgvStrChainCallerReached
