import Equiv.Whole.PrefixLockLkPostCall
import Equiv.Whole.PrefixLockRetLeg
import Equiv.Whole.PrefixLockCallLegL4
import Equiv.Whole.ResumeMemLogExamples

/-!
# Layer 4's `Lk` after a return

Rule 6 for layer 4 of the prefix lock, past the callee's `ret`: `PrefixLockL4.Lk` is inhabited at
`@main` after its callee has returned (callers back to `[]`), resumed through the `ResumeOK` cell
that `PrefixLockLkPostCall` only built. The program is the corpus file
`call_ctl.ll` (`@f` returns `i32 7`; `@main` calls it, discards `%r` and returns `0`).

* `callCtl_lockAt_main0`: `LockAt` at `call_ctl.ll`'s real `@main` entry, every oracle, from
  `PrefixLockLkExamples.lockAt_main0_realV` (`lockAt_main0_real` that also exports the entry's
  `VPre`, used here for `genvInj_of_vpre`).
* `callCtl_lk_postret` (**instance**): for every oracle `o`, the call `%r = call i32 @f()` is taken
  by `call_step4_defX_alt4` to the callee entry `x1` (one caller). `x1` is identified with `@f`'s
  entry by `vstep_call_shape`, `vstep_call_real` (the call's function value is `@f`'s binding) and
  `genvInj_of_vpre`. At `x1`, `ret_step4X_gen` gives the return alternative (UB is refuted because
  `@f`'s segment reaches `Ret`; the jump, call and excused alternatives are impossible at a `ret`
  with empty code). The call's `call_sim` then gives `x2` with `VStep4 x1 x2`, `x2.callers = []`
  and `R_F4X` at `x2`, and fact 2 is `restL_call_resumeK'` followed by `restL_ret_resume`. Nothing
  is assumed.
* `not_R_F4X_calleeFrame` (**mutation**): the frame data matter. The resumed `@main` segments at
  `x2`, paired with the position that keeps the callee's frame `x1.top` instead of popping it, are
  not in `R_F4X` for any `μ`: `SegAt` reads the block map off the top frame, and `@f`'s differs from
  `@main`'s (`bmap_ne`). `callCtl_lk_postret` states it at the instance. It is distinct from
  `PrefixLockResumeMut`'s mutations (continuation and caller position).

Standard axioms only; no `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.PrefixLockLkPostRet

open Equiv.Corr (CorrWith FnWit VDef)
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG

section lowerCallCtl
open Equiv Equiv.Corr Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
open Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs Vellvm.Syntax.RawIdMaps

/-- `call_ctl.ll` (Vellvm, unlowered). -/
def callCtlP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/d0041/call_ctl.v.ast"
/-- `call_ctl.ll`, lowered (Vellvm). -/
def callCtlV : VProg := vellvm_prog% "fixtures/d0041/call_ctl.v.ast"
/-- `call_ctl.ll` (LLVM2Lean). -/
def callCtlM : LLVM2Lean.IR.Module := ll_file% "fixtures/d0041/call_ctl.ll"

theorem tI (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
theorem tP (env) (t) : typ_to_dtyp env (TYPE_Pointer t) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
theorem tF (env) (r ps va) : typ_to_dtyp env (TYPE_Function r ps va) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]

set_option maxRecDepth 10000 in
theorem lower_callCtl : lower callCtlP = callCtlV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "f")) (callee_attrs callCtlP) = some ([], []) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs callCtlP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs callCtlP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, callCtlP, callCtlV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in,
    List.any_nil, List.filter_cons, tI, tP, tF, Equiv.Corr.typ_to_dtyp_Array]
end lowerCallCtl

theorem inF4_callCtl : Equiv.Fragment.InF4 callCtlP := by decide +kernel
theorem scalarParams_callCtl : Equiv.Corr.scalarParamsD callCtlP = true := by decide +kernel
theorem corrP_callCtl : Equiv.Corr.CorrP callCtlP callCtlM :=
  ⟨lower_callCtl ▸ Equiv.Corr.corr?_sound' (by decide +kernel), Equiv.Corr.protoRel?_sound (by decide +kernel)⟩

/-- The checker's witnesses for `call_ctl.ll`. -/
def callCtlW : List FnWit :=
  match Equiv.Corr.inferWits callCtlV callCtlM with
  | .ok ws => ws
  | .error _ => []

theorem corrWith_callCtl : CorrWith callCtlW callCtlV callCtlM :=
  Equiv.Corr.corrWith?_sound (by
    have h : (Equiv.Corr.corrWith? callCtlW callCtlV callCtlM).toBool = true := by decide +kernel
    revert h; cases Equiv.Corr.corrWith? callCtlW callCtlV callCtlM <;> simp [Except.toBool])


/-! ## `@main`'s entry -/

section entry
open ITree Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr LLVM2Lean.IR FVM
open Equiv.Whole.GlueF3 (mainPos0)
open Equiv.Whole.UBFreePrefixLockProofF4 (LockAt R_F4X)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

theorem defs_length : callCtlV.m_definitions.length = 2 := by decide +kernel
theorem funcs_size : callCtlM.funcs.size = 2 := by decide +kernel

/-- Vellvm's `@f` (definition `0`). -/
def fDef : VDef := callCtlV.m_definitions[0]'(by rw [defs_length]; decide)
/-- Vellvm's `@main` (definition `1`). -/
def mainDef : VDef := callCtlV.m_definitions[1]'(by rw [defs_length]; decide)
/-- LLVM2Lean's `@main` (function `1`). -/
def mainFn : Func := callCtlM.funcs[1]'(by rw [funcs_size]; decide)

theorem defs_eq : callCtlV.m_definitions = [fDef, mainDef] := by
  apply List.ext_getElem (by rw [defs_length]; rfl)
  intro i h1 h2
  match i, h2 with
  | 0, _ => rfl
  | 1, _ => rfl

theorem mainDef_get : callCtlV.m_definitions[1]? = some mainDef := List.getElem?_eq_getElem _
theorem mainFn_get : callCtlM.funcs[1]? = some mainFn := Array.getElem?_eq_getElem _

/-- `@main`'s only block. -/
def mb0 : block dtyp := (blks (df_instrs mainDef))[0]!
/-- `@f`'s only block. -/
def fb0 : block dtyp := (blks (df_instrs fDef))[0]!

theorem mb0_find : RM.find (init (df_instrs mainDef)) (ocfg_map (blks (df_instrs mainDef))) = some mb0 := rfl

/-- **`LockAt` at `call_ctl.ll`'s `@main` entry**, every oracle, with the entry's `VPre`. -/
theorem callCtl_lockAt_main0 (o : Orc) :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (fv : dvalue) (pa : ptr) (s0 : FusedS)
      (σ2 : state) (va : ptr),
      TauTo (Equiv.Whole.runV callCtlP)
        (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv (mainArgs pa)) s0) mainK) ∧
      Equiv.Ops.MemInvInitF4.VPre callCtlV s0 ∧
      LockAt callCtlV callCtlW callCtlM F s0.2.2 o 1 (pure []) (mainPos0 mainDef mb0 s0 σ2 va) := by
  have h := Equiv.Whole.PrefixLockLkExamples.lockAt_main0_realV callCtlP callCtlM inF4_callCtl
    scalarParams_callCtl corrP_callCtl callCtlW (lower_callCtl ▸ corrWith_callCtl) mainDef 1 mainFn
    (by rw [lower_callCtl]; exact mainDef_get)
    (by rw [lower_callCtl]; exact List.mem_of_getElem? mainDef_get)
    (by rw [lower_callCtl]; decide +kernel) (by decide +kernel) (by rw [lower_callCtl]; decide +kernel)
    (by decide +kernel) mainFn_get (by decide +kernel) mb0 mb0_find (by decide +kernel) (by decide +kernel)
    (by decide +kernel) o
  rw [lower_callCtl] at h
  obtain ⟨F, fv, pa, s0, σ1, σ2, va, h1, -, -, -, hVP, h5⟩ := h
  exact ⟨F, fv, pa, s0, σ2, va, h1, hVP, h5⟩


theorem inF4D_callCtl : Equiv.Corr.f4frD? false callCtlV = true := by
  have h := Equiv.Corr.lower_F4 callCtlP inF4_callCtl
  rw [lower_callCtl] at h; exact h

theorem inF4L_callCtl : Equiv.Corr.InF4L callCtlM :=
  Equiv.Corr.inF4L_of_corrP (lower_callCtl ▸ inF4D_callCtl) inF4_callCtl scalarParams_callCtl corrP_callCtl

theorem fb0_find : RM.find (init (df_instrs fDef)) (ocfg_map (blks (df_instrs fDef))) = some fb0 := rfl

/-- `@main`'s and `@f`'s block maps differ (`@main`'s block has one instruction, `@f`'s none). -/
theorem bmap_ne : ocfg_map (blks (df_instrs mainDef)) ≠ ocfg_map (blks (df_instrs fDef)) := by
  intro h
  have := congrArg (fun r => (RM.find (Anon 0) r).map (fun b => b.blk_code.length)) h
  revert this; decide +kernel

end entry


/-! ## `Lk` after the callee's `ret` -/

section postret
open ITree Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr LLVM2Lean.IR FVM
open Equiv.Whole.GlueF3 (mainPos0)
open Equiv.Whole.RunHypF3 (FTab VPos VStep RunsTo)
open Equiv.Whole.GlueF4 (VStep4 VSteps4)
open Equiv.Whole.UBFreePrefixLockProofF4 (LockAt R_F4X)
open Equiv.Whole.PrefixLockL4 (Lk ResumeOK resumeK)
open Equiv.Bridge (MemMap)
open Equiv.Whole.GlueF1 (SegV SegL)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option maxHeartbeats 1000000

/-- `@main`'s call `%r = call i32 @f()`. -/
def callF : instr_id × instr dtyp :=
  (IId (Name (string% "r")), INSTR_Call (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Global (Name (string% "f"))))
    [] [] [])

theorem ok_callF : Equiv.Corr.instrOkD4 false [Name (string% "f")] [] [] false callF = true := by
  decide +kernel

theorem mb0_code : ∃ md, mb0.blk_code = [(callF, md)] := ⟨_, rfl⟩
theorem fb0_code : fb0.blk_code = [] := rfl
theorem fb0_term : ∃ md, fb0.blk_term = ((IVoid 0, TERM_Ret (DTYPE_Base (DTYPE_I 32),
    EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.uint.D7 Decimal.uint.Nil))))), md) := ⟨_, rfl⟩

/-- **Mutation: the callee's frame not popped.** At `call_ctl.ll`, a position whose top frame is
`@f`'s (block map `ocfg_map fDef`) is not in `R_F4X` with a segment of `@main` (block map
`ocfg_map mainDef`): `SegAt` reads the block map off the top frame, and the two differ
(`bmap_ne`). -/
theorem not_R_F4X_calleeFrame {F : FTab} {genv : rmap dvalue} {o : Orc} {μ : MemMap} {x : VPos}
    {cv : SegV} {cl : SegL} (hx : x.top.bmap = ocfg_map (blks (df_instrs fDef)))
    (hc : cv.bmap = ocfg_map (blks (df_instrs mainDef))) :
    ¬ R_F4X callCtlV callCtlW callCtlM F genv o μ x cv cl :=
  fun h => bmap_ne (hc.symm.trans (h.1.1.trans hx))

/-- **Instance.** At `call_ctl.ll`, every oracle `o`: from the callee entry `x1` (one caller) of
`@main`'s `call i32 @f()`, the `ret i32 7` step `x1 ⟶ x2` returns to `@main` (`x2.callers = []`)
and `Lk` holds at `x2`. The position is the reached one: the
statement exports Vellvm's real entry (`TauTo (runV callCtlP)` at `F`, `s0`, with `genv = s0.2.2`)
and the call step `mainPos0 ⟶ x1` (`VStep` and `VStep4`), so `x2` is two steps from the entry. -/
theorem callCtl_lk_postret (o : Orc) :
    ∃ (F : FTab) (genv : rmap dvalue) (x1 x2 : VPos),
      (∃ (fv : dvalue) (pa : ptr) (s0 : FusedS) (σ2 : state) (va : ptr),
        TauTo (Equiv.Whole.runV callCtlP)
          (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv (mainArgs pa)) s0) mainK) ∧
        genv = s0.2.2 ∧
        VStep callCtlV F (mainPos0 mainDef mb0 s0 σ2 va) x1 ∧
        VStep4 callCtlV F (mainPos0 mainDef mb0 s0 σ2 va) x1) ∧
      x1.callers.length = 1 ∧ VStep4 callCtlV F x1 x2 ∧ x2.callers = [] ∧
      Lk callCtlV callCtlW callCtlM F genv o 1 (pure []) x2 ∧
      ∃ (μ : MemMap) (cv : SegV) (cl : SegL), R_F4X callCtlV callCtlW callCtlM F genv o μ x2 cv cl ∧
        ∀ μ', ¬ R_F4X callCtlV callCtlW callCtlM F genv o μ' ⟨x1.top, x2.callers, x2.st, x2.log⟩ cv cl := by
  obtain ⟨F, fv, pa, s0, σ2, va, hTau, hVP, hLock⟩ := callCtl_lockAt_main0 o
  obtain ⟨μ, cv, cl, hR, evs, K, hK, hrun⟩ := hLock
  obtain ⟨hS, d, w, hH, hG, hGLog, hLib, hAM⟩ := hR
  have hM := hAM.elim (fun hA => RelF4.atBlock_mid4 _ _ _ _ _ _ hH hA) id
  obtain ⟨mdc, hmc⟩ := mb0_code
  have hcode : (mainPos0 mainDef mb0 s0 σ2 va).top.code = [(callF, mdc)] := hmc
  have hni : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
      (.EXP_Ident (.ID_Global (Name (string% "f"))) : exp dtyp) = none := by decide +kernel
  have hf : Name (string% "f") ∈ Equiv.Corr.defNamesD callCtlV := by decide +kernel
  obtain ⟨dt', cc, fv', args', kV, st1, dfg, b0', g, fng, vs, tys, s1, μ1, kL, -, -, -, -, -, -, -, -, -,
      hg, hok, hrn, hAr, hnr, hcl, hμ1, x1, ⟨hV1, hV14⟩, hlen, -, ⟨n, hR1⟩, hsim⟩ :=
    Equiv.Whole.PrefixLockCallStepX.call_step4_defX_alt4 callCtlV callCtlW callCtlM F _ o
      (Ss := VSteps4 callCtlV F) (S1 := VStep4 callCtlV F)
      (S0 := fun a b => VStep callCtlV F a b ∧ VStep4 callCtlV F a b)
      (fun h => VSteps4.single h) (fun h => h) (fun h1 h2 => ⟨h1, h2⟩) (fun h => VSteps4.genv_eq h)
      corrWith_callCtl inF4D_callCtl inF4L_callCtl hH hS hG hGLog hLib hM _ _ _ _ _ _ mdc [] hcode hni hf
  -- the callee entry `x1` is the real call's
  obtain ⟨s1z, dtz, ccz, fvz, argsz, kVz, dfgz, b0z, hpz, hdz, hlz, hbz, rfl⟩ :=
    Equiv.Whole.PrefixLockCallLegL4.vstep_call_shape hV1 hcode rfl
  -- `@f`'s binding in the entry's genv
  obtain ⟨fvf, hlf, -⟩ := hH.2.2.2.2.2.2.2 fDef (by rw [defs_eq]; simp)
  have hpr : Equiv.Whole.VNormRunner.CallPrem F
      (denote_instr (callF, mdc) (mainPos0 mainDef mb0 s0 σ2 va).top.va)
      (mainPos0 mainDef mb0 s0 σ2 va).st (DTYPE_Base (DTYPE_I 32)) (anns_cconv []) fvf
      (Equiv.Sim.Call.callArgs [] []) _ (mainPos0 mainDef mb0 s0 σ2 va).st :=
    fun r _ k => Equiv.Sim.Call.VRun_call_to_event r _ _ _ [] [] mdc _
      Equiv.Whole.ExamplesRunF1Recurse.hint_f rfl rfl k _ [] fvf rfl hlf
  obtain ⟨-, -, rfl, -, -⟩ := Equiv.Whole.VNormRunner.vstep_call_real hpz hpr
    (Equiv.Whole.VNormRunner.nwalkOneCall_call_instr F ok_callF _ _ _)
  have hinj := Equiv.Whole.EntryPinReal.genvInj_of_vpre inF4_callCtl corrP_callCtl
    (by rw [lower_callCtl]; decide +kernel) (by rw [lower_callCtl]; decide +kernel)
    (df := mainDef) (by rw [lower_callCtl]; exact List.mem_of_getElem? mainDef_get) (by decide +kernel)
    (by rw [lower_callCtl]; exact hVP)
  rw [lower_callCtl] at hinj
  have hfm : fDef ∈ callCtlV.m_definitions := by rw [defs_eq]; simp
  have hnm := hinj dfgz hdz fDef hfm _ hlz hlf
  obtain rfl : dfgz = fDef := by
    rw [defs_eq] at hdz
    rcases List.mem_cons.1 hdz with h | h
    · exact h
    · rw [List.mem_singleton.1 h] at hnm; exact absurd hnm (by decide +kernel)
  obtain rfl : b0z = fb0 := Option.some.inj (hbz.symm.trans fb0_find)
  -- the callee's `ret i32 7`
  obtain ⟨mdt, hft⟩ := fb0_term
  have hjt : ∃ v, ∀ (va' : Option ptr) (cs : List Equiv.Whole.RunHypF3.VCaller) (st : FusedS) lg,
      RunsTo F (denote_terminator
        (⟨Equiv.Whole.RunHypF3.entryFrm fDef fb0 va', cs, st, lg⟩ : VPos).top.term) st (.inr v) st := by
    obtain ⟨v, hv⟩ : ∃ v, ∀ l g, Equiv.Sim.TermF4.atomValT4 l g (some (DTYPE_Base (DTYPE_I 32)))
        (EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.uint.D7 Decimal.uint.Nil)))) = some v :=
      ⟨_, fun _ _ => rfl⟩
    refine ⟨v, fun va' cs st lg => ?_⟩
    show RunsTo F (denote_terminator fb0.blk_term) _ _ _
    rw [hft]; exact Equiv.Whole.ResumeMemLogExamples.runsTo_ret F _ _ _ _ _ _ (hv _ _)
  obtain ⟨v7, hjt⟩ := hjt
  rcases Equiv.Whole.PrefixLockRetStepX.ret_step4X_gen callCtlV callCtlW callCtlM F _ o corrWith_callCtl
      inF4D_callCtl (Ss := fun a b => a = b) (R := fun _ _ _ _ => False) hR1 fb0_code (hjt _ _ _ _) rfl with
    ⟨v1, w1, st', s', μ', -, hRF, hst2, hcl', hFB, hle, hvr, hMF, hSK, hFK, hkeep, hAF, y, rfl, -, -,
      hyruns, -, hLM, hSL, hAI, hlogK⟩ |
    ⟨msg, msg', s', hub, -⟩ |
    ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hF⟩ |
    ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      x1', rfl, hlen', -⟩ |
    ⟨y, rfl, -, hbad⟩
  rotate_left
  · -- no UB: the callee's segment returns `ret i32 7`
    exfalso
    have hU := hub (VRunner (mcfg_ctx F) Unit) rfl (memUbLaw_VRunner _ _) (intrUbLaw_VRunner _ _)
      (fun _ => Ret ())
    have hA := hR1.1.2.2 (VRunner (mcfg_ctx F) Unit) rfl (fun _ => Ret ())
    have hB := hjt (some (callVa s1z)) [] (callSt s1z fDef argsz) (fun _ => none)
      (VRunner (mcfg_ctx F) Unit) rfl (fun _ => Ret ())
    dsimp only [Equiv.Whole.RunHypF3.entryFrm] at hA hB
    rw [fb0_code, denote_code_nil, bind_ret_l] at hA
    have hR := hA.trans hB
    simp only [VRunner, VRun_ret] at hR hU
    obtain ⟨X, e, k, hk⟩ := Equiv.Whole.GlueExamples.raiseUB_vis (T := FusedS × Unit) msg
    rw [hk] at hU
    exact Equiv.Whole.GlueExamples.TauTo_ret_vis hR hU
  · exact hF.elim
  · exact absurd hlen' (by simp)
  · exact absurd hbad (Equiv.Whole.PrefixLockRetLeg.not_bad_nil fb0_code)
  -- resume `@main` through the call's `call_sim`
  obtain ⟨fm0, hfm0⟩ := hRF.1
  obtain ⟨x2, hS4, hx2c, -, n', -, hRX2⟩ :=
    hsim μ' v1 w1 st' fm0 s' _ hle hvr (VSteps4.refl _) rfl fb0_code hyruns hfm0 hRF.2 hst2 hFB hAF
      (hMF fm0 hfm0) hSK hFK hkeep (Equiv.Whole.RunHypF3.LogExt.refl _) hLM hSL hAI hlogK
  have hrest : Equiv.Whole.GlueF1.restL callCtlM o
      (Equiv.Whole.GlueF4.entryL4 callCtlM o g fng vs s1 n) = .ret [] (.ok (.ret w1), s') := by
    unfold Equiv.Whole.GlueF1.restL; exact (congrArg (· >>= _) (hcl' _)).trans rfl
  refine ⟨F, _, _, x2, ⟨fv, pa, s0, σ2, va, hTau, rfl, hV1, hV14⟩, rfl, hS4, hx2c, ⟨μ', _, _, evs, K, hRX2, hK, ?_, ?_⟩, μ', _, _, hRX2,
    fun μ'' => not_R_F4X_calleeFrame rfl (hS.1.trans rfl)⟩
  · rw [hrun, Equiv.Whole.PrefixLockLkPostCall.restL_call_resumeK' callCtlM o hcl n
      (Equiv.Whole.GlueF3.callL_eqR callCtlM o n hg hok hrn hAr hnr) K hK,
      Equiv.Whole.PrefixLockRetLeg.restL_ret_resume callCtlM o cl hrest n' K, FVM.T.prepend_nil]
  · rw [hx2c]; trivial

end postret

end Equiv.Whole.PrefixLockLkPostRet
