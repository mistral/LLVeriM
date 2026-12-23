import Equiv.Whole.Defs
import Equiv.Corr.Literal
import Equiv.Corr.Fragment
import Equiv.Sim.VInstr
import Equiv.Sim.VCfg
import Equiv.Sim.VFreeze
import Equiv.Sim.VVarargs
import Equiv.Sim.VExamples
import Equiv.Sim.LExamples

/-!
# Rule-6 examples for E1 and E2 on the real `runV`/`runL`

Examples that show `E1` and `E2` (`Equiv/Whole/Defs.lean`) are not trivially true.

* (b) `ret.ll`: `E1_ret` (both return `i32 42` under every oracle) and the mutation
  `not_agree_43` (`ret 43` would not agree).
* (a) `freezepoison.ll` (`%f = freeze i32 poison; and i32 %f, 7`): `not_inF0_frz` (it is not in
  F0), `E2_frz` (at `Orc.zero` both return `i32 0`) and `not_E1_frz` (under `orc1` LLVM2Lean
  returns `i32 1`, Vellvm `i32 0`). This is D-0037's cause, on the real `runV`/`runL`.
* Both lie inside the flagship theorems' hypotheses: `ret_in_F0`
  (`InF0`, `CorrP`, `E1`) and `frz_in_F0fr` (`InF0fr`, `¬ InF0`, `CorrP`, `E2`, `¬ E1`), so `¬ E1` is an
  in-fragment witness that `equiv_F0fr` cannot be strengthened to `E1`.
* The generic Vellvm `freeze poison` lemmas (any `dtyp`) are in `Equiv/Sim/VFreeze.lean`.
-/

namespace Equiv.Whole.ExamplesRun

/-! ## Vellvm on `ret.ll` -/

section V
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation Vellvm.Semantics.Handlers.Intrinsics
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal Vellvm.Syntax.RawIdMaps Vellvm.Syntax.ModuleRefs
open Equiv.Sim Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

def retP : Equiv.Fragment.Prog :=
  vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/ret.ll.v.ast"


/-- `retP`'s converted `mcfg`, as Vellvm's `interpreter_gen` makes it. -/
def retQ : mcfg dtyp := convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS retP))
/-- Its `@main`. -/
def retDf : definition dtyp (cfg dtyp) := retQ.m_definitions[0]!

set_option maxRecDepth 10000 in
theorem retQ_defs : retQ.m_definitions = [retDf] ∧ retQ.m_globals = [] ∧ retQ.m_declarations = [] := by
  simp [retDf, retQ, retP, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, defines_decl, flip, decl_defined_in,
    mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp, typ_to_dtyp_base_option,
    cfg_of_definition, init_of_definition, annotate_indirectbr, Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of, declarations_of, globals_of, type_defs_of, ft_exp, ft_metadata]

/-- `retP`'s block, `entry`. -/
def retB : block dtyp := (blks (df_instrs retDf))[0]!

set_option maxRecDepth 10000 in
theorem retDf_facts : df_args retDf = [] ∧ blks (df_instrs retDf) = [retB] ∧ init (df_instrs retDf) = blk_id retB ∧
    blk_id retB = Name (string.ofString "entry") ∧ blk_phis retB = [] ∧
    dc_name (df_prototype retDf) = Name (string.ofString "main") ∧
    dc_param_attrs (df_prototype retDf) = ([], []) ∧ dc_attrs (df_prototype retDf) = [] ∧
    dc_annotations (df_prototype retDf) = [] := by
  simp [vstr, retB, retDf, retQ, retP, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, defines_decl, flip, decl_defined_in,
    mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp, typ_to_dtyp_base_option,
    cfg_of_definition, init_of_definition, annotate_indirectbr, Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of, declarations_of, globals_of, type_defs_of, ft_exp, ft_metadata]

set_option maxRecDepth 10000 in
theorem retB_code : ∃ md md', blk_code retB = [((IId (Name (string.ofString "a")), INSTR_Op (OP_IBinop (ibinop.Add false false) (DTYPE_Base (DTYPE_I 32))
      (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0.D4))) (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D2))))), md)] ∧
    blk_term retB = ((IVoid 0, TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string.ofString "a"))))), md') := by
  simp [vstr, retB, retDf, retQ, retP, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, defines_decl, flip, decl_defined_in,
    mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp, typ_to_dtyp_base_option,
    cfg_of_definition, init_of_definition, annotate_indirectbr, Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of, declarations_of, globals_of, type_defs_of, ft_exp, ft_metadata]

/-- A one-key block map or local environment finds its key. -/
theorem find_add1 {V : Type _} (k : raw_id) (v : V) (hk : RM.cmp k k = .eq) :
    RM.find k (RM.add k v RM.empty) = some v := by
  simp only [RM.find, RM.add, RM.empty, Std.TreeMap.get?, Std.TreeMap.insert, Std.TreeMap.empty,
    Std.DTreeMap.Const.get?, Std.DTreeMap.insert, Std.DTreeMap.empty,
    Std.DTreeMap.Internal.Impl.insert, Std.DTreeMap.Internal.Impl.empty, Std.DTreeMap.Internal.Impl.Const.get?, hk]

/-- `ret.ll`'s instruction: `add i32 40, 2` is `42`. -/
theorem retB_add (l : Vellvm.Semantics.Handlers.local_env) :
    opVal l (OP_IBinop (ibinop.Add false false) (DTYPE_Base (DTYPE_I 32))
      (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0.D4))) (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D2)))) =
      some (Vellvm.Semantics.EOU.raise_ret (DVALUE_Base (DVALUE_I 32 (Integers.repr 32 42)))) := by
  rfl

set_option maxRecDepth 10000 in
/-- `retP` has no `#N`/`!N` reference, so the Lean interpreter's `link_all` leaves it unchanged. -/
theorem retP_linked : link_all [retP] [] = retP := by
  simp [retP, link_all, resolve_module_refs, metadata_defs,
    attribute_groups, callee_attrs, resolve_definition, expand_declaration, resolve_block,
    expand_fn_attrs, resolve_metadata_list, resolve_instr, resolve_terminator, resolve_metadata,
    link, PREDEFINED_FUNCTIONS, defines_decl, flip, decl_defined_in]

/-- **Vellvm on `ret.ll`**: `main` returns `i32 42`. -/
theorem obs_retP : ObsV (runV retP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 42)))) := by
  have hrun : runV retP = interpreter [string.ofString "todo"] retP := by
    unfold runV; rw [retP_linked]; simp only [vstr]
  rw [hrun]
  obtain ⟨ha, hbl, hi, hid, hph, hn, hpa, hat, han⟩ := retDf_facts
  obtain ⟨md, md', hc, ht⟩ := retB_code
  refine obs_main0 retP retQ retDf rfl retQ_defs.2.1 retQ_defs.2.2 retQ_defs.1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ ?_
  · exact hn
  · simp [mcfg_block_addresses, retQ_defs.2.1, retQ_defs.1, hbl, block_block_addresses, hc, ht, instr_block_addresses, term_block_addresses, exp_block_addresses, hph, texps_block_addresses]
  · simp [han]; decide
  · simp [hpa]
  · simp [hpa]
  · simp [hat]
  · exact ha
  · intro F s σ2 va f' _ _ _ hf'
    refine ⟨withLocals (callStV s σ2 []) (Maps.add (Name (string.ofString "a")) (DVALUE_Base (DVALUE_I 32 (Integers.repr 32 42))) (locals (callStV s σ2 []))), f', ?_, hf', rfl⟩
    intro T K
    have h := Run_cfg_ret (excRunner (VRunner (mcfg_ctx F) T) K) (ocfg_map (blks (df_instrs retDf))) (df_instrs retDf) (some va)
      (callStV s σ2 []) (withLocals (callStV s σ2 []) (Maps.add (Name (string.ofString "a")) (DVALUE_Base (DVALUE_I 32 (Integers.repr 32 42))) (locals (callStV s σ2 [])))) (DVALUE_I 32 (Integers.repr 32 42)) ?_ Ret
    · simpa [excRunner, VRunner, bind_ret_r] using h
    · intro K'
      refine Run_ocfg_ret _ _ _ _ _ retB ?_ _ _ _ ?_ K'
      · rw [hbl, hi]
        simp only [ocfg_map, List.foldr]
        rw [hid]
        exact find_add1 _ _ (by decide +kernel)
      · intro k
        refine block_step _ retB _ _ _ [] (Maps.add (Name (string.ofString "a")) (DVALUE_Base (DVALUE_I 32 (Integers.repr 32 42))) (locals (callStV s σ2 []))) _ _ (by rw [hph]; rfl) ?_ ?_ k
        · rw [hc]
          simp only [codeLocals, instrLocals, retB_add]
          rfl
        · intro k'
          rw [ht]
          exact VRun_term_ret _ _ _ _ _ k' _ _ (find_add1 _ _ (by decide +kernel))


end V

/-! ## LLVM2Lean on `ret.ll` -/

section L
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Sim.L Equiv.Sim.L.Examples

def retM : LLVM2Lean.IR.Module :=
  ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/ret.ll"

theorem start_retM : startL retM "ret.ll" = some (0, pure []) := by
  simp [startL, mainIdx, mainArgsL, retM]; rfl

theorem runL_of_call {m : Module} {f : FnId} {o : Orc} {l : List Event} {s₁ s₂ : St} {v : Val}
    (hi : haveI : Who := Who.main
      (initModule m : M Unit).run o St.init = .ret [] (.ok (), s₁))
    (hc : haveI : Who := Who.main
      (Module.call {} m ⟨.fn f, [], [], {}⟩).run o s₁ = .ret l (.ok (.ret v), s₂))
    (hh : s₂.atexit.handlers = []) :
    runL m f (pure []) o =
      .ret l (.ok (.ret v), s₂.setAtexit { s₂.atexit with exiting := true }) := by
  letI : Who := Who.main
  unfold runL runSetup mainSetupG
  rw [bind_assoc, SemM.run_bind, hi]
  simp only [T.ret_bind, T.prepend_nil, pure_bind]
  rw [runM_call_rootStack, SemM.run_bind, hc]
  simp only [T.ret_bind]
  rw [runM_rootStack_ret {} m v o hh]
  simp only [T.prepend_ret, List.append_nil, T.map_ret]
  rfl


theorem ret_body [Who] (cfg : SemCfg) (call : CallTarget → M Ret) :
    fnBody cfg retM call 0 retM.funcs[0] (0, #[]) =
      termB cfg retM call 0 retM.funcs[0] #[.int 32 (.val 42#32)] (.ret (some (.loc 0))) := by
  rw [fnBody_insts (b := retM.funcs[0].blocks[0]) rfl]
  simp [retM, instsB, stepI, IR.execK, Inst.exec, liftM, monadLift, MonadLift.monadLift, IBinOp.run,
    IBinOp.ubDec, IBinOp.isDiv, IBinOp.isSDiv, IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits,
    PVal.poisonIf]

theorem call_ret [Who] (o : Orc) (s₁ : St) (ha : s₁.active = []) :
    ∃ s₂, (Module.call {} retM ⟨.fn 0, [], [], {}⟩).run o s₁ =
      .ret [] (.ok (.ret (.int 32 (.val 42))), s₂) ∧ s₂.atexit = s₁.atexit := by
  rw [run_call_fn (fn := retM.funcs[0]) rfl rfl (by simp [ha]) (by simp [FrameRoom])]
  obtain ⟨m', hp⟩ : ∃ m', (enterSt {} 0 (retM.funcs[0].attrs.meet {}) s₁).mem.popFrame = .ok m' := by
    simp [enterSt, pushMem, Mem.popFrame]
  have hb := run_blockStep_ret (cfg := {}) (m := retM) (call := Module.call {} retM) (f := 0)
    (fn := retM.funcs[0]) (ρ := #[.int 32 (.val 42#32)]) (op := .loc 0) (v := .int 32 (.val 42)) (o := o)
    (s := enterSt {} 0 (retM.funcs[0].attrs.meet {}) s₁)
    (s₁ := enterSt {} 0 (retM.funcs[0].attrs.meet {}) s₁) rfl (run_leaveU_ret rfl rfl rfl rfl rfl hp)
  refine ⟨_, run_runBM_ret (s' := ((StG.setMem (enterSt {} 0 (retM.funcs[0].attrs.meet {}) s₁) m').setActive
      (StG.setMem (enterSt {} 0 (retM.funcs[0].attrs.meet {}) s₁) m').active.tail).setActs
      (StG.setMem (enterSt {} 0 (retM.funcs[0].attrs.meet {}) s₁) m').acts.tail) ?_, ?_⟩
  · rw [ret_body]; exact hb
  · rfl


theorem runL_ret (o : Orc) : Equiv.ObsL (runL retM 0 (pure []) o) = .fin {} (.ret (.int 32 (.val 42))) := by
  letI : Who := Who.main
  obtain ⟨s₁, hi, hh, ha⟩ := init_quiet (m := retM) rfl rfl o
  obtain ⟨s₂, hc, hx⟩ := call_ret o s₁ ha
  exact ObsL_of_ret (runL_of_call hi hc (by rw [hx]; exact hh)) rfl


end L

/-! ## E1 on `ret.ll`, and a mutation -/

section E
open Vellvm.Semantics.DynamicValues Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Bridge (PtrMap ValRel)
attribute [local instance] IPZ IPZTheory

/-- Vellvm's `i32 42` and LLVM2Lean's `i32 42` are related by `RetRel`. -/
theorem retRel_42 (ι : PtrMap) :
    RetRel ι (DVALUE_Base (DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 42))) (.int 32 (.val 42)) :=
  ValRel.int (ι := ι) 32 (Vellvm.Numeric.Integers.repr 32 42)

/-- **E1 holds on `ret.ll`**, for every oracle: both return `i32 42`. -/
theorem E1_ret (ι : PtrMap) : E1 ι retP retM "ret.ll" :=
  ⟨0, pure [], start_retM, _, obs_retP, fun o => by rw [runL_ret]; exact ⟨rfl, retRel_42 ι⟩⟩

/-- **Mutation**: LLVM2Lean returning `i32 43` would not agree with Vellvm's observation. -/
theorem not_agree_43 (ι : PtrMap) :
    ¬ Agree (RetRel ι) (.fin {} (.ret (DVALUE_Base (DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 42)))))
      (.fin {} (.ret (LLVM2Lean.IR.Val.int 32 (.val 43)))) := by
  rintro ⟨-, h⟩
  have h' : RetRel ι (DVALUE_Base (DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 42))) (.int 32 (.val 43)) := h
  generalize hw : (LLVM2Lean.IR.Val.int 32 (.val 43)) = w at h'
  cases h' with
  | int => exact absurd hw (by decide)

end E

/-! ## `freezepoison.ll`: E2 holds, E1 fails

Vellvm's `draw` handler freezes `poison` to the type's default value (`0`), whatever the run.
LLVM2Lean's `freeze` takes an internal choice: at `Orc.zero` it is `0`, so E2 holds, but under
`orc1` (every internal choice answers 1) `main` returns `1 & 7 = 1`, so E1 fails. -/

section VF
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation Vellvm.Semantics.Handlers.Intrinsics
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal Vellvm.Syntax.RawIdMaps Vellvm.Syntax.ModuleRefs
open Equiv.Sim Equiv.Sim.VInstr Equiv.Sim.VFreeze
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

def frzP : Equiv.Fragment.Prog :=
  vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/freezepoison.ll.v.ast"
def frzQ : mcfg dtyp := convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS frzP))
def frzDf : definition dtyp (cfg dtyp) := frzQ.m_definitions[0]!
def frzB : block dtyp := (blks (df_instrs frzDf))[0]!

set_option maxRecDepth 10000 in
theorem frzQ_defs : frzQ.m_definitions = [frzDf] ∧ frzQ.m_globals = [] ∧ frzQ.m_declarations = [] := by
  simp [frzDf, frzQ, frzP, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, defines_decl, flip, decl_defined_in,
    mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp, typ_to_dtyp_base_option,
    cfg_of_definition, init_of_definition, annotate_indirectbr, Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of, declarations_of, globals_of, type_defs_of, ft_exp, ft_exp.ftexp, ft_metadata]

set_option maxRecDepth 10000 in
theorem frzDf_facts : df_args frzDf = [] ∧ blks (df_instrs frzDf) = [frzB] ∧ init (df_instrs frzDf) = blk_id frzB ∧
    blk_id frzB = Name (string.ofString "entry") ∧ blk_phis frzB = [] ∧
    dc_name (df_prototype frzDf) = Name (string.ofString "main") ∧
    dc_param_attrs (df_prototype frzDf) = ([], []) ∧ dc_attrs (df_prototype frzDf) = [] ∧
    dc_annotations (df_prototype frzDf) = [] := by
  simp [vstr, frzB, frzDf, frzQ, frzP, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, defines_decl, flip, decl_defined_in,
    mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp, typ_to_dtyp_base_option,
    cfg_of_definition, init_of_definition, annotate_indirectbr, Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of, declarations_of, globals_of, type_defs_of, ft_exp, ft_exp.ftexp, ft_metadata]

set_option maxRecDepth 10000 in
theorem frzB_code : ∃ md1 md2 md', blk_code frzB =
      [((IId (Name (string.ofString "f")), INSTR_Op (OP_Freeze (DTYPE_Base (DTYPE_I 32), EXP_Poison))), md1),
       ((IId (Name (string.ofString "r")), INSTR_Op (OP_IBinop ibinop.And (DTYPE_Base (DTYPE_I 32))
          (EXP_Ident (ID_Local (Name (string.ofString "f")))) (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D7))))), md2)] ∧
    blk_term frzB = ((IVoid 0, TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string.ofString "r"))))), md') := by
  simp [vstr, frzB, frzDf, frzQ, frzP, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, defines_decl, flip, decl_defined_in,
    mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp, typ_to_dtyp_base_option,
    cfg_of_definition, init_of_definition, annotate_indirectbr, Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of, declarations_of, globals_of, type_defs_of, ft_exp, ft_exp.ftexp, ft_metadata]

theorem find_add2 {V : Type _} (k k' : raw_id) (v v' : V) (hk : RM.cmp k k = .eq) (hk' : RM.cmp k k' = .gt) :
    RM.find k (RM.add k v (RM.add k' v' RM.empty)) = some v := by
  simp only [RM.find, RM.add, RM.empty, Std.TreeMap.get?, Std.TreeMap.insert, Std.TreeMap.empty,
    Std.DTreeMap.Const.get?, Std.DTreeMap.insert, Std.DTreeMap.empty,
    Std.DTreeMap.Internal.Impl.insert, Std.DTreeMap.Internal.Impl.empty, hk']
  simp only [Std.DTreeMap.Internal.Impl.balanceR, Std.DTreeMap.Internal.Impl.Const.get?, hk, hk']

/-- `freezepoison.ll`'s `and i32 %f, 7`, with `%f = 0`. -/
theorem frz_and (l : Vellvm.Semantics.Handlers.local_env)
    (hl : Maps.lookup (Name (string.ofString "f")) l = some (DVALUE_Base (DVALUE_I 32 (Integers.repr 32 0)))) :
    opVal l (OP_IBinop ibinop.And (DTYPE_Base (DTYPE_I 32))
          (EXP_Ident (ID_Local (Name (string.ofString "f")))) (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D7)))) =
      some (Vellvm.Semantics.EOU.raise_ret (DVALUE_Base (DVALUE_I 32 (Integers.repr 32 0)))) := by
  simp only [opVal, atomVal, hl]
  rfl

theorem default_i32 : default_dvalue_of_dtyp (DTYPE_Base (DTYPE_I 32)) =
    Vellvm.Semantics.EOU.raise_ret (DVALUE_Base (DVALUE_I 32 (Integers.repr 32 0))) := by
  rw [default_dvalue_of_dtyp]; rfl

/-- **`%id = freeze dt poison`** inside a callee's body: the local gets Vellvm's default value. -/
theorem excRun_freeze (F : Vellvm.Utils.IntMaps.IntMap function_denotation) {T : Type} (K : exc ⊕ dvalue → CFGtop T)
    (id : raw_id) (dt : dtyp) (md : List (metadata dtyp)) (va : Option _) (k : Unit → CFGtop dvalue) (s : FusedS) (v : dvalue)
    (he : dtyp_is_empty dt = false) (h : default_dvalue_of_dtyp dt = Vellvm.Semantics.EOU.raise_ret v) :
    TauTo ((excRunner (VRunner (mcfg_ctx F) T) K).run
        (ITree.bind (denote_instr ((IId id, INSTR_Op (OP_Freeze (dt, EXP_Poison))), md) va) k) s)
      ((excRunner (VRunner (mcfg_ctx F) T) K).run (k ()) (withLocals s (Maps.add id v (locals s)))) := by
  rw [denote_instr_op, bind_bind, denote_freeze_poison dt he, withCall_draw, bind_vis]
  refine (excRun_draw F K dt _ s v h).trans ?_
  simp only [bind_ret_l, lwrite_eq, bind_vis]
  exact ((excRunner (VRunner (mcfg_ctx F) T) K).write id v _ s)

/-- The value `0 : i32` in Vellvm. -/
abbrev v0 : dvalue := DVALUE_Base (DVALUE_I 32 (Integers.repr 32 0))

set_option maxRecDepth 10000 in
/-- `frzP` has no `#N`/`!N` reference, so the Lean interpreter's `link_all` leaves it unchanged. -/
theorem frzP_linked : link_all [frzP] [] = frzP := by
  simp [frzP, link_all, resolve_module_refs, metadata_defs,
    attribute_groups, callee_attrs, resolve_definition, expand_declaration, resolve_block,
    expand_fn_attrs, resolve_metadata_list, resolve_instr, resolve_terminator, resolve_metadata,
    link, PREDEFINED_FUNCTIONS, defines_decl, flip, decl_defined_in]

/-- **Vellvm on `freezepoison.ll`**: `main` returns `i32 0` (its `draw` handler freezes poison to 0). -/
theorem obs_frzP : ObsV (runV frzP) (.fin {} (.ret v0)) := by
  have hrun : runV frzP = interpreter [string.ofString "todo"] frzP := by
    unfold runV; rw [frzP_linked]; simp only [vstr]
  rw [hrun]
  obtain ⟨ha, hbl, hi, hid, hph, hn, hpa, hat, han⟩ := frzDf_facts
  obtain ⟨md1, md2, md', hc, ht⟩ := frzB_code
  refine obs_main0 frzP frzQ frzDf rfl frzQ_defs.2.1 frzQ_defs.2.2 frzQ_defs.1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ ?_
  · exact hn
  · simp [mcfg_block_addresses, frzQ_defs.2.1, frzQ_defs.1, hbl, block_block_addresses, hc, ht, instr_block_addresses,
      term_block_addresses, exp_block_addresses, hph, texps_block_addresses]
  · simp [han]; decide
  · simp [hpa]
  · simp [hpa]
  · simp [hat]
  · exact ha
  · intro F s σ2 va f' _ _ _ hf'
    let s0 := callStV s σ2 []
    let l1 := Maps.add (Name (string.ofString "f")) v0 (locals s0)
    let l2 := Maps.add (Name (string.ofString "r")) v0 l1
    refine ⟨withLocals s0 l2, f', ?_, hf', rfl⟩
    intro T K
    have h := Run_cfg_ret (excRunner (VRunner (mcfg_ctx F) T) K) (ocfg_map (blks (df_instrs frzDf))) (df_instrs frzDf) (some va)
      s0 (withLocals s0 l2) v0 ?_ Ret
    · simpa [excRunner, VRunner, bind_ret_r] using h
    · intro K'
      refine Run_ocfg_ret _ _ _ _ _ frzB ?_ _ _ _ ?_ K'
      · rw [hbl, hi]
        simp only [ocfg_map, List.foldr]
        rw [hid]
        exact find_add1 _ _ (by decide +kernel)
      · intro k
        rw [denote_block_eq, bind_bind]
        refine (VRun_phis _ _ _ _ s0 [] (by rw [hph]; rfl)).trans ?_
        rw [hc, denote_code_cons, bind_bind, bind_bind]
        refine (excRun_freeze F K _ _ md1 _ _ _ v0 (by simp [dtyp_is_empty]) default_i32).trans ?_
        rw [denote_code_cons, bind_bind]
        refine (VRun_instr_op _ _ _ md2 _ _ _ v0 (frz_and _ ?_)).trans ?_
        · simp only [locals_withLocals]
          exact find_add1 _ _ (by decide +kernel)
        · rw [denote_code_nil, bind_ret_l, ht, withLocals_withLocals]
          exact VRun_term_ret _ _ _ _ _ k _ _ (find_add2 _ _ _ _ (by decide +kernel) (by decide +kernel))


theorem not_inF0_frz : ¬ Equiv.Fragment.InF0 frzP := by decide +kernel

end VF

section L
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Sim.L Equiv.Sim.L.Examples

def frzM : LLVM2Lean.IR.Module :=
  ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/freezepoison.ll"

theorem start_frzM : startL frzM "freezepoison.ll" = some (0, pure []) := by
  simp [startL, mainIdx, mainArgsL, frzM]; rfl

theorem run_freeze_i32 [Who] (o : Orc) (s : St) :
    (freezeVal (Val.poisonOf (Ty.int 32)) : M Val).run o s =
      .ret [] (.ok (.int 32 (.val (BitVec.ofNat 32 (o.int (HasTicks.tick s .int))))), HasTicks.bump s .int) := by
  rfl

theorem frz_step [Who] (o : Orc) (s : St) :
    (blockStep (fnBody {} frzM (Module.call {} frzM) 0 frzM.funcs[0] (0, #[]))).run o s =
      (blockStep (termB {} frzM (Module.call {} frzM) 0 frzM.funcs[0]
          #[.int 32 (.val (BitVec.ofNat 32 (o.int (HasTicks.tick s .int)))),
            .int 32 (.val (BitVec.ofNat 32 (o.int (HasTicks.tick s .int)) &&& 7#32))]
          (.ret (some (.loc 1))))).run o (HasTicks.bump s .int) := by
  rw [fnBody_insts (b := frzM.funcs[0].blocks[0]) rfl]
  simp [frzM, instsB, stepI, IR.execK, Inst.exec]
  rw [run_bind_ret (run_freeze_i32 o s)]
  simp [IBinOp.run, IBinOp.ubDec, IBinOp.isDiv, IBinOp.isSDiv, IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits,
    PVal.poisonIf]

/-- `freezepoison.ll`'s `main`, called: it returns its first internal choice, truncated to 32 bits,
`and 7`. -/
theorem call_frz [Who] (o : Orc) (s₁ : St) (ha : s₁.active = []) :
    ∃ n s₂, (Module.call {} frzM ⟨.fn 0, [], [], {}⟩).run o s₁ =
      .ret [] (.ok (.ret (.int 32 (.val (BitVec.ofNat 32 (o.int n) &&& 7#32)))), s₂) ∧ s₂.atexit = s₁.atexit := by
  rw [run_call_fn (fn := frzM.funcs[0]) rfl rfl (by simp [ha]) (by simp [FrameRoom])]
  let s := enterSt {} 0 (frzM.funcs[0].attrs.meet {}) s₁
  obtain ⟨m', hp⟩ : ∃ m', (HasTicks.bump s .int).mem.popFrame = .ok m' := by
    simp [s, enterSt, pushMem, Mem.popFrame, HasTicks.bump]
  have hb := run_blockStep_ret (cfg := {}) (m := frzM) (call := Module.call {} frzM) (f := 0)
    (fn := frzM.funcs[0]) (ρ := #[.int 32 (.val (BitVec.ofNat 32 (o.int (HasTicks.tick s .int)))),
      .int 32 (.val (BitVec.ofNat 32 (o.int (HasTicks.tick s .int)) &&& 7#32))]) (op := .loc 1)
    (v := .int 32 (.val (BitVec.ofNat 32 (o.int (HasTicks.tick s .int)) &&& 7#32))) (o := o)
    (s := HasTicks.bump s .int) (s₁ := HasTicks.bump s .int) rfl (run_leaveU_ret rfl rfl rfl rfl rfl hp)
  refine ⟨HasTicks.tick s .int, ((StG.setMem (HasTicks.bump s .int) m').setActive
      (StG.setMem (HasTicks.bump s .int) m').active.tail).setActs (StG.setMem (HasTicks.bump s .int) m').acts.tail,
    run_runBM_ret ?_, ?_⟩
  · rw [frz_step]; exact hb
  · rfl
/-- **LLVM2Lean on `freezepoison.ll`**, under every oracle `o`: `main` returns `o`'s answer to a
choice (`n`, its index), truncated to 32 bits, `and 7`. -/
theorem runL_frz (o : Orc) : ∃ n, Equiv.ObsL (runL frzM 0 (pure []) o) =
    .fin {} (.ret (.int 32 (.val (BitVec.ofNat 32 (o.int n) &&& 7#32)))) := by
  letI : Who := Who.main
  obtain ⟨s₁, hi, hh, ha⟩ := init_quiet (m := frzM) rfl rfl o
  obtain ⟨n, s₂, hc, hx⟩ := call_frz o s₁ ha
  exact ⟨n, ObsL_of_ret (runL_of_call hi hc (by rw [hx]; exact hh)) rfl⟩

end L

section E
open Vellvm.Semantics.DynamicValues Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Bridge (PtrMap ValRel)
attribute [local instance] IPZ IPZTheory

/-- The oracle whose internal choices all answer 1. -/
def orc1 : FVM.Orc := ⟨fun _ => 1, fun _ => 0⟩

/-- **E2 holds on `freezepoison.ll`**: at `Orc.zero` both return `i32 0`. -/
theorem E2_frz (ι : PtrMap) : E2 ι frzP frzM "freezepoison.ll" := by
  refine ⟨0, pure [], start_frzM, _, obs_frzP, ?_⟩
  obtain ⟨n, h⟩ := runL_frz FVM.Orc.zero
  have e : BitVec.ofNat 32 (FVM.Orc.zero.int n) &&& 7#32 = 0#32 := by simp [FVM.Orc.zero]
  rw [h, e]
  exact ⟨rfl, ValRel.int (ι := ι) 32 (Vellvm.Numeric.Integers.repr 32 0)⟩

/-- **E1 fails on `freezepoison.ll`**: under `orc1` LLVM2Lean returns `i32 1` (`1 & 7`) and Vellvm
`i32 0`. -/
theorem not_E1_frz (ι : PtrMap) : ¬ E1 ι frzP frzM "freezepoison.ll" := by
  rintro ⟨f, args, hs, oV, hV, hA⟩
  rw [start_frzM] at hs
  cases hs
  cases ObsV.unique hV obs_frzP
  have h := hA orc1
  obtain ⟨n, hn⟩ := runL_frz orc1
  rw [hn] at h
  obtain ⟨-, h'⟩ := h
  have e : BitVec.ofNat 32 (orc1.int n) &&& 7#32 = 1#32 := by simp [orc1]
  have h'' : RetRel ι v0 (.int 32 (.val 1#32)) := by rw [← e]; exact h'
  generalize hw : (LLVM2Lean.IR.Val.int 32 (.val 1#32)) = w at h''
  cases h'' with
  | int => exact absurd hw (by decide)

end E


/-! ## The examples lie inside the theorems' hypotheses -/

/-- `ret.ll` is in F0. -/
theorem inF0_ret : Equiv.Fragment.InF0 retP := by decide +kernel

/-- `freezepoison.ll` is in F0fr: `not_E1_frz` shows `equiv_F0fr` cannot be strengthened to E1. -/
theorem inF0fr_frz : Equiv.Fragment.InF0fr frzP := by decide +kernel

/-! `CorrP` on both programs, as in `Corr/FragmentExamples.lean`: `lower p` is rewritten by `simp`
to the literal of Vellvm's OCaml dump, then the kernel runs `corr?` and `protoRel?`. -/

section CorrPSec
open Equiv.Corr
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs

def retV : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/ret.ll.v.ast"
def frzV : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/freezepoison.ll.v.ast"

@[local simp] theorem typ_to_dtyp_I (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem typ_to_dtyp_Function (env) (r ps va) :
    typ_to_dtyp env (TYPE_Function r ps va) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]

set_option maxRecDepth 10000 in
theorem lower_ret : lower retP = retV := by
  simp [lower, retP, retV, link_all, resolve_module_refs, convert_types, mcfg_of_tle, link,
    PREDEFINED_FUNCTIONS, defines_decl, flip, decl_defined_in, mcfg_of_modul,
    modul_of_toplevel_entities, convert_typ, tfmap, cfg_of_definition, init_of_definition,
    annotate_indirectbr, Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of,
    datalayout_of, definitions_of, declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs,
    attribute_groups, callee_attrs, resolve_definition, expand_declaration, resolve_block,
    expand_fn_attrs, resolve_metadata_list, resolve_instr, resolve_terminator, resolve_metadata,
    ft_metadata]

theorem corrP_ret : CorrP retP retM :=
  ⟨lower_ret ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

set_option maxRecDepth 10000 in
theorem lower_frz : lower frzP = frzV := by
  simp [lower, frzP, frzV, link_all, resolve_module_refs, convert_types, mcfg_of_tle, link,
    PREDEFINED_FUNCTIONS, defines_decl, flip, decl_defined_in, mcfg_of_modul,
    modul_of_toplevel_entities, convert_typ, tfmap, cfg_of_definition, init_of_definition,
    annotate_indirectbr, Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of,
    datalayout_of, definitions_of, declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs,
    attribute_groups, callee_attrs, resolve_definition, expand_declaration, resolve_block,
    expand_fn_attrs, resolve_metadata_list, resolve_instr, resolve_terminator, resolve_metadata,
    ft_metadata, ft_exp.ftexp]

theorem corrP_frz : CorrP frzP frzM :=
  ⟨lower_frz ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

end CorrPSec

/-- **(b) inside `equiv_F0`'s hypotheses**: `ret.ll` is in F0, `CorrP` holds, and `E1` holds. -/
theorem ret_in_F0 (ι : Equiv.Bridge.PtrMap) :
    Equiv.Fragment.InF0 retP ∧ Equiv.Corr.CorrP retP retM ∧ E1 ι retP retM "ret.ll" :=
  ⟨inF0_ret, corrP_ret, E1_ret ι⟩

/-- **(a) inside `equiv_F0fr`'s hypotheses**: `freezepoison.ll` is in F0fr (not F0), `CorrP` holds,
`E2` holds and `E1` fails. So `equiv_F0fr` cannot be strengthened to `E1`. -/
theorem frz_in_F0fr (ι : Equiv.Bridge.PtrMap) :
    Equiv.Fragment.InF0fr frzP ∧ ¬ Equiv.Fragment.InF0 frzP ∧ Equiv.Corr.CorrP frzP frzM ∧
      E2 ι frzP frzM "freezepoison.ll" ∧ ¬ E1 ι frzP frzM "freezepoison.ll" :=
  ⟨inF0fr_frz, not_inF0_frz, corrP_frz, E2_frz ι, not_E1_frz ι⟩

theorem fileOk_ret : FileOk "ret.ll" := by unfold FileOk; decide +kernel

theorem fileOk_frz : FileOk "freezepoison.ll" := by unfold FileOk; decide +kernel

end Equiv.Whole.ExamplesRun
