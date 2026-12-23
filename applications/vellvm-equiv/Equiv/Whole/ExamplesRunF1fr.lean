import Equiv.Whole.ExamplesRunF1
import Equiv.Sim.VFreeze
import Equiv.Whole.F1frCallFrz

/-!
# Corpus instances of `equiv_F1fr`

The `ExamplesRunF1` pattern for F1fr and E2. For each pair this file proves, by `decide +kernel` and
symbolic execution only (no `native_decide`), everything `equiv_F1fr` needs besides itself:
`InF1fr p`, `CorrP p m`, `FileOk file`, Vellvm's observation `ObsV (runV p) obs` (by `vstep`) and
LLVM2Lean's entry `startL`. Each `agree_<name>` takes `equiv_F1fr`'s statement as the hypothesis
`F1frHyp` and concludes that LLVM2Lean at the deterministic oracle `Orc.zero` agrees with Vellvm's
observation; once `equiv_F1fr` is proved, `agree_<name> (fun ι p m file => equiv_F1fr ι p m file)`
is the instance. The facts are reused (not copied) from `ExamplesRun` and `ExamplesRunF1`.

- **F1fr, not F1**, all with `freeze` in `@main`: `freezepoison.ll` (`freeze i32 poison`, from
  `ExamplesRun`), `fidelity/freeze.ll` (`freeze` of an `add nsw` overflow) and
  `coverage/flags_poison.ll` (16 `freeze`s of flag results, poison or not). Vellvm returns `i32 0` on
  all three (`*.vellvm-i.json`). `freezepoison.ll`'s `E1` fails (`ExamplesRun.not_E1_frz`), so E2 is
  the right statement there. All three are also in F0fr, so they do not need `equiv_F1fr` beyond
  `equiv_F0fr`, which is proved: `agree_<name>_F0fr` states their agreement outright, with no
  hypothesis. Of the pairs here only `callfrz.ll` (below) needs `equiv_F1fr` beyond F0fr ∪ F1.
- **F1 ∩ F1fr**: the 14 pairs of `ExamplesRunF1` whose Vellvm observation is proved (`generated1`,
  the 10 `stage0/fidelity` F0 programs and the 3 hand-written F1-only calls), with membership from
  `InF1` (`inF1fr_of_inF1`). `recurse.ll` takes its observation as `hV`, as in `ExamplesRunF1`.
- **F1fr, neither F1 nor F0fr**: `callfrz.ll` (a `freeze` inside a callee),
  `agree_callfrz`, with Vellvm's observation `i32 0` by `vstep` and the facts of `F1frCallFrz`.
- Mutations: `extcall.ll` (an external call) is not in F1fr (`not_inF1fr_extcall`), so `F1frHyp`
  says nothing about it; and `freeze.ll`'s Vellvm observation is not `i32 1` (`not_obs_freeze_1`).
-/

namespace Equiv.Whole.ExamplesRunF1fr

open Equiv Equiv.Corr Equiv.Whole Vellvm.Numeric Vellvm.Semantics.DynamicValues
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim Equiv.Whole.ExamplesRunF1
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

@[local simp] theorem typ_to_dtyp_I (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem typ_to_dtyp_Pointer (env) (t) :
    typ_to_dtyp env (TYPE_Pointer t) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem typ_to_dtyp_Function (env) (r ps va) :
    typ_to_dtyp env (TYPE_Function r ps va) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
set_option linter.unusedSimpArgs false

open Equiv.Bridge (PtrMap ValRel)

/-- `equiv_F1fr`'s statement, as a hypothesis. -/
abbrev F1frHyp : Prop :=
  ∀ (ι : PtrMap) p m file, Equiv.Fragment.InF1fr p → CorrP p m → FileOk file → E2 ι p m file

/-- `E2` plus a known entry and Vellvm observation give agreement at `Orc.zero`. -/
theorem agree_of_E2 {ι : PtrMap} {p m file f args oV} (hE : E2 ι p m file)
    (hs : startL m file = some (f, args)) (hV : ObsV (runV p) oV) :
    Agree (RetRel ι) oV (ObsL (runL m f args FVM.Orc.zero)) := by
  obtain ⟨f', a', hs', oV', hV', hA⟩ := hE
  rw [hs] at hs'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs')
  rw [ObsV.unique hV hV']; exact hA

/-- F1 is part of F1fr (`freeze` only widens the fragment). -/
theorem inF1fr_of_inF1 {p : Equiv.Fragment.Prog} (h : Equiv.Fragment.InF1 p) : Equiv.Fragment.InF1fr p := by
  unfold Equiv.Fragment.InF1 Equiv.Fragment.InF1fr Equiv.Fragment.f1? Equiv.Fragment.f1fr? at *
  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
  exact ⟨⟨h.1.1, fun d hd => Equiv.Fragment.defOk_fr (h.1.2 d hd)⟩, h.2⟩

/-! ## `stage0/fidelity/freezepoison.ll` (F0fr, F1fr; not F1), from `ExamplesRun` -/

/-- Vellvm's observation of `freezepoison.ll`: `i32 0` (its `draw` handler freezes poison to 0). -/
def freezepoisonObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))

theorem inF1fr_freezepoison : Equiv.Fragment.InF1fr ExamplesRun.frzP :=
  Equiv.Fragment.f0fr?_f1fr? ExamplesRun.inF0fr_frz

/-- **`freezepoison.ll` once `equiv_F1fr` holds.** -/
theorem agree_freezepoison (h : F1frHyp) (ι : PtrMap) :
    Agree (RetRel ι) freezepoisonObs (ObsL (runL ExamplesRun.frzM 0 (pure []) FVM.Orc.zero)) :=
  agree_of_E2 (h ι _ _ _ inF1fr_freezepoison ExamplesRun.corrP_frz ExamplesRun.fileOk_frz)
    ExamplesRun.start_frzM ExamplesRun.obs_frzP

/-! ## `stage0/fidelity/freeze.ll` (F0fr, F1fr; not F1) -/

def freezeP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/freeze.ll.v.ast"
def freezeV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/freeze.ll.v.ast"
def freezeM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/freeze.ll"
/-- Vellvm's observation of `freeze.ll` (`freeze` of poison gives `0`, `and 7`). -/
def freezeObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))

theorem inF1fr_freeze : Equiv.Fragment.InF1fr freezeP := by decide +kernel
theorem not_inF1_freeze : ¬ Equiv.Fragment.InF1 freezeP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_freeze : lower freezeP = freezeV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [freezeP, freezeV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]

theorem corrP_freeze : CorrP freezeP freezeM :=
  ⟨lower_freeze ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_freeze : FileOk "freeze.ll" := by unfold FileOk; decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_freeze : ObsV (runV freezeP) freezeObs := by
  unfold runV freezeObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [freezeP] []))) = freezeV from lower_freeze, freezeV,
    Vellvm.Semantics.Handlers.Draw.handle_draw, Equiv.Sim.VFreeze.denote_freeze_poison,
    Vellvm.Semantics.InterpretationStack.fused_draw, Vellvm.Semantics.LLVMEvents.EOU_to_itree,
    Vellvm.Semantics.DynamicValues.default_dvalue_of_dtyp, Vellvm.Semantics.DynamicValues.default_dvalue_of_dtyp_i,
    Vellvm.Semantics.Operations.Freeze.freeze, Vellvm.Semantics.Operations.Freeze.freeze.freeze_h,
    Vellvm.Semantics.Operations.Freeze.freeze_base, Vellvm.Semantics.LLVMEvents.draw]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

theorem start_freeze : startL freezeM "freeze.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := freezeM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-- **`freeze.ll` once `equiv_F1fr` holds**: LLVM2Lean at `Orc.zero` agrees with Vellvm's observation. -/
theorem agree_freeze (h : F1frHyp) (ι : PtrMap) :
    Agree (RetRel ι) freezeObs (ObsL (runL freezeM 0 (pure []) FVM.Orc.zero)) :=
  agree_of_E2 (h ι _ _ _ inF1fr_freeze corrP_freeze fileOk_freeze) start_freeze obs_freeze

/-! ## `stage0/coverage/flags_poison.ll` (F0fr, F1fr; not F1) -/

def flags_poisonP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/coverage/flags_poison.ll.v.ast"
def flags_poisonV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/coverage/flags_poison.ll.v.ast"
def flags_poisonM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/coverage/flags_poison.ll"
/-- Vellvm's observation of `flags_poison.ll` (every poison flag result is frozen to `0`, every defined one is kept, and their `or` is `0`). -/
def flags_poisonObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))

theorem inF1fr_flags_poison : Equiv.Fragment.InF1fr flags_poisonP := by decide +kernel
theorem not_inF1_flags_poison : ¬ Equiv.Fragment.InF1 flags_poisonP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_flags_poison : lower flags_poisonP = flags_poisonV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [flags_poisonP, flags_poisonV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]

theorem corrP_flags_poison : CorrP flags_poisonP flags_poisonM :=
  ⟨lower_flags_poison ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_flags_poison : FileOk "flags_poison.ll" := by unfold FileOk; decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_flags_poison : ObsV (runV flags_poisonP) flags_poisonObs := by
  unfold runV flags_poisonObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [flags_poisonP] []))) = flags_poisonV from lower_flags_poison, flags_poisonV,
    Vellvm.Semantics.Handlers.Draw.handle_draw, Equiv.Sim.VFreeze.denote_freeze_poison,
    Vellvm.Semantics.InterpretationStack.fused_draw, Vellvm.Semantics.LLVMEvents.EOU_to_itree,
    Vellvm.Semantics.DynamicValues.default_dvalue_of_dtyp, Vellvm.Semantics.DynamicValues.default_dvalue_of_dtyp_i,
    Vellvm.Semantics.Operations.Freeze.freeze, Vellvm.Semantics.Operations.Freeze.freeze.freeze_h,
    Vellvm.Semantics.Operations.Freeze.freeze_base, Vellvm.Semantics.LLVMEvents.draw]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

theorem start_flags_poison : startL flags_poisonM "flags_poison.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := flags_poisonM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-- **`flags_poison.ll` once `equiv_F1fr` holds**: LLVM2Lean at `Orc.zero` agrees with Vellvm's observation. -/
theorem agree_flags_poison (h : F1frHyp) (ι : PtrMap) :
    Agree (RetRel ι) flags_poisonObs (ObsL (runL flags_poisonM 0 (pure []) FVM.Orc.zero)) :=
  agree_of_E2 (h ι _ _ _ inF1fr_flags_poison corrP_flags_poison fileOk_flags_poison) start_flags_poison obs_flags_poison

/-! ## F1 ∩ F1fr: the pairs of `ExamplesRunF1`

Membership is `InF1`'s (`inF1fr_of_inF1`); `CorrP`, `FileOk`, the entry and Vellvm's observation are
`ExamplesRunF1`'s. -/

theorem agree_g1 (h : F1frHyp) (ι : PtrMap) :
    Agree (RetRel ι) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))) (ObsL (runL g1M 1 (do return [.int 32 (.val 1), ← Equiv.Sim.L.argvSetupL "generated1.ll"]) FVM.Orc.zero)) :=
  agree_of_E2 (h ι _ _ _ (inF1fr_of_inF1 inF1_g1) corrP_g1 fileOk_g1) start_g1 obs_g1

theorem agree_ret1 (h : F1frHyp) (ι : PtrMap) :
    Agree (RetRel ι) ret1Obs (ObsL (runL ret1M 0 (pure []) FVM.Orc.zero)) :=
  agree_of_E2 (h ι _ _ _ (inF1fr_of_inF1 inF1_ret1) corrP_ret1 fileOk_ret1) start_ret1 obs_ret1

theorem agree_mainargs (h : F1frHyp) (ι : PtrMap) :
    Agree (RetRel ι) mainargsObs (ObsL (runL mainargsM 0 (do return [.int 32 (.val 1), ← Equiv.Sim.L.argvSetupL "mainargs.ll"]) FVM.Orc.zero)) :=
  agree_of_E2 (h ι _ _ _ (inF1fr_of_inF1 inF1_mainargs) corrP_mainargs fileOk_mainargs) start_mainargs obs_mainargs

theorem agree_phi2 (h : F1frHyp) (ι : PtrMap) :
    Agree (RetRel ι) phi2Obs (ObsL (runL phi2M 0 (pure []) FVM.Orc.zero)) :=
  agree_of_E2 (h ι _ _ _ (inF1fr_of_inF1 inF1_phi2) corrP_phi2 fileOk_phi2) start_phi2 obs_phi2

theorem agree_divzero (h : F1frHyp) (ι : PtrMap) :
    Agree (RetRel ι) divzeroObs (ObsL (runL divzeroM 0 (pure []) FVM.Orc.zero)) :=
  agree_of_E2 (h ι _ _ _ (inF1fr_of_inF1 inF1_divzero) corrP_divzero fileOk_divzero) start_divzero obs_divzero

theorem agree_poison_br (h : F1frHyp) (ι : PtrMap) :
    Agree (RetRel ι) poison_brObs (ObsL (runL poison_brM 0 (pure []) FVM.Orc.zero)) :=
  agree_of_E2 (h ι _ _ _ (inF1fr_of_inF1 inF1_poison_br) corrP_poison_br fileOk_poison_br) start_poison_br obs_poison_br

theorem agree_poison_ret (h : F1frHyp) (ι : PtrMap) :
    Agree (RetRel ι) poison_retObs (ObsL (runL poison_retM 0 (pure []) FVM.Orc.zero)) :=
  agree_of_E2 (h ι _ _ _ (inF1fr_of_inF1 inF1_poison_ret) corrP_poison_ret fileOk_poison_ret) start_poison_ret obs_poison_ret

theorem agree_shiftover (h : F1frHyp) (ι : PtrMap) :
    Agree (RetRel ι) shiftoverObs (ObsL (runL shiftoverM 0 (pure []) FVM.Orc.zero)) :=
  agree_of_E2 (h ι _ _ _ (inF1fr_of_inF1 inF1_shiftover) corrP_shiftover fileOk_shiftover) start_shiftover obs_shiftover

theorem agree_sdivmin (h : F1frHyp) (ι : PtrMap) :
    Agree (RetRel ι) sdivminObs (ObsL (runL sdivminM 0 (pure []) FVM.Orc.zero)) :=
  agree_of_E2 (h ι _ _ _ (inF1fr_of_inF1 inF1_sdivmin) corrP_sdivmin fileOk_sdivmin) start_sdivmin obs_sdivmin

theorem agree_udivpoison (h : F1frHyp) (ι : PtrMap) :
    Agree (RetRel ι) udivpoisonObs (ObsL (runL udivpoisonM 0 (pure []) FVM.Orc.zero)) :=
  agree_of_E2 (h ι _ _ _ (inF1fr_of_inF1 inF1_udivpoison) corrP_udivpoison fileOk_udivpoison) start_udivpoison obs_udivpoison

theorem agree_unreach (h : F1frHyp) (ι : PtrMap) :
    Agree (RetRel ι) unreachObs (ObsL (runL unreachM 0 (pure []) FVM.Orc.zero)) :=
  agree_of_E2 (h ι _ _ _ (inF1fr_of_inF1 inF1_unreach) corrP_unreach fileOk_unreach) start_unreach obs_unreach

theorem agree_callchain (h : F1frHyp) (ι : PtrMap) :
    Agree (RetRel ι) callchainObs (ObsL (runL callchainM 2 (pure []) FVM.Orc.zero)) :=
  agree_of_E2 (h ι _ _ _ (inF1fr_of_inF1 inF1_callchain) corrP_callchain fileOk_callchain) start_callchain obs_callchain

theorem agree_callpoison (h : F1frHyp) (ι : PtrMap) :
    Agree (RetRel ι) callpoisonObs (ObsL (runL callpoisonM 1 (pure []) FVM.Orc.zero)) :=
  agree_of_E2 (h ι _ _ _ (inF1fr_of_inF1 inF1_callpoison) corrP_callpoison fileOk_callpoison) start_callpoison obs_callpoison

theorem agree_callub (h : F1frHyp) (ι : PtrMap) :
    Agree (RetRel ι) callubObs (ObsL (runL callubM 1 (pure []) FVM.Orc.zero)) :=
  agree_of_E2 (h ι _ _ _ (inF1fr_of_inF1 inF1_callub) corrP_callub fileOk_callub) start_callub obs_callub

/-- **`recurse.ll`**, with Vellvm's observation (`i32 232`) as a hypothesis, as in `ExamplesRunF1`. -/
theorem agree_recurse (h : F1frHyp) (hV : ObsV (runV recurseP) recurseObs) (ι : PtrMap) :
    Agree (RetRel ι) recurseObs (ObsL (runL recurseM 1 (pure []) FVM.Orc.zero)) :=
  agree_of_E2 (h ι _ _ _ (inF1fr_of_inF1 inF1_recurse) corrP_recurse fileOk_recurse) start_recurse hV

/-! ## The F1fr-only pairs through `equiv_F0fr` (proved), with no hypothesis

The three `freeze` programs above are in F0fr, so `equiv_F0fr` already gives their agreement. -/

theorem inF0fr_freeze : Equiv.Fragment.InF0fr freezeP := by decide +kernel
theorem inF0fr_flags_poison : Equiv.Fragment.InF0fr flags_poisonP := by decide +kernel

/-- **`freezepoison.ll`**, by `equiv_F0fr`. -/
theorem agree_freezepoison_F0fr (ι : PtrMap) :
    Agree (RetRel ι) freezepoisonObs (ObsL (runL ExamplesRun.frzM 0 (pure []) FVM.Orc.zero)) :=
  agree_of_E2 (equiv_F0fr ι _ _ _ ExamplesRun.inF0fr_frz ExamplesRun.corrP_frz ExamplesRun.fileOk_frz)
    ExamplesRun.start_frzM ExamplesRun.obs_frzP

/-- **`freeze.ll`**, by `equiv_F0fr`. -/
theorem agree_freeze_F0fr (ι : PtrMap) :
    Agree (RetRel ι) freezeObs (ObsL (runL freezeM 0 (pure []) FVM.Orc.zero)) :=
  agree_of_E2 (equiv_F0fr ι _ _ _ inF0fr_freeze corrP_freeze fileOk_freeze) start_freeze obs_freeze

/-- **`flags_poison.ll`**, by `equiv_F0fr`. -/
theorem agree_flags_poison_F0fr (ι : PtrMap) :
    Agree (RetRel ι) flags_poisonObs (ObsL (runL flags_poisonM 0 (pure []) FVM.Orc.zero)) :=
  agree_of_E2 (equiv_F0fr ι _ _ _ inF0fr_flags_poison corrP_flags_poison fileOk_flags_poison)
    start_flags_poison obs_flags_poison

/-! ## `callfrz.ll` (F1fr; not F1, not F0fr)

`callfrz.ll`: `@f` returns `freeze i32 poison`
masked by `and 7`, and `@main` returns `@f()`. Its `freeze` is in a callee, so it is in F1fr but in
neither F1 nor F0fr: the one pair here that needs `equiv_F1fr` itself. Membership, `CorrP`,
`FileOk` and the entry are `F1frCallFrz`'s (reused, not copied); `E1` fails on it
(`F1frCallFrz.not_E1_cf`), so E2 is the right statement. -/

/-- Vellvm's observation of `callfrz.ll` (`callfrz.vellvm-i.json`: `i32 0`). -/
def callfrzObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_callfrz : ObsV (runV F1frCallFrz.cfP) callfrzObs := by
  unfold runV callfrzObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [F1frCallFrz.cfP] []))) = F1frCallFrz.cfV from F1frCallFrz.lower_cf, F1frCallFrz.cfV,
    Vellvm.Semantics.Handlers.Draw.handle_draw, Equiv.Sim.VFreeze.denote_freeze_poison,
    Vellvm.Semantics.InterpretationStack.fused_draw, Vellvm.Semantics.LLVMEvents.EOU_to_itree,
    Vellvm.Semantics.DynamicValues.default_dvalue_of_dtyp, Vellvm.Semantics.DynamicValues.default_dvalue_of_dtyp_i,
    Vellvm.Semantics.Operations.Freeze.freeze, Vellvm.Semantics.Operations.Freeze.freeze.freeze_h,
    Vellvm.Semantics.Operations.Freeze.freeze_base, Vellvm.Semantics.LLVMEvents.draw,
    Vellvm.Semantics.DynamicValues.poison_of_dtyp, Vellvm.Semantics.DynamicValues.dtyp_is_empty]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

/-- **`callfrz.ll` once `equiv_F1fr` holds**: LLVM2Lean at `Orc.zero` agrees with Vellvm's observation. -/
theorem agree_callfrz (h : F1frHyp) (ι : PtrMap) :
    Agree (RetRel ι) callfrzObs (ObsL (runL F1frCallFrz.cfM 1 (pure []) FVM.Orc.zero)) :=
  agree_of_E2 (h ι _ _ _ F1frCallFrz.inF1fr_cf F1frCallFrz.corrP_cf F1frCallFrz.fileOk_cf)
    F1frCallFrz.start_cf obs_callfrz

/-! ## Mutations -/

def extcallP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/extcall.ll.v.ast"

/-- An external call (`declare i32 @rand()`) puts `extcall.ll` outside F1fr: `F1frHyp` does not
apply to it. -/
theorem not_inF1fr_extcall : ¬ Equiv.Fragment.InF1fr extcallP := by decide +kernel

/-- Vellvm's observation of `freeze.ll` is unique (`ObsV.unique`), so `i32 1` is refuted. -/
theorem not_obs_freeze_1 : ¬ ObsV (runV freezeP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 1)))) := by
  intro h
  have := ObsV.unique obs_freeze h
  unfold freezeObs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

end Equiv.Whole.ExamplesRunF1fr
