import Equiv.Whole.ExamplesRun
import Equiv.Sim.VTactic
import Equiv.Whole.F0
import Equiv.Whole.Glue


/-!
# Corpus instances of `equiv_F1`

For sixteen F1 pairs this file proves, by `decide +kernel` and symbolic execution only (no
`native_decide`), everything `equiv_F1` needs besides itself: `InF1 p`, `CorrP p m`, `FileOk file`,
Vellvm's observation `ObsV (runV p) obs` (by `vstep`) and LLVM2Lean's entry `startL`. Each
`agree_<name>` takes `equiv_F1`'s statement as the hypothesis `F1Hyp` and concludes that LLVM2Lean
agrees with Vellvm's observation under every oracle; once `equiv_F1` is proved, `agree_<name> (fun ι
p m file => equiv_F1 ι p m file)` is the instance.

- `generated1.ll` (Vellvm's tests, `main` calls `test`; F1, not F0): `E1` is proved outright, with
  LLVM2Lean's run executed (`E1_g1`), so `agree_g1` does not use the hypothesis.
- `recurse.ll` (recursion, F1 not F0): membership, `CorrP` and `E1` from the hypothesis
  (`E1_recurse`). Its Vellvm run (65,094 steps) is outside `vstep`'s budget, so `agree_recurse` takes
  Vellvm's observation (`i32 232`) as a second hypothesis; `ExamplesRunF1Recurse` proves it by induction
  on `@f` (`obs_recurse`) and states `agree_recurse'` without it.
- Three hand-written F1-only pairs, `docs/hypotheses/f1-examples/` (its README): `callchain.ll` (a
  two-call chain, `i32 39`), `callpoison.ll` (the callee returns poison) and `callub.ll` (UB after a
  call's result), with Vellvm's observation by `vstep`.
- Eleven F0 ∩ F1 programs of `stage0/fidelity` (`ret1`, `mainargs`, `phi2`, `divzero`, `poison_br`,
  `poison_ret`, `shiftover`, `sdivmin`, `udivpoison`, `unreach`, `selpoison`). `selpoison`'s `vstep`
  also unfolds `eval_select` and `poison_of_dtyp` (a `select` on a poison condition).
- Mutation: `freezepoison.ll` is not in F1 (`not_inF1_freezepoison`), so `F1Hyp` says nothing about
  it (it belongs to F1fr, E2).
- Value mutations: `phi2.ll`'s Vellvm observation is not `i32 3` (`not_obs_phi2_3`), and
  `selpoison.ll`'s is not `i32 1` (`not_obs_selpoison_1`).
-/

namespace Equiv.Whole.ExamplesRunF1

open Equiv Equiv.Corr Equiv.Whole Vellvm.Numeric Vellvm.Semantics.DynamicValues
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

@[local simp] theorem typ_to_dtyp_I (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem typ_to_dtyp_Pointer (env) (t) :
    typ_to_dtyp env (TYPE_Pointer t) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem typ_to_dtyp_Function (env) (r ps va) :
    typ_to_dtyp env (TYPE_Function r ps va) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem typ_to_dtyp_Void (env) : typ_to_dtyp env TYPE_Void = DTYPE_Base DTYPE_Void := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
set_option linter.unusedSimpArgs false

open Equiv.Bridge (PtrMap ValRel)

/-- `equiv_F1`'s statement, as a hypothesis. -/
abbrev F1Hyp : Prop := ∀ (ι : PtrMap) p m file, Equiv.Fragment.InF1 p → CorrP p m → FileOk file → E1 ι p m file

/-- `E1` plus a known entry and Vellvm observation give agreement at every oracle. -/
theorem agree_of_E1 {ι : PtrMap} {p m file f args oV} (hE : E1 ι p m file)
    (hs : startL m file = some (f, args)) (hV : ObsV (runV p) oV) (o : FVM.Orc) :
    Agree (RetRel ι) oV (ObsL (runL m f args o)) := by
  obtain ⟨f', a', hs', oV', hV', hA⟩ := hE
  rw [hs] at hs'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs')
  rw [ObsV.unique hV hV']; exact hA o

/-! ## `third_party/vellvm/tests/ll/generated1.ll` (`main` calls `test`; F1, not F0) -/

def g1P : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/vellvm/tests/ll/generated1.ll.v.ast"
def g1V : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/ll/generated1.ll.v.ast"
def g1M : LLVM2Lean.IR.Module := ll_file% "third_party/vellvm/tests/ll/generated1.ll"

theorem inF1_g1 : Equiv.Fragment.InF1 g1P := by decide +kernel
theorem not_inF0_g1 : ¬ Equiv.Fragment.InF0 g1P := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_g1 : lower g1P = g1V := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs g1P) = some ([], [[], []]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "test")) (callee_attrs g1P) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs g1P = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, g1P, g1V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]

theorem corrP_g1 : CorrP g1P g1M :=
  ⟨lower_g1 ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_g1 : FileOk "generated1.ll" := by unfold FileOk; decide +kernel

theorem conv_g1 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [g1P] []))) = g1V := lower_g1

set_option maxRecDepth 200000 in
theorem obs_g1 : ObsV (runV g1P) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))) := by
  unfold runV
  vstep [conv_g1, g1V]
  simp only [ObsV_Tau, ObsV_Ret, and_self]



section L
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Sim.L Equiv.Sim.L.Examples
set_option maxRecDepth 100000

theorem g1_t0 [Who] (cfg : SemCfg) (call : CallTarget → M Ret) :
    fnBody cfg g1M call 0 g1M.funcs[0] (0, #[]) = jump 1 #[.int 32 (.val 0#32)] := by
  rw [fnBody_insts (b := g1M.funcs[0].blocks[0]) rfl]
  simp [g1M, instsB, stepI, IR.execK, Inst.exec, termB, jumpB, Func.block?, Opd.evalList,
    Env.jump, liftM, monadLift, MonadLift.monadLift, IBinOp.run, IBinOp.shiftOOR,
    IBinOp.ubDec, IBinOp.isDiv, IBinOp.isSDiv, IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits, PVal.poisonIf]

theorem g1_t1 [Who] (cfg : SemCfg) (call : CallTarget → M Ret) :
    fnBody cfg g1M call 0 g1M.funcs[0] (1, #[.int 32 (.val 0#32)]) =
      termB cfg g1M call 0 g1M.funcs[0] #[.int 32 (.val 0#32), .int 8 (.val 0#8), .int 8 (.val 0#8),
        .int 1 (.val 0#1), .int 1 (.val 0#1)] (.ret (some (.loc 1))) := by
  rw [fnBody_insts (b := g1M.funcs[0].blocks[1]) rfl]
  simp [g1M, instsB, stepI, IR.execK, Inst.exec, liftM, monadLift, MonadLift.monadLift, IBinOp.run, IBinOp.shiftOOR,
    IBinOp.ubDec, IBinOp.isDiv, IBinOp.isSDiv, IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits, PVal.poisonIf]

/-- `@test`, called from `@main`: it returns `i8 0`. -/
theorem g1_call_test [Who] (o : Orc) (s : St) (ha : activeOK g1M s) :
    ∃ s₂, (Module.call {} g1M ⟨.fn 0, [], [], {}⟩).run o s =
      .ret [] (.ok (.ret (.int 8 (.val 0#8))), s₂) ∧ s₂.active = s.active ∧ s₂.acts = s.acts ∧
        s₂.atexit = s.atexit ∧ s₂.mem.frames = s.mem.frames := by
  obtain ⟨⟨fr, hfr⟩, hac, hxs, hat⟩ := enterSt_frame (cfg := {}) (f := 0) (g1M.funcs[0].attrs.meet {}) s
  obtain ⟨s₂, hl, -, h1, h2, h3, h4⟩ := leaveU_ret_F1 (o := o)
    (ρ := #[.int 32 (.val 0#32), .int 8 (.val 0#8), .int 8 (.val 0#8), .int 1 (.val 0#1), .int 1 (.val 0#1)])
    (v := .int 8 (.val 0#8)) (fn := g1M.funcs[0]) rfl rfl rfl rfl hfr hac hxs
  refine ⟨s₂, run_call_ret (fn := g1M.funcs[0]) rfl rfl (NorecOK.of_module rfl ha) (by simp [FrameRoom]) ?_,
    h2, h3, h4.trans hat, h1⟩
  rw [run_runBM_fnjump (g1_t0 _ _)]
  refine run_runBM_ret ?_
  rw [g1_t1]
  exact run_blockStep_ret rfl hl

/-- `@main`'s call site. -/
abbrev g1Call : Call := match g1M.funcs[1].blocks[0]!.insts with | [Inst.call c] => c | _ => default

/-- `@main`'s body, from any entry state of `L.obsL_main`: it returns `i32 0`. -/
theorem g1_main_body [Who] (o : Orc) (s : St) (p : Ptr) (ha : s.active = []) :
    ∃ s₂ : St, (runBM (fnBody {} g1M (Module.call {} g1M) 1 g1M.funcs[1])
        (0, #[.int 32 (.val 1), .ptr (.val p)])).run o (enterSt {} 1 (g1M.funcs[1].attrs.meet {}) s) =
      .ret [] (.ok (.ret (.int 32 (.val 0))), s₂) ∧ s₂.atexit.handlers = s.atexit.handlers := by
  obtain ⟨⟨fr, hfr⟩, hac, hxs, hat⟩ := enterSt_frame (cfg := {}) (f := 1) (g1M.funcs[1].attrs.meet {}) s
  generalize hs₁ : enterSt {} 1 (g1M.funcs[1].attrs.meet {}) s = s₁ at hfr hac hxs hat
  have ha₁ : activeOK g1M s₁ := by
    intro g hg; rw [hac, ha] at hg
    rcases List.mem_cons.1 hg with rfl | hg
    · decide
    · cases hg
  obtain ⟨s₃, hc, h1₃, h2₃, h3₃, h4₃⟩ := g1_call_test o s₁ ha₁
  obtain ⟨s₂, hl, -, -, -, -, h4⟩ := leaveU_ret_F1 (o := o)
    (ρ := #[.int 32 (.val 1), .ptr (.val p), .int 8 (.val 0#8)]) (v := .int 32 (.val 0#32))
    (fn := g1M.funcs[1]) rfl rfl rfl rfl (h4₃.trans hfr) (h1₃.trans hac) (h2₃.trans hxs)
  refine ⟨s₂, runBM_ret (b := g1M.funcs[1].blocks[0]) rfl ?_, by rw [h4, h3₃, hat]⟩
  rw [blockB, show g1M.funcs[1].blocks[0].insts = [.call g1Call] from rfl, instsB]
  refine (blockStep_call_fn (c := g1Call) rfl rfl rfl hc rfl).trans ?_
  rw [T_prepend_nil]
  exact run_blockStep_ret rfl hl
end L

section E
open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Bridge (PtrMap ValRel)

theorem start_g1 : startL g1M "generated1.ll" =
    some (1, do return [.int 32 (.val 1), ← Equiv.Sim.L.argvSetupL "generated1.ll"]) :=
  Equiv.Whole.Glue.startL_argv (fn := g1M.funcs[1]) (by decide +kernel) (by rfl) (by rfl)

theorem runL_g1 (o : Orc) :
    Equiv.ObsL (runL g1M 1 (do return [.int 32 (.val 1), ← Equiv.Sim.L.argvSetupL "generated1.ll"]) o) =
      .fin {} (.ret (.int 32 (.val 0))) := by
  rw [Equiv.Whole.Glue.runL_argv]
  letI : Who := Who.main
  obtain ⟨p, s₁, hs, hh₁, ha, hp, -⟩ := Equiv.Sim.L.mainSetupL_argc1 (m := g1M) 1 "generated1.ll" fileOk_g1 rfl rfl o
  obtain ⟨s₂, hr, hh⟩ := g1_main_body o s₁ p ha
  have hroom : FrameRoom ({} : SemCfg) 1 s₁.mem := by simp [FrameRoom]
  have hc := (Equiv.Sim.L.run_call_main_argv (o := o) (fn := g1M.funcs[1]) rfl rfl rfl rfl rfl rfl ha hroom hp).trans hr
  exact Equiv.Sim.L.ObsL_of_ret (Equiv.Sim.L.runMainL_of_call hs hc (hh.trans hh₁)) rfl

theorem E1_g1 (ι : PtrMap) : E1 ι g1P g1M "generated1.ll" :=
  ⟨1, _, start_g1, _, obs_g1, fun o => by
    rw [runL_g1]; exact ⟨rfl, ValRel.int (ι := ι) 32 (Vellvm.Numeric.Integers.repr 32 0)⟩⟩

/-- **`generated1.ll`**: proved without the hypothesis (`E1_g1` is the stronger fact); `_h` is kept
only so that every `agree_X` has the same shape. -/
theorem agree_g1 (_h : F1Hyp) (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0))))
      (ObsL (runL g1M 1 (do return [.int 32 (.val 1), ← Equiv.Sim.L.argvSetupL "generated1.ll"]) o)) :=
  agree_of_E1 (E1_g1 ι) start_g1 obs_g1 o

end E

/-! ## `stage0/fidelity/recurse.ll` (recursion; F1, not F0) -/

def recurseP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/recurse.ll.v.ast"
def recurseV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/recurse.ll.v.ast"
def recurseM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/recurse.ll"

theorem inF1_recurse : Equiv.Fragment.InF1 recurseP := by decide +kernel
theorem not_inF0_recurse : ¬ Equiv.Fragment.InF0 recurseP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_recurse : lower recurseP = recurseV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "f")) (callee_attrs recurseP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs recurseP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs recurseP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, recurseP, recurseV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]

theorem corrP_recurse : CorrP recurseP recurseM :=
  ⟨lower_recurse ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_recurse : FileOk "recurse.ll" := by unfold FileOk; decide +kernel

/-- **`recurse.ll` once `equiv_F1` holds** (its Vellvm observation, `i32 232`, is not proved here). -/
theorem E1_recurse (h : F1Hyp) (ι : PtrMap) : E1 ι recurseP recurseM "recurse.ll" :=
  h ι _ _ _ inF1_recurse corrP_recurse fileOk_recurse

theorem start_recurse : startL recurseM "recurse.ll" = some (1, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := recurseM.funcs[1]) (by decide +kernel) (by rfl) (by rfl)

/-- Vellvm's observation of `recurse.ll` (`recurse.ll.vellvm-i.json`: `i32 232`). -/
def recurseObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 232)))

/-- **`recurse.ll` once `equiv_F1` holds**, with Vellvm's observation as a second hypothesis `hV`:
its 65,094-step run is outside `vstep`'s budget. `ExamplesRunF1Recurse.obs_recurse` proves it by
induction on `@f`, and `ExamplesRunF1Recurse.agree_recurse'` is this theorem without `hV`. -/
theorem agree_recurse (h : F1Hyp) (hV : ObsV (runV recurseP) recurseObs) (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) recurseObs (ObsL (runL recurseM 1 (pure []) o)) :=
  agree_of_E1 (E1_recurse h ι) start_recurse hV o

/-! ## Mutation: `stage0/fidelity/freezepoison.ll` is not in F1 -/

def freezepoisonP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/freezepoison.ll.v.ast"

/-- `freeze` puts `freezepoison.ll` outside F1 (it is in F1fr): `F1Hyp` does not apply to it. -/
theorem not_inF1_freezepoison : ¬ Equiv.Fragment.InF1 freezepoisonP := by decide +kernel
theorem inF1fr_freezepoison : Equiv.Fragment.InF1fr freezepoisonP := by decide +kernel

/-! ## `stage0/fidelity/ret1.ll` -/

def ret1P : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/ret1.ll.v.ast"
def ret1V : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/ret1.ll.v.ast"
def ret1M : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/ret1.ll"
/-- Vellvm's observation of `ret1.ll`. -/
def ret1Obs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 1)))

theorem inF1_ret1 : Equiv.Fragment.InF1 ret1P := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_ret1 : lower ret1P = ret1V := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [ret1P, ret1V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]

theorem corrP_ret1 : CorrP ret1P ret1M :=
  ⟨lower_ret1 ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_ret1 : FileOk "ret1.ll" := by unfold FileOk; decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem obs_ret1 : ObsV (runV ret1P) ret1Obs := by
  unfold runV ret1Obs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [ret1P] []))) = ret1V from lower_ret1, ret1V]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

theorem start_ret1 : startL ret1M "ret1.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := ret1M.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-- **`ret1.ll` once `equiv_F1` holds**: LLVM2Lean agrees with Vellvm's observation under every oracle. -/
theorem agree_ret1 (h : F1Hyp) (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) ret1Obs (ObsL (runL ret1M 0 (pure []) o)) :=
  agree_of_E1 (h ι _ _ _ inF1_ret1 corrP_ret1 fileOk_ret1) start_ret1 obs_ret1 o

/-! ## `stage0/fidelity/mainargs.ll` -/

def mainargsP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/mainargs.ll.v.ast"
def mainargsV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/mainargs.ll.v.ast"
def mainargsM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/mainargs.ll"
/-- Vellvm's observation of `mainargs.ll`. -/
def mainargsObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 1)))

theorem inF1_mainargs : Equiv.Fragment.InF1 mainargsP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_mainargs : lower mainargsP = mainargsV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [mainargsP, mainargsV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]

theorem corrP_mainargs : CorrP mainargsP mainargsM :=
  ⟨lower_mainargs ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_mainargs : FileOk "mainargs.ll" := by unfold FileOk; decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem obs_mainargs : ObsV (runV mainargsP) mainargsObs := by
  unfold runV mainargsObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [mainargsP] []))) = mainargsV from lower_mainargs, mainargsV]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

theorem start_mainargs : startL mainargsM "mainargs.ll" = some (0, do return [.int 32 (.val 1), ← Equiv.Sim.L.argvSetupL "mainargs.ll"]) :=
  Equiv.Whole.Glue.startL_argv (fn := mainargsM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-- **`mainargs.ll` once `equiv_F1` holds**: LLVM2Lean agrees with Vellvm's observation under every oracle. -/
theorem agree_mainargs (h : F1Hyp) (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) mainargsObs (ObsL (runL mainargsM 0 (do return [.int 32 (.val 1), ← Equiv.Sim.L.argvSetupL "mainargs.ll"]) o)) :=
  agree_of_E1 (h ι _ _ _ inF1_mainargs corrP_mainargs fileOk_mainargs) start_mainargs obs_mainargs o

/-! ## `stage0/fidelity/phi2.ll` -/

def phi2P : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/phi2.ll.v.ast"
def phi2V : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/phi2.ll.v.ast"
def phi2M : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/phi2.ll"
/-- Vellvm's observation of `phi2.ll`. -/
def phi2Obs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 2)))

theorem inF1_phi2 : Equiv.Fragment.InF1 phi2P := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_phi2 : lower phi2P = phi2V := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [phi2P, phi2V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]

theorem corrP_phi2 : CorrP phi2P phi2M :=
  ⟨lower_phi2 ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_phi2 : FileOk "phi2.ll" := by unfold FileOk; decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem obs_phi2 : ObsV (runV phi2P) phi2Obs := by
  unfold runV phi2Obs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [phi2P] []))) = phi2V from lower_phi2, phi2V]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

theorem start_phi2 : startL phi2M "phi2.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := phi2M.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-- **`phi2.ll` once `equiv_F1` holds**: LLVM2Lean agrees with Vellvm's observation under every oracle. -/
theorem agree_phi2 (h : F1Hyp) (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) phi2Obs (ObsL (runL phi2M 0 (pure []) o)) :=
  agree_of_E1 (h ι _ _ _ inF1_phi2 corrP_phi2 fileOk_phi2) start_phi2 obs_phi2 o

/-! ## `stage0/fidelity/divzero.ll` -/

def divzeroP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/divzero.ll.v.ast"
def divzeroV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/divzero.ll.v.ast"
def divzeroM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/divzero.ll"
/-- Vellvm's observation of `divzero.ll`. -/
def divzeroObs : Obs dvalue := .fin {} .ub

theorem inF1_divzero : Equiv.Fragment.InF1 divzeroP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_divzero : lower divzeroP = divzeroV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [divzeroP, divzeroV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]

theorem corrP_divzero : CorrP divzeroP divzeroM :=
  ⟨lower_divzero ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_divzero : FileOk "divzero.ll" := by unfold FileOk; decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem obs_divzero : ObsV (runV divzeroP) divzeroObs := by
  unfold runV divzeroObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [divzeroP] []))) = divzeroV from lower_divzero, divzeroV]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

theorem start_divzero : startL divzeroM "divzero.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := divzeroM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-- **`divzero.ll` once `equiv_F1` holds**: LLVM2Lean agrees with Vellvm's observation under every oracle. -/
theorem agree_divzero (h : F1Hyp) (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) divzeroObs (ObsL (runL divzeroM 0 (pure []) o)) :=
  agree_of_E1 (h ι _ _ _ inF1_divzero corrP_divzero fileOk_divzero) start_divzero obs_divzero o

/-! ## `stage0/fidelity/poison_br.ll` -/

def poison_brP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/poison_br.ll.v.ast"
def poison_brV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/poison_br.ll.v.ast"
def poison_brM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/poison_br.ll"
/-- Vellvm's observation of `poison_br.ll`. -/
def poison_brObs : Obs dvalue := .fin {} .ub

theorem inF1_poison_br : Equiv.Fragment.InF1 poison_brP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_poison_br : lower poison_brP = poison_brV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [poison_brP, poison_brV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]

theorem corrP_poison_br : CorrP poison_brP poison_brM :=
  ⟨lower_poison_br ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_poison_br : FileOk "poison_br.ll" := by unfold FileOk; decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem obs_poison_br : ObsV (runV poison_brP) poison_brObs := by
  unfold runV poison_brObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [poison_brP] []))) = poison_brV from lower_poison_br, poison_brV]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

theorem start_poison_br : startL poison_brM "poison_br.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := poison_brM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-- **`poison_br.ll` once `equiv_F1` holds**: LLVM2Lean agrees with Vellvm's observation under every oracle. -/
theorem agree_poison_br (h : F1Hyp) (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) poison_brObs (ObsL (runL poison_brM 0 (pure []) o)) :=
  agree_of_E1 (h ι _ _ _ inF1_poison_br corrP_poison_br fileOk_poison_br) start_poison_br obs_poison_br o

/-! ## `stage0/fidelity/poison_ret.ll` -/

def poison_retP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/poison_ret.ll.v.ast"
def poison_retV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/poison_ret.ll.v.ast"
def poison_retM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/poison_ret.ll"
/-- Vellvm's observation of `poison_ret.ll`. -/
def poison_retObs : Obs dvalue := .fin {} (.ret DVALUE_Poison)

theorem inF1_poison_ret : Equiv.Fragment.InF1 poison_retP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_poison_ret : lower poison_retP = poison_retV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [poison_retP, poison_retV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]

theorem corrP_poison_ret : CorrP poison_retP poison_retM :=
  ⟨lower_poison_ret ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_poison_ret : FileOk "poison_ret.ll" := by unfold FileOk; decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem obs_poison_ret : ObsV (runV poison_retP) poison_retObs := by
  unfold runV poison_retObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [poison_retP] []))) = poison_retV from lower_poison_ret, poison_retV]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

theorem start_poison_ret : startL poison_retM "poison_ret.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := poison_retM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-- **`poison_ret.ll` once `equiv_F1` holds**: LLVM2Lean agrees with Vellvm's observation under every oracle. -/
theorem agree_poison_ret (h : F1Hyp) (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) poison_retObs (ObsL (runL poison_retM 0 (pure []) o)) :=
  agree_of_E1 (h ι _ _ _ inF1_poison_ret corrP_poison_ret fileOk_poison_ret) start_poison_ret obs_poison_ret o

/-! ## `stage0/fidelity/shiftover.ll` -/

def shiftoverP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/shiftover.ll.v.ast"
def shiftoverV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/shiftover.ll.v.ast"
def shiftoverM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/shiftover.ll"
/-- Vellvm's observation of `shiftover.ll`. -/
def shiftoverObs : Obs dvalue := .fin {} (.ret DVALUE_Poison)

theorem inF1_shiftover : Equiv.Fragment.InF1 shiftoverP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_shiftover : lower shiftoverP = shiftoverV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [shiftoverP, shiftoverV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]

theorem corrP_shiftover : CorrP shiftoverP shiftoverM :=
  ⟨lower_shiftover ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_shiftover : FileOk "shiftover.ll" := by unfold FileOk; decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem obs_shiftover : ObsV (runV shiftoverP) shiftoverObs := by
  unfold runV shiftoverObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [shiftoverP] []))) = shiftoverV from lower_shiftover, shiftoverV]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

theorem start_shiftover : startL shiftoverM "shiftover.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := shiftoverM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-- **`shiftover.ll` once `equiv_F1` holds**: LLVM2Lean agrees with Vellvm's observation under every oracle. -/
theorem agree_shiftover (h : F1Hyp) (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) shiftoverObs (ObsL (runL shiftoverM 0 (pure []) o)) :=
  agree_of_E1 (h ι _ _ _ inF1_shiftover corrP_shiftover fileOk_shiftover) start_shiftover obs_shiftover o

/-! ## `stage0/fidelity/sdivmin.ll` -/

def sdivminP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/sdivmin.ll.v.ast"
def sdivminV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/sdivmin.ll.v.ast"
def sdivminM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/sdivmin.ll"
/-- Vellvm's observation of `sdivmin.ll`. -/
def sdivminObs : Obs dvalue := .fin {} .ub

theorem inF1_sdivmin : Equiv.Fragment.InF1 sdivminP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_sdivmin : lower sdivminP = sdivminV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [sdivminP, sdivminV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]

theorem corrP_sdivmin : CorrP sdivminP sdivminM :=
  ⟨lower_sdivmin ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_sdivmin : FileOk "sdivmin.ll" := by unfold FileOk; decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem obs_sdivmin : ObsV (runV sdivminP) sdivminObs := by
  unfold runV sdivminObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [sdivminP] []))) = sdivminV from lower_sdivmin, sdivminV]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

theorem start_sdivmin : startL sdivminM "sdivmin.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := sdivminM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-- **`sdivmin.ll` once `equiv_F1` holds**: LLVM2Lean agrees with Vellvm's observation under every oracle. -/
theorem agree_sdivmin (h : F1Hyp) (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) sdivminObs (ObsL (runL sdivminM 0 (pure []) o)) :=
  agree_of_E1 (h ι _ _ _ inF1_sdivmin corrP_sdivmin fileOk_sdivmin) start_sdivmin obs_sdivmin o

/-! ## `stage0/fidelity/udivpoison.ll` -/

def udivpoisonP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/udivpoison.ll.v.ast"
def udivpoisonV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/udivpoison.ll.v.ast"
def udivpoisonM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/udivpoison.ll"
/-- Vellvm's observation of `udivpoison.ll`. -/
def udivpoisonObs : Obs dvalue := .fin {} .ub

theorem inF1_udivpoison : Equiv.Fragment.InF1 udivpoisonP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_udivpoison : lower udivpoisonP = udivpoisonV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [udivpoisonP, udivpoisonV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]

theorem corrP_udivpoison : CorrP udivpoisonP udivpoisonM :=
  ⟨lower_udivpoison ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_udivpoison : FileOk "udivpoison.ll" := by unfold FileOk; decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem obs_udivpoison : ObsV (runV udivpoisonP) udivpoisonObs := by
  unfold runV udivpoisonObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [udivpoisonP] []))) = udivpoisonV from lower_udivpoison, udivpoisonV]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

theorem start_udivpoison : startL udivpoisonM "udivpoison.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := udivpoisonM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-- **`udivpoison.ll` once `equiv_F1` holds**: LLVM2Lean agrees with Vellvm's observation under every oracle. -/
theorem agree_udivpoison (h : F1Hyp) (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) udivpoisonObs (ObsL (runL udivpoisonM 0 (pure []) o)) :=
  agree_of_E1 (h ι _ _ _ inF1_udivpoison corrP_udivpoison fileOk_udivpoison) start_udivpoison obs_udivpoison o

/-! ## `stage0/fidelity/unreach.ll` -/

def unreachP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/unreach.ll.v.ast"
def unreachV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/unreach.ll.v.ast"
def unreachM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/unreach.ll"
/-- Vellvm's observation of `unreach.ll`. -/
def unreachObs : Obs dvalue := .fin {} .ub

theorem inF1_unreach : Equiv.Fragment.InF1 unreachP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_unreach : lower unreachP = unreachV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [unreachP, unreachV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]

theorem corrP_unreach : CorrP unreachP unreachM :=
  ⟨lower_unreach ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_unreach : FileOk "unreach.ll" := by unfold FileOk; decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem obs_unreach : ObsV (runV unreachP) unreachObs := by
  unfold runV unreachObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [unreachP] []))) = unreachV from lower_unreach, unreachV]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

theorem start_unreach : startL unreachM "unreach.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := unreachM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-- **`unreach.ll` once `equiv_F1` holds**: LLVM2Lean agrees with Vellvm's observation under every oracle. -/
theorem agree_unreach (h : F1Hyp) (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) unreachObs (ObsL (runL unreachM 0 (pure []) o)) :=
  agree_of_E1 (h ι _ _ _ inF1_unreach corrP_unreach fileOk_unreach) start_unreach obs_unreach o


/-! ## `docs/hypotheses/f1-examples/callchain.ll` (hand-written; F1, not F0) -/

def callchainP : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/f1-examples/callchain.v.ast"
def callchainV : VProg := vellvm_prog% "docs/hypotheses/f1-examples/callchain.v.ast"
def callchainM : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/f1-examples/callchain.ll"
/-- Vellvm's observation of `callchain.ll` (`callchain.vellvm-i.json`). -/
def callchainObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 39)))

theorem inF1_callchain : Equiv.Fragment.InF1 callchainP := by decide +kernel
theorem not_inF0_callchain : ¬ Equiv.Fragment.InF0 callchainP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_callchain : lower callchainP = callchainV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "g")) (callee_attrs callchainP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "f")) (callee_attrs callchainP) = some ([], [[]]) := rfl
  have h2 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs callchainP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs callchainP = C at h0 h1 h2 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1 h2
  simp [h0, h1, h2, callchainP, callchainV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]

theorem corrP_callchain : CorrP callchainP callchainM :=
  ⟨lower_callchain ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_callchain : FileOk "callchain.ll" := by unfold FileOk; decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem obs_callchain : ObsV (runV callchainP) callchainObs := by
  unfold runV callchainObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [callchainP] []))) = callchainV from lower_callchain, callchainV]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

theorem start_callchain : startL callchainM "callchain.ll" = some (2, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := callchainM.funcs[2]) (by decide +kernel) (by rfl) (by rfl)

/-- **`callchain.ll` once `equiv_F1` holds**: LLVM2Lean agrees with Vellvm's observation under every oracle. -/
theorem agree_callchain (h : F1Hyp) (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) callchainObs (ObsL (runL callchainM 2 (pure []) o)) :=
  agree_of_E1 (h ι _ _ _ inF1_callchain corrP_callchain fileOk_callchain) start_callchain obs_callchain o

/-! ## `docs/hypotheses/f1-examples/callpoison.ll` (hand-written; F1, not F0) -/

def callpoisonP : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/f1-examples/callpoison.v.ast"
def callpoisonV : VProg := vellvm_prog% "docs/hypotheses/f1-examples/callpoison.v.ast"
def callpoisonM : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/f1-examples/callpoison.ll"
/-- Vellvm's observation of `callpoison.ll` (`callpoison.vellvm-i.json`). -/
def callpoisonObs : Obs dvalue := .fin {} (.ret DVALUE_Poison)

theorem inF1_callpoison : Equiv.Fragment.InF1 callpoisonP := by decide +kernel
theorem not_inF0_callpoison : ¬ Equiv.Fragment.InF0 callpoisonP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_callpoison : lower callpoisonP = callpoisonV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "p")) (callee_attrs callpoisonP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs callpoisonP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs callpoisonP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, callpoisonP, callpoisonV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]

theorem corrP_callpoison : CorrP callpoisonP callpoisonM :=
  ⟨lower_callpoison ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_callpoison : FileOk "callpoison.ll" := by unfold FileOk; decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem obs_callpoison : ObsV (runV callpoisonP) callpoisonObs := by
  unfold runV callpoisonObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [callpoisonP] []))) = callpoisonV from lower_callpoison, callpoisonV]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

theorem start_callpoison : startL callpoisonM "callpoison.ll" = some (1, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := callpoisonM.funcs[1]) (by decide +kernel) (by rfl) (by rfl)

/-- **`callpoison.ll` once `equiv_F1` holds**: LLVM2Lean agrees with Vellvm's observation under every oracle. -/
theorem agree_callpoison (h : F1Hyp) (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) callpoisonObs (ObsL (runL callpoisonM 1 (pure []) o)) :=
  agree_of_E1 (h ι _ _ _ inF1_callpoison corrP_callpoison fileOk_callpoison) start_callpoison obs_callpoison o

/-! ## `docs/hypotheses/f1-examples/callub.ll` (hand-written; F1, not F0) -/

def callubP : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/f1-examples/callub.v.ast"
def callubV : VProg := vellvm_prog% "docs/hypotheses/f1-examples/callub.v.ast"
def callubM : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/f1-examples/callub.ll"
/-- Vellvm's observation of `callub.ll` (`callub.vellvm-i.json`). -/
def callubObs : Obs dvalue := .fin {} .ub

theorem inF1_callub : Equiv.Fragment.InF1 callubP := by decide +kernel
theorem not_inF0_callub : ¬ Equiv.Fragment.InF0 callubP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_callub : lower callubP = callubV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "d")) (callee_attrs callubP) = some ([], [[], []]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs callubP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs callubP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, callubP, callubV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]

theorem corrP_callub : CorrP callubP callubM :=
  ⟨lower_callub ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_callub : FileOk "callub.ll" := by unfold FileOk; decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem obs_callub : ObsV (runV callubP) callubObs := by
  unfold runV callubObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [callubP] []))) = callubV from lower_callub, callubV]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

theorem start_callub : startL callubM "callub.ll" = some (1, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := callubM.funcs[1]) (by decide +kernel) (by rfl) (by rfl)

/-- **`callub.ll` once `equiv_F1` holds**: LLVM2Lean agrees with Vellvm's observation under every oracle. -/
theorem agree_callub (h : F1Hyp) (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) callubObs (ObsL (runL callubM 1 (pure []) o)) :=
  agree_of_E1 (h ι _ _ _ inF1_callub corrP_callub fileOk_callub) start_callub obs_callub o

/-! ## `stage0/fidelity/selpoison.ll` -/

def selpoisonP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/selpoison.ll.v.ast"
def selpoisonV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/selpoison.ll.v.ast"
def selpoisonM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/selpoison.ll"
/-- Vellvm's observation of `selpoison.ll`: `select` on a poison condition (`icmp` of an `add nsw`
overflow) is poison (`eval_select`, `poison_of_dtyp i32`), which `@main` returns. -/
def selpoisonObs : Obs dvalue := .fin {} (.ret DVALUE_Poison)

theorem inF1_selpoison : Equiv.Fragment.InF1 selpoisonP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_selpoison : lower selpoisonP = selpoisonV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [selpoisonP, selpoisonV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]

theorem corrP_selpoison : CorrP selpoisonP selpoisonM :=
  ⟨lower_selpoison ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_selpoison : FileOk "selpoison.ll" := by unfold FileOk; decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
/-- `vstep` with `eval_select`/`poison_of_dtyp` unfolded: the condition is the literal poison by
then, so `eval_select`'s first arm fires. -/
theorem obs_selpoison : ObsV (runV selpoisonP) selpoisonObs := by
  unfold runV selpoisonObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [selpoisonP] []))) = selpoisonV from lower_selpoison, selpoisonV,
    Vellvm.Semantics.Operations.eval_select, poison_of_dtyp]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

theorem start_selpoison : startL selpoisonM "selpoison.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := selpoisonM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-- **`selpoison.ll` once `equiv_F1` holds**: LLVM2Lean agrees with Vellvm's observation under every oracle. -/
theorem agree_selpoison (h : F1Hyp) (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) selpoisonObs (ObsL (runL selpoisonM 0 (pure []) o)) :=
  agree_of_E1 (h ι _ _ _ inF1_selpoison corrP_selpoison fileOk_selpoison) start_selpoison obs_selpoison o

/-! ## Value mutation: `phi2.ll` does not return `i32 3` -/

/-- Vellvm's observation of `phi2.ll` is unique (`ObsV.unique`), so a wrong value is refuted. -/
theorem not_obs_phi2_3 : ¬ ObsV (runV phi2P) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 3)))) := by
  intro h
  have := ObsV.unique obs_phi2 h
  unfold phi2Obs at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

/-- Value mutation: `selpoison.ll` does not return `i32 1`, the common value of both `select` arms
(poison condition, so the result is poison). -/
theorem not_obs_selpoison_1 : ¬ ObsV (runV selpoisonP) ret1Obs := by
  intro h
  have := ObsV.unique obs_selpoison h
  unfold selpoisonObs ret1Obs at this
  injection this with _ he
  injection he with he
  cases he

end Equiv.Whole.ExamplesRunF1
