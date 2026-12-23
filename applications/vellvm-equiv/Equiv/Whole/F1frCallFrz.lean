import Equiv.Whole.RelF1fr
import Equiv.Whole.ExamplesRun
import Equiv.Sim.VTactic

/-!
# `callfrz.ll`: a `freeze` of poison inside a callee (F1fr, not F1, not F0fr)

Rule 6 for F1fr. `@f` computes `freeze i32 poison`, `and 7`, and
returns it; `@main` calls `@f` and returns its result. The recorded Vellvm run
(`callfrz.vellvm-i.json`) returns `i32 0`; `llvm2lean-run` returns `0` with one internal choice.

* `inF1fr_cf`, `not_inF1_cf`, `not_inF0fr_cf`: the program is in F1fr only (`decide +kernel`).
* `runL_cf`: LLVM2Lean's run under any oracle `o` returns `o`'s choice `and 7`.
* **Instance** `E2_cf_of_F1fr`: `equiv_F1fr'` applied to it.
* **Mutation** `not_E1_cf`: `E1` fails (`ret 0` at `Orc.zero`, `ret 1` at `orc1`), so the conclusion
  of `equiv_F1fr'` cannot be strengthened to `E1`. 3 standard axioms.
-/

namespace Equiv.Whole.F1frCallFrz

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

def cfP : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/f1fr-examples/callfrz.v.ast"
def cfV : VProg := vellvm_prog% "docs/hypotheses/f1fr-examples/callfrz.v.ast"
def cfM : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/f1fr-examples/callfrz.ll"

theorem inF1fr_cf : Equiv.Fragment.InF1fr cfP := by decide +kernel
theorem not_inF1_cf : ¬ Equiv.Fragment.InF1 cfP := by decide +kernel
theorem not_inF0fr_cf : ¬ Equiv.Fragment.InF0fr cfP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_cf : lower cfP = cfV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "f")) (callee_attrs cfP) = some ([], []) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs cfP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs cfP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, cfP, cfV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]

theorem corrP_cf : CorrP cfP cfM :=
  ⟨lower_cf ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_cf : FileOk "callfrz.ll" := by unfold FileOk; decide +kernel

section L
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Sim.L Equiv.Sim.L.Examples
set_option maxRecDepth 100000

theorem cf_f_step [Who] (o : Orc) (s : St) :
    (blockStep (fnBody {} cfM (Module.call {} cfM) 0 cfM.funcs[0] (0, #[]))).run o s =
      (blockStep (termB {} cfM (Module.call {} cfM) 0 cfM.funcs[0]
          #[.int 32 (.val (BitVec.ofNat 32 (o.int (HasTicks.tick s .int)))),
            .int 32 (.val (BitVec.ofNat 32 (o.int (HasTicks.tick s .int)) &&& 7#32))]
          (.ret (some (.loc 1))))).run o (HasTicks.bump s .int) := by
  rw [fnBody_insts (b := cfM.funcs[0].blocks[0]) rfl]
  simp [cfM, instsB, stepI, IR.execK, Inst.exec]
  rw [run_bind_ret (Equiv.Whole.ExamplesRun.run_freeze_i32 o s)]
  simp [IBinOp.run, IBinOp.ubDec, IBinOp.isDiv, IBinOp.isSDiv, IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits,
    PVal.poisonIf]

/-- `@f`, called from any depth: it returns `o`'s answer to a choice, `and 7`. -/
theorem cf_call_f [Who] (o : Orc) (s : St) (ha : activeOK cfM s) :
    ∃ n s₂, (Module.call {} cfM ⟨.fn 0, [], [], {}⟩).run o s =
      .ret [] (.ok (.ret (.int 32 (.val (BitVec.ofNat 32 (o.int n) &&& 7#32)))), s₂) ∧
      s₂.active = s.active ∧ s₂.acts = s.acts ∧ s₂.atexit = s.atexit ∧ s₂.mem.frames = s.mem.frames := by
  obtain ⟨⟨fr, hfr⟩, hac, hxs, hat⟩ := enterSt_frame (cfg := {}) (f := 0) (cfM.funcs[0].attrs.meet {}) s
  generalize hs₁ : enterSt {} 0 (cfM.funcs[0].attrs.meet {}) s = s₁ at hfr hac hxs hat
  obtain ⟨s₂, hl, -, h1, h2, h3, h4⟩ := leaveU_ret_F1 (o := o)
    (ρ := #[.int 32 (.val (BitVec.ofNat 32 (o.int (HasTicks.tick s₁ .int)))),
      .int 32 (.val (BitVec.ofNat 32 (o.int (HasTicks.tick s₁ .int)) &&& 7#32))])
    (v := .int 32 (.val (BitVec.ofNat 32 (o.int (HasTicks.tick s₁ .int)) &&& 7#32))) (fn := cfM.funcs[0])
    (s := HasTicks.bump s₁ .int) rfl rfl rfl rfl hfr hac hxs
  refine ⟨HasTicks.tick s₁ .int, s₂,
    run_call_ret (fn := cfM.funcs[0]) rfl rfl (NorecOK.of_module rfl ha) (by simp [FrameRoom]) ?_,
    h2, h3, h4.trans hat, h1⟩
  rw [hs₁]
  refine run_runBM_ret ?_
  rw [cf_f_step]
  exact run_blockStep_ret rfl hl

/-- `@main`'s call site. -/
abbrev cfCall : Call := match cfM.funcs[1].blocks[0]!.insts with | [Inst.call c] => c | _ => default

/-- `@main`, called from the initial state: it returns `@f`'s result. -/
theorem cf_call_main [Who] (o : Orc) (s : St) (ha : s.active = []) :
    ∃ n s₂, (Module.call {} cfM ⟨.fn 1, [], [], {}⟩).run o s =
      .ret [] (.ok (.ret (.int 32 (.val (BitVec.ofNat 32 (o.int n) &&& 7#32)))), s₂) ∧
      s₂.atexit = s.atexit := by
  obtain ⟨⟨fr, hfr⟩, hac, hxs, hat⟩ := enterSt_frame (cfg := {}) (f := 1) (cfM.funcs[1].attrs.meet {}) s
  generalize hs₁ : enterSt {} 1 (cfM.funcs[1].attrs.meet {}) s = s₁ at hfr hac hxs hat
  have ha₁ : activeOK cfM s₁ := by
    intro g hg; rw [hac, ha] at hg
    rcases List.mem_cons.1 hg with rfl | hg
    · decide
    · cases hg
  obtain ⟨n, s₃, hc, h1₃, h2₃, h3₃, h4₃⟩ := cf_call_f o s₁ ha₁
  obtain ⟨s₂, hl, -, -, -, -, h4⟩ := leaveU_ret_F1 (o := o)
    (ρ := #[.int 32 (.val (BitVec.ofNat 32 (o.int n) &&& 7#32))])
    (v := .int 32 (.val (BitVec.ofNat 32 (o.int n) &&& 7#32)))
    (fn := cfM.funcs[1]) rfl rfl rfl rfl (h4₃.trans hfr) (h1₃.trans hac) (h2₃.trans hxs)
  refine ⟨n, s₂, run_call_ret (fn := cfM.funcs[1]) rfl rfl (NorecOK.of_not_mem (by simp [ha]))
    (by simp [FrameRoom]) ?_, by rw [h4, h3₃, hat]⟩
  rw [hs₁]
  refine runBM_ret (b := cfM.funcs[1].blocks[0]) rfl ?_
  rw [blockB, show cfM.funcs[1].blocks[0].insts = [.call cfCall] from rfl, instsB]
  refine (blockStep_call_fn (c := cfCall) rfl rfl rfl hc rfl).trans ?_
  rw [T_prepend_nil]
  exact run_blockStep_ret rfl hl

/-- **LLVM2Lean on `callfrz.ll`**, under every oracle: `@main` returns `@f`'s frozen choice, `and 7`. -/
theorem runL_cf (o : Orc) : ∃ n, Equiv.ObsL (runL cfM 1 (pure []) o) =
    .fin {} (.ret (.int 32 (.val (BitVec.ofNat 32 (o.int n) &&& 7#32)))) := by
  letI : Who := Who.main
  obtain ⟨s₁, hi, hh, ha⟩ := init_quiet (m := cfM) rfl rfl o
  obtain ⟨n, s₂, hc, hx⟩ := cf_call_main o s₁ ha
  exact ⟨n, ObsL_of_ret (Equiv.Whole.ExamplesRun.runL_of_call hi hc (by rw [hx]; exact hh)) rfl⟩

end L

section E
open Equiv.Bridge (PtrMap ValRel)

theorem start_cf : startL cfM "callfrz.ll" = some (1, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := cfM.funcs[1]) (by decide +kernel) (by rfl) (by rfl)

/-- **Instance** (rule 6): `equiv_F1fr'` on `callfrz.ll`, a program in F1fr whose `freeze` is in a
callee (so neither in F1 nor in F0fr). -/
theorem E2_cf_of_F1fr (ι : PtrMap) : E2 ι cfP cfM "callfrz.ll" :=
  F1fr.equiv_F1fr' ι cfP cfM "callfrz.ll" inF1fr_cf corrP_cf fileOk_cf

/-- **Mutation**: `E1` fails on `callfrz.ll`. LLVM2Lean returns `0` at `Orc.zero` and `1` at
`ExamplesRun.orc1`, so no Vellvm observation agrees with both; `equiv_F1fr'`'s conclusion cannot
be strengthened to `E1` (nor its `Orc.zero` replaced by `orc1`, at which `E2` would need `ret 1`).
Independent of `equiv_F1fr'` and of Vellvm's run. -/
theorem not_E1_cf (ι : PtrMap) : ¬ E1 ι cfP cfM "callfrz.ll" := by
  rintro ⟨f, args, hs, oV, -, hA⟩
  rw [start_cf] at hs
  cases hs
  have h0 := hA FVM.Orc.zero
  have h1 := hA Equiv.Whole.ExamplesRun.orc1
  obtain ⟨n0, e0⟩ := runL_cf FVM.Orc.zero
  obtain ⟨n1, e1⟩ := runL_cf Equiv.Whole.ExamplesRun.orc1
  rw [e0] at h0; rw [e1] at h1
  have z : BitVec.ofNat 32 (FVM.Orc.zero.int n0) &&& 7#32 = 0#32 := by simp [FVM.Orc.zero]
  have o1 : BitVec.ofNat 32 (Equiv.Whole.ExamplesRun.orc1.int n1) &&& 7#32 = 1#32 := by
    simp [Equiv.Whole.ExamplesRun.orc1]
  rw [z] at h0; rw [o1] at h1
  cases oV with
  | div c => exact h0.elim
  | fin out e =>
    obtain ⟨-, h0⟩ := h0
    obtain ⟨-, h1⟩ := h1
    cases e with
    | ret v =>
      simp only [End.Agree] at h0 h1
      generalize hw0 : (LLVM2Lean.IR.Val.int 32 (.val 0#32)) = w0 at h0
      generalize hw1 : (LLVM2Lean.IR.Val.int 32 (.val 1#32)) = w1 at h1
      cases h0 <;> cases h1 <;> simp_all <;>
        first
        | (have h := eq_of_heq (hw0.trans hw1.symm); simp at h)
        | (have h := hw0.trans hw1.symm; simp at h)
    | _ => exact h0.elim

end E
end Equiv.Whole.F1frCallFrz
