import Equiv.Whole.ExamplesRunF1
import Equiv.FragmentXMono
import Equiv.Differences.MemKit

/-!
# Instances of `E3` (`Equiv.Whole.Defs`)

* **Instance** (`E3_ptraddr`): `stage0/fidelity/ptraddr.ll` (`alloca`, `ptrtoint`, `trunc`, `ret`;
  governed by D-0020, both-allowed). Vellvm returns `i32 44` (`obs_ptraddr`, by `vstep`);
  LLVM2Lean returns 48 at `Orc.zero` and 44 at the oracle list `[0,0,44]` (`runL_ptraddr_44`,
  evaluated in the kernel, the replay `Equiv.Differences.D0020.D0020_e3` records on the same
  program text). So E3 holds with that oracle, and E1 and E2 fail (`not_E1_ptraddr`,
  `not_E2_ptraddr`): the pair needs E3.
* **Mutation** (`not_E3_ret1_retM`): a pair whose Vellvm value no oracle reaches. LLVM2Lean's run of
  `ret.ll` returns `i32 42` under every oracle (`ExamplesRun.runL_ret`), while Vellvm's run of
  `ret1.ll` returns `i32 1` (`ExamplesRunF1.obs_ret1`), so `E3` is refuted over all oracles. (D-0009's
  shape, an oracle-independent check on LLVM2Lean's side, is argued there but not proved for every
  oracle; this pair is the proved version of the same refutation.)
-/

namespace Equiv.Whole.E3Examples

open Equiv Equiv.Corr Equiv.Whole Vellvm.Numeric Vellvm.Semantics.DynamicValues
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

@[local simp] theorem t2d_I (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Pointer (env) (t) :
    typ_to_dtyp env (TYPE_Pointer t) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Function (env) (r ps va) :
    typ_to_dtyp env (TYPE_Function r ps va) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Void (env) : typ_to_dtyp env TYPE_Void = DTYPE_Base DTYPE_Void := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
set_option linter.unusedSimpArgs false

open Equiv.Bridge (PtrMap ValRel)

/-! ## `third_party/llvm2lean/corpus/stage0/fidelity/ptraddr.ll` (F6), D-0020 -/

def ptraddrP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/ptraddr.ll.v.ast"
def ptraddrV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/ptraddr.ll.v.ast"
def ptraddrM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/ptraddr.ll"

theorem inF6_ptraddr : Equiv.Fragment.InF6 ptraddrP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_ptraddr : lower ptraddrP = ptraddrV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [ptraddrP, ptraddrV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_ptraddr : CorrP ptraddrP ptraddrM :=
  ⟨lower_ptraddr ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_ptraddr : FileOk "ptraddr.ll" := by unfold FileOk; decide +kernel

theorem start_ptraddr : startL ptraddrM "ptraddr.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := ptraddrM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-- Vellvm's observation of `ptraddr.ll`: `i32 44` (Vellvm in Lean and vellvm -i 7f0610c,
`data/vellvm-ocaml/.../ptraddr.ll.vellvm-i.json`). -/
def ptraddrObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 44)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_ptraddr : ObsV (runV ptraddrP) ptraddrObs := by
  unfold runV ptraddrObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [ptraddrP] []))) = ptraddrV from lower_ptraddr, ptraddrV,
    Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

section L
open LLVM2Lean FVM LLVM2Lean.IR

/-- The returned value of a finished run of the fuelled driver, if it returned with an empty
trace (no output event). -/
def quietRet : Exec.Halt Event MCfg MEnd × Unit → Option Val
  | (.done out (.ok (.ret v), _), _) => if out.isEmpty then some v else none
  | _ => none

theorem quietRet_some {r : Exec.Halt Event MCfg MEnd × Unit} {v : Val} (h : quietRet r = some v) :
    ∃ s, r = (.done #[] (.ok (.ret v), s), ()) := by
  obtain ⟨h1, ⟨⟩⟩ := r
  cases h1 with
  | done out y =>
    obtain ⟨e, s⟩ := y
    cases e with
    | ok rr =>
      cases rr with
      | ret w =>
        simp only [quietRet] at h
        split at h
        · rename_i he
          simp only [Option.some.injEq] at h; subst h
          exact ⟨s, by rw [Array.isEmpty_iff.mp he]⟩
        · simp at h
      | _ => simp [quietRet] at h
    | error _ => simp [quietRet] at h
  | _ => simp [quietRet] at h

/-- A quiet run of `main` (no argument) that returns `v` within its fuel: LLVM2Lean's observation is
the return of `v` with no output. -/
theorem ObsL_of_quietRet {m : Module} {f : FnId} {o : Orc} {fuel : Nat} {v : Val}
    (h : quietRet (Exec.run {} m (Exec.callSetup m f []) o (fun _ _ _ => ()) fuel ()) = some v) :
    ObsL (runL m f (pure []) o) = .fin {} (.ret v) := by
  obtain ⟨s, hr⟩ := quietRet_some h
  rw [Equiv.Whole.Glue.runL_nil, Exec.runAt_of_done {} m f [] o _ fuel () () #[] _ hr]
  rfl

/-- LLVM2Lean's run of `ptraddr.ll` at the oracle list `[0,0,44]` (the replay of Vellvm's address,
`--oracle-list 0,0,44`), evaluated in the kernel. -/
theorem ptraddr_run44 : quietRet (Exec.run {} ptraddrM (Exec.callSetup ptraddrM 0 [])
    (Orc.ofList [0,0,44] []) (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 44)) := by decide +kernel

/-- LLVM2Lean's run of `ptraddr.ll` at `Orc.zero` (det): the `alloca` is at 48. -/
theorem ptraddr_run0 : quietRet (Exec.run {} ptraddrM (Exec.callSetup ptraddrM 0 [])
    Orc.zero (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 48)) := by decide +kernel

theorem runL_ptraddr_44 :
    ObsL (runL ptraddrM 0 (pure []) (Orc.ofList [0,0,44] [])) = .fin {} (.ret (.int 32 (.val 44))) :=
  ObsL_of_quietRet ptraddr_run44

theorem runL_ptraddr_0 :
    ObsL (runL ptraddrM 0 (pure []) Orc.zero) = .fin {} (.ret (.int 32 (.val 48))) :=
  ObsL_of_quietRet ptraddr_run0

end L

/-- **E3 holds on `ptraddr.ll`** (D-0020's allowed-outcome form), at the oracle list `[0,0,44]`:
both return `i32 44`. -/
theorem E3_ptraddr (ι : PtrMap) : E3 ι ptraddrP ptraddrM "ptraddr.ll" :=
  ⟨0, pure [], start_ptraddr, _, obs_ptraddr, FVM.Orc.ofList [0,0,44] [], by
    rw [runL_ptraddr_44]
    exact ⟨rfl, ValRel.int (ι := ι) 32 (Integers.repr 32 44)⟩⟩

/-- **E2 fails on `ptraddr.ll`**: at `Orc.zero` LLVM2Lean returns 48, not Vellvm's 44. -/
theorem not_E2_ptraddr (ι : PtrMap) : ¬ E2 ι ptraddrP ptraddrM "ptraddr.ll" := by
  rintro ⟨f, args, hs, oV, hV, hA⟩
  rw [start_ptraddr] at hs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs).symm
  rw [ObsV.unique hV obs_ptraddr, runL_ptraddr_0] at hA
  obtain ⟨-, h⟩ := hA
  have h' : RetRel ι (DVALUE_Base (DVALUE_I 32 (Integers.repr 32 44))) (.int 32 (.val 48)) := h
  generalize hw : (LLVM2Lean.IR.Val.int 32 (.val 48)) = w at h'
  cases h' with
  | int => exact absurd hw (by decide)

/-- **E1 fails on `ptraddr.ll`** (it would give E2). -/
theorem not_E1_ptraddr (ι : PtrMap) : ¬ E1 ι ptraddrP ptraddrM "ptraddr.ll" :=
  fun h => not_E2_ptraddr ι h.E2

/-- `ptraddr.ll` is an instance of the F6 shape `InF6 → CorrP → FileOk → E3`: the hypotheses hold
and so does the conclusion. -/
theorem F6_shape_ptraddr (ι : PtrMap) :
    Equiv.Fragment.InF6 ptraddrP ∧ CorrP ptraddrP ptraddrM ∧ FileOk "ptraddr.ll" ∧
      E3 ι ptraddrP ptraddrM "ptraddr.ll" :=
  ⟨inF6_ptraddr, corrP_ptraddr, fileOk_ptraddr, E3_ptraddr ι⟩

/-! ## Mutation: a Vellvm value that no oracle reaches -/

/-- **Mutation**: Vellvm's `ret1.ll` (`i32 1`) against LLVM2Lean's `ret.ll` (`i32 42` under every
oracle, `ExamplesRun.runL_ret`): no oracle gives Vellvm's value, so `E3` fails. -/
theorem not_E3_ret1_retM (ι : PtrMap) :
    ¬ E3 ι ExamplesRunF1.ret1P ExamplesRun.retM "ret.ll" := by
  rintro ⟨f, args, hs, oV, hV, o, hA⟩
  rw [ExamplesRun.start_retM] at hs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs).symm
  rw [ObsV.unique hV ExamplesRunF1.obs_ret1, ExamplesRun.runL_ret] at hA
  obtain ⟨-, h⟩ := hA
  have h' : RetRel ι (DVALUE_Base (DVALUE_I 32 (Integers.repr 32 1))) (.int 32 (.val 42)) := h
  generalize hw : (LLVM2Lean.IR.Val.int 32 (.val 42)) = w at h'
  cases h' with
  | int => exact absurd hw (by decide)

end Equiv.Whole.E3Examples
