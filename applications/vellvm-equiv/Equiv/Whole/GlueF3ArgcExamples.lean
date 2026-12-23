import Equiv.Whole.ExamplesRunF3Corpus

/-!
# Instances of the F3 argc lock and glue at the harness's `file = "todo"` (H13)

`RelF3.lock_main_argc_F3` and `GlueF3.e1_main_argc_F3` are applied
directly (not through `equiv_F3`) to a real argc program, `stage0/fidelity/mainargs.ll`
(`define i32 @main(i32 %argc, ptr %argv)`), with the harness's file name `"todo"` (Vellvm's
`argv[0]`, `ArgcFileOk`, H13). Every premise is discharged: the program-shape ones by
`decide +kernel`, `CorrWith` from the checker's `corrP_s0_fidelity_mainargs`, `InF3D`/`InF3L` by
the decider and `inF3L_of_corrP`, and the run hypothesis from `ExamplesRunF3Corpus`.

* `mainargs_e1_argc_F3`: `e1_main_argc_F3`'s conclusion, `E1 ι P M "todo"`, with its `hlock`
  discharged by `RelF3.lock_main_argc_F3` applied to this pair (so both are instantiated).

**Mutation.** At any other file name the glue's `hargv : file = "todo"` fails, and so does
`ArgcFileOk` for this `@main` (`mainargs_not_argcFileOk_x`).
-/

namespace Equiv.Whole.GlueF3ArgcExamples

open Equiv Equiv.Corr Equiv.Whole Equiv.Whole.GlueF3
open Equiv.Bridge (PtrMap)
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG Vellvm.Syntax.RawIdMaps

abbrev P := Equiv.Examples.P3d.s0_fidelity_mainargsP
abbrev V := Equiv.Examples.P3d.s0_fidelity_mainargsV
abbrev M := Equiv.Examples.P3d.s0_fidelity_mainargsM

theorem defs_length : V.m_definitions.length = 1 := by decide +kernel
theorem funcs_size : M.funcs.size = 1 := by decide +kernel

def df : definition dtyp (cfg dtyp) := V.m_definitions[0]'(by rw [defs_length]; decide)
def fn : LLVM2Lean.IR.Func := M.funcs[0]'(by rw [funcs_size]; decide)

theorem df_get : V.m_definitions[0]? = some df := List.getElem?_eq_getElem _
theorem fn_get : M.funcs[0]? = some fn := Array.getElem?_eq_getElem _

theorem entry_isSome : (RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df)))).isSome = true := by
  decide +kernel

def b0 : block dtyp := (RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df)))).get entry_isSome

theorem b0_find : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0 :=
  Option.eq_some_of_isSome entry_isSome

theorem inF3D_V : InF3D V := by decide +kernel

theorem inF3L_M : InF3L M :=
  inF3L_of_corrP (Equiv.Examples.P3d.lower_s0_fidelity_mainargs ▸ inF3D_V)
    ExamplesRunF3Corpus.inF3_s0_fidelity_mainargs ExamplesRunF3Corpus.scalarParams_s0_fidelity_mainargs
    Equiv.Examples.P3d.corrP_s0_fidelity_mainargs

theorem corr_V : Corr V M := by
  have h := Equiv.Examples.P3d.corrP_s0_fidelity_mainargs.1
  rw [Equiv.Examples.P3d.lower_s0_fidelity_mainargs] at h
  exact h

theorem df_len : (df_args df).length = 2 := by decide +kernel
theorem fn_ty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ := by decide +kernel
theorem df_name : dc_name (df_prototype df) = Name (string.ofString "main") := by decide +kernel
theorem mainIdx_M : mainIdx M = some 0 := by decide +kernel

/-- **Instance (`e1_main_argc_F3`)** at the harness's file name `"todo"` (H13): every premise of the
argc glue is discharged for `mainargs.ll`, the lock by `RelF3.lock_main_argc_F3`. -/
theorem mainargs_e1_argc_F3 (ι : PtrMap) : E1 ι P M "todo" := by
  obtain ⟨ws, hcw⟩ := corr_V
  exact e1_main_argc_F3 ι P M "todo" V df b0 Equiv.Examples.P3d.lower_s0_fidelity_mainargs
    (by decide +kernel) (by decide +kernel) (List.mem_of_getElem? df_get) df_name
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) df_len b0_find 0 fn
    ExamplesRunF3Corpus.fileOk_s0_fidelity_mainargs rfl mainIdx_M fn_get fn_ty
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ExamplesRunF3Corpus.runHyp_s0_fidelity_mainargs
    (RelF3.lock_main_argc_F3 V ws M hcw inF3D_V inF3L_M df b0 0 fn df_get fn_get b0_find df_len
      fn_ty df_name)

/-- **Mutation**: at file `"x"`, `ArgcFileOk` fails for `mainargs.ll`'s argc `@main`, so the glue's
`hargv : file = "todo"` premise cannot be met. -/
theorem mainargs_not_argcFileOk_x : ¬ ArgcFileOk M "x" :=
  not_argcFileOk_x mainIdx_M fn_get fn_ty

end Equiv.Whole.GlueF3ArgcExamples
