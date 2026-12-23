import Equiv.Examples.P3d
import Equiv.Examples.P3dF2
import Equiv.Examples.P3dF3
import Equiv.Whole.F3
import Equiv.Whole.RunHypF3NoMem
import Equiv.Whole.RunHypF3Flags23
import Equiv.Whole.RunHypF3Reach

/-!
# `equiv_F3` on the corpus's F3 programs

For each corpus program in F3 with an example (its `P`, `V`, `M`,
`lower_` and `corrP_` are in `Equiv/Examples/P3d*.lean`), every premise of `equiv_F3`
(`Whole/F3.lean`) is discharged: `inF3_` and `scalarParams_` by `decide +kernel`, `fileOk_`,
`argcFileOk_` (`argcFileOk_of_main0` with the program's file name when `@main` takes no argument,
`argcFileOk_todo` with Vellvm's `"todo"` when it takes `(argc, argv)`: `ArgcFileOk` forces that
name, Vellvm's fixed `argv[0]`, so for those programs `e1_X` is about file `"todo"`, not the corpus
file name), and the run hypotheses
`runHyp_ : GlueF3.RunHypF3 P` through `RunHypF3NoMem.runHypF3_noMem'` with `memFree_` (no `load`,
`store`, `alloca` or `getelementptr` in any block of `lower P`, by `decide +kernel`), or, for a
program with memory instructions, through its own `Reach` proof (`flags23.ll`:
`RunHypF3Flags23.runHypF3_flags23`). The
conclusion is `e1_X ι : E1 ι XP XM file`, which holds as soon as `equiv_F3` is proved.

Fully discharged: 57 of the 62 corpus F3 programs.

Not discharged:
- `../../llvm2lean/corpus/stage0/fidelity/infloop.ll`: no example (Vellvm's run is over the examples' budget).
- `../../llvm2lean/corpus/stage0/fidelity/loop.ll`: no example (Vellvm's run is over the examples' budget).
- `../../llvm2lean/corpus/stage1/expanded/verify.r0.ll`: out of scope by design: invalid IR (a φ with two entries for one edge), which LLVM2Lean's front end rejects; no `m` has `Corr` with it, since `Corr`'s `PhisWf` clause fails (`Equiv.Corr.Examples.not_corr_verify_r0`).
- `../../llvm2lean/corpus/stage1/expanded/verify.r1.ll`: out of scope by design: invalid IR (a φ with two entries for one edge), which LLVM2Lean's front end rejects; no `m` has `Corr` with it, since `Corr`'s `PhisWf` clause fails (`Equiv.Corr.Examples.not_corr_verify_r1`).
- `../../llvm2lean/corpus/stage1/upstream/verify.ll`: out of scope by design: invalid IR (a φ with two entries for one edge), which LLVM2Lean's front end rejects; no `m` has `Corr` with it, since `Corr`'s `PhisWf` clause fails (`Equiv.Corr.Examples.not_corr_verify`).
-/

namespace Equiv.Whole.ExamplesRunF3Corpus

open Equiv Equiv.Corr Equiv.Whole
open Equiv.Whole.RunHypF3NoMem (memFreeD runHypF3_noMem')
open Equiv.Bridge (PtrMap)

/-! ## `third_party/llvm2lean/corpus/stage0/coverage/select_vec.ll` -/

theorem inF3_s0_coverage_select_vec : Equiv.Fragment.InF3 Equiv.Examples.P3dF2.s0_coverage_select_vecP := by decide +kernel
theorem scalarParams_s0_coverage_select_vec : Equiv.Corr.scalarParamsD Equiv.Examples.P3dF2.s0_coverage_select_vecP = true := by decide +kernel
theorem fileOk_s0_coverage_select_vec : FileOk "select_vec.ll" := by unfold FileOk; decide +kernel
theorem argcFileOk_s0_coverage_select_vec : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3dF2.s0_coverage_select_vecM "select_vec.ll" :=
  Equiv.Whole.GlueF3.argcFileOk_of_main0 (f := 0) (fn := Equiv.Examples.P3dF2.s0_coverage_select_vecM.funcs[0]) _
    (by decide +kernel) (by rfl) (by rfl)
theorem memFree_s0_coverage_select_vec : memFreeD Equiv.Examples.P3dF2.s0_coverage_select_vecV = true := by decide +kernel
theorem runHyp_s0_coverage_select_vec : GlueF3.RunHypF3 Equiv.Examples.P3dF2.s0_coverage_select_vecP := runHypF3_noMem' Equiv.Examples.P3dF2.lower_s0_coverage_select_vec memFree_s0_coverage_select_vec
/-- **`equiv_F3` on `select_vec.ll`**, every premise discharged. -/
theorem e1_s0_coverage_select_vec (ι : PtrMap) : E1 ι Equiv.Examples.P3dF2.s0_coverage_select_vecP Equiv.Examples.P3dF2.s0_coverage_select_vecM "select_vec.ll" :=
  equiv_F3 ι _ _ _ inF3_s0_coverage_select_vec Equiv.Examples.P3dF2.corrP_s0_coverage_select_vec fileOk_s0_coverage_select_vec argcFileOk_s0_coverage_select_vec scalarParams_s0_coverage_select_vec runHyp_s0_coverage_select_vec

/-! ## `third_party/llvm2lean/corpus/stage0/fidelity/divzero.ll` -/

theorem inF3_s0_fidelity_divzero : Equiv.Fragment.InF3 Equiv.Examples.P3d.s0_fidelity_divzeroP := by decide +kernel
theorem scalarParams_s0_fidelity_divzero : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.s0_fidelity_divzeroP = true := by decide +kernel
theorem fileOk_s0_fidelity_divzero : FileOk "divzero.ll" := by unfold FileOk; decide +kernel
theorem argcFileOk_s0_fidelity_divzero : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.s0_fidelity_divzeroM "divzero.ll" :=
  Equiv.Whole.GlueF3.argcFileOk_of_main0 (f := 0) (fn := Equiv.Examples.P3d.s0_fidelity_divzeroM.funcs[0]) _
    (by decide +kernel) (by rfl) (by rfl)
theorem memFree_s0_fidelity_divzero : memFreeD Equiv.Examples.P3d.s0_fidelity_divzeroV = true := by decide +kernel
theorem runHyp_s0_fidelity_divzero : GlueF3.RunHypF3 Equiv.Examples.P3d.s0_fidelity_divzeroP := runHypF3_noMem' Equiv.Examples.P3d.lower_s0_fidelity_divzero memFree_s0_fidelity_divzero
/-- **`equiv_F3` on `divzero.ll`**, every premise discharged. -/
theorem e1_s0_fidelity_divzero (ι : PtrMap) : E1 ι Equiv.Examples.P3d.s0_fidelity_divzeroP Equiv.Examples.P3d.s0_fidelity_divzeroM "divzero.ll" :=
  equiv_F3 ι _ _ _ inF3_s0_fidelity_divzero Equiv.Examples.P3d.corrP_s0_fidelity_divzero fileOk_s0_fidelity_divzero argcFileOk_s0_fidelity_divzero scalarParams_s0_fidelity_divzero runHyp_s0_fidelity_divzero

/-! ## `third_party/llvm2lean/corpus/stage0/fidelity/flags23.ll` -/

theorem inF3_s0_fidelity_flags23 : Equiv.Fragment.InF3 Equiv.Examples.P3dF3.s0_fidelity_flags23P := by decide +kernel
theorem scalarParams_s0_fidelity_flags23 : Equiv.Corr.scalarParamsD Equiv.Examples.P3dF3.s0_fidelity_flags23P = true := by decide +kernel
theorem fileOk_s0_fidelity_flags23 : FileOk "flags23.ll" := by unfold FileOk; decide +kernel
theorem argcFileOk_s0_fidelity_flags23 : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3dF3.s0_fidelity_flags23M "flags23.ll" :=
  Equiv.Whole.GlueF3.argcFileOk_of_main0 (f := 0) (fn := Equiv.Examples.P3dF3.s0_fidelity_flags23M.funcs[0]) _
    (by decide +kernel) (by rfl) (by rfl)
theorem runHyp_s0_fidelity_flags23 : GlueF3.RunHypF3 Equiv.Examples.P3dF3.s0_fidelity_flags23P := Equiv.Whole.RunHypF3Flags23.runHypF3_flags23
/-- **`equiv_F3` on `flags23.ll`**, every premise discharged. -/
theorem e1_s0_fidelity_flags23 (ι : PtrMap) : E1 ι Equiv.Examples.P3dF3.s0_fidelity_flags23P Equiv.Examples.P3dF3.s0_fidelity_flags23M "flags23.ll" :=
  equiv_F3 ι _ _ _ inF3_s0_fidelity_flags23 Equiv.Examples.P3dF3.corrP_s0_fidelity_flags23 fileOk_s0_fidelity_flags23 argcFileOk_s0_fidelity_flags23 scalarParams_s0_fidelity_flags23 runHyp_s0_fidelity_flags23

/-! ## `third_party/llvm2lean/corpus/stage0/fidelity/mainargs.ll` -/

theorem inF3_s0_fidelity_mainargs : Equiv.Fragment.InF3 Equiv.Examples.P3d.s0_fidelity_mainargsP := by decide +kernel
theorem scalarParams_s0_fidelity_mainargs : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.s0_fidelity_mainargsP = true := by decide +kernel
theorem fileOk_s0_fidelity_mainargs : FileOk "todo" := by unfold FileOk; decide +kernel
theorem argcFileOk_s0_fidelity_mainargs : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.s0_fidelity_mainargsM "todo" :=
  Equiv.Whole.GlueF3.argcFileOk_todo _
theorem memFree_s0_fidelity_mainargs : memFreeD Equiv.Examples.P3d.s0_fidelity_mainargsV = true := by decide +kernel
theorem runHyp_s0_fidelity_mainargs : GlueF3.RunHypF3 Equiv.Examples.P3d.s0_fidelity_mainargsP := runHypF3_noMem' Equiv.Examples.P3d.lower_s0_fidelity_mainargs memFree_s0_fidelity_mainargs
/-- **`equiv_F3` on `mainargs.ll`**, every premise discharged. -/
theorem e1_s0_fidelity_mainargs (ι : PtrMap) : E1 ι Equiv.Examples.P3d.s0_fidelity_mainargsP Equiv.Examples.P3d.s0_fidelity_mainargsM "todo" :=
  equiv_F3 ι _ _ _ inF3_s0_fidelity_mainargs Equiv.Examples.P3d.corrP_s0_fidelity_mainargs fileOk_s0_fidelity_mainargs argcFileOk_s0_fidelity_mainargs scalarParams_s0_fidelity_mainargs runHyp_s0_fidelity_mainargs

/-! ## `third_party/llvm2lean/corpus/stage0/fidelity/phi2.ll` -/

theorem inF3_s0_fidelity_phi2 : Equiv.Fragment.InF3 Equiv.Examples.P3d.s0_fidelity_phi2P := by decide +kernel
theorem scalarParams_s0_fidelity_phi2 : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.s0_fidelity_phi2P = true := by decide +kernel
theorem fileOk_s0_fidelity_phi2 : FileOk "phi2.ll" := by unfold FileOk; decide +kernel
theorem argcFileOk_s0_fidelity_phi2 : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.s0_fidelity_phi2M "phi2.ll" :=
  Equiv.Whole.GlueF3.argcFileOk_of_main0 (f := 0) (fn := Equiv.Examples.P3d.s0_fidelity_phi2M.funcs[0]) _
    (by decide +kernel) (by rfl) (by rfl)
theorem memFree_s0_fidelity_phi2 : memFreeD Equiv.Examples.P3d.s0_fidelity_phi2V = true := by decide +kernel
theorem runHyp_s0_fidelity_phi2 : GlueF3.RunHypF3 Equiv.Examples.P3d.s0_fidelity_phi2P := runHypF3_noMem' Equiv.Examples.P3d.lower_s0_fidelity_phi2 memFree_s0_fidelity_phi2
/-- **`equiv_F3` on `phi2.ll`**, every premise discharged. -/
theorem e1_s0_fidelity_phi2 (ι : PtrMap) : E1 ι Equiv.Examples.P3d.s0_fidelity_phi2P Equiv.Examples.P3d.s0_fidelity_phi2M "phi2.ll" :=
  equiv_F3 ι _ _ _ inF3_s0_fidelity_phi2 Equiv.Examples.P3d.corrP_s0_fidelity_phi2 fileOk_s0_fidelity_phi2 argcFileOk_s0_fidelity_phi2 scalarParams_s0_fidelity_phi2 runHyp_s0_fidelity_phi2

/-! ## `third_party/llvm2lean/corpus/stage0/fidelity/poison_br.ll` -/

theorem inF3_s0_fidelity_poison_br : Equiv.Fragment.InF3 Equiv.Examples.P3d.s0_fidelity_poison_brP := by decide +kernel
theorem scalarParams_s0_fidelity_poison_br : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.s0_fidelity_poison_brP = true := by decide +kernel
theorem fileOk_s0_fidelity_poison_br : FileOk "poison_br.ll" := by unfold FileOk; decide +kernel
theorem argcFileOk_s0_fidelity_poison_br : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.s0_fidelity_poison_brM "poison_br.ll" :=
  Equiv.Whole.GlueF3.argcFileOk_of_main0 (f := 0) (fn := Equiv.Examples.P3d.s0_fidelity_poison_brM.funcs[0]) _
    (by decide +kernel) (by rfl) (by rfl)
theorem memFree_s0_fidelity_poison_br : memFreeD Equiv.Examples.P3d.s0_fidelity_poison_brV = true := by decide +kernel
theorem runHyp_s0_fidelity_poison_br : GlueF3.RunHypF3 Equiv.Examples.P3d.s0_fidelity_poison_brP := runHypF3_noMem' Equiv.Examples.P3d.lower_s0_fidelity_poison_br memFree_s0_fidelity_poison_br
/-- **`equiv_F3` on `poison_br.ll`**, every premise discharged. -/
theorem e1_s0_fidelity_poison_br (ι : PtrMap) : E1 ι Equiv.Examples.P3d.s0_fidelity_poison_brP Equiv.Examples.P3d.s0_fidelity_poison_brM "poison_br.ll" :=
  equiv_F3 ι _ _ _ inF3_s0_fidelity_poison_br Equiv.Examples.P3d.corrP_s0_fidelity_poison_br fileOk_s0_fidelity_poison_br argcFileOk_s0_fidelity_poison_br scalarParams_s0_fidelity_poison_br runHyp_s0_fidelity_poison_br

/-! ## `third_party/llvm2lean/corpus/stage0/fidelity/poison_ret.ll` -/

theorem inF3_s0_fidelity_poison_ret : Equiv.Fragment.InF3 Equiv.Examples.P3d.s0_fidelity_poison_retP := by decide +kernel
theorem scalarParams_s0_fidelity_poison_ret : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.s0_fidelity_poison_retP = true := by decide +kernel
theorem fileOk_s0_fidelity_poison_ret : FileOk "poison_ret.ll" := by unfold FileOk; decide +kernel
theorem argcFileOk_s0_fidelity_poison_ret : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.s0_fidelity_poison_retM "poison_ret.ll" :=
  Equiv.Whole.GlueF3.argcFileOk_of_main0 (f := 0) (fn := Equiv.Examples.P3d.s0_fidelity_poison_retM.funcs[0]) _
    (by decide +kernel) (by rfl) (by rfl)
theorem memFree_s0_fidelity_poison_ret : memFreeD Equiv.Examples.P3d.s0_fidelity_poison_retV = true := by decide +kernel
theorem runHyp_s0_fidelity_poison_ret : GlueF3.RunHypF3 Equiv.Examples.P3d.s0_fidelity_poison_retP := runHypF3_noMem' Equiv.Examples.P3d.lower_s0_fidelity_poison_ret memFree_s0_fidelity_poison_ret
/-- **`equiv_F3` on `poison_ret.ll`**, every premise discharged. -/
theorem e1_s0_fidelity_poison_ret (ι : PtrMap) : E1 ι Equiv.Examples.P3d.s0_fidelity_poison_retP Equiv.Examples.P3d.s0_fidelity_poison_retM "poison_ret.ll" :=
  equiv_F3 ι _ _ _ inF3_s0_fidelity_poison_ret Equiv.Examples.P3d.corrP_s0_fidelity_poison_ret fileOk_s0_fidelity_poison_ret argcFileOk_s0_fidelity_poison_ret scalarParams_s0_fidelity_poison_ret runHyp_s0_fidelity_poison_ret

/-! ## `third_party/llvm2lean/corpus/stage0/fidelity/recurse.ll` -/

theorem inF3_s0_fidelity_recurse : Equiv.Fragment.InF3 Equiv.Examples.P3d.s0_fidelity_recurseP := by decide +kernel
theorem scalarParams_s0_fidelity_recurse : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.s0_fidelity_recurseP = true := by decide +kernel
theorem fileOk_s0_fidelity_recurse : FileOk "recurse.ll" := by unfold FileOk; decide +kernel
theorem argcFileOk_s0_fidelity_recurse : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.s0_fidelity_recurseM "recurse.ll" :=
  Equiv.Whole.GlueF3.argcFileOk_of_main0 (f := 1) (fn := Equiv.Examples.P3d.s0_fidelity_recurseM.funcs[1]) _
    (by decide +kernel) (by rfl) (by rfl)
theorem memFree_s0_fidelity_recurse : memFreeD Equiv.Examples.P3d.s0_fidelity_recurseV = true := by decide +kernel
theorem runHyp_s0_fidelity_recurse : GlueF3.RunHypF3 Equiv.Examples.P3d.s0_fidelity_recurseP := runHypF3_noMem' Equiv.Examples.P3d.lower_s0_fidelity_recurse memFree_s0_fidelity_recurse
/-- **`equiv_F3` on `recurse.ll`**, every premise discharged. -/
theorem e1_s0_fidelity_recurse (ι : PtrMap) : E1 ι Equiv.Examples.P3d.s0_fidelity_recurseP Equiv.Examples.P3d.s0_fidelity_recurseM "recurse.ll" :=
  equiv_F3 ι _ _ _ inF3_s0_fidelity_recurse Equiv.Examples.P3d.corrP_s0_fidelity_recurse fileOk_s0_fidelity_recurse argcFileOk_s0_fidelity_recurse scalarParams_s0_fidelity_recurse runHyp_s0_fidelity_recurse

/-! ## `third_party/llvm2lean/corpus/stage0/fidelity/ret.ll` -/

theorem inF3_s0_fidelity_ret : Equiv.Fragment.InF3 Equiv.Examples.P3d.s0_fidelity_retP := by decide +kernel
theorem scalarParams_s0_fidelity_ret : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.s0_fidelity_retP = true := by decide +kernel
theorem fileOk_s0_fidelity_ret : FileOk "ret.ll" := by unfold FileOk; decide +kernel
theorem argcFileOk_s0_fidelity_ret : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.s0_fidelity_retM "ret.ll" :=
  Equiv.Whole.GlueF3.argcFileOk_of_main0 (f := 0) (fn := Equiv.Examples.P3d.s0_fidelity_retM.funcs[0]) _
    (by decide +kernel) (by rfl) (by rfl)
theorem memFree_s0_fidelity_ret : memFreeD Equiv.Examples.P3d.s0_fidelity_retV = true := by decide +kernel
theorem runHyp_s0_fidelity_ret : GlueF3.RunHypF3 Equiv.Examples.P3d.s0_fidelity_retP := runHypF3_noMem' Equiv.Examples.P3d.lower_s0_fidelity_ret memFree_s0_fidelity_ret
/-- **`equiv_F3` on `ret.ll`**, every premise discharged. -/
theorem e1_s0_fidelity_ret (ι : PtrMap) : E1 ι Equiv.Examples.P3d.s0_fidelity_retP Equiv.Examples.P3d.s0_fidelity_retM "ret.ll" :=
  equiv_F3 ι _ _ _ inF3_s0_fidelity_ret Equiv.Examples.P3d.corrP_s0_fidelity_ret fileOk_s0_fidelity_ret argcFileOk_s0_fidelity_ret scalarParams_s0_fidelity_ret runHyp_s0_fidelity_ret

/-! ## `third_party/llvm2lean/corpus/stage0/fidelity/ret1.ll` -/

theorem inF3_s0_fidelity_ret1 : Equiv.Fragment.InF3 Equiv.Examples.P3d.s0_fidelity_ret1P := by decide +kernel
theorem scalarParams_s0_fidelity_ret1 : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.s0_fidelity_ret1P = true := by decide +kernel
theorem fileOk_s0_fidelity_ret1 : FileOk "ret1.ll" := by unfold FileOk; decide +kernel
theorem argcFileOk_s0_fidelity_ret1 : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.s0_fidelity_ret1M "ret1.ll" :=
  Equiv.Whole.GlueF3.argcFileOk_of_main0 (f := 0) (fn := Equiv.Examples.P3d.s0_fidelity_ret1M.funcs[0]) _
    (by decide +kernel) (by rfl) (by rfl)
theorem memFree_s0_fidelity_ret1 : memFreeD Equiv.Examples.P3d.s0_fidelity_ret1V = true := by decide +kernel
theorem runHyp_s0_fidelity_ret1 : GlueF3.RunHypF3 Equiv.Examples.P3d.s0_fidelity_ret1P := runHypF3_noMem' Equiv.Examples.P3d.lower_s0_fidelity_ret1 memFree_s0_fidelity_ret1
/-- **`equiv_F3` on `ret1.ll`**, every premise discharged. -/
theorem e1_s0_fidelity_ret1 (ι : PtrMap) : E1 ι Equiv.Examples.P3d.s0_fidelity_ret1P Equiv.Examples.P3d.s0_fidelity_ret1M "ret1.ll" :=
  equiv_F3 ι _ _ _ inF3_s0_fidelity_ret1 Equiv.Examples.P3d.corrP_s0_fidelity_ret1 fileOk_s0_fidelity_ret1 argcFileOk_s0_fidelity_ret1 scalarParams_s0_fidelity_ret1 runHyp_s0_fidelity_ret1

/-! ## `third_party/llvm2lean/corpus/stage0/fidelity/sdivmin.ll` -/

theorem inF3_s0_fidelity_sdivmin : Equiv.Fragment.InF3 Equiv.Examples.P3d.s0_fidelity_sdivminP := by decide +kernel
theorem scalarParams_s0_fidelity_sdivmin : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.s0_fidelity_sdivminP = true := by decide +kernel
theorem fileOk_s0_fidelity_sdivmin : FileOk "sdivmin.ll" := by unfold FileOk; decide +kernel
theorem argcFileOk_s0_fidelity_sdivmin : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.s0_fidelity_sdivminM "sdivmin.ll" :=
  Equiv.Whole.GlueF3.argcFileOk_of_main0 (f := 0) (fn := Equiv.Examples.P3d.s0_fidelity_sdivminM.funcs[0]) _
    (by decide +kernel) (by rfl) (by rfl)
theorem memFree_s0_fidelity_sdivmin : memFreeD Equiv.Examples.P3d.s0_fidelity_sdivminV = true := by decide +kernel
theorem runHyp_s0_fidelity_sdivmin : GlueF3.RunHypF3 Equiv.Examples.P3d.s0_fidelity_sdivminP := runHypF3_noMem' Equiv.Examples.P3d.lower_s0_fidelity_sdivmin memFree_s0_fidelity_sdivmin
/-- **`equiv_F3` on `sdivmin.ll`**, every premise discharged. -/
theorem e1_s0_fidelity_sdivmin (ι : PtrMap) : E1 ι Equiv.Examples.P3d.s0_fidelity_sdivminP Equiv.Examples.P3d.s0_fidelity_sdivminM "sdivmin.ll" :=
  equiv_F3 ι _ _ _ inF3_s0_fidelity_sdivmin Equiv.Examples.P3d.corrP_s0_fidelity_sdivmin fileOk_s0_fidelity_sdivmin argcFileOk_s0_fidelity_sdivmin scalarParams_s0_fidelity_sdivmin runHyp_s0_fidelity_sdivmin

/-! ## `third_party/llvm2lean/corpus/stage0/fidelity/selpoison.ll` -/

theorem inF3_s0_fidelity_selpoison : Equiv.Fragment.InF3 Equiv.Examples.P3d.s0_fidelity_selpoisonP := by decide +kernel
theorem scalarParams_s0_fidelity_selpoison : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.s0_fidelity_selpoisonP = true := by decide +kernel
theorem fileOk_s0_fidelity_selpoison : FileOk "selpoison.ll" := by unfold FileOk; decide +kernel
theorem argcFileOk_s0_fidelity_selpoison : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.s0_fidelity_selpoisonM "selpoison.ll" :=
  Equiv.Whole.GlueF3.argcFileOk_of_main0 (f := 0) (fn := Equiv.Examples.P3d.s0_fidelity_selpoisonM.funcs[0]) _
    (by decide +kernel) (by rfl) (by rfl)
theorem memFree_s0_fidelity_selpoison : memFreeD Equiv.Examples.P3d.s0_fidelity_selpoisonV = true := by decide +kernel
theorem runHyp_s0_fidelity_selpoison : GlueF3.RunHypF3 Equiv.Examples.P3d.s0_fidelity_selpoisonP := runHypF3_noMem' Equiv.Examples.P3d.lower_s0_fidelity_selpoison memFree_s0_fidelity_selpoison
/-- **`equiv_F3` on `selpoison.ll`**, every premise discharged. -/
theorem e1_s0_fidelity_selpoison (ι : PtrMap) : E1 ι Equiv.Examples.P3d.s0_fidelity_selpoisonP Equiv.Examples.P3d.s0_fidelity_selpoisonM "selpoison.ll" :=
  equiv_F3 ι _ _ _ inF3_s0_fidelity_selpoison Equiv.Examples.P3d.corrP_s0_fidelity_selpoison fileOk_s0_fidelity_selpoison argcFileOk_s0_fidelity_selpoison scalarParams_s0_fidelity_selpoison runHyp_s0_fidelity_selpoison

/-! ## `third_party/llvm2lean/corpus/stage0/fidelity/shiftover.ll` -/

theorem inF3_s0_fidelity_shiftover : Equiv.Fragment.InF3 Equiv.Examples.P3d.s0_fidelity_shiftoverP := by decide +kernel
theorem scalarParams_s0_fidelity_shiftover : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.s0_fidelity_shiftoverP = true := by decide +kernel
theorem fileOk_s0_fidelity_shiftover : FileOk "shiftover.ll" := by unfold FileOk; decide +kernel
theorem argcFileOk_s0_fidelity_shiftover : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.s0_fidelity_shiftoverM "shiftover.ll" :=
  Equiv.Whole.GlueF3.argcFileOk_of_main0 (f := 0) (fn := Equiv.Examples.P3d.s0_fidelity_shiftoverM.funcs[0]) _
    (by decide +kernel) (by rfl) (by rfl)
theorem memFree_s0_fidelity_shiftover : memFreeD Equiv.Examples.P3d.s0_fidelity_shiftoverV = true := by decide +kernel
theorem runHyp_s0_fidelity_shiftover : GlueF3.RunHypF3 Equiv.Examples.P3d.s0_fidelity_shiftoverP := runHypF3_noMem' Equiv.Examples.P3d.lower_s0_fidelity_shiftover memFree_s0_fidelity_shiftover
/-- **`equiv_F3` on `shiftover.ll`**, every premise discharged. -/
theorem e1_s0_fidelity_shiftover (ι : PtrMap) : E1 ι Equiv.Examples.P3d.s0_fidelity_shiftoverP Equiv.Examples.P3d.s0_fidelity_shiftoverM "shiftover.ll" :=
  equiv_F3 ι _ _ _ inF3_s0_fidelity_shiftover Equiv.Examples.P3d.corrP_s0_fidelity_shiftover fileOk_s0_fidelity_shiftover argcFileOk_s0_fidelity_shiftover scalarParams_s0_fidelity_shiftover runHyp_s0_fidelity_shiftover

/-! ## `third_party/llvm2lean/corpus/stage0/fidelity/udivpoison.ll` -/

theorem inF3_s0_fidelity_udivpoison : Equiv.Fragment.InF3 Equiv.Examples.P3d.s0_fidelity_udivpoisonP := by decide +kernel
theorem scalarParams_s0_fidelity_udivpoison : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.s0_fidelity_udivpoisonP = true := by decide +kernel
theorem fileOk_s0_fidelity_udivpoison : FileOk "udivpoison.ll" := by unfold FileOk; decide +kernel
theorem argcFileOk_s0_fidelity_udivpoison : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.s0_fidelity_udivpoisonM "udivpoison.ll" :=
  Equiv.Whole.GlueF3.argcFileOk_of_main0 (f := 0) (fn := Equiv.Examples.P3d.s0_fidelity_udivpoisonM.funcs[0]) _
    (by decide +kernel) (by rfl) (by rfl)
theorem memFree_s0_fidelity_udivpoison : memFreeD Equiv.Examples.P3d.s0_fidelity_udivpoisonV = true := by decide +kernel
theorem runHyp_s0_fidelity_udivpoison : GlueF3.RunHypF3 Equiv.Examples.P3d.s0_fidelity_udivpoisonP := runHypF3_noMem' Equiv.Examples.P3d.lower_s0_fidelity_udivpoison memFree_s0_fidelity_udivpoison
/-- **`equiv_F3` on `udivpoison.ll`**, every premise discharged. -/
theorem e1_s0_fidelity_udivpoison (ι : PtrMap) : E1 ι Equiv.Examples.P3d.s0_fidelity_udivpoisonP Equiv.Examples.P3d.s0_fidelity_udivpoisonM "udivpoison.ll" :=
  equiv_F3 ι _ _ _ inF3_s0_fidelity_udivpoison Equiv.Examples.P3d.corrP_s0_fidelity_udivpoison fileOk_s0_fidelity_udivpoison argcFileOk_s0_fidelity_udivpoison scalarParams_s0_fidelity_udivpoison runHyp_s0_fidelity_udivpoison

/-! ## `third_party/llvm2lean/corpus/stage0/fidelity/undef.ll` -/

theorem inF3_s0_fidelity_undef : Equiv.Fragment.InF3 Equiv.Examples.P3d.s0_fidelity_undefP := by decide +kernel
theorem scalarParams_s0_fidelity_undef : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.s0_fidelity_undefP = true := by decide +kernel
theorem fileOk_s0_fidelity_undef : FileOk "undef.ll" := by unfold FileOk; decide +kernel
theorem argcFileOk_s0_fidelity_undef : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.s0_fidelity_undefM "undef.ll" :=
  Equiv.Whole.GlueF3.argcFileOk_of_main0 (f := 0) (fn := Equiv.Examples.P3d.s0_fidelity_undefM.funcs[0]) _
    (by decide +kernel) (by rfl) (by rfl)
theorem memFree_s0_fidelity_undef : memFreeD Equiv.Examples.P3d.s0_fidelity_undefV = true := by decide +kernel
theorem runHyp_s0_fidelity_undef : GlueF3.RunHypF3 Equiv.Examples.P3d.s0_fidelity_undefP := runHypF3_noMem' Equiv.Examples.P3d.lower_s0_fidelity_undef memFree_s0_fidelity_undef
/-- **`equiv_F3` on `undef.ll`**, every premise discharged. -/
theorem e1_s0_fidelity_undef (ι : PtrMap) : E1 ι Equiv.Examples.P3d.s0_fidelity_undefP Equiv.Examples.P3d.s0_fidelity_undefM "undef.ll" :=
  equiv_F3 ι _ _ _ inF3_s0_fidelity_undef Equiv.Examples.P3d.corrP_s0_fidelity_undef fileOk_s0_fidelity_undef argcFileOk_s0_fidelity_undef scalarParams_s0_fidelity_undef runHyp_s0_fidelity_undef

/-! ## `third_party/llvm2lean/corpus/stage0/fidelity/unreach.ll` -/

theorem inF3_s0_fidelity_unreach : Equiv.Fragment.InF3 Equiv.Examples.P3d.s0_fidelity_unreachP := by decide +kernel
theorem scalarParams_s0_fidelity_unreach : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.s0_fidelity_unreachP = true := by decide +kernel
theorem fileOk_s0_fidelity_unreach : FileOk "unreach.ll" := by unfold FileOk; decide +kernel
theorem argcFileOk_s0_fidelity_unreach : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.s0_fidelity_unreachM "unreach.ll" :=
  Equiv.Whole.GlueF3.argcFileOk_of_main0 (f := 0) (fn := Equiv.Examples.P3d.s0_fidelity_unreachM.funcs[0]) _
    (by decide +kernel) (by rfl) (by rfl)
theorem memFree_s0_fidelity_unreach : memFreeD Equiv.Examples.P3d.s0_fidelity_unreachV = true := by decide +kernel
theorem runHyp_s0_fidelity_unreach : GlueF3.RunHypF3 Equiv.Examples.P3d.s0_fidelity_unreachP := runHypF3_noMem' Equiv.Examples.P3d.lower_s0_fidelity_unreach memFree_s0_fidelity_unreach
/-- **`equiv_F3` on `unreach.ll`**, every premise discharged. -/
theorem e1_s0_fidelity_unreach (ι : PtrMap) : E1 ι Equiv.Examples.P3d.s0_fidelity_unreachP Equiv.Examples.P3d.s0_fidelity_unreachM "unreach.ll" :=
  equiv_F3 ι _ _ _ inF3_s0_fidelity_unreach Equiv.Examples.P3d.corrP_s0_fidelity_unreach fileOk_s0_fidelity_unreach argcFileOk_s0_fidelity_unreach scalarParams_s0_fidelity_unreach runHyp_s0_fidelity_unreach

/-! ## `third_party/llvm2lean/corpus/stage1/expanded/main.ll` -/

theorem inF3_s1_expanded_main : Equiv.Fragment.InF3 Equiv.Examples.P3d.s1_expanded_mainP := by decide +kernel
theorem scalarParams_s1_expanded_main : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.s1_expanded_mainP = true := by decide +kernel
theorem fileOk_s1_expanded_main : FileOk "todo" := by unfold FileOk; decide +kernel
theorem argcFileOk_s1_expanded_main : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.s1_expanded_mainM "todo" :=
  Equiv.Whole.GlueF3.argcFileOk_todo _
theorem memFree_s1_expanded_main : memFreeD Equiv.Examples.P3d.s1_expanded_mainV = true := by decide +kernel
theorem runHyp_s1_expanded_main : GlueF3.RunHypF3 Equiv.Examples.P3d.s1_expanded_mainP := runHypF3_noMem' Equiv.Examples.P3d.lower_s1_expanded_main memFree_s1_expanded_main
/-- **`equiv_F3` on `main.ll`**, every premise discharged. -/
theorem e1_s1_expanded_main (ι : PtrMap) : E1 ι Equiv.Examples.P3d.s1_expanded_mainP Equiv.Examples.P3d.s1_expanded_mainM "todo" :=
  equiv_F3 ι _ _ _ inF3_s1_expanded_main Equiv.Examples.P3d.corrP_s1_expanded_main fileOk_s1_expanded_main argcFileOk_s1_expanded_main scalarParams_s1_expanded_main runHyp_s1_expanded_main

/-! ## `third_party/llvm2lean/corpus/stage1/expanded/main2.ll` -/

theorem inF3_s1_expanded_main2 : Equiv.Fragment.InF3 Equiv.Examples.P3d.s1_expanded_main2P := by decide +kernel
theorem scalarParams_s1_expanded_main2 : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.s1_expanded_main2P = true := by decide +kernel
theorem fileOk_s1_expanded_main2 : FileOk "main2.ll" := by unfold FileOk; decide +kernel
theorem argcFileOk_s1_expanded_main2 : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.s1_expanded_main2M "main2.ll" :=
  Equiv.Whole.GlueF3.argcFileOk_of_main0 (f := 0) (fn := Equiv.Examples.P3d.s1_expanded_main2M.funcs[0]) _
    (by decide +kernel) (by rfl) (by rfl)
theorem memFree_s1_expanded_main2 : memFreeD Equiv.Examples.P3d.s1_expanded_main2V = true := by decide +kernel
theorem runHyp_s1_expanded_main2 : GlueF3.RunHypF3 Equiv.Examples.P3d.s1_expanded_main2P := runHypF3_noMem' Equiv.Examples.P3d.lower_s1_expanded_main2 memFree_s1_expanded_main2
/-- **`equiv_F3` on `main2.ll`**, every premise discharged. -/
theorem e1_s1_expanded_main2 (ι : PtrMap) : E1 ι Equiv.Examples.P3d.s1_expanded_main2P Equiv.Examples.P3d.s1_expanded_main2M "main2.ll" :=
  equiv_F3 ι _ _ _ inF3_s1_expanded_main2 Equiv.Examples.P3d.corrP_s1_expanded_main2 fileOk_s1_expanded_main2 argcFileOk_s1_expanded_main2 scalarParams_s1_expanded_main2 runHyp_s1_expanded_main2

/-! ## `third_party/llvm2lean/corpus/stage1/expanded/poison.ll` -/

theorem inF3_s1_expanded_poison : Equiv.Fragment.InF3 Equiv.Examples.P3d.s1_expanded_poisonP := by decide +kernel
theorem scalarParams_s1_expanded_poison : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.s1_expanded_poisonP = true := by decide +kernel
theorem fileOk_s1_expanded_poison : FileOk "todo" := by unfold FileOk; decide +kernel
theorem argcFileOk_s1_expanded_poison : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.s1_expanded_poisonM "todo" :=
  Equiv.Whole.GlueF3.argcFileOk_todo _
theorem memFree_s1_expanded_poison : memFreeD Equiv.Examples.P3d.s1_expanded_poisonV = true := by decide +kernel
theorem runHyp_s1_expanded_poison : GlueF3.RunHypF3 Equiv.Examples.P3d.s1_expanded_poisonP := runHypF3_noMem' Equiv.Examples.P3d.lower_s1_expanded_poison memFree_s1_expanded_poison
/-- **`equiv_F3` on `poison.ll`**, every premise discharged. -/
theorem e1_s1_expanded_poison (ι : PtrMap) : E1 ι Equiv.Examples.P3d.s1_expanded_poisonP Equiv.Examples.P3d.s1_expanded_poisonM "todo" :=
  equiv_F3 ι _ _ _ inF3_s1_expanded_poison Equiv.Examples.P3d.corrP_s1_expanded_poison fileOk_s1_expanded_poison argcFileOk_s1_expanded_poison scalarParams_s1_expanded_poison runHyp_s1_expanded_poison

/-! ## `third_party/llvm2lean/corpus/stage1/upstream/main.ll` -/

theorem inF3_s1_upstream_main : Equiv.Fragment.InF3 Equiv.Examples.P3d.s1_upstream_mainP := by decide +kernel
theorem scalarParams_s1_upstream_main : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.s1_upstream_mainP = true := by decide +kernel
theorem fileOk_s1_upstream_main : FileOk "todo" := by unfold FileOk; decide +kernel
theorem argcFileOk_s1_upstream_main : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.s1_upstream_mainM "todo" :=
  Equiv.Whole.GlueF3.argcFileOk_todo _
theorem memFree_s1_upstream_main : memFreeD Equiv.Examples.P3d.s1_upstream_mainV = true := by decide +kernel
theorem runHyp_s1_upstream_main : GlueF3.RunHypF3 Equiv.Examples.P3d.s1_upstream_mainP := runHypF3_noMem' Equiv.Examples.P3d.lower_s1_upstream_main memFree_s1_upstream_main
/-- **`equiv_F3` on `main.ll`**, every premise discharged. -/
theorem e1_s1_upstream_main (ι : PtrMap) : E1 ι Equiv.Examples.P3d.s1_upstream_mainP Equiv.Examples.P3d.s1_upstream_mainM "todo" :=
  equiv_F3 ι _ _ _ inF3_s1_upstream_main Equiv.Examples.P3d.corrP_s1_upstream_main fileOk_s1_upstream_main argcFileOk_s1_upstream_main scalarParams_s1_upstream_main runHyp_s1_upstream_main

/-! ## `third_party/llvm2lean/corpus/stage1/upstream/main2.ll` -/

theorem inF3_s1_upstream_main2 : Equiv.Fragment.InF3 Equiv.Examples.P3d.s1_upstream_main2P := by decide +kernel
theorem scalarParams_s1_upstream_main2 : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.s1_upstream_main2P = true := by decide +kernel
theorem fileOk_s1_upstream_main2 : FileOk "main2.ll" := by unfold FileOk; decide +kernel
theorem argcFileOk_s1_upstream_main2 : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.s1_upstream_main2M "main2.ll" :=
  Equiv.Whole.GlueF3.argcFileOk_of_main0 (f := 0) (fn := Equiv.Examples.P3d.s1_upstream_main2M.funcs[0]) _
    (by decide +kernel) (by rfl) (by rfl)
theorem memFree_s1_upstream_main2 : memFreeD Equiv.Examples.P3d.s1_upstream_main2V = true := by decide +kernel
theorem runHyp_s1_upstream_main2 : GlueF3.RunHypF3 Equiv.Examples.P3d.s1_upstream_main2P := runHypF3_noMem' Equiv.Examples.P3d.lower_s1_upstream_main2 memFree_s1_upstream_main2
/-- **`equiv_F3` on `main2.ll`**, every premise discharged. -/
theorem e1_s1_upstream_main2 (ι : PtrMap) : E1 ι Equiv.Examples.P3d.s1_upstream_main2P Equiv.Examples.P3d.s1_upstream_main2M "main2.ll" :=
  equiv_F3 ι _ _ _ inF3_s1_upstream_main2 Equiv.Examples.P3d.corrP_s1_upstream_main2 fileOk_s1_upstream_main2 argcFileOk_s1_upstream_main2 scalarParams_s1_upstream_main2 runHyp_s1_upstream_main2

/-! ## `third_party/llvm2lean/corpus/stage1/upstream/poison.ll` -/

theorem inF3_s1_upstream_poison : Equiv.Fragment.InF3 Equiv.Examples.P3d.s1_upstream_poisonP := by decide +kernel
theorem scalarParams_s1_upstream_poison : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.s1_upstream_poisonP = true := by decide +kernel
theorem fileOk_s1_upstream_poison : FileOk "todo" := by unfold FileOk; decide +kernel
theorem argcFileOk_s1_upstream_poison : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.s1_upstream_poisonM "todo" :=
  Equiv.Whole.GlueF3.argcFileOk_todo _
theorem memFree_s1_upstream_poison : memFreeD Equiv.Examples.P3d.s1_upstream_poisonV = true := by decide +kernel
theorem runHyp_s1_upstream_poison : GlueF3.RunHypF3 Equiv.Examples.P3d.s1_upstream_poisonP := runHypF3_noMem' Equiv.Examples.P3d.lower_s1_upstream_poison memFree_s1_upstream_poison
/-- **`equiv_F3` on `poison.ll`**, every premise discharged. -/
theorem e1_s1_upstream_poison (ι : PtrMap) : E1 ι Equiv.Examples.P3d.s1_upstream_poisonP Equiv.Examples.P3d.s1_upstream_poisonM "todo" :=
  equiv_F3 ι _ _ _ inF3_s1_upstream_poison Equiv.Examples.P3d.corrP_s1_upstream_poison fileOk_s1_upstream_poison argcFileOk_s1_upstream_poison scalarParams_s1_upstream_poison runHyp_s1_upstream_poison

/-! ## `third_party/vellvm/tests/ll/add_twice_i8.ll` -/

theorem inF3_v_ll_add_twice_i8 : Equiv.Fragment.InF3 Equiv.Examples.P3d.v_ll_add_twice_i8P := by decide +kernel
theorem scalarParams_v_ll_add_twice_i8 : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.v_ll_add_twice_i8P = true := by decide +kernel
theorem fileOk_v_ll_add_twice_i8 : FileOk "todo" := by unfold FileOk; decide +kernel
theorem argcFileOk_v_ll_add_twice_i8 : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.v_ll_add_twice_i8M "todo" :=
  Equiv.Whole.GlueF3.argcFileOk_todo _
theorem memFree_v_ll_add_twice_i8 : memFreeD Equiv.Examples.P3d.v_ll_add_twice_i8V = true := by decide +kernel
theorem runHyp_v_ll_add_twice_i8 : GlueF3.RunHypF3 Equiv.Examples.P3d.v_ll_add_twice_i8P := runHypF3_noMem' Equiv.Examples.P3d.lower_v_ll_add_twice_i8 memFree_v_ll_add_twice_i8
/-- **`equiv_F3` on `add_twice_i8.ll`**, every premise discharged. -/
theorem e1_v_ll_add_twice_i8 (ι : PtrMap) : E1 ι Equiv.Examples.P3d.v_ll_add_twice_i8P Equiv.Examples.P3d.v_ll_add_twice_i8M "todo" :=
  equiv_F3 ι _ _ _ inF3_v_ll_add_twice_i8 Equiv.Examples.P3d.corrP_v_ll_add_twice_i8 fileOk_v_ll_add_twice_i8 argcFileOk_v_ll_add_twice_i8 scalarParams_v_ll_add_twice_i8 runHyp_v_ll_add_twice_i8

/-! ## `third_party/vellvm/tests/ll/add_twice_named.ll` -/

theorem inF3_v_ll_add_twice_named : Equiv.Fragment.InF3 Equiv.Examples.P3d.v_ll_add_twice_namedP := by decide +kernel
theorem scalarParams_v_ll_add_twice_named : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.v_ll_add_twice_namedP = true := by decide +kernel
theorem fileOk_v_ll_add_twice_named : FileOk "todo" := by unfold FileOk; decide +kernel
theorem argcFileOk_v_ll_add_twice_named : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.v_ll_add_twice_namedM "todo" :=
  Equiv.Whole.GlueF3.argcFileOk_todo _
theorem memFree_v_ll_add_twice_named : memFreeD Equiv.Examples.P3d.v_ll_add_twice_namedV = true := by decide +kernel
theorem runHyp_v_ll_add_twice_named : GlueF3.RunHypF3 Equiv.Examples.P3d.v_ll_add_twice_namedP := runHypF3_noMem' Equiv.Examples.P3d.lower_v_ll_add_twice_named memFree_v_ll_add_twice_named
/-- **`equiv_F3` on `add_twice_named.ll`**, every premise discharged. -/
theorem e1_v_ll_add_twice_named (ι : PtrMap) : E1 ι Equiv.Examples.P3d.v_ll_add_twice_namedP Equiv.Examples.P3d.v_ll_add_twice_namedM "todo" :=
  equiv_F3 ι _ _ _ inF3_v_ll_add_twice_named Equiv.Examples.P3d.corrP_v_ll_add_twice_named fileOk_v_ll_add_twice_named argcFileOk_v_ll_add_twice_named scalarParams_v_ll_add_twice_named runHyp_v_ll_add_twice_named

/-! ## `third_party/vellvm/tests/ll/generated1.ll` -/

theorem inF3_v_ll_generated1 : Equiv.Fragment.InF3 Equiv.Examples.P3d.v_ll_generated1P := by decide +kernel
theorem scalarParams_v_ll_generated1 : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.v_ll_generated1P = true := by decide +kernel
theorem fileOk_v_ll_generated1 : FileOk "todo" := by unfold FileOk; decide +kernel
theorem argcFileOk_v_ll_generated1 : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.v_ll_generated1M "todo" :=
  Equiv.Whole.GlueF3.argcFileOk_todo _
theorem memFree_v_ll_generated1 : memFreeD Equiv.Examples.P3d.v_ll_generated1V = true := by decide +kernel
theorem runHyp_v_ll_generated1 : GlueF3.RunHypF3 Equiv.Examples.P3d.v_ll_generated1P := runHypF3_noMem' Equiv.Examples.P3d.lower_v_ll_generated1 memFree_v_ll_generated1
/-- **`equiv_F3` on `generated1.ll`**, every premise discharged. -/
theorem e1_v_ll_generated1 (ι : PtrMap) : E1 ι Equiv.Examples.P3d.v_ll_generated1P Equiv.Examples.P3d.v_ll_generated1M "todo" :=
  equiv_F3 ι _ _ _ inF3_v_ll_generated1 Equiv.Examples.P3d.corrP_v_ll_generated1 fileOk_v_ll_generated1 argcFileOk_v_ll_generated1 scalarParams_v_ll_generated1 runHyp_v_ll_generated1

/-! ## `third_party/vellvm/tests/llvm-arith/i32/add_nsw.ll` -/

theorem inF3_v_llvm_arith_i32_add_nsw : Equiv.Fragment.InF3 Equiv.Examples.P3d.v_llvm_arith_i32_add_nswP := by decide +kernel
theorem scalarParams_v_llvm_arith_i32_add_nsw : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.v_llvm_arith_i32_add_nswP = true := by decide +kernel
theorem fileOk_v_llvm_arith_i32_add_nsw : FileOk "todo" := by unfold FileOk; decide +kernel
theorem argcFileOk_v_llvm_arith_i32_add_nsw : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.v_llvm_arith_i32_add_nswM "todo" :=
  Equiv.Whole.GlueF3.argcFileOk_todo _
theorem memFree_v_llvm_arith_i32_add_nsw : memFreeD Equiv.Examples.P3d.v_llvm_arith_i32_add_nswV = true := by decide +kernel
theorem runHyp_v_llvm_arith_i32_add_nsw : GlueF3.RunHypF3 Equiv.Examples.P3d.v_llvm_arith_i32_add_nswP := runHypF3_noMem' Equiv.Examples.P3d.lower_v_llvm_arith_i32_add_nsw memFree_v_llvm_arith_i32_add_nsw
/-- **`equiv_F3` on `add_nsw.ll`**, every premise discharged. -/
theorem e1_v_llvm_arith_i32_add_nsw (ι : PtrMap) : E1 ι Equiv.Examples.P3d.v_llvm_arith_i32_add_nswP Equiv.Examples.P3d.v_llvm_arith_i32_add_nswM "todo" :=
  equiv_F3 ι _ _ _ inF3_v_llvm_arith_i32_add_nsw Equiv.Examples.P3d.corrP_v_llvm_arith_i32_add_nsw fileOk_v_llvm_arith_i32_add_nsw argcFileOk_v_llvm_arith_i32_add_nsw scalarParams_v_llvm_arith_i32_add_nsw runHyp_v_llvm_arith_i32_add_nsw

/-! ## `third_party/vellvm/tests/llvm-arith/i32/add_nuw.ll` -/

theorem inF3_v_llvm_arith_i32_add_nuw : Equiv.Fragment.InF3 Equiv.Examples.P3d.v_llvm_arith_i32_add_nuwP := by decide +kernel
theorem scalarParams_v_llvm_arith_i32_add_nuw : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.v_llvm_arith_i32_add_nuwP = true := by decide +kernel
theorem fileOk_v_llvm_arith_i32_add_nuw : FileOk "todo" := by unfold FileOk; decide +kernel
theorem argcFileOk_v_llvm_arith_i32_add_nuw : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.v_llvm_arith_i32_add_nuwM "todo" :=
  Equiv.Whole.GlueF3.argcFileOk_todo _
theorem memFree_v_llvm_arith_i32_add_nuw : memFreeD Equiv.Examples.P3d.v_llvm_arith_i32_add_nuwV = true := by decide +kernel
theorem runHyp_v_llvm_arith_i32_add_nuw : GlueF3.RunHypF3 Equiv.Examples.P3d.v_llvm_arith_i32_add_nuwP := runHypF3_noMem' Equiv.Examples.P3d.lower_v_llvm_arith_i32_add_nuw memFree_v_llvm_arith_i32_add_nuw
/-- **`equiv_F3` on `add_nuw.ll`**, every premise discharged. -/
theorem e1_v_llvm_arith_i32_add_nuw (ι : PtrMap) : E1 ι Equiv.Examples.P3d.v_llvm_arith_i32_add_nuwP Equiv.Examples.P3d.v_llvm_arith_i32_add_nuwM "todo" :=
  equiv_F3 ι _ _ _ inF3_v_llvm_arith_i32_add_nuw Equiv.Examples.P3d.corrP_v_llvm_arith_i32_add_nuw fileOk_v_llvm_arith_i32_add_nuw argcFileOk_v_llvm_arith_i32_add_nuw scalarParams_v_llvm_arith_i32_add_nuw runHyp_v_llvm_arith_i32_add_nuw

/-! ## `third_party/vellvm/tests/llvm-arith/i32/add_twice.ll` -/

theorem inF3_v_llvm_arith_i32_add_twice : Equiv.Fragment.InF3 Equiv.Examples.P3d.v_llvm_arith_i32_add_twiceP := by decide +kernel
theorem scalarParams_v_llvm_arith_i32_add_twice : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.v_llvm_arith_i32_add_twiceP = true := by decide +kernel
theorem fileOk_v_llvm_arith_i32_add_twice : FileOk "todo" := by unfold FileOk; decide +kernel
theorem argcFileOk_v_llvm_arith_i32_add_twice : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.v_llvm_arith_i32_add_twiceM "todo" :=
  Equiv.Whole.GlueF3.argcFileOk_todo _
theorem memFree_v_llvm_arith_i32_add_twice : memFreeD Equiv.Examples.P3d.v_llvm_arith_i32_add_twiceV = true := by decide +kernel
theorem runHyp_v_llvm_arith_i32_add_twice : GlueF3.RunHypF3 Equiv.Examples.P3d.v_llvm_arith_i32_add_twiceP := runHypF3_noMem' Equiv.Examples.P3d.lower_v_llvm_arith_i32_add_twice memFree_v_llvm_arith_i32_add_twice
/-- **`equiv_F3` on `add_twice.ll`**, every premise discharged. -/
theorem e1_v_llvm_arith_i32_add_twice (ι : PtrMap) : E1 ι Equiv.Examples.P3d.v_llvm_arith_i32_add_twiceP Equiv.Examples.P3d.v_llvm_arith_i32_add_twiceM "todo" :=
  equiv_F3 ι _ _ _ inF3_v_llvm_arith_i32_add_twice Equiv.Examples.P3d.corrP_v_llvm_arith_i32_add_twice fileOk_v_llvm_arith_i32_add_twice argcFileOk_v_llvm_arith_i32_add_twice scalarParams_v_llvm_arith_i32_add_twice runHyp_v_llvm_arith_i32_add_twice

/-! ## `third_party/vellvm/tests/llvm-arith/i32/add_twice_named.ll` -/

theorem inF3_v_llvm_arith_i32_add_twice_named : Equiv.Fragment.InF3 Equiv.Examples.P3d.v_llvm_arith_i32_add_twice_namedP := by decide +kernel
theorem scalarParams_v_llvm_arith_i32_add_twice_named : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.v_llvm_arith_i32_add_twice_namedP = true := by decide +kernel
theorem fileOk_v_llvm_arith_i32_add_twice_named : FileOk "todo" := by unfold FileOk; decide +kernel
theorem argcFileOk_v_llvm_arith_i32_add_twice_named : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.v_llvm_arith_i32_add_twice_namedM "todo" :=
  Equiv.Whole.GlueF3.argcFileOk_todo _
theorem memFree_v_llvm_arith_i32_add_twice_named : memFreeD Equiv.Examples.P3d.v_llvm_arith_i32_add_twice_namedV = true := by decide +kernel
theorem runHyp_v_llvm_arith_i32_add_twice_named : GlueF3.RunHypF3 Equiv.Examples.P3d.v_llvm_arith_i32_add_twice_namedP := runHypF3_noMem' Equiv.Examples.P3d.lower_v_llvm_arith_i32_add_twice_named memFree_v_llvm_arith_i32_add_twice_named
/-- **`equiv_F3` on `add_twice_named.ll`**, every premise discharged. -/
theorem e1_v_llvm_arith_i32_add_twice_named (ι : PtrMap) : E1 ι Equiv.Examples.P3d.v_llvm_arith_i32_add_twice_namedP Equiv.Examples.P3d.v_llvm_arith_i32_add_twice_namedM "todo" :=
  equiv_F3 ι _ _ _ inF3_v_llvm_arith_i32_add_twice_named Equiv.Examples.P3d.corrP_v_llvm_arith_i32_add_twice_named fileOk_v_llvm_arith_i32_add_twice_named argcFileOk_v_llvm_arith_i32_add_twice_named scalarParams_v_llvm_arith_i32_add_twice_named runHyp_v_llvm_arith_i32_add_twice_named

/-! ## `third_party/vellvm/tests/llvm-arith/i32/and.ll` -/

theorem inF3_v_llvm_arith_i32_and : Equiv.Fragment.InF3 Equiv.Examples.P3d.v_llvm_arith_i32_andP := by decide +kernel
theorem scalarParams_v_llvm_arith_i32_and : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.v_llvm_arith_i32_andP = true := by decide +kernel
theorem fileOk_v_llvm_arith_i32_and : FileOk "todo" := by unfold FileOk; decide +kernel
theorem argcFileOk_v_llvm_arith_i32_and : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.v_llvm_arith_i32_andM "todo" :=
  Equiv.Whole.GlueF3.argcFileOk_todo _
theorem memFree_v_llvm_arith_i32_and : memFreeD Equiv.Examples.P3d.v_llvm_arith_i32_andV = true := by decide +kernel
theorem runHyp_v_llvm_arith_i32_and : GlueF3.RunHypF3 Equiv.Examples.P3d.v_llvm_arith_i32_andP := runHypF3_noMem' Equiv.Examples.P3d.lower_v_llvm_arith_i32_and memFree_v_llvm_arith_i32_and
/-- **`equiv_F3` on `and.ll`**, every premise discharged. -/
theorem e1_v_llvm_arith_i32_and (ι : PtrMap) : E1 ι Equiv.Examples.P3d.v_llvm_arith_i32_andP Equiv.Examples.P3d.v_llvm_arith_i32_andM "todo" :=
  equiv_F3 ι _ _ _ inF3_v_llvm_arith_i32_and Equiv.Examples.P3d.corrP_v_llvm_arith_i32_and fileOk_v_llvm_arith_i32_and argcFileOk_v_llvm_arith_i32_and scalarParams_v_llvm_arith_i32_and runHyp_v_llvm_arith_i32_and

/-! ## `third_party/vellvm/tests/llvm-arith/i32/arith_combo.ll` -/

theorem inF3_v_llvm_arith_i32_arith_combo : Equiv.Fragment.InF3 Equiv.Examples.P3d.v_llvm_arith_i32_arith_comboP := by decide +kernel
theorem scalarParams_v_llvm_arith_i32_arith_combo : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.v_llvm_arith_i32_arith_comboP = true := by decide +kernel
theorem fileOk_v_llvm_arith_i32_arith_combo : FileOk "todo" := by unfold FileOk; decide +kernel
theorem argcFileOk_v_llvm_arith_i32_arith_combo : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.v_llvm_arith_i32_arith_comboM "todo" :=
  Equiv.Whole.GlueF3.argcFileOk_todo _
theorem memFree_v_llvm_arith_i32_arith_combo : memFreeD Equiv.Examples.P3d.v_llvm_arith_i32_arith_comboV = true := by decide +kernel
theorem runHyp_v_llvm_arith_i32_arith_combo : GlueF3.RunHypF3 Equiv.Examples.P3d.v_llvm_arith_i32_arith_comboP := runHypF3_noMem' Equiv.Examples.P3d.lower_v_llvm_arith_i32_arith_combo memFree_v_llvm_arith_i32_arith_combo
/-- **`equiv_F3` on `arith_combo.ll`**, every premise discharged. -/
theorem e1_v_llvm_arith_i32_arith_combo (ι : PtrMap) : E1 ι Equiv.Examples.P3d.v_llvm_arith_i32_arith_comboP Equiv.Examples.P3d.v_llvm_arith_i32_arith_comboM "todo" :=
  equiv_F3 ι _ _ _ inF3_v_llvm_arith_i32_arith_combo Equiv.Examples.P3d.corrP_v_llvm_arith_i32_arith_combo fileOk_v_llvm_arith_i32_arith_combo argcFileOk_v_llvm_arith_i32_arith_combo scalarParams_v_llvm_arith_i32_arith_combo runHyp_v_llvm_arith_i32_arith_combo

/-! ## `third_party/vellvm/tests/llvm-arith/i32/ashr.ll` -/

theorem inF3_v_llvm_arith_i32_ashr : Equiv.Fragment.InF3 Equiv.Examples.P3d.v_llvm_arith_i32_ashrP := by decide +kernel
theorem scalarParams_v_llvm_arith_i32_ashr : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.v_llvm_arith_i32_ashrP = true := by decide +kernel
theorem fileOk_v_llvm_arith_i32_ashr : FileOk "todo" := by unfold FileOk; decide +kernel
theorem argcFileOk_v_llvm_arith_i32_ashr : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.v_llvm_arith_i32_ashrM "todo" :=
  Equiv.Whole.GlueF3.argcFileOk_todo _
theorem memFree_v_llvm_arith_i32_ashr : memFreeD Equiv.Examples.P3d.v_llvm_arith_i32_ashrV = true := by decide +kernel
theorem runHyp_v_llvm_arith_i32_ashr : GlueF3.RunHypF3 Equiv.Examples.P3d.v_llvm_arith_i32_ashrP := runHypF3_noMem' Equiv.Examples.P3d.lower_v_llvm_arith_i32_ashr memFree_v_llvm_arith_i32_ashr
/-- **`equiv_F3` on `ashr.ll`**, every premise discharged. -/
theorem e1_v_llvm_arith_i32_ashr (ι : PtrMap) : E1 ι Equiv.Examples.P3d.v_llvm_arith_i32_ashrP Equiv.Examples.P3d.v_llvm_arith_i32_ashrM "todo" :=
  equiv_F3 ι _ _ _ inF3_v_llvm_arith_i32_ashr Equiv.Examples.P3d.corrP_v_llvm_arith_i32_ashr fileOk_v_llvm_arith_i32_ashr argcFileOk_v_llvm_arith_i32_ashr scalarParams_v_llvm_arith_i32_ashr runHyp_v_llvm_arith_i32_ashr

/-! ## `third_party/vellvm/tests/llvm-arith/i32/ashr_ex.ll` -/

theorem inF3_v_llvm_arith_i32_ashr_ex : Equiv.Fragment.InF3 Equiv.Examples.P3d.v_llvm_arith_i32_ashr_exP := by decide +kernel
theorem scalarParams_v_llvm_arith_i32_ashr_ex : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.v_llvm_arith_i32_ashr_exP = true := by decide +kernel
theorem fileOk_v_llvm_arith_i32_ashr_ex : FileOk "todo" := by unfold FileOk; decide +kernel
theorem argcFileOk_v_llvm_arith_i32_ashr_ex : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.v_llvm_arith_i32_ashr_exM "todo" :=
  Equiv.Whole.GlueF3.argcFileOk_todo _
theorem memFree_v_llvm_arith_i32_ashr_ex : memFreeD Equiv.Examples.P3d.v_llvm_arith_i32_ashr_exV = true := by decide +kernel
theorem runHyp_v_llvm_arith_i32_ashr_ex : GlueF3.RunHypF3 Equiv.Examples.P3d.v_llvm_arith_i32_ashr_exP := runHypF3_noMem' Equiv.Examples.P3d.lower_v_llvm_arith_i32_ashr_ex memFree_v_llvm_arith_i32_ashr_ex
/-- **`equiv_F3` on `ashr_ex.ll`**, every premise discharged. -/
theorem e1_v_llvm_arith_i32_ashr_ex (ι : PtrMap) : E1 ι Equiv.Examples.P3d.v_llvm_arith_i32_ashr_exP Equiv.Examples.P3d.v_llvm_arith_i32_ashr_exM "todo" :=
  equiv_F3 ι _ _ _ inF3_v_llvm_arith_i32_ashr_ex Equiv.Examples.P3d.corrP_v_llvm_arith_i32_ashr_ex fileOk_v_llvm_arith_i32_ashr_ex argcFileOk_v_llvm_arith_i32_ashr_ex scalarParams_v_llvm_arith_i32_ashr_ex runHyp_v_llvm_arith_i32_ashr_ex

/-! ## `third_party/vellvm/tests/llvm-arith/i32/ashr_und.ll` -/

theorem inF3_v_llvm_arith_i32_ashr_und : Equiv.Fragment.InF3 Equiv.Examples.P3d.v_llvm_arith_i32_ashr_undP := by decide +kernel
theorem scalarParams_v_llvm_arith_i32_ashr_und : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.v_llvm_arith_i32_ashr_undP = true := by decide +kernel
theorem fileOk_v_llvm_arith_i32_ashr_und : FileOk "todo" := by unfold FileOk; decide +kernel
theorem argcFileOk_v_llvm_arith_i32_ashr_und : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.v_llvm_arith_i32_ashr_undM "todo" :=
  Equiv.Whole.GlueF3.argcFileOk_todo _
theorem memFree_v_llvm_arith_i32_ashr_und : memFreeD Equiv.Examples.P3d.v_llvm_arith_i32_ashr_undV = true := by decide +kernel
theorem runHyp_v_llvm_arith_i32_ashr_und : GlueF3.RunHypF3 Equiv.Examples.P3d.v_llvm_arith_i32_ashr_undP := runHypF3_noMem' Equiv.Examples.P3d.lower_v_llvm_arith_i32_ashr_und memFree_v_llvm_arith_i32_ashr_und
/-- **`equiv_F3` on `ashr_und.ll`**, every premise discharged. -/
theorem e1_v_llvm_arith_i32_ashr_und (ι : PtrMap) : E1 ι Equiv.Examples.P3d.v_llvm_arith_i32_ashr_undP Equiv.Examples.P3d.v_llvm_arith_i32_ashr_undM "todo" :=
  equiv_F3 ι _ _ _ inF3_v_llvm_arith_i32_ashr_und Equiv.Examples.P3d.corrP_v_llvm_arith_i32_ashr_und fileOk_v_llvm_arith_i32_ashr_und argcFileOk_v_llvm_arith_i32_ashr_und scalarParams_v_llvm_arith_i32_ashr_und runHyp_v_llvm_arith_i32_ashr_und

/-! ## `third_party/vellvm/tests/llvm-arith/i32/lshr.ll` -/

theorem inF3_v_llvm_arith_i32_lshr : Equiv.Fragment.InF3 Equiv.Examples.P3d.v_llvm_arith_i32_lshrP := by decide +kernel
theorem scalarParams_v_llvm_arith_i32_lshr : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.v_llvm_arith_i32_lshrP = true := by decide +kernel
theorem fileOk_v_llvm_arith_i32_lshr : FileOk "todo" := by unfold FileOk; decide +kernel
theorem argcFileOk_v_llvm_arith_i32_lshr : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.v_llvm_arith_i32_lshrM "todo" :=
  Equiv.Whole.GlueF3.argcFileOk_todo _
theorem memFree_v_llvm_arith_i32_lshr : memFreeD Equiv.Examples.P3d.v_llvm_arith_i32_lshrV = true := by decide +kernel
theorem runHyp_v_llvm_arith_i32_lshr : GlueF3.RunHypF3 Equiv.Examples.P3d.v_llvm_arith_i32_lshrP := runHypF3_noMem' Equiv.Examples.P3d.lower_v_llvm_arith_i32_lshr memFree_v_llvm_arith_i32_lshr
/-- **`equiv_F3` on `lshr.ll`**, every premise discharged. -/
theorem e1_v_llvm_arith_i32_lshr (ι : PtrMap) : E1 ι Equiv.Examples.P3d.v_llvm_arith_i32_lshrP Equiv.Examples.P3d.v_llvm_arith_i32_lshrM "todo" :=
  equiv_F3 ι _ _ _ inF3_v_llvm_arith_i32_lshr Equiv.Examples.P3d.corrP_v_llvm_arith_i32_lshr fileOk_v_llvm_arith_i32_lshr argcFileOk_v_llvm_arith_i32_lshr scalarParams_v_llvm_arith_i32_lshr runHyp_v_llvm_arith_i32_lshr

/-! ## `third_party/vellvm/tests/llvm-arith/i32/lshr_ex.ll` -/

theorem inF3_v_llvm_arith_i32_lshr_ex : Equiv.Fragment.InF3 Equiv.Examples.P3d.v_llvm_arith_i32_lshr_exP := by decide +kernel
theorem scalarParams_v_llvm_arith_i32_lshr_ex : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.v_llvm_arith_i32_lshr_exP = true := by decide +kernel
theorem fileOk_v_llvm_arith_i32_lshr_ex : FileOk "todo" := by unfold FileOk; decide +kernel
theorem argcFileOk_v_llvm_arith_i32_lshr_ex : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.v_llvm_arith_i32_lshr_exM "todo" :=
  Equiv.Whole.GlueF3.argcFileOk_todo _
theorem memFree_v_llvm_arith_i32_lshr_ex : memFreeD Equiv.Examples.P3d.v_llvm_arith_i32_lshr_exV = true := by decide +kernel
theorem runHyp_v_llvm_arith_i32_lshr_ex : GlueF3.RunHypF3 Equiv.Examples.P3d.v_llvm_arith_i32_lshr_exP := runHypF3_noMem' Equiv.Examples.P3d.lower_v_llvm_arith_i32_lshr_ex memFree_v_llvm_arith_i32_lshr_ex
/-- **`equiv_F3` on `lshr_ex.ll`**, every premise discharged. -/
theorem e1_v_llvm_arith_i32_lshr_ex (ι : PtrMap) : E1 ι Equiv.Examples.P3d.v_llvm_arith_i32_lshr_exP Equiv.Examples.P3d.v_llvm_arith_i32_lshr_exM "todo" :=
  equiv_F3 ι _ _ _ inF3_v_llvm_arith_i32_lshr_ex Equiv.Examples.P3d.corrP_v_llvm_arith_i32_lshr_ex fileOk_v_llvm_arith_i32_lshr_ex argcFileOk_v_llvm_arith_i32_lshr_ex scalarParams_v_llvm_arith_i32_lshr_ex runHyp_v_llvm_arith_i32_lshr_ex

/-! ## `third_party/vellvm/tests/llvm-arith/i32/lshr_und.ll` -/

theorem inF3_v_llvm_arith_i32_lshr_und : Equiv.Fragment.InF3 Equiv.Examples.P3d.v_llvm_arith_i32_lshr_undP := by decide +kernel
theorem scalarParams_v_llvm_arith_i32_lshr_und : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.v_llvm_arith_i32_lshr_undP = true := by decide +kernel
theorem fileOk_v_llvm_arith_i32_lshr_und : FileOk "todo" := by unfold FileOk; decide +kernel
theorem argcFileOk_v_llvm_arith_i32_lshr_und : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.v_llvm_arith_i32_lshr_undM "todo" :=
  Equiv.Whole.GlueF3.argcFileOk_todo _
theorem memFree_v_llvm_arith_i32_lshr_und : memFreeD Equiv.Examples.P3d.v_llvm_arith_i32_lshr_undV = true := by decide +kernel
theorem runHyp_v_llvm_arith_i32_lshr_und : GlueF3.RunHypF3 Equiv.Examples.P3d.v_llvm_arith_i32_lshr_undP := runHypF3_noMem' Equiv.Examples.P3d.lower_v_llvm_arith_i32_lshr_und memFree_v_llvm_arith_i32_lshr_und
/-- **`equiv_F3` on `lshr_und.ll`**, every premise discharged. -/
theorem e1_v_llvm_arith_i32_lshr_und (ι : PtrMap) : E1 ι Equiv.Examples.P3d.v_llvm_arith_i32_lshr_undP Equiv.Examples.P3d.v_llvm_arith_i32_lshr_undM "todo" :=
  equiv_F3 ι _ _ _ inF3_v_llvm_arith_i32_lshr_und Equiv.Examples.P3d.corrP_v_llvm_arith_i32_lshr_und fileOk_v_llvm_arith_i32_lshr_und argcFileOk_v_llvm_arith_i32_lshr_und scalarParams_v_llvm_arith_i32_lshr_und runHyp_v_llvm_arith_i32_lshr_und

/-! ## `third_party/vellvm/tests/llvm-arith/i32/mul.ll` -/

theorem inF3_v_llvm_arith_i32_mul : Equiv.Fragment.InF3 Equiv.Examples.P3d.v_llvm_arith_i32_mulP := by decide +kernel
theorem scalarParams_v_llvm_arith_i32_mul : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.v_llvm_arith_i32_mulP = true := by decide +kernel
theorem fileOk_v_llvm_arith_i32_mul : FileOk "todo" := by unfold FileOk; decide +kernel
theorem argcFileOk_v_llvm_arith_i32_mul : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.v_llvm_arith_i32_mulM "todo" :=
  Equiv.Whole.GlueF3.argcFileOk_todo _
theorem memFree_v_llvm_arith_i32_mul : memFreeD Equiv.Examples.P3d.v_llvm_arith_i32_mulV = true := by decide +kernel
theorem runHyp_v_llvm_arith_i32_mul : GlueF3.RunHypF3 Equiv.Examples.P3d.v_llvm_arith_i32_mulP := runHypF3_noMem' Equiv.Examples.P3d.lower_v_llvm_arith_i32_mul memFree_v_llvm_arith_i32_mul
/-- **`equiv_F3` on `mul.ll`**, every premise discharged. -/
theorem e1_v_llvm_arith_i32_mul (ι : PtrMap) : E1 ι Equiv.Examples.P3d.v_llvm_arith_i32_mulP Equiv.Examples.P3d.v_llvm_arith_i32_mulM "todo" :=
  equiv_F3 ι _ _ _ inF3_v_llvm_arith_i32_mul Equiv.Examples.P3d.corrP_v_llvm_arith_i32_mul fileOk_v_llvm_arith_i32_mul argcFileOk_v_llvm_arith_i32_mul scalarParams_v_llvm_arith_i32_mul runHyp_v_llvm_arith_i32_mul

/-! ## `third_party/vellvm/tests/llvm-arith/i32/mul_nsw.ll` -/

theorem inF3_v_llvm_arith_i32_mul_nsw : Equiv.Fragment.InF3 Equiv.Examples.P3d.v_llvm_arith_i32_mul_nswP := by decide +kernel
theorem scalarParams_v_llvm_arith_i32_mul_nsw : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.v_llvm_arith_i32_mul_nswP = true := by decide +kernel
theorem fileOk_v_llvm_arith_i32_mul_nsw : FileOk "todo" := by unfold FileOk; decide +kernel
theorem argcFileOk_v_llvm_arith_i32_mul_nsw : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.v_llvm_arith_i32_mul_nswM "todo" :=
  Equiv.Whole.GlueF3.argcFileOk_todo _
theorem memFree_v_llvm_arith_i32_mul_nsw : memFreeD Equiv.Examples.P3d.v_llvm_arith_i32_mul_nswV = true := by decide +kernel
theorem runHyp_v_llvm_arith_i32_mul_nsw : GlueF3.RunHypF3 Equiv.Examples.P3d.v_llvm_arith_i32_mul_nswP := runHypF3_noMem' Equiv.Examples.P3d.lower_v_llvm_arith_i32_mul_nsw memFree_v_llvm_arith_i32_mul_nsw
/-- **`equiv_F3` on `mul_nsw.ll`**, every premise discharged. -/
theorem e1_v_llvm_arith_i32_mul_nsw (ι : PtrMap) : E1 ι Equiv.Examples.P3d.v_llvm_arith_i32_mul_nswP Equiv.Examples.P3d.v_llvm_arith_i32_mul_nswM "todo" :=
  equiv_F3 ι _ _ _ inF3_v_llvm_arith_i32_mul_nsw Equiv.Examples.P3d.corrP_v_llvm_arith_i32_mul_nsw fileOk_v_llvm_arith_i32_mul_nsw argcFileOk_v_llvm_arith_i32_mul_nsw scalarParams_v_llvm_arith_i32_mul_nsw runHyp_v_llvm_arith_i32_mul_nsw

/-! ## `third_party/vellvm/tests/llvm-arith/i32/mul_nuw.ll` -/

theorem inF3_v_llvm_arith_i32_mul_nuw : Equiv.Fragment.InF3 Equiv.Examples.P3d.v_llvm_arith_i32_mul_nuwP := by decide +kernel
theorem scalarParams_v_llvm_arith_i32_mul_nuw : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.v_llvm_arith_i32_mul_nuwP = true := by decide +kernel
theorem fileOk_v_llvm_arith_i32_mul_nuw : FileOk "todo" := by unfold FileOk; decide +kernel
theorem argcFileOk_v_llvm_arith_i32_mul_nuw : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.v_llvm_arith_i32_mul_nuwM "todo" :=
  Equiv.Whole.GlueF3.argcFileOk_todo _
theorem memFree_v_llvm_arith_i32_mul_nuw : memFreeD Equiv.Examples.P3d.v_llvm_arith_i32_mul_nuwV = true := by decide +kernel
theorem runHyp_v_llvm_arith_i32_mul_nuw : GlueF3.RunHypF3 Equiv.Examples.P3d.v_llvm_arith_i32_mul_nuwP := runHypF3_noMem' Equiv.Examples.P3d.lower_v_llvm_arith_i32_mul_nuw memFree_v_llvm_arith_i32_mul_nuw
/-- **`equiv_F3` on `mul_nuw.ll`**, every premise discharged. -/
theorem e1_v_llvm_arith_i32_mul_nuw (ι : PtrMap) : E1 ι Equiv.Examples.P3d.v_llvm_arith_i32_mul_nuwP Equiv.Examples.P3d.v_llvm_arith_i32_mul_nuwM "todo" :=
  equiv_F3 ι _ _ _ inF3_v_llvm_arith_i32_mul_nuw Equiv.Examples.P3d.corrP_v_llvm_arith_i32_mul_nuw fileOk_v_llvm_arith_i32_mul_nuw argcFileOk_v_llvm_arith_i32_mul_nuw scalarParams_v_llvm_arith_i32_mul_nuw runHyp_v_llvm_arith_i32_mul_nuw

/-! ## `third_party/vellvm/tests/llvm-arith/i32/or.ll` -/

theorem inF3_v_llvm_arith_i32_or : Equiv.Fragment.InF3 Equiv.Examples.P3d.v_llvm_arith_i32_orP := by decide +kernel
theorem scalarParams_v_llvm_arith_i32_or : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.v_llvm_arith_i32_orP = true := by decide +kernel
theorem fileOk_v_llvm_arith_i32_or : FileOk "todo" := by unfold FileOk; decide +kernel
theorem argcFileOk_v_llvm_arith_i32_or : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.v_llvm_arith_i32_orM "todo" :=
  Equiv.Whole.GlueF3.argcFileOk_todo _
theorem memFree_v_llvm_arith_i32_or : memFreeD Equiv.Examples.P3d.v_llvm_arith_i32_orV = true := by decide +kernel
theorem runHyp_v_llvm_arith_i32_or : GlueF3.RunHypF3 Equiv.Examples.P3d.v_llvm_arith_i32_orP := runHypF3_noMem' Equiv.Examples.P3d.lower_v_llvm_arith_i32_or memFree_v_llvm_arith_i32_or
/-- **`equiv_F3` on `or.ll`**, every premise discharged. -/
theorem e1_v_llvm_arith_i32_or (ι : PtrMap) : E1 ι Equiv.Examples.P3d.v_llvm_arith_i32_orP Equiv.Examples.P3d.v_llvm_arith_i32_orM "todo" :=
  equiv_F3 ι _ _ _ inF3_v_llvm_arith_i32_or Equiv.Examples.P3d.corrP_v_llvm_arith_i32_or fileOk_v_llvm_arith_i32_or argcFileOk_v_llvm_arith_i32_or scalarParams_v_llvm_arith_i32_or runHyp_v_llvm_arith_i32_or

/-! ## `third_party/vellvm/tests/llvm-arith/i32/sdiv.ll` -/

theorem inF3_v_llvm_arith_i32_sdiv : Equiv.Fragment.InF3 Equiv.Examples.P3d.v_llvm_arith_i32_sdivP := by decide +kernel
theorem scalarParams_v_llvm_arith_i32_sdiv : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.v_llvm_arith_i32_sdivP = true := by decide +kernel
theorem fileOk_v_llvm_arith_i32_sdiv : FileOk "todo" := by unfold FileOk; decide +kernel
theorem argcFileOk_v_llvm_arith_i32_sdiv : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.v_llvm_arith_i32_sdivM "todo" :=
  Equiv.Whole.GlueF3.argcFileOk_todo _
theorem memFree_v_llvm_arith_i32_sdiv : memFreeD Equiv.Examples.P3d.v_llvm_arith_i32_sdivV = true := by decide +kernel
theorem runHyp_v_llvm_arith_i32_sdiv : GlueF3.RunHypF3 Equiv.Examples.P3d.v_llvm_arith_i32_sdivP := runHypF3_noMem' Equiv.Examples.P3d.lower_v_llvm_arith_i32_sdiv memFree_v_llvm_arith_i32_sdiv
/-- **`equiv_F3` on `sdiv.ll`**, every premise discharged. -/
theorem e1_v_llvm_arith_i32_sdiv (ι : PtrMap) : E1 ι Equiv.Examples.P3d.v_llvm_arith_i32_sdivP Equiv.Examples.P3d.v_llvm_arith_i32_sdivM "todo" :=
  equiv_F3 ι _ _ _ inF3_v_llvm_arith_i32_sdiv Equiv.Examples.P3d.corrP_v_llvm_arith_i32_sdiv fileOk_v_llvm_arith_i32_sdiv argcFileOk_v_llvm_arith_i32_sdiv scalarParams_v_llvm_arith_i32_sdiv runHyp_v_llvm_arith_i32_sdiv

/-! ## `third_party/vellvm/tests/llvm-arith/i32/sdiv_ex.ll` -/

theorem inF3_v_llvm_arith_i32_sdiv_ex : Equiv.Fragment.InF3 Equiv.Examples.P3d.v_llvm_arith_i32_sdiv_exP := by decide +kernel
theorem scalarParams_v_llvm_arith_i32_sdiv_ex : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.v_llvm_arith_i32_sdiv_exP = true := by decide +kernel
theorem fileOk_v_llvm_arith_i32_sdiv_ex : FileOk "todo" := by unfold FileOk; decide +kernel
theorem argcFileOk_v_llvm_arith_i32_sdiv_ex : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.v_llvm_arith_i32_sdiv_exM "todo" :=
  Equiv.Whole.GlueF3.argcFileOk_todo _
theorem memFree_v_llvm_arith_i32_sdiv_ex : memFreeD Equiv.Examples.P3d.v_llvm_arith_i32_sdiv_exV = true := by decide +kernel
theorem runHyp_v_llvm_arith_i32_sdiv_ex : GlueF3.RunHypF3 Equiv.Examples.P3d.v_llvm_arith_i32_sdiv_exP := runHypF3_noMem' Equiv.Examples.P3d.lower_v_llvm_arith_i32_sdiv_ex memFree_v_llvm_arith_i32_sdiv_ex
/-- **`equiv_F3` on `sdiv_ex.ll`**, every premise discharged. -/
theorem e1_v_llvm_arith_i32_sdiv_ex (ι : PtrMap) : E1 ι Equiv.Examples.P3d.v_llvm_arith_i32_sdiv_exP Equiv.Examples.P3d.v_llvm_arith_i32_sdiv_exM "todo" :=
  equiv_F3 ι _ _ _ inF3_v_llvm_arith_i32_sdiv_ex Equiv.Examples.P3d.corrP_v_llvm_arith_i32_sdiv_ex fileOk_v_llvm_arith_i32_sdiv_ex argcFileOk_v_llvm_arith_i32_sdiv_ex scalarParams_v_llvm_arith_i32_sdiv_ex runHyp_v_llvm_arith_i32_sdiv_ex

/-! ## `third_party/vellvm/tests/llvm-arith/i32/shl.ll` -/

theorem inF3_v_llvm_arith_i32_shl : Equiv.Fragment.InF3 Equiv.Examples.P3d.v_llvm_arith_i32_shlP := by decide +kernel
theorem scalarParams_v_llvm_arith_i32_shl : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.v_llvm_arith_i32_shlP = true := by decide +kernel
theorem fileOk_v_llvm_arith_i32_shl : FileOk "todo" := by unfold FileOk; decide +kernel
theorem argcFileOk_v_llvm_arith_i32_shl : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.v_llvm_arith_i32_shlM "todo" :=
  Equiv.Whole.GlueF3.argcFileOk_todo _
theorem memFree_v_llvm_arith_i32_shl : memFreeD Equiv.Examples.P3d.v_llvm_arith_i32_shlV = true := by decide +kernel
theorem runHyp_v_llvm_arith_i32_shl : GlueF3.RunHypF3 Equiv.Examples.P3d.v_llvm_arith_i32_shlP := runHypF3_noMem' Equiv.Examples.P3d.lower_v_llvm_arith_i32_shl memFree_v_llvm_arith_i32_shl
/-- **`equiv_F3` on `shl.ll`**, every premise discharged. -/
theorem e1_v_llvm_arith_i32_shl (ι : PtrMap) : E1 ι Equiv.Examples.P3d.v_llvm_arith_i32_shlP Equiv.Examples.P3d.v_llvm_arith_i32_shlM "todo" :=
  equiv_F3 ι _ _ _ inF3_v_llvm_arith_i32_shl Equiv.Examples.P3d.corrP_v_llvm_arith_i32_shl fileOk_v_llvm_arith_i32_shl argcFileOk_v_llvm_arith_i32_shl scalarParams_v_llvm_arith_i32_shl runHyp_v_llvm_arith_i32_shl

/-! ## `third_party/vellvm/tests/llvm-arith/i32/shl_nsw.ll` -/

theorem inF3_v_llvm_arith_i32_shl_nsw : Equiv.Fragment.InF3 Equiv.Examples.P3d.v_llvm_arith_i32_shl_nswP := by decide +kernel
theorem scalarParams_v_llvm_arith_i32_shl_nsw : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.v_llvm_arith_i32_shl_nswP = true := by decide +kernel
theorem fileOk_v_llvm_arith_i32_shl_nsw : FileOk "todo" := by unfold FileOk; decide +kernel
theorem argcFileOk_v_llvm_arith_i32_shl_nsw : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.v_llvm_arith_i32_shl_nswM "todo" :=
  Equiv.Whole.GlueF3.argcFileOk_todo _
theorem memFree_v_llvm_arith_i32_shl_nsw : memFreeD Equiv.Examples.P3d.v_llvm_arith_i32_shl_nswV = true := by decide +kernel
theorem runHyp_v_llvm_arith_i32_shl_nsw : GlueF3.RunHypF3 Equiv.Examples.P3d.v_llvm_arith_i32_shl_nswP := runHypF3_noMem' Equiv.Examples.P3d.lower_v_llvm_arith_i32_shl_nsw memFree_v_llvm_arith_i32_shl_nsw
/-- **`equiv_F3` on `shl_nsw.ll`**, every premise discharged. -/
theorem e1_v_llvm_arith_i32_shl_nsw (ι : PtrMap) : E1 ι Equiv.Examples.P3d.v_llvm_arith_i32_shl_nswP Equiv.Examples.P3d.v_llvm_arith_i32_shl_nswM "todo" :=
  equiv_F3 ι _ _ _ inF3_v_llvm_arith_i32_shl_nsw Equiv.Examples.P3d.corrP_v_llvm_arith_i32_shl_nsw fileOk_v_llvm_arith_i32_shl_nsw argcFileOk_v_llvm_arith_i32_shl_nsw scalarParams_v_llvm_arith_i32_shl_nsw runHyp_v_llvm_arith_i32_shl_nsw

/-! ## `third_party/vellvm/tests/llvm-arith/i32/shl_nuw.ll` -/

theorem inF3_v_llvm_arith_i32_shl_nuw : Equiv.Fragment.InF3 Equiv.Examples.P3d.v_llvm_arith_i32_shl_nuwP := by decide +kernel
theorem scalarParams_v_llvm_arith_i32_shl_nuw : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.v_llvm_arith_i32_shl_nuwP = true := by decide +kernel
theorem fileOk_v_llvm_arith_i32_shl_nuw : FileOk "todo" := by unfold FileOk; decide +kernel
theorem argcFileOk_v_llvm_arith_i32_shl_nuw : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.v_llvm_arith_i32_shl_nuwM "todo" :=
  Equiv.Whole.GlueF3.argcFileOk_todo _
theorem memFree_v_llvm_arith_i32_shl_nuw : memFreeD Equiv.Examples.P3d.v_llvm_arith_i32_shl_nuwV = true := by decide +kernel
theorem runHyp_v_llvm_arith_i32_shl_nuw : GlueF3.RunHypF3 Equiv.Examples.P3d.v_llvm_arith_i32_shl_nuwP := runHypF3_noMem' Equiv.Examples.P3d.lower_v_llvm_arith_i32_shl_nuw memFree_v_llvm_arith_i32_shl_nuw
/-- **`equiv_F3` on `shl_nuw.ll`**, every premise discharged. -/
theorem e1_v_llvm_arith_i32_shl_nuw (ι : PtrMap) : E1 ι Equiv.Examples.P3d.v_llvm_arith_i32_shl_nuwP Equiv.Examples.P3d.v_llvm_arith_i32_shl_nuwM "todo" :=
  equiv_F3 ι _ _ _ inF3_v_llvm_arith_i32_shl_nuw Equiv.Examples.P3d.corrP_v_llvm_arith_i32_shl_nuw fileOk_v_llvm_arith_i32_shl_nuw argcFileOk_v_llvm_arith_i32_shl_nuw scalarParams_v_llvm_arith_i32_shl_nuw runHyp_v_llvm_arith_i32_shl_nuw

/-! ## `third_party/vellvm/tests/llvm-arith/i32/srem.ll` -/

theorem inF3_v_llvm_arith_i32_srem : Equiv.Fragment.InF3 Equiv.Examples.P3d.v_llvm_arith_i32_sremP := by decide +kernel
theorem scalarParams_v_llvm_arith_i32_srem : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.v_llvm_arith_i32_sremP = true := by decide +kernel
theorem fileOk_v_llvm_arith_i32_srem : FileOk "todo" := by unfold FileOk; decide +kernel
theorem argcFileOk_v_llvm_arith_i32_srem : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.v_llvm_arith_i32_sremM "todo" :=
  Equiv.Whole.GlueF3.argcFileOk_todo _
theorem memFree_v_llvm_arith_i32_srem : memFreeD Equiv.Examples.P3d.v_llvm_arith_i32_sremV = true := by decide +kernel
theorem runHyp_v_llvm_arith_i32_srem : GlueF3.RunHypF3 Equiv.Examples.P3d.v_llvm_arith_i32_sremP := runHypF3_noMem' Equiv.Examples.P3d.lower_v_llvm_arith_i32_srem memFree_v_llvm_arith_i32_srem
/-- **`equiv_F3` on `srem.ll`**, every premise discharged. -/
theorem e1_v_llvm_arith_i32_srem (ι : PtrMap) : E1 ι Equiv.Examples.P3d.v_llvm_arith_i32_sremP Equiv.Examples.P3d.v_llvm_arith_i32_sremM "todo" :=
  equiv_F3 ι _ _ _ inF3_v_llvm_arith_i32_srem Equiv.Examples.P3d.corrP_v_llvm_arith_i32_srem fileOk_v_llvm_arith_i32_srem argcFileOk_v_llvm_arith_i32_srem scalarParams_v_llvm_arith_i32_srem runHyp_v_llvm_arith_i32_srem

/-! ## `third_party/vellvm/tests/llvm-arith/i32/sub.ll` -/

theorem inF3_v_llvm_arith_i32_sub : Equiv.Fragment.InF3 Equiv.Examples.P3d.v_llvm_arith_i32_subP := by decide +kernel
theorem scalarParams_v_llvm_arith_i32_sub : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.v_llvm_arith_i32_subP = true := by decide +kernel
theorem fileOk_v_llvm_arith_i32_sub : FileOk "todo" := by unfold FileOk; decide +kernel
theorem argcFileOk_v_llvm_arith_i32_sub : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.v_llvm_arith_i32_subM "todo" :=
  Equiv.Whole.GlueF3.argcFileOk_todo _
theorem memFree_v_llvm_arith_i32_sub : memFreeD Equiv.Examples.P3d.v_llvm_arith_i32_subV = true := by decide +kernel
theorem runHyp_v_llvm_arith_i32_sub : GlueF3.RunHypF3 Equiv.Examples.P3d.v_llvm_arith_i32_subP := runHypF3_noMem' Equiv.Examples.P3d.lower_v_llvm_arith_i32_sub memFree_v_llvm_arith_i32_sub
/-- **`equiv_F3` on `sub.ll`**, every premise discharged. -/
theorem e1_v_llvm_arith_i32_sub (ι : PtrMap) : E1 ι Equiv.Examples.P3d.v_llvm_arith_i32_subP Equiv.Examples.P3d.v_llvm_arith_i32_subM "todo" :=
  equiv_F3 ι _ _ _ inF3_v_llvm_arith_i32_sub Equiv.Examples.P3d.corrP_v_llvm_arith_i32_sub fileOk_v_llvm_arith_i32_sub argcFileOk_v_llvm_arith_i32_sub scalarParams_v_llvm_arith_i32_sub runHyp_v_llvm_arith_i32_sub

/-! ## `third_party/vellvm/tests/llvm-arith/i32/sub_neg.ll` -/

theorem inF3_v_llvm_arith_i32_sub_neg : Equiv.Fragment.InF3 Equiv.Examples.P3d.v_llvm_arith_i32_sub_negP := by decide +kernel
theorem scalarParams_v_llvm_arith_i32_sub_neg : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.v_llvm_arith_i32_sub_negP = true := by decide +kernel
theorem fileOk_v_llvm_arith_i32_sub_neg : FileOk "todo" := by unfold FileOk; decide +kernel
theorem argcFileOk_v_llvm_arith_i32_sub_neg : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.v_llvm_arith_i32_sub_negM "todo" :=
  Equiv.Whole.GlueF3.argcFileOk_todo _
theorem memFree_v_llvm_arith_i32_sub_neg : memFreeD Equiv.Examples.P3d.v_llvm_arith_i32_sub_negV = true := by decide +kernel
theorem runHyp_v_llvm_arith_i32_sub_neg : GlueF3.RunHypF3 Equiv.Examples.P3d.v_llvm_arith_i32_sub_negP := runHypF3_noMem' Equiv.Examples.P3d.lower_v_llvm_arith_i32_sub_neg memFree_v_llvm_arith_i32_sub_neg
/-- **`equiv_F3` on `sub_neg.ll`**, every premise discharged. -/
theorem e1_v_llvm_arith_i32_sub_neg (ι : PtrMap) : E1 ι Equiv.Examples.P3d.v_llvm_arith_i32_sub_negP Equiv.Examples.P3d.v_llvm_arith_i32_sub_negM "todo" :=
  equiv_F3 ι _ _ _ inF3_v_llvm_arith_i32_sub_neg Equiv.Examples.P3d.corrP_v_llvm_arith_i32_sub_neg fileOk_v_llvm_arith_i32_sub_neg argcFileOk_v_llvm_arith_i32_sub_neg scalarParams_v_llvm_arith_i32_sub_neg runHyp_v_llvm_arith_i32_sub_neg

/-! ## `third_party/vellvm/tests/llvm-arith/i32/sub_nsw.ll` -/

theorem inF3_v_llvm_arith_i32_sub_nsw : Equiv.Fragment.InF3 Equiv.Examples.P3d.v_llvm_arith_i32_sub_nswP := by decide +kernel
theorem scalarParams_v_llvm_arith_i32_sub_nsw : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.v_llvm_arith_i32_sub_nswP = true := by decide +kernel
theorem fileOk_v_llvm_arith_i32_sub_nsw : FileOk "todo" := by unfold FileOk; decide +kernel
theorem argcFileOk_v_llvm_arith_i32_sub_nsw : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.v_llvm_arith_i32_sub_nswM "todo" :=
  Equiv.Whole.GlueF3.argcFileOk_todo _
theorem memFree_v_llvm_arith_i32_sub_nsw : memFreeD Equiv.Examples.P3d.v_llvm_arith_i32_sub_nswV = true := by decide +kernel
theorem runHyp_v_llvm_arith_i32_sub_nsw : GlueF3.RunHypF3 Equiv.Examples.P3d.v_llvm_arith_i32_sub_nswP := runHypF3_noMem' Equiv.Examples.P3d.lower_v_llvm_arith_i32_sub_nsw memFree_v_llvm_arith_i32_sub_nsw
/-- **`equiv_F3` on `sub_nsw.ll`**, every premise discharged. -/
theorem e1_v_llvm_arith_i32_sub_nsw (ι : PtrMap) : E1 ι Equiv.Examples.P3d.v_llvm_arith_i32_sub_nswP Equiv.Examples.P3d.v_llvm_arith_i32_sub_nswM "todo" :=
  equiv_F3 ι _ _ _ inF3_v_llvm_arith_i32_sub_nsw Equiv.Examples.P3d.corrP_v_llvm_arith_i32_sub_nsw fileOk_v_llvm_arith_i32_sub_nsw argcFileOk_v_llvm_arith_i32_sub_nsw scalarParams_v_llvm_arith_i32_sub_nsw runHyp_v_llvm_arith_i32_sub_nsw

/-! ## `third_party/vellvm/tests/llvm-arith/i32/sub_nuw.ll` -/

theorem inF3_v_llvm_arith_i32_sub_nuw : Equiv.Fragment.InF3 Equiv.Examples.P3d.v_llvm_arith_i32_sub_nuwP := by decide +kernel
theorem scalarParams_v_llvm_arith_i32_sub_nuw : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.v_llvm_arith_i32_sub_nuwP = true := by decide +kernel
theorem fileOk_v_llvm_arith_i32_sub_nuw : FileOk "todo" := by unfold FileOk; decide +kernel
theorem argcFileOk_v_llvm_arith_i32_sub_nuw : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.v_llvm_arith_i32_sub_nuwM "todo" :=
  Equiv.Whole.GlueF3.argcFileOk_todo _
theorem memFree_v_llvm_arith_i32_sub_nuw : memFreeD Equiv.Examples.P3d.v_llvm_arith_i32_sub_nuwV = true := by decide +kernel
theorem runHyp_v_llvm_arith_i32_sub_nuw : GlueF3.RunHypF3 Equiv.Examples.P3d.v_llvm_arith_i32_sub_nuwP := runHypF3_noMem' Equiv.Examples.P3d.lower_v_llvm_arith_i32_sub_nuw memFree_v_llvm_arith_i32_sub_nuw
/-- **`equiv_F3` on `sub_nuw.ll`**, every premise discharged. -/
theorem e1_v_llvm_arith_i32_sub_nuw (ι : PtrMap) : E1 ι Equiv.Examples.P3d.v_llvm_arith_i32_sub_nuwP Equiv.Examples.P3d.v_llvm_arith_i32_sub_nuwM "todo" :=
  equiv_F3 ι _ _ _ inF3_v_llvm_arith_i32_sub_nuw Equiv.Examples.P3d.corrP_v_llvm_arith_i32_sub_nuw fileOk_v_llvm_arith_i32_sub_nuw argcFileOk_v_llvm_arith_i32_sub_nuw scalarParams_v_llvm_arith_i32_sub_nuw runHyp_v_llvm_arith_i32_sub_nuw

/-! ## `third_party/vellvm/tests/llvm-arith/i32/udiv.ll` -/

theorem inF3_v_llvm_arith_i32_udiv : Equiv.Fragment.InF3 Equiv.Examples.P3d.v_llvm_arith_i32_udivP := by decide +kernel
theorem scalarParams_v_llvm_arith_i32_udiv : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.v_llvm_arith_i32_udivP = true := by decide +kernel
theorem fileOk_v_llvm_arith_i32_udiv : FileOk "todo" := by unfold FileOk; decide +kernel
theorem argcFileOk_v_llvm_arith_i32_udiv : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.v_llvm_arith_i32_udivM "todo" :=
  Equiv.Whole.GlueF3.argcFileOk_todo _
theorem memFree_v_llvm_arith_i32_udiv : memFreeD Equiv.Examples.P3d.v_llvm_arith_i32_udivV = true := by decide +kernel
theorem runHyp_v_llvm_arith_i32_udiv : GlueF3.RunHypF3 Equiv.Examples.P3d.v_llvm_arith_i32_udivP := runHypF3_noMem' Equiv.Examples.P3d.lower_v_llvm_arith_i32_udiv memFree_v_llvm_arith_i32_udiv
/-- **`equiv_F3` on `udiv.ll`**, every premise discharged. -/
theorem e1_v_llvm_arith_i32_udiv (ι : PtrMap) : E1 ι Equiv.Examples.P3d.v_llvm_arith_i32_udivP Equiv.Examples.P3d.v_llvm_arith_i32_udivM "todo" :=
  equiv_F3 ι _ _ _ inF3_v_llvm_arith_i32_udiv Equiv.Examples.P3d.corrP_v_llvm_arith_i32_udiv fileOk_v_llvm_arith_i32_udiv argcFileOk_v_llvm_arith_i32_udiv scalarParams_v_llvm_arith_i32_udiv runHyp_v_llvm_arith_i32_udiv

/-! ## `third_party/vellvm/tests/llvm-arith/i32/udiv_ex.ll` -/

theorem inF3_v_llvm_arith_i32_udiv_ex : Equiv.Fragment.InF3 Equiv.Examples.P3d.v_llvm_arith_i32_udiv_exP := by decide +kernel
theorem scalarParams_v_llvm_arith_i32_udiv_ex : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.v_llvm_arith_i32_udiv_exP = true := by decide +kernel
theorem fileOk_v_llvm_arith_i32_udiv_ex : FileOk "todo" := by unfold FileOk; decide +kernel
theorem argcFileOk_v_llvm_arith_i32_udiv_ex : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.v_llvm_arith_i32_udiv_exM "todo" :=
  Equiv.Whole.GlueF3.argcFileOk_todo _
theorem memFree_v_llvm_arith_i32_udiv_ex : memFreeD Equiv.Examples.P3d.v_llvm_arith_i32_udiv_exV = true := by decide +kernel
theorem runHyp_v_llvm_arith_i32_udiv_ex : GlueF3.RunHypF3 Equiv.Examples.P3d.v_llvm_arith_i32_udiv_exP := runHypF3_noMem' Equiv.Examples.P3d.lower_v_llvm_arith_i32_udiv_ex memFree_v_llvm_arith_i32_udiv_ex
/-- **`equiv_F3` on `udiv_ex.ll`**, every premise discharged. -/
theorem e1_v_llvm_arith_i32_udiv_ex (ι : PtrMap) : E1 ι Equiv.Examples.P3d.v_llvm_arith_i32_udiv_exP Equiv.Examples.P3d.v_llvm_arith_i32_udiv_exM "todo" :=
  equiv_F3 ι _ _ _ inF3_v_llvm_arith_i32_udiv_ex Equiv.Examples.P3d.corrP_v_llvm_arith_i32_udiv_ex fileOk_v_llvm_arith_i32_udiv_ex argcFileOk_v_llvm_arith_i32_udiv_ex scalarParams_v_llvm_arith_i32_udiv_ex runHyp_v_llvm_arith_i32_udiv_ex

/-! ## `third_party/vellvm/tests/llvm-arith/i32/urem.ll` -/

theorem inF3_v_llvm_arith_i32_urem : Equiv.Fragment.InF3 Equiv.Examples.P3d.v_llvm_arith_i32_uremP := by decide +kernel
theorem scalarParams_v_llvm_arith_i32_urem : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.v_llvm_arith_i32_uremP = true := by decide +kernel
theorem fileOk_v_llvm_arith_i32_urem : FileOk "todo" := by unfold FileOk; decide +kernel
theorem argcFileOk_v_llvm_arith_i32_urem : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.v_llvm_arith_i32_uremM "todo" :=
  Equiv.Whole.GlueF3.argcFileOk_todo _
theorem memFree_v_llvm_arith_i32_urem : memFreeD Equiv.Examples.P3d.v_llvm_arith_i32_uremV = true := by decide +kernel
theorem runHyp_v_llvm_arith_i32_urem : GlueF3.RunHypF3 Equiv.Examples.P3d.v_llvm_arith_i32_uremP := runHypF3_noMem' Equiv.Examples.P3d.lower_v_llvm_arith_i32_urem memFree_v_llvm_arith_i32_urem
/-- **`equiv_F3` on `urem.ll`**, every premise discharged. -/
theorem e1_v_llvm_arith_i32_urem (ι : PtrMap) : E1 ι Equiv.Examples.P3d.v_llvm_arith_i32_uremP Equiv.Examples.P3d.v_llvm_arith_i32_uremM "todo" :=
  equiv_F3 ι _ _ _ inF3_v_llvm_arith_i32_urem Equiv.Examples.P3d.corrP_v_llvm_arith_i32_urem fileOk_v_llvm_arith_i32_urem argcFileOk_v_llvm_arith_i32_urem scalarParams_v_llvm_arith_i32_urem runHyp_v_llvm_arith_i32_urem

/-! ## `third_party/vellvm/tests/llvm-arith/i32/xor.ll` -/

theorem inF3_v_llvm_arith_i32_xor : Equiv.Fragment.InF3 Equiv.Examples.P3d.v_llvm_arith_i32_xorP := by decide +kernel
theorem scalarParams_v_llvm_arith_i32_xor : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.v_llvm_arith_i32_xorP = true := by decide +kernel
theorem fileOk_v_llvm_arith_i32_xor : FileOk "todo" := by unfold FileOk; decide +kernel
theorem argcFileOk_v_llvm_arith_i32_xor : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.v_llvm_arith_i32_xorM "todo" :=
  Equiv.Whole.GlueF3.argcFileOk_todo _
theorem memFree_v_llvm_arith_i32_xor : memFreeD Equiv.Examples.P3d.v_llvm_arith_i32_xorV = true := by decide +kernel
theorem runHyp_v_llvm_arith_i32_xor : GlueF3.RunHypF3 Equiv.Examples.P3d.v_llvm_arith_i32_xorP := runHypF3_noMem' Equiv.Examples.P3d.lower_v_llvm_arith_i32_xor memFree_v_llvm_arith_i32_xor
/-- **`equiv_F3` on `xor.ll`**, every premise discharged. -/
theorem e1_v_llvm_arith_i32_xor (ι : PtrMap) : E1 ι Equiv.Examples.P3d.v_llvm_arith_i32_xorP Equiv.Examples.P3d.v_llvm_arith_i32_xorM "todo" :=
  equiv_F3 ι _ _ _ inF3_v_llvm_arith_i32_xor Equiv.Examples.P3d.corrP_v_llvm_arith_i32_xor fileOk_v_llvm_arith_i32_xor argcFileOk_v_llvm_arith_i32_xor scalarParams_v_llvm_arith_i32_xor runHyp_v_llvm_arith_i32_xor

/-! ## `third_party/vellvm/tests/llvm-sanity/int-constants.ll` -/

theorem inF3_v_llvm_sanity_int_constants : Equiv.Fragment.InF3 Equiv.Examples.P3d.v_llvm_sanity_int_constantsP := by decide +kernel
theorem scalarParams_v_llvm_sanity_int_constants : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.v_llvm_sanity_int_constantsP = true := by decide +kernel
theorem fileOk_v_llvm_sanity_int_constants : FileOk "todo" := by unfold FileOk; decide +kernel
theorem argcFileOk_v_llvm_sanity_int_constants : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.v_llvm_sanity_int_constantsM "todo" :=
  Equiv.Whole.GlueF3.argcFileOk_todo _
theorem memFree_v_llvm_sanity_int_constants : memFreeD Equiv.Examples.P3d.v_llvm_sanity_int_constantsV = true := by decide +kernel
theorem runHyp_v_llvm_sanity_int_constants : GlueF3.RunHypF3 Equiv.Examples.P3d.v_llvm_sanity_int_constantsP := runHypF3_noMem' Equiv.Examples.P3d.lower_v_llvm_sanity_int_constants memFree_v_llvm_sanity_int_constants
/-- **`equiv_F3` on `int-constants.ll`**, every premise discharged. -/
theorem e1_v_llvm_sanity_int_constants (ι : PtrMap) : E1 ι Equiv.Examples.P3d.v_llvm_sanity_int_constantsP Equiv.Examples.P3d.v_llvm_sanity_int_constantsM "todo" :=
  equiv_F3 ι _ _ _ inF3_v_llvm_sanity_int_constants Equiv.Examples.P3d.corrP_v_llvm_sanity_int_constants fileOk_v_llvm_sanity_int_constants argcFileOk_v_llvm_sanity_int_constants scalarParams_v_llvm_sanity_int_constants runHyp_v_llvm_sanity_int_constants

/-! ## `third_party/vellvm/tests/opaque-ptrs/add_twice_i8.ll` -/

theorem inF3_v_opaque_ptrs_add_twice_i8 : Equiv.Fragment.InF3 Equiv.Examples.P3d.v_opaque_ptrs_add_twice_i8P := by decide +kernel
theorem scalarParams_v_opaque_ptrs_add_twice_i8 : Equiv.Corr.scalarParamsD Equiv.Examples.P3d.v_opaque_ptrs_add_twice_i8P = true := by decide +kernel
theorem fileOk_v_opaque_ptrs_add_twice_i8 : FileOk "todo" := by unfold FileOk; decide +kernel
theorem argcFileOk_v_opaque_ptrs_add_twice_i8 : Equiv.Whole.GlueF3.ArgcFileOk Equiv.Examples.P3d.v_opaque_ptrs_add_twice_i8M "todo" :=
  Equiv.Whole.GlueF3.argcFileOk_todo _
theorem memFree_v_opaque_ptrs_add_twice_i8 : memFreeD Equiv.Examples.P3d.v_opaque_ptrs_add_twice_i8V = true := by decide +kernel
theorem runHyp_v_opaque_ptrs_add_twice_i8 : GlueF3.RunHypF3 Equiv.Examples.P3d.v_opaque_ptrs_add_twice_i8P := runHypF3_noMem' Equiv.Examples.P3d.lower_v_opaque_ptrs_add_twice_i8 memFree_v_opaque_ptrs_add_twice_i8
/-- **`equiv_F3` on `add_twice_i8.ll`**, every premise discharged. -/
theorem e1_v_opaque_ptrs_add_twice_i8 (ι : PtrMap) : E1 ι Equiv.Examples.P3d.v_opaque_ptrs_add_twice_i8P Equiv.Examples.P3d.v_opaque_ptrs_add_twice_i8M "todo" :=
  equiv_F3 ι _ _ _ inF3_v_opaque_ptrs_add_twice_i8 Equiv.Examples.P3d.corrP_v_opaque_ptrs_add_twice_i8 fileOk_v_opaque_ptrs_add_twice_i8 argcFileOk_v_opaque_ptrs_add_twice_i8 scalarParams_v_opaque_ptrs_add_twice_i8 runHyp_v_opaque_ptrs_add_twice_i8

/-! ## Mutation (rule 6): the decider rejects a program with memory instructions

`flags23.ll` (`alloca`, `getelementptr`, `store`, `load`) is in F3, and `memFreeD` is false on it,
so `runHypF3_noMem` does not apply there; its `runHyp_` is `RunHypF3Flags23.runHypF3_flags23`. -/

theorem not_memFree_flags23 : memFreeD Equiv.Examples.P3dF3.s0_fidelity_flags23V = false := by decide +kernel

/-! ## Control (rule 6): `memFreeD` is needed

`D-0009.ll` (a misaligned access, `RunHypF3Reach.not_alignedRun_d9`) does not satisfy
`GlueF3.RunHypF3`, and `memFreeD` is false on it: `runHypF3_noMem`'s premise excludes exactly such a
program. -/

theorem not_runHypF3_d9 : ¬ GlueF3.RunHypF3 RunHypF3Reach.d9P := fun h => RunHypF3Reach.not_alignedRun_d9 h.2.2.1
theorem not_memFree_d9 : memFreeD RunHypF3Reach.d9V = false := by decide +kernel

end Equiv.Whole.ExamplesRunF3Corpus
