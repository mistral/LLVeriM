import Equiv.Whole.ExamplesRunF3A
import Equiv.Whole.ExamplesRunF3B

/-!
# Corpus instances of the F3 whole-program statement

For each F3 pair, the
pieces the F3 whole-program statement needs and the conclusion it gives: `inF3_` (`inF3fr_` and
`not_inF3_` for the F3fr-only pair), `not_inF2fr_` (the pair is new at F3), `lower_`, `corrP_`,
`fileOk_`, `start_` (`startL` picks `@main`), `obs_` (Vellvm's observation, by `vstep`), one value
mutation `not_obs_` (through `ObsV.unique`) and `agree_X (h : F3Hyp)`.

`F3Hyp` is word for word `equiv_F3`'s statement (`Whole/F3.lean`): E1 under InF3, CorrP, FileOk,
`GlueF3.ArgcFileOk m file` (H13: an argc `@main` runs at Vellvm's `"todo"`),
`Corr.scalarParamsD p` (non-main parameters are integers or pointers) and the run hypotheses
`GlueF3.RunHypF3 p` (`AccessInRange` D-0045, `InboundsInObject` D-0007, `AlignedRun` D-0009,
`MemBound`, each over the positions `Reach p` of Vellvm's run). `ArgcFileOk` and `scalarParamsD`
are discharged per pair (`argcFileOk_X` by `argcFileOk_of_main0`, as every `@main` here takes no
argument; `scalarParams_X` by `decide +kernel`). Each `agree_X` keeps
`hrun : GlueF3.RunHypF3 XP` as a hypothesis; it is discharged per pair by a `Reach`-closed
invariant. Each program here accesses only its own `alloca`s, in bounds and aligned, except
`oob_ub.ll`: its load is 16 bytes past a 4-byte `alloca` (UB on both sides), so `InboundsInObject`
(and a per-object `AccessInRange`) may be false for it. `agree_F3_oob_ub` is therefore a boundary
case, kept out of the per-pair discharge. `uninit_load.ll` is in F3fr only
(it `freeze`s an uninitialised load), so its `agree_` is E2, at `Orc.zero`, under `F3frHyp`,
which is word for word `equiv_F3fr`'s statement (`Whole/RelF3fr.lean`), with the same
`scalarParamsD`, `ArgcFileOk` premises and its run hypotheses `RunHypF3fr.RunHypF3fr`.

**Status.** The run hypotheses of `store_load`, `pun`, `partial_write`, `array_gep`, `vec_mem`,
`struct_field`, `struct_roundtrip`, `loop_sum`, `ptr_arg`, `call_struct` and of the corpus program
`flags23` are discharged (`runHyp_F3_store_load`, `runHyp_F3_pun` and
`runHyp_F3_partial_write` from `RunHypF3Pairs`, `runHyp_F3_array_gep`, `runHyp_F3_vec_mem`,
`runHyp_F3_struct_field` and `runHyp_F3_struct_roundtrip` from `RunHypF3Agg`, `runHyp_F3_loop_sum`
from `RunHypF3Loop`, `runHyp_F3_ptr_arg` and `runHyp_F3_call_struct` from `RunHypF3CallWire`,
`runHyp_s0_fidelity_flags23` from `RunHypF3Flags23`),
and the F3fr run hypotheses of `uninit_load` (`runHyp_F3_uninit_load` from `RunHypF3Uninit`),
so their `agree_` take no `hrun`. Every other `agree_X` still takes its run hypotheses (`hrun`) as
an honest premise.

Pairs (13): array_gep (i32 33), call_struct (93), loop_sum (10), oob_ub (UB), partial_write
(513), ptr_arg (20), pun (86), store_load (42), struct_field (5), struct_roundtrip (42),
uninit_load (0, F3fr), vec_mem (8) and the corpus program `stage0/fidelity/flags23.ll` (11).
The 12 `F3_` programs are in `data/p3d-programs/F3/` with their dumps; flags23 runs on the corpus
file under `third_party/`, and its dump is in `data/vellvm-ocaml/`.
Each observation is the recorded Vellvm run (the TSV's obs column, `Equiv.Examples.P3dF3`).

`vstep` evaluates expressions with `veval` at default transparency. The dsimproc `vagg` (as in
`ExamplesRunF2`) reduces the closed aggregate operations. The memory reader
`memory_bytes_to_dvalue` is well-founded, so `reduce` leaves it stuck on `Acc.rec`. The aggregate
loads unfold it through its equation lemmas (and `EOU_map_ret`) instead. No `native_decide`.

**Layout.** The shared prefix is in `ExamplesRunF3Prelude`, the per-program declarations other
than `agree_` in `ExamplesRunF3A` (array_gep, call_struct, loop_sum, oob_ub, partial_write,
ptr_arg) and `ExamplesRunF3B` (pun, store_load, struct_field, struct_roundtrip, uninit_load,
vec_mem, flags23), which elaborate in parallel; this file has the 13 `agree_` theorems. All are in
this namespace.
-/

namespace Equiv.Whole.ExamplesRunF3

open Equiv Equiv.Corr Equiv.Whole Vellvm.Numeric Vellvm.Semantics.DynamicValues
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim
open Equiv.Whole.ExamplesRunF1 (agree_of_E1)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

open Equiv.Bridge (PtrMap ValRel)

/-! ## `data/p3d-programs/F3/array_gep.ll` -/

/-- **`array_gep.ll` once `equiv_F3` holds**: LLVM2Lean agrees with Vellvm's observation under every oracle. Its run hypotheses are discharged (`runHyp_F3_array_gep`). -/
theorem agree_F3_array_gep (h : F3Hyp) (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) F3_array_gepObs (ObsL (runL F3_array_gepM 0 (pure []) o)) :=
  agree_of_E1 (h ι _ _ _ inF3_F3_array_gep corrP_F3_array_gep fileOk_F3_array_gep argcFileOk_F3_array_gep scalarParams_F3_array_gep runHyp_F3_array_gep) start_F3_array_gep obs_F3_array_gep o

/-! ## `data/p3d-programs/F3/call_struct.ll` -/

/-- **`call_struct.ll` once `equiv_F3` holds**: LLVM2Lean agrees with Vellvm's observation under every oracle. Its run hypotheses are discharged (`runHyp_F3_call_struct`). -/
theorem agree_F3_call_struct (h : F3Hyp) (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) F3_call_structObs (ObsL (runL F3_call_structM 1 (pure []) o)) :=
  agree_of_E1 (h ι _ _ _ inF3_F3_call_struct corrP_F3_call_struct fileOk_F3_call_struct argcFileOk_F3_call_struct scalarParams_F3_call_struct runHyp_F3_call_struct) start_F3_call_struct obs_F3_call_struct o

/-! ## `data/p3d-programs/F3/loop_sum.ll` -/

/-- **`loop_sum.ll` once `equiv_F3` holds**: LLVM2Lean agrees with Vellvm's observation under every oracle. Its run hypotheses are discharged (`runHyp_F3_loop_sum`). -/
theorem agree_F3_loop_sum (h : F3Hyp) (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) F3_loop_sumObs (ObsL (runL F3_loop_sumM 0 (pure []) o)) :=
  agree_of_E1 (h ι _ _ _ inF3_F3_loop_sum corrP_F3_loop_sum fileOk_F3_loop_sum argcFileOk_F3_loop_sum scalarParams_F3_loop_sum runHyp_F3_loop_sum) start_F3_loop_sum obs_F3_loop_sum o

/-! ## `data/p3d-programs/F3/oob_ub.ll` -/

/-- **`oob_ub.ll` once `equiv_F3` holds, under its run hypotheses**: LLVM2Lean agrees with Vellvm's
observation under every oracle. Boundary case: the load leaves its `alloca`, so `hrun` may be
false here (see the module docstring); it is not part of the per-pair discharge. -/
theorem agree_F3_oob_ub (h : F3Hyp) (hrun : Equiv.Whole.GlueF3.RunHypF3 F3_oob_ubP) (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) F3_oob_ubObs (ObsL (runL F3_oob_ubM 0 (pure []) o)) :=
  agree_of_E1 (h ι _ _ _ inF3_F3_oob_ub corrP_F3_oob_ub fileOk_F3_oob_ub argcFileOk_F3_oob_ub scalarParams_F3_oob_ub hrun) start_F3_oob_ub obs_F3_oob_ub o

/-! ## `data/p3d-programs/F3/partial_write.ll` -/

/-- **`partial_write.ll` once `equiv_F3` holds**: LLVM2Lean agrees with Vellvm's observation under every oracle. Its run hypotheses are discharged (`runHyp_F3_partial_write`). -/
theorem agree_F3_partial_write (h : F3Hyp) (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) F3_partial_writeObs (ObsL (runL F3_partial_writeM 0 (pure []) o)) :=
  agree_of_E1 (h ι _ _ _ inF3_F3_partial_write corrP_F3_partial_write fileOk_F3_partial_write argcFileOk_F3_partial_write scalarParams_F3_partial_write runHyp_F3_partial_write) start_F3_partial_write obs_F3_partial_write o

/-! ## `data/p3d-programs/F3/ptr_arg.ll` -/

/-- **`ptr_arg.ll` once `equiv_F3` holds**: LLVM2Lean agrees with Vellvm's observation under every oracle. Its run hypotheses are discharged (`runHyp_F3_ptr_arg`). -/
theorem agree_F3_ptr_arg (h : F3Hyp) (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) F3_ptr_argObs (ObsL (runL F3_ptr_argM 1 (pure []) o)) :=
  agree_of_E1 (h ι _ _ _ inF3_F3_ptr_arg corrP_F3_ptr_arg fileOk_F3_ptr_arg argcFileOk_F3_ptr_arg scalarParams_F3_ptr_arg runHyp_F3_ptr_arg) start_F3_ptr_arg obs_F3_ptr_arg o

/-! ## `data/p3d-programs/F3/pun.ll` -/

/-- **`pun.ll` once `equiv_F3` holds**: LLVM2Lean agrees with Vellvm's observation under every oracle. Its run hypotheses are discharged (`runHyp_F3_pun`). -/
theorem agree_F3_pun (h : F3Hyp) (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) F3_punObs (ObsL (runL F3_punM 0 (pure []) o)) :=
  agree_of_E1 (h ι _ _ _ inF3_F3_pun corrP_F3_pun fileOk_F3_pun argcFileOk_F3_pun scalarParams_F3_pun runHyp_F3_pun) start_F3_pun obs_F3_pun o

/-! ## `data/p3d-programs/F3/store_load.ll` -/

/-- **`store_load.ll` once `equiv_F3` holds**: LLVM2Lean agrees with Vellvm's observation under every oracle. Its run hypotheses are discharged (`runHyp_F3_store_load`). -/
theorem agree_F3_store_load (h : F3Hyp) (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) F3_store_loadObs (ObsL (runL F3_store_loadM 0 (pure []) o)) :=
  agree_of_E1 (h ι _ _ _ inF3_F3_store_load corrP_F3_store_load fileOk_F3_store_load argcFileOk_F3_store_load scalarParams_F3_store_load runHyp_F3_store_load) start_F3_store_load obs_F3_store_load o

/-! ## `data/p3d-programs/F3/struct_field.ll` -/

/-- **`struct_field.ll` once `equiv_F3` holds**: LLVM2Lean agrees with Vellvm's observation under every oracle. Its run hypotheses are discharged (`runHyp_F3_struct_field`). -/
theorem agree_F3_struct_field (h : F3Hyp) (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) F3_struct_fieldObs (ObsL (runL F3_struct_fieldM 0 (pure []) o)) :=
  agree_of_E1 (h ι _ _ _ inF3_F3_struct_field corrP_F3_struct_field fileOk_F3_struct_field argcFileOk_F3_struct_field scalarParams_F3_struct_field runHyp_F3_struct_field) start_F3_struct_field obs_F3_struct_field o

/-! ## `data/p3d-programs/F3/struct_roundtrip.ll` -/

/-- **`struct_roundtrip.ll` once `equiv_F3` holds**: LLVM2Lean agrees with Vellvm's observation under every oracle. Its run hypotheses are discharged (`runHyp_F3_struct_roundtrip`). -/
theorem agree_F3_struct_roundtrip (h : F3Hyp) (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) F3_struct_roundtripObs (ObsL (runL F3_struct_roundtripM 0 (pure []) o)) :=
  agree_of_E1 (h ι _ _ _ inF3_F3_struct_roundtrip corrP_F3_struct_roundtrip fileOk_F3_struct_roundtrip argcFileOk_F3_struct_roundtrip scalarParams_F3_struct_roundtrip runHyp_F3_struct_roundtrip) start_F3_struct_roundtrip obs_F3_struct_roundtrip o

/-! ## `data/p3d-programs/F3/uninit_load.ll` -/

/-- **`uninit_load.ll` once `equiv_F3fr` holds** (E2: at LLVM2Lean's deterministic oracle). Its run
hypotheses are discharged (`runHyp_F3_uninit_load`). -/
theorem agree_F3_uninit_load (h : F3frHyp) (ι : PtrMap) :
    Agree (RetRel ι) F3_uninit_loadObs (ObsL (runL F3_uninit_loadM 0 (pure []) FVM.Orc.zero)) :=
  agree_of_E2 (h ι _ _ _ inF3fr_F3_uninit_load scalarParams_F3_uninit_load corrP_F3_uninit_load
    fileOk_F3_uninit_load argcFileOk_F3_uninit_load runHyp_F3_uninit_load) start_F3_uninit_load obs_F3_uninit_load

/-! ## `data/p3d-programs/F3/vec_mem.ll` -/

/-- **`vec_mem.ll` once `equiv_F3` holds**: LLVM2Lean agrees with Vellvm's observation under every oracle. Its run hypotheses are discharged (`runHyp_F3_vec_mem`). -/
theorem agree_F3_vec_mem (h : F3Hyp) (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) F3_vec_memObs (ObsL (runL F3_vec_memM 0 (pure []) o)) :=
  agree_of_E1 (h ι _ _ _ inF3_F3_vec_mem corrP_F3_vec_mem fileOk_F3_vec_mem argcFileOk_F3_vec_mem scalarParams_F3_vec_mem runHyp_F3_vec_mem) start_F3_vec_mem obs_F3_vec_mem o

/-! ## `third_party/llvm2lean/corpus/stage0/fidelity/flags23.ll` -/

/-- **`flags23.ll` once `equiv_F3` holds**: LLVM2Lean agrees with Vellvm's observation under every oracle. Its run hypotheses are discharged (`runHyp_s0_fidelity_flags23`). -/
theorem agree_s0_fidelity_flags23 (h : F3Hyp) (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) s0_fidelity_flags23Obs (ObsL (runL s0_fidelity_flags23M 0 (pure []) o)) :=
  agree_of_E1 (h ι _ _ _ inF3_s0_fidelity_flags23 corrP_s0_fidelity_flags23 fileOk_s0_fidelity_flags23 argcFileOk_s0_fidelity_flags23 scalarParams_s0_fidelity_flags23 runHyp_s0_fidelity_flags23) start_s0_fidelity_flags23 obs_s0_fidelity_flags23 o

end Equiv.Whole.ExamplesRunF3
