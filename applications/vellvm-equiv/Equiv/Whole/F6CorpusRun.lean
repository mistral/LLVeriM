import Equiv.Whole.F6Corpus
import Equiv.Whole.E3Examples
import Equiv.Sim.VTactic

/-!
# The f6 corpus: both runners' observed results

For each of the 16 programs `X` (loaded in `F6Corpus`):

- `obs_X : ObsV (runV XP) XObs`: Vellvm's observation, by `vstep`. It returns `1` for
  unnamed/named_ptrtoint, `32` for pun_h_i64, `1` for pun_h_cmp, `2` for dangle_icmp, `1` for addr_reuse,
  `8` for heap_gap, `42` for sir_store_ok, `5` for wild_inbounds and wild_inside, and `7` for
  wild_next. It is UB for dangle_load, dangle_reuse, dangle_stack, sir_store_wrap and wild_const.
- `X_run0` / `runL_X_0` (`Orc.zero`) and `X_runo` / `runL_X_o` (the README's oracle list): LLVM2Lean's
  quiet run and its `ObsL`. This is given where it returns, as in `E3Examples`. Notably, pun_h_i64 is
  `16` at `Orc.zero` but `32` at `[32,24,0,48]`, which is ¬E2. addr_reuse is `0` at `Orc.zero` but `1`
  at its list. heap_gap is `16`, against Vellvm's `8`. sir_store_wrap returns `42`, where Vellvm is UB.

After malloc, free and malloc (dangle_reuse, addr_reuse), Vellvm's next key is a `maxKey?` over
an erased map. `vstep` has no `erase` lemma, so the proof reduces that `maxKey?` concretely.
The run facts are statement-independent; `F6Examples`/`F6Mutations` use them. Standard axioms only.
-/

namespace Equiv.Whole.F6Corpus


open Equiv Equiv.Corr Equiv.Whole Vellvm.Numeric Vellvm.Semantics.DynamicValues
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

open Equiv.Whole.ExamplesRunCommon (vagg map_In_const EOU_map_ret)
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
  ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array ExamplesRunCommon.t2d_Struct ExamplesRunCommon.t2d_Vector_I
  ExamplesRunCommon.t2d_FP

set_option linter.unusedSimpArgs false

theorem m2d_ptr (p) :
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue_base
      ([BYTE_Pointer p N0, BYTE_Pointer p (Npos xH), BYTE_Pointer p (Npos xH.xO), BYTE_Pointer p (Npos xH.xI),
        BYTE_Pointer p (Npos xH.xO.xO), BYTE_Pointer p (Npos xH.xO.xI), BYTE_Pointer p (Npos xH.xI.xO),
        BYTE_Pointer p (Npos xH.xI.xI)] : List (dvalue_bv xH.xO.xO.xO)) DTYPE_Pointer
      = Vellvm.Semantics.EOU.raise_ret (DVALUE_Pointer p) := by
  simp [Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue_base, Vellvm.Semantics.MemoryBytes.absorb_pois,
    Vellvm.Semantics.EOU.catch_pois, Vellvm.Semantics.MemoryBytes.memory_bytes_to_pointer,
    Vellvm.Semantics.MemoryBytes.valid_pointer_bytes, Vellvm.Semantics.MemoryBytes.valid_pointer_byte, Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp,
    Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp, Vellvm.Semantics.Implementations.Sizeof.Sizeof_dtyp_base]
  rfl

def unnamed_ptrtointObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 1)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_unnamed_ptrtoint : ObsV (runV unnamed_ptrtointP) unnamed_ptrtointObs := by
  unfold runV unnamed_ptrtointObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [unnamed_ptrtointP] []))) = unnamed_ptrtointV from lower_unnamed_ptrtoint, unnamed_ptrtointV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind, id_eq]
  try (erw [m2d_ptr]; show ObsV (id _) _; vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [unnamed_ptrtointP] []))) = unnamed_ptrtointV from lower_unnamed_ptrtoint, unnamed_ptrtointV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind, id_eq])
  all_goals try change ObsV (ITree.Tau _) _
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

def named_ptrtointObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 1)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_named_ptrtoint : ObsV (runV named_ptrtointP) named_ptrtointObs := by
  unfold runV named_ptrtointObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [named_ptrtointP] []))) = named_ptrtointV from lower_named_ptrtoint, named_ptrtointV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind, id_eq]
  try (erw [m2d_ptr]; show ObsV (id _) _; vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [named_ptrtointP] []))) = named_ptrtointV from lower_named_ptrtoint, named_ptrtointV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind, id_eq])
  all_goals try change ObsV (ITree.Tau _) _
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

def pun_h_i64Obs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 32)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_pun_h_i64 : ObsV (runV pun_h_i64P) pun_h_i64Obs := by
  unfold runV pun_h_i64Obs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [pun_h_i64P] []))) = pun_h_i64V from lower_pun_h_i64, pun_h_i64V, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind, id_eq]
  try (erw [m2d_ptr]; show ObsV (id _) _; vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [pun_h_i64P] []))) = pun_h_i64V from lower_pun_h_i64, pun_h_i64V, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind, id_eq])
  all_goals try change ObsV (ITree.Tau _) _
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

def pun_h_cmpObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 1)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_pun_h_cmp : ObsV (runV pun_h_cmpP) pun_h_cmpObs := by
  unfold runV pun_h_cmpObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [pun_h_cmpP] []))) = pun_h_cmpV from lower_pun_h_cmp, pun_h_cmpV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind, id_eq]
  try (erw [m2d_ptr]; show ObsV (id _) _; vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [pun_h_cmpP] []))) = pun_h_cmpV from lower_pun_h_cmp, pun_h_cmpV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind, id_eq])
  all_goals try change ObsV (ITree.Tau _) _
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

def dangle_icmpObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 2)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_dangle_icmp : ObsV (runV dangle_icmpP) dangle_icmpObs := by
  unfold runV dangle_icmpObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [dangle_icmpP] []))) = dangle_icmpV from lower_dangle_icmp, dangle_icmpV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind, id_eq]
  try (erw [m2d_ptr]; show ObsV (id _) _; vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [dangle_icmpP] []))) = dangle_icmpV from lower_dangle_icmp, dangle_icmpV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind, id_eq])
  all_goals try change ObsV (ITree.Tau _) _
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

def dangle_loadObs : Obs dvalue := .fin {} .ub

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_dangle_load : ObsV (runV dangle_loadP) dangle_loadObs := by
  unfold runV dangle_loadObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [dangle_loadP] []))) = dangle_loadV from lower_dangle_load, dangle_loadV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind, id_eq]
  try (erw [m2d_ptr]; show ObsV (id _) _; vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [dangle_loadP] []))) = dangle_loadV from lower_dangle_load, dangle_loadV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind, id_eq])
  all_goals try change ObsV (ITree.Tau _) _
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

def dangle_reuseObs : Obs dvalue := .fin {} .ub

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_dangle_reuse : ObsV (runV dangle_reuseP) dangle_reuseObs := by
  unfold runV dangle_reuseObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [dangle_reuseP] []))) = dangle_reuseV from lower_dangle_reuse, dangle_reuseV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind, id_eq]
  try (erw [m2d_ptr]; show ObsV (id _) _; vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [dangle_reuseP] []))) = dangle_reuseV from lower_dangle_reuse, dangle_reuseV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind, id_eq])
  all_goals try (conv => pattern (Std.TreeMap.maxKey? _); reduce)
  all_goals try simp only [Std.TreeMap.maxKey?, Std.DTreeMap.maxKey?, Std.DTreeMap.Internal.Impl.maxKey?]
  all_goals try (conv => pattern (Z.of_N _); reduce)
  all_goals try simp only [Vellvm.Semantics.Interfaces.IPtr.from_Z, EOU_bind_ret, EOU_pure_eq]
  all_goals try simp only [memS_bind_Mret]
  all_goals try vstep [memM_interp_Mget, memM_interp_Mput, memS_bind_Mret, show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [dangle_reuseP] []))) = dangle_reuseV from lower_dangle_reuse, dangle_reuseV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind, id_eq]
  all_goals try (erw [m2d_ptr]; show ObsV (id _) _; vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [dangle_reuseP] []))) = dangle_reuseV from lower_dangle_reuse, dangle_reuseV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind, id_eq])
  all_goals try change ObsV (ITree.Tau _) _
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

def dangle_stackObs : Obs dvalue := .fin {} .ub

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_dangle_stack : ObsV (runV dangle_stackP) dangle_stackObs := by
  unfold runV dangle_stackObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [dangle_stackP] []))) = dangle_stackV from lower_dangle_stack, dangle_stackV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind, id_eq]
  try (erw [m2d_ptr]; show ObsV (id _) _; vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [dangle_stackP] []))) = dangle_stackV from lower_dangle_stack, dangle_stackV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind, id_eq])
  all_goals try change ObsV (ITree.Tau _) _
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

def addr_reuseObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 1)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_addr_reuse : ObsV (runV addr_reuseP) addr_reuseObs := by
  unfold runV addr_reuseObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [addr_reuseP] []))) = addr_reuseV from lower_addr_reuse, addr_reuseV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind, id_eq]
  try (erw [m2d_ptr]; show ObsV (id _) _; vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [addr_reuseP] []))) = addr_reuseV from lower_addr_reuse, addr_reuseV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind, id_eq])
  all_goals try (conv => pattern (Std.TreeMap.maxKey? _); reduce)
  all_goals try simp only [Std.TreeMap.maxKey?, Std.DTreeMap.maxKey?, Std.DTreeMap.Internal.Impl.maxKey?]
  all_goals try (conv => pattern (Z.of_N _); reduce)
  all_goals try simp only [Vellvm.Semantics.Interfaces.IPtr.from_Z, EOU_bind_ret, EOU_pure_eq]
  all_goals try simp only [memS_bind_Mret]
  all_goals try vstep [memM_interp_Mget, memM_interp_Mput, memS_bind_Mret, show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [addr_reuseP] []))) = addr_reuseV from lower_addr_reuse, addr_reuseV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind, id_eq]
  all_goals try (erw [m2d_ptr]; show ObsV (id _) _; vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [addr_reuseP] []))) = addr_reuseV from lower_addr_reuse, addr_reuseV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind, id_eq])
  all_goals try change ObsV (ITree.Tau _) _
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

def heap_gapObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 8)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_heap_gap : ObsV (runV heap_gapP) heap_gapObs := by
  unfold runV heap_gapObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [heap_gapP] []))) = heap_gapV from lower_heap_gap, heap_gapV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind, id_eq]
  try (erw [m2d_ptr]; show ObsV (id _) _; vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [heap_gapP] []))) = heap_gapV from lower_heap_gap, heap_gapV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind, id_eq])
  all_goals try change ObsV (ITree.Tau _) _
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

def sir_store_okObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 42)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_sir_store_ok : ObsV (runV sir_store_okP) sir_store_okObs := by
  unfold runV sir_store_okObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [sir_store_okP] []))) = sir_store_okV from lower_sir_store_ok, sir_store_okV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind, id_eq]
  try (erw [m2d_ptr]; show ObsV (id _) _; vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [sir_store_okP] []))) = sir_store_okV from lower_sir_store_ok, sir_store_okV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind, id_eq])
  all_goals try change ObsV (ITree.Tau _) _
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

def sir_store_wrapObs : Obs dvalue := .fin {} .ub

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_sir_store_wrap : ObsV (runV sir_store_wrapP) sir_store_wrapObs := by
  unfold runV sir_store_wrapObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [sir_store_wrapP] []))) = sir_store_wrapV from lower_sir_store_wrap, sir_store_wrapV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind, id_eq]
  try (erw [m2d_ptr]; show ObsV (id _) _; vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [sir_store_wrapP] []))) = sir_store_wrapV from lower_sir_store_wrap, sir_store_wrapV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind, id_eq])
  all_goals try change ObsV (ITree.Tau _) _
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

def wild_inboundsObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 5)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_wild_inbounds : ObsV (runV wild_inboundsP) wild_inboundsObs := by
  unfold runV wild_inboundsObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [wild_inboundsP] []))) = wild_inboundsV from lower_wild_inbounds, wild_inboundsV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind, id_eq]
  try (erw [m2d_ptr]; show ObsV (id _) _; vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [wild_inboundsP] []))) = wild_inboundsV from lower_wild_inbounds, wild_inboundsV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind, id_eq])
  all_goals try change ObsV (ITree.Tau _) _
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

def wild_insideObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 5)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_wild_inside : ObsV (runV wild_insideP) wild_insideObs := by
  unfold runV wild_insideObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [wild_insideP] []))) = wild_insideV from lower_wild_inside, wild_insideV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind, id_eq]
  try (erw [m2d_ptr]; show ObsV (id _) _; vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [wild_insideP] []))) = wild_insideV from lower_wild_inside, wild_insideV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind, id_eq])
  all_goals try change ObsV (ITree.Tau _) _
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

def wild_nextObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 7)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_wild_next : ObsV (runV wild_nextP) wild_nextObs := by
  unfold runV wild_nextObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [wild_nextP] []))) = wild_nextV from lower_wild_next, wild_nextV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind, id_eq]
  try (erw [m2d_ptr]; show ObsV (id _) _; vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [wild_nextP] []))) = wild_nextV from lower_wild_next, wild_nextV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind, id_eq])
  all_goals try change ObsV (ITree.Tau _) _
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

def wild_constObs : Obs dvalue := .fin {} .ub

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem obs_wild_const : ObsV (runV wild_constP) wild_constObs := by
  unfold runV wild_constObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [wild_constP] []))) = wild_constV from lower_wild_const, wild_constV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind, id_eq]
  try (erw [m2d_ptr]; show ObsV (id _) _; vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [wild_constP] []))) = wild_constV from lower_wild_const, wild_constV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp, ITree.fmap_eq, ITree.map_eq_bind, id_eq])
  all_goals try change ObsV (ITree.Tau _) _
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

section L
open LLVM2Lean FVM LLVM2Lean.IR

theorem named_ptrtoint_run0 : E3Examples.quietRet (Exec.run {} named_ptrtointM (Exec.callSetup named_ptrtointM 0 [])
    Orc.zero (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 1)) := by decide +kernel

theorem runL_named_ptrtoint_0 : ObsL (runL named_ptrtointM 0 (pure []) Orc.zero) = .fin {} (.ret (.int 32 (.val 1))) :=
  E3Examples.ObsL_of_quietRet named_ptrtoint_run0

theorem named_ptrtoint_runo : E3Examples.quietRet (Exec.run {} named_ptrtointM (Exec.callSetup named_ptrtointM 0 [])
    (Orc.ofList [32, 24] []) (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 1)) := by decide +kernel

theorem runL_named_ptrtoint_o : ObsL (runL named_ptrtointM 0 (pure []) (Orc.ofList [32, 24] [])) = .fin {} (.ret (.int 32 (.val 1))) :=
  E3Examples.ObsL_of_quietRet named_ptrtoint_runo

theorem pun_h_i64_run0 : E3Examples.quietRet (Exec.run {} pun_h_i64M (Exec.callSetup pun_h_i64M 0 [])
    Orc.zero (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 16)) := by decide +kernel

theorem runL_pun_h_i64_0 : ObsL (runL pun_h_i64M 0 (pure []) Orc.zero) = .fin {} (.ret (.int 32 (.val 16))) :=
  E3Examples.ObsL_of_quietRet pun_h_i64_run0

theorem pun_h_i64_runo : E3Examples.quietRet (Exec.run {} pun_h_i64M (Exec.callSetup pun_h_i64M 0 [])
    (Orc.ofList [32, 24, 0, 48] []) (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 32)) := by decide +kernel

theorem runL_pun_h_i64_o : ObsL (runL pun_h_i64M 0 (pure []) (Orc.ofList [32, 24, 0, 48] [])) = .fin {} (.ret (.int 32 (.val 32))) :=
  E3Examples.ObsL_of_quietRet pun_h_i64_runo

theorem pun_h_cmp_run0 : E3Examples.quietRet (Exec.run {} pun_h_cmpM (Exec.callSetup pun_h_cmpM 0 [])
    Orc.zero (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 1)) := by decide +kernel

theorem runL_pun_h_cmp_0 : ObsL (runL pun_h_cmpM 0 (pure []) Orc.zero) = .fin {} (.ret (.int 32 (.val 1))) :=
  E3Examples.ObsL_of_quietRet pun_h_cmp_run0

theorem dangle_icmp_run0 : E3Examples.quietRet (Exec.run {} dangle_icmpM (Exec.callSetup dangle_icmpM 0 [])
    Orc.zero (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 2)) := by decide +kernel

theorem runL_dangle_icmp_0 : ObsL (runL dangle_icmpM 0 (pure []) Orc.zero) = .fin {} (.ret (.int 32 (.val 2))) :=
  E3Examples.ObsL_of_quietRet dangle_icmp_run0

theorem addr_reuse_run0 : E3Examples.quietRet (Exec.run {} addr_reuseM (Exec.callSetup addr_reuseM 0 [])
    Orc.zero (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 0)) := by decide +kernel

theorem runL_addr_reuse_0 : ObsL (runL addr_reuseM 0 (pure []) Orc.zero) = .fin {} (.ret (.int 32 (.val 0))) :=
  E3Examples.ObsL_of_quietRet addr_reuse_run0

theorem addr_reuse_runo : E3Examples.quietRet (Exec.run {} addr_reuseM (Exec.callSetup addr_reuseM 0 [])
    (Orc.ofList [24, 0, 0, 0, 0, 48, 0, 48] []) (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 1)) := by decide +kernel

theorem runL_addr_reuse_o : ObsL (runL addr_reuseM 0 (pure []) (Orc.ofList [24, 0, 0, 0, 0, 48, 0, 48] [])) = .fin {} (.ret (.int 32 (.val 1))) :=
  E3Examples.ObsL_of_quietRet addr_reuse_runo

theorem heap_gap_run0 : E3Examples.quietRet (Exec.run {} heap_gapM (Exec.callSetup heap_gapM 0 [])
    Orc.zero (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 16)) := by decide +kernel

theorem runL_heap_gap_0 : ObsL (runL heap_gapM 0 (pure []) Orc.zero) = .fin {} (.ret (.int 32 (.val 16))) :=
  E3Examples.ObsL_of_quietRet heap_gap_run0

theorem sir_store_ok_run0 : E3Examples.quietRet (Exec.run {} sir_store_okM (Exec.callSetup sir_store_okM 0 [])
    Orc.zero (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 42)) := by decide +kernel

theorem runL_sir_store_ok_0 : ObsL (runL sir_store_okM 0 (pure []) Orc.zero) = .fin {} (.ret (.int 32 (.val 42))) :=
  E3Examples.ObsL_of_quietRet sir_store_ok_run0

theorem sir_store_wrap_run0 : E3Examples.quietRet (Exec.run {} sir_store_wrapM (Exec.callSetup sir_store_wrapM 0 [])
    Orc.zero (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 42)) := by decide +kernel

theorem runL_sir_store_wrap_0 : ObsL (runL sir_store_wrapM 0 (pure []) Orc.zero) = .fin {} (.ret (.int 32 (.val 42))) :=
  E3Examples.ObsL_of_quietRet sir_store_wrap_run0

theorem wild_inbounds_run0 : E3Examples.quietRet (Exec.run {} wild_inboundsM (Exec.callSetup wild_inboundsM 0 [])
    Orc.zero (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 5)) := by decide +kernel

theorem runL_wild_inbounds_0 : ObsL (runL wild_inboundsM 0 (pure []) Orc.zero) = .fin {} (.ret (.int 32 (.val 5))) :=
  E3Examples.ObsL_of_quietRet wild_inbounds_run0

theorem wild_inside_run0 : E3Examples.quietRet (Exec.run {} wild_insideM (Exec.callSetup wild_insideM 0 [])
    Orc.zero (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 5)) := by decide +kernel

theorem runL_wild_inside_0 : ObsL (runL wild_insideM 0 (pure []) Orc.zero) = .fin {} (.ret (.int 32 (.val 5))) :=
  E3Examples.ObsL_of_quietRet wild_inside_run0

end L

end Equiv.Whole.F6Corpus
