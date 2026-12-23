import Equiv.Whole.MemBoundSmall
import Equiv.Whole.AccessRangeSmall
import Equiv.Whole.InboundsSmall
import Equiv.Whole.IntrF4VarRun
import Equiv.Whole.E3Examples
import Equiv.Whole.AllocF4Reach

/-!
# The Reach4 audit's instance programs have a real-entry `Reach4` position, and
`gep_oob_inbounds.ll` returns `0` on LLVM2Lean

Each positive witness (`memBound4_mb`, `accessInRange64_ar`, `inboundsInObject4_gin`) quantifies over
every `Reach4` position, so it would also hold if there were none. Here each program gets an
inhabitant from `@main`'s real entry, `BadLogGlobalsReach.reach4_main0_entry` (with every
premise checked by the kernel): `reach4_mb`, `reach4_ar` and `reach4_gin`.
The same holds for G4's instance `IntrRangeReach.intrRange64_var` on `memsetvar.ll`: `reach4_var`.

On `gep_oob_inbounds.ll`, the
mutation of `InboundsInObject4`, LLVM2Lean returns `i32 0` (`gep_ret`, kernel at `Orc.zero`), and so
does Vellvm (`obs_gep`, proved on `runV`, matching `gep_oob_inbounds.vellvm-i.json`). So the premise excludes a program on which the two
semantics agree: the gep's poison is never used. Rule 6 needs only `¬ InboundsInObject4`, which
`not_inboundsInObject4_gep` gives.

G5 (`MallocBound`, `AllocEndVec`) is closed by citation,
since both rule-6 halves already exist; the only new fact is `reach4_small` below.
* `MallocBound`: instance `AllocF4Reach.mallocBound_small` (`mallocsmall.ll`, not vacuous by
  `reach4_small`); mutation `AllocF4Reach.not_mallocBound_big` (`mallocbig.ll`, `malloc(2^63)` at a
  real-entry `Reach4` position).
* `AllocEndVec` (static): instances `UBFreeF4Examples.allocEndVec_stp` and
  `allocEndVec_global_array`; falsifier `UBFreeF4Examples.not_allocEndVec_v3` on `allocend_v3i8.ll`
  (D-0026, the counterexample behind `allocSzOk_lower`).

Standard axioms only.
-/

namespace Equiv.Whole.Reach4Inhabit

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.CFG Vellvm.Syntax.RawIdMaps
open Equiv Equiv.Corr Equiv.Whole
open Equiv.Whole.GlueF4 (Reach4)
set_option autoImplicit false

/-! ## LLVM2Lean's front end on the three instance programs -/

def mbM : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/ubfree/membound_small.ll"
def arM : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/ubfree/accessrange_small.ll"
def ginM : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/ubfree/gep_in_inbounds.ll"

open MemBoundSmall in
set_option maxRecDepth 100000 in
theorem modF4_mb : Equiv.Ops.MemInvInitF4.ModF4 (lower mbP) mbM where
  globals := by rw [lower_mb]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_mb]; decide +kernel
  nodup := by rw [lower_mb]; decide +kernel
  noKernel := by decide +kernel

open AccessRangeSmall in
set_option maxRecDepth 100000 in
theorem modF4_ar : Equiv.Ops.MemInvInitF4.ModF4 (lower arP) arM where
  globals := by rw [lower_ar]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_ar]; decide +kernel
  nodup := by rw [lower_ar]; decide +kernel
  noKernel := by decide +kernel

open InboundsSmall in
set_option maxRecDepth 100000 in
theorem modF4_gin : Equiv.Ops.MemInvInitF4.ModF4 (lower ginP) ginM where
  globals := by rw [lower_gin]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_gin]; decide +kernel
  nodup := by rw [lower_gin]; decide +kernel
  noKernel := by decide +kernel

/-! ## The inhabitants -/

open MemBoundSmall in
set_option maxRecDepth 100000 in
/-- `Reach4 mbP` is inhabited from `@main`'s real entry, so `memBound4_mb` is not vacuous. -/
theorem reach4_mb : ∃ F x, Reach4 mbP F x := by
  obtain ⟨F, x, hR, -⟩ := BadLogGlobalsReach.reach4_main0_entry mbP mbM mbDf mbB0 modF4_mb
    (by rw [lower_mb]; decide +kernel) (by rw [lower_mb]; decide +kernel)
    (by rw [lower_mb]; decide +kernel) (by rw [lower_mb]; decide +kernel)
    (by rw [mb_defs]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold mbDf mbV; rfl) (by unfold mbDf mbV; rfl)
    mb_find
  exact ⟨F, x, hR⟩

open AccessRangeSmall in
set_option maxRecDepth 100000 in
/-- `Reach4 arP` is inhabited from `@main`'s real entry, so `accessInRange64_ar` is not vacuous. -/
theorem reach4_ar : ∃ F x, Reach4 arP F x := by
  obtain ⟨F, x, hR, -⟩ := BadLogGlobalsReach.reach4_main0_entry arP arM arDf arB0 modF4_ar
    (by rw [lower_ar]; decide +kernel) (by rw [lower_ar]; decide +kernel)
    (by rw [lower_ar]; decide +kernel) (by rw [lower_ar]; decide +kernel)
    (by rw [ar_defs]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold arDf arV; rfl) (by unfold arDf arV; rfl)
    ar_find
  exact ⟨F, x, hR⟩

open InboundsSmall in
set_option maxRecDepth 100000 in
/-- `Reach4 ginP` is inhabited from `@main`'s real entry, so `inboundsInObject4_gin` is not
vacuous. -/
theorem reach4_gin : ∃ F x, Reach4 ginP F x := by
  obtain ⟨F, x, hR, -⟩ := BadLogGlobalsReach.reach4_main0_entry ginP ginM ginDf ginB0 modF4_gin
    (by rw [lower_gin]; decide +kernel) (by rw [lower_gin]; decide +kernel)
    (by rw [lower_gin]; decide +kernel) (by rw [lower_gin]; decide +kernel)
    (by rw [gin_defs]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold ginDf ginV; rfl) (by unfold ginDf ginV; rfl)
    gin_find
  exact ⟨F, x, hR⟩

/-! ## `memsetvar.ll`, the `IntrRange64` instance -/

open IntrF4Examples in
set_option maxRecDepth 100000 in
theorem modF4_var : Equiv.Ops.MemInvInitF4.ModF4 (lower varP) varM where
  globals := by rw [lower_var]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_var]; decide +kernel
  nodup := by rw [lower_var]; decide +kernel
  noKernel := by decide +kernel

open IntrF4Examples in
set_option maxRecDepth 100000 in
/-- `Reach4 varP` is inhabited from `@main`'s real entry, so `IntrRangeReach.intrRange64_var` (and
`intrAccessOk_var`) is not vacuous. -/
theorem reach4_var : ∃ F x, Reach4 varP F x := by
  obtain ⟨F, x, hR, -⟩ := BadLogGlobalsReach.reach4_main0_entry varP varM varDf varB0 modF4_var
    (by rw [lower_var]; decide +kernel) (by rw [lower_var]; decide +kernel)
    (by rw [lower_var]; decide +kernel) (by rw [lower_var]; decide +kernel)
    (by rw [lower_var, var_defs]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold varDf varV; rfl) (by unfold varDf varV; rfl)
    var_facts
  exact ⟨F, x, hR⟩

/-! ## `mallocsmall.ll`, the `MallocBound` instance (G5) -/

open AllocF4Examples in
set_option maxRecDepth 100000 in
theorem modF4_small : Equiv.Ops.MemInvInitF4.ModF4 (lower smallP) smallM where
  globals := Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by decide +kernel
  nodup := by decide +kernel
  noKernel := by decide +kernel

open AllocF4Examples in
set_option maxRecDepth 100000 in
/-- `Reach4 smallP` is inhabited from `@main`'s real entry, so `AllocF4Reach.mallocBound_small` is
not vacuous. -/
theorem reach4_small : ∃ F x, Reach4 smallP F x := by
  obtain ⟨F, x, hR, -⟩ := BadLogGlobalsReach.reach4_main0_entry smallP smallM smallDf smallB0
    modF4_small (by decide +kernel) (by rw [small_defs]; decide +kernel)
    (by rw [small_globs]; intro g hg; cases hg) (by rw [small_globs]; intro g hg; cases hg)
    (by rw [small_defs]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; rfl)
    (List.eq_nil_of_length_eq_zero small_args) small_find
  exact ⟨F, x, hR⟩

/-! ## `gep_oob_inbounds.ll` on LLVM2Lean -/

set_option maxRecDepth 100000 in
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Differences.MemKit in
/-- LLVM2Lean at `Orc.zero` on `gep_oob_inbounds.ll`: the out-of-object `inbounds` gep gives
poison, which is never used, and `main` returns `i32 0`, as in Vellvm's recorded run. -/
theorem gep_ret : retOf (Exec.run {} InboundsReach.gepM (Exec.callSetup InboundsReach.gepM 0 [])
    Orc.zero (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 0)) := by decide +kernel

section VSide
open ITree Vellvm.Numeric Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs
open Equiv.Sim
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

open InboundsReach in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- Vellvm's run of `gep_oob_inbounds.ll` returns `i32 0`: the out-of-object `inbounds` gep is a
plain value in Vellvm. With `gep_ret`, both semantics return `0`. -/
theorem obs_gep : ObsV (runV gepP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))) := by
  unfold runV
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [gepP] []))) = gepV from lower_gep, gepV]
  all_goals simp only [ObsV_Tau, ObsV_Ret, and_self]

end VSide

end Equiv.Whole.Reach4Inhabit
