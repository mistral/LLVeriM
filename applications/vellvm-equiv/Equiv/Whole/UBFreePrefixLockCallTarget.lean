import Equiv.Whole.EntryPinReal
import Equiv.Whole.HniFX
import Equiv.Whole.BaFX
import Equiv.Whole.VNormRunner

/-!
# The callee of a call is fixed by `fv`

Two
`VStep.call` steps with the same function value `fv` enter the same `entryFrm`, i.e. the definition
`dfg` and its entry block `b0` that `VStep.call` picks for `fv` are unique. `VNormRunner.call_target_unique`
proves this from two premises on the global environment; this file discharges both at every
`Reach4` position of an F4 program:

* **`hnd`** (definition names distinct): `ModF4.nodup` (`modF4_of_inF4`), a sublist.
* **`hinj`** (distinct definitions bound to distinct values): `EntryPinReal.genvInj_of_vpre` at the
  entry state `s0`, which `Reach4.pin` pins to `VPre`; the environment is the entry's along the run
  (`Reach4.genv_eq`).

Results: `defNames_nodup`, `genvInj_reach4` (the `hinj` premise at `x.st.2.2`),
`call_target_unique_reach4` (`dfg = dfg' ∧ b0 = b0'`) and `call_entry_unique_reach4` (the same
`entryFrm`, at any `va`). Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.UBFreePrefixLockCallTarget

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Syntax.RawIdMaps
open Equiv.Whole.RunHypF3 (FTab VPos entryFrm)
open Equiv.Whole.GlueF4 (Reach4)
open Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-- The definitions' names of an F4 module are distinct (`ModF4.nodup`). -/
theorem defNames_nodup {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module}
    (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m) :
    ((Equiv.Corr.lower p).m_definitions.map fun d => dc_name (df_prototype d)).Nodup := by
  have h := (Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc).nodup
  have h1 := List.Nodup.sublist (List.sublist_append_left _ _) h
  rw [List.map_append] at h1
  have h2 := List.Nodup.sublist (List.sublist_append_right _ _) h1
  simpa [List.map_map, Function.comp_def] using h2

/-- **`hinj` at every `Reach4` position**: two definitions bound to the same value in the current
global environment have the same name. -/
theorem genvInj_reach4 {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module}
    (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m) {F : FTab} {x : VPos}
    (hx : Reach4 p F x) :
    ∀ d ∈ (Equiv.Corr.lower p).m_definitions, ∀ d' ∈ (Equiv.Corr.lower p).m_definitions, ∀ v,
      Maps.lookup (dc_name (df_prototype d)) x.st.2.2 = some v →
      Maps.lookup (dc_name (df_prototype d')) x.st.2.2 = some v →
      dc_name (df_prototype d) = dc_name (df_prototype d') := by
  obtain ⟨fv, a, s0, x0, -, he, hs, -, -, -, hP⟩ := hx
  have hg : x.st.2.2 = s0.2.2 := hs.genv_eq.trans (Equiv.Whole.GlueF4.vMainEntry_genv_eq he)
  obtain ⟨df, -, -, -, -, -, -, hmain, hn, -⟩ := he
  have hinj := Equiv.Whole.EntryPinReal.genvInj_of_vpre hp hc (Equiv.Whole.BaFX.mcfg_ba_F4 p hp)
    (Equiv.Whole.HniFX.hni_of_F4 p hp) hmain hn hP.1
  rw [hg]
  exact hinj

/-- At a `Reach4` position of an F4 program, the definition and entry
block that a call of `fv` enters are unique (`VNormRunner.call_target_unique` with `hnd` and `hinj`
discharged). The premises are those of `VStep.call` at `x`. -/
theorem call_target_unique_reach4 {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module}
    (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m) {F : FTab} {x : VPos}
    (hx : Reach4 p F x) {fv : dvalue} {dfg dfg' : definition dtyp (cfg dtyp)} {b0 b0' : block dtyp}
    (hd : dfg ∈ (Equiv.Corr.lower p).m_definitions) (hd' : dfg' ∈ (Equiv.Corr.lower p).m_definitions)
    (hl : Maps.lookup (dc_name (df_prototype dfg)) x.st.2.2 = some fv)
    (hl' : Maps.lookup (dc_name (df_prototype dfg')) x.st.2.2 = some fv)
    (hb : RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0)
    (hb' : RM.find (init (df_instrs dfg')) (ocfg_map (blks (df_instrs dfg'))) = some b0') :
    dfg = dfg' ∧ b0 = b0' :=
  Equiv.Whole.VNormRunner.call_target_unique (defNames_nodup hp hc) (genvInj_reach4 hp hc hx)
    hd hd' hl hl' hb hb'

/-- The same: two call steps from a `Reach4` position with the same `fv`
enter the same `entryFrm` (for any varargs pointer `va`). -/
theorem call_entry_unique_reach4 {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module}
    (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m) {F : FTab} {x : VPos}
    (hx : Reach4 p F x) {fv : dvalue} {dfg dfg' : definition dtyp (cfg dtyp)} {b0 b0' : block dtyp}
    (hd : dfg ∈ (Equiv.Corr.lower p).m_definitions) (hd' : dfg' ∈ (Equiv.Corr.lower p).m_definitions)
    (hl : Maps.lookup (dc_name (df_prototype dfg)) x.st.2.2 = some fv)
    (hl' : Maps.lookup (dc_name (df_prototype dfg')) x.st.2.2 = some fv)
    (hb : RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0)
    (hb' : RM.find (init (df_instrs dfg')) (ocfg_map (blks (df_instrs dfg'))) = some b0')
    (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr) :
    entryFrm dfg b0 va = entryFrm dfg' b0' va := by
  obtain ⟨rfl, rfl⟩ := call_target_unique_reach4 hp hc hx hd hd' hl hl' hb hb'
  rfl

end Equiv.Whole.UBFreePrefixLockCallTarget
