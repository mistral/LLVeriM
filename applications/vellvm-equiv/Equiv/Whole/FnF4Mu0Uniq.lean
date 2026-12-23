import Equiv.Whole.FnF4Defs

/-!
# Entry maps agree on the global blocks

`FnF4.E1okCall` and `FnF4.equiv_F4_call_mem` each pick an entry map `μ0`
(`FnF4.EntryMap p m o μ0`) by an existential. This file shows that the choice does not matter on the
globals: any two entry maps, at the same oracle or at two different ones, send each global's Vellvm
allocation id to the same block (`i + 1`) at the same base, with the same size (`SS` of its type).
They also have the same padding (`padF4 m`). So the `μ0` of `E1okCall` and the `μ0` of
`equiv_F4_call_mem` can be identified on the globals.

* **`entryMap_globals_agree`**: two entry maps `μ1` (at `o1`) and `μ2` (at `o2`). Global `i` has
  Vellvm pointer `(base, some [aid])` in the call's global environment, and
  `μ1.ι.blockOf aid = μ2.ι.blockOf aid = some (i + 1, base)` and `μ1.size aid = μ2.size aid = SS g_typ`.
  The proof uses no oracle fact: `GlobalsBlk` ties `aid` and `base` to Vellvm's global environment,
  which `VPreCall` pins (`vPreCall_det`), and it ties the block to `i + 1`.
* **`entryMap_pad_eq`**: `μ1.pad = μ2.pad`.
* **`entryMap_same_states`** (same oracle): the two maps' witnesses are the same states. `VPreCall`
  fixes Vellvm's `s0`, and `initModule`'s run at `o` fixes LLVM2Lean's `sL`.
* **`entryMap_mu0_uniq`**: at one oracle, the conjunction of the three.

This is not uniqueness of the whole map. Outside the globals, an entry map may also map other
allocation ids, for example ids of size 0. This file does not claim that those agree.

Rule 6 is in `FnF4Mu0UniqExamples.lean`.
-/

namespace Equiv.Whole.FnF4

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.InterpretationStack Vellvm.Syntax.RawIdMaps
open Equiv.Bridge (MemMap)
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **Two entry maps agree on the global blocks**. This holds at any two oracles.
Global `i` of the lowered program has one Vellvm pointer `(base, some [aid])` at the call's entry
state. Both maps send `aid` to block `i + 1` at `base`, with size `SS` of the global's type. -/
theorem entryMap_globals_agree {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module}
    {o1 o2 : FVM.Orc} {μ1 μ2 : MemMap} (h1 : EntryMap p m o1 μ1) (h2 : EntryMap p m o2 μ2) :
    ∀ (i : Nat) (g : global dtyp), (Equiv.Corr.lower p).m_globals[i]? = some g →
      ∃ (s0 : FusedS) (aid : N) (base : Z), VPreCall (Equiv.Corr.lower p) s0 ∧
        RM.find g.g_ident s0.2.2 = some (DVALUE_Base (DVALUE_Pointer (base, some [aid]))) ∧
        μ1.ι.blockOf aid = some (i + 1, base) ∧ μ2.ι.blockOf aid = some (i + 1, base) ∧
        μ1.size aid = Equiv.Ops.MainEntryF4.SS g.g_typ ∧
        μ2.size aid = Equiv.Ops.MainEntryF4.SS g.g_typ := by
  intro i g hg
  obtain ⟨s1, sL1, hV1, -, -, -, hB1, -⟩ := h1
  obtain ⟨s2, sL2, hV2, -, -, -, hB2, -⟩ := h2
  cases vPreCall_det hV1 hV2
  obtain ⟨aid, base, -, -, hf1, hb1, hs1, -⟩ := hB1 i g hg
  obtain ⟨aid', base', -, -, hf2, hb2, hs2, -⟩ := hB2 i g hg
  rw [hf1] at hf2; cases hf2
  exact ⟨s1, aid, base, hV1, hf1, hb1, hb2, hs1, hs2⟩

/-- **Two entry maps have the same padding**, `padF4 m`. This holds at any two oracles. -/
theorem entryMap_pad_eq {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module}
    {o1 o2 : FVM.Orc} {μ1 μ2 : MemMap} (h1 : EntryMap p m o1 μ1) (h2 : EntryMap p m o2 μ2) :
    μ1.pad = μ2.pad := by
  obtain ⟨-, -, -, -, -, -, -, hp1⟩ := h1
  obtain ⟨-, -, -, -, -, -, -, hp2⟩ := h2
  rw [hp1, hp2]

/-- **At one oracle, two entry maps share their states**: one Vellvm entry state `s0` and one
LLVM2Lean state `sL` after `initModule` witness both maps. -/
theorem entryMap_same_states {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module}
    {o : FVM.Orc} {μ1 μ2 : MemMap} (h1 : EntryMap p m o μ1) (h2 : EntryMap p m o μ2) :
    ∃ (s0 : FusedS) (sL : LLVM2Lean.IR.St), VPreCall (Equiv.Corr.lower p) s0 ∧
      (letI : LLVM2Lean.IR.Who := LLVM2Lean.IR.Who.main;
        (LLVM2Lean.IR.initModule m : LLVM2Lean.IR.M Unit)).run o LLVM2Lean.IR.St.init =
          .ret [] (.ok (), sL) ∧
      Equiv.Ops.MemInv μ1 s0.1 sL.mem ∧ Equiv.Ops.MemInv μ2 s0.1 sL.mem ∧
      Equiv.Ops.MemInvInitF4.GlobalsRel μ1 (Equiv.Corr.lower p) s0.2.2 sL ∧
      Equiv.Ops.MemInvInitF4.GlobalsRel μ2 (Equiv.Corr.lower p) s0.2.2 sL ∧
      Equiv.Ops.MemInvInitF4.GlobalsBlk μ1 (Equiv.Corr.lower p) m s0.2.2 sL.mem ∧
      Equiv.Ops.MemInvInitF4.GlobalsBlk μ2 (Equiv.Corr.lower p) m s0.2.2 sL.mem := by
  obtain ⟨s1, sL1, hV1, hr1, hI1, hG1, hB1, -⟩ := h1
  obtain ⟨s2, sL2, hV2, hr2, hI2, hG2, hB2, -⟩ := h2
  cases vPreCall_det hV1 hV2
  rw [hr1] at hr2
  cases hr2
  exact ⟨s1, sL1, hV1, hr1, hI1, hI2, hG1, hG2, hB1, hB2⟩

/-- **Agreement on the global blocks**: two entry maps at the same oracle `o` agree on the global
blocks (block, base and size of each global's allocation id) and on the padding. Their witness
states are the same. -/
theorem entryMap_mu0_uniq {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module}
    {o : FVM.Orc} {μ1 μ2 : MemMap} (h1 : EntryMap p m o μ1) (h2 : EntryMap p m o μ2) :
    (∀ (i : Nat) (g : global dtyp), (Equiv.Corr.lower p).m_globals[i]? = some g →
      ∃ (s0 : FusedS) (aid : N) (base : Z), VPreCall (Equiv.Corr.lower p) s0 ∧
        RM.find g.g_ident s0.2.2 = some (DVALUE_Base (DVALUE_Pointer (base, some [aid]))) ∧
        μ1.ι.blockOf aid = some (i + 1, base) ∧ μ2.ι.blockOf aid = some (i + 1, base) ∧
        μ1.size aid = Equiv.Ops.MainEntryF4.SS g.g_typ ∧
        μ2.size aid = Equiv.Ops.MainEntryF4.SS g.g_typ) ∧
    μ1.pad = μ2.pad ∧
    ∃ (s0 : FusedS) (sL : LLVM2Lean.IR.St), VPreCall (Equiv.Corr.lower p) s0 ∧
      (letI : LLVM2Lean.IR.Who := LLVM2Lean.IR.Who.main;
        (LLVM2Lean.IR.initModule m : LLVM2Lean.IR.M Unit)).run o LLVM2Lean.IR.St.init =
          .ret [] (.ok (), sL) ∧
      Equiv.Ops.MemInv μ1 s0.1 sL.mem ∧ Equiv.Ops.MemInv μ2 s0.1 sL.mem :=
  ⟨entryMap_globals_agree h1 h2, entryMap_pad_eq h1 h2, by
    obtain ⟨s0, sL, hV, hr, hI1, hI2, -⟩ := entryMap_same_states h1 h2
    exact ⟨s0, sL, hV, hr, hI1, hI2⟩⟩

end Equiv.Whole.FnF4
