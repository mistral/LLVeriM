import Equiv.Whole.Reach4EntryBound
import Equiv.Whole.EntryPinF4Examples

/-!
# `Reach4.entryBound` on `global_array.ll` (rule 6)

Program: `data/p3d-programs/F4/global_array.ll` (`EntryPinF4Examples.qG`, `lowBound = 53`).
* **Instance.** `qG` is `InF4D` (`inF4D_G`), so `EntryPinF4.entryBound_small`'s only premise
  besides the pin is met (`hn` is vacuous: `qG` has a global). Every entry state (`VPre qG`) has
  its keys and live bytes below some `B < 2^62` (`entryBound_small_G`), and below
  `entryB qG = max 53 64 = 64` (`entryBound_G`, `entryB_G`); such a state exists (`vpre_G`).
* **Mutation.** A memory with a byte at an address `≥ 64` has no such `B ≤ 64`
  (`not_keysLt_far_G`). The pin itself is tighter (`not_entryPin4_far_G`, at `53`).
* Real `Reach4` positions with and without globals, and the `hn` mutation: `Reach4EntryBoundRule6`.

`#print axioms entryBound_small_G entryBound_G not_keysLt_far_G`: propext, Classical.choice,
Quot.sound (or fewer).
-/

namespace Equiv.Whole.Reach4EntryBoundExamples

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Equiv.Bridge Equiv.Ops Equiv.Ops.LiveBound Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitMain
open Equiv.Ops.MemInvInitF4 Equiv.Ops.MainEntryF4Examples Equiv.Ops.MemInvInitF4Examples
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV
open Equiv.Whole.EntryPinF4Examples Equiv.Whole.GlueF4

theorem inF4D_G : Equiv.Corr.InF4D qG := by unfold qG; decide +kernel

theorem entryB_G : entryB qG = 64 := by
  have h : qG.m_definitions.length + qG.m_declarations.length + qG.m_globals.length = 2 := by
    decide +kernel
  unfold entryB; rw [lowBound_G]; omega

theorem entryPinF4_G {s0 : FusedS} (hV : VPre qG s0) : EntryPinF4 qG s0 := .inr ⟨entryPin4_G hV, hV⟩

/-- **Instance**: every entry state of `global_array.ll` is below `2^62` by `InF4D` alone. -/
theorem entryBound_small_G {s0 : FusedS} (hV : VPre qG s0) :
    ∃ B, B < 2 ^ 62 ∧ KeysLt (Equiv.Ops.memV s0.1) B ∧ Equiv.Ops.LiveBound.VLive s0.1 < B :=
  (entryPinF4_G hV).entryBound_small inF4D_G (fun h => absurd h (by decide +kernel))

/-- **Instance**: and below `entryB qG = max 53 (16 · 4) = 64`. -/
theorem entryBound_G {s0 : FusedS} (hV : VPre qG s0) :
    ∃ B, B ≤ 64 ∧ KeysLt (Equiv.Ops.memV s0.1) B ∧ Equiv.Ops.LiveBound.VLive s0.1 < B := by
  have := (entryPinF4_G hV).entryBound
  rwa [entryB_G] at this

/-- **Mutation**: a memory with a byte at an address `≥ 64` is not below `entryB qG = 64`, so no
`B ≤ 64` of `entryBound_G` bounds it. -/
theorem not_keysLt_far_G {s0 : FusedS} (z : Z) {b}
    (hz : Vellvm.Semantics.Implementations.Memory.read_byte_raw_mem (Equiv.Ops.memV s0.1) z = some b)
    (hfar : 64 ≤ z.toInt) : ¬ ∃ B, B ≤ 64 ∧ KeysLt (Equiv.Ops.memV s0.1) B :=
  fun ⟨B, hB, h⟩ => not_keysLt_far z hz (by omega) (h.mono hB)

end Equiv.Whole.Reach4EntryBoundExamples
