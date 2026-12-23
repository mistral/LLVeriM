import Equiv.Whole.Reach4EntryBound
import Equiv.Whole.PutsF4Global
import Equiv.Whole.PutsDefF4

/-!
# Rule 6 for `Reach4.entryBound_small` at real positions

Complements `Reach4EntryBoundExamples` (entry states of `global_array.ll`) with `Reach4` positions
of Vellvm's real runs, one per alternative of `EntryPinF4`:
* **With a global** (`entryBound_global`): `putsglobal.ll` (`@s`), at main's `call @puts(@s)` head
  (`PutsF4Examples.reach4_global_entry`, `.inr` pin, `EntryPin4`). `hn` is vacuous.
* **Without globals** (`entryBound_pd`): `puts_defined.ll`, at `@puts`'s entry after the real call
  (`PutsDefF4.reach4_pd`, `.inl` pin, F3's `EntryPin`). `hn` holds by evaluation.
  Both programs are `InF4D` by kernel evaluation.
* **Mutation of the premise** (`globalsSmallD_not_hn`): without globals and with `2^58`
  definitions, `InF4D`'s globals clause `globalsSmallD` holds and `hn` fails, so `hn` is not
  implied by the globals clause.

`#print axioms entryBound_global entryBound_pd globalsSmallD_not_hn`: propext, Classical.choice,
Quot.sound (or fewer).
-/

open Vellvm.Syntax.CFG Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Equiv Equiv.Corr Equiv.Whole

namespace Equiv.Whole.Reach4EntryBoundRule6

open Equiv.Whole.GlueF4 (Reach4 KeysLt)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

theorem inF4D_global : InF4D (lower PutsF4Examples.globalP) := by
  rw [PutsF4Examples.lower_global]; decide +kernel

theorem hn_global : (lower PutsF4Examples.globalP).m_globals = [] →
    16 * (2 + (lower PutsF4Examples.globalP).m_definitions.length +
      (lower PutsF4Examples.globalP).m_declarations.length) < 2 ^ 62 := by
  rw [PutsF4Examples.lower_global]; decide +kernel

theorem inF4D_pd : InF4D (lower PutsDefF4.pdP) := by
  rw [PutsDefF4.lower_pd]; decide +kernel

theorem hn_pd : (lower PutsDefF4.pdP).m_globals = [] →
    16 * (2 + (lower PutsDefF4.pdP).m_definitions.length +
      (lower PutsDefF4.pdP).m_declarations.length) < 2 ^ 62 := by
  rw [PutsDefF4.lower_pd]; decide +kernel

/-- **Instance with a global**: on `putsglobal.ll` (global `@s`), the `Reach4` position at main's
`call @puts(@s)` head (Vellvm's real run) starts from an entry state whose keys and live bytes are
below some `B < 2^62` (`Reach4.entryBound_small`, `.inr` case). -/
theorem entryBound_global : ∃ F x, Reach4 PutsF4Examples.globalP F x ∧
    ∃ fv a s0 x0, Equiv.Whole.RunHypF3.VMainEntry (lower PutsF4Examples.globalP) F fv a s0 x0 ∧
      GlueF4.VSteps4 (lower PutsF4Examples.globalP) F x0 x ∧
      GlueF4.GenvPin (lower PutsF4Examples.globalP) s0 ∧
      ∃ B, B < 2 ^ 62 ∧ KeysLt (Equiv.Ops.memV s0.1) B ∧ Equiv.Ops.LiveBound.VLive s0.1 < B := by
  obtain ⟨F, x, -, h, -, -⟩ := PutsF4Examples.reach4_global_entry
  exact ⟨F, x, h, GlueF4.Reach4.entryBound_small h inF4D_global hn_global⟩

/-- **Instance without globals**: on `puts_defined.ll` (no global, no declaration), the `Reach4`
position at `@puts`'s entry after the real call has the bound (`Reach4.entryBound_small`, `.inl`
case: F3's `EntryPin`, with `hn` by evaluation). -/
theorem entryBound_pd : ∃ F y, Reach4 PutsDefF4.pdP F y ∧
    ∃ fv a s0 x0, Equiv.Whole.RunHypF3.VMainEntry (lower PutsDefF4.pdP) F fv a s0 x0 ∧
      GlueF4.VSteps4 (lower PutsDefF4.pdP) F x0 y ∧ GlueF4.GenvPin (lower PutsDefF4.pdP) s0 ∧
      ∃ B, B < 2 ^ 62 ∧ KeysLt (Equiv.Ops.memV s0.1) B ∧ Equiv.Ops.LiveBound.VLive s0.1 < B := by
  obtain ⟨F, -, y, -, -, -, -, -, -, h, -⟩ := PutsDefF4.reach4_pd
  exact ⟨F, y, h, GlueF4.Reach4.entryBound_small h inF4D_pd hn_pd⟩

/-- **Mutation (premise `hn`)**: a module without globals and with at least `2^58` definitions
passes `InF4D`'s globals clause (`globalsSmallD`, through its `isEmpty` disjunct) but fails `hn`.
So `entryBound_small`'s `hn` is not implied by the globals clause. -/
theorem globalsSmallD_not_hn {q : VProg} (hg : q.m_globals = [])
    (hd : 2 ^ 58 ≤ q.m_definitions.length) :
    globalsSmallD q = true ∧
      ¬ (16 * (2 + q.m_definitions.length + q.m_declarations.length) < 2 ^ 62) := by
  refine ⟨by unfold globalsSmallD; rw [hg]; rfl, ?_⟩
  omega

end Equiv.Whole.Reach4EntryBoundRule6
