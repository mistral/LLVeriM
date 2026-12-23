import Equiv.Whole.RelF6ReadersAALiftReached
import Equiv.Whole.AALinksF0Load

/-!
# The reached relocated load, closed at the definition

`RelF6ReadersAALiftReached.msi2_relocLoad_F0` shows `LoadLinkHead`'s premises and conclusion at one
reached head of `mut_slot_intload2.ll` at the glue's table `F0 msi2P`. This file closes the loop:
the definition itself, `LoadLinkHead (relocR msi2P (F0 msi2P)) msi2P (F0 msi2P)`, holds there through
the universally quantified producer `AALinksF0Load.loadLinkHead_RA` (`RA p` is by definition
`relocR p (F0 p)`, `GlueF6AALeavesRA.RA_eq`), and its `R` is non-empty at a reached head
(`msi2_relocLoad_F0`), so the instance is not vacuous.
-/

namespace Equiv.Whole.RelF6.ReadersAALiftReached

/-- **The load link at `msi2P`**: `LoadLinkHead` at `R := relocR msi2P (F0 msi2P)` and the glue's
table, by `AALinksF0Load.loadLinkHead_RA` at `inF6_msi2`. -/
theorem msi2_loadLinkHead_F0 :
    Equiv.Whole.RelF6.ReadersAALift.LoadLinkHead
      (Equiv.Whole.RelocTestAA.relocR msi2P (Equiv.Whole.F6EntryF0.F0 msi2P)) msi2P
      (Equiv.Whole.F6EntryF0.F0 msi2P) :=
  Equiv.Whole.AALinksF0Load.loadLinkHead_RA inF6_msi2

end Equiv.Whole.RelF6.ReadersAALiftReached
