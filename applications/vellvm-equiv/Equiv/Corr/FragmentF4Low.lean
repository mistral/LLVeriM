import Equiv.Corr.FragmentF4
import Equiv.Ops.MemInvInitF4Low

/-!
# `lowBoundD` is `MemInvInitF4.lowBound`

`FragmentF4.lowBoundD` restates `MemInvInitF4.lowBound` without importing it:
`declTab`'s `filter`/`map` gives the same length, and `gcost` is the summand. This module
identifies them, so `InF4D`'s globals clause gives `MemInvInitF4.globalsSmall`, the premise of
`MemInvInitF4.globalsLow_of_small`, for a module with a global (the consumer is
`Reach4.entryBound`). -/

namespace Equiv.Corr

open Vellvm.Syntax.LLVMAst

/-- The two module-size bounds are the same function. -/
theorem lowBoundD_eq (q : VProg) : lowBoundD q = Equiv.Ops.MemInvInitF4.lowBound q := by
  simp only [lowBoundD, Equiv.Ops.MemInvInitF4.lowBound, Equiv.Ops.MainEntryF4.declTab,
    List.length_map]
  rfl

/-- `globalsSmallD` gives `MemInvInitF4.globalsSmall` for a module with a global. -/
theorem globalsSmall_of_globalsSmallD {q : VProg} (h : globalsSmallD q = true)
    (hne : q.m_globals ≠ []) : Equiv.Ops.MemInvInitF4.globalsSmall q = true := by
  unfold Equiv.Ops.MemInvInitF4.globalsSmall
  rw [← lowBoundD_eq]
  exact decide_eq_true (Nat.lt_trans (globalsSmallD_bound h hne) (by decide))

/-- **`InF4D` gives the premise of `MemInvInitF4.globalsLow_of_small`** for a module with a
global (without globals, `GlobalsLow` is vacuous). -/
theorem globalsSmall_of_inF4D {q : VProg} (h : InF4D q) (hne : q.m_globals ≠ []) :
    Equiv.Ops.MemInvInitF4.globalsSmall q = true :=
  globalsSmall_of_globalsSmallD (globalsSmallD_of_inF4D h) hne

end Equiv.Corr
