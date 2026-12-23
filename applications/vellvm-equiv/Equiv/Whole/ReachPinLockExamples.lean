import Equiv.Whole.ReachPinLock
import Equiv.Whole.PutsF4Global

/-!
# Rule 6 for `ReachPinLock.reach4_entryLock`

**Instance** (`entryLock_global`): on `putsglobal.ll` (`@main` calls `puts(@s)` on a global string),
the `Reach4` entry of `PutsF4Global.reach4_global_entry` gets the lock's entry pair: an entry `x0`
`VSteps4`-before it, `R_F4` at its genv, and LLVM2Lean's run of `main` from `restL` of that pair.
All premises (`Setting`, `CorrWith` with the checker's witnesses, `startL`) are proved here, so the
lemma's hypotheses hold together on a real program.

The mutation side is the pin's own: `EntryPinReal.not_pinF4_argv`/`not_pinF4_empty`/`not_pinF4_d9`
exclude every entry the lock does not relate.
-/

namespace Equiv.Whole.ReachPinLockExamples

open Equiv.Corr Equiv.Whole.PutsF4Examples

set_option autoImplicit false

/-- The checker's witnesses for `putsglobal.ll`. -/
def globalW : List FnWit :=
  match inferWits globalV globalM with
  | .ok ws => ws
  | .error _ => []

theorem corrWith_global : CorrWith globalW (lower globalP) globalM := by
  rw [lower_global]
  exact corrWith?_sound (by
    have h : (corrWith? globalW globalV globalM).toBool = true := by decide +kernel
    revert h; cases corrWith? globalW globalV globalM <;> simp [Except.toBool])

theorem setting_global : Equiv.Whole.UBFreeF4.Setting globalP globalM "putsglobal.ll" :=
  ⟨inF4_global, by decide +kernel, corrP_global, by unfold FileOk; decide +kernel,
    GlueF3.argcFileOk_of_main0 (f := 0) (fn := globalM.funcs[0]) _ (by decide +kernel) (by rfl)
      (by rfl)⟩

theorem start_global : startL globalM "putsglobal.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := globalM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-- **Instance**: `reach4_entryLock` on `putsglobal.ll`'s `Reach4` entry, every premise discharged. -/
theorem entryLock_global (o : FVM.Orc) : ∃ F x, GlueF4.Reach4 globalP F x ∧
    ∃ x0 μ0 cv0 cl0, GlueF4.VSteps4 (lower globalP) F x0 x ∧
      Equiv.Whole.RelF4.R_F4 (lower globalP) globalW globalM F x.st.2.2 o μ0 x0 cv0 cl0 := by
  obtain ⟨F, x, -, hx, -, -⟩ := Equiv.Whole.PutsF4Examples.reach4_global_entry
  obtain ⟨x0, μ0, cv0, cl0, hs, hR, -⟩ :=
    Equiv.Whole.ReachPinLock.reach4_entryLock setting_global corrWith_global start_global o hx
  exact ⟨F, x, hx, x0, μ0, cv0, cl0, hs, hR⟩

end Equiv.Whole.ReachPinLockExamples
