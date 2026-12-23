import Equiv.Whole.PrefixLockInstrLeg
import Equiv.Whole.UBFreeF4AllocSzOkE

/-!
# allocendvec-refine (lock layer): layer 1 and the program premise under `KeptE`

The lock legs read `Kept` in two places only:

* layer 1, `kept_bad4` / `kept_bad4_sim`: a reachable `Bad4` head is `BadUB4`, outside `BadRange` and
  `BadIntrRange`. It uses `Kept`'s conjuncts 1–5 and 7, never the 6th (`AllocEndVec`).
* the walk's program premise, `allocSzOk_lower hS.1 hKp.2.2.2.2.2.1 : AllocSzOk (lower p)` (legs I and
  L). Under `KeptE` it becomes `AllocSzOkE (lower p)`, which holds for every F4 program
  (`allocSzOkE_lower`, with no `AllocEndVec`).

`kept_bad4E`, `kept_bad4E_sim` and `allocSzOkE_of_setting` are those two places at `KeptE`, for the
`_gen` legs and `prefixLockE_of`.
`kept_bad4E` is `kept_bad4`'s proof on `KeptE`'s conjuncts. Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.PrefixLockKeptE

open Equiv.Whole.RunHypF3 (FTab VPos)
open Equiv.Whole.GlueF4 (withLogG Reach4 Bad4)
open Equiv.Whole.UBFreeF4 (KeptE Setting BadIntrRange)
open Equiv.Whole.UBFreePrefixLockF4 (BadUB4)
open Equiv.Whole.UBFreePrefixLockProofF4 (SimPos badUB4_callers badRange_callers
  badIntrRange_callers)
open Equiv.Whole.PrefixLockInstrLeg (bad4_callers)

set_option autoImplicit false

/-- **Layer 1 under `KeptE`**: `UBFreePrefixLockProofF4.kept_bad4` with `KeptE` for `Kept`. The 6th
conjunct is not used, so the proof is `kept_bad4`'s. -/
theorem kept_bad4E {p : Equiv.Fragment.Prog} (hK : KeptE p) {F : FTab} {x : VPos}
    (hx : Reach4 p F x) (hb : Bad4 (Equiv.Corr.lower p) F x) :
    BadUB4 (Equiv.Corr.lower p) F x ∧
      ¬ Equiv.Whole.RunHypF3.BadRange F (withLogG (Equiv.Corr.lower p) x) ∧
      ¬ BadIntrRange F x := by
  obtain ⟨hIn, hMB, hMa, hAR, hIR, -, hAL⟩ := hK
  have hnr := hAR F x hx
  have hnir := hIR F x hx
  refine ⟨?_, hnr, hnir⟩
  rcases hb with ((hr | he) | hi | ha | hbd) | hc | hm | hp | hia | hf
  · exact absurd hr hnr
  · exact .inl he
  · exact absurd hi (hIn F x hx)
  · exact .inr (.inl ⟨ha, hAL F x hx⟩)
  · exact absurd hbd (hMB F x hx)
  · exact .inr (.inr (.inl hc))
  · exact absurd hm (hMa F x hx)
  · exact .inr (.inr (.inr (.inr (.inr hp))))
  · exact .inr (.inr (.inr (.inl ⟨hia, hnir⟩)))
  · exact .inr (.inr (.inr (.inr (.inl hf))))

/-- `Kept`'s layer 1 is the `KeptE` one (a consistency check: `kept_bad4E ∘ keptE_of_kept`). -/
theorem kept_bad4_of_E {p : Equiv.Fragment.Prog} (hK : Equiv.Whole.UBFreeF4.Kept p) {F : FTab}
    {x : VPos} (hx : Reach4 p F x) (hb : Bad4 (Equiv.Corr.lower p) F x) :
    BadUB4 (Equiv.Corr.lower p) F x ∧
      ¬ Equiv.Whole.RunHypF3.BadRange F (withLogG (Equiv.Corr.lower p) x) ∧
      ¬ BadIntrRange F x :=
  kept_bad4E (Equiv.Whole.UBFreeF4.keptE_of_kept hK) hx hb

/-- **Layer 1 at a lock position under `KeptE`**: `PrefixLockInstrLeg.kept_bad4_sim` with `KeptE`. -/
theorem kept_bad4E_sim {p : Equiv.Fragment.Prog} (hKp : KeptE p) {F : FTab} {x z : VPos}
    (hx : Reach4 p F x) (hs : SimPos F x z) (hb : Bad4 (Equiv.Corr.lower p) F z) :
    BadUB4 (Equiv.Corr.lower p) F z ∧
      ¬ Equiv.Whole.RunHypF3.BadRange F (withLogG (Equiv.Corr.lower p) z) ∧ ¬ BadIntrRange F z := by
  obtain ⟨ht, hst, hl, -⟩ := hs
  obtain ⟨hu, hnr, hnir⟩ := kept_bad4E hKp hx (bad4_callers ht hst hl hb)
  exact ⟨badUB4_callers ht hst hl hu, badRange_callers ht hst hl hnr, badIntrRange_callers ht hst hl hnir⟩

/-- **The E-walk's program premise from the setting**: `AllocSzOkE (lower p)`, the E form of the legs'
`allocSzOk_lower hS.1 hKp.2.2.2.2.2.1`. It needs only `InF4 p` (`Setting`'s first conjunct). -/
theorem allocSzOkE_of_setting {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module} {file : String}
    (hS : Setting p m file) : Equiv.Whole.UBFreeF4AllocEndVecE.AllocSzOkE (Equiv.Corr.lower p) :=
  Equiv.Whole.UBFreeF4AllocSzOkE.allocSzOkE_lower p hS.1

end Equiv.Whole.PrefixLockKeptE
