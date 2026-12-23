import Equiv.Whole.StartLink
import Equiv.Whole.StartLinkRelCtl
import Equiv.Whole.StartLinkObsDiv
import Equiv.Whole.StartLinkPieces

/-!
# `e1okLinked_stmt` from `startLink_stmt`

No new hypothesis is needed.
Gate S1 needs a constant of exactly
`e1okLinked_stmt`'s type besides the one of `startLink_stmt`'s type. This module derives the first
from the second, so S1 closes with one line once the closing constant exists:

  `theorem e1okLinked : e1okLinked_stmt := e1okLinked_of_startLink <the startLink_stmt constant>`

Both statements are in `StartLink` (`startLink_stmt`, `e1okLinked_stmt`).

The proof: `E1ok` gives `runV`'s observation `oV` and, for `startL`'s start `(f', args')`,
`Agree (RetRel ι) oV (ObsL (runL m f' args' o'))` at every `LibOk` oracle `o'`. `startLink_stmt` gives
the same start `(f, args)` (so `f' = f`, `args' = args`) and, for every `LibOk` oracle `o` of the linked
run, some `LibOk` oracle `o'` with `ObsSame` linked/unlinked observations. `obsSame_symm` and
`agree_of_obsSame` move `Agree` along that `ObsSame` to the linked run. E2 and E3 are not transferred.
-/

open LLVM2Lean LLVM2Lean.IR FVM

namespace Equiv.Whole.StartLinkE1Ok

/-- **`e1okLinked_stmt` from `startLink_stmt`.** E1ok's `startL` start is the stated result's, and each
linked `LibOk` run is observed as a `runL` run that E1ok's `Agree` covers (`agree_of_obsSame`). -/
theorem e1okLinked_of_startLink (h : StartLink.startLink_stmt) : StartLink.e1okLinked_stmt := by
  intro ι p m file hp hi hc hrun hf hg ha hgd hd hs hE
  obtain ⟨lm, f, args, hl, hst, hT⟩ := h p m file hp hi hc hrun hf hg ha hgd hd hs
  obtain ⟨f', args', hst', oV, hV, hA⟩ := hE
  rw [hst] at hst'
  cases hst'
  refine ⟨lm, hl, oV, hV, fun o hlib => ?_⟩
  obtain ⟨o', hlib', hsame⟩ := hT o hlib
  exact StartLinkRelCtl.agree_of_obsSame (hA o' hlib') (StartLinkObsDiv.obsSame_symm _ _ hsame)

/-- **S1, `e1okLinked_stmt`, closed**: no-binder `StartLinkPieces.startLink : startLink_stmt`
through `e1okLinked_of_startLink`. Exact type. -/
theorem e1okLinked : StartLink.e1okLinked_stmt := e1okLinked_of_startLink StartLinkPieces.startLink

end Equiv.Whole.StartLinkE1Ok
