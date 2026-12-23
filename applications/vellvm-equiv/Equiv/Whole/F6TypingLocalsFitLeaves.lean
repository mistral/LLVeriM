import Equiv.Whole.F6TypingLocalsFitProof
import Equiv.Whole.F6TypingLocalsFitMine
import Equiv.Whole.F6TypingLocalsFitCallEntry
import Equiv.Whole.F6TypingLocalsFitRet
import Equiv.Whole.F6TypingLocalsFitInstr
import Equiv.Whole.F6TypingLoadFits
import Equiv.Whole.F6TypingLocalsFitPhi
import Equiv.Whole.F6TypingRetEval
import Equiv.Whole.F6TypingRetVoid
import Equiv.Whole.F6TypingLibRes

/-!
# `frmTyped_reach6` and `localsFit_reach6`

`localsFit_of_pieces` (F6TypingLocalsFitProof) gives `localsFit_of_leaves_stmt` from the six step
pieces, all proved: `instrStepFits`, `callEntryFits`, `retStepFits`, and `entryFits`, `jumpStepFits`
and `libStepFits` (F6TypingLocalsFitMine). The five leaves are proved too: `loadFitsLeaf`, `retEval`,
`phiRunLeaf`, `libResultLeaf` and `retVoid`. So both run statements hold with no premise beyond their
own.

Rule 6: `frmTyped_callchain_entry` is the instance (F6TypingLocalsFitCex) and
`not_localsFit_reach6_noCorr` the mutation (without `CorrP` the statement is false on
`dup_local.ll`). Each piece and leaf has its own pair in its examples file.
-/

namespace Equiv.Whole.F6Typing

/-- **Stage 1**: the two run statements from the five leaves. -/
theorem localsFit_of_leaves : localsFit_of_leaves_stmt :=
  localsFit_of_pieces instrStepFits callEntryFits retStepFits entryFits jumpStepFits libStepFits

/-- **`frmTyped_reach6_stmt`**: along `Reach6` of an F4/F5 program with `CorrP` and `TyOkD`, the
top frame belongs to a live definition, sits at a reachable block and its locals fit. -/
theorem frmTyped_reach6 : frmTyped_reach6_stmt :=
  (localsFit_of_leaves loadFitsLeaf retEval phiRunLeaf libResultLeaf retVoid).1

/-- **`localsFit_reach6_stmt`**: along `Reach6`, every frame's locals fit its definition's types. -/
theorem localsFit_reach6 : localsFit_reach6_stmt :=
  (localsFit_of_leaves loadFitsLeaf retEval phiRunLeaf libResultLeaf retVoid).2

end Equiv.Whole.F6Typing
