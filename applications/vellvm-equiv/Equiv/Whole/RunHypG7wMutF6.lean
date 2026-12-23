import Equiv.Whole.RunHypG7wLateRestF6
import Equiv.Whole.F6PtrMixRun

/-!
# Rule 6 for `runHypF6_g7w`: a sibling program with a 4-byte `memcpy` fails `RunHypF6`

`RunHypG7wLateRestF6.runHypF6_g7w : RunHypF6 g7wP` is the instance. Its `NoPtrMix` conjunct uses
`G7wFacts`' `k = 8` clause: at the reached `%q = load ptr, ptr %h`, `%h`'s 8 bytes are one pointer's
bytes in order, because the second `llvm.memcpy` copies all 8 bytes of `@gd`
(`RunHypG7wFactsF6.not_badPtrMix_g7w`, `RunHypG7wLateRestF6`'s `HBytes`).

The mutation is a sibling program where the same clause (`NoPtrMix`: a 4-byte `llvm.memcpy` into a
pointer slot) fires at a reached head. It is not a literal 4-byte variant of `g7w_memcpy.ll`.
`foreign_int.ll` stores two pointers into two 8-byte stack slots, copies 4 bytes from one slot to the
other with `llvm.memcpy` (no global, `malloc` or `inttoptr`), and then runs `load ptr` from the
destination. On Vellvm's own run, `F6PtrMixRun.foreign_int_reach_bad` reaches that `load` and shows
that the 8 bytes under its `ptr` leaf are not one pointer's bytes in order: bytes 0–3 are the source
pointer's and bytes 4–7 stay the destination's old pointer's. That is a `BadPtrMix` at a reached head
(past the entry), so this program's `RunHypF6` fails on the conjunct that the `k = 8` clause
discharges for `g7w_memcpy.ll`. (A literal 4-byte copy in `g7w_memcpy.ll` would leave `%h`'s bytes
4–7 as the fresh `malloc` block's contents, a different byte mix.)

* `g7w_rule6`: `RunHypF6 g7wP` and `¬ RunHypF6 foreign_intP`. The negation comes from a reached
  `BadPtrMix` head.

No new run lemma: the reach is `foreign_int_reach_bad`'s. Standard axioms only.
-/

namespace Equiv.Whole.RunHypG7wMutF6
open Equiv Equiv.Whole Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus
open Equiv.Whole.MemIntrReachedF6
set_option autoImplicit false

/-- **`RunHypF6` fails on the sibling program with a 4-byte `memcpy`**: `foreign_int.ll`'s reached `load ptr` is a
`BadPtrMix` (`F6PtrMixRun.foreign_int_reach_bad`), against `RunHypF6`'s `NoPtrMix` conjunct. -/
theorem not_runHypF6_foreign_int : ¬ RunHypF6 foreign_intP := fun h =>
  Equiv.Whole.F6PtrMixRun.not_noPtrMix_foreign_int h.2.2.2.2.2.2.1

/-- **Rule 6 for `runHypF6_g7w`**: the instance (`g7w_memcpy.ll`, an 8-byte copy before the
`load ptr`), and the failure on the sibling program `foreign_int.ll` (a 4-byte copy into a pointer slot), at a reached `load ptr` head whose bytes are
not one pointer's bytes in order. -/
theorem g7w_rule6 : RunHypF6 g7wP ∧
    (∃ F x, Reach6 foreign_intP F x ∧ BadPtrMix F x) ∧ ¬ RunHypF6 foreign_intP :=
  ⟨Equiv.Whole.RunHypG7wLateRestF6.runHypF6_g7w, Equiv.Whole.F6PtrMixRun.foreign_int_reach_bad,
    not_runHypF6_foreign_int⟩

end Equiv.Whole.RunHypG7wMutF6
