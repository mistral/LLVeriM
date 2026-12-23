import FVM.Core.Memory.Prog

/-!
# Cut maps from their functional part

A body's cut map (`runBM`'s invariant at each cut point) is mostly mechanical: the facts on the
state that every block keeps (the bounds of the data a loop reads, the facts on the rest of the
state, an access policy's facts) and the owned resource are the same at every label. What differs
from label to label is the functional part: the variables, their bounds and what they hold (an index
below the length, an accumulator equal to the sum of the prefix the index has passed).

`cutOf F G R` builds the cut map from the three (docs: memory layer, "The symbolic executor"). The
author writes `F` label by label: at each label, the functional part with a hole `K` for the rest,
placed where the label's facts end, usually under its existentials
(`fun K => ∃ c i, ρ = … ∧ i < n ∧ K`), and `False` at the labels that are not cut points. The proof gives `G` and `R` (say, the facts
on the state that a reader of an array needs, and the array it owns), and `cutOf` fills the hole
with `G s ∧ R r`. So a label's cut has the shape of a cut written by hand, and the walk, given
`cutOf` and `F` to unfold (`lvcgen [cutOf, …]`), names the witnesses after the binders.
`LTriple.of_cutOf_false` closes the labels where `F` is `False`.
-/

namespace FVM.Memory

open FVM.SemM MemModel MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E J : Type}

/-- **A cut map from its parts**: at `j`, the functional part `F j` with its hole filled by the
facts `G` on the state that every block keeps and the owned resource `R`. -/
def cutOf (F : J → Prop → Prop) (G : σ → Prop) (R : MProp Blk Loc Cell Info) :
    J → SAssn Blk Loc Cell Info σ E :=
  fun j _ s _ r => F j (G s ∧ R r)

/-- **A label that is no cut point**: its functional part is `False`, whatever fills the hole. -/
theorem LTriple.of_cutOf_false {L : Lens σ μ} {α : Type} {x : SemM ε σ E α}
    {F : J → Prop → Prop} {G : σ → Prop} {R : MProp Blk Loc Cell Info} {j : J}
    {Q : α → SAssn Blk Loc Cell Info σ E} {QE : SEAssn Blk Loc Cell Info ε σ E} {D : DivPost E}
    (hF : ∀ K, ¬ F j K) : LTriple L x (cutOf F G R j) Q QE D :=
  LTriple.of_false fun _ _ _ _ h => hF _ h

end FVM.Memory
