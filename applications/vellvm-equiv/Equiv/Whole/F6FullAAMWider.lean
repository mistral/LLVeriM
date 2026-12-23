import Equiv.Whole.F6FullAAConverse

/-!
# The two non-inclusions on `InF6`

`F6FullAAConverse` (`notBadPlaceInit_a8` from `F6FullAAConverseInit`) proves
`RunHypF6 a8P` on `alloca8_mis16.ll`, and from it `converse_alloca8_mis16`,
`runHypF6X_AA_alloca8_mis16` and `alloca8_mis16_wider'`
(`alloca8_mis16_wider` without its premise). This file states the program-level
consequences, unconditionally:

* `runHypF6X_AA_of_runHypF6`: `RunHypF6 p → RunHypF6X (AddrAdmissibleAA p) p`, at every program
  (`F6FullAA.addrAdmissibleAA_of` on clause 2).
* `runHypF6AAM_not_sub_AA`: some `InF6` program satisfies `RunHypF6AAM` and not `RunHypF6AA`.
* `runHypF6_not_sub_AA`: some `InF6` program satisfies `RunHypF6` and not `RunHypF6AA`, the `InF6`
  form of `converse_alloca8_mis16`; on the corpus, the same gap is the
  `aa.after.only_f6f` count.

Both witnesses are `alloca8_mis16.ll`. The `¬ RunHypF6AA` half is
`F6FullAAMExamples.not_noRelocObs_alloca8_mis16`.

`RunHypF6` and `RunHypF6AA` are incomparable, one cited witness per direction:

* `RunHypF6 ⊄ RunHypF6AA`: `F6FullAAConverse.converse_alloca8_mis16`.
* `RunHypF6AA ⊄ RunHypF6`: `AAWitnessRetTplKB.witness_ret_aa : ¬ RunHypF6 witness_retP ∧
  RunHypF6AA witness_retP`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Equiv.Whole.F6FullAAMWider
open Equiv Equiv.Whole Equiv.Whole.F6 Equiv.Whole.F6FullAA Equiv.Whole.F6FullAAM
open Equiv.Whole.F6FullAAMExamples (a8P inF6_a8)
open Equiv.Whole.F6FullAAConverse (converse_alloca8_mis16 alloca8_mis16_wider')

set_option autoImplicit false

/-- **`RunHypF6` gives its relocating first conjunct** (`addrAdmissibleAA_of` on clause 2). -/
theorem runHypF6X_AA_of_runHypF6 {p : Equiv.Fragment.Prog} (h : RunHypF6 p) :
    RunHypF6X (AddrAdmissibleAA p) p :=
  let ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  ⟨h1, addrAdmissibleAA_of h2, h3, h4, h5, h6, h7, h8⟩

/-- **`RunHypF6AAM` is not contained in `RunHypF6AA` on `InF6`**: `alloca8_mis16.ll`. -/
theorem runHypF6AAM_not_sub_AA :
    ∃ p, Equiv.Fragment.InF6 p ∧ RunHypF6AAM p ∧ ¬ RunHypF6AA p :=
  ⟨a8P, inF6_a8, alloca8_mis16_wider'⟩

/-- **`RunHypF6` is not contained in `RunHypF6AA` on `InF6`**:
`alloca8_mis16.ll`. -/
theorem runHypF6_not_sub_AA :
    ∃ p, Equiv.Fragment.InF6 p ∧ RunHypF6 p ∧ ¬ RunHypF6AA p :=
  ⟨a8P, inF6_a8, converse_alloca8_mis16⟩

end Equiv.Whole.F6FullAAMWider
