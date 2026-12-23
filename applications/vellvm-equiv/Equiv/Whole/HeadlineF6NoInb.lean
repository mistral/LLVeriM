import Equiv.Whole.HeadlineF6Proof
import Equiv.Whole.F6FullNoInbF6aEntry

/-! # the F6a headline gains no premise from clause 7

The fold
appends `F6.NoInboundsWild` to `F6.RunHypF6` as its eighth conjunct and names the previous text
`F6.RunHypF6₇`. On F6a the new conjunct is a theorem,
`F6FullNoInbF6a.noInboundsWild_of_F6a_proof : InF6a p → CorrP p m → NoInboundsWild p`, whose
statement mentions neither `RunHypF6` nor `RunHypF6₇`, so it does not assume its own conclusion.

`equiv_F6a_run7` is `F6.equiv_F6a_stmt` with `RunHypF6₇ p` in place of `RunHypF6 p`: the
headline `HeadlineF6.equiv_F6a`, with clause 7 supplied by the discharge (`F6.runHypF6_iff`). It shows
that F6a's premise list is what it was before the fold. Axioms: propext, Classical.choice,
Quot.sound. -/

namespace Equiv.Whole.HeadlineF6NoInb

open Equiv Equiv.Corr Equiv.Whole Equiv.Bridge

/-- **`RunHypF6` from `RunHypF6₇` on F6a**: clause 7 is `noInboundsWild_of_F6a_proof`. -/
theorem runHypF6_of_run7 {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module} (hp : F6.InF6a p)
    (hc : CorrP p m) (h7 : F6.RunHypF6₇ p) : F6.RunHypF6 p :=
  (F6.runHypF6_iff p).2 ⟨h7, F6FullNoInbF6a.noInboundsWild_of_F6a_proof p m hp hc⟩

/-- **The F6a headline over the seven-clause run hypotheses** (`RunHypF6₇`, the text of `RunHypF6`
before the fold). -/
theorem equiv_F6a_run7 :
    ∀ (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String),
      F6.InF6a p → CorrP p m → FileOk file →
      GlueF3.ArgcFileOk m file → F6.RunHypF6₇ p →
      ∃ f args, startL m file = some (f, args) ∧
        ∃ oV, ObsV (runV p) oV ∧ Agree (RetRel ι) oV (ObsL (runL m f args (F6.oracleOf6 p m file))) :=
  fun ι p m file hp hc hf ha h7 =>
    HeadlineF6.equiv_F6a ι p m file hp hc hf ha (runHypF6_of_run7 hp hc h7)

end Equiv.Whole.HeadlineF6NoInb
