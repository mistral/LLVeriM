import FVM.Libraries.Concurrency.Model
import FVM.Libraries.Memory.WeakModels

/-!
# Kit: helpers for the F8 litmus shapes over the library's models

Shared by `LLVM2Lean/Tests/CaseStudies/F8/Mp.lean`, `Sb.lean` and `Lb.lean`, whose graph-level theorems take the
shape of a litmus test as hypotheses on named events of any graph of any instance
(`ModeClass Md`), for the two base models LLVM's bindings use: coherence-only over `rs20`
(`Coh.cat`, the default's base) and RC11 over `rs20` (`RC11.cat`, its RC11 variant's).

* `frAll_of_last`: a read that does not read the coherence-last write of its location reads
  before it (the outcome "this load did not see that store" as an edge of the models).
-/

namespace CaseStudies.Kit.Atomics

open FVM.Concurrency FVM.Memory.WeakModels Graph RE

variable {Md X V O : Type} [ModeClass Md] [DecidableEq X] {G : Graph Md X V O}

/-! ## Reading before a write that is coherence-last -/

omit [ModeClass Md] [DecidableEq X] in
/-- **A read that does not read `w`, a write to its location that every other write to it
precedes in coherence, reads before it** (a from-read edge, or a sourceless one). How the outcome
"this read did not see that store" becomes an edge of the models' relations. -/
theorem frAll_of_last (hG : G.Wf) {r w : Eid} (hr : G.isR r) (hw : G.isW w) (hl : G.sameLoc r w)
    (hne : r ≠ w) (hlast : ∀ w', G.isW w' → G.sameLoc w' w → w' = w ∨ G.co w' w)
    (hnot : G.rf r ≠ some w) : G.fr r w ∨ G.frNone r w := by
  cases hrf : G.rf r with
  | none => exact .inr ⟨hne, hrf, hr, hw, hl⟩
  | some w₀ =>
    obtain ⟨-, hw₀, hl₀⟩ := hG.rf_dom r w₀ hrf
    rcases hlast w₀ hw₀ (sameLoc_trans (sameLoc_symm hl₀) hl) with rfl | hco
    · exact absurd hrf hnot
    · exact .inl ⟨hne, w₀, hrf, hco⟩

end CaseStudies.Kit.Atomics
