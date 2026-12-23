import FVM.Libraries.Concurrency.Model.Extension.Fit
import FVM.Libraries.Memory.WeakModels.Extension.JointUpd

/-!
# RC11 and coherence-only are fit for a language

With initial values and a release sequence that only loops at a sink, RC11 is fit for a language
judged in order (`RC11.fit`; `SplitModel.Fit`, `FVM.Libraries.Concurrency.Model.Extension.Fit`;
docs: weak memory models, "How the parts fit") and coherence-only for one judged on whole runs
(`Coh.fitW`), as it admits load buffering; with update atomicity among joint sources, for a reading
bounded at a sink, `RC11.fitJ` and `Coh.fitWJ`.
-/

namespace FVM.Memory.WeakModels

open FVM.Concurrency
open Graph RE

variable {Md X V O : Type} [DecidableEq X] {init : X → V} [ModeClass Md] {rs : RE Md X V O}

/-- **RC11 with initial values is fit in order**, for a release sequence that only loops at a
sink. -/
theorem RC11.fit (hrs : RC11.RsLoops rs) : (RC11.splitInit init rs).Fit init where
  fin_of_pre _ _ := trivial
  pre_empty := SplitModel.pre_empty_init init .anyValue (RC11.cat rs)
  snoc_pre := RC11.snoc_pre hrs
  seesLatest := RC11.seesLatest_of_graph
  trunc_exact := RC11.truncExact_init init rs

/-- **Coherence-only with initial values is fit on whole runs**, for a release sequence that only
loops at a sink: extensible as RC11 is (`Coh.snoc_pre`), and one thread sees the latest write by
the coherence axiom (`Coh.seesLatest_of_graph`). It is not truncation-exact. -/
theorem Coh.fitW (hrs : RC11.RsLoops rs) : (Coh.splitInit init rs).FitW init where
  fin_of_pre _ _ := trivial
  pre_empty := SplitModel.pre_empty_init init .anyValue (Coh.cat rs)
  snoc_pre := Coh.snoc_pre hrs
  seesLatest := Coh.seesLatest_of_graph

section Joint

variable {γ : Type} [DecidableEq γ] {grp : Md → Option γ} {pos : Md → Nat}
  {J : JointRel Md X V O}

/-- **RC11 with update atomicity among joint sources is fit in order**, for a release sequence
that only loops at a sink and a reading bounded at a sink. -/
theorem RC11.fitJ (hrs : RC11.RsLoops rs) (hJ : J.Bounded := by exact JointRel.event_bounded) :
    (RC11.splitInitJ grp pos init rs J).Fit init where
  fin_of_pre _ _ := trivial
  pre_empty := SplitModel.pre_empty_init init .anyValue (RC11.catJ grp pos rs J)
  snoc_pre hw hc hlive h := RC11.snoc_preJ hrs hw hc hlive h hJ
  seesLatest hlab hW hc :=
    seesLatest_of_noPoCom hlab hW hc.1.1 hc.2 (RC11.noPoComJ hW (RC11.irrefl_hb_ecoJ hc.1))
  trunc_exact := RC11.truncExact_initJ grp pos init rs

/-- **Coherence-only with update atomicity among joint sources is fit on whole runs**, for a
release sequence that only loops at a sink and a reading bounded at a sink (`Coh.snoc_preJ`,
`Coh.seesLatest_of_graphJ`). -/
theorem Coh.fitWJ (hrs : RC11.RsLoops rs) (hJ : J.Bounded := by exact JointRel.event_bounded) :
    (Coh.splitInitJ grp pos init rs J).FitW init where
  fin_of_pre _ _ := trivial
  pre_empty := SplitModel.pre_empty_init init .anyValue (Coh.catJ grp pos rs J)
  snoc_pre hw hc hlive h := Coh.snoc_preJ hrs hw hc hlive h hJ
  seesLatest := Coh.seesLatest_of_graphJ

end Joint

end FVM.Memory.WeakModels
