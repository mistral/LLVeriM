import FVM.Libraries.Concurrency.Model.Extension.Update
import FVM.Libraries.Memory.WeakModels.Extension.RC11.Extend

/-!
# RC11 rejects an update after a write that is not coherence-maximal

An update appended after a write that is not coherence-maximal from-reads a coherence successor
of its source, so its `atomicity` has a loop (`snoc_upd_atomicity`,
`FVM.Libraries.Concurrency.Model.Extension.Update`), and RC11 requires it irreflexive, whatever the
release sequence (`not_pre_snoc_upd_rc11`), as SC does (`not_pre_snoc_upd`).
-/

namespace FVM.Memory.WeakModels

open FVM.Concurrency
open Graph RE

variable {Md X V O : Type} {G : Graph Md X V O} {t : Nat} {m : Md} {x : X} {vr vw : V}

/-- **RC11 rejects an update appended after a write that is not coherence-maximal**, whatever
the release sequence. -/
theorem not_pre_snoc_upd_rc11 [ModeClass Md] [DecidableEq X] {init : X → V} {rs : RE Md X V O}
    (hw : G.Wf) {w w' : Eid} (hx : G.loc? w = some x) (hco : G.co w w') :
    ¬ (RC11.splitInit init rs).pre (G.snoc t (.upd m x vr vw) (some w)) :=
  fun h => Cat.not_cons_of_atomicity (by simp [RC11.cat, RC11.cohAxs])
    (snoc_upd_atomicity hw hx hco) h.1

end FVM.Memory.WeakModels
