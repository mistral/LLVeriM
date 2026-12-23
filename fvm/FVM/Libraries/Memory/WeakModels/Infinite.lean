import FVM.Libraries.Memory.WeakModels.Coh
import FVM.Libraries.Concurrency.Model.Infinite

/-!
# RC11 and coherence-only on possibly infinite graphs

Every cat model's lift to possibly infinite graphs is admissible (`Cat.adm_consistentInf`,
`FVM.Libraries.Concurrency.Model.Infinite`; docs: graphs and models, "Infinite graphs");
instantiated: `RC11.adm`, `Coh.adm`, `Coh.adm_loc`.
-/

open Lean.Order

namespace FVM.Memory.WeakModels

open FVM.Concurrency
open Graph RE

variable {Md X V O : Type}

theorem RC11.adm [ModeClass Md] [DecidableEq X] (src : Sourceless) (rs : RE Md X V O) :
    admissible (ConsistentInf ((RC11.cat rs).cons src)) :=
  Cat.adm_consistentInf src _

theorem Coh.adm [ModeClass Md] [DecidableEq X] (src : Sourceless) (rs : RE Md X V O) :
    admissible (ConsistentInf ((Coh.cat rs).cons src)) :=
  Cat.adm_consistentInf src _

theorem Coh.adm_loc [DecidableEq X] (src : Sourceless) :
    admissible (ConsistentInf ((Coh.locCat : Cat Md X V O).cons src)) :=
  Cat.adm_consistentInf src _

end FVM.Memory.WeakModels
