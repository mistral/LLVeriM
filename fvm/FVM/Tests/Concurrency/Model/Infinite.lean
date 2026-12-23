import FVM.Libraries.Concurrency.Model.Infinite
import FVM.Tests.Concurrency.Model.Support

/-!
# Tests of `Model.Infinite`

On a finite graph `ConsistentInf` of a cat model is the model; consistency of possibly infinite
graphs is admissible.
-/

namespace FVM.Tests.Concurrency.Model

open FVM.Concurrency Graph Lean.Order

example : ConsistentInf (sc.cons .forbidden) (IG.ofGraph G0) :=
  (Cat.consistentInf_ofGraph .forbidden sc G0 G0_wf).mpr G0_sc

example : admissible (ConsistentInf (sc.cons .anyValue)) := SC.adm .anyValue

/-- A split model with a whole-run condition that agrees with `fin` on finite graphs. -/
example : (SplitModel.ofCat .forbidden sc trueFin).InfCons (fun _ => True) (IG.ofGraph G0) :=
  (SplitModel.infCons_ofGraph .forbidden sc trueFin (fun _ => True)
    (fun _ _ => ⟨fun _ => trivial, fun _ => trivial⟩) G0 G0_wf).mpr ⟨G0_sc, trivial⟩

end FVM.Tests.Concurrency.Model
