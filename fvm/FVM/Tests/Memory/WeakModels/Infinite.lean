import FVM.Libraries.Memory.WeakModels.Infinite
import FVM.Tests.Memory.WeakModels.Support

/-!
# Tests of `FVM.Libraries.Memory.WeakModels.Infinite`

On a finite graph `ConsistentInf` of RC11 is RC11; consistency of possibly infinite graphs is
admissible under RC11 and coherence-only.
-/

open FVM.Memory.WeakModels

namespace FVM.Tests.Memory.WeakModels

open FVM.Concurrency Graph FVM.Tests.Concurrency.Model
open Lean.Order

example : ConsistentInf (rc11.cons .forbidden) (IG.ofGraph G0) :=
  (Cat.consistentInf_ofGraph .forbidden rc11 G0 G0_wf).mpr G0_rc11

example : admissible (ConsistentInf (rc11.cons .forbidden)) := RC11.adm .forbidden _
example : admissible (ConsistentInf (coh.cons .forbidden)) := Coh.adm .forbidden _
example : admissible (ConsistentInf (cohLoc.cons .forbidden)) := Coh.adm_loc .forbidden

/-- A split model with a whole-run condition that agrees with `fin` on finite graphs. -/
example : (SplitModel.ofCat .forbidden rc11 trueFin).InfCons (fun _ => True) (IG.ofGraph G0) :=
  (SplitModel.infCons_ofGraph .forbidden rc11 trueFin (fun _ => True)
    (fun _ _ => ⟨fun _ => trivial, fun _ => trivial⟩) G0 G0_wf).mpr ⟨G0_rc11, trivial⟩

end FVM.Tests.Memory.WeakModels
