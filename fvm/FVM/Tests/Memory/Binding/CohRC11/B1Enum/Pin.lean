import FVM.Tests.Memory.Binding.CohRC11.B1

/-! Part of `FVM.Tests.Memory.Binding.CohRC11.B1Enum`: CE-B1 at the keys of
`FVM.Tests.Memory.Binding.CohRC11.B1`, `u_x` reading from the pin. -/

open FVM.Memory.WeakModels

open FVM.Concurrency.Check (not_cons_of_check)

namespace FVM.Tests.Memory.Binding.CohRC11

open FVM.Concurrency Graph FVM.Tests.Concurrency.Model FVM.Tests.Memory.WeakModels
open FVM.Concurrency.Check
open FVM.Tests.Concurrency.Model.Extension.JointUpd FVM.Tests.Memory.WeakModels.Extension.JointUpd

set_option maxHeartbeats 4000000 in
/-- Per event, with `u_x` reading from the pin, RC11 rejects every source of `u_y`. -/
theorem b1_rcJ_pin (sy : Src) :
    ¬ rcJ.cons .anyValue (mkG (b1Thr .pin sy) (b1Rf .pin sy) (b1Co true true)) := by
  cases sy <;>
    exact not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- Per access, the same. -/
theorem b1_rcA1_pin (sy : Src) :
    ¬ rcA1.cons .anyValue (mkG (liftThr 0 (b1Thr .pin sy)) (b1Rf .pin sy) (b1Co true true)) := by
  cases sy <;>
    exact not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FVM.Tests.Memory.Binding.CohRC11
