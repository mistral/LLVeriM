import FVM.Tests.Memory.Binding.CohRC11.B1

/-! Part of `FVM.Tests.Memory.Binding.CohRC11.B1Enum`: CE-B1 at the keys of
`FVM.Tests.Memory.Binding.CohRC11.B1`, `u_x` reading from `main`'s plain store. -/

open FVM.Memory.WeakModels

open FVM.Concurrency.Check (not_cons_of_check)

namespace FVM.Tests.Memory.Binding.CohRC11

open FVM.Concurrency Graph FVM.Tests.Concurrency.Model FVM.Tests.Memory.WeakModels
open FVM.Concurrency.Check
open FVM.Tests.Concurrency.Model.Extension.JointUpd FVM.Tests.Memory.WeakModels.Extension.JointUpd

set_option maxHeartbeats 4000000 in
/-- Per event, with `u_x` reading from `main`'s plain store, RC11 rejects every source of `u_y`. -/
theorem b1_rcJ_init (sy : Src) :
    ¬ rcJ.cons .anyValue (mkG (b1Thr .init sy) (b1Rf .init sy) (b1Co true true)) := by
  cases sy <;>
    exact not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- Per access, the same. -/
theorem b1_rcA1_init (sy : Src) :
    ¬ rcA1.cons .anyValue (mkG (liftThr 0 (b1Thr .init sy)) (b1Rf .init sy) (b1Co true true)) := by
  cases sy <;>
    exact not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FVM.Tests.Memory.Binding.CohRC11
