import FVM.Tests.Memory.Binding.CohRC11.B1

/-! Part of `FVM.Tests.Memory.Binding.CohRC11.B1Keys`: CE-B1 at every key order, `u_x`
reading from the plain store racing with it. -/

open FVM.Memory.WeakModels

open FVM.Concurrency.Check (not_cons_of_check)

namespace FVM.Tests.Memory.Binding.CohRC11

open FVM.Concurrency Graph FVM.Tests.Concurrency.Model FVM.Tests.Memory.WeakModels
open FVM.Concurrency.Check
open FVM.Tests.Concurrency.Model.Extension.JointUpd FVM.Tests.Memory.WeakModels.Extension.JointUpd

set_option maxHeartbeats 16000000 in
/-- Per event, with `u_x` reading from the plain store racing with it, RC11 rejects every source of
`u_y` at every key order atomicity leaves. -/
theorem b1_rcJ_keys_plain (sy : Src) (kx ky : Bool) :
    ¬ rcJ.cons .anyValue (mkG (b1Thr .plain sy) (b1Rf .plain sy) (b1Co kx ky)) := by
  cases sy <;> cases kx <;> cases ky <;>
    exact not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FVM.Tests.Memory.Binding.CohRC11
