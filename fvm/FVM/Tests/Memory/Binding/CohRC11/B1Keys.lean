import FVM.Tests.Memory.Binding.CohRC11.B1Keys.None
import FVM.Tests.Memory.Binding.CohRC11.B1Keys.Init
import FVM.Tests.Memory.Binding.CohRC11.B1Keys.Rel
import FVM.Tests.Memory.Binding.CohRC11.B1Keys.Pin
import FVM.Tests.Memory.Binding.CohRC11.B1Keys.Plain
import FVM.Tests.Memory.Binding.CohRC11.B1Keys.Self

/-! Part of `FVM.Tests.Memory.Binding.CohRC11`: CE-B1, RC11 rejects every revaluation at every key
order, from its parts, one per source of `u_x` (`B1Keys.None`, …, `B1Keys.Self`). -/

open FVM.Memory.WeakModels

namespace FVM.Tests.Memory.Binding.CohRC11

open FVM.Concurrency Graph FVM.Tests.Concurrency.Model FVM.Tests.Memory.WeakModels
open FVM.Concurrency.Check
open FVM.Tests.Concurrency.Model.Extension.JointUpd FVM.Tests.Memory.WeakModels.Extension.JointUpd

/-- **Per event, RC11 rejects every revaluation at every key order atomicity leaves**: `p_x` before
or after `u_x` in coherence (`kx`), likewise at `y` (`ky`), every source of each racing update. -/
theorem b1_rcJ_keys (sx sy : Src) (kx ky : Bool) :
    ¬ rcJ.cons .anyValue (mkG (b1Thr sx sy) (b1Rf sx sy) (b1Co kx ky)) := by
  cases sx
  · exact b1_rcJ_keys_none sy kx ky
  · exact b1_rcJ_keys_init sy kx ky
  · exact b1_rcJ_keys_rel sy kx ky
  · exact b1_rcJ_keys_pin sy kx ky
  · exact b1_rcJ_keys_plain sy kx ky
  · exact b1_rcJ_keys_self sy kx ky

end FVM.Tests.Memory.Binding.CohRC11
