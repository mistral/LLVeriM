import Equiv.Sim.InstrF6Store
import Equiv.Ops.SerFragFacing

/-!
# `InstrF6Store.SerFragFacing` is a theorem

`InstrF6Store.SerFragFacing` is the named premise that `InstrF6Mem.storeStep6` takes.
`Ops.SerFragFacing.serFragFacing` proves its body. This file
type-checks that body against the def, so the two texts cannot drift apart. A caller
discharges `hSF` with `InstrF6StoreSerFrag.serFragFacing`.
-/

namespace Equiv.Sim.InstrF6StoreSerFrag

/-- **`SerFragFacing` holds**: the named premise of `storeStep6`, proved. -/
theorem serFragFacing : Equiv.Sim.InstrF6Store.SerFragFacing :=
  fun ι dt v t w hv hla hbv hst hnp => Equiv.Ops.SerFragFacing.serFragFacing ι dt v t w hv hla hbv hst hnp

end Equiv.Sim.InstrF6StoreSerFrag
