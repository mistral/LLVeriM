import FVM.Tests.Core.Machine.Toy
import FVM.Core.Effects.Monad

/-!
# The machine tests' toy language over the semantic monad `SemM`

The toy CFG language of `FVM.Tests.Core.Machine.Toy` is generic in its monad through `ToyEff`; this
module instantiates it at `SemM String Unit Nat`, the semantic monad over the trace base `T`
(abort = an outcome, `tick` emits an event), for the tests of the effects layer: adequacy
(`FVM.Tests.Core.Effects.Adequacy`), the erasure of the machine (`FVM.Tests.Core.Effects.Erase`) and
the `SemM` instantiations of the machine theorems (`FVM.Tests.Core.Effects.Generic`).
-/

namespace FVM.Tests.Core.Effects.Toy

open FVM FVM.Tests.Core.Machine.Toy

/-- The semantic monad over the trace base: abort is an outcome, `tick v` emits `v`. -/
abbrev TM := SemM String Unit Nat

instance : ToyEff TM where
  fail w := throw w
  tick v := SemM.emit v
  fail_bind _ _ := rfl

/-- A `TM` run at the zero oracles: the events and the result, or the abort message. -/
def obsTM (x : TM Nat) : Option (List Nat × (String ⊕ Nat)) :=
  (x.run Orc.zero ()).toOption.map fun (l, r, _) => (l, match r with | .ok v => .inr v | .error e => .inl e)

end FVM.Tests.Core.Effects.Toy
