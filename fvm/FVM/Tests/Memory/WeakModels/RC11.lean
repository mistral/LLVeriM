import FVM.Tests.Concurrency.Model.Cat
import FVM.Tests.Concurrency.Model.NoTear
import FVM.Tests.Memory.WeakModels.Support

/-!
# Tests of `FVM.Libraries.Memory.WeakModels.RC11`

The construction theorem instantiated on a graph with spawn, join and fences (`G0`), under both
release sequences; visibility through thread creation and joins; the release sequence `rs11`
against `rs20`. The litmus verdicts are in `FVM.Tests.Memory.WeakModels.Litmus`.
-/

open FVM.Memory.WeakModels

namespace FVM.Tests.Memory.WeakModels

open FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model
open FVM.Concurrency.Check

/-- **`built_iff` on RC11**: `G0` (spawn, join, fences) is built under RC11, release sequence
`rs11`. -/
example : Built ((RC11.cat11 : Cat Mo Nat Nat Empty).toModel .forbidden) G0 :=
  (RC11.built_iff .forbidden _ G0).mpr ⟨G0_wf, G0_rc11⟩

/-- and under `rs20`, here through `cons20_of_cons11` -/
example : Built ((RC11.cat20 : Cat Mo Nat Nat Empty).toModel .forbidden) G0 :=
  (RC11.built_iff .forbidden _ G0).mpr ⟨G0_wf, RC11.cons20_of_cons11 G0_rc11⟩

example : Built (RC11.split .forbidden RC11.rs20 : SplitModel Mo Nat Nat Empty).toModel G0 :=
  ((RC11.truncExact .forbidden _).built_iff G0).mpr ⟨G0_wf, G0_rc20, trivial⟩

/-- Program order, thread creation and joins included, is happens-before: thread `1`'s write is
seen by thread `0`'s read after `join 1`. -/
example : G0.Sees ⟨0, 6⟩ ⟨1, 1⟩ :=
  RC11.sees_of_hb G0_wf (RC11.irrefl_hb_eco G0_rc11) (RC11.po_sub_hb _ _ _ G0_po_join)
    ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ ⟨0, rfl, rfl⟩

example : G0.Sees ⟨2, 0⟩ ⟨0, 0⟩ :=
  RC11.sees_of_hb G0_wf (RC11.irrefl_hb_eco G0_rc11) (RC11.po_sub_hb _ _ _ G0_po_spawn)
    ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ ⟨0, rfl, rfl⟩

/-- RC11 is coherence-only plus no-thin-air. -/
example : (Coh.cat11 : Cat Mo Nat Nat Empty).cons .forbidden G0 :=
  (Coh.rc11_iff.mp G0_rc11).1

/-! ## On the graphs of the tests of `Concurrency.Model` -/

/-- A sourceless read and a concurrent write (`GNS`, `FVM.Tests.Concurrency.Model.Cat`): under
`anyValue` the graph is RC11-consistent. -/
example : rc11.cons .anyValue GNS := cons_of_check (by decide +kernel) (by decide +kernel)

/-- The evaluation agrees with the denotation: RC11's `hb` relates `x := 1` (thread `1`) and
thread `2`'s acquire read, through `sw`; the evaluation finds the edge. -/
example : bget (ev G0 G0 (coOf g0Co) G0.events (RC11.hb RC11.rs11)) 8 9 = true := by decide +kernel

#guard G0.events[8]? == some ⟨1, 1⟩ && G0.events[9]? == some ⟨2, 0⟩
section NoTear

open FVM.Tests.Concurrency.Model.NoTear

/-- **Per location, RC11 accepts the torn read** (`torn`,
`FVM.Tests.Concurrency.Model.NoTear`), as SC does. -/
theorem torn_rc11 : (RC11.cat11 : Cat GM Nat Nat Empty).cons .forbidden torn :=
  cons_of_check (by decide +kernel) (by decide +kernel)

/-- **RC11 with initial values and no tearing is truncation-exact**, under the release
sequence `rs11`. -/
example : ((RC11.split .anyValue RC11.rs11 : SplitModel GM Nat Nat Empty).withNoTear
    grp gpos).TruncExact :=
  (RC11.truncExact _ _).withNoTear

end NoTear

end FVM.Tests.Memory.WeakModels
