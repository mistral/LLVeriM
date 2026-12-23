import FVM.Tests.Concurrency.Model.Support

/-!
# Tests of `Model.SC`

The construction theorem instantiated on a graph with spawn, join and fences (`G0`), and the
visibility of writes through thread creation and joins.
-/

namespace FVM.Tests.Concurrency.Model

open FVM.Concurrency Graph

/-- **`built_iff` on SC**: `G0` (spawn, join, fences) is built under SC, one event at a time. -/
example : Built ((SC.cat : Cat Mo Nat Nat Empty).toModel .forbidden) G0 :=
  (SC.built_iff .forbidden G0).mpr ⟨G0_wf, G0_sc⟩

/-- So is it under the `anyValue` rule. -/
example : Built ((SC.cat : Cat Mo Nat Nat Empty).toModel .anyValue) G0 :=
  (SC.built_iff .anyValue G0).mpr ⟨G0_wf, G0_sc.1, trivial, G0_sc.2.2⟩

/-- SC's split form is truncation-exact: its construction is exact. -/
example : Built (SC.split .forbidden : SplitModel Mo Nat Nat Empty).toModel G0 :=
  ((SC.truncExact .forbidden).built_iff G0).mpr ⟨G0_wf, G0_sc, trivial⟩

/-- A write of thread `1` is seen by thread `0`'s read after `join 1`. -/
example : G0.Sees ⟨0, 6⟩ ⟨1, 1⟩ :=
  SC.sees_of_po G0_wf G0_sc G0_po_join ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ ⟨0, rfl, rfl⟩

/-- The initial write is seen by thread `2`'s read, after `spawn 2`. -/
example : G0.Sees ⟨2, 0⟩ ⟨0, 0⟩ :=
  SC.sees_of_po G0_wf G0_sc G0_po_spawn ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ ⟨0, rfl, rfl⟩

end FVM.Tests.Concurrency.Model
