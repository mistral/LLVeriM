import FVM.Tests.Memory.Binding.Safe
import FVM.Libraries.Memory.Binding.Post

/-!
# Tests of `FVM.Libraries.Memory.Binding.Post`

The toy of `FVM.Tests.Memory.Binding.Safe`: one thread whose first step traps (`trapP`), over the
toy binding's access modes (`toyQ`) and over the graph's (`toyP`, the sequential program). No move
leaves the start without a fault (`trap_reach`), so every run that ends is the empty one. The
postcondition "the log is empty", which the sequential program's runs meet, carries to the toy's
consistent runs (`toy_post`, `post_of_sim`) through the simulation of the runs that end (`toy_sim`),
with every consistent run satisfying the trivial `RF`. As in `FVM.Tests.Memory.Binding.Safe`, the
instance is degenerate: it shows the links compose.
-/

namespace FVM.Tests.Memory.Binding.Post

open FVM FVM.Memory FVM.Concurrency FVM.Memory.Binding
open FVM.Tests.Memory.Binding.Safe
open FVM.Tests.Memory.Binding.Toy (TB)

variable {M : Type}

/-- **No run leaves the start**: the only move faults. -/
theorem trap_reach {po : POrc} {L : List (Ev Empty M)} {k : Cfg Unit Unit Empty Unit Unit}
    (h : Reach (trapP M) po trapK L k) : L = [] ∧ k = trapK := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | tail _ hs ih =>
    obtain ⟨-, rfl⟩ := ih
    exact (trap_no_step hs).elim

/-- **The runs of the toy that end are simulated by the sequential program's**: both are the
empty run. -/
theorem toy_sim : SimEnd TB.wholeModel (fun _ => True) toyQ trapK (fun _ => True)
    (fun _ => True) toyP trapK (fun _ => True) (fun L _ L' _ => L = [] ∧ L' = []) :=
  fun po _ _ hr _ _ _ => ⟨po, [], trapK, .refl _, trivial, trivial,
    (trap_reach hr).1, rfl⟩

/-- **The postcondition carries**: every consistent run of the toy that ends has an empty log,
as the sequential program's runs that end have. -/
theorem toy_post : ∀ po L (k : Cfg Unit Unit Empty Unit Unit), Reach toyQ po trapK L k → True →
    TB.wholeModel (.fin L) → L = [] :=
  post_of_sim (keep := Binding.notWrite) (drop := Binding.notAccess) (fun _ _ _ _ _ => trivial) toy_sim
    (Post' := fun L' _ => L' = []) (fun _ _ _ hr _ _ => (trap_reach hr).1)
    fun _ _ _ _ he _ => he.1

end FVM.Tests.Memory.Binding.Post
