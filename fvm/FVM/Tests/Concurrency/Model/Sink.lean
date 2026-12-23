import FVM.Libraries.Concurrency.Model.Sink
import FVM.Libraries.Concurrency.Model.Extension.Extend
import FVM.Tests.Concurrency.Model.Support

/-!
# Tests of `FVM.Libraries.Concurrency.Model.Sink`

On `G0` (the model tests' graph with spawn, join and fences: thread `0` initialises `x`, spawns
threads `1` and `2`, joins both, and reads `x := 1` written by thread `1` with release), thread
`0` gets a new acquire read of `x` from the coherence-maximal write `x := 1` (`G1`).

* The new event is a sink of the base relations (`newSink_snoc`) and of program order
  (`poSink_snoc`), so SC stays consistent (`SC.axs_leaves`, `Cat.cons_of_sink`).
* **Same location is not a sink**: the new read and the initial write are at one location, so
  `loc` has an edge leaving the new event; the bound only lets `loc` meet a sink.
* **The join condition is needed**: thread `1` is joined in `G0`, so a new event of thread `1` is
  program-order-before thread `0`'s `join 1` (`PoSink` fails).
-/

namespace FVM.Tests.Concurrency.Model.Sink

open FVM.Concurrency Graph RE FVM.Tests.Concurrency.Model

/-- Thread `0` joins no thread `0`. -/
theorem G0_live0 : ∀ a, G0.lab a ≠ some (.join 0) := by
  intro a ha
  have hev : a ∈ G0.events := (mem_events a).mpr (mem_of_lab ha)
  have : ∀ e ∈ G0.events, G0.lab e ≠ some (.join 0) := by decide
  exact this a hev ha

/-- `x := 1` of thread `1` is the coherence-maximal write of `x`. -/
theorem src1 : ReadSrc (fun _ => 0) G0 0 1 (some ⟨1, 1⟩) := by
  refine .inl ⟨⟨1, 1⟩, rfl, ⟨_, rfl, rfl⟩, rfl, fun b hb => ?_, rfl⟩
  have hb' : ((⟨1, 1⟩ : Eid), b) ∈ g0Co := hb
  simp [g0Co] at hb'

/-- The extension: thread `0` reads `x = 1` with acquire from `x := 1`. -/
abbrev G1 : Gr := G0.snoc 0 (.rd .acq 0 1) (some ⟨1, 1⟩)

theorem ext1 : ExtOk (fun _ => 0) G0 (.rd .acq 0 1) 0 (some ⟨1, 1⟩) := ExtOk.read src1

theorem sink1 : NewSink G0 G1 (G0.next 0) := newSink_snoc G0_wf ext1

theorem poSink1 : PoSink G1 (G0.next 0) := poSink_snoc G0_live0 ext1

theorem val1 : G1.ValOk := valOk_snoc G0_wf G0_sc.1 ext1

theorem src1ok : Sourceless.forbidden.ok G1 := by
  intro r hr
  by_cases h : r = G0.next 0
  · subst h; rw [rf_snoc_next]; rfl
  · rw [rf_snoc_ne h]; exact G0_sc.2.1 r ((isR_snoc_ne h).mp hr)

/-- **SC stays consistent.** -/
example : sc.cons .forbidden G1 :=
  Cat.cons_of_sink sink1 (SC.axs_leaves poSink1) val1 src1ok G0_sc

/-- **Same location is not a sink**: the new read and thread `0`'s initial write `x := 0` are at
one location. -/
example : ¬ Leaving.Holds ((loc : RE Mo Nat Nat Empty).den G1) (G0.next 0) .sink :=
  fun h => h ⟨0, 0⟩ (den_loc.mpr ⟨0, by decide, by decide⟩)

/-- **The join condition is needed**: a new event of thread `1`, joined in `G0`, is
program-order-before thread `0`'s `join 1`, so program order is not a sink there. -/
example : ¬ Leaving.Holds ((po : RE Mo Nat Nat Empty).den (G0.snoc 1 (.wr .rlx 1 2) none))
    (G0.next 1) .sink := fun h =>
  h ⟨0, 3⟩ (den_po ▸ .single
      (Graph.poStep_iff_union.mpr (.inr (.inr (.inl ⟨by decide, by decide⟩)))))

end FVM.Tests.Concurrency.Model.Sink
