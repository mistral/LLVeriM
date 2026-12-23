import FVM.Core.Trace.Map
import FVM.Libraries.Concurrency.Pool.Events.Thread
import FVM.Libraries.Concurrency.Graph.Infinite

/-!
# The per-thread graph of a run, as a continuous projection of its trace

A pool keeps the trace base `T`: it emits one interleaved trace of events tagged by thread,
`Str (Nat × N)`. Thread `t`'s stream is the image of that trace through `selThr t`
(`Pool.Events.Thread`), and the per-thread graph is `PG.ofRun s t := Str.filterMap (selThr t) s`. The
filter on partial streams is the trace base's (`FVM.Core.Trace.Map`): monotone, continuous and
without gaps, so the graph of a chain's supremum is the supremum of the graphs (`PG.ofRun_csup`) and
every thread's stream has no gaps (`PG.ofRun_gapFree`) (docs: graphs and models, "Infinite graphs").

**The graph of a run of `T`** (`runGraph x := PG.ofRun x.events`). The trace of a chain's supremum
in `T` is the supremum of the traces (`T.events_csup`), so the graph of a chain's supremum is the
supremum of the graphs (`runGraph_csup`). A least fixpoint is the supremum of its iterates
(`Lean.Order.fix` is the supremum of `iterates`, which is closed under suprema of chains, so the
iterates are transfinite in general); its graph is therefore the supremum of the graphs of its
iterates. Finite approximants suffice only for an ω-continuous functional.

So the interpreter stays the `iter` it is: nothing in `T`, its CCPO or `MonoBind` changes; the
graph is a derived view, and a one-thread run's graph is its trace (`PG.ofRun_single`, the
conservative extension).
-/

open Lean.Order

namespace FVM.Concurrency

/-! ## The per-thread graph of an interleaved trace -/

variable {N : Type}

/-- The per-thread graph of an interleaved trace of thread-tagged events. -/
noncomputable def PG.ofRun (s : Str (Nat × N)) : PG N := fun t => Str.filterMap (selThr t) s

theorem PG.ofRun_mono {s s' : Str (Nat × N)} (h : s ⊑ s') : PG.ofRun s ⊑ PG.ofRun s' :=
  fun _ => Str.filterMap_mono _ h

theorem PG.ofRun_gapFree (s : Str (Nat × N)) : (PG.ofRun s).GapFree :=
  fun _ => Str.filterMap_gapFree _ s

theorem chain_ofRun {c : Str (Nat × N) → Prop} (hc : chain c) :
    chain (fun G => ∃ s, c s ∧ G = PG.ofRun s) := by
  rintro _ _ ⟨s, hs, rfl⟩ ⟨s', hs', rfl⟩
  rcases hc s s' hs hs' with h | h
  · exact .inl (PG.ofRun_mono h)
  · exact .inr (PG.ofRun_mono h)

/-- **Continuity:** the graph of a chain's supremum is the supremum of the graphs. -/
theorem PG.ofRun_csup {c : Str (Nat × N) → Prop} (hc : chain c) :
    PG.ofRun (CCPO.csup hc) = CCPO.csup (chain_ofRun hc) := by
  apply PartialOrder.rel_antisymm
  · rw [PG.le_iff]
    intro t k x hx
    change Str.filterMap (selThr t) (CCPO.csup hc) k = some x at hx
    rw [Str.filterMap_csup] at hx
    obtain ⟨_, ⟨s, hs, rfl⟩, hsx⟩ := Str.csup_eq_some (Str.chain_filterMap (selThr t) hc) hx
    exact (PG.csup_apply _).mpr ⟨PG.ofRun s, ⟨s, hs, rfl⟩, hsx⟩
  · apply csup_le
    rintro _ ⟨s, hs, rfl⟩
    exact PG.ofRun_mono (le_csup hc hs)

/-- **Conservative extension:** the graph of a one-thread trace is that thread's stream. -/
theorem PG.ofRun_single {t₀ : Nat} {s : Str (Nat × N)} (hs : s.GapFree)
    (h : ∀ n p, s n = some p → p.1 = t₀) :
    PG.ofRun s = PG.ofStr t₀ (s.map Prod.snd) := by
  funext u
  by_cases hu : u = t₀
  · subst hu
    rw [PG.ofStr_self]
    exact Str.filterMap_of_total hs fun n p hp => by simp [selThr, h n p hp]
  · rw [PG.ofStr_ne hu]
    exact Str.filterMap_of_none fun n p hp => by
      have := h n p hp
      simp [selThr, this, Ne.symm hu]

/-- The graph of a run of the base `T`: the per-thread view of its trace. -/
noncomputable def runGraph {α : Type} (x : T (Nat × N) α) : PG N := PG.ofRun x.events

theorem runGraph_mono {α : Type} {x y : T (Nat × N) α} (h : x ⊑ y) :
    runGraph x ⊑ runGraph y :=
  PG.ofRun_mono (T.events_mono h)

theorem chain_runGraph {α : Type} {c : T (Nat × N) α → Prop} (hc : chain c) :
    chain (fun G => ∃ x, c x ∧ G = runGraph x) := by
  rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  rcases hc x y hx hy with h | h
  · exact .inl (runGraph_mono h)
  · exact .inr (runGraph_mono h)

/-- **The graph of a chain's supremum in `T` (a least fixpoint is one) is the supremum of the
graphs of the chain's elements.** -/
theorem runGraph_csup {α : Type} {c : T (Nat × N) α → Prop} (hc : chain c) :
    runGraph (CCPO.csup hc) = CCPO.csup (chain_runGraph hc) := by
  unfold runGraph
  rw [T.events_csup, PG.ofRun_csup]
  congr 1
  funext G
  apply propext
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩

end FVM.Concurrency
