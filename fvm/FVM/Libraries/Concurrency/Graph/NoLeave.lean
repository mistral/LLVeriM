import FVM.Libraries.Concurrency.Graph.Basic

/-!
# Thread ends and the causal edges

A thread that ends may drop from the barriers it is a member of, and a language may make that drop
unsynchronised (`DropKind.unsync`): the end only stops the phase waiting for the thread. Such a drop
is a label that orders only causally (`Lab.isCausal`), so a complete run whose threads end has
causal labels and `Graph.cau_eq_empty_of` cannot show that the graph has no causal edge, which is
what lets race freedom of the SC executions give DRF-SC's hypothesis (`ScRuleFreeA.scOnO_of_sc`).
The edge an unsynchronised arrival gives goes to the leaves of its phase, and the edge an
unsynchronised drop gives to the leaves of the first phase it counts in (`Lab.cauEdge`); when no
event leaves that phase, it gives none. Provisional: this module and the two theorems that use it
(`ScRuleFreeA.scOnO_of_sc_noLeave`, `Binding.graph_noLeave`) have no language user yet, so a release
may change or remove them without an alias (docs: building a language on FVM, "Keeping in step with
FVM").

* `Graph.NoLeave`: no unsynchronised spawn, no detach, no event leaving a phase at which an
  unsynchronised arrival is logged, and none leaving the first phase an unsynchronised drop counts
  in. A member that drops after its last phase meets it: its drop is logged at the phase after its
  last, and no member arrives at or leaves that phase or a later one.
* `Graph.cau_empty_of_noLeave`: such a graph has **no causal edge**, so DRF-SC applies to it with
  its thread ends (`ScRuleFreeA.scOnO_of_sc_noLeave`, `FVM.Libraries.Memory.Binding.DRF.Rule`).
* `Graph.NoLeaveLabs`, `Graph.NoLeave.of_labs`: the same condition on a set of labels, such as the
  labels of a run's log (`Binding.graph_noLeave`).

A thread that ends during a phase that another member then leaves gives a causal edge from its drop
to that leave (`FVM.Tests.Concurrency.Graph.NoLeave`, `earlyEnd_cau`), and DRF-SC's present form
does not apply to that graph.

**Not only thread ends.** The condition reads every unsynchronised arrival, whatever it is for: an
unsynchronised arrival at a barrier's phase, or at a rendezvous's meeting (labelled as an arrival),
followed by a leave of that phase or meeting breaks it, as an early end does. So a collective
operation whose members meet unsynchronised and then leave the meeting gives a causal edge on every
run that completes it. The lemma covers the runs in which no event leaves a phase at which an
unsynchronised arrival is logged, nor the first phase an unsynchronised drop counts in: typically
those of a launch whose only unsynchronised events are its threads' ends after their last phase.
-/

namespace FVM.Concurrency

namespace Graph

variable {Md X V O : Type} {G : Graph Md X V O}

/-- **The events that order nothing order nothing causally either**: the graph has no
unsynchronised spawn and no detach, no event leaves a phase at which an unsynchronised arrival is
logged, and none leaves the first phase an unsynchronised drop counts in (for a drop logged at `n`,
a phase `m ≥ n` whose leaves follow the drops logged from a phase `k ≤ n` on). A thread that ends
and drops from a barrier with an unsynchronised drop, after its last phase, meets it: its drop is
logged at the phase after the last, which no member leaves, nor any later one.
So does a graph with no event that orders only causally (`NoLeave.of_noCausal`). Such a graph has no
causal edge (`cau_empty_of_noLeave`), though it may have causal labels, which `cau_eq_empty_of`
cannot discharge. Any unsynchronised arrival, at a barrier's phase or a rendezvous's meeting, that
is followed by a leave of it breaks the condition, not only a thread's end. -/
structure NoLeave (G : Graph Md X V O) : Prop where
  /-- no unsynchronised spawn -/
  spawn : ∀ e u, G.lab e ≠ some (.spawn u .unsync)
  /-- no detach -/
  detach : ∀ e u, G.lab e ≠ some (.detach u)
  /-- no leave of a phase at which an unsynchronised arrival is logged -/
  leave : ∀ a c β n d, G.lab a = some (.arrive β n .unsync) → G.lab c ≠ some (.leave β n d)
  /-- Provisional: no leave of the first phase an unsynchronised drop logged at `n` counts in: of a
  phase `m` whose leaves follow the drops logged from phase `k` on, `k ≤ n ≤ m` (`Lab.cauEdge`) -/
  drop : ∀ a c β n m k, G.lab a = some (.drop β n .unsync) → k ≤ n → n ≤ m →
    G.lab c ≠ some (.leave β m (some k))

/-- **No causal edge when no thread leaves a phase in which another ended**: a graph with no
unsynchronised spawn and no detach, in which no event leaves a phase at which an unsynchronised
arrival is logged, nor the first phase an unsynchronised drop counts in (`NoLeave`), has no
causal edge, so race freedom of the SC executions gives DRF-SC's hypothesis for complete runs whose
threads drop from their barriers, unsynchronised, after their last phase
(`ScRuleFreeA.scOnO_of_sc_noLeave`).
A thread that ends before another leaves the phase it ended in gives a causal edge, from its drop to
that leave (`FVM.Tests.Concurrency.Graph.NoLeave`, `earlyEnd_cau`). -/
theorem cau_empty_of_noLeave (h : G.NoLeave) : ∀ a b, ¬ G.cau a b := by
  rintro a b ⟨la, lb, ha, hb, he⟩
  rcases he with ⟨u, rfl, -⟩ | ⟨u, rfl, -⟩ | ⟨u, -, rfl⟩ | ⟨u, k, -, rfl⟩ | ⟨u, rfl, -⟩ |
    ⟨β, n, ⟨rfl, d, rfl⟩ | ⟨rfl, m, k, rfl, hk, hm⟩⟩
  · exact h.spawn a u ha
  · exact h.spawn a u ha
  · exact h.spawn b u hb
  · exact h.detach b u hb
  · exact h.detach a u ha
  · exact h.leave a b β n d ha hb
  · exact h.drop a b β n m k ha hk hm hb

/-- **A graph with no event that orders only causally meets `NoLeave`.** -/
theorem NoLeave.of_noCausal (h : ∀ e, ¬ G.has Lab.isCausal e) : G.NoLeave where
  spawn e _ he := h e ⟨_, he, rfl⟩
  detach e _ he := h e ⟨_, he, rfl⟩
  leave a _ _ _ _ ha _ := h a ⟨_, ha, rfl⟩
  drop a _ _ _ _ _ ha _ _ _ := h a ⟨_, ha, rfl⟩

/-- **The labels a set of labels allows order nothing causally**: no unsynchronised spawn, no
detach, no leave of a phase at which an unsynchronised arrival is allowed, and no leave of the first
phase an allowed unsynchronised drop counts in (`NoLeave.drop`). A graph whose
labels are in such a set meets `NoLeave` (`NoLeave.of_labs`); the set is typically the labels of a
run's log (`Binding.graph_noLeave`). -/
def NoLeaveLabs (S : Lab Md X V O → Prop) : Prop :=
  (∀ u, ¬ S (.spawn u .unsync)) ∧ (∀ u, ¬ S (.detach u)) ∧
    (∀ β n d, S (.arrive β n .unsync) → ¬ S (.leave β n d)) ∧
      ∀ β n m k, S (.drop β n .unsync) → k ≤ n → n ≤ m → ¬ S (.leave β m (some k))

/-- **A smaller set of labels orders nothing causally too.** -/
theorem NoLeaveLabs.mono {S S' : Lab Md X V O → Prop} (h : NoLeaveLabs S)
    (hS : ∀ l, S' l → S l) : NoLeaveLabs S' :=
  ⟨fun u hu => h.1 u (hS _ hu), fun u hu => h.2.1 u (hS _ hu),
    fun β n d ha hl => h.2.2.1 β n d (hS _ ha) (hS _ hl),
    fun β n m k ha hk hm hl => h.2.2.2 β n m k (hS _ ha) hk hm (hS _ hl)⟩

/-- **A graph whose labels are in a set that orders nothing causally meets `NoLeave`.** -/
theorem NoLeave.of_labs {S : Lab Md X V O → Prop} (hS : NoLeaveLabs S)
    (h : ∀ e l, G.lab e = some l → S l) : G.NoLeave where
  spawn e u he := hS.1 u (h e _ he)
  detach e u he := hS.2.1 u (h e _ he)
  leave a c β n d ha hc := hS.2.2.1 β n d (h a _ ha) (h c _ hc)
  drop a c β n m k ha hk hm hc := hS.2.2.2 β n m k (h a _ ha) hk hm (h c _ hc)


end Graph

end FVM.Concurrency
