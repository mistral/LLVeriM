import FVM.Libraries.Concurrency.Model.SC

/-!
# The barrier's order in program order and in SC

A completed phase of a barrier adds, to the graph of a run, an edge from every synchronising
arrival of the phase to every leave of it (`Graph.barE`), in program order beside the spawn and join
edges (`Graph.barE_sub_po`). A member's synchronising drop (`DropKind.sync`) is an arrival at the
first phase it counts in, with the same edges (`Graph.barE_of_drop`), and precedes no leave of a
phase whose count an arrival named (`Graph.not_barE_of_named`); an unsynchronised arrival or drop
(`DropKind.unsync`) adds none (`Graph.not_barE_of_arrive_unsync`, `Graph.not_barE_of_unsync`).
So a model sees a barrier through program order, with no rule of its own (docs: graphs and models,
"Sequential consistency"):

* **SC**: barrier edges are in `po ∪ com` (`bar_sub_ord`), so a read after a leave sees every write
  to its location made before an arrival at that phase: it reads from that write or from one after
  it in coherence (`SC.sees_across_bar`).
* **Happens-before**: a model whose happens-before contains program order, as SC's `(po ∪ rf)⁺`
  does, contains the barrier edges too. A write before an arrival then happens before a read after
  a leave of the same phase, for every access and every location, and a binding that reads its races
  from that happens-before finds none between them. This library defines no race.

A member's unsynchronised arrival or drop synchronises with nothing at the barrier: the phase stops
waiting for it, and no barrier edge leaves it (`Graph.not_barE_of_arrive_unsync`,
`Graph.not_barE_of_unsync`). So a read before an unsynchronised arrival or drop may read from a
write after a leave of the phase it completed.

**Program order is acyclic** when a rank on the events grows along every immediate edge
(`Graph.po_acyclic_of_rank`), the barrier edges among them.
-/

namespace FVM.Concurrency

open Graph RE

variable {Md X V O : Type}

/-- **Barrier edges are program order.** -/
theorem Graph.barE_sub_po {G : Graph Md X V O} : Rel.Sub G.barE G.po :=
  fun _ _ h => .single (Graph.poStep_iff_union.mpr (.inr (.inr (.inr (.inr (.inr h))))))

/-- **A synchronising arrival precedes every leave of its phase**, a barrier edge. -/
theorem Graph.barE_of_arrive {G : Graph Md X V O} {a c : Eid} {b n : Nat}
    {d : Option Nat} (ha : G.lab a = some (.arrive b n)) (hc : G.lab c = some (.leave b n d)) :
    G.barE a c :=
  ⟨b, n, .inl ⟨ha, d, hc⟩⟩

/-- **A synchronising drop precedes every leave of the first phase it counts in**, a barrier edge,
as an arrival at that phase does: logged at phase `n`, it precedes a leave of phase `m` that follows
the drops logged from phase `k` on, `k ≤ n ≤ m` (`Bar.dropsFrom`). -/
theorem Graph.barE_of_drop {G : Graph Md X V O} {a c : Eid} {b n m k : Nat}
    (ha : G.lab a = some (.drop b n .sync)) (hc : G.lab c = some (.leave b m (some k)))
    (hk : k ≤ n) (hm : n ≤ m) : G.barE a c :=
  ⟨b, n, .inr ⟨ha, m, k, hc, hk, hm⟩⟩

/-- **No drop precedes a leave of a phase whose count an arrival named**: such a phase counted no
member gone, and its leaves carry `none`. Provisional. -/
theorem Graph.not_barE_of_named {G : Graph Md X V O} {a c : Eid} {b n β m : Nat} {kd : DropKind}
    (ha : G.lab a = some (.drop b n kd)) (hc : G.lab c = some (.leave β m none)) : ¬ G.barE a c := by
  rintro ⟨b', n', ⟨ha', -⟩ | ⟨-, m', k', hc', -⟩⟩
  · rw [ha] at ha'; cases ha'
  · rw [hc] at hc'; cases hc'

/-- **No barrier edge leaves an unsynchronised drop.** -/
theorem Graph.not_barE_of_unsync {G : Graph Md X V O} {a c : Eid} {b n : Nat}
    (ha : G.lab a = some (.drop b n .unsync)) : ¬ G.barE a c := by
  rintro ⟨b', n', ⟨ha', -⟩ | ⟨ha', -⟩⟩ <;> rw [ha] at ha' <;> cases ha'

/-- **No barrier edge leaves an unsynchronised arrival.** -/
theorem Graph.not_barE_of_arrive_unsync {G : Graph Md X V O} {a c : Eid} {b n : Nat}
    (ha : G.lab a = some (.arrive b n .unsync)) : ¬ G.barE a c := by
  rintro ⟨b', n', ⟨ha', -⟩ | ⟨ha', -⟩⟩ <;> rw [ha] at ha' <;> cases ha'

/-- **Program order is acyclic** when a rank on the events grows along every immediate edge: the
order within a thread, creation, join, spawn to join, the failed-join edges and the barrier
edges. -/
theorem Graph.po_acyclic_of_rank {G : Graph Md X V O} (f : Eid → Nat)
    (h : ∀ a b, G.poStep a b → f a < f b) : Acyclic G.po :=
  acyclic_plus_iff.mpr (acyclic_of_rank f h)

section SC
variable {G : Graph Md X V O}

/-- **Barrier edges are in SC's order** `po ∪ com`. -/
theorem bar_sub_ord : Rel.Sub G.barE ((SC.ord : RE Md X V O).den G) :=
  fun a b h => SC.po_sub_ord a b (barE_sub_po a b h)

/-- **A read after a barrier sees a write before it**, under SC. -/
theorem SC.sees_across_bar [DecidableEq X] {src : Sourceless} (hG : G.Wf) (hc : SC.cat.cons src G)
    {w a c r : Eid} (hw : G.po w a ∨ w = a) (hbar : G.barE a c) (hr : G.po c r ∨ c = r)
    (hR : G.isR r) (hW : G.isW w) (hl : G.sameLoc r w) : G.Sees r w := by
  have hwc : G.po w c := by
    rcases hw with hw | rfl
    · exact hw.tail (Graph.poStep_iff_union.mpr (.inr (.inr (.inr (.inr (.inr hbar))))))
    · exact barE_sub_po _ _ hbar
  have hwr : G.po w r := by
    rcases hr with hr | rfl
    · exact hwc.trans hr
    · exact hwc
  exact SC.sees_of_po hG hc hwr hR hW hl

end SC

end FVM.Concurrency
