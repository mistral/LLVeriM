import FVM.Tests.Concurrency.Graph.Litmus
import FVM.Libraries.Concurrency.Graph.Infinite

/-!
# Tests of `FVM.Libraries.Concurrency.Graph.Infinite`

Finite graphs inside possibly infinite ones:
* a closed prefix of message passing is a closed finite prefix of it as a possibly infinite graph;
* SC's consistency of possibly infinite graphs is admissible, and agrees with SC on finite graphs;
* a prefix that keeps a thread's event but drops its `spawn` is not a closed prefix, so a
  prefix-closed model that asks every thread to have been spawned is consistent on the finite
  graph it accepts;
* the junk graph shows why the quantifier is over well-formed graphs (SC rejects it, yet it lies
  below every graph), and a self-read shows why consistency also asks the graph itself to be
  well-formed (`IG.Wf`): it lies in no well-formed finite prefix.
-/

namespace FVM.Tests.Concurrency.Graph.Infinite

open Lean.Order FVM.Concurrency Graph FVM.Tests.Concurrency.Graph

/-- A closed prefix of message passing (threads `0` and `1`) is a closed finite prefix of it. -/
example : PrefixOf (mpOk.restrict fun t => if t = 2 then 0 else 3) (IG.ofGraph mpOk) :=
  IG.ofGraph_restrict_prefix mpOk_wf (porfClosed_of_closedB mpOk_wf (by decide))

/-- SC accepts the well-formed graphs with no event: every relation needs events. -/
theorem sc_empty (H : Gr) (hW : H.Wf) (hn : ∀ e, ¬ H.mem e) : sc.cons H := by
  refine ⟨fun r w h => absurd (mem_of_rf hW h).1 (hn r),
    fun r hr => absurd (mem_of_has hr) (hn r), fun a ha => ?_, fun a ha => ?_⟩
  rotate_left
  · obtain ⟨c, hc⟩ := transGen_last ha
    exact hn a (mem_of_porfc hW hc).2
  obtain ⟨c, hc⟩ := transGen_last ha
  rcases hc with h | h | h | ⟨-, w0, h, -⟩
  · exact hn a (mem_of_po h).2
  · exact hn a (mem_of_rf hW h).1
  · exact hn a (mem_of_has (hW.co_dom c a h).2.1)
  · exact hn c (mem_of_rf hW h).1

/-- **SC's consistency of possibly infinite graphs is admissible**: the supremum of a chain of
SC-consistent graphs is SC-consistent. -/
example : admissible (ConsistentInf sc.cons) := adm_consistentInf _ sc_empty

/-- SC reads a graph only through its events. -/
theorem sc_readsEvents : ReadsEvents sc.cons := by
  intro G H hl hr hc ⟨hv, hsrc, hac, hpc⟩
  have hR : scRel G = scRel H := by
    unfold scRel Graph.rfE Graph.fr; rw [po_eq_of_lab hl, hr, hc]
  have hP : G.porfc = H.porfc := by
    unfold Graph.porfc Graph.porf Graph.rfE Graph.cau; rw [po_eq_of_lab hl, hr, hl]
  refine ⟨?_, fun r h => ?_, hR ▸ hac, hP ▸ hpc⟩
  · unfold ValOk at hv ⊢; rw [← hl, ← hr]; exact hv
  · unfold Graph.isR Graph.has at h; rw [← hl] at h; rw [← hr]; exact hsrc r h

/-- **On finite graphs, SC's consistency of possibly infinite graphs is SC.** -/
example (G : Gr) (hW : G.Wf) : ConsistentInf sc.cons (IG.ofGraph G) ↔ sc.cons G :=
  consistentInf_ofGraph _ (fun G n hw hn hc => GraphModel.PrefixClosed.restrict G n hw hn hc)
    sc_readsEvents G hW

/-! ## A prefix that drops a `spawn` is not closed -/

/-- Every event of a thread other than `0` has a `spawn` of its thread in the graph. -/
def Spawned (G : Gr) : Prop := ∀ b, G.mem b → b.tid ≠ 0 → ∃ a, G.lab a = some (.spawn b.tid)

/-- SC with every thread spawned: prefix-closed (a closed prefix keeps the `spawn` of each thread
it keeps an event of) and reading only events. -/
def scS : GraphModel Unit Nat Nat Empty where
  cons G := sc.cons G ∧ Spawned G
  hb G := G.po

instance : scS.PrefixClosed :=
  ⟨fun G n hw hn hc => ⟨GraphModel.PrefixClosed.restrict (m := sc) G n hw hn hc.1,
    fun b hb hb0 => by
      obtain ⟨hbG, hbk⟩ := (mem_restrict n b).mp hb
      obtain ⟨a, ha⟩ := hc.2 b hbG hb0
      exact ⟨a, by rw [lab_restrict_of_lt (hn a b (.inl
          (Graph.poStep_iff_union.mpr (.inr (.inl ⟨ha, hbG⟩)))) hbk)]; exact ha⟩⟩⟩

theorem scS_readsEvents : ReadsEvents scS.cons := by
  intro G H hl hr hc ⟨hs, hsp⟩
  refine ⟨sc_readsEvents G H hl hr hc hs, ?_⟩
  unfold Spawned Graph.mem at hsp ⊢; rw [← hl]; exact hsp

/-- `x := 0; spawn 1 ∥ r := x`, the read seeing the initial write. -/
abbrev Gs : Gr := mk [[.wr () 0 0, .spawn 1], [.rd () 0 0]] [(⟨1, 0⟩, ⟨0, 0⟩)] []

theorem Gs_check : check [[.wr () 0 0, .spawn 1], [.rd () 0 0]] [(⟨1, 0⟩, ⟨0, 0⟩)] [] = true := by
  decide

theorem Gs_cons : scS.cons Gs := by
  refine ⟨sc_of_checks (base := [0, 2]) Gs_check (by decide), fun b hb hb0 => ⟨⟨0, 1⟩, ?_⟩⟩
  obtain ⟨t, i⟩ := b
  have hi := (mem_iff _).mp hb
  rcases t with _ | _ | t
  · exact absurd rfl hb0
  · rfl
  · simp [len_eq, mk] at hi

/-- **The model's consistency of the possibly infinite graph is the model's verdict on the finite
graph**: the prefix that keeps the read and the initial write but drops the `spawn` is not checked,
since it is not closed. -/
example : ConsistentInf scS.cons (IG.ofGraph Gs) :=
  (consistentInf_ofGraph _ (fun G n hw hn hc => GraphModel.PrefixClosed.restrict G n hw hn hc)
    scS_readsEvents Gs (check_sound Gs_check).1).mpr Gs_cons

/-- The prefix that drops the `spawn`: below the graph, closed under reads-from, not a closed
prefix. -/
example : IG.ofGraph (Gs.restrict fun _ => 1) ⊑ IG.ofGraph Gs ∧
    ¬ PrefixOf (Gs.restrict fun _ => 1) (IG.ofGraph Gs) := by
  refine ⟨IG.ofGraph_restrict_le _ _ fun r w h hr => ?_, fun h => ?_⟩
  · have := mem_of_rfOf h
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
    obtain ⟨rfl, rfl⟩ := this; decide
  · have := h.closed ⟨0, 1⟩ ⟨1, 0⟩ (.inl ⟨_, _, rfl, rfl, .inr (.inl rfl)⟩) (by decide)
    exact absurd this (by decide)

/-! ## Junk and ill-formed graphs -/

/-- SC rejects the junk graph: its reads-from self-loop is a cycle … -/
example : ¬ sc.cons (Graph.junk : Gr) := fun ⟨_, _, hac, _⟩ => hac ⟨0, 0⟩ (.single (.inr (.inl rfl)))

/-- … yet it lies below every graph, since `IG.ofGraph` keeps only relations between members. -/
example (G : IG Unit Nat Nat Empty) : IG.ofGraph (Graph.junk : Gr) ⊑ G := IG.ofGraph_junk_le G

/-- One read of `x` that reads from itself: ill-formed. -/
abbrev Gbad : Gr := mk [[.rd () 0 5]] [(⟨0, 0⟩, ⟨0, 0⟩)] []

/-- Its only closed finite prefixes are well-formed with no event, so SC accepts all of them … -/
example : ConsistentInfWf sc.cons (IG.ofGraph Gbad) := by
  intro H hW hP
  refine sc_empty H hW fun e he => ?_
  have hkG : Gbad.mem e := known_ofGraph.mp ((known_ofGraph.mpr he).mono hP.le.lab)
  have hev : e ∈ Gbad.events := (mem_events e).mpr hkG
  rw [show Gbad.events = [⟨0, 0⟩] by decide, List.mem_singleton] at hev
  subst hev
  have hrf : (IG.ofGraph H).rf ⟨0, 0⟩ = some ⟨0, 0⟩ := by
    rw [hP.le.rf _ (known_ofGraph.mpr he)]
    show (if Gbad.mem ⟨0, 0⟩ ∧ ∃ w, Gbad.rf ⟨0, 0⟩ = some w ∧ Gbad.mem w then Gbad.rf ⟨0, 0⟩
      else none) = some ⟨0, 0⟩
    decide
  obtain ⟨-, hw, -⟩ := (IG.ofGraph_wf hW).rf_dom _ _ hrf
  obtain ⟨l, hl, hwl⟩ := hw
  have := PG.le_iff.mp hP.le.lab 0 0 l hl
  change Gbad.lab ⟨0, 0⟩ = some l at this
  rw [show Gbad.lab ⟨0, 0⟩ = some (.rd () 0 5) by decide] at this
  cases this; cases hwl

/-- … but it is not consistent: the graph itself is not well-formed. -/
example : ¬ ConsistentInf sc.cons (IG.ofGraph Gbad) := by
  rintro ⟨hW, -⟩
  have hrf : (IG.ofGraph Gbad).rf ⟨0, 0⟩ = some ⟨0, 0⟩ := by
    show (if Gbad.mem ⟨0, 0⟩ ∧ ∃ w, Gbad.rf ⟨0, 0⟩ = some w ∧ Gbad.mem w then Gbad.rf ⟨0, 0⟩
      else none) = some ⟨0, 0⟩
    decide
  obtain ⟨-, ⟨l, hl, hwl⟩, -⟩ := hW.rf_dom _ _ hrf
  change Gbad.lab ⟨0, 0⟩ = some l at hl
  rw [show Gbad.lab ⟨0, 0⟩ = some (.rd () 0 5) by decide] at hl
  cases hl; cases hwl

end FVM.Tests.Concurrency.Graph.Infinite
