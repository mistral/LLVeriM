import FVM.Tests.Concurrency.Graph.Litmus

/-!
# Tests of `FVM.Libraries.Concurrency.Graph.Basic`

Labels, events and program order on message passing (`FVM.Tests.Concurrency.Graph.mpOk`): program
order crosses the thread-creation edges, the initialising thread comes first (`InitFirst`), and
threads are created well (`SyncWf`); graphs that `Wf` accepts but `SyncWf` rejects. A drop's kind
in labels: a
synchronising drop is a barrier edge's source and orders threads, an unsynchronised one does neither
(`Lab.barEdge`, `Lab.syncs`). A spawn's and an arrival's kind, and a detach: an event that orders
nothing has no edge of its own, and is ordered as its thread's events are (`kinds`). The causal
edges: each of the six decided on its labels, the four of `kinds` and the chain of `claims`, none
from a detach to its target's events, none on message passing (`cau_eq_empty_of`). Reads-from
from its pairs: the first pair of a read counts (`Graph.rfOf`).
-/

namespace FVM.Tests.Concurrency.Graph.Basic

open FVM.Concurrency Graph FVM.Tests.Concurrency.Graph

#guard (Lab.upd () 0 1 2 : Lbl).isR && (Lab.upd () 0 1 2 : Lbl).isW
#guard (Lab.upd () 0 1 2 : Lbl).rval? == some 1 && (Lab.upd () 0 1 2 : Lbl).wval? == some 2
#guard (Lab.spawn 1 : Lbl).loc? == none && !(Lab.join 1 : Lbl).isR

#guard mpOk.events.length == 8
#guard mpOk.lab ⟨1, 0⟩ == some (.spawn 2)
#guard mpOk.len 0 == 3 && mpOk.len 3 == 0

#guard rfOf [(⟨2, 0⟩, ⟨1, 2⟩), (⟨2, 0⟩, ⟨0, 0⟩)] ⟨2, 0⟩ == some ⟨1, 2⟩
#guard rfOf [(⟨2, 0⟩, ⟨1, 2⟩)] ⟨2, 1⟩ == none

/-- Thread `0`'s spawn of thread `1` precedes thread `1`'s events, and thread `1`'s spawn of
thread `2` precedes thread `2`'s events: program order goes from thread `0` to thread `2`. -/
theorem spawn_po (b : Eid) (hb : mpOk.mem b) (hb0 : b.tid ≠ 0) : mpOk.po ⟨0, 2⟩ b := by
  obtain ⟨t, i⟩ := b
  rcases t with _ | _ | _ | t
  · exact absurd rfl hb0
  · exact .single (Graph.poStep_iff_union.mpr (.inr (.inl ⟨rfl, hb⟩)))
  · exact .tail (b := ⟨1, 0⟩) (.single (Graph.poStep_iff_union.mpr (.inr (.inl ⟨rfl, by decide⟩))))
      (Graph.poStep_iff_union.mpr (.inr (.inl ⟨rfl, hb⟩)))
  · simp [Graph.mem, Graph.lab, mk, mpThr] at hb

/-- **The initialising thread comes first.** -/
theorem mpOk_initFirst : mpOk.InitFirst := by
  intro a b ha hb ha0 hb0
  obtain ⟨t, i⟩ := a
  simp only at ha0; subst ha0
  have hi : i < 3 := (mem_iff _).mp ha
  by_cases h2 : i = 2
  · subst h2; exact spawn_po b hb hb0
  · have hsb : mpOk.sb ⟨0, i⟩ ⟨0, 2⟩ := ⟨rfl, show i < 2 by omega, by decide⟩
    exact Relation.TransGen.trans (.single
        (Graph.poStep_iff_union.mpr (.inl hsb))) (spawn_po b hb hb0)

/-- Thread `0` is the initialising thread: initial writes, then the spawn of thread `1`. -/
example : mpOk.InitThread fun l => (l.isW && l.wval? == some 0) || l == .spawn 1 := by
  refine ⟨fun i l h => ?_, mpOk_initFirst⟩
  rcases i with _ | _ | _ | i <;> simp [Graph.lab, mk, mpThr, init] at h <;> subst h <;> decide

/-! ## Well-formed thread creation and joins -/

/-- Message passing creates its threads well. -/
theorem mpOk_syncWf : mpOk.SyncWf :=
  syncWf_of_syncB (by decide) (Acyclic.mono (fun _ _ h => .inl h) mpOk_sc.2.2.1)

/-- `Wf` and `InitFirst` do not exclude a thread spawned twice … -/
example : ¬ (mk [[.spawn 1, .spawn 1], [.fence ()]] [] []).SyncWf := fun h =>
  absurd (h.spawn_once ⟨0, 0⟩ ⟨0, 1⟩ 1 .sync .sync rfl rfl) (by decide)

/-- … nor a spawn of thread `0` … -/
example : ¬ (mk [[.spawn 0]] [] []).SyncWf := fun h => h.spawn_ne_zero ⟨0, 0⟩ .sync rfl

/-- … nor a thread that is never spawned and starts by joining a spawned one … -/
example : ¬ (mk [[.spawn 1], [.fence ()], [.join 1]] [] []).SyncWf := fun h => by
  obtain ⟨a, k, ha⟩ := h.spawned ⟨2, 0⟩ (by decide) (by decide)
  have hm : a ∈ [⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩] :=
    (show (mk [[.spawn 1], [.fence ()], [.join 1]] [] []).events = [⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩]
      by decide) ▸ (mem_events a).mpr (mem_of_lab ha)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl <;> simp [Graph.lab, mk] at ha

/-- … nor a thread that joins itself: a cycle in program order. -/
example : ¬ (mk [[.spawn 1], [.join 1]] [] []).SyncWf := fun h =>
  h.po_acyclic ⟨1, 0⟩ (.single (.single
      (Graph.poStep_iff_union.mpr (.inr (.inr (.inl ⟨rfl, by decide⟩))))))

/-! ## Drop kinds in labels

What a drop's kind means in a graph: a synchronising drop is an arrival at the phase it drops in,
the source of a barrier edge to every leave of that phase (`Lab.barEdge`) and a label that orders
threads (`Lab.syncs`); an unsynchronised drop is neither. The barrier and the phase must match, as
for an arrival. -/

section DropKind

/-- Labels with unit modes, locations, values and payloads. -/
abbrev UL := Lab Unit Unit Unit Unit

-- a synchronising drop precedes the leaves of its phase, as an arrival does
#guard (Lab.drop 7 0 .sync : UL).barEdge (.leave 7 0 (some 0))
#guard (Lab.arrive 7 0 : UL).barEdge (.leave 7 0 (some 0))
-- of its barrier and its phase only
#guard !(Lab.drop 7 0 .sync : UL).barEdge (.leave 7 1 (some 1))
#guard !(Lab.drop 7 0 .sync : UL).barEdge (.leave 8 0 (some 0))
-- an unsynchronised drop precedes nothing
#guard !(Lab.drop 7 0 .unsync : UL).barEdge (.leave 7 0 (some 0))
-- a leave carries which drops it follows: those logged from phase `k` to its phase `m`,
-- `d = some k`
#guard (Lab.drop 7 1 .sync : UL).barEdge (.leave 7 2 (some 0))
#guard !(Lab.drop 7 1 .sync : UL).barEdge (.leave 7 2 (some 2))
#guard !(Lab.drop 7 3 .sync : UL).barEdge (.leave 7 2 (some 0))
-- a leave of `d = none` follows no drop, and every arrival of its phase
#guard !(Lab.drop 7 2 .sync : UL).barEdge (.leave 7 2 none)
#guard (Lab.arrive 7 2 : UL).barEdge (.leave 7 2 none)
-- nothing precedes a drop by a barrier edge
#guard !(Lab.arrive 7 0 : UL).barEdge (.drop 7 0 .sync)
-- a synchronising drop orders threads, an unsynchronised one does not
#guard (Lab.drop 7 0 .sync : UL).syncs
#guard !(Lab.drop 7 0 .unsync : UL).syncs

/-- A drop's barrier edge, stated: a synchronising drop and a leave of its phase. -/
example : (Lab.drop 7 0 .sync : UL).barEdge (.leave 7 0 (some 0)) = true :=
  Lab.barEdge_iff.mpr ⟨7, 0, .inr ⟨rfl, 0, 0, rfl, Nat.le_refl 0, Nat.le_refl 0⟩⟩

end DropKind

/-! ## Kinds of spawns and arrivals, and the detach

A spawn and an arrival carry a kind, as a drop does: of kind `sync` they have their edges, of kind
`unsync` none of their own, and a detach has none either (`Lab.poEdge`). Such an event is ordered
as every event of its thread is: within the thread, after the thread's synchronising creation and
before a join of it. -/

section Kinds

-- a spawn or an arrival of kind `unsync`, and a detach, order no thread
#guard (Lab.spawn 1 : UL).syncs && !(Lab.spawn 1 .unsync : UL).syncs
#guard (Lab.arrive 7 0 : UL).syncs && !(Lab.arrive 7 0 .unsync : UL).syncs
#guard !(Lab.detach 1 : UL).syncs
-- no spawn-join edge leaves an unordered spawn, and no barrier edge an unsynchronised arrival
#guard (Lab.spawn 1 : UL).sjEdge (.join 1) && !(Lab.spawn 1 .unsync : UL).sjEdge (.join 1)
#guard !(Lab.arrive 7 0 .unsync : UL).barEdge (.leave 7 0 (some 0))
-- a join attempted before an unordered creation is not ordered before it
#guard (Lab.early 1 : UL).badEdge (.spawn 1) && !(Lab.early 1 : UL).badEdge (.spawn 1 .unsync)
-- a detach is the source of no failed-join edge, a join is
#guard !(Lab.detach 1 : UL).badEdge (.rejoin 1) && (Lab.join 1 : UL).badEdge (.rejoin 1)
-- the thread a creation edge leads to: the synchronising spawn's only
#guard (Lab.spawn 1 .unsync : UL).spawned? == none && (Lab.spawn 1 : UL).spawned? == some 1

/-- Thread `0` writes `x`, creates the agent `1` with an unordered spawn and thread `2` with a
synchronising one, detaches `2`, arrives at phase `0` of barrier `7` with an arrival that
synchronises with nothing, and joins the agent; the agent reads `x`; thread `2` arrives at the
phase, leaves it and writes `y`. -/
def kinds : Gr :=
  mk [[.wr () 0 1, .spawn 1 .unsync, .spawn 2, .detach 2, .arrive 7 0 .unsync, .join 1],
    [.rd () 0 0], [.arrive 7 0, .leave 7 0 (some 0), .wr () 1 1]] [] []

-- the synchronising spawn precedes its thread's events, the unordered one does not
example : kinds.poStep ⟨0, 2⟩ ⟨2, 0⟩ := by decide
example : ¬ kinds.poStep ⟨0, 1⟩ ⟨1, 0⟩ := by decide
-- the agent's event precedes the join of the agent
example : kinds.poStep ⟨1, 0⟩ ⟨0, 5⟩ := by decide
-- the detach orders nothing in the thread it detaches
example : ¬ kinds.poStep ⟨0, 3⟩ ⟨2, 0⟩ ∧ ¬ kinds.poStep ⟨0, 3⟩ ⟨2, 2⟩ := by decide
-- the synchronising arrival precedes the leave, the unsynchronised one does not
example : kinds.barE ⟨2, 0⟩ ⟨2, 1⟩ ∧ ¬ kinds.barE ⟨0, 4⟩ ⟨2, 1⟩ := by decide

/-- **No program-order edge enters the agent's event**: its creation orders nothing, so the write
before it is not in program order before the agent's read. -/
theorem kinds_agent (a : Eid) : ¬ kinds.po a ⟨1, 0⟩ := by
  intro h
  obtain ⟨a', ha'⟩ : ∃ a', kinds.poStep a' ⟨1, 0⟩ := by
    cases h with
    | single h => exact ⟨_, h⟩
    | tail _ h => exact ⟨_, h⟩
  have hall : kinds.events.all (fun a => !decide (kinds.poStep a ⟨1, 0⟩)) = true := by decide
  have := List.all_eq_true.mp hall a' ((mem_events a').mpr (mem_of_poStep ha').1)
  simp [ha'] at this

/-- Program order is acyclic, by a rank that grows along every immediate edge. -/
theorem kinds_po : Acyclic kinds.po := by
  refine acyclic_plus_iff.mpr (acyclic_of_rank (rank [0, 0, 6]) fun a b h => ?_)
  have hm := mem_of_poStep h
  have hall : kinds.events.all (fun a => kinds.events.all fun b =>
      !decide (kinds.poStep a b) || decide (rank [0, 0, 6] a < rank [0, 0, 6] b)) = true := by
    decide +kernel
  have := List.all_eq_true.mp (List.all_eq_true.mp hall a ((mem_events a).mpr hm.1)) b
    ((mem_events b).mpr hm.2)
  simpa [h] using this

/-- **The graph creates its threads and uses its barrier well**: the agent is created by an
unordered spawn, thread `2` arrives with a synchronising arrival before it leaves. -/
example : kinds.SyncWf := syncWf_of_syncB (by decide) kinds_po

end Kinds

/-! ## The causal edges

The orders a run puts on events that order nothing (`Lab.cauEdge`, `Graph.cau`): each of the six
edges on its labels, then the causal edges of `kinds` and of a graph with a failed join before an
unordered creation and a detach before a failed join. A detach has no causal edge to its target's
own events, and a graph with no event that orders only causally has no causal edge
(`cau_eq_empty_of`). -/

section Causal

/-- the causal edge between two labels, the later event in thread `t` -/
def cauL (la : UL) (t : Nat) (lb : UL) : Bool := decide (Lab.cauEdge ⟨0, 0⟩ la ⟨t, 0⟩ lb)

-- 1. an unordered spawn precedes every event of its thread, the synchronising one by no causal edge
#guard cauL (.spawn 1 .unsync) 1 (.fence ()) && !cauL (.spawn 1 .unsync) 2 (.fence ())
#guard !cauL (.spawn 1) 1 (.fence ())
-- 2. and every join of its thread
#guard cauL (.spawn 1 .unsync) 2 (.join 1) && !cauL (.spawn 1 .unsync) 2 (.join 3)
-- 3. a join attempted before an unordered creation precedes it
#guard cauL (.early 1) 2 (.spawn 1 .unsync) && !cauL (.early 1) 2 (.spawn 1)
-- 4. a spawn of either kind precedes a detach of its thread
#guard cauL (.spawn 1) 2 (.detach 1) && cauL (.spawn 1 .unsync) 2 (.detach 1)
#guard !cauL (.spawn 1) 2 (.detach 3)
-- 5. a detach precedes a failed join or detach that found its thread detached or joined
#guard cauL (.detach 1) 2 (.rejoin 1) && !cauL (.detach 1) 2 (.rejoin 3)
-- 6. an unsynchronised arrival precedes the leaves of its phase, and an unsynchronised drop those
-- of the first phase it counts in, as a synchronising one's barrier edge does
#guard cauL (.arrive 7 0 .unsync) 2 (.leave 7 0 (some 0)) &&
  cauL (.drop 7 0 .unsync) 2 (.leave 7 0 (some 0))
#guard !cauL (.arrive 7 0 .unsync) 2 (.leave 7 1 (some 1)) &&
  !cauL (.arrive 7 0) 2 (.leave 7 0 (some 0))
-- phase `0`'s count named: a drop logged at `0` precedes no leave of `0` (`none`), and the leaves of
-- phase `1`, which count it (`some 0`)
#guard !cauL (.drop 7 0 .unsync) 2 (.leave 7 0 none) && cauL (.drop 7 0 .unsync) 2 (.leave 7 1 (some 0))
-- nor a phase before it, nor one after the first it counts in
#guard !cauL (.drop 7 1 .unsync) 2 (.leave 7 0 (some 0)) &&
  !cauL (.drop 7 0 .unsync) 2 (.leave 7 1 (some 1))
-- a detach precedes none of its target's events
#guard !cauL (.detach 1) 1 (.fence ()) && !cauL (.detach 1) 1 (.wr () () ())
-- every causal edge has an end that orders only causally, and leaves a label that may start one
#guard (Lab.spawn 1 .unsync : UL).isCausal && (Lab.detach 1 : UL).isCausal &&
  !(Lab.spawn 1 : UL).isCausal && !(Lab.early 1 : UL).isCausal
#guard (Lab.spawn 1 : UL).cauSrc && (Lab.early 1 : UL).cauSrc && !(Lab.rejoin 1 : UL).cauSrc

/-- **The causal edges of `kinds`** are exactly four: the unordered spawn of the agent to the
agent's read and to the join of the agent, the spawn of thread `2` to its detach, and the
unsynchronised arrival to the leave of its phase. The detach has none to thread `2`'s events. -/
example : kinds.events.all (fun a => kinds.events.all fun b =>
    decide (kinds.cau a b) == [(⟨0, 1⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨0, 5⟩), (⟨0, 2⟩, ⟨0, 3⟩),
      ((⟨0, 4⟩ : Eid), (⟨2, 1⟩ : Eid))].contains (a, b)) = true := by decide

-- the causal edges carry no visibility: the agent's read is still after no write in program order
example : kinds.cau ⟨0, 1⟩ ⟨1, 0⟩ ∧ ∀ a, ¬ kinds.po a ⟨1, 0⟩ := ⟨by decide, kinds_agent⟩

/-- A join attempted before an unordered creation, the creation, a detach and a failed join after
it: a chain of causal edges, one per pair of consecutive events. -/
def claims : Gr := mk [[.early 1, .spawn 1 .unsync, .detach 1, .rejoin 1], []] [] []

example : claims.events.all (fun a => claims.events.all fun b =>
    decide (claims.cau a b) == (a.tid == 0 && b.tid == 0 && b.idx == a.idx + 1)) = true := by
  decide

-- `po ∪ rf ∪ cau` contains its causal edges, and a cycle of its immediate edges is one of it
example : claims.porfc ⟨0, 1⟩ ⟨0, 2⟩ := .inr (by decide)
example : Acyclic claims.porfc ↔ Acyclic claims.porfcStep := acyclic_porfc_iff

/-- A graph is free of events that order only causally when no listed event's label is one. -/
theorem noCausal_of_check {G : Gr} (h : G.events.all (fun e => !(G.lab e).any Lab.isCausal) = true)
    (e : Eid) : ¬ G.has Lab.isCausal e := fun he => by
  have := List.all_eq_true.mp h e ((mem_events e).mpr (mem_of_has he))
  rw [has_iff] at he
  simp [he] at this

/-- **Message passing has no causal edge**: its spawns synchronise, and it detaches nothing. -/
example : mpOk.cau = fun _ _ => False := cau_eq_empty_of (noCausal_of_check (by decide))

/-- So on it `po ∪ rf ∪ cau` is `po ∪ rf`. -/
example : mpOk.porfc = mpOk.porf := porfc_eq_porf_of (noCausal_of_check (by decide))

/-- No causal edge leaves an access. -/
example (b : Eid) : ¬ kinds.cau ⟨0, 0⟩ b := not_cau_of_loc (x := 0) rfl b

end Causal

end FVM.Tests.Concurrency.Graph.Basic
