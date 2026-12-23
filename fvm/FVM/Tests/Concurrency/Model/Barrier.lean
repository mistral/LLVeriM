import FVM.Libraries.Concurrency.Model.Barrier
import FVM.Libraries.Concurrency.Model.Sink
import FVM.Tests.Concurrency.Graph.Litmus
import FVM.Tests.Concurrency.Model.Support

/-!
# Tests of the barrier's order in the graphs and the models

* **Message passing across a barrier, plain data** (`mpBar`): thread `1` writes `x := 1` then
  passes phase `0` of barrier `7`, thread `2` passes it then reads `x`. Reading the initial `0` is
  forbidden under SC, reading `1` allowed. Without the barrier
  (`mpNoBar`) the weak outcome is allowed.
* **The theorems, instantiated** on that graph: the barrier edge is in SC's order (`bar_sub_ord`),
  and the read sees the write under SC (`SC.sees_across_bar`).
* **A drop at the barrier** (`mpDrop`): thread `1` writes `x := 1`, then drops out of barrier `7`
  during phase `0`, which thread `2` passes before reading `x`. A synchronising drop is an
  arrival: the weak outcome is forbidden under SC, and the drop precedes the leave
  (`barE_of_drop`). An unsynchronised drop orders nothing across the barrier: the weak outcome is
  allowed, and no barrier edge leaves the drop (`not_barE_of_unsync`). Program order
  stays acyclic by the run's order, the drop being logged before the phase's leaves. A leave of a
  phase whose count an arrival named follows no drop (`mpDropNamed`, `none`): the weak outcome is
  allowed. A leave of the next phase, the first the drop counts in, follows it (`mpDropLater`,
  `some 0`): the weak outcome is forbidden.
* **Well-formed barriers** (`SyncWf`): the graph of message passing across the barrier has them,
  its program order acyclic by the run's order (`po_acyclic_of_rank`); a leave before its thread's
  arrival at the phase does not, as it closes a cycle of program order. A thread that arrives
  twice at one phase, one that leaves a phase it never arrived at, and one that leaves a phase
  twice keep a graph well formed, as a pool's runs have such threads.
* **Barrier labels as sinks** (`not_barE_of_lab`, `not_barE_of_arrive`): no barrier edge leaves a
  leave or an unsynchronised drop, nor an arrival whose phase no thread has left.
-/

open FVM.Concurrency.Check (Allowed)

namespace FVM.Tests.Concurrency.Model.Barrier

open FVM.Concurrency Graph FVM.Tests.Concurrency.Model
open FVM.Concurrency.Check
open FVM.Tests.Concurrency.Graph (rank syncWf_of_syncB)

/-- Graphs with unit modes, from the graph tests. -/
abbrev UGr := FVM.Tests.Concurrency.Graph.Gr

/-- A graph with unit modes, from its threads, reads-from and coherence pairs. -/
abbrev umk := FVM.Tests.Concurrency.Graph.mk

/-- The initialising thread with plain writes of `0` to `x`, `y` and `z`, spawning threads `1` to
`k`. -/
def initNa (k : Nat) : List L :=
  [.wr .na 0 0, .wr .na 1 0, .wr .na 2 0] ++ (List.range k).map (.spawn ·.succ)

/-! ## Message passing across a barrier -/

/-- `x := 1` (plain); phase `0` of barrier `7` ‖ phase `0` of barrier `7`; `x = v` (plain). -/
def mpBar (v : Nat) : Thr :=
  [initNa 2, [.wr .na 0 1, .arrive 7 0, .leave 7 0 (some 0)],
    [.arrive 7 0, .leave 7 0 (some 0), .rd .na 0 v]]

/-- The same without the barrier. -/
def mpNoBar (v : Nat) : Thr := [initNa 2, [.wr .na 0 1], [.rd .na 0 v]]

-- only the strong outcome
example : ¬ Allowed .forbidden sc (mpBar 0) [] := forbidden (by decide +kernel)
example : Allowed .forbidden sc (mpBar 1) [] := allowed (by decide +kernel)
-- without the barrier, the weak outcome is allowed
example : Allowed .forbidden sc (mpNoBar 0) [] := allowed (by decide +kernel)

/-- The graph of the strong outcome: the read reads thread `1`'s write. -/
abbrev mpBarG : Model.Gr := mkG (mpBar 1) [(⟨2, 2⟩, ⟨1, 0⟩)] [(⟨0, 0⟩, ⟨1, 0⟩)]

theorem mpBarG_wf : mpBarG.Wf := wfB_iff.mp (by decide +kernel)
theorem mpBarG_sc : sc.cons .forbidden mpBarG :=
  cons_of_check (by decide +kernel) (by decide +kernel)

/-- The barrier edge from thread `1`'s arrival to thread `2`'s leave. -/
theorem mpBarG_bar : mpBarG.barE ⟨1, 1⟩ ⟨2, 1⟩ := barE_of_arrive rfl rfl

/-- Thread `1`'s write, then its arrival. -/
theorem mpBarG_w : mpBarG.po ⟨1, 0⟩ ⟨1, 1⟩ := .single
    (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, by decide⟩))

/-- Thread `2`'s leave, then its read. -/
theorem mpBarG_r : mpBarG.po ⟨2, 1⟩ ⟨2, 2⟩ := .single
    (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, by decide⟩))

/-- **Under SC the read sees the write.** -/
example : mpBarG.Sees ⟨2, 2⟩ ⟨1, 0⟩ :=
  SC.sees_across_bar mpBarG_wf mpBarG_sc (.inl mpBarG_w) mpBarG_bar (.inl mpBarG_r)
    ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ ⟨0, rfl, rfl⟩

/-- **The barrier edge is in SC's order.** -/
example : (SC.ord : RE Mo Nat Nat Empty).den mpBarG ⟨2, 0⟩ ⟨1, 2⟩ :=
  bar_sub_ord _ _ (barE_of_arrive rfl rfl)

/-! ## A drop at the barrier -/

/-- `x := 1` (plain); a drop of kind `k` from barrier `7` during phase `0` ‖ phase `0` of barrier
`7`; `x = v` (plain). -/
def mpDrop (k : DropKind) (v : Nat) : Thr :=
  [initNa 2, [.wr .na 0 1, .drop 7 0 k], [.arrive 7 0, .leave 7 0 (some 0), .rd .na 0 v]]

-- a synchronising drop: only the strong outcome
example : ¬ Allowed .forbidden sc (mpDrop .sync 0) [] := forbidden (by decide +kernel)
example : Allowed .forbidden sc (mpDrop .sync 1) [] := allowed (by decide +kernel)
-- an unsynchronised drop: the weak outcome is allowed
example : Allowed .forbidden sc (mpDrop .unsync 0) [] := allowed (by decide +kernel)

/-- `mpDrop .sync`, the reader leaving a phase whose count an arrival named: the leave follows no
drop (`none`). -/
def mpDropNamed (v : Nat) : Thr :=
  [initNa 2, [.wr .na 0 1, .drop 7 0 .sync], [.arrive 7 0, .leave 7 0 none, .rd .na 0 v]]

-- no drop precedes the leave: the weak outcome is allowed
example : Allowed .forbidden sc (mpDropNamed 0) [] := allowed (by decide +kernel)

/-- The drop logged at phase `0`, whose count an arrival named; the reader leaves phase `0`
(`none`), then phase `1`, the first the drop counts in (`some 0`), then reads. -/
def mpDropLater (v : Nat) : Thr :=
  [initNa 2, [.wr .na 0 1, .drop 7 0 .sync],
    [.arrive 7 0, .leave 7 0 none, .arrive 7 1, .leave 7 1 (some 0), .rd .na 0 v]]

-- the drop precedes the leave of phase `1`: only the strong outcome
example : ¬ Allowed .forbidden sc (mpDropLater 0) [] := forbidden (by decide +kernel)
example : Allowed .forbidden sc (mpDropLater 1) [] := allowed (by decide +kernel)

/-- The graph of the strong outcome, the drop of kind `k`. -/
abbrev mpDropG (k : DropKind) : Model.Gr := mkG (mpDrop k 1) [(⟨2, 2⟩, ⟨1, 0⟩)] [(⟨0, 0⟩, ⟨1, 0⟩)]

/-- **A synchronising drop precedes the leave of its phase**, as an arrival does. -/
theorem mpDropG_bar : (mpDropG .sync).barE ⟨1, 1⟩ ⟨2, 1⟩ :=
  barE_of_drop rfl rfl (Nat.le_refl 0) (Nat.le_refl 0)

/-- Thread `1`'s write, then its drop. -/
theorem mpDropG_w : (mpDropG .sync).po ⟨1, 0⟩ ⟨1, 1⟩ := .single
    (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, by decide⟩))

/-- Thread `2`'s leave, then its read. -/
theorem mpDropG_r : (mpDropG .sync).po ⟨2, 1⟩ ⟨2, 2⟩ := .single
    (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, by decide⟩))

/-- **No barrier edge leaves an unsynchronised drop.** -/
example (c : Eid) : ¬ (mpDropG .unsync).barE ⟨1, 1⟩ c := not_barE_of_unsync rfl

/-! ## Well-formed barriers -/

/-- A rank that grows along every program-order edge, checked on the events. -/
theorem rank_ok {G : UGr} (f : Eid → Nat)
    (h : G.events.all (fun a => G.events.all fun b => !decide (G.poStep a b) || decide (f a < f b))
      = true) :
    ∀ a b, G.poStep a b → f a < f b := by
  intro a b hab
  have hm := mem_of_poStep hab
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at h
  exact (h a ((mem_events a).mpr hm.1) b ((mem_events b).mpr hm.2)).resolve_left fun h' => h' hab

/-- Message passing across the barrier, with unit modes. -/
abbrev mpBarL : UGr :=
  umk [[.wr () 0 0, .spawn 1, .spawn 2], [.wr () 0 1, .arrive 7 0, .leave 7 0 (some 0)],
    [.arrive 7 0, .leave 7 0 (some 0), .rd () 0 1]] [(⟨2, 2⟩, ⟨1, 0⟩)]
    [(⟨0, 0⟩, ⟨1, 0⟩)]

/-- **Program order is acyclic**, by the order of a run: thread `0`, then thread `1`'s write and
both arrivals, then both leaves and the read. -/
theorem mpBarL_po : Acyclic mpBarL.po :=
  po_acyclic_of_rank (rank [0, 3, 4]) (rank_ok _ (by decide +kernel))

/-- **The graph creates its threads and uses its barrier well.** -/
example : mpBarL.SyncWf := syncWf_of_syncB (by decide) mpBarL_po

/-- A leave before its thread's arrival at the phase is not well formed: it closes a cycle of
program order, the arrival preceding the leave by the barrier edge. -/
example : ¬ (umk [[.leave 7 0 (some 0), .arrive 7 0]] [] []).SyncWf := fun h =>
  h.po_acyclic ⟨0, 0⟩ (.single (Relation.TransGen.tail (b := ⟨0, 1⟩)
    (.single (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, by decide⟩)))
    (Graph.poStep_iff_union.mpr (.inr (.inr (.inr (.inr (.inr (barE_of_arrive rfl rfl)))))))))

/-- A thread that signals a phase without waiting may arrive at it twice, each arrival counting,
then leave it: the graph is well formed. -/
example : (umk [[.arrive 7 0, .arrive 7 0, .leave 7 0 (some 0)]] [] []).SyncWf :=
  syncWf_of_syncB (by decide) (po_acyclic_of_rank (rank [0]) (rank_ok _ (by decide +kernel)))

/-- A thread that waits for a phase without arriving leaves a phase it never arrived at: thread
`1` leaves the phase thread `0` arrives at, and the graph is well formed. -/
example : (umk [[.arrive 7 0, .spawn 1], [.leave 7 0 (some 0)]] [] []).SyncWf :=
  syncWf_of_syncB (by decide) (po_acyclic_of_rank (rank [0, 2]) (rank_ok _ (by decide +kernel)))

/-- A thread that waits for one phase twice leaves it twice: the graph is well formed. -/
example : (umk [[.arrive 7 0, .leave 7 0 (some 0), .leave 7 0 (some 0)]] [] []).SyncWf :=
  syncWf_of_syncB (by decide) (po_acyclic_of_rank (rank [0]) (rank_ok _ (by decide +kernel)))

/-- Message passing across a synchronising drop, with unit modes. -/
abbrev mpDropL : UGr :=
  umk [[.wr () 0 0, .spawn 1, .spawn 2], [.wr () 0 1, .drop 7 0 .sync],
    [.arrive 7 0, .leave 7 0 (some 0), .rd () 0 1]] [(⟨2, 2⟩, ⟨1, 0⟩)]
    [(⟨0, 0⟩, ⟨1, 0⟩)]

/-- **Program order is acyclic**, by the order of a run: thread `0`, then thread `1`'s write, the
drop and the arrival, then the leave and the read. -/
theorem mpDropL_po : Acyclic mpDropL.po :=
  po_acyclic_of_rank (rank [0, 3, 4]) (rank_ok _ (by decide +kernel))

/-- **The graph with the drop creates its threads and uses its barrier well.** -/
example : mpDropL.SyncWf := syncWf_of_syncB (by decide) mpDropL_po

/-! ## Barrier labels as sinks -/

/-- No barrier edge leaves a leave. -/
example (b : Eid) : ¬ mpBarG.barE ⟨2, 1⟩ b :=
  not_barE_of_lab (l := .leave 7 0 (some 0)) rfl (fun _ _ h => by cases h)
    (fun _ _ h => by cases h) b

/-- No barrier edge leaves an arrival whose phase no thread has left: thread `1`'s arrival, in the
graph before the leaves. -/
example (b : Eid) :
    ¬ (mkG [initNa 2, [.wr .na 0 1, .arrive 7 0], [.arrive 7 0]] [] [(⟨0, 0⟩, ⟨1, 0⟩)] :
      Model.Gr).barE ⟨1, 1⟩ b :=
  not_barE_of_arrive rfl (fun c d hc => by
    have : (mkG [initNa 2, [.wr .na 0 1, .arrive 7 0], [.arrive 7 0]] []
        [(⟨0, 0⟩, ⟨1, 0⟩)] : Model.Gr).events.all (fun e =>
        match (mkG [initNa 2, [.wr .na 0 1, .arrive 7 0], [.arrive 7 0]] []
          [(⟨0, 0⟩, ⟨1, 0⟩)] : Model.Gr).lab e with
        | some (.leave 7 0 _) => false
        | _ => true) = true := by decide +kernel
    have h := List.all_eq_true.mp this c ((mem_events c).mpr (mem_of_lab hc))
    rw [hc] at h; exact absurd h (by simp)) b

end FVM.Tests.Concurrency.Model.Barrier
