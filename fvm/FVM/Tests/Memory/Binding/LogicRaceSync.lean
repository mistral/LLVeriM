import FVM.Libraries.Memory.Binding.LogicRaceHold

/-!
# Tests of `Memory.Binding.LogicRaceSync` and `Memory.Binding.LogicRaceHold`

A barrier handoff and a rendezvous exchange as logs of two threads, `A` (the root) and `B`:

* `handoff`: `A` writes `x`, arrives at phase `0` of barrier `β`; `B` arrives, leaves the phase and
  reads `x`. The write happens before the read in the run-level order with barriers
  (`handoff_hb`: program order to the arrival, the barrier edge to the leave, program order to
  the read); `RunHB` has no edge out of the arrival, which is not a core event. Phase
  `0` knows the write once `A` has arrived (`handoff_knows`), so `B` knows it from its leave on
  (`knowsS_of_leave`).
* `handoffT`: the same, `B` leaving the phase by a test that found it completed, labelled as the
  leave (`handoffT_hb`, `handoffT_B_knows`).
* `exchange`: the same through a rendezvous `r`: `A` writes, meets round `0`; `B` meets, gathers and
  reads (`exchange_hb`).
-/

namespace FVM.Tests.Memory.Binding.LogicRaceSync

open FVM FVM.Concurrency FVM.Memory.Binding

/-- One access mode: a plain access. -/
inductive Pl where
  /-- a plain access -/
  | plain
  deriving DecidableEq

/-- A plain access is not atomic and does not synchronise. -/
instance : ModeClass Pl where
  atomic _ := false
  rel _ := false
  acq _ := false
  sc _ := false

/-- thread `A` -/
abbrev tA : Tid := .root
/-- thread `B` -/
abbrev tB : Tid := Tid.root.child 0
/-- the barrier, or the rendezvous -/
abbrev β : Tid := Tid.root.child 1

/-- log entries: no thread event, accesses to natural-number cells and values -/
abbrev Ev' := Ev Empty (Access Nat Nat Pl)

/-- **The barrier handoff.** -/
def handoff : List Ev' :=
  [(tA, .mem (.write 0 1 .plain)), (tA, .arrive β 0 .sync), (tB, .arrive β 0 .sync),
    (tB, .leave β 0 (some 0)), (tB, .mem (.read 0 1 .plain))]

/-- **The write happens before the read**, through the barrier. -/
theorem handoff_hb : RunHBS handoff 0 4 :=
  .tail (b := 3) (.tail (b := 1) (.single (.sb (x := tA) (by decide) rfl rfl rfl rfl))
    (.bar (by decide) rfl rfl)) (.sb (x := tB) (by decide) rfl rfl rfl rfl)

/-- **Phase `0` of `β` knows the write** once `A` has arrived. -/
theorem handoff_knows : PhaseKnows handoff 2 (.bar β 0) 0 :=
  ⟨1, tA, .arrive β 0 .sync, by decide, rfl, ⟨_, rfl⟩,
    .single (.sb (x := tA) (by decide) rfl rfl rfl rfl)⟩

/-- **so `B` knows it from its leave on**. -/
theorem handoff_B_knows : KnowsS handoff 4 tB 0 :=
  knowsS_of_leave handoff_knows (by decide) (j := tB) (pe := .leave β 0 (some 0)) rfl (.inl ⟨_, rfl⟩)

/-- **The rendezvous exchange.** -/
def exchange : List Ev' :=
  [(tA, .mem (.write 0 1 .plain)), (tA, .rdv β (.meet 0 .sync)), (tB, .rdv β (.meet 0 .sync)),
    (tB, .rdv β (.gathered 0)), (tB, .mem (.read 0 1 .plain))]

/-- **The write happens before the read**, through the rendezvous. -/
theorem exchange_hb : RunHBS exchange 0 4 :=
  .tail (b := 3) (.tail (b := 1) (.single (.sb (x := tA) (by decide) rfl rfl rfl rfl))
    (.rdv (by decide) rfl rfl)) (.sb (x := tB) (by decide) rfl rfl rfl rfl)

/-- **A test that found phase `0` completed is labelled as the leave of phase `0`**, in the run's
graph; one that found it open has no label. -/
example : PoolEv.lab (X := Nat) (V := Nat) (Md := Pl) (O := Empty) Empty.elim
    (.test β 3 (some 0) (some 0) : PoolEv Empty (Access Nat Nat Pl)) = some (.leave β.enc 0 (some 0)) := rfl

example : PoolEv.lab (X := Nat) (V := Nat) (Md := Pl) (O := Empty) Empty.elim
    (.test β 0 none none : PoolEv Empty (Access Nat Nat Pl)) = none := rfl

/-- **The barrier handoff with a test**: `B` leaves phase `0` by a test that found it completed. -/
def handoffT : List Ev' :=
  [(tA, .mem (.write 0 1 .plain)), (tA, .arrive β 0 .sync), (tB, .arrive β 0 .sync),
    (tB, .test β 1 (some 0) (some 0)), (tB, .mem (.read 0 1 .plain))]

/-- **The write happens before the read**, through the barrier and the test. -/
theorem handoffT_hb : RunHBS handoffT 0 4 :=
  .tail (b := 3) (.tail (b := 1) (.single (.sb (x := tA) (by decide) rfl rfl rfl rfl))
    (.barTest (by decide) rfl rfl)) (.sb (x := tB) (by decide) rfl rfl rfl rfl)

/-- **Phase `0` knows the write** once `A` has arrived, **so `B` knows it from its test on**. -/
theorem handoffT_B_knows : KnowsS handoffT 4 tB 0 :=
  knowsS_of_leave (Lf := handoffT) (n := 2) (q := 3) (ph := .bar β 0)
    ⟨1, tA, .arrive β 0 .sync, by decide, rfl, ⟨_, rfl⟩,
      .single (.sb (x := tA) (by decide) rfl rfl rfl rfl)⟩
    (by decide) (j := tB) (pe := .test β 1 (some 0) (some 0)) rfl (.inr ⟨1, _, rfl⟩)

end FVM.Tests.Memory.Binding.LogicRaceSync
