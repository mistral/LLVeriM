import FVM.Libraries.Concurrency.Pool.Shape.Rendezvous
import FVM.Tests.Concurrency.Pool.Shape

/-!
# Tests of `FVM.Libraries.Concurrency.Pool.Shape.Rendezvous`: slots in the log

**Slots first, decided** (`SlotsFirst.decidable`): a log that arrives at phase `0` of a barrier
and at meeting `0` of a rendezvous before it leaves either (`inOrder`) has its slots first; a log
that leaves a meeting before an arrival at it (`meetLeaveFirst`) has not, nor has one that leaves
phase `0` of a barrier before an arrival at meeting `0` of a rendezvous with the same id (`mixed`).
That last log has its barrier arrivals first and its meeting arrivals first (`ArrivesFirst`,
`MeetsFirst`), each of which reads one kind of object only: only ids that no barrier shares with
a rendezvous (`Cfg.ObjsOk`) rule it out.

**A true test leaves its phase** (`PoolEv.slotOut?`): a log with a test that found phase `0` of a
barrier completed before an arrival at that phase (`testFirst`) has neither its slots first nor its
barrier arrivals first; a log that arrives first, and whose only test before the arrival found its
phase not completed (`arriveFirst`), has both.

**On the runs of `badJ`** (`FVM.Tests.Concurrency.Pool.Shape`): the start's configuration has
sound pool objects (`Cfg.init_objsOk`), so no run of the program has either failing log
(`Reach.slotsFirst`, `Reach.meetsFirst`), its run that ends in the failed join has its slots first
(`PostUB.FaultRun.slotsFirst`), and along every run from the start, under arbitrary continuation,
the objects stay sound (`PostUB.Reach.objsOk`).
-/

namespace FVM.Tests.Concurrency.Pool.Shape.Rendezvous

open FVM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy FVM.Tests.Concurrency.Pool.Toy
open FVM.Tests.Concurrency.Pool.Shape

/-! ## Slots first, decided -/

/-- A log in slot order: the main thread creates barrier `[0]` and rendezvous `[1]`, arrives at
phase `0` of the barrier and at meeting `0` of the rendezvous, then leaves both. -/
def inOrder : List (Ev Nat Unit) :=
  [([], .newBar [0]), ([], .rdv [1] .new), ([], .arrive [0] 0), ([], .rdv [1] (.meet 0 .sync)),
    ([], .leave [0] 0 (some 0)), ([], .rdv [1] (.gathered 0))]

/-- **A log in slot order has its slots first.** -/
theorem slotsFirst_inOrder : SlotsFirst inOrder := by decide

/-- A log that leaves meeting `0` of rendezvous `[1]` before the main thread arrives at it. -/
def meetLeaveFirst : List (Ev Nat Unit) :=
  [([0], .rdv [1] (.gathered 0)), ([], .rdv [1] (.meet 0 .unsync))]

/-- **A leave of a meeting before an arrival at it, of either kind, breaks the slot order.** -/
theorem not_slotsFirst_meetLeaveFirst : ¬ SlotsFirst meetLeaveFirst := by decide

/-- A log that leaves phase `0` of barrier `[1]` before the main thread arrives at meeting `0` of
rendezvous `[1]`. -/
def mixed : List (Ev Nat Unit) := [([0], .leave [1] 0 (some 0)), ([], .rdv [1] (.meet 0 .sync))]

/-- **A barrier's leave before a meeting's arrival on the same id and number breaks the slot
order.** -/
theorem not_slotsFirst_mixed : ¬ SlotsFirst mixed := by decide

/-- **The same log has its barrier arrivals first**: it arrives at no barrier. -/
theorem arrivesFirst_mixed : ArrivesFirst mixed := by
  intro A d B b n hL hd e he hel
  rcases A with _ | ⟨x, _ | ⟨y, A⟩⟩
  · cases he
  · simp only [mixed, List.cons_append, List.nil_append, List.cons.injEq] at hL
    obtain ⟨-, rfl, -⟩ := hL
    rcases hd with ⟨kd, nd, hd⟩ | ⟨kd, hd⟩ <;> cases hd
  · simp [mixed] at hL

/-- **The same log has its meeting arrivals first**: it leaves no meeting. -/
theorem meetsFirst_mixed : MeetsFirst mixed := by
  intro A d B r n hL hd e he hel
  rcases A with _ | ⟨x, _ | ⟨y, A⟩⟩
  · cases he
  · simp only [mixed, List.cons_append, List.nil_append, List.cons.injEq] at hL
    obtain ⟨rfl, -, -⟩ := hL
    simp only [List.mem_singleton] at he
    subst he
    cases hel
  · simp [mixed] at hL

/-! ## A true test leaves its phase -/

/-- A log that tests barrier `[0]` at its phase `1`, finding phase `0` completed, before the main
thread arrives at phase `0`. -/
def testFirst : List (Ev Nat Unit) :=
  [([], .newBar [0]), ([0], .test [0] 1 (some 0) (some 0)), ([], .arrive [0] 0)]

/-- **A true test of a phase before an arrival at it breaks the slot order.** -/
theorem not_slotsFirst_testFirst : ¬ SlotsFirst testFirst := by decide

/-- **It breaks the barrier order too**: the true test leaves phase `0` before the arrival at it. -/
theorem not_arrivesFirst_testFirst : ¬ ArrivesFirst testFirst := fun h =>
  h [([], .newBar [0]), ([0], .test [0] 1 (some 0) (some 0))] ([], .arrive [0] 0) [] [0] 0 rfl
    (.inl ⟨_, _, rfl⟩) ([0], .test [0] 1 (some 0) (some 0)) (by simp) (.inr ⟨1, _, rfl⟩)

/-- A log that tests phase `0` of barrier `[0]` without finding it completed, then arrives at it,
then tests it again and finds it completed. -/
def arriveFirst : List (Ev Nat Unit) :=
  [([], .newBar [0]), ([0], .test [0] 0 none none), ([], .arrive [0] 0),
    ([0], .test [0] 1 (some 0) (some 0))]

/-- **A false test leaves no phase, and a true test after the arrivals keeps the slot order.** -/
theorem slotsFirst_arriveFirst : SlotsFirst arriveFirst := by decide

/-- **So the same log has its barrier arrivals first.** -/
theorem arrivesFirst_arriveFirst : ArrivesFirst arriveFirst := slotsFirst_arriveFirst.arrivesFirst

/-! ## On the runs of `badJ` -/

/-- **The start's configuration has sound pool objects**: no barrier and no rendezvous. -/
theorem objsOk_k0 : k0.ObjsOk := Cfg.init_objsOk _ _ _

/-- **No run of `badJ` leaves a barrier's phase before an arrival at a meeting on its id**: every
run from the start has its slots first. -/
theorem not_reach_mixed : ¬ ∃ k, Reach prog po0 k0 mixed k := fun ⟨_, hr⟩ =>
  not_slotsFirst_mixed (hr.slotsFirst (Cfg.init_shapeInv _ _ _) objsOk_k0)

/-- **No run of `badJ` leaves a meeting before an arrival at it**: every run from the start, whose
rendezvous number their meetings soundly, has its meeting arrivals first. -/
theorem not_reach_meetLeaveFirst : ¬ ∃ k, Reach prog po0 k0 meetLeaveFirst k := fun ⟨_, hr⟩ =>
  hr.meetsFirst objsOk_k0.meets [([0], .rdv [1] (.gathered 0))] _ [] [1] 0 rfl ⟨_, rfl⟩ _
    (List.mem_singleton_self _) rfl

/-- **The run that ends in the failed join has its slots first.** -/
example : SlotsFirst logB :=
  let ⟨_, _, h⟩ := faultRun_logB
  h.slotsFirst (Cfg.init_shapeInv _ _ _) objsOk_k0

/-- **Along a run from the start, the pool objects stay sound**, under arbitrary continuation
too. -/
example {L : List (Ev Nat Unit)} {k : Cfg TM TM Nat Ctl Nat} {A : List (Tid × Fault TErr)}
    (h : PostUB.Reach .arb prog po0 k0 L k A) : k.ObjsOk :=
  h.objsOk (Cfg.init_shapeInv _ _ _) objsOk_k0

end FVM.Tests.Concurrency.Pool.Shape.Rendezvous
