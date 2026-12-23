import FVM.Libraries.Concurrency.Pool.Shape.Barrier
import FVM.Tests.Concurrency.Pool.Shape

/-!
# Tests of `FVM.Libraries.Concurrency.Pool.Shape.Barrier`: barriers in the log of `badJ`'s runs

On the program `badJ` of `FVM.Tests.Concurrency.Pool.Shape`.

**Arrivals before leaves** (`not_reach_leaveFirst`): a log that leaves phase `0` of a barrier
before an arrival at it is no run's log (`Reach.arrivesFirst`). **Barrier ids**: along every run
from the start under arbitrary continuation, no thread has a barrier's id
(`PostUB.Reach.get_none_of_bar`, which holds under either rule).

**Arbitrary continuation** (`arb_newBar_logB`): after the failed join, the faulted main thread may
create a barrier (`PostUB.Reach.arb_newBar`), so a run with the fault under `arb` has a barrier event
although the program requests no barrier (`not_noBar_arb`).

**A program that requests no barrier, from its step** (`prog_noBarReq`): the toy's step never
returns a barrier request (`step_noBarReq`), so the toy program never requests one
(`Prog.NoBarReq.of_rets`), and its run that ends in the failed join has no barrier event
(`PostUB.FaultRun.stop_noBar`).
-/

namespace FVM.Tests.Concurrency.Pool.Shape.Barrier

open FVM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy FVM.Tests.Concurrency.Pool.Toy
open FVM.Tests.Concurrency.Pool.Shape

/-! ## Arrivals before leaves, and barrier ids -/

/-- A log that leaves phase `0` of barrier `[0]` before the main thread arrives at it. -/
def leaveFirst : List (Ev Nat Unit) := [([0], .leave [0] 0 (some 0)), (.root, .arrive [0] 0)]

/-- **No run leaves a phase before an arrival at it.** -/
theorem not_reach_leaveFirst : ¬ ∃ k, Reach prog po0 k0 leaveFirst k := fun ⟨_, hr⟩ =>
  hr.arrivesFirst [([0], .leave [0] 0 (some 0))] (.root, .arrive [0] 0) [] [0] 0 rfl
    (.inl ⟨_, _, rfl⟩) _ (List.mem_singleton_self _) (.inl ⟨_, rfl⟩)

/-- **Along a run from the start, no thread has a barrier's id**, under arbitrary continuation
too. -/
example {L : List (Ev Nat Unit)} {k : Cfg TM TM Nat Ctl Nat} {A : List (Tid × Fault TErr)}
    (h : PostUB.Reach .arb prog po0 k0 L k A) {b : Tid} {o : Bar} (ho : k.bar? b = some o) :
    k.get b = none :=
  h.get_none_of_bar ho

/-! ## A program that requests no barrier, from its step -/

/-- **The toy's step never returns a barrier request**: each instruction's step ends in a `pure`
after its accesses, and none of those ends is a barrier request. -/
theorem step_noBarReq (i : Tid) (c : Ctl) : Rets Next.NoBarReq (step i c) := by
  unfold step
  repeat' first
    | exact Rets.pure (by intro _ h; cases h)
    | (refine Rets.bind fun _ => ?_)
    | split

/-- **The toy program never requests a barrier.** -/
theorem prog_noBarReq : prog.NoBarReq := Prog.NoBarReq.of_rets step_noBarReq

/-- So its run that ends in the failed join has no barrier event. -/
example : NoBar logB :=
  let ⟨_, _, h⟩ := faultRun_logB
  h.stop_noBar prog_noBarReq (Cfg.init_noBarWait _ _ _)

/-! ## Arbitrary continuation -/

/-- **After its failed join, the main thread may create a barrier** under arbitrary continuation:
the run with the fault, then a `newBar` of the main thread, is a run with that fault under
`arb`. -/
theorem arb_newBar_logB :
    ∃ f b, b ≠ Tid.root ∧
      PostUB.FaultRun (ε := TErr) .arb prog po0 k0 (logB ++ [(.root, .newBar b)]) .root f := by
  obtain ⟨t, w, l, k, l', k', hr, he, hl⟩ := faultRun_logB
  have hU : PostUB.Reach .arb prog po0 k0 (l ++ l') k' [(.root, .join t w)] :=
    .fault rfl rfl hr.toPostUB (fun _ h => by cases h) he
  -- the faulted main thread has not finished
  obtain ⟨th, hth, hid, hnd⟩ : ∃ th, k'.get .root = some th ∧ th.id = .root ∧
      ∀ r, th.status ≠ .done r := by
    rcases he.join with ⟨th, c, l₁, s', _, hth, hst, _, _, _, rfl⟩ |
      ⟨th, hth, ⟨g, hst⟩ | ⟨c, hst⟩, _, rfl⟩
    · exact ⟨{ th with st := s', hist := th.hist ++ l₁, status := th.status },
        by rw [Cfg.get_save _ _ hth]; simp, by simpa using Cfg.get_id hth, by simp [hst]⟩
    · exact ⟨th, hth, Cfg.get_id hth, by simp [hst]⟩
    · exact ⟨th, hth, Cfg.get_id hth, by simp [hst]⟩
  obtain ⟨k₂, h2⟩ := hU.arb_newBar (List.mem_singleton_self _) hth hnd (fun _ => rfl)
    { code := [] }
  have hb : th.next ≠ Tid.root := by simp only [Thr.next, hid]; exact Tid.child_ne_root _ _
  refine ⟨.join t w, th.next, hb, [(.root, .join t w)], ArbRun.reach (k := k₂) ?_,
    List.mem_singleton_self _⟩
  rw [hl]
  exact h2

/-- **A run with the fault under `arb` has a barrier event**, although `badJ` requests none. -/
theorem not_noBar_arb :
    ¬ ∀ L i f, PostUB.FaultRun (ε := TErr) .arb prog po0 k0 L i f → NoBar L := by
  intro h
  obtain ⟨f, b, -, hf⟩ := arb_newBar_logB
  have := h _ _ _ hf (.root, .newBar b) (by simp)
  simp [PoolEv.isBarOrRdv] at this

end FVM.Tests.Concurrency.Pool.Shape.Barrier
