import FVM.Core.Effects.Replay

/-!
# Tests for `FVM.Core.Effects.Replay`

Over the smallest state with counters (`Ticks`): a sequence of choices of mixed kinds reads its
oracles in order (`SemM.run_mapM_choose`), internal choices at `Orc.ofList` return the list
(`SemM.run_replicate_chooseInt_ofList`), and a computation with a bind, a loop and two kinds of
choice, which reads its oracles at its counters, runs at the replay of its record as at its oracle
(`TickReadAt.replay`, `TickReadAt.ofList`).
-/

namespace FVM.Tests.Core.Effects.Replay

open FVM

/-- The computations of the tests: no error, state `Ticks`, no event. -/
abbrev TM := SemM Unit Ticks Unit

/-- Three choices of mixed kinds return the answers in order, and advance each counter by its
kind's count. -/
example (o : Orc) :
    ([.int, .env, .int].mapM (choose : ChoiceKind → TM Nat)).run o {} =
      .ret [] (.ok [o.int 0, o.env 0, o.int 1], ⟨2, 1⟩) := by
  rw [SemM.run_mapM_choose, Orc.reads_eq]; rfl

/-- Three internal choices at `ofList [4, 5, 6] []` return `[4, 5, 6]`. -/
example : ((List.replicate [4, 5, 6].length ChoiceKind.int).mapM (choose : ChoiceKind → TM Nat)).run
    (Orc.ofList [4, 5, 6] []) ({} : Ticks) =
      .ret [] (.ok [4, 5, 6], HasTicks.setTicks ({} : Ticks) ⟨[4, 5, 6].length, 0⟩) :=
  SemM.run_replicate_chooseInt_ofList (σ := Ticks) [4, 5, 6] [] {} rfl

/-- A computation with an environment answer, then a loop of internal choices as many as it says
(at most three): what a program that asks its environment for a count reads. -/
def askLoop : TM Nat := do
  let n ← chooseEnv
  forIn (List.range (min n 3)) 0 fun _ b => do
    let v ← (chooseInt : TM Nat)
    pure (ForInStep.yield (b + v))

theorem askLoop_tickRead : TickRead askLoop :=
  TickRead.bind (fun s => TickReadAt.choose .env s) fun _ =>
    TickRead.forIn (fun _ _ => TickRead.bind (fun s => TickReadAt.choose .int s)
      fun _ => TickRead.pure _) 0

/-- The oracle of the run: two loop rounds, internal answers `10, 11, …`. -/
def orc : Orc := ⟨fun i => 10 + i, fun _ => 2⟩

theorem askLoop_run : askLoop.run orc {} = .ret [] (.ok 21, ⟨2, 1⟩) := rfl

/-- **Replay**: the run at the replay of `orc` up to its final counters is the same run. -/
example : askLoop.run (orc.replay ⟨2, 1⟩) {} = .ret [] (.ok 21, ⟨2, 1⟩) :=
  (askLoop_tickRead {}).replay askLoop_run

/-- **Replay from lists**: the recorded answers, `[10, 11]` and `[2]`, as `Orc.ofList`. -/
example : askLoop.run (Orc.ofList [10, 11] [2]) {} = .ret [] (.ok 21, ⟨2, 1⟩) :=
  (askLoop_tickRead {}).ofList askLoop_run fun k n _ hn => by
    cases k
    · have : n < 2 := hn
      match n, this with
      | 0, _ => rfl
      | 1, _ => rfl
    · have : n < 1 := hn
      match n, this with
      | 0, _ => rfl

end FVM.Tests.Core.Effects.Replay
