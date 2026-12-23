import FVM.Tests.Concurrency.Pool.Toy
import FVM.Libraries.Concurrency.Pool.Single
import FVM.Libraries.Concurrency.Pool.Fair

/-!
# Tests of `FVM.Libraries.Concurrency.Pool.Single`

Sequential loops over the toy memory, run on their own and as a pool of one thread: the same
events, tagged with the main thread's id (`root`), and the same end (`run_single` on an instance,
and `#guard` on the computed runs). Three ends: a result, an error (a load of a cell that does not
exist), and a divergence (a loop that never finishes, whose pool of one thread is an infinite run,
`IsRun`).
The erring loop runs as its thread whatever its classifier: under the default, its error is `ub`;
classified `trap`, it is a defined end (`Prog.ofSeq`'s `κ`).
-/

namespace FVM.Tests.Concurrency.Pool.Single

open FVM FVM.Memory FVM.Concurrency FVM.Tests.Concurrency.Pool.Toy
open FVM.Tests.Core.Memory.Toy

/-- A loop: store the counter in cell 0, emit it, count up to 3. -/
def body (n : Nat) : SemM TErr TM Nat (Nat ⊕ Nat) := do
  acc (.store (0, 0) n)
  SemM.emit n
  pure (if n < 3 then .inl (n + 1) else .inr (n * 10))

/-- The loop as a pool program. -/
def seqProg : Prog TM TM TErr Nat Nat Nat Unit := Prog.ofSeq (Lens.self TM) body

/-- The pool run of one thread, read as the thread's. -/
def poolOut : Option (List Nat × Option Nat) :=
  match run seqProg (orc []) (Cfg.init mem₀ mem₀ 0) with
  | .ret l o => some (ownProj .root l, match o with
      | (.ok (), k) => match k.thr with
        | [th] => match th.status with
          | .done r => some r
          | _ => none
        | _ => none
      | _ => none)
  | .div _ => none

/-- The thread's own run. -/
def seqOut : Option (List Nat × Option Nat) :=
  match (iter body 0).run Orc.zero mem₀ with
  | .ret l (.ok r, _) => some (l, some r)
  | _ => none

#guard poolOut = some ([0, 1, 2, 3], some 30)
#guard poolOut = seqOut
-- every event of the pool run is the main thread's own event
#guard match run seqProg (orc []) (Cfg.init mem₀ mem₀ 0) with
  | .ret l _ => l = [0, 1, 2, 3].map tag0
  | .div _ => false

/-- **Conservative extension** on the instance: the pool of one thread is the loop. -/
example (po : POrc) :
    Out.single seqProg <$> run seqProg po (Cfg.init mem₀ mem₀ 0) =
      some <$> T.mapEv tag0 ((iter body 0).run (po.thr .root) mem₀) :=
  run_single (Lens.self TM) body po mem₀ 0

/-! ## An error -/

/-- A loop that emits its counter, then loads a cell that does not exist: UB. -/
def bad (n : Nat) : SemM TErr TM Nat (Nat ⊕ Nat) := do
  SemM.emit n
  let v ← acc (.load (0, 9))
  pure (.inr v)

def badProg : Prog TM TM TErr Nat Nat Nat Unit := Prog.ofSeq (Lens.self TM) bad

/-- A run's error, with the trace before it. -/
def errOf : T (Ev Nat Unit) (Out TM TM TErr Nat Nat Nat) → Option (List (Ev Nat Unit) × TErr)
  | .ret l (.error (_, .err e), _) => some (l, e)
  | _ => none

-- the pool of one thread ends in the thread's error, after the thread's event, as the loop does
#guard (errOf (run badProg (orc []) (Cfg.init mem₀ mem₀ 0))).isSome
#guard errOf (run badProg (orc []) (Cfg.init mem₀ mem₀ 0)) =
  match (iter bad 0).run Orc.zero mem₀ with
  | .ret l (.error e, _) => some (l.map tag0, e)
  | _ => none

/-- **Conservative extension** on the erring loop. -/
example (po : POrc) :
    Out.single badProg <$> run badProg po (Cfg.init mem₀ mem₀ 0) =
      some <$> T.mapEv tag0 ((iter bad 0).run (po.thr .root) mem₀) :=
  run_single (Lens.self TM) bad po mem₀ 0

/-- **Conservative extension whatever the classifier**: the erring loop with its errors classified
`trap`, a defined end, not undefined behaviour, runs as the loop. -/
example (po : POrc) :
    Out.single (Prog.ofSeq (M := Unit) (Lens.self TM) bad (fun _ => .trap)) <$>
        run (Prog.ofSeq (M := Unit) (Lens.self TM) bad (fun _ => .trap)) po
          (Cfg.init mem₀ mem₀ 0) =
      some <$> T.mapEv tag0 ((iter bad 0).run (po.thr .root) mem₀) :=
  run_single (Lens.self TM) bad po mem₀ 0 (fun _ => .trap)

-- the classifier is the program's: `trap` here, `ub` under the default
#guard (Prog.ofSeq (M := Unit) (Lens.self TM) bad (fun _ => .trap)).kind TErr.trap == .trap
#guard badProg.kind TErr.trap == .ub

/-! ## A divergence -/

/-- A loop that never finishes and emits nothing. -/
def spinBody (_ : Nat) : SemM TErr TM Nat (Nat ⊕ Nat) := pure (.inl 0)

def spinProg : Prog TM TM TErr Nat Nat Nat Unit := Prog.ofSeq (Lens.self TM) spinBody

/-- The scheduler that always answers `0`. -/
def po0 : POrc := ⟨fun _ => Orc.zero, fun _ => 0⟩

/-- Its pool of one thread is an infinite run that stays at the start. -/
theorem spin_isRun : IsRun spinProg po0 (fun _ => Cfg.init mem₀ mem₀ 0) (fun _ => []) :=
  fun _ => rfl

/-- **`run_single` on a divergence**: the pool of one thread diverges (`IsRun.run_div`), so the loop
does. -/
example : ∃ s, (iter spinBody 0).run Orc.zero mem₀ = .div s := by
  obtain ⟨s, hs⟩ := spin_isRun.run_div
  have h := run_single (M := Unit) (Lens.self TM) spinBody po0 mem₀ 0
  have hs' : run (Prog.ofSeq (M := Unit) (Lens.self TM) spinBody) po0
      (Cfg.init ((Lens.self TM).get mem₀) mem₀ 0) = .div s := hs
  rw [hs'] at h
  cases hx : (iter spinBody 0).run Orc.zero mem₀ with
  | div s' => exact ⟨s', rfl⟩
  | ret l a =>
    rw [show po0.thr .root = Orc.zero from rfl, hx] at h
    cases h

end FVM.Tests.Concurrency.Pool.Single
