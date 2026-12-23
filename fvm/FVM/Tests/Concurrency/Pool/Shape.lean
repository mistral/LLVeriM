import FVM.Libraries.Concurrency.Pool.Shape
import FVM.Tests.Concurrency.Pool.Toy

/-!
# Tests of `FVM.Libraries.Concurrency.Pool.Shape`: the shape of a run with a failed join

On the toy language (`FVM.Tests.Concurrency.Pool.Toy`), the main thread of `badJ` stores the
code of the id `[5]` and loads it into a register, spawns `[0]`, then joins `[5]`, which does not
exist. Always scheduling the first thread that can move, the run ends in the failed join (`logB`):

* has the pool's shape (`shape_logB`): in particular its failed join reads off the log before it
  that `[5]` was never created (`JoinFail.Holds`);
* has at most one failed join, as every run that ends at its first fault
  (`PostUB.FaultRun.stop_badJoins`), here exactly one (`badJoins`), so no two for one reason
  (`PostUB.FaultRun.stop_failOnce`), and no barrier event (`NoBar`);
* a log that spawns `[0]` twice has not the shape, so no run has it (`not_reach_twice`), also
  when the first spawn orders nothing (`not_shape_twiceA`: a spawn of either kind creates its
  child);
* a log whose spawns are all of kind `sync` has `SyncSpawns`, one with a spawn of kind `unsync`
  has not;
* its failed join is its last entry (`PostUB.FaultRun.stop_failLast`); a log that detaches `[0]` twice, or
  detaches it before it is created, has not the shape (`DetachOk`).

**Conditions on the step function** (`Prog.NoDetachReq.of_rets`, `Prog.SyncSpawns.of_rets`): the
toy's step may request a detach and spawn a thread that orders nothing, so the toy program meets
neither condition; the program whose step is the toy's with each end mapped by `tame`, a detach
turned into going on and every spawn made one that orders, meets both, from what its step returns
alone.
-/

namespace FVM.Tests.Concurrency.Pool.Shape

open FVM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy FVM.Tests.Concurrency.Pool.Toy

/-- The main thread's code: store the code of `[5]` at cell `1` and load it into register `2`,
spawn a thread that stores `2` at cell `0`, then join the thread whose id is in register `2`. -/
def badJ : List Ins := [.st 1 (Tid.enc [5]), .ld 2 1, .spawn 3 [.st 0 2], .join 0 2]

/-- The start's configuration: the main thread at `badJ`. -/
abbrev k0 : Cfg TM TM Nat Ctl Nat := Cfg.init mem₀ mem₀ { code := badJ }

/-- The schedule that always takes the first thread that can move. -/
abbrev po0 : POrc := orc []

/-- The log and the faulting thread of a run that ends in a join fault. -/
def joinFaultLog :
    T (Ev Nat Unit) ((Nat × Cfg TM TM Nat Ctl Nat) ⊕ Out TM TM TErr Nat Ctl Nat) →
      Option (List (Ev Nat Unit) × Tid)
  | .ret l (.inr (.error (i, .join _ _), _)) => some (l, i)
  | _ => none

/-- The log of the run that ends in the failed join: the spawn, and the failed join's event. -/
def logB : List (Ev Nat Unit) := [([], .spawn [0]), ([], .badJoin [5] .absent)]

theorem run_faultB : joinFaultLog (runN prog po0 5 (0, k0)) = some (logB, .root) := by
  decide +kernel

theorem faultRun_logB :
    ∃ t why, PostUB.FaultRun (ε := TErr) .stop prog po0 k0 logB .root (.join t why) := by
  have h := run_faultB
  cases hr : runN prog po0 5 (0, k0) with
  | div s => rw [hr] at h; cases h
  | ret l r =>
    rw [hr] at h
    have hs := runN_sound prog po0 k0 0 5 l r hr
    match r, hs, h with
    | .inr (.error (i, .join t why), k'), hs, h =>
      simp only [joinFaultLog, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨k, l₁, l₂, hk, he, hl⟩ := hs
      exact ⟨t, why, l₁, k, l₂, k', hk, he, by simpa using hl⟩
    | .inr (.error (_, .err _), _), _, h => simp [joinFaultLog] at h
    | .inr (.error (_, .bar _ _), _), _, h => simp [joinFaultLog] at h
    | .inl _, _, h => simp [joinFaultLog] at h
    | .inr (.ok (), _), _, h => simp [joinFaultLog] at h

/-- **The run that ends in the failed join has the pool's shape.** -/
theorem shape_logB : LogShape k0 logB :=
  let ⟨_, _, h⟩ := faultRun_logB
  h.shape_init

/-- The failed join of `[5]` is right: no `spawn [5]` before it, and `[5]` is not the start's. -/
example : JoinFail.Holds k0 ([([], .spawn [0])] : List (Ev Nat Unit)) [] [5] .absent :=
  (shape_logB [([], .spawn [0])] ([], .badJoin [5] .absent) [] rfl).2

/-- At most one failed join, here exactly one, and no barrier event. -/
example : badJoins logB ≤ 1 := let ⟨_, _, h⟩ := faultRun_logB; h.stop_badJoins
example : FailOnce logB := let ⟨_, _, h⟩ := faultRun_logB; h.stop_failOnce
#guard badJoins logB = 1

example : NoBar logB := by unfold NoBar; decide

/-- The failed join is the run's last entry. -/
example : FailLast logB := let ⟨_, _, h⟩ := faultRun_logB; h.stop_failLast

/-! ## Detaches -/

/-- A log that detaches `[0]` twice. -/
def detTwice : List (Ev Nat Unit) := [([], .spawn [0]), ([], .detach [0]), ([], .detach [0])]

/-- **A thread detached already is not detached again**: the second detach is not good. -/
theorem not_shape_detTwice : ¬ LogShape k0 detTwice := fun h =>
  (h.detachOk (A := [([], .spawn [0]), ([], .detach [0])]) (B := []) rfl).2.2 (.inr ⟨[], by simp⟩)

/-- **A thread never created is not detached.** -/
theorem not_shape_detAbsent : ¬ LogShape k0 ([([], .detach [0])] : List (Ev Nat Unit)) :=
    fun h => by
  rcases (h.detachOk (A := []) (B := []) rfl).1 with h1 | ⟨u, kd, h1⟩
  · revert h1; decide
  · cases h1

/-- A log that spawns `[0]` twice. -/
def twice : List (Ev Nat Unit) := [([], .spawn [0]), ([], .spawn [0])]

theorem not_shape_twice : ¬ LogShape k0 twice := fun h =>
  (h [([], .spawn [0])] ([], .spawn [0]) [] rfl).2 (.inr ⟨[], by simp⟩)

/-- **No run spawns a thread twice.** -/
theorem not_reach_twice : ¬ ∃ k, Reach prog po0 k0 twice k := fun ⟨_, hr⟩ =>
  not_shape_twice ((hr.toPostUB (ε := TErr) (u := .stop)).shape (Cfg.init_shapeInv _ _ _)).2

/-! ## A spawn that orders nothing -/

/-- A log that spawns `[0]` twice, first with a spawn that orders nothing. -/
def twiceA : List (Ev Nat Unit) := [([], .spawn [0] .unsync), ([], .spawn [0])]

/-- A spawn that orders nothing creates its child: a second spawn of it has not the shape. -/
theorem not_shape_twiceA : ¬ LogShape k0 twiceA := fun h =>
  (h [([], .spawn [0] .unsync)] ([], .spawn [0]) [] rfl).2 (.inr ⟨[], .unsync, by simp⟩)

example : SyncSpawns logB := by
  intro e he t h
  simp only [logB, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> cases h

example : ¬ SyncSpawns twiceA := fun h => h _ (.head _) [0] rfl

/-! ## Conditions on the step function -/

/-- A control at one instruction, `ins`. -/
def at1 (ins : Ins) : Ctl := { code := [ins] }

/-- **The toy requests a detach**: at `detachSelf` its step returns one. -/
example : ¬ prog.NoDetachReq := fun h =>
  h .root (at1 .detachSelf) Orc.zero mem₀ [] (.block (.detach .root (at1 .detachSelf).next)) mem₀
    rfl .root _ rfl

/-- **The toy spawns a thread that orders nothing**: at `async` its step returns such a spawn. -/
example : ¬ prog.SyncSpawns := fun h =>
  h .root (at1 (.async 0 [])) Orc.zero mem₀ [] { code := [] } mem₀ _ mem₀ rfl

/-- A step's end with a detach turned into going on, and every spawn made one that orders. -/
def tame : Next TM TM Ctl Nat → Next TM TM Ctl Nat
  | .block (.detach _ k) => .cont k
  | .spawn c₀ s₀ k _ => .spawn c₀ s₀ k
  | nx => nx

/-- The toy program with each step's end tamed. -/
def progT : Prog TM TM TErr Nat Ctl Nat Unit :=
  { L := Lens.self TM, step := fun i c => tame <$> step i c }

/-- **The tamed toy never requests a detach**, read off its step: a tamed end is no detach
request. -/
example : progT.NoDetachReq :=
  Prog.NoDetachReq.of_rets fun _ _ => Rets.map fun nx => by
    intro t k h
    cases nx with
    | block w => cases w <;> cases h
    | _ => cases h

/-- **The tamed toy's spawns all order**, read off its step: a tamed end is no spawn of kind
`unsync`. -/
example : progT.SyncSpawns :=
  Prog.SyncSpawns.of_rets fun _ _ => Rets.map fun nx => by
    intro c₀ s₀ k h
    cases nx with
    | block w => cases w <;> cases h
    | _ => cases h

end FVM.Tests.Concurrency.Pool.Shape
