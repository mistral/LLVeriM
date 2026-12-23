import FVM.Libraries.Concurrency.Pool.Facets.Blind
import FVM.Libraries.Concurrency.Pool.Facets.Keyed
import FVM.Libraries.Concurrency.Pool.Shape

/-!
# Tests of `FVM.Libraries.Concurrency.Pool.Facets.Blind`: a detach moved after its target's event

`prog`: a language without memory, as in `FVM.Tests.Concurrency.Pool.Blind`, with a detach: a
thread's control is its remaining code, whose instructions emit a number, spawn a thread, detach a
thread or fail. It is blind, emits at most one event per step, its hook emits nothing, and its
errors are silent (`blind`, `oneEvent`, `extFree`, `quietEnds`). It requests no barrier
(`noBarReq`) and its join faults are `ub` (the default), so no thread that has not faulted takes a
join or a barrier fault that ends its run after a `ub` fault (`NoPoolEndAfterUB.of_noBarReq`), as
the closures ask (`hxo`).

`code₀`: the main thread spawns `[0]`, which emits `7`; it detaches `[0]`, then fails (undefined
behaviour). The run that detaches before the child emits ends in that fault (`faultRun_L`). Swapping
the detach and the child's event keeps each facet's order but not the common-thread order
(`FVM.Tests.Concurrency.Pool.Facets`), so `reinterleaveClosed_sameFacets` makes it a run of
arbitrary continuation with a `ub` fault; it is also a run of another schedule
(`run_fault'`). The whole-move and keyed closures apply to the program (`blockClosedF`,
`stopBlockClosedF`, `PostUB.Reports.of_keyBlocksF`). The run's detach is good after the log before it
(`LogShape.detachOk`) and its failed join, if it had one, would be last (`PostUB.FaultRun.stop_failLast`).
The thread forms (`Pool.Local`, `Pool.Keyed`) are tested in `FVM.Tests.Concurrency.Pool.Blind`
and `FVM.Tests.Concurrency.Pool.Keyed`; `Pool.Facets.Local` and `Pool.Facets.Keyed` are tested here.
-/

namespace FVM.Tests.Concurrency.Pool.Facets.Blind

open FVM FVM.Memory FVM.Concurrency

/-- The language's instructions. -/
inductive Ins where
  /-- emit `n` -/
  | out (n : Nat)
  /-- spawn a thread running `code` -/
  | spawn (code : List Ins)
  /-- detach thread `t` -/
  | detach (t : Tid)
  /-- fail: undefined behaviour -/
  | fail

/-- A thread's control: its remaining code. -/
abbrev Ctl := List Ins

/-- One instruction's events and end; past the last instruction the thread finishes with `0`. -/
def res : Ctl → List Nat × Except Bool (Next Unit Unit Ctl Nat)
  | [] => ([], .ok (.done 0))
  | .out n :: c => ([n], .ok (.cont c))
  | .spawn code :: c => ([], .ok (.spawn code () fun _ => c))
  | .detach t :: c => ([], .ok (.block (.detach t c)))
  | .fail :: _ => ([], .error true)

/-- The program: one instruction per step, no memory. -/
def prog : Prog Unit Unit Bool Nat Ctl Nat Empty where
  L := Lens.self Unit
  step _ c := fun _ => ExceptT.mk fun s => T.ret (res c).1 ((res c).2, s)

theorem run_step (i : Tid) (c : Ctl) (o : Orc) (s : Unit) :
    (prog.step i c).run o s = T.ret (res c).1 ((res c).2, s) := rfl

theorem blind : prog.Blind where
  step i c o s m m' l r s₁ h := by
    cases m; cases m'
    exact ⟨r, s₁, h, Prog.REqv.refl _ _, Prog.SEq.refl _ _, rfl⟩
  cond i c o s l q c' s₁ h := by
    rw [run_step] at h
    simp only [T.ret.injEq, Prod.mk.injEq] at h
    obtain ⟨-, h, -⟩ := h
    rcases c with _ | ⟨_ | _ | _ | _, c⟩ <;> simp [res] at h

theorem extFree : prog.ExtFree := fun m as => ⟨m, by
  cases as with
  | nil => rfl
  | cons a _ => exact a.elim⟩

theorem oneEvent : prog.OneEvent := by
  intro k i th c o l r s₁ l' rs k' hrun ha
  rw [run_step] at hrun
  simp only [T.ret.injEq, Prod.mk.injEq] at hrun
  obtain ⟨rfl, rfl, -⟩ := hrun
  have hm : (tagMem prog i k.mem (prog.L.get s₁) : List (Ev Nat Empty)) = [] := rfl
  rcases c with _ | ⟨_ | _ | _ | _, c⟩ <;>
    simp only [res, Cfg.answer, Next.fault, T.ret.injEq, Prod.mk.injEq] at ha <;>
    obtain ⟨rfl, -, -⟩ := ha <;> simp [tagEv, hm, Next.evs]

/-- No step requests a barrier. -/
theorem noBarReq : prog.NoBarReq := by
  intro i c o s l nx s₁ h q hq
  rw [run_step] at h
  simp only [T.ret.injEq, Prod.mk.injEq] at h
  obtain ⟨-, h, -⟩ := h
  subst hq
  rcases c with _ | ⟨_ | _ | _ | _, c⟩ <;> simp [res] at h

/-- An error emits nothing. -/
theorem quietEnds : prog.QuietEnds := by
  intro k i th c o l e s₁ l' rs k' hrun _ ha
  rw [run_step] at hrun
  simp only [T.ret.injEq, Prod.mk.injEq] at hrun
  obtain ⟨rfl, he, -⟩ := hrun
  simp only [Cfg.answer, T.ret.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, -, -⟩ := ha
  have hm : (tagMem prog i k.mem (prog.L.get s₁) : List (Ev Nat Empty)) = [] := rfl
  have : (tagEv i (res c).1 : List (Ev Nat Empty)) = [] := by
    rcases c with _ | ⟨_ | _ | _ | _, c⟩ <;> simp_all [res, tagEv]
  rw [this, hm]; rfl

/-- The main thread spawns `[0]` (which emits `7`), detaches it, and fails. -/
def code₀ : Ctl := [.spawn [.out 7], .detach [0], .fail]

/-- The start. -/
def k₀ : Cfg Unit Unit Nat Ctl Nat := Cfg.init () () code₀

/-- No thread that has not faulted takes a join or a barrier fault that ends its run after a `ub`
fault. -/
theorem hxo (po : POrc) : NoPoolEndAfterUB prog po k₀ :=
  NoPoolEndAfterUB.of_noBarReq noBarReq (fun _ => rfl) (Cfg.init_noBarWait () () code₀)

/-- The main thread spawns, requests the detach and is answered, then the child emits, and the main
thread fails. -/
def po : POrc := ⟨fun _ => Orc.zero, fun n => [0, 0, 0, 1, 0].getD n 0⟩

/-- The same until the request, then the child emits before the detach is answered. -/
def po' : POrc := ⟨fun _ => Orc.zero, fun n => [0, 0, 1, 0, 0].getD n 0⟩

/-- The run: spawn, detach, the child's `7`. -/
def L : List (Ev Nat Empty) := [([], .spawn [0]), ([], .detach [0]), ([0], .ev 7)]

/-- The detach and the child's event swapped. -/
def L' : List (Ev Nat Empty) := [([], .spawn [0]), ([0], .ev 7), ([], .detach [0])]

/-- The log, the faulting thread and the fault of a run that ends in a fault. -/
def faultLog :
    T (Ev Nat Empty) ((Nat × Cfg Unit Unit Nat Ctl Nat) ⊕ Out Unit Unit Bool Nat Ctl Nat) →
      Option (List (Ev Nat Empty) × Tid × Fault Bool)
  | .ret l (.inr (.error (i, f), _)) => some (l, i, f)
  | _ => none

theorem run_fault : faultLog (runN prog po 5 (0, k₀)) = some (L, .root, .err true) := by
  decide +kernel

/-- **The swapped log is a run of another schedule**, which lets the child emit while the detach
waits for its answer. -/
theorem run_fault' : faultLog (runN prog po' 5 (0, k₀)) = some (L', .root, .err true) := by
  decide +kernel

theorem faultRun_L : PostUB.FaultRun (ε := Bool) .stop prog po k₀ L .root (.err true) := by
  have h := run_fault
  cases hr : runN prog po 5 (0, k₀) with
  | div s => rw [hr] at h; cases h
  | ret l r =>
    rw [hr] at h
    have hs := runN_sound prog po k₀ 0 5 l r hr
    match r, hs, h with
    | .inr (.error (i, f), k'), hs, h =>
      simp only [faultLog, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨k, l₁, l₂, hk, he, hl⟩ := hs
      exact ⟨l₁, k, l₂, k', hk, he, by simpa using hl⟩
    | .inl _, _, h => simp [faultLog] at h
    | .inr (.ok (), _), _, h => simp [faultLog] at h

/-- **The detach can move after its target's event**: the swap keeps each facet's order, so it is a
run of arbitrary continuation with a `ub` fault. -/
example : ∃ i f, f.kind prog.kind prog.poolKinds = .ub ∧
    PostUB.FaultRun (ε := Bool) .arb prog po k₀ L' i f :=
  reinterleaveClosed_sameFacets blind extFree oneEvent quietEnds (Cfg.init_waitsOk () () code₀ [])
    (hxo po) L L' .root (.err true) rfl (stop_arb faultRun_L) (SameFacets.of_threads (by decide))

/-- **The common-thread closure follows from the facet closure.** -/
example : ReinterleaveClosed (ε := Bool) SameCommon prog po k₀ :=
  (reinterleaveClosed_sameFacets blind extFree oneEvent quietEnds
    (Cfg.init_waitsOk () () code₀ []) (hxo po)).sameCommon

/-- **The whole-move closures apply**: under arbitrary continuation, and for the runs that end at
their first fault, each giving the thread form. -/
example : BlockClosed (ε := Bool) (fun ms => ∃ t, (arbSys prog po blind extFree).Runs (k₀, []) ms t)
    prog po k₀ :=
  (blockClosedF blind extFree quietEnds (Cfg.init_waitsOk () () code₀ []) (hxo po)).blockClosed

example : StopBlockClosed (ε := Bool) (StopMoves prog po k₀) prog po k₀ :=
  (stopBlockClosedF blind extFree (Cfg.init_waitsOk () () code₀ [])).stopBlockClosed

/-- **The keyed closure applies**, with no keys: a report by truncation is one under any model that
accepts the same logs. -/
example (Mdl : RunModel (Ev Nat Empty)) (h : PostUB.Reports (ε := Bool) .stop Mdl prog po k₀) :
    PostUB.Reports (ε := Bool) .stop Mdl prog po k₀ :=
  PostUB.Reports.of_keyBlocksF blind.keyBlind (Cfg.init_waitsOk () () code₀ [])
    (fun ms _ _ hm => ⟨ms, SameProj.refl ms, hm⟩) h

/-- **The run's detach is good after the log before it**: `[0]` was spawned, neither joined nor
detached. -/
example : DetachOk k₀ ([([], .spawn [0])] : List (Ev Nat Empty)) [0] :=
  (PostUB.FaultRun.shape_init faultRun_L).detachOk (A := [([], .spawn [0])]) (B := [([0], .ev 7)]) rfl

/-- **The run's failed join, if it had one, would be its last entry.** -/
example : FailLast L := PostUB.FaultRun.stop_failLast faultRun_L

end FVM.Tests.Concurrency.Pool.Facets.Blind
