import FVM.Libraries.Concurrency.Pool.Blind

/-!
# Tests of `FVM.Libraries.Concurrency.Pool.Blind`: a memoryless program whose child's event moves
after the main thread's fault

`prog`: a language without memory (`μ`, `σ` both `Unit`, no memory events): a thread's control is
its remaining code, whose instructions emit a number, spawn a thread, join a thread or fail. It is
blind, emits at most one event per step, and its hook emits nothing, which is all it can emit
(`blind`, `oneEvent`, `extFree`). It requests no barrier (`noBarReq`) and its join faults are `ub`
(the default), so no thread that has not faulted takes a join or a barrier fault that ends its run
after a `ub` fault (`NoPoolEndAfterUB.of_noBarReq`).

`code₀`: the main thread spawns thread `[0]`, which emits `7`; it emits `1`, then joins thread
`[5]`, which does not exist: a bad join, a fault of kind `ub` with the join's event. The run that
lets the child emit first ends in that fault (`faultRun_L`). Its re-ordering that puts the child's
event after the fault keeps the common-thread order, so it is a run of arbitrary continuation with
a `ub` fault (`reinterleaveClosed_sameCommon`): the child goes on running after the main thread's
UB.
Truncation and arbitrary continuation then report the same faults on any model prefix-reachable
by such re-orderings (`rules_coincide_blind`).

`prog2` emits two events per step: its moves re-ordered whole are a run (`blockClosed`). The
programs that read the memory at keys are tested in `FVM.Tests.Concurrency.Pool.Keyed`, and a
program that reads its oracle at its thread's own counter in
`FVM.Tests.Concurrency.Pool.Replay`.
-/

namespace FVM.Tests.Concurrency.Pool.Blind

open FVM FVM.Memory FVM.Concurrency

/-- The language's instructions. -/
inductive Ins where
  /-- emit `n` -/
  | out (n : Nat)
  /-- spawn a thread running `code` -/
  | spawn (code : List Ins)
  /-- join thread `t` -/
  | join (t : Tid)
  /-- fail: undefined behaviour -/
  | fail
  /-- exit the process: a defined end -/
  | exit

/-- A thread's control: its remaining code. -/
abbrev Ctl := List Ins

/-- One instruction's events and end; past the last instruction the thread finishes with `0`. -/
def res : Ctl → List Nat × Except Bool (Next Unit Unit Ctl Nat)
  | [] => ([], .ok (.done 0))
  | .out n :: c => ([n], .ok (.cont c))
  | .spawn code :: c => ([], .ok (.spawn code () fun _ => c))
  | .join t :: c => ([], .ok (.block (.join t fun _ => c)))
  | .fail :: _ => ([], .error true)
  | .exit :: _ => ([], .error false)

/-- The program: one instruction per step, no memory. -/
def prog : Prog Unit Unit Bool Nat Ctl Nat Empty where
  L := Lens.self Unit
  step _ c := fun _ => ExceptT.mk fun s => T.ret (res c).1 ((res c).2, s)
  kind e := if e then .ub else .trap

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
    rcases c with _ | ⟨_ | _ | _ | _ | _, c⟩ <;> simp [res] at h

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
  rcases c with _ | ⟨_ | _ | t | _ | _, c⟩
  · simp only [res, Cfg.answer, Next.fault, T.ret.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, -, -⟩ := ha
    simp [tagEv, hm, Next.evs]
  · simp only [res, Cfg.answer, Next.fault, T.ret.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, -, -⟩ := ha
    simp [tagEv, hm, Next.evs]
  · simp only [res, Cfg.answer, Next.fault, T.ret.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, -, -⟩ := ha
    simp [tagEv, hm, Next.evs]
  · simp only [res, Cfg.answer, Next.fault] at ha
    split at ha
    · rename_i f _
      simp only [T.ret.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, -, -⟩ := ha
      cases f <;> simp [tagEv, hm, Fault.evs]
    · simp only [T.ret.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, -, -⟩ := ha
      simp [tagEv, hm, Next.evs]
  · simp only [res, Cfg.answer, T.ret.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, -, -⟩ := ha
    simp [tagEv, hm]
  · simp only [res, Cfg.answer, T.ret.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, -, -⟩ := ha
    simp [tagEv, hm]

/-- No step requests a barrier. -/
theorem noBarReq : prog.NoBarReq := by
  intro i c o s l nx s₁ h q hq
  rw [run_step] at h
  simp only [T.ret.injEq, Prod.mk.injEq] at h
  obtain ⟨-, h, -⟩ := h
  subst hq
  rcases c with _ | ⟨_ | _ | _ | _ | _, c⟩ <;> simp [res] at h

/-- An error emits nothing: the exit is silent. -/
theorem quietEnds : prog.QuietEnds := by
  intro k i th c o l e s₁ l' rs k' hrun _ ha
  rw [run_step] at hrun
  simp only [T.ret.injEq, Prod.mk.injEq] at hrun
  obtain ⟨rfl, he, -⟩ := hrun
  simp only [Cfg.answer, T.ret.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, -, -⟩ := ha
  have hm : (tagMem prog i k.mem (prog.L.get s₁) : List (Ev Nat Empty)) = [] := rfl
  have : (tagEv i (res c).1 : List (Ev Nat Empty)) = [] := by
    rcases c with _ | ⟨_ | _ | _ | _ | _, c⟩ <;> simp_all [res, tagEv]
  rw [this, hm]; rfl

/-- The main thread spawns `[0]` (which emits `7`), emits `1`, and joins `[5]`, which does not
exist. -/
def code₀ : Ctl := [.spawn [.out 7], .out 1, .join [5]]

/-- The start. -/
def k₀ : Cfg Unit Unit Nat Ctl Nat := Cfg.init () () code₀

/-- The main thread spawns, the child emits, then the main thread emits, blocks and wakes up into
the fault. -/
def po : POrc := ⟨fun _ => Orc.zero, fun n => [0, 1, 0, 0, 0].getD n 0⟩

/-- The run: spawn, the child's `7`, the main thread's `1`, the bad join's event. -/
def L : List (Ev Nat Empty) :=
  [([], .spawn [0]), ([0], .ev 7), ([], .ev 1), ([], .badJoin [5] .absent)]

/-- Its re-ordering with the child's event after the fault. -/
def L' : List (Ev Nat Empty) :=
  [([], .spawn [0]), ([], .ev 1), ([], .badJoin [5] .absent), ([0], .ev 7)]

/-- The log, the faulting thread and the fault of a run that ends in a fault. -/
def faultLog :
    T (Ev Nat Empty) ((Nat × Cfg Unit Unit Nat Ctl Nat) ⊕ Out Unit Unit Bool Nat Ctl Nat) →
      Option (List (Ev Nat Empty) × Tid × Fault Bool)
  | .ret l (.inr (.error (i, f), _)) => some (l, i, f)
  | _ => none

theorem run_fault : faultLog (runN prog po 5 (0, k₀)) = some (L, .root, .join [5] .absent) := by
  decide +kernel

theorem faultRun_L : PostUB.FaultRun (ε := Bool) .stop prog po k₀ L .root (.join [5] .absent) := by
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

/-- **The child's event can move after the main thread's fault**: the re-ordering keeps the
common-thread order, so it is a run of arbitrary continuation with a `ub` fault. -/
example : ∃ i f, f.kind prog.kind prog.poolKinds = .ub ∧
    PostUB.FaultRun (ε := Bool) .arb prog po k₀ L' i f :=
  reinterleaveClosed_sameCommon blind extFree oneEvent quietEnds
    (Cfg.init_waitsOk () () code₀ []) (NoPoolEndAfterUB.of_noBarReq noBarReq (fun _ => rfl)
      (Cfg.init_noBarWait () () code₀)) L L' .root (.join [5] .absent) rfl (stop_arb faultRun_L)
    (SameCommon.of_threads (by decide))

/-- **Truncation and arbitrary continuation report the same faults** on a model prefix-reachable
by common-thread re-orderings: here the model that accepts every run. -/
example : PostUB.Reports (ε := Bool) .arb (fun _ : Run (Ev Nat Empty) => True) prog po k₀ := by
  have hM : PrefixReachableBy SameCommon fun L : List (Ev Nat Empty) => True :=
    PrefixReachableBy.mono (fun L _ h => h ▸ SameCommon.refl L)
      (PrefixReachableBy.eq_iff.mpr fun _ _ _ => trivial)
  exact (rules_coincide_blind blind extFree oneEvent quietEnds
    (Cfg.init_waitsOk () () code₀ [])
    (NoPoolEndAfterUB.of_noBarReq noBarReq (fun _ => rfl) (Cfg.init_noBarWait () () code₀)) hM).mp
    ⟨L, .root, .join [5] .absent, rfl, faultRun_L, trivial⟩

/-! ## A run that ends in an exit after another thread's UB

`code₁`: the main thread spawns `[0]`, emits `1` and fails (UB); the child emits `7` and exits (a
defined end, kind `trap`), which ends the run. The run of arbitrary continuation that lets the
child emit first (`exitRun`) is re-ordered with the main thread's `1` first; the exit, silent,
stays last (`Prog.QuietEnds`). -/

/-- The main thread spawns `[0]` (which emits `7`, then exits), emits `1`, then fails. -/
def code₁ : Ctl := [.spawn [.out 7, .exit], .out 1, .fail]

/-- Its start. -/
def k₁ : Cfg Unit Unit Nat Ctl Nat := Cfg.init () () code₁

/-- The configuration after thread `i`'s move from `k`, if it moves. -/
def nxt (k : Cfg Unit Unit Nat Ctl Nat) (i : Tid) : Cfg Unit Unit Nat Ctl Nat :=
  match move prog po k i with
  | some (.ret _ (_, k')) => k'
  | _ => k

/-- The events of thread `i`'s move from `k`. -/
def evsOf (k : Cfg Unit Unit Nat Ctl Nat) (i : Tid) : List (Ev Nat Empty) :=
  match move prog po k i with
  | some (.ret l _) => l
  | _ => []

/-- How thread `i`'s move from `k` ends: `none` if it does not move, `some none` without a fault,
`some (some f)` in fault `f`. -/
def endOf (k : Cfg Unit Unit Nat Ctl Nat) (i : Tid) : Option (Option (Fault Bool)) :=
  match move prog po k i with
  | some (.ret _ (.ok (), _)) => some none
  | some (.ret _ (.error f, _)) => some (some f)
  | _ => none

theorem moveOk_of {k : Cfg Unit Unit Nat Ctl Nat} {i : Tid} (h : endOf k i = some none) :
    MoveOk prog po k i (evsOf k i) (nxt k i) := by
  unfold endOf at h
  unfold MoveOk evsOf nxt
  split at h
  · rename_i l k' hm; rw [hm]
  · cases h
  · cases h

theorem moveFault_of {k : Cfg Unit Unit Nat Ctl Nat} {i : Tid} {f : Fault Bool}
    (h : endOf k i = some (some f)) : MoveFault prog po k i (evsOf k i) f (nxt k i) := by
  unfold endOf at h
  unfold MoveFault evsOf nxt
  split at h
  · cases h
  · rename_i l f' k' hm; simp only [Option.some.injEq] at h; subst h; rw [hm]
  · cases h

/-- The configurations along the run: spawn, the child's `7`, the main thread's `1`, its UB. -/
def c1 := nxt k₁ .root
def c2 := nxt c1 [0]
def c3 := nxt c2 .root
def c4 := nxt c3 .root

/-- The run of arbitrary continuation: the main thread's UB, then the child's exit. -/
theorem exitRun : ArbRun (ε := Bool) prog po k₁ [([], .spawn [0]), ([0], .ev 7), ([], .ev 1)]
    [([0], .err false), ([], .err true)] := by
  have h1 := moveOk_of (k := k₁) (i := .root) (by decide +kernel)
  have h2 := moveOk_of (k := c1) (i := [0]) (by decide +kernel)
  have h3 := moveOk_of (k := c2) (i := .root) (by decide +kernel)
  have h4 := moveFault_of (k := c3) (i := .root) (f := .err true) (by decide +kernel)
  have h5 := moveFault_of (k := c4) (i := [0]) (f := .err false) (by decide +kernel)
  have e1 : evsOf k₁ .root = [([], .spawn [0])] := by decide +kernel
  have e2 : evsOf c1 [0] = [([0], .ev 7)] := by decide +kernel
  have e3 : evsOf c2 .root = [([], .ev 1)] := by decide +kernel
  have e4 : evsOf c3 .root = [] := by decide +kernel
  have e5 : evsOf c4 [0] = [] := by decide +kernel
  rw [e1] at h1; rw [e2] at h2; rw [e3] at h3; rw [e4] at h4; rw [e5] at h5
  have r3 : PostUB.Reach .arb prog po k₁ [([], .spawn [0]), ([0], .ev 7), ([], .ev 1)] c3 [] :=
    .step (.step (.step .refl (fun _ h => by cases h) h1) (fun _ h => by cases h) h2)
      (fun _ h => by cases h) h3
  have r4 := PostUB.Reach.fault (f := .err true) rfl rfl r3 (fun _ h => by cases h) h4
  rw [List.append_nil] at r4
  have := ArbRun.ends r4 (by intro g h; simp [Tid.root] at h) h5
  rwa [List.append_nil] at this

/-- **Re-ordered, with the exit last**: the main thread's `1` before the child's `7` is a run of
arbitrary continuation with the main thread's UB. -/
example : ∃ i f, f.kind prog.kind prog.poolKinds = .ub ∧
    PostUB.FaultRun (ε := Bool) .arb prog po k₁ [([], .spawn [0]), ([], .ev 1), ([0], .ev 7)] i f :=
  reinterleaveClosed_sameCommon blind extFree oneEvent quietEnds (Cfg.init_waitsOk () () code₁ [])
    (NoPoolEndAfterUB.of_noBarReq noBarReq (fun _ => rfl) (Cfg.init_noBarWait () () code₁))
    _ _ .root (.err true) rfl ⟨_, exitRun, by simp [Tid.root]⟩ (SameCommon.of_threads (by decide))


/-! ## A step that emits two events

`prog2`: the same language, but `out n` emits `n` and `n + 1` in one step: not one event per step
(`Prog.OneEvent` fails), but blind, with a free hook and silent exits. On `code₀`, the
child's step emits `7, 8`, the main thread's `1, 2`, and the main thread ends in the bad join. The
run's moves re-ordered whole, the child's step after the fault, are a run of arbitrary
continuation with the fault (`MoveSys.reorderB` on `arbSys`, as in `blockClosed`). -/

/-- One instruction's events and end, `out n` emitting `n` and `n + 1`. -/
def res2 : Ctl → List Nat × Except Bool (Next Unit Unit Ctl Nat)
  | .out n :: c => ([n, n + 1], .ok (.cont c))
  | c => res c

/-- The program with two events per `out`. -/
def prog2 : Prog Unit Unit Bool Nat Ctl Nat Empty where
  L := Lens.self Unit
  step _ c := fun _ => ExceptT.mk fun s => T.ret (res2 c).1 ((res2 c).2, s)
  kind e := if e then .ub else .trap

theorem run_step2 (i : Tid) (c : Ctl) (o : Orc) (s : Unit) :
    (prog2.step i c).run o s = T.ret (res2 c).1 ((res2 c).2, s) := rfl

theorem blind2 : prog2.Blind where
  step i c o s m m' l r s₁ h := by
    cases m; cases m'
    exact ⟨r, s₁, h, Prog.REqv.refl _ _, Prog.SEq.refl _ _, rfl⟩
  cond i c o s l q c' s₁ h := by
    rw [run_step2] at h
    simp only [T.ret.injEq, Prod.mk.injEq] at h
    obtain ⟨-, h, -⟩ := h
    rcases c with _ | ⟨_ | _ | _ | _ | _, c⟩ <;> simp [res2, res] at h

theorem extFree2 : prog2.ExtFree := fun m as => ⟨m, by
  cases as with
  | nil => rfl
  | cons a _ => exact a.elim⟩

/-- The configuration after thread `i`'s move from `k`, if it moves. -/
def nxt2 (k : Cfg Unit Unit Nat Ctl Nat) (i : Tid) : Cfg Unit Unit Nat Ctl Nat :=
  match move prog2 po k i with
  | some (.ret _ (_, k')) => k'
  | _ => k

/-- The events of thread `i`'s move from `k`. -/
def evsOf2 (k : Cfg Unit Unit Nat Ctl Nat) (i : Tid) : List (Ev Nat Empty) :=
  match move prog2 po k i with
  | some (.ret l _) => l
  | _ => []

/-- How thread `i`'s move from `k` ends. -/
def endOf2 (k : Cfg Unit Unit Nat Ctl Nat) (i : Tid) : Option (Option (Fault Bool)) :=
  match move prog2 po k i with
  | some (.ret _ (.ok (), _)) => some none
  | some (.ret _ (.error f, _)) => some (some f)
  | _ => none

theorem moveOk_of2 {k : Cfg Unit Unit Nat Ctl Nat} {i : Tid} (h : endOf2 k i = some none) :
    MoveOk prog2 po k i (evsOf2 k i) (nxt2 k i) := by
  unfold endOf2 at h
  unfold MoveOk evsOf2 nxt2
  split at h
  · rename_i l k' hm; rw [hm]
  · cases h
  · cases h

theorem moveFault_of2 {k : Cfg Unit Unit Nat Ctl Nat} {i : Tid} {f : Fault Bool}
    (h : endOf2 k i = some (some f)) : MoveFault prog2 po k i (evsOf2 k i) f (nxt2 k i) := by
  unfold endOf2 at h
  unfold MoveFault evsOf2 nxt2
  split at h
  · cases h
  · rename_i l f' k' hm; simp only [Option.some.injEq] at h; subst h; rw [hm]
  · cases h

/-- The configurations: spawn, the child's `7, 8`, the main thread's `1, 2`, its wait. -/
def d1 := nxt2 k₀ .root
def d2 := nxt2 d1 [0]
def d3 := nxt2 d2 .root
def d4 := nxt2 d3 .root

/-- The run's moves: the spawn, the child's two events, the main thread's two events, its wait
on `[5]`, and the bad join. -/
def msB : List (Tid × List (Ev Nat Empty)) :=
  [(.root, [([], .spawn [0])]), ([0], [([0], .ev 7), ([0], .ev 8)]),
    (.root, [([], .ev 1), ([], .ev 2)]), (.root, []), (.root, [([], .badJoin [5] .absent)])]

/-- **The run, as moves of the system** (`arbSys`): four steps, then the `ub` fault. -/
theorem runB : (arbSys prog2 po blind2 extFree2).Runs (k₀, []) msB
    (nxt2 d4 .root, [(.root, .join [5] .absent)]) := by
  have h1 := moveOk_of2 (k := k₀) (i := .root) (by decide +kernel)
  have h2 := moveOk_of2 (k := d1) (i := [0]) (by decide +kernel)
  have h3 := moveOk_of2 (k := d2) (i := .root) (by decide +kernel)
  have h4 := moveOk_of2 (k := d3) (i := .root) (by decide +kernel)
  have h5 := moveFault_of2 (k := d4) (i := .root) (f := .join [5] .absent) (by decide +kernel)
  have e1 : evsOf2 k₀ .root = [([], .spawn [0])] := by decide +kernel
  have e2 : evsOf2 d1 [0] = [([0], .ev 7), ([0], .ev 8)] := by decide +kernel
  have e3 : evsOf2 d2 .root = [([], .ev 1), ([], .ev 2)] := by decide +kernel
  have e4 : evsOf2 d3 .root = [] := by decide +kernel
  have e5 : evsOf2 d4 .root = [([], .badJoin [5] .absent)] := by decide +kernel
  rw [e1] at h1; rw [e2] at h2; rw [e3] at h3; rw [e4] at h4; rw [e5] at h5
  have nf : ∀ g, ((Tid.root, g) : Tid × Fault Bool) ∉ ([] : List (Tid × Fault Bool)) :=
    fun _ h => by cases h
  exact .cons (ArbMove.step nf h1) (.cons (ArbMove.step (fun _ h => by cases h) h2)
    (.cons (ArbMove.step nf h3) (.cons (ArbMove.step nf h4)
      (.cons (ArbMove.fault rfl nf h5) (.nil _)))))

/-- The child's step moved after the fault. -/
def msB' : List (Tid × List (Ev Nat Empty)) :=
  [(.root, [([], .spawn [0])]), (.root, [([], .ev 1), ([], .ev 2)]), (.root, []),
    (.root, [([], .badJoin [5] .absent)]), ([0], [([0], .ev 7), ([0], .ev 8)])]

/-- The child's step touches only the child; the later ones touch the main thread and `[5]`. -/
theorem sameBlocks_B : SameBlocks msB msB' := by
  refine SameProj.move_last
    (A := [((Tid.root : Tid), [(([] : Tid), (.spawn [0] : PoolEv Nat Empty))])])
    fun d hd t ht => ?_
  simp only [blockAbout, about, PoolEv.names, List.any_cons, List.any_nil, Bool.or_false,
    Bool.or_self, beq_iff_eq] at ht
  subst ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl <;> decide

/-- **The re-ordered moves are a run of arbitrary continuation with the main thread's `ub`
fault**, the child's two events emitted together after it. -/
example : ∃ i f, f.kind prog2.kind prog2.poolKinds = .ub ∧ PostUB.FaultRun (ε := Bool) .arb prog2 po k₀
    [([], .spawn [0]), ([], .ev 1), ([], .ev 2), ([], .badJoin [5] .absent), ([0], .ev 7),
      ([0], .ev 8)] i f := by
  obtain ⟨t, h, e⟩ := MoveSys.reorderB msB' (Cfg.init_waitsOk () () code₀ []) runB sameBlocks_B
  have hr := h.reachPostUB (k₀ := k₀) (L₀ := []) .refl
  refine ⟨.root, .join [5] .absent, rfl, t.2, .reach hr, ?_⟩
  exact ((e .root).2 _).mp (List.mem_singleton_self _)

/-- **And the decomposition is the run's**: the closure applies to any program of this kind
(`blockClosed`), with no bound on the events of a step. -/
example : BlockClosed (ε := Bool)
    (fun ms => ∃ t, (arbSys prog2 po blind2 extFree2).Runs (k₀, []) ms t) prog2 po k₀ :=
  blockClosed blind2 extFree2 (by
    intro k i th c o l e s₁ l' rs k' hrun _ ha
    rw [run_step2] at hrun
    simp only [T.ret.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, he, -⟩ := hrun
    simp only [Cfg.answer, T.ret.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, -, -⟩ := ha
    have hm : (tagMem prog2 i k.mem (prog2.L.get s₁) : List (Ev Nat Empty)) = [] := rfl
    have : (tagEv i (res2 c).1 : List (Ev Nat Empty)) = [] := by
      rcases c with _ | ⟨_ | _ | _ | _ | _, c⟩ <;> simp_all [res2, res, tagEv]
    rw [this, hm]; rfl) (Cfg.init_waitsOk () () code₀ [])
    (NoPoolEndAfterUB.of_noBarReq (fun i c o s l nx s₁ h q hq => by
      rw [run_step2] at h
      simp only [T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨-, h, -⟩ := h
      subst hq
      rcases c with _ | ⟨_ | _ | _ | _ | _, c⟩ <;> simp [res2, res] at h)
      (fun _ => rfl) (Cfg.init_noBarWait () () code₀))


end FVM.Tests.Concurrency.Pool.Blind
