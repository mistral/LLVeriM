import FVM.Libraries.Concurrency.Pool.LetterFirst
import FVM.Tests.Concurrency.Pool.Toy

/-!
# Tests of `FVM.Libraries.Concurrency.Pool.LetterFirst`

On the toy language (`FVM.Tests.Concurrency.Pool.Toy`), whose errors are all of kind `ub`: the
main thread stores out of block 0's four cells, and its child emits register 0 and stores `1` at
cell 0 (`two`). Under the schedule that picks the first ready thread, the main thread moves first:
the truncating run (`runN`) ends at its fault, the child never moving; the letter-first run
(`LetterFirst.run`) silences the main thread and runs the child to its end, so the child's event and
store are in the run, and what it reports (`LetterFirst.End.out`) is the main thread's fault, as the
truncating run's end. With the main thread emitting before its fault (`three`), the first fault's
count of events marks the truncating run's trace as a prefix of the letter-first run's. With the
errors classified as traps (`progT`), a fault ends the letter-first run, as it ends the truncating
run. The theorems: a finished letter-first run is a run of arbitrary continuation
(`LetterFirst.End.Inv.arbRun`) and reports a truncating run's end (`LetterFirst.End.Inv.sound`),
instantiated on the toy's letter-first runs.
-/

namespace FVM.Tests.Concurrency.Pool.LetterFirst

open FVM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy
  FVM.Tests.Concurrency.Pool.Toy

/-- The main thread stores out of bounds; its child emits register 0 (`0`), then stores `1` at
cell 0. -/
def two : Cfg TM TM Nat Ctl Nat := start [[.st 9 1], [.out 0, .st 0 1]]

/-- The main thread emits register 0 (`0`) then stores out of bounds; its child stores `5` at cell
1, loads it into register 0 and emits it. -/
def three : Cfg TM TM Nat Ctl Nat := start [[.out 0, .st 9 1], [.st 1 5, .ld 0 1, .out 0]]

/-- The toy with its errors classified as traps. -/
def progT : Prog TM TM TErr Nat Ctl Nat Unit := { prog with kind := fun _ => .trap }

/-- The letter-first run of `pr` from `k` under the schedule that picks the first ready thread. -/
def letterFirstOf (pr : Prog TM TM TErr Nat Ctl Nat Unit) (k : Cfg TM TM Nat Ctl Nat) :
    Option (List (Ev Nat Unit) × LetterFirst.End TM TM TErr Nat Ctl Nat) :=
  match LetterFirst.run pr (orc []) k with
  | .ret l e => some (l, e)
  | .div _ => none

/-- The thread whose fault a run's end reports, if any. -/
def faulted : Out TM TM TErr Nat Ctl Nat → Option Tid
  | (.error (i, _), _) => some i
  | (.ok (), _) => none

/-- The child of a start. -/
abbrev kid : Tid := Tid.root.child 0

/-! ## `two`: the child runs on after the main thread's UB -/

-- The truncating run ends at the main thread's fault, with no event.
#guard runTrace 10 [] two == []
#guard match runN prog (orc []) 10 (0, two) with
  | .ret _ (.inr o) => faulted o == some .root
  | _ => false
-- The letter-first run silences the main thread; the child emits `0` and stores `1` at cell 0;
-- the run ends when no thread that is not silenced can move, and reports the main thread's fault,
-- after no event.
#guard match letterFirstOf prog two with
  | some (l, e) => l == [(kid, .ev 0)] && e.st.silenced.map (·.1) == [.root] &&
      (e.stop matches .ok ()) && faulted e.out == some .root &&
      e.st.first.map (·.len) == some 0 && e.st.cfg.mem.data 0 0 == 1 &&
      (e.st.first.map (·.cfg.mem.data 0 0)) == some 0
  | none => false

/-! ## `three`: the truncating run's trace is a prefix of the letter-first run's -/

#guard runTrace 10 [] three == [(.root, .ev 0)]
#guard match letterFirstOf prog three with
  | some (l, e) => l == [(.root, .ev 0), (kid, .ev 5)] && faulted e.out == some .root &&
      e.st.first.map (fun f => l.take f.len) == some [(.root, .ev 0)]
  | none => false

/-! ## A fault that is not UB ends the letter-first run -/

#guard match letterFirstOf progT two with
  | some (l, e) => l == [] && e.st.silenced.isEmpty &&
      (match e.stop with
        | .error (i, _) => i == .root
        | .ok () => false) && faulted e.out == some .root
  | none => false

/-! ## A cap on the steps after the first fault -/

/-- The main thread stores out of bounds; its child waits for cell 3, which nobody sets. -/
def spin : Cfg TM TM Nat Ctl Nat := start [[.st 9 1], [.wait 3]]

/-- The letter-first run of `pr` from `k` under the schedule that picks the first ready thread, at
most `c` steps after its first fault. -/
def letterFirstCap (c : Nat) (k : Cfg TM TM Nat Ctl Nat) :
    Option (List (Ev Nat Unit) × LetterFirst.End TM TM TErr Nat Ctl Nat) :=
  match LetterFirst.run prog (orc []) k (some c) with
  | .ret l e => some (l, e)
  | .div _ => none

-- The main thread's fault is the first step; the child then spins: the run is cut after five more
-- steps, and reports the main thread's fault.
#guard match letterFirstCap 5 spin with
  | some (_, e) => e.cut && e.st.n == 6 && faulted e.out == some .root &&
      e.st.first.map (·.step) == some 1
  | none => false
-- A run that ends before its cap is not cut.
#guard match letterFirstCap 5 two with
  | some (l, e) => !e.cut && l == [(kid, .ev 0)]
  | none => false

/-- **A cut run is a run of arbitrary continuation too**: `LetterFirst.run_sound` holds under any
cap. -/
example {L : List (Ev Nat Unit)} {e : LetterFirst.End TM TM TErr Nat Ctl Nat}
    (h : LetterFirst.run prog (orc []) spin (some 5) = .ret L e) :
    ArbRun prog (orc []) spin L e.faults :=
  (LetterFirst.run_sound _ _ _ h).arbRun

/-! ## The theorems on the toy's letter-first runs -/

/-- **The toy's letter-first run is a run of arbitrary continuation** (`ArbRun`), the main thread
making no move after its fault. -/
example {L : List (Ev Nat Unit)} {e : LetterFirst.End TM TM TErr Nat Ctl Nat}
    (h : LetterFirst.run prog (orc []) two = .ret L e) : ArbRun prog (orc []) two L e.faults :=
  (LetterFirst.run_sound _ _ _ h).arbRun

/-- **What it reports is a truncating run's end**, on a prefix of its trace. -/
example {L : List (Ev Nat Unit)} {e : LetterFirst.End TM TM TErr Nat Ctl Nat}
    (h : LetterFirst.run prog (orc []) three = .ret L e) :
    ∃ L₁ Rest, L = L₁ ++ Rest ∧ (e.st.first = none → Rest = []) ∧
      StepResultSound prog (orc []) three [] L₁ (.inr e.out) :=
  (LetterFirst.run_sound _ _ _ h).sound

/-- **A state a letter-first run reaches with no thread silenced is reached by the pool**
(`Reach`, through `LetterFirst.star_inv` and `LetterFirst.Reach.reach`). -/
example {s : LetterFirst.State TM TM TErr Nat Ctl Nat} {l : List (Ev Nat Unit)}
    (h : (toTStep (LetterFirst.step progT (orc []) none)).Star (LetterFirst.State.init two) l s)
    (hs : s.silenced = []) : Reach progT (orc []) two l s.cfg := by
  have hr := (LetterFirst.star_inv h (LetterFirst.State.init_inv progT (orc []) two)).reach
  rw [List.nil_append, hs] at hr
  exact hr.reach


/-! ## Letter-first: the judgement over runs with silenced threads

`bad1`: the main thread stores out of bounds. Its run ending in the fault is a report of truncation,
hence of letter-first (`PostUB.Reports.stop_letterFirst`), hence of arbitrary continuation
(`LetterFirst.Reports.arb`); on the model that accepts every run, a prefix-closed one, the three
agree (`rules_coincide_letterFirst`).

`selfJ`: the main thread joins itself, a bad join (UB), which emits its event and leaves the thread
where it was. Under arbitrary continuation the thread may take the same move again (an arbitrary
move, `ArbStep.move`), so a run has the event twice; with silenced threads it has it at most once.
Under the model that accepts a run with the event twice (`twice`), arbitrary continuation reports UB
(`selfJ_arb`) and letter-first does not (`selfJ_not_letterFirst`): what arbitrary continuation adds
needs a move after the fault. -/

/-- The main thread stores out of bounds. -/
def bad1 : Cfg TM TM Nat Ctl Nat := start [[.st 9 1]]

theorem bad1_faults : ∃ L e, PostUB.FaultRun (ε := TErr) .stop prog (orc []) bad1 L .root (.err e) :=
  ⟨_, _, [], bad1, _, _, .refl _, rfl, rfl⟩

/-- **Truncation's report is letter-first's, which is arbitrary continuation's.** -/
example : LetterFirst.Reports (ε := TErr) (fun _ => True) prog (orc []) bad1 ∧
    PostUB.Reports (ε := TErr) .arb (fun _ => True) prog (orc []) bad1 := by
  obtain ⟨L, e, h⟩ := bad1_faults
  have hs : PostUB.Reports (ε := TErr) .stop (fun _ => True) prog (orc []) bad1 :=
    ⟨L, .root, .err e, rfl, h, trivial⟩
  exact ⟨hs.stop_letterFirst, hs.stop_letterFirst.arb⟩

/-- **On a prefix-closed model the three agree.** -/
example : (PostUB.Reports (ε := TErr) .stop (fun _ => True) prog (orc []) bad1 ↔
      LetterFirst.Reports (ε := TErr) (fun _ => True) prog (orc []) bad1) ∧
    (LetterFirst.Reports (ε := TErr) (fun _ => True) prog (orc []) bad1 ↔
      PostUB.Reports (ε := TErr) .arb (fun _ => True) prog (orc []) bad1) :=
  rules_coincide_letterFirst (fun _ _ _ => trivial) _ _ _

/-- The main thread joins itself. -/
def selfJ : Cfg TM TM Nat Ctl Nat := start [[.join 0 0]]

/-- The main thread's bad join's event. -/
abbrev evJ : Ev Nat Unit := (.root, .badJoin .root .self)

/-- The configuration a move of thread `i` from `k` leaves, if it ends. -/
def after1 (k : Cfg TM TM Nat Ctl Nat) (i : Tid) : Cfg TM TM Nat Ctl Nat :=
  match move prog (orc []) k i with
  | some (.ret _ (_, k')) => k'
  | _ => k

/-- `selfJ` after the bad join. -/
def selfJ1 : Cfg TM TM Nat Ctl Nat := after1 selfJ .root

theorem selfJ_err :
    MoveFault (ε := TErr) prog (orc []) selfJ .root [evJ] (.join .root .self) selfJ1 := rfl

/-- **After its bad join the main thread can take the same move again**: it is where it was. -/
theorem selfJ1_err :
    MoveFault (ε := TErr) prog (orc []) selfJ1 .root [evJ] (.join .root .self)
      (after1 selfJ1 .root) :=
  rfl

/-- The model that accepts a run with the bad join's event twice. -/
def twice : RunModel (Ev Nat Unit)
  | .fin L => 2 ≤ L.count evJ
  | .inf _ => False

/-- **Arbitrary continuation reports UB under `twice`**: the bad join, then the same move as an
arbitrary move. -/
theorem selfJ_arb : PostUB.Reports (ε := TErr) .arb twice prog (orc []) selfJ := by
  have h1 := PostUB.Reach.fault (u := .arb) rfl rfl .refl (fun _ h => by cases h) selfJ_err
  have h2 := PostUB.Reach.arb h1 (List.mem_cons_self ..) selfJ1_err.arb
  exact ⟨_, .root, .join .root .self, rfl, ⟨_, .reach h2, List.mem_cons_self ..⟩,
    by unfold twice; decide⟩

/-- `selfJ`'s only thread is the main thread, and its only move is the bad join. -/
theorem selfJ_get {k : Cfg TM TM Nat Ctl Nat} (hk : k = selfJ ∨ k = selfJ1) {i : Tid}
    {th : Thr TM TM Nat Ctl Nat} (h : k.get i = some th) : i = .root := by
  have := Cfg.get_id h
  have hm := Cfg.get_mem h
  rcases hk with rfl | rfl
  · simp [selfJ, start, startId] at hm; rw [← this, hm]
  · have hthr : selfJ1.thr.map Thr.id = [.root] := by decide +kernel
    have := List.mem_map_of_mem (f := Thr.id) hm
    rw [hthr, List.mem_singleton, Cfg.get_id h] at this
    exact this

/-- No move of the main thread from `selfJ` goes on: it is the bad join. -/
theorem selfJ_no_step {i : Tid} {l : List (Ev Nat Unit)} {k : Cfg TM TM Nat Ctl Nat}
    (h : MoveOk prog (orc []) selfJ i l k) : False := by
  obtain ⟨th, hth⟩ := Cfg.has_iff.mp h.cases.has
  obtain rfl := selfJ_get (.inl rfl) hth
  have := selfJ_err; unfold MoveFault at this; unfold MoveOk at h; rw [this] at h; cases h

/-- **The runs of `selfJ` with silenced threads**: the start, or the bad join with the main thread
silenced. -/
theorem selfJ_reach {L : List (Ev Nat Unit)} {k : Cfg TM TM Nat Ctl Nat}
    {A : List (Tid × Fault TErr)} (h : LetterFirst.Reach prog (orc []) selfJ L k A) :
    (L = [] ∧ k = selfJ ∧ A = []) ∨
      (L = [evJ] ∧ k = selfJ1 ∧ A = [(.root, .join .root .self)]) := by
  induction h with
  | refl => exact .inl ⟨rfl, rfl, rfl⟩
  | @step l l' k k' i A _ hi hs ih =>
    rcases ih with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact (selfJ_no_step hs).elim
    · obtain ⟨th, hth⟩ := Cfg.has_iff.mp hs.cases.has
      obtain rfl := selfJ_get (.inr rfl) hth
      exact (hi _ (List.mem_singleton_self _)).elim
  | @fault l l' l'' k k' i f A _ _ hi he hl ih =>
    subst hl
    rcases ih with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · obtain ⟨hhas, -⟩ := move_tags he
      obtain ⟨th, hth⟩ := Cfg.has_iff.mp hhas
      obtain rfl := selfJ_get (.inl rfl) hth
      have h2 := selfJ_err; unfold MoveFault at h2 he; rw [h2] at he
      simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq, Except.error.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact .inr ⟨rfl, rfl, rfl⟩
    · obtain ⟨hhas, -⟩ := move_tags he
      obtain ⟨th, hth⟩ := Cfg.has_iff.mp hhas
      obtain rfl := selfJ_get (.inr rfl) hth
      exact (hi _ (List.mem_singleton_self _)).elim

/-- **Letter-first reports no UB under `twice`**: with the main thread silenced at its bad join, a
run has its event at most once. -/
theorem selfJ_not_letterFirst : ¬ LetterFirst.Reports (ε := TErr) twice prog (orc []) selfJ := by
  rintro ⟨L, i, f, -, ⟨A, hr, -⟩, hm⟩
  cases hr with
  | reach h =>
    rcases selfJ_reach h with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> simp [twice] at hm
  | @ends l l' l'' k k' A j g h hj he hl =>
    subst hl
    rcases selfJ_reach h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · obtain ⟨hhas, -⟩ := move_tags he
      obtain ⟨th, hth⟩ := Cfg.has_iff.mp hhas
      obtain rfl := selfJ_get (.inl rfl) hth
      have h2 := selfJ_err; unfold MoveFault at h2 he; rw [h2] at he
      simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, -, -⟩ := he
      simp [twice] at hm
    · obtain ⟨hhas, -⟩ := move_tags he
      obtain ⟨th, hth⟩ := Cfg.has_iff.mp hhas
      obtain rfl := selfJ_get (.inr rfl) hth
      exact (hj _ (List.mem_singleton_self _)).elim

/-- **So letter-first reports strictly less than arbitrary continuation**, and every run that
witnesses `selfJ_arb` makes a move after the fault. -/
example : PostUB.Reports (ε := TErr) .arb twice prog (orc []) selfJ ∧
    ¬ LetterFirst.Reports (ε := TErr) twice prog (orc []) selfJ :=
  ⟨selfJ_arb, selfJ_not_letterFirst⟩

/-! ## The letter-first run, judged letter-first -/

/-- **A letter-first run with a first fault, whose log the model accepts, is a letter-first
report** (`LetterFirst.End.Inv.reports`). -/
example {Mdl : RunModel (Ev Nat Unit)} {L : List (Ev Nat Unit)}
    {e : LetterFirst.End TM TM TErr Nat Ctl Nat} {f : LetterFirst.FirstFault TM TM TErr Nat Ctl Nat}
    (h : LetterFirst.run prog (orc []) two = .ret L e) (hf : e.st.first = some f)
    (hm : Mdl (.fin L)) : LetterFirst.Reports Mdl prog (orc []) two :=
  (LetterFirst.run_sound _ _ _ h).reports hf hm

/-- **When letter-first reports nothing, a consistent letter-first run silences no thread** and
ends as the truncating run (`LetterFirst.End.Inv.no_ub`); `selfJ`'s letter-first run under `twice`
is one. -/
example {L : List (Ev Nat Unit)} {e : LetterFirst.End TM TM TErr Nat Ctl Nat}
    (h : LetterFirst.run prog (orc []) selfJ = .ret L e) (hm : twice (.fin L)) :
    e.st.silenced = [] ∧ e.st.first = none ∧
      StepResultSound prog (orc []) selfJ [] L (.inr e.out) :=
  (LetterFirst.run_sound _ _ _ h).no_ub selfJ_not_letterFirst hm

/-- **Letter-first is sound** (`LetterFirst.reports_sound`): under `twice` every consistent run
with silenced threads of `selfJ` silences none. -/
example {L : List (Ev Nat Unit)} {k : Cfg TM TM Nat Ctl Nat} {A : List (Tid × Fault TErr)}
    (h : LetterFirst.Reach prog (orc []) selfJ L k A) (hm : twice (.fin L)) :
    A = [] ∧ Reach prog (orc []) selfJ L k :=
  (LetterFirst.reports_sound selfJ_not_letterFirst).1 L k A h hm

/-! ## A faulting move that writes, then fails

`wprog`: the main thread's one step sets the memory to `1`, which the pool logs as a memory event
(`ext`), then ends in UB: the faulting move's events are that write. Under a model that rejects
every log with a memory event (`noW`, standing for a write that makes another thread's read racing),
letter-first and arbitrary continuation keep the write in the judged log and report nothing
(`wprog_not_letterFirst`, `wprog_not_arb`); with the faulting move's memory events optional (the
judge `Judge.keep`), the UB is reported (`wprog_keep`), and with every event kept it is
letter-first again (`reportsJ_keep_iff_of`). -/

/-- The error of `wprog`: undefined behaviour. -/
inductive WErr where
  /-- undefined behaviour -/
  | ub

/-- **One step: the memory set to `1`, then UB.** -/
def wstep (_ : Tid) (_ : Unit) : SemM WErr Nat Nat (Next Nat Nat Unit Nat) :=
  fun _ => ExceptT.mk fun _ => T.ret [] (.error .ub, 1)

/-- The program: the memory is the thread's state; a change of it is logged as the new value; its
error is UB (the default classifier). -/
def wprog : Prog Nat Nat WErr Nat Unit Nat Nat :=
  { L := Lens.self Nat, step := wstep, ext := fun m m' => if m = m' then [] else [m'] }

/-- The main thread alone, the memory `0`. -/
def wk₀ : Cfg Nat Nat Nat Unit Nat := Cfg.init 0 0 ()

/-- The zero oracles. -/
def wpo : POrc := ⟨fun _ => Orc.zero, fun _ => 0⟩

/-- `wprog` after its faulting move. -/
def wk₁ : Cfg Nat Nat Nat Unit Nat :=
  match move wprog wpo wk₀ .root with
  | some (.ret _ (_, k)) => k
  | _ => wk₀

/-- The faulting move's events: the write. -/
abbrev wL : List (Ev Nat Nat) := [(.root, .mem 1)]

/-- **The faulting move logs the write.** -/
theorem w_err : MoveFault wprog wpo wk₀ .root wL (.err .ub) wk₁ := rfl

/-- The model that rejects every log with a memory event. -/
def noW : RunModel (Ev Nat Nat)
  | .fin L => ∀ e ∈ L, ∀ a, e.2 ≠ .mem a
  | .inf _ => False

/-- Keep every event but the memory events. -/
def keepEv (e : Ev Nat Nat) : Bool :=
  match e.2 with
  | .mem _ => false
  | _ => true

/-- `wprog`'s only thread is the main thread, before and after its fault. -/
theorem w_get {k : Cfg Nat Nat Nat Unit Nat} (hk : k = wk₀ ∨ k = wk₁) {i : Tid}
    {th : Thr Nat Nat Nat Unit Nat} (h : k.get i = some th) : i = .root := by
  have hm := Cfg.get_mem h
  have hthr : k.thr.map Thr.id = [.root] := by rcases hk with rfl | rfl <;> decide
  have := List.mem_map_of_mem (f := Thr.id) hm
  rw [hthr, List.mem_singleton, Cfg.get_id h] at this
  exact this

/-- The only move from `wk₀` is the faulting one. -/
theorem w_moveFault {i : Tid} {l : List (Ev Nat Nat)} {f : Fault WErr}
    {k : Cfg Nat Nat Nat Unit Nat}
    (he : MoveFault wprog wpo wk₀ i l f k) : i = .root ∧ l = wL ∧ k = wk₁ := by
  obtain ⟨hhas, -⟩ := move_tags he
  obtain ⟨th, hth⟩ := Cfg.has_iff.mp hhas
  obtain rfl := w_get (.inl rfl) hth
  have h2 := w_err; unfold MoveFault at h2 he; rw [h2] at he
  simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at he
  exact ⟨rfl, he.1.symm, he.2.2.symm⟩

theorem w_no_step {i : Tid} {l : List (Ev Nat Nat)} {k : Cfg Nat Nat Nat Unit Nat}
    (h : MoveOk wprog wpo wk₀ i l k) : False := by
  obtain ⟨th, hth⟩ := Cfg.has_iff.mp h.cases.has
  obtain rfl := w_get (.inl rfl) hth
  have := w_err; unfold MoveFault at this; unfold MoveOk at h; rw [this] at h; cases h

/-- **The runs of `wprog` with silenced threads**: the start, or the fault with its write. -/
theorem w_reach {L : List (Ev Nat Nat)} {k : Cfg Nat Nat Nat Unit Nat}
    {A : List (Tid × Fault WErr)} (h : LetterFirst.Reach wprog wpo wk₀ L k A) :
    (L = [] ∧ k = wk₀ ∧ A = []) ∨ (L = wL ∧ k = wk₁ ∧ A = [(.root, .err .ub)]) := by
  induction h with
  | refl => exact .inl ⟨rfl, rfl, rfl⟩
  | @step l l' k k' i A _ hi hs ih =>
    rcases ih with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact (w_no_step hs).elim
    · obtain ⟨th, hth⟩ := Cfg.has_iff.mp hs.cases.has
      obtain rfl := w_get (.inr rfl) hth
      exact (hi _ (List.mem_singleton_self _)).elim
  | @fault l l' l'' k k' i f A _ _ hi he hl ih =>
    subst hl
    rcases ih with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · obtain ⟨rfl, rfl, rfl⟩ := w_moveFault he
      cases f with
      | err e => cases e; exact .inr ⟨rfl, rfl, rfl⟩
      | join t => have := w_err; unfold MoveFault at this he; rw [this] at he; simp at he
      | bar b why => have := w_err; unfold MoveFault at this he; rw [this] at he; simp at he
    · obtain ⟨hhas, -⟩ := move_tags he
      obtain ⟨th, hth⟩ := Cfg.has_iff.mp hhas
      obtain rfl := w_get (.inr rfl) hth
      exact (hi _ (List.mem_singleton_self _)).elim

/-- `noW` rejects a log with the write. -/
theorem noW_wL {R : List (Ev Nat Nat)} : ¬ noW (.fin (wL ++ R)) :=
  fun h => h _ (List.mem_cons_self ..) 1 rfl

/-- **Letter-first reports no UB for `wprog` under `noW`**: its UB run has the write. -/
theorem wprog_not_letterFirst : ¬ LetterFirst.Reports noW wprog wpo wk₀ := by
  rintro ⟨L, i, f, -, ⟨A, hr, hi⟩, hm⟩
  cases hr with
  | reach h =>
    rcases w_reach h with ⟨-, -, rfl⟩ | ⟨rfl, -, -⟩
    · cases hi
    · exact noW_wL (R := []) hm
  | @ends l l' l'' k k' A j g h hj he hl =>
    subst hl
    rcases w_reach h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · obtain ⟨rfl, rfl, rfl⟩ := w_moveFault he
      exact noW_wL (R := []) hm
    · obtain ⟨hhas, -⟩ := move_tags he
      obtain ⟨th, hth⟩ := Cfg.has_iff.mp hhas
      obtain rfl := w_get (.inr rfl) hth
      exact (hj _ (List.mem_singleton_self _)).elim

/-- **Nor does arbitrary continuation**: its runs with a fault start with the faulting move. -/
theorem wprog_not_arb : ¬ PostUB.Reports .arb noW wprog wpo wk₀ := by
  intro h
  obtain ⟨_, _, _, R, -, ⟨l, k, l', k', hr, he, rfl⟩, hm⟩ := h.first_ub
  cases hr with
  | refl =>
    obtain ⟨-, rfl, -⟩ := w_moveFault he
    exact noW_wL hm
  | tail hr hs =>
    -- the first move of a run from `wk₀` is the fault, not a step
    have : ∀ {l k}, Reach wprog wpo wk₀ l k → l = [] ∧ k = wk₀ := by
      intro l k h
      induction h with
      | refl => exact ⟨rfl, rfl⟩
      | tail _ hs ih => obtain ⟨rfl, rfl⟩ := ih; exact (w_no_step hs).elim
    obtain ⟨-, rfl⟩ := this hr
    exact (w_no_step hs).elim

/-- **With the faulting move's memory events optional, the UB is reported** (`Judge.keep`): the
run whose faulting move's write is dropped. -/
theorem wprog_keep : ReportsJ (Judge.keep keepEv) noW wprog wpo wk₀ :=
  ⟨_, .root, .err .ub, rfl,
    ⟨_, .reach (.fault rfl .refl (fun _ h => by cases h) w_err (.inr rfl)),
      List.mem_singleton_self _⟩, fun e he => by cases he⟩

/-- **The optional judge is `Judge.ubAlways` with one filter** (`Judge.ubAlways_self_iff`), and
judging the moves that fault whatever their oracle by any `drop` reports at least as much: a
comparison between judges (`ReportsJ.mono`). -/
example : ReportsJ (Judge.ubAlways keepEv keepEv wprog wpo) noW wprog wpo wk₀ :=
  ReportsJ.mono (fun _ hl => Judge.ubAlways_self_iff.mpr hl) wprog_keep

example : ReportsJ (Judge.ubAlways keepEv (fun _ => true) wprog wpo) noW wprog wpo wk₀ :=
  ReportsJ.mono (fun _ => Judge.keep.toUbAlways) wprog_keep

/-- With every event kept, the optional judgement is letter-first (`reportsJ_keep_iff_of`), so it
reports nothing for `wprog`: the filter is what reports the UB. -/
example : ¬ ReportsJ (Judge.keep fun _ => true) noW wprog wpo wk₀ :=
  fun h => wprog_not_letterFirst ((reportsJ_keep_iff_of fun _ => rfl).mp h)

/-- **Soundness of the optional judgement** (`reportsJ_keep_sound`), on the model that accepts no
run. -/
example : ¬ LetterFirst.Reports (fun _ => False) wprog wpo wk₀ :=
  (reportsJ_keep_sound (keep := keepEv) fun ⟨_, _, _, _, _, hm⟩ => hm).2

/-! ## A faulting move that reads, then fails whatever it read

Read `wprog`'s event as a read instead (`keep` keeps it, as a filter that drops only writes keeps a
read) and `noW` as a model that rejects that read whatever its value: the judge `Judge.keep` keeps
the read, so it reports nothing (the example after `wprog_ubAlways`). `wprog`'s step faults
whatever its oracle gives (`wprog_always`), so its fault does not depend on what it read, and the
judge `Judge.ubAlways` drops the move's memory events (`keepEv` as `drop`): it reports the UB
(`wprog_ubAlways`). A step whose fault depends on its oracle (`vprog`: UB when its first answer is
`0`, the value a read would take) is not UB whatever its oracle (`vprog_not_always`), so
`Judge.ubAlways` keeps its events. -/

/-- **`wprog`'s move faults with UB whatever its oracle**: its step draws nothing. -/
theorem wprog_always : UBAlways wprog wpo wk₀ .root :=
  fun _ => ⟨wL, .err .ub, wk₁, rfl, rfl⟩

/-- **With the events of a move that faults whatever its oracle optional, the UB is reported**,
though the move's event is kept as a read. -/
theorem wprog_ubAlways :
    ReportsJ (Judge.ubAlways (fun _ => true) keepEv wprog wpo) noW wprog wpo wk₀ :=
  ⟨_, .root, .err .ub, rfl,
    ⟨_, .reach (.fault rfl .refl (fun _ h => by cases h) w_err (.inr (.inr ⟨wprog_always, rfl⟩))),
      List.mem_singleton_self _⟩, fun e he => by cases he⟩

/-- Keeping the read, the optional judgement reports nothing (`reportsJ_ubAlways_iff_of`, then
`reportsJ_keep_iff_of`): dropping it is what reports the UB. -/
example :
    ¬ ReportsJ (Judge.ubAlways (fun _ => true) (fun _ => true) wprog wpo) noW wprog wpo wk₀ :=
  fun h => wprog_not_letterFirst
    ((reportsJ_keep_iff_of fun _ => rfl).mp ((reportsJ_ubAlways_iff_of fun _ => rfl).mp h))

/-- **One step: the memory set to `1`, then UB when the oracle's first internal answer is `0`,
otherwise the thread ends.** -/
def vstep (_ : Tid) (_ : Unit) : SemM WErr Nat Nat (Next Nat Nat Unit Nat) :=
  fun o => ExceptT.mk fun _ =>
    if o.int 0 = 0 then T.ret [] (.error .ub, 1) else T.ret [] (.ok (.done 0), 1)

/-- The program, `wprog` with `vstep`. -/
def vprog : Prog Nat Nat WErr Nat Unit Nat Nat := { wprog with step := vstep }

/-- An oracle whose first internal answer is `1`. -/
def oOne : Orc := ⟨fun _ => 1, fun _ => 0⟩

/-- `vprog` after its move under `oOne`. -/
def vk₁ : Cfg Nat Nat Nat Unit Nat :=
  match move vprog (wpo.setThr .root oOne) wk₀ .root with
  | some (.ret _ (_, k)) => k
  | _ => wk₀

/-- Under `oOne` the move ends the thread, with the write. -/
theorem v_ok : move vprog (wpo.setThr .root oOne) wk₀ .root = some (.ret wL (.ok (), vk₁)) := rfl

/-- **`vprog`'s move does not fault whatever its oracle**: under `oOne` it does not fault. -/
theorem vprog_not_always : ¬ UBAlways vprog wpo wk₀ .root := fun h => by
  obtain ⟨l, f, k', he, -⟩ := h oOne
  unfold MoveFault at he
  rw [v_ok] at he
  cases he

/-- **A move that faults with UB whatever its oracle is UB under the run's** (`UBAlways.kind`). -/
example : (Fault.err WErr.ub).kind wprog.kind wprog.poolKinds = .ub := wprog_always.kind w_err

/-- **Soundness of the judgement** (`reportsJ_ubAlways_sound`), on the model that accepts no run. -/
example : ¬ ReportsJ (Judge.keep keepEv) (fun _ => False) wprog wpo wk₀ :=
  (reportsJ_ubAlways_sound (drop := keepEv) fun ⟨_, _, _, _, _, hm⟩ => hm).2.1

/-! ## `wprog` with its faulting operation unexecuted

The judgement with each faulting operation unexecuted removes the faulting operation's write
(`Judge.unexec`): it reports `wprog`'s UB (`wprog_unexec`, `keepEv` dropping the write), as the
judgement of `Judge.keep` does (`ReportsJ.keep_of_unexec`). Letter-first keeps the write and does
not (`wprog_not_letterFirst`). With nothing filtered the unexecuted judgement is letter-first
(`reportsJ_unexec_iff_letterFirst`). -/

/-- **With its faulting operation unexecuted, `wprog`'s UB is reported**: the operation's write is
removed. -/
theorem wprog_unexec : ReportsJ (Judge.unexec keepEv keepEv wprog wpo) noW wprog wpo wk₀ :=
  ⟨_, .root, .err .ub, rfl,
    ⟨_, .reach (.fault rfl .refl (fun _ h => by cases h) w_err (.inl ⟨rfl, wprog_always, rfl⟩)),
      List.mem_singleton_self _⟩, fun e he => by cases he⟩

/-- The judgement of `Judge.keep` reports at least the unexecuted judgement that filters every
faulting move by its filter. -/
example : ReportsJ (Judge.keep keepEv) noW wprog wpo wk₀ := wprog_unexec.keep_of_unexec

/-- With nothing filtered the unexecuted judgement is letter-first, and reports nothing. -/
example : ¬ ReportsJ (Judge.unexec (fun _ => true) (fun _ => true) wprog wpo) noW wprog wpo wk₀ :=
  fun h =>
  wprog_not_letterFirst ((reportsJ_unexec_iff_letterFirst (fun _ => rfl) (fun _ => rfl)).mp h)

end FVM.Tests.Concurrency.Pool.LetterFirst
