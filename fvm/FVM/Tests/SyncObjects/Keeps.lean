import FVM.Tests.SyncObjects.Toy

/-!
# Which keys a step changes, on the toy instance (`FVM/Libraries/SyncObjects/Run.lean`)

The toy instance of `FVM.Tests.SyncObjects.Toy` keeps its queues in its shared memory. Its accesses
keep them (`keepsA`), and its queue operations meet `QueueOps.KeepSpec` (`keepSpecQ`), so the
theorems on which keys a step changes apply to it: a step of a call in progress keeps the waiters
of every key but that of the condition variable it names (`SyncStep.run_keeps`), and a signal
those of every key but its condition variable's (`Cond.signal_keeps`).
-/

open FVM.SyncObjects

namespace FVM.Tests.SyncObjects.Keeps

open FVM FVM.Concurrency
open FVM.Tests.SyncObjects.Toy

/-- The queues of a toy state. -/
abbrev qv (s : St) : QueueState Nat := Q.stateAt s.mem

/-- A write of a word keeps the queues. -/
theorem wr_keeps (q x : Nat) : Fixes qv (wr q x) := Fixes.modify' fun _ => rfl

theorem wrW_keeps (w q x : Nat) : Fixes qv (wrW w q x) := by
  unfold wrW
  split
  · exact (wr_keeps _ _).bind fun _ => wr_keeps _ _
  · exact wr_keeps _ _

theorem rdW_keeps (w q : Nat) : Fixes qv (rdW w q) := Fixes.get'.bind fun _ => Fixes.pure' _

/-- **The toy's accesses keep the queues**: they read and write words only. -/
theorem keepsA : A.Keeps qv where
  acc a := by
    cases a with
    | cas w q x y _ _ =>
      refine (rdW_keeps w q).bind fun v => ?_
      split
      · exact (wrW_keeps _ _ _).bind fun _ => Fixes.pure' _
      · exact Fixes.pure' _
    | rmw op w q x _ =>
      exact (rdW_keeps w q).bind fun _ => (wrW_keeps _ _ _).bind fun _ => Fixes.pure' _
    | load w q _ => exact (rdW_keeps w q).bind fun _ => Fixes.pure' _
    | store w q x _ => exact (wrW_keeps _ _ _).bind fun _ => Fixes.pure' _
  int _ _ := Fixes.pure' _
  casRes _ _ := Fixes.pure' _
  tag _ := Fixes.pure' _

/-- **The toy's queue operations do what the theorems ask**: reading returns the queues of the
shared memory, a replacement makes them, and the counters lie outside the memory. -/
theorem keepSpecQ : Q.KeepSpec St.mem where
  get_run _ _ := rfl
  set qs k := fun _ _ _ _ _ _ h => by
    cases h
    rfl
  ghost _ := Fixes.pure' _
  bump _ _ := rfl

/-- **A step of a call in progress on the toy keeps the waiters of every key but that of the
condition variable it names.** -/
example (i : Tid) (k' : Nat) (k : SyncStep Nat → Ctl) (ret : BitVec 32 → M (Next St Mem Ctl Nat))
    (s : SyncStep Nat) (hk : ∀ c, s.queue? = some c → k' ≠ c)
    (hr : ∀ v, Fixes (fun st => (Q.stateAt st.mem).waiters k') (ret v)) :
    Fixes (fun st => (Q.stateAt st.mem).waiters k') (SyncStep.run A Q Lay i k ret s) :=
  SyncStep.run_keeps keepsA keepSpecQ s hk hr

/-- **A signal on the toy keeps the waiters of every key but its condition variable's.** -/
example (c k' : Nat) (n? : Option Nat) (ret : BitVec 32 → M (Next St Mem Ctl Nat)) (hk : k' ≠ c)
    (hr : ∀ v, Fixes (fun st => (Q.stateAt st.mem).waiters k') (ret v)) :
    Fixes (fun st => (Q.stateAt st.mem).waiters k')
      (Cond.signal A Q "pthread_cond_signal" c n? ret) :=
  Cond.signal_keeps keepsA keepSpecQ hk hr

end FVM.Tests.SyncObjects.Keeps
