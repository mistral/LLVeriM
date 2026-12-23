import FVM.Core.Effects.Rets
import FVM.Core.Effects.Fixes
import FVM.Libraries.SyncObjects.Cond
import FVM.Libraries.SyncObjects.Guard

/-!
# A blocking call's next step, and what every step returns and reads

* `SyncStep.run`: the step of a call between two of its accesses (`SyncStep`), as an instance's
  thread step runs it: `k` is the instance's control at a step (where the call goes on), `ret` its
  return of the call with a status.
* **What a step ends in** (`*_rets`): it goes on at `k` of a step, blocks on a condition that reads
  the shared memory only through `SyncOps.wordAt` (`Wake`), or, a condition wait in its queue, only
  through the queues (`QueueOps.Wake`), or ends as the caller's continuation does; it never spawns,
  joins or detaches a thread, finishes or meets a barrier. So a property of the instance's step ends
  holds of every protocol step once it holds of those four (`SyncStep.run_rets`).
* **What a step reads of the oracles** (`*_tickRead`): only at the counters (`TickRead`), when the
  instance's accesses and queue operations do (`SyncOps.TickReads`, `QueueOps.TickReads`) and so
  does the caller's continuation.
* **Which keys a step changes** (`*_keeps`): a condition wait's release, which enters the condition
  variable's queue, and its wake, which resumes from it, keep the waiters of every other key, and
  every other step keeps them all (`SyncStep.queue?`, `SyncStep.run_keeps`), as does a signal at
  every key but its condition variable's (`Cond.signal_keeps`), when the instance's accesses keep
  the queues (`SyncOps.Keeps`), its queue operations do what `QueueOps.KeepSpec` says, and so does
  the caller's continuation.
-/

namespace FVM.SyncObjects

open FVM FVM.Concurrency

variable {ε σ E μ P V K σ' C R : Type} [SyncErr ε]

/-- **A blocking call's next step** (`SyncStep`), thread `i`, with the instance's accesses `A`, its
queue operations `Q`, where its condition variables' queues lie, and its layout `L`: `k` gives the
instance's control at a step, `ret` returns from the call with a status. The steps that need an
owner word take the thread's code from the instance (`SyncOps.owner`); a condition variable's queue
holds the id itself. -/
def SyncStep.run [HasTicks σ] [DecidableEq K] (A : SyncOps ε σ E μ P V)
    (Q : QueueOps ε σ E μ P K) (L : Layout P) (i : Tid) (k : SyncStep P → C)
    (ret : BitVec 32 → SemM ε σ E (Next σ' μ C R)) : SyncStep P → SemM ε σ E (Next σ' μ C R)
  | .lock q => Mutex.lockByKind A i q ret (k (.lock q)) (k (.ownerCheck q .lock))
  | .mutexUsers q => Mutex.checkUsers A L q ret
  | .mutexFields q => Mutex.initFields A L q ret
  | .mutexMark q => Mutex.markUnchecked A q ret
  | .ownerCheck q m => Mutex.ownerCheck A L q m k
  | .ownerSet q m => Mutex.ownerSet A L i q m k ret
  | .holdersRead q m => Mutex.holdersRead A L q m k
  | .holdersWrite q n m => Mutex.holdersWrite A L q n m k ret
  | .ownerClear q => Mutex.ownerClear A L q k
  | .unlockRelease q => Mutex.unlockRelease A q ret
  | .condWait c q => Cond.wait A L c q k
  | .condRead c q first => Cond.read A c q first k
  | .condBind c q v first => Cond.bind A L c q v first k
  | .condMark c q v => Cond.mark A L c q v k
  | .condClash c v => Cond.clash A L c v k
  | .condClashCounter c v r => Cond.clashCounter A Q c v r
  | .condUse c q v => Cond.use A L c q v k
  | .condClear c q v => Cond.clear A L c q v k
  | .condUnlock c q v => Cond.release A Q i c q v k
  | .condWake c q => Cond.wake A Q i c q k
  | .condSpur c q v => Cond.spur A L c q v k
  | .relock c q =>
    Mutex.lockByKind A i q (fun _ => pure (.cont (k (.condUnuse c q)))) (k (.relock c q))
      (k (.ownerCheck q (.retake c)))
  | .condUnuse c q => Cond.unuse A L c q k
  | .condLeave c => Cond.leave A L c ret
  | .condInitRecord c => Cond.initRecord A L c ret
  | .condCounter c => Cond.destroyCounter A c ret
  | .condBusy c => Cond.destroyBusy A c k
  | .condBlocked c old => Cond.blocked A Q L c old
  | .guardCheck g => Guard.check A g k ret
  | .guardClaim g => Guard.claim A L i g k ret

/-! ## What a step ends in -/

/-- **A wake-up condition that reads the shared memory only through `wordAt`**: two memories with
the same words give it the same value. -/
def Wake (A : SyncOps ε σ E μ P V) (p : μ → Bool) : Prop :=
  ∀ m m', (∀ w q, A.wordAt w m q = A.wordAt w m' q) → p m = p m'

set_option hygiene false in
/-- Close a `Rets` goal over a protocol's body, with the continuations' facts named `hk` (a step's
control), `hb` (a block), `hr` (the return), `ht`, `hf` (a continuation). -/
local macro "rets_go" : tactic => `(tactic| repeat' (first
  | exact Rets.throw _
  | exact hr _
  | exact ht
  | exact hf
  | exact Rets.pure (hk _)
  | exact Rets.pure (hb _ fun _ _ h => by simp only [h])
  | exact Rets.pure (hb _ _ fun _ _ h => by simp only [h])
  | exact Rets.pure (hq _ _ (WaitQueue.wakeCond_wake _ _ _ _))
  | (refine Rets.bind fun _ => ?_)
  | split
  | (dsimp only)))

section Rets

variable {A : SyncOps ε σ E μ P V} {L : Layout P} {Pn : Next σ' μ C R → Prop}
  {ret : BitVec 32 → SemM ε σ E (Next σ' μ C R)} {k : SyncStep P → C}

omit [SyncErr ε] in
theorem Mutex.init_rets {q : P} (hk : ∀ s, Pn (.cont (k s))) (hr : ∀ v, Rets Pn (ret v)) :
    Rets Pn (Mutex.init A q k ret) := by
  unfold Mutex.init; rets_go

omit [SyncErr ε] in
/-- Provisional: what `Mutex.initFields` ends in (`Rets`). -/
theorem Mutex.initFields_rets {q : P} (hr : ∀ v, Rets Pn (ret v)) :
    Rets Pn (Mutex.initFields A L q ret) := by
  unfold Mutex.initFields; rets_go

/-- Provisional: what `Mutex.mark` ends in (`Rets`). -/
theorem Mutex.mark_rets {name : String} {q : P} (hk : ∀ s, Pn (.cont (k s))) :
    Rets Pn (Mutex.mark A name q k) := by
  unfold Mutex.mark; rets_go

theorem Mutex.destroy_rets {name : String} {q : P} (hk : ∀ s, Pn (.cont (k s)))
    (hr : ∀ v, Rets Pn (ret v)) : Rets Pn (Mutex.destroy A L name q k ret) := by
  unfold Mutex.destroy Mutex.mark; rets_go

/-- Provisional: what `Mutex.markUnchecked` ends in (`Rets`). -/
theorem Mutex.markUnchecked_rets {q : P} (hr : ∀ v, Rets Pn (ret v)) :
    Rets Pn (Mutex.markUnchecked A q ret) := by
  unfold Mutex.markUnchecked; rets_go

/-- Provisional: what `Mutex.ownerCheck` ends in (`Rets`). -/
theorem Mutex.ownerCheck_rets {q : P} {c : MutexCall P} (hk : ∀ s, Pn (.cont (k s))) :
    Rets Pn (Mutex.ownerCheck A L q c k) := by
  unfold Mutex.ownerCheck; rets_go

/-- Provisional: what `Mutex.ownerSet` ends in (`Rets`). -/
theorem Mutex.ownerSet_rets {i : Tid} {q : P} {c : MutexCall P} (hk : ∀ s, Pn (.cont (k s)))
    (hr : ∀ v, Rets Pn (ret v)) : Rets Pn (Mutex.ownerSet A L i q c k ret) := by
  unfold Mutex.ownerSet; rets_go

omit [SyncErr ε] in
/-- Provisional: what `Mutex.ownerClear` ends in (`Rets`). -/
theorem Mutex.ownerClear_rets {q : P} (hk : ∀ s, Pn (.cont (k s))) :
    Rets Pn (Mutex.ownerClear A L q k) := by
  unfold Mutex.ownerClear; rets_go

omit [SyncErr ε] in
/-- Provisional: what `Mutex.holdersRead` ends in (`Rets`). -/
theorem Mutex.holdersRead_rets {q : P} {up : MutexCall P} (hk : ∀ s, Pn (.cont (k s))) :
    Rets Pn (Mutex.holdersRead A L q up k) := by
  unfold Mutex.holdersRead; rets_go

omit [SyncErr ε] in
/-- Provisional: what `Mutex.holdersWrite` ends in (`Rets`). -/
theorem Mutex.holdersWrite_rets {q : P} {n : BitVec 32} {up : MutexCall P}
    (hk : ∀ s, Pn (.cont (k s)))
    (hr : ∀ v, Rets Pn (ret v)) : Rets Pn (Mutex.holdersWrite A L q n up k ret) := by
  unfold Mutex.holdersWrite; rets_go

/-- Provisional: what `Mutex.unlockRelease` ends in (`Rets`). -/
theorem Mutex.unlockRelease_rets {q : P} (hr : ∀ v, Rets Pn (ret v)) :
    Rets Pn (Mutex.unlockRelease A q ret) := by
  unfold Mutex.unlockRelease Mutex.releaseWord; rets_go

theorem Mutex.checkUsers_rets {q : P} (hr : ∀ v, Rets Pn (ret v)) :
    Rets Pn (Mutex.checkUsers A L q ret) := by
  unfold Mutex.checkUsers; rets_go

theorem Mutex.relock_rets {q : P} {w : BitVec 32} {retry : C}
    (hb : ∀ p, Wake A p → Pn (.block (.cond p retry))) (hr : ∀ v, Rets Pn (ret v)) :
    Rets Pn (Mutex.relock A q w ret retry) := by
  unfold Mutex.relock Mutex.blockOn; rets_go

theorem Mutex.lockThen_rets {w : BitVec 32} {q : P} {old : BitVec 32} {ok : Bool} {retry : C}
    (hb : ∀ p, Wake A p → Pn (.block (.cond p retry))) (hr : ∀ v, Rets Pn (ret v)) :
    Rets Pn (Mutex.lockThen A w q old ok ret retry) := by
  unfold Mutex.lockThen Mutex.blockOn
  split
  · exact hr 0
  · split
    · exact Mutex.relock_rets hb hr
    · rets_go

theorem Mutex.lock_rets {i : Tid} {q : P} {retry : C}
    (hb : ∀ p, Wake A p → Pn (.block (.cond p retry))) (hr : ∀ v, Rets Pn (ret v)) :
    Rets Pn (Mutex.lock A i q ret retry) := by
  unfold Mutex.lock
  refine Rets.bind fun _ => Rets.bind fun _ => Rets.bind fun _ => ?_
  split
  exact Mutex.lockThen_rets hb hr

/-- Provisional: what `Mutex.lockByKind` ends in (`Rets`). -/
theorem Mutex.lockByKind_rets {i : Tid} {q : P} {retry taken : C}
    (hb : ∀ p, Wake A p → Pn (.block (.cond p retry))) (ht : Pn (.cont taken))
    (hr : ∀ v, Rets Pn (ret v)) : Rets Pn (Mutex.lockByKind A i q ret retry taken) := by
  unfold Mutex.lockByKind
  refine Rets.bind fun κ => ?_
  split
  · refine Rets.bind fun _ => Rets.bind fun _ => Rets.bind fun _ => ?_
    split
    split
    · exact Rets.pure ht
    · exact Mutex.lockThen_rets hb hr
  · exact Mutex.lock_rets hb hr

theorem Mutex.trylock_rets {i : Tid} {q : P} (hk : ∀ s, Pn (.cont (k s)))
    (hr : ∀ v, Rets Pn (ret v)) : Rets Pn (Mutex.trylock A L i q k ret) := by
  unfold Mutex.trylock; rets_go

theorem Mutex.unlockStatus_rets {i : Tid} {q : P} (hk : ∀ s, Pn (.cont (k s)))
    (hr : ∀ v, Rets Pn (ret v)) : Rets Pn (Mutex.unlockStatus A L i q k ret) := by
  unfold Mutex.unlockStatus; rets_go

omit [SyncErr ε] in
theorem Cond.init_rets {c : P} (hk : ∀ s, Pn (.cont (k s))) : Rets Pn (Cond.init A c k) := by
  unfold Cond.init; rets_go

omit [SyncErr ε] in
theorem Cond.initRecord_rets {c : P} (hr : ∀ v, Rets Pn (ret v)) :
    Rets Pn (Cond.initRecord A L c ret) := by
  unfold Cond.initRecord; rets_go

theorem Cond.destroy_rets {name : String} {c : P} (hk : ∀ s, Pn (.cont (k s))) :
    Rets Pn (Cond.destroy A L name c k) := by
  unfold Cond.destroy; rets_go

theorem Cond.destroyCounter_rets {c : P} (hr : ∀ v, Rets Pn (ret v)) :
    Rets Pn (Cond.destroyCounter A c ret) := by
  unfold Cond.destroyCounter; rets_go

theorem Cond.destroyBusy_rets {c : P} (hk : ∀ s, Pn (.cont (k s))) :
    Rets Pn (Cond.destroyBusy A c k) := by
  unfold Cond.destroyBusy; rets_go

theorem Cond.blocked_rets {Q : QueueOps ε σ E μ P K} {c : P} {old : BitVec 32} :
    Rets Pn (Cond.blocked A Q L c old : SemM ε σ E _) := by
  unfold Cond.blocked; rets_go

omit [SyncErr ε] in
theorem Cond.mark_rets {c q : P} {v : BitVec 32} (hk : ∀ s, Pn (.cont (k s))) :
    Rets Pn (Cond.mark A L c q v k) := by
  unfold Cond.mark; rets_go

omit [SyncErr ε] in
theorem Cond.clash_rets {c : P} {v : BitVec 32} (hk : ∀ s, Pn (.cont (k s))) :
    Rets Pn (Cond.clash A L c v k) := by
  unfold Cond.clash; rets_go

theorem Cond.clashCounter_rets {Q : QueueOps ε σ E μ P K} {c : P} {v r : BitVec 32} :
    Rets Pn (Cond.clashCounter A Q c v r : SemM ε σ E _) := by
  unfold Cond.clashCounter; rets_go

omit [SyncErr ε] in
theorem Cond.spur_rets {c q : P} {v : BitVec 32} (hk : ∀ s, Pn (.cont (k s))) :
    Rets Pn (Cond.spur A L c q v k) := by
  unfold Cond.spur; rets_go

theorem Cond.signal_rets [HasTicks σ] [DecidableEq K] {Q : QueueOps ε σ E μ P K} {name : String}
    {c : P} {n? : Option Nat} (hr : ∀ v, Rets Pn (ret v)) :
    Rets Pn (Cond.signal A Q name c n? ret) := by
  unfold Cond.signal; rets_go

theorem Cond.wait_rets {c q : P} (hk : ∀ s, Pn (.cont (k s))) : Rets Pn (Cond.wait A L c q k) := by
  unfold Cond.wait; rets_go

theorem Cond.waitStatus_rets {i : Tid} {c q : P} (hk : ∀ s, Pn (.cont (k s)))
    (hr : ∀ v, Rets Pn (ret v)) : Rets Pn (Cond.waitStatus A L i c q k ret) := by
  unfold Cond.waitStatus
  refine Rets.bind fun κ => ?_
  cases κ with
  | posixDefault | normal | unchecked => exact Cond.wait_rets hk
  | errorcheck _ _ => rets_go

theorem Cond.read_rets {c q : P} {first : Bool} (hk : ∀ s, Pn (.cont (k s))) :
    Rets Pn (Cond.read A c q first k) := by
  unfold Cond.read; rets_go

theorem Cond.bind_rets {c q : P} {v : BitVec 32} {first : Bool} (hk : ∀ s, Pn (.cont (k s))) :
    Rets Pn (Cond.bind A L c q v first k) := by
  unfold Cond.bind; rets_go

omit [SyncErr ε] in
theorem Cond.use_rets {c q : P} {v : BitVec 32} (hk : ∀ s, Pn (.cont (k s))) :
    Rets Pn (Cond.use A L c q v k) := by
  unfold Cond.use; rets_go

omit [SyncErr ε] in
/-- Provisional: what `Cond.clear` ends in (`Rets`). -/
theorem Cond.clear_rets {c q : P} {v : BitVec 32} (hk : ∀ s, Pn (.cont (k s))) :
    Rets Pn (Cond.clear A L c q v k) := by
  unfold Cond.clear; rets_go

theorem Cond.unuse_rets {c q : P} (hk : ∀ s, Pn (.cont (k s))) :
    Rets Pn (Cond.unuse A L c q k) := by
  unfold Cond.unuse; rets_go

theorem Cond.release_rets [HasTicks σ] [DecidableEq K] {Q : QueueOps ε σ E μ P K} {i : Tid}
    {c q : P} {v : BitVec 32} (hk : ∀ s, Pn (.cont (k s)))
    (hq : ∀ s p, Q.Wake p → Pn (.block (.cond p (k s)))) :
    Rets Pn (Cond.release A Q i c q v k) := by
  unfold Cond.release Mutex.releaseWord; rets_go

theorem Cond.wake_rets [DecidableEq K] {Q : QueueOps ε σ E μ P K} {i : Tid} {c q : P}
    (hk : ∀ s, Pn (.cont (k s))) (hb : ∀ s p, Wake A p → Pn (.block (.cond p (k s))))
    (hq : ∀ s p, Q.Wake p → Pn (.block (.cond p (k s)))) :
    Rets Pn (Cond.wake A Q i c q k : SemM ε σ E _) := by
  unfold Cond.wake
  exact WaitQueue.resume_rets (hq _) fun _ _ =>
    Mutex.lockByKind_rets (hb _) (hk _) fun _ => Rets.pure (hk _)

theorem Cond.leave_rets {c : P} (hr : ∀ v, Rets Pn (ret v)) : Rets Pn (Cond.leave A L c ret) := by
  unfold Cond.leave; rets_go

omit [SyncErr ε] in
theorem Guard.check_rets {g : P} (hk : ∀ s, Pn (.cont (k s))) (hr : ∀ v, Rets Pn (ret v)) :
    Rets Pn (Guard.check A g k ret) := by
  unfold Guard.check; rets_go

theorem Guard.claim_rets {i : Tid} {g : P} (hb : ∀ s p, Wake A p → Pn (.block (.cond p (k s))))
    (hr : ∀ v, Rets Pn (ret v)) : Rets Pn (Guard.claim A L i g k ret) := by
  unfold Guard.claim; rets_go

omit [SyncErr ε] in
theorem Guard.release_rets {g : P} {fin : SemM ε σ E (Next σ' μ C R)} (hf : Rets Pn fin) :
    Rets Pn (Guard.release A g fin) := by
  unfold Guard.release; rets_go

omit [SyncErr ε] in
theorem Guard.abort_rets {g : P} {fin : SemM ε σ E (Next σ' μ C R)} (hf : Rets Pn fin) :
    Rets Pn (Guard.abort A L g fin) := by
  unfold Guard.abort; rets_go

/-- **What a blocking call's step ends in**: it goes on at a step's control, blocks on a condition
read through `wordAt`, or through the queues (`QueueOps.Wake`), or returns as `ret` does. -/
theorem SyncStep.run_rets [HasTicks σ] [DecidableEq K] {Q : QueueOps ε σ E μ P K} {i : Tid}
    (hk : ∀ s, Pn (.cont (k s))) (hb : ∀ s p, Wake A p → Pn (.block (.cond p (k s))))
    (hq : ∀ s p, Q.Wake p → Pn (.block (.cond p (k s)))) (hr : ∀ v, Rets Pn (ret v))
    (s : SyncStep P) : Rets Pn (SyncStep.run A Q L i k ret s) := by
  cases s with
  | lock q => exact Mutex.lockByKind_rets (hb _) (hk _) hr
  | mutexUsers q => exact Mutex.checkUsers_rets hr
  | mutexFields q => exact Mutex.initFields_rets hr
  | mutexMark q => exact Mutex.markUnchecked_rets hr
  | ownerCheck q m => exact Mutex.ownerCheck_rets hk
  | ownerSet q m => exact Mutex.ownerSet_rets hk hr
  | holdersRead q m => exact Mutex.holdersRead_rets hk
  | holdersWrite q n m => exact Mutex.holdersWrite_rets hk hr
  | ownerClear q => exact Mutex.ownerClear_rets hk
  | unlockRelease q => exact Mutex.unlockRelease_rets hr
  | condWait c q => exact Cond.wait_rets hk
  | condRead c q first => exact Cond.read_rets hk
  | condBind c q v first => exact Cond.bind_rets hk
  | condMark c q v => exact Cond.mark_rets hk
  | condClash c v => exact Cond.clash_rets hk
  | condClashCounter c v r => exact Cond.clashCounter_rets
  | condUse c q v => exact Cond.use_rets hk
  | condClear c q v => exact Cond.clear_rets hk
  | condUnlock c q v => exact Cond.release_rets hk hq
  | condWake c q => exact Cond.wake_rets hk hb hq
  | condSpur c q v => exact Cond.spur_rets hk
  | relock c q => exact Mutex.lockByKind_rets (hb _) (hk _) fun _ => Rets.pure (hk _)
  | condUnuse c q => exact Cond.unuse_rets hk
  | condLeave c => exact Cond.leave_rets hr
  | condInitRecord c => exact Cond.initRecord_rets hr
  | condCounter c => exact Cond.destroyCounter_rets hr
  | condBusy c => exact Cond.destroyBusy_rets hk
  | condBlocked c old => exact Cond.blocked_rets
  | guardCheck g => exact Guard.check_rets hk hr
  | guardClaim g => exact Guard.claim_rets hb hr

end Rets

/-! ## What a step reads of the oracles -/

/-- **The instance's accesses read their oracles only at the counters** (`TickRead`). -/
class SyncOps.TickReads [HasTicks σ] (A : SyncOps ε σ E μ P V) : Prop where
  /-- each access -/
  acc : ∀ a, TickRead (A.acc a)
  /-- each integer decoding -/
  int : ∀ w v, TickRead (A.int w v)
  /-- each compare-exchange result -/
  casRes : ∀ w v, TickRead (A.casRes w v)
  /-- each object's name -/
  tag : ∀ q, TickRead (A.tag q)
  /-- each mutex's kind; the default's holds as it is a return -/
  mutexKind : ∀ q, TickRead (A.mutexKind q) := by intro _; exact TickRead.pure _
  /-- whether each mutex checks no owner; the default's holds as the kind's does -/
  checksNoOwner : ∀ q, TickRead (A.checksNoOwner q) := by
    intro _; first
      | exact TickRead.pure _
      | exact TickRead.bind (mutexKind _) fun _ => TickRead.pure _

set_option hygiene false in
/-- Close a `TickRead` goal over a protocol's body, with the instance's accesses' fact `hA` and the
continuations' facts named `hr`, `ht`, `hf`. -/
local macro "tick_go" : tactic => `(tactic| repeat' (first
  | exact TickRead.throw _
  | exact TickRead.pure _
  | exact hr _
  | exact ht
  | exact hf
  | exact hA.acc _
  | exact hA.int _ _
  | exact hA.casRes _ _
  | exact hA.tag _
  | exact hA.mutexKind _
  | exact hA.checksNoOwner _
  | exact ownerWord?_tickRead _
  | exact Mutex.unlockCheck_tickRead
  | exact Mutex.releaseWord_tickRead
  | exact hQ.get
  | exact hQ.set _
  | exact WaitQueue.notify_tickRead
  | exact fun s => TickReadAt.choose _ s
  | (refine TickRead.bind ?_ fun _ => ?_)
  | split
  | (dsimp only)))

section TickRead

variable [HasTicks σ] {A : SyncOps ε σ E μ P V} [hA : A.TickReads] {L : Layout P}
  [DecidableEq K] {Q : QueueOps ε σ E μ P K} [hQ : Q.TickReads]
  {ret : BitVec 32 → SemM ε σ E (Next σ' μ C R)} {k : SyncStep P → C}

/-- Provisional: what `Mutex.releaseWord` reads of the oracles (`TickRead`). -/
theorem Mutex.releaseWord_tickRead {q : P} : TickRead (Mutex.releaseWord A q) := by
  unfold Mutex.releaseWord
  refine TickRead.bind (hA.acc _) fun _ => TickRead.bind (hA.int _ _) fun _ => ?_
  split
  · exact TickRead.throw _
  · exact TickRead.pure _

omit [SyncErr ε] in
theorem Mutex.init_tickRead {q : P} (hr : ∀ v, TickRead (ret v)) :
    TickRead (Mutex.init A q k ret) := by
  unfold Mutex.init; tick_go

omit [SyncErr ε] in
/-- Provisional: what `Mutex.initFields` reads of the oracles (`TickRead`). -/
theorem Mutex.initFields_tickRead {q : P} (hr : ∀ v, TickRead (ret v)) :
    TickRead (Mutex.initFields A L q ret) := by
  unfold Mutex.initFields; tick_go

/-- Provisional: what `Mutex.mark` reads of the oracles (`TickRead`). -/
theorem Mutex.mark_tickRead {name : String} {q : P} :
    TickRead (Mutex.mark A name q k : SemM ε σ E (Next σ' μ C R)) := by
  unfold Mutex.mark; tick_go

theorem Mutex.destroy_tickRead {name : String} {q : P} (hr : ∀ v, TickRead (ret v)) :
    TickRead (Mutex.destroy A L name q k ret) := by
  unfold Mutex.destroy Mutex.mark; tick_go

/-- Provisional: what `Mutex.markUnchecked` reads of the oracles (`TickRead`). -/
theorem Mutex.markUnchecked_tickRead {q : P} (hr : ∀ v, TickRead (ret v)) :
    TickRead (Mutex.markUnchecked A q ret) := by
  unfold Mutex.markUnchecked; tick_go

/-- Provisional: what `Mutex.ownerCheck` reads of the oracles (`TickRead`). -/
theorem Mutex.ownerCheck_tickRead {q : P} {c : MutexCall P} :
    TickRead (Mutex.ownerCheck A L q c k : SemM ε σ E (Next σ' μ C R)) := by
  unfold Mutex.ownerCheck; tick_go

/-- Provisional: what `Mutex.ownerSet` reads of the oracles (`TickRead`). -/
theorem Mutex.ownerSet_tickRead {i : Tid} {q : P} {c : MutexCall P}
    (hr : ∀ v, TickRead (ret v)) : TickRead (Mutex.ownerSet A L i q c k ret) := by
  unfold Mutex.ownerSet; tick_go

omit [SyncErr ε] in
/-- Provisional: what `Mutex.ownerClear` reads of the oracles (`TickRead`). -/
theorem Mutex.ownerClear_tickRead {q : P} :
    TickRead (Mutex.ownerClear A L q k : SemM ε σ E (Next σ' μ C R)) := by
  unfold Mutex.ownerClear; tick_go

omit [SyncErr ε] in
/-- Provisional: what `Mutex.holdersRead` reads of the oracles (`TickRead`). -/
theorem Mutex.holdersRead_tickRead {q : P} {up : MutexCall P} :
    TickRead (Mutex.holdersRead A L q up k : SemM ε σ E (Next σ' μ C R)) := by
  unfold Mutex.holdersRead; tick_go

omit [SyncErr ε] in
/-- Provisional: what `Mutex.holdersWrite` reads of the oracles (`TickRead`). -/
theorem Mutex.holdersWrite_tickRead {q : P} {n : BitVec 32} {up : MutexCall P}
    (hr : ∀ v, TickRead (ret v)) : TickRead (Mutex.holdersWrite A L q n up k ret) := by
  unfold Mutex.holdersWrite; tick_go

/-- Provisional: what `Mutex.unlockRelease` reads of the oracles (`TickRead`). -/
theorem Mutex.unlockRelease_tickRead {q : P} (hr : ∀ v, TickRead (ret v)) :
    TickRead (Mutex.unlockRelease A q ret) := by
  unfold Mutex.unlockRelease; tick_go

theorem Mutex.checkUsers_tickRead {q : P} (hr : ∀ v, TickRead (ret v)) :
    TickRead (Mutex.checkUsers A L q ret) := by
  unfold Mutex.checkUsers; tick_go

theorem Mutex.relock_tickRead {q : P} {w : BitVec 32} {retry : C} (hr : ∀ v, TickRead (ret v)) :
    TickRead (Mutex.relock A q w ret retry) := by
  unfold Mutex.relock; tick_go

theorem Mutex.lockThen_tickRead {w : BitVec 32} {q : P} {old : BitVec 32} {ok : Bool} {retry : C}
    (hr : ∀ v, TickRead (ret v)) : TickRead (Mutex.lockThen A w q old ok ret retry) := by
  unfold Mutex.lockThen
  split
  · exact hr 0
  · split
    · exact Mutex.relock_tickRead hr
    · tick_go

theorem Mutex.lock_tickRead {i : Tid} {q : P} {retry : C} (hr : ∀ v, TickRead (ret v)) :
    TickRead (Mutex.lock A i q ret retry) := by
  unfold Mutex.lock
  refine TickRead.bind (ownerWord?_tickRead _) fun _ => TickRead.bind (hA.acc _) fun _ =>
    TickRead.bind (hA.casRes _ _) fun _ => ?_
  split
  exact Mutex.lockThen_tickRead hr

/-- Provisional: what `Mutex.lockByKind` reads of the oracles (`TickRead`). -/
theorem Mutex.lockByKind_tickRead {i : Tid} {q : P} {retry taken : C}
    (hr : ∀ v, TickRead (ret v)) : TickRead (Mutex.lockByKind A i q ret retry taken) := by
  unfold Mutex.lockByKind
  refine TickRead.bind (hA.mutexKind _) fun κ => ?_
  split
  · refine TickRead.bind (ownerWord?_tickRead _) fun _ => TickRead.bind (hA.acc _) fun _ =>
      TickRead.bind (hA.casRes _ _) fun _ => ?_
    split
    split
    · exact TickRead.pure _
    · exact Mutex.lockThen_tickRead hr
  · exact Mutex.lock_tickRead hr

theorem Mutex.trylock_tickRead {i : Tid} {q : P} (hr : ∀ v, TickRead (ret v)) :
    TickRead (Mutex.trylock A L i q k ret) := by
  unfold Mutex.trylock; tick_go

theorem Mutex.unlockCheck_tickRead {w old : BitVec 32} :
    TickRead (Mutex.unlockCheck w old : SemM ε σ E Unit) := by
  unfold Mutex.unlockCheck
  split
  · exact TickRead.pure _
  · exact TickRead.throw _

theorem Mutex.unlock_tickRead {i : Tid} {q : P} : TickRead (Mutex.unlock A i q) := by
  unfold Mutex.unlock; tick_go

theorem Mutex.unlockStatus_tickRead {i : Tid} {q : P} (hr : ∀ v, TickRead (ret v)) :
    TickRead (Mutex.unlockStatus A L i q k ret) := by
  unfold Mutex.unlockStatus
  refine TickRead.bind (hA.mutexKind _) fun κ => ?_
  cases κ with
  | posixDefault | normal => exact TickRead.bind Mutex.unlock_tickRead fun _ => hr 0
  | errorcheck _ _ | unchecked => tick_go

omit [SyncErr ε] in
theorem Cond.init_tickRead {c : P} :
    TickRead (Cond.init A c k : SemM ε σ E (Next σ' μ C R)) := by
  unfold Cond.init; tick_go

omit [SyncErr ε] in
theorem Cond.initRecord_tickRead {c : P} (hr : ∀ v, TickRead (ret v)) :
    TickRead (Cond.initRecord A L c ret) := by
  unfold Cond.initRecord; tick_go

theorem Cond.destroy_tickRead {name : String} {c : P} :
    TickRead (Cond.destroy A L name c k : SemM ε σ E (Next σ' μ C R)) := by
  unfold Cond.destroy; tick_go

theorem Cond.destroyCounter_tickRead {c : P} (hr : ∀ v, TickRead (ret v)) :
    TickRead (Cond.destroyCounter A c ret) := by
  unfold Cond.destroyCounter; tick_go

theorem Cond.destroyBusy_tickRead {c : P} :
    TickRead (Cond.destroyBusy A c k : SemM ε σ E (Next σ' μ C R)) := by
  unfold Cond.destroyBusy; tick_go

omit [DecidableEq K] in
theorem Cond.blocked_tickRead {c : P} {old : BitVec 32} :
    TickRead (Cond.blocked A Q L c old : SemM ε σ E (Next σ' μ C R)) := by
  unfold Cond.blocked; tick_go

omit [SyncErr ε] in
theorem Cond.mark_tickRead {c q : P} {v : BitVec 32} :
    TickRead (Cond.mark A L c q v k : SemM ε σ E (Next σ' μ C R)) := by
  unfold Cond.mark; tick_go

omit [SyncErr ε] in
theorem Cond.clash_tickRead {c : P} {v : BitVec 32} :
    TickRead (Cond.clash A L c v k : SemM ε σ E (Next σ' μ C R)) := by
  unfold Cond.clash; tick_go

omit [DecidableEq K] in
theorem Cond.clashCounter_tickRead {c : P} {v r : BitVec 32} :
    TickRead (Cond.clashCounter A Q c v r : SemM ε σ E (Next σ' μ C R)) := by
  unfold Cond.clashCounter; tick_go

omit [SyncErr ε] in
theorem Cond.spur_tickRead {c q : P} {v : BitVec 32} :
    TickRead (Cond.spur A L c q v k : SemM ε σ E (Next σ' μ C R)) := by
  unfold Cond.spur; tick_go

theorem Cond.signal_tickRead {name : String} {c : P} {n? : Option Nat}
    (hr : ∀ v, TickRead (ret v)) : TickRead (Cond.signal A Q name c n? ret) := by
  unfold Cond.signal; tick_go

theorem Cond.wait_tickRead {c q : P} :
    TickRead (Cond.wait A L c q k : SemM ε σ E (Next σ' μ C R)) := by
  unfold Cond.wait; tick_go

theorem Cond.waitStatus_tickRead {i : Tid} {c q : P} (hr : ∀ v, TickRead (ret v)) :
    TickRead (Cond.waitStatus A L i c q k ret) := by
  unfold Cond.waitStatus
  refine TickRead.bind (hA.mutexKind _) fun κ => ?_
  cases κ with
  | posixDefault | normal | unchecked => exact Cond.wait_tickRead
  | errorcheck _ _ => tick_go

theorem Cond.read_tickRead {c q : P} {first : Bool} :
    TickRead (Cond.read A c q first k : SemM ε σ E (Next σ' μ C R)) := by
  unfold Cond.read; tick_go

theorem Cond.bind_tickRead {c q : P} {v : BitVec 32} {first : Bool} :
    TickRead (Cond.bind A L c q v first k : SemM ε σ E (Next σ' μ C R)) := by
  unfold Cond.bind; tick_go

omit [SyncErr ε] in
theorem Cond.use_tickRead {c q : P} {v : BitVec 32} :
    TickRead (Cond.use A L c q v k : SemM ε σ E (Next σ' μ C R)) := by
  unfold Cond.use; tick_go

omit [SyncErr ε] in
/-- Provisional: what `Cond.clear` reads of the oracles (`TickRead`). -/
theorem Cond.clear_tickRead {c q : P} {v : BitVec 32} :
    TickRead (Cond.clear A L c q v k : SemM ε σ E (Next σ' μ C R)) := by
  unfold Cond.clear; tick_go

theorem Cond.unuse_tickRead {c q : P} :
    TickRead (Cond.unuse A L c q k : SemM ε σ E (Next σ' μ C R)) := by
  unfold Cond.unuse; tick_go

theorem Cond.release_tickRead {i : Tid} {c q : P} {v : BitVec 32} :
    TickRead (Cond.release A Q i c q v k : SemM ε σ E (Next σ' μ C R)) := by
  unfold Cond.release
  refine TickRead.bind (hA.mutexKind _) fun κ => ?_
  dsimp only
  split
  · exact TickRead.bind Mutex.releaseWord_tickRead fun _ => by tick_go
  · exact TickRead.bind Mutex.unlock_tickRead fun _ => by tick_go

theorem Cond.wake_tickRead {i : Tid} {c q : P} :
    TickRead (Cond.wake A Q i c q k : SemM ε σ E (Next σ' μ C R)) := by
  unfold Cond.wake
  exact WaitQueue.resume_tickRead fun _ => Mutex.lockByKind_tickRead fun _ => TickRead.pure _

theorem Cond.leave_tickRead {c : P} (hr : ∀ v, TickRead (ret v)) :
    TickRead (Cond.leave A L c ret) := by
  unfold Cond.leave; tick_go

omit [SyncErr ε] in
theorem Guard.check_tickRead {g : P} (hr : ∀ v, TickRead (ret v)) :
    TickRead (Guard.check A g k ret) := by
  unfold Guard.check; tick_go

theorem Guard.claim_tickRead {i : Tid} {g : P} (hr : ∀ v, TickRead (ret v)) :
    TickRead (Guard.claim A L i g k ret) := by
  unfold Guard.claim; tick_go

omit [SyncErr ε] in
theorem Guard.release_tickRead {g : P} {fin : SemM ε σ E (Next σ' μ C R)} (hf : TickRead fin) :
    TickRead (Guard.release A g fin) := by
  unfold Guard.release; tick_go

omit [SyncErr ε] in
theorem Guard.abort_tickRead {g : P} {fin : SemM ε σ E (Next σ' μ C R)} (hf : TickRead fin) :
    TickRead (Guard.abort A L g fin) := by
  unfold Guard.abort; tick_go

/-- **A blocking call's step reads its oracles only at the counters**, as the instance's accesses,
its queue operations and its return do. -/
theorem SyncStep.run_tickRead {i : Tid} (hr : ∀ v, TickRead (ret v)) (s : SyncStep P) :
    TickRead (SyncStep.run A Q L i k ret s) := by
  cases s with
  | lock q => exact Mutex.lockByKind_tickRead hr
  | mutexUsers q => exact Mutex.checkUsers_tickRead hr
  | mutexFields q => exact Mutex.initFields_tickRead hr
  | mutexMark q => exact Mutex.markUnchecked_tickRead hr
  | ownerCheck q m => exact Mutex.ownerCheck_tickRead
  | ownerSet q m => exact Mutex.ownerSet_tickRead hr
  | holdersRead q m => exact Mutex.holdersRead_tickRead
  | holdersWrite q n m => exact Mutex.holdersWrite_tickRead hr
  | ownerClear q => exact Mutex.ownerClear_tickRead
  | unlockRelease q => exact Mutex.unlockRelease_tickRead hr
  | condWait c q => exact Cond.wait_tickRead
  | condRead c q first => exact Cond.read_tickRead
  | condBind c q v first => exact Cond.bind_tickRead
  | condMark c q v => exact Cond.mark_tickRead
  | condClash c v => exact Cond.clash_tickRead
  | condClashCounter c v r => exact Cond.clashCounter_tickRead
  | condUse c q v => exact Cond.use_tickRead
  | condClear c q v => exact Cond.clear_tickRead
  | condUnlock c q v => exact Cond.release_tickRead
  | condWake c q => exact Cond.wake_tickRead
  | condSpur c q v => exact Cond.spur_tickRead
  | relock c q => exact Mutex.lockByKind_tickRead fun _ => TickRead.pure _
  | condUnuse c q => exact Cond.unuse_tickRead
  | condLeave c => exact Cond.leave_tickRead hr
  | condInitRecord c => exact Cond.initRecord_tickRead hr
  | condCounter c => exact Cond.destroyCounter_tickRead hr
  | condBusy c => exact Cond.destroyBusy_tickRead
  | condBlocked c old => exact Cond.blocked_tickRead
  | guardCheck g => exact Guard.check_tickRead hr
  | guardClaim g => exact Guard.claim_tickRead hr

end TickRead

/-! ## Which keys a step changes -/

/-- **The instance's accesses keep `f` of the state** (`Fixes`): each access, decoding, name and
mutex kind. With `f` the queues of the state's shared memory, so that no access changes a queue,
which the protocols' queue operations alone replace: the hypothesis of the theorems on which keys a
step changes (`SyncStep.run_keeps`). -/
structure SyncOps.Keeps {β : Type} (A : SyncOps ε σ E μ P V) (f : σ → β) : Prop where
  /-- each access -/
  acc : ∀ a, Fixes f (A.acc a)
  /-- each integer decoding -/
  int : ∀ w v, Fixes f (A.int w v)
  /-- each compare-exchange result -/
  casRes : ∀ w v, Fixes f (A.casRes w v)
  /-- each object's name -/
  tag : ∀ q, Fixes f (A.tag q)
  /-- each mutex's kind; the default's holds as it is a return -/
  mutexKind : ∀ q, Fixes f (A.mutexKind q) := by intro _; exact Fixes.pure' _
  /-- whether each mutex checks no owner; the default's holds as the kind's does -/
  checksNoOwner : ∀ q, Fixes f (A.checksNoOwner q) := by
    intro _; first
      | exact Fixes.pure' _
      | exact Fixes.bind (mutexKind _) fun _ => Fixes.pure' _

omit [SyncErr ε] in
/-- Accesses that keep `f` keep every function of `f`. -/
theorem SyncOps.Keeps.comp {β γ : Type} {A : SyncOps ε σ E μ P V} {f : σ → β} (h : A.Keeps f)
    (g : β → γ) : A.Keeps (g ∘ f) where
  acc a := (h.acc a).comp g
  int w v := (h.int w v).comp g
  casRes w v := (h.casRes w v).comp g
  tag q := (h.tag q).comp g
  mutexKind q := (h.mutexKind q).comp g
  checksNoOwner q := (h.checksNoOwner q).comp g

/-- **The condition variable whose queue a step changes**: a condition wait's release, which
enters the queue (`Cond.release`), and its wake, which resumes from it (`Cond.wake`); `none` for
every other step, which changes no queue (`SyncStep.run_keeps`). -/
def SyncStep.queue? : SyncStep P → Option P
  | .condUnlock c _ _ | .condWake c _ => some c
  | _ => none

set_option hygiene false in
/-- Close a `Fixes` goal over a protocol's body, with the instance's accesses' fact `hA` and the
return's `hr`. -/
local macro "keep_go" : tactic => `(tactic| repeat' (first
  | exact Fixes.pure' _
  | exact Fixes.throw' _
  | exact hr _
  | exact hA.acc _
  | exact hA.int _ _
  | exact hA.casRes _ _
  | exact hA.tag _
  | exact hA.mutexKind _
  | exact hA.checksNoOwner _
  | exact ownerWord?_keeps _
  | exact Mutex.unlockCheck_keeps
  | exact hQ.get _
  | (refine Fixes.bind ?_ fun _ => ?_)
  | split
  | (dsimp only)))

section Keeps

variable {β : Type} {f : σ → β} {A : SyncOps ε σ E μ P V} {L : Layout P}
  {ret : BitVec 32 → SemM ε σ E (Next σ' μ C R)} {k : SyncStep P → C}

theorem ownerWord?_keeps (i : Nat) : Fixes f (ownerWord? (ε := ε) (E := E) i) := by
  unfold ownerWord?
  dsimp only
  split <;> first
    | exact Fixes.pure' _
    | exact (Fixes.throw' _).bind fun _ => Fixes.pure' _

theorem Mutex.unlockCheck_keeps {w old : BitVec 32} :
    Fixes f (Mutex.unlockCheck w old : SemM ε σ E Unit) := by
  unfold Mutex.unlockCheck
  split
  · exact Fixes.pure' _
  · exact Fixes.throw' _

theorem Mutex.unlock_keeps (hA : A.Keeps f) {i : Tid} {q : P} : Fixes f (Mutex.unlock A i q) := by
  unfold Mutex.unlock; keep_go

/-- Provisional: `Mutex.releaseWord` keeps what the instance's accesses keep (`Fixes`). -/
theorem Mutex.releaseWord_keeps (hA : A.Keeps f) {q : P} : Fixes f (Mutex.releaseWord A q) := by
  unfold Mutex.releaseWord
  refine Fixes.bind (hA.acc _) fun _ => Fixes.bind (hA.int _ _) fun _ => ?_
  split
  · exact Fixes.throw' _
  · exact Fixes.pure' _

theorem Mutex.lock_keeps (hA : A.Keeps f) {i : Tid} {q : P} {retry : C}
    (hr : ∀ v, Fixes f (ret v)) : Fixes f (Mutex.lock A i q ret retry) := by
  unfold Mutex.lock Mutex.lockThen Mutex.relock Mutex.blockOn; keep_go

/-- Provisional: `Mutex.lockByKind` keeps what the instance's accesses keep (`Fixes`). -/
theorem Mutex.lockByKind_keeps (hA : A.Keeps f) {i : Tid} {q : P} {retry taken : C}
    (hr : ∀ v, Fixes f (ret v)) : Fixes f (Mutex.lockByKind A i q ret retry taken) := by
  unfold Mutex.lockByKind Mutex.lock Mutex.lockThen Mutex.relock Mutex.blockOn; keep_go

variable [HasTicks σ] [DecidableEq K] {Q : QueueOps ε σ E μ P K} {mem : σ → μ} {k' : K}

/-- **A condition wait's release keeps the waiters of every key but its condition variable's.** -/
theorem Cond.release_keeps (hA : A.Keeps fun s => Q.stateAt (mem s)) (hQ : Q.KeepSpec mem)
    {i : Tid} {c q : P} {v : BitVec 32} (hk : k' ≠ Q.key c) :
    Fixes (fun s => (Q.stateAt (mem s)).waiters k')
      (Cond.release A Q i c q v k : SemM ε σ E (Next σ' μ C R)) := by
  refine FixesFrom.to_fixes fun w => ?_
  unfold Cond.release
  refine FixesFrom.bind (.of_fixes ((hA.comp (·.waiters k')).mutexKind q)) fun κ => ?_
  dsimp only
  split
  all_goals
    first
    | refine FixesFrom.bind (.of_fixes (Mutex.releaseWord_keeps (hA.comp (·.waiters k'))))
        fun _ => ?_
    | refine FixesFrom.bind (.of_fixes (Mutex.unlock_keeps (hA.comp (·.waiters k')))) fun _ => ?_
    refine FixesFrom.bind (.of_fixes (Fixes.choose' (f := fun s => (Q.stateAt (mem s)).waiters k')
      fun s => by rw [hQ.bump])) fun _ => ?_
    split
    · exact .of_fixes (Fixes.pure' _)
    · refine hQ.get_bind fun s hs => ?_
      refine FixesFrom.bind (hQ.set_of ?_) fun _ => .of_fixes (Fixes.pure' _)
      rw [QueueState.enq_waiters_of_ne _ _ _ hk, hs]

/-- **A signal keeps the waiters of every key but its condition variable's**, when its return
does. -/
theorem Cond.signal_keeps (hA : A.Keeps fun s => Q.stateAt (mem s)) (hQ : Q.KeepSpec mem)
    {name : String} {c : P} {n? : Option Nat} (hk : k' ≠ Q.key c)
    (hr : ∀ v, Fixes (fun s => (Q.stateAt (mem s)).waiters k') (ret v)) :
    Fixes (fun s => (Q.stateAt (mem s)).waiters k') (Cond.signal A Q name c n? ret) := by
  have hA : A.Keeps fun s => (Q.stateAt (mem s)).waiters k' := hA.comp fun qs => qs.waiters k'
  unfold Cond.signal
  repeat' (first
    | exact Fixes.bind (WaitQueue.notify_keeps hQ hk) fun _ => hr _
    | exact Fixes.pure' _
    | exact Fixes.throw' _
    | exact hA.acc _
    | exact hA.int _ _
    | (refine Fixes.bind ?_ fun _ => ?_)
    | split
    | (dsimp only))

/-- **A condition wait's wake keeps the waiters of every key but its condition variable's.** -/
theorem Cond.wake_keeps (hA : A.Keeps fun s => Q.stateAt (mem s)) (hQ : Q.KeepSpec mem)
    {i : Tid} {c q : P} (hk : k' ≠ Q.key c) :
    Fixes (fun s => (Q.stateAt (mem s)).waiters k')
      (Cond.wake A Q i c q k : SemM ε σ E (Next σ' μ C R)) := by
  unfold Cond.wake
  exact WaitQueue.resume_keeps hQ hk fun _ =>
    Mutex.lockByKind_keeps (hA.comp (·.waiters k')) fun _ => Fixes.pure' _

/-- **A blocking call's step keeps the waiters of every key but its condition variable's**
(`SyncStep.queue?`): a release or a wake changes the queue of its condition variable only, and
every other step changes no queue, when the instance's accesses keep the queues, its queue
operations do what `QueueOps.KeepSpec` says, and its return keeps the waiters. -/
theorem SyncStep.run_keeps (hA : A.Keeps fun s => Q.stateAt (mem s)) (hQ : Q.KeepSpec mem)
    {i : Tid} (s : SyncStep P) (hk : ∀ c, s.queue? = some c → k' ≠ Q.key c)
    (hr : ∀ v, Fixes (fun st => (Q.stateAt (mem st)).waiters k') (ret v)) :
    Fixes (fun st => (Q.stateAt (mem st)).waiters k') (SyncStep.run A Q L i k ret s) := by
  cases s with
  | condUnlock c q v => exact Cond.release_keeps hA hQ (hk c rfl)
  | condWake c q => exact Cond.wake_keeps hA hQ (hk c rfl)
  | lock q => exact Mutex.lockByKind_keeps (hA.comp (·.waiters k')) hr
  | relock c q => exact Mutex.lockByKind_keeps (hA.comp (·.waiters k')) fun _ => Fixes.pure' _
  | _ =>
    have hA : A.Keeps fun st => (Q.stateAt (mem st)).waiters k' := hA.comp fun qs => qs.waiters k'
    unfold SyncStep.run
    keep_go

end Keeps

end FVM.SyncObjects
