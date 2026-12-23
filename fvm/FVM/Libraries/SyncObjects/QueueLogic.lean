import FVM.Libraries.SyncObjects.WaitQueue
import FVM.Core.Memory.VCGen

/-!
# The wait queue in the pool's program logic: the queues' transitions, step by step

In the pool logic (docs: pool logic, "The shared resource"), with the blocking reason
`Wait.cond`, over any memory model and lens, as the mutex's triples are
(`FVM/Libraries/SyncObjects/Logic.lean`). The queues live in the shared memory: in a
state `s` they are `Q.stateAt (L.get s)`, a fact on the state that the triples name by a variable
(`qs`) before and after each step. What the library asks of the instance is what its operations
do, each keeping a fact `G` on the state and the assertion `F` of the resources beside it:

* `QueueOps.Spec`: reading the queues returns them and changes nothing, replacing them makes them
  the new queues, a ghost update keeps them;
* `QueueOps.LoadSpec`: the wait's read of a word owned through a word assertion `pt`, at any
  permission, returns the word's value and keeps the queues.

The triples, each with the rest `F` of what the thread owns, and its form without `F`:

* `WaitQueue.triple_waitF`: from the queues `qs` and the word owned holding `v`, either `v` is not
  the expected value and the step goes on at `nx .notEqual`, the queues unchanged, or it is and the
  step blocks on the waiter's wake-up condition (`wakeCond`), the thread enqueued
  (`qs.enq (Q.key q) i timed`); `WaitQueue.triple_wait`.
* `WaitQueue.triple_resumeF`: dequeued by a notify, the thread goes on at `nx .woken`, the queues
  `qs.unwake i`; or, its wait allowed to end without one, at `nx .left`, the queues
  `qs.leave (Q.key q) i`; or it blocks again at `retry`, the queues unchanged;
  `WaitQueue.triple_resume`.
* `WaitQueue.triple_notifyF`: the notify, asked for `n?` waiters (every waiter when it is `none`),
  returns how many it woke, `m = min n len`, and the queues have taken a notify's transition
  (`QueueStep.notifyFifo` or `QueueStep.notifyAny`); `WaitQueue.triple_notify`. In any order this
  rests on `WaitQueue.triple_pick`: the waiters in the order the thread's oracle chooses are a
  permutation of them (`List.Perm`; `WaitQueue.triple_order`: the waiters themselves when the
  oldest go first). Reading the oracle advances a counter, so the lens must ignore the counters
  (`hT`, as `LTriple.decode` asks) and `G` survive the internal counter's advance (`hG`).
* `WaitQueue.wait_step`, `WaitQueue.resume_step`, `WaitQueue.leave_step`: the queues' transitions
  (`QueueStep`) that a client reads off the triples' postconditions, under the facts each asks: an
  idle thread, a dequeued one, a waiter allowed to leave.
-/

namespace FVM.SyncObjects

open FVM FVM.Memory FVM.Concurrency MProp
open FVM.Memory.WeakModels (C11Ord)

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {ε σ E P K σ' C R : Type}
  {L : Lens σ μ} {QE : SEAssn Blk Loc Cell Info ε σ E} {D : DivPost E}

/-- **What the queue operations do**, through the lens `L`, each keeping the fact `G` on the state
and any assertion `F` beside it: reading the queues `qs` returns them and changes nothing;
replacing them makes them `qs'`; a ghost update keeps them. -/
structure QueueOps.Spec (L : Lens σ μ) (Q : QueueOps ε σ E μ P K) (G : σ → Prop)
    (QE : SEAssn Blk Loc Cell Info ε σ E) (D : DivPost E) : Prop where
  /-- reading the queues -/
  get : ∀ (qs : QueueState K) (F : MProp Blk Loc Cell Info),
    LTriple L Q.get (fun _ s _ r => G s ∧ Q.stateAt (L.get s) = qs ∧ F r)
      (fun v _ s _ r => v = qs ∧ G s ∧ Q.stateAt (L.get s) = qs ∧ F r) QE D
  /-- replacing them -/
  set : ∀ (qs qs' : QueueState K) (F : MProp Blk Loc Cell Info),
    LTriple L (Q.set qs') (fun _ s _ r => G s ∧ Q.stateAt (L.get s) = qs ∧ F r)
      (fun _ _ s _ r => G s ∧ Q.stateAt (L.get s) = qs' ∧ F r) QE D
  /-- a ghost update of a key -/
  ghost : ∀ (k : K) (qs : QueueState K) (F : MProp Blk Loc Cell Info),
    LTriple L (Q.ghost k) (fun _ s _ r => G s ∧ Q.stateAt (L.get s) = qs ∧ F r)
      (fun _ _ s _ r => G s ∧ Q.stateAt (L.get s) = qs ∧ F r) QE D

/-- **What the wait's read does** to the `w`-bit word at `q`, read at `o` expecting `x`, owned
through `pt` at any permission `p` and holding `v`: it returns `v`, and keeps the queues, the fact
`G` and the assertion `F` beside the word. -/
def QueueOps.LoadSpec (L : Lens σ μ) (Q : QueueOps ε σ E μ P K) (w : Nat) (q : P) (o : C11Ord)
    (x : BitVec w) (pt : Perm → BitVec w → MProp Blk Loc Cell Info) (G : σ → Prop)
    (QE : SEAssn Blk Loc Cell Info ε σ E) (D : DivPost E) : Prop :=
  ∀ (p : Perm) (v : BitVec w) (qs : QueueState K) (F : MProp Blk Loc Cell Info),
    LTriple L (Q.load w q o x)
      (fun _ s _ r => G s ∧ Q.stateAt (L.get s) = qs ∧ (pt p v ∗ F) r)
      (fun v' _ s _ r => v' = v ∧ G s ∧ Q.stateAt (L.get s) = qs ∧ (pt p v ∗ F) r) QE D

namespace WaitQueue

/-! ## The waiters in an order the oracle chooses -/

/-- Taking the `j`-th element out to the front permutes a list. -/
theorem perm_getElem_cons {α : Type} (l : List α) (j : Nat) (hj : j < l.length) :
    (l[j] :: (l.take j ++ l.drop (j + 1))).Perm l := by
  refine List.perm_middle.symm.trans ?_
  rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]

/-- **The waiters in an order the thread's oracle chooses are a permutation of them**
(`List.Perm`), from an assertion `Pa` that survives the advance of the internal counter, through a
lens that ignores the counters. -/
theorem triple_pick [HasTicks σ] {Pa : SAssn Blk Loc Cell Info σ E}
    (hT : ∀ s t, L.get (HasTicks.setTicks s t) = L.get s)
    (hP : ∀ o s hi r, Pa o s hi r → Pa o (HasTicks.bump s .int) hi r) :
    ∀ (n : Nat) (l : List Tid), LTriple L (pick n l : SemM ε σ E (List Tid)) Pa
      (fun l' o s hi r => l'.Perm l ∧ Pa o s hi r) QE D
  | 0, _ => by
    rw [pick]
    exact LTriple.ret fun _ _ _ _ h => ⟨List.Perm.refl _, h⟩
  | _ + 1, [] => by
    rw [pick]
    exact LTriple.ret fun _ _ _ _ h => ⟨List.Perm.refl _, h⟩
  | n + 1, t :: ts => by
    rw [pick]
    refine LTriple.bind ((LTriple.decode (Q := fun _ => Pa) hT .int id).pre hP) fun _ => ?_
    refine LTriple.bind (triple_pick hT hP n _) fun rest =>
      LTriple.ret fun _ _ _ _ ⟨hp, h⟩ => ⟨(hp.cons _).trans (perm_getElem_cons _ _ _), h⟩

/-- **The order in which a notify takes the waiters `ws`**: a permutation of them, and the waiters
themselves when the oldest go first. -/
theorem triple_order [HasTicks σ] {Pa : SAssn Blk Loc Cell Info σ E}
    (hT : ∀ s t, L.get (HasTicks.setTicks s t) = L.get s)
    (hP : ∀ o s hi r, Pa o s hi r → Pa o (HasTicks.bump s .int) hi r) (pr : QueueParams)
    (n : Nat) (ws : List Tid) :
    LTriple L (order pr n ws : SemM ε σ E (List Tid)) Pa
      (fun l' o s hi r => (l'.Perm ws ∧ (pr.fifo = true → l' = ws)) ∧ Pa o s hi r) QE D := by
  unfold order
  split
  · exact LTriple.ret fun _ _ _ _ h => ⟨⟨List.Perm.refl _, fun _ => rfl⟩, h⟩
  · rename_i hf
    exact (triple_pick hT hP n ws).post fun _ _ _ _ _ ⟨hp, h⟩ =>
      ⟨⟨hp, fun h' => absurd h' hf⟩, h⟩

/-! ## The triples -/

section Triples

variable [DecidableEq K] {Q : QueueOps ε σ E μ P K} {G : σ → Prop} {pr : QueueParams}

omit [DecidableEq K] in
/-- **A queue event's ghost update**, when the parameters ask for one, keeps the queues. -/
theorem triple_ghostIf (hQ : QueueOps.Spec L Q G QE D) (k : K) (qs : QueueState K)
    (F : MProp Blk Loc Cell Info) :
    LTriple L (Q.ghostIf pr k) (fun _ s _ r => G s ∧ Q.stateAt (L.get s) = qs ∧ F r)
      (fun _ _ s _ r => G s ∧ Q.stateAt (L.get s) = qs ∧ F r) QE D := by
  unfold QueueOps.ghostIf
  split
  · exact hQ.ghost k qs F
  · exact LTriple.ret fun _ _ _ _ h => h

/-- **A wait's first step**, by thread `i` on the word at `q` expecting `x`, from the queues `qs`
and the word owned at `p` holding `v`, beside the rest `F` of what the thread owns: another value,
the step goes on at `nx .notEqual`, the queues unchanged; the expected value, the step blocks on the
waiter's wake-up condition, to resume at `resume`, the thread enqueued at the word's key. -/
@[lspec]
theorem triple_waitF (hQ : QueueOps.Spec L Q G QE D) {w : Nat} {q : P} {o : C11Ord}
    {x : BitVec w} {pt : Perm → BitVec w → MProp Blk Loc Cell Info}
    (hL : QueueOps.LoadSpec L Q w q o x pt G QE D) (i : Tid) (timed : Bool) (resume : C)
    (nx : WaitEnd → C) (p : Perm) (v : BitVec w) (qs : QueueState K)
    (F : MProp Blk Loc Cell Info) :
    LTriple L (wait Q pr i w q o x timed resume fun e => pure (.cont (nx e)) :
        SemM ε σ E (Next σ' μ C R))
      (fun _ s _ r => G s ∧ Q.stateAt (L.get s) = qs ∧ (pt p v ∗ F) r)
      (fun n _ s _ r => G s ∧ (pt p v ∗ F) r ∧
        ((v ≠ x ∧ n = .cont (nx .notEqual) ∧ Q.stateAt (L.get s) = qs) ∨
          (v = x ∧ n = .block (.cond (wakeCond Q pr i timed) resume) ∧
            Q.stateAt (L.get s) = qs.enq (Q.key q) i timed))) QE D := by
  unfold wait
  refine LTriple.bind (hL p v qs F) fun v' => LTriple.pure_pre fun hv => ?_
  subst hv
  by_cases hx : v' = x
  · subst hx
    rw [ite_eq_right (by simp)]
    refine LTriple.bind (hQ.get qs _) fun s' => LTriple.pure_pre fun hs => ?_
    subst hs
    refine LTriple.bind (hQ.set s' _ _) fun _ => ?_
    exact LTriple.ret fun _ _ _ _ ⟨hg, hq, hr⟩ => ⟨hg, hr, .inr ⟨rfl, rfl, hq⟩⟩
  · have hb : (v' != x) = true := bne_iff_ne.mpr hx
    rw [ite_eq_left hb]
    exact LTriple.ret fun _ _ _ _ ⟨hg, hq, hr⟩ => ⟨hg, hr, .inl ⟨hx, rfl, hq⟩⟩

/-- **A wait's second step**, once the pool has resumed thread `i`, from the queues `qs`, beside
what the thread owns (`F`): dequeued by a notify, it goes on at `nx .woken`, no longer dequeued;
otherwise, when its wait may end without a notify, it leaves the queue and goes on at `nx .left`;
neither, it blocks again, to resume at `retry`, the queues unchanged. -/
@[lspec]
theorem triple_resumeF (hQ : QueueOps.Spec L Q G QE D) (i : Tid) (q : P) (timed : Bool)
    (retry : C) (nx : WaitEnd → C) (qs : QueueState K) (F : MProp Blk Loc Cell Info) :
    LTriple L (resume Q pr i q timed retry fun e => pure (.cont (nx e)) :
        SemM ε σ E (Next σ' μ C R))
      (fun _ s _ r => G s ∧ Q.stateAt (L.get s) = qs ∧ F r)
      (fun n _ s _ r => G s ∧ F r ∧
        ((i ∈ qs.woken ∧ n = .cont (nx .woken) ∧ Q.stateAt (L.get s) = qs.unwake i) ∨
          (i ∉ qs.woken ∧ (timed || pr.spurious) = true ∧ n = .cont (nx .left) ∧
            Q.stateAt (L.get s) = qs.leave (Q.key q) i) ∨
          (i ∉ qs.woken ∧ (timed || pr.spurious) = false ∧
            n = .block (.cond (wakeCond Q pr i timed) retry) ∧ Q.stateAt (L.get s) = qs)))
      QE D := by
  unfold resume
  refine LTriple.bind (hQ.get qs F) fun s' => LTriple.pure_pre fun hs => ?_
  subst hs
  split
  · rename_i hw
    refine LTriple.bind (triple_ghostIf hQ _ s' F) fun _ => ?_
    refine LTriple.bind (hQ.set s' _ F) fun _ => ?_
    exact LTriple.ret fun _ _ _ _ ⟨hg, hq, hr⟩ => ⟨hg, hr, .inl ⟨hw, rfl, hq⟩⟩
  · rename_i hw
    split
    · rename_i ht
      refine LTriple.bind (triple_ghostIf hQ _ s' F) fun _ => ?_
      refine LTriple.bind (hQ.set s' _ F) fun _ => ?_
      exact LTriple.ret fun _ _ _ _ ⟨hg, hq, hr⟩ =>
        ⟨hg, hr, .inr (.inl ⟨hw, ht, rfl, hq⟩)⟩
    · rename_i ht
      exact LTriple.ret fun _ _ _ _ ⟨hg, hq, hr⟩ =>
        ⟨hg, hr, .inr (.inr ⟨hw, Bool.eq_false_iff.mpr ht, rfl, hq⟩)⟩

/-- **A notify** at the word at `q`, asking for `n?` waiters, from the queues `qs`, beside what the
thread owns (`F`): it returns `m = min n len`, `n` the count asked for (every waiter with none),
and the queues have taken the notify's transition from `qs`. In any order the thread's oracle
chooses, so the lens ignores the counters (`hT`) and `G` survives the internal counter's advance
(`hG`). -/
@[lspec]
theorem triple_notifyF [HasTicks σ] (hQ : QueueOps.Spec L Q G QE D)
    (hT : ∀ s t, L.get (HasTicks.setTicks s t) = L.get s)
    (hG : ∀ s, G s → G (HasTicks.bump s .int)) (q : P) (n? : Option Nat) (qs : QueueState K)
    (F : MProp Blk Loc Cell Info) :
    LTriple L (notify Q pr q n?) (fun _ s _ r => G s ∧ Q.stateAt (L.get s) = qs ∧ F r)
      (fun m _ s _ r => G s ∧ F r ∧
        m = min (n?.getD (qs.waiters (Q.key q)).length) (qs.waiters (Q.key q)).length ∧
        QueueStep pr qs (.notify (Q.key q) (n?.getD (qs.waiters (Q.key q)).length) m)
          (Q.stateAt (L.get s))) QE D := by
  unfold notify
  refine LTriple.bind (triple_ghostIf hQ _ qs F) fun _ => ?_
  refine LTriple.bind (hQ.get qs F) fun s' => LTriple.pure_pre fun hs => ?_
  subst hs
  dsimp only
  refine LTriple.bind (triple_order (Pa := fun _ s _ r => G s ∧ Q.stateAt (L.get s) = s' ∧ F r)
    hT (fun _ s _ _ ⟨hg, hq, hr⟩ => ⟨hG s hg, by rw [HasTicks.bump, hT]; exact hq, hr⟩)
    pr _ _) fun l' => LTriple.pure_pre fun ⟨hperm, hfifo⟩ => ?_
  refine LTriple.bind (hQ.set s' _ F) fun _ => ?_
  refine LTriple.ret fun _ _ _ _ ⟨hg, hq, hr⟩ => ⟨hg, hr, rfl, ?_⟩
  rw [hq]
  cases hf : pr.fifo
  · have h := QueueStep.notifyAny s' (Q.key q) (n?.getD (s'.waiters (Q.key q)).length) l' hf hperm
    rwa [hperm.length_eq] at h
  · rw [hfifo hf]
    exact QueueStep.notifyFifo s' _ _ hf

/-- `triple_waitF` with nothing beside the word. -/
theorem triple_wait (hQ : QueueOps.Spec L Q G QE D) {w : Nat} {q : P} {o : C11Ord}
    {x : BitVec w} {pt : Perm → BitVec w → MProp Blk Loc Cell Info}
    (hL : QueueOps.LoadSpec L Q w q o x pt G QE D) (i : Tid) (timed : Bool) (resume : C)
    (nx : WaitEnd → C) (p : Perm) (v : BitVec w) (qs : QueueState K) :
    LTriple L (wait Q pr i w q o x timed resume fun e => pure (.cont (nx e)) :
        SemM ε σ E (Next σ' μ C R))
      (fun _ s _ r => G s ∧ Q.stateAt (L.get s) = qs ∧ pt p v r)
      (fun n _ s _ r => G s ∧ pt p v r ∧
        ((v ≠ x ∧ n = .cont (nx .notEqual) ∧ Q.stateAt (L.get s) = qs) ∨
          (v = x ∧ n = .block (.cond (wakeCond Q pr i timed) resume) ∧
            Q.stateAt (L.get s) = qs.enq (Q.key q) i timed))) QE D :=
  (triple_waitF hQ hL i timed resume nx p v qs emp).conseq
    (fun _ _ _ _ ⟨hg, hq, hr⟩ => ⟨hg, hq, by rw [sep_emp]; exact hr⟩)
    (fun _ _ _ _ _ ⟨hg, hr, h⟩ => ⟨hg, by rw [sep_emp] at hr; exact hr, h⟩)
    fun _ _ _ _ h => h

/-- `triple_resumeF` with nothing owned. -/
theorem triple_resume (hQ : QueueOps.Spec L Q G QE D) (i : Tid) (q : P) (timed : Bool)
    (retry : C) (nx : WaitEnd → C) (qs : QueueState K) :
    LTriple L (resume Q pr i q timed retry fun e => pure (.cont (nx e)) :
        SemM ε σ E (Next σ' μ C R))
      (fun _ s _ r => G s ∧ Q.stateAt (L.get s) = qs ∧ emp r)
      (fun n _ s _ r => G s ∧ emp r ∧
        ((i ∈ qs.woken ∧ n = .cont (nx .woken) ∧ Q.stateAt (L.get s) = qs.unwake i) ∨
          (i ∉ qs.woken ∧ (timed || pr.spurious) = true ∧ n = .cont (nx .left) ∧
            Q.stateAt (L.get s) = qs.leave (Q.key q) i) ∨
          (i ∉ qs.woken ∧ (timed || pr.spurious) = false ∧
            n = .block (.cond (wakeCond Q pr i timed) retry) ∧ Q.stateAt (L.get s) = qs)))
      QE D :=
  triple_resumeF hQ i q timed retry nx qs emp

/-- `triple_notifyF` with nothing owned. -/
theorem triple_notify [HasTicks σ] (hQ : QueueOps.Spec L Q G QE D)
    (hT : ∀ s t, L.get (HasTicks.setTicks s t) = L.get s)
    (hG : ∀ s, G s → G (HasTicks.bump s .int)) (q : P) (n? : Option Nat) (qs : QueueState K) :
    LTriple L (notify Q pr q n?) (fun _ s _ r => G s ∧ Q.stateAt (L.get s) = qs ∧ emp r)
      (fun m _ s _ r => G s ∧ emp r ∧
        m = min (n?.getD (qs.waiters (Q.key q)).length) (qs.waiters (Q.key q)).length ∧
        QueueStep pr qs (.notify (Q.key q) (n?.getD (qs.waiters (Q.key q)).length) m)
          (Q.stateAt (L.get s))) QE D :=
  triple_notifyF hQ hT hG q n? qs emp

/-! ## The transitions a client reads off the triples -/

/-- **An enqueueing wait's transition**: an idle thread `i` (`QueueState.Idle`) enters the queue
at `k`, as `triple_waitF`'s second case leaves the queues. -/
theorem wait_step {qs : QueueState K} {k : K} {i : Tid} {timed : Bool} (h : qs.Idle i) :
    QueueStep pr qs (.wait k i timed) (qs.enq k i timed) :=
  .wait qs k i timed h

/-- **A woken thread's resumption**: a thread a notify dequeued leaves the dequeued threads, as
`triple_resumeF`'s first case leaves the queues. -/
theorem resume_step {qs : QueueState K} {i : Tid} (h : i ∈ qs.woken) :
    QueueStep pr qs (.resume i) (qs.unwake i) :=
  .resume qs i h

/-- **A leave**: a waiter at `k` whose wait may end without a notify (spurious wake-ups allowed,
or its wait timed) leaves the queue, as `triple_resumeF`'s second case leaves the queues. -/
theorem leave_step {qs : QueueState K} {k : K} {i : Tid} (hw : i ∈ qs.waiters k)
    (h : pr.spurious = true ∨ i ∈ qs.timed) : QueueStep pr qs (.leave k i) (qs.leave k i) :=
  .leave qs k i hw h

end Triples

end WaitQueue

end FVM.SyncObjects
