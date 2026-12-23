import FVM.Libraries.SyncObjects.Run
import FVM.Libraries.SyncObjects.Registry

/-!
# The protocols' unfold set (`sync_unfold`)

A language proves a property of its thread step, whose blocking calls run the library's protocols,
by unfolding those protocols down to the instance's operations and walking what is left: the
tactic `sync_unfold`, a `simp only` over the set, then its walk (`semwalk`, with the rules of its
property). The set holds
every protocol definition a step runs (`SyncStep.run`, the calls' first steps, the wait queue's
steps), so the language lists none of the library's definitions, and a definition the library adds
to a step joins the set here, not in each language's proof. The set is a tactic, not a simp
attribute: registering an attribute needs `Lean` itself, which a library does not import
(`scripts/layers.py`), and the tactic needs only `Init`.

* **Not in the set**: the recursive `WaitQueue.pick`, which `simp only` would unfold without end. It
  has one rule over every property closed under the monad's structure (`WaitQueue.pick_closed`): a
  language instantiates it at its property and registers the result for its walk. Neither are the
  values a step computes but does not run: a waiter's wake-up condition (`WaitQueue.wakeCond`) and
  the condition variables' queue parameters (`Cond.queueRules`).
* **Rewrite the step's own arguments first**: a language whose instance depends on the step (a
  queue keyed by the step, as `Q (keys s)`) rewrites those arguments before the protocols are
  unfolded, `unfold step; simp only [keys]; sync_unfold`, and not inside the set
  (`sync_unfold [keys]`). A protocol's `if` whose condition mentions the instance (the queue test
  of `Cond.blocked` and `Cond.clashCounter`, through `Q.key c`) keeps a `Decidable` instance built
  before the rewrite, and `split` then fails on it. `sync_unfold [l₁, …]` adds lemmas that do not
  rewrite the instance's arguments.
* **The instance's operations are the language's own**: its rules about them (its accesses `acc`,
  `int`, `casRes`, `tag`, its `mutexKind` and `note`, its queue operations `get`, `set`, `ghost`,
  `load`) state its property of its own instance, in its own namespace, never in `SyncObjects`.

The use, on a small instance, and on one whose queue is keyed by the step:
`FVM.Tests.SyncObjects.Unfold`.
-/

namespace FVM.SyncObjects

open FVM FVM.Concurrency

/-- **`sync_unfold`**: unfold the protocols a step of a blocking call runs, down to the instance's
operations, by a `simp only` over the set (the module's doc); `sync_unfold [l₁, …]` adds lemmas to
it. A lemma that rewrites the instance's own arguments (the step's queue keys) goes in a `simp only`
before, not here: `split` fails on a protocol's `if` whose condition it rewrites. -/
syntax (name := syncUnfold) "sync_unfold" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| sync_unfold) => `(tactic| sync_unfold [])
  | `(tactic| sync_unfold [$ls,*]) => `(tactic|
  simp only [FVM.SyncObjects.SyncStep.run, FVM.SyncObjects.ownerWord?, FVM.SyncObjects.noted,
    FVM.SyncObjects.Mutex.init, FVM.SyncObjects.Mutex.initFields, FVM.SyncObjects.Mutex.destroy,
    FVM.SyncObjects.Mutex.mark, FVM.SyncObjects.Mutex.markUnchecked,
    FVM.SyncObjects.Mutex.ownerClear,
    FVM.SyncObjects.Mutex.checkUsers, FVM.SyncObjects.Mutex.blockOn, FVM.SyncObjects.Mutex.relock,
    FVM.SyncObjects.Mutex.lockThen, FVM.SyncObjects.Mutex.lock, FVM.SyncObjects.Mutex.lockByKind,
    FVM.SyncObjects.Mutex.ownerCheck, FVM.SyncObjects.Mutex.ownerSet,
    FVM.SyncObjects.Mutex.holdersRead, FVM.SyncObjects.Mutex.holdersWrite,
    FVM.SyncObjects.Mutex.trylock, FVM.SyncObjects.Mutex.unlockCheck,
    FVM.SyncObjects.Mutex.releaseWord, FVM.SyncObjects.Mutex.unlockRelease,
    FVM.SyncObjects.Mutex.unlock, FVM.SyncObjects.Mutex.unlockStatus, FVM.SyncObjects.Cond.init,
    FVM.SyncObjects.Cond.initRecord, FVM.SyncObjects.Cond.destroy, FVM.SyncObjects.Cond.destroyCounter,
    FVM.SyncObjects.Cond.destroyBusy, FVM.SyncObjects.Cond.blocked, FVM.SyncObjects.Cond.signal,
    FVM.SyncObjects.Cond.wait, FVM.SyncObjects.Cond.waitStatus, FVM.SyncObjects.Cond.read,
    FVM.SyncObjects.Cond.bind, FVM.SyncObjects.Cond.mark, FVM.SyncObjects.Cond.clash,
    FVM.SyncObjects.Cond.clashCounter, FVM.SyncObjects.Cond.use, FVM.SyncObjects.Cond.clear,
    FVM.SyncObjects.Cond.release,
    FVM.SyncObjects.Cond.wake, FVM.SyncObjects.Cond.spur, FVM.SyncObjects.Cond.unuse, FVM.SyncObjects.Cond.leave,
    FVM.SyncObjects.Guard.check, FVM.SyncObjects.Guard.claim, FVM.SyncObjects.Guard.release,
    FVM.SyncObjects.Guard.abort, FVM.SyncObjects.WaitQueue.wait, FVM.SyncObjects.WaitQueue.resume,
    FVM.SyncObjects.WaitQueue.notify, FVM.SyncObjects.WaitQueue.order, FVM.SyncObjects.QueueOps.ghostIf, $ls,*])

namespace WaitQueue

variable {ε σ E : Type}

/-- **The waiters in an order the oracle chooses, for any closed property**: a property closed
under the monad's structure (`SemM.Closed`) that holds of an internal choice (`chooseInt`) holds of
`pick`, whatever the count asked and the waiters. `pick` is recursive, so it stays out of the
unfold set (`sync_unfold`): a language instantiates this rule at its property and registers the
result for its walk, in its own namespace. -/
theorem pick_closed [HasTicks σ] {Φ : (α : Type) → SemM ε σ E α → Prop} [SemM.Closed Φ]
    (hc : Φ Nat (chooseInt : SemM ε σ E Nat)) :
    ∀ (n : Nat) (l : List Tid), Φ (List Tid) (pick n l : SemM ε σ E (List Tid))
  | 0, _ => by rw [pick]; exact SemM.Closed.pure _
  | _ + 1, [] => by rw [pick]; exact SemM.Closed.pure _
  | n + 1, _ :: _ => by
    rw [pick]
    exact SemM.Closed.bind hc fun _ =>
      SemM.Closed.bind (pick_closed hc n _) fun _ => SemM.Closed.pure _

end WaitQueue

end FVM.SyncObjects
