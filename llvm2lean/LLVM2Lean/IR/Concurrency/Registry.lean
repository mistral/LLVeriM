import LLVM2Lean.IR.Sem.State
import LLVM2Lean.IR.Concurrency.AccMode
import FVM.Libraries.Memory.Races.Hb
import FVM.Libraries.SyncObjects.Registry
import FVM.Core.Choice.Partial
import FVM.Libraries.Concurrency.Pool.Reach

/-!
# The registry of live rooted activations, across threads

(docs: threads and GPU launches, "Activations across threads")

Without the registry (`tprog`), an activation's limits are judged on its own thread's accesses
only (`accessCheck`, `checkFree` read `St.acts`, which is per thread). Four of them also bind the
other threads:

* `noalias` (LangRef `noalias`, `LangRef c46feed:1523-1527`: the restriction "also applies to
  accesses from other threads, unless they happen-before function entry, or function exit
  happens-before them");
* parameter `nofree` (`LangRef c46feed:1579-1590`): a free, on any thread, through a pointer based
  on the argument, that happens before the return;
* `nofreeobj` (`LangRef c46feed:1594-1606`): a free of the object, through any pointer, on any
  thread, unless it happens-before entry or exit happens-before it;
* the function's `nofree` (`LangRef c46feed:2435-2441`): a free of memory older than the call that
  happens before the exit and not before the entry, "freeing through synchronization".

And the `captures` test of an access through a root (`rootsForbid`, `Root.envKeeps`) asks whether
the root's activation is live among the thread's own: another thread's live activation counts as
ended, so its `captures(none)` root makes an access during the call UB where the source has none.

The other limits (`readonly`, `writeonly`, `readnone`, `memory(...)`, `initializes`, `nosync`)
are on the function's own accesses and stay per thread.

This module holds the registry and its operations as pure functions over `Act`, `Root` and
`ParamShadow`: the thread steps of the instance consult it through the heap's hooks (`WithReg`,
`IR/Concurrency/WithReg.lean`) and publish, take back and drop their entries around each step
(`tstepR`, `IR/Concurrency/ThreadReg.lean`), so that a run of one thread, whose registry holds its own
activations only, judges every access and free as without it (`Reg.foreignAccess_own`,
`Reg.foreignFree_own`, `Reg.live_own`). The registry also holds the pointers the environment may
hold (`Reg.held`), one set for every thread.

**An activation is bounded in happens-before, as LangRef bounds it.** The registry's entries are
the activations live in the run's order, from the step that enters one (`initFn`) to the step that
pops it; an access or free of another thread scheduled in between neither happens before the entry
nor after the exit, so it is judged at once (`Reg.foreignAccess`, `Reg.foreignFree`); the poison
a callee's exit writes (`initializes`, `dead_on_*`) is not, and only the entries made after it
judge it (`CReq.hbOps`), a known gap. From the
run's first spawn the registry also keeps vector clocks (`Reg.hb`, the last section): an access or
free scheduled before the entry and unordered with it is judged when the entry is published
(`RegEntry.enter`), one scheduled after the exit and unordered with it against the ended
activation (`Reg.gone`), and a `nofree` free when the exit is (`RegEntry.exitWhy`), UB if it happens
before the exit. Where a verdict turns on what the clocks do not see (an environment step's
synchronisation) or on a reading LangRef leaves open (whether memory "existed before the call" in
happens-before or in the run's order), the registry answers `unsupported` (`RegErr`), never a
defined result that may be UB, nor UB that may not be there: against an ended activation too, an
access or free that an environment step may order after the exit is `unsupported`, raised at the
end of the step (`Reg.goneAccess`, `Reg.goneFreeWhy`, `Reg.doubts`, `Reg.settle`). -/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

variable {T : Type}

/-! ## Happens-before: vector clocks

The registry's clocks are FVM's (`VClock`, `HbThr`, `FVM/Libraries/Memory/Races/Hb.lean`), at
its thread type `T`: an event of thread `t` is stamped with `t`'s own count at the event
(`VClock.get`); it happens before a point of another thread whose clock is `v` exactly when `v` has
seen the stamp (`VClock.sees`). The logging heap's race judgement (`scRaces`) and the race rule's
(`ruleAccs`) run the same pass after the run (`hbAccs`); the registry runs its transitions as the
run goes (`Reg.hb`). -/

open FVM.Memory.Races (VClock HbThr)
open FVM.Concurrency (ModeClass)

/-- **What the registry finds against a step**: a rule broken (`ub`), or a verdict it cannot
give (`unsupported`): an edge the clocks do not see could change it (`Reg.envSyncs`), or it rests
on a reading LangRef leaves open (`HbPend.exact`). The message says which rule. -/
inductive RegErr where
  /-- a rule broken: undefined behaviour -/
  | ub (why : String)
  /-- a verdict the registry cannot give -/
  | unsupported (why : String)
  deriving DecidableEq, Repr

/-- The verdict of several findings: the first UB, else the first `unsupported`. -/
def RegErr.pick (es : List RegErr) : Option RegErr :=
  (es.find? (· matches .ub _)).or es.head?

/-- **A free judged when an activation ends** (`RegEntry.pend`): another thread's free that a
`nofree` limit forbids if it happens before the activation's exit (LangRef parameter `nofree`,
`LangRef c46feed:1579-1590`; function `nofree`, `:2435-2441`), which only the exit can tell: its
thread, stamp, the count of environment steps that may synchronise taken before it (`Reg.envSyncs`),
the rule's message, and whether the rule is broken whenever the free happens before the exit
(`exact`, `Act.pendWhy`). -/
structure HbPend (T : Type) where
  /-- The freeing thread. -/
  thread : T
  /-- Its stamp at the free. -/
  stamp : Nat
  /-- `Reg.envSyncs` at the free. -/
  env : Nat
  /-- The rule broken if the free happens before the exit. -/
  why : String
  /-- Whether the free breaks the rule whenever it happens before the exit: a parameter `nofree`'s
  free through a pointer based on it. Not for the function's `nofree`, to which LangRef gives no
  consequence (`LangRef c46feed:2435-2450`): the verdict is `unsupported` then, as for the running
  thread's own free (`StG.fnNofreeOnly`). -/
  exact : Bool := true
  deriving DecidableEq, Repr

/-- One entry of the registry: an activation that made roots (`Act.id ≠ 0`) and the thread that
runs it. The thread's own copy (`St.acts`) is the one its steps update; the registry's is what the
other threads see, and the only one their accesses update (the `noalias` bits,
`Reg.foreignAccess`), which the owner takes back (`Reg.pull`). Under the clocks (`Reg.hb`) it also
holds its thread's stamps at its entry and, once it has ended (`Reg.gone`), at its exit, and the
other threads' frees its exit judges (`pend`). -/
structure RegEntry (T : Type) where
  /-- The thread that runs the activation. -/
  thread : T
  /-- The activation, as its thread last published it, with the other threads' `noalias` bits. -/
  act : Act
  /-- Its thread's stamp at the entry (`0` before the clocks start: before every other thread). -/
  entered : Nat := 0
  /-- Its thread's stamp at the exit, once it has ended. -/
  exited : Nat := 0
  /-- `Reg.envSyncs` at the exit, once it has ended (`Reg.gone`): an environment step that may
  synchronise after it may order a later access or free after the exit (`Reg.goneAccess`,
  `Reg.goneFreeWhy`). -/
  exitEnv : Nat := 0
  /-- The other threads' frees judged at the exit (`RegEntry.exitWhy`). -/
  pend : List (HbPend T) := []
  /-- For an activation without roots (`Act.id = 0`, `Reg.nofrees`): its slot in its thread's stack,
  from the bottom, which with its mark names it. -/
  slot : Nat := 0
  deriving DecidableEq, Repr

/-- **Another thread's access kept for the activations entered later** (`Reg.hist`): its thread,
stamp, the bytes `[off, off + len)` of block `blk`, whether it wrote, and `Reg.envSyncs` at it. -/
structure HbAcc (T : Type) where
  /-- The accessing thread. -/
  thread : T
  /-- Its stamp at the access. -/
  stamp : Nat
  /-- The block. -/
  blk : BlockId
  /-- The first byte. -/
  off : Nat
  /-- The number of bytes. -/
  len : Nat
  /-- A write. -/
  write : Bool
  /-- `Reg.envSyncs` at the access. -/
  env : Nat := 0
  deriving DecidableEq, Repr

/-- **A free kept for the activations entered later** (`Reg.frees`): its thread, stamp, block, and
`Reg.envSyncs` at it. -/
structure HbFree (T : Type) where
  /-- The freeing thread. -/
  thread : T
  /-- Its stamp at the free. -/
  stamp : Nat
  /-- The block freed. -/
  blk : BlockId
  /-- `Reg.envSyncs` at the free. -/
  env : Nat
  deriving DecidableEq, Repr

/-- **The last write to a run of a global's bytes** (`Reg.locLast`, section "Globals an
activation wrote first"): the bytes `[off, off + len)` of block `blk`, the writing thread, and the
defined functions active on it at the write (`St.active`), in each of whose activations the write
lay. -/
structure LocWrite (T : Type) where
  /-- The global's block. -/
  blk : BlockId
  /-- The first byte. -/
  off : Nat
  /-- The number of bytes. -/
  len : Nat
  /-- The writing thread. -/
  thread : T
  /-- Its active functions at the write, innermost first. -/
  fns : List FnId
  deriving DecidableEq, Repr

/-- **The registry of live rooted activations** (docs: threads and GPU launches, "Activations across
threads"): every activation of every thread that made roots, keyed by its id, which no two
activations share across threads (`threadActBase`). It lives in the state the threads share; each
thread publishes its own entries (`Reg.publish`) and drops them when it ends (`Reg.dropThread`). -/
structure Reg (T : Type) where
  /-- The entries, a thread's own first after it publishes. -/
  entries : List (RegEntry T) := []
  /-- **The pointers the environment may hold** (`St.envHeld`), one copy for every thread: the
  environment is the process's, so what one thread's external call handed it, another thread's
  external call may use. A thread's step reads it as its `envHeld` and writes it back
  (`StG.regEnter`, `StG.regLeave`, `IR/Concurrency/ThreadReg.lean`). -/
  held : List (BlockId × List Root) := []
  /-- **The pointers the environment may have kept in its own memory** (`St.envKept`), one copy for
  every thread, as `held`: a pointer one thread's external call kept, another thread's external call
  may use. -/
  kept : List (BlockId × List Root) := []
  /-- **The last write to each byte of a global's block**, latest first (`LocWrite`,
  `Reg.noteLocWrite`): what the armed foreign read reads (`Reg.armedForeign`, section "Globals an
  activation wrote first"). Kept in a module that spawns from the run's start
  (`WithReg.ownFrames`), not only under the clocks. -/
  locLast : List (LocWrite T) := []
  /-- **The clocks run** (`VClock`): from the run's first spawn (`StG.regLeave`), before which the
  one thread's program order is all of happens-before. Off, every field below is empty. -/
  hb : Bool := false
  /-- Accesses are kept for the activations entered later (`hist`): only when the `noalias`
  shadows are exact (`SemCfg.noaliasExact`), the only limit another thread's earlier access can
  break. -/
  trackAcc : Bool := false
  /-- Each running or blocked thread's clock, as of its last step. -/
  clocks : List (T × VClock T) := []
  /-- The clocks of the threads spawned and not yet stepped (their parent's at the spawn). -/
  kids : List (VClock T) := []
  /-- The clocks of the threads that ended, at their end: what a join of them sees. -/
  ended : List (T × VClock T) := []
  /-- **The last atomic write at each location** (block, offset, size), with the clock an atomic
  read of it synchronises with (`Reg.noteWrite`): its thread's at a release write, at a release
  fence before it, and the write it continues for a read-modify-write (a release sequence). -/
  syncW : List (BlockId × Nat × Nat × VClock T) := []
  /-- The accesses not seen yet by every thread (`trackAcc`), latest first. -/
  hist : List (HbAcc T) := []
  /-- The frees not seen yet by every thread, latest first. -/
  frees : List (HbFree T) := []
  /-- **The ended activations whose exit not every thread has seen** and that limit the other
  threads after it: a `noalias` or `nofreeobj` parameter binds an access or free unordered with the
  exit (`LangRef c46feed:1523-1527`, `:1594-1606`); and, while an access through a `captures` root
  of such a call is `unsupported` (`Reg.goneCapturesAfter` off), every other rooted call
  (`Act.keptGone`). -/
  gone : List (RegEntry T) := []
  /-- **The live `nofree` activations without roots** (`Act.id = 0`, so not in `entries`), under
  the clocks: their exit judges the frees of other threads (LangRef function `nofree`,
  `LangRef c46feed:2435-2441`, `Reg.noteFree`). -/
  nofrees : List (RegEntry T) := []
  /-- The environment steps that may synchronise (`FnAttrs.maySync`) taken so far: synchronisation
  the clocks do not see, which makes a verdict on an access or free unordered by the clocks and
  followed by one `unsupported` (`RegEntry.enter`, `RegEntry.exitWhy`). -/
  envSyncs : Nat := 0
  /-- The heap's block count when the clocks started (`StG.regLeave`): a block below it was made
  before the run's first spawn. Unused since a function `nofree`'s verdict is never exact
  (`Act.pendWhy`); kept until `RegEntry.enter`'s parameter goes. -/
  hbBlocks : Nat := 0
  /-- **The synchronisation objects initialised** (`SyncObjects/Registry.lean`), by block and
  offset, for every thread: what decides an initialisation of a live mutex or condition variable,
  and a use of one never initialised or of a copy (`HeapReg.syncNote`, `WithReg`). A block's
  objects go when its storage starts or ends a lifetime (`lifetime.start`, `lifetime.end`); block
  ids are never reused otherwise. -/
  objs : List (FVM.SyncObjects.Obj (BlockId × Nat)) := []
  /-- **The verdicts the registry cannot give, found during a thread's step**, with the thread: an
  access or free against an ended activation that an environment step that may synchronise may
  order after its exit (`Reg.goneAccess`, `Reg.goneFreeWhy`). Raised as `unsupported` at the end of
  that thread's step, after every UB of the step (`Reg.settle`), and dropped by any thread's
  settlement (a step that failed raised its own verdict first). -/
  doubts : List (T × String) := []
  /-- **The blocks of the kept globals** (`Module.locKept`, `CReq.allocGlobal`'s `kept`,
  `WithReg.noteKept`), which GlobalOpt never localizes: their accesses are not noted
  (`WithReg.noteLoc`, section "Globals an activation wrote first"). Kept from the run's start, as
  `locLast`. -/
  locKept : List BlockId := []
  deriving DecidableEq, Repr

namespace Reg

instance : EmptyCollection (Reg T) := ⟨{ entries := [] }⟩

instance : Inhabited (Reg T) := ⟨∅⟩

/-- The registry of a run without a second thread: no entry. -/
@[simp] theorem entries_empty : (∅ : Reg T).entries = [] := rfl

/-- The registry of a run without a second thread: the environment holds nothing yet. -/
@[simp] theorem held_empty : (∅ : Reg T).held = [] := rfl

/-- The registry of a run without a second thread: the environment has kept nothing yet. -/
@[simp] theorem kept_empty : (∅ : Reg T).kept = [] := rfl

end Reg

/-! ## Another thread's access against a `noalias` parameter -/

/-- An access of thread other than the activation's to the bytes `[x, x + n)` of block `blk` (a
write when `write`), through a pointer possibly based on the parameter (`r`) and possibly not
(`o`), against the parameter's shadow `pr`: only the `noalias` part (LangRef `noalias`,
`LangRef c46feed:1523-1527`), which another thread's access updates as the activation's own does
(`naAccess`). `readonly`, `readnone`, `writeonly` and `initializes` are on the function's accesses
and are left alone. The new shadow, or the violated rule. -/
def ParamShadow.foreignAccess (pr : ParamShadow) (r o : Bool) (blk x n : Nat) (write : Bool) :
    Except String ParamShadow :=
  if pr.noalias && blk == pr.blk then
    match naAccess r o write x n pr.na with
    | some na => .ok { pr with na }
    | none => .error "noalias: a byte modified and accessed both through the parameter and not, \
        one of them by another thread during the call"
  else .ok pr

/-- `ParamShadow.foreignAccess` for an access through a pointer carrying one of the root sets
`cands`, `pr` being a parameter of activation `aid`: possibly based on the parameter if some set has
its root, possibly not if some set lacks it (as in `ParamShadow.accessAll`). -/
def ParamShadow.foreignAccessVia (aid : Nat) (blk : BlockId) (cands : List (List Root)) (x n : Nat)
    (write : Bool) (pr : ParamShadow) : Except String ParamShadow :=
  pr.foreignAccess (cands.any (·.any (Root.isArg aid pr.idx)))
    (cands.any (!·.any (Root.isArg aid pr.idx))) blk x n write

/-- `ParamShadow.foreignAccess` on each shadow of activation `a`, for another thread's access to
block `blk` through a pointer carrying one of the root sets `cands` (for the module's access, its
pointer's sets: one, or for a pointer the environment produced those it stands for,
`StG.rootSets`; for the environment's, every set it may use, as in `ParamShadow.accessAll`). -/
def Act.foreignAccess (a : Act) (blk : BlockId) (cands : List (List Root)) (x n : Nat)
    (write : Bool) : Except String Act := do
  let params ← a.params.mapM (ParamShadow.foreignAccessVia a.id blk cands x n write)
  return { a with params }

/-- An activation without an exact `noalias` shadow: another thread's access changes nothing of it
(always so with `SemCfg.noaliasExact` off). -/
def Act.noNoalias (a : Act) : Bool := a.params.all (!·.noalias)

/-- Thread `self`'s access against entry `e`: none when the entry is `self`'s own, whose
activations judge its accesses (`accessCheck`), `Act.foreignAccess` otherwise. -/
def RegEntry.foreignAccess [BEq T] (self : T) (blk : BlockId) (x : Nat) (cands : List (List Root))
    (n : Nat) (write : Bool) (e : RegEntry T) : Except String (RegEntry T) :=
  if e.thread == self then .ok e
  else do return { e with act := ← e.act.foreignAccess blk cands x n write }

namespace Reg

/-- **Another thread's access**, thread `self`'s to the bytes `[x, x + n)` of block `blk` through a
pointer carrying one of the root sets `cands`, against the live activations of the other threads:
their `noalias` shadows updated (`Act.foreignAccess`), or the violated rule. Thread `self`'s own
entries are left (`RegEntry.foreignAccess`). -/
def foreignAccess (r : Reg T) [BEq T] (self : T) (blk : BlockId) (x : Nat)
    (cands : List (List Root)) (n : Nat) (write : Bool) : Except String (Reg T) := do
  let entries ← r.entries.mapM (RegEntry.foreignAccess self blk x cands n write)
  return { r with entries }

end Reg

/-! ## Another thread's free -/

/-- The parameters of activation `a` forbid freeing block `b` through the pointer `via` (`none`:
not known): the part of `Act.forbidsFree` that is the parameters' (`Act.paramForbidsFree`: LangRef
`nofree` on a parameter, `LangRef c46feed:1579-1590`, `nofreeobj`, `LangRef c46feed:1594-1606`, an
exact `noalias` parameter the activation accessed `b` through, `LangRef c46feed:1608-1616`). Across
threads the registry judges its `nofreeobj` and `noalias` on another thread's free
(`Reg.foreignFree`, `Act.noaliasHolds`; `Reg.goneFree` when the free is unordered with the exit)
and its `nofree` at the exit (`Act.pendWhy`). The function-level `nofree`
(`a.nofree`) is on the function's own frees (LangRef "Function Attributes", `nofree`): another
thread's free of a block older than the call is not the function's, unless the function arranged
it through synchronization, which needs happens-before (docs: threads and GPU launches, "Activations
bounded by happens-before"). -/
def Act.forbidsFreeParam (a : Act) (b : BlockId) (via : Option Ptr) : Bool :=
  a.paramForbidsFree b via

/-- Activation `a` has a `nofreeobj` parameter on block `b`: no free of `b`, through any pointer,
on any thread, may fall inside it (`LangRef c46feed:1594-1606`). -/
def Act.holdsObj (a : Act) (b : BlockId) : Bool := a.params.any fun pr => pr.blk == b && pr.nofreeobj

/-- Activation `a` has an exact `noalias` parameter on block `b` that the call accessed `b` through
(a byte's `viaR` in its shadow, which the registry keeps current: the thread's own accesses
published with each step, the other threads' applied at once, `Reg.foreignAccess`; or the implied
read of `dereferenceable`, `ParamShadow.derefRead`): a free of `b` inside the call through one of
`vias` not based on the parameter is UB (`LangRef c46feed:1608-1616`, `Act.paramForbidsFree`). -/
def Act.noaliasHolds (a : Act) (b : BlockId) (vias : List (Option Ptr)) : Bool :=
  a.params.any fun pr => pr.blk == b && pr.noalias && (pr.derefRead || pr.na.any (·.2.viaR)) &&
    vias.any (·.all fun q => !q.tags.any (Root.isArg a.id pr.idx))

/-- `Act.forbidsFree` is the function-level `nofree` or the parameters' (`Act.forbidsFreeParam`). -/
theorem Act.forbidsFree_eq (a : Act) (since : Nat → BlockId → Bool) (b : BlockId)
    (via : Option Ptr) :
    a.forbidsFree since b via = (a.nofree && !since a.mark b || a.forbidsFreeParam b via) := rfl

namespace Reg

/-- **Another thread's free**: some live activation of a thread other than `self` has a
`nofreeobj` parameter on block `b` (`Act.holdsObj`), or an exact `noalias` one it accessed `b`
through, the free through one of `vias` not based on it (`Act.noaliasHolds`). The free is scheduled
inside the activation, so it neither happens before the entry nor after the exit: UB
(`LangRef c46feed:1594-1616`). A parameter `nofree` (through a pointer based on it) and the
function's `nofree` forbid it only if it happens before the exit, which the exit judges
(`Reg.noteFree`, `RegEntry.exitWhy`). -/
def foreignFree (r : Reg T) [BEq T] (self : T) (b : BlockId) (vias : List (Option Ptr)) : Bool :=
  r.entries.any fun e => e.thread != self && (e.act.holdsObj b || e.act.noaliasHolds b vias)

/-! ## Liveness of a root's activation -/

/-- **Activation `a` is live**, seen from thread `self` whose live activations are `acts`: one of
its own, or one of another thread's in the registry. Thread `self`'s own entries are not consulted:
its `acts` are current, the registry's copy only as of its last publication. -/
def live (r : Reg T) [BEq T] (self : T) (acts : List Act) (a : Nat) : Bool :=
  acts.any (·.id == a) || r.entries.any fun e => e.thread != self && e.act.id == a

/-- **The live activations of the threads other than `self`**, as the registry holds them: what
the running thread adds to its own to judge a root's liveness (`HeapReg.liveActs`; `Reg.live`
through them, `Reg.live_eq_others`). -/
def others (r : Reg T) [BEq T] (self : T) : List Act :=
  (r.entries.filter (·.thread != self)).map (·.act)

/-- **No other thread's activation limits thread `self`'s accesses and frees**: none of their
entries has a parameter shadow, so none has a `noalias`, `nofreeobj` or `nofree` parameter
(`Reg.foreignAccess_of_quiet`, `Reg.foreignFree_of_quiet`). The fast paths of the checks skip
the registry then (`HeapReg.quiet`). -/
def quiet (r : Reg T) [BEq T] (self : T) : Bool :=
  r.entries.all fun e => e.thread == self || e.act.params.isEmpty

/-! ## Publishing, taking back, dropping -/

/-- **Thread `self` publishes its live activations `acts`**: its entries become those of `acts`
that made roots, the other threads' are kept. -/
def publish (r : Reg T) [BEq T] (self : T) (acts : List Act) : Reg T :=
  { r with
    entries := (acts.filter (·.id != 0)).map ({ thread := self, act := · }) ++
      r.entries.filter (·.thread != self) }

/-- **Thread `self` takes back** the shadows the other threads' accesses updated
(`Reg.foreignAccess`): each of its activations `acts` that made roots gets the parameters of its
entry, when it has one. -/
def pull (r : Reg T) [BEq T] (self : T) (acts : List Act) : List Act :=
  acts.map fun a =>
    if a.id == 0 then a
    else match r.entries.find? (fun e => e.thread == self && e.act.id == a.id) with
      | some e => { a with params := e.act.params }
      | none => a

/-- **Thread `t` ends** (returns from its start routine, or `pthread_exit`): its entries go. -/
def dropThread (r : Reg T) [BEq T] (t : T) : Reg T :=
  { r with entries := r.entries.filter (·.thread != t) }

/-! ## On an empty registry, and on one holding only the thread's own entries -/

/-- `List.mapM` in `Except` of a function that returns each element unchanged. -/
private theorem mapM_ok_self {α ε : Type} {f : α → Except ε α} :
    ∀ {l : List α}, (∀ y ∈ l, f y = .ok y) → l.mapM f = .ok l
  | [], _ => rfl
  | y :: l, h => by
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [List.mapM_cons, h.1, mapM_ok_self h.2]; rfl

end Reg

/-- A shadow without the exact `noalias` check is left alone by another thread's access. -/
theorem ParamShadow.foreignAccess_of_noalias_false {pr : ParamShadow} (h : pr.noalias = false)
    (r o : Bool) (blk x n : Nat) (w : Bool) : pr.foreignAccess r o blk x n w = .ok pr := by
  simp [ParamShadow.foreignAccess, h]

/-- An activation without an exact `noalias` shadow is left alone by another thread's access. -/
theorem Act.foreignAccess_of_noNoalias {a : Act} (h : a.noNoalias = true) (blk : BlockId)
    (cands : List (List Root)) (x n : Nat) (w : Bool) : a.foreignAccess blk cands x n w = .ok a := by
  have hm : a.params.mapM (ParamShadow.foreignAccessVia a.id blk cands x n w) = .ok a.params :=
    Reg.mapM_ok_self fun pr hpr => ParamShadow.foreignAccess_of_noalias_false
      (by simpa using List.all_eq_true.mp h pr hpr) ..
  rw [Act.foreignAccess, hm]; rfl

namespace Reg

variable [BEq T]

/-- **Another thread's access changes nothing** when every other thread's live activation is
without an exact `noalias` shadow: always so with `SemCfg.noaliasExact` off, which makes no
shadow `noalias` (`bindRoots`). -/
theorem foreignAccess_quiet {r : Reg T} {self : T}
    (h : ∀ e ∈ r.entries, (e.thread == self) = true ∨ e.act.noNoalias = true)
    (blk : BlockId) (x : Nat) (cands : List (List Root)) (n : Nat) (w : Bool) :
    r.foreignAccess self blk x cands n w = .ok r := by
  have hm : r.entries.mapM (RegEntry.foreignAccess self blk x cands n w) = .ok r.entries :=
    mapM_ok_self fun e he => by
      unfold RegEntry.foreignAccess
      split
      · rfl
      · rename_i hs
        rw [Act.foreignAccess_of_noNoalias ((h e he).resolve_left hs)]; rfl
  rw [foreignAccess, hm]; rfl

/-- On a registry holding only thread `self`'s entries, another thread's access changes nothing. -/
theorem foreignAccess_own {r : Reg T} {self : T} (h : ∀ e ∈ r.entries, (e.thread == self) = true)
    (blk : BlockId) (x : Nat) (cands : List (List Root)) (n : Nat) (w : Bool) :
    r.foreignAccess self blk x cands n w = .ok r :=
  foreignAccess_quiet (fun e he => .inl (h e he)) blk x cands n w

/-- On an empty registry, another thread's access changes nothing. -/
@[simp] theorem foreignAccess_empty (self : T) (blk : BlockId) (x : Nat)
    (cands : List (List Root)) (n : Nat) (w : Bool) :
    (∅ : Reg T).foreignAccess self blk x cands n w = .ok ∅ := rfl

/-- On a registry holding only thread `self`'s entries, no free is another thread's to forbid. -/
theorem foreignFree_own {r : Reg T} {self : T} (h : ∀ e ∈ r.entries, (e.thread == self) = true)
    (b : BlockId) (vias : List (Option Ptr)) : r.foreignFree self b vias = false := by
  simp only [foreignFree, List.any_eq_false]
  intro e he
  simp [bne, h e he]

/-- On an empty registry, no free is another thread's to forbid. -/
@[simp] theorem foreignFree_empty (self : T) (b : BlockId) (vias : List (Option Ptr)) :
    (∅ : Reg T).foreignFree self b vias = false := rfl

/-- On a registry holding only thread `self`'s entries, an activation is live when it is among the
thread's own, today's test (`rootsForbid`, `Root.envKeeps`). -/
theorem live_own {r : Reg T} {self : T} (h : ∀ e ∈ r.entries, (e.thread == self) = true)
    (acts : List Act) (a : Nat) : r.live self acts a = acts.any (·.id == a) := by
  simp only [live, Bool.or_eq_left_iff_imp, List.any_eq_true, forall_exists_index, and_imp]
  intro e he hne
  simp [bne, h e he] at hne

/-- On an empty registry, an activation is live when it is among the thread's own. -/
@[simp] theorem live_empty (self : T) (acts : List Act) (a : Nat) :
    (∅ : Reg T).live self acts a = acts.any (·.id == a) := by
  simp [live]

/-- On an empty registry, taking back changes nothing. -/
@[simp] theorem pull_empty (self : T) (acts : List Act) : (∅ : Reg T).pull self acts = acts := by
  simp only [pull, entries_empty, List.find?_nil]
  conv => rhs; rw [← List.map_id acts]
  congr 1; funext a; split <;> rfl

/-- Dropping a thread from an empty registry leaves it empty. -/
@[simp] theorem dropThread_empty (t : T) : (∅ : Reg T).dropThread t = ∅ := rfl

/-- Publishing no rooted activation into an empty registry leaves it empty. -/
theorem publish_empty_unrooted (self : T) {acts : List Act} (h : ∀ a ∈ acts, a.id = 0) :
    (∅ : Reg T).publish self acts = ∅ := by
  simp only [publish, entries_empty, List.filter_nil, List.append_nil]
  rw [List.filter_eq_nil_iff.mpr (by simpa using h)]; rfl

/-- `Reg.live` is the liveness test on the thread's own activations and the others'. -/
theorem live_eq_others (r : Reg T) (self : T) (acts : List Act) (a : Nat) :
    r.live self acts a = (acts ++ r.others self).any (·.id == a) := by
  simp [live, others, List.any_append, List.any_map, List.any_filter, Function.comp_def]

/-- On a registry holding only thread `self`'s entries, no activation is another thread's. -/
theorem others_own {r : Reg T} {self : T} (h : ∀ e ∈ r.entries, (e.thread == self) = true) :
    r.others self = [] := by
  simp only [others, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro e he; simp [bne, h e he]

/-- On an empty registry, no activation is another thread's. -/
@[simp] theorem others_empty (self : T) : (∅ : Reg T).others self = [] := rfl

/-- On a registry holding only thread `self`'s entries, no other thread limits it. -/
theorem quiet_own {r : Reg T} {self : T} (h : ∀ e ∈ r.entries, (e.thread == self) = true) :
    r.quiet self = true :=
  List.all_eq_true.mpr fun e he => by simp [h e he]

/-- On an empty registry, no other thread limits thread `self`. -/
@[simp] theorem quiet_empty (self : T) : (∅ : Reg T).quiet self = true := rfl

/-- **A quiet registry is left alone** by thread `self`'s access (`Reg.quiet`). -/
theorem foreignAccess_of_quiet {r : Reg T} {self : T} (h : r.quiet self = true) (blk : BlockId)
    (x : Nat) (cands : List (List Root)) (n : Nat) (w : Bool) :
    r.foreignAccess self blk x cands n w = .ok r :=
  foreignAccess_quiet (fun e he => by
    rcases Bool.or_eq_true _ _ |>.mp (List.all_eq_true.mp h e he) with h1 | h1
    · exact .inl h1
    · exact .inr (by simp [Act.noNoalias, List.isEmpty_iff.mp h1])) blk x cands n w

/-- **A quiet registry forbids no free** of thread `self` (`Reg.quiet`). -/
theorem foreignFree_of_quiet {r : Reg T} {self : T} (h : r.quiet self = true) (b : BlockId)
    (vias : List (Option Ptr)) : r.foreignFree self b vias = false := by
  simp only [foreignFree, List.any_eq_false]
  intro e he
  rcases Bool.or_eq_true _ _ |>.mp (List.all_eq_true.mp h e he) with h1 | h1
  · simp [bne, h1]
  · simp [Act.holdsObj, Act.noaliasHolds, List.isEmpty_iff.mp h1]

/-! ## Publishing changes only the thread's own entries -/

section Lawful

variable [LawfulBEq T]

/-- After thread `self` publishes into an empty registry, every entry is its own: the registry of a
run with one thread, which `foreignAccess_own`, `foreignFree_own` and `live_own` make inert. -/
theorem publish_empty_own (self : T) (acts : List Act) :
    ∀ e ∈ ((∅ : Reg T).publish self acts).entries, (e.thread == self) = true := by
  simp only [publish, entries_empty, List.filter_nil, List.append_nil, List.mem_map]
  rintro _ ⟨_, _, rfl⟩
  exact beq_self_eq_true _

/-- Publishing leaves the other threads' entries, which are all thread `self` ever consults. -/
theorem publish_others (r : Reg T) (self : T) (acts : List Act) :
    (r.publish self acts).entries.filter (·.thread != self) =
      r.entries.filter (·.thread != self) := by
  simp [publish, List.filter_append, List.filter_map, Function.comp_def, List.filter_filter]

/-- Publishing does not change which frees the other threads forbid thread `self`. -/
theorem foreignFree_publish (r : Reg T) (self : T) (acts : List Act) (b : BlockId)
    (vias : List (Option Ptr)) :
    (r.publish self acts).foreignFree self b vias = r.foreignFree self b vias := by
  simp [foreignFree, publish, List.any_append, List.any_map, Function.comp_def]

/-- Publishing does not change which of the other threads' activations thread `self` sees live. -/
theorem live_publish (r : Reg T) (self : T) (acts acts' : List Act) (a : Nat) :
    (r.publish self acts).live self acts' a = r.live self acts' a := by
  have hB : (acts.any fun _ => false) = false := List.any_eq_false.mpr (by simp)
  simp [live, publish, List.any_append, List.any_map, Function.comp_def]
  simp only [hB, Bool.false_or]

/-- A thread that ends after publishing leaves the registry as its end alone would. -/
theorem dropThread_publish (r : Reg T) (t : T) (acts : List Act) :
    (r.publish t acts).dropThread t = r.dropThread t := by
  simp only [dropThread, publish_others]
  rfl

/-- In a list whose ids are distinct, the first element with an element's id is that element. -/
private theorem find?_id_of_nodup :
    ∀ {l : List Act} {a : Act}, (l.map (·.id)).Nodup → a ∈ l → l.find? (·.id == a.id) = some a
  | [], _, _, ha => nomatch ha
  | b :: l, a, hn, ha => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rcases List.mem_cons.mp ha with rfl | ha
    · exact List.find?_cons_of_pos (p := fun x : Act => x.id == a.id) (by simp)
    · rw [List.find?_cons_of_neg (p := fun x : Act => x.id == a.id) (by
        simp only [beq_iff_eq]; intro heq; exact hn.1 ⟨a, ha, heq.symm⟩)]
      exact find?_id_of_nodup hn.2 ha

/-- **Taking back right after publishing changes nothing**, when the thread's rooted activations
have distinct ids (each gets a fresh one, `bindRoots`). -/
theorem pull_publish (r : Reg T) (self : T) {acts : List Act}
    (h : ((acts.filter (·.id != 0)).map (·.id)).Nodup) :
    (r.publish self acts).pull self acts = acts := by
  unfold pull
  conv => rhs; rw [← List.map_id acts]
  refine List.map_congr_left fun a ha => ?_
  split
  · rfl
  · rename_i h0
    have hf : a ∈ acts.filter (·.id != 0) := List.mem_filter.mpr ⟨ha, by simpa [bne] using h0⟩
    simp only [publish, List.find?_append, List.find?_map, Function.comp_def, beq_self_eq_true,
      Bool.true_and, find?_id_of_nodup h hf, Option.map_some, Option.some_or]
    rfl

end Lawful

end Reg


/-! ## Happens-before: the registry's clocks

(docs: threads and GPU launches, "Activations bounded by happens-before")

LangRef bounds an activation in happens-before, not in the run's order: `noalias` and `nofreeobj`
bind another thread's access or free unless it happens before the entry or the exit happens before
it (`LangRef c46feed:1523-1527`, `:1594-1606`), a parameter `nofree` forbids a free through a
pointer based on it that happens before the return (`:1579-1590`), the function's `nofree` a free
of older memory that happens before the exit but not before the entry (`:2435-2441`). The registry
keeps vector clocks (`VClock`) as the run goes, from its first spawn (`Reg.hb`): each thread's
(`HbLocal`, which a spawned thread copies from its parent), ticked at each of its steps and after
each release; a spawn and a join pass the parent's and the ended thread's; an atomic read takes
the clock of the write it reads (the last one at its location, the run being sequentially
consistent: `Reg.syncW`), its thread's at once if it acquires, at its next acquire fence if not.
Then:
* an access or free scheduled inside an activation is judged as before (`Reg.foreignAccess`,
  `Reg.foreignFree`): it neither happens before the entry nor after the exit;
* one scheduled before the entry, which the entry's clock has not seen, is judged at the entry
  (`RegEntry.enter`, from `Reg.hist` and `Reg.frees`);
* one scheduled after the exit, whose clock has not seen the exit, against the ended activation
  (`Reg.gone`: `Reg.goneAccess`, `Reg.goneFree`);
* a `nofree` free is judged at the exit, UB if the exit's clock has seen it (`RegEntry.pend`,
  `RegEntry.exitWhy`).

The clocks see the synchronisation of the module's atomic accesses and fences (the thread
library's mutexes, condition variables and guards are such accesses, `syncAcc`), spawns and joins.
An environment step that may synchronise (`FnAttrs.maySync`) is not seen: it is counted
(`Reg.envSyncs`), and a verdict it could change is `unsupported` (`RegErr`): a `nofree` free the
exit's clock has not seen but one followed (`RegEntry.exitWhy`), an access or free before an entry
that one followed (`RegEntry.enter`), and against an ended activation (`Reg.gone`) an access or free
such a step may order after the exit, noted for the end of the step (`Reg.goneAccess`,
`Reg.goneFreeWhy`, `Reg.doubts`) and raised there (`Reg.settle`). -/

/-- **The mode an access or fence of ordering `ao` synchronises by** (`none`: plain), classified by
the mode classifiers (`ModeClass AccMode`, through `AccMode.across`): an access at the `system` scope
by its ordering, any other a plain one; an `unordered` one too ("cannot be used to synchronize",
`LangRef c46feed:4247-4248`, though the models give it `monotonic`'s coherence). -/
def Atomic.syncMode : Option Atomic → AccMode
  | some a => if a.ord == .unordered then .na else AccMode.ofAtomic (some a)
  | none => .na

/-- **A thread's own part of the clocks**, which it holds and a spawned thread copies: its clock,
its clock at its last release fence (what a later atomic write of it releases), the clocks of the
writes its atomic reads read since (what its next acquire fence takes), and the thread it is
joining. -/
structure HbLocal (T : Type) extends HbThr T where
  /-- The thread a join blocked on, whose end its next step sees. -/
  joinOf : Option T := none
  deriving DecidableEq, Repr

namespace Reg

variable [BEq T]

/-- **Every thread that may still act has seen** the event of thread `t` stamped `k`: the running
and blocked threads (as of their last step) and those spawned not yet started. What they have seen,
every later event has (clocks only grow; a spawned thread starts from its parent's). -/
def allSee (r : Reg T) (t : T) (k : Nat) : Bool :=
  r.clocks.all (·.2.sees t k) && r.kids.all (·.sees t k)

/-- The accesses, frees and ended activations every thread has seen dropped: they happen before
every later entry and access. -/
def prune (r : Reg T) : Reg T :=
  { r with hist := r.hist.filter fun a => !r.allSee a.thread a.stamp,
           frees := r.frees.filter fun f => !r.allSee f.thread f.stamp,
           gone := r.gone.filter fun e => !r.allSee e.thread e.exited }

/-- The clock of ended thread `u` at its end (empty if not ended). -/
def endClock (r : Reg T) (u : T) : VClock T := ((r.ended.find? (·.1 == u)).map (·.2)).getD []

/-- The release clock of the last atomic write at `n` bytes at offset `x` of block `b`. -/
def syncAt (r : Reg T) (b : BlockId) (x n : Nat) : VClock T :=
  ((r.syncW.find? fun (b', x', n', _) => b' == b && x' == x && n' == n).map (·.2.2.2)).getD []

/-- The writes recorded at locations overlapping `[x, x + n)` of block `b` forgotten. -/
def clearSync (r : Reg T) (b : BlockId) (x n : Nat) : Reg T :=
  { r with syncW := r.syncW.filter fun (b', x', n', _) => !(b' == b && x' < x + n && x < x' + n') }

/-- **A write of thread `t`** to `n` bytes at offset `x` of block `b`, at ordering `ao` (`none`:
plain), a read-modify-write when `rmw`, its thread's part `l`: an atomic write's release clock
recorded (its thread's at a release, its last release fence's, and for a read-modify-write the
clock of the write it continues: a release sequence), a plain write forgetting the location; a
release ticks the thread. -/
def write (r : Reg T) (l : HbLocal T) (t : T) (ao : Option Atomic) (rmw : Bool) (b : BlockId)
    (x n : Nat) : Reg T × HbLocal T :=
  let m := Atomic.syncMode ao
  if ModeClass.atomic m then
    let c := l.toHbThr.release m (if rmw then r.syncAt b x n else [])
    let r' := r.clearSync b x n
    ({ r' with syncW := (b, x, n, c) :: r'.syncW },
      if ModeClass.rel m then { l with clock := l.clock.tick t } else l)
  else (r.clearSync b x n, l)

/-- **Thread `self`'s access kept for later entries** (`Reg.trackAcc`), stamped `k`: an older one
of the same thread to the same bytes, which every clock that sees the new one sees, replaced. -/
def noteAcc (r : Reg T) (self : T) (k : Nat) (b : BlockId) (x n : Nat) (w : Bool) : Reg T :=
  if !r.trackAcc || n == 0 then r
  else
    { r with hist := ⟨self, k, b, x, n, w, r.envSyncs⟩ :: r.hist.filter fun a =>
        !(a.thread == self && a.blk == b && a.off == x && a.len == n && a.write == w) }

end Reg

namespace HbLocal

variable [BEq T]

/-- **An atomic read** at ordering `a` of `n` bytes at offset `x` of block `b`: the clock of the
write it reads (`Reg.syncAt`) joined to the thread's if it acquires, kept for its next acquire
fence if not. -/
def read (l : HbLocal T) (r : Reg T) (a : Atomic) (b : BlockId) (x n : Nat) : HbLocal T :=
  { l with toHbThr := l.toHbThr.acquire (Atomic.syncMode (some a)) (r.syncAt b x n) }

/-- **A fence** of thread `t` at ordering `a`: an acquire one takes the clocks its thread's reads
read; a release one is the clock its later atomic writes release, and ticks the thread. -/
def fence (l : HbLocal T) (t : T) (a : Atomic) : HbLocal T :=
  let m := Atomic.syncMode (some a)
  let l := { l with toHbThr := l.toHbThr.fence (ModeClass.acq m) (ModeClass.rel m) }
  if ModeClass.rel m then { l with clock := l.clock.tick t } else l

/-- **Thread `t` begins a step** (`StG.regEnter`): at its first (`first`, a spawned thread), its
fences are its own and its clock is no longer a kid's; its count grows; after a join, it has seen
the joined thread's end. -/
def enter (l : HbLocal T) (r : Reg T) (t : T) (first : Bool) : HbLocal T × Reg T :=
  let r := if first then { r with kids := r.kids.erase l.clock } else r
  let l := if first then { l with relF := [], acqP := [] } else l
  let c := l.clock.tick t
  let c := match l.joinOf with
    | some u => c.join (r.endClock u)
    | none => c
  ({ l with clock := c, joinOf := none }, r)

end HbLocal

/-- **The rule a free breaks under activation `a`'s `nofree` limits if it happens before `a`'s
exit**: a parameter `nofree` on block `b` and one of the pointers `vias` possibly based on it
(`LangRef c46feed:1579-1590`, demonic as `Act.forbidsFreeParam`), or the function's `nofree` and
`b` older than `a` (`:2435-2441`): not made since its mark (`since`, the heap's age test,
`HeapReg.newer`, read in the freeing thread's state: global time, whoever made `b`, where the ids
count every thread's blocks). The message, and whether the rule is exact (`HbPend.exact`): the
parameter's is, its breach being UB; the function's never is, no sentence of LangRef giving a
consequence to breaking a function's `nofree`, so its verdict at the exit is `unsupported`
(`RegEntry.exitWhy`). -/
def Act.pendWhy (a : Act) (since : Nat → BlockId → Bool) (b : BlockId) (vias : List (Option Ptr)) :
    Option (String × Bool) :=
  if a.params.any fun pr => pr.blk == b && pr.nofree &&
      vias.any (·.all fun q => q.tags.any (Root.isArg a.id pr.idx)) then
    some ("nofree: another thread's free through a pointer based on a nofree parameter happens \
      before the call's return", true)
  else if a.nofree && !since a.mark b then
    some ("nofree: another thread's free of memory older than a nofree call happens before its \
      exit and not before its entry", false)
  else none

/-- Activation `a` limits the other threads after its exit too: a `noalias` (exact) or `nofreeobj`
parameter (`Reg.gone`). -/
def Act.limitsAfter (a : Act) : Bool := a.params.any fun pr => pr.noalias || pr.nofreeobj

/-- **Whether an access through a `captures` root of an ended call, unordered with the call's
return, counts as after it** (docs: readings of LangRef, "A captures access unordered with the
return"): over the registry, a call of another thread whose exit the accessing thread's clock has
not seen. LangRef's `captures` text has no happens-before wording ("accesses that are based on the
argument and are performed after the function returns (or unwinds) cause undefined behavior",
`LangRef c46feed:3909-3911`), unlike `noalias`'s (`:1523-1525`), so whether such an access is
performed after the return is not settled: `false`, the decided reading, under which the call is
kept once ended (`Act.keptGone`), counted live by the access check (`rootsForbid`, through
`WithReg`'s `unseenActs` and `Reg.unseenGone`), and the access is `unsupported` at the end of its
step (`Reg.capturesGone`, `Reg.doubts`), after every UB the step decides; an access the clocks order
after the return stays UB. `true` reads every such access as after the return (UB), the call then
kept only when it limits the other threads after its exit (`Act.limitsAfter`). The one switch of
that answer. -/
def Reg.goneCapturesAfter : Bool := false

/-- **Activation `a` is kept once ended** (`Reg.gone`, `Reg.settle`): it limits the other threads
after its exit (`Act.limitsAfter`), or an access through one of its `captures` roots unordered with
its return is `unsupported` (`Reg.goneCapturesAfter` off). Which of its parameters' roots withdraw a
right is on the roots (`Root.arg`'s `keep`), not on the activation, so then every rooted call is
kept, read for its id (`Reg.unseenGone`, `Reg.capturesGone`); another thread's access changes
nothing of it unless it has an exact `noalias` shadow (`Act.foreignAccess_of_noNoalias`), and no
free is judged against it unless it has a `noalias` or `nofreeobj` parameter (`Reg.goneFree`). -/
def Act.keptGone (a : Act) : Bool := a.limitsAfter || !Reg.goneCapturesAfter

namespace RegEntry

variable [BEq T]

/-- **A rule an access or free unordered with an entry breaks** (`why`), or `unsupported` when an
environment step that may synchronise came after it (`env < envN`, `Reg.envSyncs`): that step may
order it before the entry, an edge the clocks do not see. -/
def unseen (env envN : Nat) (why : String) : RegErr :=
  if env < envN then
    .unsupported s!"{why}, unless an environment step that may synchronise orders it before"
  else .ub why

/-- **An activation entered at clock `C`** (its thread's), `envN` environment steps that may
synchronise taken (`Reg.envSyncs`; the block count when the clocks started, unused): stamped,
then judged by the other threads' accesses and frees its clock has not seen, which LangRef counts
as during the call (scheduled before it, unordered with it). An access through a pointer not based
on its parameters (`Act.foreignAccess` with no root): UB where it breaks the rule, or
`unsupported` if an environment step that may synchronise followed it (`unseen`); such an access
that only changes a `noalias` shadow is folded in, or, followed by such a step, `unsupported`,
since the shadow keeps no doubt and the activation's own later access would complete the breach
as UB. A free of a `nofreeobj` parameter's object: UB, or `unsupported` likewise. A free under
the function's `nofree`: judged at the exit, `unsupported` there (LangRef gives a function's
`nofree` no consequence, `LangRef c46feed:2435-2450`), as the running thread's own free is
(`StG.fnNofreeOnly`).
Every block such a free freed is older than the activation in the run's order: it was made before
the free, which ran before the entry. Every verdict is kept, and the first UB, else the first
`unsupported`, is the step's (`RegErr.pick`, by `Reg.settle`). -/
def enter (e : RegEntry T) (C : VClock T) (envN _hbBlocks : Nat) (hist : List (HbAcc T))
    (frees : List (HbFree T)) : RegEntry T × List RegErr :=
  let e := { e with entered := C.get e.thread }
  let (e, errs) := hist.foldl (fun (p : RegEntry T × List RegErr) a =>
    let (e, errs) := p
    if a.thread == e.thread || C.sees a.thread a.stamp then (e, errs)
    else match e.act.foreignAccess a.blk [[]] a.off a.len a.write with
      | .ok act =>
        if a.env < envN && act != e.act then
          (e, errs ++ [.unsupported "noalias: another thread's access before the call bears on \
            a noalias parameter, unless an environment step that may synchronise orders it \
            before"])
        else ({ e with act }, errs)
      | .error why => (e, errs ++ [unseen a.env envN why])) (e, [])
  frees.foldl (fun (p : RegEntry T × List RegErr) f =>
    let (e, errs) := p
    if f.thread == e.thread || C.sees f.thread f.stamp then (e, errs)
    else if e.act.holdsObj f.blk then
      (e, errs ++ [unseen f.env envN
        "nofreeobj: an object freed by another thread, the free not happening before the call"])
    else if e.act.nofree then
      ({ e with pend := ⟨f.thread, f.stamp, f.env, "nofree: another thread's free of memory \
        older than a nofree call happens before its exit and not before its entry",
          false⟩ :: e.pend }, errs)
    else (e, errs)) (e, errs)

/-- **What an activation's exit at clock `C` finds**: UB for a free judged there that the exit's
clock has seen (it happens before the exit) under an exact rule (`HbPend.exact`); `unsupported` for
one under the function's `nofree` (LangRef gives a function's `nofree` no consequence,
`LangRef c46feed:2435-2450`), or one the clock has not seen that an environment step that may synchronise
followed (`envN` such steps so far, `Reg.envSyncs`: an edge the clocks do not see). -/
def exitWhy (e : RegEntry T) (C : VClock T) (envN : Nat) : Option RegErr :=
  RegErr.pick <| e.pend.filterMap fun p =>
    if C.sees p.thread p.stamp then
      if p.exact then some (.ub p.why)
      else some (.unsupported s!"{p.why} (LangRef gives no consequence to breaking a function's \
        nofree)")
    else if p.env < envN then
      some (.unsupported s!"{p.why}, if an environment step that may synchronise orders it so")
    else none

end RegEntry

namespace Reg

variable [BEq T]

/-- `pend` for thread `self`'s free of block `b`, stamped `k`, through one of `vias`, on entry `e`
of another thread whose `nofree` limits forbid it if it happens before the exit (`Act.pendWhy`). -/
def pendFree (r : Reg T) (since : Nat → BlockId → Bool) (self : T) (k : Nat) (b : BlockId)
    (vias : List (Option Ptr)) (e : RegEntry T) : RegEntry T :=
  if e.thread == self then e
  else match e.act.pendWhy since b vias with
    | some (why, exact) =>
      { e with pend := ⟨self, k, r.envSyncs, why, exact⟩ :: e.pend }
    | none => e

/-- **Thread `self`'s free of block `b`**, stamped `k`, through one of the pointers `vias`: judged at
the exit of each live activation of another thread whose `nofree` limits forbid it if it happens
before that exit (`Act.pendWhy`, `pendFree`; the unrooted `nofree` ones included, `nofrees`), and
kept for the activations entered later. -/
def noteFree (r : Reg T) (since : Nat → BlockId → Bool) (self : T) (k : Nat) (b : BlockId)
    (vias : List (Option Ptr)) : Reg T :=
  { r with
    entries := r.entries.map (r.pendFree since self k b vias)
    nofrees := r.nofrees.map (r.pendFree since self k b vias)
    frees := ⟨self, k, b, r.envSyncs⟩ :: r.frees }

/-- Two entries of a thread are one activation: the same id, slot and mark (`RegEntry.slot`). -/
def _root_.LLVM2Lean.IR.RegEntry.same (e o : RegEntry T) : Bool :=
  e.act.id == o.act.id && e.slot == o.slot && e.act.mark == o.act.mark

/-- **The unrooted `nofree` activations** of thread `self`'s live activations `acts` (innermost
first): no root names them, so their slot in the thread's stack (counted from its bottom) and
their mark do (`RegEntry.same`). -/
def nofreeEntries (self : T) (acts : List Act) : List (RegEntry T) :=
  (acts.reverse.zipIdx.filter fun (a, _) => a.id == 0 && a.nofree).map fun (a, i) =>
    { thread := self, act := a, slot := i }

/-- **Thread `self`'s entries in `es` settled after its step**, at its clock `C`, `olds` its entries
before the step (as the registry held them): one also in `olds` keeps its stamp and pending frees;
a new one is entered (`RegEntry.enter`); one of `olds` no longer there has exited
(`RegEntry.exitWhy`). The entries, the exited ones, and every verdict found. -/
def settleIn (r : Reg T) (self : T) (olds es : List (RegEntry T)) (C : VClock T) :
    List (RegEntry T) × List (RegEntry T) × List RegErr :=
  let res := es.map fun e =>
    if e.thread != self then (e, [])
    else match olds.find? (·.same e) with
      | some o => ({ e with entered := o.entered, pend := o.pend }, [])
      | none => e.enter C r.envSyncs r.hbBlocks r.hist r.frees
  let es := res.map (·.1)
  let exits := olds.filter fun o => !es.any fun e => e.thread == self && e.same o
  (es, exits, res.flatMap (·.2) ++ exits.filterMap (·.exitWhy C r.envSyncs))

/-- **Thread `self`'s activations settled after its step**, at its clock `C`, `acts` its live
activations after it: its rooted entries, those its step published (`Reg.publish`, or none after
`Reg.dropThread`) against `olds`, and its unrooted `nofree` ones (`nofreeEntries`) against the
registry's, by `settleIn`; an exited one that limits the other threads after it, or that the
`captures` reading keeps, kept (`gone`, `Act.keptGone`). The
step's verdict is the first UB, else the first `unsupported`, of every entry and exit and of the
verdicts the step's accesses and frees could not get against the ended activations (`Reg.doubts`,
which every settlement drops) (`RegErr.pick`). An ended activation records the count of
environment steps that may synchronise at its exit (`RegEntry.exitEnv`). -/
def settle (r : Reg T) (self : T) (olds : List (RegEntry T)) (acts : List Act) (C : VClock T) :
    Except RegErr (Reg T) := do
  let (entries, exits, errs₁) := r.settleIn self olds r.entries C
  let (nofrees, _, errs₂) := r.settleIn self (r.nofrees.filter (·.thread == self))
    (nofreeEntries self acts ++ r.nofrees.filter (·.thread != self)) C
  let errs₃ := r.doubts.filterMap fun (t, why) => if t == self then some (RegErr.unsupported why)
    else none
  if let some why := RegErr.pick (errs₁ ++ errs₂ ++ errs₃) then throw why
  let gone := (exits.filter (·.act.keptGone)).map fun o =>
    { o with exited := C.get self, exitEnv := r.envSyncs, pend := [] }
  return { r with entries := entries, nofrees := nofrees, gone := gone ++ r.gone, doubts := [] }

/-- **Thread `t` ends a step** under the clocks, its part `l`, its live activations `acts`: its
entries settled (`settle`), the clock of the thread it spawned (`kid`) kept until that thread
starts, its clock published, or moved to `ended` if the step ended it (`fin`); then what every
thread has seen dropped. -/
def leaveHb (r : Reg T) (t : T) (l : HbLocal T) (olds : List (RegEntry T)) (acts : List Act)
    (kid : Option (VClock T)) (fin : Bool) : Except RegErr (Reg T) := do
  let r ← r.settle t olds (if fin then [] else acts) l.clock
  let r := match kid with
    | some c => { r with kids := c :: r.kids }
    | none => r
  let r := if fin then
      { r with ended := (t, l.clock) :: r.ended, clocks := r.clocks.filter (·.1 != t) }
    else { r with clocks := (t, l.clock) :: r.clocks.filter (·.1 != t) }
  return r.prune

/-- **An environment step** of thread `self`, stamped `k`, the memory `before` and `after` it, that
may synchronise with another thread when `sync` (`FnAttrs.maySync`): the atomic writes recorded at
locations whose bytes it changed forgotten (a read of them reads the environment's write, whose
release the clocks do not see), each block it changed kept whole as a write for later entries
(`trackAcc`; its reads are not seen, so not kept), and counted when it may synchronise
(`envSyncs`). -/
def envStep (r : Reg T) (self : T) (k : Nat) (sync : Bool) (before after : Mem) : Reg T :=
  let changed := fun (b : BlockId) (x n : Nat) => before.readBytes b x n != after.readBytes b x n
  let r := { r with syncW := r.syncW.filter fun (b, x, n, _) => !changed b x n }
  let r := if r.trackAcc then
      (List.range before.blocks.size).foldl (init := r) fun r b =>
        match before.meta? b with
        | some m => if m.size != 0 && changed b 0 m.size then r.noteAcc self k b 0 m.size true else r
        | none => r
    else r
  if sync then { r with envSyncs := r.envSyncs + 1 } else r

/-- The verdict the registry cannot give on an access that breaks the rule `why` of an ended
activation, after whose exit an environment step that may synchronise came (`Reg.goneAccess`). -/
def goneWhy (why : String) : String :=
  s!"{why}, unless an environment step that may synchronise orders it after the call's exit"

/-- The verdict the registry cannot give on an access that would change an ended activation's
`noalias` shadow, after whose exit an environment step that may synchronise came
(`Reg.goneAccess`). -/
def goneShadowWhy : String :=
  "noalias: another thread's access after the call's exit, unordered with it, bears on a noalias \
    parameter, unless an environment step that may synchronise orders it after the exit"

/-- The verdict the semantics does not give on an access through a `captures` root of another
thread's ended call, unordered with the call's return (`Reg.capturesGone`). -/
def capturesGoneWhy : String :=
  "captures: an access through the argument of another thread's call, unordered with the call's \
    return: whether it is performed after the return is not settled"

/-- **Thread `self`'s access through a `captures` root of an ended call unordered with its
return** (`Reg.goneCapturesAfter` off): one of the root sets `cands` the access goes through (a
write when `write`) carries a root `arg a _ keep` that withdraws the access (`keep` is `none`, or
`read` and the access writes, as in `rootsForbid`), `a` an ended call of another thread whose exit
the clock `C` has not seen (`Reg.gone`). The access check counts such a call live
(`Reg.unseenGone`), so the access passes its roots and the step goes on; its verdict is
`unsupported` at the end of the step (`Reg.goneAccess`, `Reg.doubts`). An ended call whose exit
`C` has seen is not counted live: its root makes the access UB (`rootsForbid`). -/
def capturesGone (r : Reg T) (self : T) (C : VClock T) (cands : List (List Root)) (write : Bool) :
    Bool :=
  cands.any fun rs => rs.any fun
    | .arg a _ keep =>
      (keep == .none || keep == .read && write) &&
        r.gone.any fun e => e.act.id == a && e.thread != self && !C.sees e.thread e.exited
    | _ => false

/-- **Thread `self`'s access against the ended activations** whose exit its clock `C` has not seen
(LangRef's "unless … function exit happens-before them"): their `noalias` shadows updated as a live
one's (`Act.foreignAccess`), or the violated rule. When an environment step that may synchronise
came after the exit (`RegEntry.exitEnv` below `Reg.envSyncs`), that step may order the access after
the exit, an edge the clocks do not see: a violated rule, or a shadow the access would change, is
then a verdict the registry cannot give, noted for the end of the step (`Reg.doubts`, raised by
`Reg.settle` after the step's UB), the activation left as it was, as at an entry
(`RegEntry.enter`). An access through a `captures` root of such an activation that the root
withdraws is noted the same way (`Reg.capturesGone`, while `Reg.goneCapturesAfter` is off). -/
def goneAccess (r : Reg T) (self : T) (C : VClock T) (blk : BlockId) (x : Nat)
    (cands : List (List Root)) (n : Nat) (write : Bool) : Except String (Reg T) := do
  let (gone, doubts) ← r.gone.foldlM (init := (([] : List (RegEntry T)), r.doubts)) fun (gs, ds) e =>
    if e.thread == self || C.sees e.thread e.exited then pure (gs ++ [e], ds)
    else match e.act.foreignAccess blk cands x n write with
      | .ok act =>
        if e.exitEnv < r.envSyncs && act != e.act then
          pure (gs ++ [e], ds ++ [(self, goneShadowWhy)])
        else pure (gs ++ [{ e with act }], ds)
      | .error why =>
        if e.exitEnv < r.envSyncs then pure (gs ++ [e], ds ++ [(self, goneWhy why)])
        else throw why
  let doubts := if !goneCapturesAfter && r.capturesGone self C cands write then
      doubts ++ [(self, capturesGoneWhy)]
    else doubts
  return { r with gone, doubts }

/-- **Thread `self`'s free of block `b` through one of `vias` against the ended activations** whose
exit its clock `C` has not seen: forbidden by a `nofreeobj` parameter on `b`, or an exact `noalias`
one the call accessed `b` through, the free not based on it (`LangRef c46feed:1594-1616`). Only an
activation after whose exit no environment step that may synchronise came: otherwise the free is
`Reg.goneFreeWhy`'s. -/
def goneFree (r : Reg T) (self : T) (C : VClock T) (b : BlockId) (vias : List (Option Ptr)) : Bool :=
  r.gone.any fun e => e.thread != self && !C.sees e.thread e.exited &&
    r.envSyncs ≤ e.exitEnv && (e.act.holdsObj b || e.act.noaliasHolds b vias)

/-- **Why thread `self`'s free of block `b` through one of `vias` is a verdict the registry cannot
give** against the ended activations whose exit its clock `C` has not seen (`Reg.goneFree`'s rules):
one such activation would forbid it, but an environment step that may synchronise came after its
exit (`RegEntry.exitEnv` below `Reg.envSyncs`) and may order the free after the exit. Noted for the
end of the step when the free is allowed otherwise (`WithReg.noteFrees`, a lifetime's end
`WithReg.noteObjsEnd`). -/
def goneFreeWhy (r : Reg T) (self : T) (C : VClock T) (b : BlockId) (vias : List (Option Ptr)) :
    Option String :=
  if r.gone.any fun e => e.thread != self && !C.sees e.thread e.exited &&
      e.exitEnv < r.envSyncs && (e.act.holdsObj b || e.act.noaliasHolds b vias) then
    some "nofreeobj or noalias: an object freed after the exit of another thread's call that \
      binds it, unordered with the exit, unless an environment step that may synchronise orders \
      it after the exit"
  else none

/-- **Thread `self`'s frees `fs` noted against the ended activations** (`Reg.goneFreeWhy`): the
verdicts the registry cannot give kept for the end of the step (`Reg.doubts`). -/
def noteGoneFrees (r : Reg T) (self : T) (C : VClock T) (fs : List (BlockId × List (Option Ptr))) :
    Reg T :=
  { r with doubts := r.doubts ++ fs.filterMap fun (b, vias) =>
      (r.goneFreeWhy self C b vias).map (self, ·) }

/-- **The ended calls the `arg` roots `rs` name whose exit thread `self`'s clock `C` has not seen**
(`Reg.gone`, a call of another thread), as placeholder activations read for their ids only (`{ id
:= a }`, `HeapReg.unseenActs`): a pointer derived from such a call's argument may still be used
unordered with the exit, which its `noalias` parameter binds (`Reg.goneAccess`, `Reg.goneFree`), so
the root is kept on the pointer passed to a rooted call (`Ptr.pruneRoots`, `WithReg`'s
`unseenActs`). -/
def unseenGone (r : Reg T) (self : T) (C : VClock T) (rs : List Root) : List Act :=
  rs.filterMap fun
    | .arg a _ _ =>
      if r.gone.any (fun e => e.act.id == a && e.thread != self && !C.sees e.thread e.exited) then
        some { id := a }
      else none
    | _ => none

/-- **The (activation, parameter) pairs of the ended calls of other threads whose exit thread
`self`'s clock `C` has not seen** (`Reg.gone`, as `unseenGone` reads them), **whose `captures`
keeps the address private** (`ParamShadow.addr` is `none`, which `CaptureAddress.barsRead` reads
as barring every read of the address): what such a call still forbids a step of `self` to read of a
pointer based on that parameter (`HeapReg.unseenBar`, `StG.addrUnseen`, `StG.addrBarSet`). A
parameter rooted for another attribute (`readonly`, `nofree`, `noalias`, `memory(argmem: …)`, a
`captures` that allows the address) bars nothing: the entry keeps the call's `Act`. -/
def unseenGoneBar (r : Reg T) (self : T) (C : VClock T) : List (Nat × Nat) :=
  r.gone.flatMap fun e =>
    if e.thread != self && !C.sees e.thread e.exited then
      (e.act.params.filter fun sh => sh.addr == .none).map fun sh => (e.act.id, sh.idx)
    else []

end Reg

/-! ## Globals an activation wrote first: the armed foreign read

(docs: threads and GPU launches, "A global read across overlapping activations")

LLVM 23.1.6's GlobalOpt makes a global a local of a function (an `alloca`) when that one function
accesses it, every load of it follows a store of the function, and the function is `norecurse`
(`Transforms/IPO/GlobalOpt.cpp:1482-1489`, `:1364-1427` at `llvmorg-23.1.6`). It reads `norecurse`
as one activation at a time, which two threads that run the function at once do not keep: LangRef's
`norecurse` speaks of cycles of the call graph (`LangRef c46feed:2520-2523`), which two threads do
not close. Each activation of the local then reads its own store where the source reads the other
thread's. `-O2` runs GlobalOpt again after the inliner, on functions whose `norecurse`
FunctionAttrs inferred (`Passes/PassBuilderPipelines.cpp:1340-1341`), so inlining may build the
pattern where the source has none, and no condition on the source's text is sound.

So a module that spawns keeps, from the run's start (`WithReg.ownFrames`), the last write to each
byte of a global's block, an update's apart (below; `Reg.locLast`), and, per thread, the first
access of each live activation to such bytes (`LocFrame`, `WithReg.locFrames`). A read of the bytes by thread `self` is an
**armed foreign read** (`Reg.armedForeign`) when, for one of its bytes:
* the byte's last write is another thread's, made while that thread had an activation of a defined
  function `f` live (`LocWrite.fns`), and
* `self` has an activation of the same `f` live whose first access to the byte was its own write
  (`LocFrame.armed`).

Such a read is `unsupported` (`locWhy`), at the end of the step, after every UB of the step
(`WithReg.noteLoc`, `Reg.doubts`, `Reg.settle`). The reader's own write then came before the other
thread's, whose activation of `f` overlapped the reader's; a local of `f` would read the reader's
write. No condition on the global or the function
remains: not linkage (LTO internalizes), type (GlobalOpt splits aggregates first), `norecurse`
(inferred by several routes), nor the accessor count (inlining merges accessors). A constant
global's block is never written, so it never fires.

**Updates** (`atomicrmw`, a `cmpxchg` that wrote) are accesses only (`WithReg.noteLoc`): an
update's read is never refused, its write arms no activation and is not the other thread's write,
as the claim reads them (`Bind/LocViol.lean`). GlobalOpt localizes no global that has such a user:
`GlobalStatus` takes it for an escape (`Transforms/Utils/GlobalStatus.cpp:183`) and GlobalOpt then
leaves the global alone (`Transforms/IPO/GlobalOpt.cpp:1657-1658`), and InstCombine at 23.1.6 turns
no update into a load or a store (`Transforms/InstCombine/InstCombineAtomicRMW.cpp:102-157`). An
update the run makes stays in the build, so its global is not localized. A `cmpxchg` that did not
write is a read.

**Kept globals** (`Module.locKept`, `IR/Syntax/LocKept.lean`) are not noted at all
(`WithReg.noteLoc`, `locKept`): no access to their bytes arms an activation, is a last write or is
refused. Module initialisation allocates them with `kept` (`initModule`, `CReq.allocGlobal`), and
the registry records their blocks then (`WithReg.noteKept`), before any thread runs. Such a global
has a use, in code the call graph and the control flow reach, on which `GlobalStatus` gives up
(`Transforms/Utils/GlobalStatus.cpp:64-192`), so GlobalOpt leaves it alone
(`Transforms/IPO/GlobalOpt.cpp:1657-1658`): a volatile access, an update, its address passed to the
thread library. The passes before GlobalOpt keep such a use once a run reaches it, under the
assumption R09's row names (`corpus/llvm-readings/README.md`). The claim reads the same exemption
from the guessing heap's kept mark (`KeptBlk`, `LocViolK`, `Bind/LocViol.lean`).

**Why it is sound**, under the registry's sequential consistency: in a localized run each load of
the local reads the last store of its activation, which a store of the same thread in the same
activation dominates (`isPointerValueDeadOnEntryToFunction`). Replayed on the source, the two runs
agree up to the first read whose last write is not the reader's own activation's; at that read the
two conditions above hold, so the source run ends `unsupported`. This assumes the passes invent no
store to a global on a path where the thread made none.

**Excess**: a read that LLVM cannot have changed is refused too: a global another function also
accesses, or one in another address space; a foreign write of the value the reader wrote; an armed
activation on a path where a load comes first on another run. Not refused: an activation whose first
access to the byte is a read (a counter under a lock, a flag a thread waits on), and writes from
functions not active on both threads (`main` writing while a worker reads). -/

/-- **An activation's first accesses to the bytes of globals' blocks** (section "Globals an
activation wrote first"): its function, and the runs `(block, offset, count, write)` it accessed
that held a byte it had not accessed before, latest first. A byte's first access is the oldest run
that holds it. -/
structure LocFrame where
  /-- The activation's function. -/
  fn : FnId
  /-- The runs, latest first: each with whether its access wrote. -/
  firsts : List (BlockId × Nat × Nat × Bool) := []
  deriving DecidableEq, Repr

namespace LocFrame

/-- The run `e` holds byte `y` of block `b`. -/
def runHolds (b : BlockId) (y : Nat) (e : BlockId × Nat × Nat × Bool) : Bool :=
  e.1 == b && e.2.1 ≤ y && y < e.2.1 + e.2.2.1

/-- **The activation is armed for byte `y` of block `b`**: its first access to the byte was its
own write. -/
def armed (fr : LocFrame) (b : BlockId) (y : Nat) : Bool :=
  ((fr.firsts.reverse.find? (runHolds b y)).map (·.2.2.2)).getD false

/-- **The access of `n` bytes at offset `x` of block `b` noted** (a write when `write`): the first
access of each byte the activation had not accessed yet. -/
def note (b : BlockId) (x n : Nat) (write : Bool) (fr : LocFrame) : LocFrame :=
  if (List.range n).all fun i => fr.firsts.any (runHolds b (x + i)) then fr
  else { fr with firsts := (b, x, n, write) :: fr.firsts }

/-- **The frames synced with the active functions** `active` (`St.active`, innermost first): the
frames from the bottom of the stack while their functions agree, then a fresh frame for each
activation above them. A machine step makes one call or one return, or only pops (unwinding,
`pthread_exit`; `IR/Concurrency/Thread.lean`, "Granularity"), so synced once per step
(`StG.regEnter`) and before each access (`WithReg.noteLoc`), the frames kept are exactly those of
the activations still live. -/
def sync (active : List FnId) (frames : List LocFrame) : List LocFrame :=
  let keep := ((active.reverse.zip frames.reverse).takeWhile fun (g, fr) => g == fr.fn).length
  (frames.reverse.take keep ++
    (active.reverse.drop keep).map fun g => ({ fn := g } : LocFrame)).reverse

/-- A fresh activation is armed for no byte. -/
@[simp] theorem armed_fresh (g : FnId) (b : BlockId) (y : Nat) :
    ({ fn := g } : LocFrame).armed b y = false := rfl

/-- A thread with no active function has no frame. -/
@[simp] theorem sync_nil (frames : List LocFrame) : sync [] frames = [] := by
  simp [sync]

end LocFrame

namespace Reg

/-- The last write to byte `y` of block `b` (`Reg.locLast`). -/
def locLastAt (r : Reg T) (b : BlockId) (y : Nat) : Option (LocWrite T) :=
  r.locLast.find? fun w => w.blk == b && w.off ≤ y && y < w.off + w.len

/-- **Thread `self`'s write of the bytes `[x, x + n)` of block `b` noted**, `fns` its active
functions: the last write of each of them; the older writes it covers whole are dropped. -/
def noteLocWrite (r : Reg T) (self : T) (fns : List FnId) (b : BlockId) (x n : Nat) : Reg T :=
  { r with locLast := { blk := b, off := x, len := n, thread := self, fns } ::
      r.locLast.filter fun w => !(w.blk == b && x ≤ w.off && w.off + w.len ≤ x + n) }

/-- **The armed foreign read** (section "Globals an activation wrote first"): thread `self`'s read
of the bytes `[x, x + n)` of block `b`, `frames` its live activations' (`LocFrame`), reads a byte
whose last write is another thread's, made in an activation of a function of which `self` has a
live activation armed for the byte. -/
def armedForeign [BEq T] (r : Reg T) (self : T) (frames : List LocFrame) (b : BlockId) (x n : Nat) :
    Bool :=
  (List.range n).any fun i =>
    match r.locLastAt b (x + i) with
    | some w => w.thread != self && frames.any fun fr => w.fns.contains fr.fn && fr.armed b (x + i)
    | none => false

/-- The verdict on an armed foreign read (`Reg.armedForeign`): LLVM may have made the global a
local of the function. -/
def locWhy : String :=
  "norecurse across threads: a read of a global's byte that this activation of a function wrote \
    first, last written by another thread inside an activation of the same function (GlobalOpt \
    may make the global a local of a norecurse function, GlobalOpt.cpp:1482-1489)"

/-- **A thread whose writes are the only ones never reads another's**: a run of one thread, or
before the first spawn, refuses no read. -/
theorem armedForeign_own [BEq T] [LawfulBEq T] {r : Reg T} {self : T}
    (h : ∀ w ∈ r.locLast, w.thread = self) (frames : List LocFrame) (b : BlockId) (x n : Nat) :
    r.armedForeign self frames b x n = false := by
  unfold armedForeign
  rw [List.any_eq_false]
  intro i _
  cases hw : r.locLastAt b (x + i) with
  | none => simp
  | some w =>
    have := h w (List.mem_of_find?_eq_some hw)
    simp [this]

end Reg

end LLVM2Lean.IR
