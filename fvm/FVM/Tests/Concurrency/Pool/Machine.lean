import FVM.Libraries.Concurrency.Pool.Machine

/-!
# Tests of `FVM.Libraries.Concurrency.Pool.Machine`

A toy language given by its frame semantics, made a pool program by `ThreadSem.ofFrame`. A
function is a countdown (`count n` emits `n` down to `0` and returns their sum, calling itself) or a
sequence of calls whose results it sums (`seq`). Two calls are requests the pool implements:
`spawn n` starts a thread running `count n` and returns the code of its id; `join k` waits for the
thread whose id has the code `k` and returns its result. The interception sees a call state of
either and asks the pool; the answer returns into the suspended frame (`MState.ret`).

- With threads: a main that spawns a countdown, counts down itself, and joins the child, run by the
  pool (`#guard`).
- Without requests: the pool of one thread runs as the machine (`run_machine`, `run_call`, on the
  instance and on computed runs), and a step's events are the machine step's
  (`events_step_mach_plain`).
-/

namespace FVM.Tests.Concurrency.Pool.Machine

open FVM FVM.Memory FVM.Concurrency

/-- The toy's calls: the two functions, and the two requests the pool implements. -/
inductive Call where
  | count (n : Nat)
  | seq (cs : List Call)
  | spawn (n : Nat)
  | join (k : Nat)

/-- The toy's frames: a countdown at `n`, at program point `pc`, with the callee's result `acc`;
or a sequence of the calls left, with the sum so far. -/
inductive Fr where
  | count (n pc acc : Nat)
  | seq (cs : List Call) (acc : Nat)

/-- The toy's monad: errors are strings, the state is empty, events are numbers. -/
abbrev TM := SemM String Unit Nat

/-- **The toy's frame semantics**: call-free, loop-free primitives; a call is `fstep`'s
`.inr (.inr (c, susp))`. A request reaches `init` only when it is not intercepted. -/
def F : FrameSem TM Call Fr Nat where
  init
    | .count n => pure (.count n 0 0)
    | .seq cs => pure (.seq cs 0)
    | _ => throw "a request the pool does not implement"
  fstep
    | .count n 0 acc => do SemM.emit n; pure (.inl (.count n 1 acc))
    | .count n 1 acc =>
      pure (if n = 0 then .inr (.inl 0) else .inr (.inr (.count (n - 1), .count n 2 acc)))
    | .count n _ acc => pure (.inr (.inl (acc + n)))
    | .seq [] acc => pure (.inr (.inl acc))
    | .seq (c :: cs) acc => pure (.inr (.inr (c, .seq cs acc)))
  resume
    | .count n _ _, r => pure (.inl (.count n 2 r))
    | .seq cs acc, r => pure (.inl (.seq cs (acc + r)))

/-- The interception: a call of `spawn` or `join`, with the suspended frames. -/
def req : MState Call Fr Nat → Option (Call × List Fr)
  | .call (.spawn n) st => some (.spawn n, st)
  | .call (.join k) st => some (.join k, st)
  | _ => none

/-- The step at a request: a spawn of a thread running `count n`, answered with the code of its id;
a join of the thread whose id has the code `k`, answered with its result. -/
def call (_ : Tid) : Call × List Fr → TM (Next Unit Unit (MState Call Fr Nat) Nat)
  | (.spawn n, st) => do
    let s ← get
    pure (.spawn (.call (.count n) []) s fun i => .ret i.enc st)
  | (.join k, st) => pure (.block (.join (Tid.dec k) fun r => .ret r st))
  | _ => throw "not a request"

/-- The toy's threads. -/
def threads :
    ThreadSem Unit Unit String Nat Call Fr Nat (MState Call Fr Nat) (Call × List Fr) Nat :=
  ThreadSem.ofFrame F req call

/-- The toy's pool program. -/
def prog : Prog Unit Unit String Nat (MState Call Fr Nat) Nat Unit :=
  threads.prog (Lens.self Unit)

/-- The pool's oracle: every thread reads zeros; the scheduler picks the first ready thread. -/
def po : POrc := ⟨fun _ => Orc.zero, fun _ => 0⟩

/-! ## With threads -/

/-- The child's id's code: the main thread's first child. -/
def kid : Nat := (Tid.root.child 0).enc

/-- A main that spawns `count 2`, counts down from `1` itself, and joins the child. -/
def main : MState Call Fr Nat := .call (.seq [.spawn 2, .count 1, .join kid]) []

/-- The pool's run of `main`: each thread's own events and end. -/
def poolRun : Option (List Nat × List Nat × List (Option Nat)) :=
  match run prog po (Cfg.init () () main) with
  | .ret l (.ok (), k) => some (ownProj .root l, ownProj (Tid.root.child 0) l,
      k.thr.map fun th => match th.status with
        | .done r => some r
        | _ => none)
  | _ => none

-- the main thread counts down from `1`, the child from `2`; the main thread's result is the
-- child's id's code, plus its own countdown's sum `1`, plus the joined child's sum `3`
#guard poolRun = some ([1, 0], [2, 1, 0], [some (kid + 4), some 3])

/-! ## Without requests -/

/-- The toy without threads: nothing is intercepted. -/
def solo : ThreadSem Unit Unit String Nat Call Fr Nat (MState Call Fr Nat) (Call × List Fr) Nat :=
  ThreadSem.ofFrame F (fun _ => none) call

theorem solo_plain : solo.Plain := ThreadSem.ofFrame_plain _ _ _

theorem solo_noReq : solo.NoReq := fun _ => rfl

/-- **Conservative extension** on the toy: the pool of one thread runs as the machine. -/
example (po : POrc) (ms : MState Call Fr Nat) :
    Out.single (solo.prog (M := Unit) (Lens.self Unit)) <$>
        run (solo.prog (Lens.self Unit)) po (Cfg.init () () (solo.mach ms)) =
      some <$> T.mapEv (tag0 (M := Unit)) ((runM F ms).run (po.thr .root) ()) :=
  ThreadSem.run_machine solo_plain solo_noReq _ _ (fun _ _ => rfl) _ po () ms

/-- From a call: the pool of one thread runs as the big-step call. -/
example (po : POrc) (c : Call) :
    Out.single (solo.prog (M := Unit) (Lens.self Unit)) <$>
        run (solo.prog (Lens.self Unit)) po (Cfg.init () () (solo.mach (.call c []))) =
      some <$> T.mapEv (tag0 (M := Unit)) ((callBig F c).run (po.thr .root) ()) :=
  ThreadSem.run_call solo_plain solo_noReq _ _ (fun _ _ => rfl) _ po () c

/-- **A step's events are the machine step's**, at any state the toy does not intercept. -/
example (t : Tid) (s : MState Call Fr Nat) (h : req s = none) (o : Orc) :
    ((threads.step t (threads.mach s)).run o ()).events = ((mstep F s).run o ()).events :=
  ThreadSem.events_step_mach_plain (ts := threads) (ThreadSem.ofFrame_plain _ _ _) t h o ()

/-- The pool's run of a program of one thread, read as the thread's. -/
def soloPool (ms : MState Call Fr Nat) : Option (List Nat × Option Nat) :=
  match run (solo.prog (M := Unit) (Lens.self Unit)) po (Cfg.init () () ms) with
  | .ret l (.ok (), k) => some (ownProj .root l, match k.thr with
      | [th] => match th.status with
        | .done r => some r
        | _ => none
      | _ => none)
  | _ => none

/-- The machine's run, alone. -/
def soloMach (ms : MState Call Fr Nat) : Option (List Nat × Option Nat) :=
  match (runM F ms).run Orc.zero () with
  | .ret l (.ok r, _) => some (l, some r)
  | _ => none

#guard soloPool (.call (.seq [.count 2, .count 1]) []) = some ([2, 1, 0, 1, 0], some 4)
#guard soloPool (.call (.seq [.count 2, .count 1]) []) =
  soloMach (.call (.seq [.count 2, .count 1]) [])

end FVM.Tests.Concurrency.Pool.Machine
