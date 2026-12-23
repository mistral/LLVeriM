import LLVM2Lean.Tests.IR.Progress.Puts
import LLVM2Lean.Tests.IR.Concurrency.Thread
import LLVM2Lean.IR.Concurrency.ThreadSingle

/-!
# Tests of the conservative extension (`LLVM2Lean/IR/Concurrency/ThreadSingle.lean`)

* `runThreads_single` applied to `putsLoop` (`LLVM2Lean/Tests/IR/Progress/Puts.lean`): a global
  (`initModule`), a declaration that is not a thread-library function (`puts`, a built-in that
  emits events) and a loop that runs forever, so the pool run is the sequential one through module
  initialisation, events and divergence (`putsLoop_pool`);
* `runThreads_seq` applied to `putsLoopGuarded`, the same module declaring the C++ guard functions
  and a mutex, as a single-threaded C++ program's function-local statics do: it does not spawn
  (`putsLoopGuarded_noSpawn`), so its pool run is its one sequential thread's
  (`putsLoopGuarded_pool`), and as it calls none of them that thread runs the machine
  (`sstep_mach`);
* the same two over the registry of live rooted activations (`runThreadsR_single`,
  `runThreadsR_seq`: `putsLoop_poolR`, `putsLoopGuarded_poolR`);
* executable checks at the zero oracle and under several schedules: a program without threads
  prints and returns in the pool as in the reference run (`runAt`); declaring a thread-library
  function other than `pthread_create` changes nothing; declaring `pthread_create` makes the main
  thread's return the process's `exit` (`Thread.lean`'s end of the process).
-/

namespace LLVM2Lean.Tests.IR.Concurrency.ThreadSingle

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races
open LLVM2Lean.Tests.IR.Progress.Puts LLVM2Lean.Tests.IR.Concurrency.Thread
/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

theorem putsLoop_unthreaded : putsLoop.threaded = false := by decide

/-- **The pool runs `putsLoop` as the sequential machine**, at every pool oracle: the module's
initialisation and the `puts` loop at the main thread's oracle, each event tagged with thread
`0`. -/
theorem putsLoop_pool (po : POrc) :
    Out.single (tprog {} putsLoop) <$> runThreads {} putsLoop 0 [] po =
      some <$> T.mapEv (tag0 (M := Empty))
        ((initModule putsLoop >>= fun _ =>
          runM (sem {} putsLoop) (.call { code := .fn 0, args := [] } rootStack)).run
            (po.thr .root) { mem := Mem.empty }) :=
  runThreads_single {} putsLoop putsLoop_unthreaded 0 [] po

/-- `putsLoop` declaring `__cxa_guard_acquire`, `__cxa_guard_release` and `pthread_mutex_lock`. -/
def putsLoopGuarded : Module :=
  { putsLoop with decls := putsLoop.decls ++ #[
      { name := "__cxa_guard_acquire", ty := ThreadFn.guardAcquire.ty },
      { name := "__cxa_guard_release", ty := ThreadFn.guardRelease.ty },
      { name := "pthread_mutex_lock", ty := ThreadFn.mutexLock.ty }] }

theorem putsLoopGuarded_threaded : putsLoopGuarded.threaded = true := by decide

theorem putsLoopGuarded_noSpawn : putsLoopGuarded.spawns = false := by decide

/-- **The pool runs `putsLoopGuarded` as its one sequential thread**, at every pool oracle. -/
theorem putsLoopGuarded_pool (po : POrc) :
    Out.single (tprog {} putsLoopGuarded) <$> runThreads {} putsLoopGuarded 0 [] po =
      some <$> T.mapEv (tag0 (M := Empty))
        ((FVM.iter (sstep {} putsLoopGuarded) (.init (entrySetup putsLoopGuarded 0 []))).run
          (po.thr .root) { mem := Mem.empty }) :=
  runThreads_seq {} putsLoopGuarded putsLoopGuarded_noSpawn 0 [] po

/-! ## Over the registry of live rooted activations

(`tprogR`, docs: threads and GPU launches, "Activations across threads") -/

/-- **Over the registry, the pool runs `putsLoop` as the sequential machine**
(`runThreadsR_single`), from the empty memory and registry (`sR0`). -/
theorem putsLoop_poolR (po : POrc) :
    Out.single (tprogR {} putsLoop) <$> runThreadsR {} putsLoop 0 [] po =
      some <$> T.mapEv (tag0 (M := Empty))
        ((initModule putsLoop >>= fun _ =>
          runM (sem {} putsLoop) (.call { code := .fn 0, args := [] } rootStack)).run
            (po.thr .root) sR0) :=
  runThreadsR_single {} putsLoop putsLoop_unthreaded 0 [] po

/-- **Over the registry, the pool runs `putsLoopGuarded` as its one sequential thread**
(`runThreadsR_seq`): the step is `sstep`, which publishes nothing. -/
theorem putsLoopGuarded_poolR (po : POrc) :
    Out.single (tprogR {} putsLoopGuarded) <$> runThreadsR {} putsLoopGuarded 0 [] po =
      some <$> T.mapEv (tag0 (M := Empty))
        ((FVM.iter (sstep {} putsLoopGuarded) (.init (entrySetup putsLoopGuarded 0 []))).run
          (po.thr .root) sR0) :=
  runThreadsR_seq {} putsLoopGuarded putsLoopGuarded_noSpawn 0 [] po

/-! ## Executable checks -/

/-- The reference run of `main` (`runAt`), described as `Thread.describe` describes a pool run:
the output, then `ret v` or the outcome. -/
def runRef (src : String) : String :=
  match (do
    let m ← elaborateText src
    m.wf
    let some f := m.funcs.findIdx? (·.name == "main") | throw "no main"
    pure (m, f) : Except String (Module × FnId)) with
  | .error e => s!"error: {e}"
  | .ok (m, f) =>
    match runAt {} m f [] with
    | .ret l (r, _) =>
      let out := l.filterMap fun
        | .out 1 bs => some (String.ofList (bs.map fun b => Char.ofNat b.toNat))
        | _ => none
      String.join out ++ match r with
        | .ok (.ret (.int 32 (.val x))) => s!"ret {x.toNat}"
        | .ok _ => "ret other"
        | .error (.exit c) => s!"exit {c.toNat}"
        | .error e => s!"{repr e}"
    | .div _ => "diverges"

/-- The pool run read as the main thread's: `ret v` for a thread that finished. -/
def runPoolSeq (src : String) (sched : Nat → Nat := fun _ => 0) : String :=
  match (do
    let m ← elaborateText src
    m.wf
    let some f := m.funcs.findIdx? (·.name == "main") | throw "no main"
    pure (m, f) : Except String (Module × FnId)) with
  | .error e => s!"error: {e}"
  | .ok (m, f) =>
    match runThreads {} m f [] (porc sched) with
    | .ret l (r, k) =>
      let out := l.filterMap fun
        | (_, .ev (.out 1 bs)) => some (String.ofList (bs.map fun b => Char.ofNat b.toNat))
        | _ => none
      String.join out ++ match r, k.thr with
        | .ok (), [{ status := .done (.ret (.int 32 (.val x))), .. }] => s!"ret {x.toNat}"
        | .ok (), _ => "stop other"
        | .error (_, .err (.exit c)), _ => s!"exit {c.toNat}"
        | .error (_, .err e), _ => s!"{repr e}"
        | .error (_, .join t _), _ => s!"join fault {t.enc}"
        | .error (_, .bar b _), _ => s!"barrier fault {b.enc}"
    | .div _ => "diverges"

def seqProg : String := "
@g = global i32 6
@.s = private constant [4 x i8] c\"hi!\\00\"
declare i32 @puts(ptr)
define i32 @main() {
  %v = load i32, ptr @g
  %w = mul i32 %v, 7
  store i32 %w, ptr @g
  %r = call i32 @puts(ptr @.s)
  %x = load i32, ptr @g
  ret i32 %x
}"

#guard runRef seqProg == "hi!\nret 42"
#guard runPoolSeq seqProg == "hi!\nret 42"
#guard runPoolSeq seqProg (fun n => n) == "hi!\nret 42"

/-- The same program declaring `pthread_self` (never called): it does not spawn, so it runs as the
sequential run does, `main`'s return included. -/
def seqProgThreaded : String := seqProg ++ "
declare i64 @pthread_self()"

#guard runPoolSeq seqProgThreaded == "hi!\nret 42"
#guard runPoolSeq seqProgThreaded (fun n => n) == "hi!\nret 42"

/-- Declaring `pthread_create` (never called): the main thread's return ends the process,
`exit 42`. -/
def seqProgSpawns : String := seqProg ++ "
declare i32 @pthread_create(ptr, ptr, ptr, ptr)"

#guard runPoolSeq seqProgSpawns == "hi!\nexit 42"

end LLVM2Lean.Tests.IR.Concurrency.ThreadSingle
