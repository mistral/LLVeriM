import LLVM2Lean.IR.Concurrency.ThreadReg
import FVM.Core.Iteration.Laws

/-!
# Conservative extension: a program that never spawns runs in the pool as it runs alone

FVM's fact that a pool of one thread has that thread's trace, instantiated on the LLVM machine
(`IR/Concurrency/Thread.lean`; docs: threads and GPU launches, "A program that never spawns"). Two
levels:

* **A module that does not spawn** (`Module.spawns = false`: it declares no `pthread_create`) is
  the pool program `Prog.ofSeq heapL (sstep cfg m) MemInst.kind` (`tprog_seq`), so the pool's
  generic `run_single` applies: **`runThreads_seq`**, its pool run, read as its one thread's
  (`Out.single`), is the sequential loop of `sstep` at the main thread's oracle `po.thr .root`, every
  event tagged with the main thread's id. `sstep` is the machine's step away from the thread library
  (`sstep_mach`), with the machine's own activation ids, `tagged` flag and end of the entry
  function; at a library call (a mutex, a condition variable, a guard of one-time initialisation,
  `pthread_self`, a join, `pthread_exit`) it runs the call as the main thread does in the pool. So
  a single-threaded C++ program whose function-local statics call `__cxa_guard_*` keeps its
  sequential behaviour, the guards defined on one thread.
* **A module that declares no thread-library function** (`Module.threaded = false`) is the LLVM
  machine exactly: no call is a library call (`threadCallAt?_eq_none`), so the loop of `sstep`
  runs the machine (`iter_sstep_mach`: a lockstep simulation, `iter_sim`, relating `.mach s` to
  `s`; `iter_sstep_init`: from the main thread's start, the setup then the machine on the entry
  call above the start frame; `iter_sstep_entrySetup`: with `entrySetup`, `initModule` then the
  call of the entry function, the run `IR.run` makes before it turns an escaping exception into
  `trap`). **`runThreads_single`** (and `runSetup_single`, from any setup, as the interpreter's):
  the pool run of such a module is that sequential run, the same trace, finite or infinite, the
  same result or outcome, the same final state.
* **Over the registry of live rooted activations** (`tprogR`, docs: threads and GPU launches,
  "Activations across threads"), the same two (`runThreadsR_seq`, `runThreadsR_single`): in a module
  that does not spawn the step is `sstep` (`tprogR_seq`), over the heap with the registry from the
  empty one (`sR0`), which no step publishes to, so whose hooks are the whole memory's
  (`WithReg.OwnOnly`, `sR0_ownOnly`). The sequential lemmas hold over any heap (`iter_sstepG_mach`,
  `iter_sstepG_init`, `iter_sstepG_entrySetup`).
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races LLVM2Lean.IR.MemInst Lean.Order
variable {w : Who}

section Generic

variable {H : Type} [LShared H]

/-- From a machine state, in a module that declares no thread-library function, the sequential
step on the thread control runs the machine, over any heap. -/
theorem iter_sstepG_mach (cfg : SemCfg) (m : Module) (hm : m.threaded = false)
    (s : MState CallTarget CallFrame Ret) :
    iter (sstep (H := H) cfg m) (.mach s) = runM (sem cfg m) s := by
  unfold runM
  refine iter_sim (fun c s => c = TCtlG.mach s) (sstep cfg m) (mstep (sem cfg m)) ?_ _ _ rfl
  rintro _ s rfl
  let g : MState CallTarget CallFrame Ret →
      {p : TCtlG H × MState CallTarget CallFrame Ret // p.1 = TCtlG.mach p.2} :=
    fun s' => ⟨(.mach s', s'), rfl⟩
  refine ⟨Sum.map g id <$> mstep (sem cfg m) s, ?_, ?_⟩
  · rw [sstep_mach (H := H) cfg m (threadCallAt?_eq_none hm s), Functor.map_map]
    congr 1; funext x; cases x <;> rfl
  · rw [Functor.map_map]
    conv => lhs; rw [← id_map (mstep (sem cfg m) s)]
    congr 1; funext x; cases x <;> rfl

/-- From the main thread's start (`hw`: the main thread's step), the sequential step runs the
setup, then the machine on the entry call above the start frame, over any heap. -/
theorem iter_sstepG_init (cfg : SemCfg) (m : Module) (hm : m.threaded = false)
    (setup : MG H CallTarget) (hw : Who.tid = Tid.root := by rfl) :
    iter (sstep cfg m) (.init setup) =
      (setup >>= fun c => runM (sem cfg m) (.call c rootStack)) := by
  rw [iter_unfold]
  simp only [sstep, initStep, ite_eq_left hw, bind_map_left, bind_assoc, pure_bind, kont_inl,
    iter_sstepG_mach (H := H) cfg m hm]

/-- With `entrySetup`: initialise the module, then the machine on the call of `f`, over any heap. -/
theorem iter_sstepG_entrySetup (cfg : SemCfg) (m : Module) (hm : m.threaded = false) (f : FnId)
    (args : List Val) :
    haveI : Who := Who.main
    iter (sstep (H := H) cfg m) (.init (entrySetup m f args)) =
      (initModule m >>= fun _ => runM (sem cfg m) (.call { code := .fn f, args } rootStack)) := by
  rw [iter_sstepG_init (H := H) cfg m hm]
  simp only [entrySetup, bind_assoc, pure_bind]

end Generic

/-- From a machine state, in a module that declares no thread-library function, the sequential
step on the thread control runs the machine. -/
theorem iter_sstep_mach (cfg : SemCfg) (m : Module) (hm : m.threaded = false)
    (s : MState CallTarget CallFrame Ret) :
    iter (sstep cfg m) (.mach s) = runM (sem cfg m) s :=
  iter_sstepG_mach cfg m hm s

/-- From the main thread's start, the sequential step runs the setup, then the machine on the
entry call above the start frame. -/
theorem iter_sstep_init (cfg : SemCfg) (m : Module) (hm : m.threaded = false)
    (setup : M CallTarget) (hw : Who.tid = Tid.root := by rfl) :
    iter (sstep cfg m) (.init setup) =
      (setup >>= fun c => runM (sem cfg m) (.call c rootStack)) :=
  iter_sstepG_init cfg m hm setup hw

/-- With `entrySetup`: initialise the module, then the machine on the call of `f`. -/
theorem iter_sstep_entrySetup (cfg : SemCfg) (m : Module) (hm : m.threaded = false) (f : FnId)
    (args : List Val) :
    haveI : Who := Who.main
    iter (sstep cfg m) (.init (entrySetup m f args)) =
      (initModule m >>= fun _ => runM (sem cfg m) (.call { code := .fn f, args } rootStack)) :=
  iter_sstepG_entrySetup cfg m hm f args

/-- **A module that never spawns runs in the pool as its one thread**: in a module that does not
declare `pthread_create`, the pool run from the main thread's start is the sequential loop of
`sstep` (the machine, with the thread library on one thread) at the main thread's oracle, event for
event, each tagged with the main thread's id, to the same end: result or outcome, final state, or divergence
with the same stream. -/
theorem runThreads_seq (cfg : SemCfg) (m : Module) (hm : m.spawns = false) (f : FnId)
    (args : List Val) (po : POrc) :
    haveI : Who := Who.main
    Out.single (tprog cfg m) <$> runThreads cfg m f args po =
      some <$> T.mapEv (tag0 (M := Empty))
        ((iter (sstep cfg m) (.init (entrySetup m f args))).run (po.thr .root)
          { mem := Mem.empty }) := by
  unfold runThreads threadsInit
  rw [tprog_seq cfg m hm]
  exact run_single heapL (haveI : Who := Who.main; sstep cfg m) po _ (.init (entrySetup m f args))
    MemInst.kind

/-- **Conservative extension on the LLVM machine**: in a module that declares no thread-library
function, the pool run from the main thread's start is the sequential run (`initModule`, then the
machine on the entry call above the start frame) at the main thread's oracle, event for event,
each tagged with the main thread's id, to the same end: result or outcome, final state, or divergence with
the same stream. -/
theorem runThreads_single (cfg : SemCfg) (m : Module) (hm : m.threaded = false) (f : FnId)
    (args : List Val) (po : POrc) :
    haveI : Who := Who.main
    Out.single (tprog cfg m) <$> runThreads cfg m f args po =
      some <$> T.mapEv (tag0 (M := Empty))
        ((initModule m >>= fun _ => runM (sem cfg m) (.call { code := .fn f, args } rootStack)).run
          (po.thr .root) { mem := Mem.empty }) := by
  rw [← iter_sstep_entrySetup cfg m hm]
  exact runThreads_seq cfg m (Module.spawns_eq_false hm) f args po

/-- The same from any setup: the pool runs the setup, then the machine. -/
theorem runSetup_single (cfg : SemCfg) (m : Module) (hm : m.threaded = false)
    (setup : M CallTarget) (po : POrc) :
    haveI : Who := Who.main
    Out.single (tprog cfg m) <$> Concurrency.run (tprog cfg m) po (threadsInit setup) =
      some <$> T.mapEv (tag0 (M := Empty))
        ((setup >>= fun c => runM (sem cfg m) (.call c rootStack)).run
          (po.thr .root) { mem := Mem.empty }) := by
  rw [← iter_sstep_init cfg m hm]
  unfold threadsInit
  rw [tprog_seq cfg m (Module.spawns_eq_false hm)]
  exact run_single heapL (haveI : Who := Who.main; sstep cfg m) po _ (.init setup) MemInst.kind

/-- The same from any machine state of the main thread: the pool runs as the machine. -/
theorem tprog_single_mach (cfg : SemCfg) (m : Module) (hm : m.threaded = false) (po : POrc)
    (s : St) (ms : MState CallTarget CallFrame Ret) :
    haveI : Who := Who.main
    Out.single (tprog cfg m) <$>
        Concurrency.run (tprog cfg m) po (Cfg.init (heapL.get s) s (.mach ms)) =
      some <$> T.mapEv (tag0 (M := Empty)) ((runM (sem cfg m) ms).run (po.thr .root) s) := by
  rw [← iter_sstep_mach cfg m hm, tprog_seq cfg m (Module.spawns_eq_false hm)]
  exact run_single heapL (haveI : Who := Who.main; sstep cfg m) po s (.mach ms) MemInst.kind

/-! ## Over the registry of live rooted activations

(docs: threads and GPU launches, "Activations across threads") -/

/-- The main thread's initial state over the registry: the empty memory, the empty registry. -/
def sR0 : StG RMem := { mem := { base := Mem.empty, self := .root, ownFrames := false } }

/-- **In a module that does not spawn, the program over the registry is the sequential one**: its
step is `sstep` (`rstep`), which publishes nothing. -/
theorem tprogR_seq (cfg : SemCfg) (m : Module) (hm : m.spawns = false) :
    tprogR (H := Mem) cfg m = Prog.ofSeq shLens (haveI : Who := Who.main; sstep cfg m) MemInst.kind := by
  have : rstep (H := Mem) cfg m = fun _ c => haveI : Who := Who.main; Next.ofSum <$> sstep cfg m c := by
    funext i c; simp [rstep, hm]
  simp only [tprogR, Prog.ofSeq, this]
  rfl

/-- **A module that never spawns runs over the registry as its one thread** (`runThreads_seq`):
the pool run over the registry from the main thread's start is the sequential loop of `sstep`
over the heap with the registry, which no step publishes to (`rstep`), so whose hooks are the
whole memory's (`WithReg.OwnOnly`: `WithReg.checkEffect_own`, `checkFree_own`, `popFrame_own`). -/
theorem runThreadsR_seq (cfg : SemCfg) (m : Module) (hm : m.spawns = false) (f : FnId)
    (args : List Val) (po : POrc) :
    haveI : Who := Who.main
    Out.single (tprogR cfg m) <$> runThreadsR cfg m f args po =
      some <$> T.mapEv (tag0 (M := Empty))
        ((iter (sstep cfg m) (.init (entrySetup m f args))).run (po.thr .root) sR0) := by
  unfold runThreadsR threadsInitR
  rw [tprogR_seq cfg m hm, hm]
  exact run_single shLens (haveI : Who := Who.main; sstep cfg m) po sR0 (.init (entrySetup m f args))
    MemInst.kind

/-- **A module without the thread library runs over the registry as its sequential run** (as
`runThreads_single`, over the heap with the registry: that this run is the one over `Mem` is not
proved): in a module that declares no thread-library function, the pool run over the registry is
the sequential run, `initModule` then the machine on the entry call, over the heap with the
registry from the empty one. -/
theorem runThreadsR_single (cfg : SemCfg) (m : Module) (hm : m.threaded = false) (f : FnId)
    (args : List Val) (po : POrc) :
    haveI : Who := Who.main
    Out.single (tprogR cfg m) <$> runThreadsR cfg m f args po =
      some <$> T.mapEv (tag0 (M := Empty))
        ((initModule m >>= fun _ => runM (sem cfg m) (.call { code := .fn f, args } rootStack)).run
          (po.thr .root) sR0) := by
  rw [← iter_sstepG_entrySetup cfg m hm]
  exact runThreadsR_seq cfg m (Module.spawns_eq_false hm) f args po

/-- The initial state over the registry has no other thread's entry: the hooks are the whole
memory's (`WithReg.OwnOnly`). -/
theorem sR0_ownOnly : WithReg.OwnOnly sR0.mem := WithReg.ownOnly_empty _ _

end LLVM2Lean.IR
