import LLVM2Lean.IR.Concurrency.ThreadReg

/-!
# The executable pool run of LLVM threads

(docs: fidelity, "Executable runs and their speed"; threads and GPU launches, "The machine as a pool
program")

**The executable run of a pool program** is the pool layer's (`runExec`,
`FVM/Libraries/Concurrency/Pool/Run.lean`): the Core's fuelled loop (`Exec.loop`, tail-recursive)
over the pool's step, so a run that finishes within its fuel is the pool's run (`runExec_done`), and
so reachable under the interleaving it took (`runExec_sound`).

**LLVM's instances.** The interpreter runs a threaded module in the pool over the registry of live
rooted activations (`runPoolRN`, `tprogR`, `IR/Concurrency/ThreadReg.lean`, docs: threads and GPU
launches, "Activations across threads"); the pool without the registry is `runPoolN` (`tprog`,
`IR/Concurrency/Thread.lean`). The thread steps are LLVM
machine steps, which never diverge (`sem_total`, docs: what LLVM2Lean takes from FVM, "Each frame
step terminates"), so `Halt.stuck` does not occur. An exit ends the run under both post-UB rules
(`runPoolN_exit_arb`). The schedule is a seed's (`POrc.ofSeed`, `schedOf`, the pool's layer,
`FVM/Libraries/Concurrency/Pool/Basic.lean`).
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races

/-- The pool's state between two steps: the pool step index and the configuration. -/
abbrev PCfg := Nat × Cfg St Heap Event TCtl Ret

/-- How a pool run ends (`Out`). -/
abbrev POut := Out St Heap Outcome Event TCtl Ret

/-- **The executable pool run** of LLVM threads (`runExec` of `tprog`). -/
def runPoolN (cfg : SemCfg) (m : Module) (po : POrc) (fuel : Nat)
    (k : Cfg St Heap Event TCtl Ret) : Exec.Halt (Ev Event Empty) PCfg POut :=
  runExec (tprog cfg m) po fuel k

/-- **A pool run that finishes within its fuel is the pool's run** (`runExec_done`). -/
theorem runPoolN_done (cfg : SemCfg) (m : Module) (po : POrc) (fuel : Nat)
    (k : Cfg St Heap Event TCtl Ret) {out : Array (Ev Event Empty)} {y : POut}
    (h : runPoolN cfg m po fuel k = .done out y) :
    Concurrency.run (tprog cfg m) po k = .ret out.toList y :=
  runExec_done (tprog cfg m) po fuel k h

/-- **A finished pool run is reachable** (`runExec_sound`). -/
theorem runPoolN_sound (cfg : SemCfg) (m : Module) (po : POrc) (fuel : Nat)
    (k : Cfg St Heap Event TCtl Ret) {out : Array (Ev Event Empty)} {y : POut}
    (h : runPoolN cfg m po fuel k = .done out y) :
    StepResultSound (tprog cfg m) po k [] out.toList (.inr y) :=
  runExec_sound (tprog cfg m) po fuel k h

/-- **An executed run that ends in the process's end is a run of arbitrary continuation**, and every
such run ends in its exit (`tprog_exit_ends`): the interpreter's run, which stops at the exit, is
the run under both post-UB rules. -/
theorem runPoolN_exit_arb (cfg : SemCfg) (m : Module) (po : POrc) (fuel : Nat)
    (k : Cfg St Heap Event TCtl Ret) {out : Array (Ev Event Empty)} {i : Tid}
    {c : BitVec 32} {k' : Cfg St Heap Event TCtl Ret}
    (h : runPoolN cfg m po fuel k = .done out (.error (i, .err (.exit c)), k')) :
    PostUB.FaultRun .arb (tprog cfg m) po k out.toList i (.err (.exit c)) := by
  obtain ⟨k₁, l₁, l₂, hr, he, hl⟩ := runPoolN_sound cfg m po fuel k h
  exact stop_arb ⟨l₁, k₁, l₂, k', hr, he, by simpa using hl⟩

/-! ## Over the registry of live rooted activations -/

/-- The pool's state between two steps, over the registry (`tprogR`). -/
abbrev PCfgR := Nat × Cfg (StG RMem) (Heap × Reg Tid) Event (TCtlG RMem) Ret

/-- How a pool run over the registry ends (`Out`). -/
abbrev POutR := Out (StG RMem) (Heap × Reg Tid) Outcome Event (TCtlG RMem) Ret

/-- **The executable pool run over the registry** (`runExec` of `tprogR`, docs: threads and GPU
launches, "Activations across threads"). -/
def runPoolRN (cfg : SemCfg) (m : Module) (po : POrc) (fuel : Nat)
    (k : Cfg (StG RMem) (Heap × Reg Tid) Event (TCtlG RMem) Ret) :
    Exec.Halt (Ev Event Empty) PCfgR POutR :=
  runExec (tprogR cfg m) po fuel k

/-- **A pool run over the registry that finishes within its fuel is the pool's run**
(`runExec_done`). -/
theorem runPoolRN_done (cfg : SemCfg) (m : Module) (po : POrc) (fuel : Nat)
    (k : Cfg (StG RMem) (Heap × Reg Tid) Event (TCtlG RMem) Ret) {out : Array (Ev Event Empty)}
    {y : POutR} (h : runPoolRN cfg m po fuel k = .done out y) :
    Concurrency.run (tprogR cfg m) po k = .ret out.toList y :=
  runExec_done (tprogR (H := Mem) cfg m) po fuel k h

/-- **A finished pool run over the registry is reachable** (`runExec_sound`). -/
theorem runPoolRN_sound (cfg : SemCfg) (m : Module) (po : POrc) (fuel : Nat)
    (k : Cfg (StG RMem) (Heap × Reg Tid) Event (TCtlG RMem) Ret) {out : Array (Ev Event Empty)}
    {y : POutR} (h : runPoolRN cfg m po fuel k = .done out y) :
    StepResultSound (tprogR cfg m) po k [] out.toList (.inr y) :=
  runExec_sound (tprogR (H := Mem) cfg m) po fuel k h

/-! ### A wait nothing can end

In a module that does not spawn, the pool's one thread runs the sequential step (`sstep`), which
keeps a blocking primitive's block as the control `TCtlG.wait p k` and steps it again until `p`
holds of the heap. No other thread exists or will (`Module.spawns`), and the wait's step only reads
the heap, so once `p` fails every later step finds the same configuration: the run never ends. That
is the semantics' verdict, the sequential loop's divergence (`runThreads_seq`), and the driver below
reads it as the pool's stop where no thread can move, a deadlock, so that the interpreter and the
tests end such a run with the pool's answer instead of spending their fuel on it. -/

/-- **A lone wait**: the configuration's only thread runs a wait (`TCtlG.wait`) whose predicate
fails of the shared heap, so no later step of the run changes anything. -/
def loneWait {H : Type} [LShared H] {σ E R : Type} (k : Cfg σ (LShared.Sh H) E (TCtlG H) R) : Bool :=
  match k.thr with
  | [th] =>
    match th.status with
    | .run (.wait p _) => !p k.mem
    | _ => false
  | _ => false

/-- **The executable pool run that stops at a lone wait** (`lone`): `runExec`'s fuelled loop, one
pool step at a time, over the step that ends a configuration `lone` holds of as the pool ends a run
where no thread can move, `(.ok (), k)`, before its step. That end is the driver's reading of a run
that never ends, not an end of the pool's run, so `runExec_done` does not cover it; every other end
is `runExec`'s. -/
def runExecLone {σ μ ε E C R M : Type} (p : Prog σ μ ε E C R M) (po : POrc)
    (lone : Cfg σ μ E C R → Bool) (fuel : Nat) (k : Cfg σ μ E C R) :
    Exec.Halt (Ev E M) (Nat × Cfg σ μ E C R) (Out σ μ ε E C R) :=
  (Exec.loop (fun (x : Nat × Cfg σ μ E C R) =>
      if lone x.2 then
        (T.ret [] (.inr (Except.ok (), x.2)) : T (Ev E M) ((Nat × Cfg σ μ E C R) ⊕ Out σ μ ε E C R))
      else poolStep p po x)
    (fun _ => ()) (fun _ _ _ => ()) fuel #[] () (0, k)).1

/-- **The interpreter's pool run** (`runPoolN`), stopping at a lone wait (`loneWait`). -/
def runPoolNL (cfg : SemCfg) (m : Module) (po : POrc) (fuel : Nat)
    (k : Cfg St Heap Event TCtl Ret) : Exec.Halt (Ev Event Empty) PCfg POut :=
  runExecLone (tprog cfg m) po (loneWait (H := Mem)) fuel k

/-- **The interpreter's pool run over the registry** (`runPoolRN`), stopping at a lone wait
(`loneWait`). -/
def runPoolRNL (cfg : SemCfg) (m : Module) (po : POrc) (fuel : Nat)
    (k : Cfg (StG RMem) (Heap × Reg Tid) Event (TCtlG RMem) Ret) :
    Exec.Halt (Ev Event Empty) PCfgR POutR :=
  runExecLone (tprogR cfg m) po (loneWait (H := RMem)) fuel k

/-- The pool events' output to file descriptor `fd`: the bytes of the `out fd` events, in order, of
any thread. -/
def poolOutput {Mv : Type} (fd : Nat) (evs : Array (Ev Event Mv)) : ByteArray :=
  evs.foldl (init := ByteArray.empty) fun acc e => match e with
    | (_, .ev (.out d bs)) => if d = fd then bs.foldl (init := acc) ByteArray.push else acc
    | _ => acc

/-- The pool events' standard output: their output to file descriptor 1 (`poolOutput`). -/
def poolStdout {Mv : Type} (evs : Array (Ev Event Mv)) : ByteArray := poolOutput 1 evs

/-- The trace events among the pool events, in order, of any thread: what `Exec.output`,
`Exec.input` and `Exec.descriptors` read. -/
def poolTrace {Mv : Type} (evs : Array (Ev Event Mv)) : Array Event :=
  evs.filterMap fun
    | (_, .ev e) => some e
    | _ => none

end LLVM2Lean.IR
