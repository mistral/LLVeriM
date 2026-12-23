import LLVM2Lean.Tests.IR.Concurrency.Bind.Guess
import LLVM2Lean.IR.Concurrency.Bind.Ticks
import LLVM2Lean.IR.Concurrency.Bind.Redraw
import LLVM2Lean.IR.Concurrency.Bind.RedrawSem

/-!
# Tests of LLVM's thread program reading at its own counters (`IR/Concurrency/Bind/Ticks.lean`)

On `race_counter` at `-O0` (`raceMod`, a module that spawns), over the guessing heap:

* **the runs**: under a choice function that reads its oracle's answer (`pickP`: a guessed read
  is poison unless the answer is `0`), the run at the zero oracles ends with the threads' internal
  counters at `34` and `6`; at oracles that agree with zero below those counters it is the same
  run, while an answer of `1` at position `23` (`pthread_create`'s failure choice) or `26` (a
  guessed read) changes it: the counters bound what a run reads, and the reads are at them;
* **`Prog.TickLocal` is false** of the module's thread program (`tprogG_not_tickLocal`), and the
  start's controls are admitted, its setup reading at its counters (`entrySetup_tickRead`);
* **the semantics reads at its counters** over the guessing heap (`threadTicks`), its six
  obligations, and one instruction's lemma on an atomic `cmpxchg` (`Inst.exec_tickRead`);
* **the main theorems instantiated**: the runs assemble (`tprogG_assembles`); `Prog.KeyRelabel`
  is false of the module (`tprogG_not_keyRelabel`), but its start's controls are admitted by
  `CtlCond` (the setups: the entry call), which excludes the refuting wait, and from them a lock's
  step blocks on a constant predicate (`tstep_retsC`); so `Prog.KeyRelabelOn` reduces to the draws
  (`tprogG_keyRelabelOn`, from `Prog.RedrawOn`), and a whole-run report under the SC binding is an
  in-order one at a re-labelled oracle given the draws and the moves' acyclicity
  (`llvm_reports_relabel_entry`, with no keys, LLVM's graph judgements intersected). The heap's
  requests draw again from any log (`heapRedraw_pickO`): an access's group comes from the thread's
  code and its own count, not from the log, as `fenceGrps` shows. The draws from every shared part
  hold, nothing being shared beside the log (`tprogG_redrawOn`);
* **the semantics draws again from any log** over the blind pick's heap (`threadRedraw`), and a
  step from an admitted control is drawn again from a shared part with the same records and another
  log (`tprogG_redrawLog`, `IR/Concurrency/Bind/RedrawSem.lean`).
-/

namespace LLVM2Lean.Tests.IR.Concurrency.Ticks

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races
open LLVM2Lean.Tests.IR.Concurrency.Bind.Guess (raceMod)
open LLVM2Lean.Tests.IR.Concurrency.LogHeap (describeEnd)
variable {w : Who}

/-- `race_counter`'s `main`. -/
def raceMain : FnId := (raceMod.funcs.findIdx? (·.name == "main")).getD 0

-- `race_counter` spawns.
#guard raceMod.spawns

/-- **A choice function that reads its oracle's answer**: a guessed read takes the sequentially
consistent bytes at answer `0`, poison bytes otherwise; every other request as `pickSC`. -/
def pickP : Pick
  | _, .read _ _ x, n, sh =>
    if n = 0 then scChoices sh x else (scChoices sh x).map fun c => (Byte.poison, c.2)
  | _, .write md g x bs, n, sh => pickSC (.write md g x bs) n sh
  | _, .upd md mf g x f, n, sh => pickSC (.upd md mf g x f) n sh
  | _, .fence md g x, n, sh => pickSC (.fence md g x) n sh

/-- The pool oracle whose threads' internal oracles all answer `f`, scheduled at `0`. -/
def orcOf (f : Nat → Nat) : POrc := ⟨fun _ => ⟨f, fun _ => 0⟩, fun _ => 0⟩

/-! The compiler specialises the thread step at `GMem pickP` once, and charges it to the first
definition that runs there, against that definition's heartbeats. The definitions below take
it a part each (they only stage the compilation), so that each definition here stays well
within the limit. -/

/-- The machine step at `GMem pickP`, as the main thread (compilation staged). -/
def pMachMain (cfg : SemCfg) (m : Module) (s : MState CallTarget CallFrame Ret) :
    MG (GMem pickP) (MState CallTarget CallFrame Ret ⊕ Ret) :=
  haveI : Who := Who.main; mstep (sem cfg m) s

/-- The sequential step at `GMem pickP` (compilation staged). -/
def pSeqStep (cfg : SemCfg) (m : Module) (c : TCtlG (GMem pickP)) :
    MG (GMem pickP) (TCtlG (GMem pickP) ⊕ Ret) :=
  haveI : Who := Who.main; sstep cfg m c

/-- Thread `t`'s machine step at `GMem pickP` (compilation staged). -/
def pMachThread (cfg : SemCfg) (m : Module) (t : Tid)
    (s : MState CallTarget CallFrame Ret) :
    MG (GMem pickP) (MState CallTarget CallFrame Ret ⊕ Ret) :=
  haveI : Who := Who.ofTid t; machStep cfg m t s

/-- `race_counter`'s run over the guessing heap with `pickP` at `orcOf f`: its end, its number of
memory events, and each thread's internal counter at the end. -/
def tickRun (f : Nat → Nat) : String × Nat × List Nat :=
  match Concurrency.run (tprogG (H := GMem pickP) {} raceMod) (orcOf f)
      (gThreadsInit pickP (entrySetup raceMod raceMain [])) with
  | .ret l (r, k) =>
    (describeEnd r, (l.filter fun e => e.2 matches .mem _).length, k.thr.map (·.st.ticks.int))
  | .div _ => ("diverges", 0, [])

-- At the zero oracles: the main thread ends `unsupported` at its `printf` (the heap is not
-- whole), after 71 memory events (the liveness events included, a store's among them, and the
-- window marks of `main`'s entry and of the child's start routine's entry and exit); the main
-- thread's internal counter is at 34, the child's at 6.
#guard tickRun (fun _ => 0) == ("error in 0", 71, [34, 6])
-- Oracles that agree with zero below every counter the run ends with: the same run.
#guard tickRun (fun n => if n < 34 then 0 else 1) == tickRun (fun _ => 0)
-- An answer at a position the run reads changes it: `pthread_create` fails at position 23 (one
-- thread), a guessed read at position 26 reads poison (25 before a store read its block's
-- liveness bytes); position 33 changes nothing. Each is one later than before `main`'s window
-- entry mark drew.
#guard tickRun (fun n => if n = 23 then 1 else 0) == ("error in 0", 51, [33])
#guard tickRun (fun n => if n = 26 then 1 else 0) == ("error in 0", 31, [27, 0])
#guard tickRun (fun n => if n = 33 then 1 else 0) == tickRun (fun _ => 0)

/-- **`Prog.TickLocal` is false of `race_counter`'s thread program**: a setup may read anywhere. -/
example (pick : Pick) : ¬ (tprogG (H := GMem pick) {} raceMod).TickLocal HasTicks.ticks :=
  tprogG_not_tickLocal pick {} raceMod

/-- The start's controls are admitted: its setup reads at its counters. -/
example (pick : Pick) : (gThreadsInit pick (entrySetup raceMod raceMain [])).CtlOk CtlTicks :=
  Cfg.init_ctlOk (ok := CtlTicks) (c₀ := TCtlG.init (entrySetup raceMod raceMain [])) _ _
    (entrySetup_tickRead raceMod raceMain [])

/-- **The guessing heap reads at the counters**, under `pickP`. -/
example : HeapTicks (GMem pickP) := inferInstance

/-- **The semantics reads at its counters** over the guessing heap: the six obligations. -/
example : ThreadTicks {} raceMod (GMem pickP) := threadTicks

/-- One instruction's lemma: a weak `cmpxchg`, which draws its spurious failure by `chooseInt`
and issues an update, which draws its byte choices by `chooseInt`. -/
example (ρ : Env) :
    TickRead (Inst.exec (H := GMem pickP) ρ (.cmpxchg (.int 32) (.loc 0) (.loc 1) (.loc 2) 4 true
      false .seqCst .monotonic .system) [] {}) :=
  Inst.exec_tickRead _ _ _ _ _ _

/-- **`race_counter`'s runs assemble from its start.** -/
example : (tprogG (H := GMem pickP) {} raceMod).Assembles
      (gThreadsInit pickP (entrySetup raceMod raceMain [])) :=
  tprogG_assembles (entrySetup_tickRead raceMod raceMain []) true

/-- **`Prog.KeyRelabel` is false of `race_counter`'s thread program**, whatever the keys: two
shared parts that differ by their log. The module spawns (`#guard` above; its elaboration from
text does not reduce in the kernel, so the fact is a hypothesis here). -/
example (hsp : raceMod.spawns = true) {K V : Type} (ekey : Event → K → Bool)
    (mkey : BAcc → K → Bool) (view : GSh → K → V) :
    ¬ (tprogG (H := GMem pickP) {} raceMod).KeyRelabel ekey mkey view :=
  tprogG_not_keyRelabel (H := GMem pickP) (m₀ := (⟨(), []⟩ : GSh))
    (m₁ := (⟨(), [BOp.fence .na 0 { blk := 0, off := 0, size := 0 }]⟩ : GSh)) hsp
    { mem := GMem.empty pickP }
    (fun h => by simpa using congrArg (fun x : GSh => x.log.length) h) ekey mkey view

/-- The setups admitted: `race_counter`'s entry call. -/
abbrev raceS : MG (GMem pickP) CallTarget → Prop := (· = entrySetup raceMod raceMain [])

/-- **The start's controls are admitted by `CtlCond`**: its setup is the entry call. -/
example : (gThreadsInit pickP (entrySetup raceMod raceMain [])).CtlOk (CtlCond raceS) :=
  Cfg.init_ctlOk (ok := CtlCond raceS) (c₀ := TCtlG.init (entrySetup raceMod raceMain [])) _ _ (Or.inl rfl)

/-- The wait that refutes `Prog.KeyRelabel` (`tprogG_not_keyRelabel`) is not admitted. -/
example : ¬ CtlCond raceS (.wait (fun sh : GSh => sh.log.length == 0) default) :=
  fun h => by
    obtain ⟨hp, -⟩ := h
    have := hp ⟨(), []⟩ ⟨(), [BOp.fence .na 0 { blk := 0, off := 0, size := 0 }]⟩
    simp at this

/-- **A lock's step blocks only on a constant predicate** over the guessing heap, and ends at an
admitted control (`tstep_retsC`, through `FVM.SyncObjects.Mutex.lockThen`). -/
example (t : Tid) (q : Ptr) (e : EnvFrame) (st : List CallFrame) :
    Rets (NextCond raceS) (tstep (H := GMem pickP) {} raceMod t (.sync (.lock q) e st)) :=
  tstep_retsC t trivial

/-- **`race_counter`'s thread program draws its choices again on the controls `CtlCond` admits**,
given its draws (`Prog.RedrawOn`, the open obligation). -/
example {K V : Type} {ekey : Event → K → Bool} {mkey : BAcc → K → Bool}
    {view : GSh → K → V}
    (hD : (tprogG (H := GMem pickP) {} raceMod).RedrawOn ekey mkey view (CtlCond raceS)) :
    (tprogG (H := GMem pickP) {} raceMod).KeyRelabelOn ekey mkey view (CtlCond raceS) :=
  tprogG_keyRelabelOn hD

/-- **A whole-run report of `race_counter` under the SC binding is an in-order one at a
re-labelled oracle, the graph judgements intersected**, with no keys (`llvm_reports_relabel_entry`):
the SC model is truncation-exact, reads only events and has a local happens-before
(`llvmModel_truncExact`, `llvmModel_readsEvents`, `hbLocal_llvmSC`); the draws from every shared
part (`Prog.RedrawOn`) and the moves' acyclicity with the fault last, along `po ∪ rf` and an order
of address reuse (`hA`), are hypotheses. Nothing is shared beside the log, so over a redrawable pick
the draws hold (`tprogG_redrawOn`). `pickP` is not redrawable (a write's key is the log's length
whatever the answer), so `hD` fails here on the log's part; over `pickSCO` (below) it holds. -/
example {V : Type} {ekey : Event → Empty → Bool} {mkey : BAcc → Empty → Bool}
    {view : GSh → Empty → V}
    (hD : (tprogG (H := GMem pickP) {} raceMod).RedrawOn ekey mkey view
      (CtlCond (· = entrySetup raceMod raceMain [])))
    {po : POrc}
    (hA : ∀ ms mv, StopMoves (tprogG (H := GMem pickP) {} raceMod) po
        (gThreadsInit pickP (entrySetup raceMod raceMain [])) (ms ++ [mv]) →
        (llvmBinding (llvmSCModel (O := Empty)) RaceRule.none (fun _ => none)).WCons (logOf (ms ++ [mv])) →
        llvmAddrOk (llvmSCModel (O := Empty)) RaceRule.none (fun _ : Event => none)
          (.fin (logOf (ms ++ [mv]))) →
      (llvmBinding (llvmSCModel (O := Empty)) RaceRule.none (fun _ => none)).BlockAcyclicLive llvmLive llvmReuse ms mv)
    (h : PostUB.Reports (ε := Outcome) .stop (llvmWhole (llvmSCModel (O := Empty)) RaceRule.none (fun _ => none))
      (tprogG (H := GMem pickP) {} raceMod) po
      (gThreadsInit pickP (entrySetup raceMod raceMain []))) :
    ∃ po', PostUB.Reports (ε := Outcome) .stop (llvmRun (llvmSCModel (O := Empty)) RaceRule.none (fun _ => none))
      (tprogG (H := GMem pickP) {} raceMod) po'
      (gThreadsInit pickP (entrySetup raceMod raceMain [])) :=
  llvm_reports_relabel_entry (llvmModel_truncExact _) (llvmModel_readsEvents (by decide))
    hbLocal_llvmSC hD hA h

/-- **The same over the redrawable sequentially consistent pick** (`pickSCO`, whose all-zero oracle
runs as `pickSC`): there the draws hold for every shared part (`heapRedraw_pickSCO`,
`tprogG_redrawOn`), so `hD` is no hypothesis (`llvm_reports_relabel_entry_redraw`). -/
example {po : POrc}
    (hA : ∀ ms mv, StopMoves (tprogG (H := GMem pickSCO) {} raceMod) po
        (gThreadsInit pickSCO (entrySetup raceMod raceMain [])) (ms ++ [mv]) →
        (llvmBinding (llvmSCModel (O := Empty)) RaceRule.none (fun _ => none)).WCons (logOf (ms ++ [mv])) →
        llvmAddrOk (llvmSCModel (O := Empty)) RaceRule.none (fun _ : Event => none)
          (.fin (logOf (ms ++ [mv]))) →
      (llvmBinding (llvmSCModel (O := Empty)) RaceRule.none (fun _ => none)).BlockAcyclicLive llvmLive llvmReuse ms mv)
    (h : PostUB.Reports (ε := Outcome) .stop (llvmWhole (llvmSCModel (O := Empty)) RaceRule.none (fun _ => none))
      (tprogG (H := GMem pickSCO) {} raceMod) po
      (gThreadsInit pickSCO (entrySetup raceMod raceMain []))) :
    ∃ po', PostUB.Reports (ε := Outcome) .stop (llvmRun (llvmSCModel (O := Empty)) RaceRule.none (fun _ => none))
      (tprogG (H := GMem pickSCO) {} raceMod) po'
      (gThreadsInit pickSCO (entrySetup raceMod raceMain [])) :=
  llvm_reports_relabel_entry_redraw (llvmModel_truncExact _) (llvmModel_readsEvents (by decide))
    hbLocal_llvmSC hA h

/-- **Under SC, `hA`'s first part is proved** (`llvmSC_noLiveCycle`): the bridge from the entry call
asks only its order part (`LlvmLiveMoves`), `llvmSC_reports_relabel_entry_redraw`. -/
example {po : POrc}
    (hA : ∀ ms mv, StopMoves (tprogG (H := GMem pickSCO) {} raceMod) po
        (gThreadsInit pickSCO (entrySetup raceMod raceMain [])) (ms ++ [mv]) →
        (llvmBinding (llvmSCModel (O := Empty)) RaceRule.none (fun _ => none)).WCons (logOf (ms ++ [mv])) →
        llvmAddrOk (llvmSCModel (O := Empty)) RaceRule.none (fun _ : Event => none)
          (.fin (logOf (ms ++ [mv]))) →
      LlvmLiveMoves (llvmSCModel (O := Empty)) RaceRule.none (fun _ => none) ms mv)
    (h : PostUB.Reports (ε := Outcome) .stop (llvmWhole (llvmSCModel (O := Empty)) RaceRule.none (fun _ => none))
      (tprogG (H := GMem pickSCO) {} raceMod) po
      (gThreadsInit pickSCO (entrySetup raceMod raceMain []))) :
    ∃ po', PostUB.Reports (ε := Outcome) .stop (llvmRun (llvmSCModel (O := Empty)) RaceRule.none (fun _ => none))
      (tprogG (H := GMem pickSCO) {} raceMod) po'
      (gThreadsInit pickSCO (entrySetup raceMod raceMain [])) :=
  llvmSC_reports_relabel_entry_redraw hA h

/-- **The guessing heap draws again from any log over a redrawable pick** (`heapRedraw_of_pick`):
the blind and the redrawable sequentially consistent picks; `pickP` is not one. -/
example : HeapRedraw pickO ∧ HeapRedraw pickSCO := ⟨heapRedraw_pickO, heapRedraw_pickSCO⟩

/-- The groups of the accesses a fence issued by thread `t` over the log `log` appends. -/
def fenceGrps (t : Tid) (log : List BOp) : List Nat :=
  let _ : Who := Who.ofTid t
  match (issueG pickP fun g => BReq.fence AccMode.na g { blk := 0, off := 0, size := 0 }).run Orc.zero
      ({ mem := ({ mem := { mem := Mem.empty }, log } : LogHeap (GThread pickP) BOp) } :
        StG (GMem pickP)) with
  | .ret _ (_, s) =>
    ((s.mem.log.drop log.length).flatMap BOp.accs).map fun
      | .fence md => md.1.grp
      | _ => 0
  | .div _ => []

-- An access's group comes from the thread's code and its own count (`grpOf`), not from the log:
-- the same fence over a log of one more operation logs the same access (module doc of
-- `Bind/Ticks.lean`).
#guard fenceGrps [] [] == [0]
#guard fenceGrps [] [BOp.fence .na 0 { blk := 0, off := 0, size := 0 }] == [0]
-- Another thread's first access is in another group (`grpOf_inj`).
#guard fenceGrps [0] [] == [grpOf (Tid.enc [0]) 0] && fenceGrps [0] [] != fenceGrps [] []

/-- Reading at the counters everywhere is reading at them on every control (the Core program of
`Pool/Blind`'s tests would do; here the thread program, from the hypothesis). -/
example (h : (tprogG (H := GMem pickP) {} raceMod).TickLocal HasTicks.ticks) :
    (tprogG (H := GMem pickP) {} raceMod).TickLocalOn HasTicks.ticks fun _ => True :=
  h.tickLocalOn


/-! ## The adversarial pick over the corpus's threaded programs

Every threaded program of the corpus (`threads/ll`: `condvar_pc`, `create_join`, `deadlock_join`,
`exit_thread`, `main_exits`, `mutex_counter`, `nested`, `race_counter`, `race_sb`, `results`,
`retval`, `self_eq` and `static_init`, each at `-O0` and `-O2`), run from `main` over the guessing
heap under `pickP`, the scheduler going round the ready threads, each run bounded by `runExec` at
6000 pool steps (1000 for `deadlock_join`, whose threads wait for each other for ever):

* **at the zero oracles** each run ends where `zeroRuns` says: 18 at their `printf` and, for
  `main_exits` at `-O2`, one at a C string's read (`unsupported`: the heap is not the whole
  memory); `retval` at `-O2` at its start routine's `noalias` result; `condvar_pc`,
  `deadlock_join` and `mutex_counter` at `main`'s first mutex or condition call, at both levels
  (`gUnknown`: at `-O2` it is a `tail` call, which goes on since `main` has started no thread
  yet); each thread's internal counter is pinned. A thread
  whose counter is `0` read no oracle before `main` ended the run (`exit_thread`'s at both levels,
  `main_exits`' at `-O0`). Each
  issued mark takes an oracle position too, so a thread whose calls root parameters counts them
  (`Bind/XThread.lean`);
* **each thread's counter bounds what it reads**: at oracles where each thread answers zero below
  its own final counter in the zero run and `1` from it on, every program's run is its zero run
  (`readsBelow`), as for `race_counter` above;
* **the adversarial oracles are read by the spawned threads**: `main` answers zero, so its spawns
  succeed, and every spawned thread answers `1` (every guessed read poison, every failure choice
  taken); in 22 runs the first spawned thread ends in UB at a guessed liveness byte (a use after
  free, or a lifetime marker on an object that is not alive): the record checks read the log, so a
  run that guesses a block's liveness bytes poison reports UB, which a model accepts only on a log
  whose write gave them that value. In the other four `main` ends first;
* **a condition wait is `unsupported` over the guessing heap**: under the scheduler that always
  runs the first ready thread, `condvar_pc`'s consumer waits before the producer fills the slot, and
  the block ids, which encode their fixed fields, do not fit the 32 bits a waited mutex is keyed by.
-/

/-- The corpus's threaded programs, by name. -/
def threadSrcs : List (String × String) := [
  ("condvar_pc.O0", include_str "threads/ll/condvar_pc.O0.ll"),
  ("condvar_pc.O2", include_str "threads/ll/condvar_pc.O2.ll"),
  ("create_join.O0", include_str "threads/ll/create_join.O0.ll"),
  ("create_join.O2", include_str "threads/ll/create_join.O2.ll"),
  ("deadlock_join.O0", include_str "threads/ll/deadlock_join.O0.ll"),
  ("deadlock_join.O2", include_str "threads/ll/deadlock_join.O2.ll"),
  ("exit_thread.O0", include_str "threads/ll/exit_thread.O0.ll"),
  ("exit_thread.O2", include_str "threads/ll/exit_thread.O2.ll"),
  ("main_exits.O0", include_str "threads/ll/main_exits.O0.ll"),
  ("main_exits.O2", include_str "threads/ll/main_exits.O2.ll"),
  ("mutex_counter.O0", include_str "threads/ll/mutex_counter.O0.ll"),
  ("mutex_counter.O2", include_str "threads/ll/mutex_counter.O2.ll"),
  ("nested.O0", include_str "threads/ll/nested.O0.ll"),
  ("nested.O2", include_str "threads/ll/nested.O2.ll"),
  ("race_counter.O0", include_str "threads/ll/race_counter.O0.ll"),
  ("race_counter.O2", include_str "threads/ll/race_counter.O2.ll"),
  ("race_sb.O0", include_str "threads/ll/race_sb.O0.ll"),
  ("race_sb.O2", include_str "threads/ll/race_sb.O2.ll"),
  ("results.O0", include_str "threads/ll/results.O0.ll"),
  ("results.O2", include_str "threads/ll/results.O2.ll"),
  ("retval.O0", include_str "threads/ll/retval.O0.ll"),
  ("retval.O2", include_str "threads/ll/retval.O2.ll"),
  ("self_eq.O0", include_str "threads/ll/self_eq.O0.ll"),
  ("self_eq.O2", include_str "threads/ll/self_eq.O2.ll"),
  ("static_init.O0", include_str "threads/ll/static_init.O0.ll"),
  ("static_init.O2", include_str "threads/ll/static_init.O2.ll")
]

/-- A threaded program's module, elaborated (the empty default if it does not elaborate). -/
def threadMod (src : String) : Module := (elaborateText src).toOption.getD default

/-- The function called `main`. -/
def mainOf (m : Module) : FnId := (m.funcs.findIdx? (·.name == "main")).getD 0

/-- How a run ends: the faulting thread and the rule for UB and `unsupported`, otherwise as
`describeEnd` says. -/
def endDesc (r : Except (Tid × Fault Outcome) Unit) : String :=
  match r with
  | .error (i, .err (.ub w)) => s!"ub in {i.enc}: {w}"
  | .error (i, .err (.unsupported w)) => s!"unsupported in {i.enc}: {w}"
  | r => describeEnd r

/-- The pool oracle whose thread `t` answers `f t` and whose scheduler goes round the ready
threads. -/
def porcT (f : Tid → Nat → Nat) : POrc := ⟨fun t => ⟨f t, fun _ => 0⟩, fun n => n⟩

/-- Module `m`'s run from `main` over the guessing heap with `pickP` under `po`, at most `fuel`
pool steps (`runExec`): how it ends (`endDesc`; `fuel` when the fuel runs out first), its number of
memory events, and each thread's code with its internal counter at the end. -/
def tickRunM (m : Module) (po : POrc) (fuel : Nat := 6000) : String × Nat × List (Nat × Nat) :=
  let mems (evs : Array (Ev Event BAcc)) : Nat :=
    (evs.toList.filter fun e => e.2 matches .mem _).length
  let ctrs (k : Cfg (StG (GMem pickP)) GSh Event (TCtlG (GMem pickP)) Ret) : List (Nat × Nat) :=
    k.thr.map fun t => (t.id.enc, t.st.ticks.int)
  match runExec (tprogG (H := GMem pickP) {} m) po fuel
      (gThreadsInit pickP (entrySetup m (mainOf m) []) m.spawns) with
  | .done evs (r, k) => (endDesc r, mems evs, ctrs k)
  | .outOfFuel evs (_, k) => ("fuel", mems evs, ctrs k)
  | .stuck evs => ("diverges", mems evs, [])

/-- Each threaded program's runs, round robin: its zero run; whether the run in which each thread
answers zero below its own final counter in the zero run, and `1` from it on, is the zero run
(`readsBelow`); and how the run ends in which `main` answers zero, so its spawns succeed, and every
spawned thread answers `1` (each guessed read poison, each failure choice taken). -/
def threadRuns : List (String × (String × Nat × List (Nat × Nat)) × Bool × String) :=
  threadSrcs.map fun (n, s) =>
    let m := threadMod s
    let fuel := if n.startsWith "deadlock_join" then 1000 else 6000
    let z := tickRunM m (porcT fun _ _ => 0) fuel
    let below :=
      tickRunM m (porcT fun t k => if k < ((z.2.2.lookup t.enc).getD 0) then 0 else 1) fuel
    (n, z, below == z, (tickRunM m (porcT fun t _ => if t.enc == 0 then 0 else 1) fuel).1)

-- Every threaded program elaborates, passes the checker and spawns.
#guard threadSrcs.all fun (_, s) =>
  (elaborateText s >>= Module.wf).toOption.isSome && (threadMod s).spawns

/-- How a run over the guessing heap ends at `main`'s first call `f` on a mutex or condition
variable: `unsupported`, its thread part not telling whether another thread initialised the object
(`instHeapRegGThread`, the registry of initialised objects); a mutex use before its step, which
reads no kind word there (`syncKindLate`), so `deadlock_join`'s lock makes no access. -/
def gUnknown (f : String) : String :=
  s!"unsupported in 0: {f}: whether the object is initialised is not known on one thread's part \
    of the heap, which does not see the other threads' calls"

/-- The zero runs: how each ends, and each thread's code with its internal counter. -/
def zeroRuns : List (String × String × List (Nat × Nat)) := [
    ("condvar_pc.O0", gUnknown "pthread_cond_init", [(0, 80)]),
    ("condvar_pc.O2", gUnknown "pthread_cond_init", [(0, 70)]),
    ("create_join.O0", "unsupported in 0: printf: the heap is not the whole memory", [(0, 30), (1, 4)]),
    ("create_join.O2", "unsupported in 0: printf: the heap is not the whole memory", [(0, 35), (1, 7)]),
    ("deadlock_join.O0", gUnknown "pthread_mutex_lock", [(0, 23)]),
    ("deadlock_join.O2", gUnknown "pthread_mutex_lock", [(0, 25)]),
    ("exit_thread.O0", "unsupported in 0: printf: the heap is not the whole memory", [(0, 43), (1, 4)]),
    ("exit_thread.O2", "unsupported in 0: printf: the heap is not the whole memory", [(0, 46), (1, 2)]),
    ("main_exits.O0", "unsupported in 0: printf: the heap is not the whole memory", [(0, 23), (1, 1)]),
    ("main_exits.O2", "unsupported in 0: a C string's read over the guessing heap", [(0, 28), (1, 2)]),
    ("mutex_counter.O0", gUnknown "pthread_mutex_init", [(0, 68)]),
    ("mutex_counter.O2", gUnknown "pthread_mutex_init", [(0, 71)]),
    ("nested.O0", "unsupported in 0: printf: the heap is not the whole memory", [(0, 35), (1, 17), (3, 2)]),
    ("nested.O2", "unsupported in 0: printf: the heap is not the whole memory", [(0, 43), (1, 29), (3, 5)]),
    ("race_counter.O0", "unsupported in 0: printf: the heap is not the whole memory", [(0, 34), (1, 6)]),
    ("race_counter.O2", "unsupported in 0: printf: the heap is not the whole memory", [(0, 39), (1, 9)]),
    ("race_sb.O0", "unsupported in 0: printf: the heap is not the whole memory", [(0, 47), (1, 8)]),
    ("race_sb.O2", "unsupported in 0: printf: the heap is not the whole memory", [(0, 52), (1, 11)]),
    ("results.O0", "unsupported in 0: printf: the heap is not the whole memory", [(0, 77), (1, 6), (2, 3), (4, 3), (7, 3)]),
    ("results.O2", "unsupported in 0: printf: the heap is not the whole memory", [(0, 62), (1, 14), (2, 14), (4, 8), (7, 8)]),
    ("retval.O0", "unsupported in 0: printf: the heap is not the whole memory", [(0, 43), (1, 12)]),
    -- `@make`, the start routine, returns `malloc`'s block under `noalias`: its caller, the thread
    -- library, is outside the module, so the non-null result is `unsupported` at its exit (`leave`).
    ("retval.O2", "unsupported in 1: noalias on a defined function's result: a non-null result \
      (no consequence in LangRef)", [(0, 44), (1, 24)]),
    ("self_eq.O0", "unsupported in 0: printf: the heap is not the whole memory", [(0, 43), (1, 4)]),
    ("self_eq.O2", "unsupported in 0: printf: the heap is not the whole memory", [(0, 48), (1, 4)]),
    ("static_init.O0", "unsupported in 0: printf: the heap is not the whole memory", [(0, 118), (1, 26), (2, 30)]),
    ("static_init.O2", "unsupported in 0: printf: the heap is not the whole memory", [(0, 131), (1, 36), (2, 50)])]

/-- The adversarial runs: how each ends, the faulting thread and its rule. -/
def advRuns : List (String × String) := [
    ("condvar_pc.O0", gUnknown "pthread_cond_init"),
    ("condvar_pc.O2", gUnknown "pthread_cond_init"),
    ("create_join.O0", "ub in 1: use after free"),
    ("create_join.O2", "ub in 1: use after free"),
    ("deadlock_join.O0", gUnknown "pthread_mutex_lock"),
    ("deadlock_join.O2", gUnknown "pthread_mutex_lock"),
    ("exit_thread.O0", "unsupported in 0: printf: the heap is not the whole memory"),
    ("exit_thread.O2", "unsupported in 0: printf: the heap is not the whole memory"),
    ("main_exits.O0", "unsupported in 0: printf: the heap is not the whole memory"),
    ("main_exits.O2", "unsupported in 0: a C string's read over the guessing heap"),
    ("mutex_counter.O0", gUnknown "pthread_mutex_init"),
    ("mutex_counter.O2", gUnknown "pthread_mutex_init"),
    ("nested.O0", "unsupported in 1: a failing @pthread_create leaves *t unspecified, a write it \
      may make that the pointer or a calling function's limits do not allow"),
    ("nested.O2", "ub in 1: lifetime marker on an object that is not a live alloca of this frame"),
    ("race_counter.O0", "ub in 1: use after free"),
    ("race_counter.O2", "ub in 1: use after free"),
    ("race_sb.O0", "ub in 1: use after free"),
    ("race_sb.O2", "ub in 1: use after free"),
    ("results.O0", "ub in 1: use after free"),
    ("results.O2", "ub in 1: use after free"),
    ("retval.O0", "ub in 1: use after free"),
    ("retval.O2", "ub in 1: use after free"),
    ("self_eq.O0", "ub in 1: use after free"),
    ("self_eq.O2", "ub in 1: use after free"),
    ("static_init.O0", "ub in 1: use after free"),
    ("static_init.O2", "ub in 1: use after free")]

-- One evaluation of the runs (`threadRuns`), three checks: the zero runs; each thread's reads
-- bounded by its own counter (`readsBelow`); the adversarial runs.
#guard
  let rs := threadRuns
  rs.map (fun r => (r.1, r.2.1.1, r.2.1.2.2)) == zeroRuns && rs.all (·.2.2.1) &&
    rs.map (fun r => (r.1, r.2.2.2)) == advRuns

-- A mutex or condition call over the guessing heap is `unsupported`: `condvar_pc`'s `main` ends at
-- its `pthread_cond_init`, before its condition wait (whose mutex's name, its block beyond `2^32` on
-- the guessing heap, would be `unsupported` too).
#guard (tickRunM (threadMod (include_str "threads/ll/condvar_pc.O0.ll")) (orcOf fun _ => 0) 2000).1 ==
  gUnknown "pthread_cond_init"

/-! ## Drawing again from another log (`IR/Concurrency/Bind/RedrawSem.lean`) -/

/-- **The semantics draws again from any log** over the blind pick's heap: its six obligations. -/
example [Who] : ThreadRedraw pickO {} raceMod := threadRedraw

/-- The setups admitted over the blind pick's heap: `race_counter`'s entry call, which draws
again. -/
abbrev raceSO : MG (GMem pickO) CallTarget → Prop := (· = entrySetup raceMod raceMain [])

theorem raceSO_redraws : ∀ c, raceSO c → Redraws pickO _ c :=
  fun _ h => h ▸ entrySetup_redraws _ _ _

/-- **A step from an admitted control is drawn again from a shared part with the same records and
another log** (`tprogG_redrawLog`). -/
example [Who] {i : Tid} {c : TCtlG (GMem pickO)} {o : Orc} {s : StG (GMem pickO)}
    {sh : GSh} {l : List Event}
    {r : Except Outcome (Next (StG (GMem pickO)) GSh (TCtlG (GMem pickO)) Ret)}
    {s₁ : StG (GMem pickO)} (hc : CtlCond raceSO c)
    (h : ((tprogG (H := GMem pickO) {} raceMod).step i c).run o
      ((tprogG (H := GMem pickO) {} raceMod).L.set sh s) = .ret l (r, s₁)) (lg : GLog) :
    ∃ o' r' s₁', ((tprogG (H := GMem pickO) {} raceMod).step i c).run o'
        ((tprogG (H := GMem pickO) {} raceMod).L.set ⟨sh.mem, lg⟩ s) = .ret l (r', s₁') ∧
      (tprogG (H := GMem pickO) {} raceMod).REqv r r' :=
  let ⟨o', r', s₁', h', hr, _⟩ :=
    tprogG_redrawLog (sh' := ⟨sh.mem, lg⟩) (fun _ => threadRedraw) raceSO_redraws hc h rfl
  ⟨o', r', s₁', h', hr⟩

end LLVM2Lean.Tests.IR.Concurrency.Ticks
