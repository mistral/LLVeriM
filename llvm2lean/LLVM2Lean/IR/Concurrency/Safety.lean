import LLVM2Lean.IR.Concurrency.Bind.Letter
import LLVM2Lean.IR.Concurrency.Bind.Judge
import FVM.Libraries.Memory.Binding.Chain
import LLVM2Lean.IR.Syntax.Loop
import LLVM2Lean.IR.Syntax.AliasMd
import FVM.Core.Choice.Partial
import FVM.Libraries.Concurrency.Pool.Replay

/-!
# LLVM's safety judgement for threaded programs

(docs: memory model and atomic orderings, "Safety of a threaded run")

**The judgement** (`Module.SafeThreads`): a module's threaded runs from a call of `f` with `args`,
over the guessing heap (`tprogG` at `GMem pick`, from `gThreadsInit` and `entrySetup`), judged on
the whole run by LLVM's whole-run judgement `llvmWhole sm race obs` (`Bind/Judge.lean`: the model
of the binding `llvmBinding sm race obs` intersected with address reuse and `nofree` judged on the
graph of every prefix, `llvmAddrOk` and `llvmNofreeOk`), report no UB letter-first with the events
of the faulting moves judged optionally (`LlvmSafe`:
`ReportsJ (Judge.ubAlways notWrite notAccess p po)`), and none
of their consistent runs has a fault of kind `unsupported`, at every redrawable choice function
`pick` (`Pick.Redraw`, below) and every oracle: a run the model does not support is not safe, so
every fault of a consistent run is a trap or an exhausted resource, as the sequential `SafeCallAt`
asks. A statement of it names the
module and its alias table, the binding's parameters, the configuration and the entry call, not the
guessing heap: a change of the heap's design changes the facade's definition, not the statements
that use it.

**Redrawable choice functions** (`Pick.Redraw`, `Bind/Guess.lean`). The judgement drops the events
of a faulting move that is UB whatever its oracle (`Judge.ubAlways`, FVM's `UBAlways`), and FVM
reads "whatever its oracle" as "whatever its reads return". That holds when the choice function
draws every choice of every request at some answer of the oracle (`Pick.Redraw`). A choice function
that ignores the oracle can make an access UB at every oracle although other bytes would pass its
check: one that answers every read with poison makes every liveness check answer `freed`, so every
load and store is `use after free` at every oracle, and the judgement at it would report UB for
every module whose run reads memory. So every claim below, and every verdict of the exact
judgement, ranges over redrawable choice functions: `∀ pick, Pick.Redraw pick → …` and
`∃ pick, Pick.Redraw pick ∧ …`. `pickSCO` (redrawable, `pickSCO_redraw`) runs as the sequentially
consistent `pickSC` at the all-zero oracle, so a refutation evaluates its run there.

**Alias metadata** (`AATable`, docs: metadata, "The alias judgement"). The judgement has no alias
judgement yet: it asks the module's alias table to have no statement (`AATable.noTags`, the first
conjunct), as `llvm2lean-run` answers `unsupported` for a threaded module whose code carries
metadata the sequential judgement reads. A threaded claim about a module with alias metadata is
therefore none; a refutation holds at every table.

**The race rule is not read.** Of the binding's parameters, the judgement reads the model `sm`
and `obs`, not `race`: `LlvmSafe` judges the faults of runs that `llvmWhole` accepts. A rule makes
a race an error only in the race case of the binding's behaviours (`Binding.BehavesW`), which
judges a program over requests, not `tprogG`, and in the graph errors of `Binding.Safe`
(`NoGraphErr`), which `LlvmSafe` leaves out; the chains below pass through `Binding.Safe`, so they
ask the rule to raise only allowed errors (`hrule`), as `RaceRule.none` and `llvmRaceRule` do.
LLVM's races are the model's: under LangRef's race rule (`SplitModel.raceVal`, as at the default
below) a racing read reads poison, UB where the poison reaches a UB position. So the judgement at
`race := RaceRule.none` does not make a data race UB, and a claim that needs race freedom states
it.

It reports at least the other judgements over runs with silenced threads (`Pool/LetterFirst.lean`,
`Binding/Whole.lean`); arbitrary continuation, which it is not compared with, is not among them:
* it gives `ReportsJ (Judge.keep notWrite)`'s and letter-first's (`SafeThreads.not_reportsJ_keep`,
  `SafeThreads.not_reports_letterFirst`, from `reportsJ_ubAlways_sound`);
* it contains LangRef's letter, read as the judgement with each faulting operation unexecuted
  (`ReportsJ (Judge.unexec notWrite notAccess p po)`; `SafeThreads.no_reportsUnexec`, from
  `ReportsJ.ubAlways_of_unexec`).
Weakening it to `ReportsJ (Judge.keep notWrite)` once LLVM proves that it covers the letter breaks
no proof of it.

**The exact verdict** (`FVM/Libraries/Concurrency/Pool/Readings.lean`; docs: readings of LangRef,
"What a faulting instruction keeps"). LangRef does not say what an instruction whose behaviour is
undefined keeps of what it did before its check failed: its writes, and, for one that is UB whatever
it read, its reads. Each answer is a reading (`Reading`), and `LlvmSafe` judges each faulting move
by any of them, chosen per move: it reports the union of the readings. Exactness asks UB only where
every reading reports and no claim where they differ:
* **UB** (`Module.ThreadsUB`): the module has no volatile access (`Module.noVolatile`, below), and
  under every reading, at some redrawable choice function and oracle, a run that `llvmWhole`
  accepts reports a fault of kind `ub` or violates a parameter's clause across threads (`LlvmUB`);
* **undecided** (`Module.ThreadsUndecided`): some reading has UB and the verdict is not UB; no
  claim (the interpreter's `--race-rule` answers `unsupported` where its readings differ);
* **the exact claim** (`Module.SafeThreadsExact`): the module conditions, neither of the above, and
  no `unsupported` end (`safeThreadsExact_iff`: no reading has UB).
`Module.SafeThreads` keeps every claim of the exact judgement (`SafeThreads.exact`) and states no
less; it is the exact judgement when no faulting move logs a memory access
(`safeThreads_iff_exact_of_fixed`). A refutation of `SafeThreads` says that some reading has UB,
not that the module has UB: that is `Module.ThreadsUB` (`LLVM2Lean/Tests/CaseStudies/Kit/Refute/Refute.lean`).

**Volatile accesses** (`Module.noVolatile`). LangRef leaves a racing volatile read's value to the
target ("If R is volatile, the result is target-dependent", `LangRef c46feed:4150-4154`), and gives
volatile no synchronisation across threads (`:4053-4054`). The judgement reads a racing volatile
read as it reads a plain one, as poison. That keeps `Module.SafeThreads` sound: the target's value
refines poison, so a run safe with poison is safe with it; a target's trap at a volatile access is
already an environment answer there (`volatileTraps`). It does not keep a UB verdict exact:
poison may reach a UB position where the target's value does not. So the verdict UB asks that the
module have no volatile access, and a module with one gets a claim or none, never UB
(`Module.ThreadsUndecided` holds where some reading has UB). The interpreter's `--race-rule` is
stricter: a racing volatile read there is `unsupported` (`pAccess`, `Bind/RuleRun.lean`).

**Progress** (`Module.noProgressDuties`). The judgement is over the finite prefixes of runs and
their faults; a run that never ends is judged by no rule, so the UB of a function or call that owes
progress (`mustprogress`, `willreturn`) and does not make it is not reported, where the sequential
`SafeCallAt` reports it (`MPViol`, `LoopMPViol`, `WillRetViol`). So the judgement asks, as a
conjunct, that no function, declaration, call site or loop owes progress: for such a module it
cannot hold, rather than miss that UB. A loop owes progress when a latch of it carries
`llvm.loop.mustprogress` (`Module.owesLoopProgress`). The conjunct goes with a progress judgement
over fair infinite runs.

**A parameter's clauses across threads** (`NoXViol`, `Bind/XThread.lean`). Over the guessing heap
a thread's step does not see the other threads' activations: it judges an activation's `noalias`,
`nofree`, `nofreeobj` and `captures` parameters on its own thread's accesses and frees, and counts
the other threads' activations that a pointer's roots name live (`HeapReg.unseenActs`,
`StG.liveActsFor`), so it keeps their roots on the pointers it passes to rooted calls and reports
no access through their `captures` roots. The other threads' accesses and frees are judged on the
graph of the whole run, where LangRef judges them (`LangRef c46feed:1511-1520`, `:1578-1615`,
`:1542-1545`): each rooted activation logs its window's entry and exit and a mark per parameter
with such a clause, each access or free through a pointer with a parameter's root logs that root,
the heap's own writes log a mark that keeps them out of `noalias`'s triples, and a run whose graph
violates a clause is UB of the graph, which the judgement excludes as a conjunct of `LlvmSafe`
(`NoXViol`, over the runs whose faults it judges). `noalias` is judged so under the exact check
(`SemCfg.noaliasExact`), on by default; at `SemCfg.relaxed` it stays an assumption on the callers,
on one thread as on several (docs: attributes and operand bundles, "noalias as a caller
assumption"). The address part of `captures` stays one at every configuration but for one check,
against every thread's live activations (`StG.addrCaptureBarredAt`, `StG.liveActs`): a conversion
of the address to an integer, a bit extraction, an integer load or a comparison that reads more of
it than the clause allows, or an `llvm.ptrmask` that reads it without an anchor, while it runs,
answers the verdict of a breach, `unsupported` (`capBreach`; `StG.addrCaptureBarred`,
`StG.bytesAddrBarred`, `StG.cmpCaptureBarred`, `Mem.loadUB`), and so does a read of the address
of a pointer whose root names a call the step does not see that keeps it private, or whose clause it
does not know (`StG.addrUnseen`: over the registry an ended call by its clause, over the guessing
heap any other thread's); a `ret` of a pointer based on the parameter is UB (`StG.retCaptured`)
(docs: pointers, "Address capture on definitions").

**GlobalOpt's localization across threads** (`NoLocUnsup`, `Bind/LocViol.lean`). LangRef defines
two activations of one function at once on two threads (no cycle of the dynamic call graph,
`LangRef c46feed:2520-2523`), but LLVM 23.1.6 turns a global whose one accessing function is
`norecurse` and loads only after storing into a local of that function
(`Transforms/IPO/GlobalOpt.cpp:1477-1489`), after inlining at `-O2`, so each activation reads its
own copy. Each activation of a defined function logs its window, and the judgement asks, as a
conjunct of `LlvmSafe`, that no localized run (its reads in a window that stored the byte first
reading that store) has such a read that another thread's store in a window of the same function
can reach: such a run is `unsupported`. Its excess: a store the source could not read either (a
racing plain store), a byte of a block that is no global's.

**The limits the judgement does not judge yet** (`Module.noForeignLimits`). It asks, of every
module, that no declaration's parameter carries `noalias`, `nofree` or `nofreeobj`
(`ParamAttrs.declLimit`): the built-ins, the C++ runtime and the thread library drop them from their
argument checks (`Libc.builtinChecks`; a built-in's own free of such an argument is judged,
`Libc.freeGuard`) and no activation of theirs is rooted, so they are not judged across threads; and
that no thread-library or C++ runtime declaration's parameter carries `readonly`, `writeonly`,
`readnone`, `initializes` or a `captures` without full provenance (`ParamAttrs.effectLimit`), which
the built-ins judge against their accesses (`Libc.prelude`) and those steps do not
(`Module.declUnjudged`). And in a module that spawns, that no thread-library function or call site that may
reach one carries the function's `nofree` (`Module.hasThreadNofree`): every other `nofree`
activation, of a defined function (`pushAct`, `popFrame`), a built-in or a C++ runtime function
(`withLimits`), logs its entry and its exit with a verdict, which the graph's `nofree` judgement
(`llvmNofreeOk`) judges across threads, but the thread library's steps log an activation around
each of their accesses, not around `pthread_join`'s synchronisation. These limits are facade
rows, not claims of the semantics: the step's verdict stays what it is, and the judgement holds
of no such module (an accepted reading; docs: memory model and atomic orderings, "Safety of a
threaded run").

**What the judgement takes from outside the module** (the rows that remove UB; the
names are those of `llvm2lean-run --assumptions`; docs: limits, "Assumptions about the
environment"). Each is built into the semantics, which never produces the behaviour the assumption
excludes, so it is a statement about the program the module is linked into, not a hypothesis on what
the semantics reads:
* `target`: the binary is built for the layout and triple the module states, which a module of a
  proof must state (`llOptions`, `Frontend.Elab.strictTripleOk`), and the process's addresses lie
  below the target's address bound (`Target.layout`, `2 ^ 47` on x86-64 Linux): the semantics
  places no block at or above it (`Mem.layout`, `Layout.Static`), so no layout the target never
  produces reports UB;
* `functions`, kind `environment`: an external function is UB-free and respects its declaration:
  its step's effects are bounded by the declared attributes (`envEffects`, `Mem.envCall`,
  `IR/Sem/Havoc.lean`), a callback its callee's declaration does not bound within its attributes
  is `unsupported` (`callbackFits`, `IR/Sem/Callback.lean`), and the module's own limits are judged
  against it (`envStepForbids`); kinds `builtin` and `runtime`: the C library built-ins and the C++ runtime run
  as `Libc.exec` and `IR/Sem/Eh.lean` say (`Decl.builtin?`), with the effects and the
  synchronisation those give them (`Libc.Fn.effects`, `Eh.Fn.effects`, `Libc.Fn.maySync`,
  `Eh.Fn.maySync`), which the live activations' `inaccessiblemem`, `errnomem` and `nosync` judge
  (`Libc.prelude`, `Libc.pending`, `Libc.runtimePending`);
* `globals`: a global declaration's definition is at least as large and as aligned as the block
  the module gives it (`initModule`, `Global.blockAlign`);
* `link` (`odr_definitions`, `declaration_sections`, `aliases`, `interposable_definitions`): the
  linked `odr` definitions are this module's, declared sections hold, and no other module
  interposes a definition (`initModule` runs this module's initializers and bodies;
  `Frontend.Elab.interposable` rejects the linkages it does not model);
* `alias_metadata_dropped`, `noalias_scope_decls`: the binary is built from the module without
  its alias metadata, the scope declarations kept as no-ops (`Frontend.strip`); a proof file checks
  the module's digest
  (`#guard (Frontend.verifiedDigest src).toOption == some "…"`);
* `c_assumptions` (`format-signedness`, `string-subobject`): an integer argument of `printf` has
  its conversion's C type, and a string ends inside its C object; the semantics prints the bits
  (`Libc.conv`) and bounds a string by its block (`Mem.readCStr`).
Resources are the configuration's: without a stack budget no `alloca` runs out of stack; with one
(`Module.SafeThreadsWithin`) no run may end in `stackOverflow`. An `alloca` is charged at its step,
before it is placed (`allocaStep`), and a call's `byval` copies all at once, after its arguments'
checks and before the first is placed (`chargeCopies`), whatever the callee, an external function
included; the call gives them back when it ends (`releaseCopies`). Neither has a key in
`llvm2lean-run --assumptions`.

**At LLVM's default** (`Module.SafeThreadsDefault`): the judgement at `llvmDefault obs`, the split
model `llvmDefaultRule`: coherence-only over `rs20`, every update atomic towards the write it reads,
no tearing in coherence, under the race rule with `LlvmUpdNoneOk` beside it. Of the chain's links,
the race step is where the default differs: the DRF-SC theorem under the rule asks the base model
to be RC11's (`drf_sc_ruleAOf`, `b.model = i.rc11 rs`) or inside coherence-only
(`drf_sc_ruleAOf_coh`), and the default's, with updates that read no write read in two parts, is
neither. Its DRF-SC theorem holds on one graph (`llvmDrfScNoTear`: a graph of the default's model
with no data race and no mixed-size race, whose synchronising events are SC and which meets
`LlvmUpdNoneOk`, as every log the default accepts does, is SC-consistent), with no convexity
hypothesis; the chain's race step over the judged logs (`ScFree`, `ScRealized`) is not stated at
the default. The simulations' argument is expected to use the default's lawfulness on whole runs
(`llvmDefault_lawfulW`, with no hypothesis) and the graph half of the group bridge
(`llvmDefault_grpAcyclic`, from the graphs' acyclicity and `JointFirstSame`); the bridge from whole
runs to in-order runs does not apply to the default's model, which admits load buffering, nor to
`LlvmUpdNoneOk`, which is not closed under prefixes of a log. On a log with an acyclic accepted revaluation the default
judges as its RC11 variant does (`llvmDefault_wcons_iff_rc11`); Theorem B gives one on logs with
plain races, and the two are equally safe on a module whose accepted judged logs have them
(`Module.safeThreadsDefault_iff_rc11`, `Bind/PlainRaces.lean`); the RC11 variant is safe whenever
the default is (`Module.safeThreadsRC11_of_default`). `LlvmDefaultInsert` is what
weakening the judgement to `ReportsJ (Judge.keep notWrite)` needs, not this chain.

**The chain** (`Module.safeThreads_of_chain`): the Core chain (`Binding.safe_of_chain`) at every
`pick`, from a program `p` over a sequential memory that logs LLVM's byte accesses, with its links
as hypotheses: `p` reports no UB and has no consistent run that ends `unsupported`, `p`'s runs
realize the SC executions of the judged logs (`Module.threadLogs`), the race freedom of those
executions, DRF-SC for the model over the judged logs, and the simulations of the guessing heap's
runs that report UB or end `unsupported` by `p`'s, and that no consistent run violates a parameter's
clause across threads (`NoXViol`). From a proof of `p` in the pool's logic with the
guard discipline (`Module.safeThreads_of_chain_guarded`, `Binding.safe_of_chain_guarded`) the first
and the race freedom of the realized executions are theorems; the realizability, DRF-SC, the
simulations and the absence of cross-thread violations stay hypotheses.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races

variable {O : Type}

/-- **A call site with the function's `nofree` that may reach the thread library**: a call of a
declaration the thread library implements (`ThreadFn.ofName?`), or an indirect call. -/
def Module.threadSiteNofree (m : Module) (c : Call) : Bool :=
  c.attrs.nofree && match c.callee with
    | .external d => ((m.decls[d]?).bind fun dc => ThreadFn.ofName? dc.name).isSome
    | .indirect _ => true
    | _ => false

/-- **A thread-library function of the module carries the function attribute `nofree`**
(`FnAttrs.nofree`): a declaration the thread library implements (`ThreadFn.ofName?`), or a `call` or
`invoke` site that may reach one (`threadSiteNofree`). The library's steps log a `nofree`
activation's entry and exit around each of their accesses (`syncAcc`) and around the stores of
`pthread_create`'s id and `pthread_join`'s result only (`answerStep`), not around the join itself: a
free of the joined thread that the join orders before the call's exit would be judged by no exit's
verdict. -/
def Module.hasThreadNofree (m : Module) : Bool :=
  m.decls.toList.any (fun d => d.attrs.nofree && (ThreadFn.ofName? d.name).isSome) ||
    m.funcs.toList.any fun fn =>
      fn.blocks.toList.any fun b =>
        b.insts.any (fun i => match i with | .call c => m.threadSiteNofree c | _ => false) ||
          match b.term with
          | .invoke c _ _ => m.threadSiteNofree c
          | _ => false

/-- A `memory(...)` that tells `argmem` apart at a call with no argument at the running thread's
`errno` object (`MemEffects.rootKinds false`: `argmem` differs from `other`), which then roots
every pointer argument (`needsRoot`). Its `errnomem` right roots none at such a call
(`bindRoots_run_of_noErrnoArg`). -/
def MemEffects.splitsArgmem (e : MemEffects) : Bool := e.rootKinds false

/-- **A definition or a `call` or `invoke` site of the module has a `memory(...)` that tells
`argmem` apart** (`bindRoots` reads the definition's met with the call site's, and then roots every
pointer argument). -/
def Module.splitsArgmem (m : Module) : Bool :=
  m.funcs.toList.any fun fn =>
    fn.attrs.mem.splitsArgmem ||
      fn.blocks.toList.any fun b =>
        b.insts.any (fun i => match i with | .call c => c.attrs.mem.splitsArgmem | _ => false) ||
          match b.term with
          | .invoke c _ _ => c.attrs.mem.splitsArgmem
          | _ => false

/-- **No activation of the module takes an id at a call with no argument at the running thread's
`errno` object**: no definition's parameter is rooted, at the
default configuration, whose `noalias` check is exact, nor so at `SemCfg.relaxed`
(`ParamAttrs.rooted`), and no `memory(...)` tells `argmem`
apart (`Module.splitsArgmem`), so `bindRoots` makes no root at such a call
(`bindRoots_run_of_noErrnoArg`) and no step logs a window, a parameter
mark or a root mark naming an activation (`Bind/XThread.lean`): what a proof that no run violates a parameter's clause
across threads (`NoXViol`) starts from. -/
def Module.rootsNoParam (m : Module) : Bool :=
  (m.funcs.toList.all fun fn => fn.paramAttrs.all fun a => !a.rooted { noaliasExact := true }) &&
    !m.splitsArgmem

/-- **A declaration's parameter clause the judgement does not judge across threads**: `noalias`,
`nofree` or `nofreeobj` on a declaration's parameter. A built-in, a C++ runtime function and the
thread library drop them from their argument checks (`Libc.builtinChecks`; a built-in's own free of
such an argument is judged, `Libc.freeGuard`) and their activations are not rooted, so the graph
does not judge them; the environment step, which would, is `unsupported` over the guessing
heap. -/
def ParamAttrs.declLimit (a : ParamAttrs) : Bool := a.noalias || a.nofree || a.nofreeobj

/-- **A parameter clause on the accesses of a declaration's own steps**: `readonly`, `writeonly`,
`readnone`, `initializes`, or a `captures` without full provenance. A built-in judges them against
its accesses (`Libc.prelude`, `Libc.ArgEffect`); the thread library's and the C++ runtime's steps
do not (`Module.declUnjudged`). -/
def ParamAttrs.effectLimit (a : ParamAttrs) : Bool :=
  a.readonly || a.writeonly || a.readnone || !a.initializes.isEmpty || a.captures.provenance != .all

/-- **A declaration whose steps judge no argument's effect clause**: a thread-library function
(`ThreadFn.ofName?`) or a C++ runtime function (`Eh.Fn.ofDecl?`). -/
def Decl.effectsUnjudged (d : Decl) : Bool :=
  (ThreadFn.ofName? d.name).isSome || (Eh.Fn.ofDecl? d).isSome

/-- **A declaration's parameter clause nothing judges** (`Module.noForeignLimits`): a `declLimit`
on any declaration, an `effectLimit` on a thread-library or C++ runtime one. -/
def Module.declUnjudged (m : Module) : Bool :=
  m.decls.toList.any fun d =>
    d.paramAttrs.any fun a => a.declLimit || d.effectsUnjudged && a.effectLimit

/-- **No limit of the module is one the guessing heap does not judge yet** (module doc):
* no declaration's parameter carries `noalias`, `nofree` or `nofreeobj` (`ParamAttrs.declLimit`),
  and no thread-library or C++ runtime declaration's parameter carries `readonly`, `writeonly`,
  `readnone`, `initializes` or a `captures` without full provenance (`ParamAttrs.effectLimit`):
  nothing judges them (`Module.declUnjudged`);
* in a module that spawns (`Module.spawns`), no thread-library function or call site that may
  reach one carries the function's `nofree` (`Module.hasThreadNofree`): the thread library's
  steps log a `nofree` activation's entry and exit around each of their accesses, not around
  `pthread_join`'s synchronisation, so a free that the join orders before the call's exit would be
  judged by no exit's verdict. Every other `nofree` activation logs its entry and its exit with a
  verdict, which the `nofree` judgement on the graph (`llvmNofreeOk`) judges against LangRef's
  "freeing through synchronization" (`LangRef c46feed:2436-2441`). A module that does not spawn
  runs one thread, whose activations its step sees.
A definition's parameter clause is no limit: its own thread's step judges its own thread's
accesses and frees, keeping the other threads' roots (`HeapReg.unseenActs`), and the graph the
others' (`NoXViol`, `Bind/XThread.lean`). A conjunct of `Module.SafeThreads`, decided by evaluation
(`#guard m.noForeignLimits`). -/
def Module.noForeignLimits (m : Module) : Bool :=
  !m.declUnjudged && !(m.spawns && m.hasThreadNofree)

/-- **A function or call-site attribute that owes progress**: `mustprogress` or `willreturn`. -/
def FnAttrs.owesProgress (a : FnAttrs) : Bool :=
  a.mustprogress || a.willreturn

/-- **No function, declaration, call site or loop of the module owes progress**
(`FnAttrs.owesProgress`; a loop with a latch flagged `llvm.loop.mustprogress`,
`Module.owesLoopProgress`). A conjunct of `Module.SafeThreads`, decided by evaluation
(`#guard m.noProgressDuties`): the judgement judges no run that never ends, so it would miss the
UB of a duty to make progress. It goes with a progress judgement over fair infinite runs. -/
def Module.noProgressDuties (m : Module) : Bool :=
  !m.owesLoopProgress &&
  m.decls.toList.all (fun d => !d.attrs.owesProgress) &&
    m.funcs.toList.all fun fn => !fn.attrs.owesProgress &&
      fn.blocks.toList.all fun b =>
        b.insts.all (fun i => match i with | .call c => !c.attrs.owesProgress | _ => true) &&
          match b.term with
          | .invoke c _ _ => !c.attrs.owesProgress
          | _ => true

/-- **Instruction `i` is a volatile access**: a volatile `load`, `store`, `cmpxchg` or `atomicrmw`,
or a call of `llvm.memcpy`, `llvm.memcpy.inline`, `llvm.memmove` or `llvm.memset` whose
`isvolatile` operand is not the literal false (`volatileBulk`, `IR/Sem/Intrinsic.lean`). -/
def Inst.isVolatile : Inst → Bool
  | .load _ _ _ vol .. | .store _ _ _ _ vol .. | .cmpxchg _ _ _ _ _ _ vol .. => vol
  | .atomicrmw _ _ _ _ _ vol _ _ => vol
  | .call { callee := .intrinsic i, args := [_, _, _, v], .. } =>
    (i matches .memcpy | .memcpyInline | .memmove | .memset) &&
      match v.val with
      | .const (.int _ k) => k.toNat != 0
      | _ => true
  | _ => false

/-- **The module has no volatile access** (`Inst.isVolatile`; module doc, *Volatile accesses*). A
conjunct of the verdict UB (`Module.ThreadsUB`), decided by evaluation (`#guard m.noVolatile`):
the judgement reads a racing volatile read as poison, which may reach a UB position the target's
value does not. -/
def Module.noVolatile (m : Module) : Bool :=
  m.funcs.toList.all fun fn => fn.blocks.toList.all fun b => b.insts.all fun i => !i.isVolatile

/-- **LLVM's safety judgement for a threaded run** of `f` with `args`: the module's alias table `T`
has no statement (`AATable.noTags`, the module doc), no limit of the module is one
the guessing heap does not judge yet (`Module.noForeignLimits`), no function, declaration, call
site or loop owes progress (`Module.noProgressDuties`), and at every redrawable choice function `pick` of the guessing
heap (`Pick.Redraw`: the decoding reaches every choice, as the judgement's "UB whatever its oracle"
reads; the module doc says why), `tprogG`
over `GMem pick` from the start that sets the module up and calls `f` (`gThreadsInit`,
`entrySetup`; `Module.spawns` as the heap's) is safe under LLVM's whole-run
judgement `llvmWhole sm race obs` (`LlvmSafe`): no UB, no run the model does not support, no
consistent run whose graph violates a parameter's clause across threads (`NoXViol`), and no
localized run with a read GlobalOpt's localization can tell (`NoLocUnsup`, `unsupported`). What
it takes from outside the module is listed in the module doc. It does not read `race` (the module
doc): a race counts through the model `sm` only. -/
def Module.SafeThreads (m : Module) (T : AATable) (sm : SplitModel ByteMode ByteLoc Byte O)
    (race : LlvmRule O) (obs : Event → Option O) (cfg : SemCfg) (f : FnId)
    (args : List Val) : Prop :=
  T.noTags = true ∧ m.noForeignLimits = true ∧ m.noProgressDuties = true ∧
    ∀ pick : Pick, Pick.Redraw pick → LlvmSafe sm race obs (tprogG (H := GMem pick) cfg m)
      (gThreadsInit pick (entrySetup m f args) m.spawns)

/-- **A threaded run of `f` with `args` has UB under every reading** (the exact verdict UB): the
module has no volatile access (`Module.noVolatile`), and for each reading of what a faulting move
keeps (`Reading`), at some redrawable choice function `pick` of the guessing heap
(`Pick.Redraw`), the run from the judgement's start has UB under it (`LlvmUB`: at some oracle, a
run that `llvmWhole` accepts reports a fault of kind `ub` or violates a parameter's clause across
threads). A racing volatile read reads poison in the judgement and the target's value on a target
(module doc, *Volatile accesses*), so a module with a volatile access gets no UB verdict. It asks
none of `Module.SafeThreads`'s module conditions: they make the judgement miss UB, never add it. -/
def Module.ThreadsUB (m : Module) (sm : SplitModel ByteMode ByteLoc Byte O)
    (race : LlvmRule O) (obs : Event → Option O) (cfg : SemCfg) (f : FnId)
    (args : List Val) : Prop :=
  m.noVolatile = true ∧ ∀ r : Reading, ∃ pick : Pick, Pick.Redraw pick ∧ LlvmUB sm race obs r (tprogG (H := GMem pick) cfg m)
    (gThreadsInit pick (entrySetup m f args) m.spawns)

/-- **No verdict on a threaded run of `f` with `args`**: some reading has UB (`LlvmUB`, at some
redrawable choice function) and the verdict is not UB (`Module.ThreadsUB`): not every reading has
UB, and LangRef leaves the run's behaviour open there, or the module has a volatile access, whose
racing reads the judgement reads as poison (module doc, *Volatile accesses*). No claim. -/
def Module.ThreadsUndecided (m : Module) (sm : SplitModel ByteMode ByteLoc Byte O)
    (race : LlvmRule O) (obs : Event → Option O) (cfg : SemCfg) (f : FnId)
    (args : List Val) : Prop :=
  (∃ (r : Reading) (pick : Pick), Pick.Redraw pick ∧ LlvmUB sm race obs r (tprogG (H := GMem pick) cfg m)
    (gThreadsInit pick (entrySetup m f args) m.spawns)) ∧ ¬ m.ThreadsUB sm race obs cfg f args

/-- **LLVM's exact safety judgement for a threaded run** of `f` with `args`: the module conditions
of `Module.SafeThreads`, no UB under every reading (`Module.ThreadsUB`), no run on which the
readings differ (`Module.ThreadsUndecided`), and, at every redrawable choice function, no consistent run with
a fault of kind `unsupported` and no localized run with a read GlobalOpt's localization can tell
(`NoLocUnsup`, an `unsupported` verdict). -/
def Module.SafeThreadsExact (m : Module) (T : AATable) (sm : SplitModel ByteMode ByteLoc Byte O)
    (race : LlvmRule O) (obs : Event → Option O) (cfg : SemCfg) (f : FnId)
    (args : List Val) : Prop :=
  T.noTags = true ∧ m.noForeignLimits = true ∧ m.noProgressDuties = true ∧
    ¬ m.ThreadsUB sm race obs cfg f args ∧
    ¬ m.ThreadsUndecided sm race obs cfg f args ∧
    ∀ pick : Pick, Pick.Redraw pick →
      NoFault .unsupported Binding.notWrite Binding.notAccess (llvmWhole sm race obs)
        (tprogG (H := GMem pick) cfg m) (gThreadsInit pick (entrySetup m f args) m.spawns) ∧
      NoLocUnsup sm race obs (tprogG (H := GMem pick) cfg m)
        (gThreadsInit pick (entrySetup m f args) m.spawns)

/-- **LLVM's safety judgement within a stack budget of `b` bytes** (as `SafeCallWithinAt` beside
`SafeCallAt`): the judgement under the budget, and, at every redrawable choice function, no
consistent run with silenced threads ends in `stackOverflow`. `oom`, a missing address in the flat layout, stays an allowed end. -/
def Module.SafeThreadsWithin (m : Module) (T : AATable) (sm : SplitModel ByteMode ByteLoc Byte O)
    (race : LlvmRule O) (obs : Event → Option O) (cfg : SemCfg) (b : Nat) (f : FnId)
    (args : List Val) : Prop :=
  m.SafeThreads T sm race obs { cfg with budget := some b } f args ∧
    ∀ (pick : Pick), Pick.Redraw pick → ∀ po L A (i : Tid),
      RunJ (Judge.ubAlways Binding.notWrite Binding.notAccess (tprogG (H := GMem pick) { cfg with budget := some b } m) po)
        (tprogG (H := GMem pick) { cfg with budget := some b } m) po
        (gThreadsInit pick (entrySetup m f args) m.spawns) L A →
      (i, Fault.err Outcome.stackOverflow) ∈ A → ¬ llvmWhole sm race obs (.fin L)

/-- **LLVM's safety judgement at its default binding** (`llvmDefault obs`, the split model
`llvmDefaultRule`: coherence-only over `rs20` under the race rule, a racing read poison, every
update atomic towards the write it reads, no tearing in coherence, updates that read no write seeing
their predecessors; `Bind/Req.lean`). -/
abbrev Module.SafeThreadsDefault (m : Module) (T : AATable) (obs : Event → Option O) (cfg : SemCfg)
    (f : FnId) (args : List Val) : Prop :=
  m.SafeThreads T llvmDefaultRule (llvmRaceRule RC11.rs20) obs cfg f args

/-- **Its binding is `llvmDefault obs`.** -/
theorem Module.safeThreadsDefault_binding (obs : Event → Option O) :
    llvmBinding llvmDefaultRule (llvmRaceRule RC11.rs20) obs = llvmDefault obs :=
  rfl

/-- **The logs LLVM's safety judgement judges** at `pick` (`Binding.SafeLogs`). -/
def Module.threadLogs (m : Module) (sm : SplitModel ByteMode ByteLoc Byte O)
    (race : LlvmRule O) (obs : Event → Option O) (cfg : SemCfg) (f : FnId)
    (args : List Val) (pick : Pick) : List (Ev Event BAcc) → Prop :=
  (llvmBinding sm race obs).SafeLogs (tprogG (H := GMem pick) cfg m)
    (gThreadsInit pick (entrySetup m f args) m.spawns)

namespace Module

variable {m : Module} {T : AATable} {sm : SplitModel ByteMode ByteLoc Byte O}
  {race : LlvmRule O} {obs : Event → Option O} {cfg : SemCfg} {f : FnId} {args : List Val}

/-- **The judgement, unfolded** to `ReportsJ (Judge.ubAlways notWrite notAccess p po)`,
`NoFault .unsupported`, `NoXViol` and `NoLocUnsup` over the guessing heap. -/
theorem safeThreads_iff :
    m.SafeThreads T sm race obs cfg f args ↔
      T.noTags = true ∧ m.noForeignLimits = true ∧ m.noProgressDuties = true ∧
      ∀ pick : Pick, Pick.Redraw pick → (∀ po : POrc, ¬ ReportsJ (Judge.ubAlways Binding.notWrite Binding.notAccess (tprogG (H := GMem pick) cfg m) po)
        (llvmWhole sm race obs) (tprogG (H := GMem pick) cfg m) po
        (gThreadsInit pick (entrySetup m f args) m.spawns)) ∧
      NoFault .unsupported Binding.notWrite Binding.notAccess (llvmWhole sm race obs)
        (tprogG (H := GMem pick) cfg m) (gThreadsInit pick (entrySetup m f args) m.spawns) ∧
      NoXViol sm race obs (tprogG (H := GMem pick) cfg m)
        (gThreadsInit pick (entrySetup m f args) m.spawns) ∧
      NoLocUnsup sm race obs (tprogG (H := GMem pick) cfg m)
        (gThreadsInit pick (entrySetup m f args) m.spawns) :=
  Iff.rfl

/-- **For a module that spawns, from the guessing heap's default start** (`gThreadsInit` with
`spawns` left at `true`). -/
theorem safeThreads_iff_of_spawns (h : m.spawns = true) :
    m.SafeThreads T sm race obs cfg f args ↔
      T.noTags = true ∧ m.noForeignLimits = true ∧ m.noProgressDuties = true ∧
      ∀ pick : Pick, Pick.Redraw pick → (∀ po : POrc, ¬ ReportsJ (Judge.ubAlways Binding.notWrite Binding.notAccess (tprogG (H := GMem pick) cfg m) po)
        (llvmWhole sm race obs) (tprogG (H := GMem pick) cfg m) po
        (gThreadsInit pick (entrySetup m f args))) ∧
      NoFault .unsupported Binding.notWrite Binding.notAccess (llvmWhole sm race obs)
        (tprogG (H := GMem pick) cfg m) (gThreadsInit pick (entrySetup m f args)) ∧
      NoXViol sm race obs (tprogG (H := GMem pick) cfg m) (gThreadsInit pick (entrySetup m f args)) ∧
      NoLocUnsup sm race obs (tprogG (H := GMem pick) cfg m) (gThreadsInit pick (entrySetup m f args)) := by
  rw [safeThreads_iff, h]

/-- **The judgement gives `ReportsJ (Judge.keep notWrite)`'s** (`reportsJ_ubAlways_sound`). -/
theorem SafeThreads.not_reportsJ_keep (h : m.SafeThreads T sm race obs cfg f args) (pick : Pick)
    (hp : Pick.Redraw pick) (po : POrc) :
    ¬ ReportsJ (Judge.keep Binding.notWrite) (llvmWhole sm race obs)
      (tprogG (H := GMem pick) cfg m) po (gThreadsInit pick (entrySetup m f args) m.spawns) :=
  (reportsJ_ubAlways_sound ((h.2.2.2 pick hp).1 po)).2.1

/-- **And letter-first's** (`reportsJ_ubAlways_sound`). -/
theorem SafeThreads.not_reports_letterFirst (h : m.SafeThreads T sm race obs cfg f args) (pick : Pick)
    (hp : Pick.Redraw pick) (po : POrc) :
    ¬ LetterFirst.Reports (llvmWhole sm race obs) (tprogG (H := GMem pick) cfg m) po
      (gThreadsInit pick (entrySetup m f args) m.spawns) :=
  (reportsJ_ubAlways_sound ((h.2.2.2 pick hp).1 po)).2.2

/-- **And LangRef's letter's**, read as `ReportsJ (Judge.unexec notWrite notAccess p po)`: a
faulting operation's writes removed, its reads too when it is UB whatever its oracle
(`ReportsJ.ubAlways_of_unexec`). -/
theorem SafeThreads.no_reportsUnexec (h : m.SafeThreads T sm race obs cfg f args) (pick : Pick)
    (hp : Pick.Redraw pick) (po : POrc) :
    ¬ ReportsJ (Judge.unexec Binding.notWrite Binding.notAccess (tprogG (H := GMem pick) cfg m) po) (llvmWhole sm race obs)
      (tprogG (H := GMem pick) cfg m) po (gThreadsInit pick (entrySetup m f args) m.spawns) :=
  fun hl => (h.2.2.2 pick hp).1 po hl.ubAlways_of_unexec

/-- **The exact judgement, unfolded**: the module conditions, no reading with UB at any redrawable
choice function (`LlvmUB`), no `unsupported` end and no localized run GlobalOpt's localization can
tell. -/
theorem safeThreadsExact_iff :
    m.SafeThreadsExact T sm race obs cfg f args ↔
      T.noTags = true ∧ m.noForeignLimits = true ∧ m.noProgressDuties = true ∧
      (∀ (r : Reading) (pick : Pick), Pick.Redraw pick → ¬ LlvmUB sm race obs r
        (tprogG (H := GMem pick) cfg m) (gThreadsInit pick (entrySetup m f args) m.spawns)) ∧
      ∀ pick : Pick, Pick.Redraw pick →
        NoFault .unsupported Binding.notWrite Binding.notAccess (llvmWhole sm race obs)
          (tprogG (H := GMem pick) cfg m) (gThreadsInit pick (entrySetup m f args) m.spawns) ∧
        NoLocUnsup sm race obs (tprogG (H := GMem pick) cfg m)
          (gThreadsInit pick (entrySetup m f args) m.spawns) := by
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  rw [← and_assoc]
  refine and_congr ⟨fun ⟨hu, hd⟩ r pick hp hr => hd ⟨⟨r, pick, hp, hr⟩, hu⟩, fun h => ⟨fun hu => ?_,
    fun ⟨⟨r, pick, hp, hr⟩, _⟩ => h r pick hp hr⟩⟩ Iff.rfl
  obtain ⟨pick, hp, hr⟩ := hu.2 .whole
  exact h _ pick hp hr

/-- **The judgement keeps every claim of the exact one**: it excludes UB under every reading at
every redrawable choice function (`LlvmSafe.not_llvmUB`). -/
theorem SafeThreads.exact (h : m.SafeThreads T sm race obs cfg f args) :
    m.SafeThreadsExact T sm race obs cfg f args :=
  safeThreadsExact_iff.mpr ⟨h.1, h.2.1, h.2.2.1, fun r pick hp => (h.2.2.2 pick hp).not_llvmUB r,
    fun pick hp => ⟨(h.2.2.2 pick hp).2.1, (h.2.2.2 pick hp).2.2.2⟩⟩

/-- **UB under every reading from one redrawable choice function**: every reading reports at
`pick` (`ReportsEvery`, each at an oracle of its own), so each has UB there, in a module with no
volatile access (`hv`). -/
theorem threadsUB_of_reportsEvery {pick : Pick} (hp : Pick.Redraw pick)
    (h : ReportsEvery Binding.notWrite Binding.notAccess (llvmWhole sm race obs)
      (tprogG (H := GMem pick) cfg m) (gThreadsInit pick (entrySetup m f args) m.spawns))
    (hv : m.noVolatile = true) :
    m.ThreadsUB sm race obs cfg f args :=
  ⟨hv, fun r => let ⟨po, hr⟩ := h r; ⟨pick, hp, po, .inl hr⟩⟩

/-- **UB under every reading refutes the judgement.** -/
theorem ThreadsUB.not_safeThreads (h : m.ThreadsUB sm race obs cfg f args) :
    ¬ m.SafeThreads T sm race obs cfg f args :=
  fun hs => hs.exact.2.2.2.1 h

/-- **So does a run on which the readings differ**: the judgement makes no claim there. -/
theorem ThreadsUndecided.not_safeThreads (h : m.ThreadsUndecided sm race obs cfg f args) :
    ¬ m.SafeThreads T sm race obs cfg f args :=
  fun hs => hs.exact.2.2.2.2.1 h

/-- **When no faulting move logs a memory access, at any redrawable choice function and oracle, the
judgement is the exact one** (`llvmSafe_iff_of_fixed`). -/
theorem safeThreads_iff_exact_of_fixed
    (hfix : ∀ (pick : Pick), Pick.Redraw pick → ∀ po, FaultsFixed Binding.notWrite Binding.notAccess
      (tprogG (H := GMem pick) cfg m) po) :
    m.SafeThreads T sm race obs cfg f args ↔ m.SafeThreadsExact T sm race obs cfg f args := by
  rw [safeThreadsExact_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  exact ⟨fun h => ⟨fun r pick hp => (h pick hp).not_llvmUB r,
      fun pick hp => ⟨(h pick hp).2.1, (h pick hp).2.2.2⟩⟩,
    fun ⟨h, hu⟩ pick hp => (llvmSafe_iff_of_fixed (hfix pick hp)).mpr ⟨fun r => h r pick hp,
      (hu pick hp).1, (hu pick hp).2⟩⟩

/-- **The chain for LLVM** (`Binding.safe_of_chain` at every redrawable `pick`): the judgement, from a program
`p` over a sequential memory that logs LLVM's byte accesses, with
* `hseq`: `p` reports no UB under its judgement (`keep'`, `drop'`, `Mdl'`);
* `hreal`: `p`'s runs realize the SC executions of the judged logs' label functions;
* `hfree`: race freedom (`Free`) of the SC executions `p`'s runs realize;
* `hdrf`: DRF-SC for `sm` over the judged logs, giving each consistent one `RF`;
* `hsim`, `hsimU`: the simulations of the guessing heap's consistent, `RF` runs that report UB, or
  end `unsupported`, by `p`'s; `hseqU`: no consistent run of `p` ends `unsupported`;
* `hx`: no consistent run of the guessing heap violates a parameter's clause across threads
  (`NoXViol`), a link stated as a hypothesis, as race freedom was before the pool's logic gave it;
* `hloc`: no localized run of the guessing heap has a read GlobalOpt's localization can tell
  (`NoLocUnsup`), a link stated as a hypothesis too (`noLocUnsup_of_winsApart` gives it where the
  windows of one function never overlap across threads);
and the module conditions `hT` (`AATable.noTags`), `hm` (`Module.noForeignLimits`) and `hpd`
(`Module.noProgressDuties`). -/
theorem safeThreads_of_chain {σ' μ' ε' E' C' R' : Type}
    {p : Prog σ' μ' ε' E' C' R' (Concurrency.Access ByteLoc Byte ByteMode)}
    {k₀' : Cfg σ' μ' E' C' R'}
    {keep' drop' : Ev E' (Concurrency.Access ByteLoc Byte ByteMode) → Bool}
    {Mdl' : RunModel (Ev E' (Concurrency.Access ByteLoc Byte ByteMode))} {obs' : E' → Option O}
    {src : Sourceless} {Free : Graph ByteMode ByteLoc Byte O → Prop}
    {RF : List (Ev Event BAcc) → Prop}
    (hT : T.noTags = true) (hm : m.noForeignLimits = true) (hpd : m.noProgressDuties = true)
    (hseq : ∀ po, ¬ ReportsJ (Judge.ubAlways keep' drop' p po) Mdl' p po k₀')
    (hseqU : NoFault .unsupported keep' drop' Mdl' p k₀')
    (hreal : ∀ pick, Pick.Redraw pick → ScRealized p k₀' obs'
      ((llvmBinding sm race obs).LogLabs (m.threadLogs sm race obs cfg f args pick)) src)
    (hfree : ∀ pick, Pick.Redraw pick → ScRealized p k₀' obs'
        ((llvmBinding sm race obs).LogLabs (m.threadLogs sm race obs cfg f args pick)) src →
      ScFree ((llvmBinding sm race obs).LogLabs (m.threadLogs sm race obs cfg f args pick)) src
        Free)
    (hdrf : ∀ pick, Pick.Redraw pick →
      (llvmBinding sm race obs).DrfSc (m.threadLogs sm race obs cfg f args pick) src Free RF)
    (hsim : ∀ pick, Pick.Redraw pick → SimUB Binding.notWrite Binding.notAccess (llvmBinding sm race obs).wholeModel
      RF (tprogG (H := GMem pick) cfg m) (gThreadsInit pick (entrySetup m f args) m.spawns) keep'
      drop' Mdl' p k₀')
    (hsimU : ∀ pick, Pick.Redraw pick → SimFault .unsupported Binding.notWrite Binding.notAccess
      (llvmBinding sm race obs).wholeModel RF (tprogG (H := GMem pick) cfg m)
      (gThreadsInit pick (entrySetup m f args) m.spawns) keep' drop' Mdl' p k₀')
    (hx : ∀ pick, Pick.Redraw pick → NoXViol sm race obs (tprogG (H := GMem pick) cfg m)
      (gThreadsInit pick (entrySetup m f args) m.spawns))
    (hloc : ∀ pick, Pick.Redraw pick → NoLocUnsup sm race obs (tprogG (H := GMem pick) cfg m)
      (gThreadsInit pick (entrySetup m f args) m.spawns))
    (hrule : ∀ l l' k, race.err l l' = some k → k.allowed = true := by intro _ _ _ h; cases h) :
    m.SafeThreads T sm race obs cfg f args :=
  ⟨hT, hm, hpd, fun pick hp => LlvmSafe.of_safe (Binding.safe_of_chain hseq hseqU (hreal pick hp)
    (hfree pick hp) (hdrf pick hp) (hsim pick hp) (hsimU pick hp)
    (Binding.NoGraphErr.of_allowed hrule fun _ _ h => h.elim)) (hx pick hp) (hloc pick hp)⟩

section Guarded

open FVM.Memory FVM.Memory.MemModel

variable {μ' Blk Cell Info Γ : Type} {Op : Type → Type} {Err' : Type}
  [MemModel μ' Blk ByteLoc Cell Info Γ Op Err'] {σ' ε' E' C' R' X' : Type}
  {p : Prog σ' μ' ε' E' C' R' (Concurrency.Access ByteLoc Byte ByteMode)}
  {k₀' : Cfg σ' μ' E' C' R'}

/-- **The chain for LLVM from a proof of the sequential program with the guard discipline**
(`Binding.safe_of_chain_guarded` at every redrawable `pick`): the sequential program's freedom from UB and
from `unsupported` ends, and the race freedom (`RaceFreeA rs`) of the SC executions its runs
realize, come from its `PSpec`; the realizability (`hreal`), DRF-SC over the judged logs (`hdrf`),
the simulations (`hsim`, `hsimU`), the absence of cross-thread violations (`hx`, `NoXViol`) and of
localized runs GlobalOpt's localization can tell (`hloc`, `NoLocUnsup`) stay hypotheses, beside the
module conditions. -/
theorem safeThreads_of_chain_guarded
    {keep' drop' : Ev E' (Concurrency.Access ByteLoc Byte ByteMode) → Bool}
    {Mdl' : RunModel (Ev E' (Concurrency.Access ByteLoc Byte ByteMode))} {obs' : E' → Option O}
    {src : Sourceless} {RF : List (Ev Event BAcc) → Prop}
    (hT : T.noTags = true) (hm : m.noForeignLimits = true) (hpd : m.noProgressDuties = true)
    (sp : PSpec p X')
    {tp : SEAssn Blk ByteLoc Cell Info ε' σ' E'}
    (hQE : ∀ i x v c, sp.QE i x v c = kindQE p.kind tp)
    (h₀ : ∀ po, ∃ g₀ : Ghost X', PInv sp po g₀ k₀') {Sh : ByteLoc → Prop}
    {gd : ByteLoc → ByteLoc} (hG : sp.Guarded Sh gd) {ms : ByteLoc → ByteMode → Prop}
    (hms : ∀ l md md', ms l md → ms l md' → ModeClass.apart md md' = false) (hA : sp.AtomIn ms)
    (hNR : ∀ po, NoReuse p po k₀') {rs : RE ByteMode ByteLoc Byte O} (hrs : RsChain rs)
    (hreal : ∀ pick, Pick.Redraw pick → ScRealized p k₀' obs'
      ((llvmBinding sm race obs).LogLabs (m.threadLogs sm race obs cfg f args pick)) src)
    (hdrf : ∀ pick, Pick.Redraw pick → (llvmBinding sm race obs).DrfSc (m.threadLogs sm race obs cfg f args pick) src
      (fun H => H.RaceFreeA rs) RF)
    (hsim : ∀ pick, Pick.Redraw pick → SimUB Binding.notWrite Binding.notAccess (llvmBinding sm race obs).wholeModel
      RF (tprogG (H := GMem pick) cfg m) (gThreadsInit pick (entrySetup m f args) m.spawns) keep'
      drop' Mdl' p k₀')
    (hsimU : ∀ pick, Pick.Redraw pick → SimFault .unsupported Binding.notWrite Binding.notAccess
      (llvmBinding sm race obs).wholeModel RF (tprogG (H := GMem pick) cfg m)
      (gThreadsInit pick (entrySetup m f args) m.spawns) keep' drop' Mdl' p k₀')
    (hx : ∀ pick, Pick.Redraw pick → NoXViol sm race obs (tprogG (H := GMem pick) cfg m)
      (gThreadsInit pick (entrySetup m f args) m.spawns))
    (hloc : ∀ pick, Pick.Redraw pick → NoLocUnsup sm race obs (tprogG (H := GMem pick) cfg m)
      (gThreadsInit pick (entrySetup m f args) m.spawns))
    (hrule : ∀ l l' k, race.err l l' = some k → k.allowed = true := by intro _ _ _ h; cases h) :
    m.SafeThreads T sm race obs cfg f args :=
  ⟨hT, hm, hpd, fun pick hp => LlvmSafe.of_safe (Binding.safe_of_chain_guarded sp hQE h₀ hG hms hA
    hNR hrs (hreal pick hp) (hdrf pick hp) (hsim pick hp) (hsimU pick hp)
    (Binding.NoGraphErr.of_allowed hrule fun _ _ h => h.elim)) (hx pick hp) (hloc pick hp)⟩

end Guarded

end Module

end LLVM2Lean.IR
