import LLVM2Lean.IR.Concurrency.Bind.ByteLab
import LLVM2Lean.IR.Concurrency.Bind.OsLoc
import LLVM2Lean.IR.Concurrency.Bind.Req
import LLVM2Lean.IR.Concurrency.Bind.Draw
import LLVM2Lean.IR.Concurrency.Bind.Guess
import LLVM2Lean.IR.Concurrency.Bind.GuessFrame
import LLVM2Lean.IR.Concurrency.Bind.Onto
import LLVM2Lean.IR.Concurrency.Bind.Extend
import LLVM2Lean.IR.Concurrency.Bind.OneThread
import LLVM2Lean.IR.Concurrency.Bind.Lawful
import LLVM2Lean.IR.Concurrency.Bind.StepShape
import LLVM2Lean.IR.Concurrency.Bind.Whole
import LLVM2Lean.IR.Concurrency.Bind.LogShape
import LLVM2Lean.IR.Concurrency.Bind.WholeJ
import LLVM2Lean.IR.Concurrency.Bind.Convex
import LLVM2Lean.IR.Concurrency.Bind.Poison
import LLVM2Lean.IR.Concurrency.Bind.RuleRun
import LLVM2Lean.IR.Concurrency.Bind.RuleLaunch
import LLVM2Lean.IR.Concurrency.Bind.Ticks
import LLVM2Lean.IR.Concurrency.Bind.Redraw
import LLVM2Lean.IR.Concurrency.Bind.RedrawSem
import LLVM2Lean.IR.Concurrency.Bind.Letter
import LLVM2Lean.IR.Concurrency.Bind.UBAlways
import LLVM2Lean.IR.Concurrency.Bind.Live
import LLVM2Lean.IR.Concurrency.Bind.Nofree
import LLVM2Lean.IR.Concurrency.Bind.XThread
import LLVM2Lean.IR.Concurrency.Bind.Judge

/-!
# LLVM's bindings to the memory models

(docs: memory model and atomic orderings, "The bindings to the memory models"; memory model and
atomic orderings, "Tearing mixed sizes and scopes")

* `Bind.ByteLab`: an access's label as one label per byte (`ILab.expand`), at byte modes that
  keep the access's mode, group, extent and the byte's index (`ByteMode`).
* `Bind.OsLoc`: the OS's ghost words, eight bytes per kernel word in the null block from `osBase`
  (`osLoc`, `osLoc_disjoint`), and the OS bytes (`OsByte`), which no program access reaches.
* `Bind.Req`: the bindings' requests (`BReq`, one access each), the guessing memory (stateless, its
  choices each byte's value and source and each write's coherence key), the sequential memory
  (bytes, at their initial values `llvmInit` at first), the labels of a request (`BReq.qlab`), the
  models and bindings indexed by base, update atomicity and tearing (`llvmModel`, `llvmBind`;
  `llvmSC`, `llvmRC11` and the other named ones are abbreviations), with the obligations every model
  gives them.
* `Bind.Guess`: the guessing heap (`GMem pick`), the third shared heap, whose reads take their
  bytes from the oracle and whose accesses are the bindings' requests; every log a pool run of a
  module reaches over it is one the guessing memory reaches (`tprogG_greaches`).
* `Bind.GuessFrame`: the guessing heap's frame law (`instLHeapFrameGMem`): its requests write
  only the heap and the oracle counters (`fixes_gAccess`).
* `Bind.Onto`, `Bind.Extend`, `Bind.OneThread`: the decoder's completeness, its nonemptiness and
  one-thread agreement for every fit index (`LlvmIx.Ok`), coherence-only included.
* `Bind.Lawful`: the bindings are lawful, in order and as a whole, from the obligations their
  model gives (`LlvmOk`; `llvmSC_lawful`, `llvmRC11_lawful`).
* `Bind.StepShape`: what LLVM's thread steps end in: never a barrier request, at every heap
  (`tprogG_noBarReq`, the bridge's `Prog.NoBarReq`); what the mutex's steps return around their
  access (`RetsSame`: `syncCasRes_same`, `lockThen_same`).
* `Bind.Whole`: the whole-run and the in-order judgement of a module's runs: a report in order is
  one as a whole (`llvm_reports_whole_of_runModel`); the converse under truncation given the
  closure of the runs under facet re-orderings (`llvm_reports_stop_whole_iff`), which the
  programs over requests have and LLVM's multi-threaded modules lack (a step logs one access per
  byte, `llvm_acc_many`), so that the converse holds of them only vacuously.
* `Bind.LogShape`: the operations each thread step appends to the guessing heap's log have the
  bridge's step shape (`tstep_appends`, `llvmLogShapeOn`; one lemma per definition of the
  semantics, tactic `log_shape`) in every module `ModOk` admits (no call passing two `writable`
  arguments or a `byval` one before a `writable` one, nor a `byval` argument with a result that asks
  `dereferenceable` bytes, each checked against every callee the module declares, nor an intrinsic
  call whose result asks some; decided by `Module.logOk`), from every state, on the controls the
  runs reach; the bridge over whole steps
  with that shape proved
  (`llvm_reports_stop_whole_iff_logShape`, `llvmSC_`/`llvmRC11_reports_stop_whole_iff_logShape`).
* `Bind.WholeJ`: the group bridge's graph condition for the bindings with update atomicity among
  joint sources (`llvmSCJ` under `llvmSC`'s condition, `grpAcyclic_scJ_updRaceFree`; `llvmRC11J` with
  `JointFirstJoint`, `grpAcyclic_rc11J`) and for RC11 under LangRef's race rule
  (`JointFirstPredRaceFree`, `grpAcyclic_rc11_raceVal`); DRF-SC to SC at the default on one
  graph, with no convexity hypothesis (`llvmDrfScNoTear`).
* `Bind.Convex`: the accesses of the graph of every log the guessing memory reaches are convex in
  program order when it has no cycle (`accConvex_of_greaches`), the hypothesis DRF-SC through
  updates read in two parts takes (`sc_of_cohJA`); a log the default accepts has acyclic program
  order (`llvmDefault_po_irrefl`).
* `Bind.Poison`: the bindings under LangRef's race rule (`llvmPoison`, `llvmSCPoison`,
  `llvmRC11Poison`: a racing read reads poison), lawful on whole runs (`llvmSCPoison_lawfulW`,
  `llvmRC11Poison_lawfulW`), the model's judgement on race-free logs (`llvmPoison_wcons_iff`).
* `Bind.Letter`: the runs judged letter-first: LLVM's safety judgement
  `ReportsJ (Judge.ubAlways notWrite notAccess p po)` over the guessing heap (its facade
  `Module.SafeThreads`, `IR/Concurrency/Safety.lean`) and the weaker
  `ReportsJ (Judge.keep notWrite)` it may be weakened to once that is proved to cover the letter
  (`llvm_reportsTK`, `llvm_no_ub_u`), their relation to LangRef's letter, read as the Core's
  judgement with each faulting operation unexecuted (`Judge.unexec`; `llvm_letter_toK`,
  `llvm_letter_toU`), and the model's part of keeping a faulting move's reads under SC and RC11
  (`llvmSC_wcons_insert`, `llvmRC11_wcons_insert`).
* `Bind.UBAlways`: a move whose access the records refuse is UB whatever its oracle, for every
  program over the guessing heap (`UBAlways`): at a load (`tprogG_load_ubAlways`,
  `tprogG_load_check_ubAlways`), a `cmpxchg` or an `atomicrmw` (`tprogG_cmpxchg_ubAlways`,
  `tprogG_atomicrmw_ubAlways`), from the frame step around its request
  (`tprogG_ubAlways_of_fnStep`); at a `byval` argument's ABI step (`checkAbi_byval_fails`). An
  access only `memory(...)`'s exemption of another thread's stack block could allow is
  `unsupported` at the end of the step, after the access's own UB (`checkForeign_keeps`).
* `Bind.RuleRun`: an executable sample of their runs (`ruleRun`): the pool over a logging heap
  whose racing loads read poison, the racing reads found by vector clocks and iterated to a
  fixpoint; it runs the litmus programs under the rule (`scripts/litmus/rule.py`).
* `Bind.RuleLaunch`: the same sample over a GPU launch (`ruleLaunchWith`), the launch's pool program
  over the poisoning heap behind the region check.
* `Bind.Ticks`: LLVM's thread program reads its oracles at its own counters on the controls its runs
  reach (`tprogG_tickLocalOn`, from the semantics-wide lemmas of `Bind.TicksSem`), and a module's
  whole-run report under LLVM's judgement is an in-order one at a re-labelled oracle, with no keys,
  given the draws and, for each accepted stopping log, the moves acyclic with the faulting move a
  sink along `po ∪ rf` and an order of address reuse (`Binding.BlockAcyclicLive`), over a
  truncation-exact split model with a local happens-before (`llvm_reports_relabel`).
* `Bind.Redraw`, `Bind.RedrawSem`: the guessing heap's requests and the semantics over it draw
  their choices again from another log (`heapRedraw_of_pick`, `threadRedraw`, `tprogG_redrawLog`);
  with nothing shared beside the log, that is the draws of `Prog.RedrawOn` with no keys,
  for every module (`tprogG_redrawOn`, `llvm_reports_relabel_entry_redraw`).
* `Bind.Live`, `Bind.Nofree`, `Bind.Judge`: LLVM's liveness view (`llvmLive`), address reuse and
  `nofree` judged on the graph of every prefix (`llvmAddrOk`, `llvmNofreeOk`), and LLVM's
  judgements, the model intersected with both (`llvmWhole`, `llvmRun`; `LlvmSafe`).
-/
