import LLVM2Lean.IR.Concurrency.Bind.Lawful
import FVM.Libraries.Memory.Binding.RunPo
import FVM.Libraries.Memory.WeakModels.Extension.Coh
import FVM.Libraries.Memory.Binding.DRF.Binding
import LLVM2Lean.IR.Concurrency.Bind.Poison
import LLVM2Lean.IR.Concurrency.Bind.StepShape
import FVM.Core.Choice.Partial
import FVM.Libraries.Memory.WeakModels.Extension.Update
import FVM.Libraries.Concurrency.Pool.Replay

/-!
# LLVM's runs under the whole-run judgement

(docs: memory model and atomic orderings, "From whole runs to in-order runs")

The LLVM bindings judge the pool's runs of a module over the guessing heap (`tprogG` at
`GMem pick`, `IR/Concurrency/Bind/Guess.lean`): every log such a run reaches is one the bindings'
guessing memory reaches (`tprogG_greaches`). This module relates the two judgements of those runs,
the whole-run one (`Binding.wholeModel`, the one LangRef's race rule needs) and the in-order one
(`Binding.runModel`), on the runs that end at their first fault (`PostUB.stop`):

* **a report in order is one as a whole**, for every module, choice function, model and oracle
  (`llvm_reports_whole_of_runModel`, from `Binding.reports_whole_of_runModel`);
* **the bridge's hypotheses on logs hold** of every run of a module that ends at its first fault
  (`llvm_stop_causalPo`, from `Binding.stop_commonPo_of`; the thread program never requests a
  barrier, `tprogG_noBarReq`, `IR/Concurrency/Bind/StepShape.lean`): its labelled entries about a
  common thread are in program order and its unlabelled ones about their own thread;
* **the converse holds when the runs with a `ub` fault are closed under facet re-orderings**
  (`llvm_reports_stop_whole_iff`, from `Binding.reports_stop_whole_iff_of`), for SC and RC11
  (`llvmSC_reports_stop_whole_iff`, `llvmRC11_reports_stop_whole_iff`).

**The causal closure is false for LLVM's multi-threaded modules**, so the converse above holds of
them only vacuously: a step emits several events, and a module with a `ub` run in which another
thread's event can be moved between two bytes of one step has a facet re-ordering that no run
produces. The direction verification needs, a whole-run report to an in-order one, holds for
LLVM's bindings without the rule over a base fit in order (`llvmBind ix .model` with
`ix.base.InOrder`: SC or RC11, whose models are truncation-exact), which the bridges serve, at a
re-labelled oracle and given the moves' acyclicity (`BlockAcyclicLive`;
`llvm_reports_relabel_entry_redraw`, `IR/Concurrency/Bind/RedrawSem.lean`). For
the bindings under the rule (`llvmPoison`, `llvmDefault`) with their own `runModel` as the
in-order side it is false, even on `po ∪ rf`-acyclic runs: a plain read that races only with a
write after it along `po ∪ rf` but not along happens-before (through a relaxed `rf` edge) reads
poison with no source, does not race in any prefix that ends at it, and is rejected there when a
write happens before it, so its whole-run report has no re-ordering accepted in order. The Core
route over whole steps (`Binding.reports_stop_whole_iff_blocks_of`) re-orders the moves of a run
whole and asks two things of the module: its runs that end at their first fault closed under such
re-orderings (`StopBlockClosed`), not proved, and their moves acyclic along `po ∪ rf`
(`BlockAcyclic`), reduced below to the steps' shape and the graphs' acyclicity
(`LlvmGrpAcyclic`). The route the programs over requests take to either closure
(`Binding.reinterleaveClosed`, `stopBlockClosed`: a blind program) does not apply:
* **a step emits several events**: a request logs one access per byte (`llvm_acc_many`: an `i16`
  write logs two), and a copy logs a read request and a write request; a facet re-ordering may put
  another thread's event between two bytes of one step, which no run does;
* **the pool's memory is read**: each request first runs on the heap's own records (`kAccess`:
  allocation, liveness, bounds), which the log mirrors in each block's record bytes (`gFree` reads
  the end byte and writes it with release, `gPop` writes the lifetime bytes dead); what still
  blocks the closure is the pick, which reads the log (`pickSC`): `tprogG_keyRelabelOn` covers it
  for the relabelling only, and `StopBlockClosed` stays unproved;
* **the choices may read the shared part** (`Pick` sees the log, `pickSC` reads its last writes),
  so a re-ordered run under the same oracle may choose differently;
* **a step's memory events are whole operations** (`LShared.ext`), so the hook is not free
  (`Prog.ExtFree`: no operation logs the second byte of an access alone), which the re-ordering of
  a blind program's moves asks (`MoveSys.reorderB`).
Closing it needs the records judged from the log (guessed, shown in events and checked) or kept as
keys (`Prog.KeyBlind`, a failed check as its `fail`, with a keyed bridge, not built), and the pick
drawn from the oracle (`Prog.KeyRelabelOn` on the controls `CtlCond S` admits, with
`Prog.Assembles`; `tprogG_keyRelabelOn`, `IR/Concurrency/Bind/Ticks.lean`, reduces it to the
steps' redraws) or independent of the shared part.

**What the steps and the graphs must satisfy for `BlockAcyclic`**: every step of `tprogG` a run
makes, as the pool answers it, reads before it writes but for the updates of one access
(`Lab.GrpReadsFirst` and `UpdOne` on the bindings' labels of its events: its reads, then the bytes
of at most one read-modify-write, in order, then its writes), and the graph of every run that ends
at its first fault and is consistent as a whole is acyclic up to its writing accesses
(`LlvmGrpAcyclic`: `Graph.GrpAcyclic` with `SameAcc`). Together they make the moves of such runs
acyclic along `po ∪ rf` (`blockAcyclic_sameAcc`), so the converse above over whole steps holds given
the closure (`llvm_reports_stop_whole_iff_logShape`, `IR/Concurrency/Bind/LogShape.lean`). The
steps' shape follows from the operations each thread step appends to the guessing heap's log
(`LlvmLogShape`, `OpsShape`). Asked of every control, that condition is false of every module (a
setup appends anything); on the controls the runs reach it is proved for the modules `ModOk` admits
(`IR/Concurrency/Bind/LogShape.lean`, `stopMoves_shape`). The graphs' acyclicity is proved under the
race rule and from race conditions otherwise, below.

* **Requests have the shape** (`accs_shape`: `accs_grpReadsFirst`, `accs_updOne`): a `load` logs
  reads only, one per byte; a `store` writes only; an `atomicrmw` and a successful `cmpxchg` log one
  update per byte, byte `i` at position `i`; a failed `cmpxchg` reads only; a fence is one label. So
  does a step that issues one request. What is left of the steps' shape is the steps that issue
  several requests or events: a copy (`memcpy`, `memmove`) issues a read request, then a write
  request, which passes; every other step that both reads and writes (`realloc`, a call's `byval`
  copies and `writable` store-backs) must issue its read requests first and at most one update
  request. A call does so but for its store-backs (`evalCallArgs`, `IR/Sem/Step.lean`): its check
  pass makes every read but a store-back's (`checkCallArgs`), the store-backs' write checks write
  nothing (`checkStoreBacks`), then its write pass makes every copy and store-back (`makeCopies`). So a call with two `byval` arguments
  logs both sources' reads, then each copy's marker and bytes (`evalCallArgs_appends`,
  `IR/Concurrency/Bind/LogShape.lean`); two copies made in turn, each read then written, would fail
  the shape (`not_grpReadsFirst_of_pos`). Over the guessing heap a `writable` argument's store-back
  reads the bytes it stores back in the write pass, then writes them (`gStoreBack`), so a call with
  two `writable` arguments, or a `byval` argument before a `writable` one, fails it;
  `pthread_create`'s step is its creation alone (the id is stored at the thread's next step,
  `IR/Concurrency/ThreadLib.lean`), and a store before the creation in one step would fail, since a
  join of the child attempted before its creation enters at the creation; `pthread_join`'s wake-up
  is the join alone; a blocking primitive makes one atomic access per pool step (the mutex's 32-bit
  `cmpxchg` is one update group); an environment frame's step logs nothing on the logging heap
  (`IR/Concurrency/LogHeap.lean`). Two read-modify-writes in one step fail `UpdOne`: with a step
  `[rd x; wr y]` of another thread reading the first and written by the second, they close a cycle
  of steps that is no cycle of events.
* **A writing access is a run of its thread, inside one move** (`wruns_of_greaches`,
  `winv_of_greaches`): a request logs its accesses together, one per byte, so in the graph of every
  log the guessing memory reaches the bytes of a writing access (a store or an update, atomic or
  not) are consecutive events of its thread, byte `j` at its first byte (`firstByte`) plus `j`, all
  with one key when the access is atomic (`WInv`). Each move of a module's run that ends at its
  first fault is, alone and with the moves before it, such a log (`stopMoves_greaches`, from
  `Binding.greaches_of_moves`), so an access lies in one move (`sameAcc_block`), and the updates of
  a move, one access's bytes by `UpdOne`, are one access of the graph (`blkUpd_sameAcc`).
* **The accesses must be convex together, not each alone**: a group convex in `(po ∪ rf)⁺` keeps a
  cycle of steps through it a cycle of events only when the cycle crosses no other group entered
  after it is left; two updates of two locations, each entered at its second location and left at
  its first through a load and a store of other steps, form a cycle of four steps that no run of
  whole steps produces while each group is convex and SC on bytes accepts the graph
  (`FVM/Tests/Memory/Binding/GroupBridge.lean`, `cross`). The rank is each writing access's
  first byte (`grpAcyclic_of_winv`, from `Graph.grpAcyclic_of_rfEntry`), which leaves the
  reads-from edges into an access's later bytes from outside it: each must lead from its source's
  first byte to the access's first byte in an acyclic order containing `po ∪ rf`.
* **Happens-before keeps the rank** (`RankLe`, `rankLe_rf_of_hb`, `grpAcyclic_of_updRaceFree`). An
  edge from an atomic writing access of the reader's extent (`JointAtomic`) is the model's to
  order. Every other edge into a later byte (from a plain write, from an access of another extent,
  into an update at `syncscope("singlethread")`, plain across threads) races with its source
  unless happens-before orders them, so when no update races with what it reads at a later byte
  (`UpdRaceFree`) it is happens-before (`hb_of_noRace`), and happens-before lifts to the first
  bytes: its last step into the reader is program order, which enters an access at its first byte
  or before it, or synchronisation, whose reads-from step would be the edge itself from an atomic
  access of the reader's extent (`sw_joint`); the edges along the way end `po ∪ rf`-before the
  reader, which makes the argument an induction along a linearization of `po ∪ rf`.
* **Under SC** the order is SC's, coherence included: a joint source is coherence-before the
  update (`Graph.co_of_rf_sc`), and one key per atomic request gives each first byte the key of its
  access (`co_first_of_joint`; two 2-byte exchanges ordered oppositely at their two bytes are not
  reached, `LLVM2Lean/Tests/IR/Concurrency/Bind/Key.lean`, `tornW_not_greaches`). So a graph is acyclic up to
  its accesses when its updates do not race with what they read at their later bytes
  (`grpAcyclic_sc_updRaceFree`, race freedom `grpAcyclic_sc_raceFree`; for a module
  `llvmSC_grpAcyclic_updRaceFree`, `llvmSC_reports_stop_whole_iff_logShape`), and **under
  LangRef's race rule with no hypothesis** (`grpAcyclic_sc_raceVal`, `grpAcyclic_llvmSCPoison`,
  `llvmSCPoison_grpAcyclic`): a racing read names no source (`updRaceFree_of_racy`), and the order
  is SC's on the graph the rule hands the model, each racing read given a source. The bridge does
  not apply to `llvmSCPoison` as it stands: the rule's model is all whole-run, so not
  truncation-exact. `SrcFirstSC` (`grpAcyclic_sc`, `llvmSC_grpAcyclic`) asks more, a `po ∪ rf` path where the lift may pass
  through coherence (a synchronisation into an earlier later byte from an access of the extent), and
  is kept beside. Without race freedom per-byte SC accepts a cycle of steps: an `i16` acquire
  exchange at bytes 2-3 whose first byte a one-byte load reads, the load's thread then storing an
  `i32` release at bytes 0-3 whose last byte the exchange's second byte reads; the two edges into
  and out of the exchange race apart, which the race rule turns into no source.
* **Under RC11** the order is `po ∪ rf` alone, so a joint source needs a `po ∪ rf` path between
  the first bytes. Atomicity gives it unless another write sits between them at the first byte,
  which the update's first byte then reads (`rc11_joint_first`): that write is not of the extent
  (atomicity would fail at the reader's byte, one key per atomic request), it is not
  happens-before the source's first byte (coherence), so it is happens-after it, a path, or races
  with it. With `JointFirstRaceFree` and `UpdRaceFree` a graph is acyclic up to its accesses
  (`grpAcyclic_rc11`, race freedom `grpAcyclic_rc11_raceFree`; for a module
  `llvmRC11_grpAcyclic_raceFree`, `llvmRC11_reports_stop_whole_iff_logShape`). The hypothesis is
  needed: per byte RC11 accepts a one-byte relaxed write between an `i16` atomic store's first byte
  and an `i16` exchange's, read by the exchange, while a one-byte load of the exchange's first byte
  leads by relaxed message passing to the store's step, which the exchange's second byte reads: a
  cycle of steps. Under the race rule over RC11 the exchange's first byte can be racy and have no
  source, so the first-byte rank fails where the graph may still be acyclic up to its accesses:
  open. Every truncation-exact model keeps `SrcFirst` (`llvm_grpAcyclic_of_srcFirst`).
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races

variable {O : Type} {sm : SplitModel ByteMode ByteLoc Byte O} {race : LlvmRule O}
  {obs : Event → Option O}

/-- The LLVM bindings' model threads are the pool's (`Tid.enc` is injective). -/
theorem llvm_thr_injective : Function.Injective (llvmBinding sm race obs).thr :=
  fun _ _ h => Tid.enc_inj h

/-- **An LLVM request logs one access per byte**: an `i16` write logs two, so the LLVM bindings
are not bindings whose operations log at most one access, the hypothesis of
`Binding.reinterleaveClosed` and `Binding.reports_stop_whole_iff`. -/
theorem llvm_acc_many :
    ¬ ∀ {β : Type} (o : (llvmBinding sm race obs).Op β) (m : (llvmBinding sm race obs).μ) (v : β)
        (m' : (llvmBinding sm race obs).μ), ((llvmBinding sm race obs).acc o m v m').length ≤ 1 :=
  fun h => absurd (h (β := Unit) ⟨.write .na 0 { blk := 0, off := 0, size := 2 } [], []⟩ () () ())
    (by simp [gacc, BReq.accs])

section
variable (pick : Pick) (cfg : SemCfg) (m : Module) {po : POrc}

/-- **A report in order is a report as a whole under truncation**, for every module, choice
function, model and oracle. -/
theorem llvm_reports_whole_of_runModel
    {k₀ : Cfg (StG (GMem pick)) (GSh) Event (TCtlG (GMem pick)) Ret}
    (h : PostUB.Reports (ε := Outcome) .arb (llvmBinding sm race obs).runModel
      (tprogG (H := GMem pick) cfg m) po k₀) :
    PostUB.Reports (ε := Outcome) .stop (llvmBinding sm race obs).wholeModel
      (tprogG (H := GMem pick) cfg m) po k₀ :=
  Binding.reports_whole_of_runModel h

/-- **The bridge's hypotheses hold of every run of a module that ends at its first fault with no
global entry** (`hg`: not at a failed join for another join of its thread pending,
`Binding.stop_noGlobal_of`), from the pool's start (the thread program never requests a barrier,
`tprogG_noBarReq`): its labelled entries about a common thread are in program order, its unlabelled
entries about their own thread. -/
theorem llvm_stop_causalPo
    {setup : MG (GMem pick) CallTarget} {L : BLog Event} {i : Tid} {f : Fault Outcome}
    (h : PostUB.FaultRun .stop (tprogG (H := GMem pick) cfg m) po (gThreadsInit pick setup) L i f)
    (hg : ∀ x ∈ L, x.2.global = false) :
    (llvmBinding sm race obs).CommonPo L ∧ (llvmBinding sm race obs).UnlabOwn L :=
  Binding.stop_commonPo_of (tprogG_noBarReq cfg m) (tprogG_noDetachReq cfg m)
    (tprogG_syncSpawns cfg m) h hg

/-- **Under truncation the whole-run judgement reports the undefined behaviour the in-order one
does** on a module, for a truncation-exact model that reads only events, when the module's runs
with a `ub` fault are closed under facet re-orderings (module doc: false for a module with a `ub`
run in which another thread's event can be moved between two bytes of one step, where this theorem
is vacuous). -/
theorem llvm_reports_stop_whole_iff (hte : sm.TruncExact) (hext : ReadsEvents sm.cons)
    {setup : MG (GMem pick) CallTarget}
    (hcl : ReinterleaveClosed (ε := Outcome) SameFacets (tprogG (H := GMem pick) cfg m) po
      (gThreadsInit pick setup)) :
    PostUB.Reports (ε := Outcome) .stop (llvmBinding sm race obs).wholeModel
        (tprogG (H := GMem pick) cfg m) po (gThreadsInit pick setup) ↔
      PostUB.Reports (ε := Outcome) .arb (llvmBinding sm race obs).runModel
        (tprogG (H := GMem pick) cfg m) po (gThreadsInit pick setup) :=
  Binding.reports_stop_whole_iff_of (tprogG_noBarReq cfg m) hcl hte hext llvm_thr_injective

/-- **Over the index** (`llvm_reports_stop_whole_iff`): the model of every index with a base fit in
order (SC or RC11, not coherence-only) is truncation-exact, and with a tearing rule other than `nt`
(no tearing among untorn sources) reads only events (`llvmModel_truncExact`,
`llvmModel_readsEvents`). -/
theorem llvmBind_reports_stop_whole_iff {ix : LlvmIx O} (ht : ix.tear ≠ .nt)
    {obs : Event → Option O} {setup : MG (GMem pick) CallTarget}
    (hcl : ReinterleaveClosed (ε := Outcome) SameFacets (tprogG (H := GMem pick) cfg m) po
      (gThreadsInit pick setup)) (ho : ix.base.InOrder := by exact trivial) :
    PostUB.Reports (ε := Outcome) .stop (llvmBind ix .model obs).wholeModel
        (tprogG (H := GMem pick) cfg m) po (gThreadsInit pick setup) ↔
      PostUB.Reports (ε := Outcome) .arb (llvmBind ix .model obs).runModel
        (tprogG (H := GMem pick) cfg m) po (gThreadsInit pick setup) :=
  llvm_reports_stop_whole_iff pick cfg m (llvmModel_truncExact ix ho) (llvmModel_readsEvents ht) hcl

/-- **Under SC** (`llvmBind_reports_stop_whole_iff`). -/
theorem llvmSC_reports_stop_whole_iff {obs : Event → Option O}
    {setup : MG (GMem pick) CallTarget}
    (hcl : ReinterleaveClosed (ε := Outcome) SameFacets (tprogG (H := GMem pick) cfg m) po
      (gThreadsInit pick setup)) :
    PostUB.Reports (ε := Outcome) .stop (llvmSC obs).wholeModel (tprogG (H := GMem pick) cfg m) po
        (gThreadsInit pick setup) ↔
      PostUB.Reports (ε := Outcome) .arb (llvmSC obs).runModel (tprogG (H := GMem pick) cfg m) po
        (gThreadsInit pick setup) :=
  llvmBind_reports_stop_whole_iff pick cfg m (ix := BIx.sc) LlvmTear.torn_ne hcl

/-- **Under RC11** over a release sequence `rs` (`llvmBind_reports_stop_whole_iff`). -/
theorem llvmRC11_reports_stop_whole_iff (rs : RE ByteMode ByteLoc Byte O)
    {obs : Event → Option O} {setup : MG (GMem pick) CallTarget}
    (hcl : ReinterleaveClosed (ε := Outcome) SameFacets (tprogG (H := GMem pick) cfg m) po
      (gThreadsInit pick setup)) :
    PostUB.Reports (ε := Outcome) .stop (llvmRC11 rs obs).wholeModel (tprogG (H := GMem pick) cfg m) po
        (gThreadsInit pick setup) ↔
      PostUB.Reports (ε := Outcome) .arb (llvmRC11 rs obs).runModel (tprogG (H := GMem pick) cfg m) po
        (gThreadsInit pick setup) :=
  llvmBind_reports_stop_whole_iff pick cfg m (ix := BIx.rc11 rs) LlvmTear.torn_ne hcl

end

/-! ## Entering a group: one key per atomic request

The rank argument for `LlvmGrpAcyclic` under SC (`Graph.grpAcyclic_of_sc`) asks, of a reads-from
edge into a later byte of a read-modify-write, that the source's access have its first byte
coherence-before the read-modify-write's, or `po ∪ rf`-before it. For a source of an atomic access
of the same extent, one key per atomic request gives the first: the two accesses are in one
coherence order at all their bytes. -/

section Joint
local notation "bL" => llvmBinding sm race obs

/-- **One key per atomic request orders two atomic writing accesses of one extent alike at every
byte**, in the graph of every log the guessing memory reaches: when a write `w` of byte mode `mw`
is coherence-before a write `u` of byte mode `mu`, both atomic, of one extent, their siblings at
any byte `i` of it (same thread, mode at index `i`, key; `keyAt_sibling_of_greaches`) are in the
same order. -/
theorem co_sibling_of_greaches {H : BLog Event} {mm : Unit} (h : (bL).GReaches H mm) {w u : Eid}
    {lw lu : BLab O} {mw mu : ByteMode}
    (hlw : ((bL).graph H).lab w = some lw) (hWw : lw.isW = true) (hmw : lw.mode? = some mw)
    (haw : ModeClass.atomic mw = true)
    (hlu : ((bL).graph H).lab u = some lu) (hWu : lu.isW = true) (hmu : lu.mode? = some mu)
    (hau : ModeClass.atomic mu = true) (hx : mu.acc = mw.acc)
    (hco : ((bL).graph H).co w u) {i : Nat} (hi : i < mw.acc.size) :
    ∃ w' u' lw' lu', w'.tid = w.tid ∧ u'.tid = u.tid ∧
      ((bL).graph H).lab w' = some lw' ∧ lw'.mode? = some { mw with idx := i } ∧
      ((bL).graph H).lab u' = some lu' ∧ lu'.mode? = some { mu with idx := i } ∧
      ((bL).graph H).co w' u' := by
  obtain ⟨w', lw', hwt, hlw', hWw', hmw', hlocw', hkw⟩ :=
    keyAt_sibling_of_greaches h hlw hWw hmw haw hi
  obtain ⟨u', lu', hut, hlu', hWu', hmu', hlocu', hku⟩ :=
    keyAt_sibling_of_greaches h hlu hWu hmu hau (i := i) (by rw [hx]; exact hi)
  obtain ⟨-, -, -, ka, kb, hka, hkb, hlt⟩ := hco
  refine ⟨w', u', lw', lu', hwt, hut, hlw', hmw', hlu', hmu', ⟨lw', hlw', hWw'⟩, ⟨lu', hlu', hWu'⟩,
    ⟨mw.acc.byte i, ?_, ?_⟩, ka, kb, hkw.trans hka, hku.trans hkb, hlt⟩
  · change (((bL).graph H).lab w').bind Lab.loc? = some (mw.acc.byte i)
    rw [hlw']; exact hlocw'
  · change (((bL).graph H).lab u').bind Lab.loc? = some (mw.acc.byte i)
    rw [hlu', ← hx]; exact hlocu'

end Joint

/-- **A request's accesses read before they write but for one update group**
(`Lab.GrpReadsFirst`): a read logs reads, a write writes, an update updates (or reads, when its
function gives no bytes), a fence one fence. -/
theorem accs_grpReadsFirst {β : Type} (q : BReq β) (c : q.Ch) :
    Lab.GrpReadsFirst ((q.accs c).map (llvmBinding sm race obs).alab) := by
  cases q with
  | read m g x =>
    refine Lab.grpReadsFirst_of_reads fun l hl => ?_
    simp only [BReq.accs, List.map_map, List.mem_map, List.mem_range, Function.comp] at hl
    obtain ⟨i, -, rfl⟩ := hl
    rfl
  | write m g x bs =>
    refine Lab.grpReadsFirst_of_writes fun l hl => ?_
    simp only [BReq.accs, List.map_map, List.mem_map, List.mem_range, Function.comp] at hl
    obtain ⟨i, -, rfl⟩ := hl
    rfl
  | upd m mf g x f =>
    obtain ⟨c, k⟩ := c
    simp only [BReq.accs]
    split
    · refine Lab.grpReadsFirst_of_upd fun l hl => ?_
      simp only [List.map_map, List.mem_map, List.mem_range, Function.comp] at hl
      obtain ⟨i, -, rfl⟩ := hl
      rfl
    · refine Lab.grpReadsFirst_of_reads fun l hl => ?_
      simp only [List.map_map, List.mem_map, List.mem_range, Function.comp] at hl
      obtain ⟨i, -, rfl⟩ := hl
      rfl
  | fence m g x =>
    exact Lab.grpReadsFirst_of_reads fun l hl => by
      simp only [BReq.accs, List.map_cons, List.map_nil, List.mem_singleton] at hl
      subst hl; rfl

end LLVM2Lean.IR

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races

/-! ## (a) The bytes of a writing access are consecutive in their thread -/

/-- A writing access: a write or an update. -/
def BAcc.isW : BAcc → Bool
  | .write .. | .update .. => true
  | _ => false

/-- A read-modify-write access. -/
def BAcc.isU : BAcc → Bool
  | .update .. => true
  | _ => false

/-- A writing access's label reads exactly when the access is a read-modify-write. -/
theorem BAcc.lab_isR_of_isW {O : Type} {a : BAcc} (h : a.isW = true) :
    (BAcc.lab a : BLab O).isR = a.isU := by
  cases a <;> (try rfl) <;> cases h

/-- The coherence key a writing access carries (none for a read or a fence). -/
def BAcc.wkey : BAcc → Option Nat
  | .write _ _ m | .update _ _ _ m => m.2.2
  | _ => none

/-- The key a pool event of an access carries is the access's. -/
theorem BAcc.key_eq {E : Type} (a : BAcc) :
    PoolEv.key (E := E) (fun x : AMd => x.2.2) (.mem a) = a.wkey := by
  cases a <;> rfl

/-- An access's label writes exactly when the access does. -/
theorem BAcc.lab_isW {O : Type} (a : BAcc) : (BAcc.lab a : BLab O).isW = a.isW := by
  cases a <;> rfl

/-- An entry of a list of `n` values of `f` is `f` at an index below `n`. -/
theorem getElem?_map_range {γ : Type} (f : Nat → γ) {n r : Nat} {a : γ}
    (h : ((List.range n).map f)[r]? = some a) : r < n ∧ f r = a := by
  rw [List.getElem?_map] at h
  by_cases hr : r < n
  · rw [List.getElem?_range hr] at h; exact ⟨hr, Option.some.inj h⟩
  · rw [List.getElem?_eq_none (by simpa using hr)] at h; cases h

/-- The `j`-th entry of a list of `n > j` values of `f` is `f j`. -/
theorem getElem?_map_range' {γ : Type} (f : Nat → γ) {n j : Nat} (h : j < n) :
    ((List.range n).map f)[j]? = some (f j) := by
  rw [List.getElem?_map, List.getElem?_range h]; rfl

/-- **The writing accesses of a request are its bytes, in order**: the access at position `r` that
writes is byte `r` of its location, the request has one access per byte of it, and every byte `j`
has a writing access at position `j`, of the same mode and group, at that byte, with the same key
when the mode is atomic (one key per atomic request), all read-modify-writes or none. -/
theorem accs_wrun {β : Type} (q : BReq β) (c : q.Ch) {r : Nat} {a : BAcc}
    (ha : (q.accs c)[r]? = some a) (hW : a.isW = true) :
    a.bmode.idx = r ∧ (q.accs c).length = a.bmode.acc.size ∧
      ∀ j < a.bmode.acc.size, ∃ a' : BAcc, (q.accs c)[j]? = some a' ∧ a'.isW = true ∧
        a'.bmode = { a.bmode with idx := j } ∧ a'.loc = some (a.bmode.acc.byte j) ∧
        (ModeClass.atomic a.bmode = true → a'.wkey = a.wkey) ∧ a'.isU = a.isU := by
  cases q with
  | read m g x =>
    obtain ⟨-, rfl⟩ := getElem?_map_range _ ha
    cases hW
  | write m g x bs =>
    obtain ⟨hr, rfl⟩ := getElem?_map_range _ ha
    refine ⟨rfl, by simp [BReq.accs, BAcc.bmode, BReq.bm], fun j hj =>
      ⟨_, getElem?_map_range' _ hj, rfl, rfl, rfl, fun hat => ?_, rfl⟩⟩
    simp only [BAcc.bmode, ByteMode.atomic_eq] at hat
    simp [BAcc.wkey, keyIx, AccMode.untorn_eq_atomic, hat]
  | upd m mf g x f =>
    obtain ⟨c, k⟩ := c
    simp only [BReq.accs] at ha ⊢
    split at ha
    · obtain ⟨hr, rfl⟩ := getElem?_map_range _ ha
      refine ⟨rfl, by simp [BAcc.bmode, BReq.bm], fun j hj =>
        ⟨_, getElem?_map_range' _ hj, rfl, rfl, rfl, fun hat => ?_, rfl⟩⟩
      simp only [BAcc.bmode, ByteMode.atomic_eq] at hat
      simp [BAcc.wkey, keyIx, AccMode.untorn_eq_atomic, hat]
    · obtain ⟨-, rfl⟩ := getElem?_map_range _ ha
      cases hW
  | fence m g x =>
    simp only [BReq.accs] at ha
    cases r with
    | zero => cases ha; cases hW
    | succ r => simp at ha

variable {E : Type}

/-- **The writing accesses of a thread's labelled events come in runs**: in the list `S` of a
thread's labelled events, a writing access at position `p` is byte `i` of its location, with
`i ≤ p`, and the positions `p - i + j` hold its location's other bytes `j`, writing accesses of the
same mode and group, with its key when it is atomic, read-modify-writes when it is one. -/
def WRuns (S : List (Nat × PoolEv E BAcc)) : Prop :=
  ∀ (p : Nat) (a : BAcc), (S[p]?).map Prod.snd = some (.mem a) → a.isW = true →
    a.bmode.idx ≤ p ∧ a.bmode.idx < a.bmode.acc.size ∧ ∀ j < a.bmode.acc.size, ∃ a',
      (S[p - a.bmode.idx + j]?).map Prod.snd = some (.mem a') ∧ a'.isW = true ∧
      a'.bmode = { a.bmode with idx := j } ∧ a'.loc = some (a.bmode.acc.byte j) ∧
      (ModeClass.atomic a.bmode = true → a'.wkey = a.wkey) ∧ a'.isU = a.isU

/-- Runs in two lists are runs in the list of both. -/
theorem WRuns.append {S T : List (Nat × PoolEv E BAcc)} (hS : WRuns S) (hT : WRuns T) :
    WRuns (S ++ T) := by
  intro p a hp hW
  by_cases hlt : p < S.length
  · rw [List.getElem?_append_left hlt] at hp
    obtain ⟨h1, h2, h3⟩ := hS p a hp hW
    refine ⟨h1, h2, fun j hj => ?_⟩
    obtain ⟨a', h4, h5⟩ := h3 j hj
    have hq : p - a.bmode.idx + j < S.length := by
      refine Nat.lt_of_not_le fun hq => ?_
      rw [List.getElem?_eq_none hq] at h4; cases h4
    exact ⟨a', by rw [List.getElem?_append_left hq]; exact h4, h5⟩
  · have hge : S.length ≤ p := Nat.le_of_not_lt hlt
    rw [List.getElem?_append_right hge] at hp
    obtain ⟨h1, h2, h3⟩ := hT _ a hp hW
    refine ⟨by omega, h2, fun j hj => ?_⟩
    obtain ⟨a', h4, h5⟩ := h3 j hj
    refine ⟨a', ?_, h5⟩
    rw [List.getElem?_append_right (by omega)]
    rwa [show p - a.bmode.idx + j - S.length = p - S.length - a.bmode.idx + j by omega]

/-- A list without an access has runs trivially. -/
theorem WRuns.of_noMem {S : List (Nat × PoolEv E BAcc)} (h : ∀ x ∈ S, ∀ a, x.2 ≠ .mem a) :
    WRuns S := by
  intro p a hp _
  obtain ⟨x, hx, hxa⟩ := Option.map_eq_some_iff.mp hp
  exact absurd hxa (h x (List.mem_of_getElem? hx) a)

/-- A request's accesses, as a thread's events, come in runs. -/
theorem wruns_accs (u : Nat) {β : Type} (q : BReq β) (c : q.Ch) :
    WRuns ((q.accs c).map fun a => (u, (PoolEv.mem a : PoolEv E BAcc))) := by
  intro p a hp hW
  rw [List.getElem?_map, Option.map_map] at hp
  obtain ⟨a0, ha0, h0⟩ := Option.map_eq_some_iff.mp hp
  cases h0
  obtain ⟨h1, h2, h3⟩ := accs_wrun q c ha0 hW
  have hlt : p < (q.accs c).length := by
    refine Nat.lt_of_not_le fun h => ?_
    rw [List.getElem?_eq_none h] at ha0; cases ha0
  refine ⟨by omega, by omega, fun j hj => ?_⟩
  obtain ⟨a', h4, h5⟩ := h3 j hj
  refine ⟨a', ?_, h5⟩
  rw [show p - a.bmode.idx + j = j by omega, List.getElem?_map, h4]
  rfl

section
variable {O : Type} {sm : SplitModel ByteMode ByteLoc Byte O} {race : LlvmRule O}
  {obs : E → Option O}

local notation "bL" => llvmBinding sm race obs

/-- A thread's labelled events among accesses logged together: all of them, at their thread. -/
theorem labEvs_tagAccs (t : Tid) (as : List BAcc) (u : Nat) :
    labEvs (bL).plab ((bL).mlog (tagAccs t as)) u =
      if (bL).thr t = u then as.map (fun a => (u, (PoolEv.mem a : PoolEv E BAcc))) else [] := by
  by_cases h : (bL).thr t = u
  · subst h
    simp [labEvs, Binding.mlog, tagAccs, Concurrency.projThr, Binding.plab, PoolEv.labVia,
      Function.comp_def]
  · simp [labEvs, Binding.mlog, tagAccs, Concurrency.projThr, h]

/-- **In every log the guessing memory reaches, each thread's writing accesses come in runs**: a
request logs its accesses together, one per byte. -/
theorem wruns_of_greaches {H : BLog E} {m : Unit} (h : (bL).GReaches H m) (u : Nat) :
    WRuns (labEvs (bL).plab ((bL).mlog H) u) := by
  induction h with
  | nil => exact WRuns.of_noMem (by simp [labEvs, Binding.mlog, Concurrency.projThr])
  | @req H m t β q c v m' _ _ ih =>
    rw [Binding.labEvs_mlog_append]
    refine ih.append ?_
    change WRuns (labEvs (bL).plab ((bL).mlog (tagAccs t (q.accs c))) u)
    rw [labEvs_tagAccs]
    split
    · exact wruns_accs u q c
    · exact WRuns.of_noMem (by simp)
  | pool t e _ hne ih =>
    rw [Binding.labEvs_mlog_append]
    refine ih.append (WRuns.of_noMem fun x hx a hxa => ?_)
    have hx' : x ∈ (bL).mlog [(t, e)] := (List.mem_filter.mp (List.mem_filter.mp hx).1).1
    simp only [Binding.mlog, List.map_cons, List.map_nil, List.mem_singleton] at hx'
    subst hx'
    exact hne a hxa

end

/-! ## Writing accesses in the graph -/

section Graph
variable {O : Type}

/-- **The byte mode of a writing event** of a graph over byte labels: its mode when it writes,
none otherwise. -/
def wmodeOf (G : Graph ByteMode ByteLoc Byte O) (e : Eid) : Option ByteMode :=
  (G.lab e).bind fun l => if l.isW then l.mode? else none

/-- **The first byte of a writing event's access**: the event of its thread `i` places before it,
`i` its byte's index; the event itself when it does not write. -/
def firstByte (G : Graph ByteMode ByteLoc Byte O) (e : Eid) : Eid :=
  match wmodeOf G e with
  | some mb => ⟨e.tid, e.idx - mb.idx⟩
  | none => e

/-- **Two writing events of one access**: both write, and their accesses' first bytes are one
event. -/
def SameAcc (G : Graph ByteMode ByteLoc Byte O) (a c : Eid) : Prop :=
  (wmodeOf G a).isSome ∧ (wmodeOf G c).isSome ∧ firstByte G a = firstByte G c

/-- **Writing accesses are runs of their thread** in the graph, with coherence keys `key`: a
writing event of byte mode `mb` is byte `mb.idx` of its access, which has `mb.acc.size` bytes,
and the events of its thread `mb.idx - j` places before it are the access's bytes `j`, writing
events of the same mode and group at those bytes, with its key when the access is atomic, reading
when it reads (all read-modify-writes or none). -/
def WInv (G : Graph ByteMode ByteLoc Byte O) (key : Eid → Option Nat) : Prop :=
  ∀ e mb, wmodeOf G e = some mb → mb.idx ≤ e.idx ∧ mb.idx < mb.acc.size ∧
    ∀ j < mb.acc.size, wmodeOf G ⟨e.tid, e.idx - mb.idx + j⟩ = some { mb with idx := j } ∧
      G.loc? ⟨e.tid, e.idx - mb.idx + j⟩ = some (mb.acc.byte j) ∧
      (ModeClass.atomic mb = true → key ⟨e.tid, e.idx - mb.idx + j⟩ = key e) ∧
      (G.isR ⟨e.tid, e.idx - mb.idx + j⟩ ↔ G.isR e)

/-- A writing event has a label that writes, with its mode. -/
theorem wmodeOf_some {G : Graph ByteMode ByteLoc Byte O} {e : Eid} {mb : ByteMode}
    (h : wmodeOf G e = some mb) : ∃ l, G.lab e = some l ∧ l.isW = true ∧ l.mode? = some mb := by
  obtain ⟨l, hl, hm⟩ := Option.bind_eq_some_iff.mp h
  split at hm
  · exact ⟨l, hl, by assumption, hm⟩
  · cases hm

/-- An event whose label writes, with a mode, is a writing event of that mode. -/
theorem wmodeOf_of {G : Graph ByteMode ByteLoc Byte O} {e : Eid} {l : BLab O}
    (hl : G.lab e = some l) (hW : l.isW = true) {mb : ByteMode} (hm : l.mode? = some mb) :
    wmodeOf G e = some mb := by
  simp [wmodeOf, hl, hW, hm]

/-- An access's first byte is an event of its thread. -/
theorem firstByte_tid (G : Graph ByteMode ByteLoc Byte O) (e : Eid) :
    (firstByte G e).tid = e.tid := by
  unfold firstByte; split <;> rfl

/-- An access's first byte is at or before each of its bytes. -/
theorem firstByte_le (G : Graph ByteMode ByteLoc Byte O) (e : Eid) :
    (firstByte G e).idx ≤ e.idx := by
  unfold firstByte; split <;> simp

/-- An event that does not write is its own first byte. -/
theorem firstByte_of_none {G : Graph ByteMode ByteLoc Byte O} {e : Eid} (h : wmodeOf G e = none) :
    firstByte G e = e := by
  simp [firstByte, h]

/-- A writing event of byte `i` has its first byte `i` places before it. -/
theorem firstByte_of_some {G : Graph ByteMode ByteLoc Byte O} {e : Eid} {mb : ByteMode}
    (h : wmodeOf G e = some mb) : firstByte G e = ⟨e.tid, e.idx - mb.idx⟩ := by
  simp [firstByte, h]

variable {G : Graph ByteMode ByteLoc Byte O} {key : Eid → Option Nat}

/-- The first byte of a writing event is byte `0` of its access. -/
theorem WInv.first (hinv : WInv G key) {e : Eid} {mb : ByteMode} (h : wmodeOf G e = some mb) :
    wmodeOf G (firstByte G e) = some { mb with idx := 0 } ∧
      G.loc? (firstByte G e) = some (mb.acc.byte 0) ∧
      (ModeClass.atomic mb = true → key (firstByte G e) = key e) ∧
      (G.isR (firstByte G e) ↔ G.isR e) := by
  obtain ⟨-, h2, h3⟩ := hinv e mb h
  have := h3 0 (by omega)
  rw [firstByte_of_some h]
  simpa using this

/-- **Writing events of one access are those whose first bytes are one event**, for writing
accesses that are runs: an event that does not write is no access's first byte. -/
theorem WInv.inj (hinv : WInv G key) (a c : Eid) (h : firstByte G a = firstByte G c) :
    a = c ∨ SameAcc G a c := by
  cases ha : wmodeOf G a with
  | none =>
    cases hc : wmodeOf G c with
    | none => rw [firstByte_of_none ha, firstByte_of_none hc] at h; exact .inl h
    | some mc =>
      have := (hinv.first hc).1
      rw [← h, firstByte_of_none ha, ha] at this; cases this
  | some ma =>
    cases hc : wmodeOf G c with
    | none =>
      have := (hinv.first ha).1
      rw [h, firstByte_of_none hc, hc] at this; cases this
    | some mc => exact .inr ⟨by simp [ha], by simp [hc], h⟩

/-- An event's first byte is an event of the graph. -/
theorem WInv.mem (hinv : WInv G key) (a : Eid) (_ : G.mem a) : G.mem (firstByte G a) := by
  cases ha : wmodeOf G a with
  | none => rwa [firstByte_of_none ha]
  | some ma =>
    obtain ⟨l, hl, -⟩ := wmodeOf_some (hinv.first ha).1
    exact Graph.mem_of_lab hl

/-- **The events between an access's first byte and one of its bytes are its bytes.** -/
theorem WInv.cont (hinv : WInv G key) (a e : Eid) (ht : e.tid = a.tid)
    (h1 : (firstByte G a).idx ≤ e.idx) (h2 : e.idx ≤ a.idx) : e = a ∨ SameAcc G e a := by
  cases ha : wmodeOf G a with
  | none =>
    rw [firstByte_of_none ha] at h1
    left; cases e; cases a; simp only at ht h1 h2; simp only [Eid.mk.injEq]; omega
  | some ma =>
    rw [firstByte_of_some ha] at h1
    simp only at h1
    obtain ⟨h3, h4, h5⟩ := hinv a ma ha
    have hj : e.idx - (a.idx - ma.idx) < ma.acc.size := by omega
    obtain ⟨hm, -⟩ := h5 _ hj
    have he : (⟨a.tid, a.idx - ma.idx + (e.idx - (a.idx - ma.idx))⟩ : Eid) = e := by
      cases e; simp only [Eid.mk.injEq]; simp only at ht h1 h2; omega
    rw [he] at hm
    refine .inr ⟨by simp [hm], by simp [ha], ?_⟩
    rw [firstByte_of_some hm, firstByte_of_some ha]
    cases e; simp only [Eid.mk.injEq]; simp only at ht h1 h2 ⊢; omega

/-- An event that is not its own first byte writes. -/
theorem firstByte_isW {c : Eid} (hc : firstByte G c ≠ c) (l : BLab O) (hl : G.lab c = some l) :
    l.isW = true := by
  cases h : wmodeOf G c with
  | none => exact absurd (firstByte_of_none h) hc
  | some mc => obtain ⟨l', hl', hW, -⟩ := wmodeOf_some h; rw [hl] at hl'; cases hl'; exact hW

/-- **A graph whose writing accesses are runs is acyclic up to them**, for an acyclic order `ord`
containing `po ∪ rf` along which every reads-from edge into a byte of a writing access other than
its first, from outside the access, leads from the source's access's first byte to the access's
first byte (`Graph.grpAcyclic_of_rfEntry`, the first byte as rank). -/
theorem grpAcyclic_of_winv (hWf : G.Wf) (hinv : WInv G key) (ord : Rel) (hord : Acyclic ord)
    (hpo : ∀ a c, G.porfStep a c → ord a c)
    (hrf : ∀ a c, G.rf c = some a → ¬ SameAcc G a c → firstByte G c ≠ c →
      Relation.TransGen ord (firstByte G a) (firstByte G c)) :
    G.GrpAcyclic (SameAcc G) :=
  Graph.grpAcyclic_of_rfEntry hWf (firstByte G) ord hord hpo (fun _ _ h => h.2.2) hinv.inj
    (firstByte_tid G) (firstByte_le G) hinv.mem (fun a e ht h1 h2 => hinv.cont a e ht h1 h2)
    (fun _ l hc hl => firstByte_isW hc l hl) hrf

/-- **Every reads-from edge into a byte of a writing access other than its first, from outside the
access, leads along `po ∪ rf` from its source's first byte to the access's first byte**: the
obligation the rank leaves for a model whose order is `po ∪ rf` (`grpAcyclic_of_srcFirst`). -/
def SrcFirst (G : Graph ByteMode ByteLoc Byte O) : Prop :=
  ∀ a c, G.rf c = some a → ¬ SameAcc G a c → firstByte G c ≠ c →
    Relation.TransGen G.porfStep (firstByte G a) (firstByte G c)

/-- **For every model whose graphs have no `po ∪ rf` cycle** (a truncation-exact one,
`Binding.porf_acyclic_of_cons`), a graph whose writing accesses are runs is acyclic up to them when
every reads-from edge into a later byte of a writing access leads along `po ∪ rf` from its
source's first byte to the access's (`SrcFirst`; `grpAcyclic_of_winv` with `ord := po ∪ rf`). -/
theorem grpAcyclic_of_srcFirst (hWf : G.Wf) (hac : Acyclic G.porfStep) (hinv : WInv G key)
    (hsrc : SrcFirst G) : G.GrpAcyclic (SameAcc G) :=
  grpAcyclic_of_winv hWf hinv G.porfStep hac (fun _ _ h => h) hsrc

end Graph

section Moves
variable {O : Type} {sm : SplitModel ByteMode ByteLoc Byte O} {race : LlvmRule O}
  {obs : Event → Option O}

local notation "bL" => llvmBinding sm race obs

/-- **The moves of a module's run that ends at its first fault are logs the guessing memory
reaches**, each alone and all together: a move's memory events are the requests of the operations
its step appended. -/
theorem stopMoves_greaches (pick : Pick) (cfg : SemCfg) (m : Module) {po : POrc}
    {k₀ : Cfg (StG (GMem pick)) (GSh) Event (TCtlG (GMem pick)) Ret}
    {ms : List (Tid × BLog Event)} (hms : StopMoves (tprogG (H := GMem pick) cfg m) po k₀ ms) :
    (bL).GReaches (logOf ms) () ∧ ∀ mv ∈ ms, (bL).GReaches mv.2 () := by
  have hext : ∀ (i : Tid) (x x' : GSh) (H : BLog Event) (mm : Unit),
      (bL).GReaches H mm → ∃ mm' : Unit,
        (bL).GReaches (H ++ tagAccs i ((tprogG (H := GMem pick) cfg m).ext x x')) mm' :=
    fun i _ _ _ mm hH => ⟨(), greaches_ops i _ (by cases mm; exact hH)⟩
  refine ⟨?_, fun mv hmv => ?_⟩
  · obtain ⟨mm, h⟩ := Binding.greaches_of_moves (b := bL) (p := tprogG (H := GMem pick) cfg m) hext
      hms.moves (H := []) .nil
    cases mm; simpa using h
  · obtain ⟨k, k', res, hm⟩ := hms.moves mv hmv
    obtain ⟨mm, h⟩ := Binding.move_greaches (b := bL) (p := tprogG (H := GMem pick) cfg m) hext hm
      (H := []) .nil
    cases mm; simpa using h

end Moves

/-! ## SC: the first bytes of two atomic writing accesses of one extent are in coherence -/

section SC
variable {O : Type} {G : Graph ByteMode ByteLoc Byte O} {key : Eid → Option Nat}

/-- **Two atomic writing events of one extent**, the second's access atomic too: the reads-from
edges into an update's later byte that coherence orders at the first byte under SC. -/
def JointAtomic (G : Graph ByteMode ByteLoc Byte O) (a c : Eid) : Prop :=
  ∃ ma mc, wmodeOf G a = some ma ∧ wmodeOf G c = some mc ∧ ModeClass.atomic ma = true ∧
    ModeClass.atomic mc = true ∧ ma.acc = mc.acc

/-- **`SrcFirst`, but for a source that is an atomic writing access of the extent of an atomic
access**, which SC orders by coherence at the first bytes (`grpAcyclic_sc`). -/
def SrcFirstSC (G : Graph ByteMode ByteLoc Byte O) : Prop :=
  ∀ a c, G.rf c = some a → ¬ SameAcc G a c → firstByte G c ≠ c → ¬ JointAtomic G a c →
    Relation.TransGen G.porfStep (firstByte G a) (firstByte G c)

/-- `SrcFirst` gives `SrcFirstSC`. -/
theorem SrcFirst.sc {G : Graph ByteMode ByteLoc Byte O} (h : SrcFirst G) : SrcFirstSC G :=
  fun a c h1 h2 h3 _ => h a c h1 h2 h3

/-- A writing event writes. -/
theorem isW_of_wmodeOf {e : Eid} {mb : ByteMode} (h : wmodeOf G e = some mb) : G.isW e :=
  let ⟨l, hl, hW, _⟩ := wmodeOf_some h
  ⟨l, hl, hW⟩

/-- **Two atomic writing accesses of one extent in coherence are so at their first bytes**, when
coherence is read off keys and accesses are runs with one key per atomic access (`WInv`). -/
theorem co_first_of_joint (hinv : WInv G key)
    (hco : ∀ x y, G.co x y ↔ G.isW x ∧ G.isW y ∧ G.sameLoc x y ∧
      ∃ kx ky, key x = some kx ∧ key y = some ky ∧ kx < ky)
    {a c : Eid} (hj : JointAtomic G a c) (hac : G.co a c) :
    G.co (firstByte G a) (firstByte G c) := by
  obtain ⟨ma, mc, ha, hc', hat, hct, hx⟩ := hj
  obtain ⟨-, -, -, ka, kc, hka, hkc, hlt⟩ := (hco a c).mp hac
  obtain ⟨hfa, hla, hka', -⟩ := hinv.first ha
  obtain ⟨hfc, hlc, hkc', -⟩ := hinv.first hc'
  refine (hco _ _).mpr ⟨isW_of_wmodeOf hfa, isW_of_wmodeOf hfc, ⟨_, hla, ?_⟩, ka, kc,
    (hka' hat).trans hka, (hkc' hct).trans hkc, hlt⟩
  rw [hlc, hx]

/-- **Under SC, a graph whose writing accesses are runs is acyclic up to them** when every
reads-from edge into a byte of a writing access other than its first, from outside the access,
leads along `po ∪ rf` from its source's first byte to the access's, but for a source that is an
atomic writing access of the extent of an atomic access (`SrcFirstSC`), which is proved: SC puts
the source coherence-before the byte that reads it (`Graph.co_of_rf_sc`), so the source's key is
below the access's, and the two first bytes, which carry those keys (`WInv`), are in coherence
(`Graph.grpAcyclic_of_sc`, with `hco` the graph's coherence read off the keys). -/
theorem grpAcyclic_sc {src : Sourceless} (hc : (SC.cat : Cat ByteMode ByteLoc Byte O).cons src G)
    (hWf : G.Wf) (hinv : WInv G key)
    (hco : ∀ x y, G.co x y ↔ G.isW x ∧ G.isW y ∧ G.sameLoc x y ∧
      ∃ kx ky, key x = some kx ∧ key y = some ky ∧ kx < ky)
    (hsrc : SrcFirstSC G) : G.GrpAcyclic (SameAcc G) := by
  refine Graph.grpAcyclic_of_sc hc hWf (firstByte G) (fun _ _ h => h.2.2) hinv.inj
    (firstByte_tid G) (firstByte_le G) hinv.mem (fun a e ht h1 h2 => hinv.cont a e ht h1 h2)
    (fun _ l hc hl => firstByte_isW hc l hl) fun a c hrf hns hfc => ?_
  by_cases hj : JointAtomic G a c
  · obtain ⟨ma, mc, ha, hc', hat, hct, hx⟩ := hj
    exact .inl (co_first_of_joint hinv hco ⟨ma, mc, ha, hc', hat, hct, hx⟩
      (Graph.co_of_rf_sc hc hWf hrf (isW_of_wmodeOf hc')))
  · exact .inr (hsrc a c hrf hns hfc hj)

end SC

/-! ## Happens-before into a later byte keeps the rank

The rank of `grpAcyclic_of_winv` is each writing access's first byte, and what it leaves is the
reads-from edges into a later byte of an access (a read-modify-write's) from outside it. Each must
lead along an acyclic order containing `po ∪ rf` from its source's first byte to the access's
(`RankLe`, strictly). Two kinds of source are told apart:
* **an atomic writing access of the reader's extent** (`JointAtomic`): the model orders it, by
  coherence under SC (`co_first_of_joint`), by atomicity and coherence under RC11 (below);
* **every other source happens before the reader** when the edge is no race (`hb_of_noRace`:
  a plain source, one of another extent, or a reader at `syncscope("singlethread")` races with
  it unless happens-before orders them), and **happens-before then keeps the rank**
  (`rankLe_rf_of_hb`): its last step into the reader is program order, which enters an access at
  its first byte or before it, or synchronisation, whose reads-from step would be the edge itself
  from an atomic source of the reader's extent (`sw_joint`); every reads-from edge on the way is
  `po ∪ rf`-before the reader, so the argument is an induction along a linearization of
  `po ∪ rf` (`exists_lin`).

That the edges into later bytes are no races is `UpdRaceFree`, which race freedom gives, and which
LangRef's race rule gives of every log consistent under it (a racing read names no source). -/

section Rank
variable {O : Type} {G : Graph ByteMode ByteLoc Byte O} {key : Eid → Option Nat} {ord : Rel}

/-- **`a`'s access starts at or before `c`'s along `ord`**: their first bytes are one event, or
`ord` leads from the first to the second. -/
def RankLe (G : Graph ByteMode ByteLoc Byte O) (ord : Rel) (a c : Eid) : Prop :=
  firstByte G a = firstByte G c ∨ Relation.TransGen ord (firstByte G a) (firstByte G c)

/-- An event's access starts where it does. -/
theorem RankLe.refl (a : Eid) : RankLe G ord a a := .inl rfl

/-- The rank is transitive. -/
theorem RankLe.trans {a b c : Eid} (h1 : RankLe G ord a b) (h2 : RankLe G ord b c) :
    RankLe G ord a c := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact .inl (h1.trans h2)
  · exact .inr (by rw [h1]; exact h2)
  · exact .inr (by rw [← h2]; exact h1)
  · exact .inr (h1.trans h2)

/-- An edge of program order keeps the rank (`Graph.rep_of_poStep`). -/
theorem rankLe_poStep (hinv : WInv G key) (hpo : ∀ a c, G.porfStep a c → ord a c) {a c : Eid}
    (h : G.poStep a c) : RankLe G ord a c := by
  by_cases hac : a = c
  · rw [hac]; exact .refl c
  by_cases hs : SameAcc G a c
  · exact .inl hs.2.2
  exact .inr (Graph.rep_of_poStep (sg := SameAcc G) (firstByte G) ord hpo (firstByte_tid G)
    (firstByte_le G) hinv.mem (fun a e ht h1 h2 => hinv.cont a e ht h1 h2)
    (fun _ l hc hl => firstByte_isW hc l hl) h hac hs)

/-- Program order keeps the rank. -/
theorem rankLe_po (hinv : WInv G key) (hpo : ∀ a c, G.porfStep a c → ord a c) {a c : Eid}
    (h : G.po a c) : RankLe G ord a c := by
  induction h with
  | single h => exact rankLe_poStep hinv hpo h
  | tail _ h ih => exact ih.trans (rankLe_poStep hinv hpo h)

/-- **A reads-from edge into an access's first byte keeps the rank** (`Graph.rep_of_rf`). -/
theorem rankLe_rf_first (hWf : G.Wf) (hpo : ∀ a c, G.porfStep a c → ord a c) {a c : Eid}
    (hrf : G.rf c = some a) (hc : firstByte G c = c) : RankLe G ord a c := by
  right
  rw [hc]
  exact Graph.rep_of_rf (firstByte G) ord hpo (firstByte_tid G) (firstByte_le G)
    (Graph.mem_of_rf hWf hrf).2 hrf

/-- **A path of `po ∪ rf` keeps the rank** when every reads-from edge on it does, its readers being
`po ∪ rf`-before `c`. -/
theorem rankLe_path (hinv : WInv G key) (hpo : ∀ a c, G.porfStep a c → ord a c) {a x c : Eid}
    (h : Relation.TransGen G.porfStep a x) (hxc : Relation.TransGen G.porfStep x c)
    (hrf : ∀ z w, Relation.TransGen G.porfStep z c → G.rf z = some w → RankLe G ord w z) :
    RankLe G ord a x := by
  have step : ∀ {y z}, G.porfStep y z → Relation.TransGen G.porfStep z c → RankLe G ord y z := by
    intro y z hs hzc
    rcases hs with hs | hs
    · exact rankLe_poStep hinv hpo hs
    · exact hrf _ _ hzc hs
  induction h with
  | single hs => exact step hs hxc
  | tail _ hs ih => exact (ih ((Relation.TransGen.single hs).trans hxc)).trans (step hs hxc)

/-- A writing event has a writing mode. -/
theorem wmodeOf_of_isW {e : Eid} (h : G.isW e) : ∃ mb, wmodeOf G e = some mb := by
  obtain ⟨l, hl, hW⟩ := h
  cases l with
  | wr m x v => exact ⟨m, wmodeOf_of hl hW rfl⟩
  | upd m x v w => exact ⟨m, wmodeOf_of hl hW rfl⟩
  | _ => simp [Lab.isW] at hW

/-- An event that is not its access's first byte writes, with a mode. -/
theorem wmodeOf_of_firstByte_ne {c : Eid} (h : firstByte G c ≠ c) :
    ∃ mc, wmodeOf G c = some mc := by
  cases hc : wmodeOf G c with
  | none => exact absurd (firstByte_of_none hc) h
  | some mc => exact ⟨mc, rfl⟩

/-- A writing event's location is its byte of its access. -/
theorem WInv.loc (hinv : WInv G key) {e : Eid} {mb : ByteMode} (h : wmodeOf G e = some mb) :
    G.loc? e = some (mb.acc.byte mb.idx) ∧ mb.idx < mb.acc.size := by
  obtain ⟨h1, h2, h3⟩ := hinv e mb h
  obtain ⟨-, hl, -⟩ := h3 mb.idx h2
  have he : (⟨e.tid, e.idx - mb.idx + mb.idx⟩ : Eid) = e := by
    cases e; simp only [Eid.mk.injEq, true_and]; simp only at h1; omega
  rw [he] at hl
  exact ⟨hl, h2⟩

/-- A label's mode test is its mode's. -/
theorem md_of_mode {l : BLab O} {m : ByteMode} (hm : l.mode? = some m) (p : ByteMode → Bool) :
    l.md p = p m := by
  simp [Lab.md, hm]

/-- Two labels are apart when their modes are. -/
theorem apart_of_mode {l l' : BLab O} {m m' : ByteMode} (hm : l.mode? = some m)
    (hm' : l'.mode? = some m') : l.apart l' = ModeClass.apart m m' := by
  simp [Lab.apart, hm, hm']

/-- **Two writing events at one cell whose modes are not apart are bytes of accesses of one
extent** (`ByteMode.apart_eq`: different extents that overlap). -/
theorem acc_eq_of_napart (hinv : WInv G key) {a c : Eid} {ma mc : ByteMode}
    (ha : wmodeOf G a = some ma) (hc : wmodeOf G c = some mc) (hl : G.sameLoc a c)
    (hna : ModeClass.apart ma mc = false) : ma.acc = mc.acc := by
  obtain ⟨hla, hia⟩ := hinv.loc ha
  obtain ⟨hlc, hic⟩ := hinv.loc hc
  obtain ⟨x, hxa, hxc⟩ := hl
  rw [hla] at hxa
  rw [hlc] at hxc
  have hov : ma.acc.overlaps mc.acc = true :=
    AccLoc.overlaps_of_has (c := x) (by rw [← Option.some.inj hxa]; exact ma.acc.has_byte hia)
      (by rw [← Option.some.inj hxc]; exact mc.acc.has_byte hic)
  simp only [ByteMode.apart_eq, AccLoc.mixed, hov, Bool.true_and] at hna
  simpa using hna

/-- **No read-modify-write races, at a later byte, with the write it reads**, under `hb`: what the
rank asks of races (`hb_of_noRace`). Race freedom gives it (`UpdRaceFree.of_raceFree`), and so
does LangRef's race rule, which gives a racing read no source. -/
def UpdRaceFree (G : Graph ByteMode ByteLoc Byte O) (hb : Rel) : Prop :=
  ∀ a c, G.rf c = some a → firstByte G c ≠ c → ¬ G.Race hb a c ∧ ¬ G.ApartRace hb a c

/-- A race-free graph with no apart race has no racing update. -/
theorem UpdRaceFree.of_raceFree {rs : RE ByteMode ByteLoc Byte O} (hfree : G.RaceFree rs)
    (hap : G.ApartFree ((RC11.hb rs).den G)) : UpdRaceFree G ((RC11.hb rs).den G) :=
  fun a c _ _ => ⟨fun h => hfree ⟨a, c, h⟩, hap a c⟩

/-- **A source that does not race with the later byte reading it happens before it**, unless it
is an atomic access of the reader's extent: a plain source races with it, and so does one whose
mode is apart from the reader's (another extent), unless happens-before orders them, and the
reader does not happen before its source (`po ∪ rf` is acyclic). -/
theorem hb_of_noRace (hWf : G.Wf) (hinv : WInv G key) (hac : Acyclic G.porfStep)
    {rs : RE ByteMode ByteLoc Byte O} (hrs : rs.Back) {a c : Eid} (hrf : G.rf c = some a)
    (hfc : firstByte G c ≠ c) (hj : ¬ JointAtomic G a c)
    (hr : ¬ G.Race ((RC11.hb rs).den G) a c) (hap : ¬ G.ApartRace ((RC11.hb rs).den G) a c) :
    (RC11.hb rs).den G a c := by
  have hca : ¬ (RC11.hb rs).den G c a := fun h =>
    hac _ (Graph.porf_plus_step ((hb_porf hrs h).tail (.inr hrf)))
  have hne : a ≠ c := fun e => by subst e; exact hac _ (.single (.inr hrf))
  obtain ⟨-, haW, hl⟩ := hWf.rf_dom c a hrf
  have hl' := Graph.sameLoc_symm hl
  obtain ⟨ma, hma⟩ := wmodeOf_of_isW haW
  obtain ⟨mc, hmc⟩ := wmodeOf_of_firstByte_ne hfc
  obtain ⟨la, hla, -, hlam⟩ := wmodeOf_some hma
  obtain ⟨lc, hlc, -, hlcm⟩ := wmodeOf_some hmc
  refine Classical.byContradiction fun hn => ?_
  by_cases hapart : ModeClass.apart ma mc = true
  · exact hap ⟨hne, hl', .inl haW,
      ⟨la, lc, hla, hlc, by rw [apart_of_mode hlam hlcm]; exact hapart⟩, hn, hca⟩
  · have hacc := acc_eq_of_napart hinv hma hmc hl' (by simpa using hapart)
    refine hr ⟨hne, hl', .inl haW, fun ⟨h1, h2⟩ => hj ⟨ma, mc, hma, hmc, ?_, ?_, hacc⟩, hn, hca⟩
    · obtain ⟨l, hl1, hl2⟩ := h1
      rw [hla] at hl1; cases hl1
      rwa [md_of_mode hlam] at hl2
    · obtain ⟨l, hl1, hl2⟩ := h2
      rw [hlc] at hl1; cases hl1
      rwa [md_of_mode hlcm] at hl2

/-- **The last step of happens-before**: program order or synchronisation, from its source or an
event its source happens before. -/
theorem hb_last {rs : RE ByteMode ByteLoc Byte O} {a c : Eid} (h : (RC11.hb rs).den G a c) :
    ∃ x, (x = a ∨ (RC11.hb rs).den G a x) ∧ (G.po x c ∨ (RC11.sw rs).den G x c) := by
  cases h with
  | single h1 => exact ⟨a, .inl rfl, h1.imp (fun h => RE.den_po ▸ h) id⟩
  | tail h1 h2 => exact ⟨_, .inr h1, h2.imp (fun h => RE.den_po ▸ h) id⟩

/-- **Synchronisation into a later byte of a writing access, from an event its source happens
before or the source itself, comes from an atomic access of the reader's extent**: the
synchronisation's reads-from step is the edge into the reader (one source per read), so its head
is the source (the source happening before the head would close a `po ∪ rf` cycle through the
release sequence), which releases, hence is atomic, and the step reads between modes that are not
apart (`RE.rfS`), hence of one extent; the reader is an atomic read. -/
theorem sw_joint (hWf : G.Wf) (hinv : WInv G key) (hac : Acyclic G.porfStep)
    {rs : RE ByteMode ByteLoc Byte O} (hrs : rs.Back) {a x c : Eid} (hrf : G.rf c = some a)
    (hfc : firstByte G c ≠ c) (hx : x = a ∨ (RC11.hb rs).den G a x)
    (hsw : (RC11.sw rs).den G x c) : JointAtomic G a c := by
  obtain ⟨mc, hmc⟩ := wmodeOf_of_firstByte_ne hfc
  obtain ⟨lc, hlc, hcW, hlcm⟩ := wmodeOf_some hmc
  obtain ⟨-, haW, hl⟩ := hWf.rf_dom c a hrf
  obtain ⟨ma, hma⟩ := wmodeOf_of_isW haW
  obtain ⟨la, hla, -, hlam⟩ := wmodeOf_some hma
  obtain ⟨c1, h1, c2, h2, c3, h3, c4, h4, c5, h5, c6, h6, h7⟩ := hsw
  have e7 : c6 = c := (RE.den_filt.mp h7).1
  rw [e7] at h6
  have e6 : c5 = c := by
    rcases h6 with h6 | ⟨d, -, hF⟩
    · exact (RE.den_id.mp h6).1
    · obtain ⟨hdc, l, hl', hF'⟩ := RE.den_filt.mp hF
      rw [hdc, hlc] at hl'; cases hl'
      cases lc <;> simp_all [Lab.isF, Lab.isW]
  rw [e6] at h5
  obtain ⟨e5, l5, hl5, hRA⟩ := RE.den_filt.mp h5
  rw [e5] at h4 hl5
  rw [hlc] at hl5; cases hl5
  have e3 : c3 = a := by
    have h41 : G.rf c = some c3 := h4.1
    rw [hrf] at h41; exact (Option.some.inj h41).symm
  rw [e3] at h3 h4
  obtain ⟨e1, hrel⟩ := RE.den_filt.mp h1
  rcases hx with hxa | hx
  · -- the source heads the synchronisation: it releases
    rw [hxa] at hrel
    obtain ⟨l, hl1, hl2⟩ := hrel
    rw [hla] at hl1; cases hl1
    rw [md_of_mode hlam] at hl2
    obtain ⟨la', lc', hla', hlc', hna⟩ := h4.2
    rw [hla] at hla'; cases hla'
    rw [hlc] at hlc'; cases hlc'
    have hna : (!la.apart lc) = true := hna
    rw [apart_of_mode hlam hlcm] at hna
    refine ⟨ma, mc, hma, hmc, AccMode.rel_atomic hl2, ?_, acc_eq_of_napart hinv hma hmc
      (Graph.sameLoc_symm hl) (by simpa using hna)⟩
    have hRA : (lc.isR && lc.md ModeClass.atomic) = true := hRA
    rw [md_of_mode hlcm] at hRA
    exact ((Bool.and_eq_true _ _).mp hRA).2
  · -- the source happens before the head, which leads to the source: a cycle
    exfalso
    have hcyc : ∀ {y}, Rel.plus G.porf y y → False := fun h => hac _ (Graph.porf_plus_step h)
    have pa : Rel.plus G.porf a c2 := by
      rcases h2 with h2 | ⟨d, hF, hsb⟩
      · rw [← (RE.den_id.mp h2).1, ← e1]; exact hb_porf hrs hx
      · obtain ⟨e, -⟩ := RE.den_filt.mp hF
        rw [← e, ← e1] at hsb
        exact (hb_porf hrs hx).tail
          (.inl (.single (Graph.poStep_iff_union.mpr (.inl (RE.den_sb ▸ hsb)))))
    rcases hrs.porf G c2 a h3 with e | p
    · rw [e] at pa; exact hcyc pa
    · exact hcyc (pa.trans p)

/-- One step of the induction of `rankLe_rf_of_hb`: the edge into `c`, every reads-from edge into an
event `po ∪ rf`-before `c` keeping the rank. -/
theorem rankLe_rf_step (hWf : G.Wf) (hinv : WInv G key) (hac : Acyclic G.porfStep)
    (hpo : ∀ a c, G.porfStep a c → ord a c) {rs : RE ByteMode ByteLoc Byte O} (hrs : rs.Back)
    (hj : ∀ a c, G.rf c = some a → firstByte G c ≠ c → ¬ SameAcc G a c → JointAtomic G a c →
      RankLe G ord a c)
    (hhb : ∀ a c, G.rf c = some a → firstByte G c ≠ c → ¬ SameAcc G a c → ¬ JointAtomic G a c →
      (RC11.hb rs).den G a c)
    {a c : Eid} (hrf : G.rf c = some a)
    (before : ∀ z w, Relation.TransGen G.porfStep z c → G.rf z = some w → RankLe G ord w z) :
    RankLe G ord a c := by
  by_cases hfc : firstByte G c = c
  · exact rankLe_rf_first hWf hpo hrf hfc
  by_cases hs : SameAcc G a c
  · exact .inl hs.2.2
  by_cases hjt : JointAtomic G a c
  · exact hj a c hrf hfc hs hjt
  obtain ⟨x, hx, hlast⟩ := hb_last (hhb a c hrf hfc hs hjt)
  have hxc : Relation.TransGen G.porfStep x c := by
    rcases hlast with h | h
    · exact transGen_mono (fun _ _ h => .inl h) h
    · exact Graph.porf_plus_step (sw_porf hrs h)
  have hax : RankLe G ord a x := by
    rcases hx with e | hx'
    · rw [e]; exact .refl a
    · exact rankLe_path hinv hpo (Graph.porf_plus_step (hb_porf hrs hx')) hxc before
  rcases hlast with h | h
  · exact hax.trans (rankLe_po hinv hpo h)
  · exact absurd (sw_joint hWf hinv hac hrs hrf hfc hx h) hjt

/-- A path of a relation that a linearization extends goes forward in it. -/
theorem isLin_before {Md X V O' : Type} {G' : Graph Md X V O'} {r : Rel} {l : List Eid}
    (h : G'.IsLin r l) {a b : Eid} (hab : Relation.TransGen r a b) : Graph.Before l a b := by
  induction hab with
  | single h1 => exact h.ext _ _ h1
  | tail _ h2 ih =>
    obtain ⟨i, j, hij, hi, hj⟩ := ih
    obtain ⟨i', j', hij', hi', hj'⟩ := h.ext _ _ h2
    have hjl : j < l.length := (List.getElem?_eq_some_iff.mp hj).1
    have := (h.nodup.getElem?_inj hjl).mp (hj.trans hi'.symm)
    exact ⟨i, j', by omega, hi, hj'⟩

/-- **Every reads-from edge keeps the rank**, along an acyclic order `ord` containing `po ∪ rf`,
when the model orders the atomic sources of the reader's extent (`hj`) and every other source
happens before the later byte reading it (`hhb`, measured with RC11's happens-before over a
release sequence that follows `po ∪ rf`): by induction along a linearization of `po ∪ rf`
(`rankLe_rf_step`). -/
theorem rankLe_rf_of_hb (hWf : G.Wf) (hinv : WInv G key) (hord : Acyclic ord)
    (hpo : ∀ a c, G.porfStep a c → ord a c) {rs : RE ByteMode ByteLoc Byte O} (hrs : rs.Back)
    (hj : ∀ a c, G.rf c = some a → firstByte G c ≠ c → ¬ SameAcc G a c → JointAtomic G a c →
      RankLe G ord a c)
    (hhb : ∀ a c, G.rf c = some a → firstByte G c ≠ c → ¬ SameAcc G a c → ¬ JointAtomic G a c →
      (RC11.hb rs).den G a c) :
    ∀ a c, G.rf c = some a → RankLe G ord a c := by
  have hac : Acyclic G.porfStep := fun x hx => hord x (transGen_mono hpo hx)
  obtain ⟨l, hl⟩ := exists_lin G G.porfStep hac fun _ _ h => Graph.mem_of_porfStep hWf h
  suffices H : ∀ n c, (∃ i < n, l[i]? = some c) → ∀ a, G.rf c = some a → RankLe G ord a c by
    intro a c hrf
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ((hl.mem_iff c).mpr (Graph.mem_of_rf hWf hrf).1)
    exact H (i + 1) c ⟨i, Nat.lt_succ_self i, hi⟩ a hrf
  intro n
  induction n with
  | zero => rintro c ⟨i, hi, -⟩; exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    rintro c ⟨i, hi, hci⟩ a hrf
    refine rankLe_rf_step hWf hinv hac hpo hrs hj hhb hrf fun z w hz hw => ?_
    obtain ⟨i', j, hij, hi', hj'⟩ := isLin_before hl hz
    have hjl : j < l.length := (List.getElem?_eq_some_iff.mp hj').1
    have := (hl.nodup.getElem?_inj hjl).mp (hj'.trans hci.symm)
    exact ih z ⟨i', by omega, hi'⟩ w hw

/-- **A graph whose reads-from edges keep the rank is acyclic up to its writing accesses**
(`grpAcyclic_of_winv`). -/
theorem grpAcyclic_of_rankLe (hWf : G.Wf) (hinv : WInv G key) (hord : Acyclic ord)
    (hpo : ∀ a c, G.porfStep a c → ord a c)
    (hrank : ∀ a c, G.rf c = some a → RankLe G ord a c) : G.GrpAcyclic (SameAcc G) := by
  refine grpAcyclic_of_winv hWf hinv ord hord hpo fun a c hrf hns _ => ?_
  rcases hrank a c hrf with h | h
  · rcases hinv.inj a c h with e | hs
    · subst e; exact absurd (Relation.TransGen.single (hpo _ _ (.inr hrf))) (hord a)
    · exact absurd hs hns
  · exact h

/-- **A graph whose read-modify-writes do not race with what they read at their later bytes is
acyclic up to its writing accesses**, along `ord`, when the model orders the atomic sources of
the reader's extent (`rankLe_rf_of_hb`, `hb_of_noRace`). -/
theorem grpAcyclic_of_updRaceFree (hWf : G.Wf) (hinv : WInv G key) (hord : Acyclic ord)
    (hpo : ∀ a c, G.porfStep a c → ord a c) {rs : RE ByteMode ByteLoc Byte O} (hrs : rs.Back)
    (hj : ∀ a c, G.rf c = some a → firstByte G c ≠ c → ¬ SameAcc G a c → JointAtomic G a c →
      RankLe G ord a c)
    (hfree : UpdRaceFree G ((RC11.hb rs).den G)) : G.GrpAcyclic (SameAcc G) := by
  have hac : Acyclic G.porfStep := fun x hx => hord x (transGen_mono hpo hx)
  exact grpAcyclic_of_rankLe hWf hinv hord hpo (rankLe_rf_of_hb hWf hinv hord hpo hrs hj
    fun a c hrf hfc _ hjt => hb_of_noRace hWf hinv hac hrs hrf hfc hjt (hfree a c hrf hfc).1
      (hfree a c hrf hfc).2)

/-- **Under SC, a graph whose writing accesses are runs is acyclic up to them when its
read-modify-writes do not race with what they read at their later bytes** (`UpdRaceFree`, races
measured with RC11's happens-before over a release sequence that follows `po ∪ rf`): the order is
SC's, the atomic sources of the reader's extent are coherence-before it (`co_first_of_joint`), the
others happen before it (`grpAcyclic_of_updRaceFree`). In place of `SrcFirstSC`
(`grpAcyclic_sc`). -/
theorem grpAcyclic_sc_updRaceFree {src : Sourceless}
    (hc : (SC.cat : Cat ByteMode ByteLoc Byte O).cons src G) (hWf : G.Wf) (hinv : WInv G key)
    (hco : ∀ x y, G.co x y ↔ G.isW x ∧ G.isW y ∧ G.sameLoc x y ∧
      ∃ kx ky, key x = some kx ∧ key y = some ky ∧ kx < ky)
    {rs : RE ByteMode ByteLoc Byte O} (hrs : rs.Back)
    (hfree : UpdRaceFree G ((RC11.hb rs).den G)) : G.GrpAcyclic (SameAcc G) := by
  have hsub : ∀ a c, G.porfStep a c → (SC.ord : RE ByteMode ByteLoc Byte O).den G a c :=
    fun a c h => h.elim (fun h => SC.po_sub_ord _ _ (Relation.TransGen.single h))
      fun h => .inr (.inl h)
  refine grpAcyclic_of_updRaceFree hWf hinv (SC.acyclic_of_cons hc) hsub hrs
    (fun a c hrf _ _ hj => ?_) hfree
  obtain ⟨ma, mc, ha, hc', hat, hct, hx⟩ := hj
  exact .inr (.single (.inr (.inr (.inl (co_first_of_joint hinv hco ⟨ma, mc, ha, hc', hat, hct, hx⟩
    (Graph.co_of_rf_sc hc hWf hrf (isW_of_wmodeOf hc')))))))

/-- **Under SC, a race-free graph whose writing accesses are runs is acyclic up to them**
(`grpAcyclic_sc_updRaceFree`, `UpdRaceFree.of_raceFree`). -/
theorem grpAcyclic_sc_raceFree {src : Sourceless}
    (hc : (SC.cat : Cat ByteMode ByteLoc Byte O).cons src G) (hWf : G.Wf) (hinv : WInv G key)
    (hco : ∀ x y, G.co x y ↔ G.isW x ∧ G.isW y ∧ G.sameLoc x y ∧
      ∃ kx ky, key x = some kx ∧ key y = some ky ∧ kx < ky)
    {rs : RE ByteMode ByteLoc Byte O} (hrs : rs.Back) (hfree : G.RaceFree rs)
    (hap : G.ApartFree ((RC11.hb rs).den G)) : G.GrpAcyclic (SameAcc G) :=
  grpAcyclic_sc_updRaceFree hc hWf hinv hco hrs (UpdRaceFree.of_raceFree hfree hap)

/-- **An edge from an atomic source of the reader's extent is no race**: both are atomic, and
their modes are not apart. -/
theorem JointAtomic.updRaceFree {hb : Rel} {a c : Eid} (hj : JointAtomic G a c) :
    ¬ G.Race hb a c ∧ ¬ G.ApartRace hb a c := by
  obtain ⟨ma, mc, ha, hc', hat, hct, hx⟩ := hj
  obtain ⟨la, hla, -, hlam⟩ := wmodeOf_some ha
  obtain ⟨lc, hlc, -, hlcm⟩ := wmodeOf_some hc'
  refine ⟨fun h => h.2.2.2.1 ⟨⟨la, hla, by rw [md_of_mode hlam]; exact hat⟩,
    ⟨lc, hlc, by rw [md_of_mode hlcm]; exact hct⟩⟩, fun h => ?_⟩
  obtain ⟨la', lc', hla', hlc', hap⟩ := h.2.2.2.1
  rw [hla] at hla'; cases hla'
  rw [hlc] at hlc'; cases hlc'
  rw [apart_of_mode hlam hlcm] at hap
  simp [ByteMode.apart_eq, AccLoc.mixed, hx] at hap

/-! ### LangRef's race rule: a racing read names no source -/

/-- **Under LangRef's race rule no read-modify-write races with what it reads**: a read that races
with its source (which it may see, the reader not happening before it, and no write between them
along happens-before when they race) is a racing read, which names no source. -/
theorem updRaceFree_of_racy (hWf : G.Wf) (hac : Acyclic G.porfStep)
    {rs : RE ByteMode ByteLoc Byte O} (hrs : rs.Back)
    (hok : ∀ r, G.RacyRead ((RC11.hb rs).den G) r → G.rf r = none) :
    UpdRaceFree G ((RC11.hb rs).den G) := by
  intro a c hrf _
  obtain ⟨hR, haW, hl⟩ := hWf.rf_dom c a hrf
  have hca : ¬ (RC11.hb rs).den G c a := fun h =>
    hac _ (Graph.porf_plus_step ((hb_porf hrs h).tail (.inr hrf)))
  have hsee : ¬ (RC11.hb rs).den G a c → G.MaySee ((RC11.hb rs).den G) c a :=
    fun hn => ⟨haW, hl, hca, fun _ _ _ h1 h2 => hn (Relation.TransGen.trans h1 h2)⟩
  have hnone : ¬ G.RacyRead ((RC11.hb rs).den G) c := fun h => by
    rw [hok c h] at hrf; cases hrf
  exact ⟨fun h => hnone ⟨hR, a, c, .inr (hsee h.2.2.2.2.1), .inl rfl, .inl h⟩,
    fun h => hnone ⟨hR, a, c, .inr (hsee h.2.2.2.2.1), .inl rfl, .inr h⟩⟩

/-- **Under LangRef's race rule over SC, a graph whose writing accesses are runs is acyclic up to
them**, with no hypothesis on races: the rule gives racing reads no source and SC accepts the
graph `G'` with each racing read given one (`Graph.RaceValOk`), whose order contains `po ∪ rf` of
`G` (`Graph.SameButRval.poStep_iff`, the sources off racing reads kept) and whose coherence is
`G`'s; no read-modify-write races with what it reads (`updRaceFree_of_racy`). -/
theorem grpAcyclic_sc_raceVal {src : Sourceless} {G' : Graph ByteMode ByteLoc Byte O}
    (hWf : G.Wf) (hinv : WInv G key)
    (hco : ∀ x y, G.co x y ↔ G.isW x ∧ G.isW y ∧ G.sameLoc x y ∧
      ∃ kx ky, key x = some kx ∧ key y = some ky ∧ kx < ky)
    {rs : RE ByteMode ByteLoc Byte O} (hrs : rs.Back)
    (hok : ∀ r, G.RacyRead ((RC11.hb rs).den G) r → G.rf r = none)
    (hrev : G.RevalAt (G.RacyRead ((RC11.hb rs).den G)) G') (hW' : G'.Wf)
    (hc : (SC.cat : Cat ByteMode ByteLoc Byte O).cons src G') : G.GrpAcyclic (SameAcc G) := by
  have hsame := Graph.SameButRval.of_revalAt hrev
  have hrf' : ∀ {a c}, G.rf c = some a → G'.rf c = some a := fun {a c} h => by
    have hn : ¬ G.RacyRead ((RC11.hb rs).den G) c := fun hr => by rw [hok c hr] at h; cases h
    rw [hrev.2.1 c hn]; exact h
  have hsub : ∀ a c, G.porfStep a c → (SC.ord : RE ByteMode ByteLoc Byte O).den G' a c :=
    fun a c h => h.elim (fun h => SC.po_sub_ord _ _
      (Relation.TransGen.single ((hsame.poStep_iff a c).mpr h))) fun h => .inr (.inl (hrf' h))
  have hord := SC.acyclic_of_cons hc
  have hac : Acyclic G.porfStep := fun x hx => hord x (transGen_mono hsub hx)
  refine grpAcyclic_of_updRaceFree hWf hinv hord hsub hrs (fun a c hrf _ _ hj => ?_)
    (updRaceFree_of_racy hWf hac hrs hok)
  obtain ⟨ma, mc, ha, hc', hat, hct, hx⟩ := hj
  have h1 : G'.co a c := Graph.co_of_rf_sc hc hW' (hrf' hrf)
    ((hsame.isW_iff c).mpr (isW_of_wmodeOf hc'))
  rw [hrev.1] at h1
  have h2 := co_first_of_joint hinv hco ⟨ma, mc, ha, hc', hat, hct, hx⟩ h1
  rw [← hrev.1] at h2
  exact .inr (.single (.inr (.inr (.inl h2))))

/-- **The graph of a log consistent under LangRef's race rule over LLVM's SC model is acyclic up
to its writing accesses** (`grpAcyclic_sc_raceVal`). -/
theorem grpAcyclic_llvmSCPoison (hWf : G.Wf) (hinv : WInv G key)
    (hco : ∀ x y, G.co x y ↔ G.isW x ∧ G.isW y ∧ G.sameLoc x y ∧
      ∃ kx ky, key x = some kx ∧ key y = some ky ∧ kx < ky)
    {rs : RE ByteMode ByteLoc Byte O} (hrs : rs.Back)
    (h : G.RaceValOk (llvmSCModel (O := O)).cons ((RC11.hb rs).den G) poisonRead) :
    G.GrpAcyclic (SameAcc G) := by
  obtain ⟨hok, G', hW', hrev, hc⟩ := h
  exact grpAcyclic_sc_raceVal hWf hinv hco hrs (fun r hr => (hok r hr).1) hrev hW' hc.1.1

/-! ### RC11: the atomic sources of the reader's extent

Under RC11 the order is `po ∪ rf` alone, so a source that is an atomic access of the reader's
extent is not ordered by coherence: the rank asks a `po ∪ rf` path between the first bytes.
Update atomicity gives it unless another write sits between them at the first byte, which the
first byte then reads (`rc11_joint_first`): that write is not of the extent (atomicity at the
reader's byte would fail, one key per atomic request), it is not happens-before the source's first
byte (coherence), so it is happens-after it, a path to the reader's first byte, or it races with
it. **Without race freedom such a write exists** in graphs RC11 accepts per byte: a plain or
mixed-size write between them at the first byte, which the first byte reads, and the first byte
read by a step that leads to the source's step, close a cycle of steps (module doc). The
hypothesis is `JointFirstRaceFree`, which race freedom gives. -/

/-- **The write the first byte of a read-modify-write reads, when its later byte reads an atomic
access of its extent and that write is not the access's first byte, does not race with that
first byte**: the hypothesis RC11 needs for the atomic sources of the reader's extent
(`rc11_joint_first`). -/
def JointFirstRaceFree (G : Graph ByteMode ByteLoc Byte O) (hb : Rel) : Prop :=
  ∀ a c w, G.rf c = some a → JointAtomic G a c → G.rf (firstByte G c) = some w →
    w ≠ firstByte G a → ¬ G.Race hb (firstByte G a) w ∧ ¬ G.ApartRace hb (firstByte G a) w

/-- Race freedom gives it. -/
theorem JointFirstRaceFree.of_raceFree {rs : RE ByteMode ByteLoc Byte O} (hfree : G.RaceFree rs)
    (hap : G.ApartFree ((RC11.hb rs).den G)) : JointFirstRaceFree G ((RC11.hb rs).den G) :=
  fun _ _ _ _ _ _ _ => ⟨fun h => hfree ⟨_, _, h⟩, hap _ _⟩

/-- A label that reads and writes is an update. -/
theorem isU_of_isR_isW {l : BLab O} (hR : l.isR = true) (hW : l.isW = true) : l.isU = true := by
  cases l <;> simp_all [Lab.isR, Lab.isW, Lab.isU]

/-- **Under RC11 a read-modify-write is coherence-after the write it reads**: the other way,
`[U] ; co ; rf` would be a cycle of the extended coherence order through an update. -/
theorem co_of_rf_rc11 {rs : RE ByteMode ByteLoc Byte O} {src : Sourceless}
    (hc : (RC11.cat rs).cons src G) (hWf : G.Wf) {a c : Eid} (hrf : G.rf c = some a)
    (hW : G.isW c) : G.co a c := by
  obtain ⟨hR, hWa, x, h1, h2⟩ := hWf.rf_dom c a hrf
  have hirr : Irrefl ((RE.seq (RE.filt Lab.isU) RE.eco : RE ByteMode ByteLoc Byte O).den G) :=
    hc.2.2 (.irrefl _) (by simp [RC11.cat, RC11.cohAxs])
  have hac : Acyclic G.porf := (RC11.porfAcyclic src rs).porf G hWf hc
  have hne : a ≠ c := fun e => by subst e; exact hac a (.single (.inr hrf))
  rcases hWf.co_total a c hWa hW ⟨x, h2, h1⟩ hne with h | h
  · exact h
  · exfalso
    obtain ⟨l, hl, hlR⟩ := hR
    obtain ⟨l', hl', hlW⟩ := hW
    rw [hl] at hl'; cases hl'
    exact hirr c ⟨c, RE.den_filt.mpr ⟨rfl, l, hl, isU_of_isR_isW hlR hlW⟩,
      .tail (.single (.inr (.inl h))) (.inl hrf)⟩

/-- **Under RC11, an atomic source of a later byte's extent leads along `po ∪ rf` from its
access's first byte to the reader's**, when the write the reader's first byte reads, if another,
does not race with the source's first byte (`hrace`, from `JointFirstRaceFree`). The two first
bytes are in coherence (one key per atomic request), the reader's first byte is an update (all the
access's bytes are), and atomicity makes it read the coherence-latest write before it: the
source's first byte, a `po ∪ rf` edge; or a write after it, which is not of the extent (it would
sit between the source and the reader at the reader's byte, against atomicity there), so it is
plain or mixed-size, and, racing with the source's first byte only if unordered by
happens-before, it happens after it (coherence forbids the other way): a `po ∪ rf` path. -/
theorem rc11_joint_first {rs : RE ByteMode ByteLoc Byte O} {src : Sourceless}
    (hc : (RC11.cat rs).cons src G) (hWf : G.Wf) (hinv : WInv G key)
    (hco : ∀ x y, G.co x y ↔ G.isW x ∧ G.isW y ∧ G.sameLoc x y ∧
      ∃ kx ky, key x = some kx ∧ key y = some ky ∧ kx < ky)
    (hrs : rs.Back) {a c : Eid} (hrf : G.rf c = some a) (hj : JointAtomic G a c)
    (hrace : ∀ w, G.rf (firstByte G c) = some w → w ≠ firstByte G a →
      ¬ G.Race ((RC11.hb rs).den G) (firstByte G a) w ∧
        ¬ G.ApartRace ((RC11.hb rs).den G) (firstByte G a) w) :
    Relation.TransGen G.porfStep (firstByte G a) (firstByte G c) := by
  obtain ⟨ma, mc, ha, hc', hat, hct, hx⟩ := hj
  have hcW := isW_of_wmodeOf hc'
  obtain ⟨hcR, haW, hlca⟩ := hWf.rf_dom c a hrf
  have h0 := co_first_of_joint hinv hco ⟨ma, mc, ha, hc', hat, hct, hx⟩
    (co_of_rf_rc11 hc hWf hrf hcW)
  obtain ⟨hfa, hla, hka, -⟩ := hinv.first ha
  obtain ⟨hfc, hlc, hkc, hRc⟩ := hinv.first hc'
  have ha0W := isW_of_wmodeOf hfa
  have hu0W := isW_of_wmodeOf hfc
  have hu0R : G.isR (firstByte G c) := hRc.mpr hcR
  have hl0 : G.sameLoc (firstByte G c) (firstByte G a) := ⟨_, hlc, by rw [hla, hx]⟩
  have hatom : Irrefl ((RE.atomicity : RE ByteMode ByteLoc Byte O).den G) :=
    hc.2.2 (.irrefl _) (by simp [RC11.cat, RC11.cohAxs])
  have hU : ∀ e, G.isR e → G.isW e → G.has Lab.isU e := fun e ⟨l, hl, hR⟩ ⟨l', hl', hW⟩ => by
    rw [hl] at hl'; cases hl'; exact ⟨l, hl, isU_of_isR_isW hR hW⟩
  have hne0 : firstByte G c ≠ firstByte G a := fun e =>
    hWf.co_irrefl _ (by rw [e] at h0; exact h0)
  cases hw : G.rf (firstByte G c) with
  | none =>
    -- a sourceless first byte is coherence-before the source's first byte: atomicity fails
    exact (hatom (firstByte G c) ⟨_, RE.den_filt.mpr ⟨rfl, hU _ hu0R hu0W⟩, _,
      .inr ⟨hne0, hw, hu0R, ha0W, hl0⟩, h0⟩).elim
  | some w0 =>
    by_cases hw0 : w0 = firstByte G a
    · rw [hw0] at hw; exact .single (.inr hw)
    have hw0W : G.isW w0 := (hWf.rf_dom _ _ hw).2.1
    have hl1 : G.sameLoc (firstByte G a) w0 :=
      Graph.sameLoc_trans (Graph.sameLoc_symm hl0) (hWf.rf_dom _ _ hw).2.2
    have hcow : G.co w0 (firstByte G c) := co_of_rf_rc11 hc hWf hw hu0W
    rcases hWf.co_total _ _ ha0W hw0W hl1 (Ne.symm hw0) with h1 | h1
    · by_cases hhb : (RC11.hb rs).den G (firstByte G a) w0
      · exact (Graph.porf_plus_step (hb_porf hrs hhb)).tail (.inr hw)
      exfalso
      have hnb : ¬ (RC11.hb rs).den G w0 (firstByte G a) := fun h =>
        RC11.irrefl_hb_eco hc w0 ⟨_, h, .inr (.single (.inr (.inl h1)))⟩
      obtain ⟨hr1, hr2⟩ := hrace w0 hw hw0
      have hne1 : firstByte G a ≠ w0 := Ne.symm hw0
      obtain ⟨mw, hmw⟩ := wmodeOf_of_isW hw0W
      obtain ⟨la0, hla0, -, hla0m⟩ := wmodeOf_some hfa
      obtain ⟨lw, hlw, -, hlwm⟩ := wmodeOf_some hmw
      -- one extent: the modes are not apart
      have hna : ModeClass.apart { ma with idx := 0 } mw = false := by
        refine Bool.eq_false_iff.mpr fun h => hr2 ⟨hne1, hl1, .inl ha0W,
          ⟨la0, lw, hla0, hlw, ?_⟩, hhb, hnb⟩
        rw [apart_of_mode hla0m hlwm]; exact h
      have hxw : ma.acc = mw.acc :=
        acc_eq_of_napart (ma := { ma with idx := 0 }) hinv hfa hmw hl1 hna
      -- both atomic
      have hwat : ModeClass.atomic mw = true := by
        refine Classical.byContradiction fun hn => hr1 ⟨hne1, hl1, .inl ha0W,
          fun ⟨_, h2⟩ => hn ?_, hhb, hnb⟩
        obtain ⟨l, hl, hl2⟩ := h2
        rw [hlw] at hl; cases hl
        rwa [md_of_mode hlwm] at hl2
      -- the write is its access's first byte
      obtain ⟨hlw0, hiw⟩ := hinv.loc hmw
      have hi0 : mw.idx = 0 := by
        obtain ⟨y, hy1, hy2⟩ := (hWf.rf_dom _ _ hw).2.2
        rw [hlc] at hy1; rw [hlw0] at hy2
        have := (Option.some.inj hy1).trans (Option.some.inj hy2).symm
        rw [← hx, hxw] at this
        simp [AccLoc.byte] at this
        omega
      -- its byte at the reader's index sits between the source and the reader there
      obtain ⟨hlcx, hic⟩ := hinv.loc hc'
      obtain ⟨-, -, hW3⟩ := hinv w0 mw hmw
      have hj' : mc.idx < mw.acc.size := by rw [← hxw, hx]; exact hic
      obtain ⟨hwj, hlj, hkj, -⟩ := hW3 mc.idx hj'
      obtain ⟨-, -, -, k1, k2, hk1, hk2, hlt1⟩ := (hco _ _).mp h1
      obtain ⟨-, -, -, k3, k4, hk3, hk4, hlt2⟩ := (hco _ _).mp hcow
      have e23 : k2 = k3 := Option.some.inj (hk2.symm.trans hk3)
      rw [← e23] at hlt2
      have hlj' : G.sameLoc ⟨w0.tid, w0.idx - mw.idx + mc.idx⟩ c :=
        ⟨_, hlj, by rw [hlcx, ← hxw, hx]⟩
      have hcoa : G.co a ⟨w0.tid, w0.idx - mw.idx + mc.idx⟩ :=
        (hco _ _).mpr ⟨haW, isW_of_wmodeOf hwj,
          Graph.sameLoc_trans (Graph.sameLoc_symm hlca) (Graph.sameLoc_symm hlj'), k1, k2,
          by rw [← hka hat]; exact hk1, by rw [hkj hwat]; exact hk2, hlt1⟩
      have hcoc : G.co ⟨w0.tid, w0.idx - mw.idx + mc.idx⟩ c :=
        (hco _ _).mpr ⟨isW_of_wmodeOf hwj, hcW, hlj', k2, k4, by rw [hkj hwat]; exact hk2,
          by rw [← hkc hct]; exact hk4, hlt2⟩
      have hnc : c ≠ ⟨w0.tid, w0.idx - mw.idx + mc.idx⟩ := fun e =>
        hWf.co_irrefl c (by rw [← e] at hcoc; exact hcoc)
      exact hatom c ⟨c, RE.den_filt.mpr ⟨rfl, hU c hcR hcW⟩, _, .inl ⟨hnc, a, hrf, hcoa⟩, hcoc⟩
    · -- the write before the source's first byte: the first byte reads past it, against atomicity
      exact (hatom (firstByte G c) ⟨_, RE.den_filt.mpr ⟨rfl, hU _ hu0R hu0W⟩, _,
        .inl ⟨hne0, w0, hw, h1⟩, h0⟩).elim

/-- **Under RC11, a graph whose writing accesses are runs is acyclic up to them** when its
read-modify-writes do not race with what they read at their later bytes (`UpdRaceFree`) and the
writes the first bytes of those reading atomic accesses of their extent read do not race with
the source's first byte (`JointFirstRaceFree`), races measured with RC11's happens-before over
its release sequence: the order is `po ∪ rf`, acyclic by no-thin-air
(`grpAcyclic_of_updRaceFree`, `rc11_joint_first`). In place of `SrcFirst`. -/
theorem grpAcyclic_rc11 {rs : RE ByteMode ByteLoc Byte O} {src : Sourceless}
    (hc : (RC11.cat rs).cons src G) (hWf : G.Wf) (hinv : WInv G key)
    (hco : ∀ x y, G.co x y ↔ G.isW x ∧ G.isW y ∧ G.sameLoc x y ∧
      ∃ kx ky, key x = some kx ∧ key y = some ky ∧ kx < ky)
    (hrs : rs.Back) (hfree : UpdRaceFree G ((RC11.hb rs).den G))
    (hjf : JointFirstRaceFree G ((RC11.hb rs).den G)) : G.GrpAcyclic (SameAcc G) :=
  grpAcyclic_of_updRaceFree hWf hinv
    (Graph.acyclic_porf_iff.mp ((RC11.porfAcyclic src rs).porf G hWf hc)) (fun _ _ h => h) hrs
    (fun a c hrf _ _ hj => .inr (rc11_joint_first hc hWf hinv hco hrs hrf hj
      fun w hw hw0 => hjf a c w hrf hj hw hw0)) hfree

/-- **Under RC11, a race-free graph whose writing accesses are runs is acyclic up to them**
(`grpAcyclic_rc11`). -/
theorem grpAcyclic_rc11_raceFree {rs : RE ByteMode ByteLoc Byte O} {src : Sourceless}
    (hc : (RC11.cat rs).cons src G) (hWf : G.Wf) (hinv : WInv G key)
    (hco : ∀ x y, G.co x y ↔ G.isW x ∧ G.isW y ∧ G.sameLoc x y ∧
      ∃ kx ky, key x = some kx ∧ key y = some ky ∧ kx < ky)
    (hrs : rs.Back) (hfree : G.RaceFree rs) (hap : G.ApartFree ((RC11.hb rs).den G)) :
    G.GrpAcyclic (SameAcc G) :=
  grpAcyclic_rc11 hc hWf hinv hco hrs (UpdRaceFree.of_raceFree hfree hap)
    (JointFirstRaceFree.of_raceFree hfree hap)

end Rank

/-! ## (b) Each access lies in one move; a move's updates are one access -/

section Blocks
variable {E O : Type} {sm : SplitModel ByteMode ByteLoc Byte O} {race : LlvmRule O}
  {obs : E → Option O}

local notation "bL" => llvmBinding sm race obs

/-- A labelled pool event that writes is an access, its label the access's. -/
theorem plab_isW {pe : PoolEv E BAcc} {l : BLab O} (h : (bL).plab pe = some l)
    (hW : l.isW = true) : ∃ a, pe = .mem a ∧ l = BAcc.lab a := by
  have hw : ((bL).plab pe).any Lab.isW = true := by rw [h]; exact hW
  cases pe with
  | mem a => exact ⟨a, rfl, (Option.some.inj h).symm⟩
  | ev e' => cases ho : obs e' <;> simp [Binding.plab, PoolEv.labVia, ho, Lab.isW] at hw
  | badJoin u why => cases why <;> simp [Binding.plab, PoolEv.labVia, Lab.isW] at hw
  | rdv r e => cases e <;> simp [Binding.plab, PoolEv.labVia, Lab.isW] at hw
  | test b n m d => cases m <;> simp [Binding.plab, PoolEv.labVia, Lab.isW] at hw
  | _ => simp [Binding.plab, PoolEv.labVia, Lab.isW] at hw

/-- The graph of a log labels each event as the entry behind it. -/
theorem lab_graph (H : BLog E) (e : Eid) :
    ((bL).graph H).lab e = (evAt (bL).plab ((bL).mlog H) e).bind (bL).plab := by
  show (poolLabels (bL).plab ((bL).mlog H) (numThr ((bL).mlog H))).lab e = _
  rw [Graph.lab_getD, thr_poolLabels_nthr, ← getElem?_filterMap_eq]
  rfl

/-- **In the graph of every log the guessing memory reaches, writing accesses are runs of their
thread** (`WInv`), with the log's coherence keys (`wruns_of_greaches`). -/
theorem winv_of_greaches {H : BLog E} {m : Unit} (h : (bL).GReaches H m) :
    WInv ((bL).graph H) (keyAt (bL).plab (PoolEv.key (bL).wkey) ((bL).mlog H)) := by
  intro e mb hm
  obtain ⟨l, hl, hW, hlm⟩ := wmodeOf_some hm
  rw [lab_graph] at hl
  obtain ⟨pe, hpe, hpl⟩ := Option.bind_eq_some_iff.mp hl
  obtain ⟨a, rfl, rfl⟩ := plab_isW hpl hW
  have hmb : a.bmode = mb := by
    have := BAcc.lab_mode (O := O) a; rw [hlm] at this; exact (Option.some.inj this).symm
  subst hmb
  have haW : a.isW = true := by rw [← BAcc.lab_isW (O := O)]; exact hW
  have hS : ((labEvs (bL).plab ((bL).mlog H) e.tid)[e.idx]?).map Prod.snd = some (.mem a) := hpe
  obtain ⟨h1, h2, h3⟩ := wruns_of_greaches h e.tid e.idx a hS haW
  refine ⟨h1, h2, fun j hj => ?_⟩
  obtain ⟨a', h4, h5, h6, h7, h8, h9⟩ := h3 j hj
  have hev : evAt (bL).plab ((bL).mlog H) ⟨e.tid, e.idx - a.bmode.idx + j⟩ = some (.mem a') := h4
  have hlab' : ((bL).graph H).lab ⟨e.tid, e.idx - a.bmode.idx + j⟩ = some (BAcc.lab a') := by
    rw [lab_graph, hev]; rfl
  have hle : ((bL).graph H).lab e = some (BAcc.lab a) := by
    rw [lab_graph, hpe]; rfl
  refine ⟨?_, ?_, fun hat => ?_, ?_⟩
  · rw [wmodeOf_of hlab' (by rw [BAcc.lab_isW]; exact h5) (BAcc.lab_mode a'), h6]
  · show (((bL).graph H).lab _).bind Lab.loc? = _
    rw [hlab', Option.bind_some, BAcc.lab_loc, h7]
  · simp only [keyAt, hev, hpe, Option.bind_some]
    exact (BAcc.key_eq a').trans ((h8 hat).trans (BAcc.key_eq a).symm)
  · simp only [Graph.isR, Graph.has, hlab', hle, Option.some.injEq, exists_eq_left']
    rw [BAcc.lab_isR_of_isW h5, BAcc.lab_isR_of_isW haW, h9]

/-- The labelled entries of a block of one thread, counted at that thread. -/
theorem labCount_tagged {u : Tid} {A : BLog E} (h : ∀ e ∈ A, e.1 = u) :
    labCount (bL).plab ((bL).mlog A) ((bL).thr u) = (A.filterMap (bL).lab).length := by
  induction A with
  | nil => rfl
  | cons e A ih =>
    rw [show e :: A = [e] ++ A from rfl, Binding.labCount_mlog_append, Binding.labCount_mlog_single,
      ih fun e' he' => h e' (List.mem_cons_of_mem _ he'), h e (List.mem_cons_self ..)]
    cases hl : (bL).lab e <;> simp [hl] <;> omega

/-- **A writing event's access starts in its block**: the first byte of a writing event of block
`k` is in the range of `k`'s labelled entries of its thread, when each move's writing accesses are
runs (`WRuns`). -/
theorem first_inBlock {ms : List (Tid × BLog E)}
    (hruns : ∀ mv ∈ ms, ∀ u, WRuns (labEvs (bL).plab ((bL).mlog mv.2) u))
    {k : Nat} {a : Eid} (hk : (bL).InBlock ms k a) {mb : ByteMode}
    (hm : wmodeOf ((bL).graph (logOf ms)) a = some mb) :
    ∃ P β Q, ms = P ++ β :: Q ∧ P.length = k ∧
      labCount (bL).plab ((bL).mlog (logOf P)) a.tid ≤ (firstByte ((bL).graph (logOf ms)) a).idx ∧
      (firstByte ((bL).graph (logOf ms)) a).idx <
        labCount (bL).plab ((bL).mlog (logOf P)) a.tid +
          labCount (bL).plab ((bL).mlog β.2) a.tid := by
  obtain ⟨P, β, Q, A, y, B, hms, rfl, hβ, hy, rfl⟩ := hk
  refine ⟨P, β, Q, hms, rfl, ?_⟩
  obtain ⟨hlab, -⟩ := Binding.block_ev hms hβ (fun _ hq => lt_nthr hq) hy
  obtain ⟨l, hl, hW, hlm⟩ := wmodeOf_some hm
  change ((bL).graphN (logOf ms) (numThr ((bL).mlog (logOf ms)))).lab _ = _ at hl
  rw [hlab] at hl
  obtain ⟨acc, hya, rfl⟩ := plab_isW hl hW
  have hmb : acc.bmode = mb := by
    have := BAcc.lab_mode (O := O) acc; rw [hlm] at this; exact (Option.some.inj this).symm
  have haW : acc.isW = true := by rw [← BAcc.lab_isW (O := O)]; exact hW
  have hy' : ((bL).plab y.2).isSome = true := hy
  have h1 : labEvs (bL).plab ((bL).mlog [y]) ((bL).thr y.1) = [((bL).thr y.1, y.2)] := by
    simp [labEvs, Binding.mlog, Concurrency.projThr, hy']
  have hsplit : labEvs (bL).plab ((bL).mlog β.2) ((bL).thr y.1) =
      labEvs (bL).plab ((bL).mlog A) ((bL).thr y.1) ++ [((bL).thr y.1, y.2)] ++
        labEvs (bL).plab ((bL).mlog B) ((bL).thr y.1) := by
    rw [hβ, show A ++ y :: B = A ++ [y] ++ B by simp, Binding.labEvs_mlog_append,
      Binding.labEvs_mlog_append, h1]
  have hidx : acc.bmode.idx ≤ labCount (bL).plab ((bL).mlog A) ((bL).thr y.1) := by
    refine (hruns β (by rw [hms]; simp) ((bL).thr y.1) _ acc ?_ haW).1
    rw [hsplit]
    simp [labCount, hya]
  have hlt : labCount (bL).plab ((bL).mlog A) ((bL).thr y.1) <
      labCount (bL).plab ((bL).mlog β.2) ((bL).thr y.1) := by
    unfold labCount; rw [hsplit]; simp
  rw [hmb] at hidx
  rw [firstByte_of_some hm]
  show labCount (bL).plab ((bL).mlog (logOf P)) ((bL).thr y.1) ≤
      labCount (bL).plab ((bL).mlog (logOf P ++ A)) ((bL).thr y.1) - mb.idx ∧
    labCount (bL).plab ((bL).mlog (logOf P ++ A)) ((bL).thr y.1) - mb.idx <
      labCount (bL).plab ((bL).mlog (logOf P)) ((bL).thr y.1) +
        labCount (bL).plab ((bL).mlog β.2) ((bL).thr y.1)
  rw [Binding.labCount_mlog_append]
  omega

/-- **Each writing access lies in one move**: two writing events of one access are events of one
block, when each move's writing accesses are runs. -/
theorem sameAcc_block {ms : List (Tid × BLog E)}
    (hruns : ∀ mv ∈ ms, ∀ u, WRuns (labEvs (bL).plab ((bL).mlog mv.2) u))
    {a c : Eid} {k k' : Nat} (hs : SameAcc ((bL).graph (logOf ms)) a c)
    (ha : (bL).InBlock ms k a) (hc : (bL).InBlock ms k' c) : k = k' := by
  obtain ⟨ma, hma⟩ := Option.isSome_iff_exists.mp hs.1
  obtain ⟨mc, hmc⟩ := Option.isSome_iff_exists.mp hs.2.1
  obtain ⟨P, β, Q, hms, rfl, h1, h2⟩ := first_inBlock hruns ha hma
  obtain ⟨P', β', Q', hms', rfl, h1', h2'⟩ := first_inBlock hruns hc hmc
  have ht : a.tid = c.tid := by
    rw [← firstByte_tid _ a, ← firstByte_tid _ c, hs.2.2]
  rw [hs.2.2, ht] at h1 h2
  have key : ∀ {P P' Q Q' : List (Tid × BLog E)} {β β' : Tid × BLog E},
      P ++ β :: Q = P' ++ β' :: Q' → P.length < P'.length → ∀ t,
        labCount (bL).plab ((bL).mlog (logOf P)) t + labCount (bL).plab ((bL).mlog β.2) t ≤
          labCount (bL).plab ((bL).mlog (logOf P')) t := by
    intro P P' Q Q' β β' h hlt t
    obtain ⟨M, rfl, -⟩ := split_two h hlt
    rw [logOf_append, logOf_cons, Binding.labCount_mlog_append, Binding.labCount_mlog_append]
    omega
  rcases Nat.lt_trichotomy P.length P'.length with hlt | heq | hgt
  · have := key (hms.symm.trans hms') hlt c.tid; omega
  · exact heq
  · have := key (hms'.symm.trans hms) hgt c.tid; omega

/-- **The updates of a list of labels are the bytes of one access, in order**: two updates at
positions `p₁` and `p₂` are bytes `i₁` and `i₂` of their accesses with `p₁ + i₂ = p₂ + i₁`. Two
read-modify-writes in one step break it (their first bytes are at two positions, both index `0`);
the bytes of one access, consecutive, keep it. -/
def UpdOne (ls : List (BLab O)) : Prop :=
  ∀ (p₁ p₂ : Nat) (l₁ l₂ : BLab O) (m₁ m₂ : ByteMode), ls[p₁]? = some l₁ → ls[p₂]? = some l₂ →
    Lab.isUpd l₁ = true →
    Lab.isUpd l₂ = true → l₁.mode? = some m₁ → l₂.mode? = some m₂ → p₁ + m₂.idx = p₂ + m₁.idx

/-- A list of at most one label has its updates in one access. -/
theorem updOne_of_length {ls : List (BLab O)} (h : ls.length ≤ 1) : UpdOne ls := by
  intro p₁ p₂ l₁ l₂ m₁ m₂ h₁ h₂ _ _ hm₁ hm₂
  have hp₁ : p₁ < ls.length := by
    refine Nat.lt_of_not_le fun h' => ?_; rw [List.getElem?_eq_none h'] at h₁; cases h₁
  have hp₂ : p₂ < ls.length := by
    refine Nat.lt_of_not_le fun h' => ?_; rw [List.getElem?_eq_none h'] at h₂; cases h₂
  obtain rfl : p₁ = 0 := by omega
  obtain rfl : p₂ = 0 := by omega
  rw [h₁] at h₂; cases h₂; rw [hm₁] at hm₂; cases hm₂; rfl

/-- **A request's updates are one access's bytes, in order** (`UpdOne`): an update's byte `i` is
at position `i`. -/
theorem accs_updOne {β : Type} (q : BReq β) (c : q.Ch) :
    UpdOne ((q.accs c).map (llvmBinding sm race obs).alab) := by
  intro p₁ p₂ l₁ l₂ m₁ m₂ h₁ h₂ hu₁ hu₂ hm₁ hm₂
  rw [List.getElem?_map] at h₁ h₂
  obtain ⟨a₁, ha₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
  obtain ⟨a₂, ha₂, rfl⟩ := Option.map_eq_some_iff.mp h₂
  have hw : ∀ a : BAcc, Lab.isUpd ((llvmBinding sm race obs).alab a) = true → a.isW = true := by
    intro a h
    cases a <;> simp_all [Binding.alab, Concurrency.Access.lab, Lab.mapMd, Lab.isUpd, BAcc.isW]
  have e₁ := (accs_wrun q c ha₁ (hw a₁ hu₁)).1
  have e₂ := (accs_wrun q c ha₂ (hw a₂ hu₂)).1
  change (BAcc.lab a₁ : BLab O).mode? = some m₁ at hm₁
  change (BAcc.lab a₂ : BLab O).mode? = some m₂ at hm₂
  rw [BAcc.lab_mode] at hm₁ hm₂
  cases hm₁; cases hm₂
  omega

/-- An update entry of a block: its label, at its position among the block's labels, its byte
mode, and its event, numbered after the block's earlier labelled entries. -/
theorem upd_entry {ms P Q : List (Tid × BLog E)} {β : Tid × BLog E} (hms : ms = P ++ β :: Q)
    (htg : Tagged ms) {A B : BLog E} {w : Ev E BAcc} (hβ : β.2 = A ++ w :: B)
    (hw : ((bL).lab w).any Lab.isUpd = true) :
    ∃ l mb, (β.2.filterMap (bL).lab)[(A.filterMap (bL).lab).length]? = some l ∧
      Lab.isUpd l = true ∧ l.mode? = some mb ∧
      wmodeOf ((bL).graph (logOf ms)) ((bL).evAfter (logOf P ++ A) w) = some mb ∧
      (bL).evAfter (logOf P ++ A) w = ⟨(bL).thr β.1, labCount (bL).plab ((bL).mlog (logOf P))
        ((bL).thr β.1) + (A.filterMap (bL).lab).length⟩ := by
  obtain ⟨l, hl, hu⟩ : ∃ l, (bL).lab w = some l ∧ Lab.isUpd l = true := by
    cases h : (bL).lab w with
    | none => rw [h] at hw; cases hw
    | some l => rw [h] at hw; exact ⟨l, rfl, hw⟩
  obtain ⟨mb, hmb, hW⟩ : ∃ mb, l.mode? = some mb ∧ l.isW = true := by
    cases l <;> simp_all [Lab.isUpd, Lab.mode?, Lab.isW]
  have htgβ : ∀ e ∈ β.2, e.1 = β.1 := htg β (by rw [hms]; simp)
  have hw1 : w.1 = β.1 := htgβ w (by rw [hβ]; simp)
  obtain ⟨hlab, -⟩ := Binding.block_ev hms hβ (fun _ hq => lt_nthr hq) (by rw [hl]; rfl)
  refine ⟨l, mb, ?_, hu, hmb, wmodeOf_of (hlab.trans hl) hW hmb, ?_⟩
  · rw [hβ, List.filterMap_append, List.filterMap_cons_some hl]; simp
  · show (⟨(bL).thr w.1, labCount (bL).plab ((bL).mlog (logOf P ++ A)) ((bL).thr w.1)⟩ : Eid) = _
    rw [hw1, Binding.labCount_mlog_append,
      labCount_tagged (u := β.1) (A := A) fun e he =>
        htgβ e (by rw [hβ]; exact List.mem_append_left _ he)]

/-- **A block's updates are one access** (`Binding.BlkUpd` within `SameAcc`), when the labels of
each move have their updates in one access (`UpdOne`) and writing accesses are runs. -/
theorem blkUpd_sameAcc {ms : List (Tid × BLog E)} (htg : Tagged ms)
    (hU : ∀ mv ∈ ms, UpdOne (mv.2.filterMap (bL).lab)) {key : Eid → Option Nat}
    (hinv : WInv ((bL).graph (logOf ms)) key) {a c : Eid} (h : (bL).BlkUpd ms a c) :
    SameAcc ((bL).graph (logOf ms)) a c := by
  obtain ⟨P, β, Q, A₁, y, B₁, A₂, z, B₂, hms, h1, h2, hy, hz, rfl, rfl⟩ := h
  obtain ⟨l₁, m₁, hp₁, hu₁, hm₁, hw₁, he₁⟩ := upd_entry hms htg h1 hy
  obtain ⟨l₂, m₂, hp₂, hu₂, hm₂, hw₂, he₂⟩ := upd_entry hms htg h2 hz
  have hone := hU β (by rw [hms]; simp) _ _ _ _ _ _ hp₁ hp₂ hu₁ hu₂ hm₁ hm₂
  have hi₁ := (hinv _ _ hw₁).1
  have hi₂ := (hinv _ _ hw₂).1
  refine ⟨by simp [hw₁], by simp [hw₂], ?_⟩
  rw [firstByte_of_some hw₁, firstByte_of_some hw₂]
  rw [he₁] at hi₁ ⊢
  rw [he₂] at hi₂ ⊢
  simp only at hi₁ hi₂ ⊢
  simp only [Eid.mk.injEq, true_and]
  omega

/-- **Moves whose labels read before they write but for the updates of one access are acyclic
along `po ∪ rf`**, in a log the guessing memory reaches move by move whose graph is acyclic up to
its writing accesses (`Binding.blockAcyclic_of_grpReadsFirst` with `SameAcc`): a move's updates are
one access (`blkUpd_sameAcc`), and an access lies in one move (`sameAcc_block`). -/
theorem blockAcyclic_sameAcc {ms : List (Tid × BLog E)} (htg : Tagged ms)
    (hR : (bL).GrpReadsFirst ms) (hU : ∀ mv ∈ ms, UpdOne (mv.2.filterMap (bL).lab))
    (hG : (bL).GReaches (logOf ms) ()) (hmv : ∀ mv ∈ ms, (bL).GReaches mv.2 ())
    (hW : ((bL).graph (logOf ms)).Wf)
    (hga : ((bL).graph (logOf ms)).GrpAcyclic (SameAcc ((bL).graph (logOf ms)))) :
    (bL).BlockAcyclic ms (numThr ((bL).mlog (logOf ms))) :=
  Binding.blockAcyclic_of_grpReadsFirst (SameAcc ((bL).graph (logOf ms))) htg hR
    (fun _ hq => lt_nthr hq) hW (fun _ _ h => blkUpd_sameAcc htg hU (winv_of_greaches hG) h)
    (fun _ _ _ _ hs ha hc =>
      sameAcc_block (fun mv h u => wruns_of_greaches (hmv mv h) u) hs ha hc) hga

end Blocks

/-! ## Module-level -/

section Module
variable {O : Type}

/-- **A property of the graphs of a module's runs that end at their first fault**, from the pool's
start with `setup` under the oracle `po`, whose logs are consistent as a whole. -/
def LlvmStopGraphs (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
    (obs : Event → Option O) (pick : Pick) (cfg : SemCfg) (m : Module) (po : POrc)
    (setup : MG (GMem pick) CallTarget) (P : Graph ByteMode ByteLoc Byte O → Prop) : Prop :=
  ∀ ms, StopMoves (tprogG (H := GMem pick) cfg m) po (gThreadsInit pick setup) ms →
    (llvmBinding sm race obs).WCons (logOf ms) → P ((llvmBinding sm race obs).graph (logOf ms))

/-- **The graphs LLVM's runs must have for the bridge over whole steps**: the graph of every run of
the module that ends at its first fault and is consistent as a whole is acyclic up to its writing
accesses (`Graph.GrpAcyclic` with `SameAcc`), which a move's updates are one of (`blkUpd_sameAcc`):
no cycle of `po ∪ rf` leaves the bytes of one access and comes back to them. Under SC from
`UpdRaceFree` (`llvmSC_grpAcyclic_updRaceFree`) or `SrcFirstSC` (`llvmSC_grpAcyclic`), under
LangRef's race rule over SC always (`llvmSCPoison_grpAcyclic`), under RC11 from `UpdRaceFree` and
`JointFirstRaceFree` (`llvmRC11_grpAcyclic_raceFree`), under every truncation-exact model from
`SrcFirst` (`llvm_grpAcyclic_of_srcFirst`). -/
def LlvmGrpAcyclic (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
    (obs : Event → Option O) (pick : Pick) (cfg : SemCfg) (m : Module) (po : POrc)
    (setup : MG (GMem pick) CallTarget) : Prop :=
  LlvmStopGraphs sm race obs pick cfg m po setup fun G => G.GrpAcyclic (SameAcc G)

/-- **A request's accesses have the shape** (`accs_grpReadsFirst`, `accs_updOne`). -/
theorem accs_shape {sm : SplitModel ByteMode ByteLoc Byte O} {race : LlvmRule O}
    {obs : Event → Option O} {β : Type} (q : BReq β) (c : q.Ch) :
    Lab.GrpReadsFirst ((q.accs c).map (llvmBinding sm race obs).alab) ∧
      UpdOne ((q.accs c).map (llvmBinding sm race obs).alab) :=
  ⟨accs_grpReadsFirst q c, accs_updOne q c⟩

/-- **Updates only in the middle part keep `UpdOne`**: the positions of its updates shift alike. -/
theorem UpdOne.append {X Y Z : List (BLab O)} (hX : ∀ l ∈ X, Lab.isUpd l = false)
    (hY : UpdOne Y) (hZ : ∀ l ∈ Z, Lab.isUpd l = false) : UpdOne (X ++ Y ++ Z) := by
  have inY : ∀ {p : Nat} {l : BLab O}, (X ++ Y ++ Z)[p]? = some l → Lab.isUpd l = true →
      X.length ≤ p ∧ Y[p - X.length]? = some l := by
    intro p l h hu
    by_cases h1 : p < X.length
    · rw [List.append_assoc, List.getElem?_append_left h1] at h
      rw [hX l (List.mem_of_getElem? h)] at hu; cases hu
    · refine ⟨Nat.le_of_not_lt h1, ?_⟩
      rw [List.append_assoc, List.getElem?_append_right (Nat.le_of_not_lt h1)] at h
      by_cases h2 : p - X.length < Y.length
      · rwa [List.getElem?_append_left h2] at h
      · rw [List.getElem?_append_right (Nat.le_of_not_lt h2)] at h
        rw [hZ l (List.mem_of_getElem? h)] at hu; cases hu
  intro p₁ p₂ l₁ l₂ m₁ m₂ h₁ h₂ hu₁ hu₂ hm₁ hm₂
  obtain ⟨a1, b1⟩ := inY h₁ hu₁
  obtain ⟨a2, b2⟩ := inY h₂ hu₂
  have := hY _ _ _ _ _ _ b1 b2 hu₁ hu₂ hm₁ hm₂
  omega

/-- **A step's operations have the shape when they are requests that only read, then at most one
request, then requests that only write** (`accs_shape` for the middle one): a copy (`memcpy`,
`memmove`: a read request, then a write request) and a call's arguments with at most one
store-back and no copy before it (`evalCallArgs`, `IR/Sem/Step.lean`: every source's read in the
check pass, then in the write pass the store-back's read and write, `gStoreBack`, then every copy's
write). Two `byval` copies made in turn, each read then written, would log a write before a read
and not have the shape, nor would two store-backs or a copy before a store-back. -/
theorem ops_shape {sm : SplitModel ByteMode ByteLoc Byte O} {race : LlvmRule O}
    {obs : Event → Option O} (rs u ws : List BOp) (hu : u.length ≤ 1)
    (hr : ∀ o ∈ rs, ∀ a ∈ o.accs, ((llvmBinding sm race obs).alab a).leaving = false)
    (hw : ∀ o ∈ ws, ∀ a ∈ o.accs, ((llvmBinding sm race obs).alab a).entering = false) :
    Lab.GrpReadsFirst (((rs ++ u ++ ws).flatMap BOp.accs).map (llvmBinding sm race obs).alab) ∧
      UpdOne (((rs ++ u ++ ws).flatMap BOp.accs).map (llvmBinding sm race obs).alab) := by
  have hR : ∀ l ∈ (rs.flatMap BOp.accs).map (llvmBinding sm race obs).alab,
      l.leaving = false := by
    intro l hl
    simp only [List.mem_map, List.mem_flatMap] at hl
    obtain ⟨a, ⟨o, ho, ha⟩, rfl⟩ := hl
    exact hr o ho a ha
  have hW : ∀ l ∈ (ws.flatMap BOp.accs).map (llvmBinding sm race obs).alab,
      l.entering = false := by
    intro l hl
    simp only [List.mem_map, List.mem_flatMap] at hl
    obtain ⟨a, ⟨o, ho, ha⟩, rfl⟩ := hl
    exact hw o ho a ha
  have hM : Lab.GrpReadsFirst ((u.flatMap BOp.accs).map (llvmBinding sm race obs).alab) ∧
      UpdOne ((u.flatMap BOp.accs).map (llvmBinding sm race obs).alab) := by
    match u, hu with
    | [], _ =>
      exact ⟨⟨[], [], [], by simp, by simp, by simp, .inl (by simp)⟩, updOne_of_length (by simp)⟩
    | [o], _ =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact accs_shape o.req.2.1 o.req.2.2
    | _ :: _ :: _, h => exact absurd h (by simp)
  have nR : ∀ l ∈ (rs.flatMap BOp.accs).map (llvmBinding sm race obs).alab,
      Lab.isUpd l = false := fun l hl => by
    cases h : Lab.isUpd l
    · rfl
    · have := Lab.leaving_of_isUpd h; rw [hR l hl] at this; cases this
  have nW : ∀ l ∈ (ws.flatMap BOp.accs).map (llvmBinding sm race obs).alab,
      Lab.isUpd l = false := fun l hl => by
    cases h : Lab.isUpd l
    · rfl
    · have := Lab.entering_of_isUpd h; rw [hW l hl] at this; cases this
  obtain ⟨⟨A, U, B, hab, hA, hB, hU⟩, hup⟩ := hM
  rw [List.flatMap_append, List.flatMap_append, List.map_append, List.map_append]
  refine ⟨⟨(rs.flatMap BOp.accs).map (llvmBinding sm race obs).alab ++ A, U,
    B ++ (ws.flatMap BOp.accs).map (llvmBinding sm race obs).alab, by rw [hab]; simp,
    fun l hl => ?_, fun l hl => ?_, hU⟩, UpdOne.append nR hup nW⟩
  · rcases List.mem_append.mp hl with h | h
    · exact hR l h
    · exact hA l h
  · rcases List.mem_append.mp hl with h | h
    · exact hB l h
    · exact hW l h

/-! ### The steps' shape on the guessing heap's log

The steps' shape is asked of the events of each step as the pool answers it; what a step of
`tprogG` emits is its own events (labelled by the observation, which neither enter nor leave a
step), the accesses of the operations it appended to the guessing heap's log (`LShared.ext`), and
its spawn's event or a self-join's (`Next.evs`, `Fault.evs`). So the shape follows from a condition
on the operations each run of the thread step appends (`LlvmLogShape`, `filterMap_lab_tagAccs`,
`shape_around`):
operations that may not leave the step, then at most one operation, then operations that may not
enter it (`OpsShape`, `ops_shape`), and a step that spawns appends only operations that may not
leave it. That condition is on the thread step alone, and it is false of some modules: a call's
return that frees its `byval` copies, then reads the liveness bytes of a result that asks
`dereferenceable` bytes, appends a write before a read (`callResult`; excluded through
`callResOk`), whose labels fail the shape (`not_grpReadsFirst_of_pos`); so does a call's write pass
with two store-backs, or a copy before a store-back, since over the guessing heap a store-back reads
the bytes it stores back there, then writes them (`gStoreBack`; excluded through `argsShp`). A
call's `byval` copies alone do not: its check pass reads every source before its write pass writes
any copy (`evalCallArgs`). As
stated it is false of every module (a setup control, `TCtlG.init`, carries any computation); on the
controls the runs reach it holds of the modules `ModOk` admits, by an induction over the
semantics' definitions (`IR/Concurrency/Bind/LogShape.lean`, `llvmLogShapeOn`). -/

/-- **An operation whose accesses may not leave a step**: a read, an update whose function wrote
nothing (a read at the failure mode), a fence. -/
def BOp.noLeave : BOp → Bool
  | .read .. | .fence .. | .upd _ _ _ _ none _ _ => true
  | _ => false

/-- **An operation whose accesses may not enter a step**: a write, a fence. -/
def BOp.noEnter : BOp → Bool
  | .write .. | .fence .. => true
  | _ => false

theorem BOp.leaving_of_noLeave {sm : SplitModel ByteMode ByteLoc Byte O} {race : LlvmRule O}
    {obs : Event → Option O} {o : BOp} (h : o.noLeave = true) :
    ∀ a ∈ o.accs, ((llvmBinding sm race obs).alab a).leaving = false := by
  intro a ha
  cases o with
  | read m g x c =>
    simp only [BOp.accs, BOp.req, BReq.accs, List.mem_map, List.mem_range] at ha
    obtain ⟨j, -, rfl⟩ := ha
    rfl
  | fence m g x =>
    simp only [BOp.accs, BOp.req, BReq.accs, List.mem_singleton] at ha
    subst ha
    rfl
  | upd m mf g x wb c k =>
    cases wb with
    | none =>
      simp only [BOp.accs, BOp.req, BReq.accs, List.mem_map, List.mem_range] at ha
      obtain ⟨j, -, rfl⟩ := ha
      rfl
    | some _ => cases h
  | write => cases h

theorem BOp.entering_of_noEnter {sm : SplitModel ByteMode ByteLoc Byte O}
    {race : LlvmRule O} {obs : Event → Option O} {o : BOp} (h : o.noEnter = true) :
    ∀ a ∈ o.accs, ((llvmBinding sm race obs).alab a).entering = false := by
  intro a ha
  cases o with
  | write m g x bs k =>
    simp only [BOp.accs, BOp.req, BReq.accs, List.mem_map, List.mem_range] at ha
    obtain ⟨j, -, rfl⟩ := ha
    rfl
  | fence m g x =>
    simp only [BOp.accs, BOp.req, BReq.accs, List.mem_singleton] at ha
    subst ha
    rfl
  | read => cases h
  | upd => cases h

/-- **Operations with the shape**: operations that may not leave a step, then at most one
operation, then operations that may not enter it. A copy (`gCopy`: a read, then a write) and a
call's arguments (`evalCallArgs`: every source's `byvalBytes` read, then every copy's `allocCopy`
write) have it, two `byval` arguments included, and so does one store-back (`gStoreBack`: a read,
then a write) before the copies; two `byval` copies made in turn, each read then written, would
not (`not_grpReadsFirst_of_pos`), nor do two store-backs. -/
def OpsShape (ops : List BOp) : Prop :=
  ∃ rs u ws, ops = rs ++ u ++ ws ∧ u.length ≤ 1 ∧ (∀ o ∈ rs, o.noLeave = true) ∧
    ∀ o ∈ ws, o.noEnter = true

/-- **Operations with the shape have labels that read before they write but for one access**
(`ops_shape`). -/
theorem OpsShape.labels {sm : SplitModel ByteMode ByteLoc Byte O} {race : LlvmRule O}
    {obs : Event → Option O} {ops : List BOp} (h : OpsShape ops) :
    Lab.GrpReadsFirst ((ops.flatMap BOp.accs).map (llvmBinding sm race obs).alab) ∧
      UpdOne ((ops.flatMap BOp.accs).map (llvmBinding sm race obs).alab) := by
  obtain ⟨rs, u, ws, rfl, hu, hr, hw⟩ := h
  exact ops_shape rs u ws hu (fun o ho => BOp.leaving_of_noLeave (hr o ho))
    (fun o ho => BOp.entering_of_noEnter (hw o ho))

/-- **Labels with one that may leave before one that may enter, and no update, fail the
shape**: the first is not in the reads, the second not in the writes, and the middle is one label
at most. Two `byval` copies made in turn, each source read then its copy written, would log such
labels (`LLVM2Lean/Tests/IR/Concurrency/Bind/Whole.lean`, `not_grpReadsFirst_byval2`); a call reads every
source before it writes any copy (`evalCallArgs`, `IR/Sem/Step.lean`). A return that frees its
`byval` copies, then reads a `dereferenceable` result's liveness bytes, logs such labels
(`callResOk`), and so does, over the guessing heap, a write pass with two store-backs
or a copy before a store-back (`gStoreBack`, `argsShp`). -/
theorem not_grpReadsFirst_of_pos {ls : List (BLab O)} (hnu : ∀ l ∈ ls, Lab.isUpd l = false)
    {i j : Nat} (hij : i < j) (hi : ls[i]?.map Lab.leaving = some true)
    (hj : ls[j]?.map Lab.entering = some true) : ¬ Lab.GrpReadsFirst ls := by
  rintro ⟨A, U, B, rfl, hA, hB, hU⟩
  have hU1 : U.length ≤ 1 := by
    rcases hU with h | h
    · exact h
    · cases U with
      | nil => simp
      | cons x U =>
        have hx := h x (by simp)
        rw [hnu x (by simp)] at hx
        cases hx
  have hiA : A.length ≤ i := by
    refine Nat.le_of_not_lt fun hlt => ?_
    rw [List.append_assoc, List.getElem?_append_left hlt] at hi
    obtain ⟨l, hl, hle⟩ := Option.map_eq_some_iff.mp hi
    rw [hA l (List.mem_of_getElem? hl)] at hle
    cases hle
  have hjB : j < A.length + U.length := by
    refine Nat.lt_of_not_le fun hle => ?_
    rw [List.getElem?_append_right (by simp only [List.length_append]; omega)] at hj
    obtain ⟨l, hl, hle'⟩ := Option.map_eq_some_iff.mp hj
    rw [hB l (List.mem_of_getElem? hl)] at hle'
    cases hle'
  omega

/-- The operations appended to the guessing heap's log from the shared part `x` to `x'`: those
past `x`'s, whose accesses are the step's memory events (`LShared.ext`). -/
def gNewOps (x x' : GSh) : List BOp := Logged.delta x x'

/-- **The steps' shape on the log**: every run of a thread step of the module over the guessing
heap appends operations with the shape (`OpsShape`), only operations that may not leave the step
when it spawns (its `spawn` event enters and leaves it). Asked of every control it is false of
every module; `IR/Concurrency/Bind/LogShape.lean` restricts it to the controls the runs reach
(`LlvmLogShapeOn`). -/
def LlvmLogShape (pick : Pick) (cfg : SemCfg) (m : Module) : Prop :=
  ∀ i c o s l r s₁, (tstep (H := GMem pick) cfg m i c).run o s = .ret l (r, s₁) →
    OpsShape (gNewOps (shLens.get s) (shLens.get s₁)) ∧
      ∀ c₀ s₀ k, r = .ok (.spawn c₀ s₀ k) →
        ∀ o ∈ gNewOps (shLens.get s) (shLens.get s₁), o.noLeave = true

/-- The labelled entries of a thread's accesses are the accesses' labels. -/
theorem filterMap_lab_tagAccs {sm : SplitModel ByteMode ByteLoc Byte O} {race : LlvmRule O}
    {obs : Event → Option O} (i : Tid) (as : List BAcc) :
    (tagAccs (E := Event) i as).filterMap (llvmBinding sm race obs).lab =
      as.map (llvmBinding sm race obs).alab := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    show List.filterMap _ ((i, PoolEv.mem a) :: tagAccs i as) = _ :: as.map _
    rw [List.filterMap_cons_some (f := (llvmBinding sm race obs).lab) (a := (i, PoolEv.mem a))
      (b := (llvmBinding sm race obs).alab a) rfl, ih]

/-- **Labels that neither enter nor leave a step, then labels with the shape, then nothing or one
label that is no update after labels that may not leave, have the shape.** -/
theorem shape_around {Xs A S : List (BLab O)}
    (hX : ∀ l ∈ Xs, l.leaving = false ∧ l.entering = false ∧ Lab.isUpd l = false)
    (hA : Lab.GrpReadsFirst A ∧ UpdOne A)
    (hS : S = [] ∨ ∃ l, S = [l] ∧ Lab.isUpd l = false ∧ ∀ a ∈ A, a.leaving = false) :
    Lab.GrpReadsFirst (Xs ++ A ++ S) ∧ UpdOne (Xs ++ A ++ S) := by
  have hSu : ∀ l ∈ S, Lab.isUpd l = false := by
    rcases hS with rfl | ⟨l, rfl, hl, -⟩
    · intro _ h; cases h
    · intro l' h; rw [List.mem_singleton] at h; subst h; exact hl
  refine ⟨?_, UpdOne.append (fun l hl => (hX l hl).2.2) hA.2 hSu⟩
  rcases hS with rfl | ⟨l, rfl, -, hAl⟩
  · obtain ⟨A₁, U, B₁, rfl, hA₁, hB₁, hU⟩ := hA.1
    refine ⟨Xs ++ A₁, U, B₁, by simp, fun l hl => ?_, hB₁, hU⟩
    rcases List.mem_append.mp hl with h | h
    · exact (hX l h).1
    · exact hA₁ l h
  · refine ⟨Xs ++ A, [l], [], by simp, fun l' hl => ?_, fun _ h => (by cases h), Or.inl (by simp)⟩
    rcases List.mem_append.mp hl with h | h
    · exact (hX l' h).1
    · exact hAl l' h

section
variable {sm : SplitModel ByteMode ByteLoc Byte O} {race : LlvmRule O}
  {obs : Event → Option O} (pick : Pick) (cfg : SemCfg) (m : Module) {po : POrc}
  {setup : MG (GMem pick) CallTarget}

/-- **Under every truncation-exact model, the graphs of a module's runs are acyclic up to their
writing accesses** when they have `SrcFirst`: their logs and moves are reached
(`stopMoves_greaches`), so writing accesses are runs (`winv_of_greaches`), and `po ∪ rf` has no
cycle (`Binding.porf_acyclic_of_cons`). -/
theorem llvm_grpAcyclic_of_srcFirst (hte : sm.TruncExact)
    (hsrc : LlvmStopGraphs sm race obs pick cfg m po setup SrcFirst) :
    LlvmGrpAcyclic sm race obs pick cfg m po setup := fun ms hms hw =>
  grpAcyclic_of_srcFirst hw.1 (Binding.porf_acyclic_of_cons hte hw.1 hw.2)
    (winv_of_greaches (stopMoves_greaches (sm := sm) (race := race) (obs := obs) pick cfg m hms).1)
    (hsrc ms hms hw)

/-- **Under SC, the graphs of a module's runs are acyclic up to their writing accesses** when they
have `SrcFirstSC` (`grpAcyclic_sc`): reads-from edges from an atomic writing access of an atomic
update's extent need nothing. -/
theorem llvmSC_grpAcyclic
    (hsrc : LlvmStopGraphs llvmSCModel RaceRule.none obs pick cfg m po setup SrcFirstSC) :
    LlvmGrpAcyclic llvmSCModel RaceRule.none obs pick cfg m po setup := fun ms hms hw =>
  grpAcyclic_sc hw.2.1.1 hw.1
    (winv_of_greaches (stopMoves_greaches (sm := llvmSCModel) (race := RaceRule.none) (obs := obs) pick cfg m
      hms).1) (fun _ _ => Iff.rfl) (hsrc ms hms hw)

/-- **Under SC, the graphs of a module's runs are acyclic up to their writing accesses** when
their read-modify-writes do not race with what they read at their later bytes (`UpdRaceFree`,
races measured with RC11's happens-before over a release sequence `rs` that follows `po ∪ rf`;
`grpAcyclic_sc_updRaceFree`): in place of `SrcFirstSC` (`llvmSC_grpAcyclic`). -/
theorem llvmSC_grpAcyclic_updRaceFree {rs : RE ByteMode ByteLoc Byte O} (hrs : rs.Back)
    (hfree : LlvmStopGraphs llvmSCModel RaceRule.none obs pick cfg m po setup
      fun G => UpdRaceFree G ((RC11.hb rs).den G)) :
    LlvmGrpAcyclic llvmSCModel RaceRule.none obs pick cfg m po setup := fun ms hms hw =>
  grpAcyclic_sc_updRaceFree hw.2.1.1 hw.1
    (winv_of_greaches (stopMoves_greaches (sm := llvmSCModel) (race := RaceRule.none) (obs := obs) pick cfg m
      hms).1) (fun _ _ => Iff.rfl) hrs (hfree ms hms hw)

/-- **Under RC11 over `rs`, the graphs of a module's runs are acyclic up to their writing
accesses** when their read-modify-writes do not race with what they read at their later bytes
and the writes the first bytes of those reading an atomic access of their extent read do not race
with that access's first byte (`grpAcyclic_rc11`): in place of `SrcFirst`
(`llvm_grpAcyclic_of_srcFirst`). Race freedom gives both (`grpAcyclic_rc11_raceFree`). -/
theorem llvmRC11_grpAcyclic_raceFree (rs : RE ByteMode ByteLoc Byte O) (hrs : rs.Back)
    (hfree : LlvmStopGraphs (llvmRC11Model rs) RaceRule.none obs pick cfg m po setup
      fun G => UpdRaceFree G ((RC11.hb rs).den G) ∧ JointFirstRaceFree G ((RC11.hb rs).den G)) :
    LlvmGrpAcyclic (llvmRC11Model rs) RaceRule.none obs pick cfg m po setup := fun ms hms hw =>
  grpAcyclic_rc11 hw.2.1.1 hw.1
    (winv_of_greaches (stopMoves_greaches (sm := llvmRC11Model rs) (race := RaceRule.none) (obs := obs) pick
      cfg m hms).1) (fun _ _ => Iff.rfl) hrs (hfree ms hms hw).1 (hfree ms hms hw).2

/-- **Under LangRef's race rule over SC, the graphs of a module's runs are acyclic up to their
writing accesses**, with no hypothesis (`grpAcyclic_llvmSCPoison`): the graph half of the bridge
over whole steps for `llvmSCPoison`. The bridge itself does not apply: the rule's model is not
truncation-exact, since its in-order part is trivial (`SplitModel.raceVal`) and the rule is not
closed under closed prefixes, which no split model with the rule's judgement can fix
(`llvmDefaultRC11Model_truncExact`, `Bind/Poison.lean`, says why). -/
theorem llvmSCPoison_grpAcyclic {rs : RE ByteMode ByteLoc Byte O} (hrs : rs.Back) :
    LlvmGrpAcyclic ((llvmSCModel (O := O)).raceVal rs poisonRead) (llvmRaceRule rs) obs pick cfg m po
      setup := fun _ hms hw =>
  grpAcyclic_llvmSCPoison hw.1
    (winv_of_greaches (stopMoves_greaches (sm := (llvmSCModel (O := O)).raceVal rs poisonRead)
      (race := (llvmRaceRule rs)) (obs := obs) pick cfg m hms).1) (fun _ _ => Iff.rfl) hrs
      ((Graph.raceRuleOk_iff_raceValOk (RaceRule.raceVal_c11 rs _)).mp hw.2.2)

end

end Module

end LLVM2Lean.IR
