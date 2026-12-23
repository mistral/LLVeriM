import LLVM2Lean.IR.Concurrency.Bind.Whole
import FVM.Libraries.Concurrency.Pool.Keyed
import LLVM2Lean.IR.Concurrency.Bind.TicksSem
import LLVM2Lean.IR.Concurrency.Bind.Judge
import FVM.Core.Choice.Partial
import FVM.Libraries.Concurrency.Pool.Run.Ids

/-!
# LLVM's thread program reads its oracles at its own counters

(docs: what LLVM2Lean takes from FVM, "Oracles read at a thread's own counters"; memory model and
atomic orderings, "From whole runs to in-order runs")

`PostUB.Reports.of_relabelOn` (`FVM/Libraries/Concurrency/Pool/Keyed.lean`) turns a report by truncation
into one at a re-labelled oracle, given that the program's per-move oracles assemble
(`Prog.Assembles`). A program whose threads read their oracles at counters of their own assembles
(`Prog.TickLocal.assembles`, `Prog.TickLocalOn.assembles`). This module gives LLVM's thread program over the guessing heap
(`tprogG` at `GMem pick`, `IR/Concurrency/Bind/Guess.lean`) that property, on the controls its runs
reach, and applies the re-labelling to a module's reports.

* **`Prog.TickLocal` is false of `tprogG`** (`tprogG_not_tickLocal`): the main thread's first
  control `TCtlG.init setup` carries any computation, and a setup may read its oracle anywhere
  (`peekSetup` reads position `0` and moves no counter). So the conditions are asked of the controls
  a predicate admits, closed under steps (`Prog.TickLocalOn`,
  `FVM/Libraries/Concurrency/Pool/Replay.lean`): the start's setup reads at its counters, and no
  step starts another setup.
* **Reading at the counters, compositionally** (`TickReadAt`, `TickRead`, `Rets`,
  `FVM/Core/Effects/TickRead.lean`); the tactic `tick_read` and the semantics' lemmas
  (`IR/Concurrency/Bind/TicksSem.lean`); here `gmem_tick_read` and `rets_ctl`.
* **The guessing heap's requests read at the counters** (`gAccess_tickRead`, `gmem_heapTicks`): a
  guessed read draws its choice by `chooseInt` (`issue`); the rest of a request reads no oracle. So
  does the whole memory (`mem_heapTicks`).
* **LLVM's thread step** (`tprogG_tickLocalOn`): over every heap whose requests read at the
  counters (`HeapTicks`), for every module, the frame semantics' three entries (`init`, `fstep`,
  `resume` of `sem cfg m`) and the thread library's three steps (`threadCall`, `answerStep`,
  `syncStep`) read at their counters (`ThreadTicks`, proved by `threadTicks` from the
  semantics-wide induction of `IR/Concurrency/Bind/TicksSem.lean`), so the thread step does on
  every control but a setup that does not (`CtlTicks`), and its controls after a step are such (no
  step starts a setup, `threadCall_rets`, `answerStep_rets`, `syncStep_rets`).
* **The conditions a thread blocks on** (`tprogG_keyRelabelOn`): over a heap whose wake-up view
  is constant (`ConstWake`, the guessing heap's `wakeHeap`), from every control but a sequential
  wait on a predicate that is not constant or a setup outside a given set (`CtlCond S`), a thread
  step blocks only on constant predicates and ends at such controls (`tstep_retsC`): the thread
  library's conditions (`FVM.SyncObjects.Mutex.lockThen`, `Cond.release`, `Guard.claim`, through
  `syncOps`'s wake-up reads) read the heap through `LShared.shHeap` only (`syncOps_wake_const`).
  So `Prog.KeyRelabelOn` of `tprogG` on `CtlCond S` reduces to its draws (`Prog.RedrawOn`:
  `step`, `fail`, `frame`), which a redrawable pick gives (`tprogG_redrawOn`, below).
* **A module's reports** (`tprogG_reports_relabel`, `llvm_reports_relabel`,
  `llvm_reports_relabel_entry`): a report by truncation of a module's runs over the guessing heap
  from its start, whose setup reads at its counters (the entry call's does, `entrySetup_tickRead`)
  and is admitted, is one at a re-labelled oracle under the other model, given the steps' draws
  from the admitted controls (`Prog.RedrawOn`) and the re-ordering hypothesis of
  `PostUB.Reports.of_relabelOn`. For the LLVM bindings over a truncation-exact split model, with no keys,
  the re-ordering is lemma 1 of the bridge (`Binding.hM_of_faultSink_addrOk`), given the moves'
  acyclicity (`Binding.BlockAcyclicLive`): a whole-run report, LLVM's graph judgements intersected
  (`llvmWhole`), is an in-order one at a re-labelled oracle (`llvmRun`).

**`Prog.KeyRelabel` of `tprogG` is false in a module that spawns** (`tprogG_not_keyRelabel`: a
wait's control carries any condition), which `Prog.KeyRelabelOn` on `CtlCond S` avoids: the
start's controls are admitted and no step reaches such a wait. **The draws (`Prog.RedrawOn`) are
proved from another log only, for a redrawable pick (`tprogG_redrawLog`, `Bind/RedrawSem.lean`;
`HeapRedraws`), and with nothing else shared beside the log that is all `step` asks
(`tprogG_redrawOn`)**:
* **the block records** do not fail them: each thread's own knowledge of its blocks is its own
  state (`GThread.ended`, `hid`), not shared, and other threads' ends are read from the log;
* **ids, addresses and groups** do not fail: a block's id, its address at the zero answer and an
  access's group come from the thread's code and its own counters (`blockPos`, `GThread.nblk`,
  `gPlace`, `GThread.bump`, `grpNext`, `grpOf`, `GThread.grp`), which no other thread's step
  changes.
The re-labelling needs a redrawable pick (`Pick.Redraw`) and, in the guessing heap, record
operations that log events naming their block (the liveness bytes and the allocation marker), which
the guessing heap's are: the records are not in the shared part.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races

/-! ## The heaps' requests -/

section
variable {H : Type} [HeapView H] [HeapMem H]

section
variable {w : Who}

/-- **A request run on the memory the heap holds reads no oracle** (`memAccess`, `HeapMem`). -/
@[semwalk]
theorem memAccess_tickRead {β : Type} (r : CReq β) : TickRead (memAccess (H := H) r) := by
  intro s; cases r <;> (unfold memAccess; tick_read)

end

end

section
variable [Who]

/-- **The whole memory's requests read no oracle.** -/
instance mem_heapTicks : HeapTicks Mem where
  access _ r := memAccess_tickRead r
  freeNote _ := TickRead.pure ()
  envNote _ _ _ := TickRead.pure ()
  osReq _ r := osReqPlain_tickRead r

end

section
variable (pick : Pick)

section
variable {w : Who}

/-- **Issuing a request reads the internal oracle once, at its counter** (`chooseInt`). -/
@[semwalk]
theorem issue_tickRead {β : Type} (q : BReq β) : TickRead (issue pick q) := by
  intro s; unfold issue; tick_read

@[semwalk]
theorem grpNext_tickRead : TickRead (grpNext pick) := by
  intro s; unfold grpNext; tick_read

@[semwalk]
theorem issueG_tickRead {β : Type} (mk : Nat → BReq β) : TickRead (issueG pick mk) := by
  intro s; unfold issueG
  refine (grpNext_tickRead pick s).bind fun _ _ _ _ _ => ?_
  exact issue_tickRead pick _ _

end

/-- Close a `TickReadAt` goal over the guessing heap: the record requests and the issues are
registered leaves (`memAccess_tickRead`, `issueG_tickRead`), so this is `tick_read`. -/
macro "gmem_tick_read" : tactic => `(tactic| tick_read)

section
variable {w : Who}

/-- **A function of the thread part reads no oracle** (`liftG`). -/
@[semwalk]
theorem liftG_tickRead {β : Type} (f : GThread pick → Except Outcome (β × GThread pick)) :
    TickRead (liftG pick f) := by
  intro s; unfold liftG; gmem_tick_read

@[semwalk]
theorem gRd_tickRead : TickRead (gRd pick) := by
  intro s; unfold gRd; gmem_tick_read

/-- **The heap's own code reads no oracle** (`kAccess`). -/
@[semwalk]
theorem kAccess_tickRead {β : Type} (r : CReq β) : TickRead (kAccess pick r) := by
  intro s; unfold kAccess; exact liftG_tickRead pick _ s

/-- **The record check reads no oracle**: it runs the request on the thread part (`gOwn`). -/
@[semwalk]
theorem recCheck_tickRead {β : Type} (r : CReq β) : TickRead (recCheck pick r) := by
  intro s; unfold recCheck; gmem_tick_read

@[semwalk]
theorem gLiveCheck_tickRead (x : AccLoc) (w z : Bool) : TickRead (gLiveCheck pick x w z) := by
  intro s; unfold gLiveCheck; gmem_tick_read

@[semwalk]
theorem gLiveOf_tickRead (b : BlockId) : TickRead (gLiveOf pick b) := by
  intro s; unfold gLiveOf; gmem_tick_read

@[semwalk]
theorem guessRead_tickRead {β : Type} (r : CReq β) (md : AccMode) (x : AccLoc) :
    TickRead (guessRead pick r md x) := by
  intro s; unfold guessRead; gmem_tick_read

@[semwalk]
theorem gRmw_tickRead (t : Ty) (p : PPtr) (a : Nat) (f : Mem.RmwUpd) (upd fail : Atomic)
    (x : AccLoc) : TickRead (gRmw pick t p a f upd fail x) := by
  intro s; unfold gRmw; gmem_tick_read

@[semwalk]
theorem gCopy_tickRead (r : CReq Unit) (xs xd : AccLoc) : TickRead (gCopy pick r xs xd) := by
  intro s; unfold gCopy
  refine (recCheck_tickRead pick r s).bind fun _ _ _ s₀ _ => ?_
  refine (gLiveCheck_tickRead pick _ _ _ s₀).bind fun _ _ _ s₀ _ => ?_
  refine (gLiveCheck_tickRead pick _ _ _ s₀).bind fun _ _ _ s₀ _ => ?_
  dsimp only
  split
  · exact (ub_tickRead _ _).bind fun _ _ _ _ h => nomatch h
  split
  · exact (unsupported_tickRead _ _).bind fun _ _ _ _ h => nomatch h
  split
  · exact (unsupported_tickRead _ _).bind fun _ _ _ _ h => nomatch h
  refine (TickReadAt.get_bind (TickReadAt.pure _ _)).bind fun _ _ _ s₁ _ => ?_
  refine (issueG_tickRead pick _ s₁).bind fun _ _ _ s₂ _ => ?_
  refine (TickReadAt.modify fun _ => Nat.le_refl _).bind fun _ _ _ s₃ _ => ?_
  refine (TickReadAt.tryCatch (kAccess_tickRead pick r s₃) fun _ _ _ s₄ _ => ?_).bind
    fun _ _ _ s₄ _ => ?_
  · exact (TickReadAt.modify fun _ => Nat.le_refl _).bind fun _ _ _ _ _ => TickReadAt.throw _ _
  · refine (TickReadAt.get_bind (TickReadAt.pure _ _)).bind fun _ _ _ s₅ _ => ?_
    refine (TickReadAt.modify fun _ => Nat.le_refl _).bind fun _ _ _ s₆ _ => ?_
    exact issueG_tickRead pick _ s₆

@[semwalk]
theorem gWrite_tickRead {β : Type} (r : CReq β) : TickRead (gWrite pick r) := by
  intro s; unfold gWrite; gmem_tick_read

@[semwalk]
theorem gWriteChk_tickRead {β : Type} (r : CReq β) (x : AccLoc) :
    TickRead (gWriteChk pick r x) := by
  intro s; unfold gWriteChk; gmem_tick_read

@[semwalk]
theorem gStoreBack_tickRead (r : CReq Unit) (x : AccLoc) : TickRead (gStoreBack pick r x) := by
  intro s; unfold gStoreBack; gmem_tick_read

@[semwalk]
theorem gLifetimeEnd_tickRead (r : CReq Unit) (p : PPtr) : TickRead (gLifetimeEnd pick r p) := by
  intro s; unfold gLifetimeEnd; gmem_tick_read

@[semwalk]
theorem gMark_tickRead (p : Ptr) : TickRead (gMark pick p) := by
  intro s; unfold gMark; gmem_tick_read

@[semwalk]
theorem gHeapMark_tickRead (p : Ptr) : TickRead (gHeapMark pick p) := by
  intro s; unfold gHeapMark; gmem_tick_read

@[semwalk]
theorem gHeapAlloc_tickRead (r : CReq Ptr) : TickRead (gHeapAlloc pick r) := by
  intro s; unfold gHeapAlloc; gmem_tick_read

@[semwalk]
theorem gHeapAllocW_tickRead (r : CReq Ptr) : TickRead (gHeapAllocW pick r) := by
  intro s; unfold gHeapAllocW; gmem_tick_read

@[semwalk]
theorem gAlloc_tickRead (r : CReq Ptr) : TickRead (gAlloc pick r) := by
  intro s; unfold gAlloc; gmem_tick_read

@[semwalk]
theorem gAllocKept_tickRead (r : CReq Ptr) : TickRead (gAllocKept pick r) := by
  intro s; unfold gAllocKept gKeptMark; gmem_tick_read

@[semwalk]
theorem gAllocW_tickRead (r : CReq Ptr) : TickRead (gAllocW pick r) := by
  intro s; unfold gAllocW; gmem_tick_read

@[semwalk]
theorem gFree_tickRead (r : CReq Unit) (p : PPtr) : TickRead (gFree pick r p) := by
  intro s; unfold gFree; gmem_tick_read

@[semwalk]
theorem gEnds_tickRead {β : Type} (r : CReq β) (v : Byte) (ended : Mem → Mem → List BlockId) :
    TickRead (gEnds pick r v ended) := by
  intro s; unfold gEnds; gmem_tick_read

@[semwalk]
theorem gDead_tickRead {β : Type} (r : CReq β) (ended : Mem → Mem → List BlockId) :
    TickRead (gDead pick r ended) := by
  intro s; unfold gDead; gmem_tick_read

@[semwalk]
theorem gHide_tickRead (r : CReq Unit) (h : Bool) (bs : Mem → List BlockId) :
    TickRead (gHide pick r h bs) := by
  intro s; unfold gHide; gmem_tick_read

@[semwalk]
theorem gTopAct_tickRead : TickRead (gTopAct pick) := by
  intro s; unfold gTopAct; gmem_tick_read

@[semwalk]
theorem gPush_tickRead (r : CReq Unit) : TickRead (gPush pick r) := by
  intro s; unfold gPush; gmem_tick_read

@[semwalk]
theorem gPop_tickRead (r : CReq Unit) : TickRead (gPop pick r) := by
  intro s; unfold gPop; gmem_tick_read

@[semwalk]
theorem gLifetime_tickRead (r : CReq Unit) (start : Bool) (p : PPtr) :
    TickRead (gLifetime pick r start p) := by
  intro s; unfold gLifetime; gmem_tick_read

@[semwalk]
theorem gEnter_tickRead (r : CReq Nat) (nf : Bool) : TickRead (gEnter pick r nf) := by
  intro s; unfold gEnter; gmem_tick_read

@[semwalk]
theorem gExit_tickRead : TickRead (gExit pick) := by
  intro s; unfold gExit; gmem_tick_read

@[semwalk]
theorem gOrdered_tickRead {β : Type} (r : CReq β) {k : MG (GMem pick) β} (hk : TickRead k) :
    TickRead (gOrdered pick r k) := by
  intro s; unfold gOrdered
  refine (hk s).bind fun _ _ _ _ _ => ?_
  refine TickReadAt.bind ?_ fun _ _ _ _ _ => TickReadAt.pure _ _
  unfold LogHeap.ordered
  refine TickReadAt.get_bind ?_
  split
  · exact TickReadAt.throw _ _
  · exact TickReadAt.pure _ _

-- The per-constructor case split over `CReq` in `gAccess` exceeds the default budget (200000).
set_option maxHeartbeats 1000000 in
/-- **The guessing heap's requests read the internal oracle only at the counters**: a guessed read
draws its choice by `chooseInt` (`issue`), the rest reads no oracle. -/
@[semwalk]
theorem gAccess_tickRead {β : Type} (r : CReq β) : TickRead (gAccess pick r) := by
  intro s
  cases r with
  | load sp t p a ur ao =>
    cases p <;> first | exact guessRead_tickRead pick _ _ _ s | exact kAccess_tickRead pick _ s
  | rmw t p a f upd fail =>
    cases p <;> first | exact gRmw_tickRead pick _ _ _ _ _ _ _ s | exact kAccess_tickRead pick _ s
  | fence a => exact issueG_tickRead pick _ s
  | copy mv d src n =>
    cases d <;> cases src <;>
      first | exact gCopy_tickRead pick _ _ _ s | exact kAccess_tickRead pick _ s
  | byvalBytes p n a ur =>
    cases p <;> first | exact guessRead_tickRead pick _ _ _ s | exact kAccess_tickRead pick _ s
  | lifetime start p => exact gLifetime_tickRead pick _ _ _ s
  | readCStr => exact TickReadAt.throw _ _
  | realloc => exact TickReadAt.throw _ _
  | finalize => exact TickReadAt.throw _ _
  | poisonArg => exact TickReadAt.throw _ _
  | poisonParam => exact TickReadAt.throw _ _
  | fixedOf b =>
    first
    | exact kAccess_tickRead pick _ s
    | (simp only [gAccess]; exact kAccess_tickRead pick _ s)
  | liveOf b => exact gLiveOf_tickRead pick _ s
  | store sp t p v a ao =>
    cases p with
    | val q => exact gWriteChk_tickRead pick (.store sp t (.val q) v a ao) (.of q t) s
    | noprov x r sl st => exact gWrite_tickRead pick (.store sp t (.noprov x r sl st) v a ao) s
    | poison => exact gWrite_tickRead pick (.store sp t .poison v a ao) s
  | memset d v n =>
    cases d with
    | val q => exact gWriteChk_tickRead pick (.memset (.val q) v n) (CReq.locAt q n) s
    | noprov x r sl st => exact gWrite_tickRead pick (.memset (.noprov x r sl st) v n) s
    | poison => exact gWrite_tickRead pick (.memset .poison v n) s
  | storeBack p n ur =>
    cases p with
    | val q => exact gStoreBack_tickRead pick (.storeBack (.val q) n ur) (CReq.locAt q n) s
    | noprov x r sl st => exact gWrite_tickRead pick (.storeBack (.noprov x r sl st) n ur) s
    | poison => exact gWrite_tickRead pick (.storeBack .poison n ur) s
  | alloca x0 x1 x2 x3 => exact gAlloc_tickRead pick _ s
  | malloc x0 x1 x2 x3 x4 => exact gHeapAlloc_tickRead pick _ s
  | calloc x0 x1 x2 x3 => exact gHeapAllocW_tickRead pick _ s
  | allocGlobal x0 x1 x2 x3 x4 x5 x6 x7 =>
    cases x7
    · exact gAlloc_tickRead pick _ s
    · exact gAllocKept_tickRead pick _ s
  | allocFunc x0 x1 x2 => exact gAlloc_tickRead pick _ s
  | allocCopy x0 x1 x2 x3 => exact gAllocW_tickRead pick _ s
  | free x0 x1 => exact gFree_tickRead pick _ _ s
  | freeCopy x0 => exact gDead_tickRead pick _ _ s
  | pushFrame x0 x1 => exact gPush_tickRead pick _ s
  | popFrame => exact gPop_tickRead pick _ s
  | freeStack x0 => exact gEnds_tickRead pick _ _ _ s
  | stacksave x0 => exact gAlloc_tickRead pick _ s
  | stackrestore x0 => exact gDead_tickRead pick _ _ s
  | setHidden x0 x1 => exact gHide_tickRead pick _ _ _ s
  | setFrameHidden x0 => exact gHide_tickRead pick _ _ _ s
  | setNoModRef x0 x1 => exact kAccess_tickRead pick _ s
  | setRegion x0 x1 => exact kAccess_tickRead pick _ s
  | actMark nf => exact gEnter_tickRead pick _ _ s
  | actExit => exact gExit_tickRead pick s
  | since x0 x1 => exact kAccess_tickRead pick _ s
  | liveHeap => exact kAccess_tickRead pick _ s
  | expose x0 => exact kAccess_tickRead pick _ s
  | _ =>
    first
    | exact gWrite_tickRead pick _ s
    | (simp only [gAccess]; exact kAccess_tickRead pick _ s)

end

section
variable [Who]

omit [Who] in
@[semwalk]
theorem gGrp_tickRead : TickRead (gGrp pick) := by
  intro s; unfold gGrp; gmem_tick_read

@[semwalk]
theorem gRootMarks_tickRead (ms : List (Nat × Nat × Nat × Keep)) :
    TickRead (gRootMarks pick ms) := by
  intro s; unfold gRootMarks; gmem_tick_read

/-- **A request's root marks read at the counters** (`gRoots`) when the request does. -/
theorem gRoots_tickRead {β : Type} (r : CReq β) {k : MG (GMem pick) β} (hk : TickRead k) :
    TickRead (gRoots pick r k) := by
  intro s; unfold gRoots
  refine (gGrp_tickRead pick s).bind fun _ _ _ _ _ => ?_
  refine (hk _).bind fun _ _ _ _ _ => ?_
  refine (gGrp_tickRead pick _).bind fun _ _ _ _ _ => ?_
  exact (gRootMarks_tickRead pick _ _).bind fun _ _ _ _ _ => TickReadAt.pure _ _

/-- **The guessing heap reads at the counters.** -/
instance gmem_heapTicks : HeapTicks (GMem pick) where
  access _ r := gOrdered_tickRead pick r (gRoots_tickRead pick r (gAccess_tickRead pick r))
  freeNote _ := TickRead.pure ()
  envNote _ _ _ := TickRead.pure ()
  osReq _ r := osReqPlain_tickRead r

end

end

/-! ## LLVM's thread step -/

section
variable {H : Type} [LShared H] {cfg : SemCfg} {m : Module}

section
variable [Who]

/-- **The controls whose step reads at the counters**: every control but a setup that does not
(`TCtlG.init`, which carries any computation), and a wait whose resumed control is not such. -/
def CtlTicks : TCtlG H → Prop
  | .init setup => TickRead setup
  | .wait _ k => CtlTicks k
  | _ => True

/-- **The semantics' obligation over heap `H`**: the frame semantics' three entries and the thread
library's three steps read their oracles only at the counters. It holds over every heap whose
requests read at the counters (`threadTicks`). -/
structure ThreadTicks (cfg : SemCfg) (m : Module) (H : Type) [LShared H] : Prop where
  /-- the frame semantics' setting up of a callee's frame -/
  init : ∀ c, TickRead ((sem (H := H) cfg m).init c)
  /-- its step of a frame -/
  fstep : ∀ fr, TickRead ((sem (H := H) cfg m).fstep fr)
  /-- its resumption of a suspended frame -/
  resume : ∀ fr r, TickRead ((sem (H := H) cfg m).resume fr r)
  /-- a thread-library call (`pthread_create` reads its failure choice by `chooseInt`) -/
  call : ∀ t f dc e st, TickRead (threadCall (H := H) m t f dc e st)
  /-- the end of a call the pool answered -/
  answer : ∀ a e st, TickRead (answerStep (H := H) m a e st)
  /-- a blocking primitive's next step (a condition wait reads its spurious wake-up) -/
  sync : ∀ i e st s, TickRead (syncStep (H := H) m i e st s)
  /-- a spawned thread's `errno` block allocated, at its first step (`initStep`) -/
  newErrno : TickRead (errnoNew (H := H))
  /-- that block set up -/
  initErrno : ∀ p, TickRead (errnoInit (H := H) p)
  /-- that block released, at the thread's end (`threadEnd`) -/
  endErrno : TickRead (errnoEnd (H := H))

end

section
variable {w : Who}

/-- **The semantics reads at the counters**, for every module and configuration, over every heap
whose requests read at the counters: the six obligations, from the semantics-wide induction
(`IR/Concurrency/Bind/TicksSem.lean`). -/
theorem threadTicks [HeapTicks H] : ThreadTicks cfg m H where
  init c := init_tickRead cfg m c
  fstep
    | .fn fr => fnStep_tickRead cfg m fr
    | .env e => envStep_tickRead cfg m e
  resume
    | .fn fr, r => fnResume_tickRead m fr r
    | .env e, r => EnvFrame.resume_tickRead e r
  call t f dc e st := threadCall_tickRead m t f dc e st
  answer a e st := answerStep_tickRead m a e st
  sync i e st s := syncStep_tickRead m i e st s
  newErrno := errnoNew_tickRead
  initErrno p := errnoInit_tickRead p
  endErrno := errnoEnd_tickRead

@[semwalk]
theorem mstep_tickRead (hT : ThreadTicks cfg m H) (s : MState CallTarget CallFrame Ret) :
    TickRead (mstep (sem (H := H) cfg m) s) := by
  match s with
  | .call c st => exact (hT.init c).map
  | .exec fr st => exact (hT.fstep fr).map
  | .ret r [] => exact TickRead.pure _
  | .ret r (susp :: st) => exact (hT.resume susp r).map

@[semwalk]
theorem threadActNext_tickRead (i n₀ n₁ : Nat) : TickRead (threadActNext (H := H) i n₀ n₁) := by
  intro s; unfold threadActNext; split
  · exact TickReadAt.pure _ _
  · split
    · exact TickReadAt.pure _ _
    · exact TickReadAt.throw _ _

theorem threadActNext_state {i n₀ n₁ : Nat} {o : Orc} {s s₁ : StG H} {l : List Event} {n : Nat}
    (h : (threadActNext (H := H) i n₀ n₁).run o s = .ret l (.ok n, s₁)) : s₁ = s := by
  unfold threadActNext at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · cases h

/-- **A thread's machine step reads at the counters**: the machine's, and the activation ids
moved without a counter. -/
@[semwalk]
theorem machStep_tickRead (hT : ThreadTicks cfg m H) (t : Tid)
    (s : MState CallTarget CallFrame Ret) : TickRead (machStep (H := H) cfg m t s) := by
  intro s₀
  unfold machStep
  refine TickReadAt.get_bind ?_
  refine (mstep_tickRead hT s s₀).bind fun o l x s₁ _ => ?_
  refine TickReadAt.get_bind ?_
  have hk : TickReadAt (threadActNext (H := H) t.enc s₀.nextAct s₁.nextAct >>= fun n =>
      (set { s₁ with nextAct := n,
                     deferWhy := tailDeclNote m (LHeap.wholeMem H).isNone t s₁.spawned s₁.stack x s₁.deferWhy } :
        MG H PUnit) >>= fun _ => pure x) s₁ := by
    refine (threadActNext_tickRead _ _ _ s₁).bind fun o l n s₂ h => ?_
    rw [threadActNext_state h]
    exact (TickReadAt.set fun _ => Nat.le_refl _).bind fun _ _ _ _ _ => TickReadAt.pure _ _
  split
  · split
    · simpa using hk
    · exact (TickReadAt.throw _ _).bind fun _ _ _ _ h => by cases h
  · simpa using hk

@[semwalk]
theorem mainStatus_tickRead (v : Val) : TickRead (mainStatus (H := H) v) := by
  intro s; unfold mainStatus; split
  · exact TickReadAt.pure _ _
  · exact TickReadAt.throw _ _
  · exact TickReadAt.throw _ _

@[semwalk]
theorem threadEnd_tickRead (hT : ThreadTicks cfg m H) (t : Tid) (r : Ret) :
    TickRead (threadEnd (H := H) t r) := by
  intro s; unfold threadEnd
  cases r with
  | unwind _ => exact TickReadAt.throw _ _
  | ret v =>
    dsimp only
    split
    · exact (mainStatus_tickRead v s).bind fun _ _ _ _ _ => TickReadAt.throw _ _
    · exact (hT.endErrno s).bind fun _ _ _ _ _ => TickReadAt.pure _ _

@[semwalk]
theorem initStep_tickRead (hT : ThreadTicks cfg m H) {setup : MG H CallTarget} (h : TickRead setup) :
    TickRead (initStep setup) := by
  intro s; unfold initStep; split
  · exact (h s).bind fun _ _ _ _ _ => TickReadAt.pure _ _
  · exact (hT.newErrno s).bind fun _ _ _ _ _ => (h _).bind fun _ _ _ _ _ =>
      (hT.initErrno _ _).bind fun _ _ _ _ _ => TickReadAt.pure _ _

@[semwalk]
theorem oneThreadNext_tickRead (nx : Next (StG H) (LShared.Sh H) (TCtlG H) Ret) :
    TickRead (oneThreadNext nx) := by
  intro s; unfold oneThreadNext; split
  · exact TickReadAt.pure _ _
  · exact TickReadAt.pure _ _
  · exact TickReadAt.pure _ _
  · exact TickReadAt.throw _ _
  · exact TickReadAt.throw _ _
  · exact TickReadAt.throw _ _
  · exact TickReadAt.throw _ _

@[semwalk]
theorem tstepT_tickRead (hT : ThreadTicks cfg m H) (t : Tid) {c : TCtlG H} (hc : CtlTicks c) :
    TickRead (tstepT (H := H) cfg m t c) := by
  intro s
  unfold tstepT
  refine (TickReadAt.modify fun _ => Nat.le_refl _).bind fun o l _ s₁ _ => ?_
  cases c with
  | init setup => exact (initStep_tickRead hT hc s₁).map
  | mach ms =>
    dsimp only
    split
    · exact hT.call _ _ _ _ _ s₁
    · refine (machStep_tickRead hT t ms s₁).bind fun _ _ x _ _ => ?_
      cases x with
      | inl s' => exact TickReadAt.pure _ _
      | inr r => exact threadEnd_tickRead hT t r _
  | answer a e st => exact hT.answer _ _ _ s₁
  | sync ss e st => exact hT.sync _ _ _ _ s₁
  | wait p k => exact TickReadAt.pure _ _

@[semwalk]
theorem sstep_tickRead (hT : ThreadTicks cfg m H) {c : TCtlG H} (hc : CtlTicks c) :
    TickRead (sstep (H := H) cfg m c) := by
  intro s
  cases c with
  | init setup => exact (initStep_tickRead hT hc s).map
  | mach ms =>
    simp only [sstep]
    split
    · exact (hT.call _ _ _ _ _ s).bind fun _ _ nx _ _ => oneThreadNext_tickRead nx _
    · exact (mstep_tickRead hT ms s).map
  | answer a e st =>
    exact (hT.answer _ _ _ s).bind fun _ _ nx _ _ => oneThreadNext_tickRead nx _
  | sync ss e st =>
    exact (hT.sync _ _ _ _ s).bind fun _ _ nx _ _ => oneThreadNext_tickRead nx _
  | wait p k => exact TickReadAt.get_bind (TickReadAt.pure _ _)

/-- **The thread step reads at the counters** from every control `CtlTicks` admits, when the
semantics reads at them in every thread (`Who`): the step runs as its thread. -/
@[semwalk]
theorem tstep_tickRead (hT : ∀ _ : Who, ThreadTicks cfg m H) (t : Tid) {c : TCtlG H}
    (hc : CtlTicks c) : TickRead (tstep (H := H) cfg m t c) := by
  unfold tstep
  split
  · exact TickRead.bind (tstepT_tickRead (hT _) t hc) fun n => raiseDeferred_tickRead n
  · exact (sstep_tickRead (hT _) hc).map

end

/-! ### No step starts a setup -/

/-- Close a `Rets (Next.CtlOk CtlTicks)` goal made of binds, branches, throws and returns of
controls other than a setup. -/
syntax "rets_ctl" : tactic
macro_rules
  | `(tactic| rets_ctl) => `(tactic| repeat (first
      | exact Rets.throw _
      | exact Rets.pure trivial
      | exact Rets.pure ⟨trivial, fun _ => trivial⟩
      | exact Rets.pure ⟨TickRead.pure _, fun _ => trivial⟩
      | exact Rets.pure fun _ => trivial
      | (refine Rets.bind fun _ => ?_)
      | split
      | (dsimp only)))

section
variable {w : Who}

theorem syncRet_rets (m : Module) (e : EnvFrame) (st : List CallFrame) (v : Val) :
    Rets (Next.CtlOk CtlTicks) (syncRet (H := H) m e st v) := by
  unfold syncRet; rets_ctl

/-- **A blocking primitive's step starts no setup.** -/
theorem syncStep_rets (m : Module) (t : Tid) (e : EnvFrame) (st : List CallFrame)
    (s : SyncStep) : Rets (Next.CtlOk CtlTicks) (syncStep (H := H) m t e st s) :=
  FVM.SyncObjects.SyncStep.run_rets (fun _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (fun _ => syncRet_rets _ _ _ _) s

theorem syncCall_rets (m : Module) (t : Tid) (f : ThreadFn) (args : List Val) (e : EnvFrame)
    (st : List CallFrame) : Rets (Next.CtlOk CtlTicks) (syncCall (H := H) m t f args e st) := by
  unfold syncCall; rets_tail
  all_goals first
    | sync_rets (first
        | exact syncRet_rets _ _ _ _
        | exact Rets.pure trivial
        | trivial)
    | exact syncRet_rets _ _ _ _

/-- **A thread-library call starts no setup**: a spawned child starts at the machine, the parent
resumes at an answer. -/
theorem threadCall_rets (m : Module) (t : Tid) (f : ThreadFn) (dc : Decl) (e : EnvFrame)
    (st : List CallFrame) : Rets (Next.CtlOk CtlTicks) (threadCall (H := H) m t f dc e st) := by
  unfold threadCall
  refine Rets.bind fun _ => ?_
  split
  all_goals first
    | exact syncCall_rets _ _ _ _ _ _
    | rets_ctl

/-- **The end of an answered call starts no setup.** -/
theorem answerStep_rets (m : Module) (a : ThreadAnswer) (e : EnvFrame) (st : List CallFrame) :
    Rets (Next.CtlOk CtlTicks) (answerStep (H := H) m a e st) := by
  unfold answerStep; rets_ctl

theorem initStep_rets (setup : MG H CallTarget) : Rets CtlTicks (initStep setup) := by
  unfold initStep; split
  · exact Rets.bind fun _ => Rets.pure trivial
  · exact Rets.bind fun _ => Rets.bind fun _ => Rets.bind fun _ => Rets.pure trivial

theorem threadEnd_rets (t : Tid) (r : Ret) :
    Rets (Next.CtlOk CtlTicks) (threadEnd (H := H) t r) := by
  unfold threadEnd
  cases r with
  | unwind _ => exact Rets.throw _
  | ret v =>
    dsimp only
    split
    · exact Rets.bind fun _ => Rets.throw _
    · exact Rets.bind fun _ => Rets.pure trivial

end

section
variable [Who]

/-- A sequential step's end whose control `CtlTicks` admits. -/
def SumCtl : TCtlG H ⊕ Ret → Prop
  | .inl c => CtlTicks c
  | .inr _ => True

end

section
variable {w : Who}

theorem oneThreadNext_rets {nx : Next (StG H) (LShared.Sh H) (TCtlG H) Ret}
    (h : nx.CtlOk CtlTicks) : Rets SumCtl (oneThreadNext nx) := by
  cases nx with
  | cont c => exact Rets.pure h
  | done r => exact Rets.pure trivial
  | spawn => exact Rets.throw _
  | block w =>
    cases w with
    | join => exact Rets.throw _
    | cond p k => exact Rets.pure h
    | bar => exact Rets.throw _
    | detach => exact Rets.throw _

theorem tstepT_rets (t : Tid) {c : TCtlG H} (hc : CtlTicks c) :
    Rets (Next.CtlOk CtlTicks) (tstepT (H := H) cfg m t c) := by
  unfold tstepT
  refine Rets.bind fun _ => ?_
  cases c with
  | init setup =>
    dsimp only
    rw [map_eq_pure_bind]; exact Rets.bind_of (initStep_rets setup) fun _ h => Rets.pure h
  | mach ms =>
    dsimp only
    split
    · exact threadCall_rets _ _ _ _ _ _
    · refine Rets.bind fun x => ?_
      cases x with
      | inl => exact Rets.pure trivial
      | inr r => exact threadEnd_rets t r
  | answer a e st => exact answerStep_rets _ _ _ _
  | sync ss e st => exact syncStep_rets _ _ _ _ _
  | wait p k => exact Rets.pure hc

theorem sstep_rets {c : TCtlG H} (hc : CtlTicks c) : Rets SumCtl (sstep (H := H) cfg m c) := by
  cases c with
  | init setup =>
    simp only [sstep]
    rw [map_eq_pure_bind]; exact Rets.bind_of (initStep_rets setup) fun _ h => Rets.pure h
  | mach ms =>
    simp only [sstep]
    split
    · exact Rets.bind_of (threadCall_rets _ _ _ _ _ _) fun _ h => oneThreadNext_rets h
    · exact Rets.map fun x => by cases x <;> trivial
  | answer a e st =>
    exact Rets.bind_of (answerStep_rets _ _ _ _) fun _ h => oneThreadNext_rets h
  | sync ss e st =>
    exact Rets.bind_of (syncStep_rets _ _ _ _ _) fun _ h => oneThreadNext_rets h
  | wait p k =>
    simp only [sstep]
    exact Rets.bind fun _ => Rets.pure (by split <;> exact hc)

/-- **No thread step starts a setup**: from a control `CtlTicks` admits, a step ends at such
controls. -/
theorem tstep_rets (t : Tid) {c : TCtlG H} (hc : CtlTicks c) :
    Rets (Next.CtlOk CtlTicks) (tstep (H := H) cfg m t c) := by
  unfold tstep
  split
  · exact Rets.bind_of (tstepT_rets t hc) fun _ h => raiseDeferred_rets h
  · rw [map_eq_pure_bind]
    exact Rets.bind_of (sstep_rets hc) fun x hx =>
      Rets.pure (by cases x <;> first | exact hx | trivial)

/-- **LLVM's thread program reads its oracles at its own counters on the controls its runs
reach**, over every heap whose requests read at the counters (`HeapTicks`), for every module: the
counters of the state (`StG.ticks`), the controls but a setup that does not read at them
(`CtlTicks`). -/
theorem tprogG_tickLocalOn [HeapTicks H] :
    (tprogG (H := H) cfg m).TickLocalOn HasTicks.ticks CtlTicks where
  set _ _ := rfl
  mono i _ o s l r s₁ hc h := ((tstep_tickRead (fun _ => threadTicks) i hc s) o l r s₁ h).1
  window i _ o o' s l r s₁ hc h ho := ((tstep_tickRead (fun _ => threadTicks) i hc s) o l r s₁ h).2 o' ho
  close i _ o s l nx s₁ hc h := tstep_rets i hc o s l nx s₁ h

end

end

/-! ## Why on the controls the runs reach -/

section
variable [Who]

/-- **A setup that reads its internal oracle at position `0` and moves no counter**: the call of
function `0`, or `trap`. -/
def peekSetup (H : Type) [LShared H] : MG H CallTarget := do
  if (← read).int 0 = 0 then pure ⟨.fn 0, [], [], {}⟩ else throw .trap

end

section
variable {w : Who}

/-- **`Prog.TickLocal` is false of LLVM's thread program**, for every module and choice function:
the main thread's first control carries any computation (`peekSetup`), whose step from counters
at `0` reads a position no counter covers. -/
theorem tprogG_not_tickLocal (pick : Pick) (cfg : SemCfg) (m : Module) :
    ¬ (tprogG (H := GMem pick) cfg m).TickLocal HasTicks.ticks := by
  intro hT
  let s : StG (GMem pick) := { mem := GMem.empty pick }
  let o' : Orc := ⟨fun _ => 1, fun _ => 0⟩
  cases hsp : m.spawns
  · have hr : ((tprogG (H := GMem pick) cfg m).step .root (.init (peekSetup _))).run Orc.zero s =
        .ret [] (.ok (.cont (.mach (.call ⟨.fn 0, [], [], {}⟩ rootStack))), s) := by
      show (tstep cfg m .root (.init (peekSetup _))).run Orc.zero s = _
      simp only [tstep, hsp]; rfl
    have hr' : ((tprogG (H := GMem pick) cfg m).step .root (.init (peekSetup _))).run o' s =
        .ret [] (.error .trap, s) := by
      show (tstep cfg m .root (.init (peekSetup _))).run o' s = _
      simp only [tstep, hsp]; rfl
    have := hT.window _ _ _ o' _ _ _ _ hr fun kd n _ h => by
      cases kd <;> exact absurd h (Nat.not_lt_zero n)
    rw [hr'] at this
    simp at this
  · have hr : ((tprogG (H := GMem pick) cfg m).step .root (.init (peekSetup _))).run Orc.zero s =
        .ret [] (.ok (.cont (.mach (.call ⟨.fn 0, [], [], {}⟩ rootStack))),
          StG.enterThread Tid.root.enc s) := by
      show (tstep cfg m .root (.init (peekSetup _))).run Orc.zero s = _
      simp only [tstep, hsp]; rfl
    have hr' : ((tprogG (H := GMem pick) cfg m).step .root (.init (peekSetup _))).run o' s =
        .ret [] (.error .trap, StG.enterThread Tid.root.enc s) := by
      show (tstep cfg m .root (.init (peekSetup _))).run o' s = _
      simp only [tstep, hsp]; rfl
    have := hT.window _ _ _ o' _ _ _ _ hr fun kd n _ h => by
      cases kd <;> exact absurd h (Nat.not_lt_zero n)
    rw [hr'] at this
    simp at this

/-- **`Prog.KeyRelabel` is false of LLVM's thread program in a module that spawns**, over every heap
whose shared part takes two values, whatever the keys: a wait's control `TCtlG.wait p k` carries
any condition, which its step blocks on (`tstepT`), while `KeyRelabel.cond` asks every condition a
step blocks on to be constant. The conditions the steps themselves create (the library's,
`FVM.SyncObjects.Mutex.lockThen`, `Cond.release`, `Guard.claim`) read the heap only through
`LShared.shHeap`, constant over the
guessing heap, so the condition is asked of the controls a predicate admits (`CtlCond`,
`tprogG_keyRelabelOn`), as `Prog.TickLocalOn` asks the oracles'. -/
theorem tprogG_not_keyRelabel {H : Type} [LShared H] {cfg : SemCfg} {m : Module}
    (hsp : m.spawns = true) (s : StG H) {m₀ m₁ : LShared.Sh H} (hne : m₀ ≠ m₁) {K V : Type}
    (ekey : Event → K → Bool) (mkey : LShared.Ev H → K → Bool) (view : LShared.Sh H → K → V) :
    ¬ (tprogG (H := H) cfg m).KeyRelabel ekey mkey view := by
  intro hR
  let p : LShared.Sh H → Bool := fun sh => @decide (sh = m₀) (Classical.propDecidable _)
  let s : StG H := { s with deferWhy := none }
  have hr : ((tprogG (H := H) cfg m).step .root (.wait p default)).run Orc.zero s =
      .ret [] (.ok (.block (.cond p default)), StG.enterThread Tid.root.enc s) := by
    show (tstep cfg m .root (.wait p default)).run Orc.zero s = _
    simp only [tstep, hsp, ↓reduceIte]; rfl
  have h₁ : p m₁ = true :=
    (hR.cond _ _ _ _ _ _ _ _ hr m₀ m₁) ▸ @decide_eq_true _ (Classical.propDecidable _) rfl
  exact hne (@of_decide_eq_true _ (Classical.propDecidable _) h₁).symm

end

/-! ## The conditions a thread blocks on, on the controls the runs reach -/

section
variable [Who]

/-- **The heap the wake-up conditions read is constant** (`LShared.shHeap`), as over the guessing
heap (`wakeHeap`): every condition the thread library's steps block on is then constant. -/
class ConstWake (H : Type) [LShared H] : Prop where
  /-- every shared part shows the wake-up conditions the same heap -/
  wake : ∀ a b : LShared.Sh H, LShared.shHeap (H := H) a = LShared.shHeap b

instance (pick : Pick) : ConstWake (GMem pick) where
  wake _ _ := rfl

end

section
variable {H : Type} [LShared H] {cfg : SemCfg} {m : Module}

section
variable [Who]

/-- **The controls whose waits are on constant predicates**, the setups `S` admits: a sequential
wait (`TCtlG.wait`, which carries any predicate) on a constant predicate, going on at such a
control; a setup `S` admits (`TCtlG.init`, which carries any computation), or a spawned child's,
which only gives its start routine's call (`pure`, `threadCall`); every other control. -/
def CtlCond (S : MG H CallTarget → Prop) : TCtlG H → Prop
  | .init setup => S setup ∨ ∃ ct, setup = pure ct
  | .wait p k => (∀ a b, p a = p b) ∧ CtlCond S k
  | _ => True

/-- **A step's end whose controls `CtlCond S` admits and whose block, if on a predicate, is on a
constant one.** -/
abbrev NextCond (S : MG H CallTarget → Prop) (nx : Next (StG H) (LShared.Sh H) (TCtlG H) Ret) :
    Prop :=
  nx.CtlOk (CtlCond S) ∧ ∀ q c, nx = .block (.cond q c) → ∀ a b, q a = q b

/-- A sequential step's end whose control `CtlCond S` admits. -/
def SumCond (S : MG H CallTarget → Prop) : TCtlG H ⊕ Ret → Prop
  | .inl c => CtlCond S c
  | .inr _ => True

end

/-- Close a `Rets (NextCond S)` goal made of binds, branches, throws, returns of controls other than
a setup or a wait, and blocks on the wake-up heap (`ConstWake`). -/
syntax "rets_cond" : tactic
macro_rules
  | `(tactic| rets_cond) => `(tactic| repeat' (first
      | exact Rets.throw _
      | exact Rets.pure ⟨trivial, fun _ _ h a b => by cases h <;> simp only [ConstWake.wake a b]⟩
      | exact Rets.pure ⟨⟨trivial, fun _ => trivial⟩, fun _ _ h => by cases h⟩
      | exact Rets.pure ⟨fun _ => trivial, fun _ _ h => by cases h⟩
      | exact Rets.pure ⟨⟨Or.inr ⟨_, rfl⟩, fun _ => trivial⟩, fun _ _ h => by cases h⟩
      | (refine Rets.bind fun _ => ?_)
      | split
      | (dsimp only)))

variable {S : MG H CallTarget → Prop}

section
variable {w : Who}

theorem syncRet_retsC (m : Module) (e : EnvFrame) (st : List CallFrame) (v : Val) :
    Rets (NextCond S) (syncRet (H := H) m e st v) := by
  unfold syncRet; rets_cond

/-- **A wake-up condition of LLVM's accesses is constant** over a constant wake-up heap: it reads
the heap only through `syncWordAt` of `LShared.shHeap` (`FVM.SyncObjects.Wake`). -/
theorem syncOps_wake_const [ConstWake H] {e : EnvFrame} {p : LShared.Sh H → Bool}
    (hw : FVM.SyncObjects.Wake (syncOps (H := H) e) p) (a b : LShared.Sh H) : p a = p b :=
  hw a b fun w q => by
    show syncWordAt w (LShared.shHeap a) q = syncWordAt w (LShared.shHeap b) q
    rw [ConstWake.wake a b]

/-- **A wake-up condition of the wait queues is constant** over a constant wake-up heap: it reads
the queues only through `LShared.shHeap` (`FVM.SyncObjects.QueueOps.Wake`, `syncQueues`). -/
theorem syncQueues_wake_const [ConstWake H] {e : EnvFrame} {ks : List CondKey}
    {p : LShared.Sh H → Bool}
    (hw : (syncQueues (H := H) e ks).Wake p) (a b : LShared.Sh H) : p a = p b :=
  hw a b (by
    show (LShared.shHeap a).queues.state = (LShared.shHeap b).queues.state
    rw [ConstWake.wake a b])

/-- **A blocking primitive's step blocks on the wake-up heap** and starts no setup and no wait. -/
theorem syncStep_retsC [ConstWake H] (m : Module) (t : Tid) (e : EnvFrame) (st : List CallFrame)
    (s : SyncStep) : Rets (NextCond S) (syncStep (H := H) m t e st s) :=
  FVM.SyncObjects.SyncStep.run_rets (fun _ => ⟨trivial, fun _ _ h => by cases h⟩)
    (fun _ _ hw => ⟨trivial, fun _ _ h => by cases h; exact syncOps_wake_const hw⟩)
    (fun _ _ hw => ⟨trivial, fun _ _ h => by cases h; exact syncQueues_wake_const hw⟩)
    (fun _ => syncRet_retsC _ _ _ _) s

theorem syncCall_retsC [ConstWake H] (m : Module) (t : Tid) (f : ThreadFn) (args : List Val)
    (e : EnvFrame) (st : List CallFrame) :
    Rets (NextCond S) (syncCall (H := H) m t f args e st) := by
  unfold syncCall; rets_tail
  all_goals first
    | sync_rets (first
        | exact syncRet_retsC _ _ _ _
        | (refine ⟨trivial, fun _ _ h => ?_⟩
           cases h <;> exact syncOps_wake_const (e := e) ‹_›))
    | exact syncRet_retsC _ _ _ _

/-- **A thread-library call blocks on the wake-up heap or on a join**: a spawned child starts at
the machine, the parent resumes at an answer. -/
theorem threadCall_retsC [ConstWake H] (m : Module) (t : Tid) (f : ThreadFn) (dc : Decl)
    (e : EnvFrame) (st : List CallFrame) :
    Rets (NextCond S) (threadCall (H := H) m t f dc e st) := by
  unfold threadCall
  refine Rets.bind fun _ => ?_
  split
  all_goals first
    | exact syncCall_retsC _ _ _ _ _ _
    | rets_cond

theorem answerStep_retsC (m : Module) (a : ThreadAnswer) (e : EnvFrame) (st : List CallFrame) :
    Rets (NextCond S) (answerStep (H := H) m a e st) := by
  unfold answerStep; rets_cond

theorem initStep_retsC (setup : MG H CallTarget) : Rets (CtlCond S) (initStep setup) := by
  unfold initStep; split
  · exact Rets.bind fun _ => Rets.pure trivial
  · exact Rets.bind fun _ => Rets.bind fun _ => Rets.bind fun _ => Rets.pure trivial

theorem threadEnd_retsC (t : Tid) (r : Ret) : Rets (NextCond S) (threadEnd (H := H) t r) := by
  unfold threadEnd
  cases r with
  | unwind _ => exact Rets.throw _
  | ret v =>
    dsimp only
    split
    · exact Rets.bind fun _ => Rets.throw _
    · exact Rets.bind fun _ => Rets.pure ⟨trivial, fun _ _ h => by cases h⟩

theorem oneThreadNext_retsC {nx : Next (StG H) (LShared.Sh H) (TCtlG H) Ret}
    (h : NextCond S nx) : Rets (SumCond S) (oneThreadNext nx) := by
  cases nx with
  | cont c => exact Rets.pure h.1
  | done r => exact Rets.pure trivial
  | spawn => exact Rets.throw _
  | block w =>
    cases w with
    | join => exact Rets.throw _
    | cond p k => exact Rets.pure (And.intro (h.2 p k rfl) h.1)
    | bar => exact Rets.throw _
    | detach => exact Rets.throw _

theorem tstepT_retsC [ConstWake H] (t : Tid) {c : TCtlG H} (hc : CtlCond S c) :
    Rets (NextCond S) (tstepT (H := H) cfg m t c) := by
  unfold tstepT
  refine Rets.bind fun _ => ?_
  cases c with
  | init setup =>
    dsimp only
    rw [map_eq_pure_bind]
    exact Rets.bind_of (initStep_retsC setup) fun _ h => Rets.pure ⟨h, fun _ _ e => by cases e⟩
  | mach ms =>
    dsimp only
    split
    · exact threadCall_retsC _ _ _ _ _ _
    · refine Rets.bind fun x => ?_
      cases x with
      | inl => exact Rets.pure ⟨trivial, fun _ _ h => by cases h⟩
      | inr r => exact threadEnd_retsC t r
  | answer a e st => exact answerStep_retsC _ _ _ _
  | sync ss e st => exact syncStep_retsC _ _ _ _ _
  | wait p k =>
    obtain ⟨hp, hk⟩ := hc
    exact Rets.pure ⟨hk, fun _ _ h => by cases h; exact hp⟩

theorem sstep_retsC [ConstWake H] {c : TCtlG H} (hc : CtlCond S c) :
    Rets (SumCond S) (sstep (H := H) cfg m c) := by
  cases c with
  | init setup =>
    simp only [sstep]
    rw [map_eq_pure_bind]; exact Rets.bind_of (initStep_retsC setup) fun _ h => Rets.pure h
  | mach ms =>
    simp only [sstep]
    split
    · exact Rets.bind_of (threadCall_retsC _ _ _ _ _ _) fun _ h => oneThreadNext_retsC h
    · exact Rets.map fun x => by cases x <;> trivial
  | answer a e st =>
    exact Rets.bind_of (answerStep_retsC _ _ _ _) fun _ h => oneThreadNext_retsC h
  | sync ss e st =>
    exact Rets.bind_of (syncStep_retsC _ _ _ _ _) fun _ h => oneThreadNext_retsC h
  | wait p k =>
    simp only [sstep]
    have hc' := hc
    obtain ⟨-, hk⟩ := hc'
    exact Rets.bind fun _ => Rets.pure (by split <;> first | exact hk | exact hc)

/-- **From a control `CtlCond S` admits, a thread step blocks only on constant predicates and ends
at such controls**, over a heap whose wake-up view is constant: the thread library blocks on the
wake-up heap, a sequential wait's predicate is constant, and no step starts a setup or a wait on
anything else. -/
theorem tstep_retsC [ConstWake H] (t : Tid) {c : TCtlG H} (hc : CtlCond S c) :
    Rets (NextCond S) (tstep (H := H) cfg m t c) := by
  unfold tstep
  split
  · exact Rets.bind_of (tstepT_retsC t hc) fun _ h => raiseDeferred_rets h
  · rw [map_eq_pure_bind]
    exact Rets.bind_of (sstep_retsC hc) fun x hx => Rets.pure (by
      cases x with
      | inl c' => exact ⟨hx, fun _ _ h => by cases h⟩
      | inr r => exact ⟨trivial, fun _ _ h => by cases h⟩)

/-- **LLVM's thread program draws its choices again on the controls `CtlCond S` admits**, over a
heap whose wake-up view is constant, given that its steps from them draw their outcomes again
(`Prog.RedrawOn`, the open obligation: module doc): it blocks only on constant predicates and ends
at such controls (`tstep_retsC`). Over the guessing heap `RedrawOn` holds for every module
(`tprogG_redrawOn`, `Bind/RedrawSem.lean`: nothing is shared beside the log). -/
theorem tprogG_keyRelabelOn [ConstWake H] {K V : Type} {ekey : Event → K → Bool}
    {mkey : LShared.Ev H → K → Bool} {view : LShared.Sh H → K → V}
    (hD : (tprogG (H := H) cfg m).RedrawOn ekey mkey view (CtlCond S)) :
    (tprogG (H := H) cfg m).KeyRelabelOn ekey mkey view (CtlCond S) :=
  { hD with
    cond := fun i _ o s l q c' s₁ hc h => (tstep_retsC i hc o s l _ s₁ h).2 q c' rfl
    close := fun i _ o s l nx s₁ hc h => (tstep_retsC i hc o s l nx s₁ h).1 }

end

end

/-! ## A module's reports at a re-labelled oracle -/

section
variable {pick : Pick} {cfg : SemCfg} {m : Module}

section
variable {w : Who}

/-- **A module's runs over the guessing heap assemble from its start** (`Prog.Assembles`), when
its setup reads at its counters (`entrySetup_tickRead`). -/
theorem tprogG_assembles {setup : MG (GMem pick) CallTarget} (hs : TickRead setup) (spawns : Bool) :
    (tprogG (H := GMem pick) cfg m).Assembles (gThreadsInit pick setup spawns) :=
  tprogG_tickLocalOn.assembles
    (Cfg.init_ctlOk (ok := CtlTicks) (c₀ := TCtlG.init setup) _ _ hs)

/-- **A report by truncation of a module's runs over the guessing heap is one at a re-labelled
oracle under the other model** (`PostUB.Reports.of_relabel_ticksOn`), given a setup that reads at its
counters and that `S` admits, steps from the controls `CtlCond S` admits that draw their outcomes
again (`Prog.RedrawOn`, the open obligation) and the re-ordering of the accepted logs (`hM`).
`RedrawOn` fails over the guessing heap as it stands (module doc), so no LLVM module meets `hD`
today and the theorem says nothing about one yet. -/
theorem tprogG_reports_relabel {K V : Type}
    {ekey : Event → K → Bool} {mkey : BAcc → K → Bool} {view : GSh → K → V}
    {S : MG (GMem pick) CallTarget → Prop}
    (hD : (tprogG (H := GMem pick) cfg m).RedrawOn ekey mkey view (CtlCond S))
    {setup : MG (GMem pick) CallTarget} (hs : TickRead setup) (hS : S setup) {spawns : Bool}
    {po : POrc} {Mdl Mdl' : RunModel (Ev Event BAcc)}
    (hM : ∀ ms mv, StopMoves (tprogG (H := GMem pick) cfg m) po (gThreadsInit pick setup spawns)
        (ms ++ [mv]) → Mdl (.fin (logOf (ms ++ [mv]))) →
      ∃ ms', SameProj (keyTouch ekey mkey) ms ms' ∧ Mdl' (.fin (logOf (ms' ++ [mv]))))
    (h : PostUB.Reports (ε := Outcome) .stop Mdl (tprogG (H := GMem pick) cfg m) po
      (gThreadsInit pick setup spawns)) :
    ∃ po', PostUB.Reports (ε := Outcome) .stop Mdl' (tprogG (H := GMem pick) cfg m) po'
      (gThreadsInit pick setup spawns) :=
  PostUB.Reports.of_relabel_ticksOn (tprogG_keyRelabelOn hD) tprogG_tickLocalOn
    (Cfg.init_ctlOk (ok := CtlCond S) (c₀ := TCtlG.init setup) _ _ (Or.inl hS))
    (Cfg.init_ctlOk (ok := CtlTicks) (c₀ := TCtlG.init setup) _ _ hs)
    (Cfg.init_waitsOk _ _ _ _) hM h

end

variable {O : Type} {sm : SplitModel ByteMode ByteLoc Byte O} {race : LlvmRule O}
  {obs : Event → Option O}

/-- **LLVM's SC model has a local happens-before** (`Graph.hbLocal_sc`). -/
theorem hbLocal_llvmSC : Graph.HbLocal (llvmSCModel (O := O)).hb := Graph.hbLocal_sc

/-- **LLVM's RC11 model over a release sequence that stays inside closed prefixes has a local
happens-before** (`Graph.hbLocal_rc11`). -/
theorem hbLocal_llvmRC11 {rs : RE ByteMode ByteLoc Byte O} (hrs : rs.Back) :
    Graph.HbLocal (llvmRC11Model rs).hb := Graph.hbLocal_rc11 hrs

section
variable {w : Who}

/-- **Under an LLVM binding over a truncation-exact split model, a whole-run report of a module is
an in-order report at a re-labelled oracle, LLVM's judgements intersected** (`llvmWhole`,
`llvmRun`, `IR/Concurrency/Bind/Judge.lean`), with no keys: lemma 1 of the bridge along `po ∪ rf`
and an order address reuse keeps the blocks apart along (`Binding.hM_of_faultSink_addrOk`), over
the logs of moves a predicate `good` admits, those of the runs that end at their first fault among
them. Address reuse carries over along that order, each `nofree` verdict along `po ∪ rf`
(`nofreeOk_closedPart`). The split model is a parameter, truncation-exact, reading only events,
with a local happens-before (`Graph.HbLocal`: SC's and RC11's, `hbLocal_llvmSC`,
`hbLocal_llvmRC11`): the bindings without the race rule over a base fit in order (SC, RC11) are
(`llvmModel_truncExact`, `llvmModel_readsEvents`). It takes a setup that reads at its counters and
that `S` admits; steps from the controls `CtlCond S` admits that draw their outcomes again from
every shared part (`Prog.RedrawOn` with no keys); logs `good` admits whose labelled entries about a
common thread are in program order and whose unlabelled entries before the last move are about
their own thread (`CommonPo`, `UnlabOwn`: the last move may be a failed join for another join of
its thread pending, about every thread); and for those consistent as a whole that address reuse
accepts, moves acyclic with the last a sink along `po ∪ rf` and an order of address reuse
(`Binding.BlockAcyclicLive`; with no liveness event in the log, `BlockAcyclic ∧ FaultSink`,
`Binding.blockAcyclicLive_of_noLive`). `hD` holds of every LLVM module over a redrawable pick
(`tprogG_redrawOn`, `llvm_reports_relabel_entry_redraw`). `hA` can fail over RC11, since the step
logs liveness events (`Bind/Guess.lean`): a race on a liveness byte through relaxed accesses puts a
liveness event on a cycle of `po ∪ rf ∪ fr`, which `NoLiveCycle` forbids
(`Binding.BlockAcyclicLive`), so over RC11 this says nothing of a module with such a run; over SC
every consistent log has no such cycle. -/
theorem llvm_reports_relabel (hte : sm.TruncExact) (hext : ReadsEvents sm.cons)
    (hhb : Graph.HbLocal sm.hb) {V : Type}
    {ekey : Event → Empty → Bool} {mkey : BAcc → Empty → Bool} {view : GSh → Empty → V}
    {S : MG (GMem pick) CallTarget → Prop}
    (hD : (tprogG (H := GMem pick) cfg m).RedrawOn ekey mkey view (CtlCond S))
    {setup : MG (GMem pick) CallTarget} (hs : TickRead setup) (hS : S setup) {spawns : Bool}
    {po : POrc} {good : List (Tid × List (Ev Event BAcc)) → Prop}
    (hgood : ∀ ms, StopMoves (tprogG (H := GMem pick) cfg m) po (gThreadsInit pick setup spawns)
      ms → good ms)
    (hg : ∀ ms mv, good (ms ++ [mv]) → (llvmBinding sm race obs).CommonPo (logOf (ms ++ [mv])) ∧
      (llvmBinding sm race obs).UnlabOwn (logOf ms))
    (hA : ∀ ms mv, good (ms ++ [mv]) → (llvmBinding sm race obs).WCons (logOf (ms ++ [mv])) →
      llvmAddrOk sm race obs (.fin (logOf (ms ++ [mv]))) →
      (llvmBinding sm race obs).BlockAcyclicLive llvmLive llvmReuse ms mv)
    (h : PostUB.Reports (ε := Outcome) .stop (llvmWhole sm race obs) (tprogG (H := GMem pick) cfg m) po
      (gThreadsInit pick setup spawns)) :
    ∃ po', PostUB.Reports (ε := Outcome) .stop (llvmRun sm race obs) (tprogG (H := GMem pick) cfg m) po'
      (gThreadsInit pick setup spawns) :=
  tprogG_reports_relabel hD hs hS (fun ms mv hms hw =>
    Binding.hM_of_faultSink_addrOk (lv := llvmLive) (rr := llvmReuse)
      (good := fun l => StopMoves (tprogG (H := GMem pick) cfg m) po
        (gThreadsInit pick setup spawns) l ∧ good l)
      (P := fun G => NofreeOk G (sm.hb G) fun n x => sm.hb (allocCut G n x))
      hte hext llvm_thr_injective hhb.1
      (fun _ _ hW hp h => nofreeOk_closedPart (hb := sm.hb)
        (hbc := fun G n x => sm.hb (allocCut G n x)) hhb (hbLocal_allocCut hhb) hW hp h)
      (fun ms mv h => ⟨h.1.tagged, hg ms mv h.2⟩)
      (fun ms mv h => hA ms mv h.2) ms mv ⟨hms, hgood _ hms⟩ hw.1 hw.2) h

/-- **`llvm_reports_relabel` over the moves of the runs that end at their first fault**: their logs
are in program order by the runs' shape (`Binding.stopMoves_commonPo_of`: LLVM's threads request no
barrier, `tprogG_noBarReq`). Its `hD` holds of every LLVM module over a redrawable pick
(`tprogG_redrawOn`). -/
theorem llvm_reports_relabel_stop (hte : sm.TruncExact) (hext : ReadsEvents sm.cons)
    (hhb : Graph.HbLocal sm.hb) {V : Type}
    {ekey : Event → Empty → Bool} {mkey : BAcc → Empty → Bool} {view : GSh → Empty → V}
    {S : MG (GMem pick) CallTarget → Prop}
    (hD : (tprogG (H := GMem pick) cfg m).RedrawOn ekey mkey view (CtlCond S))
    {setup : MG (GMem pick) CallTarget} (hs : TickRead setup) (hS : S setup) {spawns : Bool}
    {po : POrc}
    (hA : ∀ ms mv, StopMoves (tprogG (H := GMem pick) cfg m) po (gThreadsInit pick setup spawns)
        (ms ++ [mv]) → (llvmBinding sm race obs).WCons (logOf (ms ++ [mv])) →
      llvmAddrOk sm race obs (.fin (logOf (ms ++ [mv]))) →
      (llvmBinding sm race obs).BlockAcyclicLive llvmLive llvmReuse ms mv)
    (h : PostUB.Reports (ε := Outcome) .stop (llvmWhole sm race obs) (tprogG (H := GMem pick) cfg m) po
      (gThreadsInit pick setup spawns)) :
    ∃ po', PostUB.Reports (ε := Outcome) .stop (llvmRun sm race obs) (tprogG (H := GMem pick) cfg m) po'
      (gThreadsInit pick setup spawns) :=
  llvm_reports_relabel hte hext hhb hD hs hS
    (good := StopMoves (tprogG (H := GMem pick) cfg m) po (gThreadsInit pick setup spawns))
    (fun _ h => h)
    (fun _ _ hms => Binding.stopMoves_commonPo_of (tprogG_noBarReq cfg m) (tprogG_noDetachReq cfg m)
      (tprogG_syncSpawns cfg m) hms)
    hA h

/-- **`llvm_reports_relabel_stop` from the entry call**: the run of `f` on `args` (`entrySetup`,
which reads at its counters), the setups admitted being that one. Its `hD` holds of every
LLVM module over a redrawable pick: `llvm_reports_relabel_entry_redraw` takes it
away (`tprogG_redrawOn`). -/
theorem llvm_reports_relabel_entry (hte : sm.TruncExact) (hext : ReadsEvents sm.cons)
    (hhb : Graph.HbLocal sm.hb) {V : Type}
    {ekey : Event → Empty → Bool} {mkey : BAcc → Empty → Bool} {view : GSh → Empty → V}
    {f : FnId} {args : List Val}
    (hD : (tprogG (H := GMem pick) cfg m).RedrawOn ekey mkey view
      (CtlCond (· = entrySetup m f args)))
    {spawns : Bool} {po : POrc}
    (hA : ∀ ms mv, StopMoves (tprogG (H := GMem pick) cfg m) po
        (gThreadsInit pick (entrySetup m f args) spawns) (ms ++ [mv]) →
        (llvmBinding sm race obs).WCons (logOf (ms ++ [mv])) →
      llvmAddrOk sm race obs (.fin (logOf (ms ++ [mv]))) →
      (llvmBinding sm race obs).BlockAcyclicLive llvmLive llvmReuse ms mv)
    (h : PostUB.Reports (ε := Outcome) .stop (llvmWhole sm race obs) (tprogG (H := GMem pick) cfg m) po
      (gThreadsInit pick (entrySetup m f args) spawns)) :
    ∃ po', PostUB.Reports (ε := Outcome) .stop (llvmRun sm race obs) (tprogG (H := GMem pick) cfg m) po'
      (gThreadsInit pick (entrySetup m f args) spawns) :=
  llvm_reports_relabel_stop hte hext hhb hD (entrySetup_tickRead m f args) rfl hA h

end

end

end LLVM2Lean.IR
