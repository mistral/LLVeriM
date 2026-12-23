import LLVM2Lean.IR.Concurrency.Bind.Guess

/-!
# The guessing heap's frame law

(docs: memory model and atomic orderings, "The heaps the semantics runs over")

The guessing heap's requests (`gAccess`) write only the heap and the oracle counters
(`fixes_gAccess`, the Core's `Fixes StG.nonHeap`): each runs the heap's own code on the thread part
(`liftG`), moves the thread's count of groups (`grpNext`), draws from the oracle and appends to
the log (`issue`), and nothing else. So its thread part has `LogAccessFrame`
(`instLogAccessFrameGThread`), and the guessing heap the logging heaps' frame law
(`instLHeapFrameGMem`, from `instLHeapFrameLogHeap`, `IR/Concurrency/LogHeap.lean`).
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races FVM.Memory

section GFrame
variable (pick : Pick)

theorem fixes_liftG {β : Type} (f : GThread pick → Except Outcome (β × GThread pick)) :
    Fixes StG.nonHeap (liftG pick f) := by
  unfold liftG; fixes_steps

theorem fixes_kAccess [Who] {β : Type} (r : CReq β) : Fixes StG.nonHeap (kAccess pick r) :=
  fixes_liftG pick _

theorem fixes_recCheck [Who] {β : Type} (r : CReq β) : Fixes StG.nonHeap (recCheck pick r) :=
  fixes_liftG pick _

theorem fixes_gRd : Fixes StG.nonHeap (gRd pick) := by
  unfold gRd; fixes_steps

/-- The next group moves the thread part's count only. -/
theorem fixes_grpNext [Who] : Fixes StG.nonHeap (grpNext pick) := by
  unfold grpNext
  refine FixesFrom.to_fixes fun _ => FixesFrom.get_bind fun s hs => ?_
  exact FixesFrom.bind (FixesFrom.set' (by rw [← hs]; rfl)) fun _ =>
    FixesFrom.of_fixes (Fixes.pure' _)

/-- Issuing a request draws its choice and appends to the log only. -/
theorem fixes_issue {β : Type} (q : BReq β) : Fixes StG.nonHeap (issue pick q) := by
  unfold issue
  refine Fixes.bind fixes_chooseInt fun _ => ?_
  refine FixesFrom.to_fixes fun _ => FixesFrom.get_bind fun s hs => ?_
  exact FixesFrom.bind (FixesFrom.set' (by rw [← hs]; rfl)) fun _ =>
    FixesFrom.of_fixes (Fixes.pure' _)

theorem fixes_issueG [Who] {β : Type} (mk : Nat → BReq β) :
    Fixes StG.nonHeap (issueG pick mk) := by
  unfold issueG
  exact Fixes.bind (fixes_grpNext pick) fun _ => fixes_issue pick _

local macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact fixes_kAccess _ _)
local macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact fixes_liftG _ _)
local macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact fixes_recCheck _ _)
local macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact fixes_gRd _)
local macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact fixes_issueG _ _)
local macro_rules | `(tactic| fixes_unfold) => `(tactic| dsimp only)

theorem fixes_gLiveCheck [Who] (x : AccLoc) (w z : Bool) :
    Fixes StG.nonHeap (gLiveCheck pick x w z) := by
  unfold gLiveCheck; fixes_steps

local macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact fixes_gLiveCheck _ _ _ _)

theorem fixes_gLiveOf [Who] (b : BlockId) : Fixes StG.nonHeap (gLiveOf pick b) := by
  unfold gLiveOf; fixes_steps

local macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact fixes_gLiveOf _ _)

theorem fixes_guessRead [Who] {β : Type} (r : CReq β) (md : AccMode) (x : AccLoc) :
    Fixes StG.nonHeap (guessRead pick r md x) := by
  unfold guessRead; fixes_steps

theorem fixes_gRmw [Who] (t : Ty) (p : PPtr) (a : Nat) (f : Mem.RmwUpd) (upd fail : Atomic)
    (x : AccLoc) : Fixes StG.nonHeap (gRmw pick t p a f upd fail x) := by
  unfold gRmw; fixes_steps

theorem fixes_gCopy [Who] (r : CReq Unit) (xs xd : AccLoc) :
    Fixes StG.nonHeap (gCopy pick r xs xd) := by
  unfold gCopy; fixes_steps

theorem fixes_gWrite [Who] {β : Type} (r : CReq β) : Fixes StG.nonHeap (gWrite pick r) := by
  unfold gWrite; fixes_steps

theorem fixes_gWriteChk [Who] {β : Type} (r : CReq β) (x : AccLoc) :
    Fixes StG.nonHeap (gWriteChk pick r x) := by
  unfold gWriteChk; fixes_steps

theorem fixes_gStoreBack [Who] (r : CReq Unit) (x : AccLoc) :
    Fixes StG.nonHeap (gStoreBack pick r x) := by
  unfold gStoreBack; fixes_steps

theorem fixes_gLifetimeEnd [Who] (r : CReq Unit) (p : PPtr) :
    Fixes StG.nonHeap (gLifetimeEnd pick r p) := by
  unfold gLifetimeEnd; fixes_steps

local macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact fixes_guessRead _ _ _ _)
local macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact fixes_gRmw _ _ _ _ _ _ _ _)
local macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact fixes_gCopy _ _ _ _)
local macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact fixes_gWrite _ _)
local macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact fixes_gWriteChk _ _ _)
local macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact fixes_gStoreBack _ _ _)
local macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact fixes_gLifetimeEnd _ _ _)

theorem fixes_gMark [Who] (p : Ptr) : Fixes StG.nonHeap (gMark pick p) := by
  unfold gMark; fixes_steps

local macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact fixes_gMark _ _)

theorem fixes_gHeapMark [Who] (p : Ptr) : Fixes StG.nonHeap (gHeapMark pick p) := by
  unfold gHeapMark; fixes_steps

local macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact fixes_gHeapMark _ _)

theorem fixes_gHeapAlloc [Who] (r : CReq Ptr) : Fixes StG.nonHeap (gHeapAlloc pick r) := by
  unfold gHeapAlloc; fixes_steps

theorem fixes_gHeapAllocW [Who] (r : CReq Ptr) : Fixes StG.nonHeap (gHeapAllocW pick r) := by
  unfold gHeapAllocW; fixes_steps

local macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact fixes_gHeapAlloc _ _)
local macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact fixes_gHeapAllocW _ _)

theorem fixes_gAlloc [Who] (r : CReq Ptr) : Fixes StG.nonHeap (gAlloc pick r) := by
  unfold gAlloc; fixes_steps

theorem fixes_gKeptMark [Who] (p : Ptr) : Fixes StG.nonHeap (gKeptMark pick p) := by
  unfold gKeptMark; fixes_steps

theorem fixes_gAllocKept [Who] (r : CReq Ptr) : Fixes StG.nonHeap (gAllocKept pick r) := by
  unfold gAllocKept
  exact Fixes.bind (fixes_gAlloc pick r) fun p =>
    Fixes.bind (fixes_gKeptMark pick p) fun _ => Fixes.pure' _

theorem fixes_gAllocW [Who] (r : CReq Ptr) : Fixes StG.nonHeap (gAllocW pick r) := by
  unfold gAllocW; fixes_steps

theorem fixes_gFree [Who] (r : CReq Unit) (p : PPtr) : Fixes StG.nonHeap (gFree pick r p) := by
  unfold gFree; fixes_steps

theorem fixes_gEnds [Who] {β : Type} (r : CReq β) (v : Byte) (ended : Mem → Mem → List BlockId) :
    Fixes StG.nonHeap (gEnds pick r v ended) := by
  unfold gEnds; fixes_steps

theorem fixes_gDead [Who] {β : Type} (r : CReq β) (ended : Mem → Mem → List BlockId) :
    Fixes StG.nonHeap (gDead pick r ended) := by
  unfold gDead; fixes_steps

theorem fixes_gHide [Who] (r : CReq Unit) (h : Bool) (bs : Mem → List BlockId) :
    Fixes StG.nonHeap (gHide pick r h bs) := by
  unfold gHide; fixes_steps

theorem fixes_gTopAct : Fixes StG.nonHeap (gTopAct pick) := by
  unfold gTopAct; fixes_steps

local macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact fixes_gTopAct _)

theorem fixes_gPush [Who] (r : CReq Unit) : Fixes StG.nonHeap (gPush pick r) := by
  unfold gPush; fixes_steps

theorem fixes_gPop [Who] (r : CReq Unit) : Fixes StG.nonHeap (gPop pick r) := by
  unfold gPop; fixes_steps

theorem fixes_gLifetime [Who] (r : CReq Unit) (start : Bool) (p : PPtr) :
    Fixes StG.nonHeap (gLifetime pick r start p) := by
  unfold gLifetime; fixes_steps

local macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact fixes_gAlloc _ _)
local macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact fixes_gAllocW _ _)
local macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact fixes_gAllocKept _ _)
local macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact fixes_gFree _ _ _)
local macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact fixes_gEnds _ _ _ _)
local macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact fixes_gDead _ _ _)
local macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact fixes_gLifetime _ _ _ _)
local macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact fixes_gHide _ _ _ _)
local macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact fixes_gPush _ _)
local macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact fixes_gPop _ _)

theorem fixes_gEnter [Who] (r : CReq Nat) (nf : Bool) : Fixes StG.nonHeap (gEnter pick r nf) := by
  unfold gEnter; fixes_steps

theorem fixes_gExit [Who] : Fixes StG.nonHeap (gExit pick) := by
  unfold gExit; fixes_steps

local macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact fixes_gEnter _ _ _)
local macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact fixes_gExit _)

/-- **The guessing heap's requests write only the heap and the oracle counters** (`gAccess`): each
runs the heap's own code on the thread part, issues to the log and draws from the oracle, and
nothing else. -/
theorem fixes_gAccess [Who] {β : Type} (r : CReq β) : Fixes StG.nonHeap (gAccess pick r) := by
  cases r
  case allocGlobal kept => cases kept <;> (unfold gAccess; fixes_steps)
  all_goals (unfold gAccess; fixes_steps)

theorem fixes_gGrp : Fixes StG.nonHeap (gGrp pick) := by
  unfold gGrp; fixes_steps

theorem fixes_gRootMarks [Who] (ms : List (Nat × Nat × Nat × Keep)) :
    Fixes StG.nonHeap (gRootMarks pick ms) := by
  unfold gRootMarks; fixes_steps

local macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact fixes_gGrp _)
local macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact fixes_gRootMarks _ _)
local macro_rules | `(tactic| fixes_leaf) => `(tactic| assumption)

/-- **A request's root marks write only the heap and the oracle counters** (`gRoots`) when the
request does. -/
theorem fixes_gRoots [Who] {β : Type} (r : CReq β) {k : MG (GMem pick) β}
    (hk : Fixes StG.nonHeap k) : Fixes StG.nonHeap (gRoots pick r k) := by
  unfold gRoots; fixes_steps

end GFrame

/-- The guessing heap's own requests write only the heap and the oracle counters
(`fixes_gAccess`). -/
instance instLogAccessFrameGThread (pick : Pick) : LogAccessFrame (GThread pick) BOp where
  run w r := @fixes_gRoots pick w _ r _ (@fixes_gAccess pick w _ r)

/-- **The guessing heap's frame law** (`LHeapFrame`): the logging heap's (`instLHeapFrameLogHeap`),
from its requests' (`instLogAccessFrameGThread`). -/
instance instLHeapFrameGMem (pick : Pick) : LHeapFrame (GMem pick) :=
  instLHeapFrameLogHeap (S := GThread pick) (L := BOp)

end LLVM2Lean.IR
