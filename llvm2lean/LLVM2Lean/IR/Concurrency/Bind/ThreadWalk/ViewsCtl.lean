import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.Views
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.CtlLink

/-!
# The signatures of the moves: control

The kinds covered are `bin`, `icmp`, `br`, `condBr`, a call instruction, a function's or a
declaration's entry, `ret`, and the return into the caller.

Each statement is a `MoveSig`/`MoveSigP` of `Bind/ThreadWalk/Views.lean`: proved from the thread
step's runs (`moveSigP_of_step`, `stepSigP_of_tstepT`, the bodies `nxSigP_mach`,
`nxSigP_threadCall`, `nxSigP_answer`, `nxSigP_init`), the walk's summaries (`OpsAt`, `SigAt`,
`SigP`) of the
definitions each step runs, one `@[semwalk]` lemma per definition.
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

namespace LLVM2Lean.IR.ThreadWalk

variable {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
  (obs : Event → Option O)


/-! ## Helpers (namespace `Ctl`) -/

namespace Ctl

section Infra
variable {pick : Pick} {α : Type} {s : StG (GMem pick)}

/-- **The windows' counters kept**: the thread part's count of windows and its two stacks. -/
def KW (s s₁ : StG (GMem pick)) : Prop :=
  s₁.mem.mem.nwin = s.mem.mem.nwin ∧ s₁.mem.mem.fwins = s.mem.mem.fwins ∧
    s₁.mem.mem.wins = s.mem.mem.wins

/-- A relation every change that keeps the windows' counters meets. -/
class WinR (R : StG (GMem pick) → StG (GMem pick) → Prop) : Prop where
  of_ctr : ∀ s s' : StG (GMem pick), s'.mem.mem.nwin = s.mem.mem.nwin →
    s'.mem.mem.fwins = s.mem.mem.fwins → s'.mem.mem.wins = s.mem.mem.wins → R s s'

instance : WinR (pick := pick) (fun _ _ => True) := ⟨fun _ _ _ _ _ => trivial⟩
instance : OpsAt.Pre (pick := pick) KW :=
  ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun ⟨a, b, c⟩ ⟨d, e, f⟩ => ⟨d.trans a, e.trans b, f.trans c⟩,
    fun _ _ => ⟨rfl, rfl, rfl⟩⟩
instance : WinR (pick := pick) KW := ⟨fun _ _ h₁ h₂ h₃ => ⟨h₁, h₂, h₃⟩⟩

/-- The side goals of the walk: the log kept, the relation from the counters kept. -/
macro "ctl_disch" : tactic =>
  `(tactic| first | rfl | trivial | exact WinR.of_ctr _ _ rfl rfl rfl)

/-- The walk with those side goals, and the recursive hypotheses in context. -/
macro "ctl_walk" : tactic =>
  `(tactic| semwalk (disch := first | rfl | trivial | exact WinR.of_ctr _ _ rfl rfl rfl |
    apply_assumption))

variable {R : StG (GMem pick) → StG (GMem pick) → Prop}

theorem issue_ops [OpsAt.Pre R] [WinR R] {β : Type} (q : BReq β) (hq : ∀ c, opsSig [BOp.of q c] = []) :
    OpsAt R (issue pick q) s := by
  intro o l r s₁ h
  unfold issue at h
  cases h
  exact ⟨_, rfl, hq _, WinR.of_ctr _ _ rfl rfl rfl⟩

@[semwalk] theorem grpNext_ops [OpsAt.Pre R] [WinR R] [Who] : OpsAt R (grpNext pick) s := by
  unfold grpNext; semwalk (disch := ctl_disch)

theorem issueG_ops [OpsAt.Pre R] [WinR R] [Who] {β : Type} (mk : Nat → BReq β)
    (hq : ∀ g c, opsSig [BOp.of (mk g) c] = []) : OpsAt R (issueG pick mk) s := by
  unfold issueG
  exact OpsAt.bind grpNext_ops fun _ _ g _ _ => issue_ops _ (hq g)

theorem opsSig_read_rec {md : AccMode} {g : Nat} {x : AccLoc} {c : (BReq.read md g x).Ch}
    (h : recBase ≤ x.off) : opsSig [BOp.of (BReq.read md g x) c] = [] := by
  simp [opsSig, BOp.accs_of, BReq.accs, accView, LView.of]
  intro a _
  simp only [BAcc.lab, Concurrency.Access.lab, Lab.mapMd, AccLoc.byte]
  split <;> first | rfl | omega

theorem opsSig_write_rec {md : AccMode} {g : Nat} {x : AccLoc} {bs : List Byte}
    {c : (BReq.write md g x bs).Ch} (h : recBase ≤ x.off) :
    opsSig [BOp.of (BReq.write md g x bs) c] = [] := by
  simp [opsSig, BOp.accs_of, BReq.accs, accView, LView.of]
  intro a _
  simp only [BAcc.lab, Concurrency.Access.lab, Lab.mapMd, AccLoc.byte]
  split <;> first | rfl | omega


theorem liftG_ops [OpsAt.Pre R] [WinR R] [Who] {β : Type} (f : GThread pick → Except Outcome (β × GThread pick))
    (hf : ∀ g v g', f g = .ok (v, g') → g'.nwin = g.nwin ∧ g'.fwins = g.fwins ∧ g'.wins = g.wins) :
    OpsAt R (liftG pick f) s := by
  unfold liftG
  refine OpsAt.get_bind (OpsAt.bind (OpsAt.liftExcept _) fun o l r s₁ h => ?_)
  cases hfs : f s.mem.mem with
  | error e => rw [hfs] at h; cases h
  | ok p =>
    obtain ⟨v, g'⟩ := p
    rw [hfs] at h
    cases h
    obtain ⟨h1, h2, h3⟩ := hf _ _ _ hfs
    exact OpsAt.bind (OpsAt.modify rfl (WinR.of_ctr _ _ h1 h2 h3)) fun _ _ _ _ _ => OpsAt.pure _

theorem kAccess_ops [OpsAt.Pre R] [WinR R] [Who] {β : Type} (r : CReq β)
    (hf : ∀ g v g', gOwn (pick := pick) r g = .ok (v, g') → g'.nwin = g.nwin ∧ g'.fwins = g.fwins ∧ g'.wins = g.wins) :
    OpsAt R (kAccess pick r) s := liftG_ops _ hf

@[semwalk] theorem gGrp_ops [OpsAt.Pre R] : OpsAt R (gGrp pick) s := by unfold gGrp; ctl_walk

theorem gRootMarks_nil_ops [OpsAt.Pre R] [WinR R] [Who] : OpsAt R (gRootMarks pick []) s :=
  OpsAt.of_keep fun _ _ _ _ h => by cases h; rfl

/-- **A request whose arm is quiet and whose pointer has no root mark** is quiet. -/
theorem access_ops [OpsAt.Pre R] [WinR R] {w : Who} {β : Type} (r : CReq β) (hk : ∀ s, OpsAt R (gAccess pick r) s)
    (hrm : ∀ a b, r.rootMarks a b = []) : OpsAt R (LHeap.access (H := GMem pick) w r) s := by
  rw [access_gmem]
  unfold gOrdered gRoots
  simp only [hrm]
  refine OpsAt.bind ?_ fun _ _ _ _ _ => ?_
  · refine OpsAt.bind gGrp_ops fun _ _ _ _ _ => OpsAt.bind (hk _) fun _ _ _ _ _ =>
      OpsAt.bind gGrp_ops fun _ _ _ _ _ => OpsAt.bind gRootMarks_nil_ops fun _ _ _ _ _ =>
        OpsAt.pure _
  · refine OpsAt.bind ?_ fun _ _ _ _ _ => OpsAt.pure _
    unfold LogHeap.ordered
    refine OpsAt.get_bind ?_
    split
    · exact unsupported_ops _
    · exact OpsAt.pure _

theorem gOwn_same {w : Who} {β : Type} {r : CReq β}
    (hr : ∀ g : GThread pick, ∃ v, gOwn (pick := pick) r g = .ok (v, g)) :
    ∀ g v g', gOwn (pick := pick) r g = .ok (v, g') → g'.nwin = g.nwin ∧ g'.fwins = g.fwins ∧ g'.wins = g.wins := by
  intro g v g' h
  obtain ⟨v', h'⟩ := hr g
  rw [h'] at h
  cases h
  exact ⟨rfl, rfl, rfl⟩

@[semwalk] theorem access_fixedOf_ops [OpsAt.Pre R] [WinR R] {w : Who} (b : BlockId) :
    OpsAt R (LHeap.access (H := GMem pick) w (.fixedOf b)) s :=
  access_ops _ (fun _ => kAccess_ops _ (gOwn_same fun _ => ⟨_, rfl⟩)) fun _ _ => rfl

@[semwalk] theorem access_expose_ops [OpsAt.Pre R] [WinR R] {w : Who} (b : BlockId) :
    OpsAt R (LHeap.access (H := GMem pick) w (.expose b)) s :=
  access_ops _ (fun _ => kAccess_ops _ (gOwn_same fun _ => ⟨_, rfl⟩)) fun _ _ => rfl

@[semwalk] theorem access_since_ops [OpsAt.Pre R] [WinR R] {w : Who} (mark : Nat) (b : BlockId) :
    OpsAt R (LHeap.access (H := GMem pick) w (.since mark b)) s :=
  access_ops _ (fun _ => kAccess_ops _ (gOwn_same fun _ => ⟨_, rfl⟩)) fun _ _ => rfl

@[semwalk] theorem access_liveOf_ops [OpsAt.Pre R] [WinR R] {w : Who} (b : BlockId) :
    OpsAt R (LHeap.access (H := GMem pick) w (.liveOf b)) s := by
  refine access_ops _ (fun s => ?_) fun _ _ => rfl
  show OpsAt R (gLiveOf pick b) s
  unfold gLiveOf
  refine OpsAt.bind (kAccess_ops _ (gOwn_same fun _ => ⟨_, rfl⟩)) fun _ _ _ _ _ => ?_
  split
  · exact OpsAt.pure _
  · exact OpsAt.bind (issueG_ops _ fun _ _ => opsSig_read_rec (Nat.le_refl _))
      fun _ _ _ _ _ => OpsAt.pure _

section Leaves
variable {w : Who} {pick : Pick} {s : StG (GMem pick)} {R : StG (GMem pick) → StG (GMem pick) → Prop}

@[semwalk]
theorem getMem_ops [OpsAt.Pre R] [WinR R] : OpsAt R (getMem (H := GMem pick)) s := by
  unfold getMem; ctl_walk
@[semwalk]
theorem setMem_ops [OpsAt.Pre R] [WinR R] (m : Mem) : OpsAt R (setMem (H := GMem pick) m) s := by
  unfold setMem; ctl_walk
@[semwalk] theorem issueG_life_ops [OpsAt.Pre R] [WinR R] [Who] (md : AccMode) (b : BlockId)
    (bs : List Byte) : OpsAt R (issueG pick fun g => BReq.write md g (lifeLoc b) bs) s :=
  issueG_ops _ fun _ _ => opsSig_write_rec (Nat.le_refl _)

@[semwalk] theorem issueG_end_ops [OpsAt.Pre R] [WinR R] [Who] (md : AccMode) (b : BlockId)
    (bs : List Byte) : OpsAt R (issueG pick fun g => BReq.write md g (endLoc b) bs) s :=
  issueG_ops _ fun _ _ => opsSig_write_rec (Nat.le_succ _)

@[semwalk] theorem issueG_live_ops [OpsAt.Pre R] [WinR R] [Who] (md : AccMode) (b : BlockId) :
    OpsAt R (issueG pick fun g => BReq.read md g (liveLocs b)) s :=
  issueG_ops _ fun _ _ => opsSig_read_rec (Nat.le_refl _)

theorem gHide_ops [OpsAt.Pre R] [WinR R] [Who] (r : CReq Unit) (h : Bool) (bs : Mem → List BlockId)
    (hr : ∀ g : GThread pick, ∃ v, gOwn (pick := pick) r g = .ok (v, g)) :
    OpsAt R (gHide pick r h bs) s := by
  unfold gHide
  refine OpsAt.bind getMem_ops fun _ _ _ _ _ => OpsAt.bind (kAccess_ops _ (gOwn_same hr))
    fun _ _ _ _ _ => liftG_ops _ fun g v g' e => ?_
  cases e
  split <;> exact ⟨rfl, rfl, rfl⟩

@[semwalk] theorem access_setFrameHidden_ops [OpsAt.Pre R] [WinR R] {w : Who} (h : Bool) :
    OpsAt R (LHeap.access (H := GMem pick) w (.setFrameHidden h)) s :=
  access_ops _ (fun _ => gHide_ops _ _ _ fun _ => ⟨_, rfl⟩) fun _ _ => rfl

@[semwalk] theorem access_setHidden_ops [OpsAt.Pre R] [WinR R] {w : Who} (b : BlockId) (h : Bool) :
    OpsAt R (LHeap.access (H := GMem pick) w (.setHidden b h)) s :=
  access_ops _ (fun _ => gHide_ops _ _ _ fun _ => ⟨_, rfl⟩) fun _ _ => rfl

@[semwalk] theorem access_setNoModRef_ops [OpsAt.Pre R] [WinR R] {w : Who} (bs : List BlockId)
    (v : Bool) : OpsAt R (LHeap.access (H := GMem pick) w (.setNoModRef bs v)) s :=
  access_ops _ (fun _ => kAccess_ops _ fun g v g' e => by cases e; exact ⟨rfl, rfl, rfl⟩)
    fun _ _ => rfl

@[semwalk] theorem access_freeCopy_ops [OpsAt.Pre R] [WinR R] {w : Who} (v : Val) :
    OpsAt R (LHeap.access (H := GMem pick) w (.freeCopy v)) s := by
  refine access_ops _ (fun s => ?_) fun _ _ => rfl
  show OpsAt R (gDead pick _ _) s
  unfold gDead
  refine OpsAt.bind getMem_ops fun _ _ _ _ _ => OpsAt.bind (kAccess_ops _ fun g v g' e => ?_)
    fun _ _ _ _ _ => ?_
  · cases e; split <;> exact ⟨rfl, rfl, rfl⟩
  · ctl_walk

/-- `GThread.freeAll` keeps the windows' counters. -/
theorem freeAll_ctr (g : GThread pick) (bs : List BlockId) :
    (g.freeAll bs).nwin = g.nwin ∧ (g.freeAll bs).fwins = g.fwins ∧ (g.freeAll bs).wins = g.wins := by
  unfold GThread.freeAll
  induction bs generalizing g with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons b bs ih => exact ih _

/-- **A `freeStack` request** (the end of a stack, or of a thread's `errno` block) appends only
`misc` views and keeps the windows' counters. -/
theorem access_freeStack_ops [OpsAt.Pre R] [WinR R] {w : Who} (bs : List BlockId) :
    OpsAt R (LHeap.access (H := GMem pick) w (.freeStack bs)) s := by
  refine access_ops _ (fun s => ?_) fun _ _ => rfl
  show OpsAt R (gEnds pick _ _ _) s
  unfold gEnds
  refine OpsAt.bind getMem_ops fun _ _ _ _ _ => OpsAt.bind (kAccess_ops _ fun g v g' e => ?_)
    fun _ _ _ _ _ => ?_
  · cases e; exact freeAll_ctr _ _
  · ctl_walk

/-- **The end of a thread's machine** (`threadEnd`) appends only `misc` views and keeps the
windows' counters: the main thread's exit status, or the release of a spawned thread's own `errno`
block (`errnoEnd`, a `freeStack` request). -/
@[semwalk] theorem _root_.LLVM2Lean.IR.ThreadWalk.threadEnd_ops [OpsAt.Pre R] [WinR R] {_w : Who}
    (t : Tid) (r : Ret) : OpsAt R (threadEnd (H := GMem pick) t r) s :=
  threadEnd_ops_of t r fun _ => errnoEnd_ops_of fun _ bs => access_freeStack_ops bs

theorem access_unsup_ops [OpsAt.Pre R] [WinR R] {w : Who} {β : Type} (r : CReq β) (msg : String)
    (hk : gAccess pick r = unsupported msg) : OpsAt R (LHeap.access (H := GMem pick) w r) s :=
  OpsAt.of_keep fun o l r' s₁ h => by
    rw [access_gmem] at h
    unfold gOrdered gRoots at h
    rw [hk] at h
    cases h
    rfl

@[semwalk] theorem access_poisonArg_ops [OpsAt.Pre R] [WinR R] {w : Who} (n v) :
    OpsAt R (LHeap.access (H := GMem pick) w (.poisonArg n v)) s :=
  access_unsup_ops _ _ rfl

@[semwalk] theorem access_poisonParam_ops [OpsAt.Pre R] [WinR R] {w : Who} (a u x) :
    OpsAt R (LHeap.access (H := GMem pick) w (.poisonParam a u x)) s :=
  access_unsup_ops _ _ rfl

@[semwalk] theorem access_finalize_ops [OpsAt.Pre R] [WinR R] {w : Who} (pr) :
    OpsAt R (LHeap.access (H := GMem pick) w (.finalize pr)) s :=
  access_unsup_ops _ _ rfl
@[semwalk]
theorem getAddrs_ops [OpsAt.Pre R] [WinR R] : OpsAt R (getAddrs (H := GMem pick)) s := by (unfold getAddrs; ctl_walk)
@[semwalk]
theorem memRead_ops [OpsAt.Pre R] [WinR R] {α : Type} (f : Mem → Except Outcome α) :
    OpsAt R (memRead (H := GMem pick) f) s := by (unfold memRead; ctl_walk)
@[semwalk]
theorem memWrite_ops [OpsAt.Pre R] [WinR R] (f) : OpsAt R (memWrite (H := GMem pick) f) s := by
  (unfold memWrite; ctl_walk)
@[semwalk]
theorem stackWrite_ops [OpsAt.Pre R] [WinR R] (f) : OpsAt R (stackWrite (H := GMem pick) f) s := by
  (unfold stackWrite; ctl_walk)
@[semwalk]
theorem liftMem_ops [OpsAt.Pre R] [WinR R] {α : Type} (f : Mem → Except Outcome (α × Mem)) :
    OpsAt R (liftMem (H := GMem pick) f) s := by (unfold liftMem; ctl_walk)
@[semwalk]
theorem callbacksForbidden_ops [OpsAt.Pre R] [WinR R] :
    OpsAt R (callbacksForbidden (H := GMem pick)) s := by
  (unfold callbacksForbidden; ctl_walk)
@[semwalk]
theorem Val.asInt_ops [OpsAt.Pre R] [WinR R] (w v) : OpsAt R (Val.asInt (m := MG (GMem pick)) w v) s := by
  (unfold Val.asInt; ctl_walk)
@[semwalk]
theorem Val.asIntLanes_ops [OpsAt.Pre R] [WinR R] (w v) :
    OpsAt R (Val.asIntLanes (m := MG (GMem pick)) w v) s := by
  (unfold Val.asIntLanes; ctl_walk)
@[semwalk]
theorem Val.asPtr_ops [OpsAt.Pre R] [WinR R] (v) :
    OpsAt R (Val.asPtr (m := MG (GMem pick)) v) s := by (unfold Val.asPtr; ctl_walk)
@[semwalk]
theorem Val.asVec_ops [OpsAt.Pre R] [WinR R] (v) :
    OpsAt R (Val.asVec (m := MG (GMem pick)) v) s := by (unfold Val.asVec; ctl_walk)
@[semwalk]
theorem IBinOp.run_ops [OpsAt.Pre R] [WinR R] (op fl w) (x y : PVal w) :
    OpsAt R (IBinOp.run (m := MG (GMem pick)) op fl x y) s := by (unfold IBinOp.run; ctl_walk)
@[semwalk]
theorem IBinOp.runLanes_ops [OpsAt.Pre R] [WinR R] (op fl w) (xs ys : List (PVal w)) :
    OpsAt R (IBinOp.runLanes (m := MG (GMem pick)) op fl xs ys) s := by
  (unfold IBinOp.runLanes; ctl_walk)
@[semwalk]
theorem PVal.getDefined_ops [OpsAt.Pre R] [WinR R] (why w) (x : PVal w) :
    OpsAt R (PVal.getDefined (m := MG (GMem pick)) why x) s := by (unfold PVal.getDefined; ctl_walk)
@[semwalk]
theorem Val.binOp_ops [OpsAt.Pre R] [WinR R] (op fl w a b) :
    OpsAt R (Val.binOp (m := MG (GMem pick)) op fl w a b) s := by
  (unfold Val.binOp; ctl_walk)
@[semwalk]
theorem Val.icmp_ops [OpsAt.Pre R] [WinR R] (p sg w a b) :
    OpsAt R (Val.icmp (m := MG (GMem pick)) p sg w a b) s := by
  (unfold Val.icmp; ctl_walk)
@[semwalk]
theorem Val.cast_ops [OpsAt.Pre R] [WinR R] (op fl w v a) :
    OpsAt R (Val.cast (m := MG (GMem pick)) op fl w v a) s := by
  (unfold Val.cast; ctl_walk)
@[semwalk]
theorem Val.select1_ops [OpsAt.Pre R] [WinR R] (t c a b) :
    OpsAt R (Val.select1 (m := MG (GMem pick)) t c a b) s := by
  (unfold Val.select1; ctl_walk)
@[semwalk]
theorem Val.select_ops [OpsAt.Pre R] [WinR R] (t c a b) :
    OpsAt R (Val.select (m := MG (GMem pick)) t c a b) s := by
  (unfold Val.select; ctl_walk)
@[semwalk]
theorem Val.asCond_ops [OpsAt.Pre R] [WinR R] (w why c) :
    OpsAt R (Val.asCond (m := MG (GMem pick)) w why c) s := by
  (unfold Val.asCond; ctl_walk)
@[semwalk]
theorem HeapReg.freeNote_ops [OpsAt.Pre R] [WinR R] (fs) : OpsAt R (HeapReg.freeNote (H := GMem pick) fs) s :=
  OpsAt.pure ()
@[semwalk]
theorem HeapReg.envNote_ops [OpsAt.Pre R] [WinR R] (sy b a) :
    OpsAt R (HeapReg.envNote (H := GMem pick) sy b a) s :=
  OpsAt.pure ()
@[semwalk]
theorem checkFree_ops [OpsAt.Pre R] [WinR R] (b via fam) : OpsAt R (checkFree (H := GMem pick) b via fam) s := by
  (unfold checkFree; ctl_walk)
@[semwalk]
theorem checkStackFree_ops [OpsAt.Pre R] [WinR R] (bs note) :
    OpsAt R (checkStackFree (H := GMem pick) bs note) s := by
  (unfold checkStackFree; ctl_walk)
@[semwalk]
theorem poisonInits_ops [OpsAt.Pre R] [WinR R] (z) : OpsAt R (poisonInits (H := GMem pick) z) s := by
  (unfold poisonInits; ctl_walk)
@[semwalk]
theorem Val.asAgg_ops [OpsAt.Pre R] [WinR R] (x) :
    OpsAt R (Val.asAgg (m := MG (GMem pick)) x) s := by (unfold Val.asAgg; ctl_walk)
@[semwalk]
theorem Val.asBytes_ops [OpsAt.Pre R] [WinR R] (x) :
    OpsAt R (Val.asBytes (m := MG (GMem pick)) x) s := by (unfold Val.asBytes; ctl_walk)
@[semwalk]
theorem Val.extractElement_ops [OpsAt.Pre R] [WinR R] (vt w v idx) :
    OpsAt R (Val.extractElement (m := MG (GMem pick)) vt w v idx) s := by
  (unfold Val.extractElement; ctl_walk)
@[semwalk]
theorem Val.insertElement_ops [OpsAt.Pre R] [WinR R] (vt w v e idx) :
    OpsAt R (Val.insertElement (m := MG (GMem pick)) vt w v e idx) s := by
  (unfold Val.insertElement; ctl_walk)
@[semwalk]
theorem Val.shuffle_ops [OpsAt.Pre R] [WinR R] (t v₁ v₂ mask) :
    OpsAt R (Val.shuffle (m := MG (GMem pick)) t v₁ v₂ mask) s := by (unfold Val.shuffle; ctl_walk)
@[semwalk]
theorem Val.extractValue_ops [OpsAt.Pre R] [WinR R] (a0 a1) :
    OpsAt R (Val.extractValue (m := MG (GMem pick)) a0 a1) s := by
  induction a1 generalizing a0 s with
  | nil => (unfold Val.extractValue; ctl_walk)
  | cons i is ih => (unfold Val.extractValue; ctl_walk)
@[semwalk]
theorem Val.insertValue_ops [OpsAt.Pre R] [WinR R] (a0 a1 a2) :
    OpsAt R (Val.insertValue (m := MG (GMem pick)) a0 a1 a2) s := by
  induction a2 generalizing a0 s with
  | nil => (unfold Val.insertValue; ctl_walk)
  | cons i is ih => (unfold Val.insertValue; ctl_walk)
@[semwalk]
theorem gepWalk_ops [OpsAt.Pre R] [WinR R] (a0 a1) : OpsAt R (gepWalk (H := GMem pick) a0 a1) s := by
  induction a1 generalizing a0 s with
  | nil => (unfold gepWalk; ctl_walk)
  | cons i is ih => cases a0 <;> (unfold gepWalk; ctl_walk)
@[semwalk]
theorem gepTerms_ops [OpsAt.Pre R] [WinR R] (srcTy x) :
    OpsAt R (gepTerms (H := GMem pick) srcTy x) s := by (unfold gepTerms; ctl_walk)
@[semwalk]
theorem blockSize?_ops [OpsAt.Pre R] [WinR R] (b) :
    OpsAt R (blockSize? (H := GMem pick) b) s := by (unfold blockSize?; ctl_walk)
@[semwalk]
theorem blockAddr?_ops [OpsAt.Pre R] [WinR R] (b) :
    OpsAt R (blockAddr? (H := GMem pick) b) s := by (unfold blockAddr?; ctl_walk)
@[semwalk]
theorem gep_ops [OpsAt.Pre R] [WinR R] (fl srcTy base idxs as) :
    OpsAt R (gep (H := GMem pick) fl srcTy base idxs as) s := by
  -- Each `if` whole (`ite_of`) before any `split`: the walk inlines the body's `let`s, and a
  -- `split` of an `if` rewrites the whole goal.
  unfold gep
  repeat' (first | semwalk_step | (refine OpsAt.ite_of ?_ ?_) | assumption | split | (dsimp only))
  all_goals ctl_walk
@[semwalk]
theorem Val.bitLanes_ops [OpsAt.Pre R] [WinR R] (w x) :
    OpsAt R (Val.bitLanes (H := GMem pick) w x) s := by (unfold Val.bitLanes; ctl_walk)
@[semwalk]
theorem Byte.resolveR_ops [OpsAt.Pre R] [WinR R] (b) :
    OpsAt R (Byte.resolveR (H := GMem pick) b) s := by (unfold Byte.resolveR; ctl_walk)
@[semwalk]
theorem Bytes.resolveR_ops [OpsAt.Pre R] [WinR R] (bs) :
    OpsAt R (Bytes.resolveR (H := GMem pick) bs) s := by (unfold Bytes.resolveR; ctl_walk)
@[semwalk]
theorem Bytes.castR_ops [OpsAt.Pre R] [WinR R] (t bs) :
    OpsAt R (Bytes.castR (H := GMem pick) t bs) s := by (unfold Bytes.castR; ctl_walk)
@[semwalk]
theorem bitcastLanesVal_ops [OpsAt.Pre R] [WinR R] (src dst v) :
    OpsAt R (bitcastLanesVal (H := GMem pick) src dst v) s := by (unfold bitcastLanesVal; ctl_walk)
@[semwalk]
theorem bitcastVal_ops [OpsAt.Pre R] [WinR R] (src dst v) :
    OpsAt R (bitcastVal (H := GMem pick) src dst v) s := by (unfold bitcastVal; ctl_walk)
@[semwalk]
theorem checkR_ops [OpsAt.Pre R] [WinR R] (p n a acc) :
    OpsAt R (checkR (H := GMem pick) p n a acc) s := by (unfold checkR; ctl_walk)
@[semwalk]
theorem exposeR_ops [OpsAt.Pre R] [WinR R] (q) :
    OpsAt R (exposeR (H := GMem pick) q) s := by (unfold exposeR; ctl_walk)
@[semwalk]
theorem PPtr.fixedR_ops [OpsAt.Pre R] [WinR R] (p) :
    OpsAt R (PPtr.fixedR (H := GMem pick) p) s := by (unfold PPtr.fixedR; ctl_walk)
@[semwalk]
theorem PPtr.castR_ops [OpsAt.Pre R] [WinR R] (d p) :
    OpsAt R (PPtr.castR (H := GMem pick) d p) s := by (unfold PPtr.castR; ctl_walk)
@[semwalk]
theorem PPtr.addrR_ops [OpsAt.Pre R] [WinR R] (p) :
    OpsAt R (PPtr.addrR (H := GMem pick) p) s := by (unfold PPtr.addrR; ctl_walk)
@[semwalk]
theorem PPtr.toIntR_ops [OpsAt.Pre R] [WinR R] (b p) :
    OpsAt R (PPtr.toIntR (H := GMem pick) b p) s := by (unfold PPtr.toIntR; ctl_walk)
@[semwalk]
theorem PPtr.stampR_ops [OpsAt.Pre R] [WinR R] (p) :
    OpsAt R (PPtr.stampR (H := GMem pick) p) s := by (unfold PPtr.stampR; ctl_walk)
@[semwalk]
theorem castVal_ops [OpsAt.Pre R] [WinR R] (op fl src dst v) :
    OpsAt R (castVal (H := GMem pick) op fl src dst v) s := by (unfold castVal; ctl_walk)
@[semwalk]
theorem Val.asIdx_ops [OpsAt.Pre R] [WinR R] (x) :
    OpsAt R (Val.asIdx (H := GMem pick) x) s := by (unfold Val.asIdx; ctl_walk)
@[semwalk]
theorem addrOf_ops [OpsAt.Pre R] [WinR R] (what x) :
    OpsAt R (addrOf (H := GMem pick) what x) s := by (unfold addrOf; ctl_walk)
@[semwalk]
theorem provRes_ops [OpsAt.Pre R] [WinR R] (ρ sl v) :
    OpsAt R (provRes (H := GMem pick) ρ sl v) s := by (unfold provRes; ctl_walk)
mutual
theorem Const_eval_ops [OpsAt.Pre R] [WinR R] :
    (c : Const) → ∀ s : StG (GMem pick), OpsAt R (Const.eval (H := GMem pick) c) s
  | .vec _ cs => fun s => by
    have := Const_evalList_ops cs; unfold Const.eval; ctl_walk
  | .arr _ cs => fun s => by
    have := Const_evalList_ops cs; unfold Const.eval; ctl_walk
  | .struct _ cs => fun s => by
    have := Const_evalList_ops cs; unfold Const.eval; ctl_walk
  | .bin _ _ _ a b => fun s => by
    have := Const_eval_ops a; have := Const_eval_ops b
    unfold Const.eval; ctl_walk
  | .cast _ _ _ _ c => fun s => by
    have := Const_eval_ops c; unfold Const.eval; ctl_walk
  | .gep _ _ b cs => fun s => by
    have := Const_eval_ops b; have := Const_evalList_ops cs
    unfold Const.eval; ctl_walk
  | .int .. | .poison _ | .undef _ | .null _ | .zero _ | .global .. | .func _ | .extern _
  | .blockaddr .. => fun s => by unfold Const.eval; ctl_walk
theorem Const_evalList_ops [OpsAt.Pre R] [WinR R] :
    (cs : List Const) → ∀ s : StG (GMem pick), OpsAt R (Const.evalList (H := GMem pick) cs) s
  | [] => fun s => by unfold Const.evalList; ctl_walk
  | c :: cs => fun s => by
    have := Const_eval_ops c; have := Const_evalList_ops cs
    unfold Const.evalList; ctl_walk
end
@[semwalk]
theorem Const.eval_ops [OpsAt.Pre R] [WinR R] (c : Const) :
    OpsAt R (Const.eval (H := GMem pick) c) s := Const_eval_ops c s
@[semwalk]
theorem Const.evalList_ops [OpsAt.Pre R] [WinR R] (cs : List Const) :
    OpsAt R (Const.evalList (H := GMem pick) cs) s := Const_evalList_ops cs s

@[semwalk]
theorem Opd.eval_ops [OpsAt.Pre R] [WinR R] (ρ x) :
    OpsAt R (Opd.eval (H := GMem pick) ρ x) s := by (unfold Opd.eval; ctl_walk)
@[semwalk]
theorem Opd.evalList_ops [OpsAt.Pre R] [WinR R] (ρ os) :
    OpsAt R (Opd.evalList (H := GMem pick) ρ os) s := by (unfold Opd.evalList; ctl_walk)
@[semwalk]
theorem PPtr.resolveR_ops [OpsAt.Pre R] [WinR R] (p n al c) :
    OpsAt R (PPtr.resolveR (H := GMem pick) p n al c) s := by (unfold PPtr.resolveR; ctl_walk)
@[semwalk]
theorem PPtr.resolveP_ops [OpsAt.Pre R] [WinR R] (p n c) :
    OpsAt R (PPtr.resolveP (H := GMem pick) p n c) s := by (unfold PPtr.resolveP; ctl_walk)
@[semwalk]
theorem ptrIcmp_ops [OpsAt.Pre R] [WinR R] (p samesign a b) :
    OpsAt R (ptrIcmp (H := GMem pick) p samesign a b) s := by (unfold ptrIcmp; ctl_walk)
@[semwalk]
theorem cmpxchgCapture_ops [OpsAt.Pre R] [WinR R] (t c r) :
    OpsAt R (cmpxchgCapture (H := GMem pick) t c r) s := by (unfold cmpxchgCapture; ctl_walk)
@[semwalk]
theorem icmpVal_ops [OpsAt.Pre R] [WinR R] (p samesign t a b) :
    OpsAt R (icmpVal (H := GMem pick) p samesign t a b) s := by (unfold icmpVal; ctl_walk)
@[semwalk]
theorem chooseInts_ops [OpsAt.Pre R] [WinR R] (n : Nat) : OpsAt R (chooseInts (H := GMem pick) n) s := by
  induction n generalizing s with
  | zero => (unfold chooseInts; ctl_walk)
  | succ n ih => (unfold chooseInts; ctl_walk)
@[semwalk]
theorem freezeVal_ops [OpsAt.Pre R] [WinR R] (v) :
    OpsAt R (freezeVal (H := GMem pick) v) s := by (unfold freezeVal; ctl_walk)
@[semwalk]
theorem ValMd.applyLeaf_ops [OpsAt.Pre R] [WinR R] (md x) :
    OpsAt R (ValMd.applyLeaf (H := GMem pick) md x) s := by (unfold ValMd.applyLeaf; ctl_walk)
@[semwalk]
theorem ValMd.apply_ops [OpsAt.Pre R] [WinR R] (md v) :
    OpsAt R (ValMd.apply (H := GMem pick) md v) s := by (unfold ValMd.apply; ctl_walk)
@[semwalk]
theorem ValMd.applyPoison_ops [OpsAt.Pre R] [WinR R] (md v) :
    OpsAt R (ValMd.applyPoison (H := GMem pick) md v) s := by (unfold ValMd.applyPoison; ctl_walk)
@[semwalk]
theorem bitextractVal_ops [OpsAt.Pre R] [WinR R] (t src off) :
    OpsAt R (bitextractVal (H := GMem pick) t src off) s := by (unfold bitextractVal; ctl_walk)
@[semwalk]
theorem bitinsertVal_ops [OpsAt.Pre R] [WinR R] (bt t base v off) :
    OpsAt R (bitinsertVal (H := GMem pick) bt t base v off) s := by (unfold bitinsertVal; ctl_walk)
@[semwalk]
theorem Module.func?_ops [OpsAt.Pre R] [WinR R] (m f) :
    OpsAt R (Module.func? (H := GMem pick) m f) s := by unfold Module.func?; ctl_walk
@[semwalk]
theorem Func.block?_ops [OpsAt.Pre R] [WinR R] (fn l) :
    OpsAt R (Func.block? (H := GMem pick) fn l) s := by unfold Func.block?; ctl_walk
@[semwalk]
theorem takeJump_ops [OpsAt.Pre R] [WinR R] (fn fr ρ vis pu j) :
    OpsAt R (takeJump (H := GMem pick) fn fr ρ vis pu j) s := by unfold takeJump; ctl_walk

@[semwalk]
theorem Module.decl?_ops [OpsAt.Pre R] [WinR R] (m d) :
    OpsAt R (Module.decl? (H := GMem pick) m d) s := by (unfold Module.decl?; ctl_walk)
@[semwalk]
theorem checkDerefBytes_ops [OpsAt.Pre R] [WinR R] (what attr p n) :
    OpsAt R (checkDerefBytes (H := GMem pick) what attr p n) s := by
  (unfold checkDerefBytes; ctl_walk)
@[semwalk]
theorem checkAttrs_ops [OpsAt.Pre R] [WinR R] (what a v) :
    OpsAt R (checkAttrs (H := GMem pick) what a v) s := by (unfold checkAttrs; ctl_walk)
@[semwalk]
theorem checkDeref_ops [OpsAt.Pre R] [WinR R] (what deref orNull v as pend) :
    OpsAt R (checkDeref (H := GMem pick) what deref orNull v as pend) s := by
  (unfold checkDeref; ctl_walk)
@[semwalk]
theorem checkAttrsAll_ops [OpsAt.Pre R] [WinR R] (what as md v pend) :
    OpsAt R (checkAttrsAll (H := GMem pick) what as md v pend) s := by (unfold checkAttrsAll; ctl_walk)
@[semwalk]
theorem poisonArg_ops [OpsAt.Pre R] [WinR R] (n v) :
    OpsAt R (poisonArg (H := GMem pick) n v) s := by (unfold poisonArg; ctl_walk)
@[semwalk]
theorem poisonParam_ops [OpsAt.Pre R] [WinR R] (a unwind x) :
    OpsAt R (poisonParam (H := GMem pick) a unwind x) s := by (unfold poisonParam; ctl_walk)
@[semwalk]
theorem poisonRecorded_ops [OpsAt.Pre R] [WinR R] (i a unwind x) :
    OpsAt R (poisonRecorded (H := GMem pick) i a unwind x) s := by (unfold poisonRecorded; ctl_walk)
@[semwalk]
theorem freeCopy_ops [OpsAt.Pre R] [WinR R] (v) :
    OpsAt R (freeCopy (H := GMem pick) v) s := by (unfold freeCopy; ctl_walk)
@[semwalk]
theorem poisonDead_ops [OpsAt.Pre R] [WinR R] (a unwind x) :
    OpsAt R (poisonDead (H := GMem pick) a unwind x) s := by (unfold poisonDead; ctl_walk)
@[semwalk]
theorem argAtExit_ops [OpsAt.Pre R] [WinR R] (a unwind x) :
    OpsAt R (argAtExit (H := GMem pick) a unwind x) s := by (unfold argAtExit; ctl_walk)
@[semwalk]
theorem codeTy_ops [OpsAt.Pre R] [WinR R] (m x) :
    OpsAt R (codeTy (H := GMem pick) m x) s := by (unfold codeTy; ctl_walk)
@[semwalk]
theorem Callee.resolve_ops [OpsAt.Pre R] [WinR R] (m ρ fty callee) :
    OpsAt R (Callee.resolve (H := GMem pick) m ρ fty callee) s := by (unfold Callee.resolve; ctl_walk)
@[semwalk]
theorem Code.paramAttrs_ops [OpsAt.Pre R] [WinR R] (m x) :
    OpsAt R (Code.paramAttrs (H := GMem pick) m x) s := by (unfold Code.paramAttrs; ctl_walk)
@[semwalk]
theorem Code.retAttrs_ops [OpsAt.Pre R] [WinR R] (m x) :
    OpsAt R (Code.retAttrs (H := GMem pick) m x) s := by (unfold Code.retAttrs; ctl_walk)
@[semwalk]
theorem CallTarget.retAttrs_ops [OpsAt.Pre R] [WinR R] (m t) :
    OpsAt R (CallTarget.retAttrs (H := GMem pick) m t) s := by (unfold CallTarget.retAttrs; ctl_walk)
@[semwalk]
theorem raiseRefused_ops [OpsAt.Pre R] [WinR R] (pend xs) : OpsAt R (raiseRefused (H := GMem pick) pend xs) s := by
  induction xs generalizing s with
  | nil => (unfold raiseRefused; ctl_walk)
  | cons x xs ih => cases x <;> (unfold raiseRefused; ctl_walk)
@[semwalk]
theorem chargeCopies_ops [OpsAt.Pre R] [WinR R] (cfg n) : OpsAt R (chargeCopies (H := GMem pick) cfg n) s := by
  (unfold chargeCopies; ctl_walk)
@[semwalk]
theorem releaseCopies_ops [OpsAt.Pre R] [WinR R] (n) : OpsAt R (releaseCopies (H := GMem pick) n) s := by
  (unfold releaseCopies; ctl_walk)
@[semwalk]
theorem checkReturnedArgs_ops [OpsAt.Pre R] [WinR R] (a0 a1 a2 a3) :
    OpsAt R (checkReturnedArgs (H := GMem pick) a0 a1 a2 a3) s := by
  induction a2 generalizing a3 s with
  | nil => (unfold checkReturnedArgs; ctl_walk)
  | cons a as ih => cases a3 <;> (unfold checkReturnedArgs; ctl_walk)
@[semwalk]
theorem callResult_ops [OpsAt.Pre R] [WinR R] (c callee args v late) :
    OpsAt R (callResult (H := GMem pick) c callee args v late) s := by (unfold callResult; ctl_walk)
@[semwalk]
theorem hideByval_ops [OpsAt.Pre R] [WinR R] (fn ρ h) :
    OpsAt R (hideByval (H := GMem pick) fn ρ h) s := by (unfold hideByval; ctl_walk)
@[semwalk]
theorem markNoModRef_ops [OpsAt.Pre R] [WinR R] (h) :
    OpsAt R (markNoModRef (H := GMem pick) h) s := by (unfold markNoModRef; ctl_walk)
@[semwalk]
theorem hideFrame_ops [OpsAt.Pre R] [WinR R] (fn ρ h) :
    OpsAt R (hideFrame (H := GMem pick) fn ρ h) s := by (unfold hideFrame; ctl_walk)
@[semwalk]
theorem vaNoteCall_ops [OpsAt.Pre R] [WinR R] (fty code args) :
    OpsAt R (vaNoteCall (H := GMem pick) fty code args) s := by (unfold vaNoteCall; ctl_walk)
@[semwalk]
theorem vaExit_ops [OpsAt.Pre R] [WinR R] (fn) : OpsAt R (vaExit (H := GMem pick) fn) s := by (unfold vaExit; ctl_walk)

end Leaves

end Infra


section Exact
variable {pick : Pick} {α β : Type} {s : StG (GMem pick)}

theorem kw_quiet {x : MG (GMem pick) α} (h : OpsAt KW x s) : QuietAt x s :=
  fun o l r s₁ hr => let ⟨ops, h1, h2, _⟩ := h o l r s₁ hr; ⟨ops, h1, h2, trivial⟩

theorem liftG_quiet (f : GThread pick → Except Outcome (β × GThread pick)) :
    QuietAt (liftG pick f) s := by
  unfold liftG
  refine OpsAt.get_bind (OpsAt.bind (OpsAt.liftExcept _) fun _ _ _ _ _ =>
    OpsAt.bind (OpsAt.modify rfl trivial) fun _ _ _ _ _ => OpsAt.pure _)

theorem liftG_run {f : GThread pick → Except Outcome (β × GThread pick)} {o : Orc} {v : β}
    {g' : GThread pick} (hf : f s.mem.mem = .ok (v, g')) :
    (liftG pick f).run o s = .ret [] (.ok v, s.setMem { s.mem with mem := g' }) := by
  unfold liftG
  simp only [SemM.run_bind, get_run, T.ret_bind, T.prepend_nil, hf, liftExcept]
  rfl

/-- **A part that keeps the windows' counters, before one with a signature `P` admits**, which sees
the counters kept. -/
theorem sigP_kw_bind {P : List LView → Prop} (hP : ∃ vs, P vs) {x : MG (GMem pick) α}
    {f : α → MG (GMem pick) β} (hx : OpsAt KW x s)
    (hf : ∀ o l v s₁, x.run o s = .ret l (.ok v, s₁) → KW s s₁ → SigP P (f v) s₁) :
    SigP P (x >>= f) s :=
  SigP.quiet_bind hP (fun o l r s₁ h => let ⟨ops, h1, h2, _⟩ := hx o l r s₁ h; ⟨ops, h1, h2, trivial⟩)
    fun o l v s₁ h => hf o l v s₁ h (let ⟨_, _, _, hk⟩ := hx o l _ s₁ h; hk)

theorem issueG_sigP [Who] (mk : Nat → BReq β) {V : List LView}
    (hq : ∀ g c, opsSig [BOp.of (mk g) c] = V) : SigP (· = V) (issueG pick mk) s := by
  unfold issueG
  refine SigP.quiet_bind (P := (· = V)) ⟨V, rfl⟩ (grpNext_ops (R := fun _ _ => True) (pick := pick))
    fun _ _ g _ _ => ?_
  intro o l r s₁ h
  unfold issue at h
  cases h
  exact ⟨_, rfl, ⟨V, rfl, by rw [hq]; exact List.prefix_refl _⟩, fun _ _ => hq _ _⟩

theorem opsSig_fence (md : AccMode) (g : Nat) (x : AccLoc) (c : (BReq.fence md g x).Ch) :
    opsSig [BOp.of (BReq.fence md g x) c] =
      [LView.of (O := Unit) (BAcc.lab (Concurrency.Access.fence (BReq.bm md g x 0, none, none)))].filter
        fun v => !v.isMisc := rfl

@[semwalk] theorem issueG_exitLoc_ops {R : StG (GMem pick) → StG (GMem pick) → Prop}
    [OpsAt.Pre R] [WinR R] [Who] (a : Nat) (v : Bool) :
    OpsAt R (issueG pick fun g => BReq.fence .na g (exitLoc a v)) s :=
  issueG_ops _ fun g c => by
    rw [opsSig_fence]
    cases v <;> rfl

theorem gExit_sigP [Who] (hw : s.mem.mem.wins.headD 0 = 0) :
    SigP (· = if s.mem.mem.fwins.headD 0 = 0 then [] else [.winOut (s.mem.mem.fwins.headD 0)])
      (gExit pick) s := by
  by_cases hfw : s.mem.mem.fwins.headD 0 = 0
  all_goals
    simp only [hfw, ↓reduceIte]
    unfold gExit
    refine SigP.quiet_bind (by exact ⟨_, rfl⟩) (liftG_quiet _) fun o l top s₁ h => ?_
    rw [liftG_run rfl] at h
    cases h
    refine SigP.quiet_bind (by exact ⟨_, rfl⟩) (liftG_quiet _) fun o l w s₂ h => ?_
    rw [liftG_run rfl] at h
    cases h
    simp only [StG.setMem, hw, ne_eq, not_true_eq_false, ↓reduceIte]
    refine SigP.quiet_bind (by exact ⟨_, rfl⟩) (liftG_quiet _) fun o l fw s₄ h => ?_
    rw [liftG_run rfl] at h
    cases h
    simp only [StG.setMem, hfw, not_true_eq_false, not_false_eq_true, ↓reduceIte]
    first
    | exact SigP.of_quiet (by split <;> ctl_walk)
    | refine SigP.bind_quiet (issueG_sigP _ fun g c => ?_) fun _ _ _ _ _ => ?_
      · rw [opsSig_fence]
        simp [LView.of, BAcc.lab, Concurrency.Access.lab, Lab.mapMd, LView.isMisc,
          fnWinEntryOfLoc, fnWinExitLoc, fnWinExitOfLoc]
      · split <;> ctl_walk


/-- The views a frame's return emits from `s`: its window's exit, unless the top of `fwins` is `0`. -/
def Vw (s : StG (GMem pick)) : List LView :=
  if s.mem.mem.fwins.headD 0 = 0 then [] else [.winOut (s.mem.mem.fwins.headD 0)]

theorem sigP_map {P : List LView → Prop} {x : MG (GMem pick) α} {g : α → β} (h : SigP P x s) :
    SigP P (g <$> x) s := by
  rw [map_eq_pure_bind]
  exact SigP.bind_quiet h fun _ _ _ _ _ => OpsAt.pure _

theorem access_actExit_sigP {w : Who} (hw : s.mem.mem.wins.headD 0 = 0) :
    SigP (· = Vw s) (LHeap.access (H := GMem pick) w .actExit) s := by
  rw [access_gmem]
  unfold gOrdered gRoots
  refine SigP.bind_quiet ?_ fun _ _ _ _ _ => ?_
  · refine SigP.quiet_bind (by exact ⟨_, rfl⟩) gGrp_ops fun o l g s₁ h => ?_
    rw [show (gGrp pick).run o s = .ret [] (.ok s.mem.mem.grp, s) from rfl] at h
    cases h
    exact SigP.bind_quiet (gExit_sigP hw) fun _ _ _ _ _ =>
      OpsAt.bind gGrp_ops fun _ _ _ _ _ => OpsAt.bind gRootMarks_nil_ops fun _ _ _ _ _ =>
        OpsAt.pure _
  · refine OpsAt.bind ?_ fun _ _ _ _ _ => OpsAt.pure _
    unfold LogHeap.ordered
    refine OpsAt.get_bind ?_
    split
    · exact unsupported_ops _
    · exact OpsAt.pure _

@[semwalk] theorem liftG_quiet' (f : GThread pick → Except Outcome (β × GThread pick)) :
    QuietAt (liftG pick f) s := liftG_quiet f

@[semwalk] theorem kAccess_quiet [Who] (r : CReq β) : QuietAt (kAccess pick r) s := liftG_quiet _

@[semwalk] theorem access_popFrame_quiet {w : Who} :
    QuietAt (LHeap.access (H := GMem pick) w .popFrame) s := by
  refine access_ops _ (fun s => ?_) fun _ _ => rfl
  show QuietAt (gPop pick _) s
  unfold gPop
  ctl_walk

theorem exitParams_pure {fin unwind : Bool} {arg : Nat → Option Val} [Who] :
    ∀ (as : List ParamAttrs) (i : Nat), (∀ a ∈ as, a.rooted { noaliasExact := true } = false) →
      (exitParams (H := GMem pick) fin unwind arg as i : MG (GMem pick) Unit) = pure ()
  | [], _, _ => by unfold exitParams; rfl
  | a :: as, i, h => by
    have ha := h a (List.mem_cons_self ..)
    have hr := exitParams_pure (fin := fin) (unwind := unwind) (arg := arg) as (i + 1)
      fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp only [ParamAttrs.rooted, Bool.or_eq_false_iff] at ha
    unfold exitParams
    simp [ha, hr]

theorem leave_sigP [Who] {fn : Func} {ρ : Env} {v : Val} (hw : s.mem.mem.wins.headD 0 = 0)
    (hex : ∀ a ∈ fn.paramAttrs, a.rooted { noaliasExact := true } = false) :
    SigP (· = Vw s) (leave (H := GMem pick) fn ρ (.ret v)) s := by
  simp only [leave]
  refine sigP_kw_bind (by exact ⟨_, rfl⟩) (by ctl_walk) fun _ _ _ s₁ _ k₁ => ?_
  split
  · refine SigP.quiet_bind (by exact ⟨_, rfl⟩) (ub_ops _) fun _ _ _ _ h => ?_
    cases h
  refine sigP_kw_bind (by exact ⟨_, rfl⟩) (by rw [exitParams_pure _ _ hex]; exact OpsAt.pure _)
    fun _ _ _ s₃ _ k₃ => ?_
  refine sigP_kw_bind (by exact ⟨_, rfl⟩) (by ctl_walk) fun _ _ _ s₄ _ k₄ => ?_
  have hk : KW s s₄ := OpsAt.Pre.trans (OpsAt.Pre.trans k₁ k₃) k₄
  obtain ⟨-, hf, hwn⟩ := hk
  have hV : Vw s₄ = Vw s := by unfold Vw; rw [hf]
  unfold popFrame
  simp only [bind_assoc]
  refine (SigP.bind_quiet (access_actExit_sigP (by rw [hwn]; exact hw)) fun _ _ _ _ _ => ?_).mono
    fun vs hv => by rw [hv, hV]
  ctl_walk

/-! ### The entry of a defined function -/

/-- The count of windows kept. -/
def KN (s s₁ : StG (GMem pick)) : Prop := s₁.mem.mem.nwin = s.mem.mem.nwin

instance : OpsAt.Pre (pick := pick) KN := ⟨fun _ => rfl, fun h₁ h₂ => h₂.trans h₁, fun _ _ => rfl⟩
instance : WinR (pick := pick) KN := ⟨fun _ _ h _ _ => h⟩

/-- The count of windows and the activations kept. -/
def KNA (s s₁ : StG (GMem pick)) : Prop := s₁.mem.mem.nwin = s.mem.mem.nwin ∧ s₁.acts = s.acts

instance : OpsAt.Pre (pick := pick) KNA :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun ⟨a, b⟩ ⟨c, d⟩ => ⟨c.trans a, d.trans b⟩, fun _ _ => ⟨rfl, rfl⟩⟩

theorem sigP_r_bind {R : StG (GMem pick) → StG (GMem pick) → Prop} {P : List LView → Prop}
    (hP : ∃ vs, P vs) {x : MG (GMem pick) α} {f : α → MG (GMem pick) β} (hx : OpsAt R x s)
    (hf : ∀ o l v s₁, x.run o s = .ret l (.ok v, s₁) → R s s₁ → SigP P (f v) s₁) :
    SigP P (x >>= f) s :=
  SigP.quiet_bind hP (fun o l r s₁ h => let ⟨ops, h1, h2, _⟩ := hx o l r s₁ h; ⟨ops, h1, h2, trivial⟩)
    fun o l v s₁ h => hf o l v s₁ h (let ⟨_, _, _, hk⟩ := hx o l _ s₁ h; hk)

theorem sigP_bind_quiet_r {P : List LView → Prop} {Q : StG (GMem pick) → Prop}
    {x : MG (GMem pick) α} {f : α → MG (GMem pick) β} (hx : SigP P x s)
    (hr : ∀ o l v s₁, x.run o s = .ret l (.ok v, s₁) → Q s₁) (hf : ∀ v s₁, Q s₁ → QuietAt (f v) s₁) :
    SigP P (x >>= f) s :=
  SigP.bind_quiet hx fun o l v s₁ h => hf v s₁ (hr o l v s₁ h)

theorem sigP_modify_bind {P : List LView → Prop} {g : StG (GMem pick) → StG (GMem pick)}
    {k : PUnit → MG (GMem pick) β} (hl : (g s).mem.log = s.mem.log) (h : SigP P (k ⟨⟩) (g s)) :
    SigP P (modify g >>= k) s := by
  intro o l r s₁ hr
  rw [SemM.run_bind, SemM.run_modify] at hr
  simp only [T.ret_bind, T.prepend_nil] at hr
  obtain ⟨ops, h1, h2, h3⟩ := h o l r s₁ hr
  exact ⟨ops, by rw [h1, hl], h2, h3⟩

theorem grpNext_kna [Who] : OpsAt KNA (grpNext pick) s := by
  unfold grpNext; semwalk (disch := first | rfl | exact ⟨rfl, rfl⟩)

theorem issueG_kna [Who] (mk : Nat → BReq β) (hq : ∀ g c, opsSig [BOp.of (mk g) c] = []) :
    OpsAt KNA (issueG pick mk) s := by
  unfold issueG
  refine OpsAt.bind grpNext_kna fun _ _ g _ _ => ?_
  intro o l r s₁ h
  unfold issue at h
  cases h
  exact ⟨_, rfl, hq _ _, rfl, rfl⟩

theorem issueG_keeps [Who] {mk : Nat → BReq β} {o : Orc} {l : List Event} {r : Except Outcome β}
    {s₁ : StG (GMem pick)} (h : (issueG pick mk).run o s = .ret l (r, s₁)) : s₁.acts = s.acts := by
  unfold issueG grpNext issue at h
  cases h
  rfl

theorem liftG_kn (f : GThread pick → Except Outcome (β × GThread pick))
    (hf : ∀ g v g', f g = .ok (v, g') → g'.nwin = g.nwin) : OpsAt KN (liftG pick f) s := by
  unfold liftG
  refine OpsAt.get_bind (OpsAt.bind (OpsAt.liftExcept _) fun o l r s₁ h => ?_)
  cases hfs : f s.mem.mem with
  | error e => rw [hfs] at h; cases h
  | ok p =>
    obtain ⟨v, g'⟩ := p
    rw [hfs] at h
    cases h
    exact OpsAt.bind (OpsAt.modify rfl (hf _ _ _ hfs)) fun _ _ _ _ _ => OpsAt.pure _

theorem liftG_kna (f : GThread pick → Except Outcome (β × GThread pick))
    (hf : ∀ g v g', f g = .ok (v, g') → g'.nwin = g.nwin) : OpsAt KNA (liftG pick f) s := by
  unfold liftG
  refine OpsAt.get_bind (OpsAt.bind (OpsAt.liftExcept _) fun o l r s₁ h => ?_)
  cases hfs : f s.mem.mem with
  | error e => rw [hfs] at h; cases h
  | ok p =>
    obtain ⟨v, g'⟩ := p
    rw [hfs] at h
    cases h
    exact OpsAt.bind (OpsAt.modify rfl ⟨hf _ _ _ hfs, rfl⟩) fun _ _ _ _ _ => OpsAt.pure _

theorem access_sigP {w : Who} {P : List LView → Prop} (hP : ∃ vs, P vs) (r : CReq β)
    (hk : SigP P (gAccess pick r) s) (hrm : ∀ a b, r.rootMarks a b = []) :
    SigP P (LHeap.access (H := GMem pick) w r) s := by
  rw [access_gmem]
  unfold gOrdered gRoots
  refine SigP.bind_quiet ?_ fun _ _ _ _ _ => ?_
  · refine SigP.quiet_bind hP gGrp_ops fun o l g s₁ h => ?_
    rw [show (gGrp pick).run o s = .ret [] (.ok s.mem.mem.grp, s) from rfl] at h
    cases h
    refine SigP.bind_quiet hk fun _ _ _ _ _ => OpsAt.bind gGrp_ops fun _ _ _ _ _ => ?_
    rw [hrm]
    exact OpsAt.bind gRootMarks_nil_ops fun _ _ _ _ _ => OpsAt.pure _
  · refine OpsAt.bind ?_ fun _ _ _ _ _ => OpsAt.pure _
    unfold LogHeap.ordered
    refine OpsAt.get_bind ?_
    split
    · exact unsupported_ops _
    · exact OpsAt.pure _

theorem access_actMark_kn {w : Who} (nf : Bool) :
    OpsAt KN (LHeap.access (H := GMem pick) w (.actMark nf)) s := by
  refine access_ops _ (fun s => ?_) fun _ _ => rfl
  show OpsAt KN (gEnter pick _ nf) s
  simp only [gEnter]
  refine OpsAt.bind (kAccess_ops _ (gOwn_same fun _ => ⟨_, rfl⟩)) fun _ _ _ _ _ => ?_
  split
  · exact OpsAt.bind (liftG_kn _ fun _ _ _ e => by
      simp only [Except.ok.injEq, Prod.mk.injEq] at e
      obtain ⟨-, rfl⟩ := e
      rfl) fun _ _ _ _ _ => OpsAt.bind (issueG_ops _ fun _ _ => by rw [opsSig_fence]; rfl)
        fun _ _ _ _ _ => OpsAt.pure _
  · exact OpsAt.bind (liftG_kn _ fun _ _ _ e => by
      simp only [Except.ok.injEq, Prod.mk.injEq] at e
      obtain ⟨-, rfl⟩ := e
      rfl) fun _ _ _ _ _ => OpsAt.pure _

theorem enterActive_kn [Who] (m : Module) (f : FnId) :
    OpsAt KN (enterActive (H := GMem pick) m f) s := by
  unfold enterActive
  exact OpsAt.get_bind (OpsAt.bind (OpsAt.forIn (fun _ _ _ => by ctl_walk) _ _)
    fun _ _ _ _ _ => OpsAt.modify rfl rfl)

theorem gPush_sigP [Who] {cfg : SemCfg} {f : FnId} {N : Nat} (hN : s.mem.mem.nwin = N)
    (hid : ((s.acts.head?).getD {}).id = 0) :
    SigP (· = [.winIn (N + 1) f]) (gPush pick (.pushFrame cfg f)) s := by
  simp only [gPush]
  refine sigP_r_bind (R := KNA) (by exact ⟨_, rfl⟩) (liftG_kna _ fun g v g' e => ?_)
    fun _ _ _ s₁ _ k₁ => ?_
  · cases hp : g.mem.pushFrameB cfg f with
    | error => simp [gOwn, hp, Except.map] at e
    | ok mm =>
      simp only [gOwn, hp, Except.map, Except.ok.injEq, Prod.mk.injEq] at e
      obtain ⟨-, rfl⟩ := e
      rfl
  refine sigP_r_bind (R := KNA) (by exact ⟨_, rfl⟩) (liftG_kna _ fun g v g' e => by
    simp only [Except.ok.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    rfl) fun _ _ _ s₂ _ k₂ => ?_
  refine sigP_r_bind (R := KNA) (by exact ⟨_, rfl⟩)
    (by unfold gRd; exact OpsAt.get_bind (OpsAt.pure _)) fun _ _ _ s₃ _ k₃ => ?_
  refine sigP_r_bind (R := KNA) (by exact ⟨_, rfl⟩) (OpsAt.forIn (fun _ _ _ => OpsAt.bind
    (issueG_kna _ fun _ _ => opsSig_write_rec (Nat.le_succ _)) fun _ _ _ _ _ => OpsAt.pure _) _ _)
    fun _ _ _ s₄ _ k₄ => ?_
  obtain ⟨hn4, ha4⟩ : KNA s s₄ := OpsAt.Pre.trans (OpsAt.Pre.trans (OpsAt.Pre.trans k₁ k₂) k₃) k₄
  refine SigP.quiet_bind (by exact ⟨_, rfl⟩) (liftG_quiet _) fun o l w s₅ h => ?_
  rw [liftG_run rfl] at h
  cases h
  refine sigP_bind_quiet_r (Q := fun s' => ((s'.acts.head?).getD {}).id = 0)
    ((issueG_sigP (V := [LView.winIn (s₄.mem.mem.nwin + 1) f]) _ fun g c => ?_).mono
      fun vs hv => ?_) (fun o l v s₆ h => ?_) fun v s₆ hq => ?_
  · rw [opsSig_fence]
    simp [LView.of, BAcc.lab, Concurrency.Access.lab, Lab.mapMd, LView.isMisc]
  · rw [hv, hn4, hN]
  · rw [issueG_keeps h]
    show ((s₄.acts.head?).getD {}).id = 0
    rw [ha4]
    exact hid
  · unfold gTopAct
    refine OpsAt.bind (OpsAt.get_bind (OpsAt.pure _)) fun o l act s₇ h => ?_
    cases h
    split
    · rename_i h0
      exact absurd hq h0
    · exact OpsAt.pure _

theorem rooted_default {a : ParamAttrs} (h : a.rooted { noaliasExact := true } = false) :
    a.rooted {} = false := by
  simp only [ParamAttrs.rooted, Bool.or_eq_false_iff] at h ⊢
  simp_all

/-- `Access.join` below a meet: a right below `e` and one below `f` meet below `e`'s and `f`'s meet. -/
theorem access_join_meet {a b e f : Access} (h1 : a.join e = e) (h2 : b.join f = f) :
    (a.meet b).join (e.meet f) = e.meet f := by
  revert h1 h2
  cases a <;> cases b <;> cases e <;> cases f <;> decide

/-- **Two `memory(...)` that do not tell `argmem` apart meet in one that does not**
(`MemEffects.splitsArgmem`: `argmem` has the right of `other`, whatever `errnomem` is). -/
theorem splitsArgmem_meet {a b : FnAttrs} (ha : a.mem.splitsArgmem = false)
    (hb : b.mem.splitsArgmem = false) : (a.meet b).mem.rootKinds false = false := by
  simp only [MemEffects.splitsArgmem, MemEffects.rootKinds_false, bne_eq_false_iff_eq] at ha hb ⊢
  show a.mem.argmem.meet b.mem.argmem = a.mem.other.meet b.mem.other
  rw [ha, hb]

/-- An element of the second of two related lists has a related element in the first. -/
theorem lrel_mem {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β} {b : β}, LRel R as bs → b ∈ bs → ∃ a ∈ as, R a b
  | [], [], _, _, hb => by cases hb
  | [], _ :: _, _, h, _ => h.elim
  | _ :: _, [], _, _, hb => by cases hb
  | a :: _, _ :: _, _, h, hb => by
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨a, by simp, h.1⟩
      · obtain ⟨a', ha', hr⟩ := lrel_mem h.2 hb
        exact ⟨a', List.mem_cons_of_mem _ ha', hr⟩

/-- **The checked arguments point no closer to the `errno` object** (`StG.errnoArg`): a checked
argument that is a pointer with provenance is an argument (`ArgRel`: a check keeps a pointer or
makes it poison). -/
theorem errnoArg_of_rel {s : StG (GMem pick)} {args bs : List Val} {ps : List (Val × ParamAttrs)}
    (hps : ∀ x ∈ ps, x.1 ∈ args) (hr : LRel (fun x a => ArgRel x.1 a) ps bs)
    (h : s.errnoArg args = false) : s.errnoArg bs = false := by
  unfold StG.errnoArg at h ⊢
  cases he : s.addrs.errno with
  | none => rfl
  | some p =>
    simp only [he, List.any_eq_false] at h ⊢
    intro x hx hx'
    obtain ⟨a, ha, hR⟩ := lrel_mem hr hx
    split at hx'
    · rename_i q
      obtain ⟨p', hp', hq⟩ := hR.2 (.val q) rfl
      rcases hq with rfl | hq
      · exact h a.1 (hps a ha) (by rw [hp']; exact hx')
      · cases hq
    · cases hx'

/-- **What fixes every field but the heap fixes the address table.** -/
theorem fixes_addrs {α : Type} {x : MG (GMem pick) α} (h : Fixes StG.nonHeap x) :
    Fixes (fun s : StG (GMem pick) => s.addrs) x :=
  h.comp (fun t : StG Unit => t.addrs)

/-- **The entry's checks keep the address table** (`Fixes` at `StG.addrs`). -/
theorem fixes_entry_addrs [Who] (m : Module) (f : FnId) (ps : List (Val × ParamAttrs)) :
    Fixes (fun s : StG (GMem pick) => s.addrs)
      (ps.mapM fun (v, a) => checkAttrs (H := GMem pick) "parameter" a.forEntry v) ∧
    Fixes (fun s : StG (GMem pick) => s.addrs) (enterActive (H := GMem pick) m f) := by
  refine ⟨fixes_addrs (Fixes.mapM_list fun x => ?_), ?_⟩
  · obtain ⟨v, a⟩ := x
    exact fixes_checkAttrs _ _ _
  · unfold enterActive Module.func?
    fixes_steps
    all_goals first
      | exact fixes_addrs (fixes_ub _)
      | exact Fixes.throw' _

/-- **`bindRoots` roots nothing** when no argument needs a root under the activation's
`memory(...)` (`needsRoot` with `MemEffects.argKinds`). -/
theorem bindRoots_pure [Who] {cfg : SemCfg} {eff : MemEffects} {ps : List ParamAttrs}
    {args : List Val}
    (h : ∀ v a, (v, a) ∈ args.zip (ps ++ List.replicate args.length ({} : ParamAttrs)) →
      needsRoot cfg eff.argKinds v a = false) :
    bindRoots (H := GMem pick) cfg eff ps args = pure args := by
  unfold bindRoots
  have hany : ((args.zip (ps ++ List.replicate args.length ({} : ParamAttrs))).any
      fun (v, a) => needsRoot cfg eff.argKinds v a) = false := by
    rw [List.any_eq_false]
    rintro ⟨v, a⟩ hm
    simp [h v a hm, -MemEffects.argKinds_eq]
  simp [hany, -MemEffects.argKinds_eq]

/-- **The entry of a defined function** logs its window's entry, at a call whose `memory(...)` and
the definition's do not tell `argmem` apart (`MemEffects.splitsArgmem`) and with no argument at the
running thread's `errno` object (`StG.errnoArg`): `bindRoots` then roots nothing
(`bindRoots_run_of_noErrnoArg`), since the checks keep the address table and make no pointer
(`errnoArg_of_rel`). -/
theorem initFn_sigP [Who] {m : Module} {f : FnId} {fn : Func} {args : List Val} {site : FnAttrs}
    (hfn : m.funcs[f]? = some fn)
    (hex : ∀ a ∈ fn.paramAttrs, a.rooted { noaliasExact := true } = false)
    (hka : fn.attrs.mem.splitsArgmem = false) (hks : site.mem.splitsArgmem = false)
    (hea : s.errnoArg args = false) :
    SigP (· = [.winIn (s.mem.mem.nwin + 1) f]) (initFn (H := GMem pick) {} m f args site) s := by
  simp only [initFn, Module.func?, hfn, pure_bind]
  split
  rotate_left
  · exact SigP.quiet_bind (by exact ⟨_, rfl⟩) (throwIllFormed_ops _) fun _ _ _ _ h => by cases h
  have k₁ : KN s s := rfl
  refine sigP_r_bind (R := KN) (by exact ⟨_, rfl⟩) (OpsAt.mapM (fun p _ => by
    obtain ⟨v, a⟩ := p
    exact checkAttrs_ops _ _ _) _ _) fun o₂ l₂ args' s₂ h₂ k₂ => ?_
  have ha₂ : s₂.addrs = s.addrs := (fixes_entry_addrs m f _).1.run h₂
  have he₂ : s.errnoArg args' = false :=
    errnoArg_of_rel (fun x hx => (List.of_mem_zip hx).1)
      (rets_mapM' (R := fun x a => ArgRel x.1 a) (fun x => by
        obtain ⟨v, a⟩ := x
        exact rets_checkAttrs _ _ _) _ o₂ s l₂ args' s₂ h₂) hea
  refine sigP_r_bind (R := KN) (by exact ⟨_, rfl⟩) (enterActive_kn _ _)
    fun _ _ _ s₃ h₃ k₃ => ?_
  have ha₃ : s₃.addrs = s₂.addrs := (fixes_entry_addrs m f []).2.run h₃
  simp only [pushAct]
  split
  · exact SigP.quiet_bind (by exact ⟨_, rfl⟩) (unsupported_ops _) fun _ _ _ _ h => by cases h
  simp only [bind_assoc]
  refine sigP_r_bind (R := KN) (by exact ⟨_, rfl⟩) (access_actMark_kn _)
    fun _ _ mark s₅ h₅ k₅ => ?_
  have ha₅ : s₅.addrs = s₃.addrs :=
    (fixes_addrs (LHeapFrame.access (H := GMem pick) _ _)).run h₅
  have hN : s₅.mem.mem.nwin = s.mem.mem.nwin :=
    OpsAt.Pre.trans (OpsAt.Pre.trans (OpsAt.Pre.trans k₁ k₂) k₃) k₅
  refine sigP_modify_bind rfl ?_
  have hE : (s₅.setActs ((fn.attrs.meet site).act mark :: s₅.acts)).errnoArg args' = false := by
    have : (s₅.setActs ((fn.attrs.meet site).act mark :: s₅.acts)).addrs = s.addrs :=
      ha₅.trans (ha₃.trans ha₂)
    unfold StG.errnoArg at he₂ ⊢
    rw [this]
    exact he₂
  have hR : ∀ x ∈ args'.zip (fn.paramAttrs ++ List.replicate args'.length ({} : ParamAttrs)),
      needsRoot {} ((fn.attrs.meet site).mem.rootKinds false) x.1 x.2 = false := by
    rintro ⟨v, a⟩ hm
    have ha : a.rooted {} = false := by
      rcases List.mem_append.mp (List.of_mem_zip hm).2 with ha | ha
      · exact rooted_default (hex a ha)
      · rw [List.eq_of_mem_replicate ha]
        rfl
    unfold needsRoot
    split <;> simp [ha, splitsArgmem_meet hka hks, -MemEffects.rootKinds_false]
  refine sigP_r_bind (R := KN) (by exact ⟨_, rfl⟩) (fun o l r s₁ hr => ?_)
    fun o l v s₁ hr _ => ?_
  · rw [bindRoots_run_of_noErrnoArg o hE hR] at hr
    cases hr
    exact ⟨[], (List.append_nil _).symm, rfl, rfl⟩
  · rw [bindRoots_run_of_noErrnoArg o hE hR] at hr
    cases hr
    refine SigP.bind_quiet (access_sigP (by exact ⟨_, rfl⟩) _ (gPush_sigP hN rfl) fun _ _ => rfl)
      fun _ _ _ _ _ => OpsAt.pure _

/-! ### A call's arguments -/

/-- **Quiet runs whose answers meet `Q`.** -/
def RQ (Q : α → Prop) (x : MG (GMem pick) α) (s : StG (GMem pick)) : Prop :=
  QuietAt x s ∧ ∀ o l v s₁, x.run o s = .ret l (.ok v, s₁) → Q v

theorem RQ.bind {Q' : α → Prop} {Q : β → Prop} {x : MG (GMem pick) α} {f : α → MG (GMem pick) β}
    (hx : RQ Q' x s) (hf : ∀ v s₁, Q' v → RQ Q (f v) s₁) : RQ Q (x >>= f) s := by
  refine ⟨OpsAt.bind hx.1 fun o l v s₁ h => (hf v s₁ (hx.2 o l v s₁ h)).1, fun o l v s₂ h => ?_⟩
  rw [SemM.run_bind] at h
  cases hxr : x.run o s with
  | div d => rw [hxr] at h; cases h
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hxr] at h
    cases r₁ with
    | error e => simp only [T.ret_bind] at h; cases h
    | ok a =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret h
      exact (hf a s₁ (hx.2 o l₁ a s₁ hxr)).2 o l₂ v s₂ h₂

theorem RQ.pure {Q : α → Prop} {v : α} (h : Q v) : RQ Q (Pure.pure v : MG (GMem pick) α) s :=
  ⟨OpsAt.pure _, fun _ _ _ _ e => by cases e; exact h⟩

theorem RQ.quiet {x : MG (GMem pick) α} (h : QuietAt x s) : RQ (fun _ => True) x s :=
  ⟨h, fun _ _ _ _ _ => trivial⟩

theorem RQ.ill {Q : α → Prop} (w : String) : RQ Q (throwIllFormed (m := MG (GMem pick)) w) s :=
  ⟨throwIllFormed_ops _, fun _ _ _ _ h => by cases h⟩

/-- An argument the write pass leaves as it is: a value, or a refusal. -/
def argPlain : ArgPre → Prop
  | .val _ => True
  | .refused _ => True
  | _ => False

/-- No `byval`, no `writable`. -/
def NoBW (ps : List ParamAttrs) : Prop := ∀ p ∈ ps, p.byval = none ∧ p.writable = false

theorem nobw_getD {ps : List ParamAttrs} (h : NoBW ps) (j : Nat) :
    (ps.getD j {}).byval = none ∧ (ps.getD j {}).writable = false := by
  rw [List.getD_eq_getElem?_getD]
  cases hj : ps[j]? with
  | none => exact ⟨rfl, rfl⟩
  | some p => exact h p (List.mem_of_getElem? hj)

theorem nobw_bsa : ∀ (site ps : List ParamAttrs), NoBW ps → NoBW (byvalSiteAligns site ps)
  | _ :: site, p :: ps, h => by
    simp only [byvalSiteAligns]
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · have hp := h p (List.mem_cons_self ..)
      split <;> exact hp
    · exact nobw_bsa site ps (fun x hx => h x (List.mem_cons_of_mem _ hx)) q hq
  | [], _, h => by simpa only [byvalSiteAligns] using h
  | _ :: _, [], h => by simpa only [byvalSiteAligns] using h

theorem nobw_vs {args : List Arg} (hc : ∀ a ∈ args, a.attrs.byval = none ∧ a.attrs.writable = false) (n : Nat) {ps : List ParamAttrs}
    (h : NoBW ps) : NoBW (varargSources n ps args) := by
  intro q hq
  simp only [varargSources, List.mem_append, List.mem_replicate, List.mem_map] at hq
  rcases hq with (hq | ⟨-, rfl⟩) | ⟨a, ha, rfl⟩
  · exact h q hq
  · exact ⟨rfl, rfl⟩
  · exact ⟨(hc a (List.mem_of_mem_drop ha)).1, rfl⟩

theorem nobw_ite {b : Bool} {x y : List ParamAttrs} (hx : NoBW x) (hy : NoBW y) :
    NoBW (if b = true then x else y) := by
  split
  · exact hx
  · exact hy

theorem nobw_nil : NoBW [] := fun _ h => nomatch h

theorem argPre_plain (what : String) (as : List ParamAttrs) (v : Val) :
    argPlain (argPre what as v) := by
  unfold argPre
  split
  · split <;> trivial
  · trivial

@[semwalk] theorem discard_ops {R : StG (GMem pick) → StG (GMem pick) → Prop} [OpsAt.Pre R]
    {x : MG (GMem pick) α} (hx : OpsAt R x s) : OpsAt R (Functor.discard x) s := by
  show OpsAt R (Functor.mapConst _ x) s
  rw [LawfulFunctor.map_const]
  exact OpsAt.map hx

theorem checkArg_rq [Who] (what : String) {a p : ParamAttrs} (v : Val)
    (ha : a.byval = none ∧ a.writable = false) (hp : p.byval = none ∧ p.writable = false) :
    RQ argPlain (checkArg (H := GMem pick) what [a, p] v) s := by
  unfold checkArg
  refine RQ.bind (RQ.quiet (checkAttrsAll_ops _ _ _ _ _)) fun w s₁ _ => ?_
  unfold checkAbi
  split
  · split
    · split
      · unfold abiCheck
        have hb : ([a, p].findSome? (·.byval)) = none := by
          simp [List.findSome?, ha.1, hp.1]
        have hw : ([a, p].any (·.writable)) = false := by
          simp [ha.2, hp.2]
        rw [hb]
        simp only [hw, Bool.false_eq_true, ↓reduceIte]
        exact RQ.bind (RQ.quiet (by ctl_walk)) fun _ _ _ => RQ.pure trivial
      · exact RQ.pure trivial
    · exact RQ.pure (argPre_plain _ _ _)
  · exact RQ.pure (argPre_plain _ _ _)

theorem checkCallArgs_rq [Who] (ρ : Env) {ps : List ParamAttrs} (hps : NoBW ps) :
    ∀ (i : Nat) (args : List Arg), (∀ a ∈ args, a.attrs.byval = none ∧ a.attrs.writable = false) → ∀ s : StG (GMem pick),
      RQ (fun pre => ∀ x ∈ pre, argPlain x) (checkCallArgs (H := GMem pick) ρ ps i args) s
  | _, [], _, _ => by
    unfold checkCallArgs
    exact RQ.pure fun _ h => nomatch h
  | i, ⟨t, o, a⟩ :: as, h, s => by
    unfold checkCallArgs
    refine RQ.bind (RQ.quiet (Opd.eval_ops _ _)) fun v s₁ _ => ?_
    refine RQ.bind (checkArg_rq _ v (h _ (List.mem_cons_self ..)) (nobw_getD hps i))
      fun x s₂ hx => ?_
    refine RQ.bind (checkCallArgs_rq ρ hps (i + 1) as (fun b hb => h b (List.mem_cons_of_mem _ hb)) s₂)
      fun xs s₃ hxs => RQ.pure fun y hy => ?_
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact hxs y hy

theorem checkStoreBacks_plain [Who] :
    ∀ pre : List ArgPre, (∀ x ∈ pre, argPlain x) → checkStoreBacks (H := GMem pick) pre = pure ()
  | [], _ => rfl
  | .val _ :: xs, h => by
    simp only [checkStoreBacks]
    exact checkStoreBacks_plain xs fun y hy => h y (List.mem_cons_of_mem _ hy)
  | .refused _ :: xs, h => by
    simp only [checkStoreBacks]
    exact checkStoreBacks_plain xs fun y hy => h y (List.mem_cons_of_mem _ hy)
  | .copy .. :: _, h => (h _ (List.mem_cons_self ..)).elim
  | .storeBack .. :: _, h => (h _ (List.mem_cons_self ..)).elim

theorem makeCopies_quiet [Who] (pre : List ArgPre) :
    ∀ xs : List ArgPre, (∀ x ∈ xs, argPlain x) → ∀ s : StG (GMem pick),
      QuietAt (makeCopies (H := GMem pick) pre xs) s
  | [], _, _ => by unfold makeCopies; exact OpsAt.pure _
  | .val _ :: xs, h, s => by
    unfold makeCopies
    exact OpsAt.bind (makeCopies_quiet pre xs (fun y hy => h y (List.mem_cons_of_mem _ hy)) s)
      fun _ _ _ _ _ => OpsAt.pure _
  | .refused _ :: _, _, _ => by unfold makeCopies; exact unsupported_ops _
  | .copy .. :: _, h, _ => (h _ (List.mem_cons_self ..)).elim
  | .storeBack .. :: _, h, _ => (h _ (List.mem_cons_self ..)).elim

theorem args_quiet [Who] (ρ : Env) {ps : List ParamAttrs} (hps : NoBW ps) {args : List Arg}
    (hc : ∀ a ∈ args, a.attrs.byval = none ∧ a.attrs.writable = false) {k : List ArgPre → MG (GMem pick) β}
    (hk : ∀ pre s₁, (∀ x ∈ pre, argPlain x) → QuietAt (k pre) s₁) :
    QuietAt (checkCallArgs (H := GMem pick) ρ ps 0 args >>= k) s :=
  (RQ.bind (Q := fun _ => True) (checkCallArgs_rq ρ hps 0 args hc s)
    fun pre s₁ hpre => RQ.quiet (hk pre s₁ hpre)).1

theorem evalCallArgs_quiet [Who] (cfg : SemCfg) (n : Nat) (ρ : Env) {ps : List ParamAttrs}
    (hps : NoBW ps) {args : List Arg} (hc : ∀ a ∈ args, a.attrs.byval = none ∧ a.attrs.writable = false) (pend : Option String) :
    QuietAt (evalCallArgs (H := GMem pick) cfg n ρ ps 0 args pend) s := by
  unfold evalCallArgs
  refine args_quiet ρ hps hc fun pre s₁ hpre => ?_
  rw [checkStoreBacks_plain pre hpre, pure_bind]
  exact OpsAt.bind (raiseRefused_ops _ _) fun _ _ _ _ _ => OpsAt.bind (chargeCopies_ops _ _)
    fun _ _ _ _ _ => makeCopies_quiet pre pre hpre _

theorem paramAttrs_rq [Who] {m : Module}
    (hpar : ∀ a, ((∃ fn ∈ m.funcs.toList, a ∈ fn.paramAttrs) ∨
      (∃ dc ∈ m.decls.toList, a ∈ dc.paramAttrs)) → a.byval = none ∧ a.writable = false)
    (code : Code) : RQ NoBW (Code.paramAttrs (H := GMem pick) m code) s := by
  cases code with
  | fn f =>
    simp only [Code.paramAttrs, Module.func?]
    split
    · rename_i fn hf
      simp only [pure_bind]
      refine RQ.pure fun q hq => ?_
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
      exact hpar a (Or.inl ⟨fn, Array.mem_toList_iff.mpr (Array.mem_of_getElem? hf), ha⟩)
    · exact RQ.bind (Q' := fun _ => False) (RQ.ill _) fun _ _ h => h.elim
  | decl d =>
    simp only [Code.paramAttrs, Module.decl?]
    split
    · rename_i dc hd
      simp only [pure_bind]
      refine RQ.pure fun q hq => ?_
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
      exact hpar a (Or.inr ⟨dc, Array.mem_toList_iff.mpr (Array.mem_of_getElem? hd), ha⟩)
    · exact RQ.bind (Q' := fun _ => False) (RQ.ill _) fun _ _ h => h.elim
  | _ => exact RQ.pure nobw_nil

theorem beginCall_quiet [Who] {cfg : SemCfg} {m : Module} {fn : Func} {ρ : Env} {c : Call}
    (hcd : ∀ i, c.callee ≠ .intrinsic i) (hc : ∀ a ∈ c.args, a.attrs.byval = none ∧ a.attrs.writable = false)
    (hpar : ∀ a, ((∃ fn ∈ m.funcs.toList, a ∈ fn.paramAttrs) ∨
      (∃ dc ∈ m.decls.toList, a ∈ dc.paramAttrs)) → a.byval = none ∧ a.writable = false) :
    QuietAt (beginCall (H := GMem pick) cfg m fn ρ c) s := by
  simp only [beginCall]
  refine OpsAt.bind (Callee.resolve_ops _ _ _ _) fun _ _ r s₁ _ => ?_
  split
  · exact args_quiet ρ nobw_nil hc fun pre _ hpre => by
      rw [checkStoreBacks_plain pre hpre, pure_bind]; exact unsupported_ops _
  · refine OpsAt.bind (codeTy_ops _ _) fun _ _ fty s₂ _ => ?_
    refine OpsAt.bind (paramAttrs_rq hpar _).1 fun o l ps s₃ hr => ?_
    have hps := (paramAttrs_rq hpar _).2 o l ps s₃ hr
    have hv := nobw_ite (b := fty.varargs) (nobw_vs hc fty.params.length hps) hps
    refine OpsAt.bind (Code.retAttrs_ops _ _) fun _ _ _ s₄ _ => ?_
    split
    · exact OpsAt.bind (unsupported_ops _) fun _ _ _ _ h => by cases h
    · split
      · exact args_quiet ρ (nobw_ite (nobw_bsa _ _ hv) hv) hc fun pre _ hpre => by
          rw [checkStoreBacks_plain pre hpre, pure_bind]; exact unsupported_ops _
      · exact OpsAt.bind (evalCallArgs_quiet _ _ ρ (nobw_ite (nobw_bsa _ _ hv) hv) hc _)
          fun _ _ _ _ _ => by ctl_walk

end Exact

/-! ### A machine step's body, through its end (`threadEnd_ops`) -/

section MachBody
variable {pick : Pick} {m : Module} {i : Tid} {s : StG (GMem pick)}

/-- The machine's end is no spawn. -/
theorem _root_.LLVM2Lean.IR.ThreadWalk.nxSig_machEnd {n : Tid} {y : MState CallTarget CallFrame Ret ⊕ Ret} {o : Orc}
    {s₁ s₂ : StG (GMem pick)} {l : List Event} {nx : NxG pick}
    (h : (haveI : Who := Who.ofTid i; match y with
      | .inl s' => (pure (Next.cont (TCtlG.mach s')) : MG (GMem pick) (NxG pick))
      | .inr r => threadEnd i r).run o s₁ = .ret l (.ok nx, s₂)) :
    nxSig sm race obs n nx = [] := by
  split at h
  · cases h; rfl
  · unfold threadEnd at h
    split at h
    · cases h
    · split at h
      · simp only [SemM.run_bind] at h
        cases hm : (mainStatus (H := GMem pick) _).run o s₁ with
        | div d => rw [hm] at h; cases h
        | ret l' p =>
          obtain ⟨r', s'⟩ := p
          rw [hm] at h
          cases r' <;> simp [T.ret_bind] at h <;> cases h
      · simp only [SemM.run_bind] at h
        cases he : (haveI : Who := Who.ofTid i; errnoEnd (H := GMem pick)).run o s₁ with
        | div d => rw [he] at h; cases h
        | ret l' p =>
          obtain ⟨r', s'⟩ := p
          rw [he] at h
          cases r' with
          | error e => simp [T.ret_bind] at h
          | ok u =>
            simp only [T.ret_bind] at h
            obtain ⟨l₂, h₂, -⟩ := T.prepend_eq_ret h
            cases h₂
            rfl

/-- **The body at a machine state that is no thread-library call**: `machStep`, then the machine's
end (`threadEnd`); the step's end is no spawn. -/
theorem _root_.LLVM2Lean.IR.ThreadWalk.nxSigP_mach {ms : MState CallTarget CallFrame Ret} {n : Tid} {P : List LView → Prop}
    (hP : ∃ vs, P vs) (hc : threadCallAt? m ms = none)
    (h : SigP P (haveI : Who := Who.ofTid i; mstep (sem (H := GMem pick) {} m) ms)
      (s.enterThread i.enc)) :
    NxSigP sm race obs (i := i) n P
      (haveI : Who := Who.ofTid i; tstepT (H := GMem pick) {} m i (.mach ms)) s := by
  letI : Who := Who.ofTid i
  have hm := machStep_sigP (i := i) (m := m) (cfg := {}) hP h
  intro o l r s₃ hr
  unfold tstepT at hr
  simp only [hc, SemM.run_bind] at hr
  rw [SemM.run_modify] at hr
  simp only [T.ret_bind, T.prepend_nil] at hr
  cases hxr : (machStep (H := GMem pick) {} m i ms).run o (s.enterThread i.enc) with
  | div d => rw [hxr] at hr; cases hr
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hxr] at hr
    obtain ⟨ops₁, hl₁, hpre₁, hok₁⟩ := hm o l₁ r₁ s₁ hxr
    have hle : (s.enterThread i.enc).mem.log = s.mem.log := rfl
    cases r₁ with
    | error e =>
      simp only [T.ret_bind] at hr; cases hr
      exact ⟨ops₁, by rw [hl₁, hle], hpre₁, fun _ h => by cases h⟩
    | ok y =>
      simp only [T.ret_bind] at hr
      obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret hr
      have hq : QuietAt (match y with
          | .inl s' => (pure (Next.cont (TCtlG.mach s')) : MG (GMem pick) (NxG pick))
          | .inr r => threadEnd i r) s₁ := by
        split <;> semwalk
      obtain ⟨ops₂, hl₂, hs₂, -⟩ := hq o l₂ r s₃ h₂
      have hPy := hok₁ y rfl
      refine ⟨ops₁ ++ ops₂, by rw [hl₂, hl₁, hle, List.append_assoc], ?_, fun nx hnx _ => ?_⟩
      · exact ⟨_, hPy, by rw [opsSig_append, hs₂, List.append_nil]; exact List.prefix_refl _⟩
      · subst hnx
        rw [opsSig_append, hs₂, List.append_nil, nxSig_machEnd sm race obs h₂, List.append_nil]
        exact hPy

end MachBody

section Wrap
variable {pick : Pick} {m : Module} {i : Tid}

/-- **A move with nothing but `misc` views**, from the machine step's quiet runs. -/
theorem moveSig_nil {th : ThrG pick} {ms : MState CallTarget CallFrame Ret} (hsp : m.spawns = true)
    (hat : th.status = .run (.mach ms)) (hc : threadCallAt? m ms = none)
    (h : ∀ x : GSh, QuietAt (haveI : Who := Who.ofTid i; mstep (sem (H := GMem pick) {} m) ms)
      (((Pg pick m).L.set x th.st).enterThread i.enc)) :
    MoveSig sm race obs pick m i th [[]] :=
  moveSigP_of_step sm race obs hat (stepSigP_of_tstepT sm race obs hsp fun x =>
    nxSigP_mach sm race obs ⟨[], List.mem_singleton_self _⟩ hc
      ((SigP.of_quiet (h x)).mono fun vs hv => by rw [hv]; exact List.mem_singleton_self _))

end Wrap

end Ctl

section Kinds
variable {pick : Pick} {m : Module} {i : Tid} {th : ThrG pick} {fr : FnFrame}

/-- **No call into module code has a pointer argument at the running thread's `errno` object**
(`StG.errnoArg`): at a pending call of a defined function, `bindRoots` then reads the activation's
`memory(...)` without its `errnomem` right (`bindRoots_run_of_noErrnoArg`, `sig_enter`). -/
def CallApart (th : ThrG pick) : Prop :=
  ∀ ct st f, th.status = .run (.mach (.call ct st)) → ct.code = .fn f →
    th.st.errnoArg ct.args = false

variable {st : List CallFrame}

/-- **`bin`, `icmp`**: nothing. -/
theorem sig_bin {op : IBinOp} {fl : IFlags} {w : Nat} {a b : Opd} {ln : Option Nat}
    (hsp : m.spawns = true) (hat : AtFrame th fr st) (hi : InstAt m fr (.bin op fl w a b ln)) :
    MoveSig sm race obs pick m i th [[]] := by
  obtain ⟨fn, bk, hfn, hb, hi⟩ := hi
  refine Ctl.moveSig_nil sm race obs hsp hat rfl fun x => ?_
  letI : Who := Who.ofTid i
  refine OpsAt.map ?_
  show QuietAt (fnStep (H := GMem pick) {} m fr) _
  unfold fnStep
  simp only [Module.func?, hfn, Func.block?, hb, hi, pure_bind, checkInstEffect, Inst.exec,
    checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?]
  ctl_walk

theorem sig_icmp {pr : ICmpPred} {ss : Bool} {t : Ty} {a b : Opd} (hsp : m.spawns = true)
    (hat : AtFrame th fr st) (hi : InstAt m fr (.icmp pr ss t a b)) :
    MoveSig sm race obs pick m i th [[]] := by
  obtain ⟨fn, bk, hfn, hb, hi⟩ := hi
  refine Ctl.moveSig_nil sm race obs hsp hat rfl fun x => ?_
  letI : Who := Who.ofTid i
  refine OpsAt.map ?_
  show QuietAt (fnStep (H := GMem pick) {} m fr) _
  unfold fnStep
  simp only [Module.func?, hfn, Func.block?, hb, hi, pure_bind, checkInstEffect, Inst.exec,
    checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?]
  ctl_walk

/-- **`br`, `condBr`** (with the target's phis): nothing. -/
theorem sig_br {j : Jump} (hsp : m.spawns = true) (hat : AtFrame th fr st)
    (hi : TermAt m fr (.br j)) : MoveSig sm race obs pick m i th [[]] := by
  obtain ⟨fn, bk, hfn, hb, hi, ht⟩ := hi
  refine Ctl.moveSig_nil sm race obs hsp hat rfl fun x => ?_
  letI : Who := Who.ofTid i
  refine OpsAt.map ?_
  show QuietAt (fnStep (H := GMem pick) {} m fr) _
  unfold fnStep
  simp only [Module.func?, hfn, Func.block?, hb, hi, ht, pure_bind]
  ctl_walk

theorem sig_condBr {c : Opd} {j₁ j₂ : Jump} (hsp : m.spawns = true) (hat : AtFrame th fr st)
    (hi : TermAt m fr (.condBr c j₁ j₂)) : MoveSig sm race obs pick m i th [[]] := by
  obtain ⟨fn, bk, hfn, hb, hi, ht⟩ := hi
  refine Ctl.moveSig_nil sm race obs hsp hat rfl fun x => ?_
  letI : Who := Who.ofTid i
  refine OpsAt.map ?_
  show QuietAt (fnStep (H := GMem pick) {} m fr) _
  unfold fnStep
  simp only [Module.func?, hfn, Func.block?, hb, hi, ht, pure_bind]
  ctl_walk

/-- **A call instruction** whose arguments carry no attribute (no `byval`, `writable`, ...): the
arguments' checks read only records; nothing. -/
theorem sig_call {c : Call} (hsp : m.spawns = true) (hat : AtFrame th fr st)
    (hi : InstAt m fr (.call c)) (hc : ∀ a ∈ c.args, a.attrs.byval = none ∧ a.attrs.writable = false)
    (hcd : ∀ i, c.callee ≠ .intrinsic i)
    (hpar : ∀ a, ((∃ fn ∈ m.funcs.toList, a ∈ fn.paramAttrs) ∨
      (∃ dc ∈ m.decls.toList, a ∈ dc.paramAttrs)) → a.byval = none ∧ a.writable = false) :
    MoveSig sm race obs pick m i th [[]] := by
  obtain ⟨fn, bk, hfn, hb, hi⟩ := hi
  refine Ctl.moveSig_nil sm race obs hsp hat rfl fun x => ?_
  letI : Who := Who.ofTid i
  refine OpsAt.map ?_
  show QuietAt (fnStep (H := GMem pick) {} m fr) _
  unfold fnStep
  simp only [Module.func?, hfn, Func.block?, hb, hi, pure_bind]
  exact OpsAt.bind (Ctl.beginCall_quiet hcd hc hpar) fun _ _ _ _ _ => by ctl_walk

/-- **The entry of a defined function `f`** (the machine at its call target): the window entry
`winIn (nwin + 1) f`, in a module whose activations are never rooted, at a call with no argument at
the thread's `errno` object. -/
theorem sig_enter {f : FnId} {ct : CallTarget} (hsp : m.spawns = true)
    (hrt : m.rootsNoParam = true) (hva : ∀ fn, m.funcs[f]? = some fn → fn.ty.varargs = false)
    (hat : th.status = .run (.mach (.call ct st))) (hct : ct.code = .fn f)
    (hks : ct.site.mem.splitsArgmem = false) (hea : th.st.errnoArg ct.args = false) :
    MoveSig sm race obs pick m i th [[.winIn (th.st.mem.mem.nwin + 1) f]] := by
  obtain ⟨code, args, tys, site⟩ := ct
  cases hct
  refine moveSigP_of_step sm race obs hat (stepSigP_of_tstepT sm race obs hsp fun x =>
    nxSigP_mach sm race obs ⟨_, List.mem_singleton_self _⟩ rfl ?_)
  letI : Who := Who.ofTid i
  refine (Ctl.sigP_map (P := (· = [.winIn (th.st.mem.mem.nwin + 1) f])) ?_).mono fun vs hv => by
    rw [hv]; exact List.mem_singleton_self _
  dsimp only [sem]
  unfold LLVM2Lean.IR.init
  cases hfn : m.funcs[f]? with
  | none =>
    simp only [Module.func?, hfn]
    exact SigP.quiet_bind (by exact ⟨_, rfl⟩) (throwIllFormed_ops _) fun _ _ _ _ h => by cases h
  | some fn =>
    have hm : fn ∈ m.funcs.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hfn)
    simp only [Module.rootsNoParam, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hrt
    have hex : ∀ a ∈ fn.paramAttrs, a.rooted { noaliasExact := true } = false := by
      intro a ha
      simpa using hrt.1 fn hm a ha
    have hka : fn.attrs.mem.splitsArgmem = false := by
      have h2 := hrt.2
      simp only [Module.splitsArgmem, List.any_eq_false] at h2
      have h3 := h2 fn hm
      simp only [Bool.or_eq_true, not_or] at h3
      exact Bool.eq_false_iff.mpr h3.1
    simp only [Module.func?, hfn, pure_bind, hva fn hfn, Bool.false_eq_true, ↓reduceIte]
    split
    · exact SigP.quiet_bind (by exact ⟨_, rfl⟩) (unsupported_ops _) fun _ _ _ _ h => by cases h
    · exact SigP.bind_quiet (Ctl.initFn_sigP hfn hex hka hks hea) fun _ _ _ _ _ =>
        OpsAt.pure (pick := pick) _

/-- **The entry of a declaration**: no window (`gEnter` pushes `0`); nothing. -/
theorem sig_enter_decl {d : DeclId} {ct : CallTarget} (hsp : m.spawns = true)
    (hat : th.status = .run (.mach (.call ct st))) (hct : ct.code = .decl d) :
    MoveSig sm race obs pick m i th [[]] := by
  obtain ⟨code, args, tys, site⟩ := ct
  cases hct
  refine Ctl.moveSig_nil sm race obs hsp hat rfl fun x => ?_
  letI : Who := Who.ofTid i
  refine OpsAt.map ?_
  dsimp only [sem]
  unfold LLVM2Lean.IR.init
  ctl_walk

/-- **`ret`**: the exit of the frame's window, the top of `fwins`, unless it is `0`; no rooted
window's exit (the top of `wins` is `0`). In a module whose parameters carry no rooted attribute
(`Module.rootsNoParam`): a `dead_on_*` or `initializes` parameter's exit writes poison over its
bytes (`exitParams`), content writes over the guessing heap. -/
theorem sig_ret {v : Option Opd} (hsp : m.spawns = true) (hat : AtFrame th fr st)
    (hi : TermAt m fr (.ret v)) (hrt : m.rootsNoParam = true)
    (hw : th.st.mem.mem.wins.headD 0 = 0) :
    MoveSig sm race obs pick m i th
      [if th.st.mem.mem.fwins.headD 0 = 0 then [] else [.winOut (th.st.mem.mem.fwins.headD 0)]] := by
  obtain ⟨fn, bk, hfn, hb, hi, ht⟩ := hi
  have hex : ∀ a ∈ fn.paramAttrs, a.rooted { noaliasExact := true } = false := by
    have hm : fn ∈ m.funcs.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hfn)
    simp only [Module.rootsNoParam, Bool.and_eq_true, List.all_eq_true] at hrt
    intro a ha
    simpa using hrt.1 fn hm a ha
  refine moveSigP_of_step sm race obs hat (stepSigP_of_tstepT sm race obs hsp fun x =>
    nxSigP_mach sm race obs ⟨_, List.mem_singleton_self _⟩ rfl ?_)
  letI : Who := Who.ofTid i
  refine (Ctl.sigP_map (P := (· = Ctl.Vw _)) ?_).mono fun vs hv => by
    rw [hv]; exact List.mem_singleton_self _
  show SigP _ (fnStep (H := GMem pick) {} m fr) _
  unfold fnStep
  simp only [Module.func?, hfn, Func.block?, hb, hi, ht, pure_bind]
  cases v with
  | none => exact Ctl.leave_sigP hw hex
  | some o =>
    refine Ctl.sigP_kw_bind (by exact ⟨_, rfl⟩) (by ctl_walk) fun _ _ _ s₁ _ k₁ => ?_
    refine Ctl.sigP_kw_bind (by exact ⟨_, rfl⟩) (by ctl_walk) fun _ _ _ s₂ _ k₂ => ?_
    obtain ⟨-, hf, hwn⟩ := OpsAt.Pre.trans k₁ k₂
    refine (Ctl.leave_sigP (by rw [hwn]; exact hw) hex).mono fun vs hv => ?_
    rw [hv]
    unfold Ctl.Vw
    rw [hf]
    rfl

/-- **A return into the caller, or the thread's end** (the machine at `.ret` with a result, not an
unwind: an unwind into a frame without a pad pops it, logging its window's exit, and a pad reads the
exception): nothing. -/
theorem sig_resume {r : Ret} (hsp : m.spawns = true)
    (hat : th.status = .run (.mach (.ret r st))) (hr : ∀ e, r ≠ .unwind e) :
    MoveSig sm race obs pick m i th [[]] := by
  refine Ctl.moveSig_nil sm race obs hsp hat (by cases st <;> rfl) fun x => ?_
  letI : Who := Who.ofTid i
  obtain ⟨v, rfl⟩ : ∃ v, r = .ret v := by
    cases r with
    | ret v => exact ⟨v, rfl⟩
    | unwind e => exact absurd rfl (hr e)
  cases st with
  | nil => exact OpsAt.pure _
  | cons susp st =>
    refine OpsAt.map ?_
    cases susp with
    | fn fr =>
      show QuietAt (fnResume (H := GMem pick) m fr (.ret v)) _
      unfold fnResume
      ctl_walk
    | env e =>
      show QuietAt (EnvFrame.resume (H := GMem pick) e (.ret v)) _
      simp only [EnvFrame.resume, wholeMem_gmem]
      ctl_walk

end Kinds

end LLVM2Lean.IR.ThreadWalk
