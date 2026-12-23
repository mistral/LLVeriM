import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.CtlLink

/-!
# The thread state a step leaves (address table, window counters)

The walk's leaves (`namespace CS`) are the `Ctl` leaves of `Bind/ThreadWalk/ViewsCtl.lean`, ported to
a relation class `CS.WinR` that also asks the address table kept and the group count not decreased.
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

namespace LLVM2Lean.IR.ThreadWalk

namespace CS

section Infra
variable {pick : Pick} {α : Type} {s : StG (GMem pick)}

/-- A relation every change that keeps the address table, the windows' counters and does not
decrease the group count meets. -/
class WinR (R : StG (GMem pick) → StG (GMem pick) → Prop) : Prop where
  of_ctr : ∀ s s' : StG (GMem pick), s'.mem.mem.nwin = s.mem.mem.nwin →
    s'.mem.mem.fwins = s.mem.mem.fwins → s'.addrs = s.addrs →
    s.mem.mem.grp ≤ s'.mem.mem.grp → R s s'

instance : WinR (pick := pick) (fun _ _ => True) := ⟨fun _ _ _ _ _ _ => trivial⟩

/-- The side goals of the walk: the log kept, the relation from the counters kept. -/
macro "ctl_disch" : tactic =>
  `(tactic| first | rfl | trivial | exact WinR.of_ctr _ _ rfl rfl rfl (by first | exact Nat.le_refl _ | exact Nat.le_succ _))

/-- The walk with those side goals, and the recursive hypotheses in context. -/
macro "ctl_walk" : tactic =>
  `(tactic| semwalk (disch := first | rfl | trivial | exact WinR.of_ctr _ _ rfl rfl rfl (by first | exact Nat.le_refl _ | exact Nat.le_succ _) |
    apply_assumption))

variable {R : StG (GMem pick) → StG (GMem pick) → Prop}

theorem issue_ops [OpsAt.Pre R] [WinR R] {β : Type} (q : BReq β) (hq : ∀ c, opsSig [BOp.of q c] = []) :
    OpsAt R (issue pick q) s := by
  intro o l r s₁ h
  unfold issue at h
  cases h
  exact ⟨_, rfl, hq _, WinR.of_ctr _ _ rfl rfl rfl (by first | exact Nat.le_refl _ | exact Nat.le_succ _)⟩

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
    (hf : ∀ g v g', f g = .ok (v, g') → g'.nwin = g.nwin ∧ g'.fwins = g.fwins ∧ g.grp ≤ g'.grp) :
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
    exact OpsAt.bind (OpsAt.modify rfl (WinR.of_ctr _ _ h1 h2 rfl h3)) fun _ _ _ _ _ => OpsAt.pure _

theorem kAccess_ops [OpsAt.Pre R] [WinR R] [Who] {β : Type} (r : CReq β)
    (hf : ∀ g v g', gOwn (pick := pick) r g = .ok (v, g') → g'.nwin = g.nwin ∧ g'.fwins = g.fwins ∧ g.grp ≤ g'.grp) :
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
    ∀ g v g', gOwn (pick := pick) r g = .ok (v, g') → g'.nwin = g.nwin ∧ g'.fwins = g.fwins ∧ g.grp ≤ g'.grp := by
  intro g v g' h
  obtain ⟨v', h'⟩ := hr g
  rw [h'] at h
  cases h
  exact ⟨rfl, rfl, Nat.le_refl _⟩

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
  split <;> exact ⟨rfl, rfl, Nat.le_refl _⟩

@[semwalk] theorem access_setFrameHidden_ops [OpsAt.Pre R] [WinR R] {w : Who} (h : Bool) :
    OpsAt R (LHeap.access (H := GMem pick) w (.setFrameHidden h)) s :=
  access_ops _ (fun _ => gHide_ops _ _ _ fun _ => ⟨_, rfl⟩) fun _ _ => rfl

@[semwalk] theorem access_setHidden_ops [OpsAt.Pre R] [WinR R] {w : Who} (b : BlockId) (h : Bool) :
    OpsAt R (LHeap.access (H := GMem pick) w (.setHidden b h)) s :=
  access_ops _ (fun _ => gHide_ops _ _ _ fun _ => ⟨_, rfl⟩) fun _ _ => rfl

@[semwalk] theorem access_setNoModRef_ops [OpsAt.Pre R] [WinR R] {w : Who} (bs : List BlockId)
    (v : Bool) : OpsAt R (LHeap.access (H := GMem pick) w (.setNoModRef bs v)) s :=
  access_ops _ (fun _ => kAccess_ops _ fun g v g' e => by cases e; exact ⟨rfl, rfl, Nat.le_refl _⟩)
    fun _ _ => rfl

@[semwalk] theorem access_freeCopy_ops [OpsAt.Pre R] [WinR R] {w : Who} (v : Val) :
    OpsAt R (LHeap.access (H := GMem pick) w (.freeCopy v)) s := by
  refine access_ops _ (fun s => ?_) fun _ _ => rfl
  show OpsAt R (gDead pick _ _) s
  unfold gDead
  refine OpsAt.bind getMem_ops fun _ _ _ _ _ => OpsAt.bind (kAccess_ops _ fun g v g' e => ?_)
    fun _ _ _ _ _ => ?_
  · cases e; split <;> exact ⟨rfl, rfl, Nat.le_refl _⟩
  · ctl_walk

/-- `GThread.freeAll` keeps the windows' counters and the group count. -/
theorem freeAll_ctr (g : GThread pick) (bs : List BlockId) :
    (g.freeAll bs).nwin = g.nwin ∧ (g.freeAll bs).fwins = g.fwins ∧ g.grp ≤ (g.freeAll bs).grp := by
  unfold GThread.freeAll
  induction bs generalizing g with
  | nil => exact ⟨rfl, rfl, Nat.le_refl _⟩
  | cons b bs ih => exact ih _

/-- **A `freeStack` request** (the end of a stack, or of a thread's own `errno` block) appends only
`misc` views and keeps the address table, the windows' counters and the group count's order. -/
theorem access_freeStack_ops [OpsAt.Pre R] [WinR R] {w : Who} (bs : List BlockId) :
    OpsAt R (LHeap.access (H := GMem pick) w (.freeStack bs)) s := by
  refine access_ops _ (fun s => ?_) fun _ _ => rfl
  show OpsAt R (gEnds pick _ _ _) s
  unfold gEnds
  refine OpsAt.bind getMem_ops fun _ _ _ _ _ => OpsAt.bind (kAccess_ops _ fun g v g' e => ?_)
    fun _ _ _ _ _ => ?_
  · cases e; exact freeAll_ctr _ _
  · ctl_walk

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

theorem endAll_ctr (g : GThread pick) (bs : List BlockId) :
    (g.endAll bs).nwin = g.nwin ∧ (g.endAll bs).fwins = g.fwins ∧ (g.endAll bs).grp = g.grp := by
  induction bs generalizing g with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons b bs ih => exact ih (g.setLive b .dead)

theorem popFrame_ctr {g g' : GThread pick} (h : g.popFrame = .ok g') :
    g'.nwin = g.nwin ∧ g'.fwins = g.fwins ∧ g.grp ≤ g'.grp := by
  unfold GThread.popFrame at h
  split at h
  · cases h
  · cases h
    obtain ⟨h1, h2, h3⟩ := endAll_ctr g _
    exact ⟨h1, h2, Nat.le_of_eq h3.symm⟩

@[semwalk] theorem access_popFrame_ops [OpsAt.Pre R] [WinR R] {w : Who} :
    OpsAt R (LHeap.access (H := GMem pick) w .popFrame) s := by
  refine access_ops _ (fun s => ?_) fun _ _ => rfl
  show OpsAt R (gPop pick _) s
  unfold gPop
  refine OpsAt.bind getMem_ops fun _ _ _ _ _ => OpsAt.bind (kAccess_ops _ fun g v g' e => ?_)
    fun _ _ _ _ _ => ?_
  · cases hp : g.popFrame with
    | error => simp [gOwn, hp, Except.map] at e
    | ok g'' =>
      simp only [gOwn, hp, Except.map, Except.ok.injEq, Prod.mk.injEq] at e
      obtain ⟨-, rfl⟩ := e
      exact popFrame_ctr hp
  · refine OpsAt.bind (OpsAt.forIn (fun _ _ _ => OpsAt.bind
      (issueG_ops _ fun _ _ => opsSig_write_rec (Nat.le_refl _)) fun _ _ _ _ _ => OpsAt.pure _) _ _)
      fun _ _ _ _ _ => ?_
    refine OpsAt.bind getMem_ops fun _ _ _ _ _ => ?_
    refine OpsAt.bind (liftG_ops _ fun g v g' e => ?_) fun _ _ _ _ _ => ?_
    · simp only [Except.ok.injEq, Prod.mk.injEq] at e
      obtain ⟨-, rfl⟩ := e
      exact ⟨rfl, rfl, Nat.le_refl _⟩
    · exact OpsAt.bind (OpsAt.forIn (fun _ _ _ => OpsAt.bind
        (issueG_ops _ fun _ _ => opsSig_write_rec (Nat.le_succ _)) fun _ _ _ _ _ => OpsAt.pure _) _ _)
        fun _ _ _ _ _ => OpsAt.pure _

end Infra

end CS
/-! ## Hoare triples of the state -/

section HTS
variable {pick : Pick} {α β : Type}

instance skPre : OpsAt.Pre (pick := pick) StateKeep :=
  ⟨fun _ => ⟨rfl, rfl, rfl, Nat.le_refl _⟩,
   fun ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ => ⟨a'.trans a, b'.trans b, c'.trans c, Nat.le_trans d d'⟩,
   fun _ _ => ⟨rfl, rfl, rfl, Nat.le_refl _⟩⟩

instance skWin : CS.WinR (pick := pick) StateKeep := ⟨fun _ _ h₁ h₂ h₃ h₄ => ⟨h₃, h₁, h₂, h₄⟩⟩

/-- **The end of a thread's machine keeps the tables and counters** (`StateKeep`): the main
thread's exit status, or the release of a spawned thread's own `errno` block (`errnoEnd`, a
`freeStack` request, which ends blocks and writes their end records only). -/
theorem threadEnd_opsK {_w : Who} (t : Tid) (r : Ret) {s : StG (GMem pick)} :
    OpsAt StateKeep (threadEnd (H := GMem pick) t r) s :=
  threadEnd_ops_of t r fun _ => errnoEnd_ops_of fun _ bs => CS.access_freeStack_ops bs

/-- **A predicate of the state that every keeping change keeps.** -/
def SClosed (A : StG (GMem pick) → Prop) : Prop := ∀ s s₁, A s → StateKeep s s₁ → A s₁

/-- The state after a frame's return: the table and the count kept, the top window popped. -/
def KeepT (s₀ s : StG (GMem pick)) : Prop :=
  s.addrs = s₀.addrs ∧ s.mem.mem.nwin = s₀.mem.mem.nwin ∧ s.mem.mem.fwins = s₀.mem.mem.fwins.tail ∧
    s₀.mem.mem.grp ≤ s.mem.mem.grp

theorem closed_keep (s₀ : StG (GMem pick)) : SClosed (StateKeep s₀) :=
  fun _ _ h k => OpsAt.Pre.trans h k

theorem closed_keepT (s₀ : StG (GMem pick)) : SClosed (KeepT s₀) :=
  fun _ _ ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ => ⟨a'.trans a, b'.trans b, c'.trans c, Nat.le_trans d d'⟩

theorem ht_of_runs {x : MG (GMem pick) α} {A : StG (GMem pick) → Prop} (hA : SClosed A)
    (h : ∀ o s l a s₁, x.run o s = .ret l (.ok a, s₁) → StateKeep s s₁) : HT A x (fun _ => A) :=
  fun o s l a s₁ hs hr => hA s s₁ hs (h o s l a s₁ hr)

theorem ht_of_ops {x : MG (GMem pick) α} {A : StG (GMem pick) → Prop} (hA : SClosed A)
    (h : ∀ s, OpsAt StateKeep x s) : HT A x (fun _ => A) :=
  ht_of_runs hA fun o s l a s₁ hr => let ⟨_, _, _, k⟩ := h s o l (.ok a) s₁ hr; k

theorem issueG_ht [Who] {mk : Nat → BReq β} {A : StG (GMem pick) → Prop} (hA : SClosed A) :
    HT A (issueG pick mk) (fun _ => A) := by
  unfold issueG
  refine HT.bind (ht_of_ops hA fun _ => CS.grpNext_ops) fun g => ?_
  exact ht_of_runs hA fun o s l a s₁ h => by
    unfold issue at h; cases h; exact ⟨rfl, rfl, rfl, Nat.le_refl _⟩

theorem liftG_ht {f : GThread pick → Except Outcome (β × GThread pick)}
    {A B : StG (GMem pick) → Prop}
    (h : ∀ s v g', A s → f s.mem.mem = .ok (v, g') → B (s.setMem { s.mem with mem := g' })) :
    HT A (liftG pick f) (fun _ => B) := by
  unfold liftG
  refine HT.get_bind fun s hs => ?_
  cases hf : f s.mem.mem with
  | error e => exact HT.bind (Q := fun _ _ => False) HT.throw' fun _ => HT.of_false
  | ok p =>
    obtain ⟨v, g'⟩ := p
    refine HT.bind (Q := fun r s' => r = (v, g') ∧ s' = s) (HT.pure' fun s' h => ⟨rfl, h.2⟩)
      fun r => ?_
    refine HT.bind HT.modify' fun _ => HT.pure' fun s' ⟨s'', ⟨hr, hs''⟩, hs'⟩ => ?_
    subst hr; cases hs''; cases hs'
    exact h _ _ _ hs hf

/-- **A request of the guessing heap**: its arm's triple, between closed predicates. -/
theorem access_ht {w : Who} (r : CReq β) {A B : StG (GMem pick) → Prop} (hA : SClosed A)
    (hB : SClosed B) (hk : HT A (gAccess pick r) (fun _ => B)) (hrm : ∀ a b, r.rootMarks a b = []) :
    HT A (LHeap.access (H := GMem pick) w r) (fun _ => B) := by
  rw [access_gmem]
  unfold gOrdered gRoots
  simp only [hrm]
  refine HT.bind (Q := fun _ => B) ?_ fun _ => ?_
  · refine HT.bind (ht_of_ops hA fun _ => CS.gGrp_ops) fun _ => HT.bind hk fun _ =>
      HT.bind (ht_of_ops hB fun _ => CS.gGrp_ops) fun _ =>
        HT.bind (ht_of_ops hB fun _ => CS.gRootMarks_nil_ops) fun _ => HT.pure' fun _ h => h
  · refine HT.bind (Q := fun _ => B) ?_ fun _ => HT.pure' fun _ h => h
    refine ht_of_ops hB fun s => ?_
    unfold LogHeap.ordered
    refine OpsAt.get_bind ?_
    split
    · exact unsupported_ops _
    · exact OpsAt.pure _

theorem chooseInt_sk (s : StG (GMem pick)) : OpsAt StateKeep (chooseInt : MG (GMem pick) Nat) s := by
  first | ctl_walk | (unfold chooseInt; ctl_walk)

/-- **An activation's exit** pops the top window off `fwins`. -/
theorem gExit_ht [Who] (s₀ : StG (GMem pick)) :
    HT (StateKeep s₀) (gExit pick) (fun _ => KeepT s₀) := by
  unfold gExit
  refine HT.bind (liftG_ht (B := StateKeep s₀) fun s v g' hs e => ?_) fun _ => ?_
  · simp only [Except.ok.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    exact hs
  refine HT.bind (liftG_ht (B := StateKeep s₀) fun s v g' hs e => ?_) fun _ => ?_
  · simp only [Except.ok.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    exact hs
  -- Each step is matched up to reducible unfolding: a failed match then stays cheap, where at the
  -- default transparency it unfolds `HT` and compares the runs.
  repeat' (first
    | ht_zeta
    | with_reducible exact HT.pure' fun _ h => h
    | with_reducible refine HT.bind (issueG_ht (closed_keep s₀)) fun _ => ?_
    | with_reducible refine HT.bind (issueG_ht (closed_keepT s₀)) fun _ => ?_
    | (with_reducible
        refine HT.bind (ht_of_ops (closed_keepT s₀) fun _ => chooseInt_sk _) fun _ => ?_)
    | (with_reducible refine HT.bind (liftG_ht (B := KeepT s₀) fun s v g' hs e => by
          simp only [Except.ok.injEq, Prod.mk.injEq] at e
          obtain ⟨-, rfl⟩ := e
          with_unfolding_all exact ⟨hs.1, hs.2.1, congrArg List.tail hs.2.2.1, hs.2.2.2⟩)
                          fun _ => ?_)
    | with_reducible refine HT.ite' (fun _ => ?_) (fun _ => ?_)
    | (unfold unsupported; with_reducible exact HT.throw')
    | split
    | dsimp (config := { zeta := false }) only)

theorem access_actExit_ht {w : Who} (s₀ : StG (GMem pick)) :
    HT (StateKeep s₀) (LHeap.access (H := GMem pick) w .actExit) (fun _ => KeepT s₀) :=
  access_ht _ (closed_keep s₀) (closed_keepT s₀) (gExit_ht s₀) fun _ _ => rfl

theorem popFrame_ht [Who] (s₀ : StG (GMem pick)) :
    HT (StateKeep s₀) (popFrame (H := GMem pick)) (fun _ => KeepT s₀) := by
  unfold popFrame
  refine HT.bind (access_actExit_ht s₀) fun _ => ?_
  exact ht_of_ops (closed_keepT s₀) fun _ => by ctl_walk

theorem access_finalize_ht {w : Who} {P : StG (GMem pick) → Prop} {Q : Unit → StG (GMem pick) → Prop}
    {pr : ParamShadow} : HT P (LHeap.access (H := GMem pick) w (.finalize pr)) Q :=
  fun o s l a s₁ _ h => by
    have hk : gAccess pick (.finalize pr) =
        unsupported "the initializes poison writes over the guessing heap" := rfl
    rw [access_gmem] at h
    unfold gOrdered gRoots at h
    rw [hk] at h
    cases h

theorem finalizeInit_ht [Who] {A : StG (GMem pick) → Prop} (i : Nat) (x : Option Val) :
    HT A (finalizeInit (H := GMem pick) i x) (fun _ => A) := by
  unfold finalizeInit
  refine HT.get_bind fun s hs => ?_
  refine HT.pre (P' := A) ?_ fun _ h => h.1
  repeat' (first
    | exact HT.pure' fun _ h => h
    | exact HT.throw'
    | (refine HT.bind HT.any fun _ => access_finalize_ht)
    | ht_zeta
    | split
    | dsimp (config := { zeta := false }) only)

theorem exitParams_ht [Who] {A : StG (GMem pick) → Prop} (hA : SClosed A) (fin unwind : Bool)
    (arg : Nat → Option Val) (ps : List ParamAttrs) :
    ∀ i, HT A (exitParams (H := GMem pick) fin unwind arg ps i) (fun _ => A) := by
  induction ps with
  | nil => intro i; simp only [exitParams]; exact HT.pure' fun _ h => h
  | cons a as ih =>
    intro i
    simp only [exitParams]
    refine HT.ite' (fun _ => HT.ite' (fun _ => ?_) (fun _ => ?_)) (fun _ => ?_)
    · refine HT.bind (ht_of_ops hA fun _ => CS.poisonRecorded_ops _ _ _ _) fun _ => ?_
      exact HT.ite' (fun _ => HT.bind (finalizeInit_ht _ _) fun _ => ih _) (fun _ => ih _)
    · refine HT.bind (ht_of_ops hA fun _ => CS.poisonParam_ops _ _ _) fun _ => ?_
      exact HT.ite' (fun _ => HT.bind (finalizeInit_ht _ _) fun _ => ih _) (fun _ => ih _)
    · exact HT.ite' (fun _ => HT.bind (finalizeInit_ht _ _) fun _ => ih _) (fun _ => ih _)

/-- **`machStep`** keeps a closed predicate its machine step leaves. -/
theorem machStep_ht [Who] {m : Module} {i : Tid} {ms : MState CallTarget CallFrame Ret}
    {A B : StG (GMem pick) → Prop} (hB : SClosed B)
    (h : HT A (mstep (sem (H := GMem pick) {} m) ms) (fun _ => B)) :
    HT A (machStep (H := GMem pick) {} m i ms) (fun _ => B) := by
  unfold machStep
  refine HT.get_bind fun s₀ _ => ?_
  refine HT.bind (HT.pre h fun _ hp => hp.1) fun x => ?_
  refine HT.get_bind fun s₁ hs₁ => ?_
  have hk : HT (fun s' => B s' ∧ s' = s₁)
      (threadActNext (H := GMem pick) i.enc s₀.nextAct s₁.nextAct >>= fun n =>
        (set { s₁ with nextAct := n,
                       deferWhy := tailDeclNote m (LHeap.wholeMem (GMem pick)).isNone i s₁.spawned
                         s₁.stack x s₁.deferWhy } : MG (GMem pick) PUnit) >>= fun _ => pure x)
      (fun _ => B) := by
    refine HT.pre (P' := B) ?_ fun _ h => h.1
    refine HT.bind (ht_of_ops hB fun _ => threadActNext_ops _ _ _) fun n => ?_
    refine HT.bind (Q := fun _ => B) (fun _ _ _ _ _ _ hr => by
      cases hr; exact hB _ _ hs₁ ⟨rfl, rfl, rfl, Nat.le_refl _⟩) fun _ => HT.pure' fun _ h => h
  split
  · split
    · simpa using hk
    · exact HT.bind (Q := fun _ _ => False) HT.throw' fun _ => HT.of_false
  · simpa using hk

/-- **A thread step at a machine state away from the thread library** keeps a closed predicate its
machine step leaves. -/
theorem tstepT_mach_ht [Who] {m : Module} {i : Tid} {ms : MState CallTarget CallFrame Ret}
    (hn : threadCallAt? m ms = none) {A B : StG (GMem pick) → Prop} (hA : SClosed A)
    (hB : SClosed B) (h : HT A (mstep (sem (H := GMem pick) {} m) ms) (fun _ => B)) :
    HT A (tstepT (H := GMem pick) {} m i (.mach ms)) (fun _ => B) := by
  unfold tstepT
  refine HT.bind (ht_of_ops hA fun s => OpsAt.modify rfl ⟨rfl, rfl, rfl, Nat.le_refl _⟩)
    fun _ => ?_
  dsimp only
  rw [hn]
  dsimp only
  refine HT.bind (machStep_ht hB h) fun x => ?_
  rcases x with s' | r
  · exact HT.pure' fun _ h => h
  · exact ht_of_ops hB fun _ => threadEnd_opsK _ _

theorem HT.bind_same {α β : Type} {x : MG (GMem pick) α} {f : α → MG (GMem pick) β}
    {A : StG (GMem pick) → Prop} {R : β → StG (GMem pick) → Prop}
    (hx : HT A x (fun _ => A)) (hf : ∀ a, HT A (f a) R) : HT A (x >>= f) R := HT.bind hx hf

/-- **A function's return** pops its window off `fwins`. -/
theorem leave_ht [Who] {fn : Func} {ρ : Env} {v : Val} (s₀ : StG (GMem pick)) :
    HT (StateKeep s₀) (leave (H := GMem pick) fn ρ (.ret v)) (fun _ => KeepT s₀) := by
  simp only [leave]
  have hK := closed_keep s₀
  repeat' (first
    | exact HT.pure' fun _ h => h
    | (refine HT.bind (ht_of_ops hK fun _ => CS.vaExit_ops _) fun _ => ?_)
    | (refine HT.bind (exitParams_ht hK _ _ _ _ _) fun _ => ?_)
    | (refine HT.bind (popFrame_ht s₀) fun _ => ?_)
    | (refine HT.get_bind_inv fun _ _ => ?_)
    | (refine HT.ite' (fun _ => ?_) (fun _ => ?_))
    | (refine HT.bind_same ?_ fun _ => ?_)
    | exact HT.throw')

/-- **A frame at a `ret`**: its frame's window popped off `fwins`. -/
theorem fnStep_ret_ht [Who] {m : Module} {fr : FnFrame} {o : Option Opd}
    (ht : TermAt m fr (.ret o)) (s₀ : StG (GMem pick)) :
    HT (StateKeep s₀) (fnStep (H := GMem pick) {} m fr) (fun _ => KeepT s₀) := by
  obtain ⟨fn, bk, hf, hb, hn, htm⟩ := ht
  have h1 : (m.func? fr.fn : MG (GMem pick) Func) = pure fn := by simp only [Module.func?, hf]
  have h2 : (fn.block? fr.blk : MG (GMem pick) Block) = pure bk := by simp only [Func.block?, hb]
  unfold fnStep
  rw [h1, pure_bind, h2, pure_bind]
  simp only [hn, htm]
  cases o with
  | none => dsimp only; exact leave_ht s₀
  | some o =>
    dsimp only
    refine HT.bind (ht_of_ops (closed_keep s₀) fun _ => CS.Opd.eval_ops _ _) fun _ => ?_
    refine HT.bind (ht_of_ops (closed_keep s₀) fun _ => CS.checkAttrs_ops _ _ _) fun _ => ?_
    exact leave_ht s₀


/-! ### The entry of a defined function -/

/-- After an activation's entry: a `0` pushed on `fwins`. -/
def KeepM (s₀ s : StG (GMem pick)) : Prop :=
  s.addrs = s₀.addrs ∧ s.mem.mem.nwin = s₀.mem.mem.nwin ∧ s.mem.mem.fwins = 0 :: s₀.mem.mem.fwins ∧
    s₀.mem.mem.grp ≤ s.mem.mem.grp

/-- After a defined function's frame push: its window `nwin + 1` on `fwins`. -/
def KeepE (s₀ s : StG (GMem pick)) : Prop :=
  s.addrs = s₀.addrs ∧ s.mem.mem.nwin = s₀.mem.mem.nwin + 1 ∧
    s.mem.mem.fwins = (s₀.mem.mem.nwin + 1) :: s₀.mem.mem.fwins ∧ s₀.mem.mem.grp ≤ s.mem.mem.grp

theorem closed_keepM (s₀ : StG (GMem pick)) : SClosed (KeepM s₀) :=
  fun _ _ ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ => ⟨a'.trans a, b'.trans b, c'.trans c, Nat.le_trans d d'⟩

theorem closed_keepE (s₀ : StG (GMem pick)) : SClosed (KeepE s₀) :=
  fun _ _ ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ => ⟨a'.trans a, b'.trans b, c'.trans c, Nat.le_trans d d'⟩

instance htClosed (A : StG (GMem pick) → Prop) :
    SemM.Closed (ε := Outcome) (σ := StG (GMem pick)) (E := Event)
      (fun _ x => HT A x (fun _ => A)) where
  pure _ := HT.pure' fun _ h => h
  bind hx hf := HT.bind hx hf

theorem gEnter_ht [Who] (nf : Bool) (s₀ : StG (GMem pick)) :
    HT (StateKeep s₀) (gEnter pick (.actMark nf) nf) (fun _ => KeepM s₀) := by
  simp only [gEnter]
  refine HT.bind (ht_of_ops (closed_keep s₀) fun _ =>
    CS.kAccess_ops _ (CS.gOwn_same fun _ => ⟨_, rfl⟩)) fun _ => ?_
  split
  · refine HT.bind (liftG_ht (B := KeepM s₀) fun s v g' hs e => ?_) fun _ => ?_
    · simp only [Except.ok.injEq, Prod.mk.injEq] at e
      obtain ⟨-, rfl⟩ := e
      exact ⟨hs.1, hs.2.1, by show 0 :: s.mem.mem.fwins = _; rw [hs.2.2.1], hs.2.2.2⟩
    · exact HT.bind (issueG_ht (closed_keepM s₀)) fun _ => HT.pure' fun _ h => h
  · refine HT.bind (liftG_ht (B := KeepM s₀) fun s v g' hs e => ?_) fun _ => HT.pure' fun _ h => h
    simp only [Except.ok.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    exact ⟨hs.1, hs.2.1, by show 0 :: s.mem.mem.fwins = _; rw [hs.2.2.1], hs.2.2.2⟩

theorem access_actMark_ht {w : Who} (nf : Bool) (s₀ : StG (GMem pick)) :
    HT (StateKeep s₀) (LHeap.access (H := GMem pick) w (.actMark nf)) (fun _ => KeepM s₀) :=
  access_ht _ (closed_keep s₀) (closed_keepM s₀) (gEnter_ht nf s₀) fun _ _ => rfl

theorem gPush_ht [Who] {cfg : SemCfg} {f : FnId} (s₀ : StG (GMem pick)) :
    HT (KeepM s₀) (gPush pick (.pushFrame cfg f)) (fun _ => KeepE s₀) := by
  simp only [gPush]
  have hM := closed_keepM s₀
  have hE := closed_keepE s₀
  refine HT.bind (liftG_ht (B := KeepM s₀) fun s v g' hs e => ?_) fun _ => ?_
  · cases hp : s.mem.mem.mem.pushFrameB cfg f with
    | error => simp [gOwn, hp, Except.map] at e
    | ok mm =>
      simp only [gOwn, hp, Except.map, Except.ok.injEq, Prod.mk.injEq] at e
      obtain ⟨-, rfl⟩ := e
      exact hs
  refine HT.bind (liftG_ht (B := KeepM s₀) fun s v g' hs e => ?_) fun _ => ?_
  · simp only [Except.ok.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    exact hs
  refine HT.bind (ht_of_ops hM fun _ => by unfold gRd; exact OpsAt.get_bind (OpsAt.pure _))
    fun _ => ?_
  refine HT.bind (SemM.Closed.forIn (Φ := fun _ x => HT (KeepM s₀) x (fun _ => KeepM s₀))
    (fun _ _ => HT.bind (issueG_ht hM) fun _ => HT.pure' fun _ h => h) _ _) fun _ => ?_
  refine HT.bind (liftG_ht (B := KeepE s₀) fun s v g' hs e => ?_) fun _ => ?_
  · simp only [Except.ok.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    refine ⟨hs.1, ?_, ?_, hs.2.2.2⟩
    · show s.mem.mem.nwin + 1 = _
      rw [hs.2.1]
    · show (s.mem.mem.nwin + 1) :: s.mem.mem.fwins.tail = _
      rw [hs.2.1, hs.2.2.1]
      rfl
  refine HT.bind (issueG_ht hE) fun _ => ?_
  refine HT.bind (ht_of_ops hE fun _ => by unfold gTopAct; exact OpsAt.get_bind (OpsAt.pure _))
    fun _ => ?_
  repeat' (first
    | exact HT.pure' fun _ h => h
    | (refine HT.bind (issueG_ht hE) fun _ => ?_)
    | (refine HT.bind (liftG_ht (B := KeepE s₀) fun s v g' hs e => by
          simp only [Except.ok.injEq, Prod.mk.injEq] at e
          obtain ⟨-, rfl⟩ := e
          exact hs) fun _ => ?_)
    | exact SemM.Closed.forIn (Φ := fun _ x => HT (KeepE s₀) x (fun _ => KeepE s₀))
        (fun _ _ => by
          repeat' (first
            | exact HT.pure' fun _ h => h
            | (refine HT.bind (issueG_ht hE) fun _ => ?_)
            | ht_zeta
            | (refine HT.ite' (fun _ => ?_) (fun _ => ?_))
            | (refine HT.bind_same ?_ fun _ => ?_)
            | dsimp only)) _ _
    | (refine HT.bind (SemM.Closed.forIn (Φ := fun _ x => HT (KeepE s₀) x (fun _ => KeepE s₀))
        (fun _ _ => by
          repeat' (first
            | exact HT.pure' fun _ h => h
            | (refine HT.bind (issueG_ht hE) fun _ => ?_)
            | ht_zeta
            | (refine HT.ite' (fun _ => ?_) (fun _ => ?_))
            | (refine HT.bind_same ?_ fun _ => ?_)
            | dsimp only)) _ _) fun _ => ?_)
    | (refine HT.ite' (fun _ => ?_) (fun _ => ?_))
    | split
    | (refine HT.bind_same ?_ fun _ => ?_))

theorem access_pushFrame_ht {w : Who} {cfg : SemCfg} {f : FnId} (s₀ : StG (GMem pick)) :
    HT (KeepM s₀) (LHeap.access (H := GMem pick) w (.pushFrame cfg f)) (fun _ => KeepE s₀) :=
  access_ht _ (closed_keepM s₀) (closed_keepE s₀) (gPush_ht s₀) fun _ _ => rfl

theorem initFn_ht [Who] {m : Module} {f : FnId} {fn : Func} {args : List Val} {site : FnAttrs}
    (hfn : m.funcs[f]? = some fn) (s₀ : StG (GMem pick)) :
    HT (StateKeep s₀) (initFn (H := GMem pick) {} m f args site) (fun _ => KeepE s₀) := by
  simp only [initFn, Module.func?, hfn, pure_bind]
  split
  rotate_left
  · exact HT.bind (Q := fun _ _ => False) HT.throw' fun _ => HT.of_false
  refine HT.bind (ht_of_ops (closed_keep s₀) fun _ => OpsAt.mapM (fun p _ => by
    obtain ⟨v, a⟩ := p
    exact CS.checkAttrs_ops _ _ _) _ _) fun _ => ?_
  refine HT.bind (ht_of_ops (closed_keep s₀) fun _ => by unfold enterActive; ctl_walk) fun _ => ?_
  simp only [pushAct]
  split
  · exact HT.bind (Q := fun _ _ => False) HT.throw' fun _ => HT.of_false
  simp only [bind_assoc]
  refine HT.bind (access_actMark_ht _ s₀) fun _ => ?_
  refine HT.bind (ht_of_ops (closed_keepM s₀) fun _ =>
    OpsAt.modify rfl ⟨rfl, rfl, rfl, Nat.le_refl _⟩) fun _ => ?_
  refine HT.bind (ht_of_ops (closed_keepM s₀) fun _ => by unfold bindRoots; ctl_walk) fun _ => ?_
  exact HT.bind (access_pushFrame_ht s₀) fun _ => HT.pure' fun _ h => h

theorem init_fn_ht [Who] {m : Module} {ct : CallTarget} {f : FnId} {fn : Func}
    (hc : ct.code = .fn f) (hfn : m.funcs[f]? = some fn) (hva : fn.ty.varargs = false)
    (s₀ : StG (GMem pick)) :
    HT (StateKeep s₀) (init (H := GMem pick) {} m ct) (fun _ => KeepE s₀) := by
  unfold init
  simp only [hc, Module.func?, hfn, pure_bind, hva, Bool.false_eq_true, ↓reduceIte]
  repeat' (first
    | exact HT.throw'
    | (refine HT.bind (initFn_ht hfn s₀) fun _ => HT.pure' fun _ h => h)
    | (refine HT.ite' (fun _ => ?_) (fun _ => ?_))
    | split
    | (refine HT.bind_same ?_ fun _ => ?_))

theorem init_decl_ops [Who] {m : Module} {ct : CallTarget} {d : DeclId} (hc : ct.code = .decl d)
    (s : StG (GMem pick)) : OpsAt StateKeep (init (H := GMem pick) {} m ct) s := by
  unfold init
  simp only [hc]
  ctl_walk

theorem fnResume_val_ops [Who] {m : Module} {fr : FnFrame} {v : Val} (s : StG (GMem pick)) :
    OpsAt StateKeep (fnResume (H := GMem pick) m fr (.ret v)) s := by
  unfold fnResume
  ctl_walk

theorem fnStep_br_ops [Who] {m : Module} {fr : FnFrame} {tm : Term} (ht : TermAt m fr tm)
    (hb : (∃ j, tm = .br j) ∨ ∃ c j₁ j₂, tm = .condBr c j₁ j₂) (s : StG (GMem pick)) :
    OpsAt StateKeep (fnStep (H := GMem pick) {} m fr) s := by
  obtain ⟨fn, bk, hf, hbk, hn, htm⟩ := ht
  have h1 : (m.func? fr.fn : MG (GMem pick) Func) = pure fn := by simp only [Module.func?, hf]
  have h2 : (fn.block? fr.blk : MG (GMem pick) Block) = pure bk := by
    simp only [Func.block?, hbk]
  unfold fnStep
  rw [h1, pure_bind, h2, pure_bind]
  rcases hb with ⟨j, rfl⟩ | ⟨c, j₁, j₂, rfl⟩ <;> simp only [hn, htm] <;> ctl_walk

theorem init_fn_none_ht [Who] {m : Module} {ct : CallTarget} {f : FnId}
    (hc : ct.code = .fn f) (hfn : m.funcs[f]? = none) {P : StG (GMem pick) → Prop}
    {Q : CallFrame → StG (GMem pick) → Prop} : HT P (init (H := GMem pick) {} m ct) Q := by
  unfold init
  simp only [hc, Module.func?, hfn]
  first
    | exact HT.throw'
    | exact HT.bind (Q := fun _ _ => False) HT.throw' fun _ => HT.of_false
    | (refine HT.ite' (fun _ => ?_) (fun _ => ?_) <;>
        exact HT.bind (Q := fun _ _ => False) HT.throw' fun _ => HT.of_false)

end HTS

section Main
variable {pick : Pick} {m : Module} {i : Tid} {st₀ : StG (GMem pick)} {st : List CallFrame}

/-- **A `ret`** pops the frame's window off `fwins`. -/
theorem ctl_ret_state {fr : FnFrame} {o : Option Opd} (hsp : m.spawns = true)
    (ht : TermAt m fr (.ret o)) :
    StepCtl pick m i (.mach (.exec (.fn fr) st)) st₀ fun _ s₁ => s₁.addrs = st₀.addrs ∧
      s₁.mem.mem.nwin = st₀.mem.mem.nwin ∧ s₁.mem.mem.fwins = st₀.mem.mem.fwins.tail ∧
      st₀.mem.mem.grp ≤ s₁.mem.mem.grp := by
  intro o' x l nx s₁ hr
  rw [pg_step hsp] at hr
  letI : Who := Who.ofTid i
  refine HT.bind (P := StateKeep st₀) (Q := fun _ => KeepT st₀)
    (tstepT_mach_ht rfl (closed_keep st₀) (closed_keepT st₀) ?_)
    (fun a => ht_raiseDeferred (pick := pick) (Q := fun _ => KeepT st₀) a) o'
    ((Pg pick m).L.set x st₀) l nx s₁ (by exact ⟨rfl, rfl, rfl, Nat.le_refl _⟩) hr
  rw [mstep_exec, map_eq_pure_bind]
  exact HT.bind (Q := fun _ => KeepT st₀) (fnStep_ret_ht ht st₀) fun _ => HT.pure' fun _ h => h


/-- **The entry of a defined function** pushes its window `nwin + 1` on `fwins` (the
function is not variadic; `vaInit`'s `vaPrep` reads the `byval` copies, a walk not done here). -/
theorem ctl_enter_fn_state {ct : CallTarget} {f : FnId} (hsp : m.spawns = true)
    (hc : ct.code = .fn f) (hva : ∀ fn, m.funcs[f]? = some fn → fn.ty.varargs = false) :
    StepCtl pick m i (.mach (.call ct st)) st₀ fun _ s₁ => s₁.addrs = st₀.addrs ∧
      s₁.mem.mem.nwin = st₀.mem.mem.nwin + 1 ∧
      s₁.mem.mem.fwins = (st₀.mem.mem.nwin + 1) :: st₀.mem.mem.fwins ∧
      st₀.mem.mem.grp ≤ s₁.mem.mem.grp := by
  intro o' x l nx s₁ hr
  rw [pg_step hsp] at hr
  letI : Who := Who.ofTid i
  refine HT.bind (P := StateKeep st₀) (Q := fun _ => KeepE st₀)
    (tstepT_mach_ht rfl (closed_keep st₀) (closed_keepE st₀) ?_)
    (fun a => ht_raiseDeferred (pick := pick) (Q := fun _ => KeepE st₀) a) o'
    ((Pg pick m).L.set x st₀) l nx s₁ (by exact ⟨rfl, rfl, rfl, Nat.le_refl _⟩) hr
  rw [mstep_call, map_eq_pure_bind]
  cases hfn : m.funcs[f]? with
  | none => exact HT.bind (Q := fun _ => KeepE st₀) (init_fn_none_ht hc hfn) fun _ => HT.pure' fun _ h => h
  | some fn => exact HT.bind (init_fn_ht hc hfn (hva fn hfn) st₀) fun _ => HT.pure' fun _ h => h


/-! ### `ctl_keep`, per kind (the kinds proved here) -/

theorem stepCtl_keep_mach {ms : MState CallTarget CallFrame Ret} (hsp : m.spawns = true)
    (hn : threadCallAt? m ms = none)
    (h : ∀ _ : Who, HT (StateKeep st₀) (mstep (sem (H := GMem pick) {} m) ms) (fun _ => StateKeep st₀)) :
    StepCtl pick m i (.mach ms) st₀ fun _ s₁ => StateKeep st₀ s₁ := by
  intro o' x l nx s₁ hr
  rw [pg_step hsp] at hr
  letI : Who := Who.ofTid i
  exact HT.bind (P := StateKeep st₀) (Q := fun _ => StateKeep st₀)
    (tstepT_mach_ht hn (closed_keep st₀) (closed_keep st₀) (h _))
    (fun a => ht_raiseDeferred (pick := pick) (Q := fun _ => StateKeep st₀) a) o'
    ((Pg pick m).L.set x st₀) l nx s₁ (by exact ⟨rfl, rfl, rfl, Nat.le_refl _⟩) hr

/-- `ctl_keep` at the entry of a declaration. -/
theorem ctl_keep_decl {ct : CallTarget} {d : DeclId} (hsp : m.spawns = true)
    (hc : ct.code = .decl d) :
    StepCtl pick m i (.mach (.call ct st)) st₀ fun _ s₁ => StateKeep st₀ s₁ :=
  stepCtl_keep_mach hsp rfl fun _ => by
    rw [mstep_call, map_eq_pure_bind]
    exact HT.bind (ht_of_ops (closed_keep st₀) fun _ => init_decl_ops hc _) fun _ =>
      HT.pure' fun _ h => h

/-- `ctl_keep` at a value returned into a function frame. -/
theorem ctl_keep_resume {v : Val} {fr : FnFrame} (hsp : m.spawns = true) :
    StepCtl pick m i (.mach (.ret (.ret v) (.fn fr :: st))) st₀ fun _ s₁ => StateKeep st₀ s₁ :=
  stepCtl_keep_mach hsp rfl fun _ => by
    rw [mstep_ret_cons, map_eq_pure_bind]
    exact HT.bind (ht_of_ops (closed_keep st₀) fun _ => fnResume_val_ops _) fun _ =>
      HT.pure' fun _ h => h

/-- `ctl_keep` at a `br` or a conditional `br`. -/
theorem ctl_keep_br {fr : FnFrame} {tm : Term} (hsp : m.spawns = true) (ht : TermAt m fr tm)
    (hb : (∃ j, tm = .br j) ∨ ∃ c j₁ j₂, tm = .condBr c j₁ j₂) :
    StepCtl pick m i (.mach (.exec (.fn fr) st)) st₀ fun _ s₁ => StateKeep st₀ s₁ :=
  stepCtl_keep_mach hsp rfl fun _ => by
    rw [mstep_exec, map_eq_pure_bind]
    exact HT.bind (ht_of_ops (closed_keep st₀) fun _ => fnStep_br_ops ht hb _) fun _ =>
      HT.pure' fun _ h => h

/-- **A spawned child's state**: no window open, the parent's address table without its `errno`
object (`StG.child`). -/
theorem ctl_spawn_state {e : EnvFrame} {dc : Decl} (hsp : m.spawns = true)
    (hf : threadCallAt? m (.exec (.env e) st) = some (.create, dc, e, st)) :
    StepCtl pick m i (.mach (.exec (.env e) st)) st₀ fun nx s₁ => ∀ c₀ s₀ k kd,
      nx = .spawn c₀ s₀ k kd → s₀.mem.mem.fwins = [] ∧
        s₀.addrs = { s₁.addrs with errno := none } := by
  refine stepCtl_of_inv hsp (fun s => s.addrs = st₀.addrs) (fun _ => rfl) ?_
  letI : Who := Who.ofTid i
  unfold tstepT
  refine HT.bind HT.modify' fun _ => ?_
  refine HT.pre (P' := fun s => s.addrs = st₀.addrs) ?_ fun s ⟨s0, h, hs⟩ => hs ▸ h
  dsimp only
  rw [hf]
  dsimp only
  exact ht_threadCall_createA (s₀ := st₀) (R := fun _ => True) (fun _ h => h) HT.any
    (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => by
      cases h
      exact ⟨rfl, rfl⟩

end Main

end LLVM2Lean.IR.ThreadWalk
