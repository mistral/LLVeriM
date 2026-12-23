import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.CtlState
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.ViewsAll

/-!
# The end state of every thread step of the fragment, by kind (windows, address table)

The guessing heap's requests keep the windows' counters of defined functions (`GThread.nwin`,
`GThread.fwins`) but for an activation's entry and exit and a frame's push (`CK.kp_access`, from
`CK.gOwn_gc` and a walk of each `g*` definition); with the address table, which no request writes,
they make the projection `CK.KP` that the frame steps at `load`, `store`, `atomicrmw` and `alloca`
keep (`CK.ctl_kp_inst`, a `Fixes` walk whose leaves are `Acc`'s and `CS`'s walks). With the kinds
`CS`'s walk keeps (`CtlState.lean`; the end, a return into an environment frame, `bin`, `icmp`,
proved here as `CtlRest.lean` does), `ctl_kp_of` covers every kind of a well-formed control of
the fragment but the set-up, a defined function's entry, a frame at `ret` and `pthread_exit`, from
three kinds left as hypotheses: a call instruction (`beginCall`'s walk), `pthread_create` and
`pthread_join`, and the answers (whose `withLimits` enters and exits an activation, so `fwins` is
kept only across the pair, not at each request). `ctl_win_of` and `ctl_addrs_of` are the fragment
forms of the window facts (`ctl_win`) and of `ctl_addrs`, from those hypotheses.

In `WinStep`, `pthread_exit` runs `actExit` for every open activation (`freeThreadStack`), so it
pops `fwins`; the "kept" case asks the step not to end the thread.
-/

set_option linter.unusedSectionVars false

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

namespace LLVM2Lean.IR.ThreadWalk

namespace CK

section Heap
variable {pick : Pick} {α β : Type}

/-- **The address table and the windows' counters of defined functions.** -/
def KP (s : StG (GMem pick)) : Addrs × Nat × List Nat := (s.addrs, s.mem.mem.nwin, s.mem.mem.fwins)

/-- The windows' counters of a thread part. -/
def GC (g : GThread pick) : Nat × List Nat := (g.nwin, g.fwins)

/-- A request that is no activation's entry or exit and no frame's push. -/
def CtrFree {β : Type} : CReq β → Prop
  | .actMark _ => False
  | .actExit => False
  | .pushFrame _ _ => False
  | _ => True

theorem kp_liftG (f : GThread pick → Except Outcome (β × GThread pick))
    (hf : ∀ g v g', f g = .ok (v, g') → GC g' = GC g) : Fixes KP (liftG pick f) := by
  refine Fixes.of_run fun o s l r s' h => ?_
  unfold liftG at h
  rw [SemM.run_bind, get_run] at h
  simp only [T.ret_bind, T.prepend_nil] at h
  cases hfs : f s.mem.mem with
  | error e => rw [hfs] at h; cases h; rfl
  | ok p =>
    obtain ⟨v, g'⟩ := p
    rw [hfs] at h
    cases h
    have e := hf _ _ _ hfs
    simp only [GC, Prod.mk.injEq] at e
    show (s.addrs, g'.nwin, g'.fwins) = (s.addrs, s.mem.mem.nwin, s.mem.mem.fwins)
    rw [e.1, e.2]

theorem kp_choose (k : ChoiceKind) : Fixes KP (choose k : MG (GMem pick) Nat) :=
  Fixes.of_run fun o s l r s' h => by
    rw [SemM.run, choose_run] at h
    simp only [T.pure_eq, T.ret.injEq, Prod.mk.injEq] at h
    rw [← h.2.2]; rfl

theorem kp_chooseInt : Fixes KP (chooseInt : MG (GMem pick) Nat) := kp_choose _

theorem kp_grpNext [Who] : Fixes KP (grpNext pick) := by
  unfold grpNext
  refine FixesFrom.to_fixes fun _ => FixesFrom.get_bind fun s hs => ?_
  exact FixesFrom.bind (FixesFrom.set' (by rw [← hs]; rfl)) fun _ =>
    FixesFrom.of_fixes (Fixes.pure' _)

theorem kp_issue (q : BReq β) : Fixes KP (issue pick q) := by
  unfold issue
  refine Fixes.bind kp_chooseInt fun _ => ?_
  refine FixesFrom.to_fixes fun _ => FixesFrom.get_bind fun s hs => ?_
  exact FixesFrom.bind (FixesFrom.set' (by rw [← hs]; rfl)) fun _ =>
    FixesFrom.of_fixes (Fixes.pure' _)

theorem kp_issueG [Who] (mk : Nat → BReq β) : Fixes KP (issueG pick mk) := by
  unfold issueG
  exact Fixes.bind kp_grpNext fun _ => kp_issue _

theorem kp_ub (w : String) : Fixes KP (ub w : MG (GMem pick) α) := Fixes.throw' _
theorem kp_unsupported (w : String) : Fixes KP (unsupported w : MG (GMem pick) α) := Fixes.throw' _

/-! ### The thread part's own code keeps the counters -/

theorem ebind_ok {ε γ δ : Type} {x : Except ε γ} {f : γ → Except ε δ} {b : δ}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem emap_ok {ε γ δ : Type} {x : Except ε γ} {f : γ → δ} {b : δ}
    (h : Except.map f x = .ok b) : ∃ a, x = .ok a ∧ f a = b := by
  cases x with
  | error e => cases h
  | ok a => cases h; exact ⟨a, rfl, rfl⟩

theorem foldl_live_gc (l : Live) : ∀ (bs : List BlockId) (g : GThread pick),
    GC (bs.foldl (fun g b => g.setLive b l) g) = GC g
  | [], _ => rfl
  | b :: bs, g => by
    simp only [List.foldl_cons]
    rw [foldl_live_gc l bs]; rfl

theorem endAll_gc (g : GThread pick) (bs : List BlockId) : GC (g.endAll bs) = GC g :=
  foldl_live_gc _ bs g

theorem freeAll_gc (g : GThread pick) (bs : List BlockId) : GC (g.freeAll bs) = GC g :=
  foldl_live_gc _ bs g

theorem alloc_gc [Who] {g g' : GThread pick} {size align : Nat} {kind : Kind} {live : Live} {c : Nat}
    {u l : Bool} {sp : AddrSpace} {rg : Region} {cp : Bool} {p : Ptr}
    (h : g.alloc size align kind live c u l sp rg cp = .ok (p, g')) : GC g' = GC g := by
  unfold GThread.alloc at h
  cases hp : gPlace (Concurrency.Tid.enc Who.tid) g.bump size (max align 1) c with
  | none => rw [hp] at h; cases h
  | some xb =>
    obtain ⟨x, bump⟩ := xb
    rw [hp] at h
    dsimp only at h
    split at h
    · split at h
      · cases h; rfl
      · cases h
    · cases h

theorem alloca_gc [Who] {g g' : GThread pick} {size align : Nat} {d : Bool} {c : Nat} {p : Ptr}
    (h : g.alloca size align d c = .ok (p, g')) : GC g' = GC g := by
  unfold GThread.alloca at h
  split at h
  · cases h
  · split at h
    · simp only [Mem.ub] at h; cases h
    · obtain ⟨⟨p', g''⟩, h1, h2⟩ := ebind_ok h
      cases h2
      have := alloc_gc h1
      exact this

theorem malloc_gc [Who] {g g' : GThread pick} {fam : Fam} {size align : Nat} {ok : Bool} {c : Nat}
    {p : Ptr} (h : g.malloc fam size align ok c = .ok (p, g')) : GC g' = GC g := by
  unfold GThread.malloc at h
  split at h
  · cases h; rfl
  · exact alloc_gc h

theorem calloc_gc [Who] {g g' : GThread pick} {k n : Nat} {ok : Bool} {c : Nat}
    {p : Ptr} (h : g.calloc k n ok c = .ok (p, g')) : GC g' = GC g := by
  unfold GThread.calloc at h
  dsimp only at h
  split at h
  · cases h; rfl
  · obtain ⟨⟨p', g''⟩, h1, h2⟩ := ebind_ok h
    have := malloc_gc h1
    dsimp only at h2
    split at h2
    · cases h2; exact this
    · cases h2; exact this

theorem allocCopy_gc [Who] {g g' : GThread pick} {size align : Nat} {bs : List Byte} {c : Nat}
    {p : Ptr} (h : g.allocCopy size align bs c = .ok (p, g')) : GC g' = GC g := by
  unfold GThread.allocCopy at h
  obtain ⟨⟨p', g''⟩, h1, h2⟩ := ebind_ok h
  cases h2
  have := alloc_gc h1
  exact this

theorem free_gc {g g' : GThread pick} {fam : Fam} {p : PPtr}
    (h : g.free fam p = .ok g') : GC g' = GC g := by
  unfold GThread.free at h
  repeat' (first | (cases h; done) | (cases h; rfl) | split at h | (simp only [Mem.ub] at h))

theorem lifetime_gc {g g' : GThread pick} {st : Bool} {p : PPtr}
    (h : g.lifetime st p = .ok g') : GC g' = GC g := by
  unfold GThread.lifetime at h
  repeat' (first | (cases h; done) | (cases h; rfl) | split at h | (simp only [Mem.ub] at h))

theorem popFrame_gc {g g' : GThread pick} (h : g.popFrame = .ok g') : GC g' = GC g := by
  unfold GThread.popFrame at h
  split at h
  · cases h
  · cases h; exact endAll_gc _ _

theorem stacksave_gc [Who] {g g' : GThread pick} {c : Nat} {p : Ptr}
    (h : g.stacksave c = .ok (p, g')) : GC g' = GC g := by
  unfold GThread.stacksave at h
  obtain ⟨⟨p', g''⟩, h1, h2⟩ := ebind_ok h
  have := alloca_gc h1
  dsimp only at h2
  split at h2
  · cases h2; exact this
  · cases h2

theorem stackrestore_gc {g g' : GThread pick} {tok : PPtr}
    (h : g.stackrestore tok = .ok g') : GC g' = GC g := by
  unfold GThread.stackrestore at h
  repeat' (first
    | (cases h; done)
    | (cases h; exact endAll_gc _ _)
    | split at h
    | (simp only [bind, Except.bind, pure, Except.pure] at h)
    | (dsimp only at h))

theorem gOwn_gc [Who] {r : CReq β} (hr : CtrFree r) {g g' : GThread pick} {v : β}
    (h : gOwn r g = .ok (v, g')) : GC g' = GC g := by
  cases r <;> simp only [CtrFree] at hr <;> simp only [gOwn] at h
  all_goals first
    | (cases h; done)
    | (cases h; rfl)
    | exact alloca_gc h
    | exact malloc_gc h
    | exact calloc_gc h
    | exact allocCopy_gc h
    | exact alloc_gc h
    | exact stacksave_gc h
    | (obtain ⟨a, h1, h2⟩ := emap_ok h; cases h2; rfl)
    | (obtain ⟨a, h1, h2⟩ := emap_ok h; cases h2; exact free_gc h1)
    | (obtain ⟨a, h1, h2⟩ := emap_ok h; cases h2; exact lifetime_gc h1)
    | (obtain ⟨a, h1, h2⟩ := emap_ok h; cases h2; exact popFrame_gc h1)
    | (obtain ⟨a, h1, h2⟩ := emap_ok h; cases h2; exact stackrestore_gc h1)
    | (cases h; exact freeAll_gc _ _)
    | (split at h <;> (cases h; first | rfl | exact endAll_gc _ _))
    | (obtain ⟨⟨a, b⟩, h1, h2⟩ := emap_ok h; cases h2; rfl)


/-! ### The requests -/

theorem kp_of_keeps {x : MG (GMem pick) α} (h : ∀ s, Acc.KeepsA x s) : Fixes KP x :=
  Fixes.of_run fun o s l r s' hr => by
    obtain ⟨_, _, _, h1, h2⟩ := h s o l r s' hr
    have e := congrArg Prod.snd h1
    simp only [Prod.mk.injEq] at e
    show (s'.addrs, s'.mem.mem.nwin, s'.mem.mem.fwins) = (s.addrs, s.mem.mem.nwin, s.mem.mem.fwins)
    rw [h2, e.1, e.2.1]

theorem kp_kAccess [Who] {r : CReq β} (hr : CtrFree r) : Fixes KP (kAccess pick r) :=
  kp_liftG _ fun _ _ _ h => gOwn_gc hr h

syntax "kp_leaf" : tactic
macro_rules | `(tactic| kp_leaf) => `(tactic| with_reducible exact Fixes.pure' _)
macro_rules | `(tactic| kp_leaf) => `(tactic| with_reducible exact Fixes.throw' _)
macro_rules | `(tactic| kp_leaf) => `(tactic| with_reducible exact Fixes.get')
macro_rules | `(tactic| kp_leaf) => `(tactic| with_reducible exact Fixes.throwThe' _)
macro_rules | `(tactic| kp_leaf) => `(tactic| with_reducible exact Fixes.liftExcept' _)
macro_rules | `(tactic| kp_leaf) => `(tactic| with_reducible exact kp_ub _)
macro_rules | `(tactic| kp_leaf) => `(tactic| with_reducible exact kp_unsupported _)
macro_rules | `(tactic| kp_leaf) => `(tactic| with_reducible exact kp_chooseInt)
macro_rules | `(tactic| kp_leaf) => `(tactic| with_reducible exact kp_issueG _)
macro_rules | `(tactic| kp_leaf) => `(tactic| with_reducible exact kp_kAccess (by first | assumption | trivial))
macro_rules | `(tactic| kp_leaf) => `(tactic| ((with_reducible refine kp_kAccess ?_); trivial))
macro_rules | `(tactic| kp_leaf) => `(tactic| ((with_reducible refine kp_liftG _ ?_); intro _ _ _ e; cases e; first | rfl | (split <;> rfl)))
macro_rules | `(tactic| kp_leaf) => `(tactic| ((with_reducible refine kp_liftG _ ?_); intro _ _ _ e; obtain ⟨_, _, h2⟩ := emap_ok e; cases h2; rfl))
macro_rules | `(tactic| kp_leaf) => `(tactic| with_reducible exact kp_of_keeps fun _ => Acc.setMem_keeps _)

/-- The walk of a proof of `Fixes KP`. -/
macro "kp_steps" : tactic => `(tactic| repeat' (first
    | with_reducible refine Fixes.bind ?_ fun _ => ?_
    | with_reducible refine Fixes.map ?_
    | with_reducible refine Fixes.seq_right ?_ ?_
    | with_reducible refine Fixes.discard ?_
    | with_reducible refine Fixes.forIn_list fun _ _ => ?_
    | with_reducible refine Fixes.mapM_list fun _ => ?_
    | with_reducible refine Fixes.foldlM_list fun _ _ => ?_
    | ((with_reducible refine Fixes.modify' ?_); intro _; rfl)
    | with_reducible refine Fixes.ite' (fun _ => ?_) (fun _ => ?_)
    | with_reducible refine Fixes.dite' (fun _ => ?_) (fun _ => ?_)
    | with_reducible refine Fixes.tryCatch' ?_ fun _ => ?_
    | kp_leaf
    | split
    | unfold getMem
    | unfold liftExcept
    | dsimp only))

variable [Who]

theorem kp_gRd : Fixes KP (gRd pick) := by unfold gRd; kp_steps
macro_rules | `(tactic| kp_leaf) => `(tactic| with_reducible exact kp_gRd)
theorem kp_recCheck {r : CReq β} (_hr : CtrFree r) : Fixes KP (recCheck pick r) := by
  unfold recCheck; kp_steps
macro_rules | `(tactic| kp_leaf) => `(tactic| with_reducible exact kp_recCheck (by first | assumption | trivial))
theorem kp_gLiveCheck (x : AccLoc) (w z : Bool) : Fixes KP (gLiveCheck pick x w z) := by
  unfold gLiveCheck; kp_steps
macro_rules | `(tactic| kp_leaf) => `(tactic| with_reducible exact kp_gLiveCheck _ _ _)
theorem kp_gLiveOf (b : BlockId) : Fixes KP (gLiveOf pick b) := by unfold gLiveOf; kp_steps
macro_rules | `(tactic| kp_leaf) => `(tactic| with_reducible exact kp_gLiveOf _)

theorem kp_guessRead {r : CReq β} (hr : CtrFree r) (md : AccMode) (x : AccLoc) :
    Fixes KP (guessRead pick r md x) := by unfold guessRead; kp_steps
theorem kp_gRmw (t : Ty) (p : PPtr) (a : Nat) (f : Mem.RmwUpd) (upd fail : Atomic) (x : AccLoc) :
    Fixes KP (gRmw pick t p a f upd fail x) := by
  have hr : CtrFree (CReq.rmw t p a f upd fail) := trivial
  unfold gRmw; kp_steps
set_option maxHeartbeats 1000000 in
theorem kp_gCopy (r : CReq Unit) (hr : CtrFree r) (xs xd : AccLoc) : Fixes KP (gCopy pick r xs xd) := by
  unfold gCopy; kp_steps
theorem kp_gWrite {r : CReq β} (hr : CtrFree r) : Fixes KP (gWrite pick r) := by
  unfold gWrite; kp_steps
theorem kp_gWriteChk {r : CReq β} (hr : CtrFree r) (x : AccLoc) : Fixes KP (gWriteChk pick r x) := by
  unfold gWriteChk; kp_steps
theorem kp_gStoreBack (r : CReq Unit) (hr : CtrFree r) (x : AccLoc) :
    Fixes KP (gStoreBack pick r x) := by unfold gStoreBack; kp_steps
theorem kp_gLifetimeEnd (r : CReq Unit) (hr : CtrFree r) (p : PPtr) :
    Fixes KP (gLifetimeEnd pick r p) := by unfold gLifetimeEnd; kp_steps

macro_rules | `(tactic| kp_leaf) => `(tactic| with_reducible exact kp_guessRead (by first | assumption | trivial) _ _)
macro_rules | `(tactic| kp_leaf) => `(tactic| with_reducible exact kp_gRmw _ _ _ _ _ _ _)
macro_rules | `(tactic| kp_leaf) => `(tactic| with_reducible exact kp_gCopy _ (by first | assumption | trivial) _ _)
macro_rules | `(tactic| kp_leaf) => `(tactic| with_reducible exact kp_gWrite (by first | assumption | trivial))
macro_rules | `(tactic| kp_leaf) => `(tactic| with_reducible exact kp_gWriteChk (by first | assumption | trivial) _)
macro_rules | `(tactic| kp_leaf) => `(tactic| with_reducible exact kp_gStoreBack _ (by first | assumption | trivial) _)
macro_rules | `(tactic| kp_leaf) => `(tactic| with_reducible exact kp_gLifetimeEnd _ (by first | assumption | trivial) _)

theorem kp_gMark (p : Ptr) : Fixes KP (gMark pick p) := by unfold gMark; kp_steps
theorem kp_gHeapMark (p : Ptr) : Fixes KP (gHeapMark pick p) := by unfold gHeapMark; kp_steps

macro_rules | `(tactic| kp_leaf) => `(tactic| with_reducible exact kp_gMark _)
macro_rules | `(tactic| kp_leaf) => `(tactic| with_reducible exact kp_gHeapMark _)

theorem kp_gHeapAlloc {r : CReq Ptr} (hr : CtrFree r) : Fixes KP (gHeapAlloc pick r) := by
  unfold gHeapAlloc; kp_steps
theorem kp_gHeapAllocW {r : CReq Ptr} (hr : CtrFree r) : Fixes KP (gHeapAllocW pick r) := by
  unfold gHeapAllocW; kp_steps
theorem kp_gAlloc {r : CReq Ptr} (hr : CtrFree r) : Fixes KP (gAlloc pick r) := by
  unfold gAlloc; kp_steps
theorem kp_gAllocW {r : CReq Ptr} (hr : CtrFree r) : Fixes KP (gAllocW pick r) := by
  unfold gAllocW; kp_steps
theorem kp_gFree (r : CReq Unit) (hr : CtrFree r) (p : PPtr) : Fixes KP (gFree pick r p) := by
  unfold gFree; kp_steps
theorem kp_gEnds {r : CReq β} (hr : CtrFree r) (v : Byte) (ended : Mem → Mem → List BlockId) :
    Fixes KP (gEnds pick r v ended) := by unfold gEnds; kp_steps
theorem kp_gDead {r : CReq β} (hr : CtrFree r) (ended : Mem → Mem → List BlockId) :
    Fixes KP (gDead pick r ended) := by unfold gDead; kp_steps
theorem kp_gHide (r : CReq Unit) (hr : CtrFree r) (h : Bool) (bs : Mem → List BlockId) :
    Fixes KP (gHide pick r h bs) := by unfold gHide; kp_steps
theorem kp_gPop (r : CReq Unit) (hr : CtrFree r) : Fixes KP (gPop pick r) := by
  unfold gPop; kp_steps
theorem kp_gLifetime (r : CReq Unit) (hr : CtrFree r) (start : Bool) (p : PPtr) :
    Fixes KP (gLifetime pick r start p) := by unfold gLifetime; kp_steps

macro_rules | `(tactic| kp_leaf) => `(tactic| with_reducible exact kp_gHeapAlloc (by first | assumption | trivial))
macro_rules | `(tactic| kp_leaf) => `(tactic| with_reducible exact kp_gHeapAllocW (by first | assumption | trivial))
macro_rules | `(tactic| kp_leaf) => `(tactic| with_reducible exact kp_gAlloc (by first | assumption | trivial))
macro_rules | `(tactic| kp_leaf) => `(tactic| with_reducible exact kp_gAllocW (by first | assumption | trivial))
macro_rules | `(tactic| kp_leaf) => `(tactic| with_reducible exact kp_gFree _ (by first | assumption | trivial) _)
macro_rules | `(tactic| kp_leaf) => `(tactic| with_reducible exact kp_gEnds (by first | assumption | trivial) _ _)
macro_rules | `(tactic| kp_leaf) => `(tactic| with_reducible exact kp_gDead (by first | assumption | trivial) _)
macro_rules | `(tactic| kp_leaf) => `(tactic| with_reducible exact kp_gHide _ (by first | assumption | trivial) _ _)
macro_rules | `(tactic| kp_leaf) => `(tactic| with_reducible exact kp_gPop _ (by first | assumption | trivial))
macro_rules | `(tactic| kp_leaf) => `(tactic| with_reducible exact kp_gLifetime _ (by first | assumption | trivial) _ _)

theorem kp_gAllocKept {r : CReq Ptr} (hr : CtrFree r) : Fixes KP (gAllocKept pick r) := by
  unfold gAllocKept gKeptMark; kp_steps

set_option maxHeartbeats 4000000 in
theorem kp_gAccess {r : CReq β} (hr : CtrFree r) : Fixes KP (gAccess pick r) := by
  cases r
  case allocGlobal kept =>
    cases kept
    · unfold gAccess; kp_steps
    · unfold gAccess; exact kp_gAllocKept hr
  all_goals first | exact False.elim hr | (unfold gAccess; kp_steps)

theorem kp_gGrp : Fixes KP (gGrp pick) := by unfold gGrp; kp_steps
theorem kp_gRootMarks (ms : List (Nat × Nat × Nat × Keep)) : Fixes KP (gRootMarks pick ms) := by
  unfold gRootMarks; kp_steps

/-- **A request that is no activation's entry or exit and no frame's push keeps the address
table and the windows' counters.** -/
theorem kp_access (w : Who) {r : CReq β} (hr : CtrFree r) :
    Fixes KP (LHeap.access (H := GMem pick) w r) := by
  rw [access_gmem]
  unfold gOrdered gRoots
  refine Fixes.bind (Fixes.bind kp_gGrp fun _ => Fixes.bind (kp_gAccess hr) fun _ =>
    Fixes.bind kp_gGrp fun _ => Fixes.bind (kp_gRootMarks _) fun _ => Fixes.pure' _) fun _ => ?_
  exact Fixes.bind (kp_of_keeps fun _ => Acc.ordered_keeps _) fun _ => Fixes.pure' _

end Heap

/-! ### The frame steps -/

section Inst
variable {pick : Pick} {α β : Type} {m : Module}

theorem kp_of_sk {x : MG (GMem pick) α} (h : ∀ s, OpsAt StateKeep x s) : Fixes KP x :=
  Fixes.of_run fun o s l r s' hr => by
    obtain ⟨_, _, _, h1, h2, h3, _⟩ := h s o l r s' hr
    show (s'.addrs, s'.mem.mem.nwin, s'.mem.mem.fwins) = (s.addrs, s.mem.mem.nwin, s.mem.mem.fwins)
    rw [h1, h2, h3]

syntax "kp_ileaf" : tactic
macro_rules | `(tactic| kp_ileaf) => `(tactic| with_reducible exact kp_of_sk fun _ => CS.checkR_ops _ _ _ _)

/-- The walk of a frame step: `kp_steps`, with the request and the walks of `Acc` and `CS` as
leaves. -/
macro "kp_isteps" : tactic => `(tactic| repeat' (first
    | with_reducible refine Fixes.bind ?_ fun _ => ?_
    | with_reducible refine Fixes.map ?_
    | with_reducible refine Fixes.seq_right ?_ ?_
    | with_reducible refine Fixes.discard ?_
    | with_reducible refine Fixes.forIn_list fun _ _ => ?_
    | with_reducible refine Fixes.mapM_list fun _ => ?_
    | with_reducible refine Fixes.foldlM_list fun _ _ => ?_
    | ((with_reducible refine Fixes.modify' ?_); intro _; rfl)
    | with_reducible refine Fixes.ite' (fun _ => ?_) (fun _ => ?_)
    | with_reducible refine Fixes.dite' (fun _ => ?_) (fun _ => ?_)
    | with_reducible refine Fixes.tryCatch' ?_ fun _ => ?_
    | kp_leaf
    | ((with_reducible refine kp_access _ ?_); trivial)
    | kp_ileaf
    | split
    | (focus refine kp_of_keeps fun _ => ?_; kwalk; done)
    | (focus refine kp_of_sk fun _ => ?_
             semwalk (disch := first | rfl | trivial |
               exact CS.WinR.of_ctr _ _ rfl rfl rfl (by first | exact Nat.le_refl _ | exact Nat.le_succ _) |
               apply_assumption)
             done)
    | dsimp only))

variable [Who]

@[semwalk] theorem kp_ub' (w : String) : Fixes KP (ub (H := GMem pick) (α := α) w) := Fixes.throw' _
@[semwalk] theorem kp_unsupported' (w : String) :
    Fixes KP (unsupported (H := GMem pick) (α := α) w) := Fixes.throw' _
@[semwalk] theorem kp_checkR (p : Ptr) (n a : Nat) (acc : Mem.Access) :
    Fixes KP (checkR (H := GMem pick) p n a acc) := kp_of_sk fun _ => CS.checkR_ops _ _ _ _
@[semwalk] theorem kp_fixedR (p : PPtr) : Fixes KP (p.fixedR (H := GMem pick)) :=
  kp_of_sk fun _ => CS.PPtr.fixedR_ops _

theorem kp_volatilePre (ok : Bool) (what : String) (p : PPtr) (n a : Nat) (acc : Mem.Access) :
    Fixes KP (volatilePre (H := GMem pick) ok what p n a acc) := by
  unfold volatilePre; semwalk (disch := first | rfl | (intros; rfl) | apply_assumption)
macro_rules | `(tactic| kp_ileaf) => `(tactic| with_reducible exact kp_volatilePre _ _ _ _ _ _)

set_option maxHeartbeats 1000000 in
theorem kp_exec_load (ρ : Env) (t : Ty) (p : Opd) (al : Nat) (vol : Bool) (md : ValMd)
    (ao : Option Atomic) (sp : AccSpace) (ur : List Nat) (fp : FpCfg) (sl : I2PSlice)
    (tgt : Target) :
    Fixes KP (Inst.exec (H := GMem pick) ρ (.load t p al vol md ao sp) ur fp sl tgt) := by
  simp only [Inst.exec]; kp_isteps
set_option maxHeartbeats 1000000 in
theorem kp_exec_store (ρ : Env) (t : Ty) (v p : Opd) (al : Nat) (vol : Bool)
    (ao : Option Atomic) (sp : AccSpace) (ur : List Nat) (fp : FpCfg) (sl : I2PSlice)
    (tgt : Target) :
    Fixes KP (Inst.exec (H := GMem pick) ρ (.store t v p al vol ao sp) ur fp sl tgt) := by
  simp only [Inst.exec]; kp_isteps
set_option maxHeartbeats 2000000 in
theorem kp_exec_rmw (ρ : Env) (op : RmwOp) (t : Ty) (p v : Opd) (al : Nat) (vol : Bool)
    (a : Atomic) (sp : AccSpace) (ur : List Nat) (fp : FpCfg) (sl : I2PSlice) (tgt : Target) :
    Fixes KP (Inst.exec (H := GMem pick) ρ (.atomicrmw op t p v al vol a sp) ur fp sl tgt) := by
  simp only [Inst.exec]; kp_isteps
set_option maxHeartbeats 1000000 in
theorem kp_allocaStep (cfg : SemCfg) (ρ : Env) (st sd : Bool) (t : Ty) (cw : Nat) (count : Opd)
    (al : Nat) : Fixes KP (allocaStep (H := GMem pick) cfg ρ st sd t cw count al) := by
  unfold allocaStep; kp_isteps

macro_rules | `(tactic| kp_ileaf) => `(tactic| with_reducible exact kp_exec_load _ _ _ _ _ _ _ _ _ _ _ _)
macro_rules | `(tactic| kp_ileaf) => `(tactic| with_reducible exact kp_exec_store _ _ _ _ _ _ _ _ _ _ _ _)
macro_rules | `(tactic| kp_ileaf) => `(tactic| with_reducible exact kp_exec_rmw _ _ _ _ _ _ _ _ _ _ _ _ _)
macro_rules | `(tactic| kp_ileaf) => `(tactic| with_reducible exact kp_allocaStep _ _ _ _ _ _ _ _)

end Inst

section Bridge
variable {pick : Pick} {α : Type} {m : Module} {i : Tid} {st₀ : StG (GMem pick)}

theorem closed_kp (A : Addrs × Nat × List Nat) : SClosed fun s : StG (GMem pick) => KP s = A :=
  fun s s₁ h k => by
    obtain ⟨h1, h2, h3, _⟩ := k
    show (s₁.addrs, s₁.mem.mem.nwin, s₁.mem.mem.fwins) = A
    rw [h1, h2, h3]; exact h

theorem ht_kp {x : MG (GMem pick) α} (h : Fixes KP x) (A : Addrs × Nat × List Nat) :
    HT (fun s : StG (GMem pick) => KP s = A) x (fun _ s => KP s = A) :=
  fun _ _ _ _ _ hp hr => (h.run hr).trans hp

/-- **A machine step away from the thread library that keeps the address table and the windows'
counters** on every run. -/
theorem stepCtl_kp_mach {ms : MState CallTarget CallFrame Ret} (hsp : m.spawns = true)
    (hn : threadCallAt? m ms = none)
    (h : ∀ _ : Who, Fixes KP (mstep (sem (H := GMem pick) {} m) ms)) :
    StepCtl pick m i (.mach ms) st₀ fun _ s₁ => KP s₁ = KP st₀ := by
  intro o' x l nx s₁ hr
  rw [pg_step hsp] at hr
  letI : Who := Who.ofTid i
  exact HT.bind (P := fun s => KP s = KP st₀) (Q := fun _ s => KP s = KP st₀)
    (tstepT_mach_ht hn (closed_kp _) (closed_kp _) (ht_kp (h _) _))
    (fun a => ht_raiseDeferred (pick := pick) (Q := fun _ s => KP s = KP st₀) a) o'
    ((Pg pick m).L.set x st₀) l nx s₁
    (closed_kp (KP st₀) st₀ _ rfl (by exact ⟨rfl, rfl, rfl, Nat.le_refl _⟩)) hr

/-- **A frame step at an instruction of the fragment other than `bin` and `icmp`** keeps the address
table and the windows' counters. -/
theorem kp_fnStep_inst [Who] {fr : FnFrame} {ins : Inst} (hi : InstAt m fr ins)
    (hin : ins.inFrag = true) (hb : ∀ op fl w a b ln, ins ≠ .bin op fl w a b ln)
    (hc : ∀ pr ss t a b, ins ≠ .icmp pr ss t a b) (hcl : ∀ c, ins ≠ .call c) :
    Fixes KP (fnStep (H := GMem pick) {} m fr) := by
  obtain ⟨fn, bk, hf, hbk, hi⟩ := hi
  have h1 : (m.func? fr.fn : MG (GMem pick) Func) = pure fn := by simp only [Module.func?, hf]
  have h2 : (fn.block? fr.blk : MG (GMem pick) Block) = pure bk := by simp only [Func.block?, hbk]
  unfold fnStep
  rw [h1, pure_bind, h2, pure_bind]
  cases ins with
  | call c => exact absurd rfl (hcl c)
  | bin op fl w a b ln => exact absurd rfl (hb op fl w a b ln)
  | icmp pr ss t a b => exact absurd rfl (hc pr ss t a b)
  | alloca => simp only [hi]; kp_isteps
  | load => simp only [hi]; kp_isteps
  | store => simp only [hi]; kp_isteps
  | atomicrmw => simp only [hi]; kp_isteps
  | _ => simp only [Inst.inFrag] at hin; exact absurd hin (by decide)

/-- **`ctl_keep` at an instruction of the fragment other than `bin`, `icmp` and a call**: `load`,
`store`, `atomicrmw`, `alloca`. -/
theorem ctl_kp_inst {fr : FnFrame} {st : List CallFrame} {ins : Inst} (hsp : m.spawns = true)
    (hi : InstAt m fr ins) (hin : ins.inFrag = true) (hb : ∀ op fl w a b ln, ins ≠ .bin op fl w a b ln)
    (hc : ∀ pr ss t a b, ins ≠ .icmp pr ss t a b) (hcl : ∀ c, ins ≠ .call c) :
    StepCtl pick m i (.mach (.exec (.fn fr) st)) st₀ fun _ s₁ => KP s₁ = KP st₀ :=
  stepCtl_kp_mach hsp rfl fun _ => by
    rw [mstep_exec, map_eq_pure_bind]
    exact Fixes.bind (kp_fnStep_inst hi hin hb hc hcl) fun _ => Fixes.pure' _

end Bridge



/-! ## The kinds kept by `CS`'s walk (as `CtlRest.lean`'s, proved here) -/

section Keep
variable {pick : Pick} {m : Module} {i : Tid} {st₀ : StG (GMem pick)} {st : List CallFrame}

theorem kp_of_stateKeep {s₁ : StG (GMem pick)} (h : StateKeep st₀ s₁) : KP s₁ = KP st₀ := by
  obtain ⟨h1, h2, h3, _⟩ := h
  show (s₁.addrs, s₁.mem.mem.nwin, s₁.mem.mem.fwins) = (st₀.addrs, st₀.mem.mem.nwin, st₀.mem.mem.fwins)
  rw [h1, h2, h3]

theorem stepCtl_kp_of_keep {c : TCtlG (GMem pick)}
    (h : StepCtl pick m i c st₀ fun _ s₁ => StateKeep st₀ s₁) :
    StepCtl pick m i c st₀ fun _ s₁ => KP s₁ = KP st₀ :=
  fun o x l nx s₁ hr => kp_of_stateKeep (h o x l nx s₁ hr)

theorem ck_keep_end {r : Ret} (hsp : m.spawns = true) :
    StepCtl pick m i (.mach (.ret r [])) st₀ fun _ s₁ => StateKeep st₀ s₁ :=
  stepCtl_keep_mach hsp rfl fun _ => by
    rw [mstep_ret_nil]; exact HT.pure' fun _ h => h

theorem ck_envResume_ops [Who] (e : EnvFrame) (r : Ret) (s : StG (GMem pick)) :
    OpsAt StateKeep (EnvFrame.resume (H := GMem pick) e r) s := by
  unfold EnvFrame.resume
  cases r <;> dsimp only <;> split <;> (try simp only [wholeMem_gmem]) <;>
    semwalk (disch := first | rfl | trivial |
      exact CS.WinR.of_ctr _ _ rfl rfl rfl (by first | exact Nat.le_refl _ | exact Nat.le_succ _) |
      apply_assumption)

theorem ck_keep_resume_env {r : Ret} {e : EnvFrame} (hsp : m.spawns = true) :
    StepCtl pick m i (.mach (.ret r (.env e :: st))) st₀ fun _ s₁ => StateKeep st₀ s₁ :=
  stepCtl_keep_mach hsp rfl fun _ => by
    rw [mstep_ret_cons, map_eq_pure_bind]
    exact HT.bind (ht_of_ops (closed_keep st₀) fun _ => ck_envResume_ops e r _) fun _ =>
      HT.pure' fun _ h => h

theorem ck_keep_exec_of {fr : FnFrame} (hsp : m.spawns = true)
    (h : ∀ _ : Who, ∀ s, OpsAt StateKeep (fnStep (H := GMem pick) {} m fr) s) :
    StepCtl pick m i (.mach (.exec (.fn fr) st)) st₀ fun _ s₁ => StateKeep st₀ s₁ :=
  stepCtl_keep_mach hsp rfl fun w => by
    rw [mstep_exec, map_eq_pure_bind]
    exact HT.bind (ht_of_ops (closed_keep st₀) fun _ => h w _) fun _ => HT.pure' fun _ h => h

theorem ck_fnStep_arith_ops [Who] {fr : FnFrame} {ins : Inst} (hi : InstAt m fr ins)
    (hk : (∃ op fl w a b ln, ins = .bin op fl w a b ln) ∨ ∃ pr ss t a b, ins = .icmp pr ss t a b)
    (s : StG (GMem pick)) : OpsAt StateKeep (fnStep (H := GMem pick) {} m fr) s := by
  obtain ⟨fn, bk, hf, hb, hi⟩ := hi
  have h1 : (m.func? fr.fn : MG (GMem pick) Func) = pure fn := by simp only [Module.func?, hf]
  have h2 : (fn.block? fr.blk : MG (GMem pick) Block) = pure bk := by simp only [Func.block?, hb]
  unfold fnStep
  rw [h1, pure_bind, h2, pure_bind]
  rcases hk with ⟨op, fl, w, a, b, ln, rfl⟩ | ⟨pr, ss, t, a, b, rfl⟩ <;>
  simp only [hi, checkInstEffect, Inst.exec, checkCasWrite, nosyncLate] <;>
  semwalk (disch := first | rfl | trivial |
    exact CS.WinR.of_ctr _ _ rfl rfl rfl (by first | exact Nat.le_refl _ | exact Nat.le_succ _) |
    apply_assumption)

end Keep


end CK

/-! ## Window steps and the combined forms -/

section Win
variable {pick : Pick} {m : Module} {i : Tid} {st₀ : StG (GMem pick)}

theorem ck_threadCallAt?_some {ms : MState CallTarget CallFrame Ret} {f : ThreadFn} {dc : Decl}
    {e : EnvFrame} {st : List CallFrame} (h : threadCallAt? m ms = some (f, dc, e, st)) :
    ms = .exec (.env e) st := by
  unfold threadCallAt? at h
  split at h
  · split at h
    · split at h
      · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨a, ha, rfl, rfl, rfl, rfl⟩ := h
        rfl
      · cases h
    · cases h
  · cases h

/-- **The windows' counters of defined functions after a step at `c` from `st₀`**: the entry of a
defined function bumps `nwin` and pushes `nwin + 1` on `fwins`; a frame at a `ret` pops `fwins`;
every other step keeps both, unless it ends the thread (`pthread_exit` runs
`actExit` for every open activation, `freeThreadStack`, which pops `fwins`). -/
def WinStep (m : Module) (c : TCtlG (GMem pick)) (st₀ : StG (GMem pick)) :
    NxC pick → StG (GMem pick) → Prop := fun nx s₁ =>
  ((∃ ct st f, c = .mach (.call ct st) ∧ ct.code = .fn f) →
      s₁.mem.mem.nwin = st₀.mem.mem.nwin + 1 ∧
      s₁.mem.mem.fwins = (st₀.mem.mem.nwin + 1) :: st₀.mem.mem.fwins) ∧
  ((∃ fr st o, c = .mach (.exec (.fn fr) st) ∧ TermAt m fr (.ret o)) →
      s₁.mem.mem.nwin = st₀.mem.mem.nwin ∧ s₁.mem.mem.fwins = st₀.mem.mem.fwins.tail) ∧
  ((¬ ∃ ct st f, c = .mach (.call ct st) ∧ ct.code = .fn f) →
    (¬ ∃ fr st o, c = .mach (.exec (.fn fr) st) ∧ TermAt m fr (.ret o)) → (∀ r, nx ≠ .done r) →
      s₁.mem.mem.nwin = st₀.mem.mem.nwin ∧ s₁.mem.mem.fwins = st₀.mem.mem.fwins)

theorem winStep_of_kp {c : TCtlG (GMem pick)} {nx : NxC pick} {s₁ : StG (GMem pick)}
    (h : CK.KP s₁ = CK.KP st₀) (he : ¬ ∃ ct st f, c = .mach (.call ct st) ∧ ct.code = .fn f)
    (hr : ¬ ∃ fr st o, c = .mach (.exec (.fn fr) st) ∧ TermAt m fr (.ret o)) :
    WinStep m c st₀ nx s₁ := by
  have e : (s₁.addrs, s₁.mem.mem.nwin, s₁.mem.mem.fwins) =
      (st₀.addrs, st₀.mem.mem.nwin, st₀.mem.mem.fwins) := h
  simp only [Prod.mk.injEq] at e
  exact ⟨fun h' => absurd h' he, fun h' => absurd h' hr, fun _ _ _ => ⟨e.2.1, e.2.2⟩⟩

/-- **A step that keeps the address table and the windows' counters, by kind** (`CK.KP`): every
step from a well-formed control of the fragment but the set-up, a defined function's entry and a
frame at a `ret`; `pthread_exit` (`hex`, which pops `fwins`) left out. Left as hypotheses: a call
instruction (`hcall`), `pthread_create` and `pthread_join` (`hth`), an answer (`hans`). -/
theorem ctl_kp_of {c : TCtlG (GMem pick)} (hfr : m.SumFrag = true) (hsp : m.spawns = true)
    (hc : CtlWf m c) (hi : ∀ su, c ≠ .init su)
    (he : ¬ ∃ ct st f, c = .mach (.call ct st) ∧ ct.code = .fn f)
    (hr : ¬ ∃ fr st o, c = .mach (.exec (.fn fr) st) ∧ TermAt m fr (.ret o))
    (hex : ∀ ms dc e st', c = .mach ms → threadCallAt? m ms ≠ some (.exit, dc, e, st'))
    (hcall : ∀ fr st c', c = .mach (.exec (.fn fr) st) → InstAt m fr (.call c') →
      StepCtl pick m i c st₀ fun _ s₁ => CK.KP s₁ = CK.KP st₀)
    (hth : ∀ ms f dc e st', c = .mach ms → threadCallAt? m ms = some (f, dc, e, st') → f ≠ .exit →
      StepCtl pick m i c st₀ fun _ s₁ => CK.KP s₁ = CK.KP st₀)
    (hans : ∀ a e st', c = .answer a e st' →
      StepCtl pick m i c st₀ fun _ s₁ => CK.KP s₁ = CK.KP st₀) :
    StepCtl pick m i c st₀ fun _ s₁ => CK.KP s₁ = CK.KP st₀ := by
  have hk := ctlKind_of_wf hfr hc
  cases c with
  | init su => exact absurd rfl (hi su)
  | answer a e st' => exact hans a e st' rfl
  | sync _ _ _ => exact hk.elim
  | wait _ _ => exact hk.elim
  | mach ms =>
    cases hn : threadCallAt? m ms with
    | some x =>
      obtain ⟨f, dc, e, st'⟩ := x
      refine hth ms f dc e st' rfl hn fun hf => ?_
      subst hf
      exact absurd hn (hex ms dc e st' rfl)
    | none =>
      cases ms with
      | call ct st' =>
        obtain ⟨⟨f, fn, hct, -⟩ | ⟨d, dc, hct, -⟩, -⟩ := hc
        · exact absurd ⟨ct, st', f, rfl, hct⟩ he
        · exact CK.stepCtl_kp_of_keep (ctl_keep_decl hsp hct)
      | ret r st' =>
        obtain ⟨v, rfl⟩ := hc
        cases st' with
        | nil => exact CK.stepCtl_kp_of_keep (CK.ck_keep_end hsp)
        | cons f st' =>
          cases f with
          | fn fr => exact CK.stepCtl_kp_of_keep (ctl_keep_resume hsp)
          | env e => exact CK.stepCtl_kp_of_keep (CK.ck_keep_resume_env hsp)
      | exec cf st' =>
        cases cf with
        | fn fr =>
          rcases hk with ⟨ins, hia, hin⟩ | ⟨tm, ht, htm⟩
          · by_cases hb : (∃ op fl w a b ln, ins = .bin op fl w a b ln) ∨
                ∃ pr ss t a b, ins = .icmp pr ss t a b
            · exact CK.stepCtl_kp_of_keep (CK.ck_keep_exec_of hsp fun _ => CK.ck_fnStep_arith_ops hia hb)
            by_cases hcl : ∃ c', ins = .call c'
            · obtain ⟨c', rfl⟩ := hcl
              exact hcall fr st' c' rfl hia
            exact CK.ctl_kp_inst hsp hia hin (fun op fl w a b ln h => hb (.inl ⟨op, fl, w, a, b, ln, h⟩))
              (fun pr ss t a b h => hb (.inr ⟨pr, ss, t, a, b, h⟩)) (fun c' h => hcl ⟨c', h⟩)
          · cases htk : tm <;> rw [htk] at htm <;> simp only [Term.inFrag] at htm <;> rw [htk] at ht
            all_goals try (exact absurd htm (by decide))
            · exact CK.stepCtl_kp_of_keep (ctl_keep_br hsp ht (.inl ⟨_, rfl⟩))
            · exact CK.stepCtl_kp_of_keep (ctl_keep_br hsp ht (.inr ⟨_, _, _, rfl⟩))
            · exact absurd ⟨fr, st', _, rfl, ht⟩ hr
        | env e =>
          obtain ⟨⟨dc, hdc⟩, hs, hx⟩ := hc
          obtain ⟨dc', hdc', hin⟩ := hk
          rw [hdc] at hdc'
          cases hdc'
          have ht : dc.threadFn? = none := by
            simp only [threadCallAt?, hx, hs, hdc, Option.isNone_none, Bool.not_false,
              Bool.and_self, ↓reduceIte, Option.map_eq_none_iff] at hn
            exact hn
          have hb : dc.builtin? = some .printf := by
            unfold Decl.inFrag at hin; rw [ht] at hin; simpa using hin
          exact fun o x l nx s₁ hr' => (ctl_printf hsp hdc hb hs hx o x l nx s₁ hr').elim

/-- **`ctl_win`, the fragment form, from the kinds left open** (`ctl_kp_of`'s `hcall`, `hth`,
`hans`, and the set-up's counters `hinit`). -/
theorem ctl_win_of {c : TCtlG (GMem pick)} (hfr : m.SumFrag = true) (hsp : m.spawns = true)
    (hc : CtlWf m c)
    (hinit : ∀ su, c = .init su → StepCtl pick m i c st₀ fun _ s₁ =>
      s₁.mem.mem.nwin = st₀.mem.mem.nwin ∧ s₁.mem.mem.fwins = st₀.mem.mem.fwins)
    (hcall : ∀ fr st c', c = .mach (.exec (.fn fr) st) → InstAt m fr (.call c') →
      StepCtl pick m i c st₀ fun _ s₁ => CK.KP s₁ = CK.KP st₀)
    (hth : ∀ ms f dc e st', c = .mach ms → threadCallAt? m ms = some (f, dc, e, st') → f ≠ .exit →
      StepCtl pick m i c st₀ fun _ s₁ => CK.KP s₁ = CK.KP st₀)
    (hans : ∀ a e st', c = .answer a e st' →
      StepCtl pick m i c st₀ fun _ s₁ => CK.KP s₁ = CK.KP st₀) :
    StepCtl pick m i c st₀ (WinStep m c st₀) := by
  by_cases hin : ∃ su, c = .init su
  · obtain ⟨su, rfl⟩ := hin
    intro o x l nx s₁ hr
    obtain ⟨h1, h2⟩ := hinit su rfl o x l nx s₁ hr
    exact ⟨(fun ⟨_, _, _, h, _⟩ => by cases h), (fun ⟨_, _, _, h, _⟩ => by cases h), fun _ _ _ => ⟨h1, h2⟩⟩
  have hi : ∀ su, c ≠ .init su := fun su h => hin ⟨su, h⟩
  by_cases he : ∃ ct st f, c = .mach (.call ct st) ∧ ct.code = .fn f
  · obtain ⟨ct, st, f, rfl, hct⟩ := he
    intro o x l nx s₁ hr
    obtain ⟨-, h1, h2, -⟩ := ctl_enter_fn_state hsp hct (fun _ h => SumFrag.varargs hfr h) o x l nx s₁ hr
    exact ⟨fun _ => ⟨h1, h2⟩, (fun ⟨_, _, _, h, _⟩ => by cases h),
      fun h _ _ => absurd ⟨ct, st, f, rfl, hct⟩ h⟩
  by_cases hrt : ∃ fr st o, c = .mach (.exec (.fn fr) st) ∧ TermAt m fr (.ret o)
  · obtain ⟨fr, st, o', rfl, ht⟩ := hrt
    intro o x l nx s₁ hr
    obtain ⟨-, h1, h2, -⟩ := ctl_ret_state hsp ht o x l nx s₁ hr
    exact ⟨(fun ⟨_, _, _, h, _⟩ => by cases h), fun _ => ⟨h1, h2⟩,
      fun _ h _ => absurd ⟨fr, st, o', rfl, ht⟩ h⟩
  by_cases hx : ∃ ms dc e st', c = .mach ms ∧ threadCallAt? m ms = some (.exit, dc, e, st')
  · obtain ⟨ms, dc, e, st', rfl, hms⟩ := hx
    obtain rfl := ck_threadCallAt?_some hms
    intro o x l nx s₁ hr
    obtain ⟨r, rfl⟩ := ctl_exit hsp hms o x l _ s₁ hr
    exact ⟨fun h => absurd h he, fun h => absurd h hrt, fun _ _ h => absurd rfl (h r)⟩
  have hex : ∀ ms dc e st', c = .mach ms → threadCallAt? m ms ≠ some (.exit, dc, e, st') :=
    fun ms dc e st' h1 h2 => hx ⟨ms, dc, e, st', h1, h2⟩
  intro o x l nx s₁ hr
  exact winStep_of_kp (ctl_kp_of hfr hsp hc hi he hrt hex hcall hth hans o x l nx s₁ hr) he hrt

/-- **`ctl_addrs`, the fragment form, from the kinds left open** (`ctl_kp_of`'s, and `pthread_exit`,
`hexa`): every step from a well-formed control other than the set-up keeps the address table. -/
theorem ctl_addrs_of {c : TCtlG (GMem pick)} (hfr : m.SumFrag = true) (hsp : m.spawns = true)
    (hc : CtlWf m c) (hi : ∀ su, c ≠ .init su)
    (hcall : ∀ fr st c', c = .mach (.exec (.fn fr) st) → InstAt m fr (.call c') →
      StepCtl pick m i c st₀ fun _ s₁ => CK.KP s₁ = CK.KP st₀)
    (hth : ∀ ms f dc e st', c = .mach ms → threadCallAt? m ms = some (f, dc, e, st') → f ≠ .exit →
      StepCtl pick m i c st₀ fun _ s₁ => CK.KP s₁ = CK.KP st₀)
    (hans : ∀ a e st', c = .answer a e st' →
      StepCtl pick m i c st₀ fun _ s₁ => CK.KP s₁ = CK.KP st₀)
    (hexa : ∀ ms dc e st', c = .mach ms → threadCallAt? m ms = some (.exit, dc, e, st') →
      StepCtl pick m i c st₀ fun _ s₁ => s₁.addrs = st₀.addrs) :
    StepCtl pick m i c st₀ fun _ s₁ => s₁.addrs = st₀.addrs := by
  by_cases hx : ∃ ms dc e st', c = .mach ms ∧ threadCallAt? m ms = some (.exit, dc, e, st')
  · obtain ⟨ms, dc, e, st', h1, h2⟩ := hx
    exact hexa ms dc e st' h1 h2
  have hex : ∀ ms dc e st', c = .mach ms → threadCallAt? m ms ≠ some (.exit, dc, e, st') :=
    fun ms dc e st' h1 h2 => hx ⟨ms, dc, e, st', h1, h2⟩
  by_cases he : ∃ ct st f, c = .mach (.call ct st) ∧ ct.code = .fn f
  · obtain ⟨ct, st, f, rfl, hct⟩ := he
    intro o x l nx s₁ hr
    exact (ctl_enter_fn_state hsp hct (fun _ h => SumFrag.varargs hfr h) o x l nx s₁ hr).1
  by_cases hrt : ∃ fr st o, c = .mach (.exec (.fn fr) st) ∧ TermAt m fr (.ret o)
  · obtain ⟨fr, st, o', rfl, ht⟩ := hrt
    intro o x l nx s₁ hr
    exact (ctl_ret_state hsp ht o x l nx s₁ hr).1
  intro o x l nx s₁ hr
  have h := ctl_kp_of hfr hsp hc hi he hrt hex hcall hth hans o x l nx s₁ hr
  exact congrArg Prod.fst h

end Win

end LLVM2Lean.IR.ThreadWalk
