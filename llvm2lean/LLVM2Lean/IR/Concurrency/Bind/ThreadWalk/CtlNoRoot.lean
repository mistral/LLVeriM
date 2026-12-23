import LLVM2Lean.IR.Sem.Sys.Ops
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.ThrKeep
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.CtlKeep

/-!
# No step of the fragment roots an activation or a window (`noRoot_keep`)
-/

set_option linter.unusedSectionVars false

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

namespace LLVM2Lean.IR.ThreadWalk

namespace NR

section Heap
variable {pick : Pick} {α β : Type}

/-- **The thread part's stack of rooted windows.** -/
def WS (s : StG (GMem pick)) : List Nat := s.mem.mem.wins

/-- The windows' counters of a thread part. -/
def GC (g : GThread pick) : List Nat := g.wins


theorem ws_liftG (f : GThread pick → Except Outcome (β × GThread pick))
    (hf : ∀ g v g', f g = .ok (v, g') → GC g' = GC g) : Fixes WS (liftG pick f) := by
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
    exact hf _ _ _ hfs

theorem ws_choose (k : ChoiceKind) : Fixes WS (choose k : MG (GMem pick) Nat) :=
  Fixes.of_run fun o s l r s' h => by
    rw [SemM.run, choose_run] at h
    simp only [T.pure_eq, T.ret.injEq, Prod.mk.injEq] at h
    rw [← h.2.2]; rfl

theorem ws_chooseInt : Fixes WS (chooseInt : MG (GMem pick) Nat) := ws_choose _

theorem ws_grpNext [Who] : Fixes WS (grpNext pick) := by
  unfold grpNext
  refine FixesFrom.to_fixes fun _ => FixesFrom.get_bind fun s hs => ?_
  exact FixesFrom.bind (FixesFrom.set' (by rw [← hs]; rfl)) fun _ =>
    FixesFrom.of_fixes (Fixes.pure' _)

theorem ws_issue (q : BReq β) : Fixes WS (issue pick q) := by
  unfold issue
  refine Fixes.bind ws_chooseInt fun _ => ?_
  refine FixesFrom.to_fixes fun _ => FixesFrom.get_bind fun s hs => ?_
  exact FixesFrom.bind (FixesFrom.set' (by rw [← hs]; rfl)) fun _ =>
    FixesFrom.of_fixes (Fixes.pure' _)

theorem ws_issueG [Who] (mk : Nat → BReq β) : Fixes WS (issueG pick mk) := by
  unfold issueG
  exact Fixes.bind ws_grpNext fun _ => ws_issue _

theorem ws_ub (w : String) : Fixes WS (ub w : MG (GMem pick) α) := Fixes.throw' _
theorem ws_unsupported (w : String) : Fixes WS (unsupported w : MG (GMem pick) α) := Fixes.throw' _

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

theorem gOwn_gc [Who] {r : CReq β} (hr : CK.CtrFree r) {g g' : GThread pick} {v : β}
    (h : gOwn r g = .ok (v, g')) : GC g' = GC g := by
  cases r <;> simp only [CK.CtrFree] at hr <;> simp only [gOwn] at h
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

theorem ws_of_keeps {x : MG (GMem pick) α} (h : ∀ s, Acc.KeepsA x s) : Fixes WS x :=
  Fixes.of_run fun o s l r s' hr => by
    obtain ⟨_, _, _, h1, _⟩ := h s o l r s' hr
    exact congrArg (fun c => c.2.2.2) h1

theorem ws_kAccess [Who] {r : CReq β} (hr : CK.CtrFree r) : Fixes WS (kAccess pick r) :=
  ws_liftG _ fun _ _ _ h => gOwn_gc hr h

syntax "ws_leaf" : tactic
macro_rules | `(tactic| ws_leaf) => `(tactic| with_reducible exact Fixes.pure' _)
macro_rules | `(tactic| ws_leaf) => `(tactic| with_reducible exact Fixes.throw' _)
macro_rules | `(tactic| ws_leaf) => `(tactic| with_reducible exact Fixes.get')
macro_rules | `(tactic| ws_leaf) => `(tactic| with_reducible exact Fixes.throwThe' _)
macro_rules | `(tactic| ws_leaf) => `(tactic| with_reducible exact Fixes.liftExcept' _)
macro_rules | `(tactic| ws_leaf) => `(tactic| with_reducible exact ws_ub _)
macro_rules | `(tactic| ws_leaf) => `(tactic| with_reducible exact ws_unsupported _)
macro_rules | `(tactic| ws_leaf) => `(tactic| with_reducible exact ws_chooseInt)
macro_rules | `(tactic| ws_leaf) => `(tactic| with_reducible exact ws_issueG _)
macro_rules | `(tactic| ws_leaf) => `(tactic| with_reducible exact ws_kAccess (by first | assumption | trivial))
macro_rules | `(tactic| ws_leaf) => `(tactic| ((with_reducible refine ws_kAccess ?_); trivial))
macro_rules | `(tactic| ws_leaf) => `(tactic| ((with_reducible refine ws_liftG _ ?_); intro _ _ _ e; cases e; first | rfl | (split <;> rfl)))
macro_rules | `(tactic| ws_leaf) => `(tactic| ((with_reducible refine ws_liftG _ ?_); intro _ _ _ e; obtain ⟨_, _, h2⟩ := emap_ok e; cases h2; rfl))
macro_rules | `(tactic| ws_leaf) => `(tactic| with_reducible exact ws_of_keeps fun _ => Acc.setMem_keeps _)

/-- The walk of a proof of `Fixes WS`. -/
macro "ws_steps" : tactic => `(tactic| repeat' (first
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
    | ws_leaf
    | split
    | unfold getMem
    | unfold liftExcept
    | dsimp only))

variable [Who]

theorem ws_gRd : Fixes WS (gRd pick) := by unfold gRd; ws_steps
macro_rules | `(tactic| ws_leaf) => `(tactic| with_reducible exact ws_gRd)
theorem ws_recCheck {r : CReq β} (_hr : CK.CtrFree r) : Fixes WS (recCheck pick r) := by
  unfold recCheck; ws_steps
macro_rules | `(tactic| ws_leaf) => `(tactic| with_reducible exact ws_recCheck (by first | assumption | trivial))
theorem ws_gLiveCheck (x : AccLoc) (w z : Bool) : Fixes WS (gLiveCheck pick x w z) := by
  unfold gLiveCheck; ws_steps
macro_rules | `(tactic| ws_leaf) => `(tactic| with_reducible exact ws_gLiveCheck _ _ _)
theorem ws_gLiveOf (b : BlockId) : Fixes WS (gLiveOf pick b) := by unfold gLiveOf; ws_steps
macro_rules | `(tactic| ws_leaf) => `(tactic| with_reducible exact ws_gLiveOf _)

theorem ws_guessRead {r : CReq β} (hr : CK.CtrFree r) (md : AccMode) (x : AccLoc) :
    Fixes WS (guessRead pick r md x) := by unfold guessRead; ws_steps
theorem ws_gRmw (t : Ty) (p : PPtr) (a : Nat) (f : Mem.RmwUpd) (upd fail : Atomic) (x : AccLoc) :
    Fixes WS (gRmw pick t p a f upd fail x) := by
  have hr : CK.CtrFree (CReq.rmw t p a f upd fail) := trivial
  unfold gRmw; ws_steps
set_option maxHeartbeats 1000000 in
theorem ws_gCopy (r : CReq Unit) (hr : CK.CtrFree r) (xs xd : AccLoc) : Fixes WS (gCopy pick r xs xd) := by
  unfold gCopy; ws_steps
theorem ws_gWrite {r : CReq β} (hr : CK.CtrFree r) : Fixes WS (gWrite pick r) := by
  unfold gWrite; ws_steps
theorem ws_gWriteChk {r : CReq β} (hr : CK.CtrFree r) (x : AccLoc) : Fixes WS (gWriteChk pick r x) := by
  unfold gWriteChk; ws_steps
theorem ws_gStoreBack (r : CReq Unit) (hr : CK.CtrFree r) (x : AccLoc) :
    Fixes WS (gStoreBack pick r x) := by unfold gStoreBack; ws_steps
theorem ws_gLifetimeEnd (r : CReq Unit) (hr : CK.CtrFree r) (p : PPtr) :
    Fixes WS (gLifetimeEnd pick r p) := by unfold gLifetimeEnd; ws_steps

macro_rules | `(tactic| ws_leaf) => `(tactic| with_reducible exact ws_guessRead (by first | assumption | trivial) _ _)
macro_rules | `(tactic| ws_leaf) => `(tactic| with_reducible exact ws_gRmw _ _ _ _ _ _ _)
macro_rules | `(tactic| ws_leaf) => `(tactic| with_reducible exact ws_gCopy _ (by first | assumption | trivial) _ _)
macro_rules | `(tactic| ws_leaf) => `(tactic| with_reducible exact ws_gWrite (by first | assumption | trivial))
macro_rules | `(tactic| ws_leaf) => `(tactic| with_reducible exact ws_gWriteChk (by first | assumption | trivial) _)
macro_rules | `(tactic| ws_leaf) => `(tactic| with_reducible exact ws_gStoreBack _ (by first | assumption | trivial) _)
macro_rules | `(tactic| ws_leaf) => `(tactic| with_reducible exact ws_gLifetimeEnd _ (by first | assumption | trivial) _)

theorem ws_gMark (p : Ptr) : Fixes WS (gMark pick p) := by unfold gMark; ws_steps
theorem ws_gHeapMark (p : Ptr) : Fixes WS (gHeapMark pick p) := by unfold gHeapMark; ws_steps

macro_rules | `(tactic| ws_leaf) => `(tactic| with_reducible exact ws_gMark _)
macro_rules | `(tactic| ws_leaf) => `(tactic| with_reducible exact ws_gHeapMark _)

theorem ws_gHeapAlloc {r : CReq Ptr} (hr : CK.CtrFree r) : Fixes WS (gHeapAlloc pick r) := by
  unfold gHeapAlloc; ws_steps
theorem ws_gHeapAllocW {r : CReq Ptr} (hr : CK.CtrFree r) : Fixes WS (gHeapAllocW pick r) := by
  unfold gHeapAllocW; ws_steps
theorem ws_gAlloc {r : CReq Ptr} (hr : CK.CtrFree r) : Fixes WS (gAlloc pick r) := by
  unfold gAlloc; ws_steps
theorem ws_gAllocW {r : CReq Ptr} (hr : CK.CtrFree r) : Fixes WS (gAllocW pick r) := by
  unfold gAllocW; ws_steps
theorem ws_gFree (r : CReq Unit) (hr : CK.CtrFree r) (p : PPtr) : Fixes WS (gFree pick r p) := by
  unfold gFree; ws_steps
theorem ws_gEnds {r : CReq β} (hr : CK.CtrFree r) (v : Byte) (ended : Mem → Mem → List BlockId) :
    Fixes WS (gEnds pick r v ended) := by unfold gEnds; ws_steps
theorem ws_gDead {r : CReq β} (hr : CK.CtrFree r) (ended : Mem → Mem → List BlockId) :
    Fixes WS (gDead pick r ended) := by unfold gDead; ws_steps
theorem ws_gHide (r : CReq Unit) (hr : CK.CtrFree r) (h : Bool) (bs : Mem → List BlockId) :
    Fixes WS (gHide pick r h bs) := by unfold gHide; ws_steps
theorem ws_gPop (r : CReq Unit) (hr : CK.CtrFree r) : Fixes WS (gPop pick r) := by
  unfold gPop; ws_steps
theorem ws_gLifetime (r : CReq Unit) (hr : CK.CtrFree r) (start : Bool) (p : PPtr) :
    Fixes WS (gLifetime pick r start p) := by unfold gLifetime; ws_steps

macro_rules | `(tactic| ws_leaf) => `(tactic| with_reducible exact ws_gHeapAlloc (by first | assumption | trivial))
macro_rules | `(tactic| ws_leaf) => `(tactic| with_reducible exact ws_gHeapAllocW (by first | assumption | trivial))
macro_rules | `(tactic| ws_leaf) => `(tactic| with_reducible exact ws_gAlloc (by first | assumption | trivial))
macro_rules | `(tactic| ws_leaf) => `(tactic| with_reducible exact ws_gAllocW (by first | assumption | trivial))
macro_rules | `(tactic| ws_leaf) => `(tactic| with_reducible exact ws_gFree _ (by first | assumption | trivial) _)
macro_rules | `(tactic| ws_leaf) => `(tactic| with_reducible exact ws_gEnds (by first | assumption | trivial) _ _)
macro_rules | `(tactic| ws_leaf) => `(tactic| with_reducible exact ws_gDead (by first | assumption | trivial) _)
macro_rules | `(tactic| ws_leaf) => `(tactic| with_reducible exact ws_gHide _ (by first | assumption | trivial) _ _)
macro_rules | `(tactic| ws_leaf) => `(tactic| with_reducible exact ws_gPop _ (by first | assumption | trivial))
macro_rules | `(tactic| ws_leaf) => `(tactic| with_reducible exact ws_gLifetime _ (by first | assumption | trivial) _ _)

theorem ws_gAllocKept {r : CReq Ptr} (hr : CK.CtrFree r) : Fixes WS (gAllocKept pick r) := by
  unfold gAllocKept gKeptMark; ws_steps

set_option maxHeartbeats 4000000 in
theorem ws_gAccess {r : CReq β} (hr : CK.CtrFree r) : Fixes WS (gAccess pick r) := by
  cases r
  case allocGlobal kept =>
    cases kept
    · unfold gAccess; ws_steps
    · unfold gAccess; exact ws_gAllocKept hr
  all_goals first | exact False.elim hr | (unfold gAccess; ws_steps)

theorem ws_gGrp : Fixes WS (gGrp pick) := by unfold gGrp; ws_steps
theorem ws_gRootMarks (ms : List (Nat × Nat × Nat × Keep)) : Fixes WS (gRootMarks pick ms) := by
  unfold gRootMarks; ws_steps

/-- **A request that is no activation's entry or exit and no frame's push keeps the address
table and the windows' counters.** -/
theorem ws_access (w : Who) {r : CReq β} (hr : CK.CtrFree r) :
    Fixes WS (LHeap.access (H := GMem pick) w r) := by
  rw [access_gmem]
  unfold gOrdered gRoots
  refine Fixes.bind (Fixes.bind ws_gGrp fun _ => Fixes.bind (ws_gAccess hr) fun _ =>
    Fixes.bind ws_gGrp fun _ => Fixes.bind (ws_gRootMarks _) fun _ => Fixes.pure' _) fun _ => ?_
  exact Fixes.bind (ws_of_keeps fun _ => Acc.ordered_keeps _) fun _ => Fixes.pure' _

end Heap

section Ids
variable {H : Type} [HeapReg H]

theorem accessAll_ids {blk : BlockId} {cands : List (List Root)} {x n : Nat} {wr mk : Bool} :
    ∀ {as : List Act} {res : List Act × List Nat},
      Act.accessAll blk cands x n wr mk as = .ok res → res.1.map Act.id = as.map Act.id
  | [], res, h => by cases h; rfl
  | a :: as, res, h => by
    simp only [Act.accessAll, bind, Except.bind, pure, Except.pure] at h
    by_cases hp : a.params.isEmpty = true
    · simp only [hp, ↓reduceIte] at h
      split at h
      · cases h
      · rename_i v₂ h₂
        cases h
        simp only [List.map_cons]
        rw [accessAll_ids h₂]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i v₂ h₂
          cases h
          simp only [List.map_cons]
          rw [accessAll_ids h₂]

theorem noteWrite_id (since : Nat → BlockId → Bool) (b : BlockId) (k : BlockMeta) (x n : Nat)
    (a : Act) : (Act.noteWrite since b k x n a).id = a.id := by
  unfold Act.noteWrite; split <;> rfl

/-- An access judged in a state keeps its activations' ids (`accessCheckIn`). -/
theorem accessCheckIn_ids {s : StG H} {b : BlockId} {x : Nat} {cands : List (List Root)}
    {n : Nat} {w mk : Bool} {r : BlockMeta × List Act × List Nat}
    (h : accessCheckIn s b x cands n w mk = .ok (some r)) :
    r.2.1.map Act.id = s.acts.map Act.id := by
  unfold accessCheckIn at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · obtain ⟨⟨acts, pz⟩, h1, h2⟩ := CK.ebind_ok h
          cases h2
          have e := accessAll_ids h1
          split
          · simp only [List.map_map, Function.comp_def, noteWrite_id]; exact e
          · exact e
    · cases h

/-- Setting back the rights the `errno` view set aside keeps the new activations' ids
(`Act.unerrno`). -/
theorem unerrno_ids : ∀ as as' : List Act, (Act.unerrno as as').map Act.id = as'.map Act.id
  | _ :: as, _ :: as' => by
    simp only [Act.unerrno, List.map_cons, unerrno_ids as as']
  | [], _ => rfl
  | _ :: _, [] => rfl

theorem accessCheck_ids {s : StG H} {b : BlockId} {x : Nat} {cands : List (List Root)} {n : Nat}
    {w mk : Bool} {r : BlockMeta × List Act × List Nat}
    (h : accessCheck s b x cands n w mk = .ok (some r)) : r.2.1.map Act.id = s.acts.map Act.id := by
  unfold accessCheck at h
  split at h
  · cases hc : accessCheckIn s.errnoView b x cands n w mk with
    | error e => rw [hc] at h; cases h
    | ok v =>
      rw [hc] at h
      cases v with
      | none => cases h
      | some v =>
        obtain ⟨k, acts, pz⟩ := v
        cases h
        refine (unerrno_ids s.acts acts).trans ((accessCheckIn_ids hc).trans ?_)
        show (s.acts.map Act.errnoView).map Act.id = _
        rw [List.map_map]
        rfl
  · exact accessCheckIn_ids h

theorem accessVerdictIn_ids {s : StG H} {q : Ptr} {n : Nat} {w mk : Bool}
    {r : BlockMeta × List Act × List Nat × List Nat}
    (h : accessVerdictIn s q n w mk = .ok (some r)) : r.2.1.map Act.id = s.acts.map Act.id := by
  unfold accessVerdictIn at h
  obtain ⟨y, h1, h2⟩ := CK.ebind_ok h
  split at h2
  · cases h2
  · cases h2; exact accessCheck_ids h1

theorem keepRights_ids : ∀ (as as' : List Act), (Act.keepRights as as').map Act.id = as.map Act.id
  | a :: as, _ :: as' => by simp only [Act.keepRights, List.map_cons, keepRights_ids as as']
  | [], _ => by simp [Act.keepRights]
  | _ :: _, [] => by simp [Act.keepRights]

theorem unrelax_ids : ∀ (as as' : List Act), (Act.unrelax as as').map Act.id = as'.map Act.id
  | _ :: as, _ :: as' => by simp only [Act.unrelax, List.map_cons, unrelax_ids as as']
  | [], _ => by simp [Act.unrelax]
  | _ :: _, [] => by simp [Act.unrelax]

theorem unexit_ids : ∀ (as as' : List Act), (Act.unexit as as').map Act.id = as'.map Act.id
  | _ :: as, _ :: as' => by simp only [Act.unexit, List.map_cons, unexit_ids as as']
  | [], _ => by simp [Act.unexit]
  | _ :: _, [] => by simp [Act.unexit]

theorem exemptRelax_ids (s : StG H) (f : Nat → BlockId → Bool) (b : BlockId) :
    (s.exemptRelax f b).acts.map Act.id = s.acts.map Act.id := by
  simp only [StG.exemptRelax, StG.setActs, List.map_map, Function.comp_def]
  congr 1; funext a; split <;> rfl

theorem relaxNone_ids (s : StG H) : s.relaxNone.acts.map Act.id = s.acts.map Act.id := by
  simp [StG.relaxNone, StG.setActs, Function.comp_def, Act.relaxNone]

theorem accessVerdict_ids {s : StG H} {q : Ptr} {n : Nat} {w mk : Bool}
    {r : BlockMeta × List Act × List Nat × List Nat}
    (h : accessVerdict s q n w mk = .ok (some r)) : r.2.1.map Act.id = s.acts.map Act.id := by
  unfold accessVerdict at h
  split at h
  · split at h
    · rename_i f _ _
      cases hv : accessVerdictIn (s.exemptRelax f q.blk) q n w mk with
      | error e => rw [hv] at h; cases h
      | ok o =>
        rw [hv] at h
        cases o with
        | none => cases h
        | some r' =>
          cases h
          simp only [unrelax_ids]
          rw [accessVerdictIn_ids hv, exemptRelax_ids]
    · exact accessVerdictIn_ids h
  · exact accessVerdictIn_ids h

theorem vaSet_ids (r : VaRec) : ∀ as : List Act, (Act.vaSet r as).map Act.id = as.map Act.id
  | [] => rfl
  | _ :: _ => rfl
theorem vaDropLive_ids (k : BlockId × Nat) :
    ∀ as : List Act, (Act.vaDropLive k as).map Act.id = as.map Act.id
  | [] => rfl
  | _ :: _ => rfl
theorem vaAddLive_ids (k : BlockId × Nat) :
    ∀ as : List Act, (Act.vaAddLive k as).map Act.id = as.map Act.id
  | [] => rfl
  | _ :: _ => rfl
theorem vaSetCall_ids (v : Option (List (Ty × Option (Nat × Nat)))) :
    ∀ as : List Act, (Act.vaSetCall v as).map Act.id = as.map Act.id
  | [] => rfl
  | _ :: _ => rfl
theorem vaSetPrep_ids (pr : VaPrep) : ∀ as : List Act, (Act.vaSetPrep pr as).map Act.id = as.map Act.id
  | [] => rfl
  | _ :: _ => rfl

end Ids

/-! ## The projection: the activations' ids and the stack of rooted windows -/

/-- **The activations' ids and the thread part's stack of rooted windows.** -/
def NW {pick : Pick} (s : StG (GMem pick)) : List Nat × List Nat :=
  (s.acts.map Act.id, s.mem.mem.wins)

theorem nw_of {pick : Pick} {α : Type} {x : MG (GMem pick) α} (ha : Fixes StG.nonHeap x)
    (hw : Fixes WS x) : Fixes NW x :=
  Fixes.of_run fun _ s _ _ s' hr => by
    have h2 : s'.mem.mem.wins = s.mem.mem.wins := hw.run hr
    have h3 : s'.acts = s.acts := congrArg (fun ns : StG Unit => ns.acts) (ha.run hr)
    show (s'.acts.map Act.id, s'.mem.mem.wins) = (s.acts.map Act.id, s.mem.mem.wins)
    rw [h2, h3]

section Walk
variable {pk : Pick} {w : Who} {α β γ : Type}

set_option hygiene false in
local notation "AX" => NW (pick := pk)
set_option hygiene false in
local notation "MX" => MG (GMem pk)

/-- Prove `Fixes AX x` by walking `x` (`semwalk`), the state updates' side goals by `rfl`. -/
local macro "axw" : tactic => `(tactic| semwalk (disch := first | rfl | trivial | (intros; simp only [NW, StG.setActs, List.map_map, Function.comp_def, unexit_ids, keepRights_ids, vaSet_ids, vaDropLive_ids, vaAddLive_ids, vaSetCall_ids, vaSetPrep_ids]; done)))

theorem nw_liftExcept (e : Except Outcome α) : Fixes AX (liftExcept e) := by
  cases e <;> simp only [liftExcept_ok, liftExcept_error] <;> axw
theorem nw_ub (why : String) : Fixes AX (ub why : MX α) := Fixes.throw' _
theorem nw_unsupported (w : String) : Fixes AX (unsupported w : MX α) := Fixes.throw' _
theorem nw_throwIllFormed (w : String) : Fixes AX (throwIllFormed w : MX α) :=
  Fixes.throw' _
theorem nw_getAddrs : Fixes AX getAddrs := by unfold getAddrs; axw

attribute [semwalk] nw_liftExcept nw_ub nw_unsupported nw_throwIllFormed nw_getAddrs

theorem nw_stackWrite (f : Stack → Except Outcome Stack) :
    Fixes AX (stackWrite f : MX Unit) := by
  unfold stackWrite; axw

theorem nw_access {β : Type} (r : CReq β) (hr : CK.CtrFree r) :
    Fixes AX (LHeap.access (H := GMem pk) w r) :=
  nw_of (LHeapFrame.access w r) (ws_access w hr)
theorem nw_chooseInt : Fixes AX (chooseInt : MX Nat) := nw_of fixes_chooseInt ws_chooseInt
theorem nw_choose (k : ChoiceKind) : Fixes AX (choose k : MX Nat) := nw_of (fixes_choose k) (ws_choose k)
theorem nw_freeNote (fs : List (BlockId × List (Option Ptr))) :
    Fixes AX (HeapReg.freeNote (H := GMem pk) fs) := nw_of (LHeapFrame.freeNote fs) (Fixes.pure' _)
attribute [semwalk] nw_stackWrite nw_access nw_chooseInt nw_choose nw_freeNote

theorem nw_osReq {β : Type} (r : OSReq β) : Fixes AX (LHeap.osReq (H := GMem pk) w r) := by
  show Fixes AX (osReqPlain r)
  cases r <;> (simp only [osReqPlain]; axw)
attribute [semwalk] nw_osReq
theorem nw_onMain [Who] {x : MX α} (hx : Fixes AX x) : Fixes AX (Sys.onMain x) :=
  Sys.fixes_onMain hx
attribute [semwalk] nw_onMain

theorem nw_checkForeign (s : StG (GMem pk)) (b : BlockId) (x : Nat)
    (cands : List (List Root)) (n : Nat) (w' now : Bool) :
    Fixes AX (checkForeign (H := GMem pk) s b x cands n w' now) := by
  have hf : HeapReg.foreignAccess (H := GMem pk) s.mem b x cands n w' = .ok none := rfl
  unfold checkForeign; rw [hf]; dsimp only []; axw
attribute [semwalk] nw_checkForeign

theorem ff_modify {v : List Nat × List Nat} {g : StG (GMem pk) → StG (GMem pk)}
    (h : ∀ s, NW s = v → NW (g s) = v) : FixesFrom NW v (modify g : MX PUnit) := by
  intro o s l r s' hv hr
  have : (modify g : MX PUnit).run o s = .ret [] (.ok ⟨⟩, g s) := rfl
  rw [this] at hr
  simp only [T.ret.injEq, Prod.mk.injEq] at hr
  rw [← hr.2.2]; exact h s hv

theorem ff_setActs {v : List Nat × List Nat} {acts : List Act} (h : acts.map Act.id = v.1) :
    FixesFrom NW v (modify (fun x : StG (GMem pk) => x.setActs acts) : MX PUnit) :=
  ff_modify fun s₂ h₂ => by
    obtain ⟨v1, v2⟩ := v
    simp only [NW, Prod.mk.injEq] at h₂ h ⊢
    exact ⟨h, h₂.2⟩

theorem nw_checkEffect (p : PPtr) (n : Nat) (w' d : Bool) :
    Fixes AX (checkEffect (H := GMem pk) p n w' d) := by
  refine FixesFrom.to_fixes fun v => ?_
  unfold checkEffect
  refine FixesFrom.get_bind fun s hs => ?_
  have hs' : s.acts.map Act.id = v.1 := by rw [← hs]; rfl
  split
  · exact FixesFrom.of_fixes (Fixes.pure' _)
  split
  · refine FixesFrom.bind (FixesFrom.of_fixes (nw_checkForeign _ _ _ _ _ _ _)) fun _ => ?_
    rename_i q _
    cases hv : accessVerdict s q n w' true with
    | error why =>
      dsimp only
      split
      · cases hv2 : accessVerdict s.relaxNone q n false true with
        | error why' => exact FixesFrom.of_fixes (nw_ub _)
        | ok o =>
          cases o with
          | none => exact FixesFrom.of_fixes (Fixes.pure' _)
          | some r =>
            obtain ⟨k, acts, pz, ur⟩ := r
            exact FixesFrom.bind (ff_setActs (by rw [keepRights_ids]; exact hs')) fun _ =>
              FixesFrom.of_fixes (Fixes.pure' _)
      · exact FixesFrom.of_fixes (nw_ub _)
    | ok o =>
      cases o with
      | none => exact FixesFrom.of_fixes (Fixes.pure' _)
      | some r =>
        obtain ⟨k, acts, pz, ur⟩ := r
        exact FixesFrom.bind (ff_setActs ((accessVerdict_ids hv).trans hs')) fun _ =>
          FixesFrom.of_fixes (Fixes.pure' _)
  · exact FixesFrom.of_fixes (Fixes.pure' _)
attribute [semwalk] nw_checkEffect

theorem nw_checkFree (b : BlockId) (via : Option Ptr) (fam : Option Fam) :
    Fixes AX (checkFree (H := GMem pk) b via fam) := by
  unfold checkFree; axw
theorem nw_fnNofreeAfter {α : Type} (why : Option String) (v : α) :
    Fixes AX (fnNofreeAfter why v) := by
  unfold fnNofreeAfter; split <;> axw
attribute [semwalk] nw_checkFree nw_fnNofreeAfter
theorem nw_checkRead (p : PPtr) (n : Nat) : Fixes AX (checkRead p n) := by
  unfold checkRead; axw
theorem nw_poisonInits (z : Option InitPz) : Fixes AX (poisonInits z) := by
  unfold poisonInits; split
  · axw
  · split <;> axw
theorem nw_checkWrite (p : PPtr) (n : Nat) : Fixes AX (checkWrite p n) := by
  unfold checkWrite; axw
attribute [semwalk] nw_checkRead nw_poisonInits nw_checkWrite
theorem nw_checkRmw (p : PPtr) (n : Nat) : Fixes AX (checkRmw p n) := by
  unfold checkRmw; axw
attribute [semwalk] nw_checkRmw
theorem nw_checkAtomicRmw (p : PPtr) (n : Nat) : Fixes AX (checkAtomicRmw p n) := by
  unfold checkAtomicRmw; axw
attribute [semwalk] nw_checkAtomicRmw
theorem nw_checkAtomicWrite (p : PPtr) (n : Nat) : Fixes AX (checkAtomicWrite p n) := by
  unfold checkAtomicWrite; axw
attribute [semwalk] nw_checkAtomicWrite

theorem nw_asInt (w : Nat) (v : Val) : Fixes AX (v.asInt w : MX (PVal w)) := by
  unfold Val.asInt; axw
attribute [semwalk] nw_asInt
theorem nw_asIntLanes (w : Nat) (v : Val) :
    Fixes AX (v.asIntLanes w : MX (List (PVal w))) := by
  unfold Val.asIntLanes; axw
theorem nw_asPtr (v : Val) : Fixes AX (v.asPtr : MX PPtr) := by unfold Val.asPtr; axw
theorem nw_asVec (v : Val) : Fixes AX (v.asVec : MX (List Val)) := by
  unfold Val.asVec; axw
theorem nw_asAgg (v : Val) : Fixes AX (v.asAgg : MX (List Val)) := by
  unfold Val.asAgg; axw
theorem nw_asBytes (v : Val) : Fixes AX (v.asBytes : MX (List Byte)) := by
  unfold Val.asBytes; axw
theorem nw_getDefined {w : Nat} (why : String) (x : PVal w) :
    Fixes AX (PVal.getDefined why x : MX (BitVec w)) := by
  unfold PVal.getDefined; axw

attribute [semwalk] nw_asIntLanes nw_asPtr nw_asVec nw_asAgg nw_asBytes
  nw_getDefined

theorem nw_asCond (w : Nat) (why : String) (v : Val) :
    Fixes AX (v.asCond w why : MX (BitVec w)) := by
  unfold Val.asCond; axw
theorem nw_ibinRun {w : Nat} (op : IBinOp) (fl : IFlags) (a b : PVal w) :
    Fixes AX (op.run fl a b : MX (PVal w)) := by
  unfold IBinOp.run; axw
theorem nw_runLanes {w : Nat} (op : IBinOp) (fl : IFlags) (a b : List (PVal w)) :
    Fixes AX (op.runLanes fl a b : MX (List (PVal w))) := by
  unfold IBinOp.runLanes; axw

attribute [semwalk] nw_asCond nw_ibinRun nw_runLanes

theorem nw_binOp (op : IBinOp) (fl : IFlags) (w : Nat) (a b : Val) :
    Fixes AX (Val.binOp op fl w a b : MX Val) := by
  unfold Val.binOp; axw
theorem nw_icmp (p : ICmpPred) (s : Bool) (w : Nat) (a b : Val) :
    Fixes AX (Val.icmp p s w a b : MX Val) := by
  unfold Val.icmp; axw
theorem nw_cast (op : CastOp) (fl : CastFlags) (w v : Nat) (a : Val) :
    Fixes AX (Val.cast op fl w v a : MX Val) := by
  unfold Val.cast; axw
theorem nw_select1 (t : Ty) (c a b : Val) : Fixes AX (Val.select1 t c a b : MX Val) := by
  unfold Val.select1; axw
attribute [semwalk] nw_select1
theorem nw_select (t : Ty) (c a b : Val) : Fixes AX (Val.select t c a b : MX Val) := by
  unfold Val.select; axw
theorem nw_extractElement (vt : Ty) (w : Nat) (v i : Val) :
    Fixes AX (Val.extractElement vt w v i : MX Val) := by
  unfold Val.extractElement; axw
theorem nw_insertElement (vt : Ty) (w : Nat) (v e i : Val) :
    Fixes AX (Val.insertElement vt w v e i : MX Val) := by
  unfold Val.insertElement; axw
theorem nw_shuffle (t : Ty) (a b : Val) (mask : List (Option Nat)) :
    Fixes AX (Val.shuffle t a b mask : MX Val) := by
  unfold Val.shuffle; axw
theorem nw_extractValue : ∀ (v : Val) (is : List Nat),
    Fixes AX (Val.extractValue v is : MX Val)
  | v, [] => by unfold Val.extractValue; axw
  | v, i :: is => by unfold Val.extractValue; axw; exact nw_extractValue _ is
theorem nw_insertValue : ∀ (v e : Val) (is : List Nat),
    Fixes AX (Val.insertValue v e is : MX Val)
  | v, e, [] => by unfold Val.insertValue; axw
  | v, e, i :: is => by unfold Val.insertValue; axw; exact nw_insertValue _ e is

attribute [semwalk] nw_binOp nw_icmp nw_cast nw_select nw_extractElement
attribute [semwalk] nw_insertElement nw_shuffle nw_extractValue nw_insertValue

theorem nw_bitLanes (w : Nat) (v : Val) : Fixes AX (v.bitLanes w) := by
  unfold Val.bitLanes; axw
attribute [semwalk] nw_bitLanes
theorem nw_byteResolveR (b : Byte) : Fixes AX (b.resolveR) := by
  unfold Byte.resolveR; axw
attribute [semwalk] nw_byteResolveR
theorem nw_bytesResolveR (bs : List Byte) : Fixes AX (Bytes.resolveR bs) := by
  unfold Bytes.resolveR; axw
attribute [semwalk] nw_bytesResolveR
theorem nw_bytesCastR (t : Ty) (bs : List Byte) : Fixes AX (Bytes.castR t bs) := by
  unfold Bytes.castR; axw
attribute [semwalk] nw_bytesCastR
theorem nw_bitcastLanesVal (src dst : Ty) (v : Val) :
    Fixes AX (bitcastLanesVal src dst v) := by
  unfold bitcastLanesVal; axw
attribute [semwalk] nw_bitcastLanesVal
theorem nw_bitcastVal (src dst : Ty) (v : Val) : Fixes AX (bitcastVal src dst v) := by
  unfold bitcastVal; axw
attribute [semwalk] nw_bitcastVal
theorem nw_fixedR (p : PPtr) : Fixes AX (p.fixedR) := by
  unfold PPtr.fixedR; axw
attribute [semwalk] nw_fixedR
theorem nw_checkR (p : Ptr) (n a : Nat) (acc : Mem.Access) :
    Fixes AX (checkR p n a acc) := by
  unfold checkR; axw
attribute [semwalk] nw_checkR
theorem nw_exposeR (q : Ptr) : Fixes AX (exposeR q : MX Unit) := by
  unfold exposeR; axw
attribute [semwalk] nw_exposeR
theorem nw_addrR (p : PPtr) : Fixes AX (p.addrR) := by
  unfold PPtr.addrR; axw
attribute [semwalk] nw_addrR
theorem nw_castR (d : AddrSpace) (p : PPtr) : Fixes AX (p.castR d) := by
  unfold PPtr.castR; axw
attribute [semwalk] nw_castR
theorem nw_toIntR (b : Nat) (p : PPtr) : Fixes AX (p.toIntR b) := by
  unfold PPtr.toIntR; axw
attribute [semwalk] nw_toIntR
theorem nw_stampR (p : PPtr) : Fixes AX p.stampR := by
  unfold PPtr.stampR; axw
attribute [semwalk] nw_stampR
theorem nw_castVal (op : CastOp) (fl : CastFlags) (src dst : Ty) (v : Val) :
    Fixes AX (castVal op fl src dst v) := by
  unfold castVal; axw
theorem nw_asIdx (v : Val) : Fixes AX v.asIdx := by unfold Val.asIdx; axw
theorem nw_addrOf (w : String) (p : Option Ptr) : Fixes AX (addrOf w p) := by
  unfold addrOf; axw

attribute [semwalk] nw_castVal nw_asIdx nw_addrOf

theorem nw_gepWalk (t : Ty) (is : List Int) : Fixes AX (gepWalk t is) := by
  induction is generalizing t with
  | nil => cases t <;> simp only [gepWalk] <;> axw
  | cons i is ih => cases t <;> simp only [gepWalk] <;> axw <;> exact ih _
attribute [semwalk] nw_gepWalk
theorem nw_gepTerms (t : Ty) (is : List Int) : Fixes AX (gepTerms t is) := by
  unfold gepTerms; axw
theorem nw_blockSize (b : BlockId) : Fixes AX (blockSize? b) := by
  unfold blockSize?; axw
theorem nw_blockAddr (b : BlockId) : Fixes AX (blockAddr? b) := by
  unfold blockAddr?; axw
attribute [semwalk] nw_gepTerms nw_blockSize nw_blockAddr
theorem nw_gep (fl : GepFlags) (t : Ty) (base : PPtr) (idxs : List ((w : Nat) × PVal w))
    (as : AddrSpace) : Fixes AX (gep fl t base idxs as) := by
  unfold gep; axw
attribute [semwalk] nw_gep

theorem nw_provRes (ρ : Env) (sl : I2PSlice) (v : Val) :
    Fixes AX (provRes ρ sl v) := by
  unfold provRes; axw
attribute [semwalk] nw_provRes

mutual
theorem nw_constEval : ∀ c : Const, Fixes AX c.eval
  | .int .. | .poison _ | .undef _ | .null _ | .zero _ => by rw [Const.eval]; axw
  | .global _ _ | .func _ | .extern _ | .blockaddr .. => by rw [Const.eval]; axw
  | .vec _ cs => by rw [Const.eval]; axw; exact nw_constEvalList cs
  | .arr _ cs => by rw [Const.eval]; axw; exact nw_constEvalList cs
  | .struct _ cs => by rw [Const.eval]; axw; exact nw_constEvalList cs
  | .bin _ _ _ a b => by
    rw [Const.eval]
    exact Fixes.bind (nw_constEval a) fun _ =>
      Fixes.bind (nw_constEval b) fun _ => nw_binOp _ _ _ _ _
  | .cast _ _ _ _ c => by
    rw [Const.eval]
    exact Fixes.bind (nw_constEval c) fun _ =>
      Fixes.bind (nw_castVal _ _ _ _ _) fun _ => nw_provRes _ _ _
  | .gep _ _ base idxs => by
    rw [Const.eval]; axw
    all_goals first | exact nw_constEval base | exact nw_constEvalList idxs
theorem nw_constEvalList : ∀ cs : List Const, Fixes AX (Const.evalList cs)
  | [] => by rw [Const.evalList]; axw
  | c :: cs => by
    rw [Const.evalList]
    exact Fixes.bind (nw_constEval c) fun _ =>
      Fixes.bind (nw_constEvalList cs) fun _ => Fixes.pure' _
end

theorem nw_opdEval (ρ : Env) (a : Opd) : Fixes AX (a.eval ρ) := by
  cases a with
  | loc l => simp only [Opd.eval]; axw
  | const c => exact nw_constEval c
theorem nw_opdEvalList (ρ : Env) (as : List Opd) : Fixes AX (Opd.evalList ρ as) :=
  Fixes.mapM_list (fun _ => nw_opdEval ρ _)

attribute [semwalk] nw_opdEval nw_opdEvalList

theorem nw_resolveR (p : PPtr) (n al : Nat) (c : Bool) :
    Fixes AX (p.resolveR n al c) := by
  unfold PPtr.resolveR; axw
attribute [semwalk] nw_resolveR
theorem nw_resolveP (p : PPtr) (n : Nat) (c : Bool) : Fixes AX (p.resolveP n c) := by
  unfold PPtr.resolveP; axw
attribute [semwalk] nw_resolveP

theorem nw_ptrIcmp (p : ICmpPred) (s : Bool) (a b : PPtr) :
    Fixes AX (ptrIcmp p s a b) := by
  unfold ptrIcmp; axw
attribute [semwalk] nw_ptrIcmp
theorem nw_icmpVal (p : ICmpPred) (s : Bool) (t : Ty) (a b : Val) :
    Fixes AX (icmpVal p s t a b) := by
  unfold icmpVal; axw
theorem nw_chooseInts : ∀ n, Fixes AX (chooseInts n)
  | 0 => by rw [chooseInts]; axw
  | n + 1 => by
    rw [chooseInts]
    exact Fixes.bind (Fixes.choose' fun _ => rfl) fun _ =>
      Fixes.bind (nw_chooseInts n) fun _ => Fixes.pure' _
attribute [semwalk] nw_chooseInts
theorem nw_chooseEnvs : ∀ n, Fixes AX (chooseEnvs n : MX (List Nat))
  | 0 => Fixes.pure' _
  | n + 1 => by
    rw [chooseEnvs]
    exact Fixes.bind (nw_choose _) fun _ =>
      Fixes.bind (nw_chooseEnvs n) fun _ => Fixes.pure' _
attribute [semwalk] nw_chooseEnvs

/-! ### The OS entry (`Sem/Sys/Ops.lean`): the C library's byte copies, then the instance

The instance copies the caller's bytes through the C library's checked reads and stores, and
draws its answers from the environment oracle; a call runs one section per step
(`Sys.runSection`). -/

/-- The interpreter's cap on a copy (`Libc.bulkGuard`). -/
theorem nw_bulkGuard (cfg : SemCfg) (what : String) (n : Nat) :
    Fixes AX (Libc.bulkGuard cfg what n : MX Unit) := by
  unfold Libc.bulkGuard; axw
attribute [semwalk] nw_bulkGuard
/-- A built-in's access checks on an area (`Libc.cArea`). -/
theorem nw_cArea (p : Val) (n : Nat) (acc : Mem.Access) :
    Fixes AX (Libc.cArea p n acc : MX _) := by
  unfold Libc.cArea; axw
attribute [semwalk] nw_cArea
/-- The bytes of a checked area (`Libc.areaBytes`). -/
theorem nw_areaBytes (q : Ptr) (n : Nat) (ur : List Nat) (pz : Option InitPz) :
    Fixes AX (Libc.areaBytes q n ur pz : MX _) := by
  unfold Libc.areaBytes; axw
/-- The `captures` bar on a library read (`Libc.barCheck`). -/
theorem nw_barCheck (p : PPtr) (n : Nat) : Fixes AX (Libc.barCheck p n : MX Unit) := by
  unfold Libc.barCheck; axw
attribute [semwalk] nw_areaBytes nw_barCheck
/-- An array a reader reads whole (`Libc.readArea`). -/
theorem nw_readArea (cfg : SemCfg) (what : String) (p : Val) (n : Nat) :
    Fixes AX (Libc.readArea cfg what p n : MX _) := by
  unfold Libc.readArea; axw
/-- Bytes stored as one store (`Libc.storeBytes`). -/
theorem nw_storeBytes (d : PPtr) (bs : List UInt8) : Fixes AX (Libc.storeBytes d bs : MX Unit) := by
  unfold Libc.storeBytes; axw
attribute [semwalk] nw_readArea nw_storeBytes
/-- A list's effects, in order (`List.forM`). -/
theorem nw_forM {γ : Type} {f : γ → MX PUnit} (hf : ∀ a, Fixes AX (f a)) :
    ∀ l : List γ, Fixes AX (l.forM f)
  | [] => Fixes.pure' _
  | a :: l => Fixes.bind (hf a) fun _ => nw_forM hf l
attribute [semwalk] nw_forM
/-- The environment's answer to a question (`Sys.draw`). -/
theorem nw_draw (q : OS.Ask) : Fixes AX (Sys.draw q : MX OS.Answer) := by
  unfold Sys.draw; split <;> axw
/-- The caller's bytes read (`Sys.copyIn`). -/
theorem nw_copyIn (cfg : SemCfg) (p : Val) (n : Nat) :
    Fixes AX (Sys.copyIn cfg p n : MX (List UInt8)) := by
  unfold Sys.copyIn; axw
/-- The bytes stored for the caller (`Sys.copyOut`). -/
theorem nw_copyOut (cfg : SemCfg) (p : Val) (bs : List UInt8) :
    Fixes AX (Sys.copyOut cfg p bs : MX Unit) := by
  unfold Sys.copyOut; axw
/-- The start at the first OS entry (`Sys.ensureStarted`). -/
theorem nw_ensureStarted (cfg : SemCfg) : Fixes AX (Sys.ensureStarted cfg : MX Unit) := by
  unfold Sys.ensureStarted Sys.startAnswers; axw
attribute [semwalk] nw_draw nw_copyIn nw_copyOut nw_ensureStarted
/-- The source's word at a point of a call (`Sys.src`). -/
theorem nw_src (cfg : SemCfg) (p : Sys.Point) :
    Fixes AX (Sys.src cfg p : MX (Option (List Nat))) := by
  unfold Sys.src; split <;> axw
attribute [semwalk] nw_src
/-- The answer to a question (`Sys.answer`). -/
theorem nw_answer (cfg : SemCfg) (q : OS.Ask) : Fixes AX (Sys.answer cfg q : MX OS.Answer) := by
  unfold Sys.answer; split <;> axw
attribute [semwalk] nw_answer
/-- A kernel critical section run through the instance (`OSOps.run` over `Sys.osOps`). -/
theorem nw_osRun (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R) (a : A) :
    Fixes AX ((Sys.osOps cfg).run sp a : MX (Option R)) := by
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.osOps
  axw
attribute [semwalk] nw_osRun
/-- One section of a call (`Sys.runSection`). -/
theorem nw_runSection (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes AX (Sys.runSection cfg c : MX Sys.Ret) := by
  unfold Sys.runSection; axw
attribute [semwalk] nw_runSection
/-- **A call that goes on in a later step** (`Sys.resume`): the gate, then one section. -/
theorem nw_resume (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes AX (Sys.resume cfg c : MX Sys.Ret) := by
  unfold Sys.resume; axw
attribute [semwalk] nw_resume
/-- **A system call through the kernel's table** (`Sys.exec`) keeps `NW`. -/
theorem nw_exec (cfg : SemCfg) (pointer : Nat → Val) (n : Nat) (args : List Nat) :
    Fixes AX (Sys.exec cfg pointer n args : MX Sys.Ret) := by
  unfold Sys.exec; axw
attribute [semwalk] nw_exec
theorem nw_freezeVal (v : Val) : Fixes AX (freezeVal v) := by
  unfold freezeVal; axw
theorem nw_applyLeaf (md : ValMd) (v : Val) : Fixes AX (md.applyLeaf v) := by
  unfold ValMd.applyLeaf; axw
attribute [semwalk] nw_applyLeaf
theorem nw_mdApply (md : ValMd) (v : Val) : Fixes AX (md.apply v) := by
  unfold ValMd.apply; axw

attribute [semwalk] nw_icmpVal nw_freezeVal nw_mdApply
theorem nw_mdApplyPoison (md : ValMd) (v : Val) : Fixes AX (md.applyPoison v) := by
  unfold ValMd.applyPoison; axw
attribute [semwalk] nw_mdApplyPoison

theorem nw_decode {α : Type} (k : ChoiceKind) (dec : Nat → α) :
    Fixes AX (FVM.decode k dec : MX α) :=
  Fixes.of_run fun _ _ _ _ _ h => by cases h; rfl
attribute [semwalk] nw_decode
theorem nw_pick {w : Nat} (fp : FpCfg) (cs : List (BitVec w)) :
    Fixes AX (pick fp cs) := by
  unfold pick; axw
attribute [semwalk] nw_pick
theorem nw_fbinVal (fp : FpCfg) (op : FBinOp) (fl : FFlags) (f : FTy) (a b : Val) :
    Fixes AX (fbinVal fp op fl f a b) := by unfold fbinVal; axw
theorem nw_fnegVal (fp : FpCfg) (fl : FFlags) (f : FTy) (a : Val) :
    Fixes AX (fnegVal fp fl f a) := by unfold fnegVal; axw
theorem nw_fcmpVal (p : FCmpPred) (fl : FFlags) (f : FTy) (a b : Val) :
    Fixes AX (fcmpVal p fl f a b) := by unfold fcmpVal; axw
theorem nw_fcastVal (fp : FpCfg) (op : FCastOp) (fl : FFlags) (nn : Bool) (src dst : Ty)
    (v : Val) : Fixes AX (fcastVal fp op fl nn src dst v) := by unfold fcastVal; axw
theorem nw_fmaVal (fp : FpCfg) (t : Ty) (a b c : Val) :
    Fixes AX (fmaVal fp t a b c) := by
  unfold fmaVal; axw
theorem nw_fmuladdVal (fp : FpCfg) (t : Ty) (a b c : Val) :
    Fixes AX (fmuladdVal fp t a b c) := by unfold fmuladdVal FVM.either; axw
attribute [semwalk] nw_fbinVal nw_fnegVal nw_fcmpVal nw_fcastVal nw_fmaVal
attribute [semwalk] nw_fmuladdVal
theorem nw_fbinCVal (fp : FpCfg) (op : FBinOp) (fl : FFlags) (f : FTy) (cs : List Contraction)
    (ρ : Env) (a b : Val) : Fixes AX (fbinCVal fp op fl f cs ρ a b) := by
  cases cs with
  | nil => exact nw_fbinVal _ _ _ _ _ _
  | cons c cs =>
    simp only [fbinCVal, Contraction.cands, FmaOpd.read, Contraction.holds, pickAlt,
      FVM.either]
    axw
attribute [semwalk] nw_fbinCVal

theorem nw_bitextractVal (t : Ty) (src off : Val) :
    Fixes AX (bitextractVal t src off) := by
  unfold bitextractVal; axw
theorem nw_bitinsertVal (bt t : Ty) (base v off : Val) :
    Fixes AX (bitinsertVal bt t base v off) := by
  unfold bitinsertVal; axw
attribute [semwalk] nw_bitextractVal nw_bitinsertVal

theorem nw_volatilePre (okTy : Bool) (what : String) (p : PPtr) (n a : Nat)
    (acc : Mem.Access) : Fixes AX (volatilePre okTy what p n a acc) := by
  unfold volatilePre; axw
attribute [semwalk] nw_volatilePre

theorem nw_cmpxchgCapture (t : Ty) (c r : Val) : Fixes AX (cmpxchgCapture t c r) := by
  unfold cmpxchgCapture; axw
attribute [semwalk] nw_cmpxchgCapture

theorem nw_instExec (ρ : Env) (i : Inst) (ur : List Nat) (fp : FpCfg) (sl : I2PSlice)
    (tgt : Target) :
    Fixes AX (i.exec ρ ur fp sl tgt) := by
  unfold Inst.exec; axw
attribute [semwalk] nw_instExec

theorem nw_excBlock (what : String) (v : Val) : Fixes AX (Eh.excBlock what v) := by
  unfold Eh.excBlock; axw
theorem nw_getField (p : Ptr) (off : Nat) (t : Ty) : Fixes AX (Eh.getField p off t) := by
  unfold Eh.getField; axw
theorem nw_setField (p : Ptr) (off : Nat) (t : Ty) (v : Val) :
    Fixes AX (Eh.setField p off t v) := by
  unfold Eh.setField; axw
attribute [semwalk] nw_excBlock nw_getField nw_setField
theorem nw_getPtrField (what : String) (p : Ptr) (off : Nat) :
    Fixes AX (Eh.getPtrField what p off) := by
  unfold Eh.getPtrField; axw
attribute [semwalk] nw_getPtrField
theorem nw_thrownType (what : String) (p : Ptr) : Fixes AX (Eh.thrownType what p) := by
  unfold Eh.thrownType; axw
theorem nw_caught : Fixes AX Eh.caught := by unfold Eh.caught; axw
theorem nw_setCaught (e : List Ptr) : Fixes AX (Eh.setCaught e) := by
  unfold Eh.setCaught; axw
theorem nw_release (p : Ptr) : Fixes AX (Eh.release p) := by unfold Eh.release; axw
attribute [semwalk] nw_thrownType nw_caught nw_setCaught nw_release
theorem nw_allocate (n : Nat) : Fixes AX (Eh.allocate n) := by unfold Eh.allocate; axw
theorem nw_free (obj : Val) : Fixes AX (Eh.free obj) := by unfold Eh.free; axw
theorem nw_throw_ (obj tinfo dtor : Val) : Fixes AX (Eh.throw_ obj tinfo dtor) := by
  unfold Eh.throw_; axw
theorem nw_getExceptionPtr (exn : Val) : Fixes AX (Eh.getExceptionPtr exn) := by
  unfold Eh.getExceptionPtr; axw
theorem nw_beginCatch (exn : Val) : Fixes AX (Eh.beginCatch exn) := by
  unfold Eh.beginCatch; axw
theorem nw_endCatch : Fixes AX Eh.endCatch := by unfold Eh.endCatch; axw
attribute [semwalk] nw_allocate nw_free nw_throw_ nw_getExceptionPtr nw_beginCatch
attribute [semwalk] nw_endCatch
theorem nw_typeidFor (tinfo : Val) : Fixes AX (Eh.typeidFor tinfo) := by
  unfold Eh.typeidFor; axw
theorem nw_catches (m : Module) (h t : GlobalId) : Fixes AX (Eh.catches m h t) := by
  unfold Eh.catches; axw
attribute [semwalk] nw_typeidFor nw_catches
theorem nw_firstCatch (m : Module) (t : GlobalId) :
    ∀ cs : List CatchClause, Fixes AX (Eh.firstCatch m t cs)
  | [] => by rw [Eh.firstCatch]; axw
  | .all :: _ => by rw [Eh.firstCatch]; axw
  | .typeinfo g :: cs => by
    rw [Eh.firstCatch]
    exact Fixes.bind (nw_catches m g t) fun b => by
      cases b
      · exact nw_firstCatch m t cs
      · exact Fixes.pure' _
attribute [semwalk] nw_firstCatch
theorem nw_adjustedFor (m : Module) (p : Ptr) (c : CatchClause) :
    Fixes AX (Eh.adjustedFor m p c) := by
  cases c <;> simp only [Eh.adjustedFor] <;> axw
attribute [semwalk] nw_adjustedFor
theorem nw_landing? (m : Module) (lp : LandingPad) (e : Val) :
    Fixes AX (Eh.landing? m lp e) := by
  unfold Eh.landing?; axw
theorem nw_checkResume (e : Val) : Fixes AX (Eh.checkResume e) := by
  unfold Eh.checkResume; axw
attribute [semwalk] nw_checkResume nw_landing?

theorem nw_assumeAlignExec (aw ow : Nat) (p a off : Val) :
    Fixes AX (assumeAlignExec aw ow p a off) := by
  unfold assumeAlignExec; axw
attribute [semwalk] nw_assumeAlignExec

theorem nw_intLanes (t : Ty) (v : Val) : Fixes AX (intLanes t v) := by
  unfold intLanes; axw
theorem nw_ofLanes (w : Nat) (b : Bool) (xs : List (PVal w)) :
    Fixes AX (ofLanes w b xs) := by
  unfold ofLanes; axw
attribute [semwalk] nw_intLanes nw_ofLanes
theorem nw_lanes1 (t : Ty) (f : {w : Nat} → PVal w → PVal w) (a : Val) :
    Fixes AX (lanes1 t f a) := by
  unfold lanes1; axw
theorem nw_lanes2 (t : Ty) (f : {w : Nat} → PVal w → PVal w → PVal w) (a b : Val) :
    Fixes AX (lanes2 t f a b) := by
  unfold lanes2; axw
theorem nw_lanes3 (t : Ty) (f : {w : Nat} → PVal w → PVal w → PVal w → PVal w) (a b c : Val) :
    Fixes AX (lanes3 t f a b c) := by
  unfold lanes3; axw
theorem nw_immBool (v : Val) : Fixes AX (immBool v) := by unfold immBool; axw
theorem nw_memLen (w : Nat) (v : Val) : Fixes AX (memLen w v) := by unfold memLen; axw

attribute [semwalk] nw_lanes1 nw_lanes2 nw_lanes3 nw_immBool nw_memLen
theorem nw_checkInlineRanges (i : Intrinsic) (d s : PPtr) (n : Nat) :
    Fixes AX (checkInlineRanges i d s n) := by unfold checkInlineRanges; axw
attribute [semwalk] nw_checkInlineRanges
theorem nw_copyOverlapUB (d s : PPtr) (n : Nat) :
    Fixes AX (copyOverlapUB d s n) := by unfold copyOverlapUB; axw
attribute [semwalk] nw_copyOverlapUB
theorem nw_volatileBulk (vol : Bool) (i : Intrinsic) (d : PPtr) (s : Option PPtr) (n : Nat) :
    Fixes AX (volatileBulk vol i d s n) := by unfold volatileBulk; axw
attribute [semwalk] nw_volatileBulk

theorem nw_volatileAfter (vol : Bool) : Fixes AX (volatileAfter vol) := by
  unfold volatileAfter; axw
attribute [semwalk] nw_volatileAfter

theorem nw_vaBuild (pr : VaPrep) : Fixes AX (vaBuild pr : MX VaRec) := by
  unfold vaBuild; axw
attribute [semwalk] nw_vaBuild
theorem nw_vaAreas : Fixes AX (vaAreas : MX (VaRec × Option VaPrep)) := by
  unfold vaAreas; axw
theorem nw_vaFill (p : Ptr) (bs : List Byte) : Fixes AX (vaFill p bs : MX Unit) := by
  unfold vaFill; axw
attribute [semwalk] nw_vaAreas nw_vaFill
theorem nw_vaStartExec (p : Val) : Fixes AX (vaStartExec p : MX Unit) := by
  unfold vaStartExec; axw
theorem nw_vaEndExec (p : Val) : Fixes AX (vaEndExec p : MX Unit) := by
  unfold vaEndExec; axw
theorem nw_vaCopyBytes (d s : PPtr) : Fixes AX (vaCopyBytes d s : MX Val) := by
  unfold vaCopyBytes; axw
attribute [semwalk] nw_vaCopyBytes
theorem nw_vaCopyExec (d s : Val) : Fixes AX (vaCopyExec d s : MX Unit) := by
  unfold vaCopyExec; axw
attribute [semwalk] nw_vaStartExec nw_vaEndExec nw_vaCopyExec

/-! ### IR/Sem/Sys/Raw.lean: the raw entry -/

/-- The registers' words (`Sys.rawWords`): recursion on the list. -/
theorem nw_rawWords : ∀ vs : List Val, Fixes AX (Sys.rawWords vs : MX (List Nat))
  | [] => by rw [Sys.rawWords]; axw
  | v :: vs => by rw [Sys.rawWords]; axw; exact nw_rawWords vs
attribute [semwalk] nw_rawWords
/-- A call decoded through the kernel's table (`Sys.rawDecode`). -/
theorem nw_rawDecode (mem : Bool) (num : Val) (args : List Val) :
    Fixes AX (Sys.rawDecode mem num args : MX (OS.Linux.Call Val)) := by
  unfold Sys.rawDecode; axw
/-- The caller's bytes read (`Sys.rawCopyIn`). -/
theorem nw_rawCopyIn (bulk : Option Nat) (p : Val) (n : Nat) :
    Fixes AX (Sys.rawCopyIn bulk p n : MX (List UInt8)) := by
  unfold Sys.rawCopyIn; axw
/-- The bytes stored for the caller (`Sys.rawCopyOut`). -/
theorem nw_rawCopyOut (bulk : Option Nat) (p : Val) (bs : List UInt8) :
    Fixes AX (Sys.rawCopyOut bulk p bs : MX Unit) := by
  unfold Sys.rawCopyOut; axw
attribute [semwalk] nw_rawDecode nw_rawCopyIn nw_rawCopyOut
/-- A section run through the raw entry's instance (`OSOps.run` over `Sys.rawOps`). -/
theorem nw_rawRun (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R) (a : A) :
    Fixes AX ((Sys.rawOps cfg).run sp a : MX (Option R)) := by
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.rawOps
  axw
/-- A section that copies nothing (`OSOps.run` over `Sys.quietOps`). -/
theorem nw_quietRun (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R) (a : A) :
    Fixes AX ((Sys.quietOps cfg).run sp a : MX (Option R)) := by
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.quietOps Sys.rawOps
  axw
/-- A section that only copies in (`OSOps.run` over `Sys.inOps`). -/
theorem nw_inRun (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R) (a : A) :
    Fixes AX ((Sys.inOps cfg).run sp a : MX (Option R)) := by
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.inOps Sys.rawOps
  axw
/-- What a section's run gives (`Sys.retOf`). -/
theorem nw_retOf (r : Option (OS.Linux.Next (OS.Linux.Call Val))) :
    Fixes AX (Sys.retOf r : MX Sys.Ret) := by
  unfold Sys.retOf; axw
attribute [semwalk] nw_rawRun nw_quietRun nw_inRun nw_retOf
/-- The sections (`Sys.rawSection`, `Sys.quietSection`, `Sys.inSection`). -/
theorem nw_rawSection (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes AX (Sys.rawSection cfg c : MX Sys.Ret) := by
  unfold Sys.rawSection; axw
theorem nw_quietSection (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes AX (Sys.quietSection cfg c : MX Sys.Ret) := by
  unfold Sys.quietSection; axw
theorem nw_inSection (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes AX (Sys.inSection cfg c : MX Sys.Ret) := by
  unfold Sys.inSection; axw
attribute [semwalk] nw_rawSection nw_quietSection nw_inSection
/-- The sections that copy nothing (`Sys.rawQuiet`): recursion on the fuel. -/
theorem nw_rawQuiet (cfg : SemCfg) :
    ∀ k (c : OS.Linux.Call Val), Fixes AX (Sys.rawQuiet cfg k c : MX Sys.Ret)
  | 0, c => by rw [Sys.rawQuiet]; axw
  | k + 1, c => by rw [Sys.rawQuiet]; axw; exact nw_rawQuiet cfg k _
attribute [semwalk] nw_rawQuiet
/-- The copying sections (`Sys.rawCopying`), then the whole call (`Sys.rawWhole`). -/
theorem nw_rawCopying (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes AX (Sys.rawCopying cfg c : MX Sys.Ret) := by
  unfold Sys.rawCopying; axw
attribute [semwalk] nw_rawCopying
theorem nw_rawWhole (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes AX (Sys.rawWhole cfg c : MX Sys.Ret) := by
  unfold Sys.rawWhole; axw
attribute [semwalk] nw_rawWhole
/-- **A system call through the raw entry** (`Sys.raw`, `Sys.rawResume`) keeps
`NW`. -/
theorem nw_raw (cfg : SemCfg) (mem : Bool) (num : Val) (args : List Val) :
    Fixes AX (Sys.raw cfg mem num args : MX Sys.Ret) := by
  unfold Sys.raw; axw
theorem nw_rawResume (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes AX (Sys.rawResume cfg c : MX Sys.Ret) := by
  unfold Sys.rawResume; axw
attribute [semwalk] nw_raw nw_rawResume

/-- `nw_intrinsicExec` at one shape of the argument list, a case per intrinsic: the call
unfolded, its `match` reduced on the constructors (`simp only`), then the walk. No `split` of that
`match`: its splitter, which Lean builds anew in each module that splits it, costs about half the
default heartbeats, for the overlap of its last arm with the others. -/
local macro "nw_intr" : tactic => `(tactic| (
  intro i; cases i <;> (delta Intrinsic.exec; simp only; axw)))

section IntrShapes
variable {fty : FnTy} {cfg : SemCfg} {a b c d e : Val} {rest : List Val}

theorem nw_intrinsicExec_0 : ∀ i : Intrinsic,
    Fixes AX (i.exec [] fty cfg) := by nw_intr
theorem nw_intrinsicExec_1 : ∀ i : Intrinsic,
    Fixes AX (i.exec [a] fty cfg) := by nw_intr
theorem nw_intrinsicExec_2 : ∀ i : Intrinsic,
    Fixes AX (i.exec [a, b] fty cfg) := by nw_intr
theorem nw_intrinsicExec_3 : ∀ i : Intrinsic,
    Fixes AX (i.exec [a, b, c] fty cfg) := by nw_intr
theorem nw_intrinsicExec_4 : ∀ i : Intrinsic,
    Fixes AX (i.exec [a, b, c, d] fty cfg) := by nw_intr
theorem nw_intrinsicExec_5 : ∀ i : Intrinsic,
    Fixes AX (i.exec (a :: b :: c :: d :: e :: rest) fty cfg) := by nw_intr

end IntrShapes

theorem nw_intrinsicExec (i : Intrinsic) (args : List Val) (fty : FnTy)
    (cfg : SemCfg) : Fixes AX (i.exec args fty cfg) := by
  rcases args with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
  · exact nw_intrinsicExec_0 i
  · exact nw_intrinsicExec_1 i
  · exact nw_intrinsicExec_2 i
  · exact nw_intrinsicExec_3 i
  · exact nw_intrinsicExec_4 i
  · exact nw_intrinsicExec_5 i
attribute [semwalk] nw_intrinsicExec

theorem nw_func? (m : Module) (f : FnId) : Fixes AX (m.func? f) := by
  unfold Module.func?; axw
theorem nw_decl? (m : Module) (d : DeclId) : Fixes AX (m.decl? d) := by
  unfold Module.decl?; axw
theorem nw_block? (fn : Func) (l : Label) : Fixes AX (fn.block? l) := by
  unfold Func.block?; axw
attribute [semwalk] nw_func? nw_decl? nw_block?
theorem nw_codeTy (m : Module) (c : Code) : Fixes AX (codeTy m c) := by
  unfold codeTy; axw
attribute [semwalk] nw_codeTy
theorem nw_checkDerefBytes (what attr : String) (p : Ptr) (n : Nat) :
    Fixes AX (checkDerefBytes what attr p n) := by
  unfold checkDerefBytes; axw
attribute [semwalk] nw_checkDerefBytes
theorem nw_checkAttrs (what : String) (a : ParamAttrs) (v : Val) :
    Fixes AX (checkAttrs what a v) := by
  unfold checkAttrs; axw
attribute [semwalk] nw_checkAttrs
theorem nw_storeBackRead (p : Ptr) (n : Nat) : Fixes AX (storeBackRead p n) := by
  unfold storeBackRead; axw
attribute [semwalk] nw_storeBackRead
theorem nw_byvalForbidden (p : Ptr) (n al : Nat) :
    Fixes AX (byvalForbidden p n al) := by
  unfold byvalForbidden; axw
attribute [semwalk] nw_byvalForbidden
theorem nw_abiCheck (what : String) (as : List ParamAttrs) (need : Nat) (p : Ptr) :
    Fixes AX (abiCheck what as need p) := by
  unfold abiCheck; axw
attribute [semwalk] nw_abiCheck
theorem nw_checkDeref (what : String) (d n : Nat) (v : Val) (as : List ParamAttrs)
    (pend : Bool) : Fixes AX (checkDeref what d n v as pend) := by
  unfold checkDeref; axw
attribute [semwalk] nw_checkDeref
theorem nw_poisonArg (n : Option Nat) (v : Val) : Fixes AX (poisonArg n v) := by
  unfold poisonArg; axw
attribute [semwalk] nw_poisonArg
theorem nw_poisonParam (a : ParamAttrs) (u : Bool) (x : Option Val) :
    Fixes AX (poisonParam a u x) := by
  unfold poisonParam; axw
attribute [semwalk] nw_poisonParam
theorem nw_poisonRecorded (i : Nat) (a : ParamAttrs) (u : Bool) (x : Option Val) :
    Fixes AX (poisonRecorded i a u x) := by
  unfold poisonRecorded; axw
attribute [semwalk] nw_poisonRecorded
theorem nw_freeCopy (v : Val) : Fixes AX (freeCopy v) := by
  unfold freeCopy; axw
attribute [semwalk] nw_freeCopy
theorem nw_poisonDead (a : ParamAttrs) (u : Bool) (x : Val) :
    Fixes AX (poisonDead a u x) := by
  unfold poisonDead; axw
attribute [semwalk] nw_poisonDead
theorem nw_argAtExit (a : ParamAttrs) (u : Bool) (x : Val) :
    Fixes AX (argAtExit a u x) := by
  unfold argAtExit; axw
attribute [semwalk] nw_argAtExit
theorem nw_foldlM {γ δ : Type} {f : γ → δ → MX γ} (hf : ∀ a b, Fixes AX (f a b)) :
    ∀ (l : List δ) (a : γ), Fixes AX (l.foldlM f a)
  | [], _ => Fixes.pure' _
  | b :: l, a => by
    rw [List.foldlM_cons]
    exact Fixes.bind (hf a b) fun c => nw_foldlM hf l c
theorem nw_checkAttrsAll (what : String) (as : List ParamAttrs) (md : ValMd) (v : Val)
    (pend : Bool) : Fixes AX (checkAttrsAll what as md v pend) := by
  unfold checkAttrsAll
  refine Fixes.bind (Fixes.forIn_list (fun _ _ => by axw)) fun _ => ?_
  refine Fixes.bind (nw_foldlM (fun _ _ => by axw) _ _) fun _ => ?_
  axw
attribute [semwalk] nw_checkAttrsAll
theorem nw_checkAbi (what : String) (as : List ParamAttrs) (v : Val) :
    Fixes AX (checkAbi what as v) := by
  unfold checkAbi; axw
attribute [semwalk] nw_checkAbi
theorem nw_checkArg (what : String) (as : List ParamAttrs) (v : Val) :
    Fixes AX (checkArg what as v) := by
  unfold checkArg; axw
attribute [semwalk] nw_checkArg
theorem nw_poisonInitializes (pr : ParamShadow) :
    Fixes AX (poisonInitializes pr) := by
  unfold poisonInitializes; axw
theorem nw_exitParams (u : Bool) (arg : Nat → Option Val) :
    ∀ (ps : List ParamAttrs) (i : Nat), Fixes AX (exitParams false u arg ps i)
  | [], _ => by rw [exitParams]; axw
  | _ :: ps, i => by
    rw [exitParams]
    have := nw_exitParams u arg ps (i + 1)
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    axw
attribute [semwalk] nw_exitParams
theorem nw_enterActive (m : Module) (f : FnId) : Fixes AX (enterActive m f) := by
  unfold enterActive; axw
attribute [semwalk] nw_poisonInitializes nw_enterActive
theorem nw_vaTakeCall :
    Fixes AX (vaTakeCall : MX (Option (List (Ty × Option (Nat × Nat))))) := by
  unfold vaTakeCall; axw
theorem nw_vaPrep (fn : Func) (args : List Val) (ins : List (Ty × Option (Nat × Nat))) :
    Fixes AX (vaPrep fn args ins : MX VaPrep) := by
  unfold vaPrep; axw
attribute [semwalk] nw_vaTakeCall nw_vaPrep
theorem nw_takeJump (fn : Func) (fr : FnFrame) (ρ : Env) (vis pushed : List Val) (j : Jump) :
    Fixes AX (takeJump fn fr ρ vis pushed j) := by
  unfold takeJump; axw
attribute [semwalk] nw_takeJump
theorem nw_resolve (m : Module) (ρ : Env) (cl : Call) (c : Callee) :
    Fixes AX (c.resolve m ρ cl) := by
  unfold Callee.resolve; axw
attribute [semwalk] nw_resolve
theorem nw_codeParamAttrs (m : Module) (c : Code) : Fixes AX (c.paramAttrs m) := by
  unfold Code.paramAttrs; axw
theorem nw_codeRetAttrs (m : Module) (c : Code) : Fixes AX (c.retAttrs m) := by
  unfold Code.retAttrs; axw
attribute [semwalk] nw_codeParamAttrs nw_codeRetAttrs
theorem nw_callTargetRetAttrs (m : Module) (t : CallTarget) :
    Fixes AX (t.retAttrs m) := by
  unfold CallTarget.retAttrs; axw
attribute [semwalk] nw_callTargetRetAttrs
theorem nw_checkCallArgs (ρ : Env) (ps : List ParamAttrs) :
    ∀ (i : Nat) (as : List Arg), Fixes AX (checkCallArgs ρ ps i as)
  | _, [] => by unfold checkCallArgs; axw
  | i, ⟨_, _, _⟩ :: as => by
    have ih := nw_checkCallArgs ρ ps (i + 1) as
    unfold checkCallArgs; axw
theorem nw_checkStoreBacks : ∀ xs : List ArgPre, Fixes AX (checkStoreBacks xs)
  | [] => by unfold checkStoreBacks; axw
  | .val _ :: xs => by have ih := nw_checkStoreBacks xs; unfold checkStoreBacks; axw
  | .copy .. :: xs => by have ih := nw_checkStoreBacks xs; unfold checkStoreBacks; axw
  | .storeBack .. :: xs => by have ih := nw_checkStoreBacks xs; unfold checkStoreBacks; axw
  | .refused _ :: xs => by have ih := nw_checkStoreBacks xs; unfold checkStoreBacks; axw
theorem nw_raiseRefused (pend : Option String) :
    ∀ xs : List ArgPre, Fixes AX (raiseRefused pend xs)
  | [] => by unfold raiseRefused; axw
  | .val _ :: xs => by have ih := nw_raiseRefused pend xs; unfold raiseRefused; axw
  | .copy .. :: xs => by have ih := nw_raiseRefused pend xs; unfold raiseRefused; axw
  | .storeBack .. :: xs => by have ih := nw_raiseRefused pend xs; unfold raiseRefused; axw
  | .refused _ :: _ => by unfold raiseRefused; axw
theorem nw_makeCopies (pre : List ArgPre) :
    ∀ xs : List ArgPre, Fixes AX (makeCopies pre xs)
  | [] => by unfold makeCopies; axw
  | .val _ :: xs => by have ih := nw_makeCopies pre xs; unfold makeCopies; axw
  | .copy .. :: xs => by have ih := nw_makeCopies pre xs; unfold makeCopies; axw
  | .storeBack .. :: xs => by have ih := nw_makeCopies pre xs; unfold makeCopies; axw
  | .refused _ :: _ => by unfold makeCopies; axw
attribute [semwalk] nw_checkCallArgs nw_checkStoreBacks nw_raiseRefused nw_makeCopies
theorem nw_chargeCopies (cfg : SemCfg) (n : Nat) : Fixes AX (chargeCopies cfg n : MX Unit) := by
  unfold chargeCopies; axw
theorem nw_releaseCopies (n : Nat) : Fixes AX (releaseCopies n : MX Unit) := by
  unfold releaseCopies; axw
attribute [semwalk] nw_chargeCopies nw_releaseCopies
theorem nw_evalCallArgs (cfg : SemCfg) (n : Nat) (ρ : Env) (ps : List ParamAttrs) (i : Nat)
    (as : List Arg) (pend : Option String) : Fixes AX (evalCallArgs cfg n ρ ps i as pend) := by
  unfold evalCallArgs; axw
attribute [semwalk] nw_evalCallArgs
theorem nw_checkReturnedArgs (ret : Ty) (v : Val) :
    ∀ (as : List Arg) (xs : List Val), Fixes AX (checkReturnedArgs ret v as xs)
  | [], _ => by unfold checkReturnedArgs; axw
  | _ :: _, [] => by unfold checkReturnedArgs; axw
  | ⟨_, _, _⟩ :: as, _ :: xs => by
    have ih := nw_checkReturnedArgs ret v as xs
    unfold checkReturnedArgs; axw
attribute [semwalk] nw_checkReturnedArgs
theorem nw_unwindArgs : ∀ (as : List Arg) (xs : List Val), Fixes AX (unwindArgs as xs)
  | [], _ => by unfold unwindArgs; axw
  | _ :: _, [] => by unfold unwindArgs; axw
  | ⟨_, _, _⟩ :: as, _ :: xs => by
    have ih := nw_unwindArgs as xs
    unfold unwindArgs; axw
attribute [semwalk] nw_unwindArgs
theorem nw_unwindCopies : ∀ (as : List Arg) (xs : List Val), Fixes AX (unwindCopies as xs)
  | [], _ => by unfold unwindCopies; axw
  | _ :: _, [] => by unfold unwindCopies; axw
  | ⟨_, _, _⟩ :: as, _ :: xs => by
    have ih := nw_unwindCopies as xs
    unfold unwindCopies; axw
attribute [semwalk] nw_unwindCopies
theorem nw_callResult (c : Call) (cr : ParamAttrs) (args : List Val) (v : Val)
    (late : CalleeLate) : Fixes AX (callResult c cr args v late) := by
  unfold callResult; axw
attribute [semwalk] nw_callResult
theorem nw_syncCheck (a : Atomic) : Fixes AX (syncCheck a) := by
  unfold syncCheck; axw
attribute [semwalk] nw_syncCheck
theorem nw_nosyncLate (m : Module) (i : Inst) : Fixes AX (nosyncLate m i) := by
  unfold nosyncLate; axw
attribute [semwalk] nw_nosyncLate
theorem nw_checkInstEffect (ρ : Env) (i : Inst) : Fixes AX (checkInstEffect ρ i) := by
  unfold checkInstEffect; axw
attribute [semwalk] nw_checkInstEffect
theorem nw_checkCasWrite (ρ : Env) (i : Inst) (v : Val) :
    Fixes AX (checkCasWrite ρ i v) := by
  unfold checkCasWrite; axw
attribute [semwalk] nw_checkCasWrite
theorem nw_hideByval (fn : Func) (ρ : Env) (h : Bool) : Fixes AX (hideByval fn ρ h) := by
  unfold hideByval; axw
attribute [semwalk] nw_hideByval
theorem nw_markNoModRef (h : Bool) : Fixes AX (markNoModRef h) := by
  unfold markNoModRef; axw
attribute [semwalk] nw_markNoModRef
theorem nw_hideFrame (fn : Func) (ρ : Env) (h : Bool) : Fixes AX (hideFrame fn ρ h) := by
  unfold hideFrame; axw
attribute [semwalk] nw_hideFrame
theorem nw_vaTailTag (fn : Func) (ρ : Env) (tl : Bool) (i : Intrinsic) (args : List Val) :
    Fixes AX (vaTailTag fn ρ tl i args : MX Unit) := by
  unfold vaTailTag; axw
attribute [semwalk] nw_vaTailTag
theorem nw_vaNoteCall (fty : FnTy) (code : Code) (args : List Arg) :
    Fixes AX (vaNoteCall fty code args : MX Unit) := by
  unfold vaNoteCall; axw
theorem nw_vaExit (fn : Func) : Fixes AX (vaExit fn : MX Unit) := by
  unfold vaExit; axw
attribute [semwalk] nw_vaNoteCall nw_vaExit
theorem nw_beginCall (cfg : SemCfg) (m : Module) (fn : Func) (ρ : Env) (c : Call) :
    Fixes AX (beginCall cfg m fn ρ c) := by
  unfold beginCall; axw
theorem nw_allocaStep (cfg : SemCfg) (ρ : Env) (st sd : Bool) (t : Ty) (cw : Nat)
    (n : Opd) (al : Nat) : Fixes AX (allocaStep cfg ρ st sd t cw n al) := by
  unfold allocaStep; axw
attribute [semwalk] nw_beginCall nw_allocaStep
theorem nw_padFor (m : Module) (fn : Func) (k : RetK) (e : Val) :
    Fixes AX (padFor m fn k e) := by
  unfold padFor; axw
attribute [semwalk] nw_padFor
theorem nw_fnResume (m : Module) (fr : FnFrame) (v : Val) :
    Fixes AX (fnResume m fr (.ret v)) := by
  unfold fnResume; axw
theorem nw_allocCode (n : Nat) (u : Nat → Bool) : Fixes AX (allocCode n u) := by
  unfold allocCode
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  axw
attribute [semwalk] nw_allocCode

theorem nw_initModule (m : Module) : Fixes AX (initModule m) := by
  unfold initModule
  axw

  exact nw_constEval _


/-! ## The thread library and the thread step's checks -/

@[semwalk] theorem nw_storeArg (p : Val) (t : Ty) (v : Val) (al : Nat) :
    Fixes AX (storeArg (H := GMem pk) p t v al) := by
  unfold storeArg; axw
@[semwalk] theorem nw_threadId (t : Tid) : Fixes AX (threadId? (H := GMem pk) t) := by
  unfold threadId?; axw
@[semwalk] theorem nw_joinDone (t : Tid) : Fixes AX (joinDone (H := GMem pk) t) := by
  unfold joinDone; axw
@[semwalk] theorem nw_joinedChecks (e : EnvFrame) (dc : Decl) (p : Val) :
    Fixes AX (joinedChecks (H := GMem pk) e dc p) := by
  unfold joinedChecks; axw
@[semwalk] theorem nw_builtinResult (e : EnvFrame) (dc : Decl) (args : List Val) (v : Val) :
    Fixes AX (builtinResult (H := GMem pk) e dc args v) := by
  unfold builtinResult; axw
@[semwalk] theorem nw_joinNote (t u : Tid) : Fixes AX (joinNote (H := GMem pk) t u) := by
  unfold joinNote; axw
@[semwalk] theorem nw_joinChecks (t u : Tid) (e : EnvFrame) (args : List Val) :
    Fixes AX (joinChecks (H := GMem pk) t u e args) := by
  unfold joinChecks; axw
@[semwalk] theorem nw_threadPrelude (f : ThreadFn) (e : EnvFrame) (dc : Decl) :
    Fixes AX (threadPrelude (H := GMem pk) f e dc) := by
  unfold threadPrelude checkArgs; axw
@[semwalk] theorem nw_startCode (m : Module) (v : Val) : Fixes AX (startCode (H := GMem pk) m v) := by
  unfold startCode; axw
@[semwalk] theorem nw_startPending (m : Module) (c : Code) :
    Fixes AX (startPending (H := GMem pk) m c) := by
  unfold startPending; axw
@[semwalk] theorem nw_createChecks (m : Module) (e : EnvFrame) (dc : Decl) (args : List Val)
    (an : Bool) (start : Val) : Fixes AX (createChecks (H := GMem pk) m e dc args an start) := by
  unfold createChecks; axw
@[semwalk] theorem nw_createFailChecks (e : EnvFrame) (dc : Decl) (args : List Val)
    (an : Bool) : Fixes AX (createFailChecks (H := GMem pk) e dc args an) := by
  unfold createFailChecks; axw
@[semwalk] theorem nw_checkStackFree (bs : Stack → List BlockId) (note : Bool) :
    Fixes AX (checkStackFree (H := GMem pk) bs note) := by
  unfold checkStackFree; axw
/-- **`pthread_create`, `pthread_join`, `pthread_exit`** keep the exit state. -/
@[semwalk] theorem nw_threadActNext (i n₀ n₁ : Nat) :
    Fixes AX (threadActNext (H := GMem pk) i n₀ n₁) := by
  unfold threadActNext; axw
@[semwalk] theorem nw_mainStatus (v : Val) : Fixes AX (mainStatus (H := GMem pk) v) := by
  unfold mainStatus; axw
/-- The release of a thread's own `errno` block keeps the activations' ids. -/
@[semwalk] theorem nw_errnoEnd : Fixes AX (errnoEnd (H := GMem pk)) := by
  unfold errnoEnd; axw
theorem nw_threadEnd (t : Tid) (r : Ret) : Fixes AX (threadEnd (H := GMem pk) t r) := by
  unfold threadEnd; axw
@[semwalk] theorem nw_issueG [Who] (mk : Nat → BReq β) : Fixes AX (issueG pk mk) :=
  nw_of (fixes_issueG _ mk) (ws_issueG mk)

end Walk

/-- The walk of `Fixes NW`. -/
macro "nww" : tactic => `(tactic| semwalk (disch := first | rfl | trivial | (intros; simp only [NW, StG.setActs, List.map_map, Function.comp_def, unexit_ids, keepRights_ids]; done)))

/-! ## The invariant through the steps (`NoRoot`) -/

section Inv
variable {pk : Pick} {w : Who} {α β : Type}

set_option hygiene false in
local notation "MX" => MG (GMem pk)

theorem noRoot_iff (s : StG (GMem pk)) :
    NoRoot s ↔ ((∀ i ∈ (NW s).1, i = 0) ∧ ∀ x ∈ (NW s).2, x = 0) := by
  simp only [NoRoot, NW, List.mem_map]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i ⟨a, ha, e⟩ => e ▸ h1 a ha, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun a ha => h1 _ ⟨a, ha, rfl⟩, h2⟩

theorem noRoot_of_nw {s s₁ : StG (GMem pk)} (e : NW s₁ = NW s) (h : NoRoot s) : NoRoot s₁ := by
  rw [noRoot_iff, e]; exact (noRoot_iff s).1 h

/-- A computation that keeps the projection keeps the invariant. -/
theorem ht_nr {x : MX α} (h : Fixes NW x) : HT NoRoot x (fun _ => NoRoot) :=
  fun _ _ _ _ _ hp hr => noRoot_of_nw (h.run hr) hp

theorem ht_bind_false {x : MX α} {f : α → MX β} {Q : β → StG (GMem pk) → Prop}
    (hx : HT NoRoot x fun _ _ => False) : HT NoRoot (x >>= f) Q :=
  HT.bind hx fun _ => HT.pre HT.of_false fun _ h => h

theorem ht_liftG_nr (f : GThread pk → Except Outcome (β × GThread pk))
    (hf : ∀ g v g', f g = .ok (v, g') → (∀ x ∈ g.wins, x = 0) → ∀ x ∈ g'.wins, x = 0) :
    HT NoRoot (liftG pk f) (fun _ => NoRoot) := by
  intro o s l a s₁ hp h
  unfold liftG at h
  rw [SemM.run_bind, get_run] at h
  simp only [T.ret_bind, T.prepend_nil] at h
  cases hfs : f s.mem.mem with
  | error e => rw [hfs] at h; cases h
  | ok p =>
    obtain ⟨v, g'⟩ := p
    rw [hfs] at h
    cases h
    unfold NoRoot at hp ⊢
    exact ⟨hp.1, hf _ _ _ hfs hp.2⟩

theorem ht_modify_nr {g : StG (GMem pk) → StG (GMem pk)} (h : ∀ s, NoRoot s → NoRoot (g s)) :
    HT NoRoot (modify g : MX PUnit) (fun _ => NoRoot) :=
  fun _ s _ _ _ hp hr => by cases hr; exact h s hp

theorem noRoot_push {s : StG (GMem pk)} {x : Act} (hx : x.id = 0) (h : NoRoot s) :
    NoRoot (s.setActs (x :: s.acts)) := by
  unfold NoRoot at h ⊢
  refine ⟨fun a ha => ?_, h.2⟩
  rcases List.mem_cons.mp ha with rfl | ha
  · exact hx
  · exact h.1 a ha

theorem noRoot_tail {s : StG (GMem pk)} (h : NoRoot s) : NoRoot (s.setActs s.acts.tail) := by
  unfold NoRoot at h ⊢
  exact ⟨fun a ha => h.1 a (List.mem_of_mem_tail ha), h.2⟩

theorem noRoot_popAct {s : StG (GMem pk)} (h : NoRoot s) :
    NoRoot ((s.setActive s.active.tail).setActs s.acts.tail) :=
  noRoot_tail (s := s.setActive s.active.tail) h

theorem noRoot_child (s : StG (GMem pk)) : NoRoot s.child := by
  show (∀ a ∈ ([] : List Act), a.id = 0) ∧ ∀ x ∈ ([] : List Nat), x = 0
  exact ⟨fun _ ha => (nomatch ha), fun _ hx => (nomatch hx)⟩

theorem ht_forIn {γ δ : Type} (xs : List γ) (b : δ) {f : γ → δ → MX (ForInStep δ)}
    (hf : ∀ x b, HT NoRoot (f x b) (fun _ => NoRoot)) : HT NoRoot (forIn xs b f) (fun _ => NoRoot) := by
  induction xs generalizing b with
  | nil => simp only [List.forIn_nil]; exact HT.pure' fun _ h => h
  | cons x xs ih =>
    simp only [List.forIn_cons]
    refine HT.bind (hf x b) fun r => ?_
    cases r with
    | done b' => exact HT.pure' fun _ h => h
    | yield b' => exact ih b'

/-! ### The requests that change the stack of windows -/

theorem ht_access_wins {r : CReq β} (hk : HT NoRoot (gAccess pk r) (fun _ => NoRoot)) :
    HT NoRoot (LHeap.access (H := GMem pk) w r) (fun _ s => ∀ x ∈ s.mem.mem.wins, x = 0) := by
  rw [access_gmem]
  unfold gOrdered gRoots
  refine HT.bind (HT.bind (ht_nr (nw_of (fixes_gGrp _) ws_gGrp)) fun _ => HT.bind hk fun _ =>
    HT.bind (ht_nr (nw_of (fixes_gGrp _) ws_gGrp)) fun _ =>
    HT.bind (ht_nr (nw_of (fixes_gRootMarks _ _) (ws_gRootMarks _))) fun _ =>
    HT.pure' fun _ h => h) fun _ => ?_
  refine HT.bind (fun o s l a s₁ hp hr => ?_) fun _ => HT.pure' fun _ h => h
  have e : s₁.mem.mem.wins = s.mem.mem.wins := (ws_of_keeps fun _ => Acc.ordered_keeps _).run hr
  rw [e]; exact hp.2

theorem ht_access_nr {r : CReq β} (hk : HT NoRoot (gAccess pk r) (fun _ => NoRoot)) :
    HT NoRoot (LHeap.access (H := GMem pk) w r) (fun _ => NoRoot) :=
  fun o s l a s₁ hp hr => by
    have e : s₁.acts = s.acts :=
      congrArg (fun ns : StG Unit => ns.acts) ((LHeapFrame.access w r).run hr)
    have h2 := ht_access_wins hk o s l a s₁ hp hr
    unfold NoRoot at hp ⊢
    exact ⟨e ▸ hp.1, h2⟩

theorem ht_gEnter (nf : Bool) : HT NoRoot (gEnter pk (.actMark nf) nf) (fun _ => NoRoot) := by
  unfold gEnter
  refine HT.bind (ht_nr (nw_of (fixes_kAccess _ _) (ws_liftG _ fun g v g' h => by
    simp only [gOwn] at h; cases h; rfl))) fun mark => ?_
  ht_zeta
  split
  · refine HT.bind (ht_liftG_nr _ fun g v g' h hw => by
      cases h; exact List.forall_mem_cons.2 ⟨rfl, hw⟩) fun a => ?_
    exact HT.bind (ht_nr (nw_of (fixes_issueG _ _) (ws_issueG _))) fun _ => HT.pure' fun _ h => h
  · exact HT.bind (ht_liftG_nr _ fun g v g' h hw => by
      cases h; exact List.forall_mem_cons.2 ⟨rfl, hw⟩) fun _ => HT.pure' fun _ h => h

theorem ht_access_actMark (nf : Bool) :
    HT NoRoot (LHeap.access (H := GMem pk) w (.actMark nf)) (fun _ => NoRoot) :=
  ht_access_nr (ht_gEnter nf)

/-- Steps through a `do` block that keeps the invariant: its parts keep the projection, or are one
of the leaves (`nr_leaf`). -/
syntax "nr_leaf" : tactic
macro_rules | `(tactic| nr_leaf) => `(tactic| (with_reducible refine HT.bind (ht_access_actMark _) fun _ => ?_))
macro_rules | `(tactic| nr_leaf) => `(tactic| (with_reducible refine HT.bind (ht_modify_nr fun _ h => noRoot_push rfl h) fun _ => ?_))
macro_rules | `(tactic| nr_leaf) => `(tactic| (with_reducible exact ht_modify_nr fun _ h => noRoot_tail h))
macro_rules | `(tactic| nr_leaf) => `(tactic| (with_reducible refine HT.bind (ht_modify_nr fun _ h => noRoot_tail h) fun _ => ?_))
macro_rules | `(tactic| nr_leaf) => `(tactic| (with_reducible exact ht_modify_nr fun _ h => noRoot_popAct h))
macro_rules | `(tactic| nr_leaf) => `(tactic| (with_reducible refine HT.bind (ht_forIn _ _ fun _ _ => ?_) fun _ => ?_))
macro_rules | `(tactic| nr_leaf) => `(tactic| (with_reducible exact ht_forIn _ _ fun _ _ => ?_))
macro_rules | `(tactic| nr_leaf) => `(tactic| (with_reducible refine HT.bind (ht_liftG_nr _ ?lg) fun _ => ?_; case lg => intro _ _ _ h hw; cases h; first | exact hw | exact fun x hx => hw x (List.mem_of_mem_tail hx)))

macro "nrw" : tactic => `(tactic| repeat' (first
  | with_reducible exact HT.throw'
  | with_reducible exact HT.pure' fun _ h => h
  | ht_zeta
  | nr_leaf
  | (with_reducible refine HT.bind (ht_nr ?nwh) fun _ => ?_; case nwh => (nww; done))
  | with_reducible refine HT.bind_inv ?_ fun _ => ?_
  | with_reducible refine HT.ite' (fun _ => ?_) (fun _ => ?_)
  | split
  | (with_reducible refine ht_nr ?_; nww; done)
  | dsimp (config := { zeta := false }) only))

theorem ht_gExit : HT NoRoot (gExit pk) (fun _ => NoRoot) := by
  unfold gExit; nrw

theorem ht_access_actExit : HT NoRoot (LHeap.access (H := GMem pk) w .actExit) (fun _ => NoRoot) :=
  ht_access_nr ht_gExit

theorem ht_gPush (cfg : SemCfg) (f : FnId) :
    HT NoRoot (gPush pk (.pushFrame cfg f)) (fun _ => NoRoot) := by
  unfold gPush
  refine HT.bind (ht_nr (nw_of (fixes_kAccess _ _) (ws_liftG _ fun g v g' h => by
    obtain ⟨a, h1, h2⟩ := CK.emap_ok h; cases h2; rfl))) fun _ => ?_
  refine HT.bind (ht_liftG_nr _ fun g v g' h hw => by cases h; exact hw) fun bs => ?_
  refine HT.bind (ht_nr (nw_of (fixes_gRd _) ws_gRd)) fun rd => ?_
  refine HT.bind (ht_forIn _ _ fun _ _ =>
    HT.bind (ht_nr (nw_of (fixes_issueG _ _) (ws_issueG _))) fun _ => HT.pure' fun _ h => h) fun _ => ?_
  ht_zeta
  dsimp only
  refine HT.bind (ht_liftG_nr _ fun g v g' h hw => by cases h; exact hw) fun _ => ?_
  refine HT.bind (ht_nr (nw_of (fixes_issueG _ _) (ws_issueG _))) fun _ => ?_
  refine HT.bind (Q := fun a s => NoRoot s ∧ a.id = 0) ?_ fun act => ?_
  · unfold gTopAct
    refine HT.get_bind fun s hs => HT.pure' fun s' h => ⟨h.1, ?_⟩
    cases hl : s.acts with
    | nil => rfl
    | cons a as => exact hs.1 a (by rw [hl]; exact List.mem_cons.2 (.inl rfl))
  · refine HT.ite' (fun h => ?_) (fun _ => HT.pure' fun _ h => h.1)
    exact fun _ _ _ _ _ hp _ => absurd hp.2 h

theorem ht_access_pushFrame (cfg : SemCfg) (f : FnId) :
    HT NoRoot (LHeap.access (H := GMem pk) w (.pushFrame cfg f)) (fun _ => NoRoot) :=
  ht_access_nr (ht_gPush cfg f)

macro_rules | `(tactic| nr_leaf) => `(tactic| (with_reducible refine HT.bind ht_access_actExit fun _ => ?_))
macro_rules | `(tactic| nr_leaf) => `(tactic| (with_reducible exact ht_access_actExit))
macro_rules | `(tactic| nr_leaf) => `(tactic| (with_reducible refine HT.bind (ht_access_pushFrame _ _) fun _ => ?_))

theorem ht_pushAct (a : FnAttrs) : HT NoRoot (pushAct (H := GMem pk) a) (fun _ => NoRoot) := by
  unfold pushAct
  ht_zeta
  have hj : HT NoRoot (do
      let mark ← LHeap.access (H := GMem pk) w (.actMark a.nofree)
      modify fun s : StG (GMem pk) => s.setActs (a.act mark :: s.acts)) (fun _ => NoRoot) :=
    HT.bind (ht_access_actMark _) fun _ => ht_modify_nr fun _ h => noRoot_push rfl h
  split
  · exact ht_bind_false (fun _ _ _ _ _ _ hr => by cases hr)
  · exact hj
theorem ht_popFrame : HT NoRoot (popFrame (H := GMem pk)) (fun _ => NoRoot) := by
  unfold popFrame
  exact HT.bind ht_access_actExit fun _ => HT.bind (ht_nr (nw_access (w := w) .popFrame trivial))
    fun _ => ht_modify_nr fun _ h => noRoot_popAct h
theorem ht_exitLimits (b : Bool) : HT NoRoot (exitLimits (H := GMem pk) b) (fun _ => NoRoot) := by
  unfold exitLimits
  split
  · exact HT.pure' fun _ h => h
  · exact HT.bind ht_access_actExit fun _ => ht_modify_nr fun _ h => noRoot_tail h
theorem ht_withLimits (e : EnvFrame) {x : MX α} (st : α → Bool)
    (hx : HT NoRoot x (fun _ => NoRoot)) :
    HT NoRoot (withLimits (H := GMem pk) e x st) (fun _ => NoRoot) := by
  unfold withLimits
  refine HT.bind (ht_access_actMark _) fun mark => ?_
  refine HT.bind (ht_modify_nr fun _ h => noRoot_push rfl h) fun _ => ?_
  refine HT.bind hx fun r => ?_
  exact HT.bind (ht_exitLimits _) fun _ => HT.pure' fun _ h => h

macro_rules | `(tactic| nr_leaf) => `(tactic| (with_reducible refine HT.bind (ht_pushAct _) fun _ => ?_))
macro_rules | `(tactic| nr_leaf) => `(tactic| (with_reducible refine HT.bind ht_popFrame fun _ => ?_))
macro_rules | `(tactic| nr_leaf) => `(tactic| (with_reducible exact ht_popFrame))
macro_rules | `(tactic| nr_leaf) => `(tactic| (with_reducible refine HT.bind (ht_withLimits _ _ (ht_nr ?wl)) fun _ => ?_; case wl => (nww; done)))
macro_rules | `(tactic| nr_leaf) => `(tactic| (with_reducible refine ht_withLimits _ _ (ht_nr ?_); nww; done))

theorem ht_tryCatch_none {γ : Type} {x : MX (Option γ)} {h : Outcome → MX (Option γ)}
    (hx : HT NoRoot x (fun r s => r = none → NoRoot s))
    (hh : ∀ e, HT (fun _ => True) (h e) (fun r _ => r ≠ none)) :
    HT NoRoot (tryCatch x h) (fun r s => r = none → NoRoot s) := by
  intro o s l r s₂ hp hr
  rw [SemM.run_tryCatch] at hr
  cases hxr : x.run o s with
  | div d => rw [hxr] at hr; cases hr
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hxr] at hr
    cases r₁ with
    | ok a =>
      simp only [T.ret_bind, T.prepend_ret] at hr
      cases hr
      exact hx o s l₁ _ _ hp hxr
    | error e =>
      simp only [T.ret_bind] at hr
      obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret hr
      intro hn
      exact absurd hn (hh e o s₁ l₂ r s₂ trivial h₂)

theorem ht_failedStore (e : EnvFrame) (dc : Decl) (p : Val) :
    HT NoRoot (failedStore (H := GMem pk) e dc p) (fun r s => r = none → NoRoot s) := by
  unfold failedStore
  refine HT.bind (ht_nr nw_chooseInt) fun x => ?_
  split
  · exact HT.pure' fun _ _ h => by cases h
  · refine ht_tryCatch_none ?_ fun _ => HT.pure' fun _ _ h => by cases h
    exact HT.bind (ht_withLimits _ _ (ht_nr (by nww; done))) fun _ => HT.pure' fun _ h _ => h


/-! ### A function's entry and exit -/

theorem exitParams_pure (fin u : Bool) (arg : Nat → Option Val) :
    ∀ (ps : List ParamAttrs) (i : Nat), (∀ a ∈ ps, a.rooted { noaliasExact := true } = false) →
      exitParams (H := GMem pk) fin u arg ps i = pure ()
  | [], _, _ => by rw [exitParams]
  | a :: ps, i, h => by
    have ha := h a (List.mem_cons.2 (.inl rfl))
    simp only [ParamAttrs.rooted, Bool.or_eq_false_iff] at ha
    rw [exitParams, exitParams_pure fin u arg ps (i + 1) (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    simp [ha]


/-- A fact of the precondition that holds of no state, taken out of the triple. -/
theorem HT.of_const {ε σ E α : Type} {c : Prop} {P : σ → Prop} {x : SemM ε σ E α}
    {Q : α → σ → Prop} (h : c → HT P x Q) : HT (fun s => c ∧ P s) x Q :=
  fun o s l a s₁ hp hr => h hp.1 o s l a s₁ hp.2 hr

/-- **A defined function's entry keeps no root**, at a call whose `memory(...)` and the definition's
do not tell `argmem` apart (`MemEffects.splitsArgmem`), from a state with `A`'s address table, at
whose `errno` object no argument points (`StG.errnoArg`): the checks keep the table and make no
pointer (`Ctl.errnoArg_of_rel`), so `bindRoots` roots nothing (`bindRoots_run_of_noErrnoArg`). -/
theorem ht_initFn {m : Module} {f : FnId} {fn : Func} (args : List Val) (site : FnAttrs)
    (hfn : m.funcs[f]? = some fn)
    (hex : ∀ a ∈ fn.paramAttrs, a.rooted { noaliasExact := true } = false)
    (hka : fn.attrs.mem.splitsArgmem = false) (hks : site.mem.splitsArgmem = false)
    {A : StG (GMem pk)} (hea : A.errnoArg args = false) :
    HT (fun s => NoRoot s ∧ s.addrs = A.addrs) (initFn (H := GMem pk) {} m f args site)
      (fun _ => NoRoot) := by
  simp only [initFn, Module.func?, hfn, pure_bind]
  split
  · refine HT.bind (Q := fun args' s => A.errnoArg args' = false ∧ (NoRoot s ∧ s.addrs = A.addrs))
      (HT.and' (fun o s l a s₁ _ hr => Ctl.errnoArg_of_rel (fun x hx => (List.of_mem_zip hx).1)
        (rets_mapM' (R := fun x a => ArgRel x.1 a) (fun x => by
          obtain ⟨v, a⟩ := x
          exact rets_checkAttrs _ _ _) _ o s l a s₁ hr) hea)
        (HT.and' (HT.pre (ht_nr (by nww; done)) fun _ h => h.1)
          fun o s l a s₁ hp hr => ((Ctl.fixes_entry_addrs m f _).1.run hr).trans hp.2))
      fun args' => HT.of_const fun he => ?_
    refine HT.bind (Q := fun _ s => NoRoot s ∧ s.addrs = A.addrs)
      (HT.and' (HT.pre (ht_nr (by nww; done)) fun _ h => h.1)
        fun o s l a s₁ hp hr => ((Ctl.fixes_entry_addrs m f []).2.run hr).trans hp.2) fun _ => ?_
    have hpa : Fixes (fun s : StG (GMem pk) => s.addrs)
        (pushAct (H := GMem pk) (fn.attrs.meet site)) := by
      unfold pushAct
      fixes_steps
      all_goals first
        | exact Ctl.fixes_addrs (fixes_unsupported _)
        | exact Ctl.fixes_addrs (LHeapFrame.access _ _)
    refine HT.bind (Q := fun _ s => NoRoot s ∧ s.addrs = A.addrs)
      (HT.and' (HT.pre (ht_pushAct _) fun _ h => h.1)
        fun o s l a s₁ hp hr => (hpa.run hr).trans hp.2) fun _ => ?_
    have hR : ∀ x ∈ args'.zip (fn.paramAttrs ++ List.replicate args'.length ({} : ParamAttrs)),
        needsRoot {} ((fn.attrs.meet site).mem.rootKinds false) x.1 x.2 = false := by
      rintro ⟨v, a⟩ hm
      have ha : a.rooted {} = false := by
        rcases List.mem_append.mp (List.of_mem_zip hm).2 with ha | ha
        · exact Ctl.rooted_default (hex a ha)
        · rw [List.eq_of_mem_replicate ha]
          rfl
      unfold needsRoot
      split <;> simp [ha, Ctl.splitsArgmem_meet hka hks, -MemEffects.rootKinds_false]
    refine HT.bind (Q := fun _ s => NoRoot s) (fun o s l a s₁ hp hr => ?_) fun _ =>
      HT.bind (ht_access_pushFrame _ _) fun _ => HT.pure' fun _ h => h
    have hE : s.errnoArg args' = false := by
      unfold StG.errnoArg at he ⊢
      rw [hp.2]
      exact he
    rw [bindRoots_run_of_noErrnoArg o hE hR] at hr
    cases hr
    exact hp.1
  · exact HT.pre (ht_bind_false (fun _ _ _ _ _ _ hr => by cases hr)) fun _ h => h.1

theorem rootsNoParam_fn {m : Module} (hrt : m.rootsNoParam = true) {f : FnId} {fn : Func}
    (hfn : m.funcs[f]? = some fn) :
    (∀ a ∈ fn.paramAttrs, a.rooted { noaliasExact := true } = false) ∧
      fn.attrs.mem.splitsArgmem = false := by
  have hm : fn ∈ m.funcs.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hfn)
  simp only [Module.rootsNoParam, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hrt
  refine ⟨fun a ha => by simpa using hrt.1 fn hm a ha, ?_⟩
  have h2 := hrt.2
  simp only [Module.splitsArgmem, List.any_eq_false] at h2
  have h3 := h2 fn hm
  simp only [Bool.or_eq_true, not_or] at h3
  exact Bool.eq_false_iff.mpr h3.1

/-- **A call's entry keeps no root**, at a site whose `memory(...)` does not tell `argmem` apart,
from a state with `A`'s address table, with no argument of a call into module code at its `errno`
object. -/
theorem ht_init {m : Module} {ct : CallTarget} (hfr : m.SumFrag = true)
    (hrt : m.rootsNoParam = true) (hks : ct.site.mem.splitsArgmem = false) {A : StG (GMem pk)}
    (hea : ∀ f, ct.code = .fn f → A.errnoArg ct.args = false) :
    HT (fun s => NoRoot s ∧ s.addrs = A.addrs) (init (H := GMem pk) {} m ct) (fun _ => NoRoot) := by
  unfold LLVM2Lean.IR.init
  split
  · rename_i f hc
    cases hfn : m.funcs[f]? with
    | none =>
      simp only [Module.func?, hfn]
      exact HT.pre (ht_bind_false (fun _ _ _ _ _ _ hr => by cases hr)) fun _ h => h.1
    | some fn =>
      obtain ⟨hex, hka⟩ := rootsNoParam_fn hrt hfn
      simp only [Module.func?, hfn, pure_bind, SumFrag.varargs hfr hfn, Bool.false_eq_true,
        ↓reduceIte]
      split
      · exact HT.pre (ht_bind_false (fun _ _ _ _ _ _ hr => by cases hr)) fun _ h => h.1
      · exact HT.bind (ht_initFn _ _ hfn hex hka hks (hea f hc)) fun _ => HT.pure' fun _ h => h
  · exact HT.pre (ht_nr (by semwalk (disch := first | rfl | trivial); done)) fun _ h => h.1
  · exact HT.pre (ht_nr (by semwalk (disch := first | rfl | trivial); done)) fun _ h => h.1

/-! ## The steps' compositions -/

local macro "nrs0" : tactic => `(tactic| repeat' (first
    | exact HT.pure' fun _ h => h
    | refine HT.bind ht_popFrame fun _ => ?_
    | (refine ht_nr ?fx; case fx => nww)
    | (refine HT.bind (ht_nr ?fx) fun _ => ?_; case fx => nww)
    | refine HT.get_bind_inv fun _ _ => ?_
    | split))

set_option maxHeartbeats 1000000 in
theorem ht_leave (fn : Func) (ρ : Env) (r : Ret)
    (hex : ∀ a ∈ fn.paramAttrs, a.rooted { noaliasExact := true } = false) :
    HT NoRoot (leave (H := GMem pk) fn ρ r) (fun _ => NoRoot) := by
  unfold leave
  refine HT.bind (ht_nr ?fx) fun _ => ?_
  case fx => nww
  cases r <;> simp only [exitParams_pure _ _ _ _ _ hex] <;> (try dsimp only) <;> nrs0

local macro "nrs" : tactic => `(tactic| repeat' (first
    | exact HT.pure' fun _ h => h
    | (refine ht_leave _ _ _ ?hl; case hl => assumption)
    | (refine HT.bind (ht_leave _ _ _ ?hl) fun _ => ?_; case hl => assumption)
    | refine HT.bind ht_popFrame fun _ => ?_
    | (refine ht_nr ?fx; case fx => nww)
    | (refine HT.bind (ht_nr ?fx) fun _ => ?_; case fx => nww)
    | refine HT.get_bind_inv fun _ _ => ?_
    | split))

set_option maxHeartbeats 2000000 in
theorem ht_fnStep {m : Module} (hrt : m.rootsNoParam = true) (fr : FnFrame) :
    HT NoRoot (fnStep (H := GMem pk) {} m fr) (fun _ => NoRoot) := by
  unfold fnStep
  cases hfn : m.funcs[fr.fn]? with
  | none =>
    simp only [Module.func?, hfn]
    exact ht_bind_false (fun _ _ _ _ _ _ hr => by cases hr)
  | some fn =>
    have hex := (rootsNoParam_fn hrt hfn).1
    simp only [Module.func?, hfn, pure_bind]
    try dsimp only
    nrs

theorem ht_resume (e : EnvFrame) (r : Ret) :
    HT NoRoot (EnvFrame.resume (H := GMem pk) e r) (fun _ => NoRoot) := by
  cases r <;> (unfold EnvFrame.resume; nrs)

theorem ht_exitStep (m : Module) (e : EnvFrame) (how : EnvExit) :
    HT NoRoot (exitStep (H := GMem pk) m e how) (fun _ => NoRoot) := by
  unfold exitStep; nrs

/-- **A machine step from a well-formed state of the fragment keeps no root**, from a state with
`A`'s address table: an entry (the call site's `argmem` not split, no argument of a call into module
code at `A`'s `errno` object), a function frame's step, exit processing, a return of a value. -/
theorem ht_mstep {m : Module} (hfr : m.SumFrag = true) (hrt : m.rootsNoParam = true)
    {ms : MState CallTarget CallFrame Ret} {A : StG (GMem pk)}
    (hks : ∀ ct st, ms = .call ct st → ct.site.mem.splitsArgmem = false ∧
      ∀ f, ct.code = .fn f → A.errnoArg ct.args = false)
    (henv : ∀ e st, ms = .exec (.env e) st → ∃ how, e.exit = some how)
    (hret : ∀ r st, ms = .ret r st → ∃ v, r = .ret v) :
    HT (fun s => NoRoot s ∧ s.addrs = A.addrs) (mstep (sem (H := GMem pk) {} m) ms)
      (fun _ => NoRoot) := by
  cases ms with
  | call ct st =>
    rw [mstep_call, map_eq_pure_bind]
    obtain ⟨hs, he⟩ := hks ct st rfl
    exact HT.bind (ht_init hfr hrt hs he) fun _ => HT.pure' fun _ h => h
  | exec cf st =>
    rw [mstep_exec, map_eq_pure_bind]
    cases cf with
    | fn fr =>
      exact HT.bind (HT.pre (ht_fnStep hrt fr) fun _ h => h.1) fun _ => HT.pure' fun _ h => h
    | env e =>
      obtain ⟨how, he⟩ := henv e st rfl
      refine HT.bind (HT.pre ?_ fun _ h => h.1) fun _ => HT.pure' fun _ h => h
      show HT _ (envStep (H := GMem pk) {} m e) _
      unfold envStep
      simp only [he]
      exact ht_exitStep m e how
  | ret r st =>
    obtain ⟨v, rfl⟩ := hret r st rfl
    cases st with
    | nil => rw [mstep_ret_nil]; exact HT.pure' fun _ h => h.1
    | cons fr st =>
      rw [mstep_ret_cons, map_eq_pure_bind]
      refine HT.bind (HT.pre ?_ fun _ h => h.1) fun _ => HT.pure' fun _ h => h
      cases fr with
      | fn f => exact ht_nr (nw_fnResume m f v)
      | env e => exact ht_resume e (.ret v)

end Inv

end NR

/-- **A thread `pthread_create` starts has no rooted activation or window** (`StG.child`). -/
theorem ctl_spawn_noRoot {pick : Pick} {m : Module} {i : Tid} {st₀ : StG (GMem pick)}
    {st : List CallFrame} {e : EnvFrame} {dc : Decl} (hsp : m.spawns = true)
    (hf : threadCallAt? m (.exec (.env e) st) = some (.create, dc, e, st)) :
    StepCtl pick m i (.mach (.exec (.env e) st)) st₀ fun nx _ => ∀ c₀ s₀ k kd,
      nx = .spawn c₀ s₀ k kd → NoRoot s₀ := by
  refine stepCtl_of hsp ?_
  letI : Who := Who.ofTid i
  unfold tstepT
  refine HT.bind HT.any fun _ => ?_
  dsimp only
  rw [hf]
  dsimp only
  exact ht_threadCall_create (S := fun _ _ _ => True) (C := fun _ _ => True) HT.any
    (fun _ => HT.any) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h) (fun _ => HT.any)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h)
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h; exact NR.noRoot_child _

end LLVM2Lean.IR.ThreadWalk
