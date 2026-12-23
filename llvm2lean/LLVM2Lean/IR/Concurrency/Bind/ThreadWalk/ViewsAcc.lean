import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.Views
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.ViewsCtl

/-!
# The signatures of the moves: memory accesses

The kinds covered are `load`, `store`, `atomicrmw`, `alloca`, and the stores of
`pthread_create`'s and `pthread_join`'s answers.

Each statement is a `MoveSig`/`MoveSigP` of `Bind/ThreadWalk/Views.lean`: proved from the thread
step's runs (`moveSigP_of_step`, `stepSigP_of_tstepT`, the bodies `nxSigP_mach`,
`nxSigP_threadCall`, `nxSigP_answer`, `nxSigP_init`), the walk's summaries (`OpsAt`, `SigAt`,
`SigP`) of the
definitions each step runs, one `@[semwalk]` lemma per definition.
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

namespace LLVM2Lean.IR.ThreadWalk

/-! ## Helpers (`ThreadWalk.Acc`) -/

namespace Acc

section Calc
variable {pick : Pick} {α β : Type}

/-- The counters and the address table kept. -/
abbrev KA (s s₁ : StG (GMem pick)) : Prop := Ctr s₁ = Ctr s ∧ s₁.addrs = s.addrs

instance : OpsAt.Pre (pick := pick) KA :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun h₁ h₂ => ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩, fun _ _ => ⟨rfl, rfl⟩⟩

/-- **`x` appends only `misc` views and keeps the counters and the address table.** -/
abbrev KeepsA (x : MG (GMem pick) α) (s : StG (GMem pick)) : Prop := OpsAt KA x s

theorem grp_of_KA {s s₁ : StG (GMem pick)} (h : KA s s₁) : s₁.mem.mem.grp = s.mem.mem.grp :=
  congrArg Prod.fst h.1

theorem quiet_of {x : MG (GMem pick) α} {s : StG (GMem pick)} (h : KeepsA x s) : QuietAt x s :=
  fun o l r s₁ hr => let ⟨ops, h1, h2, _⟩ := h o l r s₁ hr; ⟨ops, h1, h2, trivial⟩

/-- The counters after one more group. -/
abbrev Ctr1 (s : StG (GMem pick)) : Nat × Nat × List Nat × List Nat :=
  (s.mem.mem.grp + 1, s.mem.mem.nwin, s.mem.mem.fwins, s.mem.mem.wins)

theorem sigAt_bind {V₁ V₂ V : List LView} {Q₁ : α → StG (GMem pick) → Prop}
    {Q₂ : β → StG (GMem pick) → Prop} {x : MG (GMem pick) α} {f : α → MG (GMem pick) β}
    {s : StG (GMem pick)} (hx : SigAt V₁ Q₁ x s)
    (hf : ∀ v s₁, Q₁ v s₁ → SigAt V₂ Q₂ (f v) s₁) (hV : V₁ ++ V₂ = V) :
    SigAt V Q₂ (x >>= f) s := by
  subst hV
  intro o l r s₂ h
  rw [SemM.run_bind] at h
  cases hxr : x.run o s with
  | div d => rw [hxr] at h; cases h
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hxr] at h
    obtain ⟨ops₁, hl₁, hp₁, hok₁⟩ := hx o l₁ r₁ s₁ hxr
    cases r₁ with
    | error e =>
      simp only [T.ret_bind] at h
      cases h
      exact ⟨ops₁, hl₁, hp₁.trans (List.prefix_append _ _), fun _ h => by cases h⟩
    | ok v =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret h
      obtain ⟨he₁, hq₁⟩ := hok₁ v rfl
      obtain ⟨ops₂, hl₂, hp₂, hok₂⟩ := hf v s₁ hq₁ o l₂ r s₂ h₂
      refine ⟨ops₁ ++ ops₂, by rw [hl₂, hl₁, List.append_assoc], ?_, fun w hw => ?_⟩
      · rw [opsSig_append, he₁]; exact (List.prefix_append_right_inj _).2 hp₂
      · obtain ⟨h1, h2⟩ := hok₂ w hw
        exact ⟨by rw [opsSig_append, he₁, h1], h2⟩

theorem sigAt_of_ops {R : StG (GMem pick) → StG (GMem pick) → Prop} {x : MG (GMem pick) α}
    {s : StG (GMem pick)} (h : OpsAt R x s) : SigAt [] (fun _ s₁ => R s s₁) x s :=
  fun o l r s₁ hr =>
    let ⟨ops, h1, h2, h3⟩ := h o l r s₁ hr
    ⟨ops, h1, by rw [h2]; exact List.prefix_refl _, fun _ _ => ⟨h2, h3⟩⟩

theorem sigAt_mono {V : List LView} {Q Q' : α → StG (GMem pick) → Prop} {x : MG (GMem pick) α}
    {s : StG (GMem pick)} (h : SigAt V Q x s) (hQ : ∀ v s₁, Q v s₁ → Q' v s₁) :
    SigAt V Q' x s := fun o l r s₁ hr =>
  let ⟨ops, h1, h2, h3⟩ := h o l r s₁ hr
  ⟨ops, h1, h2, fun v hv => let ⟨a, b⟩ := h3 v hv; ⟨a, hQ v s₁ b⟩⟩

theorem sigAt_pure (v : α) (s : StG (GMem pick)) :
    SigAt [] (fun w s₁ => w = v ∧ s₁ = s) (pure v : MG (GMem pick) α) s := by
  intro o l r s₁ h
  cases h
  exact ⟨[], by rw [List.append_nil], List.prefix_refl _,
    fun w hw => by cases hw; exact ⟨rfl, rfl, rfl⟩⟩

theorem sigAt_pure' {Q : α → StG (GMem pick) → Prop} (v : α) (s : StG (GMem pick)) (h : Q v s) :
    SigAt [] Q (pure v : MG (GMem pick) α) s :=
  sigAt_mono (sigAt_pure v s) fun _ _ h' => by rw [h'.1, h'.2]; exact h

theorem sigAt_keep_bind {V : List LView} {Q : β → StG (GMem pick) → Prop} {x : MG (GMem pick) α}
    {f : α → MG (GMem pick) β} {s : StG (GMem pick)} (hx : KeepsA x s)
    (hf : ∀ v s₁, KA s s₁ → SigAt V Q (f v) s₁) : SigAt V Q (x >>= f) s :=
  sigAt_bind (sigAt_of_ops hx) hf (List.nil_append V)

theorem sigAt_bind_quiet {V : List LView} {Q : α → StG (GMem pick) → Prop}
    {x : MG (GMem pick) α} {f : α → MG (GMem pick) β} {s : StG (GMem pick)} (hx : SigAt V Q x s)
    (hf : ∀ v s₁, Q v s₁ → QuietAt (f v) s₁) : SigAt V (fun _ _ => True) (x >>= f) s :=
  sigAt_bind hx (fun v s₁ h => sigAt_of_ops (hf v s₁ h)) (List.append_nil V)

/-- **Issuing a request in the next group**: its operation's signature, the group count moved on. -/
theorem issueG_sigAt [Who] {mk : Nat → BReq β} {W : Nat → List LView}
    (hW : ∀ g c, opsSig [BOp.of (mk g) c] = W g) (s : StG (GMem pick)) :
    SigAt (W (grpOf (Concurrency.Tid.enc Who.tid) s.mem.mem.grp))
      (fun _ s₁ => Ctr s₁ = Ctr1 s) (issueG pick mk) s := by
  intro o l r s₁ h
  unfold issueG issue grpNext at h
  cases h
  exact ⟨[_], rfl, by rw [hW]; exact List.prefix_refl _, fun _ _ => ⟨hW _ _, rfl⟩⟩

end Calc

/-! ### Views of operations -/

theorem opsSig_range {n : Nat} {f : Nat → BAcc} {g : Nat → LView}
    (h : ∀ j < n, accView (f j) = g j) (hg : ∀ j < n, (g j).isMisc = false) :
    (((List.range n).map f).map accView).filter (fun v => !v.isMisc) = (List.range n).map g := by
  rw [List.map_map, List.map_congr_left (f := accView ∘ f) (g := g)
    (fun j hj => h j (List.mem_range.1 hj))]
  refine List.filter_eq_self.2 fun v hv => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hv
  simp [hg j (List.mem_range.1 hj)]

theorem opsSig_range_nil {n : Nat} {f : Nat → BAcc}
    (h : ∀ j < n, (accView (f j)).isMisc = true) :
    (((List.range n).map f).map accView).filter (fun v => !v.isMisc) = [] := by
  refine List.filter_eq_nil_iff.2 fun v hv => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
  simp [h j (List.mem_range.1 hj)]

theorem opsSig_write (md : AccMode) (g : Nat) (x : AccLoc) (bs : List Byte) (k : List Nat)
    (hx : x.off + x.size ≤ recBase) :
    opsSig [BOp.write md g x bs k] =
      (List.range x.size).map fun j => .content (x.blk, x.off + j) true false md g := by
  simp only [opsSig, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine opsSig_range (fun j hj => ?_) (fun _ _ => rfl)
  have : x.off + j < recBase := by omega
  simp [accView, LView.of, BAcc.lab, Access.lab, Lab.mapMd, AccLoc.byte, this]

theorem opsSig_read (md : AccMode) (g : Nat) (x : AccLoc) (c : List BCh)
    (hx : x.off + x.size ≤ recBase) :
    opsSig [BOp.read md g x c] =
      (List.range x.size).map fun j => .content (x.blk, x.off + j) false false md g := by
  simp only [opsSig, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine opsSig_range (fun j hj => ?_) (fun _ _ => rfl)
  have : x.off + j < recBase := by omega
  simp [accView, LView.of, BAcc.lab, Access.lab, Lab.mapMd, AccLoc.byte, this]

theorem opsSig_read_rec (md : AccMode) (g : Nat) (x : AccLoc) (c : List BCh)
    (hx : recBase ≤ x.off) : opsSig [BOp.read md g x c] = [] := by
  simp only [opsSig, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine opsSig_range_nil (fun j _ => ?_)
  have : ¬ x.off + j < recBase := by omega
  simp [accView, LView.of, BAcc.lab, Access.lab, Lab.mapMd, AccLoc.byte, this, LView.isMisc]


/-! ### Computations that keep the counters (`KeepsAt`) -/

section Keep
variable {pk : Pick} {s : StG (GMem pk)} {w : Who}

/-- `semwalk` for `KeepsAt`: the side goals of `set`/`modify` by `rfl`. -/
macro "kwalk" : tactic => `(tactic| semwalk (disch := first | rfl | trivial | exact ⟨rfl, rfl⟩ | exact ⟨rfl, rfl⟩))

@[semwalk] theorem getAddrs_keeps : KeepsA (getAddrs (H := GMem pk)) s := by unfold getAddrs; kwalk
@[semwalk] theorem getMem_keeps : KeepsA (getMem (H := GMem pk)) s := by unfold getMem; kwalk
@[semwalk] theorem setMem_keeps (m : Mem) : KeepsA (setMem (H := GMem pk) m) s := by
  unfold setMem; kwalk
@[semwalk] theorem syncCheck_keeps (a : Atomic) : KeepsA (syncCheck (H := GMem pk) a) s := by
  unfold syncCheck; kwalk
@[semwalk] theorem stackWrite_keeps (f : Stack → Except Outcome Stack) :
    KeepsA (stackWrite (H := GMem pk) f) s := by unfold stackWrite; kwalk
@[semwalk] theorem chooseInt_keeps : KeepsA (FVM.chooseInt : MG (GMem pk) Nat) s :=
  OpsAt.choose _
@[semwalk] theorem chooseEnv_keeps : KeepsA (FVM.chooseEnv : MG (GMem pk) Nat) s :=
  OpsAt.choose _

/-- **The heap's own code on the thread part keeps the counters** when the function keeps them. -/
theorem liftG_keeps {β : Type} (f : GThread pk → Except Outcome (β × GThread pk))
    (hf : ∀ v g', f s.mem.mem = .ok (v, g') →
      (g'.grp, g'.nwin, g'.fwins, g'.wins) = (s.mem.mem.grp, s.mem.mem.nwin, s.mem.mem.fwins,
        s.mem.mem.wins)) :
    KeepsA (liftG pk f) s := by
  intro o l r s₁ h
  unfold liftG at h
  rw [SemM.run_bind, get_run] at h
  simp only [T.ret_bind, T.prepend_nil] at h
  cases hfs : f s.mem.mem with
  | error e => rw [hfs] at h; cases h; exact ⟨[], (List.append_nil _).symm, rfl, rfl, rfl⟩
  | ok p => rw [hfs] at h; cases h; exact ⟨[], (List.append_nil _).symm, rfl, hf p.1 p.2 hfs, rfl⟩

@[semwalk] theorem kAccess_fixedOf_keeps (b : BlockId) : KeepsA (kAccess pk (.fixedOf b)) s := by
  unfold kAccess; exact liftG_keeps _ fun v g' h => by cases h; rfl
@[semwalk] theorem kAccess_expose_keeps (b : BlockId) : KeepsA (kAccess pk (.expose b)) s := by
  unfold kAccess; exact liftG_keeps _ fun v g' h => by cases h; rfl

theorem gGrp_run (o : Orc) (s₀ : StG (GMem pk)) :
    (gGrp pk).run o s₀ = .ret [] (.ok s₀.mem.mem.grp, s₀) := rfl

/-- **A request with no root mark** (`gRoots`): its own summary. -/
theorem gRoots_keeps {β : Type} {r : CReq β} {k : MG (GMem pk) β}
    (hr : ∀ g₀ g₁, r.rootMarks g₀ g₁ = []) (hk : KeepsA k s) :
    KeepsA (@gRoots pk w β r k) s := by
  intro o l res s₂ h
  unfold gRoots at h
  rw [SemM.run_bind, gGrp_run] at h
  simp only [T.ret_bind, T.prepend_nil] at h
  rw [SemM.run_bind] at h
  cases hk' : k.run o s with
  | div d => rw [hk'] at h; cases h
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hk'] at h
    obtain ⟨ops, hl, hs, hc⟩ := hk o l₁ r₁ s₁ hk'
    cases r₁ with
    | error e => simp only [T.ret_bind] at h; cases h; exact ⟨ops, hl, hs, hc⟩
    | ok v =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret h
      rw [SemM.run_bind, gGrp_run] at h₂
      simp only [T.ret_bind, T.prepend_nil, hr] at h₂
      cases h₂
      exact ⟨ops, hl, hs, hc⟩

theorem ordered_eq {β : Type} (r : CReq β) :
    (LogHeap.ordered (S := GThread pk) (L := BOp) r : MG (GMem pk) Unit) =
      ((get : MG (GMem pk) (StG (GMem pk))) >>= fun s' =>
        if (r.unordered && (s'.mem : LogHeap (GThread pk) BOp).spawns) = true then
          unsupported CReq.unorderedMsg else pure ()) := rfl

/-- **The refusal of `unordered`** (`LogHeap.ordered`) changes nothing. -/
@[semwalk] theorem ordered_keeps {β : Type} (r : CReq β) :
    KeepsA (LogHeap.ordered (S := GThread pk) (L := BOp) r : MG (GMem pk) Unit) s := by
  rw [ordered_eq]; kwalk

/-- The heap's own code for a record request that leaves the thread part (`fixedOf`). -/
@[semwalk] theorem access_fixedOf_keeps (w : Who) (b : BlockId) :
    KeepsA (LHeap.access (H := GMem pk) w (.fixedOf b)) s := by
  have hg : @gAccess pk w _ (.fixedOf b) = @kAccess pk w _ (.fixedOf b) := rfl
  rw [access_gmem, hg]
  unfold gOrdered
  exact OpsAt.bind (gRoots_keeps (fun _ _ => rfl) (kAccess_fixedOf_keeps b))
    fun _ _ _ _ _ => OpsAt.bind (ordered_keeps _) fun _ _ _ _ _ => OpsAt.pure _

/-- The heap's own code for `expose`. -/
@[semwalk] theorem access_expose_keeps (w : Who) (b : BlockId) :
    KeepsA (LHeap.access (H := GMem pk) w (.expose b)) s := by
  have hg : @gAccess pk w _ (.expose b) = @kAccess pk w _ (.expose b) := rfl
  rw [access_gmem, hg]
  unfold gOrdered
  exact OpsAt.bind (gRoots_keeps (fun _ _ => rfl) (kAccess_expose_keeps b))
    fun _ _ _ _ _ => OpsAt.bind (ordered_keeps _) fun _ _ _ _ _ => OpsAt.pure _

@[semwalk] theorem addrOf_keeps (what : String) (x : Option Ptr) :
    KeepsA (addrOf (H := GMem pk) what x) s := by unfold addrOf; kwalk
@[semwalk] theorem Val.asInt_keeps (w v) : KeepsA (Val.asInt (m := MG (GMem pk)) w v) s := by
  unfold Val.asInt; kwalk
@[semwalk] theorem Val.asIntLanes_keeps (w v) :
    KeepsA (Val.asIntLanes (m := MG (GMem pk)) w v) s := by unfold Val.asIntLanes; kwalk
@[semwalk] theorem Val.asPtr_keeps (v) : KeepsA (Val.asPtr (m := MG (GMem pk)) v) s := by
  unfold Val.asPtr; kwalk
@[semwalk] theorem Val.asVec_keeps (v) : KeepsA (Val.asVec (m := MG (GMem pk)) v) s := by
  unfold Val.asVec; kwalk
@[semwalk] theorem Val.asBytes_keeps (x) : KeepsA (Val.asBytes (m := MG (GMem pk)) x) s := by
  unfold Val.asBytes; kwalk
@[semwalk] theorem Val.asAgg_keeps (x) : KeepsA (Val.asAgg (m := MG (GMem pk)) x) s := by
  unfold Val.asAgg; kwalk
@[semwalk] theorem Val.cast_keeps (op fl w v a) :
    KeepsA (Val.cast (m := MG (GMem pk)) op fl w v a) s := by unfold Val.cast; kwalk
@[semwalk] theorem IBinOp.run_keeps (op fl w) (x y : PVal w) :
    KeepsA (IBinOp.run (m := MG (GMem pk)) op fl x y) s := by unfold IBinOp.run; kwalk
@[semwalk] theorem IBinOp.runLanes_keeps (op fl w) (xs ys : List (PVal w)) :
    KeepsA (IBinOp.runLanes (m := MG (GMem pk)) op fl xs ys) s := by
  unfold IBinOp.runLanes; kwalk
@[semwalk] theorem PVal.getDefined_keeps (why w) (x : PVal w) :
    KeepsA (PVal.getDefined (m := MG (GMem pk)) why x) s := by unfold PVal.getDefined; kwalk
@[semwalk] theorem Val.binOp_keeps (op fl w a b) :
    KeepsA (Val.binOp (m := MG (GMem pk)) op fl w a b) s := by unfold Val.binOp; kwalk
@[semwalk] theorem gepWalk_keeps (a0 a1) : KeepsA (gepWalk (H := GMem pk) a0 a1) s := by
  induction a1 generalizing a0 s with
  | nil => unfold gepWalk; kwalk
  | cons i is ih => cases a0 <;> (unfold gepWalk; semwalk (disch := first | rfl | trivial | exact ⟨rfl, rfl⟩ | exact ih _))
@[semwalk] theorem gepTerms_keeps (srcTy x) : KeepsA (gepTerms (H := GMem pk) srcTy x) s := by
  unfold gepTerms; kwalk
@[semwalk] theorem blockSize?_keeps (b) : KeepsA (blockSize? (H := GMem pk) b) s := by
  unfold blockSize?; kwalk
@[semwalk] theorem blockAddr?_keeps (b) : KeepsA (blockAddr? (H := GMem pk) b) s := by
  unfold blockAddr?; kwalk
@[semwalk] theorem gep_keeps (fl srcTy base idxs as) :
    KeepsA (gep (H := GMem pk) fl srcTy base idxs as) s := by unfold gep; kwalk
@[semwalk] theorem Val.bitLanes_keeps (w x) : KeepsA (Val.bitLanes (H := GMem pk) w x) s := by
  unfold Val.bitLanes; kwalk
@[semwalk] theorem Byte.resolveR_keeps (b) : KeepsA (Byte.resolveR (H := GMem pk) b) s := by
  unfold Byte.resolveR; kwalk
@[semwalk] theorem Bytes.resolveR_keeps (bs) : KeepsA (Bytes.resolveR (H := GMem pk) bs) s := by
  unfold Bytes.resolveR; kwalk
@[semwalk] theorem Bytes.castR_keeps (t bs) : KeepsA (Bytes.castR (H := GMem pk) t bs) s := by
  unfold Bytes.castR; kwalk
@[semwalk] theorem bitcastLanesVal_keeps (src dst v) :
    KeepsA (bitcastLanesVal (H := GMem pk) src dst v) s := by unfold bitcastLanesVal; kwalk
@[semwalk] theorem bitcastVal_keeps (src dst v) :
    KeepsA (bitcastVal (H := GMem pk) src dst v) s := by unfold bitcastVal; kwalk
@[semwalk] theorem exposeR_keeps (q) : KeepsA (exposeR (H := GMem pk) q) s := by
  unfold exposeR; kwalk
@[semwalk] theorem PPtr.fixedR_keeps (p) : KeepsA (PPtr.fixedR (H := GMem pk) p) s := by
  unfold PPtr.fixedR; kwalk
@[semwalk] theorem PPtr.castR_keeps (d p) : KeepsA (PPtr.castR (H := GMem pk) d p) s := by
  unfold PPtr.castR; kwalk
@[semwalk] theorem PPtr.addrR_keeps (p) : KeepsA (PPtr.addrR (H := GMem pk) p) s := by
  unfold PPtr.addrR; kwalk
@[semwalk] theorem PPtr.toIntR_keeps (b p) : KeepsA (PPtr.toIntR (H := GMem pk) b p) s := by
  unfold PPtr.toIntR; kwalk
@[semwalk] theorem PPtr.stampR_keeps (p) : KeepsA (PPtr.stampR (H := GMem pk) p) s := by
  unfold PPtr.stampR; kwalk
@[semwalk] theorem castVal_keeps (op fl src dst v) :
    KeepsA (castVal (H := GMem pk) op fl src dst v) s := by unfold castVal; kwalk
@[semwalk] theorem Val.asIdx_keeps (x) : KeepsA (Val.asIdx (H := GMem pk) x) s := by
  unfold Val.asIdx; kwalk
@[semwalk] theorem provRes_keeps (ρ sl v) : KeepsA (provRes (H := GMem pk) ρ sl v) s := by
  unfold provRes; kwalk


mutual
theorem Const.eval_keeps : (c : Const) → ∀ s, KeepsA (Const.eval (H := GMem pk) c) s
  | .vec _ cs => by
    have h1 := Const.evalList_keeps cs; intro s; unfold Const.eval
    semwalk (disch := first | rfl | trivial | exact ⟨rfl, rfl⟩ | exact h1 _)
  | .arr _ cs => by
    have h1 := Const.evalList_keeps cs; intro s; unfold Const.eval
    semwalk (disch := first | rfl | trivial | exact ⟨rfl, rfl⟩ | exact h1 _)
  | .struct _ cs => by
    have h1 := Const.evalList_keeps cs; intro s; unfold Const.eval
    semwalk (disch := first | rfl | trivial | exact ⟨rfl, rfl⟩ | exact h1 _)
  | .bin _ _ _ a b => by
    have h1 := Const.eval_keeps a; have h2 := Const.eval_keeps b; intro s; unfold Const.eval
    semwalk (disch := first | rfl | trivial | exact ⟨rfl, rfl⟩ | exact h1 _ | exact h2 _)
  | .cast _ _ _ _ c => by
    have h1 := Const.eval_keeps c; intro s; unfold Const.eval
    semwalk (disch := first | rfl | trivial | exact ⟨rfl, rfl⟩ | exact h1 _)
  | .gep _ _ b cs => by
    have h1 := Const.eval_keeps b; have h2 := Const.evalList_keeps cs; intro s; unfold Const.eval
    semwalk (disch := first | rfl | trivial | exact ⟨rfl, rfl⟩ | exact h1 _ | exact h2 _)
  | .int .. | .poison _ | .undef _ | .null _ | .zero _ | .global .. | .func _ | .extern _
  | .blockaddr .. => by intro s; unfold Const.eval; kwalk
theorem Const.evalList_keeps : (cs : List Const) → ∀ s, KeepsA (Const.evalList (H := GMem pk) cs) s
  | [] => by intro s; unfold Const.evalList; kwalk
  | c :: cs => by
    have h1 := Const.eval_keeps c; have h2 := Const.evalList_keeps cs; intro s
    unfold Const.evalList
    semwalk (disch := first | rfl | trivial | exact ⟨rfl, rfl⟩ | exact h1 _ | exact h2 _)
end

attribute [semwalk] Const.eval_keeps Const.evalList_keeps

@[semwalk] theorem Opd.eval_keeps (ρ x) : KeepsA (Opd.eval (H := GMem pk) ρ x) s := by
  unfold Opd.eval; kwalk
@[semwalk] theorem PPtr.resolveR_keeps (p n al c) :
    KeepsA (PPtr.resolveR (H := GMem pk) p n al c) s := by unfold PPtr.resolveR; kwalk

@[semwalk] theorem checkForeign_keeps (s' : StG (GMem pk)) (b : BlockId) (x : Nat)
    (c : List (List Root)) (n : Nat) (w d : Bool) :
    KeepsA (checkForeign (H := GMem pk) s' b x c n w d) s := by
  have hf : HeapReg.foreignAccess (H := GMem pk) s'.mem b x c n w = .ok none := rfl
  unfold checkForeign; rw [hf]; dsimp only []; kwalk

@[semwalk] theorem checkEffect_keeps (p : PPtr) (n : Nat) (w d : Bool) :
    KeepsA (checkEffect (H := GMem pk) p n w d) s := by
  unfold checkEffect; kwalk
@[semwalk] theorem checkRead_keeps (p : PPtr) (n : Nat) : KeepsA (checkRead (H := GMem pk) p n) s := by
  unfold checkRead; kwalk
@[semwalk] theorem checkWrite_keeps (p : PPtr) (n : Nat) :
    KeepsA (checkWrite (H := GMem pk) p n) s := by unfold checkWrite; kwalk
@[semwalk] theorem checkAtomicWrite_keeps (p : PPtr) (n : Nat) :
    KeepsA (checkAtomicWrite (H := GMem pk) p n) s := by unfold checkAtomicWrite; kwalk
@[semwalk] theorem checkAtomicRmw_keeps (p : PPtr) (n : Nat) :
    KeepsA (checkAtomicRmw (H := GMem pk) p n) s := by unfold checkAtomicRmw; kwalk
@[semwalk] theorem poisonInits_keeps (z : Option InitPz) :
    KeepsA (poisonInits (H := GMem pk) z) s := by unfold poisonInits; kwalk

@[semwalk] theorem gRd_keeps : KeepsA (gRd pk) s := by unfold gRd; kwalk
@[semwalk] theorem checkRmw_keeps (p : PPtr) (n : Nat) :
    KeepsA (checkRmw (H := GMem pk) p n) s := by unfold checkRmw; kwalk
@[semwalk] theorem checkInstEffect_keeps (ρ : Env) (i : Inst) :
    KeepsA (checkInstEffect (H := GMem pk) ρ i) s := by
  cases i <;> (unfold checkInstEffect; kwalk)

@[semwalk] theorem checkCasWrite_keeps (ρ : Env) (i : Inst) (v : Val) :
    KeepsA (checkCasWrite (H := GMem pk) ρ i v) s := by
  cases i <;> (unfold checkCasWrite; kwalk)
@[semwalk] theorem nosyncLate_keeps (m : Module) (i : Inst) :
    KeepsA (nosyncLate (H := GMem pk) m i) s := by
  unfold nosyncLate; kwalk

@[semwalk] theorem ValMd.applyLeaf_keeps (md x) :
    KeepsA (ValMd.applyLeaf (H := GMem pk) md x) s := by unfold ValMd.applyLeaf; kwalk
@[semwalk] theorem ValMd.apply_keeps (md v) :
    KeepsA (ValMd.apply (H := GMem pk) md v) s := by unfold ValMd.apply; kwalk
@[semwalk] theorem kAccess_load_keeps (sp t p al ur ao bar) :
    KeepsA (@kAccess pk w _ (.load sp t p al ur ao bar)) s := by
  unfold kAccess; refine liftG_keeps _ fun u g' h => ?_
  simp only [gOwn, Except.map] at h
  split at h <;> cases h <;> rfl
theorem recCheck_load_keeps (sp t p al ur ao bar) :
    KeepsA (@recCheck pk w _ (.load sp t p al ur ao bar)) s := by
  unfold recCheck; refine liftG_keeps _ fun u g' h => ?_
  simp only [Except.map] at h
  split at h <;> cases h <;> rfl

end Keep


/-! ### The accesses -/

section Acc
variable {pk : Pick} {α β : Type} {w : Who}

theorem sigAt_of_run_bind {V : List LView} {Q : β → StG (GMem pk) → Prop} {x : MG (GMem pk) α}
    {f : α → MG (GMem pk) β} {s : StG (GMem pk)} {a : α}
    (hx : ∀ o, x.run o s = .ret [] (.ok a, s)) (hf : SigAt V Q (f a) s) :
    SigAt V Q (x >>= f) s := by
  intro o l r s₁ h
  rw [SemM.run_bind, hx o] at h
  simp only [T.ret_bind, T.prepend_nil] at h
  exact hf o l r s₁ h

/-- **A request with no root mark** (`gRoots`), as a signature. -/
theorem gRoots_sigAt {V : List LView} {Q : β → StG (GMem pk) → Prop} {r : CReq β}
    {k : MG (GMem pk) β} {s : StG (GMem pk)}
    (hr : ∀ g₀ g₁, r.rootMarks g₀ g₁ = []) (hk : SigAt V Q k s) :
    SigAt V Q (@gRoots pk w β r k) s := by
  intro o l res s₂ h
  unfold gRoots at h
  rw [SemM.run_bind, gGrp_run] at h
  simp only [T.ret_bind, T.prepend_nil] at h
  rw [SemM.run_bind] at h
  cases hk' : k.run o s with
  | div d => rw [hk'] at h; cases h
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hk'] at h
    obtain ⟨ops, hl, hs, hc⟩ := hk o l₁ r₁ s₁ hk'
    cases r₁ with
    | error e => simp only [T.ret_bind] at h; cases h; exact ⟨ops, hl, hs, hc⟩
    | ok v =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret h
      rw [SemM.run_bind, gGrp_run] at h₂
      simp only [T.ret_bind, T.prepend_nil, hr] at h₂
      cases h₂
      exact ⟨ops, hl, hs, hc⟩

/-- **The liveness read of an access** (`gLiveCheck`, an access of bytes or a checked one): one
read of the block's liveness bytes, `misc`, in the next group. -/
theorem gLiveCheck_sig (x : AccLoc) (wr z : Bool) (hz : x.size = 0 → z = true)
    (s : StG (GMem pk)) :
    SigAt [] (fun _ s₁ => Ctr s₁ = Ctr1 s) (@gLiveCheck pk w x wr z) s := by
  unfold gLiveCheck
  split
  · rename_i h; cases (hz h.1).symm.trans h.2
  refine sigAt_bind (issueG_sigAt (mk := fun g => BReq.read .na g (liveLocs x.blk)) (W := fun _ => [])
    (fun g c => opsSig_read_rec AccMode.na g (liveLocs x.blk) c (Nat.le_refl _)) s)
    (fun bs s₁ h₁ => sigAt_mono (sigAt_of_ops (R := KA) ?_)
      fun _ s₂ h₂ => h₂.1.trans h₁) rfl
  kwalk

theorem kAccess_store_keeps (sp : AccSpace) (t : Ty) (p : PPtr) (v : Val) (al : Nat)
    (ao : Option Atomic) (s : StG (GMem pk)) :
    KeepsA (@kAccess pk w _ (.store sp t p v al ao)) s := by
  unfold kAccess; refine liftG_keeps _ fun u g' h => ?_
  simp only [gOwn, Except.map] at h
  split at h <;> cases h <;> rfl

theorem quiet_of_sigAt_nil {Q : α → StG (GMem pk) → Prop} {x : MG (GMem pk) α}
    {s : StG (GMem pk)} (h : SigAt [] Q x s) : QuietAt x s := fun o l r s₁ hr =>
  let ⟨ops, h1, h2, _⟩ := h o l r s₁ hr
  ⟨ops, h1, List.prefix_nil.1 h2, trivial⟩

/-! ### Root marks: `misc` -/

theorem opsSig_rootMark (g a i : Nat) (k : Keep) (gr : Nat) (c : Unit) :
    opsSig [BOp.of (BReq.fence .na g (rootLoc a i k gr)) c] = [] := by
  have e1 : fnWinEntryOfLoc .na (rootLoc a i k gr) = none := by
    unfold fnWinEntryOfLoc rootLoc; split
    · rename_i h; obtain ⟨-, -, -, h⟩ := h; simp only at h; omega
    · rfl
  have e2 : fnWinExitOfLoc .na (rootLoc a i k gr) = none := by
    unfold fnWinExitOfLoc rootLoc; split
    · rename_i h; obtain ⟨-, -, h⟩ := h; simp only at h; omega
    · rfl
  have e3 : parOfLoc .na (rootLoc a i k gr) = none := by
    unfold parOfLoc rootLoc; split
    · rename_i h; obtain ⟨-, -, -, h⟩ := h; simp only at h; omega
    · rfl
  have e4 : winEntryOfLoc .na (rootLoc a i k gr) = none := by
    unfold winEntryOfLoc rootLoc; split
    · rename_i h; obtain ⟨-, -, h⟩ := h; simp only at h; omega
    · rfl
  have e5 : winExitOfLoc .na (rootLoc a i k gr) = none := by
    unfold winExitOfLoc rootLoc; split
    · rename_i h; obtain ⟨-, -, h⟩ := h; simp only at h; omega
    · rfl
  show ([accView (.fence (BReq.bm .na g (rootLoc a i k gr) 0, none, none))]).filter _ = []
  simp [accView, LView.of, BAcc.lab, Access.lab, Lab.mapMd, e1, e2, e3, e4, e5, LView.isMisc]

@[semwalk] theorem issueG_rootMark_quiet (a i : Nat) (k : Keep) (n : Nat) (s : StG (GMem pk)) :
    QuietAt (@issueG pk w _ (fun g => BReq.fence .na g (rootLoc a i k n))) s :=
  quiet_of_sigAt_nil (issueG_sigAt (mk := fun g => BReq.fence .na g (rootLoc a i k n))
    (W := fun _ => []) (fun g c => opsSig_rootMark g a i k n c) s)

theorem gRootMarks_quiet (ms : List (Nat × Nat × Nat × Keep)) (s : StG (GMem pk)) :
    QuietAt (@gRootMarks pk w ms) s := by
  unfold gRootMarks
  semwalk (disch := first | rfl | trivial)

/-- **A request, then its root marks** (`gRoots`): the request's signature, the marks `misc`. -/
theorem gRoots_sigAt' {V : List LView} {Q : β → StG (GMem pk) → Prop} {r : CReq β}
    {k : MG (GMem pk) β} {s : StG (GMem pk)} (hk : SigAt V Q k s) :
    SigAt V (fun _ _ => True) (@gRoots pk w β r k) s := by
  unfold gRoots
  refine sigAt_of_run_bind (fun o => gGrp_run o s) ?_
  refine sigAt_bind hk (fun v s₁ _ => ?_) (List.append_nil V)
  refine sigAt_of_run_bind (fun o => gGrp_run o s₁) ?_
  exact sigAt_of_ops (OpsAt.bind (gRootMarks_quiet _ s₁) fun _ _ _ _ _ => OpsAt.pure _)

/-- **The guessing heap's store** (`LHeap.access`) through `q`, rootless: the liveness read, then
the write of `q`'s bytes at the store's mode, in the group after the liveness read's. -/
theorem access_store_sig (sp : AccSpace) (t : Ty) (q : Ptr) (v : Val) (al : Nat)
    (ao : Option Atomic) (hn : t.storeSize ≤ 2 ^ 64)
    (s : StG (GMem pk)) :
    SigAt (accViews q t.storeSize true false (AccMode.ofAtomic ao)
        (grpOf (Concurrency.Tid.enc w.tid) (s.mem.mem.grp + 1))) (fun _ _ => True)
      (LHeap.access (H := GMem pk) w (.store sp t (.val q) v al ao)) s := by
  have hg : @gAccess pk w _ (.store sp t (.val q) v al ao) =
      @gWriteChk pk w _ (.store sp t (.val q) v al ao) (.of q t) := rfl
  rw [access_gmem, hg]
  unfold gOrdered
  refine sigAt_bind_quiet (gRoots_sigAt' (Q := fun _ _ => True) ?_)
    fun _ s₁ _ => quiet_of (OpsAt.bind (ordered_keeps _) fun _ _ _ _ _ => OpsAt.pure _)
  unfold gWriteChk
  refine sigAt_keep_bind (getMem_keeps) fun m₀ s₁ h₁ => ?_
  refine sigAt_keep_bind (kAccess_store_keeps _ _ _ _ _ _ _) fun u s₂ h₂ => ?_
  refine sigAt_keep_bind (getMem_keeps) fun m₁ s₃ h₃ => ?_
  refine sigAt_bind (gLiveCheck_sig _ _ _ (fun _ => rfl) s₃) (fun _ s₄ h₄ => ?_) (List.nil_append _)
  refine sigAt_keep_bind (gRd_keeps) fun rd s₅ h₅ => ?_
  simp only [CReq.labelsIn, List.forIn_cons, List.forIn_nil]
  have hg5 : s₅.mem.mem.grp = s.mem.mem.grp + 1 := by
    have a := congrArg Prod.fst h₅.1; have b := congrArg Prod.fst h₄
    have c := congrArg Prod.fst h₃.1; have d := congrArg Prod.fst h₂.1
    have e := congrArg Prod.fst h₁.1
    simp only at a b c d e; omega
  rw [← hg5]
  have hx : q.off.toNat + t.storeSize ≤ recBase := by
    have := q.off.isLt; simp only [recBase]; omega
  refine sigAt_bind_quiet (sigAt_bind_quiet (sigAt_bind_quiet (issueG_sigAt
    (mk := fun g => BReq.write (AccMode.ofAtomic ao) g (AccLoc.of q t)
      (m₁.readBytes q.blk q.off.toNat t.storeSize))
    (W := fun g => accViews q t.storeSize true false (AccMode.ofAtomic ao) g)
    (fun g c => opsSig_write _ _ _ _ _ hx) s₅) fun _ _ _ => OpsAt.pure _)
    fun _ _ _ => by kwalk) fun _ _ _ => OpsAt.pure _


theorem sigAt_map {V : List LView} {Q : α → StG (GMem pk) → Prop} {x : MG (GMem pk) α}
    {g : α → β} {s : StG (GMem pk)} (h : SigAt V Q x s) :
    SigAt V (fun _ _ => True) (g <$> x) s := by
  rw [map_eq_pure_bind]
  exact sigAt_bind_quiet h fun _ _ _ => OpsAt.pure _

/-- The pointer operand of an access, evaluated: a global's address or a register's pointer. -/
theorem opd_ptr_run {ρ : Env} {p : Opd} {q : Ptr} {s : StG (GMem pk)}
    (hq : (∃ g as, p = .const (.global g as) ∧ s.addrs.globals[g]? = some q) ∨
      (∃ l, p = .loc l ∧ ρ[l]? = some (.ptr (.val q)))) (o : Orc) :
    (p.eval ρ : MG (GMem pk) Val).run o s = .ret [] (.ok (.ptr (.val q)), s) := by
  rcases hq with ⟨g, as, rfl, h⟩ | ⟨l, rfl, h⟩
  · simp only [Opd.eval_const, Const.eval, getAddrs, SemM.run_bind, get_run, T.ret_bind,
      T.prepend_nil, SemM.run_pure, h, addrOf]
  · rw [Opd.eval_loc h]; rfl

/-- **The frame step at a `store` through `q`**: the store's views (`access_store_sig`). -/
theorem fnStep_store_sig {m : Module} {fr : FnFrame} {t : Ty} {v p : Opd} {al : Nat}
    {ao : Option Atomic} {sp : AccSpace} {q : Ptr} (s : StG (GMem pk))
    (hi : InstAt m fr (.store t v p al false ao sp))
    (hq : (∃ g as, p = .const (.global g as) ∧ s.addrs.globals[g]? = some q) ∨
      (∃ l, p = .loc l ∧ fr.env[l]? = some (.ptr (.val q))))
    (hn : t.storeSize ≤ 2 ^ 64) :
    SigAt (accViews q t.storeSize true false (AccMode.ofAtomic ao)
        (grpOf (Concurrency.Tid.enc w.tid) (s.mem.mem.grp + 1))) (fun _ _ => True)
      (fnStep (H := GMem pk) {} m fr) s := by
  obtain ⟨fn, bk, hfn, hb, hi⟩ := hi
  unfold fnStep
  simp only [Module.func?, hfn, Func.block?, hb, pure_bind, hi]
  refine sigAt_keep_bind (checkInstEffect_keeps _ _) fun ⟨ur, pz⟩ s₁ h₁ => ?_
  refine sigAt_bind_quiet (Q := fun _ _ => True) ?_ fun _ _ _ => quiet_of (by kwalk)
  simp only [Inst.exec]
  refine sigAt_keep_bind (Opd.eval_keeps _ _) fun vv s₂ h₂ => ?_
  have hq₂ : (∃ g as, p = .const (.global g as) ∧ s₂.addrs.globals[g]? = some q) ∨
      (∃ l, p = .loc l ∧ fr.env[l]? = some (.ptr (.val q))) := by
    rw [h₂.2, h₁.2]; exact hq
  have hgr : s₂.mem.mem.grp = s.mem.mem.grp := by
    have a := congrArg Prod.fst h₂.1; have b := congrArg Prod.fst h₁.1
    simp only at a b; omega
  refine sigAt_of_run_bind (opd_ptr_run hq₂) ?_
  refine sigAt_of_run_bind (fun _ => rfl) ?_
  refine sigAt_of_run_bind (fun _ => rfl) ?_
  rw [← hgr]
  exact sigAt_bind_quiet (access_store_sig _ _ _ _ _ _ hn s₂) fun _ _ _ => OpsAt.pure _


theorem sigAt_err_bind {V : List LView} {Q : β → StG (GMem pk) → Prop} {x : MG (GMem pk) α}
    {f : α → MG (GMem pk) β} {s : StG (GMem pk)}
    (hx : ∀ o, ∃ e, x.run o s = .ret [] (.error e, s)) : SigAt V Q (x >>= f) s := by
  intro o l r s₁ h
  obtain ⟨e, he⟩ := hx o
  rw [SemM.run_bind, he] at h
  simp only [T.ret_bind] at h
  cases h
  exact ⟨[], (List.append_nil _).symm, List.nil_prefix, fun _ h => by cases h⟩

/-- **The guessing heap's load** (`LHeap.access`) through `q`, rootless: the liveness read, then
the read of `q`'s bytes at the load's mode, in the group after the liveness read's. -/
theorem access_load_sig (sp : AccSpace) (t : Ty) (q : Ptr) (al : Nat) (ur : List Nat)
    (ao : Option Atomic) (bar : List (Nat × Nat))
    (hn : t.storeSize ≤ 2 ^ 64) (s : StG (GMem pk)) :
    SigAt (accViews q t.storeSize false false (AccMode.ofAtomic ao)
        (grpOf (Concurrency.Tid.enc w.tid) (s.mem.mem.grp + 1))) (fun _ _ => True)
      (LHeap.access (H := GMem pk) w (.load sp t (.val q) al ur ao bar)) s := by
  have hg : @gAccess pk w _ (.load sp t (.val q) al ur ao bar) =
      @guessRead pk w _ (.load sp t (.val q) al ur ao bar) (.ofAtomic ao) (.of q t) := rfl
  rw [access_gmem, hg]
  unfold gOrdered
  refine sigAt_bind_quiet (gRoots_sigAt' (Q := fun _ _ => True) ?_)
    fun _ s₁ _ => quiet_of (OpsAt.bind (ordered_keeps _) fun _ _ _ _ _ => OpsAt.pure _)
  unfold guessRead
  refine sigAt_keep_bind (recCheck_load_keeps _ _ _ _ _ _ _) fun _ s₁ h₁ => ?_
  refine sigAt_bind (gLiveCheck_sig _ _ _ (fun _ => rfl) s₁) (fun r s₂ h₂ => ?_)
    (List.nil_append _)
  obtain ⟨dead, other, ex⟩ := r
  simp only []
  split
  · exact sigAt_err_bind fun _ => ⟨_, rfl⟩
  split
  · exact sigAt_err_bind fun _ => ⟨_, rfl⟩
  split
  · exact sigAt_err_bind fun _ => ⟨_, rfl⟩
  refine sigAt_keep_bind (getMem_keeps) fun m₀ s₆ h₆ => ?_
  have hg6 : s₆.mem.mem.grp = s.mem.mem.grp + 1 := by
    have a := congrArg Prod.fst h₆.1
    have e := congrArg Prod.fst h₂; have f := congrArg Prod.fst h₁.1
    simp only at a e f; omega
  rw [← hg6]
  have hx : q.off.toNat + t.storeSize ≤ recBase := by
    have := q.off.isLt; simp only [recBase]; omega
  refine sigAt_bind_quiet (issueG_sigAt
    (mk := fun g => BReq.read (AccMode.ofAtomic ao) g (AccLoc.of q t))
    (W := fun g => accViews q t.storeSize false false (AccMode.ofAtomic ao) g)
    (fun g c => opsSig_read _ _ _ _ hx) s₆) fun _ _ _ => quiet_of ?_
  kwalk

/-- **The frame step at a `load` through `q`**: the load's views (`access_load_sig`). -/
theorem fnStep_load_sig {m : Module} {fr : FnFrame} {t : Ty} {p : Opd} {al : Nat} {md : ValMd}
    {ao : Option Atomic} {sp : AccSpace} {q : Ptr} (s : StG (GMem pk))
    (hi : InstAt m fr (.load t p al false md ao sp))
    (hq : (∃ g as, p = .const (.global g as) ∧ s.addrs.globals[g]? = some q) ∨
      (∃ l, p = .loc l ∧ fr.env[l]? = some (.ptr (.val q))))
    (hn : t.storeSize ≤ 2 ^ 64) :
    SigAt (accViews q t.storeSize false false (AccMode.ofAtomic ao)
        (grpOf (Concurrency.Tid.enc w.tid) (s.mem.mem.grp + 1))) (fun _ _ => True)
      (fnStep (H := GMem pk) {} m fr) s := by
  obtain ⟨fn, bk, hfn, hb, hi⟩ := hi
  unfold fnStep
  simp only [Module.func?, hfn, Func.block?, hb, pure_bind, hi]
  refine sigAt_keep_bind (checkInstEffect_keeps _ _) fun ⟨ur, pz⟩ s₁ h₁ => ?_
  refine sigAt_bind_quiet (Q := fun _ _ => True) ?_ fun _ _ _ => quiet_of (by kwalk)
  simp only [Inst.exec]
  have hq₁ : (∃ g as, p = .const (.global g as) ∧ s₁.addrs.globals[g]? = some q) ∨
      (∃ l, p = .loc l ∧ fr.env[l]? = some (.ptr (.val q))) := by
    rw [h₁.2]; exact hq
  refine sigAt_of_run_bind (opd_ptr_run hq₁) ?_
  refine sigAt_of_run_bind (fun _ => rfl) ?_
  refine sigAt_of_run_bind (fun _ => rfl) ?_
  have hgr : s₁.mem.mem.grp = s.mem.mem.grp := by
    have b := congrArg Prod.fst h₁.1
    simp only at b; omega
  rw [← hgr]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · refine sigAt_of_run_bind (fun _ => rfl) ?_
    refine sigAt_of_run_bind (fun _ => rfl) ?_
    exact sigAt_bind_quiet (access_load_sig _ _ _ _ _ _ _ hn s₁) fun _ _ _ => quiet_of (by kwalk)
  · refine sigAt_of_run_bind (fun _ => rfl) ?_
    exact sigAt_bind_quiet (access_load_sig _ _ _ _ _ _ _ hn s₁) fun _ _ _ => quiet_of (by kwalk)


/-! ### `alloca` -/

/-- An allocation's marker (`markerLoc`, offset `0`, no byte) is `misc`. -/
theorem opsSig_marker (g : Nat) (b : BlockId) :
    opsSig [BOp.fence .na g (markerLoc b)] = [] := by
  first
  | rfl
  | decide

@[semwalk] theorem kAccess_quiet (r : CReq β) (s : StG (GMem pk)) :
    QuietAt (@kAccess pk w β r) s := by
  unfold kAccess liftG; semwalk (disch := first | rfl | trivial)

/-- **The guessing heap's `alloca`**: the heap's own code, then its marker, `misc`. -/
@[semwalk] theorem access_alloca_quiet (size al : Nat) (d : Bool) (c : Nat)
    (s : StG (GMem pk)) :
    QuietAt (LHeap.access (H := GMem pk) w (.alloca size al d c)) s := by
  have hg : @gAccess pk w _ (.alloca size al d c) = @gAlloc pk w (.alloca size al d c) := rfl
  rw [access_gmem, hg]
  unfold gOrdered
  refine OpsAt.bind (quiet_of_sigAt_nil (gRoots_sigAt (Q := fun _ _ => True) (V := [])
    (fun _ _ => rfl) ?_)) fun _ _ _ _ _ =>
      OpsAt.bind (quiet_of (ordered_keeps _)) fun _ _ _ _ _ => OpsAt.pure _
  unfold gAlloc
  refine sigAt_bind (sigAt_of_ops (kAccess_quiet _ s)) (fun p s₁ _ => ?_) rfl
  refine sigAt_bind_quiet (Q := fun _ _ => True) ?_ fun _ _ _ => OpsAt.pure _
  unfold gMark
  split
  · exact sigAt_of_ops (OpsAt.pure (R := fun _ _ => True) _)
  · exact sigAt_mono (issueG_sigAt (mk := fun g => BReq.fence .na g (markerLoc p.blk))
      (W := fun _ => []) (fun g _ => opsSig_marker g _) s₁) fun _ _ _ => trivial

/-- **The frame step at an `alloca`**: nothing but `misc`. -/
theorem fnStep_alloca_quiet {m : Module} {fr : FnFrame} {t : Ty} {cw : Nat} {n : Opd} {al : Nat}
    {sd : Bool} (hi : InstAt m fr (.alloca t cw n al sd)) (s : StG (GMem pk)) :
    QuietAt (fnStep (H := GMem pk) {} m fr) s := by
  obtain ⟨fn, bk, hfn, hb, hi⟩ := hi
  unfold fnStep
  simp only [Module.func?, hfn, Func.block?, hb, pure_bind, hi]
  refine OpsAt.bind ?_ fun _ _ _ _ _ => OpsAt.pure _
  unfold allocaStep
  semwalk (disch := first | rfl | trivial | exact quiet_of (by kwalk))


/-! ### `atomicrmw`: a signature among two -/

theorem sigP_keep_bind {P : List LView → Prop} (hP : ∃ vs, P vs) {x : MG (GMem pk) α}
    {f : α → MG (GMem pk) β} {s : StG (GMem pk)} (hx : KeepsA x s)
    (hf : ∀ v s₁, KA s s₁ → SigP P (f v) s₁) : SigP P (x >>= f) s :=
  SigP.quiet_bind hP (quiet_of hx) fun o l v s₁ hr => by
    obtain ⟨_, _, _, h⟩ := hx o l (.ok v) s₁ hr; exact hf v s₁ h

theorem sigP_sigAt_nil_bind {P : List LView → Prop} (hP : ∃ vs, P vs) {Q : α → StG (GMem pk) → Prop}
    {x : MG (GMem pk) α} {f : α → MG (GMem pk) β} {s : StG (GMem pk)} (hx : SigAt [] Q x s)
    (hf : ∀ v s₁, Q v s₁ → SigP P (f v) s₁) : SigP P (x >>= f) s :=
  SigP.quiet_bind hP (quiet_of_sigAt_nil hx) fun o l v s₁ hr => by
    obtain ⟨_, _, _, h⟩ := hx o l _ s₁ hr; exact hf v s₁ (h v rfl).2

theorem sigP_of_run_bind {P : List LView → Prop} {x : MG (GMem pk) α} {f : α → MG (GMem pk) β}
    {s : StG (GMem pk)} {a : α} (hx : ∀ o, x.run o s = .ret [] (.ok a, s)) (hf : SigP P (f a) s) :
    SigP P (x >>= f) s := by
  intro o l r s₁ h
  rw [SemM.run_bind, hx o] at h
  simp only [T.ret_bind, T.prepend_nil] at h
  exact hf o l r s₁ h

theorem sigP_map {P : List LView → Prop} {x : MG (GMem pk) α} {g : α → β} {s : StG (GMem pk)}
    (h : SigP P x s) : SigP P (g <$> x) s := by
  rw [map_eq_pure_bind]
  exact SigP.bind_quiet h fun _ _ _ _ _ => OpsAt.pure _

/-- **A request, then its root marks** (`gRoots`), as a signature among some. -/
theorem gRoots_sigP' {P : List LView → Prop} {r : CReq β} {k : MG (GMem pk) β}
    {s : StG (GMem pk)} (hk : SigP P k s) : SigP P (@gRoots pk w β r k) s := by
  unfold gRoots
  refine sigP_of_run_bind (fun o => gGrp_run o s) ?_
  refine SigP.bind_quiet hk fun _ _ v s₁ _ => ?_
  intro o l r₂ s₂ h
  rw [SemM.run_bind, gGrp_run] at h
  simp only [T.ret_bind, T.prepend_nil] at h
  exact (OpsAt.bind (gRootMarks_quiet _ s₁) fun _ _ _ _ _ => OpsAt.pure _) o l r₂ s₂ h

/-- **A request with no root mark** (`gRoots`), as a signature among some. -/
theorem gRoots_sigP {P : List LView → Prop} {r : CReq β} {k : MG (GMem pk) β}
    {s : StG (GMem pk)} (hr : ∀ g₀ g₁, r.rootMarks g₀ g₁ = []) (hk : SigP P k s) :
    SigP P (@gRoots pk w β r k) s := by
  intro o l res s₂ h
  unfold gRoots at h
  rw [SemM.run_bind, gGrp_run] at h
  simp only [T.ret_bind, T.prepend_nil] at h
  rw [SemM.run_bind] at h
  cases hk' : k.run o s with
  | div d => rw [hk'] at h; cases h
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hk'] at h
    obtain ⟨ops, hl, hs, hc⟩ := hk o l₁ r₁ s₁ hk'
    cases r₁ with
    | error e => simp only [T.ret_bind] at h; cases h; exact ⟨ops, hl, hs, hc⟩
    | ok v =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret h
      rw [SemM.run_bind, gGrp_run] at h₂
      simp only [T.ret_bind, T.prepend_nil, hr] at h₂
      cases h₂
      exact ⟨ops, hl, hs, hc⟩

/-- **Issuing a request whose operation has one of two signatures.** -/
theorem issueG_sigP2 {mk : Nat → BReq β} {A B : Nat → List LView}
    (hW : ∀ g c, opsSig [BOp.of (mk g) c] = A g ∨ opsSig [BOp.of (mk g) c] = B g)
    (s : StG (GMem pk)) :
    SigP (· ∈ [A (grpOf (Concurrency.Tid.enc w.tid) s.mem.mem.grp),
      B (grpOf (Concurrency.Tid.enc w.tid) s.mem.mem.grp)]) (issueG pk mk) s := by
  intro o l r s₁ h
  unfold issueG issue grpNext at h
  cases h
  have hm : ∀ c, opsSig [BOp.of (mk (grpOf (Concurrency.Tid.enc w.tid) s.mem.mem.grp)) c] ∈
      [A (grpOf (Concurrency.Tid.enc w.tid) s.mem.mem.grp),
        B (grpOf (Concurrency.Tid.enc w.tid) s.mem.mem.grp)] := fun c => by
    rcases hW _ c with h | h <;> simp [h]
  exact ⟨[_], rfl, ⟨_, hm _, List.prefix_refl _⟩, fun _ _ => hm _⟩

theorem opsSig_upd (m mf : AccMode) (g : Nat) (x : AccLoc) (wb : Option (List Byte))
    (c : List BCh) (k : List Nat) (hx : x.off + x.size ≤ recBase) :
    opsSig [BOp.upd m mf g x wb c k] =
        (List.range x.size).map (fun j => .content (x.blk, x.off + j) true true m g) ∨
      opsSig [BOp.upd m mf g x wb c k] =
        (List.range x.size).map (fun j => .content (x.blk, x.off + j) false false mf g) := by
  cases wb with
  | some wb =>
    left
    simp only [opsSig, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine opsSig_range (fun j hj => ?_) (fun _ _ => rfl)
    have : x.off + j < recBase := by omega
    simp [accView, LView.of, BAcc.lab, Access.lab, Lab.mapMd, AccLoc.byte, this]
  | none =>
    right
    simp only [opsSig, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine opsSig_range (fun j hj => ?_) (fun _ _ => rfl)
    have : x.off + j < recBase := by omega
    simp [accView, LView.of, BAcc.lab, Access.lab, Lab.mapMd, AccLoc.byte, this]

theorem kAccess_rmw_keeps (t : Ty) (p : PPtr) (al : Nat) (f : Mem.RmwUpd) (upd fail : Atomic)
    (s : StG (GMem pk)) : KeepsA (@kAccess pk w _ (.rmw t p al f upd fail)) s := by
  unfold kAccess; refine liftG_keeps _ fun u g' h => ?_
  simp only [gOwn, Except.map] at h
  split at h <;> cases h <;> rfl

/-- **The guessing heap's `atomicrmw`** (`LHeap.access`) through `q`, rootless: the liveness read,
then the update of `q`'s bytes, viewed as written at `upd` or (its function gave no bytes) read at
`fail`, in the group after the liveness read's. -/
theorem access_rmw_sigP (t : Ty) (q : Ptr) (al : Nat) (f : Mem.RmwUpd) (upd fail : Atomic)
    (hn : t.storeSize ≤ 2 ^ 64) (s : StG (GMem pk)) :
    SigP (· ∈ [accViews q t.storeSize true true (.atom upd.ord upd.scope)
        (grpOf (Concurrency.Tid.enc w.tid) (s.mem.mem.grp + 1)),
        accViews q t.storeSize false false (.atom fail.ord fail.scope)
        (grpOf (Concurrency.Tid.enc w.tid) (s.mem.mem.grp + 1))])
      (LHeap.access (H := GMem pk) w (.rmw t (.val q) al f upd fail)) s := by
  have hP : ∃ vs, vs ∈ [accViews q t.storeSize true true (.atom upd.ord upd.scope)
      (grpOf (Concurrency.Tid.enc w.tid) (s.mem.mem.grp + 1)),
      accViews q t.storeSize false false (.atom fail.ord fail.scope)
      (grpOf (Concurrency.Tid.enc w.tid) (s.mem.mem.grp + 1))] := ⟨_, List.mem_cons_self⟩
  have hg : @gAccess pk w _ (.rmw t (.val q) al f upd fail) =
      @gRmw pk w t (.val q) al f upd fail (.of q t) := rfl
  rw [access_gmem, hg]
  unfold gOrdered
  refine SigP.bind_quiet (gRoots_sigP' ?_)
    fun _ _ _ s₁ _ => quiet_of (OpsAt.bind (ordered_keeps _) fun _ _ _ _ _ => OpsAt.pure _)
  have hx : q.off.toNat + t.storeSize ≤ recBase := by
    have := q.off.isLt; simp only [recBase]; omega
  unfold gRmw
  refine sigP_keep_bind hP (getMem_keeps) fun m₀ s₁ h₁ => ?_
  refine sigP_keep_bind hP (gRd_keeps) fun rd s₂ h₂ => ?_
  refine sigP_keep_bind hP ?_ fun _ s₃ h₃ => ?_
  · kwalk
  by_cases h0 : t.storeSize = 0
  · have he : ∀ md b g, accViews q t.storeSize b b md g = [] := by
      intro md b g; simp [accViews, h0]
    rw [he, he]
    refine sigP_keep_bind ⟨_, List.mem_cons_self⟩ ?_ fun _ s₄ _ => ?_
    · unfold gLiveCheck
      split
      · exact OpsAt.pure _
      · rename_i h; exact absurd ⟨h0, rfl⟩ h
    refine SigP.bind_quiet (SigP.mono (issueG_sigP2
      (A := fun g => accViews q t.storeSize true true (.atom upd.ord upd.scope) g)
      (B := fun g => accViews q t.storeSize false false (.atom fail.ord fail.scope) g)
      (fun g c => by obtain ⟨c₁, k⟩ := c; exact opsSig_upd _ _ _ (AccLoc.of q t) _ _ _ hx) s₄) fun vs h => by simpa [he] using h)
      fun _ _ _ _ _ => quiet_of ?_
    kwalk
  · refine sigP_sigAt_nil_bind ⟨_, List.mem_cons_self⟩
      (gLiveCheck_sig (w := w) (AccLoc.of q t) false false (fun h => absurd h h0) s₃)
      (fun r s₄ h₄ => ?_)
    obtain ⟨dead, other, ex⟩ := r
    have hg4 : s₄.mem.mem.grp = s.mem.mem.grp + 1 := by
      have a := congrArg Prod.fst h₄; have b := congrArg Prod.fst h₃.1
      have c := congrArg Prod.fst h₂.1; have d := congrArg Prod.fst h₁.1
      simp only at a b c d; omega
    rw [← hg4]
    refine SigP.bind_quiet (issueG_sigP2
      (A := fun g => accViews q t.storeSize true true (.atom upd.ord upd.scope) g)
      (B := fun g => accViews q t.storeSize false false (.atom fail.ord fail.scope) g)
      (fun g c => by obtain ⟨c₁, k⟩ := c; exact opsSig_upd _ _ _ (AccLoc.of q t) _ _ _ hx) s₄)
      fun _ _ _ _ _ => quiet_of ?_
    kwalk


@[semwalk] theorem discard_ops {R : StG (GMem pk) → StG (GMem pk) → Prop} [OpsAt.Pre R]
    {x : MG (GMem pk) α} {s : StG (GMem pk)} (h : OpsAt R x s) :
    OpsAt R (Functor.discard x) s := by
  show OpsAt R ((fun _ => PUnit.unit) <$> x) s
  exact OpsAt.map h

/-- **A liveness request** (`liveOf`, `gLiveOf`): its liveness read, `misc`. -/
@[semwalk] theorem access_liveOf_quiet (b : BlockId) (s : StG (GMem pk)) :
    QuietAt (LHeap.access (H := GMem pk) w (.liveOf b)) s := by
  have hg : @gAccess pk w _ (.liveOf b) = @gLiveOf pk w b := rfl
  rw [access_gmem, hg]
  unfold gOrdered
  refine OpsAt.bind (quiet_of_sigAt_nil (gRoots_sigAt (Q := fun _ _ => True) (V := [])
    (fun _ _ => rfl) ?_)) fun _ _ _ _ _ =>
      OpsAt.bind (quiet_of (ordered_keeps _)) fun _ _ _ _ _ => OpsAt.pure _
  unfold gLiveOf
  refine sigAt_bind (sigAt_of_ops (kAccess_quiet _ s)) (fun l s₁ _ => ?_) rfl
  split
  · exact sigAt_of_ops (OpsAt.pure (R := fun _ _ => True) _)
  · exact sigAt_bind_quiet (sigAt_mono (issueG_sigAt (mk := fun g => BReq.read .na g (liveLocs b))
      (W := fun _ => []) (fun g c => opsSig_read_rec AccMode.na g (liveLocs b) c (Nat.le_refl _))
      s₁) fun _ _ _ => trivial) fun _ _ _ => OpsAt.pure _

/-- **A record check** (`checkR`): its liveness read, `misc`. -/
@[semwalk] theorem checkR_quiet (p : Ptr) (n a : Nat) (acc : Mem.Access) (s : StG (GMem pk)) :
    QuietAt (@checkR (GMem pk) _ w p n a acc) s := by
  unfold checkR; semwalk (disch := first | rfl | trivial | exact quiet_of (by kwalk))

/-- **The frame step at an `atomicrmw` through `q`**: the update's views (`access_rmw_sigP`). -/
theorem fnStep_rmw_sigP {m : Module} {fr : FnFrame} {op : RmwOp} {t : Ty} {p v : Opd} {al : Nat}
    {a : Atomic} {sp : AccSpace} {q : Ptr} (s : StG (GMem pk))
    (hi : InstAt m fr (.atomicrmw op t p v al false a sp))
    (hq : (∃ g as, p = .const (.global g as) ∧ s.addrs.globals[g]? = some q) ∨
      (∃ l, p = .loc l ∧ fr.env[l]? = some (.ptr (.val q))))
    (hn : t.storeSize ≤ 2 ^ 64) :
    SigP (· ∈ [accViews q t.storeSize true true (.atom a.ord a.scope)
        (grpOf (Concurrency.Tid.enc w.tid) (s.mem.mem.grp + 1)),
        accViews q t.storeSize false false (.atom a.ord a.scope)
        (grpOf (Concurrency.Tid.enc w.tid) (s.mem.mem.grp + 1))])
      (fnStep (H := GMem pk) {} m fr) s := by
  have hP : ∃ vs, vs ∈ [accViews q t.storeSize true true (.atom a.ord a.scope)
      (grpOf (Concurrency.Tid.enc w.tid) (s.mem.mem.grp + 1)),
      accViews q t.storeSize false false (.atom a.ord a.scope)
      (grpOf (Concurrency.Tid.enc w.tid) (s.mem.mem.grp + 1))] := ⟨_, List.mem_cons_self⟩
  obtain ⟨fn, bk, hfn, hb, hi⟩ := hi
  unfold fnStep
  simp only [Module.func?, hfn, Func.block?, hb, pure_bind, hi]
  refine sigP_keep_bind ⟨_, List.mem_cons_self⟩ (checkInstEffect_keeps _ _) fun ⟨ur, pz⟩ s₁ h₁ => ?_
  refine SigP.bind_quiet ?_ fun _ _ _ _ _ => quiet_of (by kwalk)
  simp only [Inst.exec]
  have hq₁ : (∃ g as, p = .const (.global g as) ∧ s₁.addrs.globals[g]? = some q) ∨
      (∃ l, p = .loc l ∧ fr.env[l]? = some (.ptr (.val q))) := by
    rw [h₁.2]; exact hq
  have hgr : s₁.mem.mem.grp = s.mem.mem.grp := by
    have b := congrArg Prod.fst h₁.1
    simp only at b; omega
  rw [← hgr]
  refine sigP_of_run_bind (opd_ptr_run hq₁) ?_
  refine sigP_of_run_bind (fun _ => rfl) ?_
  refine sigP_of_run_bind (fun _ => rfl) ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · refine sigP_keep_bind ⟨_, List.mem_cons_self⟩ (Opd.eval_keeps _ _) fun vv s₂ h₂ => ?_
    rw [← grp_of_KA h₂]
    split
    · refine sigP_keep_bind ⟨_, List.mem_cons_self⟩ chooseInt_keeps fun _ s₃ h₃ => ?_
      rw [← grp_of_KA h₃]
      exact access_rmw_sigP _ _ _ _ _ _ hn s₃
    · refine sigP_keep_bind ⟨_, List.mem_cons_self⟩ chooseInt_keeps fun _ s₃ h₃ => ?_
      rw [← grp_of_KA h₃]
      exact access_rmw_sigP _ _ _ _ _ _ hn s₃
    · exact access_rmw_sigP _ _ _ _ _ _ hn s₂
  · refine SigP.quiet_bind ⟨_, List.mem_cons_self⟩ (OpsAt.liftExcept _) fun _ _ _ s₂ _ => ?_
    refine SigP.quiet_bind ⟨_, List.mem_cons_self⟩ ?_ fun _ _ _ s₃ _ => ?_
    · semwalk (disch := first | rfl | trivial | exact quiet_of (by kwalk))
    · exact SigP.quiet_bind ⟨_, List.mem_cons_self⟩ (unsupported_ops _) fun o l v s₄ h => by cases h


/-! ### Any pointer (`sig_*_any`) -/

theorem quiet_access_kAccess (r : CReq β) (hg : @gAccess pk w _ r = @kAccess pk w _ r)
    (s : StG (GMem pk)) : QuietAt (LHeap.access (H := GMem pk) w r) s := by
  rw [access_gmem, hg]
  unfold gOrdered
  exact OpsAt.bind (quiet_of_sigAt_nil (gRoots_sigAt' (Q := fun _ _ => True)
    (sigAt_of_ops (kAccess_quiet r s)))) fun _ _ _ _ _ =>
      OpsAt.bind (quiet_of (ordered_keeps _)) fun _ _ _ _ _ => OpsAt.pure _

theorem access_load_any (sp : AccSpace) (t : Ty) (pp : PPtr) (al : Nat) (ur : List Nat)
    (ao : Option Atomic) (bar : List (Nat × Nat)) (hn : t.storeSize ≤ 2 ^ 64)
    (s : StG (GMem pk)) :
    SigP (fun vs => vs = [] ∨ ∃ q, vs = accViews q t.storeSize false false (AccMode.ofAtomic ao)
        (grpOf (Concurrency.Tid.enc w.tid) (s.mem.mem.grp + 1)))
      (LHeap.access (H := GMem pk) w (.load sp t pp al ur ao bar)) s := by
  cases pp
  case val q =>
    exact SigP.mono (SigP.of_sigAt (access_load_sig sp t q al ur ao bar hn s))
      fun vs h => Or.inr ⟨q, h⟩
  all_goals exact SigP.mono (SigP.of_quiet (quiet_access_kAccess _ rfl s)) fun vs h => Or.inl h

theorem access_store_any (sp : AccSpace) (t : Ty) (pp : PPtr) (v : Val) (al : Nat)
    (ao : Option Atomic) (hn : t.storeSize ≤ 2 ^ 64) (s : StG (GMem pk)) :
    SigP (fun vs => vs = [] ∨ ∃ q, vs = accViews q t.storeSize true false (AccMode.ofAtomic ao)
        (grpOf (Concurrency.Tid.enc w.tid) (s.mem.mem.grp + 1)))
      (LHeap.access (H := GMem pk) w (.store sp t pp v al ao)) s := by
  cases pp
  case val q =>
    exact SigP.mono (SigP.of_sigAt (access_store_sig sp t q v al ao hn s))
      fun vs h => Or.inr ⟨q, h⟩
  all_goals
    refine SigP.mono (SigP.of_quiet ?_) fun vs h => Or.inl h
    rw [access_gmem]
    unfold gOrdered
    refine OpsAt.bind (quiet_of_sigAt_nil (gRoots_sigAt' (Q := fun _ _ => True)
      (sigAt_of_ops (R := fun _ _ => True) ?_))) fun _ _ _ _ _ =>
        OpsAt.bind (quiet_of (ordered_keeps _)) fun _ _ _ _ _ => OpsAt.pure _
    show QuietAt (@gWrite pk w _ (.store sp t _ v al ao)) s
    unfold gWrite
    simp only [CReq.labelsIn, List.forIn_nil]
    semwalk (disch := first | rfl | trivial | exact quiet_of (by kwalk))

theorem access_rmw_any (t : Ty) (pp : PPtr) (al : Nat) (f : Mem.RmwUpd) (upd fail : Atomic)
    (hn : t.storeSize ≤ 2 ^ 64) (s : StG (GMem pk)) :
    SigP (fun vs => vs = [] ∨ ∃ q,
        vs = accViews q t.storeSize true true (.atom upd.ord upd.scope)
          (grpOf (Concurrency.Tid.enc w.tid) (s.mem.mem.grp + 1)) ∨
        vs = accViews q t.storeSize false false (.atom fail.ord fail.scope)
          (grpOf (Concurrency.Tid.enc w.tid) (s.mem.mem.grp + 1)))
      (LHeap.access (H := GMem pk) w (.rmw t pp al f upd fail)) s := by
  cases pp
  case val q =>
    exact SigP.mono (access_rmw_sigP t q al f upd fail hn s) fun vs h =>
      Or.inr ⟨q, by simpa using h⟩
  all_goals exact SigP.mono (SigP.of_quiet (quiet_access_kAccess _ rfl s)) fun vs h => Or.inl h

/-- **The frame step at a `load`**, any pointer operand. -/
theorem fnStep_load_any {m : Module} {fr : FnFrame} {t : Ty} {p : Opd} {al : Nat} {md : ValMd}
    {ao : Option Atomic} {sp : AccSpace} (s : StG (GMem pk))
    (hi : InstAt m fr (.load t p al false md ao sp)) (hn : t.storeSize ≤ 2 ^ 64) :
    SigP (fun vs => vs = [] ∨ ∃ q, vs = accViews q t.storeSize false false (AccMode.ofAtomic ao)
        (grpOf (Concurrency.Tid.enc w.tid) (s.mem.mem.grp + 1)))
      (fnStep (H := GMem pk) {} m fr) s := by
  obtain ⟨fn, bk, hfn, hb, hi⟩ := hi
  unfold fnStep
  simp only [Module.func?, hfn, Func.block?, hb, pure_bind, hi]
  refine sigP_keep_bind ⟨[], Or.inl rfl⟩ (checkInstEffect_keeps _ _) fun ⟨ur, pz⟩ s₁ h₁ => ?_
  refine SigP.bind_quiet ?_ fun _ _ _ _ _ => quiet_of (by kwalk)
  simp only [Inst.exec]
  rw [← grp_of_KA h₁]
  refine sigP_keep_bind ⟨[], Or.inl rfl⟩ (Opd.eval_keeps _ _) fun a s₂ h₂ => ?_
  rw [← grp_of_KA h₂]
  refine sigP_keep_bind ⟨[], Or.inl rfl⟩ (Val.asPtr_keeps _) fun b s₃ h₃ => ?_
  rw [← grp_of_KA h₃]
  refine sigP_keep_bind ⟨[], Or.inl rfl⟩ (PPtr.resolveR_keeps _ _ _ _) fun ⟨pp, al'⟩ s₄ h₄ => ?_
  rw [← grp_of_KA h₄]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · refine sigP_of_run_bind (fun _ => rfl) ?_
    refine sigP_of_run_bind (fun _ => rfl) ?_
    exact SigP.bind_quiet (access_load_any _ _ _ _ _ _ _ hn s₄) fun _ _ _ _ _ => quiet_of (by kwalk)
  · refine sigP_of_run_bind (fun _ => rfl) ?_
    exact SigP.bind_quiet (access_load_any _ _ _ _ _ _ _ hn s₄) fun _ _ _ _ _ => quiet_of (by kwalk)

/-- **The frame step at a `store`**, any pointer operand. -/
theorem fnStep_store_any {m : Module} {fr : FnFrame} {t : Ty} {v p : Opd} {al : Nat}
    {ao : Option Atomic} {sp : AccSpace} (s : StG (GMem pk))
    (hi : InstAt m fr (.store t v p al false ao sp)) (hn : t.storeSize ≤ 2 ^ 64) :
    SigP (fun vs => vs = [] ∨ ∃ q, vs = accViews q t.storeSize true false (AccMode.ofAtomic ao)
        (grpOf (Concurrency.Tid.enc w.tid) (s.mem.mem.grp + 1)))
      (fnStep (H := GMem pk) {} m fr) s := by
  obtain ⟨fn, bk, hfn, hb, hi⟩ := hi
  unfold fnStep
  simp only [Module.func?, hfn, Func.block?, hb, pure_bind, hi]
  refine sigP_keep_bind ⟨[], Or.inl rfl⟩ (checkInstEffect_keeps _ _) fun ⟨ur, pz⟩ s₁ h₁ => ?_
  refine SigP.bind_quiet ?_ fun _ _ _ _ _ => quiet_of (by kwalk)
  simp only [Inst.exec]
  rw [← grp_of_KA h₁]
  refine sigP_keep_bind ⟨[], Or.inl rfl⟩ (Opd.eval_keeps _ _) fun vv s₂ h₂ => ?_
  rw [← grp_of_KA h₂]
  refine sigP_keep_bind ⟨[], Or.inl rfl⟩ (Opd.eval_keeps _ _) fun a s₃ h₃ => ?_
  rw [← grp_of_KA h₃]
  refine sigP_keep_bind ⟨[], Or.inl rfl⟩ (Val.asPtr_keeps _) fun b s₄ h₄ => ?_
  rw [← grp_of_KA h₄]
  refine sigP_keep_bind ⟨[], Or.inl rfl⟩ (PPtr.resolveR_keeps _ _ _ _) fun ⟨pp, al'⟩ s₅ h₅ => ?_
  rw [← grp_of_KA h₅]
  exact SigP.bind_quiet (access_store_any _ _ _ _ _ _ hn s₅) fun _ _ _ _ _ => OpsAt.pure _

/-- **The frame step at an `atomicrmw`**, any pointer operand. -/
theorem fnStep_rmw_any {m : Module} {fr : FnFrame} {op : RmwOp} {t : Ty} {p v : Opd} {al : Nat}
    {a : Atomic} {sp : AccSpace} (s : StG (GMem pk))
    (hi : InstAt m fr (.atomicrmw op t p v al false a sp)) (hn : t.storeSize ≤ 2 ^ 64) :
    SigP (fun vs => vs = [] ∨ ∃ q,
        vs = accViews q t.storeSize true true (.atom a.ord a.scope)
          (grpOf (Concurrency.Tid.enc w.tid) (s.mem.mem.grp + 1)) ∨
        vs = accViews q t.storeSize false false (.atom a.ord a.scope)
          (grpOf (Concurrency.Tid.enc w.tid) (s.mem.mem.grp + 1)))
      (fnStep (H := GMem pk) {} m fr) s := by
  obtain ⟨fn, bk, hfn, hb, hi⟩ := hi
  unfold fnStep
  simp only [Module.func?, hfn, Func.block?, hb, pure_bind, hi]
  refine sigP_keep_bind ⟨[], Or.inl rfl⟩ (checkInstEffect_keeps _ _) fun ⟨ur, pz⟩ s₁ h₁ => ?_
  refine SigP.bind_quiet ?_ fun _ _ _ _ _ => quiet_of (by kwalk)
  simp only [Inst.exec]
  rw [← grp_of_KA h₁]
  refine sigP_keep_bind ⟨[], Or.inl rfl⟩ (Opd.eval_keeps _ _) fun a' s₂ h₂ => ?_
  rw [← grp_of_KA h₂]
  refine sigP_keep_bind ⟨[], Or.inl rfl⟩ (Val.asPtr_keeps _) fun b s₃ h₃ => ?_
  rw [← grp_of_KA h₃]
  refine sigP_keep_bind ⟨[], Or.inl rfl⟩ (PPtr.resolveR_keeps _ _ _ _) fun ⟨pp, al'⟩ s₄ h₄ => ?_
  rw [← grp_of_KA h₄]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · refine sigP_keep_bind ⟨[], Or.inl rfl⟩ (Opd.eval_keeps _ _) fun vv s₅ h₅ => ?_
    rw [← grp_of_KA h₅]
    split
    · refine sigP_keep_bind ⟨[], Or.inl rfl⟩ chooseInt_keeps fun _ s₆ h₆ => ?_
      rw [← grp_of_KA h₆]
      exact access_rmw_any _ _ _ _ _ _ hn s₆
    · refine sigP_keep_bind ⟨[], Or.inl rfl⟩ chooseInt_keeps fun _ s₆ h₆ => ?_
      rw [← grp_of_KA h₆]
      exact access_rmw_any _ _ _ _ _ _ hn s₆
    · exact access_rmw_any _ _ _ _ _ _ hn s₅
  · refine SigP.quiet_bind ⟨[], Or.inl rfl⟩ (OpsAt.liftExcept _) fun _ _ _ s₅ _ => ?_
    refine SigP.quiet_bind ⟨[], Or.inl rfl⟩ ?_ fun _ _ _ s₆ _ => ?_
    · semwalk (disch := first | rfl | trivial | exact quiet_of (by kwalk))
    · exact SigP.quiet_bind ⟨[], Or.inl rfl⟩ (unsupported_ops _) fun o l v s₇ h => by cases h

/-! ### The answers' store: `withLimits`, `storeArg` -/

/-- The counters but the group count kept. -/
abbrev KN (s s₁ : StG (GMem pk)) : Prop := (Ctr s₁).2 = (Ctr s).2

instance : OpsAt.Pre (pick := pk) KN := ⟨fun _ => rfl, fun h₁ h₂ => h₂.trans h₁, fun _ _ => rfl⟩

theorem kn_of_KA {s s₁ : StG (GMem pk)} (h : KA s s₁) : KN s s₁ := congrArg Prod.snd h.1
theorem kn_of_ctr1 {s s₁ : StG (GMem pk)} (h : Ctr s₁ = Ctr1 s) : KN s s₁ := by
  have := congrArg Prod.snd h; exact this

theorem issueG_kn {mk : Nat → BReq β} (hW : ∀ g c, opsSig [BOp.of (mk g) c] = [])
    (s : StG (GMem pk)) : OpsAt KN (issueG pk mk) s := by
  intro o l r s₁ h
  unfold issueG issue grpNext at h
  cases h
  exact ⟨[_], rfl, hW _ _, rfl⟩

@[semwalk] theorem issueG_rootMark_kn (a i : Nat) (k : Keep) (n : Nat) (s : StG (GMem pk)) :
    OpsAt KN (@issueG pk w _ (fun g => BReq.fence .na g (rootLoc a i k n))) s :=
  issueG_kn (mk := fun g => BReq.fence .na g (rootLoc a i k n))
    (fun g c => opsSig_rootMark g a i k n c) s

theorem gRootMarks_kn (ms : List (Nat × Nat × Nat × Keep)) (s : StG (GMem pk)) :
    OpsAt KN (@gRootMarks pk w ms) s := by
  unfold gRootMarks
  semwalk (disch := first | rfl | trivial)

theorem gRoots_sigAtN {V : List LView} {r : CReq β} {k : MG (GMem pk) β} {s : StG (GMem pk)}
    (hk : SigAt V (fun _ s₁ => KN s s₁) k s) :
    SigAt V (fun _ s₂ => KN s s₂) (@gRoots pk w β r k) s := by
  unfold gRoots
  refine sigAt_of_run_bind (fun o => gGrp_run o s) ?_
  refine sigAt_bind hk (fun v s₁ h₁ => ?_) (List.append_nil V)
  refine sigAt_of_run_bind (fun o => gGrp_run o s₁) ?_
  exact sigAt_mono (sigAt_of_ops (OpsAt.bind (gRootMarks_kn _ s₁) fun _ _ _ _ _ => OpsAt.pure _))
    fun _ s₂ h₂ => h₂.trans h₁

/-- **The store** (`access_store_sig`), the counters but the group count kept. -/
theorem access_store_sigN (sp : AccSpace) (t : Ty) (q : Ptr) (v : Val) (al : Nat)
    (ao : Option Atomic) (hn : t.storeSize ≤ 2 ^ 64) (s : StG (GMem pk)) :
    SigAt (accViews q t.storeSize true false (AccMode.ofAtomic ao)
        (grpOf (Concurrency.Tid.enc w.tid) (s.mem.mem.grp + 1))) (fun _ s₁ => KN s s₁)
      (LHeap.access (H := GMem pk) w (.store sp t (.val q) v al ao)) s := by
  have hg : @gAccess pk w _ (.store sp t (.val q) v al ao) =
      @gWriteChk pk w _ (.store sp t (.val q) v al ao) (.of q t) := rfl
  rw [access_gmem, hg]
  unfold gOrdered
  refine sigAt_bind (gRoots_sigAtN ?_) (fun _ s₁ h₁ => sigAt_bind (sigAt_of_ops (ordered_keeps _))
    (fun _ s₂ h₂ => sigAt_mono (sigAt_pure _ s₂) fun _ s₃ h₃ => by
      rw [h₃.2]; exact (kn_of_KA h₂).trans h₁) rfl) (List.append_nil _)
  unfold gWriteChk
  refine sigAt_keep_bind getMem_keeps fun m₀ s₁ h₁ => ?_
  refine sigAt_keep_bind (kAccess_store_keeps _ _ _ _ _ _ _) fun u s₂ h₂ => ?_
  refine sigAt_keep_bind getMem_keeps fun m₁ s₃ h₃ => ?_
  refine sigAt_bind (gLiveCheck_sig _ _ _ (fun _ => rfl) s₃) (fun _ s₄ h₄ => ?_) (List.nil_append _)
  refine sigAt_keep_bind gRd_keeps fun rd s₅ h₅ => ?_
  simp only [CReq.labelsIn, List.forIn_cons, List.forIn_nil]
  have hg5 : s₅.mem.mem.grp = s.mem.mem.grp + 1 := by
    have a := congrArg Prod.fst h₅.1; have b := congrArg Prod.fst h₄
    have c := congrArg Prod.fst h₃.1; have d := congrArg Prod.fst h₂.1
    have e := congrArg Prod.fst h₁.1
    simp only at a b c d e; omega
  have hk5 : KN s s₅ := (kn_of_KA h₅).trans ((kn_of_ctr1 h₄).trans ((kn_of_KA h₃).trans
    ((kn_of_KA h₂).trans (kn_of_KA h₁))))
  rw [← hg5]
  have hx : q.off.toNat + t.storeSize ≤ recBase := by
    have := q.off.isLt; simp only [recBase]; omega
  refine sigAt_bind (Q₁ := fun _ s₈ => KN s s₈) ?_ (fun _ s₈ h₈ => sigAt_mono (sigAt_pure _ s₈)
    fun _ s₉ h₉ => by rw [h₉.2]; exact h₈) (List.append_nil _)
  refine sigAt_bind (Q₁ := fun r s₇ => r = ForInStep.yield PUnit.unit ∧ Ctr s₇ = Ctr1 s₅) ?_
    (fun r s₇ h₇ => ?_) (List.append_nil _)
  · exact sigAt_bind (issueG_sigAt
      (mk := fun g => BReq.write (AccMode.ofAtomic ao) g (AccLoc.of q t)
        (m₁.readBytes q.blk q.off.toNat t.storeSize))
      (W := fun g => accViews q t.storeSize true false (AccMode.ofAtomic ao) g)
      (fun g c => opsSig_write _ _ _ _ _ hx) s₅)
      (fun _ s₆ h₆ => sigAt_mono (sigAt_pure (ForInStep.yield PUnit.unit) s₆) fun _ s₇ h =>
        ⟨h.1, by rw [h.2]; exact h₆⟩) (List.append_nil _)
  · obtain ⟨rfl, h₇⟩ := h₇
    exact sigAt_mono (sigAt_pure PUnit.unit s₇) fun _ s₈ h => by
      rw [h.2]; exact (kn_of_ctr1 h₇).trans hk5

theorem sigAt_of_run_bind' {V : List LView} {Q : β → StG (GMem pk) → Prop} {x : MG (GMem pk) α}
    {f : α → MG (GMem pk) β} {s s' : StG (GMem pk)} {a : α}
    (hx : ∀ o, x.run o s = .ret [] (.ok a, s')) (hl : s'.mem.log = s.mem.log)
    (hf : SigAt V Q (f a) s') : SigAt V Q (x >>= f) s := by
  intro o l r s₁ h
  rw [SemM.run_bind, hx o] at h
  simp only [T.ret_bind, T.prepend_nil] at h
  obtain ⟨ops, h1, h2, h3⟩ := hf o l r s₁ h
  exact ⟨ops, by rw [h1, hl], h2, h3⟩

theorem liftG_run {γ : Type} (F : GThread pk → γ × GThread pk) (o : Orc) (s : StG (GMem pk)) :
    (liftG pk (fun g => .ok (F g))).run o s =
      .ret [] (.ok (F s.mem.mem).1, s.setMem { s.mem with mem := (F s.mem.mem).2 }) := rfl

theorem kAccess_actMark_keeps (nf : Bool) (s : StG (GMem pk)) :
    KeepsA (@kAccess pk w _ (.actMark nf)) s := by
  unfold kAccess; exact liftG_keeps _ fun v g' h => by cases h; rfl

theorem opsSig_entry (g a : Nat) (c : Unit) :
    opsSig [BOp.of (BReq.fence .na g (entryLoc a)) c] = [] := by
  first
  | rfl
  | decide

theorem opsSig_exit (g a : Nat) (v : Bool) (c : Unit) :
    opsSig [BOp.of (BReq.fence .na g (exitLoc a v)) c] = [] := by
  cases v <;> first | rfl | decide

/-- **An activation's entry** (`gEnter`): its entry fence, `misc`, in a group of its own when it is
`nofree`; a `0` on the stacks of windows. -/
theorem gEnter_sig (nf : Bool) (s : StG (GMem pk)) :
    SigAt [] (fun _ s₁ => s₁.mem.mem.grp = s.mem.mem.grp + (if nf then 1 else 0) ∧
      s₁.mem.mem.wins.headD 0 = 0 ∧ s₁.mem.mem.fwins.headD 0 = 0)
      (@gEnter pk w (.actMark nf) nf) s := by
  unfold gEnter
  refine sigAt_keep_bind (kAccess_actMark_keeps _ s) fun mark s₁ h₁ => ?_
  have hg1 := grp_of_KA h₁
  cases nf
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine sigAt_of_run_bind' (fun o => liftG_run _ o s₁) rfl ?_
    exact sigAt_mono (sigAt_pure _ _) fun _ s₂ h => by rw [h.2]; exact ⟨hg1, rfl, rfl⟩
  · simp only [↓reduceIte]
    refine sigAt_of_run_bind' (fun o => liftG_run _ o s₁) rfl ?_
    refine sigAt_bind (issueG_sigAt (mk := fun g => BReq.fence .na g (entryLoc s₁.mem.mem.nact))
      (W := fun _ => []) (fun g c => opsSig_entry g _ c) _) (fun _ s₃ h₃ => sigAt_pure' _ s₃ ?_)
      (List.append_nil [])
    have a := congrArg Prod.fst h₃
    have b := congrArg (fun c => c.2.2.2) h₃
    have c := congrArg (fun c => c.2.2.1) h₃
    simp only at a b c
    exact ⟨by rw [a]; exact congrArg (· + 1) hg1, by rw [b]; rfl, by rw [c]; rfl⟩

/-- **An activation's mark** (`actMark`, `gEnter`): `misc`. -/
theorem access_actMark_sig (nf : Bool) (s : StG (GMem pk)) :
    SigAt [] (fun _ s₁ => s₁.mem.mem.grp = s.mem.mem.grp + (if nf then 1 else 0) ∧
      s₁.mem.mem.wins.headD 0 = 0 ∧ s₁.mem.mem.fwins.headD 0 = 0)
      (LHeap.access (H := GMem pk) w (.actMark nf)) s := by
  have hg : @gAccess pk w _ (.actMark nf) = @gEnter pk w (.actMark nf) nf := rfl
  rw [access_gmem, hg]
  unfold gOrdered
  exact sigAt_bind (gRoots_sigAt (fun _ _ => rfl) (gEnter_sig nf s)) (fun _ s₁ h₁ =>
    sigAt_bind (sigAt_of_ops (ordered_keeps _)) (fun _ s₂ h₂ =>
      sigAt_mono (sigAt_pure _ s₂) fun _ s₃ h₃ => by
        rw [h₃.2]
        exact ⟨(grp_of_KA h₂).trans h₁.1,
          by rw [show s₂.mem.mem.wins = s₁.mem.mem.wins from congrArg (fun c => c.2.2.2) h₂.1]
             exact h₁.2.1,
          by rw [show s₂.mem.mem.fwins = s₁.mem.mem.fwins from congrArg (fun c => c.2.2.1) h₂.1]
             exact h₁.2.2⟩) rfl) rfl

theorem quiet_of_run_bind {x : MG (GMem pk) α} {f : α → MG (GMem pk) β} {s s' : StG (GMem pk)}
    {a : α} (hx : ∀ o, x.run o s = .ret [] (.ok a, s')) (hl : s'.mem.log = s.mem.log)
    (hf : QuietAt (f a) s') : QuietAt (x >>= f) s := by
  intro o l r s₁ h
  rw [SemM.run_bind, hx o] at h
  simp only [T.ret_bind, T.prepend_nil] at h
  obtain ⟨ops, h1, h2, -⟩ := hf o l r s₁ h
  exact ⟨ops, by rw [h1, hl], h2, trivial⟩

@[semwalk] theorem issueG_exit_quiet (a : Nat) (v : Bool) (s : StG (GMem pk)) :
    QuietAt (@issueG pk w _ (fun g => BReq.fence .na g (exitLoc a v))) s :=
  quiet_of_sigAt_nil (issueG_sigAt (mk := fun g => BReq.fence .na g (exitLoc a v))
    (W := fun _ => []) (fun g c => opsSig_exit g a v c) s)

/-- **An activation's exit** (`gExit`) under no window: `misc`. -/
theorem gExit_quiet (s : StG (GMem pk)) (hw : s.mem.mem.wins.headD 0 = 0)
    (hf : s.mem.mem.fwins.headD 0 = 0) : QuietAt (@gExit pk w) s := by
  unfold gExit
  refine quiet_of_run_bind (fun o => liftG_run _ o s) rfl ?_
  refine quiet_of_run_bind (fun o => liftG_run _ o _) rfl ?_
  try simp only []
  split
  · rename_i h; exact absurd hw h
  refine quiet_of_run_bind (fun o => liftG_run _ o _) rfl ?_
  try simp only []
  split
  · rename_i h; exact absurd hf h
  semwalk (disch := first | rfl | trivial | exact quiet_of (by kwalk))

/-- **The end of an activation** (`actExit`) under no window: `misc`. -/
theorem access_actExit_quiet (s : StG (GMem pk)) (hw : s.mem.mem.wins.headD 0 = 0)
    (hf : s.mem.mem.fwins.headD 0 = 0) : QuietAt (LHeap.access (H := GMem pk) w .actExit) s := by
  have hg : @gAccess pk w _ .actExit = @gExit pk w := rfl
  rw [access_gmem, hg]
  unfold gOrdered
  exact OpsAt.bind (quiet_of_sigAt_nil (gRoots_sigAt' (Q := fun _ _ => True)
    (sigAt_of_ops (gExit_quiet s hw hf)))) fun _ _ _ _ _ =>
      OpsAt.bind (quiet_of (ordered_keeps _)) fun _ _ _ _ _ => OpsAt.pure _


/-! ### Signatures on every run (`SigE`): a store under a built-in's limits -/

/-- **Every run of `x` from `s` appends a signature `A` admits**, a faulting one too; `Q` of its
end on success. -/
def SigE (A : List LView → Prop) (Q : α → StG (GMem pk) → Prop) (x : MG (GMem pk) α)
    (s : StG (GMem pk)) : Prop :=
  ∀ o l r s₁, x.run o s = .ret l (r, s₁) → ∃ ops, s₁.mem.log = s.mem.log ++ ops ∧
    A (opsSig ops) ∧ ∀ v, r = .ok v → Q v s₁

theorem sigE_bind {A B C : List LView → Prop} {Q₁ : α → StG (GMem pk) → Prop}
    {Q₂ : β → StG (GMem pk) → Prop} {x : MG (GMem pk) α} {f : α → MG (GMem pk) β}
    {s : StG (GMem pk)} (hx : SigE A Q₁ x s) (hf : ∀ v s₁, Q₁ v s₁ → SigE B Q₂ (f v) s₁)
    (hA : ∀ a, A a → C a) (hAB : ∀ a b, A a → B b → C (a ++ b)) : SigE C Q₂ (x >>= f) s := by
  intro o l r s₂ h
  rw [SemM.run_bind] at h
  cases hxr : x.run o s with
  | div d => rw [hxr] at h; cases h
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hxr] at h
    obtain ⟨ops₁, hl₁, ha₁, hok₁⟩ := hx o l₁ r₁ s₁ hxr
    cases r₁ with
    | error e =>
      simp only [T.ret_bind] at h; cases h
      exact ⟨ops₁, hl₁, hA _ ha₁, fun _ h => by cases h⟩
    | ok v =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret h
      obtain ⟨ops₂, hl₂, hb₂, hok₂⟩ := hf v s₁ (hok₁ v rfl) o l₂ r s₂ h₂
      exact ⟨ops₁ ++ ops₂, by rw [hl₂, hl₁, List.append_assoc],
        by rw [opsSig_append]; exact hAB _ _ ha₁ hb₂, hok₂⟩

theorem sigE_of_sigAt_nil {Q : α → StG (GMem pk) → Prop} {x : MG (GMem pk) α}
    {s : StG (GMem pk)} (h : SigAt [] Q x s) : SigE (· = []) Q x s := fun o l r s₁ hr =>
  let ⟨ops, h1, h2, h3⟩ := h o l r s₁ hr
  ⟨ops, h1, List.prefix_nil.1 h2, fun v hv => (h3 v hv).2⟩

theorem sigE_mono {A A' : List LView → Prop} {Q Q' : α → StG (GMem pk) → Prop}
    {x : MG (GMem pk) α} {s : StG (GMem pk)} (h : SigE A Q x s) (hA : ∀ a, A a → A' a)
    (hQ : ∀ v s₁, Q v s₁ → Q' v s₁) : SigE A' Q' x s := fun o l r s₁ hr =>
  let ⟨ops, h1, h2, h3⟩ := h o l r s₁ hr
  ⟨ops, h1, hA _ h2, fun v hv => hQ v s₁ (h3 v hv)⟩

/-- A part with no view before one with a signature `P` admits (`P []`). -/
theorem sigE_nil_bind {P : List LView → Prop} (h0 : P []) {Q₁ : α → StG (GMem pk) → Prop}
    {Q : β → StG (GMem pk) → Prop} {x : MG (GMem pk) α} {f : α → MG (GMem pk) β}
    {s : StG (GMem pk)} (hx : SigAt [] Q₁ x s) (hf : ∀ v s₁, Q₁ v s₁ → SigE P Q (f v) s₁) :
    SigE P Q (x >>= f) s :=
  sigE_bind (sigE_of_sigAt_nil hx) hf (fun a ha => by rw [ha]; exact h0)
    (fun a b ha hb => by rw [ha]; exact hb)

theorem sigE_keep_bind {P : List LView → Prop} (h0 : P []) {Q : β → StG (GMem pk) → Prop}
    {x : MG (GMem pk) α} {f : α → MG (GMem pk) β} {s : StG (GMem pk)} (hx : KeepsA x s)
    (hf : ∀ v s₁, KA s s₁ → SigE P Q (f v) s₁) : SigE P Q (x >>= f) s :=
  sigE_nil_bind h0 (sigAt_of_ops hx) hf

/-- A part with no view after one with a signature `P` admits. -/
theorem sigE_bind_nil {P : List LView → Prop} {Q₁ : α → StG (GMem pk) → Prop}
    {Q : β → StG (GMem pk) → Prop} {x : MG (GMem pk) α} {f : α → MG (GMem pk) β}
    {s : StG (GMem pk)} (hx : SigE P Q₁ x s) (hf : ∀ v s₁, Q₁ v s₁ → SigAt [] Q (f v) s₁) :
    SigE P Q (x >>= f) s :=
  sigE_bind hx (fun v s₁ h => sigE_of_sigAt_nil (hf v s₁ h)) (fun _ h => h)
    (fun a b ha hb => by rw [hb, List.append_nil]; exact ha)

theorem sigE_of_run_bind {P : List LView → Prop} {Q : β → StG (GMem pk) → Prop}
    {x : MG (GMem pk) α} {f : α → MG (GMem pk) β} {s : StG (GMem pk)} {a : α}
    (hx : ∀ o, x.run o s = .ret [] (.ok a, s)) (hf : SigE P Q (f a) s) : SigE P Q (x >>= f) s := by
  intro o l r s₁ h
  rw [SemM.run_bind, hx o] at h
  simp only [T.ret_bind, T.prepend_nil] at h
  exact hf o l r s₁ h

theorem sigE_err_bind {P : List LView → Prop} (h0 : P []) {Q : β → StG (GMem pk) → Prop}
    {x : MG (GMem pk) α} {f : α → MG (GMem pk) β} {s : StG (GMem pk)}
    (hx : ∀ o, ∃ e, x.run o s = .ret [] (.error e, s)) : SigE P Q (x >>= f) s := by
  intro o l r s₁ h
  obtain ⟨e, he⟩ := hx o
  rw [SemM.run_bind, he] at h
  simp only [T.ret_bind] at h
  cases h
  exact ⟨[], (List.append_nil _).symm, h0, fun _ h => by cases h⟩

theorem sigE_tryCatch {P : List LView → Prop} {Q : α → StG (GMem pk) → Prop}
    {x : MG (GMem pk) α} {h : Outcome → MG (GMem pk) α} {s : StG (GMem pk)}
    (hx : SigE P Q x s) (hh : ∀ e s₁, SigAt [] Q (h e) s₁) : SigE P Q (tryCatch x h) s := by
  intro o l r s₂ hr
  rw [SemM.run_tryCatch] at hr
  cases hxr : x.run o s with
  | div d => rw [hxr] at hr; cases hr
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hxr] at hr
    obtain ⟨ops₁, hl₁, ha₁, hok₁⟩ := hx o l₁ r₁ s₁ hxr
    cases r₁ with
    | ok a =>
      simp only [T.ret_bind, T.prepend_ret] at hr
      cases hr
      exact ⟨ops₁, hl₁, ha₁, hok₁⟩
    | error e =>
      simp only [T.ret_bind] at hr
      obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret hr
      obtain ⟨ops₂, hl₂, hs₂, hok₂⟩ := hh e s₁ o l₂ r s₂ h₂
      refine ⟨ops₁ ++ ops₂, by rw [hl₂, hl₁, List.append_assoc], ?_, fun v hv => (hok₂ v hv).2⟩
      rw [opsSig_append, List.prefix_nil.1 hs₂, List.append_nil]; exact ha₁

/-- **Issuing a request in the next group** (`issueG_sigAt`), on every run. -/
theorem issueG_sigE {mk : Nat → BReq β} {W : Nat → List LView}
    (hW : ∀ g c, opsSig [BOp.of (mk g) c] = W g) (s : StG (GMem pk)) :
    SigE (· = W (grpOf (Concurrency.Tid.enc w.tid) s.mem.mem.grp))
      (fun _ s₁ => Ctr s₁ = Ctr1 s) (issueG pk mk) s := by
  intro o l r s₁ h
  unfold issueG issue grpNext at h
  cases h
  exact ⟨[_], rfl, hW _ _, fun _ _ => rfl⟩

theorem gRoots_sigE {P : List LView → Prop} {r : CReq β} {k : MG (GMem pk) β}
    {s : StG (GMem pk)} (hk : SigE P (fun _ s₁ => KN s s₁) k s) :
    SigE P (fun _ s₂ => KN s s₂) (@gRoots pk w β r k) s := by
  unfold gRoots
  refine sigE_of_run_bind (fun o => gGrp_run o s) ?_
  refine sigE_bind_nil hk fun v s₁ h₁ => ?_
  refine sigAt_of_run_bind (fun o => gGrp_run o s₁) ?_
  exact sigAt_mono (sigAt_of_ops (OpsAt.bind (gRootMarks_kn _ s₁) fun _ _ _ _ _ => OpsAt.pure _))
    fun _ s₂ h₂ => h₂.trans h₁

/-- **The store through `q`** (`access_store_sigN`), on every run: nothing or its bytes. -/
theorem access_store_sigE (sp : AccSpace) (t : Ty) (q : Ptr) (v : Val) (al : Nat)
    (ao : Option Atomic) (hn : t.storeSize ≤ 2 ^ 64) (s : StG (GMem pk)) :
    SigE (fun vs => vs = [] ∨ vs = accViews q t.storeSize true false (AccMode.ofAtomic ao)
        (grpOf (Concurrency.Tid.enc w.tid) (s.mem.mem.grp + 1))) (fun _ s₁ => KN s s₁)
      (LHeap.access (H := GMem pk) w (.store sp t (.val q) v al ao)) s := by
  have hg : @gAccess pk w _ (.store sp t (.val q) v al ao) =
      @gWriteChk pk w _ (.store sp t (.val q) v al ao) (.of q t) := rfl
  rw [access_gmem, hg]
  unfold gOrdered
  refine sigE_bind_nil (gRoots_sigE ?_) fun _ s₁ h₁ => sigAt_bind (sigAt_of_ops (ordered_keeps _))
    (fun _ s₂ h₂ => sigAt_pure' _ s₂ ((kn_of_KA h₂).trans h₁)) rfl
  unfold gWriteChk
  refine sigE_keep_bind (Or.inl rfl) getMem_keeps fun m₀ s₁ h₁ => ?_
  refine sigE_keep_bind (Or.inl rfl) (kAccess_store_keeps _ _ _ _ _ _ _) fun u s₂ h₂ => ?_
  refine sigE_keep_bind (Or.inl rfl) getMem_keeps fun m₁ s₃ h₃ => ?_
  refine sigE_nil_bind (Or.inl rfl) (gLiveCheck_sig _ _ _ (fun _ => rfl) s₃) fun _ s₄ h₄ => ?_
  refine sigE_keep_bind (Or.inl rfl) gRd_keeps fun rd s₅ h₅ => ?_
  simp only [CReq.labelsIn, List.forIn_cons, List.forIn_nil]
  have hg5 : s₅.mem.mem.grp = s.mem.mem.grp + 1 := by
    have a := congrArg Prod.fst h₅.1; have b := congrArg Prod.fst h₄
    have c := congrArg Prod.fst h₃.1; have d := congrArg Prod.fst h₂.1
    have e := congrArg Prod.fst h₁.1
    simp only at a b c d e; omega
  have hk5 : KN s s₅ := (kn_of_KA h₅).trans ((kn_of_ctr1 h₄).trans ((kn_of_KA h₃).trans
    ((kn_of_KA h₂).trans (kn_of_KA h₁))))
  rw [← hg5]
  have hx : q.off.toNat + t.storeSize ≤ recBase := by
    have := q.off.isLt; simp only [recBase]; omega
  refine sigE_bind_nil (Q₁ := fun _ s₈ => KN s s₈) ?_ fun _ s₈ h₈ => sigAt_pure' _ s₈ h₈
  refine sigE_bind_nil (Q₁ := fun r s₇ => r = ForInStep.yield PUnit.unit ∧ Ctr s₇ = Ctr1 s₅) ?_
    fun r s₇ h₇ => ?_
  · exact sigE_bind_nil (sigE_mono (issueG_sigE
      (mk := fun g => BReq.write (AccMode.ofAtomic ao) g (AccLoc.of q t)
        (m₁.readBytes q.blk q.off.toNat t.storeSize))
      (W := fun g => accViews q t.storeSize true false (AccMode.ofAtomic ao) g)
      (fun g c => opsSig_write _ _ _ _ _ hx) s₅) (fun _ h => Or.inr h) fun _ _ h => h)
      fun _ s₆ h₆ => sigAt_pure' _ s₆ ⟨rfl, h₆⟩
  · obtain ⟨rfl, h₇⟩ := h₇
    exact sigAt_pure' PUnit.unit s₇ ((kn_of_ctr1 h₇).trans hk5)

@[semwalk] theorem decl?_keeps (m : Module) (d : DeclId) (s : StG (GMem pk)) :
    KeepsA (Module.decl? (H := GMem pk) m d) s := by unfold Module.decl?; kwalk
@[semwalk] theorem threadId?_keeps (n : Tid) (s : StG (GMem pk)) :
    KeepsA (threadId? (H := GMem pk) n) s := by unfold threadId?; kwalk
@[semwalk] theorem poisonParam_keeps (a : ParamAttrs) (u : Bool) (x : Option Val)
    (s : StG (GMem pk)) : KeepsA (@poisonParam (GMem pk) _ w a u x) s := by
  unfold poisonParam
  have hg : @gAccess pk w _ (.poisonParam a u x) = unsupported _ := rfl
  rw [access_gmem, hg]
  unfold gOrdered gRoots
  refine OpsAt.bind (OpsAt.bind ?_ fun _ _ _ _ _ =>
    OpsAt.bind (unsupported_ops _) fun _ _ _ _ h => by cases h) fun _ _ _ _ _ =>
      OpsAt.bind (ordered_keeps _) fun _ _ _ _ _ => OpsAt.pure _
  unfold gGrp; kwalk
@[semwalk] theorem exitParams_keeps (u : Bool) (arg : Nat → Option Val) :
    ∀ (as : List ParamAttrs) (i : Nat) (s : StG (GMem pk)),
      KeepsA (@exitParams (GMem pk) _ w false u arg as i) s
  | [], _, s => by unfold exitParams; kwalk
  | a :: as, i, s => by
    have ih := exitParams_keeps u arg as (i + 1)
    unfold exitParams
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    semwalk (disch := first | rfl | trivial | exact ⟨rfl, rfl⟩ | exact ih _)
@[semwalk] theorem builtinResult_keeps (e : EnvFrame) (dc : Decl) (args : List Val) (v : Val)
    (s : StG (GMem pk)) : KeepsA (builtinResult (H := GMem pk) e dc args v) s := by
  unfold builtinResult; kwalk

/-- The signatures of a store of `n` bytes in group `g`: nothing, or the bytes of some `q`. -/
abbrev StP (n g : Nat) (vs : List LView) : Prop :=
  vs = [] ∨ ∃ q, vs = accViews q n true false .na g

/-- **A plain store through any pointer**, on every run. -/
theorem access_store_any_sigE (pp : PPtr) (ty : Ty) (v : Val) (al : Nat)
    (hn : ty.storeSize ≤ 2 ^ 64) (s : StG (GMem pk)) :
    SigE (StP ty.storeSize (grpOf (Concurrency.Tid.enc w.tid) (s.mem.mem.grp + 1)))
      (fun _ s₁ => KN s s₁) (LHeap.access (H := GMem pk) w (.store {} ty pp v al none)) s := by
  cases pp
  case val q =>
    exact sigE_mono (access_store_sigE {} ty q v al none hn s)
      (fun vs h => h.elim Or.inl fun h => Or.inr ⟨q, h⟩) fun _ _ h => h
  all_goals
    refine sigE_mono (sigE_of_sigAt_nil (sigAt_of_ops (R := KA) ?_)) (fun vs h => Or.inl h)
      fun _ _ h => kn_of_KA h
    rw [access_gmem]
    unfold gOrdered
    refine OpsAt.bind (gRoots_keeps (fun _ _ => by simp [CReq.rootMarks, PPtr.argRoots]) ?_)
      fun _ _ _ _ _ => OpsAt.bind (ordered_keeps _) fun _ _ _ _ _ => OpsAt.pure _
    show KeepsA (@gWrite pk w _ (.store {} ty _ v al none)) s
    unfold gWrite
    simp only [CReq.labelsIn, List.forIn_nil]
    exact OpsAt.bind getMem_keeps fun _ _ _ s₁ _ =>
      OpsAt.bind (kAccess_store_keeps _ _ _ _ _ _ s₁) fun _ _ _ _ _ => by kwalk

/-- **A library function's store through its argument** (`storeArg`), any argument. -/
theorem storeArg_sigE (t : Val) (ty : Ty) (v : Val) (al : Nat) (hn : ty.storeSize ≤ 2 ^ 64)
    (s : StG (GMem pk)) :
    SigE (StP ty.storeSize (grpOf (Concurrency.Tid.enc w.tid) (s.mem.mem.grp + 1)))
      (fun _ s₁ => KN s s₁) (storeArg (H := GMem pk) t ty v al) s := by
  unfold storeArg
  refine sigE_keep_bind (Or.inl rfl) (Val.asPtr_keeps _) fun pp s₁ h₁ => ?_
  refine sigE_keep_bind (Or.inl rfl) ?_ fun x s₂ h₂ => ?_
  · kwalk
  try simp only []
  split
  · exact sigE_mono (access_store_any_sigE pp ty v al hn s₂)
      (by rw [grp_of_KA h₂, grp_of_KA h₁]; exact fun _ h => h)
      fun _ _ h => h.trans ((kn_of_KA h₂).trans (kn_of_KA h₁))
  · refine sigE_keep_bind (Or.inl rfl) (checkEffect_keeps _ _ _ _) fun _ s₃ h₃ => ?_
    exact sigE_mono (access_store_any_sigE pp ty v al hn s₃)
      (by rw [grp_of_KA h₃, grp_of_KA h₂, grp_of_KA h₁]; exact fun _ h => h)
      fun _ _ h => h.trans ((kn_of_KA h₃).trans ((kn_of_KA h₂).trans (kn_of_KA h₁)))

/-- **A store under a built-in's limits** (`withLimits`): the entry (a group of its own when
`nofree`), the store, the exit (no window: the entry pushed `0`). -/
theorem withLimits_sigE (e : EnvFrame) (t : Val) (ty : Ty) (v : Val) (al : Nat)
    (hn : ty.storeSize ≤ 2 ^ 64) (s : StG (GMem pk)) :
    SigE (StP ty.storeSize (grpOf (Concurrency.Tid.enc w.tid)
        (s.mem.mem.grp + (if e.attrs.nofree then 2 else 1)))) (fun _ _ => True)
      (withLimits (H := GMem pk) e (storeArg t ty v al)) s := by
  unfold withLimits
  refine sigE_nil_bind (Or.inl rfl) (access_actMark_sig e.attrs.nofree s) fun mark s₁ h₁ => ?_
  refine sigE_keep_bind (Or.inl rfl) ?_ fun _ s₂ h₂ => ?_
  · kwalk
  have heq : s.mem.mem.grp + (if e.attrs.nofree then 2 else 1) = s₂.mem.mem.grp + 1 := by
    rw [grp_of_KA h₂, h₁.1]; cases e.attrs.nofree <;> rfl
  rw [heq]
  refine sigE_bind_nil (storeArg_sigE t ty v al hn s₂) fun r s₃ h₃ => ?_
  have hw : s₃.mem.mem.wins.headD 0 = 0 := by
    rw [show s₃.mem.mem.wins = s₂.mem.mem.wins from congrArg (fun c => c.2.2) h₃,
      show s₂.mem.mem.wins = s₁.mem.mem.wins from congrArg (fun c => c.2.2.2) h₂.1]
    exact h₁.2.1
  have hf : s₃.mem.mem.fwins.headD 0 = 0 := by
    rw [show s₃.mem.mem.fwins = s₂.mem.mem.fwins from congrArg (fun c => c.2.1) h₃,
      show s₂.mem.mem.fwins = s₁.mem.mem.fwins from congrArg (fun c => c.2.2.1) h₂.1]
    exact h₁.2.2
  refine sigAt_of_ops (R := fun _ _ => True) ?_
  simp only [exitLimits, Bool.false_eq_true, ↓reduceIte]
  exact OpsAt.bind (OpsAt.bind (access_actExit_quiet s₃ hw hf) fun _ _ _ _ _ =>
    OpsAt.modify rfl trivial) fun _ _ _ _ _ => OpsAt.pure _

/-- **A failing `pthread_create`'s write** (`failedStore`): nothing, or the store (a failed
store is caught: nothing, or the whole store when the exit fails after it). -/
theorem failedStore_sigE (e : EnvFrame) (dc : Decl) (p : Val) (s : StG (GMem pk)) :
    SigE (StP 8 (grpOf (Concurrency.Tid.enc w.tid)
        (s.mem.mem.grp + (if e.attrs.nofree then 2 else 1)))) (fun _ _ => True)
      (failedStore (H := GMem pk) e dc p) s := by
  unfold failedStore
  refine sigE_keep_bind (Or.inl rfl) chooseInt_keeps fun x s₁ h₁ => ?_
  rw [← grp_of_KA h₁]
  have hW := withLimits_sigE (w := w) e p (.int 64) (syncI64 (BitVec.ofNat 64 x)) 8 (by decide) s₁
  generalize (s₁.mem.mem.grp + if e.attrs.nofree = true then 2 else 1) = G at hW ⊢
  split
  · exact sigE_mono (sigE_of_sigAt_nil (sigAt_pure' (Q := fun _ _ => True) _ s₁ trivial))
      (fun _ h => Or.inl h) fun _ _ h => h
  · refine sigE_tryCatch ?_ fun _ s₂ => sigAt_pure' (Q := fun _ _ => True) _ s₂ trivial
    exact sigE_bind_nil hW fun _ s₂ _ => sigAt_pure' (Q := fun _ _ => True) _ s₂ trivial

/-- The end of an answer (`answerStep`): its result checked (`builtinResult`), an `unsupported`
answer raised or a continuation. -/
macro "arest" : tactic => `(tactic| (
  repeat (refine sigAt_of_run_bind (fun _ => rfl) ?_)
  refine sigAt_keep_bind (builtinResult_keeps _ _ _ _ _) fun _ _ _ => ?_
  try simp only []
  first
    | exact sigAt_pure' _ _ ⟨_, rfl⟩
    | exact sigAt_of_run_bind (fun _ => rfl) (sigAt_pure' _ _ ⟨_, rfl⟩)
    | (split <;> first
        | exact sigAt_err_bind fun _ => ⟨_, rfl⟩
        | exact sigAt_of_run_bind (fun _ => rfl) (sigAt_pure' _ _ ⟨_, rfl⟩)
        | exact sigAt_pure' _ _ ⟨_, rfl⟩)))

/-- **The answer of a thread-library call** (`answerStep`), any answer, any arguments: nothing, or
one plain store of 8 bytes through some pointer, in the group after the liveness read's (and after
the entry fence of a `nofree` call); its end is a continuation. -/
theorem answer_sigE (m : Module) (a : ThreadAnswer) (e : EnvFrame) (st' : List CallFrame)
    (s : StG (GMem pk)) :
    SigE (StP 8 (grpOf (Concurrency.Tid.enc w.tid)
        (s.mem.mem.grp + (if e.attrs.nofree then 2 else 1))))
      (fun nx _ => ∃ c, nx = Next.cont c) (answerStep (H := GMem pk) m a e st') s := by
  unfold answerStep
  refine sigE_keep_bind (Or.inl rfl) (decl?_keeps _ _ s) fun dc s₁ h₁ => ?_
  rw [← grp_of_KA h₁]
  generalize hG : (s₁.mem.mem.grp + if e.attrs.nofree = true then 2 else 1) = G
  try simp only []
  split
  · refine sigE_keep_bind ?_ (threadId?_keeps _ _) fun tid s₂ h₂ => ?_
    · exact Or.inl rfl
    exact sigE_bind_nil (sigE_mono (withLimits_sigE (w := w) e _ (.int 64) tid 8 (by decide) s₂)
      (by rw [grp_of_KA h₂, hG]; exact fun _ h => h) fun _ _ h => h) fun _ s₃ _ => by arest
  · exact sigE_bind_nil (sigE_mono (failedStore_sigE (w := w) e dc _ s₁)
      (by rw [hG]; exact fun _ h => h) fun _ _ h => h) fun _ s₃ _ => by arest
  · refine sigE_keep_bind ?_ ?_ fun _ s₂ h₂ => ?_
    · exact Or.inl rfl
    · unfold joinDone; kwalk
    refine sigE_keep_bind ?_ ?_ fun null s₃ h₃ => ?_
    · exact Or.inl rfl
    · unfold joinedChecks; kwalk
    split
    · refine sigE_of_run_bind (fun _ => rfl) ?_
      split
      · exact sigE_mono (sigE_of_sigAt_nil (by arest)) (fun _ h => Or.inl h) fun _ _ h => h
      · exact sigE_bind_nil (sigE_mono (withLimits_sigE (w := w) e _ .ptr _ 8 (by decide) s₃)
          (by rw [grp_of_KA h₃, grp_of_KA h₂, hG]; exact fun _ h => h) fun _ _ h => h)
          fun _ s₅ _ => by arest
    · exact sigE_err_bind (Or.inl rfl) fun _ => ⟨_, rfl⟩
  · exact sigE_err_bind (Or.inl rfl) fun _ => ⟨_, rfl⟩


/-! ### The answers through a given pointer -/

/-- The signatures of a store of `n` bytes through `q` in group `g`: nothing, or its bytes. -/
abbrev StV (q : Ptr) (n g : Nat) (vs : List LView) : Prop :=
  vs = [] ∨ vs = accViews q n true false .na g

theorem storeArg_sigE_val (q : Ptr) (ty : Ty) (v : Val) (al : Nat) (hn : ty.storeSize ≤ 2 ^ 64)
    (s : StG (GMem pk)) :
    SigE (StV q ty.storeSize (grpOf (Concurrency.Tid.enc w.tid) (s.mem.mem.grp + 1)))
      (fun _ s₁ => KN s s₁) (storeArg (H := GMem pk) (.ptr (.val q)) ty v al) s := by
  unfold storeArg
  refine sigE_of_run_bind (fun _ => rfl) ?_
  refine sigE_keep_bind (Or.inl rfl) ?_ fun x s₂ h₂ => ?_
  · kwalk
  try simp only []
  rw [← grp_of_KA h₂]
  split
  · exact sigE_mono (access_store_sigE {} ty q v al none hn s₂) (fun _ h => h)
      fun _ _ h => h.trans (kn_of_KA h₂)
  · refine sigE_keep_bind (Or.inl rfl) (checkEffect_keeps _ _ _ _) fun _ s₃ h₃ => ?_
    rw [← grp_of_KA h₃]
    exact sigE_mono (access_store_sigE {} ty q v al none hn s₃) (fun _ h => h)
      fun _ _ h => h.trans ((kn_of_KA h₃).trans (kn_of_KA h₂))

theorem storeArg_sig (q : Ptr) (ty : Ty) (v : Val) (al : Nat) (hn : ty.storeSize ≤ 2 ^ 64)
    (s : StG (GMem pk)) :
    SigAt (accViews q ty.storeSize true false .na
        (grpOf (Concurrency.Tid.enc w.tid) (s.mem.mem.grp + 1))) (fun _ s₁ => KN s s₁)
      (storeArg (H := GMem pk) (.ptr (.val q)) ty v al) s := by
  unfold storeArg
  refine sigAt_of_run_bind (fun _ => rfl) ?_
  refine sigAt_keep_bind ?_ fun x s₂ h₂ => ?_
  · kwalk
  try simp only []
  rw [← grp_of_KA h₂]
  split
  · exact sigAt_mono (access_store_sigN {} ty q v al none hn s₂) fun _ _ h => h.trans (kn_of_KA h₂)
  · refine sigAt_keep_bind (checkEffect_keeps _ _ _ _) fun _ s₃ h₃ => ?_
    rw [← grp_of_KA h₃]
    exact sigAt_mono (access_store_sigN {} ty q v al none hn s₃)
      fun _ _ h => h.trans ((kn_of_KA h₃).trans (kn_of_KA h₂))

theorem withLimits_sigE_val (e : EnvFrame) (q : Ptr) (ty : Ty) (v : Val) (al : Nat)
    (hn : ty.storeSize ≤ 2 ^ 64) (s : StG (GMem pk)) :
    SigE (StV q ty.storeSize (grpOf (Concurrency.Tid.enc w.tid)
        (s.mem.mem.grp + (if e.attrs.nofree then 2 else 1)))) (fun _ _ => True)
      (withLimits (H := GMem pk) e (storeArg (.ptr (.val q)) ty v al)) s := by
  unfold withLimits
  refine sigE_nil_bind (Or.inl rfl) (access_actMark_sig e.attrs.nofree s) fun mark s₁ h₁ => ?_
  refine sigE_keep_bind (Or.inl rfl) ?_ fun _ s₂ h₂ => ?_
  · kwalk
  have heq : s.mem.mem.grp + (if e.attrs.nofree then 2 else 1) = s₂.mem.mem.grp + 1 := by
    rw [grp_of_KA h₂, h₁.1]; cases e.attrs.nofree <;> rfl
  rw [heq]
  refine sigE_bind_nil (storeArg_sigE_val q ty v al hn s₂) fun r s₃ h₃ => ?_
  have hw : s₃.mem.mem.wins.headD 0 = 0 := by
    rw [show s₃.mem.mem.wins = s₂.mem.mem.wins from congrArg (fun c => c.2.2) h₃,
      show s₂.mem.mem.wins = s₁.mem.mem.wins from congrArg (fun c => c.2.2.2) h₂.1]
    exact h₁.2.1
  have hf : s₃.mem.mem.fwins.headD 0 = 0 := by
    rw [show s₃.mem.mem.fwins = s₂.mem.mem.fwins from congrArg (fun c => c.2.1) h₃,
      show s₂.mem.mem.fwins = s₁.mem.mem.fwins from congrArg (fun c => c.2.2.1) h₂.1]
    exact h₁.2.2
  refine sigAt_of_ops (R := fun _ _ => True) ?_
  simp only [exitLimits, Bool.false_eq_true, ↓reduceIte]
  exact OpsAt.bind (OpsAt.bind (access_actExit_quiet s₃ hw hf) fun _ _ _ _ _ =>
    OpsAt.modify rfl trivial) fun _ _ _ _ _ => OpsAt.pure _


theorem withLimits_store_sig (e : EnvFrame) (q : Ptr) (ty : Ty) (v : Val) (al : Nat)
    (hn : ty.storeSize ≤ 2 ^ 64) (s : StG (GMem pk)) :
    SigAt (accViews q ty.storeSize true false .na (grpOf (Concurrency.Tid.enc w.tid)
        (s.mem.mem.grp + (if e.attrs.nofree then 2 else 1)))) (fun _ _ => True)
      (withLimits (H := GMem pk) e (storeArg (.ptr (.val q)) ty v al)) s := by
  unfold withLimits
  refine sigAt_bind (access_actMark_sig e.attrs.nofree s) (fun mark s₁ h₁ => ?_) (List.nil_append _)
  refine sigAt_keep_bind ?_ fun _ s₂ h₂ => ?_
  · kwalk
  have heq : s.mem.mem.grp + (if e.attrs.nofree then 2 else 1) = s₂.mem.mem.grp + 1 := by
    rw [grp_of_KA h₂, h₁.1]; cases e.attrs.nofree <;> rfl
  rw [heq]
  refine sigAt_bind (storeArg_sig q ty v al hn s₂) (fun r s₃ h₃ => ?_) (List.append_nil _)
  have hw : s₃.mem.mem.wins.headD 0 = 0 := by
    rw [show s₃.mem.mem.wins = s₂.mem.mem.wins from congrArg (fun c => c.2.2) h₃,
      show s₂.mem.mem.wins = s₁.mem.mem.wins from congrArg (fun c => c.2.2.2) h₂.1]
    exact h₁.2.1
  have hf : s₃.mem.mem.fwins.headD 0 = 0 := by
    rw [show s₃.mem.mem.fwins = s₂.mem.mem.fwins from congrArg (fun c => c.2.1) h₃,
      show s₂.mem.mem.fwins = s₁.mem.mem.fwins from congrArg (fun c => c.2.2.1) h₂.1]
    exact h₁.2.2
  refine sigAt_of_ops (R := fun _ _ => True) ?_
  simp only [exitLimits, Bool.false_eq_true, ↓reduceIte]
  exact OpsAt.bind (OpsAt.bind (access_actExit_quiet s₃ hw hf) fun _ _ _ _ _ =>
    OpsAt.modify rfl trivial) fun _ _ _ _ _ => OpsAt.pure _


theorem failedStore_sigE_val (e : EnvFrame) (dc : Decl) (q : Ptr) (s : StG (GMem pk)) :
    SigE (StV q 8 (grpOf (Concurrency.Tid.enc w.tid)
        (s.mem.mem.grp + (if e.attrs.nofree then 2 else 1)))) (fun _ _ => True)
      (failedStore (H := GMem pk) e dc (.ptr (.val q))) s := by
  unfold failedStore
  refine sigE_keep_bind (Or.inl rfl) chooseInt_keeps fun x s₁ h₁ => ?_
  rw [← grp_of_KA h₁]
  have hW := withLimits_sigE_val (w := w) e q (.int 64) (syncI64 (BitVec.ofNat 64 x)) 8 (by decide) s₁
  generalize (s₁.mem.mem.grp + if e.attrs.nofree = true then 2 else 1) = G at hW ⊢
  split
  · exact sigE_mono (sigE_of_sigAt_nil (sigAt_pure' (Q := fun _ _ => True) _ s₁ trivial))
      (fun _ h => Or.inl h) fun _ _ h => h
  · refine sigE_tryCatch ?_ fun _ s₂ => sigAt_pure' (Q := fun _ _ => True) _ s₂ trivial
    exact sigE_bind_nil hW fun _ s₂ _ => sigAt_pure' (Q := fun _ _ => True) _ s₂ trivial

/-- **`pthread_create`'s answer, created, through `q`**: the store of the child's id. -/
theorem answer_created_val (m : Module) (n : Tid) (e : EnvFrame) (st' : List CallFrame) (q : Ptr)
    (rest : List Val) (ha : e.args = .ptr (.val q) :: rest) (s : StG (GMem pk)) :
    SigAt (accViews q 8 true false .na (grpOf (Concurrency.Tid.enc w.tid)
        (s.mem.mem.grp + (if e.attrs.nofree then 2 else 1))))
      (fun nx _ => ∃ c, nx = Next.cont c) (answerStep (H := GMem pk) m (.created n) e st') s := by
  unfold answerStep
  refine sigAt_keep_bind (decl?_keeps _ _ s) fun dc s₁ h₁ => ?_
  rw [← grp_of_KA h₁]
  generalize hG : (s₁.mem.mem.grp + if e.attrs.nofree = true then 2 else 1) = G
  simp only [ha]
  refine sigAt_keep_bind (threadId?_keeps _ _) fun tid s₂ h₂ => ?_
  have hW := withLimits_store_sig (w := w) e q (.int 64) tid 8 (by decide) s₂
  rw [grp_of_KA h₂, hG] at hW
  exact sigAt_bind hW (fun _ s₃ _ => by arest) (List.append_nil _)

/-- **`pthread_create`'s answer, failed, through `q`**: nothing, or the store. -/
theorem answer_failed_val (m : Module) (e : EnvFrame) (st' : List CallFrame) (q : Ptr)
    (rest : List Val) (ha : e.args = .ptr (.val q) :: rest) (s : StG (GMem pk)) :
    SigE (StV q 8 (grpOf (Concurrency.Tid.enc w.tid)
        (s.mem.mem.grp + (if e.attrs.nofree then 2 else 1))))
      (fun nx _ => ∃ c, nx = Next.cont c) (answerStep (H := GMem pk) m .failed e st') s := by
  unfold answerStep
  refine sigE_keep_bind (Or.inl rfl) (decl?_keeps _ _ s) fun dc s₁ h₁ => ?_
  rw [← grp_of_KA h₁]
  generalize hG : (s₁.mem.mem.grp + if e.attrs.nofree = true then 2 else 1) = G
  simp only [ha]
  have hW := failedStore_sigE_val (w := w) e dc q s₁
  rw [hG] at hW
  exact sigE_bind_nil hW fun _ s₃ _ => by arest


theorem sigAt_err {V : List LView} {Q : α → StG (GMem pk) → Prop} {x : MG (GMem pk) α}
    {s : StG (GMem pk)} (hx : ∀ o, ∃ e, x.run o s = .ret [] (.error e, s)) : SigAt V Q x s := by
  intro o l r s₁ h
  obtain ⟨e, he⟩ := hx o
  rw [he] at h
  cases h
  exact ⟨[], (List.append_nil _).symm, List.nil_prefix, fun _ h => by cases h⟩

/-- **`pthread_join`'s checks** through `q`: nothing appended; whether `q` is null. -/
theorem joinedChecks_val (e : EnvFrame) (dc : Decl) (q : Ptr) (s : StG (GMem pk)) :
    SigAt [] (fun nl s₁ => nl = (q == Ptr.null) ∧ KA s s₁)
      (joinedChecks (H := GMem pk) e dc (.ptr (.val q))) s := by
  unfold joinedChecks
  refine sigAt_keep_bind ?_ fun _ s₁ h₁ => ?_
  · kwalk
  try simp only []
  split
  · first
    | exact sigAt_err_bind fun _ => ⟨_, rfl⟩
    | exact sigAt_err fun _ => ⟨_, rfl⟩
  refine sigAt_keep_bind ?_ fun _ s₂ h₂ => ?_
  · kwalk
  try simp only []
  split
  · first
    | exact sigAt_err_bind fun _ => ⟨_, rfl⟩
    | exact sigAt_err fun _ => ⟨_, rfl⟩
  first
    | refine sigAt_of_run_bind (fun _ => rfl) ?_
    | skip
  try simp only []
  split
  all_goals first
    | exact sigAt_pure' _ _ ⟨rfl, OpsAt.Pre.trans h₁ h₂⟩
    | exact sigAt_of_run_bind (fun _ => rfl) (sigAt_pure' _ _ ⟨rfl, OpsAt.Pre.trans h₁ h₂⟩)
    | exact sigAt_err_bind fun _ => ⟨_, rfl⟩
    | exact sigAt_err fun _ => ⟨_, rfl⟩

/-- **`pthread_join`'s answer through `q`**: nothing when `q` is null, else the store. -/
theorem answer_joined_val (m : Module) (r : Ret) (e : EnvFrame) (st' : List CallFrame) (t₀ : Val)
    (q : Ptr) (ha : e.args = [t₀, .ptr (.val q)]) (s : StG (GMem pk)) :
    SigAt (if q = Ptr.null then [] else accViews q 8 true false .na (grpOf
        (Concurrency.Tid.enc w.tid) (s.mem.mem.grp + (if e.attrs.nofree then 2 else 1))))
      (fun nx _ => ∃ c, nx = Next.cont c) (answerStep (H := GMem pk) m (.joined r) e st') s := by
  unfold answerStep
  refine sigAt_keep_bind (decl?_keeps _ _ s) fun dc s₁ h₁ => ?_
  rw [← grp_of_KA h₁]
  generalize hG : (s₁.mem.mem.grp + if e.attrs.nofree = true then 2 else 1) = G
  simp only [ha]
  refine sigAt_keep_bind ?_ fun _ s₂ h₂ => ?_
  · unfold joinDone; kwalk
  refine sigAt_bind (joinedChecks_val e dc q s₂) (fun null s₃ h₃ => ?_) (List.nil_append _)
  obtain ⟨rfl, h₃⟩ := h₃
  cases r with
  | unwind x =>
    try simp only []
    first
      | exact sigAt_err_bind fun _ => ⟨_, rfl⟩
      | exact sigAt_err fun _ => ⟨_, rfl⟩
  | ret v =>
    try simp only []
    by_cases hq : q = Ptr.null
    · subst hq
      simp only [beq_self_eq_true, ↓reduceIte]
      arest
    · have hW := withLimits_store_sig (w := w) e q .ptr v 8 (by decide) s₃
      rw [grp_of_KA h₃, grp_of_KA h₂, hG] at hW
      simp only [hq, beq_iff_eq, ↓reduceIte]
      repeat (refine sigAt_of_run_bind (fun _ => rfl) ?_)
      exact sigAt_bind hW (fun _ s₄ _ => by arest) (List.append_nil _)

end Acc

end Acc

variable {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
  (obs : Event → Option O)

/-- A summary on every run whose end is a continuation, as a step body's. -/
theorem Acc.nxSigP_of_sigE {pick : Pick} {i n : Tid} {P : List LView → Prop}
    {x : MG (GMem pick) (NxG pick)} {s : StG (GMem pick)}
    (h : Acc.SigE P (fun nx _ => ∃ c, nx = Next.cont c) x s) :
    NxSigP sm race obs (i := i) n P x s := by
  intro o l r s₁ hr
  obtain ⟨ops, h1, h2, h3⟩ := h o l r s₁ hr
  refine ⟨ops, h1, ⟨_, h2, List.prefix_refl _⟩, fun nx hnx _ => ?_⟩
  obtain ⟨c, rfl⟩ := h3 nx hnx
  show P (opsSig ops ++ [])
  rw [List.append_nil]; exact h2

/-- An exact summary whose end is a continuation, as a step body's. -/
theorem Acc.nxSigP_of_sigAt {pick : Pick} {i n : Tid} {V : List LView}
    {x : MG (GMem pick) (NxG pick)} {s : StG (GMem pick)}
    (h : SigAt V (fun nx _ => ∃ c, nx = Next.cont c) x s) :
    NxSigP sm race obs (i := i) n (· ∈ [V]) x s := by
  intro o l r s₁ hr
  obtain ⟨ops, h1, h2, h3⟩ := h o l r s₁ hr
  refine ⟨ops, h1, ⟨V, List.mem_singleton_self _, h2⟩, fun nx hnx _ => ?_⟩
  obtain ⟨he, c, rfl⟩ := h3 nx hnx
  show opsSig ops ++ [] ∈ [V]
  rw [List.append_nil, he]; exact List.mem_singleton_self _

section Kinds
variable {pick : Pick} {m : Module} {i : Tid} {th : ThrG pick} {fr : FnFrame}
  {st : List CallFrame}

/-- **`load`** of a scalar through `q` (rootless): its bytes read at its mode, in the group after
the liveness read's. -/
theorem sig_load {t : Ty} {p : Opd} {al : Nat} {md : ValMd} {ao : Option Atomic} {sp : AccSpace}
    {q : Ptr} (hsp : m.spawns = true) (hat : AtFrame th fr st)
    (hi : InstAt m fr (.load t p al false md ao sp)) (hn : t.storeSize ≤ 2 ^ 64)
    (hq : OpdPtr th fr p q) :
    MoveSig sm race obs pick m i th
      [accViews q t.storeSize false false (AccMode.ofAtomic ao) (grpAt i th 1)] := by
  refine moveSigP_of_step sm race obs hat (stepSigP_of_tstepT sm race obs hsp fun x =>
    nxSigP_mach sm race obs ⟨_, List.mem_singleton_self _⟩ rfl ?_)
  exact SigP.mono (SigP.of_sigAt (Acc.sigAt_map (Acc.fnStep_load_sig _ hi hq hn)))
    fun vs h => by subst h; exact List.mem_singleton.2 rfl

/-- **`store`** of a scalar through `q` (rootless): its bytes written at its mode, in the group
after the liveness read's. -/
theorem sig_store {t : Ty} {v p : Opd} {al : Nat} {ao : Option Atomic} {sp : AccSpace} {q : Ptr}
    (hsp : m.spawns = true) (hat : AtFrame th fr st)
    (hi : InstAt m fr (.store t v p al false ao sp)) (hn : t.storeSize ≤ 2 ^ 64)
    (hq : OpdPtr th fr p q) :
    MoveSig sm race obs pick m i th
      [accViews q t.storeSize true false (AccMode.ofAtomic ao) (grpAt i th 1)] := by
  refine moveSigP_of_step sm race obs hat (stepSigP_of_tstepT sm race obs hsp fun x =>
    nxSigP_mach sm race obs ⟨_, List.mem_singleton_self _⟩ rfl ?_)
  exact SigP.mono (SigP.of_sigAt (Acc.sigAt_map (Acc.fnStep_store_sig _ hi hq hn)))
    fun vs h => by subst h; exact List.mem_singleton.2 rfl

/-- **`atomicrmw`** through `q` (rootless): its bytes updated at its ordering, in the group after
the liveness read's; a faulting one may have read them at its failure mode instead (the update
function gave no bytes: `gRmw`'s `wf`). -/
theorem sig_rmw {op : RmwOp} {t : Ty} {p v : Opd} {al : Nat} {a : Atomic} {sp : AccSpace}
    {q : Ptr} (hsp : m.spawns = true) (hat : AtFrame th fr st)
    (hi : InstAt m fr (.atomicrmw op t p v al false a sp)) (hn : t.storeSize ≤ 2 ^ 64)
    (hq : OpdPtr th fr p q) :
    MoveSig sm race obs pick m i th
      [accViews q t.storeSize true true (.atom a.ord a.scope) (grpAt i th 1),
       accViews q t.storeSize false false (.atom a.ord a.scope) (grpAt i th 1)] := by
  refine moveSigP_of_step sm race obs hat (stepSigP_of_tstepT sm race obs hsp fun x =>
    nxSigP_mach sm race obs ⟨_, List.mem_cons_self⟩ rfl ?_)
  exact Acc.sigP_map (Acc.fnStep_rmw_sigP _ hi hq hn)

/-- **`load`**, any pointer operand: nothing, or the bytes of some `q` read at its mode, in the
group after the liveness read's (a pointer that is no `.val q` runs the heap's own code alone). -/
theorem sig_load_any {t : Ty} {p : Opd} {al : Nat} {md : ValMd} {ao : Option Atomic}
    {sp : AccSpace} (hsp : m.spawns = true) (hat : AtFrame th fr st)
    (hi : InstAt m fr (.load t p al false md ao sp)) (hn : t.storeSize ≤ 2 ^ 64) :
    MoveSigP sm race obs pick m i th fun vs => vs = [] ∨
      ∃ q, vs = accViews q t.storeSize false false (AccMode.ofAtomic ao) (grpAt i th 1) := by
  refine moveSigP_of_step sm race obs hat (stepSigP_of_tstepT sm race obs hsp fun x =>
    nxSigP_mach sm race obs ⟨[], Or.inl rfl⟩ rfl ?_)
  exact Acc.sigP_map (Acc.fnStep_load_any _ hi hn)

/-- **`store`**, any pointer operand. -/
theorem sig_store_any {t : Ty} {v p : Opd} {al : Nat} {ao : Option Atomic} {sp : AccSpace}
    (hsp : m.spawns = true) (hat : AtFrame th fr st)
    (hi : InstAt m fr (.store t v p al false ao sp)) (hn : t.storeSize ≤ 2 ^ 64) :
    MoveSigP sm race obs pick m i th fun vs => vs = [] ∨
      ∃ q, vs = accViews q t.storeSize true false (AccMode.ofAtomic ao) (grpAt i th 1) := by
  refine moveSigP_of_step sm race obs hat (stepSigP_of_tstepT sm race obs hsp fun x =>
    nxSigP_mach sm race obs ⟨[], Or.inl rfl⟩ rfl ?_)
  exact Acc.sigP_map (Acc.fnStep_store_any _ hi hn)

/-- **`atomicrmw`**, any pointer operand. -/
theorem sig_rmw_any {op : RmwOp} {t : Ty} {p v : Opd} {al : Nat} {a : Atomic} {sp : AccSpace}
    (hsp : m.spawns = true) (hat : AtFrame th fr st)
    (hi : InstAt m fr (.atomicrmw op t p v al false a sp)) (hn : t.storeSize ≤ 2 ^ 64) :
    MoveSigP sm race obs pick m i th fun vs => vs = [] ∨ ∃ q,
      vs = accViews q t.storeSize true true (.atom a.ord a.scope) (grpAt i th 1) ∨
      vs = accViews q t.storeSize false false (.atom a.ord a.scope) (grpAt i th 1) := by
  refine moveSigP_of_step sm race obs hat (stepSigP_of_tstepT sm race obs hsp fun x =>
    nxSigP_mach sm race obs ⟨[], Or.inl rfl⟩ rfl ?_)
  exact Acc.sigP_map (Acc.fnStep_rmw_any _ hi hn)


/-- **`alloca`**: nothing (its marker and record bytes are `misc`). -/
theorem sig_alloca {t : Ty} {cw : Nat} {n : Opd} {al : Nat} {sd : Bool} (hsp : m.spawns = true)
    (hat : AtFrame th fr st) (hi : InstAt m fr (.alloca t cw n al sd)) :
    MoveSig sm race obs pick m i th [[]] := by
  refine moveSigP_of_step sm race obs hat (stepSigP_of_tstepT sm race obs hsp fun x =>
    nxSigP_mach sm race obs ⟨_, List.mem_singleton_self _⟩ rfl ?_)
  exact SigP.mono (SigP.of_quiet (OpsAt.map (Acc.fnStep_alloca_quiet hi _)))
    fun vs h => by subst h; exact List.mem_singleton.2 rfl

/-- **`pthread_create`'s answer**, created: the store of the child's id through the first
argument, 8 plain bytes in the group after the liveness read's (and after the entry fence of a `nofree` call, `gEnter`). -/
theorem sig_created {e : EnvFrame} {n : Tid} {q : Ptr} {rest : List Val} (hsp : m.spawns = true)
    (hat : th.status = .run (.answer (.created n) e st))
    (ha : e.args = .ptr (.val q) :: rest) :
    MoveSig sm race obs pick m i th [accViews q 8 true false .na (grpAt i th (if e.attrs.nofree then 2 else 1))] :=
  moveSigP_of_step sm race obs hat (stepSigP_of_tstepT sm race obs hsp fun _ =>
    nxSigP_answer sm race obs (Acc.nxSigP_of_sigAt sm race obs
      (Acc.answer_created_val m n e st q rest ha _)))

/-- **`pthread_create`'s answer**, failed: nothing, or the store of an unspecified id. -/
theorem sig_failed {e : EnvFrame} {q : Ptr} {rest : List Val} (hsp : m.spawns = true)
    (hat : th.status = .run (.answer .failed e st))
    (ha : e.args = .ptr (.val q) :: rest) :
    MoveSig sm race obs pick m i th [[], accViews q 8 true false .na (grpAt i th (if e.attrs.nofree then 2 else 1))] :=
  moveSigP_of_step sm race obs hat (stepSigP_of_tstepT sm race obs hsp fun _ =>
    nxSigP_answer sm race obs (Acc.nxSigP_of_sigE sm race obs (Acc.sigE_mono
      (A' := fun vs => vs ∈ [[], accViews q 8 true false .na
        (grpAt i th (if e.attrs.nofree then 2 else 1))])
      (Acc.answer_failed_val m e st q rest ha _)
      (fun vs h => by
        rcases h with rfl | rfl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ List.mem_cons_self)
      fun _ _ h => h)))

/-- **`pthread_join`'s answer**: nothing through a null second argument, else the store of the
result, 8 plain bytes in the group after the liveness read's (and after the entry fence of a `nofree` call, `gEnter`). -/
theorem sig_joined {e : EnvFrame} {r : Ret} {t₀ : Val} {q : Ptr} (hsp : m.spawns = true)
    (hat : th.status = .run (.answer (.joined r) e st)) (ha : e.args = [t₀, .ptr (.val q)]) :
    MoveSig sm race obs pick m i th
      [if q = Ptr.null then [] else accViews q 8 true false .na (grpAt i th (if e.attrs.nofree then 2 else 1))] :=
  moveSigP_of_step sm race obs hat (stepSigP_of_tstepT sm race obs hsp fun _ =>
    nxSigP_answer sm race obs (Acc.nxSigP_of_sigAt sm race obs
      (Acc.answer_joined_val m r e st t₀ q ha _)))


/-- **`pthread_create`'s answer, created**, any arguments: nothing, or the store of the child's id
through some pointer, 8 plain bytes. -/
theorem sig_created_any {e : EnvFrame} {n : Tid} (hsp : m.spawns = true)
    (hat : th.status = .run (.answer (.created n) e st)) :
    MoveSigP sm race obs pick m i th fun vs => vs = [] ∨
      ∃ q, vs = accViews q 8 true false .na (grpAt i th (if e.attrs.nofree then 2 else 1)) :=
  moveSigP_of_step sm race obs hat (stepSigP_of_tstepT sm race obs hsp fun _ =>
    nxSigP_answer sm race obs (Acc.nxSigP_of_sigE sm race obs (Acc.answer_sigE m _ e st _)))

/-- **`pthread_create`'s answer, failed**, any arguments: nothing, or the store of an unspecified
id through some pointer. -/
theorem sig_failed_any {e : EnvFrame} (hsp : m.spawns = true)
    (hat : th.status = .run (.answer .failed e st)) :
    MoveSigP sm race obs pick m i th fun vs => vs = [] ∨
      ∃ q, vs = accViews q 8 true false .na (grpAt i th (if e.attrs.nofree then 2 else 1)) :=
  moveSigP_of_step sm race obs hat (stepSigP_of_tstepT sm race obs hsp fun _ =>
    nxSigP_answer sm race obs (Acc.nxSigP_of_sigE sm race obs (Acc.answer_sigE m _ e st _)))

/-- **`pthread_join`'s answer**, any arguments: nothing, or the store of the result through some
pointer. -/
theorem sig_joined_any {e : EnvFrame} {r : Ret} (hsp : m.spawns = true)
    (hat : th.status = .run (.answer (.joined r) e st)) :
    MoveSigP sm race obs pick m i th fun vs => vs = [] ∨
      ∃ q, vs = accViews q 8 true false .na (grpAt i th (if e.attrs.nofree then 2 else 1)) :=
  moveSigP_of_step sm race obs hat (stepSigP_of_tstepT sm race obs hsp fun _ =>
    nxSigP_answer sm race obs (Acc.nxSigP_of_sigE sm race obs (Acc.answer_sigE m _ e st _)))

end Kinds

end LLVM2Lean.IR.ThreadWalk
