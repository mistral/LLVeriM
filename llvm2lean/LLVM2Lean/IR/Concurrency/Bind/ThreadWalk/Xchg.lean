import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.ViewsAcc
import LLVM2Lean.IR.Syntax.Sound

/-!
# A non-faulting `xchg` move logs exactly its update

`sig_rmw` (`Bind/ThreadWalk/ViewsAcc.lean`) lists two signatures for an `atomicrmw`: the update, and
a read at the failure mode. The read is logged when the update function gives no bytes (`gRmw`'s
`wf`): when the operation fails on the bytes in place, which faults the step, or when its result is
a pair whose flag is not set (`rmwWrites`, `cmpxchgOk`), which only a `cmpxchg`'s is in a
well-formed module: `xchg` takes an integer, floating-point or pointer operand (`RmwOp.tyOk`,
`IR/Syntax/Wf.lean`), whose value is no aggregate. So a move of a well-formed module at an `xchg`
that ends without a fault logs exactly the update (`xchgUpd_of`). The proof follows the runs that
end with a value (`OkSig`) from the guessed update (`gRmw`) up to the move.
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

namespace LLVM2Lean.IR.ThreadWalk

namespace Xchg
open _root_.LLVM2Lean.IR.ThreadWalk.Acc

section Ok
variable {pk : Pick} {α β : Type}

/-- **Every run of `x` from `s` that returns a value appends operations of signature `V`.** -/
def OkSig (V : List LView) (x : MG (GMem pk) α) (s : StG (GMem pk)) : Prop :=
  ∀ o l v s₁, x.run o s = .ret l (.ok v, s₁) →
    ∃ ops, s₁.mem.log = s.mem.log ++ ops ∧ opsSig ops = V

theorem okSig_bind {V W : List LView} {x : MG (GMem pk) α} {f : α → MG (GMem pk) β}
    {s : StG (GMem pk)}
    (hx : ∀ o l a s₁, x.run o s = .ret l (.ok a, s₁) →
      ∃ ops, s₁.mem.log = s.mem.log ++ ops ∧ opsSig ops = V ∧ OkSig W (f a) s₁) :
    OkSig (V ++ W) (x >>= f) s := by
  intro o l r s₂ h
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
      obtain ⟨ops₁, hl₁, hs₁, hf⟩ := hx o l₁ a s₁ hxr
      obtain ⟨ops₂, hl₂, hs₂⟩ := hf o l₂ r s₂ h₂
      exact ⟨ops₁ ++ ops₂, by rw [hl₂, hl₁, List.append_assoc], by rw [opsSig_append, hs₁, hs₂]⟩

theorem okSig_quiet_bind {W : List LView} {x : MG (GMem pk) α} {f : α → MG (GMem pk) β}
    {s : StG (GMem pk)} (hx : QuietAt x s)
    (hf : ∀ o l a s₁, x.run o s = .ret l (.ok a, s₁) → OkSig W (f a) s₁) :
    OkSig W (x >>= f) s := by
  have h := okSig_bind (V := []) (W := W) (x := x) (f := f) (s := s) fun o l a s₁ hr =>
    let ⟨ops, h1, h2, _⟩ := hx o l (.ok a) s₁ hr
    ⟨ops, h1, h2, hf o l a s₁ hr⟩
  simpa using h

theorem okSig_keep_bind {W : List LView} {x : MG (GMem pk) α} {f : α → MG (GMem pk) β}
    {s : StG (GMem pk)} (hx : KeepsA x s) (hf : ∀ a s₁, KA s s₁ → OkSig W (f a) s₁) :
    OkSig W (x >>= f) s :=
  okSig_quiet_bind (quiet_of hx) fun o l a s₁ hr => by
    obtain ⟨_, _, _, h⟩ := hx o l (.ok a) s₁ hr; exact hf a s₁ h

theorem okSig_sigAt_bind {V W : List LView} {Q : α → StG (GMem pk) → Prop}
    {x : MG (GMem pk) α} {f : α → MG (GMem pk) β} {s : StG (GMem pk)} (hx : SigAt V Q x s)
    (hf : ∀ a s₁, Q a s₁ → OkSig W (f a) s₁) : OkSig (V ++ W) (x >>= f) s :=
  okSig_bind fun o l a s₁ hr =>
    let ⟨ops, h1, _, h3⟩ := hx o l (.ok a) s₁ hr
    ⟨ops, h1, (h3 a rfl).1, hf a s₁ (h3 a rfl).2⟩

theorem okSig_bind_quiet {V : List LView} {x : MG (GMem pk) α} {f : α → MG (GMem pk) β}
    {s : StG (GMem pk)} (hx : OkSig V x s) (hf : ∀ a s₁, QuietAt (f a) s₁) :
    OkSig V (x >>= f) s := by
  have h := okSig_bind (V := V) (W := []) (x := x) (f := f) (s := s) fun o l a s₁ hr =>
    let ⟨ops, h1, h2⟩ := hx o l a s₁ hr
    ⟨ops, h1, h2, fun o' l' v s₂ hr' =>
      let ⟨ops', h1', h2', _⟩ := hf a s₁ o' l' (.ok v) s₂ hr'
      ⟨ops', h1', h2'⟩⟩
  simpa using h

theorem okSig_of_run_bind {V : List LView} {x : MG (GMem pk) α} {f : α → MG (GMem pk) β}
    {s : StG (GMem pk)} {a : α} (hx : ∀ o, x.run o s = .ret [] (.ok a, s))
    (hf : OkSig V (f a) s) : OkSig V (x >>= f) s := by
  intro o l r s₁ h
  rw [SemM.run_bind, hx o] at h
  simp only [T.ret_bind, T.prepend_nil] at h
  exact hf o l r s₁ h

theorem okSig_map {V : List LView} {x : MG (GMem pk) α} {g : α → β} {s : StG (GMem pk)}
    (h : OkSig V x s) : OkSig V (g <$> x) s := by
  rw [map_eq_pure_bind]
  exact okSig_bind_quiet h fun _ _ => OpsAt.pure _

/-- A computation with no run that returns a value. -/
theorem okSig_err_bind {V : List LView} {x : MG (GMem pk) α} {f : α → MG (GMem pk) β}
    {s : StG (GMem pk)} (hx : ∀ o, ∃ e, x.run o s = .ret [] (.error e, s)) : OkSig V (x >>= f) s := by
  intro o l r s₁ h
  obtain ⟨e, he⟩ := hx o
  rw [SemM.run_bind, he] at h
  simp only [T.ret_bind] at h
  cases h

end Ok

/-! ## The update an `xchg` logs -/

/-- The views of an update that writes. -/
theorem opsSig_upd_some (md mf : AccMode) (g : Nat) (x : AccLoc) (wb : List Byte) (c : List BCh)
    (k : List Nat) (hx : x.off + x.size ≤ recBase) :
    opsSig [BOp.upd md mf g x (some wb) c k] =
      (List.range x.size).map (fun j => .content (x.blk, x.off + j) true true md g) := by
  simp only [opsSig, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine opsSig_range (fun j hj => ?_) (fun _ _ => rfl)
  have : x.off + j < recBase := by omega
  simp [accView, LView.of, BAcc.lab, Access.lab, Lab.mapMd, AccLoc.byte, this]

/-- **A well-formed module's `xchg` takes an integer, floating-point or pointer operand**
(`RmwOp.tyOk`). -/
theorem xchg_tyOk {m : Module} {fr : FnFrame} {t : Ty} {p v : Opd} {al : Nat} {vol : Bool}
    {a : Atomic} {sp : AccSpace} (hwf : m.wf = .ok ())
    (hi : InstAt m fr (.atomicrmw .xchg t p v al vol a sp)) : RmwOp.tyOk .xchg t = true := by
  obtain ⟨fn, bk, hfn, hb, hi⟩ := hi
  have h := Inst.wfList_ok (Module.wf_block hwf hfn hb).insts hi
  simp only [Inst.wf, Inst.shapeOk, Check.bind_eq_ok, Check.req_eq_ok, Bool.and_eq_true] at h
  exact h.2.1.1.1

theorem rmwVia_xchg {sp : AccSpace} {p : PPtr} {t : Ty} {vv : Val} {R : Recs} {old : Val}
    {x : Val × Option Val} (h : rmwVia sp p (rmwIntUpd .xchg t vv) R old = .ok x) :
    x = (old, some vv) := by
  unfold rmwVia at h
  split at h
  · simp only [rmwIntUpd, Except.ok.injEq] at h; exact h.symm
  · simp only [bind, Except.bind] at h
    split at h
    · cases h
    · simp only [rmwIntUpd, Except.ok.injEq] at h; exact h.symm

theorem loadIn_dec {rd : Mem.Rd} {M : Mem} {t : Ty} {p : PPtr} {a : Nat} {old : Val}
    (h : Mem.loadIn rd M t p a = .ok old) : ∃ bs, old = decode t bs := by
  unfold Mem.loadIn at h
  simp only [bind, Except.bind] at h
  repeat' split at h
  all_goals first
    | cases h
    | (simp only [pure, Except.pure, Except.ok.injEq] at h; exact ⟨_, h.symm⟩)
  all_goals exact ⟨_, rfl⟩

/-- **An `xchg` of a non-aggregate type writes**: its result is the value read, no pair. -/
theorem rmwWrites_xchg {rd : Mem.Rd} {M : Mem} {t : Ty} {p : PPtr} {a : Nat} {sp : AccSpace}
    {vv : Val} {res : Val} {m₁ : Mem} (ht : RmwOp.tyOk .xchg t = true)
    (h : M.rmwIn rd t p a (rmwVia sp p (rmwIntUpd .xchg t vv)) = .ok (res, m₁)) :
    rmwWrites res = true := by
  have hres : ∃ old, res = old ∧ ∃ rd', Mem.loadIn rd' M t p a = .ok old := by
    unfold Mem.rmwIn at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · split at h
      · cases h
      rename_i old hold
      split at h
      · cases h
      rename_i x hx
      rw [rmwVia_xchg hx] at h
      simp only at h
      first | (unfold Mem.ub at h; cases h) | done
    · split at h
      · cases h
      rename_i old hold
      split at h
      · cases h
      rename_i x hx
      rw [rmwVia_xchg hx] at h
      simp only at h
      split at h
      · cases h
      split at h
      · cases h
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨old, h.1.symm, _, hold⟩
  obtain ⟨old, rfl, rd', hold⟩ := hres
  obtain ⟨bs, rfl⟩ := loadIn_dec hold
  cases t <;> simp [RmwOp.tyOk] at ht <;> simp [decode, rmwWrites]

section Run
variable {pk : Pick} {w : Who}

/-- A run of `issueG`: one operation, its answer. -/
theorem issueG_run {β : Type} (mk : Nat → BReq β) (o : Orc) (s : StG (GMem pk)) :
    ∃ c s', (@issueG pk w β mk).run o s =
        .ret [] (.ok ((mk (grpOf (Concurrency.Tid.enc w.tid) s.mem.mem.grp)).gans c), s') ∧
      s'.mem.log = s.mem.log ++ [BOp.of (mk (grpOf (Concurrency.Tid.enc w.tid) s.mem.mem.grp)) c] := by
  unfold issueG issue grpNext
  exact ⟨_, _, rfl, rfl⟩

/-- A run of `issueG` then `K`: `K` from the answer, after the one operation. -/
theorem issueG_bind_run {β γ : Type} {mk : Nat → BReq β} {K : β → MG (GMem pk) γ} {o : Orc}
    {s s₁ : StG (GMem pk)} {l : List Event} {r : Except Outcome γ}
    (h : (@issueG pk w β mk >>= K).run o s = .ret l (r, s₁)) :
    ∃ c s' op, op = BOp.of (mk (grpOf (Concurrency.Tid.enc w.tid) s.mem.mem.grp)) c ∧
      (K ((mk (grpOf (Concurrency.Tid.enc w.tid) s.mem.mem.grp)).gans c)).run o s' =
        .ret l (r, s₁) ∧ s'.mem.log = s.mem.log ++ [op] := by
  obtain ⟨c, s', hrun, hlog⟩ := issueG_run (w := w) mk o s
  rw [SemM.run_bind, hrun] at h
  simp only [T.ret_bind, T.prepend_nil] at h
  exact ⟨c, s', _, rfl, h, hlog⟩

/-- **The guessed `xchg` that returns a value logs the liveness read and the update** (a write,
`rmwWrites_xchg`); a run that logs the update as a read throws. -/
theorem gRmw_ok {t : Ty} {q : Ptr} {al : Nat} {sp : AccSpace} {vv : Val} {upd fail : Atomic}
    (ht : RmwOp.tyOk .xchg t = true) (hn : t.storeSize ≤ 2 ^ 64) (s : StG (GMem pk)) :
    OkSig (accViews q t.storeSize true true (.atom upd.ord upd.scope)
        (grpOf (Concurrency.Tid.enc w.tid) (s.mem.mem.grp + 1)))
      (@gRmw pk w t (.val q) al (rmwVia sp (.val q) (rmwIntUpd .xchg t vv)) upd fail (.of q t)) s := by
  have hx : q.off.toNat + t.storeSize ≤ recBase := by
    have := q.off.isLt; simp only [recBase]; omega
  unfold gRmw
  refine okSig_keep_bind getMem_keeps fun m₀ s₁ h₁ => ?_
  refine okSig_keep_bind gRd_keeps fun rd s₂ h₂ => ?_
  refine okSig_keep_bind ?_ fun _ s₃ h₃ => ?_
  · kwalk
  have main : ∀ (dead other ex : Bool) (s₄ : StG (GMem pk)),
      OkSig (accViews q t.storeSize true true (.atom upd.ord upd.scope)
          (grpOf (Concurrency.Tid.enc w.tid) s₄.mem.mem.grp))
        (do
          let rb ← issueG pk (.upd (.atom upd.ord upd.scope) (.atom fail.ord fail.scope) · (.of q t)
            fun rb => match (m₀.writeBytes (AccLoc.of q t).blk (AccLoc.of q t).off
                (if dead || other then Byte.poisons (AccLoc.of q t).size else rb)).rmwIn rd t (.val q) al
                (rmwVia sp (.val q) (rmwIntUpd .xchg t vv)) with
              | .ok (res, m₁) => if rmwWrites res then
                  some (m₁.readBytes (AccLoc.of q t).blk (AccLoc.of q t).off (AccLoc.of q t).size)
                else none
              | .error _ => none)
          match (m₀.writeBytes (AccLoc.of q t).blk (AccLoc.of q t).off
              (if dead || other then Byte.poisons (AccLoc.of q t).size else rb)).rmwIn rd t (.val q) al
              (rmwVia sp (.val q) (rmwIntUpd .xchg t vv)) with
          | .ok (res, m₁) =>
            if rmwWrites res ∧ dead then ub "store to a stack object outside its lifetime"
            if rmwWrites res ∧ other then ub "store to a caller's stack during a tail call"
            if ex then ub Mem.tailAllocaMsg
            if other then unsupported hiddenOtherMsg
            setMem (if rmwWrites res then m₁ else restoreAt m₁ m₀ (AccLoc.of q t))
            return res
          | .error e => if ex then ub Mem.tailAllocaMsg else throw e) s₄ := by
    intro dead other ex s₄ o l v s₅ h
    obtain ⟨c, s', op, hop, h, hlog⟩ := issueG_bind_run h
    obtain ⟨c1, c2⟩ := c
    split at h
    · rename_i res m₁ heq
      obtain ⟨ops₂, hl₂, hs₂, -⟩ := (quiet_of (by kwalk) : QuietAt _ s') o l (.ok v) s₅ h
      refine ⟨[op] ++ ops₂, by rw [hl₂, hlog, List.append_assoc], ?_⟩
      rw [opsSig_append, hs₂, List.append_nil, hop]
      simp only [BReq.gans] at heq
      simp only [BOp.of, heq, rmwWrites_xchg ht heq, ↓reduceIte]
      exact opsSig_upd_some _ _ _ (AccLoc.of q t) _ _ _ hx
    · split at h <;> cases h
  by_cases h0 : t.storeSize = 0
  · have he : ∀ g, accViews q t.storeSize true true (.atom upd.ord upd.scope) g = [] := by
      intro g; simp [accViews, h0]
    rw [he]
    have hl : ∀ o, (@gLiveCheck pk w (AccLoc.of q t) false false).run o s₃ =
        .ret [] (.ok (false, false, false), s₃) := by
      intro o
      unfold gLiveCheck
      split
      · rfl
      · rename_i h; exact absurd ⟨h0, rfl⟩ h
    refine okSig_of_run_bind hl ?_
    have := main false false false s₃
    rw [he] at this
    exact this
  · refine okSig_sigAt_bind (V := [])
      (gLiveCheck_sig (w := w) (AccLoc.of q t) false false (fun h => absurd h h0) s₃)
      fun r s₄ h₄ => ?_
    obtain ⟨dead, other, ex⟩ := r
    have hg4 : s₄.mem.mem.grp = s.mem.mem.grp + 1 := by
      have a := congrArg Prod.fst h₄; have b := congrArg Prod.fst h₃.1
      have c := congrArg Prod.fst h₂.1; have d := congrArg Prod.fst h₁.1
      simp only at a b c d; omega
    rw [← hg4]
    exact main dead other ex s₄

/-- **The guessed `xchg` request** (`LHeap.access`: `gRoots` of `gAccess`, then the `unordered`
refusal): on a run that returns a value, its liveness read and the update. -/
theorem access_xchg_ok {t : Ty} {q : Ptr} {al : Nat} {sp : AccSpace} {vv : Val}
    {upd fail : Atomic} (ht : RmwOp.tyOk .xchg t = true) (hn : t.storeSize ≤ 2 ^ 64)
    (s : StG (GMem pk)) :
    OkSig (accViews q t.storeSize true true (.atom upd.ord upd.scope)
        (grpOf (Concurrency.Tid.enc w.tid) (s.mem.mem.grp + 1)))
      (LHeap.access (H := GMem pk) w
        (.rmw t (.val q) al (rmwVia sp (.val q) (rmwIntUpd .xchg t vv)) upd fail)) s := by
  have hg : @gAccess pk w _ (.rmw t (.val q) al (rmwVia sp (.val q) (rmwIntUpd .xchg t vv)) upd fail) =
      @gRmw pk w t (.val q) al (rmwVia sp (.val q) (rmwIntUpd .xchg t vv)) upd fail (.of q t) := rfl
  rw [access_gmem, hg]
  unfold gOrdered gRoots
  refine okSig_bind_quiet ?_ fun _ _ => OpsAt.bind (quiet_of (ordered_keeps _)) fun _ _ _ _ _ =>
    OpsAt.pure _
  refine okSig_of_run_bind (fun o => gGrp_run o s) ?_
  refine okSig_bind_quiet (gRmw_ok ht hn s) fun _ s₁ => ?_
  refine OpsAt.bind ?_ fun _ _ _ s₂ _ =>
    OpsAt.bind (gRootMarks_quiet _ s₂) fun _ _ _ _ _ => OpsAt.pure _
  intro o l r s₂ h
  rw [gGrp_run o s₁] at h
  cases h
  exact ⟨[], by rw [List.append_nil], rfl, trivial⟩

/-- **The frame step at an `xchg` through `q`**: on a run that returns a value, the update. -/
theorem fnStep_xchg_ok {m : Module} {fr : FnFrame} {t : Ty} {p v : Opd} {al : Nat} {a : Atomic}
    {sp : AccSpace} {q : Ptr} (s : StG (GMem pk))
    (hi : InstAt m fr (.atomicrmw .xchg t p v al false a sp))
    (hq : (∃ g as, p = .const (.global g as) ∧ s.addrs.globals[g]? = some q) ∨
      (∃ l, p = .loc l ∧ fr.env[l]? = some (.ptr (.val q))))
    (hn : t.storeSize ≤ 2 ^ 64) (ht : RmwOp.tyOk .xchg t = true) :
    OkSig (accViews q t.storeSize true true (.atom a.ord a.scope)
        (grpOf (Concurrency.Tid.enc w.tid) (s.mem.mem.grp + 1)))
      (fnStep (H := GMem pk) {} m fr) s := by
  obtain ⟨fn, bk, hfn, hb, hi⟩ := hi
  unfold fnStep
  simp only [Module.func?, hfn, Func.block?, hb, pure_bind, hi]
  refine okSig_keep_bind (checkInstEffect_keeps _ _) fun up s₁ h₁ => ?_
  obtain ⟨ur, pz⟩ := up
  refine okSig_bind_quiet ?_ fun _ _ => quiet_of (by kwalk)
  simp only [Inst.exec]
  have hq₁ : (∃ g as, p = .const (.global g as) ∧ s₁.addrs.globals[g]? = some q) ∨
      (∃ l, p = .loc l ∧ fr.env[l]? = some (.ptr (.val q))) := by
    rw [h₁.2]; exact hq
  have hgr : s₁.mem.mem.grp = s.mem.mem.grp := by
    have b := congrArg Prod.fst h₁.1
    simp only at b; omega
  rw [← hgr]
  refine okSig_of_run_bind (opd_ptr_run hq₁) ?_
  refine okSig_of_run_bind (fun _ => rfl) ?_
  refine okSig_of_run_bind (fun _ => rfl) ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · refine okSig_keep_bind (Opd.eval_keeps _ _) fun vv s₂ h₂ => ?_
    rw [← grp_of_KA h₂]
    exact access_xchg_ok ht hn s₂
  · refine okSig_quiet_bind (OpsAt.liftExcept _) fun _ _ _ s₂ _ => ?_
    refine okSig_quiet_bind ?_ fun _ _ _ s₃ _ => ?_
    · semwalk (disch := first | rfl | trivial | exact quiet_of (by kwalk))
    · exact okSig_quiet_bind (unsupported_ops _) fun o l v s₄ h => by cases h

end Run

/-! ## From the frame step to the move -/

section Move
variable {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
  (obs : Event → Option O) {pick : Pick} {m : Module} {i : Tid}

/-- **The thread step at a function frame, on the runs that return a value**: the frame step's
operations (`tstep`, `tstepT`, `machStep`'s checks, `raiseDeferred` append nothing). -/
theorem tstep_fn_ok (hsp : m.spawns = true) {fr : FnFrame} {st : List CallFrame}
    {V : List LView} {s : StG (GMem pick)}
    (h : OkSig V (haveI : Who := Who.ofTid i; fnStep (H := GMem pick) {} m fr) (s.enterThread i.enc)) :
    OkSig V ((Pg pick m).step i (.mach (.exec (.fn fr) st))) s := by
  letI : Who := Who.ofTid i
  show OkSig V (tstep {} m i (.mach (.exec (.fn fr) st))) s
  simp only [tstep, hsp, ↓reduceIte]
  refine okSig_bind_quiet ?_ fun nx s₁ => raiseDeferred_ops nx
  unfold tstepT
  refine okSig_quiet_bind (OpsAt.modify rfl trivial) fun o l _ s₁ hr => ?_
  cases hr
  dsimp only [threadCallAt?]
  refine okSig_bind_quiet ?_ fun y s₂ => by split <;> semwalk
  unfold machStep
  refine okSig_quiet_bind OpsAt.get fun o l s₀ s₁ hr => ?_
  cases hr
  refine okSig_bind_quiet (okSig_map h) fun x s₂ => ?_
  have hk : ∀ s₃ : StG (GMem pick), QuietAt (threadActNext (H := GMem pick) i.enc
      (s.enterThread i.enc).nextAct s₃.nextAct >>= fun n =>
      (set { s₃ with nextAct := n,
                     deferWhy := tailDeclNote m (LHeap.wholeMem (GMem pick)).isNone i s₃.spawned
                       s₃.stack x s₃.deferWhy } : MG (GMem pick) PUnit) >>= fun _ => pure x) s₃ := by
    intro s₃
    refine OpsAt.bind (threadActNext_ops _ _ _) fun o l n s₄ h => ?_
    rw [threadActNext_run_state h]
    exact OpsAt.bind (OpsAt.set rfl trivial) fun _ _ _ _ _ => OpsAt.pure _
  refine OpsAt.get_bind ?_
  split
  · split
    · simpa using hk s₂
    · exact OpsAt.bind (OpsAt.throw _) (fun _ _ _ _ h => by cases h)
  · simpa using hk s₂

/-- **A move from a running thread whose step's runs that end without a fault append `V` with
their end's signature.** -/
theorem moveOk_of_runs {th : ThrG pick} {c : TCtlG (GMem pick)} {V : List LView}
    (hat : th.status = .run c)
    (h : ∀ o (x : GSh) l nx s₁, ((Pg pick m).step i c).run o ((Pg pick m).L.set x th.st) =
      .ret l (.ok nx, s₁) → nx.fault (ε := Outcome) i = none →
        ∃ ops, ((Pg pick m).L.get s₁).log = x.log ++ ops ∧
          opsSig ops ++ nxSig sm race obs th.next nx = V) :
    ∀ po k k' l, k.get i = some th → MoveOk (Pg pick m) po k i l k' → movSig sm race obs l = V := by
  intro po k k' l hk hmv
  unfold MoveOk FVM.Concurrency.move at hmv
  rw [hk] at hmv
  dsimp only at hmv
  rw [hat] at hmv
  simp only [Option.some.injEq] at hmv
  cases hr : ((Pg pick m).step i c).run (po.thr i) (k.stateOf (Pg pick m) th) with
  | div d => rw [hr] at hmv; cases hmv
  | ret l₀ x =>
    rw [hr] at hmv
    obtain ⟨r, s₁⟩ := x
    cases r with
    | error e =>
      simp only [Cfg.answerT, Cfg.answer, T.ret.injEq, Prod.mk.injEq] at hmv
      cases hmv.2.1
    | ok nx =>
      simp only [Cfg.answerT, Cfg.answer] at hmv
      split at hmv
      · simp only [T.ret.injEq, Prod.mk.injEq] at hmv
        cases hmv.2.1
      · rename_i hf
        obtain ⟨ops, hl, hV⟩ := h (po.thr i) k.mem l₀ nx s₁ hr hf
        have hM := movSig_tagMem sm race obs (pick := pick) (m := m) (i := i) hl
        simp only [T.ret.injEq, Prod.mk.injEq] at hmv
        obtain ⟨rfl, -, -⟩ := hmv
        rw [movSig_append, movSig_append, movSig_tagEv, hM, movSig_nx, List.nil_append]
        exact hV

end Move

end Xchg

variable {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
  (obs : Event → Option O)

/-- **A non-faulting `xchg` move logs exactly its update** at module `m` (`XchgUpd` in
`Tests/CaseStudies/ThreadWalk/SpinlockArm.lean` is its instance for Spinlock): the update's bytes, at
its ordering, in the group after the liveness read's. -/
def XchgUpdIn (m : Module) (pick : Pick) : Prop :=
  ∀ (i : Tid) (th : ThrG pick) (fr : FnFrame) (st : List CallFrame) (t : Ty) (p v : Opd)
    (al : Nat) (a : Atomic) (sp : AccSpace) (q : Ptr), AtFrame th fr st →
    InstAt m fr (.atomicrmw .xchg t p v al false a sp) → t.storeSize ≤ 2 ^ 64 →
    OpdPtr th fr p q → ∀ po k k' l, k.get i = some th → MoveOk (Pg pick m) po k i l k' →
      movSig sm race obs l = accViews q t.storeSize true true (.atom a.ord a.scope) (grpAt i th 1)

/-- **`XchgUpdIn` holds of every well-formed module that spawns**: the update's signature on the
step's runs that return a value (`Xchg.fnStep_xchg_ok`, `Xchg.tstep_fn_ok`), and the step's end
adds none (`sig_rmw`'s summary: the update or the read, followed by the end's signature). -/
theorem xchgUpd_of {m : Module} (hsp : m.spawns = true) (hwf : m.wf = .ok ()) (pick : Pick) :
    XchgUpdIn sm race obs m pick := by
  intro i th fr st t p v al a sp q hat hi hn hq
  have ht := Xchg.xchg_tyOk hwf hi
  have hS : StepSigP sm race obs pick m i (.mach (.exec (.fn fr) st)) th.st th.next
      (· ∈ [accViews q t.storeSize true true (.atom a.ord a.scope) (grpAt i th 1),
        accViews q t.storeSize false false (.atom a.ord a.scope) (grpAt i th 1)]) :=
    stepSigP_of_tstepT sm race obs hsp fun x => nxSigP_mach sm race obs ⟨_, List.mem_cons_self⟩
      rfl (Acc.sigP_map (Acc.fnStep_rmw_sigP _ hi hq hn))
  refine Xchg.moveOk_of_runs sm race obs hat fun o x l nx s₁ hr hf => ?_
  obtain ⟨ops, hl, -, hok⟩ := hS o x l (.ok nx) s₁ hr
  have hO := Xchg.tstep_fn_ok (i := i) hsp (st := st) (s := (Pg pick m).L.set x th.st)
    (Xchg.fnStep_xchg_ok (w := Who.ofTid i) _ hi hq hn ht) o l nx s₁ hr
  obtain ⟨ops₁, hl₁, hs₁⟩ := hO
  have he : ops₁ = ops := by
    have : ((Pg pick m).L.set x th.st).mem.log = x.log := rfl
    rw [this] at hl₁
    exact List.append_cancel_left (hl₁.symm.trans hl)
  subst he
  refine ⟨ops₁, hl, ?_⟩
  have hP := hok nx rfl hf
  have hs₁' : opsSig ops₁ = accViews q t.storeSize true true (.atom a.ord a.scope) (grpAt i th 1) :=
    hs₁
  rw [hs₁'] at hP ⊢
  have hns : nxSig sm race obs th.next nx = [] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with h | h
    · simpa using h
    · rcases hk : t.storeSize with _ | k
      · simp only [accViews, hk, List.range_zero, List.map_nil, List.nil_append] at h
        exact h
      · simp [accViews, hk, List.range_succ_eq_map] at h
  rw [hns, List.append_nil]

end LLVM2Lean.IR.ThreadWalk
