import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.ViewsAcc

/-!
# A thread-library answer with malformed arguments logs nothing

`pthread_create`'s answer stores the child's id through its first argument, `pthread_join`'s the
result through its second (`answerStep`, `IR/Concurrency/ThreadLib.lean`). When that argument is
not a pointer with provenance (`.ptr (.val q)`), or the argument list has another shape, the step
appends no view: a value that is no pointer throws in `Val.asPtr`; a pointer without provenance or
a poison pointer runs the store on the records alone (`gAccess`'s non-`.val` arm, `kAccess`) and
carries no `arg` root, so no root mark either; a list of another shape is ill-formed
(`ansOther_quiet`, for `mixMoves_of_whole`, `Bind/ThreadWalk/Mix.lean`). The window stacks' tops are
`0` around the store (`withLimits` pushes them), so its exit marks nothing.
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

namespace LLVM2Lean.IR.ThreadWalk

namespace AnsQ
open _root_.LLVM2Lean.IR.ThreadWalk.Acc

section
variable {pk : Pick} {w : Who}

/-- **A store through a pointer without provenance** appends no view and keeps the counters but
the group's. -/
theorem access_store_nv (pp : PPtr) (hpp : ∀ q, pp ≠ .val q) (ty : Ty) (v : Val) (al : Nat)
    (s : StG (GMem pk)) :
    SigE (· = []) (fun _ s₁ => KN s s₁) (LHeap.access (H := GMem pk) w (.store {} ty pp v al none))
      s := by
  cases pp
  case val q => exact absurd rfl (hpp q)
  all_goals
    refine sigE_mono (sigE_of_sigAt_nil (sigAt_of_ops (R := KA) ?_)) (fun vs h => h)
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

/-- **A library function's store through an argument that is no pointer with provenance**
(`storeArg`): no view. -/
theorem storeArg_nv (t : Val) (ht : ∀ q, t ≠ .ptr (.val q)) (ty : Ty) (v : Val) (al : Nat)
    (s : StG (GMem pk)) :
    SigE (· = []) (fun _ s₁ => KN s s₁) (storeArg (H := GMem pk) t ty v al) s := by
  unfold storeArg
  cases t
  case ptr pp =>
    have hpp : ∀ q, pp ≠ .val q := fun q h => ht q (by rw [h])
    simp only [Val.asPtr_ptr, pure_bind]
    refine sigE_keep_bind (P := fun vs => vs = []) rfl ?_ fun x s₂ h₂ => ?_
    · kwalk
    try simp only []
    split
    · exact sigE_mono (access_store_nv pp hpp ty v al s₂) (fun _ h => h)
        fun _ _ h => h.trans (kn_of_KA h₂)
    · refine sigE_keep_bind (P := fun vs => vs = []) rfl (checkEffect_keeps _ _ _ _) fun _ s₃ h₃ => ?_
      exact sigE_mono (access_store_nv pp hpp ty v al s₃) (fun _ h => h)
        fun _ _ h => h.trans ((kn_of_KA h₃).trans (kn_of_KA h₂))
  all_goals exact sigE_err_bind (P := fun vs => vs = []) rfl fun _ => ⟨_, rfl⟩

/-- **That store under a built-in's limits** (`withLimits`): no view (the entry's fence is a
`nofree` activation's, `misc`; the exit finds `0` on both window stacks). -/
theorem withLimits_nv (e : EnvFrame) (t : Val) (ht : ∀ q, t ≠ .ptr (.val q)) (ty : Ty) (v : Val)
    (al : Nat) (s : StG (GMem pk)) :
    SigE (· = []) (fun _ _ => True) (withLimits (H := GMem pk) e (storeArg t ty v al)) s := by
  unfold withLimits
  refine sigE_nil_bind (P := fun vs => vs = []) rfl (access_actMark_sig e.attrs.nofree s) fun mark s₁ h₁ => ?_
  refine sigE_keep_bind (P := fun vs => vs = []) rfl ?_ fun _ s₂ h₂ => ?_
  · kwalk
  refine sigE_bind_nil (storeArg_nv t ht ty v al s₂) fun r s₃ h₃ => ?_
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

/-- **A failing `pthread_create`'s write through an argument that is no pointer with
provenance** (`failedStore`): no view. -/
theorem failedStore_nv (e : EnvFrame) (dc : Decl) (p : Val) (hp : ∀ q, p ≠ .ptr (.val q))
    (s : StG (GMem pk)) :
    SigE (· = []) (fun _ _ => True) (failedStore (H := GMem pk) e dc p) s := by
  unfold failedStore
  refine sigE_keep_bind (P := fun vs => vs = []) rfl chooseInt_keeps fun x s₁ h₁ => ?_
  have hW := withLimits_nv (w := w) e p hp (.int 64) (syncI64 (BitVec.ofNat 64 x)) 8 s₁
  split
  · exact sigE_mono (sigE_of_sigAt_nil (sigAt_pure' (Q := fun _ _ => True) _ s₁ trivial))
      (fun _ h => h) fun _ _ h => h
  · refine sigE_tryCatch ?_ fun _ s₂ => sigAt_pure' (Q := fun _ _ => True) _ s₂ trivial
    exact sigE_bind_nil hW fun _ s₂ _ => sigAt_pure' (Q := fun _ _ => True) _ s₂ trivial

/-- **An answer whose store argument is no pointer with provenance**, or whose argument list has
another shape (`answerStep`): no view; its end is a continuation. -/
theorem answer_nv (m : Module) (a : ThreadAnswer) (e : EnvFrame) (st' : List CallFrame)
    (s : StG (GMem pk))
    (h1 : ((∃ n, a = .created n) ∨ a = .failed) → ∀ q rest, e.args ≠ .ptr (.val q) :: rest)
    (h2 : (∃ r, a = .joined r) → ∀ t₀ q, e.args ≠ [t₀, .ptr (.val q)]) :
    SigE (· = []) (fun nx _ => ∃ c, nx = Next.cont c) (answerStep (H := GMem pk) m a e st') s := by
  unfold answerStep
  refine sigE_keep_bind (P := fun vs => vs = []) rfl (decl?_keeps _ _ s) fun dc s₁ h₁ => ?_
  cases a with
  | created n =>
    rcases hA : e.args with _ | ⟨t, rest⟩
    · simp only []
      exact sigE_err_bind (P := fun vs => vs = []) rfl fun _ => ⟨_, rfl⟩
    · have ht : ∀ q, t ≠ .ptr (.val q) := fun q h => h1 (.inl ⟨n, rfl⟩) q rest (by rw [hA, h])
      simp only []
      refine sigE_keep_bind (P := fun vs => vs = []) rfl (threadId?_keeps _ _) fun tid s₂ h₂ => ?_
      exact sigE_bind_nil (withLimits_nv (w := w) e t ht (.int 64) tid 8 s₂) fun _ s₃ _ => by arest
  | failed =>
    rcases hA : e.args with _ | ⟨t, rest⟩
    · simp only []
      exact sigE_err_bind (P := fun vs => vs = []) rfl fun _ => ⟨_, rfl⟩
    · have ht : ∀ q, t ≠ .ptr (.val q) := fun q h => h1 (.inr rfl) q rest (by rw [hA, h])
      simp only []
      exact sigE_bind_nil (failedStore_nv (w := w) e dc t ht s₁) fun _ s₃ _ => by arest
  | joined r =>
    rcases hA : e.args with _ | ⟨t₀, _ | ⟨p, _ | ⟨x, xs⟩⟩⟩
    · simp only []
      exact sigE_err_bind (P := fun vs => vs = []) rfl fun _ => ⟨_, rfl⟩
    · simp only []
      exact sigE_err_bind (P := fun vs => vs = []) rfl fun _ => ⟨_, rfl⟩
    · have hp : ∀ q, p ≠ .ptr (.val q) := fun q h => h2 ⟨r, rfl⟩ t₀ q (by rw [hA, h])
      simp only []
      refine sigE_keep_bind (P := fun vs => vs = []) rfl ?_ fun _ s₂ h₂ => ?_
      · unfold joinDone; kwalk
      refine sigE_keep_bind (P := fun vs => vs = []) rfl ?_ fun null s₃ h₃ => ?_
      · unfold joinedChecks; kwalk
      split
      · refine sigE_of_run_bind (fun _ => rfl) ?_
        split
        · exact sigE_mono (sigE_of_sigAt_nil (by arest)) (fun _ h => h) fun _ _ h => h
        · exact sigE_bind_nil (withLimits_nv (w := w) e p hp .ptr _ 8 s₃) fun _ s₅ _ => by arest
      · exact sigE_err_bind (P := fun vs => vs = []) rfl fun _ => ⟨_, rfl⟩
    · simp only []
      exact sigE_err_bind (P := fun vs => vs = []) rfl fun _ => ⟨_, rfl⟩

end
end AnsQ

variable {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
  (obs : Event → Option O)

section
variable {pick : Pick} {m : Module}

/-- **An answer with a malformed store argument logs nothing** (a hypothesis of
`Bind/ThreadWalk/Mix.lean`'s `mixMoves_of_whole` steps): `pthread_create`'s answer whose first
argument, `pthread_join`'s whose second, is no pointer with provenance, or whose argument list has
another shape. -/
def AnsOtherQuiet (pick : Pick) (m : Module) (i : Tid) (th : ThrG pick) : Prop :=
  ∀ (a : ThreadAnswer) (e : EnvFrame) (st : List CallFrame), th.status = .run (.answer a e st) →
    (((∃ n, a = .created n) ∨ a = .failed) → ∀ q rest, e.args ≠ .ptr (.val q) :: rest) →
    ((∃ r, a = .joined r) → ∀ t₀ q, e.args ≠ [t₀, .ptr (.val q)]) →
    MoveSig sm race obs pick m i th [[]]

theorem ansOther_quiet (hsp : m.spawns = true) {i : Tid} {th : ThrG pick} :
    AnsOtherQuiet sm race obs pick m i th := by
  intro a e st hat h1 h2
  exact moveSigP_of_step sm race obs hat (stepSigP_of_tstepT sm race obs hsp fun _ =>
    nxSigP_answer sm race obs (Acc.nxSigP_of_sigE sm race obs
      (Acc.sigE_mono (AnsQ.answer_nv m a e st _ h1 h2)
        (fun vs h => by rw [h]; exact List.mem_singleton_self _) fun _ _ h => h)))

end

end LLVM2Lean.IR.ThreadWalk
