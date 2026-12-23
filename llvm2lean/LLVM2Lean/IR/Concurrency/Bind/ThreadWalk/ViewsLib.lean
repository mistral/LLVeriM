import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.Views
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.ViewsCtl

/-!
# The signatures of the moves: the thread library and the set-up

The kinds covered are `pthread_join` and its wake-up, `printf` and `pthread_exit`. The set-up and
`pthread_create` are in `Bind/ThreadWalk/ViewsAll.lean`, which reads the address table and the
group count past the arguments' checks (`Bind/ThreadWalk/CtlLink.lean`, `Bind/ThreadWalk/Grp.lean`).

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


/-! ## Helpers (`ThreadWalk.Lib`): the quiet walk of the thread library's calls -/

namespace Lib

section Views
variable {m : AccMode} {g : Nat} {x : AccLoc}

/-- A read of record bytes (`≥ recBase`) has only `misc` views. -/
theorem opsSig_read_rec {c} (h : recBase ≤ x.off) : opsSig [BOp.of (BReq.read m g x) c] = [] := by
  simp only [opsSig, List.flatMap_cons, List.flatMap_nil, List.append_nil, BOp.accs_of]
  simp only [BReq.accs, List.map_map, List.filter_eq_nil_iff, List.mem_map, List.mem_range]
  rintro v ⟨i, _, rfl⟩
  simp [accView, BAcc.lab, LView.of, AccLoc.byte, LView.isMisc, Lab.mapMd, Concurrency.Access.lab,
    show ¬ x.off + i < recBase by omega]

/-- A write of record bytes (`≥ recBase`) has only `misc` views. -/
theorem opsSig_write_rec {bs c} (h : recBase ≤ x.off) :
    opsSig [BOp.of (BReq.write m g x bs) c] = [] := by
  simp only [opsSig, List.flatMap_cons, List.flatMap_nil, List.append_nil, BOp.accs_of]
  simp only [BReq.accs, List.map_map, List.filter_eq_nil_iff, List.mem_map, List.mem_range]
  rintro v ⟨i, _, rfl⟩
  simp [accView, BAcc.lab, LView.of, AccLoc.byte, LView.isMisc, Lab.mapMd, Concurrency.Access.lab,
    show ¬ x.off + i < recBase by omega]

/-- A fence at an offset below `4` (a marker, an activation's entry or exit) marks nothing. -/
theorem opsSig_fence_lo {c} (h : x.off < 4) : opsSig [BOp.of (BReq.fence m g x) c] = [] := by
  have h1 : fnWinEntryOfLoc m x = none := by simp [fnWinEntryOfLoc]; omega
  have h2 : fnWinExitOfLoc m x = none := by simp [fnWinExitOfLoc]; omega
  have h3 : parOfLoc m x = none := by simp [parOfLoc]; omega
  have h5 : winEntryOfLoc m x = none := by simp [winEntryOfLoc]; omega
  have h6 : winExitOfLoc m x = none := by simp [winExitOfLoc]; omega
  simp [opsSig, BOp.accs_of, BReq.accs, accView, BAcc.lab, LView.of, LView.isMisc, Lab.mapMd,
    Concurrency.Access.lab, h1, h2, h3, h5, h6]

end Views

section Quiet
variable {pick : Pick} {α β : Type} {s : StG (GMem pick)}

/-- A `set` that appends operations with only `misc` views. -/
theorem set_app {R : StG (GMem pick) → StG (GMem pick) → Prop} {s' : StG (GMem pick)}
    (ops : List BOp) (hl : s'.mem.log = s.mem.log ++ ops) (hs : opsSig ops = []) (hr : R s s') :
    OpsAt R (MonadState.set s' : MG (GMem pick) PUnit) s :=
  fun _ _ _ _ h => by cases h; exact ⟨ops, hl, hs, hr⟩

theorem issue_q (q : BReq β) (h : ∀ c, opsSig [BOp.of q c] = []) : QuietAt (issue pick q) s := by
  unfold issue
  exact OpsAt.bind (OpsAt.choose _) fun _ _ _ _ _ => OpsAt.get_bind
    (OpsAt.bind (set_app _ rfl (h _) trivial) fun _ _ _ _ _ => OpsAt.pure _)

@[semwalk] theorem grpNext_q {_w : Who} : QuietAt (grpNext pick) s := by
  unfold grpNext; semwalk (disch := first | rfl | trivial)

theorem issueG_q {_w : Who} (mk : Nat → BReq β) (h : ∀ g c, opsSig [BOp.of (mk g) c] = []) :
    QuietAt (issueG pick mk) s := by
  unfold issueG
  exact OpsAt.bind grpNext_q fun _ _ g _ _ => issue_q _ (h g)

@[semwalk] theorem liftG_q (f : GThread pick → Except Outcome (β × GThread pick)) :
    QuietAt (liftG pick f) s := by
  unfold liftG; semwalk (disch := first | rfl | trivial)

@[semwalk] theorem kAccess_q {_w : Who} (r : CReq β) : QuietAt (kAccess pick r) s := by
  unfold kAccess; semwalk

@[semwalk] theorem gLiveOf_q {_w : Who} (b : BlockId) : QuietAt (gLiveOf pick b) s := by
  unfold gLiveOf
  refine OpsAt.bind (kAccess_q _) fun _ _ _ _ _ => ?_
  split
  · exact OpsAt.pure _
  · exact OpsAt.bind (issueG_q _ fun _ _ => opsSig_read_rec (by simp [liveLocs]))
      fun _ _ _ _ _ => OpsAt.pure _

@[semwalk] theorem gGrp_q : QuietAt (gGrp pick) s := by unfold gGrp; semwalk

/-- A request with no root marks whose guessing-heap part is quiet. -/
theorem access_q (w : Who) (r : CReq β) (hm : ∀ g₀ g₁, r.rootMarks g₀ g₁ = [])
    (hk : ∀ s, QuietAt (gAccess pick r) s) : QuietAt (LHeap.access (H := GMem pick) w r) s := by
  show QuietAt (gOrdered pick r (gRoots pick r (gAccess pick r))) s
  have e : @gRootMarks pick w ([] : List (Nat × Nat × Nat × Keep)) =
      (pure () : MG (GMem pick) Unit) := rfl
  unfold gOrdered gRoots
  simp only [hm, e]
  refine OpsAt.bind ?_ fun _ _ _ _ _ => OpsAt.bind ?_ fun _ _ _ _ _ => OpsAt.pure _
  · semwalk (disch := exact hk _)
  · unfold LogHeap.ordered
    refine OpsAt.get_bind ?_
    split
    · exact OpsAt.throw _
    · exact OpsAt.pure _

@[semwalk] theorem access_fixedOf_q (w : Who) (b : BlockId) :
    QuietAt (LHeap.access (H := GMem pick) w (.fixedOf b)) s :=
  access_q w _ (fun _ _ => rfl) fun _ => kAccess_q _

@[semwalk] theorem access_liveOf_q (w : Who) (b : BlockId) :
    QuietAt (LHeap.access (H := GMem pick) w (.liveOf b)) s :=
  access_q w _ (fun _ _ => rfl) fun _ => gLiveOf_q _

@[semwalk] theorem asInt_q (w : Nat) (v : Val) : QuietAt (Val.asInt (m := MG (GMem pick)) w v) s := by
  unfold Val.asInt; semwalk

@[semwalk] theorem asPtr_q (v : Val) : QuietAt (Val.asPtr (m := MG (GMem pick)) v) s := by
  unfold Val.asPtr; semwalk

@[semwalk] theorem getAddrs_q : QuietAt (getAddrs (H := GMem pick)) s := by
  unfold getAddrs; semwalk

@[semwalk] theorem fixedR_q {_w : Who} (p : PPtr) : QuietAt (PPtr.fixedR (H := GMem pick) p) s := by
  unfold PPtr.fixedR; semwalk

@[semwalk] theorem applyLeaf_q {_w : Who} (md : ValMd) (v : Val) :
    QuietAt (ValMd.applyLeaf (H := GMem pick) md v) s := by
  unfold ValMd.applyLeaf; semwalk

@[semwalk] theorem applyPoison_q {_w : Who} (md : ValMd) (v : Val) :
    QuietAt (ValMd.applyPoison (H := GMem pick) md v) s := by
  unfold ValMd.applyPoison; semwalk

@[semwalk] theorem checkDerefBytes_q {_w : Who} (what attr : String) (p : Ptr) (n : Nat) :
    QuietAt (checkDerefBytes (H := GMem pick) what attr p n) s := by
  unfold checkDerefBytes; semwalk

@[semwalk] theorem resolveR_q (p : PPtr) (n al : Nat) (c : Bool) :
    QuietAt (PPtr.resolveR (H := GMem pick) p n al c) s := by
  unfold PPtr.resolveR; semwalk

@[semwalk] theorem resolveP_q {_w : Who} (p : PPtr) (n : Nat) (c : Bool) :
    QuietAt (PPtr.resolveP (H := GMem pick) p n c) s := by
  unfold PPtr.resolveP; semwalk

@[semwalk] theorem checkAttrs_q {_w : Who} (what : String) (a : ParamAttrs) (v : Val) :
    QuietAt (checkAttrs (H := GMem pick) what a v) s := by
  unfold checkAttrs; semwalk

@[semwalk] theorem checkArgs_q {_w : Who} (what : String) (f : ParamAttrs → ParamAttrs)
    (ps : List ParamAttrs) (args : List Val) :
    QuietAt (checkArgs (H := GMem pick) what f ps args) s := by
  unfold checkArgs; semwalk

@[semwalk] theorem threadPrelude_q {_w : Who} (f : ThreadFn) (e : EnvFrame) (dc : Decl) :
    QuietAt (threadPrelude (H := GMem pick) f e dc) s := by
  unfold threadPrelude; semwalk

@[semwalk] theorem joinNote_q (t u : Tid) : QuietAt (joinNote (H := GMem pick) t u) s := by
  unfold joinNote; semwalk (disch := first | rfl | trivial)

@[semwalk] theorem joinChecks_q (t u : Tid) (e : EnvFrame) (args : List Val) :
    QuietAt (joinChecks (H := GMem pick) t u e args) s := by
  unfold joinChecks; semwalk

@[semwalk] theorem func?_q (m : Module) (f : FnId) : QuietAt (Module.func? (H := GMem pick) m f) s := by
  unfold Module.func?; semwalk

@[semwalk] theorem startCode_q (m : Module) (v : Val) :
    QuietAt (startCode (H := GMem pick) m v) s := by
  unfold startCode; semwalk

@[semwalk] theorem startPending_q (m : Module) (c : Code) :
    QuietAt (startPending (H := GMem pick) m c) s := by
  unfold startPending; semwalk

@[semwalk] theorem createFailChecks_q (e : EnvFrame) (dc : Decl) (args : List Val) (an : Bool) :
    QuietAt (createFailChecks (H := GMem pick) e dc args an) s := by
  unfold createFailChecks; semwalk

@[semwalk] theorem createChecks_q (m : Module) (e : EnvFrame) (dc : Decl) (args : List Val)
    (an : Bool) (v : Val) : QuietAt (createChecks (H := GMem pick) m e dc args an v) s := by
  unfold createChecks; semwalk

@[semwalk] theorem gEnter_q {_w : Who} (r : CReq Nat) (nf : Bool) :
    QuietAt (gEnter pick r nf) s := by
  unfold gEnter
  refine OpsAt.bind (kAccess_q _) fun _ _ _ _ _ => ?_
  split
  · exact OpsAt.bind (liftG_q _) fun _ _ _ _ _ => OpsAt.bind
      (issueG_q _ fun _ _ => opsSig_fence_lo (by simp [entryLoc])) fun _ _ _ _ _ => OpsAt.pure _
  · exact OpsAt.bind (liftG_q _) fun _ _ _ _ _ => OpsAt.pure _

@[semwalk] theorem access_actMark_q (w : Who) (nf : Bool) :
    QuietAt (LHeap.access (H := GMem pick) w (.actMark nf)) s :=
  access_q w _ (fun _ _ => rfl) fun _ => gEnter_q _ _

@[semwalk] theorem prelude_q {_w : Who} (f : Libc.Fn) (e : EnvFrame) (dc : Decl) :
    QuietAt (Libc.prelude (H := GMem pick) f e dc) s := by
  unfold Libc.prelude; semwalk

/-- **No run returns a value** from `s`. -/
def NoOk (x : MG (GMem pick) α) (s : StG (GMem pick)) : Prop :=
  ∀ o l v s₁, x.run o s ≠ .ret l (.ok v, s₁)

theorem noOk_bind {x : MG (GMem pick) α} {f : α → MG (GMem pick) β}
    (hf : ∀ o l a s₁, x.run o s = .ret l (.ok a, s₁) → NoOk (f a) s₁) : NoOk (x >>= f) s := by
  intro o l v s₂ h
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
      exact hf o l₁ a s₁ hxr o l₂ v s₂ h₂

theorem noOk_throw (e : Outcome) : NoOk (throw e : MG (GMem pick) α) s :=
  fun _ _ _ _ h => by cases h

theorem noOk_unsupported (w : String) : NoOk (unsupported (H := GMem pick) (α := α) w) s := by
  unfold unsupported; exact noOk_throw _

theorem noOk_throwIllFormed (w : String) : NoOk (throwIllFormed (m := MG (GMem pick)) (α := α) w) s :=
  fun _ _ _ _ h => by cases h

theorem noOk_bind_left {x : MG (GMem pick) α} {f : α → MG (GMem pick) β} (hx : NoOk x s) :
    NoOk (x >>= f) s :=
  noOk_bind fun o l a s₁ h => absurd h (hx o l a s₁)

/-- A part that never returns: what follows it does not run. -/
theorem OpsAt.bind_noOk {R : StG (GMem pick) → StG (GMem pick) → Prop} [OpsAt.Pre R]
    {x : MG (GMem pick) α} {f : α → MG (GMem pick) β} (hx : OpsAt R x s) (hno : NoOk x s) :
    OpsAt R (x >>= f) s :=
  hx.bind fun o l a s₁ h => absurd h (hno o l a s₁)

/-- **`printf` over the guessing heap** never returns: it is `unsupported`, or ill-formed. -/
theorem printf_noOk {_w : Who} (cfg : SemCfg) (m : Module) (e : EnvFrame) (dc : Decl) (args : List Val) :
    NoOk (Libc.exec (H := GMem pick) cfg m .printf e dc args) s := by
  show NoOk (Libc.execStdio cfg .printf e dc args) s
  unfold Libc.execStdio
  split
  all_goals first
    | exact noOk_throwIllFormed _
    | (split
       · exact noOk_unsupported _
       · rename_i h; cases h)
    | (rename_i h; cases h)

theorem withLimits_printf_noOk {_w : Who} (cfg : SemCfg) (m : Module) (e : EnvFrame) (dc : Decl) (args : List Val)
    (stays : Libc.Res → Bool) :
    NoOk (withLimits (H := GMem pick) e (Libc.exec cfg m .printf e dc args) stays) s := by
  unfold withLimits
  exact noOk_bind fun _ _ _ _ _ => noOk_bind fun _ _ _ _ _ => noOk_bind_left (printf_noOk cfg m e dc args)

theorem withLimits_printf_q {_w : Who} (cfg : SemCfg) (m : Module) (e : EnvFrame) (dc : Decl) (args : List Val)
    (stays : Libc.Res → Bool) :
    QuietAt (withLimits (H := GMem pick) e (Libc.exec cfg m .printf e dc args) stays) s := by
  unfold withLimits
  refine OpsAt.bind (access_actMark_q _ _) fun _ _ _ _ _ => OpsAt.bind
    (OpsAt.modify rfl trivial) fun _ _ _ _ _ => OpsAt.bind_noOk ?_ (printf_noOk cfg m e dc args)
  show QuietAt (Libc.execStdio cfg .printf e dc args) _
  unfold Libc.execStdio
  split
  all_goals first
    | exact throwIllFormed_ops _
    | (split
       · exact unsupported_ops _
       · rename_i h; cases h)
    | (rename_i h; cases h)

/-- `printf` and what follows it in the environment step: only its call's quiet part runs. -/
@[semwalk] theorem withLimits_printf_bind {_w : Who} (cfg : SemCfg) (m : Module) (e : EnvFrame) (dc : Decl)
    (args : List Val) (stays : Libc.Res → Bool) (f : Libc.Res → MG (GMem pick) β) :
    QuietAt (withLimits (H := GMem pick) e (Libc.exec cfg m .printf e dc args) stays >>= f) s :=
  OpsAt.bind_noOk (withLimits_printf_q cfg m e dc args stays) (withLimits_printf_noOk cfg m e dc args stays)

theorem envStep_printf_q {_w : Who} {cfg : SemCfg} {m : Module} {e : EnvFrame} {dc : Decl}
    (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .printf) (he : e.exit = none) :
    QuietAt (envStep (H := GMem pick) cfg m e) s := by
  unfold envStep
  simp only [he, Module.decl?, hd, pure_bind, hb, Libc.Fn.frees, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte]
  semwalk

/-- `printf` is no thread-library function. -/
theorem printf_noThreadCall {m : Module} {e : EnvFrame} {dc : Decl} {st : List CallFrame}
    (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .printf) :
    threadCallAt? m (.exec (.env e) st) = none := by
  simp only [threadCallAt?, hd]
  split
  · cases hf : ThreadFn.ofName? dc.name with
    | none => simp [Decl.threadFn?, hf]
    | some f =>
      exfalso
      have hn : f.name = dc.name := by
        have := List.find?_some hf
        simpa using this
      have h0 : Libc.Fn.ofName? f.name = none := by cases f <;> first | decide | rfl
      rw [Decl.builtin?, ← hn, h0] at hb
      simp at hb
  · rfl


/-! ### The exit: the counters of windows and the activations kept (`KW`) -/

/-- The stacks of windows and the activations kept. -/
def KW (s s₁ : StG (GMem pick)) : Prop :=
  s₁.mem.mem.fwins = s.mem.mem.fwins ∧ s₁.mem.mem.wins = s.mem.mem.wins ∧ s₁.acts = s.acts

instance : OpsAt.Pre (pick := pick) KW :=
  ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun h₁ h₂ => ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, h₂.2.2.trans h₁.2.2⟩,
    fun _ _ => ⟨rfl, rfl, rfl⟩⟩

theorem issue_k (q : BReq β) (h : ∀ c, opsSig [BOp.of q c] = []) : OpsAt KW (issue pick q) s := by
  unfold issue
  exact OpsAt.bind (OpsAt.choose _) fun _ _ _ _ _ => OpsAt.get_bind
    (OpsAt.bind (set_app _ rfl (h _) ⟨rfl, rfl, rfl⟩) fun _ _ _ _ _ => OpsAt.pure _)

@[semwalk] theorem grpNext_k {_w : Who} : OpsAt KW (grpNext pick) s := by
  unfold grpNext; semwalk (disch := first | rfl | exact ⟨rfl, rfl, rfl⟩)

theorem issueG_k {_w : Who} (mk : Nat → BReq β) (h : ∀ g c, opsSig [BOp.of (mk g) c] = []) :
    OpsAt KW (issueG pick mk) s := by
  unfold issueG
  exact OpsAt.bind grpNext_k fun _ _ g _ _ => issue_k _ (h g)

@[semwalk] theorem gGrp_k : OpsAt KW (gGrp pick) s := by unfold gGrp; semwalk

@[semwalk] theorem getMem_k : OpsAt KW (getMem (H := GMem pick)) s := by
  unfold getMem; semwalk

@[semwalk] theorem gRd_k : OpsAt KW (gRd pick) s := by
  unfold gRd; semwalk

theorem liftG_k (f : GThread pick → Except Outcome (β × GThread pick))
    (hf : ∀ g v g', f g = .ok (v, g') → g'.fwins = g.fwins ∧ g'.wins = g.wins) :
    OpsAt KW (liftG pick f) s := by
  unfold liftG
  refine OpsAt.get_bind (OpsAt.bind (OpsAt.liftExcept _) fun o l r s₁ h => ?_)
  cases hfs : f s.mem.mem with
  | error e => rw [hfs] at h; cases h
  | ok p =>
    obtain ⟨v, g'⟩ := p
    rw [hfs] at h
    cases h
    obtain ⟨h1, h2⟩ := hf _ _ _ hfs
    exact OpsAt.bind (OpsAt.modify rfl ⟨h1, h2, rfl⟩) fun _ _ _ _ _ => OpsAt.pure _

theorem endAll_w (g : GThread pick) (bs : List BlockId) :
    (g.endAll bs).fwins = g.fwins ∧ (g.endAll bs).wins = g.wins := by
  unfold GThread.endAll
  induction bs generalizing g with
  | nil => exact ⟨rfl, rfl⟩
  | cons b bs ih => exact ih _

theorem freeAll_w (g : GThread pick) (bs : List BlockId) :
    (g.freeAll bs).fwins = g.fwins ∧ (g.freeAll bs).wins = g.wins := by
  unfold GThread.freeAll
  induction bs generalizing g with
  | nil => exact ⟨rfl, rfl⟩
  | cons b bs ih => exact ih _

@[semwalk] theorem kAccess_fixedOf_k {_w : Who} (b : BlockId) :
    OpsAt KW (kAccess pick (.fixedOf b)) s :=
  liftG_k _ fun g v g' h => by cases h; exact ⟨rfl, rfl⟩

@[semwalk] theorem kAccess_liveOf_k {_w : Who} (b : BlockId) :
    OpsAt KW (kAccess pick (.liveOf b)) s :=
  liftG_k _ fun g v g' h => by cases h; exact ⟨rfl, rfl⟩

@[semwalk] theorem kAccess_freeCopy_k {_w : Who} (v : Val) :
    OpsAt KW (kAccess pick (.freeCopy v)) s :=
  liftG_k _ fun g _ g' h => by
    simp only [gOwn, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    split
    · exact endAll_w _ _
    · exact ⟨rfl, rfl⟩

@[semwalk] theorem kAccess_popFrame_k {_w : Who} :
    OpsAt KW (kAccess pick .popFrame) s :=
  liftG_k _ fun g _ g' h => by
    simp only [gOwn, GThread.popFrame] at h
    split at h
    · cases h
    · simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact endAll_w _ _

@[semwalk] theorem kAccess_freeStack_k {_w : Who} (bs : List BlockId) :
    OpsAt KW (kAccess pick (.freeStack bs)) s :=
  liftG_k _ fun g _ g' h => by
    simp only [gOwn, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact freeAll_w _ _

@[semwalk] theorem gLiveOf_k {_w : Who} (b : BlockId) : OpsAt KW (gLiveOf pick b) s := by
  unfold gLiveOf
  refine OpsAt.bind (kAccess_liveOf_k _) fun _ _ _ _ _ => ?_
  split
  · exact OpsAt.pure _
  · exact OpsAt.bind (issueG_k _ fun _ _ => opsSig_read_rec (by simp [liveLocs]))
      fun _ _ _ _ _ => OpsAt.pure _

theorem access_k (w : Who) (r : CReq β) (hm : ∀ g₀ g₁, r.rootMarks g₀ g₁ = [])
    (hk : ∀ s, OpsAt KW (gAccess pick r) s) : OpsAt KW (LHeap.access (H := GMem pick) w r) s := by
  show OpsAt KW (gOrdered pick r (gRoots pick r (gAccess pick r))) s
  have e : @gRootMarks pick w ([] : List (Nat × Nat × Nat × Keep)) =
      (pure () : MG (GMem pick) Unit) := rfl
  unfold gOrdered gRoots
  simp only [hm, e]
  refine OpsAt.bind ?_ fun _ _ _ _ _ => OpsAt.bind ?_ fun _ _ _ _ _ => OpsAt.pure _
  · semwalk (disch := exact hk _)
  · unfold LogHeap.ordered
    refine OpsAt.get_bind ?_
    split
    · exact OpsAt.throw _
    · exact OpsAt.pure _

@[semwalk] theorem access_fixedOf_k (w : Who) (b : BlockId) :
    OpsAt KW (LHeap.access (H := GMem pick) w (.fixedOf b)) s :=
  access_k w _ (fun _ _ => rfl) fun _ => kAccess_fixedOf_k _

@[semwalk] theorem access_liveOf_k (w : Who) (b : BlockId) :
    OpsAt KW (LHeap.access (H := GMem pick) w (.liveOf b)) s :=
  access_k w _ (fun _ _ => rfl) fun _ => gLiveOf_k _

@[semwalk] theorem access_freeCopy_k (w : Who) (v : Val) :
    OpsAt KW (LHeap.access (H := GMem pick) w (.freeCopy v)) s := by
  refine access_k w _ (fun _ _ => rfl) fun s => ?_
  show OpsAt KW (gDead pick _ _) s
  unfold gDead
  semwalk (disch := first | rfl | exact ⟨rfl, rfl, rfl⟩ |
    exact issueG_k _ fun _ _ => opsSig_write_rec (by simp [lifeLoc]))

@[semwalk] theorem access_popFrame_k (w : Who) :
    OpsAt KW (LHeap.access (H := GMem pick) w .popFrame) s := by
  refine access_k w _ (fun _ _ => rfl) fun s => ?_
  show OpsAt KW (gPop pick _) s
  unfold gPop
  semwalk (disch := first | rfl | exact ⟨rfl, rfl, rfl⟩ |
    exact issueG_k _ fun _ _ => opsSig_write_rec (by simp [lifeLoc]) |
    exact issueG_k _ fun _ _ => opsSig_write_rec (by simp [endLoc]) |
    exact liftG_k _ fun g v g' h => by cases h; exact ⟨rfl, rfl⟩)

@[semwalk] theorem access_freeStack_k (w : Who) (bs : List BlockId) :
    OpsAt KW (LHeap.access (H := GMem pick) w (.freeStack bs)) s := by
  refine access_k w _ (fun _ _ => rfl) fun s => ?_
  show OpsAt KW (gEnds pick _ _ _) s
  unfold gEnds
  semwalk (disch := first | rfl | exact ⟨rfl, rfl, rfl⟩ |
    exact issueG_k _ fun _ _ => opsSig_write_rec (by simp [endLoc]))

@[semwalk] theorem stackWrite_k (f : Stack → Except Outcome Stack) :
    OpsAt KW (stackWrite (H := GMem pick) f) s := by
  unfold stackWrite; semwalk (disch := first | rfl | exact ⟨rfl, rfl, rfl⟩)

@[semwalk] theorem freeNote_k (fs) : OpsAt KW (HeapReg.freeNote (H := GMem pick) fs) s :=
  OpsAt.pure _

@[semwalk] theorem checkStackFree_k (bs : Stack → List BlockId) (note : Bool) :
    OpsAt KW (checkStackFree (H := GMem pick) bs note) s := by
  unfold checkStackFree; semwalk (disch := first | rfl | exact ⟨rfl, rfl, rfl⟩)

@[semwalk] theorem asInt_k (w : Nat) (v : Val) : OpsAt KW (Val.asInt (m := MG (GMem pick)) w v) s := by
  unfold Val.asInt; semwalk

@[semwalk] theorem asPtr_k (v : Val) : OpsAt KW (Val.asPtr (m := MG (GMem pick)) v) s := by
  unfold Val.asPtr; semwalk

@[semwalk] theorem getAddrs_k : OpsAt KW (getAddrs (H := GMem pick)) s := by
  unfold getAddrs; semwalk

@[semwalk] theorem fixedR_k {_w : Who} (p : PPtr) : OpsAt KW (PPtr.fixedR (H := GMem pick) p) s := by
  unfold PPtr.fixedR; semwalk

@[semwalk] theorem applyLeaf_k {_w : Who} (md : ValMd) (v : Val) :
    OpsAt KW (ValMd.applyLeaf (H := GMem pick) md v) s := by
  unfold ValMd.applyLeaf; semwalk

@[semwalk] theorem applyPoison_k {_w : Who} (md : ValMd) (v : Val) :
    OpsAt KW (ValMd.applyPoison (H := GMem pick) md v) s := by
  unfold ValMd.applyPoison; semwalk

@[semwalk] theorem checkDerefBytes_k {_w : Who} (what attr : String) (p : Ptr) (n : Nat) :
    OpsAt KW (checkDerefBytes (H := GMem pick) what attr p n) s := by
  unfold checkDerefBytes; semwalk

@[semwalk] theorem resolveR_k (p : PPtr) (n al : Nat) (c : Bool) :
    OpsAt KW (PPtr.resolveR (H := GMem pick) p n al c) s := by
  unfold PPtr.resolveR; semwalk

@[semwalk] theorem resolveP_k {_w : Who} (p : PPtr) (n : Nat) (c : Bool) :
    OpsAt KW (PPtr.resolveP (H := GMem pick) p n c) s := by
  unfold PPtr.resolveP; semwalk

@[semwalk] theorem checkAttrs_k {_w : Who} (what : String) (a : ParamAttrs) (v : Val) :
    OpsAt KW (checkAttrs (H := GMem pick) what a v) s := by
  unfold checkAttrs; semwalk

@[semwalk] theorem checkArgs_k {_w : Who} (what : String) (f : ParamAttrs → ParamAttrs)
    (ps : List ParamAttrs) (args : List Val) :
    OpsAt KW (checkArgs (H := GMem pick) what f ps args) s := by
  unfold checkArgs; semwalk

@[semwalk] theorem threadPrelude_k {_w : Who} (f : ThreadFn) (e : EnvFrame) (dc : Decl) :
    OpsAt KW (threadPrelude (H := GMem pick) f e dc) s := by
  unfold threadPrelude; semwalk

end Quiet

/-! ### Steps ending in a pool request (`NxSigP`) -/

section Nx
variable {pick : Pick} {i n : Tid} {P : List LView → Prop} {s : StG (GMem pick)} {α : Type}

@[semwalk] theorem nx_bind (hP : ∃ vs, P vs) {x : MG (GMem pick) α}
    {f : α → MG (GMem pick) (NxG pick)} (hx : QuietAt x s)
    (hf : ∀ o l v s₁, x.run o s = .ret l (.ok v, s₁) → NxSigP sm race obs (i := i) n P (f v) s₁) :
    NxSigP sm race obs (i := i) n P (x >>= f) s := by
  intro o l r s₂ h
  rw [SemM.run_bind] at h
  cases hxr : x.run o s with
  | div d => rw [hxr] at h; cases h
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hxr] at h
    obtain ⟨ops₁, hl₁, hs₁, -⟩ := hx o l₁ r₁ s₁ hxr
    cases r₁ with
    | error e =>
      simp only [T.ret_bind] at h
      cases h
      obtain ⟨vs, hv⟩ := hP
      exact ⟨ops₁, hl₁, ⟨vs, hv, by rw [hs₁]; exact List.nil_prefix⟩, fun _ h => by cases h⟩
    | ok a =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret h
      obtain ⟨ops₂, hl₂, hpre₂, hok₂⟩ := hf o l₁ a s₁ hxr o l₂ r s₂ h₂
      refine ⟨ops₁ ++ ops₂, by rw [hl₂, hl₁, List.append_assoc], ?_, fun v hv hf => ?_⟩
      · rw [opsSig_append, hs₁, List.nil_append]; exact hpre₂
      · rw [opsSig_append, hs₁, List.nil_append]; exact hok₂ v hv hf

@[semwalk] theorem nx_pure {nx : NxG pick} (h : P (nxSig sm race obs n nx)) :
    NxSigP sm race obs (i := i) n P (pure nx) s := by
  intro o l r s₁ hr
  cases hr
  exact ⟨[], by rw [List.append_nil], ⟨_, h, List.nil_prefix⟩, fun v hv _ => by
    cases hv; rw [opsSig_nil, List.nil_append]; exact h⟩

@[semwalk] theorem nx_throw (hP : ∃ vs, P vs) (e : Outcome) :
    NxSigP sm race obs (i := i) n P (throw e : MG (GMem pick) (NxG pick)) s := by
  intro o l r s₁ hr
  cases hr
  obtain ⟨vs, hv⟩ := hP
  exact ⟨[], by rw [List.append_nil], ⟨vs, hv, List.nil_prefix⟩, fun _ h => by cases h⟩

@[semwalk] theorem nx_ub (hP : ∃ vs, P vs) (w : String) :
    NxSigP sm race obs (i := i) n P (ub (H := GMem pick) w) s := by
  unfold ub; exact nx_throw sm race obs hP _

@[semwalk] theorem nx_unsupported (hP : ∃ vs, P vs) (w : String) :
    NxSigP sm race obs (i := i) n P (unsupported (H := GMem pick) w) s := by
  unfold unsupported; exact nx_throw sm race obs hP _

@[semwalk] theorem nx_throwIllFormed (hP : ∃ vs, P vs) (w : String) :
    NxSigP sm race obs (i := i) n P (throwIllFormed (m := MG (GMem pick)) w) s := by
  unfold throwIllFormed
  intro o l r s₁ hr
  cases hr
  obtain ⟨vs, hv⟩ := hP
  exact ⟨[], by rw [List.append_nil], ⟨vs, hv, List.nil_prefix⟩, fun _ h => by cases h⟩

end Nx

/-- The discharger of the walks: kept logs, the trivial relation, an admitted empty signature,
an end's signature. -/
macro "nx_disch" : tactic =>
  `(tactic| first | rfl | trivial | exact ⟨[], by simp⟩ | simp [nxSig])

/-! ### What a step returns (`RetP`) -/

section Ret
variable {pick : Pick} {α β : Type} {s : StG (GMem pick)} {Q : α → Prop}

/-- **Every value a run of `x` from `s` returns meets `Q`.** -/
def RetP (Q : α → Prop) (x : MG (GMem pick) α) (s : StG (GMem pick)) : Prop :=
  ∀ o l v s₁, x.run o s = .ret l (.ok v, s₁) → Q v

@[semwalk] theorem RetP.bind {x : MG (GMem pick) β} {f : β → MG (GMem pick) α}
    (hf : ∀ o l v s₁, x.run o s = .ret l (.ok v, s₁) → RetP Q (f v) s₁) : RetP Q (x >>= f) s := by
  intro o l v s₂ h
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
      exact hf o l₁ a s₁ hxr o l₂ v s₂ h₂

@[semwalk] theorem RetP.pure {v : α} (h : Q v) : RetP Q (Pure.pure v : MG (GMem pick) α) s :=
  fun _ _ _ _ hr => by cases hr; exact h

@[semwalk] theorem RetP.throw (e : Outcome) : RetP Q (throw e : MG (GMem pick) α) s :=
  fun _ _ _ _ hr => by cases hr

@[semwalk] theorem RetP.ub (w : String) : RetP Q (ub (H := GMem pick) w) s := by
  unfold LLVM2Lean.IR.ub; exact RetP.throw _

@[semwalk] theorem RetP.unsupported (w : String) : RetP Q (unsupported (H := GMem pick) w) s := by
  unfold LLVM2Lean.IR.unsupported; exact RetP.throw _

@[semwalk] theorem RetP.throwIllFormed (w : String) :
    RetP Q (throwIllFormed (m := MG (GMem pick)) w) s :=
  fun _ _ _ _ hr => by cases hr

end Ret

/-- The discharger of `create_child`'s walk: a step's end creates the start routine's call. -/
macro "child_disch" : tactic => `(tactic| (rename_i t ht; simp only [Next.child, List.mem_singleton, List.not_mem_nil] at ht; try (subst ht; exact ⟨_, _, rfl⟩)))

/-! ### Exact signatures (`SigAt`): the exits of the windows -/

section Exact
variable {pick : Pick} {α β : Type} {s : StG (GMem pick)}

theorem SigAt.bind' {V₁ V₂ : List LView} {Q₁ : α → StG (GMem pick) → Prop}
    {Q₂ : β → StG (GMem pick) → Prop} {x : MG (GMem pick) α} {f : α → MG (GMem pick) β}
    (hx : SigAt V₁ Q₁ x s)
    (hf : ∀ o l v s₁, x.run o s = .ret l (.ok v, s₁) → Q₁ v s₁ → SigAt V₂ Q₂ (f v) s₁) :
    SigAt (V₁ ++ V₂) Q₂ (x >>= f) s := by
  intro o l r s₂ h
  rw [SemM.run_bind] at h
  cases hxr : x.run o s with
  | div d => rw [hxr] at h; cases h
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hxr] at h
    obtain ⟨ops₁, hl₁, hpre₁, hok₁⟩ := hx o l₁ r₁ s₁ hxr
    cases r₁ with
    | error e =>
      simp only [T.ret_bind] at h
      cases h
      exact ⟨ops₁, hl₁, hpre₁.trans (List.prefix_append _ _), fun _ h => by cases h⟩
    | ok a =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret h
      obtain ⟨hs₁, hq₁⟩ := hok₁ a rfl
      obtain ⟨ops₂, hl₂, hpre₂, hok₂⟩ := hf o l₁ a s₁ hxr hq₁ o l₂ r s₂ h₂
      refine ⟨ops₁ ++ ops₂, by rw [hl₂, hl₁, List.append_assoc], ?_, fun v hv => ?_⟩
      · rw [opsSig_append, hs₁]; exact (List.prefix_append_right_inj _).mpr hpre₂
      · obtain ⟨h3, h4⟩ := hok₂ v hv
        exact ⟨by rw [opsSig_append, hs₁, h3], h4⟩

theorem SigAt.of_opsAt {R : StG (GMem pick) → StG (GMem pick) → Prop} {x : MG (GMem pick) α}
    (h : OpsAt R x s) : SigAt [] (fun _ s₁ => R s s₁) x s := fun o l r s₁ hr =>
  let ⟨ops, h1, h2, h3⟩ := h o l r s₁ hr
  ⟨ops, h1, by rw [h2]; exact List.prefix_refl _, fun _ _ => ⟨h2, h3⟩⟩

theorem SigAt.mono {V : List LView} {Q Q' : α → StG (GMem pick) → Prop} {x : MG (GMem pick) α}
    (h : SigAt V Q x s) (hQ : ∀ v s₁, Q v s₁ → Q' v s₁) : SigAt V Q' x s := fun o l r s₁ hr =>
  let ⟨ops, h1, h2, h3⟩ := h o l r s₁ hr
  ⟨ops, h1, h2, fun v hv => ⟨(h3 v hv).1, hQ _ _ (h3 v hv).2⟩⟩

theorem SigAt.nil_eq {V : List LView} {Q : α → StG (GMem pick) → Prop} {x : MG (GMem pick) α}
    (h : SigAt ([] ++ V) Q x s) : SigAt V Q x s := by simpa using h

theorem liftG_sig (F : GThread pick → β × GThread pick) :
    SigAt [] (fun v s₁ => v = (F s.mem.mem).1 ∧ s₁ = s.setMem { s.mem with mem := (F s.mem.mem).2 })
      (liftG pick fun g => .ok (F g)) s := by
  intro o l r s₁ h
  have e : (liftG pick fun g => .ok (F g)).run o s =
      .ret [] (.ok (F s.mem.mem).1, s.setMem { s.mem with mem := (F s.mem.mem).2 }) := rfl
  rw [e] at h
  cases h
  exact ⟨[], by rw [List.append_nil]; rfl, List.nil_prefix, fun _ hv => by cases hv; exact ⟨rfl, rfl, rfl⟩⟩

/-- The exit fence of a defined function's window. -/
theorem opsSig_fnWinExit {g fw : Nat} {c} :
    opsSig [BOp.of (BReq.fence .na g (fnWinExitLoc fw)) c] = [.winOut fw] := by
  have h1 : fnWinEntryOfLoc .na (fnWinExitLoc fw) = none := by simp [fnWinEntryOfLoc, fnWinExitLoc]
  have h2 : fnWinExitOfLoc .na (fnWinExitLoc fw) = some fw := by simp [fnWinExitOfLoc, fnWinExitLoc]
  simp [opsSig, BOp.accs_of, BReq.accs, accView, BAcc.lab, LView.of, LView.isMisc, Lab.mapMd,
    Concurrency.Access.lab, h1, h2]

theorem issueG_sig {_w : Who} (mk : Nat → BReq β) (V : List LView)
    (h : ∀ g c, opsSig [BOp.of (mk g) c] = V) :
    SigAt V (fun _ s₁ => KW s s₁) (issueG pick mk) s := by
  unfold issueG issue
  refine SigAt.nil_eq (SigAt.bind' (SigAt.of_opsAt grpNext_k) fun _ _ g s₁ _ h₁ => ?_)
  refine SigAt.nil_eq (SigAt.bind' (SigAt.of_opsAt (OpsAt.choose (R := KW) _)) fun _ _ n s₂ _ h₂ => ?_)
  intro o l r s₃ hr
  cases hr
  refine ⟨[BOp.of (mk g) (pick (mk g) n s₂.mem.log)], rfl, by rw [h]; exact List.prefix_refl _,
    fun _ _ => ⟨h _ _, ?_⟩⟩
  exact OpsAt.Pre.trans (OpsAt.Pre.trans h₁ h₂) ⟨rfl, rfl, rfl⟩

theorem exitLoc_off (a : Nat) (v : Bool) : (exitLoc a v).off < 4 := by
  cases v <;> simp [exitLoc]

theorem headD_zero {ws : List Nat} (hw : ∀ w ∈ ws, w = 0) : ws.headD 0 = 0 := by
  cases ws with
  | nil => rfl
  | cons w ws => exact hw w (List.mem_cons_self ..)

theorem tail_zero {ws : List Nat} (hw : ∀ w ∈ ws, w = 0) : ∀ w ∈ ws.tail, w = 0 :=
  fun w h => hw w (List.mem_of_mem_tail h)

/-- The views of a window's exit. -/
def exitV (F : List Nat) : List LView := if F.headD 0 = 0 then [] else [.winOut (F.headD 0)]

/-- **An activation's exit** (`gExit`) with no rooted window: its defined function's window's exit,
if any. -/
theorem gExit_sig {_w : Who} (hw : ∀ w ∈ s.mem.mem.wins, w = 0) :
    SigAt (exitV s.mem.mem.fwins)
      (fun _ s₁ => s₁.mem.mem.fwins = s.mem.mem.fwins.tail ∧ (∀ w ∈ s₁.mem.mem.wins, w = 0) ∧
        s₁.acts = s.acts) (gExit pick) s := by
  unfold gExit
  refine SigAt.nil_eq (SigAt.bind' (liftG_sig _) fun _ _ top s₁ _ ⟨htop, hs₁⟩ => ?_)
  subst hs₁
  refine SigAt.nil_eq (SigAt.bind' (liftG_sig _) fun _ _ w s₂ _ ⟨hw₂, hs₂⟩ => ?_)
  subst hs₂
  have hw0 : w = 0 := by rw [hw₂]; exact headD_zero hw
  subst hw0
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  refine SigAt.nil_eq (SigAt.bind' (liftG_sig _) fun _ _ fw s₄ _ ⟨hfw, hs₄⟩ => ?_)
  have hfw' : fw = s.mem.mem.fwins.headD 0 := hfw
  have h4 : s₄.mem.mem.fwins = s.mem.mem.fwins.tail ∧ s₄.mem.mem.wins = s.mem.mem.wins.tail ∧
      s₄.acts = s.acts := by subst hs₄; exact ⟨rfl, rfl, rfl⟩
  have hfin : ∀ s₅ : StG (GMem pick), KW s₄ s₅ → s₅.mem.mem.fwins = s.mem.mem.fwins.tail ∧
      (∀ w ∈ s₅.mem.mem.wins, w = 0) ∧ s₅.acts = s.acts := fun s₅ h =>
    ⟨h.1.trans h4.1, by rw [h.2.1, h4.2.1]; exact tail_zero hw, h.2.2.trans h4.2.2⟩
  by_cases h0 : fw = 0
  · have hV : exitV s.mem.mem.fwins = [] := by rw [exitV, ← hfw']; simp [h0]
    simp only [h0, not_true_eq_false, ↓reduceIte, hV]
    refine SigAt.mono (SigAt.of_opsAt (R := KW) ?_) fun _ s₅ h => hfin s₅ h
    split
    · semwalk (disch := first | rfl | exact ⟨rfl, rfl, rfl⟩ |
        exact issueG_k _ fun _ _ => opsSig_fence_lo (exitLoc_off _ _))
    · exact OpsAt.pure _
  · have hV : exitV s.mem.mem.fwins = [.winOut fw] ++ [] := by rw [exitV, ← hfw']; simp [h0]
    simp only [h0, not_false_eq_true, ↓reduceIte, hV]
    refine SigAt.bind' (issueG_sig _ _ fun _ _ => opsSig_fnWinExit) fun _ _ _ s₅ _ h₅ => ?_
    refine SigAt.mono (SigAt.of_opsAt (R := KW) ?_) fun _ s₆ h => hfin s₆ (OpsAt.Pre.trans h₅ h)
    split
    · semwalk (disch := first | rfl | exact ⟨rfl, rfl, rfl⟩ |
        exact issueG_k _ fun _ _ => opsSig_fence_lo (exitLoc_off _ _))
    · exact OpsAt.pure _

/-- An activation's exit request: `gExit`, no root mark, no refusal of `unordered`. -/
theorem access_actExit_sig (w : Who) (hw : ∀ w ∈ s.mem.mem.wins, w = 0) :
    SigAt (exitV s.mem.mem.fwins)
      (fun _ s₁ => s₁.mem.mem.fwins = s.mem.mem.fwins.tail ∧ (∀ w ∈ s₁.mem.mem.wins, w = 0) ∧
        s₁.acts = s.acts) (LHeap.access (H := GMem pick) w .actExit) s := by
  show SigAt _ _ (gOrdered pick _ (gRoots pick _ (gExit pick))) s
  have e : @gRootMarks pick w ([] : List (Nat × Nat × Nat × Keep)) =
      (pure () : MG (GMem pick) Unit) := rfl
  have hm : ∀ g₀ g₁ : Nat, (CReq.actExit : CReq Unit).rootMarks g₀ g₁ = [] := fun _ _ => rfl
  unfold gOrdered gRoots
  simp only [hm, e]
  rw [← List.append_nil (exitV _)]
  refine SigAt.bind' (Q₁ := fun _ s₁ => s₁.mem.mem.fwins = s.mem.mem.fwins.tail ∧
    (∀ w ∈ s₁.mem.mem.wins, w = 0) ∧ s₁.acts = s.acts) ?_ fun _ _ _ s₁ _ h₁ => ?_
  · refine SigAt.nil_eq (SigAt.bind' (SigAt.of_opsAt (gGrp_k (pick := pick))) fun _ _ _ s₂ _ h₂ => ?_)
    rw [← List.append_nil (exitV _)]
    rw [show s.mem.mem.fwins = s₂.mem.mem.fwins from h₂.1.symm]
    refine SigAt.bind' (gExit_sig (by rw [h₂.2.1]; exact hw)) fun _ _ _ s₃ _ h₃ => ?_
    refine SigAt.mono (SigAt.of_opsAt (R := KW) ?_) fun _ s₄ h => ?_
    · semwalk
    · exact ⟨h.1.trans (h₃.1.trans (by rw [h₂.1])), by rw [h.2.1]; exact h₃.2.1,
        h.2.2.trans (h₃.2.2.trans h₂.2.2)⟩
  · refine SigAt.mono (SigAt.of_opsAt (R := KW) ?_) fun _ s₄ h =>
      ⟨h.1.trans h₁.1, by rw [h.2.1]; exact h₁.2.1, h.2.2.trans h₁.2.2⟩
    refine OpsAt.bind ?_ fun _ _ _ _ _ => OpsAt.pure _
    unfold LogHeap.ordered
    refine OpsAt.get_bind ?_
    split
    · exact OpsAt.throw _
    · exact OpsAt.pure _

theorem SigAt.pure' (a : α) : SigAt [] (fun v s₁ => v = a ∧ s₁ = s) (Pure.pure a : MG (GMem pick) α) s :=
  fun _ _ _ _ hr => by cases hr; exact ⟨[], by rw [List.append_nil], List.prefix_refl _, fun _ hv => by cases hv; exact ⟨rfl, rfl, rfl⟩⟩

theorem exitV_take (F : List Nat) (n : Nat) :
    exitV F ++ ((F.tail.take n).filter (· ≠ 0)).map LView.winOut =
      ((F.take (n + 1)).filter (· ≠ 0)).map LView.winOut := by
  cases F with
  | nil => simp [exitV]
  | cons w F =>
    simp only [exitV, List.headD_cons, List.tail_cons, List.take_succ_cons, List.filter_cons]
    by_cases h : w = 0 <;> simp [h]

/-- **The loop of the activations' exits**, `n` of them. -/
theorem loop_sig {f : Nat → PUnit → MG (GMem pick) (ForInStep PUnit)}
    (hf : ∀ a b s, (∀ w ∈ s.mem.mem.wins, w = 0) → SigAt (exitV s.mem.mem.fwins)
      (fun r s₁ => r = .yield PUnit.unit ∧ s₁.mem.mem.fwins = s.mem.mem.fwins.tail ∧
        (∀ w ∈ s₁.mem.mem.wins, w = 0) ∧ s₁.acts = s.acts) (f a b) s) :
    ∀ (l : List Nat) (s : StG (GMem pick)), (∀ w ∈ s.mem.mem.wins, w = 0) →
      SigAt (((s.mem.mem.fwins.take l.length).filter (· ≠ 0)).map LView.winOut)
        (fun _ s₁ => s₁.acts = s.acts) (forIn l PUnit.unit f) s
  | [], s, _ => by
    simp only [List.length_nil, List.take_zero, List.filter_nil, List.map_nil, List.forIn_nil]
    exact SigAt.mono (SigAt.pure' _) fun _ _ h => by rw [h.2]
  | a :: l, s, hw => by
    rw [List.forIn_cons, List.length_cons, ← exitV_take]
    refine SigAt.bind' (hf a _ s hw) fun _ _ r s₁ _ ⟨hr, hF, hW, hA⟩ => ?_
    subst hr
    dsimp only
    have := loop_sig hf l s₁ hW
    rw [hF] at this
    exact SigAt.mono this fun _ _ h => h.trans hA

end Exact


/-! ### The values' definitions, quiet (from `Bind/LogShape.lean`'s list) -/

/-- Unfold a definition and walk it quietly. -/
macro "qdef " c:ident : tactic =>
  `(tactic| (intro s; unfold $c:ident; semwalk (disch := first | rfl | trivial | apply_assumption)))

section Gen
variable {pk : Pick} {w : Who} {s : StG (GMem pk)}

@[semwalk] theorem access_expose_q (w : Who) (q) :
    QuietAt (LHeap.access (H := GMem pk) w (.expose q)) s :=
  access_q w _ (fun _ _ => rfl) fun _ => kAccess_q _

@[semwalk]
theorem Val.asIntLanes_q (w v) : Quiet (Val.asIntLanes (m := MG (GMem pk)) w v) := by
  qdef Val.asIntLanes
@[semwalk]
theorem Val.asVec_q (v) : Quiet (Val.asVec (m := MG (GMem pk)) v) := by qdef Val.asVec
@[semwalk]
theorem IBinOp.run_q (op fl w) (x y : PVal w) :
    Quiet (IBinOp.run (m := MG (GMem pk)) op fl x y) := by qdef IBinOp.run
@[semwalk]
theorem IBinOp.runLanes_q (op fl w) (xs ys : List (PVal w)) :
    Quiet (IBinOp.runLanes (m := MG (GMem pk)) op fl xs ys) := by qdef IBinOp.runLanes
@[semwalk]
theorem PVal.getDefined_q (why w) (x : PVal w) :
    Quiet (PVal.getDefined (m := MG (GMem pk)) why x) := by qdef PVal.getDefined
@[semwalk]
theorem Val.binOp_q (op fl w a b) : Quiet (Val.binOp (m := MG (GMem pk)) op fl w a b) := by
  qdef Val.binOp
@[semwalk]
theorem Val.icmp_q (p sg w a b) : Quiet (Val.icmp (m := MG (GMem pk)) p sg w a b) := by
  qdef Val.icmp
@[semwalk]
theorem Val.cast_q (op fl w v a) : Quiet (Val.cast (m := MG (GMem pk)) op fl w v a) := by
  qdef Val.cast
@[semwalk]
theorem Val.select1_q (t c a b) : Quiet (Val.select1 (m := MG (GMem pk)) t c a b) := by
  qdef Val.select1
@[semwalk]
theorem Val.select_q (t c a b) : Quiet (Val.select (m := MG (GMem pk)) t c a b) := by
  qdef Val.select
@[semwalk]
theorem Val.asCond_q (w why c) : Quiet (Val.asCond (m := MG (GMem pk)) w why c) := by
  qdef Val.asCond




@[semwalk]
theorem Val.asAgg_q (x) :
    Quiet (Val.asAgg (m := MG (GMem pk)) x) := by qdef Val.asAgg
@[semwalk]
theorem Val.asBytes_q (x) :
    Quiet (Val.asBytes (m := MG (GMem pk)) x) := by qdef Val.asBytes
@[semwalk]
theorem Val.extractElement_q (vt w v idx) :
    Quiet (Val.extractElement (m := MG (GMem pk)) vt w v idx) := by qdef Val.extractElement
@[semwalk]
theorem Val.insertElement_q (vt w v e idx) :
    Quiet (Val.insertElement (m := MG (GMem pk)) vt w v e idx) := by qdef Val.insertElement
@[semwalk]
theorem Val.shuffle_q (t v₁ v₂ mask) :
    Quiet (Val.shuffle (m := MG (GMem pk)) t v₁ v₂ mask) := by qdef Val.shuffle
@[semwalk]
theorem Val.extractValue_q (a0 a1) :
    Quiet (Val.extractValue (m := MG (GMem pk)) a0 a1) := by
  induction a1 generalizing a0 with
  | nil => qdef Val.extractValue
  | cons i is ih => qdef Val.extractValue
@[semwalk]
theorem Val.insertValue_q (a0 a1 a2) :
    Quiet (Val.insertValue (m := MG (GMem pk)) a0 a1 a2) := by
  induction a2 generalizing a0 with
  | nil => qdef Val.insertValue
  | cons i is ih => qdef Val.insertValue

@[semwalk]
theorem gepWalk_q (a0 a1) : Quiet (gepWalk (H := GMem pk) a0 a1) := by
  induction a1 generalizing a0 with
  | nil => qdef gepWalk
  | cons i is ih => cases a0 <;> qdef gepWalk
@[semwalk]
theorem gepTerms_q (srcTy x) :
    Quiet (gepTerms (H := GMem pk) srcTy x) := by qdef gepTerms
@[semwalk]
theorem blockSize?_q (b) :
    Quiet (blockSize? (H := GMem pk) b) := by qdef blockSize?
@[semwalk]
theorem blockAddr?_q (b) :
    Quiet (blockAddr? (H := GMem pk) b) := by qdef blockAddr?
@[semwalk]
theorem gep_q (fl srcTy base idxs as) :
    Quiet (gep (H := GMem pk) fl srcTy base idxs as) := by
  -- Each `if` whole (`ite_of`) before any `split`: the walk inlines the body's `let`s, and a
  -- `split` of an `if` rewrites the whole goal.
  intro s; unfold gep
  repeat' (first | semwalk_step | (refine OpsAt.ite_of ?_ ?_) | assumption | split | (dsimp only))
  all_goals semwalk (disch := first | rfl | trivial | apply_assumption)

@[semwalk]
theorem Val.bitLanes_q (w x) :
    Quiet (Val.bitLanes (H := GMem pk) w x) := by qdef Val.bitLanes
@[semwalk]
theorem Byte.resolveR_q (b) :
    Quiet (Byte.resolveR (H := GMem pk) b) := by qdef Byte.resolveR
@[semwalk]
theorem Bytes.resolveR_q (bs) :
    Quiet (Bytes.resolveR (H := GMem pk) bs) := by qdef Bytes.resolveR
@[semwalk]
theorem Bytes.castR_q (t bs) :
    Quiet (Bytes.castR (H := GMem pk) t bs) := by qdef Bytes.castR
@[semwalk]
theorem bitcastLanesVal_q (src dst v) :
    Quiet (bitcastLanesVal (H := GMem pk) src dst v) := by qdef bitcastLanesVal
@[semwalk]
theorem bitcastVal_q (src dst v) :
    Quiet (bitcastVal (H := GMem pk) src dst v) := by qdef bitcastVal
@[semwalk]
theorem checkR_q (p n a acc) :
    Quiet (checkR (H := GMem pk) p n a acc) := by qdef checkR
@[semwalk]
theorem exposeR_q (q) :
    Quiet (exposeR (H := GMem pk) q) := by qdef exposeR
@[semwalk]
theorem PPtr.castR_q (d p) :
    Quiet (PPtr.castR (H := GMem pk) d p) := by qdef PPtr.castR
@[semwalk]
theorem PPtr.addrR_q (p) :
    Quiet (PPtr.addrR (H := GMem pk) p) := by qdef PPtr.addrR
@[semwalk]
theorem PPtr.toIntR_q (b p) :
    Quiet (PPtr.toIntR (H := GMem pk) b p) := by qdef PPtr.toIntR
@[semwalk]
theorem PPtr.stampR_q (p) :
    Quiet (PPtr.stampR (H := GMem pk) p) := by qdef PPtr.stampR
@[semwalk]
theorem castVal_q (op fl src dst v) :
    Quiet (castVal (H := GMem pk) op fl src dst v) := by qdef castVal
@[semwalk]
theorem Val.asIdx_q (x) :
    Quiet (Val.asIdx (H := GMem pk) x) := by qdef Val.asIdx
@[semwalk]
theorem addrOf_q (what x) :
    Quiet (addrOf (H := GMem pk) what x) := by qdef addrOf
@[semwalk]
theorem provRes_q (ρ sl v) :
    Quiet (provRes (H := GMem pk) ρ sl v) := by qdef provRes
mutual
@[semwalk]
theorem Const.eval_q : (c : Const) → Quiet (Const.eval (H := GMem pk) c)
  | .vec _ cs => by have := Const.evalList_q cs; qdef Const.eval
  | .arr _ cs => by have := Const.evalList_q cs; qdef Const.eval
  | .struct _ cs => by have := Const.evalList_q cs; qdef Const.eval
  | .bin _ _ _ a b => by
    have := Const.eval_q a; have := Const.eval_q b; qdef Const.eval
  | .cast _ _ _ _ c => by have := Const.eval_q c; qdef Const.eval
  | .gep _ _ b cs => by
    have := Const.eval_q b; have := Const.evalList_q cs; qdef Const.eval
  | .int .. | .poison _ | .undef _ | .null _ | .zero _ | .global .. | .func _ | .extern _
  | .blockaddr .. => by qdef Const.eval
@[semwalk]
theorem Const.evalList_q : (cs : List Const) → Quiet (Const.evalList (H := GMem pk) cs)
  | [] => by qdef Const.evalList
  | c :: cs => by
    have := Const.eval_q c; have := Const.evalList_q cs; qdef Const.evalList
end

end Gen

/-! ### Plain content writes (`AllAt`): the set-up -/

section All
variable {pick : Pick} {α β γ : Type} {s : StG (GMem pick)}

/-- **Every run of `x` from `s` appends views that `Q` admits.** -/
def AllAt (Q : LView → Prop) (x : MG (GMem pick) α) (s : StG (GMem pick)) : Prop :=
  ∀ o l r s₁, x.run o s = .ret l (r, s₁) → ∃ ops, s₁.mem.log = s.mem.log ++ ops ∧
    ∀ v ∈ opsSig ops, Q v

/-- The views of a plain content write. -/
abbrev Qw (v : LView) : Prop := ∃ c g, v = .content c true false .na g

@[semwalk low] theorem AllAt.of_quiet {Q : LView → Prop} {x : MG (GMem pick) α} (h : QuietAt x s) :
    AllAt Q x s := fun o l r s₁ hr =>
  let ⟨ops, h1, h2, _⟩ := h o l r s₁ hr
  ⟨ops, h1, by rw [h2]; intro v hv; cases hv⟩

@[semwalk] theorem AllAt.bind {Q : LView → Prop} {x : MG (GMem pick) α} {f : α → MG (GMem pick) β}
    (hx : AllAt Q x s) (hf : ∀ o l a s₁, x.run o s = .ret l (.ok a, s₁) → AllAt Q (f a) s₁) :
    AllAt Q (x >>= f) s := by
  intro o l r s₂ h
  rw [SemM.run_bind] at h
  cases hxr : x.run o s with
  | div d => rw [hxr] at h; cases h
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hxr] at h
    obtain ⟨ops₁, hl₁, hs₁⟩ := hx o l₁ r₁ s₁ hxr
    cases r₁ with
    | error e =>
      simp only [T.ret_bind] at h
      cases h
      exact ⟨ops₁, hl₁, hs₁⟩
    | ok a =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret h
      obtain ⟨ops₂, hl₂, hs₂⟩ := hf o l₁ a s₁ hxr o l₂ r s₂ h₂
      refine ⟨ops₁ ++ ops₂, by rw [hl₂, hl₁, List.append_assoc], fun v hv => ?_⟩
      rw [opsSig_append, List.mem_append] at hv
      exact hv.elim (hs₁ v) (hs₂ v)

instance AllAt.closed (Q : LView → Prop) :
    SemM.Closed (ε := Outcome) (σ := StG (GMem pick)) (E := Event)
      (fun _ x => ∀ s, AllAt Q x s) where
  pure a := fun _ => AllAt.of_quiet (OpsAt.pure a)
  bind hx hf := fun s => AllAt.bind (hx s) fun _ _ a s₁ _ => hf a s₁

theorem AllAt.forIn {Q : LView → Prop} {l : List α} {f : α → γ → MG (GMem pick) (ForInStep γ)}
    (hf : ∀ a b s, AllAt Q (f a b) s) (b : γ) (s : StG (GMem pick)) :
    AllAt Q (ForIn.forIn l b f) s :=
  SemM.Closed.forIn (Φ := fun _ x => ∀ s, AllAt Q x s) hf l b s

@[semwalk] theorem OpsAt.forIn_range {R : StG (GMem pick) → StG (GMem pick) → Prop} [OpsAt.Pre R]
    {r : Std.Legacy.Range} {f : Nat → γ → MG (GMem pick) (ForInStep γ)}
    (hf : ∀ a b s, OpsAt R (f a b) s) (b : γ) (s : StG (GMem pick)) :
    OpsAt R (ForIn.forIn r b f) s := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact OpsAt.forIn hf b s

theorem sigP_of_all {Q : LView → Prop} {x : MG (GMem pick) α} (h : AllAt Q x s) :
    SigP (fun vs => ∀ v ∈ vs, Q v) x s := fun o l r s₁ hr =>
  let ⟨ops, h1, h2⟩ := h o l r s₁ hr
  ⟨ops, h1, ⟨opsSig ops, h2, List.prefix_refl _⟩, fun _ _ => h2⟩

/-- A plain write's views are plain content writes (or `misc`). -/
theorem opsSig_write_na {g : Nat} {x : AccLoc} {bs : List Byte} {c} :
    ∀ v ∈ opsSig [BOp.of (BReq.write .na g x bs) c], Qw v := by
  intro v hv
  simp only [opsSig, List.flatMap_cons, List.flatMap_nil, List.append_nil, BOp.accs_of, BReq.accs,
    List.map_map, List.mem_filter, List.mem_map, List.mem_range] at hv
  obtain ⟨⟨i, _, rfl⟩, h⟩ := hv
  by_cases hc : x.off + i < recBase
  · exact ⟨(x.blk, x.off + i), g, by
      simp [accView, BAcc.lab, LView.of, AccLoc.byte, Lab.mapMd, Concurrency.Access.lab, hc]⟩
  · simp [accView, BAcc.lab, LView.of, AccLoc.byte, Lab.mapMd, Concurrency.Access.lab, hc,
      LView.isMisc] at h

theorem issueG_all {_w : Who} {Q : LView → Prop} (mk : Nat → BReq β)
    (h : ∀ g c, ∀ v ∈ opsSig [BOp.of (mk g) c], Q v) : AllAt Q (issueG pick mk) s := by
  unfold issueG issue
  refine AllAt.bind (AllAt.of_quiet grpNext_q) fun _ _ g _ _ =>
    AllAt.bind (AllAt.of_quiet (OpsAt.choose _)) fun _ _ n s₂ _ => ?_
  intro o l r s₃ hr
  cases hr
  exact ⟨[BOp.of (mk g) (pick (mk g) n s₂.mem.log)], rfl, h _ _⟩

@[semwalk] theorem gAlloc_q {_w : Who} (r : CReq Ptr) : QuietAt (gAlloc pick r) s := by
  unfold gAlloc gMark
  refine OpsAt.bind (kAccess_q _) fun _ _ p _ _ => OpsAt.bind ?_ fun _ _ _ _ _ => OpsAt.pure _
  split
  · exact OpsAt.pure _
  · exact issueG_q _ fun _ _ => opsSig_fence_lo (by simp [markerLoc])

/-- **A kept global's block** (`gAllocKept`): the allocation, then its kept mark, a fence at
offset `15` (`keptLoc`) that names no window, activation or parameter. -/
@[semwalk] theorem gAllocKept_q {_w : Who} (r : CReq Ptr) : QuietAt (gAllocKept pick r) s := by
  unfold gAllocKept gKeptMark
  refine OpsAt.bind (gAlloc_q _) fun _ _ p _ _ => OpsAt.bind ?_ fun _ _ _ _ _ => OpsAt.pure _
  split
  · exact OpsAt.pure _
  · refine issueG_q _ fun _ _ => ?_
    have h1 : fnWinEntryOfLoc .na (keptLoc p.blk) = none := by simp [fnWinEntryOfLoc, keptLoc]
    have h2 : fnWinExitOfLoc .na (keptLoc p.blk) = none := by simp [fnWinExitOfLoc, keptLoc]
    have h3 : parOfLoc .na (keptLoc p.blk) = none := by simp [parOfLoc, keptLoc]
    have h5 : winEntryOfLoc .na (keptLoc p.blk) = none := by simp [winEntryOfLoc, keptLoc]
    have h6 : winExitOfLoc .na (keptLoc p.blk) = none := by simp [winExitOfLoc, keptLoc]
    simp [opsSig, BOp.accs_of, BReq.accs, accView, BAcc.lab, LView.of, LView.isMisc, Lab.mapMd,
      Concurrency.Access.lab, h1, h2, h3, h5, h6]

@[semwalk] theorem access_allocGlobal_q (w : Who) (a b c d e f g) {kept : Bool} :
    QuietAt (LHeap.access (H := GMem pick) w (.allocGlobal a b c d e f g kept)) s := by
  cases kept
  · exact access_q w _ (fun _ _ => rfl) fun _ => gAlloc_q _
  · exact access_q w _ (fun _ _ => rfl) fun _ => gAllocKept_q _

@[semwalk] theorem access_allocFunc_q (w : Who) (a b c) :
    QuietAt (LHeap.access (H := GMem pick) w (.allocFunc a b c)) s :=
  access_q w _ (fun _ _ => rfl) fun _ => gAlloc_q _

@[semwalk] theorem allocCode_q {_w : Who} (n : Nat) (u : Nat → Bool) :
    QuietAt (allocCode (H := GMem pick) n u) s := by
  unfold allocCode; semwalk (disch := first | rfl | trivial)

@[semwalk] theorem getMem_q : QuietAt (getMem (H := GMem pick)) s := by unfold getMem; semwalk
@[semwalk] theorem gRd_q : QuietAt (gRd pick) s := by unfold gRd; semwalk

@[semwalk] theorem AllAt.forIn_array {Q : LView → Prop} {xs : Array α}
    {f : α → γ → MG (GMem pick) (ForInStep γ)} (hf : ∀ a b s, AllAt Q (f a b) s) (b : γ)
    (s : StG (GMem pick)) : AllAt Q (ForIn.forIn xs b f) s :=
  SemM.Closed.forIn_array (Φ := fun _ x => ∀ s, AllAt Q x s) hf xs b s

section AllLeaves
variable {Q : LView → Prop}
@[semwalk] theorem AllAt.pure (a : α) : AllAt Q (Pure.pure a : MG (GMem pick) α) s :=
  AllAt.of_quiet (OpsAt.pure a)
@[semwalk] theorem AllAt.get : AllAt Q (MonadState.get : MG (GMem pick) (StG (GMem pick))) s :=
  AllAt.of_quiet OpsAt.get
@[semwalk] theorem AllAt.modify {f : StG (GMem pick) → StG (GMem pick)}
    (hl : (f s).mem.log = s.mem.log) : AllAt Q (modify f : MG (GMem pick) PUnit) s :=
  AllAt.of_quiet (OpsAt.modify hl trivial)
@[semwalk] theorem AllAt.choose (k : ChoiceKind) : AllAt Q (FVM.choose k : MG (GMem pick) Nat) s :=
  AllAt.of_quiet (OpsAt.choose k)
@[semwalk] theorem AllAt.unsupported (w : String) :
    AllAt Q (unsupported (H := GMem pick) (α := α) w) s := AllAt.of_quiet (unsupported_ops w)
@[semwalk] theorem AllAt.ub (w : String) : AllAt Q (ub (H := GMem pick) (α := α) w) s :=
  AllAt.of_quiet (ub_ops w)
@[semwalk] theorem AllAt.throwIllFormed (w : String) :
    AllAt Q (throwIllFormed (m := MG (GMem pick)) (α := α) w) s :=
  AllAt.of_quiet (throwIllFormed_ops w)
@[semwalk] theorem getMem_all : AllAt Q (getMem (H := GMem pick)) s := AllAt.of_quiet getMem_q
@[semwalk] theorem gRd_all : AllAt Q (gRd pick) s := AllAt.of_quiet gRd_q
@[semwalk] theorem gGrp_all : AllAt Q (gGrp pick) s := AllAt.of_quiet gGrp_q
@[semwalk] theorem kAccess_all {_w : Who} (r : CReq β) : AllAt Q (kAccess pick r) s :=
  AllAt.of_quiet (kAccess_q r)
@[semwalk] theorem allocCode_all {_w : Who} (n : Nat) (u : Nat → Bool) :
    AllAt Q (allocCode (H := GMem pick) n u) s := AllAt.of_quiet (allocCode_q n u)
@[semwalk] theorem access_allocGlobal_all (w : Who) (a b c d e f g) {kept : Bool} :
    AllAt Q (LHeap.access (H := GMem pick) w (.allocGlobal a b c d e f g kept)) s :=
  AllAt.of_quiet (access_allocGlobal_q w a b c d e f g)
@[semwalk] theorem access_allocFunc_all (w : Who) (a b c) :
    AllAt Q (LHeap.access (H := GMem pick) w (.allocFunc a b c)) s :=
  AllAt.of_quiet (access_allocFunc_q w a b c)
@[semwalk] theorem Const.eval_all {_w : Who} (c : Const) : AllAt Q (Const.eval (H := GMem pick) c) s :=
  AllAt.of_quiet (Const.eval_q c s)
theorem chooseEnvs_all' : ∀ (n : Nat) (s : StG (GMem pick)),
    AllAt Q (chooseEnvs (H := GMem pick) n) s
  | 0, _ => AllAt.pure _
  | n + 1, _ => by
    rw [chooseEnvs]
    exact AllAt.bind (AllAt.choose _) fun _ _ _ s₁ _ =>
      AllAt.bind (chooseEnvs_all' n s₁) fun _ _ _ _ _ => AllAt.pure _
/-- **`n` environment answers** (`chooseEnvs`): no view. -/
@[semwalk] theorem chooseEnvs_all (n : Nat) : AllAt Q (chooseEnvs (H := GMem pick) n) s :=
  chooseEnvs_all' n s
end AllLeaves

/-- **A global's initialiser**: plain writes. -/
@[semwalk] theorem access_initGlobal_all (w : Who) (b : BlockId) (t : Ty) (v : Val) :
    AllAt Qw (LHeap.access (H := GMem pick) w (.initGlobal b t v)) s := by
  show AllAt Qw (gOrdered pick _ (gRoots pick _ (gAccess pick _))) s
  have e : @gRootMarks pick w ([] : List (Nat × Nat × Nat × Keep)) =
      (pure () : MG (GMem pick) Unit) := rfl
  have hm : ∀ g₀ g₁ : Nat, (CReq.initGlobal b t v : CReq Unit).rootMarks g₀ g₁ = [] :=
    fun _ _ => rfl
  unfold gOrdered gRoots
  simp only [hm, e]
  refine AllAt.bind ?_ fun _ _ _ _ _ => AllAt.of_quiet (OpsAt.bind ?_ fun _ _ _ _ _ => OpsAt.pure _)
  · show AllAt Qw (gGrp pick >>= fun _ => gWrite pick (.initGlobal b t v) >>= fun _ => _) _
    unfold gWrite
    simp only [CReq.labelsIn, CReq.plainWrite]
    semwalk (disch := first | rfl | trivial |
      (simp only [List.forIn_cons, List.forIn_nil]) |
      exact issueG_all _ fun _ _ => opsSig_write_na)
  · unfold LogHeap.ordered
    refine OpsAt.get_bind ?_
    split
    · exact OpsAt.throw _
    · exact OpsAt.pure _

attribute [semwalk] AllAt.forIn

@[semwalk] theorem initModule_all {_w : Who} (m : Module) :
    AllAt Qw (initModule (H := GMem pick) m) s := by
  unfold initModule; semwalk (disch := first | rfl | trivial)

end All

/-! ### `pthread_exit`'s whole step -/

section ExitStep
variable {pick : Pick} {α β : Type} {s : StG (GMem pick)}

theorem SigAt.kw_bind {V : List LView} {Q : β → StG (GMem pick) → Prop} {x : MG (GMem pick) α}
    {f : α → MG (GMem pick) β} (hx : OpsAt KW x s)
    (hf : ∀ o l v s₁, x.run o s = .ret l (.ok v, s₁) → KW s s₁ → SigAt V Q (f v) s₁) :
    SigAt V Q (x >>= f) s :=
  SigAt.nil_eq (SigAt.bind' (SigAt.of_opsAt hx) hf)

theorem SigAt.get_bind {V : List LView} {Q : β → StG (GMem pick) → Prop}
    {f : StG (GMem pick) → MG (GMem pick) β} (hf : SigAt V Q (f s) s) :
    SigAt V Q (MonadState.get >>= f) s :=
  SigAt.kw_bind OpsAt.get fun _ _ _ _ h _ => by cases h; exact hf

theorem SigAt.ub_bind {V : List LView} {Q : β → StG (GMem pick) → Prop} (w : String)
    (f : α → MG (GMem pick) β) : SigAt V Q (ub (H := GMem pick) w >>= f) s := by
  intro o l r s₁ hr
  have e : (ub (H := GMem pick) (α := α) w >>= f).run o s = .ret [] (.error (.ub w), s) := rfl
  rw [e] at hr
  cases hr
  exact ⟨[], by rw [List.append_nil], List.nil_prefix, fun _ h => by cases h⟩

theorem SigAt.throwIllFormed' {V : List LView} {Q : α → StG (GMem pick) → Prop} (w : String) :
    SigAt V Q (throwIllFormed (m := MG (GMem pick)) w) s := fun _ _ _ _ hr => by
  cases hr
  exact ⟨[], by rw [List.append_nil], List.nil_prefix, fun _ h => by cases h⟩

theorem SigAt.unsupported' {V : List LView} {Q : α → StG (GMem pick) → Prop} (w : String) :
    SigAt V Q (unsupported (H := GMem pick) w) s := fun _ _ _ _ hr => by
  cases hr
  exact ⟨[], by rw [List.append_nil], List.nil_prefix, fun _ h => by cases h⟩

/-- **`pthread_exit`'s end of the stack**: the exits of the first `acts.length` windows of defined
functions. -/
theorem freeThreadStack_sig {_w : Who} (hw : ∀ w ∈ s.mem.mem.wins, w = 0) :
    SigAt (((s.mem.mem.fwins.take s.acts.length).filter (· ≠ 0)).map LView.winOut)
      (fun _ _ => True) (freeThreadStack (H := GMem pick)) s := by
  unfold freeThreadStack
  dsimp only
  refine SigAt.get_bind ?_
  split
  · exact SigAt.ub_bind _ _
  · refine SigAt.kw_bind (checkStackFree_k _ _) fun _ _ _ s₂ _ h₂ => ?_
    refine SigAt.get_bind ?_
    refine SigAt.kw_bind ?_ fun _ _ _ s₄ _ h₄ => ?_
    · semwalk (disch := first | rfl | exact ⟨rfl, rfl, rfl⟩)
    refine SigAt.kw_bind (access_freeStack_k _ _) fun _ _ _ s₅ _ h₅ => ?_
    refine SigAt.get_bind ?_
    have h : KW s s₅ := OpsAt.Pre.trans (OpsAt.Pre.trans h₂ h₄) h₅
    rw [← h.1, ← h.2.2]
    have hw₅ : ∀ w ∈ s₅.mem.mem.wins, w = 0 := by rw [h.2.1]; exact hw
    have hL := loop_sig (f := fun (_ : Nat) (_ : PUnit) => LHeap.access (H := GMem pick) _w
        CReq.actExit >>= fun (_ : Unit) => (pure (ForInStep.yield PUnit.unit) :
          MG (GMem pick) (ForInStep PUnit))) (fun _ _ s' hw' => by
      rw [← List.append_nil (exitV _)]
      exact SigAt.bind' (access_actExit_sig _w hw') fun _ _ _ s₁ _ h₁ =>
        SigAt.mono (SigAt.pure' _) fun r s₂ hr => by
          obtain ⟨hr, hs⟩ := hr
          subst hs
          exact ⟨hr, h₁⟩) (List.range s₅.acts.length) s₅ hw₅
    rw [List.length_range] at hL
    rw [← List.append_nil (List.map _ _)]
    exact SigAt.bind' (SigAt.mono hL fun _ _ _ => trivial) fun _ _ _ _ _ _ =>
      SigAt.mono (SigAt.pure' _) fun _ _ _ => trivial

/-- **`pthread_exit`'s step**: the exits of the windows, then the thread's end (no spawn). -/
theorem threadCall_exit_sig {_w : Who} {n : Tid} (m : Module) (t : Tid) (dc : Decl) (e : EnvFrame)
    (st : List CallFrame) (hw : ∀ w ∈ s.mem.mem.wins, w = 0) :
    SigAt (((s.mem.mem.fwins.take s.acts.length).filter (· ≠ 0)).map LView.winOut)
      (fun nx _ => nxSig sm race obs n nx = []) (threadCall (H := GMem pick) m t .exit dc e st) s := by
  unfold threadCall
  refine SigAt.kw_bind (threadPrelude_k _ _ _) fun _ _ args s₁ _ h₁ => ?_
  rw [← h₁.1, ← h₁.2.2]
  have hw₁ : ∀ w ∈ s₁.mem.mem.wins, w = 0 := by rw [h₁.2.1]; exact hw
  rcases args with _ | ⟨v, _ | ⟨v', rest⟩⟩
  · dsimp only
    exact SigAt.throwIllFormed' _
  · dsimp only
    refine SigAt.get_bind ?_
    rw [← List.append_nil (List.map _ _)]
    refine SigAt.bind' (SigAt.mono (freeThreadStack_sig hw₁) fun _ _ _ => trivial)
      fun _ _ nf s₂ _ _ => ?_
    split
    · exact SigAt.unsupported' _
    · exact SigAt.mono (SigAt.pure' _) fun r _ hr => by rw [hr.1]; rfl
  · dsimp only
    exact SigAt.throwIllFormed' _

/-- An exact signature with no spawn at the end is a step body's. -/
theorem nx_of_sigAt {i n : Tid} {V : List LView} {x : MG (GMem pick) (NxG pick)}
    (h : SigAt V (fun nx _ => nxSig sm race obs n nx = []) x s) :
    NxSigP sm race obs (i := i) n (· ∈ [V]) x s := fun o l r s₁ hr =>
  let ⟨ops, h1, h2, h3⟩ := h o l r s₁ hr
  ⟨ops, h1, ⟨V, List.mem_singleton_self _, h2⟩, fun nx hnx _ => by
    obtain ⟨h4, h5⟩ := h3 nx hnx
    rw [h4, h5, List.append_nil]; exact List.mem_singleton_self _⟩

end ExitStep

end Lib

section Kinds
variable {pick : Pick} {m : Module} {i : Tid} {th : ThrG pick} {fr : FnFrame}
  {st : List CallFrame}

/-- **`pthread_join`** at its environment frame: nothing (it blocks, or faults). -/
theorem sig_join {e : EnvFrame} {dc : Decl} (hsp : m.spawns = true)
    (hat : th.status = .run (.mach (.exec (.env e) st)))
    (hf : threadCallAt? m (.exec (.env e) st) = some (.join, dc, e, st)) :
    MoveSig sm race obs pick m i th [[]] := by
  refine moveSigP_of_step sm race obs hat (stepSigP_of_tstepT sm race obs hsp fun x => ?_)
  refine nxSigP_threadCall sm race obs hf ?_
  unfold threadCall
  semwalk (disch := nx_disch)

/-- **The wake-up of a join of `u`**: the join. -/
theorem sig_wake {u : Tid} {kr : Ret → TCtlG (GMem pick)} (_hsp : m.spawns = true)
    (hat : th.status = .blocked (.join u kr)) :
    MoveSig sm race obs pick m i th [[.join ((llvmBinding sm race obs).thr u)]] := by
  have key : ∀ po (k : Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret) l res k',
      k.get i = some th → FVM.Concurrency.move (Pg pick m) po k i = some (.ret l (res, k')) →
      l = [(i, .join u)] ∨ (res ≠ .ok () ∧ ∃ why, l = [(i, .badJoin u why)]) := by
    intro po k l res k' hk hmv
    unfold FVM.Concurrency.move at hmv
    rw [hk] at hmv
    dsimp only at hmv
    rw [hat] at hmv
    dsimp only at hmv
    unfold Cfg.resume at hmv
    try dsimp only at hmv
    repeat' split at hmv
    all_goals first
      | (simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hmv
         obtain ⟨rfl, rfl, -⟩ := hmv
         first | exact Or.inl rfl | exact Or.inr ⟨by simp, _, rfl⟩)
      | cases hmv
  have hj : movSig sm race obs [(i, PoolEv.join (M := BAcc) (E := Event) u)] =
      [.join ((llvmBinding sm race obs).thr u)] := rfl
  have hb : ∀ why, movSig sm race obs [(i, PoolEv.badJoin (M := BAcc) (E := Event) u why)] = [] := by
    intro why; cases why <;> rfl
  refine ⟨fun po k k' l hk hmv => ?_, fun po k k' l f hk hmv => ?_⟩
  · rcases key po k l _ k' hk hmv with rfl | ⟨hne, -⟩
    · rw [hj]; exact List.mem_singleton_self _
    · exact absurd rfl hne
  · refine ⟨_, List.mem_singleton_self _, ?_⟩
    rcases key po k l _ k' hk hmv with rfl | ⟨-, why, rfl⟩
    · rw [hj]; exact List.prefix_refl _
    · rw [hb]; exact List.nil_prefix

/-- **`printf`** (a declaration that is no thread function, whose built-in is `printf`): nothing;
it is `unsupported` over the guessing heap. -/
theorem sig_printf {e : EnvFrame} {dc : Decl} (hsp : m.spawns = true)
    (hat : th.status = .run (.mach (.exec (.env e) st)))
    (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .printf) (he : e.exit = none) :
    MoveSig sm race obs pick m i th [[]] := by
  refine moveSigP_of_step sm race obs hat (stepSigP_of_tstepT sm race obs hsp fun x => ?_)
  refine nxSigP_mach sm race obs ⟨[], List.mem_singleton_self _⟩ (Lib.printf_noThreadCall hd hb) ?_
  refine SigP.mono (SigP.of_quiet ?_) fun vs h => by rw [h]; exact List.mem_singleton_self _
  rw [mstep_exec]
  exact OpsAt.map (Lib.envStep_printf_q hd hb he)

/-- **`pthread_exit`**: the exits of the open windows, innermost first, with no rooted one. -/
theorem sig_exit {e : EnvFrame} {dc : Decl} (hsp : m.spawns = true)
    (hat : th.status = .run (.mach (.exec (.env e) st)))
    (hf : threadCallAt? m (.exec (.env e) st) = some (.exit, dc, e, st))
    (hw : ∀ w ∈ th.st.mem.mem.wins, w = 0) :
    MoveSig sm race obs pick m i th
      [((th.st.mem.mem.fwins.take th.st.acts.length).filter (· ≠ 0)).map .winOut] := by
  refine moveSigP_of_step sm race obs hat (stepSigP_of_tstepT sm race obs hsp fun x => ?_)
  refine nxSigP_threadCall sm race obs hf ?_
  exact Lib.nx_of_sigAt sm race obs (Lib.threadCall_exit_sig sm race obs m i dc e st hw)

end Kinds

end LLVM2Lean.IR.ThreadWalk
