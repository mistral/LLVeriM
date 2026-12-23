import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.ViewsAcc
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.ViewsCtl
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.ViewsLib
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.Grp
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.CtlLink

/-!
# Every move of a well-formed thread of the fragment, by its kind

In a module of the fragment (`Module.SumFrag`), a well-formed thread (`ThrWf`) is at a control one
of the per-kind lemmas covers (`ctlKind_of_wf`), blocked on a join, or done. So the per-kind
signatures (`Bind/ThreadWalk/Views{Acc,Ctl,Lib}.lean`) cover every move, and none of them has
`xmark`: no move marks a parameter or exits a rooted window (`moves_noParMark`, which
`Bind/ThreadWalk/Mark.lean` reads for `NoXViol`).
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

namespace LLVM2Lean.IR.ThreadWalk

variable {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
  (obs : Event → Option O)

namespace Lib

/-- **The root's set-up's accesses** are plain stores of content bytes (`misc` aside): module
initialisation. Another thread's set-up also allocates its `errno` block (`initStep_eq_child`);
in a module without the link's `errno` object (`Module.noErrnoObj`) no other thread has one. -/
theorem initStep_all {pick : Pick} {s : StG (GMem pick)} {_w : Who} (m : Module) (f : FnId)
    (args : List Val) (hi : ‹Who›.tid = .root) :
    AllAt Qw (initStep (H := GMem pick) (entrySetup m f args)) s := by
  rw [initStep_eq _ hi]; unfold entrySetup; semwalk (disch := first | rfl | trivial)

/-- **A spawned thread's `errno` block allocated** (`errnoNew`): a record request, `misc`. -/
theorem access_malloc_q {pick : Pick} {s : StG (GMem pick)} (w : Who) (fam : Fam)
    (size al : Nat) (ok : Bool) (n : Nat) :
    QuietAt (LHeap.access (H := GMem pick) w (.malloc fam size al ok n)) s := by
  refine access_q w _ (fun _ _ => rfl) fun s' => ?_
  show QuietAt (gHeapAlloc pick _) s'
  unfold gHeapAlloc gHeapMark
  semwalk (disch := first | rfl | trivial | exact Acc.quiet_of Acc.chooseInt_keeps |
    exact issueG_q _ fun _ _ => opsSig_fence_lo (by simp [markerLoc]) |
    exact issueG_q _ fun _ _ => opsSig_read_rec (by simp [endLoc]))

/-- **A set-up that gives its call target** (`initStep (pure ct)`, a spawned thread's in a module
with an `errno` object, `childCtl`): the root's moves nothing; another thread's allocates its
`errno` block (`misc`) and writes it with plain stores (`errnoInit`). -/
theorem initStep_pure_all {pick : Pick} {s : StG (GMem pick)} {_w : Who} (ct : CallTarget) :
    AllAt Qw (initStep (H := GMem pick) (pure ct)) s := by
  by_cases hi : ‹Who›.tid = .root
  · rw [initStep_eq _ hi]; semwalk (disch := first | rfl | trivial)
  · rw [initStep_eq_child _ hi]
    refine AllAt.bind (AllAt.of_quiet ?_) fun _ _ p _ _ => ?_
    · unfold errnoNew
      exact OpsAt.bind (Acc.quiet_of Acc.chooseInt_keeps) fun _ _ _ _ _ => access_malloc_q _ _ _ _ _ _
    · refine AllAt.bind (AllAt.of_quiet (OpsAt.pure _)) fun _ _ _ s₁ h₁ => ?_
      refine AllAt.bind ?_ fun _ _ _ _ _ => AllAt.pure _
      unfold errnoInit
      exact AllAt.bind (AllAt.of_quiet (Acc.quiet_of Acc.chooseEnv_keeps)) fun _ _ _ _ _ =>
        AllAt.bind (access_initGlobal_all _ _ _ _) fun _ _ _ _ _ => AllAt.modify rfl

/-! ### `pthread_create`'s look at the single-thread flag -/

section Flag
variable {pick : Pick} {i n : Tid} {P : List LView → Prop} {s : StG (GMem pick)} {α : Type}

/-- **A step body's first part with a summary of its own**: each run of `x` appends a prefix of a
signature `P` admits, and where it returns `v` at `s₁`, the rest `f v` appends from `s₁` a
signature that `P` admits after it. -/
theorem nx_bind_run {x : MG (GMem pick) α} {f : α → MG (GMem pick) (NxG pick)}
    (hx : ∀ o l r s₁, x.run o s = .ret l (r, s₁) → ∃ ops, s₁.mem.log = s.mem.log ++ ops ∧
      (∃ vs, P vs ∧ opsSig ops <+: vs) ∧
      ∀ v, r = .ok v → NxSigP sm race obs (i := i) n (fun vs => P (opsSig ops ++ vs)) (f v) s₁) :
    NxSigP sm race obs (i := i) n P (x >>= f) s := by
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
      exact ⟨ops₁, hl₁, hpre₁, fun _ h => by cases h⟩
    | ok a =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret h
      obtain ⟨ops₂, hl₂, ⟨vs, hv, hpre₂⟩, hok₂⟩ := hok₁ a rfl o l₂ r s₂ h₂
      refine ⟨ops₁ ++ ops₂, by rw [hl₂, hl₁, List.append_assoc], ⟨_, hv, ?_⟩, fun nx hnx hf => ?_⟩
      · rw [opsSig_append]; exact (List.prefix_append_right_inj _).mpr hpre₂
      · rw [opsSig_append, List.append_assoc]; exact hok₂ nx hnx hf

/-- A step body's first part that returns `a` and leaves the state as it was. -/
theorem nx_of_run_bind {x : MG (GMem pick) α} {f : α → MG (GMem pick) (NxG pick)} {a : α}
    (hx : ∀ o, x.run o s = .ret [] (.ok a, s)) (hf : NxSigP sm race obs (i := i) n P (f a) s) :
    NxSigP sm race obs (i := i) n P (x >>= f) s := by
  intro o l r s₁ h
  rw [SemM.run_bind, hx o] at h
  simp only [T.ret_bind, T.prepend_nil] at h
  exact hf o l r s₁ h

/-- **A content view in group `grpOf t k`** of a computation whose operations lie in its thread's
groups at the counts it passes (`GrpAt`): the count ends past `k`. -/
theorem sigAt_past {V : List LView} {Q : α → StG (GMem pick) → Prop} {x : MG (GMem pick) α}
    {ω : Who} (h : SigAt V Q x s) (hg : GrpAt ω x s) {c : ByteLoc} {wr upd : Bool}
    {md : AccMode} {k : Nat} (hc : LView.content c wr upd md (grpOf (Tid.enc ω.tid) k) ∈ V) :
    SigAt V (fun v s₁ => Q v s₁ ∧ k < s₁.mem.mem.grp) x s := fun o l r s₁ hr => by
  obtain ⟨ops, h1, h2, h3⟩ := h o l r s₁ hr
  refine ⟨ops, h1, h2, fun v hv => ⟨(h3 v hv).1, (h3 v hv).2, ?_⟩⟩
  obtain ⟨-, ops', hl', hin⟩ := hg o l r s₁ hr
  have e : ops' = ops := List.append_cancel_left (hl'.symm.trans h1)
  subst e
  rw [← (h3 v hv).1] at hc
  obtain ⟨op, hop, hgr⟩ := opsSig_grp hc
  obtain ⟨n', -, hn, hgn⟩ := hin op hop
  have h4 : grpOf (Tid.enc ω.tid) k = grpOf (Tid.enc ω.tid) n' := hgr.trans hgn
  have h5 : k = n' := (grpOf_inj h4).2
  omega

/-- **`pthread_create`'s look at the flag where it reads it** (`singleFirst?`): the thread has
spawned none and the module has the flag at `p`. The one-byte plain read of `p`, in the thread's
group after the count it starts from, which the count then passes; the answer is no flag or `p`. -/
theorem singleFirst_sig {_w : Who} {m : Module} {p : Ptr} (hs : s.spawned = false)
    (hp : singleThreadedAt? m s.addrs = some p) :
    SigAt (accViews p 1 false false .na (grpOf (Tid.enc ‹Who›.tid) (s.mem.mem.grp + 1)))
      (fun v s₁ => (v = none ∨ v = some p) ∧ s.mem.mem.grp + 1 < s₁.mem.mem.grp)
      (singleFirst? (H := GMem pick) m) s := by
  unfold singleFirst?
  refine Acc.sigAt_of_run_bind (fun _ => rfl) ?_
  simp only [hs, hp, Bool.false_eq_true, ↓reduceIte]
  refine Acc.sigAt_bind (sigAt_past (k := s.mem.mem.grp + 1) (c := (p.blk, p.off.toNat + 0))
      (wr := false) (upd := false) (md := .na)
      (Acc.access_load_sig {} (.int 8) p 1 [] none _ (by decide) s) (access_grp _ _)
      (List.mem_map.2 ⟨0, List.mem_range.2 (by decide), rfl⟩))
    (fun v s₁ h₁ => ?_) (List.append_nil _)
  refine Acc.sigAt_keep_bind (Acc.Val.asInt_keeps _ _) fun r s₂ h₂ => ?_
  have hg : s.mem.mem.grp + 1 < s₂.mem.mem.grp := by rw [Acc.grp_of_KA h₂]; exact h₁.2
  split
  · exact Acc.sigAt_pure' _ _ ⟨by split <;> simp, hg⟩
  · exact Acc.sigAt_pure' _ _ ⟨Or.inr rfl, hg⟩

/-- **The flag cleared** (`singleClear`): the one-byte plain write of `0` at `p` under the call's
limits, in the thread's group after the count it starts from and the entry's (`nofree`). -/
theorem singleClear_sig {_w : Who} (e : EnvFrame) (dc : Decl) (p : Ptr) :
    SigAt (accViews p 1 true false .na (grpOf (Tid.enc ‹Who›.tid)
        (s.mem.mem.grp + (if e.attrs.nofree then 2 else 1)))) (fun _ _ => True)
      (singleClear (H := GMem pick) e dc p) s := by
  unfold singleClear
  dsimp only
  by_cases hb : e.attrs.mem.other.writes = true
  · simp only [hb, ↓reduceIte]
    exact Acc.withLimits_store_sig e p (.int 8) _ 1 (by decide) s
  · simp only [hb, ↓reduceIte, Bool.false_eq_true]
    exact Acc.sigAt_err_bind fun _ => ⟨_, rfl⟩

end Flag

end Lib

section All
variable {pick : Pick} {m : Module} {i : Tid} {th : ThrG pick}

/-- **The root's set-up** (`initModule`, the entry call): plain stores of content bytes only. -/
theorem sig_init {setup : MG (GMem pick) CallTarget} {f : FnId} {args : List Val}
    (hsp : m.spawns = true) (hroot : i = .root) (hat : th.status = .run (.init setup))
    (hset : setup = entrySetup m f args) :
    MoveSigP sm race obs pick m i th fun vs => ∀ v ∈ vs, ∃ c g, v = .content c true false .na g := by
  subst hset
  refine moveSigP_of_step sm race obs hat (stepSigP_of_tstepT sm race obs hsp fun x => ?_)
  exact nxSigP_init sm race obs (Lib.sigP_of_all (Q := Lib.Qw) (Lib.initStep_all m f args hroot))

/-- **A set-up that gives its call target** (a spawned thread's, `childCtl`): plain stores of
content bytes only (its `errno` block's, `errnoInit`). -/
theorem sig_init_pure {ct : CallTarget} (hsp : m.spawns = true)
    (hat : th.status = .run (.init (pure ct))) :
    MoveSigP sm race obs pick m i th fun vs => ∀ v ∈ vs, ∃ c g, v = .content c true false .na g := by
  refine moveSigP_of_step sm race obs hat (stepSigP_of_tstepT sm race obs hsp fun x => ?_)
  exact nxSigP_init sm race obs (Lib.sigP_of_all (Q := Lib.Qw) (Lib.initStep_pure_all ct))

/-- `SumFrag`'s parameter clause, in `sig_call`'s form. -/
theorem SumFrag.params {m : Module} (hfr : m.SumFrag = true) :
    ∀ a, ((∃ fn ∈ m.funcs.toList, a ∈ fn.paramAttrs) ∨ (∃ dc ∈ m.decls.toList, a ∈ dc.paramAttrs)) →
      a.byval = none ∧ a.writable = false := by
  unfold Module.SumFrag at hfr
  simp only [Bool.and_eq_true, List.all_eq_true] at hfr
  have hp : ∀ a : ParamAttrs, a.inFrag = true → a.byval = none ∧ a.writable = false := by
    intro a ha
    simp only [ParamAttrs.inFrag, Bool.and_eq_true, Option.isNone_iff_eq_none,
      Bool.not_eq_true'] at ha
    exact ha
  rintro a (⟨fn, hfn, ha⟩ | ⟨dc, hdc, ha⟩)
  · exact hp a ((hfr.1 fn hfn).1.2 a ha)
  · exact hp a ((hfr.2 dc hdc).2 a ha)

/-- A done thread does not move. -/
theorem moveSigP_done {P : List LView → Prop} {r : Ret} (hst : th.status = .done r) :
    MoveSigP sm race obs pick m i th P := by
  refine ⟨fun po k k' l hk hmv => ?_, fun po k k' l f hk hmv => ?_⟩
  · unfold MoveOk FVM.Concurrency.move at hmv
    rw [hk] at hmv
    simp [hst] at hmv
  · unfold MoveFault FVM.Concurrency.move at hmv
    rw [hk] at hmv
    simp [hst] at hmv

/-- `SumFrag`'s clause on defined functions: none is variadic. -/
theorem SumFrag.varargs {m : Module} (hfr : m.SumFrag = true) {f : FnId} {fn : Func}
    (hfn : m.funcs[f]? = some fn) : fn.ty.varargs = false := by
  unfold Module.SumFrag at hfr
  simp only [Bool.and_eq_true, List.all_eq_true] at hfr
  have h := (hfr.1 fn (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hfn))).1.1
  simpa using h

/-- **`pthread_create`** at its environment frame: nothing when it fails, else the spawn of the
child `th.next`. Where the module has `__libc_single_threaded` at `p` and the thread has spawned
none (`singleFirst?`), the step first reads the flag: a one-byte plain read of `p` in one of the
thread's groups past its count (`grpAt i th k`, `1 ≤ k`; the arguments' checks may take groups
before it). Then it fails, spawns, or clears the flag (`singleClear`): a one-byte plain write of
`p` in a later group. -/
theorem sig_create {e : EnvFrame} {dc : Decl} {st : List CallFrame} (hsp : m.spawns = true)
    (hat : th.status = .run (.mach (.exec (.env e) st)))
    (hf : threadCallAt? m (.exec (.env e) st) = some (.create, dc, e, st)) :
    MoveSigP sm race obs pick m i th fun vs =>
      vs ∈ [[], [.spawn ((llvmBinding sm race obs).thr th.next)]] ∨
      ∃ p k, singleThreadedAt? m th.st.addrs = some p ∧ 1 ≤ k ∧
        (vs = accViews p 1 false false .na (grpAt i th k) ∨
          vs = accViews p 1 false false .na (grpAt i th k) ++
            [.spawn ((llvmBinding sm race obs).thr th.next)] ∨
          ∃ k', k < k' ∧ vs = accViews p 1 false false .na (grpAt i th k) ++
            accViews p 1 true false .na (grpAt i th k')) := by
  refine moveSigP_of_step sm race obs hat (stepSigP_of_tstepT sm race obs hsp fun x => ?_)
  refine nxSigP_threadCall sm race obs hf ?_
  rw [@threadCall_create _ _ (Who.ofTid i)]
  letI : Who := Who.ofTid i
  refine Lib.nx_bind_run sm race obs fun o l r s₁ hr => ?_
  obtain ⟨ops, hl, hq, -⟩ := Lib.threadPrelude_q (pick := pick) .create e dc o l r s₁ hr
  have ha₀ :=
    Fixes.run (f := StG.addrs) ((fixes_threadPrelude (pick := pick) .create e dc).comp StG.addrs) hr
  have ha : s₁.addrs = th.st.addrs := ha₀
  have hg : th.st.mem.mem.grp ≤ s₁.mem.mem.grp :=
    (threadPrelude_grp (ω := Who.ofTid i) .create e dc o l r s₁ hr).1
  refine ⟨ops, hl, ⟨[], Or.inl (List.mem_cons_self ..), by rw [hq]; exact List.nil_prefix⟩,
    fun args _ => ?_⟩
  rw [hq]
  simp only [List.nil_append]
  rcases args with _ | ⟨a0, _ | ⟨attr, _ | ⟨start, _ | ⟨arg, _ | ⟨a4, rest⟩⟩⟩⟩⟩
  rotate_left 4
  · dsimp only
    by_cases hflag : s₁.spawned = false ∧ ∃ p, singleThreadedAt? m s₁.addrs = some p
    · obtain ⟨hs₁, p, hp⟩ := hflag
      have hp' : singleThreadedAt? m th.st.addrs = some p := ha ▸ hp
      have hk : ∀ j, s₁.mem.mem.grp + 1 ≤ j →
          grpOf (Tid.enc (Who.ofTid i).tid) j = grpAt i th (j - grp₀ th) := by
        intro j hj; simp only [grpAt, grp₀]; congr 1; omega
      have hk1 : 1 ≤ s₁.mem.mem.grp + 1 - grp₀ th := by simp only [grp₀]; omega
      have hW : ∀ j, s₁.mem.mem.grp + 1 < j → ∃ k k', 1 ≤ k ∧ k < k' ∧
          accViews p 1 false false .na (grpOf (Tid.enc (Who.ofTid i).tid) (s₁.mem.mem.grp + 1)) ++
            accViews p 1 true false .na (grpOf (Tid.enc (Who.ofTid i).tid) j) =
          accViews p 1 false false .na (grpAt i th k) ++ accViews p 1 true false .na (grpAt i th k') :=
        fun j hj => ⟨_, j - grp₀ th, hk1, by simp only [grp₀]; omega,
          by rw [hk _ (Nat.le_refl _), hk _ (by omega)]⟩
      have hR : accViews p 1 false false .na
          (grpOf (Tid.enc (Who.ofTid i).tid) (s₁.mem.mem.grp + 1)) =
          accViews p 1 false false .na (grpAt i th (s₁.mem.mem.grp + 1 - grp₀ th)) := by
        rw [hk _ (Nat.le_refl _)]
      have hR0 := (List.append_nil _).trans hR
      have hRS := congrArg (· ++ [LView.spawn ((llvmBinding sm race obs).thr th.next)]) hR
      refine Lib.nx_bind_run sm race obs fun o l r s₂ hr₂ => ?_
      obtain ⟨ops₂, hl₂, hpre₂, hok₂⟩ := Lib.singleFirst_sig hs₁ hp o l r s₂ hr₂
      refine ⟨ops₂, hl₂, ⟨_, Or.inr ⟨p, _, hp', hk1, Or.inl hR⟩, hpre₂⟩, fun v hv => ?_⟩
      obtain ⟨hV, hv', hg₂⟩ := hok₂ v hv
      rw [hV]
      rcases hv' with rfl | rfl
      · dsimp only
        semwalk (disch := first | rfl | trivial |
          exact ⟨[], Or.inr ⟨p, _, hp', hk1, Or.inl hR0⟩⟩ |
          (simp only [nxSig, List.append_nil]; exact Or.inr ⟨p, _, hp', hk1, Or.inl hR⟩) |
          (simp only [nxSig]; exact Or.inr ⟨p, _, hp', hk1, Or.inr (Or.inl hRS)⟩))
      · dsimp only
        have hj : s₁.mem.mem.grp + 1 < s₂.mem.mem.grp + (if e.attrs.nofree then 2 else 1) := by
          split <;> omega
        refine Lib.nx_bind_run sm race obs fun o l r s₃ hr₃ => ?_
        obtain ⟨ops₃, hl₃, hpre₃, hok₃⟩ := Lib.singleClear_sig _ dc p o l r s₃ hr₃
        obtain ⟨k, k', h1, h2, h3⟩ := hW _ hj
        refine ⟨ops₃, hl₃, ⟨_, Or.inr ⟨p, k, hp', h1, Or.inr (Or.inr ⟨k', h2, h3⟩)⟩, hpre₃⟩,
          fun u hu => ?_⟩
        rw [(hok₃ u hu).1]
        exact Lib.nx_pure sm race obs (by
          simp only [nxSig, List.append_nil]
          exact Or.inr ⟨p, k, hp', h1, Or.inr (Or.inr ⟨k', h2, h3⟩)⟩)
    · have hrun : ∀ o, (singleFirst? (H := GMem pick) m).run o s₁ = .ret [] (.ok none, s₁) := by
        intro o
        cases hsp' : s₁.spawned
        · cases hst : singleThreadedAt? m s₁.addrs with
          | none => simp [singleFirst?, SemM.run_bind, SemM.run_get, hsp', hst]
          | some p => exact absurd ⟨hsp', p, hst⟩ hflag
        · simp [singleFirst?, SemM.run_bind, SemM.run_get, hsp']
      refine Lib.nx_of_run_bind sm race obs hrun ?_
      dsimp only
      semwalk (disch := nx_disch)
  all_goals exact Lib.nx_throwIllFormed sm race obs ⟨[], Or.inl (List.mem_cons_self ..)⟩ _

/-- **No `xmark` in any move** of a well-formed thread of a module of the fragment whose
activations are never rooted and with no rooted window, at a set-up only as the root: by the
kind of its control. -/
theorem moves_noXmark (hfr : m.SumFrag = true) (hrt : m.rootsNoParam = true)
    (hsp : m.spawns = true) (hwf : ThrWf m th)
    (hroot : ∀ su, th.status = .run (.init su) → i = .root ∨ ∃ ct : CallTarget, su = pure ct)
    (hw : ∀ w ∈ th.st.mem.mem.wins, w = 0) (hea : CallApart th) :
    MoveSigP sm race obs pick m i th fun vs => LView.xmark ∉ vs := by
  have nx : ∀ {vss : List (List LView)}, MoveSig sm race obs pick m i th vss →
      (∀ vs ∈ vss, LView.xmark ∉ vs) →
      MoveSigP sm race obs pick m i th fun vs => LView.xmark ∉ vs :=
    fun h hx => MoveSig.noXmark sm race obs h hx
  unfold ThrWf at hwf
  cases hst : th.status with
  | done r => exact moveSigP_done sm race obs hst
  | blocked w =>
    rw [hst] at hwf
    cases w with
    | join u kr => exact nx (sig_wake sm race obs hsp hst) (by simp)
    | cond _ _ => exact hwf.elim
    | bar _ => exact hwf.elim
    | detach _ _ => exact hwf.elim
  | run c =>
    rw [hst] at hwf
    have hk := ctlKind_of_wf hfr hwf
    cases c with
    | init setup =>
      have hQ : ∀ vs : List LView, (∀ v ∈ vs, ∃ c g, v = LView.content c true false .na g) →
          LView.xmark ∉ vs := fun vs h hx => by
        obtain ⟨c, g, h'⟩ := h _ hx
        cases h'
      rcases hwf with ⟨f, args, hset⟩ | ⟨ct, hset, -⟩
      · rcases hroot _ hst with hr | ⟨ct, hct⟩
        · exact MoveSigP.mono sm race obs (sig_init sm race obs hsp hr hst hset) hQ
        · rw [hct] at hst
          exact MoveSigP.mono sm race obs (sig_init_pure sm race obs hsp hst) hQ
      · rw [hset] at hst
        exact MoveSigP.mono sm race obs (sig_init_pure sm race obs hsp hst) hQ
    | answer a e st =>
      have hacc : ∀ g vs, (vs = [] ∨ ∃ q, vs = accViews q 8 true false .na g) →
          LView.xmark ∉ vs := by
        rintro g vs (rfl | ⟨q, rfl⟩) <;> simp [accViews]
      cases a with
      | created n => exact MoveSigP.mono sm race obs (sig_created_any sm race obs hsp hst) (hacc _)
      | failed => exact MoveSigP.mono sm race obs (sig_failed_any sm race obs hsp hst) (hacc _)
      | joined r => exact MoveSigP.mono sm race obs (sig_joined_any sm race obs hsp hst) (hacc _)
    | sync _ _ _ => exact hwf.elim
    | wait _ _ => exact hwf.elim
    | mach ms =>
      cases ms with
      | call ct st =>
        obtain ⟨⟨f, fn, hct, hfn⟩ | ⟨d, dc, hct, hdc⟩, hks⟩ := hwf
        · exact nx (sig_enter sm race obs hsp hrt (fun _ h => SumFrag.varargs hfr h) hst hct hks
            (hea _ _ _ hst hct))
            (by simp)
        · exact nx (sig_enter_decl sm race obs hsp hst hct) (by simp)
      | ret r st =>
        obtain ⟨v, rfl⟩ := hwf
        exact nx (sig_resume sm race obs hsp hst fun e h => by cases h) (by simp)
      | exec cf st =>
        cases cf with
        | fn fr =>
          rcases hk with ⟨ins, hi, hin⟩ | ⟨tm, hi, htm⟩
          · cases ins <;> simp only [Inst.inFrag, Bool.false_eq_true] at hin
            case bin op fl w a b ln => exact nx (sig_bin sm race obs hsp hst hi) (by simp)
            case icmp pr ss t a b => exact nx (sig_icmp sm race obs hsp hst hi) (by simp)
            case alloca t cw n al sd => exact nx (sig_alloca sm race obs hsp hst hi) (by simp)
            case call c =>
              unfold Call.inFrag at hin
              simp only [Bool.and_eq_true, List.all_eq_true] at hin
              obtain ⟨⟨hcl, hc⟩, -⟩ := hin
              have hc' : ∀ a ∈ c.args, a.attrs.byval = none ∧ a.attrs.writable = false := by
                intro a ha
                have := hc a ha
                simp only [ParamAttrs.inFrag, Bool.and_eq_true, Option.isNone_iff_eq_none,
                  Bool.not_eq_true'] at this
                exact this
              refine nx (sig_call sm race obs hsp hst hi hc' (fun j hj => ?_) (SumFrag.params hfr))
                (by simp)
              rw [hj] at hcl
              cases hcl
            case load t p al vol md ao sp =>
              simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hin
              obtain ⟨rfl, hn⟩ := hin
              refine MoveSigP.mono sm race obs (sig_load_any sm race obs hsp hst hi hn) ?_
              rintro vs (rfl | ⟨q, rfl⟩) <;> simp [accViews]
            case store t v p al vol ao sp =>
              simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hin
              obtain ⟨rfl, hn⟩ := hin
              refine MoveSigP.mono sm race obs (sig_store_any sm race obs hsp hst hi hn) ?_
              rintro vs (rfl | ⟨q, rfl⟩) <;> simp [accViews]
            case atomicrmw op t p v al vol a sp =>
              simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hin
              obtain ⟨rfl, hn⟩ := hin
              refine MoveSigP.mono sm race obs (sig_rmw_any sm race obs hsp hst hi hn) ?_
              rintro vs (rfl | ⟨q, rfl | rfl⟩) <;> simp [accViews]
          · cases tm <;> simp only [Term.inFrag, Bool.false_eq_true] at htm
            case br j => exact nx (sig_br sm race obs hsp hst hi) (by simp)
            case condBr c j₁ j₂ => exact nx (sig_condBr sm race obs hsp hst hi) (by simp)
            case ret v =>
              have hw0 : th.st.mem.mem.wins.headD 0 = 0 := by
                cases hws : th.st.mem.mem.wins with
                | nil => rfl
                | cons w ws => rw [hws] at hw; exact hw w (List.mem_cons_self ..)
              refine nx (sig_ret sm race obs hsp hst hi hrt hw0) ?_
              intro vs hv
              simp only [List.mem_singleton] at hv
              subst hv
              split <;> simp
        | env e =>
          obtain ⟨⟨dc, hdc⟩, hstart, hexit⟩ := hwf
          obtain ⟨dc', hdc', hin⟩ := hk
          rw [hdc] at hdc'
          cases hdc'
          have htc : ∀ f, dc.threadFn? = some f →
              threadCallAt? m (.exec (.env e) st) = some (f, dc, e, st) := by
            intro f hf
            simp [threadCallAt?, hexit, hstart, hdc, hf]
          unfold Decl.inFrag at hin
          split at hin
          · rename_i hf
            refine MoveSigP.mono sm race obs (sig_create sm race obs hsp hst (htc _ hf)) ?_
            rintro vs (hv | ⟨p, k, -, -, rfl | rfl | ⟨k', -, rfl⟩⟩)
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl <;> simp
            all_goals simp [accViews]
          · rename_i hf
            exact nx (sig_join sm race obs hsp hst (htc _ hf)) (by simp)
          · rename_i hf
            exact nx (sig_exit sm race obs hsp hst (htc _ hf) hw) (by simp)
          · exact absurd hin (by simp)
          · rename_i hf
            exact nx (sig_printf sm race obs hsp hst hdc (by simpa using hin) hexit) (by simp)

/-- **No parameter mark and no rooted window's exit** in any move of a well-formed thread of a
module of the fragment with no rooted window, in a module whose activations are never rooted
(the statement of `Bind/ThreadWalk/Mark.lean`): parameter marks come only from `gPush` at a rooted
activation, rooted exits only from `gExit` at a non-zero top of `GThread.wins`
(`Guess.lean:1300-1387`); by the kind of the control (`moves_noXmark`, `fence_ok_of_noXmark`). -/
theorem moves_noParMark (hfr : m.SumFrag = true) (hrt : m.rootsNoParam = true)
    (hsp : m.spawns = true) (hwf : ThrWf m th)
    (hroot : ∀ su, th.status = .run (.init su) → i = .root ∨ ∃ ct : CallTarget, su = pure ct)
    (_ha : ∀ a ∈ th.st.acts, a.id = 0) (hw : ∀ w ∈ th.st.mem.mem.wins, w = 0)
    (hea : CallApart th) :
    (∀ po k k' l, k.get i = some th → MoveOk (Pg pick m) po k i l k' →
      ∀ md, (.fence md : BLab O) ∈ movLabs sm race obs l →
        parOfLoc md.md md.acc = none ∧ winExitOfLoc md.md md.acc = none) ∧
    (∀ po k k' l f, k.get i = some th → MoveFault (Pg pick m) po k i l f k' →
      ∀ md, (.fence md : BLab O) ∈ movLabs sm race obs l →
        parOfLoc md.md md.acc = none ∧ winExitOfLoc md.md md.acc = none) := by
  have h := moves_noXmark sm race obs (i := i) hfr hrt hsp hwf hroot hw hea
  exact ⟨fun po k k' l hk hmv md hm =>
      fence_ok_of_noXmark sm race obs ((MoveSigP.noXmark_move sm race obs h hk).1 hmv) hm,
    fun po k k' l f hk hmv md hm =>
      fence_ok_of_noXmark sm race obs ((MoveSigP.noXmark_move sm race obs h hk).2 f hmv) hm⟩

end All

end LLVM2Lean.IR.ThreadWalk
