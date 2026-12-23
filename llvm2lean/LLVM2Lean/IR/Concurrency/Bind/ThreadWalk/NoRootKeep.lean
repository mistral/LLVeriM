import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.CtlNoRoot
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.CtlStack

/-!
# No move of the fragment roots an activation or a window (`noRoot_keep`, `noRootKeep_of`)
-/

set_option linter.unusedSectionVars false

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

namespace LLVM2Lean.IR.ThreadWalk

namespace NR

section Thr
variable {pk : Pick} {w : Who} {α β : Type}

theorem noRoot_set {m : Module} {x : GSh} {s : StG (GMem pk)} (h : NoRoot s) :
    NoRoot ((Pg pk m).L.set x s) := h

theorem ht_freeThreadStack : HT NoRoot (freeThreadStack (H := GMem pk)) (fun _ => NoRoot) := by
  unfold freeThreadStack
  refine HT.get_bind_inv fun s _ => ?_
  ht_zeta
  ht_zeta
  have hj : ∀ {γ : Type} (u : MG (GMem pk) γ), Fixes NW u → ∀ (rest : γ → MG (GMem pk) (Option String)), (∀ r, HT NoRoot (rest r) (fun _ => NoRoot)) → HT NoRoot (u >>= rest) (fun _ => NoRoot) :=
    fun u hu rest hr => HT.bind (ht_nr hu) hr
  refine HT.ite' (fun _ => hj _ (by nww) _ fun _ => ?_) (fun _ => ?_)
  all_goals
    refine HT.bind (ht_nr ?fx) fun _ => ?_
    case fx => nww
    refine HT.get_bind_inv fun _ _ => ?_
    refine HT.bind (ht_nr ?fx) fun _ => ?_
    case fx => nww
    refine HT.bind (ht_nr ?fx) fun _ => ?_
    case fx => nww
    refine HT.get_bind_inv fun _ _ => ?_
    refine HT.bind (ht_forIn _ _ fun _ _ => HT.bind ht_access_actExit fun _ => HT.pure' fun _ h => h)
      fun _ => ?_
    exact HT.pure' fun _ h => h

theorem ht_threadCall (m : Module) (t : Tid) {f : ThreadFn} (dc : Decl) (e : EnvFrame)
    (st : List CallFrame) (hf : f = .create ∨ f = .join ∨ f = .exit) :
    HT NoRoot (threadCall (H := GMem pk) m t f dc e st) (fun _ => NoRoot) := by
  rcases hf with rfl | rfl | rfl
  · refine ht_threadCall_create (R := fun _ => NoRoot) (S := fun _ _ => NoRoot)
      (C := fun _ => NoRoot) (ht_nr (nw_threadPrelude _ _ _)) (fun _ => ht_nr ?sf)
      (fun _ _ => ?sc) (fun _ => ht_nr ?ch) (fun _ _ => ht_nr ?fl)
      fun _ _ _ _ _ => HT.mono' (ht_nr ?ok) fun _ _ h => h
    case sc =>
      unfold singleClear
      ht_zeta
      refine HT.ite' (fun _ => ?_) (fun _ => HT.bind (ht_nr (by nww)) fun _ => ?_)
      all_goals exact ht_withLimits _ _ (ht_nr (by unfold storeArg; nww))
    case sf => unfold singleFirst?; nww
    all_goals nww
  all_goals unfold threadCall; refine HT.bind (ht_nr (nw_threadPrelude _ _ _)) fun args => ?_
  · rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, rest⟩⟩⟩ <;> dsimp only <;>
      (refine ht_nr ?fx; case fx => nww)
  · rcases args with _ | ⟨a0, _ | ⟨a1, rest⟩⟩ <;> dsimp only
    · refine ht_nr ?fx; case fx => nww
    · refine HT.get_bind_inv fun s _ => ?_
      refine HT.bind ht_freeThreadStack fun nf => ?_
      split
      · refine ht_nr ?fx; case fx => nww
      · exact HT.pure' fun _ h => h
    · refine ht_nr ?fx; case fx => nww

local macro "nra" : tactic => `(tactic| repeat' (first
    | exact HT.pure' fun _ h => h
    | ht_zeta
    | (refine HT.bind (ht_withLimits _ _ (ht_nr ?wl)) fun _ => ?_; case wl => nww)
    | (refine ht_nr ?fx; case fx => nww)
    | (refine HT.bind (ht_nr ?fx) fun _ => ?_; case fx => nww)
    | split
    | dsimp only))

set_option maxHeartbeats 1000000 in
theorem ht_answerStep (m : Module) (a : ThreadAnswer) (e : EnvFrame) (st : List CallFrame) :
    HT NoRoot (answerStep (H := GMem pk) m a e st) (fun _ => NoRoot) := by
  unfold answerStep
  refine HT.bind (ht_nr (by nww)) fun dc => ?_
  ht_zeta
  split
  · nra
  · refine HT.bind (ht_failedStore _ _ _) fun why => ?_
    simp only [pure_bind]
    cases why with
    | none =>
      refine HT.pre (P' := NoRoot) ?_ fun _ h => h rfl
      nra
    | some y =>
      refine HT.pre (P' := fun _ => True) ?_ fun _ _ => trivial
      refine HT.bind HT.any fun _ => ?_
      dsimp only
      exact HT.bind (Q := fun _ _ => False) (fun _ _ _ _ _ _ hr => by cases hr) fun _ => HT.of_false
  · nra
  · nra

theorem ht_machStep {m : Module} {i : Tid} {ms : MState CallTarget CallFrame Ret}
    {P : StG (GMem pk) → Prop}
    (h : HT P (mstep (sem (H := GMem pk) {} m) ms) (fun _ => NoRoot)) :
    HT P (machStep (H := GMem pk) {} m i ms) (fun _ => NoRoot) := by
  unfold machStep
  refine HT.get_bind_inv fun s₀ _ => ?_
  refine HT.bind h fun x => ?_
  refine HT.get_bind fun s₁ hs₁ => ?_
  have hk : HT (fun s' => NoRoot s' ∧ s' = s₁)
      (threadActNext (H := GMem pk) i.enc s₀.nextAct s₁.nextAct >>= fun n =>
        (set { s₁ with nextAct := n,
                       deferWhy := tailDeclNote m (LHeap.wholeMem (GMem pk)).isNone i s₁.spawned
                         s₁.stack x s₁.deferWhy } : MG (GMem pk) PUnit) >>= fun _ => pure x)
      (fun _ => NoRoot) := by
    refine HT.pre (P' := NoRoot) ?_ fun _ h => h.1
    refine HT.bind (ht_nr (nw_threadActNext _ _ _)) fun n => ?_
    refine HT.bind (Q := fun _ => NoRoot) (fun _ _ _ _ _ _ hr => by cases hr; exact hs₁) fun _ =>
      HT.pure' fun _ h => h
  split
  · split
    · simpa using hk
    · exact HT.bind (Q := fun _ _ => False) HT.throw' fun _ => HT.of_false
  · simpa using hk

theorem ht_tstepT_mach {m : Module} {i : Tid} {ms : MState CallTarget CallFrame Ret}
    {A : StG (GMem pk)} (hn : threadCallAt? m ms = none)
    (h : HT (fun s => NoRoot s ∧ s.addrs = A.addrs) (mstep (sem (H := GMem pk) {} m) ms)
      (fun _ => NoRoot)) :
    HT (fun s => NoRoot s ∧ s.addrs = A.addrs) (tstepT (H := GMem pk) {} m i (.mach ms))
      (fun _ => NoRoot) := by
  unfold tstepT
  refine HT.bind HT.modify' fun _ => HT.pre (P' := fun s => NoRoot s ∧ s.addrs = A.addrs) ?_
    fun s ⟨s0, h, hs⟩ => by
      subst hs; exact h
  dsimp only
  rw [hn]
  dsimp only
  refine HT.bind (ht_machStep h) fun x => ?_
  rcases x with s' | r
  · exact HT.pure' fun _ h => h
  · exact ht_nr (nw_threadEnd _ _)

theorem ht_tstepT_init {m : Module} {i : Tid} (f : FnId) (args : List Val) :
    HT NoRoot (tstepT (H := GMem pk) {} m i (.init (entrySetup m f args))) (fun _ => NoRoot) := by
  unfold tstepT
  refine HT.bind HT.modify' fun _ => HT.pre (P' := NoRoot) ?_ fun s ⟨s0, h, hs⟩ => by
    subst hs; exact h
  refine ht_nr (Fixes.map ?_)
  by_cases hi : ‹Who›.tid = .root
  · rw [initStep_eq _ hi]; unfold entrySetup
    exact Fixes.bind (Fixes.bind (nw_initModule m) fun _ => Fixes.pure' _) fun _ => Fixes.pure' _
  · rw [initStep_eq_child _ hi]; unfold entrySetup
    refine Fixes.bind ?_ fun p => Fixes.bind (Fixes.bind (nw_initModule m) fun _ => Fixes.pure' _)
      fun _ => Fixes.bind ?_ fun _ => Fixes.pure' _
    · unfold errnoNew; nww
    · unfold errnoInit; nww

/-- **A spawned thread's set-up keeps no root** (`childCtl`'s `.init (pure ct)`): its `errno`
block's allocation and write (`errnoNew`, `errnoInit`), then its start call. -/
theorem ht_tstepT_init_pure {m : Module} {i : Tid} (ct : CallTarget) :
    HT NoRoot (tstepT (H := GMem pk) {} m i (.init (pure ct))) (fun _ => NoRoot) := by
  unfold tstepT
  refine HT.bind HT.modify' fun _ => HT.pre (P' := NoRoot) ?_ fun s ⟨s0, h, hs⟩ => by
    subst hs; exact h
  refine ht_nr (Fixes.map ?_)
  by_cases hi : ‹Who›.tid = .root
  · rw [initStep_eq _ hi]
    exact Fixes.bind (Fixes.pure' _) fun _ => Fixes.pure' _
  · rw [initStep_eq_child _ hi]
    refine Fixes.bind ?_ fun _ => Fixes.bind (Fixes.pure' _) fun _ =>
      Fixes.bind ?_ fun _ => Fixes.pure' _
    · unfold errnoNew; nww
    · unfold errnoInit; nww

/-- **The bridge, from the step's address table**: a triple of `tstepT` keeping `NoRoot` from a
state with `st₀`'s table is the step's. -/
theorem stepCtl_nrA {m : Module} {i : Tid} {c : TCtlG (GMem pk)} {st₀ : StG (GMem pk)}
    (hsp : m.spawns = true)
    (h : HT (fun s => NoRoot s ∧ s.addrs = st₀.addrs)
      (haveI : Who := Who.ofTid i; tstepT (H := GMem pk) {} m i c) (fun _ => NoRoot))
    (hat : NoRoot st₀) :
    StepCtl pk m i c st₀ fun _ s₁ => NoRoot s₁ := by
  intro o x l nx s₁ hr
  rw [pg_step hsp] at hr
  letI : Who := Who.ofTid i
  exact HT.bind h (fun a => ht_raiseDeferred (pick := pk) (Q := fun _ s => NoRoot s) a)
    o ((Pg pk m).L.set x st₀) l nx s₁ ⟨hat, rfl⟩ hr

/-- **The bridge**: a triple of `tstepT` keeping `NoRoot` is the step's. -/
theorem stepCtl_nr {m : Module} {i : Tid} {c : TCtlG (GMem pk)} {st₀ : StG (GMem pk)}
    (hsp : m.spawns = true)
    (h : HT NoRoot (haveI : Who := Who.ofTid i; tstepT (H := GMem pk) {} m i c) (fun _ => NoRoot))
    (hat : NoRoot st₀) :
    StepCtl pk m i c st₀ fun _ s₁ => NoRoot s₁ := by
  intro o x l nx s₁ hr
  rw [pg_step hsp] at hr
  letI : Who := Who.ofTid i
  exact HT.bind h (fun a => ht_raiseDeferred (pick := pk) (Q := fun _ s => NoRoot s) a)
    o ((Pg pk m).L.set x st₀) l nx s₁ hat hr

theorem ht_tstepT_thr {m : Module} {i : Tid} {ms : MState CallTarget CallFrame Ret} {f : ThreadFn}
    {dc : Decl} {e : EnvFrame} {st : List CallFrame}
    (hth : threadCallAt? m ms = some (f, dc, e, st)) (hf : f = .create ∨ f = .join ∨ f = .exit) :
    HT NoRoot (tstepT (H := GMem pk) {} m i (.mach ms)) (fun _ => NoRoot) := by
  unfold tstepT
  refine HT.bind HT.modify' fun _ => HT.pre (P' := NoRoot) ?_ fun s ⟨s0, h, hs⟩ => by
    subst hs; exact h
  dsimp only
  rw [hth]
  exact ht_threadCall _ _ _ _ _ hf

theorem ht_tstepT_answer {m : Module} {i : Tid} (a : ThreadAnswer) (e : EnvFrame)
    (st : List CallFrame) :
    HT NoRoot (tstepT (H := GMem pk) {} m i (.answer a e st)) (fun _ => NoRoot) := by
  unfold tstepT
  refine HT.bind HT.modify' fun _ => HT.pre (P' := NoRoot) ?_ fun s ⟨s0, h, hs⟩ => by
    subst hs; exact h
  exact ht_answerStep _ _ _ _

/-- **Exit processing** (an environment frame with its exit pending) keeps no root. -/
theorem ht_tstepT_exit {m : Module} {i : Tid} (hfr : m.SumFrag = true) (hrt : m.rootsNoParam = true)
    {e : EnvFrame} {st : List CallFrame} (hx : e.exit ≠ none) {A : StG (GMem pk)} :
    HT (fun s => NoRoot s ∧ s.addrs = A.addrs) (tstepT (H := GMem pk) {} m i (.mach (.exec (.env e) st)))
      (fun _ => NoRoot) := by
  have hn : threadCallAt? m (.exec (.env e) st) = none := by
    cases he : e.exit with
    | none => exact absurd he hx
    | some _ => simp [threadCallAt?, he]
  refine ht_tstepT_mach hn (ht_mstep hfr hrt (fun _ _ h => nomatch h) (fun e' st' h => ?_)
    (fun _ _ h => nomatch h))
  cases h
  cases he : e.exit with
  | none => exact absurd he hx
  | some how => exact ⟨how, rfl⟩

end Thr

end NR

section Step
variable {pick : Pick} {m : Module} {i : Tid}

/-- The fragment's thread-library calls are `pthread_create`, `pthread_join`, `pthread_exit`. -/
theorem threadFn3 (hfr : m.SumFrag = true) {ms : MState CallTarget CallFrame Ret} {f : ThreadFn}
    {dc : Decl} {e : EnvFrame} {st : List CallFrame} (h : threadCallAt? m ms = some (f, dc, e, st)) :
    f = .create ∨ f = .join ∨ f = .exit := by
  cases ms with
  | exec cf st' =>
    cases cf with
    | env e' =>
      simp only [threadCallAt?] at h
      split at h
      · split at h
        · rename_i dc' hdc
          obtain ⟨f', hf', hff⟩ := Option.map_eq_some_iff.mp h
          have hff1 : f' = f := (Prod.mk.inj hff).1
          subst hff1
          have hin := decl_inFrag hfr hdc
          unfold Decl.inFrag at hin
          rw [hf'] at hin
          revert hin; cases f' <;> simp
        · cases h
      · cases h
    | fn _ => simp [threadCallAt?] at h
  | call _ _ => simp [threadCallAt?] at h
  | ret _ _ => simp [threadCallAt?] at h

/-- **A step of the fragment keeps no root**: from a control that is `CtlWfE` (well formed with a
well-formed stack, the start frame's exit, a call of no function) or `CtlExit` (exit processing
above a well-formed stack), a step from a state with no rooted activation or window leaves none. -/
theorem ctl_noRoot {c : TCtlG (GMem pick)} {st₀ : StG (GMem pick)} (hsp : m.spawns = true)
    (hfr : m.SumFrag = true) (hrt : m.rootsNoParam = true) (hc : CtlWfE m c ∨ CtlExit m c)
    (h0 : NoRoot st₀)
    (hea : ∀ ct st f, c = .mach (.call ct st) → ct.code = .fn f → st₀.errnoArg ct.args = false) :
    StepCtl pick m i c st₀ fun _ s₁ => NoRoot s₁ := by
  letI : Who := Who.ofTid i
  rcases hc with (⟨hcw, -⟩ | ⟨e, rfl, hx⟩ | ⟨ct, st, f, rfl, -, -, hks⟩) | hce
  · cases c with
    | init su =>
      rcases hcw with ⟨f, args, rfl⟩ | ⟨ct, rfl, -⟩
      · exact NR.stepCtl_nr hsp (NR.ht_tstepT_init f args) h0
      · exact NR.stepCtl_nr hsp (NR.ht_tstepT_init_pure ct) h0
    | mach ms =>
      cases ms with
      | call ct st =>
        exact NR.stepCtl_nrA hsp (NR.ht_tstepT_mach rfl (NR.ht_mstep hfr hrt
          (fun _ _ h => by cases h; exact ⟨hcw.2, fun f hf => hea ct st f rfl hf⟩)
          (fun _ _ h => nomatch h) (fun _ _ h => nomatch h))) h0
      | ret r st =>
        exact NR.stepCtl_nrA hsp (NR.ht_tstepT_mach rfl (NR.ht_mstep hfr hrt
          (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (fun _ _ h => by cases h; exact hcw))) h0
      | exec cf st =>
        cases cf with
        | fn fr =>
          exact NR.stepCtl_nrA hsp (NR.ht_tstepT_mach rfl (NR.ht_mstep hfr hrt
            (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h))) h0
        | env e =>
          obtain ⟨⟨dc, hd⟩, hs, hx⟩ := hcw
          cases htf : dc.threadFn? with
          | some f =>
            have hth : threadCallAt? m (.exec (.env e) st) = some (f, dc, e, st) := by
              simp [threadCallAt?, hx, hs, hd, htf]
            exact NR.stepCtl_nr hsp (NR.ht_tstepT_thr hth (threadFn3 hfr hth)) h0
          | none =>
            have hin := decl_inFrag hfr hd
            have hb : dc.builtin? = some .printf := by simpa [Decl.inFrag, htf] using hin
            exact fun o x l nx s₁ hr => (ctl_printf hsp hd hb hs hx o x l nx s₁ hr).elim
    | answer a e st => exact NR.stepCtl_nr hsp (NR.ht_tstepT_answer a e st) h0
    | sync _ _ _ => exact hcw.elim
    | wait _ _ => exact hcw.elim
  · exact NR.stepCtl_nrA hsp (NR.ht_tstepT_exit hfr hrt hx) h0
  · exact NR.stepCtl_nrA hsp (NR.ht_tstepT_mach rfl (NR.ht_mstep hfr hrt
      (fun _ _ h => by cases h; exact ⟨hks, fun f' hf' => hea _ _ f' rfl hf'⟩)
      (fun _ _ h => nomatch h) (fun _ _ h => nomatch h))) h0
  · cases c with
    | mach ms =>
      cases ms with
      | exec cf st =>
        cases cf with
        | env e =>
          refine NR.stepCtl_nrA hsp (NR.ht_tstepT_exit hfr hrt ?_) h0
          rcases hce.1 with h | ⟨v, h⟩ <;> rw [h] <;> exact Option.some_ne_none _
        | fn _ => exact hce.elim
      | call _ _ => exact hce.elim
      | ret _ _ => exact hce.elim
    | _ => exact hce.elim

end Step

section Move
variable {pick : Pick} {m : Module} {i : Tid} {th : ThrG pick}

/-- **No move roots an activation or a window**, for a thread whose controls are `CtlWfE` or
`CtlExit`: the moving thread and any thread the move creates (a child, `StG.child`, has none). -/
theorem noRoot_move {po : POrc} {k k' : Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret}
    {l : List (Ev Event BAcc)} (hfr : m.SumFrag = true) (hrt : m.rootsNoParam = true)
    (hsp : m.spawns = true) (hst : StatusAll (fun c => CtlWfE m c ∨ CtlExit m c) th.status)
    (h0 : NoRoot th.st) (hea : CallApart th) (hk : k.get i = some th)
    (hmv : MoveOk (Pg pick m) po k i l k')
    {t : Tid} {th' : ThrG pick} (ht : k'.get t = some th') (hnew : t = i ∨ k.get t = none) :
    NoRoot th'.st := by
  cases hs : th.status with
  | run c =>
    rw [hs] at hst
    obtain ⟨l₀, nx, s₁, hr, rfl⟩ := moveOk_step hk hs hmv
    have hs₁ : NoRoot s₁ := ctl_noRoot hsp hfr hrt hst h0
      (fun ct st f hc hf => hea ct st f (by rw [hs, hc]) hf) (po.thr i) k.mem l₀ nx s₁ hr
    rcases hnew with rfl | hn
    · rw [after_get_self hk] at ht
      cases ht
      exact hs₁
    · obtain ⟨c₀, s₀, kk, kd, rfl, -, hus, -⟩ := after_get_new hk hn ht
      have hc : ∀ s e st, c ≠ .sync s e st := by
        rintro s e st rfl
        rcases hst with (⟨hcw, -⟩ | ⟨_, h, _⟩ | ⟨_, _, _, h, _⟩) | hce
        · exact hcw
        · cases h
        · cases h
        · exact hce
      have h1 := ctl_child (i := i) (st₀ := th.st) hsp hc (fun _ _ _ _ _ _ h => threadFn3 hfr h)
        (po.thr i) k.mem l₀ _ s₁ hr c₀ s₀ kk kd rfl
      rw [hus, h1]
      exact NR.noRoot_child _
  | blocked w =>
    rw [hs] at hst
    cases w with
    | join u kr =>
      rcases hnew with rfl | hn
      · obtain ⟨r, th'', h1, -, h3⟩ := ctl_wake hk hs hmv
        rw [h1] at ht
        cases ht
        rw [h3]
        exact h0
      · rw [wake_no_new hk hs hmv hn] at ht
        cases ht
    | _ => exact hst.elim
  | done r =>
    unfold MoveOk move at hmv
    rw [hk] at hmv
    simp [hs] at hmv

/-- **No move roots an activation or a window** (`noRoot_keep`): a move of a thread that is
well formed (`ThrWfS`) or in exit processing (`ThrExit`), with no rooted activation or window,
leaves none, in the thread or in a thread it creates. -/
theorem noRoot_keep {po : POrc} {k k' : Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret}
    {l : List (Ev Event BAcc)} (hfr : m.SumFrag = true) (hrt : m.rootsNoParam = true)
    (hsp : m.spawns = true) (hen : m.entryBlocks = true) (hwf : ThrWfS m th ∨ ThrExit m th)
    (ha : ∀ a ∈ th.st.acts, a.id = 0) (hw : ∀ w ∈ th.st.mem.mem.wins, w = 0) (hea : CallApart th)
    (hk : k.get i = some th) (hmv : MoveOk (Pg pick m) po k i l k')
    {t : Tid} {th' : ThrG pick} (ht : k'.get t = some th') (hnew : t = i ∨ k.get t = none) :
    (∀ a ∈ th'.st.acts, a.id = 0) ∧ (∀ w ∈ th'.st.mem.mem.wins, w = 0) := by
  have _ := hen
  have hst : StatusAll (fun c => CtlWfE m c ∨ CtlExit m c) th.status := by
    rcases hwf with hwf | hwf
    · unfold ThrWfS at hwf
      revert hwf
      cases th.status with
      | run c => exact fun h => .inl (.inl h.1)
      | blocked w =>
        cases w with
        | join _ kr => exact fun h r => .inl (.inl (h r).1)
        | _ => exact fun h => h.elim
      | done _ => exact fun _ => trivial
    · unfold ThrExit at hwf
      revert hwf
      cases th.status with
      | run c => exact fun h => .inr h
      | _ => exact fun h => h.elim
  exact noRoot_move hfr hrt hsp hst ⟨ha, hw⟩ hea hk hmv ht hnew

/-- **`NoRootKeep`** (`WinFollows.lean`): no move of a thread whose controls are `CtlWfE` roots an
activation or a window. -/
theorem noRootKeep_of (hrt : m.rootsNoParam = true) (hfr : m.SumFrag = true)
    (hsp : m.spawns = true) (hen : m.entryBlocks = true) : NoRootKeep pick m := by
  have _ := hen
  intro po k k' i th l t th' hst h0 hea hk hmv ht hnew
  exact noRoot_move hfr hrt hsp (StatusAll.mono (fun _ h => .inl h) hst) h0 hea hk hmv ht hnew

end Move

end LLVM2Lean.IR.ThreadWalk
