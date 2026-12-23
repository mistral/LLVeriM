import Equiv.Ops.PlainActsF4
import Equiv.Whole.ArgvStrAccessFree

/-!
# A walk along `ReachL`, generic in the state predicate

`ArgvStrAccessFree.accessFree_reachL` carries `accessFree` and the frame facts `FreeMS` along
`ReachL`, from one lemma per piece of `sem {} m` (`FreeArms`). Here the same induction, generic:

* in the **state predicate** `P : St → Bool` (`PF` for `ActsReachU`, `PF && lastNF` for
  the linked instance, `accessFree` itself): each piece keeps it from `true`
  (`FixesFrom P true`);
* in the **frame invariant** `I : FrameInv` (what a pending call, the running frame and a
  suspended frame satisfy; `FrameInv.free` is `FreeMS`'s facts): each piece returns frames that
  keep it (`Rets`), as `FreeArms`;
* in the set-up's arguments `args` (the start premise `StartOk` names what the set-up gives).

`Arms m P I` has one field per piece; `mstep_arms`, `machineT_arms` and `reachL_arms` are the
twins of `mstep_free`, `machineT_free` and `accessFree_reachL`. `Arms.ofFree` re-reads `FreeArms`
as `Arms m (·.accessFree) FrameInv.free`, and `stepOk_free`/`resumeOk_free` convert the frame
facts, so the `Rets` halves of `FreeArms`' pieces are reused as they are.
-/

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.CallKept

set_option autoImplicit false

namespace Equiv.Whole.PlainActsWalk

open Equiv.Whole (ReachL)

/-! ## The frame invariant -/

/-- **What the frames of a machine state satisfy**: a pending call (`call`), the running frame
(`run`), a suspended frame (`susp`). -/
structure FrameInv where
  call : CallTarget → Prop
  run : CallFrame → Prop
  susp : CallFrame → Prop

/-- The frame invariant of a machine state. -/
def MS (I : FrameInv) : MState CallTarget CallFrame Ret → Prop
  | .call c st => I.call c ∧ ∀ fr ∈ st, I.susp fr
  | .exec fr st => I.run fr ∧ ∀ fr ∈ st, I.susp fr
  | .ret _ st => ∀ fr ∈ st, I.susp fr

/-- What a frame step returns keeps `MS I`: a continuing frame, or a call and its suspended
caller. -/
def StepOk (I : FrameInv) : StepRes → Prop
  | .inl fr => I.run fr
  | .inr (.inl _) => True
  | .inr (.inr (c, susp)) => I.call c ∧ I.susp susp

/-- What a resumption returns keeps `MS I`. -/
def ResumeOk (I : FrameInv) : CallFrame ⊕ Ret → Prop
  | .inl fr => I.run fr
  | .inr _ => True

/-! ## The arms -/

/-- **The pieces of `sem {} m` keep `P` from `true` and the frame invariant `I`.** -/
structure Arms (m : Module) (P : St → Bool) (I : FrameInv) : Prop where
  init : ∀ c : CallTarget, I.call c →
    (letI : Who := Who.main; FixesFrom P true (IR.init (H := Mem) {} m c : M CallFrame)) ∧
    (letI : Who := Who.main; Rets I.run (IR.init (H := Mem) {} m c : M CallFrame))
  fnStep : ∀ fr : FnFrame, I.run (.fn fr) →
    (letI : Who := Who.main; FixesFrom P true (IR.fnStep (H := Mem) {} m fr : M StepRes)) ∧
    (letI : Who := Who.main; Rets (StepOk I) (IR.fnStep (H := Mem) {} m fr : M StepRes))
  envStep : ∀ e : EnvFrame, I.run (.env e) →
    (letI : Who := Who.main; FixesFrom P true (IR.envStep (H := Mem) {} m e : M StepRes)) ∧
    (letI : Who := Who.main; Rets (StepOk I) (IR.envStep (H := Mem) {} m e : M StepRes))
  fnResume : ∀ (fr : FnFrame) (r : Ret), I.susp (.fn fr) →
    (letI : Who := Who.main;
      FixesFrom P true (IR.fnResume (H := Mem) m fr r : M (CallFrame ⊕ Ret))) ∧
    (letI : Who := Who.main; Rets (ResumeOk I) (IR.fnResume (H := Mem) m fr r : M (CallFrame ⊕ Ret)))
  envResume : ∀ (e : EnvFrame) (r : Ret), I.susp (.env e) →
    (letI : Who := Who.main;
      FixesFrom P true (EnvFrame.resume (H := Mem) e r : M (CallFrame ⊕ Ret))) ∧
    (letI : Who := Who.main;
      Rets (ResumeOk I) (EnvFrame.resume (H := Mem) e r : M (CallFrame ⊕ Ret)))

/-! ## One machine step -/

private theorem rets_map_of {ε σ E α β : Type} {Q' : β → Prop} {Q : α → Prop} {x : SemM ε σ E α}
    {f : α → β} (hx : Rets Q x) (hf : ∀ a, Q a → Q' (f a)) : Rets Q' (f <$> x) := by
  rw [map_eq_pure_bind]
  exact Rets.bind_of hx fun a ha => Rets.pure (hf a ha)

private theorem fixesFrom_map {P : St → Bool} {α β : Type} {x : M α} {g : α → β}
    (h : FixesFrom P true x) : FixesFrom P true (g <$> x) := by
  rw [map_eq_pure_bind]
  exact FixesFrom.bind h fun _ => FixesFrom.of_fixes (Fixes.pure' _)

/-- **A machine step keeps `P` and `MS I`**, from the arms. -/
theorem mstep_arms {m : Module} {P : St → Bool} {I : FrameInv} (h : Arms m P I)
    {ms : MState CallTarget CallFrame Ret} (hms : MS I ms) :
    (letI : Who := Who.main;
      FixesFrom P true (mstep (sem (H := Mem) {} m) ms : M (MState CallTarget CallFrame Ret ⊕ Ret))) ∧
    (letI : Who := Who.main;
      Rets (fun x => ∀ ms', x = .inl ms' → MS I ms')
        (mstep (sem (H := Mem) {} m) ms : M (MState CallTarget CallFrame Ret ⊕ Ret))) := by
  letI : Who := Who.main
  cases ms with
  | call c st =>
    obtain ⟨hc, hst⟩ := hms
    obtain ⟨k, r⟩ := h.init c hc
    exact ⟨fixesFrom_map k, rets_map_of r fun fr hfr ms' e => by cases e; exact ⟨hfr, hst⟩⟩
  | exec fr st =>
    obtain ⟨hfr, hst⟩ := hms
    have hk : ∀ x : StepRes, StepOk I x → ∀ ms', execK st x = .inl ms' → MS I ms' := by
      intro x hx ms' e
      rcases x with fr' | r | ⟨c, susp⟩
      · cases e; exact ⟨hx, hst⟩
      · cases e; exact hst
      · cases e
        refine ⟨hx.1, fun f hf => ?_⟩
        rcases List.mem_cons.mp hf with h' | h'
        · subst h'; exact hx.2
        · exact hst f h'
    cases fr with
    | fn fr =>
      obtain ⟨k, r⟩ := h.fnStep fr hfr
      exact ⟨fixesFrom_map k, rets_map_of r hk⟩
    | env e =>
      obtain ⟨k, r⟩ := h.envStep e hfr
      exact ⟨fixesFrom_map k, rets_map_of r hk⟩
  | ret r st =>
    cases st with
    | nil => exact ⟨FixesFrom.of_fixes (Fixes.pure' _), Rets.pure fun _ e => by cases e⟩
    | cons susp st =>
      have htl : ∀ f ∈ st, I.susp f := fun f hf => hms f (List.mem_cons_of_mem _ hf)
      have hk : ∀ x : CallFrame ⊕ Ret, ResumeOk I x → ∀ ms', retK st x = .inl ms' → MS I ms' := by
        intro x hx ms' e
        rcases x with fr' | r'
        · cases e; exact ⟨hx, htl⟩
        · cases e; exact htl
      cases susp with
      | fn fr =>
        obtain ⟨k, r⟩ := h.fnResume fr r (hms (.fn fr) List.mem_cons_self)
        exact ⟨fixesFrom_map k, rets_map_of r hk⟩
      | env e =>
        obtain ⟨k, r⟩ := h.envResume e r (hms (.env e) List.mem_cons_self)
        exact ⟨fixesFrom_map k, rets_map_of r hk⟩

/-- **`machineT` keeps `P`**: a machine step that continues, from a state with `P`, by a step
that keeps it and admits `Q`, reaches a state with `P` that `Q` admits. -/
theorem machineT_arms {m : Module} {o : Orc} {P : St → Bool}
    {Q : MState CallTarget CallFrame Ret → Prop} {x x' : MCfg} {l : List Event}
    (hk : FixesFrom P true (haveI : Who := Who.main;
      (mstep (sem {} m) x.1 : M (MState CallTarget CallFrame Ret ⊕ Ret))))
    (hr : Rets (fun y => ∀ ms', y = .inl ms' → Q ms')
      (haveI : Who := Who.main; (mstep (sem {} m) x.1 : M (MState CallTarget CallFrame Ret ⊕ Ret))))
    (hs : P x.2 = true)
    (hx : machineT {} m o x = .ret l (.inl x')) : Q x'.1 ∧ P x'.2 = true := by
  obtain ⟨ms, s⟩ := x
  obtain ⟨ms', s'⟩ := x'
  unfold machineT SemM.cstep at hx
  dsimp only at hx hk hr hs ⊢
  revert hk hr hx
  generalize (haveI : Who := Who.main;
    (mstep (sem {} m) ms : M (MState CallTarget CallFrame Ret ⊕ Ret))) = c
  intro hk hr hx
  cases hrun : c.run o s with
  | div d => rw [hrun] at hx; cases hx
  | ret l0 p =>
    obtain ⟨y, s0⟩ := p
    rw [hrun, T.map_ret] at hx
    rcases y with err | y
    · simp [route] at hx
    · rcases y with y | y
      · simp only [route, T.ret.injEq, Sum.inl.injEq, Prod.mk.injEq] at hx
        obtain ⟨-, rfl, rfl⟩ := hx
        exact ⟨hr o s l0 _ s0 hrun _ rfl, hk o s l0 _ s0 hs hrun⟩
      · simp [route] at hx

/-! ## The run -/

/-- **The start premise**: every set-up run (`mainSetupG m f args`) ends in a state with `P` and a
call that `I` admits, and the start frame (`EnvFrame.start`, `rootStack`) is a suspended frame
`I` admits. -/
structure StartOk (m : Module) (f : FnId) (args : M (List Val)) (o : Orc) (P : St → Bool)
    (I : FrameInv) : Prop where
  setup : ∀ {l : List Event} {c : CallTarget} {s : St},
    (mainSetupG m f args).run o St.init = .ret l (.ok c, s) → P s = true ∧ I.call c
  root : I.susp (.env EnvFrame.start)

/-- **`MS I` and `P` at every `ReachL` configuration**, from the arms and the start. -/
theorem reachL_arms {m : Module} {f : FnId} {args : M (List Val)} {o : Orc} {P : St → Bool}
    {I : FrameInv} (h : Arms m P I) (h0 : StartOk m f args o P I) {x : MCfg}
    (hx : ReachL m f args o x) : MS I x.1 ∧ P x.2 = true := by
  induction hx with
  | start hrun =>
    obtain ⟨hP, hc⟩ := h0.setup hrun
    refine ⟨⟨hc, fun fr hfr => ?_⟩, hP⟩
    simp only [rootStack, List.mem_singleton] at hfr
    subst hfr; exact h0.root
  | step _ hstep ih =>
    obtain ⟨k, r⟩ := mstep_arms h ih.1
    exact machineT_arms k r ih.2 hstep

/-! ## `FreeMS`'s frame facts as a `FrameInv` -/

/-- `ArgvStrAccessFree`'s frame facts: a call has no site attributes, an environment frame has
the default `memory(...)`, a suspended function frame waits for a plain call's result. -/
def FrameInv.free : FrameInv where
  call c := c.site = {}
  run := ArgvStrEq.EnvMemOk
  susp := ArgvStrEq.SuspOk

theorem ms_free (ms : MState CallTarget CallFrame Ret) : MS FrameInv.free ms ↔ ArgvStrEq.FreeMS ms := by
  cases ms <;> rfl

theorem stepOk_free (x : StepRes) : StepOk FrameInv.free x ↔ ArgvStrEq.StepResOk x := by
  rcases x with _ | _ | ⟨_, _⟩ <;> rfl

theorem resumeOk_free (x : CallFrame ⊕ Ret) : ResumeOk FrameInv.free x ↔ ArgvStrEq.ResumeOk x := by
  rcases x with _ | _ <;> rfl

theorem rets_stepOk_free {x : M StepRes} (h : Rets ArgvStrEq.StepResOk x) :
    Rets (StepOk FrameInv.free) x :=
  fun o s l a s₁ hr => (stepOk_free a).2 (h o s l a s₁ hr)

theorem rets_resumeOk_free {x : M (CallFrame ⊕ Ret)} (h : Rets ArgvStrEq.ResumeOk x) :
    Rets (ResumeOk FrameInv.free) x :=
  fun o s l a s₁ hr => (resumeOk_free a).2 (h o s l a s₁ hr)

/-- **`FreeArms` is `Arms` at `accessFree` and `FrameInv.free`** (the old walk as an instance). -/
theorem Arms.ofFree {m : Module} (h : ArgvStrEq.FreeArms m) :
    Arms m (fun s => s.accessFree) FrameInv.free where
  init c hc := h.init c hc
  fnStep fr _ := ⟨(h.fnStep fr).1, rets_stepOk_free (h.fnStep fr).2⟩
  envStep e he := ⟨(h.envStep e he).1, rets_stepOk_free (h.envStep e he).2⟩
  fnResume fr r hk := ⟨(h.fnResume fr r hk).1, rets_resumeOk_free (h.fnResume fr r hk).2⟩
  envResume e r he := ⟨(h.envResume e r he).1, rets_resumeOk_free (h.envResume e r he).2⟩

/-- **The `PF` arms over `FreeMS`'s frame facts**: the `Rets` halves are `FreeArms`', only the
`KeepsPF` halves are new. -/
structure PFArms (m : Module) : Prop where
  init : ∀ c : CallTarget, c.site = {} →
    (letI : Who := Who.main; Equiv.Ops.KeepsPF (IR.init (H := Mem) {} m c : M CallFrame))
  fnStep : ∀ fr : FnFrame,
    (letI : Who := Who.main; Equiv.Ops.KeepsPF (IR.fnStep (H := Mem) {} m fr : M StepRes))
  envStep : ∀ e : EnvFrame, e.attrs.mem = {} →
    (letI : Who := Who.main; Equiv.Ops.KeepsPF (IR.envStep (H := Mem) {} m e : M StepRes))
  fnResume : ∀ (fr : FnFrame) (r : Ret), fr.k = .inst →
    (letI : Who := Who.main; Equiv.Ops.KeepsPF (IR.fnResume (H := Mem) m fr r : M (CallFrame ⊕ Ret)))
  envResume : ∀ (e : EnvFrame) (r : Ret), e.attrs.mem = {} →
    (letI : Who := Who.main;
      Equiv.Ops.KeepsPF (EnvFrame.resume (H := Mem) e r : M (CallFrame ⊕ Ret)))

/-- **`Arms` at `PF`** from the `KeepsPF` halves and `FreeArms`' `Rets` halves. -/
theorem PFArms.arms {m : Module} (hp : PFArms m) (h : ArgvStrEq.FreeArms m) :
    Arms m Equiv.Ops.PF FrameInv.free where
  init c hc := ⟨hp.init c hc, (h.init c hc).2⟩
  fnStep fr _ := ⟨hp.fnStep fr, rets_stepOk_free (h.fnStep fr).2⟩
  envStep e he := ⟨hp.envStep e he, rets_stepOk_free (h.envStep e he).2⟩
  fnResume fr r hk := ⟨hp.fnResume fr r hk, rets_resumeOk_free (h.fnResume fr r hk).2⟩
  envResume e r he := ⟨hp.envResume e r he, rets_resumeOk_free (h.envResume e r he).2⟩

/-! ## The start at `PF` -/

/-- "No root, no activation": the set-up's invariant, under which `PF` holds. -/
def NoAct (s : St) : Prop := s.tagged = false ∧ s.acts = []

theorem PF_of_noAct {s : St} (h : NoAct s) : Equiv.Ops.PF s = true := by
  obtain ⟨ht, ha⟩ := h
  simp [Equiv.Ops.PF, StG.accessFree, HeapReg.quiet_mem, ht, ha]

/-- **A set-up whose arguments keep `NoAct` keeps it**: `initModule` keeps it
(`EntryF6LSet.initModule_keeps`), the arguments by `hargs`. -/
theorem kt_mainSetupG {p : Equiv.Fragment.Prog} {m : Module} (hc : Equiv.Corr.CorrP p m) {f : FnId}
    {args : M (List Val)}
    (hargs : (letI : Who := Who.main; KT NoAct args (fun _ => NoAct))) :
    KT NoAct (mainSetupG m f args : M CallTarget) (fun _ => NoAct) := by
  letI : Who := Who.main
  unfold mainSetupG
  refine (Equiv.Whole.EntryF6LSet.initModule_keeps NoAct
    (Equiv.Whole.EntryF6LSet.initFixesId_of_corr hc)
    (fun s k h => by simpa [NoAct, HasTicks.bump, HasTicks.setTicks] using h)
    (fun s _ h => by simpa [NoAct] using h)
    (fun s _ h => by simpa [NoAct, StG.setAddrs] using h)).bind fun _ => ?_
  exact hargs.bind fun _ => KT.pure _ fun _ h => h

/-- **The set-up ends at `PF`**, from arguments that keep `NoAct`. -/
theorem pf_setup {p : Equiv.Fragment.Prog} {m : Module} (hc : Equiv.Corr.CorrP p m) {f : FnId}
    {args : M (List Val)}
    (hargs : (letI : Who := Who.main; KT NoAct args (fun _ => NoAct))) {o : Orc}
    {l : List Event} {c : CallTarget} {s : St}
    (hrun : (mainSetupG m f args).run o St.init = .ret l (.ok c, s)) : Equiv.Ops.PF s = true := by
  have := (kt_mainSetupG (f := f) hc hargs).run (o := o) (s := St.init) ⟨rfl, rfl⟩
  rw [hrun] at this
  exact PF_of_noAct this

/-- **The start premise at `PF` and `FreeMS`'s frame facts.** -/
theorem startOk_pf {p : Equiv.Fragment.Prog} {m : Module} (hc : Equiv.Corr.CorrP p m) {f : FnId}
    {args : M (List Val)}
    (hargs : (letI : Who := Who.main; KT NoAct args (fun _ => NoAct))) (o : Orc) :
    StartOk m f args o Equiv.Ops.PF FrameInv.free where
  setup hrun := ⟨pf_setup hc hargs hrun, ArgvStrEq.mainSetupG_site m f args o St.init _ _ _ hrun⟩
  root := rfl

/-- **`PF` at every `ReachL` configuration**, from the `PF` arms. -/
theorem pf_reachL {p : Equiv.Fragment.Prog} {m : Module} (hc : Equiv.Corr.CorrP p m)
    (hp : PFArms m) (h : ArgvStrEq.FreeArms m) {f : FnId} {args : M (List Val)}
    (hargs : (letI : Who := Who.main; KT NoAct args (fun _ => NoAct))) {o : Orc} {x : MCfg}
    (hx : ReachL m f args o x) : Equiv.Ops.PF x.2 = true :=
  (reachL_arms (hp.arms h) (startOk_pf hc hargs o) hx).2

end Equiv.Whole.PlainActsWalk
