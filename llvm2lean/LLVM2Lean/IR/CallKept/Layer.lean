import LLVM2Lean.IR.CallKept.Owned

/-!
# The semantics with the `byval` copies' ends through the memory layer

`semL cfg m` is the frame semantics `sem cfg m` with `fnResume` replaced by its layer view
`fnResumeL` (`IR/CallKept/Steps.lean`), in which every `byval` argument's end is
`memOp stL id (Op.freeCopy x)` (docs: what LLVM2Lean takes from FVM, "The semantics' memory steps
through the lens"). From a state in `OwnedLt` (`IR/CallKept/Owned.lean`), a call runs exactly as the
big step of `semL cfg m` (`Module.call_eq_layer`), and so do the machine above the start frame and
the whole-program run (`Module.run_eq_layer`). The reference run `runAt` starts from the empty
memory, which is in `OwnedLt`, so it equals the run of `semL` with no hypothesis (`runAt_eq_layer`).

The proof is the two refinements, each by fixpoint induction on one side's big step
(`callBig_induct`) and, inside, on its frame loop (`iter.fixpoint_induct`), restricted to states in
`OwnedLt` (`run_bind_le`): the primitives are the same but for the resumption, which agrees with
its layer view where the suspended frame's copies are owned by no frame (`ResumeOK`), and the
callee's run between the suspension and the resumption keeps `CallKept` (`Module.call_kept`), so
it keeps them unowned. A terminated run of an approximant is a run of the semantics it is below
(`T.eq_of_ret_le`), so the facts about the semantics' calls apply to it.

The first section holds three order lemmas about runs that are not about LLVM, proposed for the
core.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.CallKept

open LLVM2Lean FVM LLVM2Lean.IR MemInst

/-! ## Order lemmas proposed for the core

These are general facts about runs, kept here until they move to FVM's core:
`bind_le_of_ret` is about `T` alone and belongs in `FVM/Core/Trace/T.lean` as it is; `run_bind_le`
belongs in `FVM/Core/Effects` once stated on `SemM` rather than on `M`; `adm_le_on` too, once its
`OwnedLt` is generalised to any predicate on states. -/

section
variable {w : Who}

/-- **`bind` is monotone on the terminated runs of its prefix** (in `T`): the continuations need
to compare only on the values the smaller prefix returns. -/
theorem bind_le_of_ret {E α β : Type} {x y : T E α} {f g : α → T E β} (hxy : x ⊑ y)
    (hfg : ∀ l a, x = .ret l a → f a ⊑ g a) : (x >>= f) ⊑ (y >>= g) := by
  cases hxy with
  | ret l a => rw [T.ret_bind, T.ret_bind]; exact T.prepend_mono l (hfg l a rfl)
  | divRet s l a h => rw [T.div_bind, T.ret_bind]; exact T.div_le_prepend h _
  | div s s' h => rw [T.div_bind, T.div_bind]; exact T.div_le_div.mpr h

/-- **`bind` is monotone on a run** where the continuations compare from the states the smaller
prefix returns in. -/
theorem run_bind_le {α β : Type} {x y : M α} {f g : α → M β} {o : Orc} {s : St}
    (hxy : x.run o s ⊑ y.run o s)
    (hfg : ∀ l a s', x.run o s = .ret l (.ok a, s') → (f a).run o s' ⊑ (g a).run o s') :
    (x >>= f).run o s ⊑ (y >>= g).run o s := by
  rw [SemM.run_bind, SemM.run_bind]
  refine bind_le_of_ret hxy fun l p hp => ?_
  obtain ⟨r, s'⟩ := p
  cases r with
  | ok a => exact hfg l a s' hp
  | error e => exact PartialOrder.rel_refl

/-- Below a run at every `OwnedLt` state is admissible. -/
theorem adm_le_on {S : Type} (Y : S → Orc → St → T Event (Except Outcome Ret × St)) :
    admissible (fun X : S → M Ret =>
      ∀ c o s, OwnedLt (globOf s.mem) → (X c).run o s ⊑ Y c o s) :=
  admissible_pi _ fun c => adm_at c (admissible_pi _ fun o => admissible_pi _ fun s =>
    admissible_pi _ fun _ => SemM.adm_run (fun _ hc h' => csup_le hc h') o s)

end

/-! ## The layer semantics and its resumption -/

section
variable [Who]

/-- **The frame semantics as the memory layer sees it**: `sem cfg m` with `fnResume` replaced by
its layer view `fnResumeL` (`IR/CallKept/Steps.lean`). -/
def semL (cfg : SemCfg) (m : Module) : FrameSem M CallTarget CallFrame Ret where
  init := init cfg m
  fstep := (sem cfg m).fstep
  resume
    | .fn fr, r => fnResumeL m fr r
    | .env e, r => EnvFrame.resume e r

/-- What a resumption needs to run as its layer view: a defined function's frame's `byval`
arguments owned by no frame (nothing for an environment frame). -/
def ResumeOK : CallFrame → Glob → Prop
  | .fn fr, g => CopiesOK fr.site.args fr.callArgs g
  | .env _, _ => True

end

section
variable {w : Who}

theorem ResumeOK.callKept {fr : CallFrame} {g g' : Glob} (h : ResumeOK fr g)
    (hk : CallKept g g') : ResumeOK fr g' := by
  cases fr with
  | fn fr => exact CopiesOK.callKept h hk
  | env _ => trivial

/-- **A resumption is its layer view** where `ResumeOK` holds (`fnResume_eq_layer`). -/
theorem resume_eq_layer (cfg : SemCfg) (m : Module) (fr : CallFrame) (r : Ret) {o : Orc} {s : St}
    (h : ResumeOK fr (globOf s.mem)) :
    ((sem cfg m).resume fr r).run o s = ((semL cfg m).resume fr r).run o s := by
  cases fr with
  | fn fr => exact fnResume_eq_layer m fr r o s h
  | env e => rfl

/-- A frame step from `OwnedLt` ends in `OwnedLt`, and a frame it suspends satisfies `ResumeOK`
(`kt_fnStep_copies`; an environment step suspends only environment frames, `EnvRes`). -/
theorem kt_fstep_resumeOK (cfg : SemCfg) (m : Module) (fr : CallFrame) :
    KT (fun s => OwnedLt (globOf s.mem)) ((sem cfg m).fstep fr) (fun x s =>
      OwnedLt (globOf s.mem) ∧
        ∀ c susp, x = .inr (.inr (c, susp)) → ResumeOK susp (globOf s.mem)) := by
  cases fr with
  | fn fr =>
    refine (KT.and (ownedLt_fnStep cfg m fr) (kt_fnStep_copies cfg m fr)).conseq (fun _ h => h)
      fun x s ⟨ho, hc⟩ => ⟨ho, fun c susp hx => ?_⟩
    subst hx
    cases susp with
    | fn fr' => exact hc c fr' rfl
    | env _ => trivial
  | env e =>
    refine (keepsR_envStep cfg m e).kt fun x _ s h hr hk => ⟨h.callKept hk, fun c susp hx => ?_⟩
    subst hx
    cases susp with
    | fn _ => exact hr.elim
    | env _ => trivial

/-- A resumption keeps `OwnedLt`. -/
theorem ownedLt_resume (cfg : SemCfg) (m : Module) (fr : CallFrame) (r : Ret) :
    KT (fun s => OwnedLt (globOf s.mem)) ((sem cfg m).resume fr r)
      (fun _ s => OwnedLt (globOf s.mem)) := by
  cases fr with
  | fn fr => exact ownedLt_fnResume m fr r
  | env e => exact ownedLt_envResume e r

/-- The layer view of a resumption keeps `OwnedLt` where `ResumeOK` holds. -/
theorem ownedLt_resumeL (cfg : SemCfg) (m : Module) (fr : CallFrame) (r : Ret) :
    KT (fun s => OwnedLt (globOf s.mem) ∧ ResumeOK fr (globOf s.mem)) ((semL cfg m).resume fr r)
      (fun _ s => OwnedLt (globOf s.mem)) :=
  KT.of_run fun o s ⟨hs, hok⟩ => by
    rw [← resume_eq_layer cfg m fr r hok]
    exact (ownedLt_resume cfg m fr r).run hs

/-- **A frame loop below its layer view's, or above it**, from `OwnedLt`: two frame semantics
with `sem cfg m`'s steps, whose resumptions agree where `ResumeOK` holds, and two meanings of
calls, the first below the second from `OwnedLt` and keeping `CallKept` and `OwnedLt` on its
terminated runs. -/
theorem iter_le_layer (cfg : SemCfg) (m : Module) {F₁ F₂ : FrameSem M CallTarget CallFrame Ret}
    (h₁ : F₁.fstep = (sem cfg m).fstep) (h₂ : F₂.fstep = (sem cfg m).fstep)
    (hres : ∀ fr r o s, ResumeOK fr (globOf s.mem) →
      (F₁.resume fr r).run o s = (F₂.resume fr r).run o s)
    (hresO : ∀ fr r, KT (fun s => OwnedLt (globOf s.mem) ∧ ResumeOK fr (globOf s.mem))
      (F₁.resume fr r) (fun _ s => OwnedLt (globOf s.mem)))
    {X₁ X₂ : CallTarget → M Ret}
    (hX : ∀ c o s, OwnedLt (globOf s.mem) → (X₁ c).run o s ⊑ (X₂ c).run o s)
    (hXk : ∀ c o s l r s', OwnedLt (globOf s.mem) → (X₁ c).run o s = .ret l (.ok r, s') →
      CallKept (globOf s.mem) (globOf s'.mem) ∧ OwnedLt (globOf s'.mem)) :
    ∀ fr o s, OwnedLt (globOf s.mem) →
      (iter (bigStep F₁ X₁) fr).run o s ⊑ (iter (bigStep F₂ X₂) fr).run o s := by
  refine iter.fixpoint_induct (bigStep F₁ X₁) (fun Z => ∀ fr o s, OwnedLt (globOf s.mem) →
    (Z fr).run o s ⊑ (iter (bigStep F₂ X₂) fr).run o s)
    (adm_le_on fun fr o s => (iter (bigStep F₂ X₂) fr).run o s) ?_
  intro Z ih fr o s hs
  rw [iter_unfold (bigStep F₂ X₂) fr]
  change (bigStep F₁ X₁ fr >>= kont Z).run o s ⊑ _
  rw [show bigStep F₁ X₁ fr = F₁.fstep fr >>= bigK F₁ X₁ from rfl,
    show bigStep F₂ X₂ fr = F₂.fstep fr >>= bigK F₂ X₂ from rfl, h₁, h₂, bind_assoc,
    bind_assoc]
  refine run_bind_le PartialOrder.rel_refl fun l x s₁ hx => ?_
  have hk := (kt_fstep_resumeOK (w := w) cfg m fr).run (o := o) hs
  rw [hx] at hk
  obtain ⟨hs₁, hsusp⟩ := hk
  rcases x with fr' | r | ⟨c, susp⟩
  · simp only [bigK_inl, pure_bind, kont_inl]
    exact ih fr' o s₁ hs₁
  · simp only [bigK_ret, pure_bind, kont_inr]
    exact PartialOrder.rel_refl
  · simp only [bigK_call, bind_assoc]
    refine run_bind_le (hX c o s₁ hs₁) fun l₂ r s₂ hr => ?_
    obtain ⟨hk₂, ho₂⟩ := hXk c o s₁ l₂ r s₂ hs₁ hr
    have hok : ResumeOK susp (globOf s₂.mem) := (hsusp c susp rfl).callKept hk₂
    refine run_bind_le (PartialOrder.rel_of_eq (hres susp r o s₂ hok)) fun l₃ y s₃ hy => ?_
    have ho₃ := (hresO susp r).run (o := o) (s := s₂) ⟨ho₂, hok⟩
    rw [hy] at ho₃
    rcases y with fr'' | r'
    · simp only [kont_inl]
      exact ih fr'' o s₃ ho₃
    · simp only [kont_inr]
      exact PartialOrder.rel_refl

/-- The facts of a call of the semantics, on a run below it. -/
theorem call_facts_of_le (cfg : SemCfg) (m : Module) {x : M Ret} {c : CallTarget} {o : Orc}
    {s s' : St} {l : List Event} {r : Ret} (hs : OwnedLt (globOf s.mem))
    (hle : x.run o s ⊑ (Module.call cfg m c).run o s) (hx : x.run o s = .ret l (.ok r, s')) :
    CallKept (globOf s.mem) (globOf s'.mem) ∧ OwnedLt (globOf s'.mem) := by
  rw [hx] at hle
  have h := T.eq_of_ret_le hle
  refine ⟨Module.call_kept_run c h, ?_⟩
  have := (Module.call_ownedLt (w := w) cfg m c).run (o := o) hs
  rw [h] at this
  exact this

/-- **The layer view's calls are below the semantics'**, from `OwnedLt`. -/
theorem callBig_layer_le (cfg : SemCfg) (m : Module) :
    ∀ c o s, OwnedLt (globOf s.mem) →
      (callBig (semL cfg m) c).run o s ⊑ (Module.call cfg m c).run o s := by
  refine callBig_induct (semL cfg m) _ (adm_le_on fun c o s => (Module.call cfg m c).run o s) ?_
  intro Y ih c o s hs
  show ((semL cfg m).init c >>= iter (bigStep (semL cfg m) Y)).run o s ⊑
    (callBig (sem cfg m) c).run o s
  rw [callBig_unfold (sem cfg m)]
  refine run_bind_le (x := IR.init cfg m c) (y := IR.init cfg m c) PartialOrder.rel_refl
    fun l fr s₁ hfr => ?_
  have ho := (ownedLt_init (w := w) cfg m c).run (o := o) hs
  rw [hfr] at ho
  exact iter_le_layer cfg m (F₁ := semL cfg m) (F₂ := sem cfg m) (X₁ := Y)
    (X₂ := callBig (sem cfg m)) rfl rfl (fun fr r _ _ h => (resume_eq_layer cfg m fr r h).symm)
    (ownedLt_resumeL cfg m) ih
    (fun c o s _ _ _ hs hr => call_facts_of_le cfg m hs (ih c o s hs) hr) fr o s₁ ho

/-- **The semantics' calls are below the layer view's**, from `OwnedLt`. -/
theorem call_le_layer (cfg : SemCfg) (m : Module) :
    ∀ c o s, OwnedLt (globOf s.mem) →
      (callBig (sem cfg m) c).run o s ⊑ (callBig (semL cfg m) c).run o s := by
  refine callBig_induct (sem cfg m) _ (adm_le_on fun c o s => (callBig (semL cfg m) c).run o s) ?_
  intro X ih c o s hs
  show ((sem cfg m).init c >>= iter (bigStep (sem cfg m) X)).run o s ⊑
    (callBig (semL cfg m) c).run o s
  rw [callBig_unfold (semL cfg m)]
  refine run_bind_le (x := IR.init cfg m c) (y := IR.init cfg m c) PartialOrder.rel_refl
    fun l fr s₁ hfr => ?_
  have ho := (ownedLt_init (w := w) cfg m c).run (o := o) hs
  rw [hfr] at ho
  refine iter_le_layer cfg m (F₁ := sem cfg m) (F₂ := semL cfg m) (X₁ := X)
    (X₂ := callBig (semL cfg m)) rfl rfl (fun fr r _ _ h => resume_eq_layer cfg m fr r h)
    (fun fr r => (ownedLt_resume cfg m fr r).conseq (fun _ h => h.1) fun _ _ h => h) ih
    (fun c o s _ _ _ hs hr => ?_) fr o s₁ ho
  have h := ih c o s hs
  rw [hr] at h
  refine call_facts_of_le (w := w) cfg m (x := X c) (c := c) hs ?_ hr
  rw [hr, ← T.eq_of_ret_le h]
  exact callBig_layer_le cfg m c o s hs

end

end LLVM2Lean.IR.CallKept

namespace LLVM2Lean.IR

open LLVM2Lean FVM MemInst CallKept

variable {w : Who}

/-- **Every call runs through the layer**: from a state in `OwnedLt`, a call
of every module runs exactly as the big step of `semL cfg m`, in which every `byval` argument's
end, at every call instruction of the callee and of its callees, is
`memOp stL id (Op.freeCopy x)`. -/
theorem Module.call_eq_layer (cfg : SemCfg) (m : Module) (c : CallTarget) :
    RunEqOn (fun s => OwnedLt (globOf s.mem)) (Module.call cfg m c) (callBig (semL cfg m) c) :=
  fun o s hs => PartialOrder.rel_antisymm (call_le_layer cfg m c o s hs)
    (callBig_layer_le cfg m c o s hs)

/-- **A frame loop runs through the layer**, from `OwnedLt`: an activation's frame loop of
`sem cfg m` and of `semL cfg m` (`iter_le_layer`, both ways). -/
theorem iter_eq_layer (cfg : SemCfg) (m : Module) (fr : CallFrame) :
    RunEqOn (fun s => OwnedLt (globOf s.mem))
      (iter (bigStep (sem cfg m) (callBig (sem cfg m))) fr)
      (iter (bigStep (semL cfg m) (callBig (semL cfg m))) fr) := fun o s hs =>
  PartialOrder.rel_antisymm
    (iter_le_layer cfg m (F₁ := sem cfg m) (F₂ := semL cfg m) (X₁ := callBig (sem cfg m))
      (X₂ := callBig (semL cfg m)) rfl rfl (fun fr r _ _ h => resume_eq_layer cfg m fr r h)
      (fun fr r => (ownedLt_resume cfg m fr r).conseq (fun _ h => h.1) fun _ _ h => h)
      (call_le_layer cfg m)
      (fun _ _ _ _ _ _ hs hr => call_facts_of_le cfg m hs PartialOrder.rel_refl hr) fr o s hs)
    (iter_le_layer cfg m (F₁ := semL cfg m) (F₂ := sem cfg m) (X₁ := callBig (semL cfg m))
      (X₂ := callBig (sem cfg m)) rfl rfl
      (fun fr r _ _ h => (resume_eq_layer cfg m fr r h).symm) (ownedLt_resumeL cfg m)
      (callBig_layer_le cfg m)
      (fun c o s _ _ _ hs hr => call_facts_of_le cfg m hs (callBig_layer_le cfg m c o s hs) hr)
      fr o s hs)

theorem resume_env_sem (cfg : SemCfg) (m : Module) (e : EnvFrame) (r : Ret) :
    (sem cfg m).resume (.env e) r = EnvFrame.resume e r := rfl

theorem resume_env_semL (cfg : SemCfg) (m : Module) (e : EnvFrame) (r : Ret) :
    (semL cfg m).resume (.env e) r = EnvFrame.resume e r := rfl

/-- **The machine above the start frame runs through the layer**, from `OwnedLt`: the entry call
(`Module.call_eq_layer`), then the start frame's exit processing, whose exit handlers are calls
(`iter_eq_layer`). -/
theorem runM_rootStack_eq_layer (cfg : SemCfg) (m : Module) (c : CallTarget) :
    RunEqOn (fun s => OwnedLt (globOf s.mem)) (runM (sem cfg m) (.call c rootStack))
      (runM (semL cfg m) (.call c rootStack)) := by
  rw [runM_call, runM_call, resumeM_eq_resumeBig, resumeM_eq_resumeBig]
  refine RunEqOn.bind (Module.call_eq_layer cfg m c) (Module.call_ownedLt cfg m c) fun r => ?_
  rw [rootStack, resumeBig_cons, resumeBig_cons]
  refine RunEqOn.bind ?_ (contBig_ownedLt cfg m _ r) fun r' => ?_
  · unfold contBig
    rw [resume_env_sem, resume_env_semL]
    refine RunEqOn.bind RunEqOn.refl (ownedLt_envResume _ r) fun x => ?_
    cases x with
    | inl fr => exact iter_eq_layer cfg m fr
    | inr r => rw [kont_inr, kont_inr]; exact RunEqOn.refl
  · rw [resumeBig_nil, resumeBig_nil]; exact RunEqOn.refl

/-- **The whole-program run of `semL cfg m`**: `IR.run` with the machine of `semL`, run by the main
thread as `IR.run` is. -/
def runL (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) : M Ret :=
  haveI : Who := Who.main
  do
    initModule m
    match ← runM (semL cfg m) (.call { code := .fn f, args } rootStack) with
    | .unwind _ => throw .trap
    | r => return r

/-- **The whole-program run runs through the layer**, from `OwnedLt`. -/
theorem Module.run_eq_layer (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) :
    RunEqOn (fun s => OwnedLt (globOf s.mem)) (IR.run cfg m f args) (runL cfg m f args) := by
  unfold IR.run runL
  refine RunEqOn.bind RunEqOn.refl (keeps_initModule m).ownedLt fun _ => ?_
  exact RunEqOn.bind (runM_rootStack_eq_layer cfg m _) (runM_call_ownedLt cfg m _ rootStack)
    fun _ => RunEqOn.refl

/-- **The reference run is the layer's**, with no hypothesis: `runAt` (from
the empty memory) is the run of `semL cfg m`, in which every `byval` argument's end, at every call
instruction of the run, is `memOp stL id (Op.freeCopy x)`. -/
theorem runAt_eq_layer (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (o : Orc) :
    runAt cfg m f args o = (runL cfg m f args).run o St.init :=
  Module.run_eq_layer cfg m f args o St.init ownedLt_empty

end LLVM2Lean.IR
