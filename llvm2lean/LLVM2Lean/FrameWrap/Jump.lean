import FVM.Core.Choice.Congruence
import FVM.Core.Effects.Adequacy

/-!
# `withJump`: non-local jumps as a wrapper of a frame semantics

A transformer of FVM's `FrameSem` for control that leaves several frames at once: a call records
where to come back, and a later call, in the same activation or a deeper one, jumps there. The
wrapped semantics `withJump F H` has

* frames `Fr × A`: the plain frame and its activation's jump state `A` (its records), kept beside
  the frame, never inside it, so that logic that rebuilds a language's frames keeps working;
* results `R ⊕ J`: a plain result, or a jump `J` in flight that each suspended frame's `resume`
  sees first (`arrive`: the jump lands there or passes on);
* the same calls `C`: a call that names a jump primitive (`prim`) runs in the calling activation
  instead of a callee, and never becomes a frame.

The language supplies the hooks (`JumpHooks`); the records layer that compiles a buffer-based
mechanism to them is `LLVM2Lean.FrameWrap.JumpRecs`. The results:

* **Transparency as an equation** (`callBig_withJump_noPrim`): when no call names a primitive and
  `pre` keeps the fresh state, the wrapped call is the plain call with its result on the left, with
  no `Reloc` hypothesis; every triple carries (`withJump_triple_eq`).
* **Refinement both ways on a jump-free part** (`withJump_frameRefinedBy`,
  `withJump_frameRefinedBy_rev`): on calls `Q` that name no primitive and whose frames `P` make
  only calls in `Q` (`JumpFreeOn`), the two semantics refine each other frame-wise (FVM's
  `FrameRefinedBy`), so every call in `Q` refines (`refines_callBig`) and every triple of one
  carries (`withJump_triple`). The rest of the semantics may reach a primitive.
* **Congruence** (`frameRefinedBy_withJump`): a frame-wise refinement of two plain semantics and
  hooks that refine for related inputs (`HooksRefinedBy`) give one of the wrapped semantics.

None needs an FVM change: the one helper is `refines_bind_pure` (a program is refined by its
composition with a continuation that returns at once on the values it produces). The tests run on
a toy that jumps across a frame (`LLVM2Lean.Tests.FrameWrap.JumpToy`).
-/

open Lean.Order Std.WP

namespace FrameWrap

open FVM FVM.SemM

/-- What a language supplies to the jump wrapper: `C` calls, `Fr` frames, `R` results, `J` jumps in
flight, `A` an activation's jump state. -/
structure JumpHooks (m : Type → Type) (C Fr R J A : Type) where
  /-- The jump state of a new activation (no record). -/
  fresh : A
  /-- The jump primitive a call names (`setjmp`, `longjmp`), run in the calling activation instead
  of a callee: from the suspended caller and its jump state, the caller continues, or ends with a
  result or a jump. `none`: an ordinary call. -/
  prim : C → Option (Fr → A → m ((Fr × A) ⊕ (R ⊕ J)))
  /-- A jump reaches a suspended frame: it lands there (the frame continues) or passes on (the frame
  ended). -/
  arrive : Fr → A → J → m ((Fr × A) ⊕ J)
  /-- The bookkeeping of an activation's jump state before each step of its frame (what the
  frame entered, what its records watch). -/
  pre : Fr → A → m A

/-- The step results of the wrapped semantics. -/
abbrev JStep (C Fr R J A : Type) := (Fr × A) ⊕ ((R ⊕ J) ⊕ (C × (Fr × A)))

namespace JumpHooks

variable {m : Type → Type} [Monad m] {C Fr R J A : Type}

/-- A plain step result under the jump state `a`, when it names no primitive. -/
def lift (a : A) : Fr ⊕ (R ⊕ (C × Fr)) → JStep C Fr R J A
  | .inl fr => .inl (fr, a)
  | .inr (.inl r) => .inr (.inl (.inl r))
  | .inr (.inr (c, susp)) => .inr (.inr (c, (susp, a)))

/-- A primitive's answer as a step result. -/
def primRes : (Fr × A) ⊕ (R ⊕ J) → JStep C Fr R J A
  | .inl fa => .inl fa
  | .inr rj => .inr (.inl rj)

/-- The wrapped step after the plain one: a call that names a primitive runs it in the caller. -/
def jumpK (H : JumpHooks m C Fr R J A) (a : A) : Fr ⊕ (R ⊕ (C × Fr)) → m (JStep C Fr R J A)
  | .inl fr => pure (.inl (fr, a))
  | .inr (.inl r) => pure (.inr (.inl (.inl r)))
  | .inr (.inr (c, susp)) => match H.prim c with
    | some p => primRes <$> p susp a
    | none => pure (.inr (.inr (c, (susp, a))))

/-- A continuing frame keeps the jump state. -/
@[simp] theorem jumpK_inl (H : JumpHooks m C Fr R J A) (a : A) (fr : Fr) :
    H.jumpK a (.inl fr) = pure (lift a (.inl fr)) := rfl
/-- A result is lifted unchanged. -/
@[simp] theorem jumpK_ret (H : JumpHooks m C Fr R J A) (a : A) (r : R) :
    H.jumpK a (.inr (.inl r)) = pure (lift a (.inr (.inl r))) := rfl
/-- A call that names no primitive suspends the frame with its jump state. -/
theorem jumpK_call_none (H : JumpHooks m C Fr R J A) (a : A) (c : C) (susp : Fr)
    (h : H.prim c = none) : H.jumpK a (.inr (.inr (c, susp))) = pure (lift a (.inr (.inr (c, susp)))) := by
  simp [jumpK, h, lift]

/-- The resumption of the wrapped semantics: a result goes to the plain `resume`, a jump to
`arrive`. -/
def jumpR (H : JumpHooks m C Fr R J A) (resume : Fr → R → m (Fr ⊕ R)) (fr : Fr) (a : A) :
    R ⊕ J → m ((Fr × A) ⊕ (R ⊕ J))
  | .inl r => Sum.map (·, a) .inl <$> resume fr r
  | .inr j => Sum.map id .inr <$> H.arrive fr a j

end JumpHooks

/-- **The jump wrapper**: frames carry their activation's jump state, results may be jumps, and a
call that names a primitive runs it in the caller. -/
def withJump {m : Type → Type} [Monad m] {C Fr R J A : Type} (F : FrameSem m C Fr R)
    (H : JumpHooks m C Fr R J A) : FrameSem m C (Fr × A) (R ⊕ J) where
  init c := (·, H.fresh) <$> F.init c
  fstep fa := H.pre fa.1 fa.2 >>= fun a => F.fstep fa.1 >>= H.jumpK a
  resume fa r := H.jumpR F.resume fa.1 fa.2 r

section Defs
variable {m : Type → Type} [Monad m] {C Fr R J A : Type} (F : FrameSem m C Fr R)
  (H : JumpHooks m C Fr R J A)

/-- `init` of the wrapped semantics: the plain frame with a fresh jump state. -/
theorem withJump_init_def (c : C) :
    (withJump F H).init c = (fun fr => (fr, H.fresh)) <$> F.init c := rfl
/-- `fstep` of the wrapped semantics: `pre`, the plain step, then `jumpK`. -/
theorem withJump_fstep_def (fa : Fr × A) :
    (withJump F H).fstep fa = (H.pre fa.1 fa.2 >>= fun a => F.fstep fa.1 >>= H.jumpK a) := rfl
/-- `resume` of the wrapped semantics is `jumpR`. -/
theorem withJump_resume_def (fa : Fr × A) (r : R ⊕ J) :
    (withJump F H).resume fa r = H.jumpR F.resume fa.1 fa.2 r := rfl
/-- A result goes to the plain `resume`, the jump state kept. -/
theorem JumpHooks.jumpR_inl (resume : Fr → R → m (Fr ⊕ R)) (fr : Fr) (a : A) (r : R) :
    H.jumpR resume fr a (.inl r) = Sum.map (fun g => (g, a)) Sum.inl <$> resume fr r := rfl
/-- A jump goes to `arrive`. -/
theorem JumpHooks.jumpR_inr (resume : Fr → R → m (Fr ⊕ R)) (fr : Fr) (a : A) (j : J) :
    H.jumpR resume fr a (.inr j) = Sum.map id Sum.inr <$> H.arrive fr a j := rfl

end Defs

/-! ## Transparency as an equation (no `Reloc`)

With no primitive named and `pre` keeping the fresh state, each machine step of the wrapped
semantics from a lifted configuration is the plain step, lifted (`mstep_withJump_noPrim`). A loop
simulated through a map of its states and results computes the mapped result (`iter_conj`, two
fixpoint inductions), so the wrapped machine and call are the plain ones with the result on the
left. -/

section Equation

variable {m : Type → Type} [Monad m] [LawfulMonad m] [∀ α, CCPO (m α)] [MonoBind m] [BindAdm m]

/-- **A loop simulated through a map of states and results**: when `step'` at `h s` is `step` at
`s` with its result mapped by `Sum.map h g`, the loop of `step'` from `h s` is `g` applied to the
loop of `step` from `s`. -/
theorem iter_conj {S S' R R' : Type} {step : S → m (S ⊕ R)} {step' : S' → m (S' ⊕ R')}
    (h : S → S') (g : R → R') (hs : ∀ s, step' (h s) = Sum.map h g <$> step s) (s : S) :
    iter step' (h s) = g <$> iter step s := by
  apply PartialOrder.rel_antisymm
  · have key : ∀ s, iter step' (h s) ⊑ g <$> iter step s := by
      refine iter.fixpoint_induct step' (fun X => ∀ s, X (h s) ⊑ g <$> iter step s)
        (admissible_pi _ fun s => adm_at (h s) (fun _ hc h' => csup_le hc h')) ?_
      intro X ih s
      show step' (h s) >>= kont X ⊑ _
      rw [hs s, bind_map_left, iter_unfold, map_bind]
      refine MonoBind.bind_mono_right fun x => ?_
      cases x with
      | inl s₁ => exact ih s₁
      | inr r =>
        simp only [Sum.map_inr, kont_inr, map_pure]
        exact PartialOrder.rel_refl
    exact key s
  · have key : ∀ s, iter step s >>= (fun r => pure (g r)) ⊑ iter step' (h s) := by
      refine iter.fixpoint_induct step
        (fun X => ∀ s, X s >>= (fun r => pure (g r)) ⊑ iter step' (h s))
        (admissible_pi _ fun s => adm_at s (BindAdm.adm _ _)) ?_
      intro X ih s
      show (step s >>= kont X) >>= _ ⊑ _
      rw [iter_unfold step' (h s), hs s, bind_map_left, bind_assoc]
      refine MonoBind.bind_mono_right fun x => ?_
      cases x with
      | inl s₁ => exact ih s₁
      | inr r =>
        simp only [Sum.map_inr, kont_inr, pure_bind]
        exact PartialOrder.rel_refl
    rw [map_eq_pure_bind]
    exact key s

variable {C Fr R J A : Type}

/-- A configuration of the plain machine in the wrapped one: every frame with the jump state `a`,
the result on the left. -/
def liftMS (a : A) : MState C Fr R → MState C (Fr × A) (R ⊕ J)
  | .call c st => .call c (st.map (·, a))
  | .exec fr st => .exec (fr, a) (st.map (·, a))
  | .ret r st => .ret (.inl r) (st.map (·, a))

omit [∀ α, CCPO (m α)] [MonoBind m] [BindAdm m] in
/-- **One step, lifted**: with no primitive named and `pre` keeping the fresh state, a step of the
wrapped machine from a lifted configuration is the plain step, lifted. -/
theorem mstep_withJump_noPrim (F : FrameSem m C Fr R) (H : JumpHooks m C Fr R J A)
    (hp : ∀ c, H.prim c = none) (hpre : ∀ fr, H.pre fr H.fresh = pure H.fresh)
    (s : MState C Fr R) :
    mstep (withJump F H) (liftMS H.fresh s) =
      Sum.map (liftMS H.fresh) Sum.inl <$> mstep F s := by
  match s with
  | .call c st =>
    show mstep (withJump F H) (.call c (st.map (·, H.fresh))) = _
    rw [mstep_call, mstep_call, withJump_init_def, Functor.map_map, Functor.map_map]
    rfl
  | .exec fr st =>
    have hk : H.jumpK H.fresh = fun x => pure (JumpHooks.lift H.fresh x) := by
      funext x
      rcases x with g | r | ⟨c, g⟩
      · rfl
      · rfl
      · exact JumpHooks.jumpK_call_none H _ c g (hp c)
    show mstep (withJump F H) (.exec (fr, H.fresh) (st.map (·, H.fresh))) = _
    rw [mstep_exec, mstep_exec, withJump_fstep_def]
    dsimp only
    rw [hpre fr, pure_bind, hk, ← map_eq_pure_bind, Functor.map_map, Functor.map_map]
    congr 1
    funext x
    rcases x with g | r | ⟨c, g⟩ <;> rfl
  | .ret r [] =>
    show mstep (withJump F H) (.ret (.inl r) []) = _
    rw [mstep_ret_nil, mstep_ret_nil, map_pure]
    rfl
  | .ret r (susp :: st) =>
    show mstep (withJump F H) (.ret (.inl r) ((susp, H.fresh) :: st.map (·, H.fresh))) = _
    rw [mstep_ret_cons, mstep_ret_cons, withJump_resume_def]
    dsimp only
    rw [JumpHooks.jumpR_inl, Functor.map_map, Functor.map_map]
    congr 1
    funext x
    rcases x with g | q <;> rfl

/-- **Transparency on the machine**: the wrapped machine from a lifted configuration is the plain
machine, its result on the left. -/
theorem runM_withJump_noPrim (F : FrameSem m C Fr R) (H : JumpHooks m C Fr R J A)
    (hp : ∀ c, H.prim c = none) (hpre : ∀ fr, H.pre fr H.fresh = pure H.fresh)
    (s : MState C Fr R) :
    runM (withJump F H) (liftMS H.fresh s) = Sum.inl <$> runM F s :=
  iter_conj (liftMS H.fresh) Sum.inl (mstep_withJump_noPrim F H hp hpre) s

/-- **Transparency as an equation**: with no primitive named and `pre` keeping the fresh state,
the wrapped call is the plain call, its result on the left. No `Reloc`, no state relation: every
statement about `callBig F c` rewrites to one about the wrapped call. -/
theorem callBig_withJump_noPrim (F : FrameSem m C Fr R) (H : JumpHooks m C Fr R J A)
    (hp : ∀ c, H.prim c = none) (hpre : ∀ fr, H.pre fr H.fresh = pure H.fresh) (c : C) :
    callBig (withJump F H) c = Sum.inl <$> callBig F c := by
  rw [← runM_call_nil, ← runM_call_nil]
  exact runM_withJump_noPrim F H hp hpre (.call c [])

end Equation


variable {ε σ E : Type} {U : ε → Prop}

/-- Every value `x` returns satisfies `V` (under every oracle, from every state). -/
def Ensures {α : Type} (V : α → Prop) (x : SemM ε σ E α) : Prop :=
  ∀ o s l a s₁, x.run o s = .ret l (.ok a, s₁) → V a

/-- `pure v` returns only `v`. -/
theorem ensures_pure {α : Type} {V : α → Prop} {v : α} (h : V v) :
    Ensures (ε := ε) (σ := σ) (E := E) V (pure v) := by
  intro o s l a s₁ hr
  rw [run_pure] at hr
  cases hr
  exact h

/-- **A program is refined by its composition with a continuation that returns at once** on the
values it produces (`V`), mapped by `g` into `Rv`: the source takes the target's internal oracle,
and the runs match step for step. -/
theorem refines_bind_pure {α β : Type} {V : α → Prop} {Rv : α → β → Prop} {x : SemM ε σ E α}
    {k : α → SemM ε σ E β} {g : α → β} (hv : Ensures V x) (hk : ∀ a, V a → k a = pure (g a))
    (hg : ∀ a, V a → Rv a (g a)) : RefinedBy U Rv (· = ·) x (x >>= k) := by
  rintro env ss st rfl i
  refine ⟨i, .inr ?_⟩
  rcases h : x.run ⟨i, env⟩ ss with ⟨l, ⟨e | a, s₁⟩⟩ | d
  · rw [run_bind_error h]
    exact ⟨rfl, rfl, rfl⟩
  · have ha := hv _ _ _ _ _ h
    rw [run_bind_ok h, hk a ha, run_pure, T.prepend_ret, List.append_nil]
    exact ⟨rfl, hg a ha, rfl⟩
  · rw [run_bind_div h]
    rfl

/-- The converse of `refines_bind_pure`: the composition is refined by the program. -/
theorem refines_bind_pure_rev {α β : Type} {V : α → Prop} {Rv : β → α → Prop} {x : SemM ε σ E α}
    {k : α → SemM ε σ E β} {g : α → β} (hv : Ensures V x) (hk : ∀ a, V a → k a = pure (g a))
    (hg : ∀ a, V a → Rv (g a) a) : RefinedBy U Rv (· = ·) (x >>= k) x := by
  rintro env ss st rfl i
  refine ⟨i, .inr ?_⟩
  rcases h : x.run ⟨i, env⟩ ss with ⟨l, ⟨e | a, s₁⟩⟩ | d
  · rw [run_bind_error h]
    exact ⟨rfl, rfl, rfl⟩
  · have ha := hv _ _ _ _ _ h
    rw [run_bind_ok h, hk a ha, run_pure, T.prepend_ret, List.append_nil]
    exact ⟨rfl, hg a ha, rfl⟩
  · rw [run_bind_div h]
    rfl

variable {C Fr R J A : Type}

/-- The calls the plain semantics makes where the wrapper agrees: the same call, in `Q` (calls that
name no primitive, `JumpFreeOn.prim`). -/
def JumpCall (Q : C → Prop) (c c' : C) : Prop :=
  c = c' ∧ Q c

/-- A plain frame and the wrapped one: the same frame with a fresh jump state, in `P`. -/
def JumpFrame (H : JumpHooks (SemM ε σ E) C Fr R J A) (P : Fr → Prop) (f : Fr) (e : Fr × A) :
    Prop :=
  e = (f, H.fresh) ∧ P f

/-- A plain result and the wrapped one: the result, never a jump. -/
def JumpRet (r : R) (r' : R ⊕ J) : Prop := r' = .inl r

/-- What a step of a `P` frame returns for the wrapper to agree: a `P` frame, a result, or a call
in `Q` that suspends a `P` frame. -/
def StepOK (Q : C → Prop) (P : Fr → Prop) : Fr ⊕ (R ⊕ (C × Fr)) → Prop
  | .inl g => P g
  | .inr (.inl _) => True
  | .inr (.inr (c, g)) => Q c ∧ P g

/-- What a resumption of a `P` frame returns: a `P` frame, or a result. -/
def ResumeOK (P : Fr → Prop) : Fr ⊕ R → Prop
  | .inl g => P g
  | .inr _ => True

/-- **The jump-free hypothesis on calls `Q` and frames `P`**: no call in `Q` names a primitive, the
fresh jump state is kept by `pre` on `P` frames, a call in `Q` starts a `P` frame, a `P` frame's step
stays in `P` and makes only calls in `Q`, and its resumption stays in `P`. `Q` and `P` are the calls
into a set of functions closed under the call graph that holds no primitive, and those functions'
frames: the rest of the semantics may reach a primitive (`toy_jumpFreeOn` in
`LLVM2Lean.Tests.FrameWrap.JumpToy`). -/
structure JumpFreeOn (F : FrameSem (SemM ε σ E) C Fr R) (H : JumpHooks (SemM ε σ E) C Fr R J A)
    (Q : C → Prop) (P : Fr → Prop) : Prop where
  /-- No call in `Q` names a primitive. -/
  prim : ∀ c, Q c → H.prim c = none
  /-- `pre` keeps the fresh state on `P` frames. -/
  pre : ∀ fr, P fr → H.pre fr H.fresh = pure H.fresh
  /-- A call in `Q` starts a `P` frame. -/
  init : ∀ c, Q c → Ensures P (F.init c)
  /-- A step of a `P` frame gives a `P` frame, a result, or a call in `Q` from a `P` frame. -/
  fstep : ∀ fr, P fr → Ensures (StepOK Q P) (F.fstep fr)
  /-- A resumption of a `P` frame gives a `P` frame or a result. -/
  resume : ∀ fr r, P fr → Ensures (ResumeOK P) (F.resume fr r)

/-- **The jump-free case**: no call names a primitive and `pre` keeps the fresh state; then every
call and every frame qualify. -/
theorem JumpFreeOn.of_noPrim {F : FrameSem (SemM ε σ E) C Fr R}
    {H : JumpHooks (SemM ε σ E) C Fr R J A} (hp : ∀ c, H.prim c = none)
    (hpre : ∀ fr, H.pre fr H.fresh = pure H.fresh) :
    JumpFreeOn F H (fun _ => True) (fun _ => True) where
  prim c _ := hp c
  pre fr _ := hpre fr
  init _ _ _ _ _ _ _ _ := trivial
  fstep _ _ _ _ _ a _ _ := by
    rcases a with g | r | ⟨c, g⟩
    · trivial
    · trivial
    · exact ⟨trivial, trivial⟩
  resume _ _ _ _ _ _ a _ _ := by
    rcases a with g | r <;> trivial

section Steps

variable {F : FrameSem (SemM ε σ E) C Fr R} {H : JumpHooks (SemM ε σ E) C Fr R J A}
  {Q : C → Prop} {P : Fr → Prop}

/-- `init` of the wrapped semantics as a bind, the form `refines_bind_pure` takes. -/
theorem withJump_init (c : C) :
    (withJump F H).init c = F.init c >>= fun fr => pure (fr, H.fresh) := by
  show (fun fr => (fr, H.fresh)) <$> F.init c = _
  rw [map_eq_pure_bind]

/-- `fstep` of the wrapped semantics from a `P` frame with the fresh state: `pre` drops out. -/
theorem withJump_fstep (h : JumpFreeOn F H Q P) (fr : Fr) (hP : P fr) :
    (withJump F H).fstep (fr, H.fresh) = F.fstep fr >>= H.jumpK H.fresh := by
  show H.pre fr H.fresh >>= (fun a => F.fstep fr >>= H.jumpK a) = _
  rw [h.pre fr hP, pure_bind]

/-- `resume` of the wrapped semantics on a result, as a bind. -/
theorem withJump_resume (fr : Fr) (r : R) :
    (withJump F H).resume (fr, H.fresh) (.inl r) =
      F.resume fr r >>= fun x => pure (Sum.map (fun g => (g, H.fresh)) Sum.inl x) := by
  show Sum.map (fun g => (g, H.fresh)) (Sum.inl (β := J)) <$> F.resume fr r = _
  rw [map_eq_pure_bind]

/-- On a step result that `StepOK` admits, `jumpK` only lifts it. -/
theorem jumpK_of_stepOK (hq : ∀ c, Q c → H.prim c = none) (x : Fr ⊕ (R ⊕ (C × Fr)))
    (hx : StepOK Q P x) : H.jumpK H.fresh x = pure (JumpHooks.lift H.fresh x) := by
  rcases x with g | r | ⟨c, g⟩
  · rfl
  · rfl
  · exact JumpHooks.jumpK_call_none H _ c g (hq c hx.1)

end Steps

variable [HasTicks σ]

/-- **Transparency, frame-wise**: on calls `Q` and frames `P` that reach no primitive
(`JumpFreeOn`), the wrapped semantics refines the plain one in FVM's frame-wise sense, with the same
calls in `Q`, the frame paired with a fresh jump state, and the result on the left. -/
theorem withJump_frameRefinedBy (F : FrameSem (SemM ε σ E) C Fr R)
    (H : JumpHooks (SemM ε σ E) C Fr R J A) (Q : C → Prop) (P : Fr → Prop) (h : JumpFreeOn F H Q P)
    (ri : ∀ c, Reloc (F.init c)) (rf : ∀ fr, Reloc (F.fstep fr))
    (rr : ∀ fr r, Reloc (F.resume fr r)) :
    FrameRefinedBy (JumpCall Q) (JumpFrame H P) JumpRet U (· = ·) F (withJump F H) where
  init c c' hc := by
    obtain ⟨rfl, hc⟩ := hc
    rw [withJump_init]
    exact refines_bind_pure (h.init c hc) (fun _ _ => rfl) fun _ ha => ⟨rfl, ha⟩
  fstep f f' hf := by
    obtain ⟨rfl, hP⟩ := hf
    rw [withJump_fstep h f hP]
    refine refines_bind_pure (h.fstep f hP) (jumpK_of_stepOK h.prim) ?_
    rintro (g | r | ⟨c, g⟩) ha
    · exact ⟨rfl, ha⟩
    · exact rfl
    · exact ⟨⟨rfl, ha.1⟩, rfl, ha.2⟩
  resume f f' r r' hf hr := by
    obtain ⟨rfl, hP⟩ := hf
    subst hr
    rw [withJump_resume]
    refine refines_bind_pure (h.resume f r hP) (fun _ _ => rfl) ?_
    rintro (g | q) ha
    · exact ⟨rfl, ha⟩
    · exact rfl
  reloc_init := ri
  reloc_fstep := rf
  reloc_resume := rr

/-- Every call in `Q`: `refines_callBig` on the frame-wise refinement. -/
theorem withJump_callBig_refines (F : FrameSem (SemM ε σ E) C Fr R)
    (H : JumpHooks (SemM ε σ E) C Fr R J A) (Q : C → Prop) (P : Fr → Prop) (h : JumpFreeOn F H Q P)
    (ri : ∀ c, Reloc (F.init c)) (rf : ∀ fr, Reloc (F.fstep fr))
    (rr : ∀ fr r, Reloc (F.resume fr r)) (c : C) (hc : Q c) :
    RefinedBy U JumpRet (· = ·) (callBig F c) (callBig (withJump F H) c) :=
  refines_callBig (withJump_frameRefinedBy F H Q P h ri rf rr) c c ⟨rfl, hc⟩

/-- The wrapped postcondition: the plain one on a result, `False` on a jump (none leaves the call). -/
def JumpPost (post : R → Assn σ E) : R ⊕ J → Assn σ E
  | .inl r => post r
  | .inr _ => fun _ _ _ => False

/-- **A triple carries** (`triple_of_refines`): a triple of a plain call in `Q` whose assertions
ignore the internal oracle holds of the wrapped call, which never ends with a jump. -/
theorem withJump_triple (F : FrameSem (SemM ε σ E) C Fr R)
    (H : JumpHooks (SemM ε σ E) C Fr R J A) (Q : C → Prop) (P : Fr → Prop) (h : JumpFreeOn F H Q P)
    (ri : ∀ c, Reloc (F.init c)) (rf : ∀ fr, Reloc (F.fstep fr))
    (rr : ∀ fr r, Reloc (F.resume fr r)) (c : C) (hc : Q c)
    {pre : Assn σ E} {post : R → Assn σ E} {EU : ε → σ → List E → Prop} {D : DivPost E}
    (hub : ∀ e s l, EU e s l → ¬ U e)
    (hpreInt : ∀ i i' env s l, pre ⟨i, env⟩ s l → pre ⟨i', env⟩ s l)
    (hpostInt : ∀ a i i' env s l, post a ⟨i', env⟩ s l → post a ⟨i, env⟩ s l)
    (hsrc : Triple (callBig F c) pre post (EU, D)) :
    Triple (callBig (withJump F H) c) pre (JumpPost post) (EU, D) :=
  triple_of_refines (withJump_callBig_refines (U := U) F H Q P h ri rf rr c hc) hub
    (fun i env st l hp => ⟨st, rfl, fun i' => hpreInt i i' env st l hp⟩)
    (fun a b i i' env s s' l hab hs hp => by
      subst hab hs
      exact hpostInt a i i' env s l hp)
    (fun _ _ _ _ hs he => hs ▸ he) hsrc

/-- **The jump-free triple**: when no call names a primitive and `pre` keeps the fresh state, every
triple of the plain semantics carries to the wrapped one. -/
theorem withJump_triple_noPrim (F : FrameSem (SemM ε σ E) C Fr R)
    (H : JumpHooks (SemM ε σ E) C Fr R J A) (hp : ∀ c, H.prim c = none)
    (hpre : ∀ fr, H.pre fr H.fresh = pure H.fresh)
    (ri : ∀ c, Reloc (F.init c)) (rf : ∀ fr, Reloc (F.fstep fr))
    (rr : ∀ fr r, Reloc (F.resume fr r)) (c : C)
    {pre : Assn σ E} {post : R → Assn σ E} {EU : ε → σ → List E → Prop} {D : DivPost E}
    (hub : ∀ e s l, EU e s l → ¬ U e)
    (hpreInt : ∀ i i' env s l, pre ⟨i, env⟩ s l → pre ⟨i', env⟩ s l)
    (hpostInt : ∀ a i i' env s l, post a ⟨i', env⟩ s l → post a ⟨i, env⟩ s l)
    (hsrc : Triple (callBig F c) pre post (EU, D)) :
    Triple (callBig (withJump F H) c) pre (JumpPost post) (EU, D) :=
  withJump_triple F H _ _ (JumpFreeOn.of_noPrim hp hpre) ri rf rr c trivial hub hpreInt hpostInt
    hsrc

omit [HasTicks σ] in
/-- A triple of `x` with its postcondition read through `g` is a triple of `g <$> x`. -/
theorem triple_map {α β : Type} (g : α → β) {x : SemM ε σ E α} {pre : Assn σ E}
    {post : β → Assn σ E} {EU : ε → σ → List E → Prop} {D : DivPost E}
    (h : Triple x pre (fun a => post (g a)) (EU, D)) : Triple (g <$> x) pre post (EU, D) := by
  rw [triple_iff] at h ⊢
  intro o s hh hp
  have hw := h o s hh hp
  rw [wp_eq] at hw ⊢
  rw [run_map]
  rcases hx : x.run o s with ⟨l, ⟨e | a, s'⟩⟩ | t <;> rw [hx] at hw
  · rw [T.map_ret]
    exact hw
  · rw [T.map_ret]
    exact hw
  · exact hw

omit [HasTicks σ] in
/-- **A triple carries by the equation**: with no primitive named and `pre` keeping the fresh
state, every triple of the plain call holds of the wrapped call (postcondition `False` on a jump),
with no side condition. -/
theorem withJump_triple_eq (F : FrameSem (SemM ε σ E) C Fr R)
    (H : JumpHooks (SemM ε σ E) C Fr R J A) (hp : ∀ c, H.prim c = none)
    (hpre : ∀ fr, H.pre fr H.fresh = pure H.fresh) (c : C) {pre : Assn σ E}
    {post : R → Assn σ E} {EU : ε → σ → List E → Prop} {D : DivPost E}
    (hsrc : Triple (callBig F c) pre post (EU, D)) :
    Triple (callBig (withJump F H) c) pre (JumpPost post) (EU, D) := by
  rw [callBig_withJump_noPrim F H hp hpre c]
  exact triple_map Sum.inl hsrc

/-! ## The converse: the plain semantics refines the wrapped one -/

/-- The wrapped `init` is relocatable when the plain one is. -/
theorem reloc_withJump_init {F : FrameSem (SemM ε σ E) C Fr R}
    {H : JumpHooks (SemM ε σ E) C Fr R J A} (ri : ∀ c, Reloc (F.init c)) (c : C) :
    Reloc ((withJump F H).init c) :=
  reloc_map _ (ri c)

/-- The wrapped `fstep` is relocatable when the plain one, `pre` and the primitives are. -/
theorem reloc_withJump_fstep {F : FrameSem (SemM ε σ E) C Fr R}
    {H : JumpHooks (SemM ε σ E) C Fr R J A} (rf : ∀ fr, Reloc (F.fstep fr))
    (rpre : ∀ fr a, Reloc (H.pre fr a))
    (rprim : ∀ c p, H.prim c = some p → ∀ fr a, Reloc (p fr a)) (fa : Fr × A) :
    Reloc ((withJump F H).fstep fa) := by
  refine reloc_bind (rpre _ _) fun a => reloc_bind (rf _) fun x => ?_
  rcases x with g | r | ⟨c, g⟩
  · exact reloc_pure _
  · exact reloc_pure _
  · rcases hc : H.prim c with _ | p
    · simp only [JumpHooks.jumpK, hc]
      exact reloc_pure _
    · simp only [JumpHooks.jumpK, hc]
      exact reloc_map _ (rprim c p hc g a)

/-- The wrapped `resume` is relocatable when the plain one and `arrive` are. -/
theorem reloc_withJump_resume {F : FrameSem (SemM ε σ E) C Fr R}
    {H : JumpHooks (SemM ε σ E) C Fr R J A} (rr : ∀ fr r, Reloc (F.resume fr r))
    (rarr : ∀ fr a j, Reloc (H.arrive fr a j)) (fa : Fr × A) (r : R ⊕ J) :
    Reloc ((withJump F H).resume fa r) := by
  rcases r with r | j
  · exact reloc_map _ (rr _ _)
  · exact reloc_map _ (rarr _ _ _)

/-- **The converse frame-wise refinement**: on calls `Q` and frames `P`, the plain semantics refines
the wrapped one. With `withJump_frameRefinedBy`, the two agree on every call in `Q`. -/
theorem withJump_frameRefinedBy_rev (F : FrameSem (SemM ε σ E) C Fr R)
    (H : JumpHooks (SemM ε σ E) C Fr R J A) (Q : C → Prop) (P : Fr → Prop) (h : JumpFreeOn F H Q P)
    (ri : ∀ c, Reloc (F.init c)) (rf : ∀ fr, Reloc (F.fstep fr))
    (rr : ∀ fr r, Reloc (F.resume fr r)) (rpre : ∀ fr a, Reloc (H.pre fr a))
    (rprim : ∀ c p, H.prim c = some p → ∀ fr a, Reloc (p fr a))
    (rarr : ∀ fr a j, Reloc (H.arrive fr a j)) :
    FrameRefinedBy (fun c' c => JumpCall Q c c') (fun e f => JumpFrame H P f e)
      (fun r' r => JumpRet r r') U (· = ·) (withJump F H) F where
  init c' c hc := by
    obtain ⟨rfl, hc⟩ := hc
    rw [withJump_init]
    exact refines_bind_pure_rev (h.init c hc) (fun _ _ => rfl) fun _ ha => ⟨rfl, ha⟩
  fstep e f hf := by
    obtain ⟨rfl, hP⟩ := hf
    rw [withJump_fstep h f hP]
    refine refines_bind_pure_rev (h.fstep f hP) (jumpK_of_stepOK h.prim) ?_
    rintro (g | r | ⟨c, g⟩) ha
    · exact ⟨rfl, ha⟩
    · exact rfl
    · exact ⟨⟨rfl, ha.1⟩, rfl, ha.2⟩
  resume e f r' r hf hr := by
    obtain ⟨rfl, hP⟩ := hf
    subst hr
    rw [withJump_resume]
    refine refines_bind_pure_rev (h.resume f r hP) (fun _ _ => rfl) ?_
    rintro (g | q) ha
    · exact ⟨rfl, ha⟩
    · exact rfl
  reloc_init := reloc_withJump_init ri
  reloc_fstep := reloc_withJump_fstep rf rpre rprim
  reloc_resume := reloc_withJump_resume rr rarr

/-- Every call in `Q`, the other way. -/
theorem withJump_callBig_refines_rev (F : FrameSem (SemM ε σ E) C Fr R)
    (H : JumpHooks (SemM ε σ E) C Fr R J A) (Q : C → Prop) (P : Fr → Prop) (h : JumpFreeOn F H Q P)
    (ri : ∀ c, Reloc (F.init c)) (rf : ∀ fr, Reloc (F.fstep fr))
    (rr : ∀ fr r, Reloc (F.resume fr r)) (rpre : ∀ fr a, Reloc (H.pre fr a))
    (rprim : ∀ c p, H.prim c = some p → ∀ fr a, Reloc (p fr a))
    (rarr : ∀ fr a j, Reloc (H.arrive fr a j)) (c : C) (hc : Q c) :
    RefinedBy U (fun r' r => JumpRet r r') (· = ·) (callBig (withJump F H) c) (callBig F c) :=
  refines_callBig (withJump_frameRefinedBy_rev F H Q P h ri rf rr rpre rprim rarr) c c ⟨rfl, hc⟩


/-! ## Congruence: two jumping semantics

A frame-wise refinement between two plain semantics, with hooks that refine for related inputs,
gives a frame-wise refinement between the wrapped ones: optimisation proofs over modules that jump
reuse the plain proof and add the hooks' obligations. -/

section Congr

variable {C' Fr' R' J' A' : Type}

/-- `jumpK` is relocatable when the primitives are. -/
theorem reloc_jumpK {H : JumpHooks (SemM ε σ E) C Fr R J A}
    (rprim : ∀ c p, H.prim c = some p → ∀ fr a, Reloc (p fr a)) (a : A)
    (x : Fr ⊕ (R ⊕ (C × Fr))) : Reloc (H.jumpK a x) := by
  rcases x with g | r | ⟨c, g⟩
  · exact reloc_pure _
  · exact reloc_pure _
  · rcases hc : H.prim c with _ | p
    · simp only [JumpHooks.jumpK, hc]
      exact reloc_pure _
    · simp only [JumpHooks.jumpK, hc]
      exact reloc_map _ (rprim c p hc g a)

/-- Wrapped frames related: the frames by `RF`, the jump states by `RA`. -/
def JFrameRel (RF : Fr → Fr' → Prop) (RA : A → A' → Prop) (e : Fr × A) (e' : Fr' × A') : Prop :=
  RF e.1 e'.1 ∧ RA e.2 e'.2

/-- **The hooks refine**: fresh states related; related calls name a primitive on both sides or on
neither, and related primitives, arrivals and `pre` refine for related inputs; the source's hooks are
relocatable. -/
structure HooksRefinedBy (RC : C → C' → Prop) (RF : Fr → Fr' → Prop) (Rv : R → R' → Prop)
    (RJ : J → J' → Prop) (RA : A → A' → Prop) (U : ε → Prop) (Rs : σ → σ → Prop)
    (Hs : JumpHooks (SemM ε σ E) C Fr R J A) (Ht : JumpHooks (SemM ε σ E) C' Fr' R' J' A') :
    Prop where
  /-- The fresh states are related. -/
  fresh : RA Hs.fresh Ht.fresh
  /-- Related calls name a primitive on both sides or on neither. -/
  prim_none : ∀ c c', RC c c' → (Hs.prim c = none ↔ Ht.prim c' = none)
  /-- Related primitives refine for related frames and jump states. -/
  prim : ∀ c c' p p', RC c c' → Hs.prim c = some p → Ht.prim c' = some p' →
    ∀ f f' a a', RF f f' → RA a a' →
      RefinedBy U (SumRel (JFrameRel RF RA) (SumRel Rv RJ)) Rs (p f a) (p' f' a')
  /-- `arrive` refines for related frames, jump states and jumps. -/
  arrive : ∀ f f' a a' j j', RF f f' → RA a a' → RJ j j' →
    RefinedBy U (SumRel (JFrameRel RF RA) RJ) Rs (Hs.arrive f a j) (Ht.arrive f' a' j')
  /-- `pre` refines for related frames and jump states. -/
  pre : ∀ f f' a a', RF f f' → RA a a' → RefinedBy U RA Rs (Hs.pre f a) (Ht.pre f' a')
  /-- The source's primitives are relocatable. -/
  reloc_prim : ∀ c p, Hs.prim c = some p → ∀ f a, Reloc (p f a)
  /-- The source's `arrive` is relocatable. -/
  reloc_arrive : ∀ f a j, Reloc (Hs.arrive f a j)
  /-- The source's `pre` is relocatable. -/
  reloc_pre : ∀ f a, Reloc (Hs.pre f a)

/-- **Frame-wise refinement passes through the wrapper**: a frame-wise refinement of the plain
semantics and hooks that refine give a frame-wise refinement of the wrapped ones, jumps related by
`RJ` and jump states by `RA`. -/
theorem frameRefinedBy_withJump {RC : C → C' → Prop} {RF : Fr → Fr' → Prop} {Rv : R → R' → Prop}
    {RJ : J → J' → Prop} {RA : A → A' → Prop} {Rs : σ → σ → Prop}
    {Fs : FrameSem (SemM ε σ E) C Fr R} {Ft : FrameSem (SemM ε σ E) C' Fr' R'}
    {Hs : JumpHooks (SemM ε σ E) C Fr R J A} {Ht : JumpHooks (SemM ε σ E) C' Fr' R' J' A'}
    (h : FrameRefinedBy RC RF Rv U Rs Fs Ft) (hH : HooksRefinedBy RC RF Rv RJ RA U Rs Hs Ht) :
    FrameRefinedBy RC (JFrameRel RF RA) (SumRel Rv RJ) U Rs (withJump Fs Hs) (withJump Ft Ht) where
  init c c' hc := by
    rw [withJump_init_def, withJump_init_def]
    exact refines_map (h.reloc_init c) (h.init c c' hc) fun f f' hf => ⟨hf, hH.fresh⟩
  fstep e e' he := by
    obtain ⟨f, a⟩ := e
    obtain ⟨f', a'⟩ := e'
    obtain ⟨hf, ha⟩ := he
    rw [withJump_fstep_def, withJump_fstep_def]
    dsimp only
    refine refines_bind (hH.reloc_pre f a)
      (fun a₁ => reloc_bind (h.reloc_fstep f) (reloc_jumpK hH.reloc_prim a₁))
      (hH.pre f f' a a' hf ha) fun a₁ a₁' ha₁ => ?_
    refine refines_bind (h.reloc_fstep f) (reloc_jumpK hH.reloc_prim a₁) (h.fstep f f' hf)
      fun x y hxy => ?_
    rcases x with g | r | ⟨c, g⟩ <;> rcases y with g' | r' | ⟨c', g'⟩ <;>
      simp only [FrameStepRel] at hxy
    · exact refines_pure (show FrameStepRel RC (JFrameRel RF RA) (SumRel Rv RJ)
        (.inl (g, a₁)) (.inl (g', a₁')) from ⟨hxy, ha₁⟩)
    · exact refines_pure (show FrameStepRel RC (JFrameRel RF RA) (SumRel Rv RJ)
        (.inr (.inl (.inl r))) (.inr (.inl (.inl r'))) from hxy)
    · obtain ⟨hc, hg⟩ := hxy
      rcases hp : Hs.prim c with _ | p <;> rcases hp' : Ht.prim c' with _ | p'
      · simp only [JumpHooks.jumpK, hp, hp']
        exact refines_pure (show FrameStepRel RC (JFrameRel RF RA) (SumRel Rv RJ)
          (.inr (.inr (c, (g, a₁)))) (.inr (.inr (c', (g', a₁')))) from ⟨hc, hg, ha₁⟩)
      · exact absurd ((hH.prim_none c c' hc).mp hp) (by simp [hp'])
      · exact absurd ((hH.prim_none c c' hc).mpr hp') (by simp [hp])
      · simp only [JumpHooks.jumpK, hp, hp']
        refine refines_map (hH.reloc_prim c p hp g a₁)
          (hH.prim c c' p p' hc hp hp' g g' a₁ a₁' hg ha₁) fun x y hxy => ?_
        rcases x with fa | rj <;> rcases y with fa' | rj' <;> simp only [SumRel] at hxy
        · exact hxy
        · exact hxy
  resume e e' r r' he hr := by
    obtain ⟨f, a⟩ := e
    obtain ⟨f', a'⟩ := e'
    obtain ⟨hf, ha⟩ := he
    rw [withJump_resume_def, withJump_resume_def]
    dsimp only
    rcases r with r | j <;> rcases r' with r' | j' <;> simp only [SumRel] at hr
    · rw [JumpHooks.jumpR_inl, JumpHooks.jumpR_inl]
      refine refines_map (h.reloc_resume f r) (h.resume f f' r r' hf hr) fun x y hxy => ?_
      rcases x with g | q <;> rcases y with g' | q' <;> simp only [SumRel] at hxy
      · exact ⟨hxy, ha⟩
      · exact hxy
    · rw [JumpHooks.jumpR_inr, JumpHooks.jumpR_inr]
      refine refines_map (hH.reloc_arrive f a j) (hH.arrive f f' a a' j j' hf ha hr)
        fun x y hxy => ?_
      rcases x with g | q <;> rcases y with g' | q' <;> simp only [SumRel] at hxy
      · exact hxy
      · exact hxy
  reloc_init := reloc_withJump_init h.reloc_init
  reloc_fstep := reloc_withJump_fstep h.reloc_fstep hH.reloc_pre hH.reloc_prim
  reloc_resume := reloc_withJump_resume h.reloc_resume hH.reloc_arrive

/-- Every related call of the two wrapped semantics. -/
theorem withJump_callBig_congr {RC : C → C' → Prop} {RF : Fr → Fr' → Prop} {Rv : R → R' → Prop}
    {RJ : J → J' → Prop} {RA : A → A' → Prop} {Rs : σ → σ → Prop}
    {Fs : FrameSem (SemM ε σ E) C Fr R} {Ft : FrameSem (SemM ε σ E) C' Fr' R'}
    {Hs : JumpHooks (SemM ε σ E) C Fr R J A} {Ht : JumpHooks (SemM ε σ E) C' Fr' R' J' A'}
    (h : FrameRefinedBy RC RF Rv U Rs Fs Ft) (hH : HooksRefinedBy RC RF Rv RJ RA U Rs Hs Ht)
    (c : C) (c' : C') (hc : RC c c') :
    RefinedBy U (SumRel Rv RJ) Rs (callBig (withJump Fs Hs) c) (callBig (withJump Ft Ht) c') :=
  refines_callBig (frameRefinedBy_withJump h hH) c c' hc

end Congr

end FrameWrap

