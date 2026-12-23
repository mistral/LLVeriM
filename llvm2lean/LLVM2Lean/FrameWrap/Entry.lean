import LLVM2Lean.FrameWrap.Jump
import FVM.Core.Effects.Fixes

/-!
# `withEntry`: calls the environment pushes above a running frame

A transformer of FVM's `FrameSem` for control that the environment starts between two steps of a
frame: before each step of the top frame, a poll may push an entry call above it, and when that
call returns, the interrupted frame continues or ends. Some calls are also run by the wrapper
itself, as frames of its own (primitives). The wrapped semantics `withEntry F I` has

* frames `EFrame Fr Pr`: a plain frame (`run`), a primitive's frame (`prim`), or a frame interrupted
  under an entry (`entered`), whose body is a plain or a primitive frame;
* the same calls `C` and results `R`: a call that names a primitive (`prim?`) starts the
  primitive's frame instead of a plain one, and its result goes to the caller as a callee's would.

A primitive is a frame, not a step run in the calling activation (as `withJump`'s primitives are),
so the poll also runs between two steps of a primitive, and an entry call runs before the primitive
returns. The language supplies the hooks (`EntryHooks`). The results:

* **Transparency as an equation** (`callBig_withEntry_never`): when no call names a primitive and
  the poll at a plain frame is `pure none`, the wrapped call is the plain call, with no `Reloc`
  hypothesis.
* **Refinement both ways on a quiet part** (`withEntry_frameRefinedBy`,
  `withEntry_frameRefinedBy_rev`): on states `Q` where the poll at a frame of `P` enters nothing and
  has no effect, for calls `S` that name no primitive and whose frames `P` make only calls in `S`,
  and when the plain semantics keeps `Q` (`QuietOn`), the two semantics refine each other
  frame-wise (FVM's `FrameRefinedBy`) on equal `Q` states, so every call in `S` refines
  (`refines_callBig`) and every triple of the plain call from `Q` states carries
  (`withEntry_triple`).

None needs an FVM change. The module imports `LLVM2Lean.FrameWrap.Jump` for its generic helpers
only (`iter_conj`, `Ensures`, `StepOK`, `ResumeOK`), and FVM's `SemM.Preserves` states that the
plain semantics keeps `Q`. Congruence (two wrapped semantics) is not stated: no refinement between
two entering semantics uses it yet. The event step of the wrapped machine is in `LLVM2Lean.FrameWrap.StepConj`
(`machineStep_withEntry_quiet`). The tests run on a toy whose poll interrupts a frame
(`LLVM2Lean.Tests.FrameWrap.EntryToy`).
-/

open Lean.Order Std.WP

namespace FrameWrap

open FVM FVM.SemM

/-- What a language supplies to the entry wrapper: `C` calls, `Fr` frames, `R` results, `Pr` the
frames of the primitives the wrapper runs itself. -/
structure EntryHooks (m : Type → Type) (C Fr R Pr : Type) where
  /-- The primitive a call names, run as a frame of the wrapper's own instead of a callee's frame.
  `none`: an ordinary call. -/
  prim? : C → Option Pr
  /-- One step of a primitive's frame: go on, or end with a result. A primitive makes no call. -/
  primStep : Pr → m (Pr ⊕ R)
  /-- Before each step of the top frame (a plain frame or a primitive's), the entry call to push
  above it, if any. A poll that enters nothing has no effect where the wrapper should be transparent
  (`QuietOn.poll`). -/
  poll : Fr ⊕ Pr → m (Option C)
  /-- The entry ended with a result above the interrupted frame: the frame continues, or ends at
  once with a result. -/
  leave : Fr ⊕ Pr → R → m ((Fr ⊕ Pr) ⊕ R)

/-- A frame of the wrapped semantics. -/
inductive EFrame (Fr Pr : Type) where
  /-- A plain frame. -/
  | run (fr : Fr)
  /-- A primitive's frame. -/
  | prim (p : Pr)
  /-- A frame interrupted by an entry call, suspended under it until it returns. -/
  | entered (b : Fr ⊕ Pr)
  deriving DecidableEq, Repr

namespace EFrame

variable {Fr Pr : Type}

/-- A plain or a primitive frame as a running frame. -/
def ofBody : Fr ⊕ Pr → EFrame Fr Pr
  | .inl fr => .run fr
  | .inr p => .prim p

/-- What runs in a frame: the plain or primitive frame, the interrupted one under an entry. An
interrupted frame is only ever suspended; stepping it steps its body. -/
def body : EFrame Fr Pr → Fr ⊕ Pr
  | .run fr => .inl fr
  | .prim p => .inr p
  | .entered b => b

@[simp] theorem ofBody_inl (fr : Fr) : ofBody (Pr := Pr) (.inl fr) = .run fr := rfl
@[simp] theorem ofBody_inr (p : Pr) : ofBody (Fr := Fr) (.inr p) = .prim p := rfl
@[simp] theorem body_run (fr : Fr) : body (Pr := Pr) (.run fr) = .inl fr := rfl
@[simp] theorem body_prim (p : Pr) : body (Fr := Fr) (.prim p) = .inr p := rfl
@[simp] theorem body_entered (b : Fr ⊕ Pr) : body (.entered b) = b := rfl

end EFrame

/-- The step results of the wrapped semantics. -/
abbrev EStep (C Fr R Pr : Type) := EFrame Fr Pr ⊕ (R ⊕ (C × EFrame Fr Pr))

namespace EntryHooks

variable {m : Type → Type} [Monad m] {C Fr R Pr : Type}

/-- A plain step result as a wrapped one: its frames run. -/
def liftStep : Fr ⊕ (R ⊕ (C × Fr)) → EStep C Fr R Pr
  | .inl fr => .inl (.run fr)
  | .inr (.inl r) => .inr (.inl r)
  | .inr (.inr (c, susp)) => .inr (.inr (c, .run susp))

/-- A primitive's step result as a wrapped one. -/
def primLift : Pr ⊕ R → EStep C Fr R Pr
  | .inl p => .inl (.prim p)
  | .inr r => .inr (.inl r)

/-- The start of a call: a primitive's frame, or the plain frame running. -/
def entryInit (F : FrameSem m C Fr R) (I : EntryHooks m C Fr R Pr) (c : C) : m (EFrame Fr Pr) :=
  match I.prim? c with
  | some p => pure (.prim p)
  | none => EFrame.run <$> F.init c

/-- The step of a body when no entry is pushed: the plain step, or the primitive's. -/
def bodyStep (F : FrameSem m C Fr R) (I : EntryHooks m C Fr R Pr) :
    Fr ⊕ Pr → m (EStep C Fr R Pr)
  | .inl fr => liftStep <$> F.fstep fr
  | .inr p => primLift <$> I.primStep p

/-- The wrapped step after the poll: an entry call suspends the body under it, or the body
steps. -/
def entryK (F : FrameSem m C Fr R) (I : EntryHooks m C Fr R Pr) (b : Fr ⊕ Pr) :
    Option C → m (EStep C Fr R Pr)
  | some c => pure (.inr (.inr (c, .entered b)))
  | none => I.bodyStep F b

/-- The resumption of the wrapped semantics: a plain frame resumes, an interrupted one leaves its
entry. A primitive's frame makes no call, so it is never resumed; it then passes the result on. -/
def entryR (F : FrameSem m C Fr R) (I : EntryHooks m C Fr R Pr) :
    EFrame Fr Pr → R → m (EFrame Fr Pr ⊕ R)
  | .run fr, r => Sum.map .run id <$> F.resume fr r
  | .prim _, r => pure (.inr r)
  | .entered b, r => Sum.map EFrame.ofBody id <$> I.leave b r

@[simp] theorem liftStep_inl (fr : Fr) :
    liftStep (C := C) (R := R) (Pr := Pr) (.inl fr) = .inl (.run fr) := rfl
@[simp] theorem liftStep_ret (r : R) :
    liftStep (C := C) (Fr := Fr) (Pr := Pr) (.inr (.inl r)) = .inr (.inl r) := rfl
@[simp] theorem liftStep_call (c : C) (susp : Fr) :
    liftStep (R := R) (Pr := Pr) (.inr (.inr (c, susp))) = .inr (.inr (c, .run susp)) := rfl
@[simp] theorem primLift_inl (p : Pr) :
    primLift (C := C) (Fr := Fr) (R := R) (.inl p) = .inl (.prim p) := rfl
@[simp] theorem primLift_inr (r : R) :
    primLift (C := C) (Fr := Fr) (Pr := Pr) (.inr r) = .inr (.inl r) := rfl

variable (F : FrameSem m C Fr R) (I : EntryHooks m C Fr R Pr)

/-- A call that names no primitive starts the plain frame. -/
theorem entryInit_none {c : C} (h : I.prim? c = none) :
    I.entryInit F c = EFrame.run <$> F.init c := by
  simp only [entryInit, h]
/-- A call that names a primitive starts its frame. -/
theorem entryInit_some {c : C} {p : Pr} (h : I.prim? c = some p) :
    I.entryInit F c = pure (.prim p) := by
  simp only [entryInit, h]
@[simp] theorem bodyStep_inl (fr : Fr) : I.bodyStep F (.inl fr) = liftStep <$> F.fstep fr := rfl
@[simp] theorem bodyStep_inr (p : Pr) : I.bodyStep F (.inr p) = primLift <$> I.primStep p := rfl
@[simp] theorem entryK_some (b : Fr ⊕ Pr) (c : C) :
    I.entryK F b (some c) = pure (.inr (.inr (c, .entered b))) := rfl
@[simp] theorem entryK_none (b : Fr ⊕ Pr) : I.entryK F b none = I.bodyStep F b := rfl
@[simp] theorem entryR_run (fr : Fr) (r : R) :
    I.entryR F (.run fr) r = Sum.map .run id <$> F.resume fr r := rfl
@[simp] theorem entryR_prim (p : Pr) (r : R) : I.entryR F (.prim p) r = pure (.inr r) := rfl
@[simp] theorem entryR_entered (b : Fr ⊕ Pr) (r : R) :
    I.entryR F (.entered b) r = Sum.map EFrame.ofBody id <$> I.leave b r := rfl

end EntryHooks

/-- **The entry wrapper**: before each step of the top frame the poll may push an entry call above
it, and a call that names a primitive runs the primitive's frame. -/
def withEntry {m : Type → Type} [Monad m] {C Fr R Pr : Type} (F : FrameSem m C Fr R)
    (I : EntryHooks m C Fr R Pr) : FrameSem m C (EFrame Fr Pr) R where
  init c := I.entryInit F c
  fstep e := I.poll e.body >>= I.entryK F e.body
  resume := I.entryR F

section Defs
variable {m : Type → Type} [Monad m] {C Fr R Pr : Type} (F : FrameSem m C Fr R)
  (I : EntryHooks m C Fr R Pr)

/-- `init` of the wrapped semantics: a primitive's frame, or the plain frame running. -/
theorem withEntry_init_def (c : C) : (withEntry F I).init c = I.entryInit F c := rfl
/-- `fstep` of the wrapped semantics: the poll, then an entry or the body's step. -/
theorem withEntry_fstep_def (e : EFrame Fr Pr) :
    (withEntry F I).fstep e = (I.poll e.body >>= I.entryK F e.body) := rfl
/-- `resume` of the wrapped semantics is `entryR`. -/
theorem withEntry_resume_def (e : EFrame Fr Pr) (r : R) :
    (withEntry F I).resume e r = I.entryR F e r := rfl

end Defs

/-! ## Transparency as an equation (no `Reloc`)

With no primitive named and the poll at a plain frame `pure none`, each machine step of the
wrapped semantics from a configuration of running plain frames is the plain step, its frames
running (`mstep_withEntry_never`); `iter_conj` turns that into the equation of the machines and of
the calls. -/

section Equation

variable {m : Type → Type} [Monad m] [LawfulMonad m] [∀ α, CCPO (m α)] [MonoBind m] [BindAdm m]
  {C Fr R Pr : Type}

/-- A configuration of the plain machine in the wrapped one: every frame running. -/
def EFrame.liftMS : MState C Fr R → MState C (EFrame Fr Pr) R
  | .call c st => .call c (st.map .run)
  | .exec fr st => .exec (.run fr) (st.map .run)
  | .ret r st => .ret r (st.map .run)

omit [∀ α, CCPO (m α)] [MonoBind m] [BindAdm m] in
/-- **One step, lifted**: with no primitive named and the poll at a plain frame `pure none`, a step
of the wrapped machine from a lifted configuration is the plain step, lifted. -/
theorem mstep_withEntry_never (F : FrameSem m C Fr R) (I : EntryHooks m C Fr R Pr)
    (hp : ∀ c, I.prim? c = none) (hpoll : ∀ fr, I.poll (.inl fr) = pure none)
    (s : MState C Fr R) :
    mstep (withEntry F I) (EFrame.liftMS s) = Sum.map EFrame.liftMS id <$> mstep F s := by
  match s with
  | .call c st =>
    show mstep (withEntry F I) (.call c (st.map .run)) = _
    rw [mstep_call, mstep_call, withEntry_init_def, I.entryInit_none F (hp c), Functor.map_map,
      Functor.map_map]
    rfl
  | .exec fr st =>
    show mstep (withEntry F I) (.exec (.run fr) (st.map .run)) = _
    rw [mstep_exec, mstep_exec, withEntry_fstep_def, EFrame.body_run, hpoll fr, pure_bind,
      EntryHooks.entryK_none, EntryHooks.bodyStep_inl, Functor.map_map, Functor.map_map]
    congr 1
    funext x
    rcases x with g | r | ⟨c, g⟩ <;> rfl
  | .ret r [] =>
    show mstep (withEntry F I) (.ret r []) = _
    rw [mstep_ret_nil, mstep_ret_nil, map_pure]
    rfl
  | .ret r (susp :: st) =>
    show mstep (withEntry F I) (.ret r (.run susp :: st.map .run)) = _
    rw [mstep_ret_cons, mstep_ret_cons, withEntry_resume_def, EntryHooks.entryR_run,
      Functor.map_map, Functor.map_map]
    congr 1
    funext x
    rcases x with g | q <;> rfl

/-- **Transparency on the machine**: the wrapped machine from a lifted configuration is the plain
machine. -/
theorem runM_withEntry_never (F : FrameSem m C Fr R) (I : EntryHooks m C Fr R Pr)
    (hp : ∀ c, I.prim? c = none) (hpoll : ∀ fr, I.poll (.inl fr) = pure none)
    (s : MState C Fr R) :
    runM (withEntry F I) (EFrame.liftMS s) = runM F s := by
  rw [runM, runM, iter_conj EFrame.liftMS id (mstep_withEntry_never F I hp hpoll) s, id_map]

/-- **Transparency as an equation**: with no primitive named and the poll at a plain frame
`pure none`, the wrapped call is the plain call. No `Reloc`, no state relation: every statement
about `callBig F c` is one about the wrapped call. -/
theorem callBig_withEntry_never (F : FrameSem m C Fr R) (I : EntryHooks m C Fr R Pr)
    (hp : ∀ c, I.prim? c = none) (hpoll : ∀ fr, I.poll (.inl fr) = pure none) (c : C) :
    callBig (withEntry F I) c = callBig F c := by
  rw [← runM_call_nil, ← runM_call_nil]
  exact runM_withEntry_never F I hp hpoll (.call c [])

end Equation

/-! ## Refinement both ways on a quiet part

The wrapper agrees with the plain semantics on equal states where the poll enters nothing: the
refinements relate equal states that satisfy `Q` (`EqQ Q`), so the plain semantics must keep `Q`,
on outcomes too, since a refinement relates the states its runs end in. -/

variable {ε σ E : Type} {U : ε → Prop}

/-- Equal states that satisfy `Q`: the state relation of the refinements on a quiet part. -/
def EqQ (Q : σ → Prop) (s s' : σ) : Prop := s = s' ∧ Q s

/-- **A program is refined by a target that runs as its map** on `Q` states, when the program keeps
`Q` and relates each value it produces (`V`) to its image: the source takes the target's internal
oracle. -/
theorem refines_of_run_map {α β : Type} {Q : σ → Prop} {V : α → Prop} {Rv : α → β → Prop}
    {x : SemM ε σ E α} {y : SemM ε σ E β} {g : α → β} (hv : Ensures V x)
    (hx : SemM.Preserves Q x) (hy : ∀ o s, Q s → y.run o s = (g <$> x).run o s)
    (hg : ∀ a, V a → Rv a (g a)) : RefinedBy U Rv (EqQ Q) x y := by
  rintro env ss st ⟨rfl, hq⟩ i
  refine ⟨i, .inr ?_⟩
  rw [hy _ _ hq, run_map]
  rcases h : x.run ⟨i, env⟩ ss with ⟨l, ⟨e | a, s₁⟩⟩ | d
  · rw [T.map_ret]
    exact ⟨rfl, rfl, rfl, hx _ _ _ _ _ hq h⟩
  · rw [T.map_ret]
    exact ⟨rfl, hg a (hv _ _ _ _ _ h), rfl, hx _ _ _ _ _ hq h⟩
  · rfl

/-- The converse of `refines_of_run_map`: the target that runs as the map is refined by the
program. -/
theorem refines_of_run_map_rev {α β : Type} {Q : σ → Prop} {V : α → Prop} {Rv : β → α → Prop}
    {x : SemM ε σ E α} {y : SemM ε σ E β} {g : α → β} (hv : Ensures V x)
    (hx : SemM.Preserves Q x) (hy : ∀ o s, Q s → y.run o s = (g <$> x).run o s)
    (hg : ∀ a, V a → Rv (g a) a) : RefinedBy U Rv (EqQ Q) y x := by
  rintro env ss st ⟨rfl, hq⟩ i
  refine ⟨i, .inr ?_⟩
  rw [hy _ _ hq, run_map]
  rcases h : x.run ⟨i, env⟩ ss with ⟨l, ⟨e | a, s₁⟩⟩ | d
  · rw [T.map_ret]
    exact ⟨rfl, rfl, rfl, hx _ _ _ _ _ hq h⟩
  · rw [T.map_ret]
    exact ⟨rfl, hg a (hv _ _ _ _ _ h), rfl, hx _ _ _ _ _ hq h⟩
  · rfl

variable {C Fr R Pr : Type}

/-- The calls the plain semantics makes where the wrapper agrees: the same call, in `S` (calls that
name no primitive, `QuietOn.prim`). -/
def EntryCall (S : C → Prop) (c c' : C) : Prop := c = c' ∧ S c

/-- A plain frame and the wrapped one: the same frame running, in `P`. -/
def EntryFrame (P : Fr → Prop) (f : Fr) (e : EFrame Fr Pr) : Prop := e = .run f ∧ P f

/-- **The quiet hypothesis on states `Q`, calls `S` and frames `P`**: on `Q` states the poll at a
`P` frame enters nothing and has no effect; no call in `S` names a primitive; a call in `S` starts
a `P` frame, a `P` frame's step stays in `P` and makes only calls in `S`, and its resumption stays
in `P` (as `JumpFreeOn`); and the plain semantics keeps `Q` there, on outcomes too. `Q` is, for
instance, "no entry is enabled", and `S` and `P` the calls into a set of functions closed under the
call graph that names no primitive, and those functions' frames. -/
structure QuietOn (F : FrameSem (SemM ε σ E) C Fr R) (I : EntryHooks (SemM ε σ E) C Fr R Pr)
    (Q : σ → Prop) (S : C → Prop) (P : Fr → Prop) : Prop where
  /-- On `Q` states the poll at a `P` frame enters nothing, with no event and no change of
  state. -/
  poll : ∀ fr, P fr → ∀ o s, Q s → (I.poll (.inl fr)).run o s = .ret [] (.ok none, s)
  /-- No call in `S` names a primitive. -/
  prim : ∀ c, S c → I.prim? c = none
  /-- A call in `S` starts a `P` frame. -/
  init : ∀ c, S c → Ensures P (F.init c)
  /-- A step of a `P` frame gives a `P` frame, a result, or a call in `S` from a `P` frame. -/
  fstep : ∀ fr, P fr → Ensures (StepOK S P) (F.fstep fr)
  /-- A resumption of a `P` frame gives a `P` frame or a result. -/
  resume : ∀ fr r, P fr → Ensures (ResumeOK P) (F.resume fr r)
  /-- The start of a call in `S` keeps `Q`. -/
  keeps_init : ∀ c, S c → SemM.Preserves Q (F.init c)
  /-- A step of a `P` frame keeps `Q`. -/
  keeps_fstep : ∀ fr, P fr → SemM.Preserves Q (F.fstep fr)
  /-- A resumption of a `P` frame keeps `Q`. -/
  keeps_resume : ∀ fr r, P fr → SemM.Preserves Q (F.resume fr r)

/-- **The never-entering case**: no call names a primitive and the poll at a plain frame is
`pure none`; then every state, call and frame qualify. -/
theorem QuietOn.of_never {F : FrameSem (SemM ε σ E) C Fr R}
    {I : EntryHooks (SemM ε σ E) C Fr R Pr} (hp : ∀ c, I.prim? c = none)
    (hpoll : ∀ fr, I.poll (.inl fr) = pure none) :
    QuietOn F I (fun _ => True) (fun _ => True) (fun _ => True) where
  poll fr _ o s _ := by rw [hpoll fr, run_pure]
  prim c _ := hp c
  init _ _ _ _ _ _ _ _ := trivial
  fstep _ _ _ _ _ a _ _ := by
    rcases a with g | r | ⟨c, g⟩
    · trivial
    · trivial
    · exact ⟨trivial, trivial⟩
  resume _ _ _ _ _ _ a _ _ := by
    rcases a with g | r <;> trivial
  keeps_init _ _ _ _ _ _ _ _ _ := trivial
  keeps_fstep _ _ _ _ _ _ _ _ _ := trivial
  keeps_resume _ _ _ _ _ _ _ _ _ _ := trivial

section Steps

variable {F : FrameSem (SemM ε σ E) C Fr R} {I : EntryHooks (SemM ε σ E) C Fr R Pr}
  {Q : σ → Prop} {S : C → Prop} {P : Fr → Prop}

/-- `init` of the wrapped semantics on a call in `S`: the plain frame, running. -/
theorem withEntry_init_quiet (h : QuietOn F I Q S P) {c : C} (hc : S c) :
    (withEntry F I).init c = EFrame.run <$> F.init c :=
  I.entryInit_none F (h.prim c hc)

/-- `fstep` of the wrapped semantics from a running `P` frame and a `Q` state: the poll drops out,
and the plain step runs, lifted. -/
theorem withEntry_fstep_quiet (h : QuietOn F I Q S P) {fr : Fr} (hP : P fr) {o : Orc} {s : σ}
    (hq : Q s) :
    ((withEntry F I).fstep (.run fr)).run o s = (EntryHooks.liftStep <$> F.fstep fr).run o s := by
  rw [withEntry_fstep_def, EFrame.body_run, run_bind_ok (h.poll fr hP o s hq), T.prepend_nil,
    EntryHooks.entryK_none, EntryHooks.bodyStep_inl]

/-- `resume` of the wrapped semantics on a running frame: the plain `resume`, lifted. -/
theorem withEntry_resume_run (fr : Fr) (r : R) :
    (withEntry F I).resume (.run fr) r = Sum.map EFrame.run id <$> F.resume fr r := rfl

/-- On a step result that `StepOK` admits, the lifted result is related to it. -/
theorem frameStepRel_liftStep {x : Fr ⊕ (R ⊕ (C × Fr))} (hx : StepOK S P x) :
    FrameStepRel (EntryCall S) (EntryFrame (Pr := Pr) P) (· = ·) x (EntryHooks.liftStep x) := by
  rcases x with g | r | ⟨c, g⟩
  · exact ⟨rfl, hx⟩
  · exact rfl
  · exact ⟨⟨rfl, hx.1⟩, rfl, hx.2⟩

/-- On a resumption result that `ResumeOK` admits, the lifted result is related to it. -/
theorem sumRel_liftResume {x : Fr ⊕ R} (hx : ResumeOK P x) :
    SumRel (EntryFrame (Pr := Pr) P) (· = ·) x (Sum.map EFrame.run id x) := by
  rcases x with g | q
  · exact ⟨rfl, hx⟩
  · exact rfl

end Steps

variable [HasTicks σ]

/-! ## Relocation of the wrapped primitives -/

section Reloc

variable {F : FrameSem (SemM ε σ E) C Fr R} {I : EntryHooks (SemM ε σ E) C Fr R Pr}

/-- The wrapped `init` is relocatable when the plain one is. -/
theorem reloc_withEntry_init (ri : ∀ c, Reloc (F.init c)) (c : C) :
    Reloc ((withEntry F I).init c) := by
  rw [withEntry_init_def]
  rcases hc : I.prim? c with _ | p
  · rw [I.entryInit_none F hc]
    exact reloc_map _ (ri c)
  · rw [I.entryInit_some F hc]
    exact reloc_pure _

/-- A body's step is relocatable when the plain step and the primitives' steps are. -/
theorem reloc_bodyStep (rf : ∀ fr, Reloc (F.fstep fr)) (rprim : ∀ p, Reloc (I.primStep p))
    (b : Fr ⊕ Pr) : Reloc (I.bodyStep F b) := by
  rcases b with fr | p
  · exact reloc_map _ (rf fr)
  · exact reloc_map _ (rprim p)

/-- The wrapped `fstep` is relocatable when the plain one, the poll and the primitives' steps
are. -/
theorem reloc_withEntry_fstep (rf : ∀ fr, Reloc (F.fstep fr)) (rpoll : ∀ b, Reloc (I.poll b))
    (rprim : ∀ p, Reloc (I.primStep p)) (e : EFrame Fr Pr) : Reloc ((withEntry F I).fstep e) := by
  rw [withEntry_fstep_def]
  refine reloc_bind (rpoll _) fun x => ?_
  rcases x with _ | c
  · exact reloc_bodyStep rf rprim _
  · exact reloc_pure _

/-- The wrapped `resume` is relocatable when the plain one and `leave` are. -/
theorem reloc_withEntry_resume (rr : ∀ fr r, Reloc (F.resume fr r))
    (rleave : ∀ b r, Reloc (I.leave b r)) (e : EFrame Fr Pr) (r : R) :
    Reloc ((withEntry F I).resume e r) := by
  rcases e with fr | p | b
  · exact reloc_map _ (rr fr r)
  · exact reloc_pure _
  · exact reloc_map _ (rleave b r)

end Reloc

/-- **Transparency, frame-wise**: on a quiet part (`QuietOn`), the wrapped semantics refines the
plain one in FVM's frame-wise sense, on equal `Q` states, with the same calls in `S`, the frame
running, and the same result. -/
theorem withEntry_frameRefinedBy (F : FrameSem (SemM ε σ E) C Fr R)
    (I : EntryHooks (SemM ε σ E) C Fr R Pr) (Q : σ → Prop) (S : C → Prop) (P : Fr → Prop)
    (h : QuietOn F I Q S P) (ri : ∀ c, Reloc (F.init c)) (rf : ∀ fr, Reloc (F.fstep fr))
    (rr : ∀ fr r, Reloc (F.resume fr r)) :
    FrameRefinedBy (EntryCall S) (EntryFrame P) (· = ·) U (EqQ Q) F (withEntry F I) where
  init c c' hc := by
    obtain ⟨rfl, hc⟩ := hc
    exact refines_of_run_map (g := EFrame.run) (h.init c hc) (h.keeps_init c hc)
      (fun _ _ _ => by rw [withEntry_init_quiet h hc]) fun _ ha => ⟨rfl, ha⟩
  fstep f e hf := by
    obtain ⟨rfl, hP⟩ := hf
    exact refines_of_run_map (g := EntryHooks.liftStep) (h.fstep f hP) (h.keeps_fstep f hP)
      (fun _ _ hq => withEntry_fstep_quiet h hP hq) fun _ ha => frameStepRel_liftStep ha
  resume f e r r' hf hr := by
    obtain ⟨rfl, hP⟩ := hf
    subst hr
    exact refines_of_run_map (g := Sum.map EFrame.run id) (h.resume f r hP) (h.keeps_resume f r hP)
      (fun _ _ _ => rfl)
      fun _ ha => sumRel_liftResume ha
  reloc_init := ri
  reloc_fstep := rf
  reloc_resume := rr

/-- Every call in `S`: `refines_callBig` on the frame-wise refinement. -/
theorem withEntry_callBig_refines (F : FrameSem (SemM ε σ E) C Fr R)
    (I : EntryHooks (SemM ε σ E) C Fr R Pr) (Q : σ → Prop) (S : C → Prop) (P : Fr → Prop)
    (h : QuietOn F I Q S P) (ri : ∀ c, Reloc (F.init c)) (rf : ∀ fr, Reloc (F.fstep fr))
    (rr : ∀ fr r, Reloc (F.resume fr r)) (c : C) (hc : S c) :
    RefinedBy U (· = ·) (EqQ Q) (callBig F c) (callBig (withEntry F I) c) :=
  refines_callBig (withEntry_frameRefinedBy F I Q S P h ri rf rr) c c ⟨rfl, hc⟩

/-- **A triple carries** (`triple_of_refines`): a triple of a plain call in `S` whose precondition
implies `Q` and whose assertions ignore the internal oracle holds of the wrapped call. -/
theorem withEntry_triple (F : FrameSem (SemM ε σ E) C Fr R)
    (I : EntryHooks (SemM ε σ E) C Fr R Pr) (Q : σ → Prop) (S : C → Prop) (P : Fr → Prop)
    (h : QuietOn F I Q S P) (ri : ∀ c, Reloc (F.init c)) (rf : ∀ fr, Reloc (F.fstep fr))
    (rr : ∀ fr r, Reloc (F.resume fr r)) (c : C) (hc : S c)
    {pre : Assn σ E} {post : R → Assn σ E} {EU : ε → σ → List E → Prop} {D : DivPost E}
    (hub : ∀ e s l, EU e s l → ¬ U e) (hpreQ : ∀ o s l, pre o s l → Q s)
    (hpreInt : ∀ i i' env s l, pre ⟨i, env⟩ s l → pre ⟨i', env⟩ s l)
    (hpostInt : ∀ a i i' env s l, post a ⟨i', env⟩ s l → post a ⟨i, env⟩ s l)
    (hsrc : Triple (callBig F c) pre post (EU, D)) :
    Triple (callBig (withEntry F I) c) pre post (EU, D) :=
  triple_of_refines (withEntry_callBig_refines (U := U) F I Q S P h ri rf rr c hc) hub
    (fun i env st l hp => ⟨st, ⟨rfl, hpreQ _ _ _ hp⟩, fun i' => hpreInt i i' env st l hp⟩)
    (fun a b i i' env s s' l hab hs hp => by
      obtain ⟨rfl, _⟩ := hs
      subst hab
      exact hpostInt a i i' env s l hp)
    (fun _ _ _ _ hs he => hs.1 ▸ he) hsrc

/-! ## The converse: the plain semantics refines the wrapped one -/

/-- **The converse frame-wise refinement**: on a quiet part, the plain semantics refines the wrapped
one, whose primitives must then be relocatable: the plain ones, the poll, the primitives' steps
and `leave`. With `withEntry_frameRefinedBy`, the two agree on every call in `S` from `Q` states. -/
theorem withEntry_frameRefinedBy_rev (F : FrameSem (SemM ε σ E) C Fr R)
    (I : EntryHooks (SemM ε σ E) C Fr R Pr) (Q : σ → Prop) (S : C → Prop) (P : Fr → Prop)
    (h : QuietOn F I Q S P) (ri : ∀ c, Reloc (F.init c)) (rf : ∀ fr, Reloc (F.fstep fr))
    (rr : ∀ fr r, Reloc (F.resume fr r)) (rpoll : ∀ b, Reloc (I.poll b))
    (rprim : ∀ p, Reloc (I.primStep p)) (rleave : ∀ b r, Reloc (I.leave b r)) :
    FrameRefinedBy (fun c' c => EntryCall S c c') (fun e f => EntryFrame P f e)
      (· = ·) U (EqQ Q) (withEntry F I) F where
  init c' c hc := by
    obtain ⟨rfl, hc⟩ := hc
    exact refines_of_run_map_rev (g := EFrame.run) (h.init c hc) (h.keeps_init c hc)
      (fun _ _ _ => by rw [withEntry_init_quiet h hc]) fun _ ha => ⟨rfl, ha⟩
  fstep e f hf := by
    obtain ⟨rfl, hP⟩ := hf
    refine refines_of_run_map_rev (g := EntryHooks.liftStep) (h.fstep f hP) (h.keeps_fstep f hP)
      (fun _ _ hq => withEntry_fstep_quiet h hP hq) fun x ha => ?_
    rcases x with g | r | ⟨c, g⟩
    · exact ⟨rfl, ha⟩
    · exact rfl
    · exact ⟨⟨rfl, ha.1⟩, rfl, ha.2⟩
  resume e f r' r hf hr := by
    obtain ⟨rfl, hP⟩ := hf
    subst hr
    refine refines_of_run_map_rev (g := Sum.map EFrame.run id) (h.resume f r' hP)
      (h.keeps_resume f r' hP) (fun _ _ _ => rfl) fun x ha => ?_
    rcases x with g | q
    · exact ⟨rfl, ha⟩
    · exact rfl
  reloc_init := reloc_withEntry_init ri
  reloc_fstep := reloc_withEntry_fstep rf rpoll rprim
  reloc_resume := reloc_withEntry_resume rr rleave

/-- Every call in `S`, the other way. -/
theorem withEntry_callBig_refines_rev (F : FrameSem (SemM ε σ E) C Fr R)
    (I : EntryHooks (SemM ε σ E) C Fr R Pr) (Q : σ → Prop) (S : C → Prop) (P : Fr → Prop)
    (h : QuietOn F I Q S P) (ri : ∀ c, Reloc (F.init c)) (rf : ∀ fr, Reloc (F.fstep fr))
    (rr : ∀ fr r, Reloc (F.resume fr r)) (rpoll : ∀ b, Reloc (I.poll b))
    (rprim : ∀ p, Reloc (I.primStep p)) (rleave : ∀ b r, Reloc (I.leave b r)) (c : C)
    (hc : S c) :
    RefinedBy U (· = ·) (EqQ Q) (callBig (withEntry F I) c) (callBig F c) :=
  refines_callBig (withEntry_frameRefinedBy_rev F I Q S P h ri rf rr rpoll rprim rleave) c c
    ⟨rfl, hc⟩

end FrameWrap
