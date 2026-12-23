import FVM.Core.Order
import FVM.Core.Iter

/-!
# Frame semantics, the big step and the explicit-stack machine

A language gives its function activations as a *frame semantics* `FrameSem m C Fr R`
(docs: machine layer, "FVM.Core.Machine.Frame"): three call-free, loop-free primitives on frames
(`init`, `fstep`, `resume`). Two semantics are derived from it, and they are equal for every frame
semantics (`runM_eq_denM`):

* the **big step** `callBig F c = F.init c >>= iter (bigStep F (callBig F))`: one least fixpoint,
  in which a call is the callee's whole meaning (non-tail recursion through `bigStep`). It is the
  reference semantics: contracts, `vcgen` and `@[spec]` lemmas live on it
  (docs: machine layer, "The big step and the machine");
* the **machine** `runM F = iter (mstep F)` over explicit stacks `MState C Fr R`: a call pushes, a
  return pops, and the loop is tail recursive. It serves stack bounds, the events emitted inside
  callees, the requirements that each activation owes (progress, a return) and execution.

The language author writes only the three primitives; `callBig`, `runM`, their equality and the
monotonicity of `callBig` are library code, so a language registers no monotonicity lemma
(`monotone_bigStep`). The equality needs a monad with `LawfulMonad`, `CCPO`, `MonoBind` and
`BindAdm`; the monad `ReaderT ρ (ExceptT ε (StateT σ Option))` has all four, and so has the same
stack over any other base that has them.

Every case split of a continuation goes through one named function (`kont`, `bigK`, `execK`,
`retK`) with `@[simp]` equations, so downstream modules never re-generate matcher lemmas
(docs: working on FVM, "Pitfalls").

**Credits.** `callBig`, one fixpoint for all calls, follows the `mrec` of Interaction Trees, as
Vellvm uses it for calls. `MState` follows the `Callstate`, `State` and `Returnstate` of CompCert's
Clight, and `runM_call` its `eval_funcall_steps`, as an equation instead of an implication. The
stack of suspended frames is the defunctionalised continuation of the big step (Reynolds, 1972;
Ager, Biernacki, Danvy and Midtgaard, 2003) (docs: credits, "The machine layer"). One frame
semantics from which both are derived, with their equality as a library theorem, is FVM's own
(docs: credits, "Original to FVM").
-/

open Lean.Order

namespace FVM

/-- The three call-free, loop-free primitives of a language's function activations
(docs: machine layer, "FVM.Core.Machine.Frame"). `C` is a call (callee and arguments), `Fr` a frame
(an activation's local state, including where it is suspended), `R` a frame's result (a value, or a
result that frames pass on at once). The primitives may use every effect of `m` (state, reader,
exceptions), but must not call or loop: calls are expressed by `fstep` returning
`.inr (.inr (c, susp))`, and loops by `fstep` returning `.inl`
(docs: machine layer, "Three rules for a frame semantics", rule 2). -/
structure FrameSem (m : Type → Type) (C Fr R : Type) where
  /-- Set up the callee's frame for a call (arguments, the push's stack charge). -/
  init : C → m Fr
  /-- Run the frame to its next control decision: continue with a new frame (`.inl`), end with a
  result (`.inr (.inl r)`), or call `c`, leaving the suspended frame (`.inr (.inr (c, susp))`). -/
  fstep : Fr → m (Fr ⊕ (R ⊕ (C × Fr)))
  /-- A callee ended with `r` into the suspended frame: continue, or end the frame at once (e.g. a
  result that this frame passes on without handling it). -/
  resume : Fr → R → m (Fr ⊕ R)

/-! ## The big step -/

section BigStep
variable {m : Type → Type} [Monad m] {C Fr R : Type}

/-- The big step's continuation after a frame's step: a call is the callee's whole meaning
`call c`, after which the suspended frame resumes. -/
def bigK (F : FrameSem m C Fr R) (call : C → m R) : Fr ⊕ (R ⊕ (C × Fr)) → m (Fr ⊕ R)
  | .inl fr => pure (.inl fr)
  | .inr (.inl r) => pure (.inr r)
  | .inr (.inr (c, susp)) => call c >>= F.resume susp

@[simp] theorem bigK_inl (F : FrameSem m C Fr R) (call : C → m R) (fr : Fr) :
    bigK F call (.inl fr) = pure (.inl fr) := rfl
@[simp] theorem bigK_ret (F : FrameSem m C Fr R) (call : C → m R) (r : R) :
    bigK F call (.inr (.inl r)) = pure (.inr r) := rfl
@[simp] theorem bigK_call (F : FrameSem m C Fr R) (call : C → m R) (c : C) (susp : Fr) :
    bigK F call (.inr (.inr (c, susp))) = (call c >>= F.resume susp) := rfl

/-- The big-step frame step, open in the meaning `call` of calls: the step of the loop that runs
one activation. With `call := callBig F`, that loop is the frame loop of the big step `callBig`. -/
def bigStep (F : FrameSem m C Fr R) (call : C → m R) (fr : Fr) : m (Fr ⊕ R) :=
  F.fstep fr >>= bigK F call

end BigStep

section Order
variable {m : Type → Type} [Monad m] [∀ α, CCPO (m α)] [MonoBind m] {C Fr R : Type}

/-- `bigStep` is monotone in the meaning of calls: the recursive call sits only right of a bind. -/
theorem bigStep_mono (F : FrameSem m C Fr R) {call₁ call₂ : C → m R} (h : call₁ ⊑ call₂)
    (fr : Fr) : bigStep F call₁ fr ⊑ bigStep F call₂ fr := by
  apply MonoBind.bind_mono_right
  rintro (fr' | r | ⟨c, susp⟩)
  · exact PartialOrder.rel_refl
  · exact PartialOrder.rel_refl
  · exact MonoBind.bind_mono_left (h c)

/-- Lets `partial_fixpoint` see through `bigStep`: with `monotone_iter` this proves `callBig`
monotone, once for every frame semantics. Stated for the step as a function (not at a frame),
because that is the goal `monotone_iter` leaves. -/
@[partial_fixpoint_monotone]
theorem monotone_bigStep {γ : Sort _} [PartialOrder γ] (F : FrameSem m C Fr R)
    (call : γ → C → m R) (hcall : monotone call) :
    monotone (fun x => bigStep F (call x)) :=
  fun _ _ h fr => bigStep_mono F (hcall _ _ h) fr

end Order

/-- **The big-step call** (docs: machine layer, "FVM.Core.Machine.Frame"): set up the callee's
frame, then run its frame loop, each call inside being the callee's whole meaning. One least
fixpoint; non-tail recursive. This is the reference semantics: a language's call is `callBig` of its
frame semantics. The frame loop is written applied to `fr` so that the registered `monotone_iter`
(stated at a point) applies. After the `mrec` of Interaction Trees
(docs: credits, "The machine layer"). -/
def callBig {m : Type → Type} [Monad m] [∀ α, CCPO (m α)] [MonoBind m] {C Fr R : Type}
    (F : FrameSem m C Fr R) (c : C) : m R :=
  F.init c >>= fun fr => iter (bigStep F (callBig F)) fr
partial_fixpoint

/-! ## The machine -/

/-- A machine configuration (docs: machine layer, "FVM.Core.Machine.Frame"): a call about to set up
its callee, a running frame, or a result on its way back. `st` is the stack of suspended frames,
innermost first. After CompCert's `Callstate`, `State` and `Returnstate`
(docs: credits, "The machine layer"). -/
inductive MState (C Fr R : Type) where
  /-- About to set up the callee of `c`, above the suspended frames `st`. -/
  | call (c : C) (st : List Fr)
  /-- Running the frame `fr`, above `st`. -/
  | exec (fr : Fr) (st : List Fr)
  /-- A frame ended with `r`; the next frame to resume is the head of `st`. -/
  | ret (r : R) (st : List Fr)
  deriving Repr, DecidableEq

namespace MState
variable {C Fr R : Type}

/-- The number of frames: the suspended ones, plus the running (or starting) one. -/
def depth : MState C Fr R → Nat
  | .call _ st => st.length + 1
  | .exec _ st => st.length + 1
  | .ret _ st => st.length

@[simp] theorem depth_call (c : C) (st : List Fr) : (call c st : MState C Fr R).depth = st.length + 1 := rfl
@[simp] theorem depth_exec (fr : Fr) (st : List Fr) : (exec fr st : MState C Fr R).depth = st.length + 1 := rfl
@[simp] theorem depth_ret (r : R) (st : List Fr) : (ret r st : MState C Fr R).depth = st.length := rfl

end MState

section Machine
variable {m : Type → Type} [Monad m] {C Fr R : Type}

/-- The machine's transition after the running frame's step, above `st`: continue,
return (pop), or call (push the suspended frame). A pure function: the machine does nothing but
run one primitive and rearrange the stack. -/
def execK (st : List Fr) : Fr ⊕ (R ⊕ (C × Fr)) → MState C Fr R ⊕ R
  | .inl fr => .inl (.exec fr st)
  | .inr (.inl r) => .inl (.ret r st)
  | .inr (.inr (c, susp)) => .inl (.call c (susp :: st))

/-- The machine's transition after resuming the frame popped off `st`: continue it, or it ends
at once and its result goes to the next frame. -/
def retK (st : List Fr) : Fr ⊕ R → MState C Fr R ⊕ R
  | .inl fr => .inl (.exec fr st)
  | .inr r => .inl (.ret r st)

@[simp] theorem execK_inl (st : List Fr) (fr : Fr) :
    (execK st (.inl fr) : MState C Fr R ⊕ R) = .inl (.exec fr st) := rfl
@[simp] theorem execK_ret (st : List Fr) (r : R) :
    (execK st (.inr (.inl r)) : MState C Fr R ⊕ R) = .inl (.ret r st) := rfl
@[simp] theorem execK_call (st : List Fr) (c : C) (susp : Fr) :
    (execK st (.inr (.inr (c, susp))) : MState C Fr R ⊕ R) = .inl (.call c (susp :: st)) := rfl
@[simp] theorem retK_inl (st : List Fr) (fr : Fr) :
    (retK st (.inl fr) : MState C Fr R ⊕ R) = .inl (.exec fr st) := rfl
@[simp] theorem retK_inr (st : List Fr) (r : R) :
    (retK st (.inr r) : MState C Fr R ⊕ R) = .inl (.ret r st) := rfl

/-- **One machine step** (docs: machine layer, "FVM.Core.Machine.Frame"): a call runs `init` and
pushes the new frame, a running frame takes one `fstep`, a result pops into the next frame by
`resume`, and a result on the empty stack ends the run. Never recursive: a step runs at most one
primitive, so the machine's steps are as fine as the primitives, and no finer. -/
def mstep (F : FrameSem m C Fr R) : MState C Fr R → m (MState C Fr R ⊕ R)
  | .call c st => (fun fr => .inl (.exec fr st)) <$> F.init c
  | .exec fr st => execK st <$> F.fstep fr
  | .ret r [] => pure (.inr r)
  | .ret r (susp :: st) => retK st <$> F.resume susp r

@[simp] theorem mstep_call (F : FrameSem m C Fr R) (c : C) (st : List Fr) :
    mstep F (.call c st) = (fun fr => .inl (.exec fr st)) <$> F.init c := rfl
@[simp] theorem mstep_exec (F : FrameSem m C Fr R) (fr : Fr) (st : List Fr) :
    mstep F (.exec fr st) = execK st <$> F.fstep fr := rfl
@[simp] theorem mstep_ret_nil (F : FrameSem m C Fr R) (r : R) :
    mstep F (.ret r []) = pure (.inr r) := rfl
@[simp] theorem mstep_ret_cons (F : FrameSem m C Fr R) (r : R) (susp : Fr) (st : List Fr) :
    mstep F (.ret r (susp :: st)) = retK st <$> F.resume susp r := rfl

/-- **A machine step changes the depth by at most one**
(docs: machine layer, "FVM.Core.Machine.Frame"): every step is a computation followed by a pure
transition that changes the depth by at most one; in `mstep`, that computation is at most one
primitive. A call state is counted with its callee, so a call step keeps the depth. -/
theorem mstep_depth [LawfulMonad m] (F : FrameSem m C Fr R) (s : MState C Fr R) :
    ∃ (X : Type) (p : m X) (g : X → MState C Fr R ⊕ R), mstep F s = g <$> p ∧
      ∀ x s', g x = .inl s' → s'.depth ≤ s.depth + 1 ∧ s.depth ≤ s'.depth + 1 := by
  match s with
  | .call c st => exact ⟨_, _, _, rfl, fun _ s' h => by cases h; simp⟩
  | .exec fr st =>
    refine ⟨_, _, _, rfl, fun x s' h => ?_⟩
    rcases x with fr' | r | ⟨c, susp⟩ <;> cases h <;> simp <;> omega
  | .ret r [] => exact ⟨Unit, pure (), fun _ => .inr r, by simp, fun _ _ h => by cases h⟩
  | .ret r (susp :: st) =>
    refine ⟨_, _, _, rfl, fun x s' h => ?_⟩
    rcases x with fr' | r' <;> cases h <;> simp <;> omega

/-- **What the three primitives have, every machine step has** (docs: machine layer,
"FVM.Core.Machine.Frame"), for a property `Φ` of computations that `<$>` and `pure` keep: a step
maps the run of one primitive to the next configuration, or ends at once with `pure`. Provisional.
So a property such as "no run diverges" or "every run keeps a state invariant" is proved of `mstep`
from the primitives alone, and the shapes of the frames stay in the primitives' premises. `hmap` and
`hpure` take the form of a property's own `map` and `pure` rules. -/
theorem mstep_of (F : FrameSem m C Fr R) (Φ : (α : Type) → m α → Prop)
    (hmap : ∀ {α β : Type} (g : α → β) {x : m α}, Φ α x → Φ β (g <$> x))
    (hpure : ∀ {α : Type} (a : α), Φ α (pure a))
    (hinit : ∀ c, Φ _ (F.init c)) (hfstep : ∀ fr, Φ _ (F.fstep fr))
    (hresume : ∀ fr r, Φ _ (F.resume fr r)) (s : MState C Fr R) : Φ _ (mstep F s) :=
  match s with
  | .call c _ => hmap _ (hinit c)
  | .exec fr _ => hmap _ (hfstep fr)
  | .ret _ [] => hpure _
  | .ret r (susp :: _) => hmap _ (hresume susp r)

end Machine

section Run
variable {m : Type → Type} [Monad m] [∀ α, CCPO (m α)] [MonoBind m] {C Fr R : Type}

/-- **The explicit-stack machine** (docs: machine layer, "FVM.Core.Machine.Frame"): iterate `mstep`
until the outermost frame returns. Tail recursive only; divergence, inside a callee or not, is the
bottom of `m`. -/
def runM (F : FrameSem m C Fr R) : MState C Fr R → m R := iter (mstep F)

/-- The machine's continuation for a stack: pop into its head frame and keep running. -/
def resumeM (F : FrameSem m C Fr R) (st : List Fr) (r : R) : m R := runM F (.ret r st)

/-- What a suspended frame does with a result in the big-step world: resume it, then run the rest
of its activation by the big step. -/
def contBig (F : FrameSem m C Fr R) (susp : Fr) (r : R) : m R :=
  F.resume susp r >>= kont (iter (bigStep F (callBig F)))

/-- **The big-step meaning of a stack** of suspended frames: resume the innermost with the
result, finish its activation, and pass its result outwards. The target of a frame-local
specification of a suspended frame (docs: machine layer, "FVM.Core.Machine.Transfer"). -/
def resumeBig (F : FrameSem m C Fr R) : List Fr → R → m R
  | [], r => pure r
  | susp :: st, r => contBig F susp r >>= resumeBig F st

@[simp] theorem resumeBig_nil (F : FrameSem m C Fr R) (r : R) : resumeBig F [] r = pure r := rfl
@[simp] theorem resumeBig_cons (F : FrameSem m C Fr R) (susp : Fr) (st : List Fr) (r : R) :
    resumeBig F (susp :: st) r = (contBig F susp r >>= resumeBig F st) := rfl

/-- **The big-step meaning of a machine configuration**: the callee's (or running frame's) whole
activation by the big step, then the stack by `resumeBig`. -/
def denM (F : FrameSem m C Fr R) : MState C Fr R → m R
  | .call c st => callBig F c >>= resumeBig F st
  | .exec fr st => iter (bigStep F (callBig F)) fr >>= resumeBig F st
  | .ret r st => resumeBig F st r

@[simp] theorem denM_call (F : FrameSem m C Fr R) (c : C) (st : List Fr) :
    denM F (.call c st) = (callBig F c >>= resumeBig F st) := rfl
@[simp] theorem denM_exec (F : FrameSem m C Fr R) (fr : Fr) (st : List Fr) :
    denM F (.exec fr st) = (iter (bigStep F (callBig F)) fr >>= resumeBig F st) := rfl
@[simp] theorem denM_ret (F : FrameSem m C Fr R) (r : R) (st : List Fr) :
    denM F (.ret r st) = resumeBig F st r := rfl

/-- The big-step call, unfolded once. -/
theorem callBig_unfold (F : FrameSem m C Fr R) (c : C) :
    callBig F c = (F.init c >>= iter (bigStep F (callBig F))) := by
  rw [callBig.eq_1]

/-- The machine, unfolded once. -/
theorem runM_unfold (F : FrameSem m C Fr R) (s : MState C Fr R) :
    runM F s = (mstep F s >>= kont (runM F)) :=
  iter_unfold _ s

/-- Fixpoint induction for `iter`, with the loop body written through `kont`. -/
theorem iter_induct_kont {S R' : Type} (step : S → m (S ⊕ R')) (P : (S → m R') → Prop)
    (hadm : admissible P) (h : ∀ X, P X → P (fun s => step s >>= kont X)) : P (iter step) :=
  iter.fixpoint_induct step P hadm h

/-- Fixpoint induction for `callBig`, with the frame loop written through `bigStep`. -/
theorem callBig_induct (F : FrameSem m C Fr R) (P : (C → m R) → Prop) (hadm : admissible P)
    (h : ∀ X, P X → P (fun c => F.init c >>= iter (bigStep F X))) : P (callBig F) :=
  callBig.fixpoint_induct F P hadm h

/-- **Fixpoint induction on `callBig`, with the approximant below the fixpoint**: `callBig_induct`
whose step may also use `X ⊑ callBig F`. The bound is admissible (`csup_le`) and kept by the step,
the frame loop being monotone in the meaning of calls (`bigStep_mono`, `iter_mono_step`). -/
theorem callBig_induct_le (F : FrameSem m C Fr R) (P : (C → m R) → Prop) (hadm : admissible P)
    (h : ∀ X, X ⊑ callBig F → P X → P (fun c => F.init c >>= iter (bigStep F X))) :
    P (callBig F) := by
  refine (callBig_induct F (fun X => P X ∧ X ⊑ callBig F)
    (admissible_and _ _ hadm fun _ hc hall => csup_le hc hall)
    (fun X ⟨hP, hle⟩ => ⟨h X hle hP, ?_⟩)).1
  have e : callBig F = fun c => F.init c >>= iter (bigStep F (callBig F)) :=
    funext fun c => callBig_unfold F c
  rw [e]
  exact fun c => MonoBind.bind_mono_right fun fr =>
    iter_mono_step (fun s' => bigStep_mono F hle s') fr

/-! ## Machine = big step -/

variable [LawfulMonad m]

/-- `denM` is a fixpoint of the machine's loop body. -/
theorem denM_fix (F : FrameSem m C Fr R) (s : MState C Fr R) :
    (mstep F s >>= kont (denM F)) = denM F s := by
  match s with
  | .call c st => simp [callBig_unfold F c]
  | .exec fr st =>
    rw [mstep_exec, bind_map_left, denM_exec, iter_unfold, bigStep, bind_assoc, bind_assoc]
    congr 1; funext x
    rcases x with fr' | r | ⟨c, susp⟩
    · simp
    · simp
    · simp only [bigK_call, execK_call, kont_inl, denM_call, bind_assoc]
      congr 1; funext r
      simp [contBig]
  | .ret r [] => simp
  | .ret r (susp :: st) =>
    rw [mstep_ret_cons, bind_map_left, denM_ret, resumeBig_cons, contBig, bind_assoc]
    congr 1; funext x
    rcases x with fr' | r' <;> simp

/-- **machine ⊑ big step**, by the prefixed-point rule: `denM` is a fixpoint of the machine's
body. -/
theorem runM_le_denM (F : FrameSem m C Fr R) : runM F ⊑ denM F :=
  iter_le_of_prefixed fun s => PartialOrder.rel_of_eq (denM_fix F s)

variable [BindAdm m]

/-- Inner induction of **big step ⊑ machine**: for any candidate `X` for `callBig` below the
machine (with the machine as continuation), the frame loop `iter (bigStep F X)` followed by the
machine's continuation is below the machine. Fixpoint induction on the frame loop. -/
theorem iter_bigStep_le_runM (F : FrameSem m C Fr R) (X : C → m R)
    (hX : ∀ c st, (X c >>= resumeM F st) ⊑ runM F (.call c st)) :
    ∀ fr st, (iter (bigStep F X) fr >>= resumeM F st) ⊑ runM F (.exec fr st) := by
  refine iter_induct_kont (bigStep F X)
    (fun Y => ∀ fr st, (Y fr >>= resumeM F st) ⊑ runM F (.exec fr st)) ?_ ?_
  · exact admissible_pi _ fun fr => admissible_pi _ fun st => adm_at fr (BindAdm.adm _ _)
  · intro Y ih fr st
    show ((bigStep F X fr >>= kont Y) >>= resumeM F st) ⊑ _
    rw [runM_unfold, mstep_exec, bind_map_left, bigStep, bind_assoc, bind_assoc]
    apply MonoBind.bind_mono_right
    rintro (fr' | r | ⟨c, susp⟩)
    · simpa using ih fr' st
    · simpa [resumeM] using PartialOrder.rel_refl
    · simp only [bigK_call, execK_call, kont_inl, bind_assoc]
      refine PartialOrder.rel_trans (MonoBind.bind_mono_right fun r => ?_) (hX c (susp :: st))
      show _ ⊑ runM F (.ret r (susp :: st))
      rw [runM_unfold, mstep_ret_cons, bind_map_left]
      apply MonoBind.bind_mono_right
      rintro (fr'' | r')
      · simpa using ih fr'' st
      · simpa [resumeM] using PartialOrder.rel_refl

/-- Outer induction of **big step ⊑ machine**, on `callBig`: the big-step call followed by the
machine's continuation is below the machine started on the call. The key step is using the
machine itself as the continuation in the motive (docs: machine layer, "FVM.Core.Machine.Frame"). -/
theorem callBig_le_runM (F : FrameSem m C Fr R) :
    ∀ c st, (callBig F c >>= resumeM F st) ⊑ runM F (.call c st) := by
  refine callBig_induct F (fun X => ∀ c st, (X c >>= resumeM F st) ⊑ runM F (.call c st)) ?_ ?_
  · exact admissible_pi _ fun c => admissible_pi _ fun st => adm_at c (BindAdm.adm _ _)
  · intro X ih c st
    rw [runM_unfold, mstep_call, bind_map_left, bind_assoc]
    exact MonoBind.bind_mono_right fun fr => iter_bigStep_le_runM F X ih fr st

/-- The big-step meaning of a stack is below the machine's continuation. -/
theorem resumeBig_le_resumeM (F : FrameSem m C Fr R) : ∀ st r, resumeBig F st r ⊑ resumeM F st r
  | [], r => by
    rw [resumeBig_nil, resumeM, runM_unfold, mstep_ret_nil, pure_bind, kont_inr]
    exact PartialOrder.rel_refl
  | susp :: st, r => by
    rw [resumeBig_cons, contBig, bind_assoc]
    refine PartialOrder.rel_trans
      (MonoBind.bind_mono_right fun x => MonoBind.bind_mono_right fun r' =>
        resumeBig_le_resumeM F st r') ?_
    rw [resumeM, runM_unfold, mstep_ret_cons, bind_map_left]
    apply MonoBind.bind_mono_right
    rintro (fr' | r')
    · simpa using iter_bigStep_le_runM F _ (callBig_le_runM F) fr' st
    · simpa [resumeM] using PartialOrder.rel_refl

/-- **big step ⊑ machine.** -/
theorem denM_le_runM (F : FrameSem m C Fr R) (s : MState C Fr R) : denM F s ⊑ runM F s := by
  match s with
  | .call c st =>
    exact PartialOrder.rel_trans (MonoBind.bind_mono_right (resumeBig_le_resumeM F st))
      (callBig_le_runM F c st)
  | .exec fr st =>
    exact PartialOrder.rel_trans (MonoBind.bind_mono_right (resumeBig_le_resumeM F st))
      (iter_bigStep_le_runM F _ (callBig_le_runM F) fr st)
  | .ret r st => exact resumeBig_le_resumeM F st r

/-- **The machine equals the big step, for every frame semantics**
(docs: machine layer, "FVM.Core.Machine.Frame"): from any configuration, the explicit-stack machine
computes exactly the big-step meaning, including errors and divergence. Both are least fixpoints;
`⊑` holds each way by fixpoint induction. -/
theorem runM_eq_denM (F : FrameSem m C Fr R) : runM F = denM F := by
  funext s
  exact PartialOrder.rel_antisymm (runM_le_denM F s) (denM_le_runM F s)

/-- The machine's continuation for a stack is the big-step meaning of that stack. -/
theorem resumeM_eq_resumeBig (F : FrameSem m C Fr R) (st : List Fr) :
    resumeM F st = resumeBig F st := by
  funext r; rw [resumeM, runM_eq_denM, denM_ret]

/-- **The machine runs a call by the big step, at any stack**: from `.call c st` the machine runs
the callee to its big-step result, then pops into the stack. One equation covers termination,
errors and divergence. After CompCert's `eval_funcall_steps`
(docs: credits, "The machine layer"). -/
theorem runM_call (F : FrameSem m C Fr R) (c : C) (st : List Fr) :
    runM F (.call c st) = (callBig F c >>= resumeM F st) := by
  rw [resumeM_eq_resumeBig, runM_eq_denM, denM_call]

/-- **A whole-program run from an empty stack is the big-step call**
(docs: machine layer, "FVM.Core.Machine.Frame"): results proved on the reference transfer to the
machine by rewriting. -/
theorem runM_call_nil (F : FrameSem m C Fr R) (c : C) : runM F (.call c []) = callBig F c := by
  rw [runM_call, resumeM_eq_resumeBig]; exact bind_pure _

/-- **A call above a suspended frame** (docs: machine layer, "FVM.Core.Machine.Frame"): the machine
runs the callee to its big-step result, pops, and resumes the suspended frame from
`.ret r (susp :: st)`. -/
theorem runM_call_cons (F : FrameSem m C Fr R) (c : C) (susp : Fr) (st : List Fr) :
    runM F (.call c (susp :: st)) = (callBig F c >>= fun r => runM F (.ret r (susp :: st))) :=
  runM_call F c (susp :: st)

/-- The machine at a running frame is that frame's big-step activation, then the stack. -/
theorem runM_exec (F : FrameSem m C Fr R) (fr : Fr) (st : List Fr) :
    runM F (.exec fr st) = (iter (bigStep F (callBig F)) fr >>= resumeM F st) := by
  rw [resumeM_eq_resumeBig, runM_eq_denM, denM_exec]

/-- The machine at a frame on an empty stack is that frame's big-step activation. -/
theorem runM_exec_nil (F : FrameSem m C Fr R) (fr : Fr) :
    runM F (.exec fr []) = iter (bigStep F (callBig F)) fr := by
  rw [runM_exec, resumeM_eq_resumeBig]; exact bind_pure _

omit [BindAdm m] in
/-- A result on the empty stack is the run's result. -/
@[simp] theorem runM_ret_nil (F : FrameSem m C Fr R) (r : R) : runM F (.ret r []) = pure r := by
  rw [runM_unfold, mstep_ret_nil, pure_bind, kont_inr]

end Run

end FVM
