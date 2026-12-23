import FVM.Core.Machine.Frame
import FVM.Core.Iteration.Laws

/-!
# The compression equation: the frame loop is a block-level loop

The machine needs a *first-order* step of a frame: `fstep` stops at every call (it suspends), so
the frame loop `iter (bigStep F call)` has a state at every frame's step. Verification wants the
*direct-style* block step instead: run the rest of a block with calls inline, and stop only at
block entries, the cut points where the proof places its assertions
(docs: program-logic layer, "Jumps as exceptions"). Path compression relates the two, and a
language's *compression equation* says that the two loops are the same
(docs: machine layer, "FVM.Core.Machine.Compress"):

* path compression, in general: `comp N step` runs `step` and keeps going while the successor
  satisfies `N` ("not a cut point"); `iter (comp N step) = iter step` for every `N` (`iter_comp`
  in `FVM/Core/Iteration/Laws.lean`; docs: iteration layer, "FVM.Core.Iteration.Laws");
* the compression equation: a language proves once that its big-step frame step, compressed past
  mid-block frames, *is* its block step, one case per kind of step (`comp_eq_of_step`: one
  big-step frame step followed by the block step of its mid-block successor is the block step;
  the successors' rank decreases by rule 3 of a frame semantics, "a block is entered only at its
  start, and a call resumes after itself"
  (docs: machine layer, "Three rules for a frame semantics"), with rank = what is left of the
  block);
* then the big step, and the machine, are the block-level loop (`iter_bigStep_eq_block`,
  `callBig_block`, `runM_call_block`, `runM_exec_block`), and fixpoint induction on `callBig` can be
  done directly at block granularity (`callBig_induct_block`).
-/

open Lean.Order

namespace FVM

/-! ## Path compression for `iter`: the compressing continuation

`comp N step` and `iter_comp` are the iteration layer's (`FVM/Core/Iteration/Laws.lean`); this
section names the continuation of one compressed step, so that every statement of this section ends
with the same function rather than with a `match` of its own. -/

section Comp
variable {m : Type → Type} [Monad m] {S R : Type}

/-- The compressing continuation: continue with `K` at a successor satisfying `N`, stop otherwise.
The statements of this file split on a step's result through it, never through a `match` of their
own. -/
def compK (N : S → Bool) (K : S → m (S ⊕ R)) : S ⊕ R → m (S ⊕ R)
  | .inl s' => if N s' then K s' else pure (.inl s')
  | .inr r => pure (.inr r)

@[simp] theorem compK_inl_true {N : S → Bool} (K : S → m (S ⊕ R)) {s : S} (h : N s = true) :
    compK N K (.inl s) = K s := by simp [compK, h]
@[simp] theorem compK_inl_false {N : S → Bool} (K : S → m (S ⊕ R)) {s : S} (h : N s = false) :
    compK N K (.inl s) = pure (.inl s) := by simp [compK, h]
@[simp] theorem compK_inr (N : S → Bool) (K : S → m (S ⊕ R)) (r : R) :
    compK N K (.inr r) = pure (.inr r) := rfl

variable [∀ α, CCPO (m α)] [MonoBind m]

theorem comp_unfold (N : S → Bool) (step : S → m (S ⊕ R)) (s : S) :
    comp N step s = (step s >>= compK N (comp N step)) := by
  rw [comp.eq_1]; rfl

end Comp

/-! ## Computing a compressed step -/

section Guarded
variable {m : Type → Type} [Monad m] {S R : Type}

/-- `x` **stops compression**: every successor it can produce is a cut point (or a result), so the
compressing continuation is never used. Terminators of a CFG language stop (they land on block
entries). -/
def Stops (N : S → Bool) (x : m (S ⊕ R)) : Prop := ∀ K, (x >>= compK N K) = x

/-- **Computing a compression, one step at a time.** If one step from `s`, compressed with any
continuation `K` that agrees with `B` on the `N`-states of smaller rank, is `B s`, then `B` is the
compression of `step`. For a CFG language, `B` is the direct-style block step, `N` "mid-block" and
the rank the length of what is left of the block: rule 3 of a frame semantics (a block is entered
only at its start, and a call resumes after itself;
docs: machine layer, "Three rules for a frame semantics") makes every continuation to a mid-block
frame lower the rank, and every other successor a cut point. The obligation is one case per
kind of step, with no induction (the induction on the block is done here, once). -/
theorem comp_eq_of_step [∀ α, CCPO (m α)] [MonoBind m] (N : S → Bool) (step : S → m (S ⊕ R))
    (B : S → m (S ⊕ R)) (rank : S → Nat)
    (h : ∀ s (K : S → m (S ⊕ R)), (∀ s', N s' = true → rank s' < rank s → K s' = B s') →
      (step s >>= compK N K) = B s) :
    comp N step = B := by
  funext s
  induction hr : rank s using Nat.strongRecOn generalizing s with
  | ind n ih =>
    rw [comp_unfold]
    exact h s _ fun s' _ hlt => ih (rank s') (hr ▸ hlt) s' rfl

/-- `x` **continues to `N`-states only below rank `n`**: compressing it depends on the
continuation only at `N`-states of rank `< n`. -/
def ContinuesBelow (N : S → Bool) (rank : S → Nat) (n : Nat) (x : m (S ⊕ R)) : Prop :=
  ∀ K K' : S → m (S ⊕ R), (∀ s', N s' = true → rank s' < n → K s' = K' s') →
    (x >>= compK N K) = (x >>= compK N K')

/-- **Rule 3 of a frame semantics, as a property of a step**
(docs: machine layer, "Three rules for a frame semantics"): from every state, the step continues to
`N`-states ("mid-block") of smaller rank only. For a CFG language with `N` "mid-block" and rank the
length of what is left of the block, this is "a block is entered only at its start, and a call
resumes after itself": jumps land on cut points, and each frame's step (or call and resume) moves
forward in the block. -/
def Decreasing (N : S → Bool) (rank : S → Nat) (step : S → m (S ⊕ R)) : Prop :=
  ∀ s, ContinuesBelow N rank (rank s) (step s)

/-- **Under rule 3 the compression is the unique solution of its unfolding equation**: a step
function `B` with `B s = step s >>= compK N B` is `comp N step`. For a CFG language, `B` is the
direct-style block step, and the equation is one unfolding per kind of step. -/
theorem comp_eq_of_decreasing [∀ α, CCPO (m α)] [MonoBind m] {N : S → Bool} {rank : S → Nat}
    {step : S → m (S ⊕ R)} (hdec : Decreasing N rank step) (B : S → m (S ⊕ R))
    (hB : ∀ s, B s = (step s >>= compK N B)) : comp N step = B :=
  comp_eq_of_step N step B rank fun s K hK => (hdec s K B hK).trans (hB s).symm

variable [LawfulMonad m]

theorem stops_pure_inr (N : S → Bool) (r : R) : Stops N (pure (.inr r) : m (S ⊕ R)) :=
  fun _ => by simp

theorem stops_pure_inl {N : S → Bool} {s : S} (h : N s = false) :
    Stops N (pure (.inl s) : m (S ⊕ R)) :=
  fun _ => by simp [h]

theorem stops_bind {α : Type} (N : S → Bool) (x : m α) {f : α → m (S ⊕ R)}
    (h : ∀ a, Stops N (f a)) : Stops N (x >>= f) :=
  fun K => by rw [bind_assoc]; congr 1; funext a; exact h a K

theorem stops_map {α : Type} (N : S → Bool) (x : m α) {g : α → S ⊕ R}
    (h : ∀ a, Stops N (pure (g a) : m (S ⊕ R))) : Stops N (g <$> x) := by
  rw [← bind_pure_comp]; exact stops_bind N x h

end Guarded

/-! ## The frame loop is the block loop -/

section Frame
variable {m : Type → Type} [Monad m] [∀ α, CCPO (m α)] [MonoBind m] [LawfulMonad m] [BindAdm m]
variable {C Fr R : Type}

/-- **The compression equation makes the frame loop the block loop**
(docs: machine layer, "FVM.Core.Machine.Compress"): if compressing the big-step frame step past the
frames that satisfy `Mid` is the block step, for every meaning of calls, then the frame loop is the
block loop. -/
theorem iter_bigStep_eq_block (F : FrameSem m C Fr R) (Mid : Fr → Bool)
    (block : (C → m R) → Fr → m (Fr ⊕ R)) (h : ∀ call, comp Mid (bigStep F call) = block call)
    (call : C → m R) : iter (bigStep F call) = iter (block call) := by
  rw [← iter_comp Mid (bigStep F call), h]

/-- **The big-step call is the block-level loop** (`callBig_block`): calls inline, one loop state
per block entry. -/
theorem callBig_block (F : FrameSem m C Fr R) (Mid : Fr → Bool)
    (block : (C → m R) → Fr → m (Fr ⊕ R)) (h : ∀ call, comp Mid (bigStep F call) = block call)
    (c : C) : callBig F c = (F.init c >>= iter (block (callBig F))) := by
  rw [callBig_unfold, iter_bigStep_eq_block F Mid block h]

/-- **The machine from an empty stack is the block-level loop**: the machine, the frame-level big
step and the block-level big step are one function. -/
theorem runM_call_block (F : FrameSem m C Fr R) (Mid : Fr → Bool)
    (block : (C → m R) → Fr → m (Fr ⊕ R)) (h : ∀ call, comp Mid (bigStep F call) = block call)
    (c : C) : runM F (.call c []) = (F.init c >>= iter (block (callBig F))) := by
  rw [runM_call_nil, callBig_block F Mid block h]

/-- The machine at any running frame, above any stack: the block loop of the frame's activation
(resumed mid-block if it is), then the stack. -/
theorem runM_exec_block (F : FrameSem m C Fr R) (Mid : Fr → Bool)
    (block : (C → m R) → Fr → m (Fr ⊕ R)) (h : ∀ call, comp Mid (bigStep F call) = block call)
    (fr : Fr) (st : List Fr) :
    runM F (.exec fr st) = (iter (block (callBig F)) fr >>= resumeM F st) := by
  rw [runM_exec, iter_bigStep_eq_block F Mid block h]

/-- **Fixpoint induction on the big step, at block granularity**: the proof pipeline
(docs: machine layer, "Path compression and the proof pipeline"): `callBig` induction, then the
block loop, then a Floyd rule with cut points at block entries. -/
theorem callBig_induct_block (F : FrameSem m C Fr R) (Mid : Fr → Bool)
    (block : (C → m R) → Fr → m (Fr ⊕ R)) (h : ∀ call, comp Mid (bigStep F call) = block call)
    (P : (C → m R) → Prop) (hadm : admissible P)
    (hstep : ∀ X, P X → P (fun c => F.init c >>= iter (block X))) : P (callBig F) := by
  refine callBig_induct F P hadm fun X hX => ?_
  have e : (fun c => F.init c >>= iter (bigStep F X)) = (fun c => F.init c >>= iter (block X)) := by
    funext c; rw [iter_bigStep_eq_block F Mid block h]
  rw [e]; exact hstep X hX

end Frame

end FVM
