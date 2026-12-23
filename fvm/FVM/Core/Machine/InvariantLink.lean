import FVM.Core.Machine.Frame
import FVM.Core.Logic.Floyd

/-!
# Frame invariants with a linked callee ghost (docs: machine layer, "FVM.Core.Machine.InvariantLink")

A frame invariant (`FrameInv`, `FVM.Core.Machine.Invariant`, which describes the parts of an
invariant) fixes a callee's ghost as a *function* of its caller's ghost, call and suspended frame
(`FrameInv.callee`), so the ghost cannot *be* the state at the callee's start, which is no function
of those. A two-state contract "a whole call keeps `X` of the state it
started in" is stated most directly with that snapshot as the ghost (docs: machine layer, "Linked
ghosts").

`FrameInvLink` replaces `callee` by a *relation* `link g c fr c' g'` between the caller's ghost
`g` and the callee's `g'`. At a suspension the step promises `linkPre`: *some* `g'` is linked, and
the callee's `pre g' c'` holds at it (an `⨆` over ghosts in the assertion lattice); `resume` gets
the callee's `post g' c' r` at that same `g'`, and the link as a pure hypothesis. Since `g'` is a
value, the link can carry pure facts about the suspension state the snapshot recorded (for a
stack of frames in the state: the snapshot is the caller's ghost with one frame on top), which the
caller needs back after the callee's `post` relates the resumption state to `g'`.

**The link is a convenience, not more expressive power.** `FrameInv` is the special case
`link g c fr c' g' := susp g c fr c' ∧ g' = callee g c fr c'` (`FrameInv.toLink`, in
`FVM.Core.Machine.Invariant`), so the theorems are proved here once and `FrameInv`'s are their
corollaries. Conversely, every `FrameInvLink` is a `FrameInv` whose ghost is a *set* of ghosts, the
callee's set being the ghosts linked to a member of the caller's (`FrameInvLink.toInv`,
`FrameInvLink.callBig_viaInv`, under `divOK` of the sets' assertions). The link spares that set:
the ghost is the snapshot itself.

The proof is two nested partial-correctness inductions, on `callBig` (`callBig_induct`, the
contract as induction hypothesis) and on each frame loop (`iter_partial`): `callBig_induct` takes
any admissible predicate, and the contract `∀ g c, Triple (X c) (pre g c) (post g c) E` is one for
every ghost. Beyond the program logic's rules, it eliminates `⨆` in a precondition
(`triple_iSup`) and a pure guard (`triple_ofProp_meet`). The postconditions of the obligations,
`stepPost` and `resumePost`, are defined here.
-/

open Lean.Order Std.WP

namespace FVM

section Posts
variable {Pred C Fr R : Type}

/-- The postcondition of a frame's step in an activation, given the assertion `frame` on its next
frame, `post` on its result, and `call s c'` on a call `c'` that suspends it as `s`. -/
def stepPost (frame : Fr → Pred) (post : R → Pred) (call : Fr → C → Pred) :
    Fr ⊕ (R ⊕ (C × Fr)) → Pred
  | .inl fr => frame fr
  | .inr (.inl r) => post r
  | .inr (.inr (c', s)) => call s c'

@[simp] theorem stepPost_inl (frame : Fr → Pred) (post : R → Pred) (call : Fr → C → Pred)
    (fr : Fr) : stepPost frame post call (.inl fr) = frame fr := rfl
@[simp] theorem stepPost_ret (frame : Fr → Pred) (post : R → Pred) (call : Fr → C → Pred)
    (r : R) : stepPost frame post call (.inr (.inl r)) = post r := rfl
@[simp] theorem stepPost_call (frame : Fr → Pred) (post : R → Pred) (call : Fr → C → Pred)
    (c' : C) (s : Fr) : stepPost frame post call (.inr (.inr (c', s))) = call s c' := rfl

/-- The postcondition of `resume` in an activation: `frame` on a continued frame, `post` on a
result that ends it. -/
def resumePost (frame : Fr → Pred) (post : R → Pred) : Fr ⊕ R → Pred
  | .inl fr => frame fr
  | .inr r => post r

@[simp] theorem resumePost_inl (frame : Fr → Pred) (post : R → Pred) (fr : Fr) :
    resumePost frame post (.inl fr) = frame fr := rfl
@[simp] theorem resumePost_inr (frame : Fr → Pred) (post : R → Pred) (r : R) :
    resumePost frame post (.inr r) = post r := rfl

end Posts

section Defs
variable {Pred : Type} [Assertion Pred] {G C Fr : Type}

/-- The assertion at a suspension of a frame `s` on a call `c'`: some callee ghost `g'` is linked
to it (`link s c' g'`), and the callee's precondition holds at `g'`. -/
noncomputable def linkPre (link : Fr → C → G → Prop) (pre : G → C → Pred) (s : Fr) (c' : C) :
    Pred :=
  ⨆ g', ⌜link s c' g'⌝ ⊓ pre g' c'

/-- Introducing `linkPre`: exhibit the callee's ghost and its link. -/
theorem le_linkPre {link : Fr → C → G → Prop} {pre : G → C → Pred} {s : Fr} {c' : C} {P : Pred}
    (g' : G) (hl : link s c' g') (hP : P ⊑ pre g' c') : P ⊑ linkPre link pre s c' :=
  le_iSup_of_le g' (le_meet _ _ _ (le_ofProp _ _ hl) hP)

/-- The assertion "`P g` at some member `g` of the ghost set `S`" (an `⨆` over ghosts, as
`linkPre`). `FrameInvLink.toInv` builds a `FrameInv` over ghost sets with it. -/
noncomputable def setSup (S : G → Prop) (P : G → Pred) : Pred := ⨆ g, ⌜S g⌝ ⊓ P g

/-- `linkPre` is `setSup` over the ghosts linked to the suspension. -/
theorem linkPre_eq_setSup (link : Fr → C → G → Prop) (pre : G → C → Pred) (s : Fr) (c' : C) :
    linkPre link pre s c' = setSup (link s c') (pre · c') := rfl

/-- Introducing `setSup`: a member of the set. -/
theorem le_setSup {S : G → Prop} {P : G → Pred} {g : G} (hS : S g) : P g ⊑ setSup S P :=
  le_iSup_of_le g (le_meet _ _ _ (le_ofProp _ _ hS) PartialOrder.rel_refl)

end Defs

section
variable {m : Type → Type} [Monad m] {Pred EPred : Type} [Assertion Pred] [Assertion EPred]
  [WPMonad m Pred EPred]

/-- A triple from an `⨆` of preconditions: one triple per index. -/
theorem triple_iSup {ι α : Type} {x : m α} {P : ι → Pred} {Q : α → Pred} {E : EPred}
    (h : ∀ i, Triple x (P i) Q E) : Triple x (⨆ i, P i) Q E :=
  ⟨iSup_le _ _ fun i => (h i).le_wp⟩

/-- A triple under a pure guard: it suffices to prove it assuming the guard. -/
theorem triple_ofProp_meet {α : Type} {p : Prop} {x : m α} {P : Pred} {Q : α → Pred}
    {E : EPred} (h : p → Triple x P Q E) : Triple x (⌜p⌝ ⊓ P) Q E :=
  ⟨ofProp_meet_le_left fun hp => (h hp).le_wp⟩

/-- Eliminating `linkPre` in a precondition: one triple per linked callee ghost. -/
theorem triple_linkPre {G C Fr α : Type} {link : Fr → C → G → Prop} {pre : G → C → Pred}
    {s : Fr} {c' : C} {x : m α} {Q : α → Pred} {E : EPred}
    (h : ∀ g', link s c' g' → Triple x (pre g' c') Q E) :
    Triple x (linkPre link pre s c') Q E :=
  triple_iSup fun g' => ⟨ofProp_meet_le_left fun hl => (h g' hl).le_wp⟩

/-- Eliminating `setSup` in a precondition: one triple per member of the set. -/
theorem triple_setSup {G α : Type} {S : G → Prop} {P : G → Pred} {x : m α} {Q : α → Pred}
    {E : EPred} (h : ∀ g, S g → Triple x (P g) Q E) : Triple x (setSup S P) Q E :=
  triple_iSup fun g => triple_ofProp_meet (h g)

variable {C Fr R : Type}

/-- **A frame invariant with a linked callee ghost** of `F` under the exception postcondition `E`
(module docstring). As `FrameInv`, but a callee's ghost is any `g'` related to the caller's by
`link`, chosen by the step that suspends the caller (`linkPre`), rather than a function of the
caller's ghost. `link` also carries `FrameInv.susp`'s pure facts about the suspended frame. -/
structure FrameInvLink [∀ α, CCPO (m α)] (divOK : Pred → EPred → Prop) (G : Type)
    (F : FrameSem m C Fr R) (E : EPred) where
  /-- Holds when a call is set up. -/
  pre : G → C → Pred
  /-- Holds when the activation of a call ends with a result. -/
  post : G → C → R → Pred
  /-- Holds of a running frame of an activation of the call. -/
  frame : G → C → Fr → Pred
  /-- Relates the ghost of a caller (its call, its suspended frame) to the ghost of its callee
  (its call): a pure fact, which survives the callee's run. -/
  link : G → C → Fr → C → G → Prop
  /-- `init` sets up an invariant frame. -/
  init : ∀ g c, Triple (F.init c) (pre g c) (frame g c) E
  /-- `fstep` continues to an invariant frame, ends with `post`, or calls `c'` from a `pre` state
  at a callee ghost linked to the suspended frame. -/
  fstep : ∀ g c fr, Triple (F.fstep fr) (frame g c fr)
    (stepPost (frame g c) (post g c) (fun s c' => linkPre (link g c) pre s c')) E
  /-- `resume`, after a callee `c'` at a linked ghost `g'` ended with `post`, continues to an
  invariant frame or ends the activation with `post`. -/
  resume : ∀ g c s c' g' r, link g c s c' g' →
    Triple (F.resume s r) (post g' c' r) (resumePost (frame g c) (post g c)) E
  /-- `E` accepts divergence from call states (admissibility of the induction on `callBig`). -/
  divPre : ∀ g c, divOK (pre g c) E
  /-- `E` accepts divergence from frame states (admissibility of the induction on a frame loop). -/
  divFrame : ∀ g c fr, divOK (frame g c fr) E

end

section Main
variable {m : Type → Type} [Monad m] [∀ α, CCPO (m α)] [MonoBind m] {Pred EPred : Type}
  [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred] {divOK : Pred → EPred → Prop}
  [PartialWP m Pred EPred divOK] {G C Fr R : Type} {F : FrameSem m C Fr R} {E : EPred}

/-- **A frame loop with its own frame assertion** `J`, result assertion `Q` and link `link`,
whose callees meet the invariant's contract at every ghost (`FrameInv.iter_local` with linked
ghosts). `I.frame g c` is one such `J` (`FrameInvLink.iter_bigStep`). -/
theorem FrameInvLink.iter_local (I : FrameInvLink divOK G F E) {X : C → m R}
    (hX : ∀ g c, Triple (X c) (I.pre g c) (I.post g c) E) (J : Fr → Pred) (Q : R → Pred)
    (link : Fr → C → G → Prop) (hdiv : ∀ fr, divOK (J fr) E)
    (hstep : ∀ fr, Triple (F.fstep fr) (J fr) (stepPost J Q (linkPre link I.pre)) E)
    (hres : ∀ s c' g' r, link s c' g' → Triple (F.resume s r) (I.post g' c' r)
      (resumePost J Q) E) :
    ∀ fr, Triple (iter (bigStep F X) fr) (J fr) Q E := by
  refine iter_partial J hdiv fun fr => ?_
  refine Triple.bind _ _ _ (hstep fr) fun
    | .inl fr' => Triple.pure _ PartialOrder.rel_refl
    | .inr (.inl r) => Triple.pure _ PartialOrder.rel_refl
    | .inr (.inr (c', s)) => triple_linkPre fun g' hl => ?_
  exact Triple.bind _ _ _ (hX g' c') fun r => hres s c' g' r hl

/-- **The frame loop of an activation keeps the invariant**, for any meaning `X` of calls that
meets the invariant's contract. -/
theorem FrameInvLink.iter_bigStep (I : FrameInvLink divOK G F E) {X : C → m R}
    (hX : ∀ g c, Triple (X c) (I.pre g c) (I.post g c) E) (g : G) (c : C) :
    ∀ fr, Triple (iter (bigStep F X) fr) (I.frame g c fr) (I.post g c) E :=
  I.iter_local hX (I.frame g c) (I.post g c) (I.link g c) (I.divFrame g c) (I.fstep g c)
    (I.resume g c)

/-- **The big step keeps a frame invariant with linked ghosts**: every call `c` started from
`pre g c` ends with `post g c`, and raises only what `E` allows. -/
theorem FrameInvLink.callBig (I : FrameInvLink divOK G F E) :
    ∀ g c, Triple (FVM.callBig F c) (I.pre g c) (I.post g c) E := by
  refine callBig_induct F (fun X => ∀ g c, Triple (X c) (I.pre g c) (I.post g c) E)
    (admissible_pi _ fun g => admissible_triple_fun (I.pre g) (I.post g) E (I.divPre g))
    fun _ hX g c => ?_
  exact Triple.bind _ _ _ (I.init g c) (I.iter_bigStep hX g c)

/-- **The machine keeps a frame invariant with linked ghosts**, from the empty stack. -/
theorem FrameInvLink.runM_call_nil [LawfulMonad m] [BindAdm m] (I : FrameInvLink divOK G F E)
    (g : G) (c : C) : Triple (runM F (.call c [])) (I.pre g c) (I.post g c) E := by
  rw [FVM.runM_call_nil]; exact I.callBig g c

/-- **The machine above a stack** `st` of suspended frames (`FrameInv.runM_call`). -/
theorem FrameInvLink.runM_call [LawfulMonad m] [BindAdm m] (I : FrameInvLink divOK G F E)
    (g : G) (c : C) (st : List Fr) {Q : R → Pred}
    (hst : ∀ r, Triple (resumeBig F st r) (I.post g c r) Q E) :
    Triple (runM F (.call c st)) (I.pre g c) Q E := by
  rw [FVM.runM_call, resumeM_eq_resumeBig]
  exact Triple.bind _ _ _ (I.callBig g c) hst

end Main

end FVM
