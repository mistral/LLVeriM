import FVM.Core.Machine.InvariantLink

/-!
# Invariants of a frame semantics (docs: machine layer, "FVM.Core.Machine.Invariant")

A *frame invariant* of a frame semantics `F` is a family of assertions on calls, frames and
results, preserved by the three primitives, under one exception postcondition `E`. From it, the
big-step call `callBig F`, and the machine `runM F` from the empty stack, satisfy the invariant's
contract, under the same `E` (`FrameInv.callBig`, `FrameInv.runM_call_nil`). Above a non-empty
stack, the machine satisfies whatever the stack's frames do once the call returns
(`FrameInv.runM_call`); a suspended frame with assertions of its own (a language's start frame,
which is no frame of a call) is an activation with its own frame assertion (`FrameInv.iter_local`,
`FrameInv.contBig`). Choosing `E` to reject a class of
outcomes (those of an ill-formed program, say), the theorem reads "if no primitive raises the class
from an invariant state, no run does": the dynamic half of the soundness of a checker is an
instance.

The invariant has four parts (and a ghost, described after them):

* `pre c`: holds when the call `c` is set up (its arguments typed, the state well formed);
* `post c r`: holds when the activation of `c` ends with `r` (the result typed at `c`'s type);
* `frame c fr`: holds of the running frame `fr` of an activation of `c` (its local variables
  typed, its position valid); the call `c` is a ghost parameter, so that `fstep` ending the frame
  can promise `post c`;
* `susp c fr c'`: a *pure* fact about a frame `fr` of `c` suspended on a call `c'` (the type of
  the result it awaits is `c'`'s). It is pure because the callee runs between the suspension
  and the resumption, and may change everything the state-dependent part of `frame` says; what
  survives the call is `susp` and the callee's `post c' r`.

Each part is also indexed by a ghost `g : G`, fixed for an activation: it lets `post` relate the
state at the end of a call to the state at its start (say, a stack held in the state is as deep
as before), which a `C`-indexed `post` alone cannot say. A callee's ghost is a function of its
caller's (`callee`).

A frame invariant is the special case of a frame invariant with a linked callee ghost
(`FrameInvLink`, `FVM.Core.Machine.InvariantLink`) whose link is a function of the caller's ghost
(`FrameInv.toLink`), and its theorems are that module's through `toLink`, except `FrameInv.contBig`,
proved here from `FrameInv.iter_local`. The proof there is two nested partial-correctness
inductions: on `callBig` (`callBig_induct`, the contract as induction hypothesis) and on each frame
loop (`iter_partial`). Both are admissible by `PartialWP`, so the divergence part of `E` must
accept divergence from `pre` and `frame` states (`divPre`, `divFrame`); for partial correctness
over the monad `ReaderT ρ (ExceptT ε (StateT σ Option))` this side condition is trivial.
Conversely, a frame invariant with linked ghosts is a frame invariant whose ghost is a set of ghosts
(`FrameInvLink.toInv`, `FrameInvLink.callBig_viaInv`), so the two state the same contracts.
-/

open Lean.Order Std.WP

namespace FVM

section
variable {m : Type → Type} [Monad m] {Pred EPred : Type} [Assertion Pred] [Assertion EPred]
  [WPMonad m Pred EPred] {C Fr R : Type}

/-- **A frame invariant** of `F` under the exception postcondition `E` (module docstring): every
primitive, run from an invariant state, ends in an invariant state or raises an exception allowed
by `E`; and `E` accepts divergence from `pre` and `frame` states. Every assertion is indexed by a
*ghost* `g : G` fixed for the whole activation, which relates the state at its end to the state
at its start (say, the depth of a stack held in the state, which a call restores); a callee's
ghost is computed from its caller's (`callee`). Take `G := Unit` when no ghost is needed. -/
structure FrameInv [∀ α, CCPO (m α)] (divOK : Pred → EPred → Prop) (G : Type)
    (F : FrameSem m C Fr R) (E : EPred) where
  /-- Holds when a call is set up. -/
  pre : G → C → Pred
  /-- Holds when the activation of a call ends with a result. -/
  post : G → C → R → Pred
  /-- Holds of a running frame of an activation of the call. -/
  frame : G → C → Fr → Pred
  /-- A pure fact about a frame of the first call, suspended on the second. -/
  susp : G → C → Fr → C → Prop
  /-- The ghost of the callee of a suspended frame. -/
  callee : G → C → Fr → C → G
  /-- `init` sets up an invariant frame. -/
  init : ∀ g c, Triple (F.init c) (pre g c) (frame g c) E
  /-- `fstep` continues to an invariant frame, ends with `post`, or calls `c'` from a `pre` state
  (at the callee's ghost), suspending a frame with the pure fact `susp`. -/
  fstep : ∀ g c fr, Triple (F.fstep fr) (frame g c fr)
    (stepPost (frame g c) (post g c) (fun s c' => ⌜susp g c s c'⌝ ⊓ pre (callee g c s c') c')) E
  /-- `resume`, after a callee `c'` ended with `post`, continues to an invariant frame or ends the
  activation with `post`. -/
  resume : ∀ g c s c' r, susp g c s c' →
    Triple (F.resume s r) (post (callee g c s c') c' r) (resumePost (frame g c) (post g c)) E
  /-- `E` accepts divergence from call states (admissibility of the induction on `callBig`). -/
  divPre : ∀ g c, divOK (pre g c) E
  /-- `E` accepts divergence from frame states (admissibility of the induction on a frame loop). -/
  divFrame : ∀ g c fr, divOK (frame g c fr) E

end

section Main
variable {m : Type → Type} [Monad m] [∀ α, CCPO (m α)] [MonoBind m] {Pred EPred : Type}
  [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred] {divOK : Pred → EPred → Prop}
  [PartialWP m Pred EPred divOK] {G C Fr R : Type} {F : FrameSem m C Fr R} {E : EPred}

/-! ## `FrameInv` is the special case of a functional link

Its theorems are those of `FrameInvLink` through `FrameInv.toLink`, except `FrameInv.contBig`,
proved from `FrameInv.iter_local`. -/

omit [∀ α, CCPO (m α)] [MonoBind m] [PartialWP m Pred EPred divOK] in
/-- **A suspension with a pure fact and a functional callee ghost is a linked one**: a step whose
postcondition, at a call `c'` that suspends `s`, is `⌜susp s c'⌝ ⊓ pre (gc s c') c'` meets the
postcondition with the link `susp s c' ∧ g' = gc s c'`. -/
theorem triple_stepPost_link {x : m (Fr ⊕ (R ⊕ (C × Fr)))} {P : Pred} {J : Fr → Pred}
    {Q : R → Pred} {pre : G → C → Pred} {susp : Fr → C → Prop} {gc : Fr → C → G}
    (h : Triple x P (stepPost J Q (fun s c' => ⌜susp s c'⌝ ⊓ pre (gc s c') c')) E) :
    Triple x P (stepPost J Q (linkPre (fun s c' g' => susp s c' ∧ g' = gc s c') pre)) E :=
  Triple.intro <| Triple.entails_wp_of_post h fun
    | .inl _ => PartialOrder.rel_refl
    | .inr (.inl _) => PartialOrder.rel_refl
    | .inr (.inr (c', s)) => ofProp_meet_le_left fun hs =>
        le_linkPre (link := fun s c' g' => susp s c' ∧ g' = gc s c') (gc s c') ⟨hs, rfl⟩
          PartialOrder.rel_refl

/-- **A `FrameInv` is a `FrameInvLink`** whose link is the functional one: the suspended frame
satisfies `susp`, and the callee's ghost is `callee`'s value. -/
def FrameInv.toLink (I : FrameInv divOK G F E) : FrameInvLink divOK G F E where
  pre := I.pre
  post := I.post
  frame := I.frame
  link g c s c' g' := I.susp g c s c' ∧ g' = I.callee g c s c'
  init := I.init
  fstep g c fr := triple_stepPost_link (I.fstep g c fr)
  resume g c s c' _ r := fun ⟨hs, hg⟩ => hg ▸ I.resume g c s c' r hs
  divPre := I.divPre
  divFrame := I.divFrame

omit [MonoBind m] [PartialWP m Pred EPred divOK] in
@[simp] theorem FrameInv.toLink_pre (I : FrameInv divOK G F E) : I.toLink.pre = I.pre := rfl
omit [MonoBind m] [PartialWP m Pred EPred divOK] in
@[simp] theorem FrameInv.toLink_post (I : FrameInv divOK G F E) : I.toLink.post = I.post := rfl
omit [MonoBind m] [PartialWP m Pred EPred divOK] in
@[simp] theorem FrameInv.toLink_frame (I : FrameInv divOK G F E) : I.toLink.frame = I.frame := rfl
omit [MonoBind m] [PartialWP m Pred EPred divOK] in
theorem FrameInv.toLink_link (I : FrameInv divOK G F E) (g : G) (c : C) (s : Fr) (c' : C)
    (g' : G) : I.toLink.link g c s c' g' ↔ I.susp g c s c' ∧ g' = I.callee g c s c' := Iff.rfl

/-- **A frame loop with its own frame assertion** `J` and result assertion `Q`, whose callees
meet the invariant's contract: if every step from `J` continues in `J`, ends with `Q`, or calls
`c'` from `I.pre` at the ghost `gc s c'` suspending `s` with the pure fact `susp s c'`, and every
resumption of such an `s` after `I.post` continues in `J` or ends with `Q`, the loop ends with
`Q`. `I.frame g c` is one such `J` (`FrameInv.iter_bigStep`). `FrameInvLink.iter_local` with the
link `susp s c' ∧ g' = gc s c'`. -/
theorem FrameInv.iter_local (I : FrameInv divOK G F E) {X : C → m R}
    (hX : ∀ g c, Triple (X c) (I.pre g c) (I.post g c) E) (J : Fr → Pred) (Q : R → Pred)
    (susp : Fr → C → Prop) (gc : Fr → C → G) (hdiv : ∀ fr, divOK (J fr) E)
    (hstep : ∀ fr, Triple (F.fstep fr) (J fr)
      (stepPost J Q (fun s c' => ⌜susp s c'⌝ ⊓ I.pre (gc s c') c')) E)
    (hres : ∀ s c' r, susp s c' → Triple (F.resume s r) (I.post (gc s c') c' r)
      (resumePost J Q) E) :
    ∀ fr, Triple (iter (bigStep F X) fr) (J fr) Q E :=
  I.toLink.iter_local hX J Q (fun s c' g' => susp s c' ∧ g' = gc s c') hdiv
    (fun fr => triple_stepPost_link (hstep fr)) fun s c' _ r ⟨hs, hg⟩ => hg ▸ hres s c' r hs

/-- **The frame loop of an activation keeps the invariant**, for any meaning `X` of calls that
meets the invariant's contract. -/
theorem FrameInv.iter_bigStep (I : FrameInv divOK G F E) {X : C → m R}
    (hX : ∀ g c, Triple (X c) (I.pre g c) (I.post g c) E) (g : G) (c : C) :
    ∀ fr, Triple (iter (bigStep F X) fr) (I.frame g c fr) (I.post g c) E :=
  I.toLink.iter_bigStep hX g c

/-- **The big step keeps a frame invariant**: every call `c` started from `pre g c` ends with
`post g c`, and raises only what `E` allows. -/
theorem FrameInv.callBig (I : FrameInv divOK G F E) :
    ∀ g c, Triple (FVM.callBig F c) (I.pre g c) (I.post g c) E :=
  I.toLink.callBig

/-- **The machine keeps a frame invariant**, from the empty stack. -/
theorem FrameInv.runM_call_nil [LawfulMonad m] [BindAdm m] (I : FrameInv divOK G F E) (g : G)
    (c : C) : Triple (runM F (.call c [])) (I.pre g c) (I.post g c) E :=
  I.toLink.runM_call_nil g c

/-- **The machine above a stack** `st` of suspended frames: a call `c` started from `pre g c`
ends with `Q` if the stack's big-step meaning (`resumeBig`), run on any result `r` of `c` from
`post g c r`, does. -/
theorem FrameInv.runM_call [LawfulMonad m] [BindAdm m] (I : FrameInv divOK G F E) (g : G) (c : C)
    (st : List Fr) {Q : R → Pred} (hst : ∀ r, Triple (resumeBig F st r) (I.post g c r) Q E) :
    Triple (runM F (.call c st)) (I.pre g c) Q E :=
  I.toLink.runM_call g c st hst

/-- **A suspended frame with its own frame assertion** (`FrameInv.iter_local`): resuming it with
`r` from `P` ends with `Q`, if the resumption continues in `J` or ends with `Q`. -/
theorem FrameInv.contBig (I : FrameInv divOK G F E) (J : Fr → Pred) (Q : R → Pred)
    (susp : Fr → C → Prop) (gc : Fr → C → G) (hdiv : ∀ fr, divOK (J fr) E)
    (hstep : ∀ fr, Triple (F.fstep fr) (J fr)
      (stepPost J Q (fun s c' => ⌜susp s c'⌝ ⊓ I.pre (gc s c') c')) E)
    (hres : ∀ s c' r, susp s c' → Triple (F.resume s r) (I.post (gc s c') c' r)
      (resumePost J Q) E)
    {fr : Fr} {r : R} {P : Pred} (h : Triple (F.resume fr r) P (resumePost J Q) E) :
    Triple (contBig F fr r) P Q E := by
  refine Triple.bind _ _ _ h fun
    | .inl fr' => I.iter_local (I.callBig) J Q susp gc hdiv hstep hres fr'
    | .inr r' => Triple.pure _ PartialOrder.rel_refl

/-! ## Every `FrameInvLink` is a `FrameInv` over ghost sets

The converse of `toLink`, so the two state the same contracts. -/

/-- **A `FrameInvLink` as a `FrameInv` whose ghost is a set of ghosts**: each assertion holds at
some member of the set (`setSup`), `susp` is trivial, and the callee's set is computed from the
caller's: the ghosts linked to one of its members. The callee's ghost is no longer the snapshot
itself but the set of every snapshot the link allows. The side conditions are `divOK` of the
suprema, trivial when `E` accepts divergence from every state (partial correctness). -/
noncomputable def FrameInvLink.toInv (I : FrameInvLink divOK G F E)
    (hpre : ∀ S c, divOK (setSup S fun g => I.pre g c) E)
    (hfr : ∀ S c fr, divOK (setSup S fun g => I.frame g c fr) E) :
    FrameInv divOK (G → Prop) F E where
  pre S c := setSup S fun g => I.pre g c
  post S c r := setSup S fun g => I.post g c r
  frame S c fr := setSup S fun g => I.frame g c fr
  susp _ _ _ _ := True
  callee S c fr c' := fun h => ∃ g, S g ∧ I.link g c fr c' h
  init _ c := triple_setSup fun g hS =>
    Triple.intro <| Triple.entails_wp_of_post (I.init g c) fun fr =>
      le_setSup (P := fun g => I.frame g c fr) hS
  fstep S c fr := triple_setSup fun g hS =>
    Triple.intro <| Triple.entails_wp_of_post (I.fstep g c fr) fun
      | .inl fr => le_setSup (P := fun g => I.frame g c fr) hS
      | .inr (.inl r) => le_setSup (P := fun g => I.post g c r) hS
      | .inr (.inr (c', s)) => iSup_le _ _ fun _ => ofProp_meet_le_left fun hl =>
          le_meet _ _ _ (le_ofProp _ _ trivial)
            (le_setSup (S := fun h => ∃ g, S g ∧ I.link g c s c' h)
              (P := fun h => I.pre h c') ⟨g, hS, hl⟩)
  resume _ c s c' r _ := triple_setSup fun h ⟨g, hS, hl⟩ =>
    Triple.intro <| Triple.entails_wp_of_post (I.resume g c s c' h r hl) fun
      | .inl fr => le_setSup (P := fun g => I.frame g c fr) hS
      | .inr r => le_setSup (P := fun g => I.post g c r) hS
  divPre := hpre
  divFrame := hfr

/-- **`FrameInvLink.callBig` through a plain `FrameInv`**, at the singleton ghost set `{g}`: a
`FrameInvLink`'s contract is a `FrameInv`'s. The link is a convenience (the ghost can be the
snapshot), not extra expressive power. -/
theorem FrameInvLink.callBig_viaInv (I : FrameInvLink divOK G F E)
    (hpre : ∀ S c, divOK (setSup S fun g => I.pre g c) E)
    (hfr : ∀ S c fr, divOK (setSup S fun g => I.frame g c fr) E) (g : G) (c : C) :
    Triple (FVM.callBig F c) (I.pre g c) (I.post g c) E :=
  Triple.intro <| Triple.entails_wp_of_pre_post ((I.toInv hpre hfr).callBig (· = g) c)
    (by unfold FrameInvLink.toInv; exact le_setSup (S := (· = g)) (P := fun g => I.pre g c) rfl)
    (fun r => by
      unfold FrameInvLink.toInv setSup
      refine iSup_le _ _ fun g' => ofProp_meet_le_left fun (h : g' = g) => ?_
      subst h; exact PartialOrder.rel_refl)

end Main

end FVM
