import FVM.Libraries.Concurrency.PoolLogic.SyncRule.Spec
import FVM.Libraries.Concurrency.PoolLogic.PhaseRule
import FVM.Libraries.Concurrency.PoolLogic.Kit

/-!
# A barrier specification in the combined logic

A program that synchronises at barriers only is specified in the phase rule (`BarSpec`), whose
views are a thread's join permissions and barrier slots. The combined logic of barriers and
rendezvous (`SyncSpec`) reads one view more, the thread's rendezvous slots, and its count of
creations. `BarSpec.toSyncSpec` makes a barrier specification a combined one, so that a front end
written for barriers alone reaches the combined logic's theorems, and the combined logic is the
only one a library proves its rules in.

**The thread holds no rendezvous slot.** The lifted running and blocked assertions
(`BarSpec.liftInv`, `BarSpec.liftWt`) are the barrier specification's at the view's permissions and
barrier slots, beside the pure fact that the thread's rendezvous view is empty. They cannot ignore
that view: at a barrier's arrival the combined logic asks the level rule across kinds (`BarCross`),
which reads the rendezvous slots and holds of the empty view alone. The count is not read. A spawn
passes the child no rendezvous slot, and the parent keeps none (`RdvView.empty_without`).

**The step's end** (`BarSpec.barNext_lift`): the phase rule's postcondition gives the combined
one's at the empty rendezvous view, for what the specification's barrier phases carry, which the
combined specification carries as it is (`carryIn`, `carryOut`, `carry_split`). The phase rule's
spawn holds for every fresh child id, the combined rule's names the child `i.child kids`, an
instance (`Tid.child_ne_self`). A thread with no rendezvous slot makes no rendezvous request it
could answer, and the phase rule's assertion there is `False`.
-/

namespace FVM.Concurrency

open Lean.Order Std.WP
open FVM FVM.Memory FVM.SemM MemModel LawfulMemModel MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R M X : Type}

variable {p : Prog σ μ ε E C R M}

namespace RdvView

variable {Blk Loc Cell Info : Type}

/-- The empty view without any slots is empty. -/
theorem empty_without (W : RdvView Blk Loc Cell Info) :
    (empty : RdvView Blk Loc Cell Info).without W = empty := by
  funext r t; simp [without, empty]

end RdvView

namespace BarSpec

/-- **The running assertion at the combined view**: no rendezvous slot, and the barrier
specification's at the view's permissions and barrier slots; the count is not read. -/
def liftInv (sp : BarSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) p X) :
    Tid → X → SyncV X Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E :=
  fun i x v c o s h a => v.2.2.1 = RdvView.empty ∧ sp.Inv i x v.1 v.2.1 c o s h a

/-- **The blocked assertion at the combined view**, as `liftInv`: no rendezvous slot, and the
barrier specification's. -/
def liftWt (sp : BarSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) p X) :
    Tid → X → SyncV X Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E :=
  fun i x v w o s h a => v.2.2.1 = RdvView.empty ∧ sp.Wt i x v.1 v.2.1 w o s h a

/-- **The step's end lifts**: at no rendezvous slot, the phase rule's postcondition of a step gives
the combined one's, at any count, for what the specification's phases carry and whatever meetings
may carry (`meetIn`; the phase rule makes no rendezvous request). -/
theorem barNext_lift (sp : BarSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) p X)
    {meetIn : RdvProtocol Blk Loc Cell Info → Nat → Tid → List Nat → BarView Blk Loc Cell Info →
      Prop}
    {i : Tid} {x : X} {P : Perms X} {V : BarView Blk Loc Cell Info} {kd : Nat}
    {nx : Next σ μ C R} {o : Orc} {s : σ} {h : List E} {a : Res Blk Loc Cell Info}
    (hb : barNextAssn sp.Inv sp.Post sp.Wt sp.carryIn p.L i x P V nx o s h a) :
    syncNextAssn sp.liftInv sp.Post sp.liftWt sp.carryIn meetIn p.L i x (P, V, RdvView.empty, kd) nx
      o s h a := by
  cases nx with
  | cont c => obtain ⟨-, h2⟩ := hb; exact ⟨trivial, rfl, h2⟩
  | done r => obtain ⟨h1, h2⟩ := hb; exact ⟨⟨h1, RdvView.empty_idle⟩, h2⟩
  | spawn c₀ s₀ k kd' =>
    cases kd' with
    | sync =>
      intro o' hP
      obtain ⟨x', Q, W, hQ, hW, hs⟩ := hb (i.child kd) o' (Tid.child_ne_self i kd) hP
      refine ⟨x', Q, W, RdvView.empty, hQ, hW, RdvView.empty_sub _, ?_⟩
      exact SepTactic.pure_sep.2
        ⟨RdvView.empty_without RdvView.empty, SepTactic.sep_pure.2 ⟨rfl, hs⟩⟩
    | unsync =>
      intro o' hP
      obtain ⟨x', Q, W, hQ, hW, h1, h2⟩ := hb (i.child kd) o' (Tid.child_ne_self i kd) hP
      exact ⟨x', Q, W, RdvView.empty, hQ, hW, RdvView.empty_sub _,
        ⟨RdvView.empty_without RdvView.empty, h1⟩, ⟨rfl, h2⟩⟩
  | block w =>
    cases w with
    | join t f => obtain ⟨h1, h2, h3⟩ := hb; exact ⟨⟨h1, RdvView.empty_idle⟩, h2, rfl, h3⟩
    | cond q c => obtain ⟨-, h2⟩ := hb; exact ⟨trivial, rfl, h2⟩
    | detach t c => obtain ⟨-, h2, h3⟩ := hb; exact ⟨trivial, h2, rfl, h3⟩
    | bar q =>
      cases q with
      | new n st f eo =>
        obtain ⟨-, h2⟩ := hb
        exact ⟨trivial, fun hb' => let ⟨π, e1, e2, e3⟩ := h2 _ hb'; ⟨π, e1, e2, rfl, e3⟩⟩
      | arrive b key c opt =>
        obtain ⟨-, hs⟩ := hb
        change barWaitAssn sp.Inv sp.Wt sp.carryIn i x P V (.bar (.arrive b key c opt)) o s h a at hs
        refine ⟨trivial, fun _ _ _ _ _ _ _ _ _ he => by simp [RdvView.empty] at he, ?_⟩
        cases har : opt.arrives with
        | true =>
          simp only [barWaitAssn, har] at hs
          simp only [barRequestAssn, har]
          cases hwt : opt.wait with
          | true =>
            simp only [hwt] at hs ⊢
            obtain ⟨hopt, sl, π, n, e1, e2, e3, e4, e5, e6, hp, hk, W, hW1, hW2, hW3, hs⟩ := hs
            exact ⟨hopt, sl, π, n, e1, e2, e3, e4, e5, e6, hp, hk, W, hW1, hW2, hW3,
              SepTactic.sep_pure.2 ⟨rfl, hs⟩⟩
          | false =>
            simp only [hwt] at hs ⊢
            obtain ⟨hopt, sl, π, n, e1, e2, e3, e4, e5, hk, W, hW1, hW2, hW3, hs⟩ := hs
            exact ⟨hopt, sl, π, n, e1, e2, e3, e4, e5, hk, W, hW1, hW2, hW3,
              SepTactic.sep_pure.2 ⟨rfl, hs⟩⟩
        | false =>
          simp only [barWaitAssn, har] at hs
          simp only [barRequestAssn, har]
          obtain ⟨hopt, cr, π, n, e1, e2, e3, hb, hs⟩ := hs
          exact ⟨hopt, cr, π, n, e1, e2, e3, hb, SepTactic.sep_pure.2 ⟨rfl, hs⟩⟩
      | phase b n c => exact hb.1.elim
      | drop b kd' c =>
        obtain ⟨-, sl, π, e1, e0, e2, e3⟩ := hb
        exact ⟨trivial, sl, π, e1, e0, e2, rfl, e3⟩
      | test b sel f =>
        obtain ⟨-, ⟨sl, π, n, e1, e2, e3, e4⟩ | ⟨c, π, e1, e2, e3, e4⟩ |
          ⟨c, π, n, e1, e2, e3, e4, e5, e6, e7⟩⟩ := hb
        · exact ⟨trivial, .inl ⟨sl, π, n, e1, e2, ⟨rfl, e3⟩, rfl, e4⟩⟩
        · exact ⟨trivial, .inr (.inl ⟨c, π, e1, e2, ⟨rfl, e3⟩, ⟨rfl, e4⟩⟩)⟩
        · exact ⟨trivial, .inr (.inr ⟨c, π, n, e1, e2, e3, e4, e5, ⟨rfl, e6⟩, ⟨rfl, e7⟩⟩)⟩
      | free b c =>
        obtain ⟨-, hπ, e1⟩ := hb
        exact ⟨trivial, hπ, rfl, e1⟩
      | rdv q => exact hb.1.elim

/-- **A barrier specification is a combined one** whose threads hold no rendezvous slot: its
running and blocked assertions lifted (`liftInv`, `liftWt`), the rest its own, what its barrier
phases carry included, its meetings carrying nothing (the defaults); each obligation carries the
pure fact of no rendezvous slot, and a meeting's leave (`gathered`) is vacuous. Provisional: the
parameter `hd` of `SyncSpec`, here at its default `none` (CONTRIBUTING, "Stability tiers"): the
join resumes without the joined thread's permission (`syncJoined none`), and `hands_end` asks
nothing. -/
def toSyncSpec (sp : BarSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) p X) :
    SyncSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) p X where
  S := sp.S
  Inv := sp.liftInv
  Post := sp.Post
  Wt := sp.liftWt
  QE i x v c := sp.QE i x v.1 v.2.1 c
  D := sp.D
  G := sp.G
  carryIn := sp.carryIn
  carryOut := sp.carryOut
  carry_split := sp.carry_split
  triple i x v c := by
    obtain ⟨P, V, U, kd⟩ := v
    refine LTriple.pre (P := fun o s h a => U = RdvView.empty ∧
      withS p.L sp.S (sp.Inv i x P V c) o s h a) ?_ fun o s h a hr =>
        (withS_pure (φ := U = RdvView.empty) (P := sp.Inv i x P V c)).1 hr
    refine LTriple.pure_pre fun hU => ?_
    subst hU
    exact (sp.triple i x P V c).post fun nx o s h a hr =>
      withS_mono (fun _ hb => sp.barNext_lift hb) hr
  guar i x v c o s h l r s' hwf hown hstep :=
    sp.guar i x v.1 v.2.1 c o s h l r s' hwf
      (own_mono (fun _ hr => withS_mono (fun _ h => h.2) hr) hown) hstep
  stableInv i j hij x v c o s h a m' hg hwf ha hI :=
    ⟨hI.1, sp.stableInv i j hij x v.1 v.2.1 c o s h a m' hg hwf ha hI.2⟩
  stablePost := sp.stablePost
  stableWt i j hij x v w o s h a m' hg hwf ha hW :=
    ⟨hW.1, sp.stableWt i j hij x v.1 v.2.1 w o s h a m' hg hwf ha hW.2⟩
  join i x v t f xt r o s h o' s' h' a hP hsep := by
    obtain ⟨hU, hs⟩ := SepTactic.pure_sep.1 hsep
    exact ⟨hU, sp.join i x v.1 v.2.1 t f xt r o s h o' s' h' a hP hs⟩
  wake i x v q c o s h a hq hW := ⟨hW.1, sp.wake i x v.1 v.2.1 q c o s h a hq hW.2⟩
  leave i x v b n c sl π o s h a hv Ws G hG hC hsep := by
    obtain ⟨hU, hs⟩ := SepTactic.pure_sep.1 hsep
    exact ⟨hU, sp.leave i x v.1 v.2.1 b n c sl π o s h a hv Ws G hG hC hs⟩
  gathered i x v r n val f π j g o s h a hv _ _ _ _ _ hsep := by
    obtain ⟨hU, -⟩ := SepTactic.pure_sep.1 hsep
    rw [hU] at hv
    simp [RdvView.empty] at hv

end BarSpec

end FVM.Concurrency
