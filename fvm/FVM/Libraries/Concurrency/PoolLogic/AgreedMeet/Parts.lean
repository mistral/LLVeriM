import FVM.Libraries.Concurrency.PoolLogic.AgreedMeet
import FVM.Libraries.Concurrency.PoolLogic.SyncRule.Spec

/-!
# Agreed groups closed at a meeting: a specification by its parts

`AgMSyncSpec` is to the rule for groups meetings close (`AgMSpec`, `PoolLogic.AgreedMeet`) what
`SyncSpec` is to the combined logic: a specification written by its parts, from which the rule's
follows (`AgMSyncSpec.toAgMSpec`). Its assertions take the thread's view at the combined component
and its view of the groups (`SyncV X × AgMV Loc`); each step's triple is the rule's, what it uses
of a group lent beside its precondition and what its act asks given back, its postcondition after
the act `agmNextAssn`, which names a spawn's child by the thread's count of creations, as
`syncNextAssn` does, and says how a step ends (`SyncEndOk`); stability is asked of each of the
three assertions (`stableInv`, `stablePost`, `stableWt`), and the two leaves are fields (`leave`,
`gathered`) at full views. Provisional: no language uses this module yet, so a release may change
it without an alias. The front end derives the rest:
* stability at every status, both kinds' request assertions and what an arrival owes the groups
  (`AgMArrive`, a pure conjunct) included (`agmStatus_stable`, from `syncStatusAssn_stable_of`);
* how a step ends (`ends`), which `agmNextAssn` carries beside the assertion;
* the component's assertion after a step's end (`nxK` at `agMeetGhost`, `agmNextAssn_nxK`);
* both leaves at every view of the groups (`ob`).

A writer's view after its write (`AgMAct.view_stay`): when the step may write the group it uses,
the cells it says it wrote are recorded at that group and nothing else changes, so a specification
need not decide `AgMWrites` again to know it.
-/

namespace FVM.Concurrency

open Lean.Order Std.WP
open FVM FVM.Memory FVM.SemM MemModel LawfulMemModel MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R M X : Type}

/-! ## A writer's view after its write -/

open Classical in
/-- **A writer's view after its write**: when thread views `rv` may write group `γ`, a step using
`γ` that gives its cells back having written `ws` records `ws` at `γ`, every other group's view
unchanged. -/
theorem AgMAct.view_stay {ap : AgPlan Blk Loc Cell Info} {rv : RdvView Blk Loc Cell Info}
    {a : AgMV Loc} {γ : Tid × Nat} {π : RdvProtocol Blk Loc Cell Info}
    {A : AgMeet Blk Loc Cell Info} (hw : AgMWrites ap rv γ π A) (u' : Loc → Cell)
    (ws : Loc → Prop) :
    AgMAct.view ap rv a (some (.w γ)) (.stay u' ws) =
      fun δ => if δ = γ then { a γ with ws := ws } else a δ := by
  have hex : ∃ π A, AgMWrites ap rv γ π A := ⟨π, A, hw⟩
  simp only [AgMAct.view, hex, ite_true]

/-- **A taker's view after its take**: its share of `γ` marked taken, every other group's view
unchanged. -/
theorem AgMAct.view_take {ap : AgPlan Blk Loc Cell Info} {rv : RdvView Blk Loc Cell Info}
    {a : AgMV Loc} {γ : Tid × Nat} :
    AgMAct.view ap rv a (some (.take γ)) .take =
      fun δ => if δ = γ then { a γ with taken := true } else a δ := rfl

/-- **An opener's view after its opening**: group `γ` marked opened, every other group's view
unchanged. -/
theorem AgMAct.view_opn {ap : AgPlan Blk Loc Cell Info} {rv : RdvView Blk Loc Cell Info}
    {a : AgMV Loc} {use : Option AgMUse} {γ : Tid × Nat} {u₀ : Loc → Cell} :
    AgMAct.view ap rv a use (.opn γ u₀) =
      fun δ => if δ = γ then { a γ with op := true } else a δ := rfl

/-- **A step that uses no group and gives its cells back keeps its view of the groups.** -/
theorem AgMAct.view_none {ap : AgPlan Blk Loc Cell Info} {rv : RdvView Blk Loc Cell Info}
    {a : AgMV Loc} {u' : Loc → Cell} {ws : Loc → Prop} :
    AgMAct.view ap rv a none (.stay u' ws) = a := rfl

/-! ## Stability of the combined component's assertions, from the three -/

section Stable

variable {L : Lens σ μ} {G : Tid → μ → μ → Prop}
  {Inv : Tid → X → SyncV X Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E}
  {Post : Tid → X → R → SAssn Blk Loc Cell Info σ E}
  {Wt : Tid → X → SyncV X Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E}
  {carryIn : BarProtocol Blk Loc Cell Info → Nat → Nat → BarView Blk Loc Cell Info → Prop}
  {meetIn : RdvProtocol Blk Loc Cell Info → Nat → Tid → List Nat → BarView Blk Loc Cell Info → Prop}

/-- **Stability at every status at the combined component**, from that of each of the three
assertions under a guarantee `G` (`syncStatusAssn_stable`, for any assertions): a barrier or
rendezvous request's assertion is stable because the assertions it holds are, and the level rule
across kinds it carries at an arrival does not read the memory. -/
theorem syncStatusAssn_stable_of
    (hI : ∀ i j, i ≠ j → ∀ x v c o s h a m', G i (L.get s) m' → Wf m' → ViewPart a m' →
      Inv j x v c o s h a → Inv j x v c o (L.set m' s) h a)
    (hP : ∀ i j, i ≠ j → ∀ x r o s h a m', G i (L.get s) m' → Wf m' → ViewPart a m' →
      Post j x r o s h a → Post j x r o (L.set m' s) h a)
    (hW : ∀ i j, i ≠ j → ∀ x v w o s h a m', G i (L.get s) m' → Wf m' → ViewPart a m' →
      Wt j x v w o s h a → Wt j x v w o (L.set m' s) h a)
    {i j : Tid} (hij : i ≠ j) {x : X} {v : SyncV X Blk Loc Cell Info} {o : Orc} {s : σ}
    {hs : List E} {a : Res Blk Loc Cell Info} {m' : μ} (hg : G i (L.get s) m') (hwf : Wf m')
    (ha : ViewPart a m') :
    ∀ st : Status μ C R, syncStatusAssn Inv Post Wt carryIn meetIn j x v st o s hs a →
      syncStatusAssn Inv Post Wt carryIn meetIn j x v st o (L.set m' s) hs a
  | .run c, h => hI i j hij x v c o s hs a m' hg hwf ha h
  | .done r, h => hP i j hij x r o s hs a m' hg hwf ha h
  | .blocked (.join _ _), h => ⟨h.1, hW i j hij x v _ o s hs a m' hg hwf ha h.2⟩
  | .blocked (.cond _ _), h => hW i j hij x v _ o s hs a m' hg hwf ha h
  | .blocked (.detach _ _), h => ⟨h.1, hI i j hij x _ _ o s hs a m' hg hwf ha h.2⟩
  | .blocked (.bar (.new _ _ _ _)), h => fun hb =>
    let ⟨π, h1, h2, h3⟩ := h hb
    ⟨π, h1, h2, hI i j hij x _ _ o s hs a m' hg hwf ha h3⟩
  | .blocked (.bar (.arrive _ _ _ opt)), h => by
    obtain ⟨hc, h⟩ := h
    refine ⟨hc, ?_⟩
    cases har : opt.arrives with
    | true =>
      simp only [barRequestAssn, har] at h ⊢
      cases hwt : opt.wait with
      | true =>
        simp only [hwt] at h ⊢
        obtain ⟨h0, sl, π, n, h1, h2, h3, h4, h5, h6, hp, hk, W, hW1, hW2, hW3, h7⟩ := h
        exact ⟨h0, sl, π, n, h1, h2, h3, h4, h5, h6, hp, hk, W, hW1, hW2, hW3,
          sep_conv (fun _ _ h => h)
            (fun a' ha' h' => hW i j hij x _ _ o s hs a' m' hg hwf ha' h') a ha h7⟩
      | false =>
        simp only [hwt] at h ⊢
        obtain ⟨h0, sl, π, n, h1, h2, h3, h4, h5, hk, W, hW1, hW2, hW3, h7⟩ := h
        exact ⟨h0, sl, π, n, h1, h2, h3, h4, h5, hk, W, hW1, hW2, hW3,
          sep_conv (fun _ _ h => h)
            (fun a' ha' h' => hI i j hij x _ _ o s hs a' m' hg hwf ha' h') a ha h7⟩
    | false =>
      simp only [barRequestAssn, har] at h ⊢
      obtain ⟨h0, cr, π, n, h1, h2, h3, hb, h4⟩ := h
      exact ⟨h0, cr, π, n, h1, h2, h3, hb, sep_conv (fun _ _ h => h)
        (fun a' ha' h' => hI i j hij x _ _ o s hs a' m' hg hwf ha' h') a ha h4⟩
  | .blocked (.bar (.phase _ _ _)), h => hW i j hij x v _ o s hs a m' hg hwf ha h
  | .blocked (.bar (.drop _ _ _)), h => by
    obtain ⟨sl, π, h1, h0, h2, h3⟩ := h
    exact ⟨sl, π, h1, h0, h2, hI i j hij x _ _ o s hs a m' hg hwf ha h3⟩
  | .blocked (.bar (.test _ _ _)), h => by
    rcases h with ⟨sl, π, n, h1, h2, h3, h4⟩ | ⟨c, π, h1, h2, h3, h4⟩ |
      ⟨c, π, n, h1, h2, h3, h4, h5, h6, h7⟩
    · exact .inl ⟨sl, π, n, h1, h2, hI i j hij x _ _ o s hs a m' hg hwf ha h3,
        hW i j hij x _ _ o s hs a m' hg hwf ha h4⟩
    · exact .inr (.inl ⟨c, π, h1, h2, hI i j hij x _ _ o s hs a m' hg hwf ha h3,
        hI i j hij x _ _ o s hs a m' hg hwf ha h4⟩)
    · exact .inr (.inr ⟨c, π, n, h1, h2, h3, h4, h5, hI i j hij x _ _ o s hs a m' hg hwf ha h6,
        hI i j hij x _ _ o s hs a m' hg hwf ha h7⟩)
  | .blocked (.bar (.free _ _)), h => ⟨h.1, hI i j hij x _ _ o s hs a m' hg hwf ha h.2⟩
  | .blocked (.bar (.rdv (.new _ _ _))), h =>
    let ⟨π, h1, h2, h3⟩ := h
    ⟨π, h1, h2, hI i j hij x _ _ o s hs a m' hg hwf ha h3⟩
  | .blocked (.bar (.rdv (.meet _ _ _ _ _ _))), h => by
    obtain ⟨hc, W, hW1, hW2, hW3, π, q, n, h1, h2, h3, h4, h5, h6, h7, h8, h10⟩ := h
    exact ⟨hc, W, hW1, hW2, hW3, π, q, n, h1, h2, h3, h4, h5, h6, h7, h8,
      sep_conv (fun _ _ h => h)
        (fun a' ha' h' n' => hW i j hij x _ _ o s hs a' m' hg hwf ha' (h' n')) a ha h10⟩
  | .blocked (.bar (.rdv (.gathered _ _ _ _))), h => hW i j hij x _ _ o s hs a m' hg hwf ha h
  | .blocked (.bar (.rdv (.quit _ _ _))), h =>
    let ⟨π, q, h1, h2, h4⟩ := h
    ⟨π, q, h1, h2, hI i j hij x _ _ o s hs a m' hg hwf ha h4⟩

end Stable

/-! ## The assertion after a step -/

section Assn

variable (cy : BarCarry Blk Loc Cell Info) (rc : RdvCarry Blk Loc Cell Info)
  (ap : AgPlan Blk Loc Cell Info)
  (Inv : Tid → X → SyncV X Blk Loc Cell Info × AgMV Loc → C → SAssn Blk Loc Cell Info σ E)
  (Post : Tid → X → R → SAssn Blk Loc Cell Info σ E)
  (Wt : Tid → X → SyncV X Blk Loc Cell Info × AgMV Loc → Wait μ C R → SAssn Blk Loc Cell Info σ E)

/-- **Thread `i`'s assertion after a step's end** under the rule for groups meetings close, at
index `x` and view `v` (after the step's act on the groups). A spawn: as `syncNextAssn`, at the id
the thread's count names, `i.child kids`; the parent passes the child some of its permissions `Q`,
barrier slots `W` and rendezvous slots `U` and keeps its view of the groups; the child starts at
count `0`, seeing no group (`AgMTv.none`). A spawn that orders nothing passes them too, but the
child's assertion holds of the empty resource. Otherwise `SyncEndOk` and the component's assertion
at the status the step leads to (`stK` at `agMeetGhost`): an arrival at a meeting owes the groups
what `AgMArrive` says. -/
def agmNextAssn (L : Lens σ μ) (i : Tid) (x : X) (v : SyncV X Blk Loc Cell Info × AgMV Loc) :
    Next σ μ C R → SAssn Blk Loc Cell Info σ E
  | .spawn c₀ s₀ k .sync => fun o s h a =>
    ∀ o', v.1.1 (i.child v.1.2.2.2) = none →
      ∃ (x' : X) (Q : Perms X) (W : BarView Blk Loc Cell Info) (U : RdvView Blk Loc Cell Info),
        Q.Sub v.1.1 ∧ W.Sub v.1.2.1 ∧ U.Sub v.1.2.2.1 ∧
        (Inv i x (((v.1.1.without Q).add (i.child v.1.2.2.2) x', v.1.2.1.without W,
              v.1.2.2.1.without U, v.1.2.2.2 + 1), v.2) (k (i.child v.1.2.2.2)) o s h ∗
          Inv (i.child v.1.2.2.2) x' ((Q, W, U, 0), fun _ => AgMTv.none) c₀ o'
            (L.set (L.get s) s₀) []) a
  | .spawn c₀ s₀ k .unsync => fun o s h a =>
    ∀ o', v.1.1 (i.child v.1.2.2.2) = none →
      ∃ (x' : X) (Q : Perms X) (W : BarView Blk Loc Cell Info) (U : RdvView Blk Loc Cell Info),
        Q.Sub v.1.1 ∧ W.Sub v.1.2.1 ∧ U.Sub v.1.2.2.1 ∧
        Inv i x (((v.1.1.without Q).add (i.child v.1.2.2.2) x', v.1.2.1.without W,
            v.1.2.2.1.without U, v.1.2.2.2 + 1), v.2) (k (i.child v.1.2.2.2)) o s h a ∧
          Inv (i.child v.1.2.2.2) x' ((Q, W, U, 0), fun _ => AgMTv.none) c₀ o'
            (L.set (L.get s) s₀) [] Res.emp
  | nx => fun o s h a =>
    SyncEndOk v.1 nx ∧ stK (agMeetGhost X cy rc ap) Inv Post Wt i x v (nx.status i) o s h a

end Assn

/-! ## The specification -/

/-- **A specification of the rule for groups meetings close, by its parts**, over specification
indices `X`, for what barrier phases carry `cy`, what meetings carry `rc` and the groups the plan
`ap` names: the front end of the rule (`AgMSyncSpec.toAgMSpec`). As `AgMSpec`, with each step's
postcondition after its act `agmNextAssn` (a spawn's child named by the thread's count, the step's
end as `SyncEndOk` says), stability asked of each of the three assertions, and the two leaves as
fields at full views (`leave`, `gathered`, as `SyncSpec`'s, the thread's view of the groups
unchanged). -/
structure AgMSyncSpec (p : Prog σ μ ε E C R M) (X : Type)
    (cy : BarCarry Blk Loc Cell Info := BarCarry.none)
    (rc : RdvCarry Blk Loc Cell Info := RdvCarry.none)
    (ap : AgPlan Blk Loc Cell Info := AgPlan.none) where
  /-- the shared resource at a memory, owned by no thread -/
  S : μ → MProp Blk Loc Cell Info
  /-- a running thread's assertion, for its id, index and view, at a control -/
  Inv : Tid → X → SyncV X Blk Loc Cell Info × AgMV Loc → C → SAssn Blk Loc Cell Info σ E
  /-- a finished thread's assertion at its result; a join hands it to the joiner -/
  Post : Tid → X → R → SAssn Blk Loc Cell Info σ E
  /-- a blocked thread's assertion, for the reason it waits -/
  Wt : Tid → X → SyncV X Blk Loc Cell Info × AgMV Loc → Wait μ C R → SAssn Blk Loc Cell Info σ E
  /-- a thread's error assertion, for a step from its assertion -/
  QE : Tid → X → SyncV X Blk Loc Cell Info × AgMV Loc → C → SEAssn Blk Loc Cell Info ε σ E
  /-- a thread's divergence postcondition; adequacy never reads it -/
  D : Tid → DivPost E
  /-- a thread's guarantee: how one of its steps may change the shared memory -/
  G : Tid → μ → μ → Prop
  /-- the group a thread's step at a control uses, if any -/
  uses : Tid → X → SyncV X Blk Loc Cell Info × AgMV Loc → C → Option AgMUse :=
    fun _ _ _ _ => none
  /-- every step satisfies the local triple, with the shared resource around it and the cells of
  the group it uses lent beside it; it gives back what its act on the groups asks and ends as
  `agmNextAssn` says, at its view after the act -/
  triple : ∀ i x v c u, LTriple p.L (p.step i c)
    (fun o s h => S (p.L.get s) ∗
      (AgMV.lent ap v.1.2.2.1 v.2 i (uses i x v c) u ∗ Inv i x v c o s h))
    (fun nx o s h => S (p.L.get s) ∗ fun r => ∃ e : AgMAct Loc Cell,
      (AgMAct.back ap v.1.2.2.1 v.2 i (uses i x v c) u e ∗
        agmNextAssn cy rc ap Inv Post Wt p.L i x
          (v.1, AgMAct.view ap v.1.2.2.1 v.2 (uses i x v c) e) nx o s h) r)
    (QE i x v c) (D i)
  /-- every returning step from a state where the stepping thread owns its assertion, with the
  shared resource and what it borrows, keeps the guarantee -/
  guar : ∀ i x v c u o s h l r s', Wf (p.L.get s) →
    own (S (p.L.get s) ∗ (AgMV.lent ap v.1.2.2.1 v.2 i (uses i x v c) u ∗ Inv i x v c o s h))
      (p.L.get s) →
    (p.step i c).run o s = .ret l (.ok r, s') → G i (p.L.get s) (p.L.get s')
  /-- a running thread's assertion is stable under another thread's guarantee -/
  stableInv : ∀ i j, i ≠ j → ∀ x v c o s h a m', G i (p.L.get s) m' → Wf m' → ViewPart a m' →
    Inv j x v c o s h a → Inv j x v c o (p.L.set m' s) h a
  /-- a finished thread's assertion is stable under another thread's guarantee -/
  stablePost : ∀ i j, i ≠ j → ∀ x r o s h a m', G i (p.L.get s) m' → Wf m' → ViewPart a m' →
    Post j x r o s h a → Post j x r o (p.L.set m' s) h a
  /-- a blocked thread's assertion is stable under another thread's guarantee -/
  stableWt : ∀ i j, i ≠ j → ∀ x v w o s h a m', G i (p.L.get s) m' → Wf m' → ViewPart a m' →
    Wt j x v w o s h a → Wt j x v w o (p.L.set m' s) h a
  /-- a join under the right `v.1.1 t = some xt` hands the joined thread's postcondition; the
  joiner resumes without the right -/
  join : ∀ i x v t f xt r o s h o' s' h' a, v.1.1 t = some xt →
    (Wt i x v (.join t f) o s h ∗ Post t xt r o' s' h') a →
    Inv i x ((v.1.1.erase t, v.1.2.1, v.1.2.2.1, v.1.2.2.2), v.2) (f r) o s h a
  /-- a wake-up on a condition that holds turns the blocked assertion into the resumption's -/
  wake : ∀ i x v q c o s h a, q (p.L.get s) = true → Wt i x v (.cond q c) o s h a →
    Inv i x v c o s h a
  /-- **the leave of a phase**, as `SyncSpec.leave`, the thread's view of the groups unchanged -/
  leave : ∀ i x (v : SyncV X Blk Loc Cell Info × AgMV Loc) b n c sl
    (π : BarProtocol Blk Loc Cell Info) o s h a, v.1.2.1 b sl = some (π, n + 1) →
    ∀ Ws G, cy.carryOut π n sl Ws G → G.Carried b →
    (Wt i x v (.bar (.phase b n c)) o s h ∗ π.post n sl) a →
    Inv i x ((v.1.1, v.1.2.1.union G, v.1.2.2.1, v.1.2.2.2), v.2) c o s h a
  /-- **the leave of a meeting**, as `SyncSpec.gathered`, the thread's view of the groups
  unchanged -/
  gathered : ∀ i x (v : SyncV X Blk Loc Cell Info × AgMV Loc) r n val f
    (π : RdvProtocol Blk Loc Cell Info) j g o s h a, v.1.2.2.1 r i = some (π, j + 1) →
    (∃ vals, g = π.gatherOf j vals ∧ vals i = val) →
    ∀ Ws G, rc.meetOut π j i g Ws G → G.MCarried →
    (Wt i x v (.bar (.rdv (.gathered r n val f))) o s h ∗ π.post j i g) a →
    Inv i x ((v.1.1, v.1.2.1.union G, v.1.2.2.1, v.1.2.2.2), v.2) (f g) o s h a

variable {p : Prog σ μ ε E C R M} {cy : BarCarry Blk Loc Cell Info}
  {rc : RdvCarry Blk Loc Cell Info} {ap : AgPlan Blk Loc Cell Info}

namespace AgMSyncSpec

/-- **Stability at every status** at the rule's component, from that of each of the three
assertions: what an arrival owes the groups is pure; the rest is the combined component's
(`syncStatusAssn_stable_of`), at the thread's view of the groups. -/
theorem stable_st (sp : AgMSyncSpec p X cy rc ap) {i j : Tid} (hij : i ≠ j) {x : X}
    {v : SyncV X Blk Loc Cell Info × AgMV Loc} {o : Orc} {s : σ} {hs : List E}
    {a : Res Blk Loc Cell Info} {m' : μ} (hg : sp.G i (p.L.get s) m') (hwf : Wf m')
    (ha : ViewPart a m') (st : Status μ C R)
    (h : stK (agMeetGhost X cy rc ap) sp.Inv sp.Post sp.Wt j x v st o s hs a) :
    stK (agMeetGhost X cy rc ap) sp.Inv sp.Post sp.Wt j x v st o (p.L.set m' s) hs a := by
  have key := syncStatusAssn_stable_of (L := p.L) (G := sp.G) (Inv := agmFix sp.Inv v.2)
    (Post := sp.Post) (Wt := agmFix sp.Wt v.2) (carryIn := cy.carryIn) (meetIn := rc.meetIn)
    (fun i j hij x v' c o s h a m' hg hwf ha hI => sp.stableInv i j hij x (v', v.2) c o s h a m'
      hg hwf ha hI)
    (fun i j hij x r o s h a m' hg hwf ha hP => sp.stablePost i j hij x r o s h a m' hg hwf ha hP)
    (fun i j hij x v' w o s h a m' hg hwf ha hW => sp.stableWt i j hij x (v', v.2) w o s h a m'
      hg hwf ha hW)
    hij (x := x) (v := v.1) (o := o) (s := s) (hs := hs) hg hwf ha
  rcases st with c | r | (⟨t, f⟩ | ⟨q, c⟩ | rq | ⟨t, c⟩)
  · exact key (.run c) h
  · exact key (.done r) h
  · exact key (.blocked (.join t f)) h
  · exact key (.blocked (.cond q c)) h
  · exact ⟨h.1, key (.blocked (.bar rq)) h.2⟩
  · exact key (.blocked (.detach t c)) h

/-- **`agmNextAssn` is the component's assertion after a step's end** (`nxK` at `agMeetGhost`):
the fresh id of a spawn is the one the count names. -/
theorem agmNextAssn_nxK {L : Lens σ μ} {Inv : Tid → X → SyncV X Blk Loc Cell Info × AgMV Loc → C →
      SAssn Blk Loc Cell Info σ E}
    {Post : Tid → X → R → SAssn Blk Loc Cell Info σ E}
    {Wt : Tid → X → SyncV X Blk Loc Cell Info × AgMV Loc → Wait μ C R →
      SAssn Blk Loc Cell Info σ E}
    {i : Tid} {x : X} {v : SyncV X Blk Loc Cell Info × AgMV Loc} {nx : Next σ μ C R} {o : Orc}
    {s : σ} {h : List E} {a : Res Blk Loc Cell Info}
    (hn : agmNextAssn cy rc ap Inv Post Wt L i x v nx o s h a) :
    nxK (agMeetGhost X cy rc ap) L Inv Post Wt i x v nx o s h a := by
  cases nx with
  | spawn c₀ s₀ f kd =>
    cases kd <;> rintro n o' - ⟨hP, rfl⟩ <;> obtain ⟨x', Q, W, U, hQ, hW, hU, hA⟩ := hn o' hP <;>
      exact ⟨x', (Q, W, U), ⟨hQ, hW, hU⟩, hA⟩
  | cont c => exact hn.2
  | done r => exact hn.2
  | block w => exact hn.2

/-- A step's end as `agmNextAssn` says ends as `SyncEndOk` says. -/
theorem agmNextAssn_endOk {L : Lens σ μ} {Inv : Tid → X → SyncV X Blk Loc Cell Info × AgMV Loc →
      C → SAssn Blk Loc Cell Info σ E}
    {Post : Tid → X → R → SAssn Blk Loc Cell Info σ E}
    {Wt : Tid → X → SyncV X Blk Loc Cell Info × AgMV Loc → Wait μ C R →
      SAssn Blk Loc Cell Info σ E}
    {i : Tid} {x : X} {v : SyncV X Blk Loc Cell Info × AgMV Loc} {nx : Next σ μ C R} {o : Orc}
    {s : σ} {h : List E} {a : Res Blk Loc Cell Info}
    (hn : agmNextAssn cy rc ap Inv Post Wt L i x v nx o s h a) : SyncEndOk v.1 nx := by
  cases nx with
  | spawn => trivial
  | cont => exact hn.1
  | done => exact hn.1
  | block => exact hn.1

/-- **The rule's specification of a specification by its parts**: its parts; the step triples'
postconditions at the component (`agmNextAssn_nxK`), which give `ends` (`agmNextAssn_endOk`);
stability at every status from that of each assertion (`stable_st`); both leaves at every view of
the groups. -/
def toAgMSpec (sp : AgMSyncSpec p X cy rc ap) : AgMSpec p X cy rc ap where
  S := sp.S
  Inv := sp.Inv
  Post := sp.Post
  Wt := sp.Wt
  QE := sp.QE
  D := sp.D
  G := sp.G
  uses := sp.uses
  triple i x v c u := (sp.triple i x v c u).post fun _ _ _ _ _ ⟨a₁, a₂, h12, hS, e, b₁, b₂, hb, hB,
      hN⟩ => ⟨a₁, a₂, h12, hS, e, b₁, b₂, hb, hB, agmNextAssn_nxK hN⟩
  guar := sp.guar
  stable _ _ hij _ _ st _ _ _ _ _ hg hwf hv hst := sp.stable_st hij hg hwf hv st hst
  join := sp.join
  wake := sp.wake
  ends i x v c u o s h l nx s' hwf hown hr := by
    have hw := (sp.triple i x v c u emp).le_wp o s h ⟨hwf, by rw [emp_sep]; exact hown⟩
    rw [SemM.wp_eq, hr] at hw
    obtain ⟨-, hown'⟩ := hw
    exact own_elim hown' fun _ hr => sep_elim_right hr fun _ hb => sep_elim_right hb
      fun _ ⟨_, _, _, _, _, hN⟩ => by have hE := agmNextAssn_endOk hN; exact hE
  ob a := ⟨fun i x v b n c sl π o s h r hv Ws G hG hC ha =>
      sp.leave i x (v, a) b n c sl π o s h r hv Ws G hG hC ha,
    fun i x v r n val f π j g o s h b hv hg Ws G hG hC ha =>
      sp.gathered i x (v, a) r n val f π j g o s h b hv hg Ws G hG hC ha⟩

/-- **The invariant at the start** of a pool of one thread, of index `x₀`, holding no permission,
no slot of either kind and no group, at count `0`: its precondition next to the shared resource
(`AgMInv.init`). -/
theorem init (sp : AgMSyncSpec p X cy rc ap) (po : POrc) {m : μ} {s₀ : σ} {c₀ : C} (x₀ : X)
    (hwf : Wf m) (h : own (sp.S m ∗ sp.Inv .root x₀
      ((Perms.empty, BarView.empty, RdvView.empty, 0), fun _ => AgMTv.none) c₀ (po.thr .root)
        (p.L.set m s₀) []) m) :
    AgMInv sp.toAgMSpec po ((agMeetGhost X cy rc ap).start x₀) (Cfg.init (E := E) m s₀ c₀) :=
  AgMInv.init sp.toAgMSpec po x₀ hwf h

end AgMSyncSpec

end FVM.Concurrency
