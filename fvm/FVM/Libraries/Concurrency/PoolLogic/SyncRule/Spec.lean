import FVM.Libraries.Concurrency.PoolLogic.SyncRule

/-!
# Barriers and rendezvous together: a specification by its parts

`SyncSpec` is to the combined logic (`SyncPSpec`, the pool logic at `syncGhost`) what `BarSpec` is
to the phase rule and `RdvSpec` to the meeting rule: a specification written by its parts, from
which the pool specification follows (`SyncSpec.toSyncPSpec`). Its assertions take the thread's
view of the component (`SyncV`: its join permissions, its barrier slots, its rendezvous slots and
its count of creations); each step satisfies a local triple whose postcondition is
`syncNextAssn`; stability is asked of each of the three assertions (`stableInv`, `stablePost`,
`stableWt`), and the two leaves are fields (`leave` at a barrier's phase, `gathered` at a meeting,
the two halves of `syncObligation`). The front end derives the rest of the pool specification:

* stability at every status, both kinds' request assertions (`syncRequestAssn`) included, from
  the three (`syncStatusAssn_stable`): the level rule across kinds (`BarCross`, `RdvCross`) is a
  pure conjunct;
* how a step ends (`ends`, `SyncEndOk`), which `syncNextAssn` carries beside the assertion
  (`syncNextAssn_syncEndOk`);
* the component's assertion after a step's end (`nxK` at `syncGhost`), which `syncNextAssn` is up
  to that end condition (`syncNextAssn_nxK`, `syncNextAssn_of_nxK`). Its spawns name the child's
  id, `i.child kids`, which the thread's count gives (`syncGhost`'s `Fresh`), and its barrier
  creations the barrier's, the same id (`syncRequestAssn`, `barNewAssn`), so a specification need
  not quantify over either.

The invariant at the start follows from the start thread's precondition (`SyncSpec.init`).

**With hand-overs** (`SyncSpec p X (some es)`; none by default, `PoolLogic.SyncRule.Hand`): a
finished thread of index `x` hands its joiner the join permissions `estOf es x` names, which its
finishing step must hold (`hands_end`, asked only then), and the joiner resumes with them
(`syncJoined` in `join`). So a thread may join a thread spawned by a thread it joined.
-/

namespace FVM.Concurrency

open Lean.Order Std.WP
open FVM FVM.Memory FVM.SemM MemModel LawfulMemModel MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R M X : Type}

/-! ## The assertions -/

section Assn

variable (Inv : Tid → X → SyncV X Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E)
  (Post : Tid → X → R → SAssn Blk Loc Cell Info σ E)
  (Wt : Tid → X → SyncV X Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E)
  (carryIn : BarProtocol Blk Loc Cell Info → Nat → Nat → BarView Blk Loc Cell Info → Prop)
  (meetIn : RdvProtocol Blk Loc Cell Info → Nat → Tid → List Nat → BarView Blk Loc Cell Info → Prop)

/-- **Thread `j`'s assertion at a status** at the combined component, at index `x` and view `v`,
for what a barrier slot may hand in at its arrival (`carryIn`) and a member at a meeting
(`meetIn`): the component's (`stK` at `syncGhost`, for carries whose `carryIn` and `meetIn` they
are), so a barrier or rendezvous request has its assertion as `syncRequestAssn` says. -/
abbrev syncStatusAssn (j : Tid) (x : X) (v : SyncV X Blk Loc Cell Info) :
    Status μ C R → SAssn Blk Loc Cell Info σ E :=
  stOf (fun (v : SyncV X Blk Loc Cell Info) t xt => v.1 t = some xt)
    (fun (v : SyncV X Blk Loc Cell Info) t => (v.1.erase t, v.2.1, v.2.2.1, v.2.2.2))
    (syncRequestAssn carryIn meetIn) Inv Post Wt j x v

/-- **Thread `i`'s assertion after a step's end**, at index `x` and view `v`. A spawn: as in the
pool's logic (`nxK` at `syncGhost`), at the id the pool gives the child, `i.child kids`, the count
`kids` being the view's; the parent's permissions name no thread there, the parent passes the
child some of its permissions `Q`, barrier slots `W` and rendezvous slots `U`, keeps the others and
the right to join the child, and its count moves on; the child starts at count `0`. A spawn that
orders nothing passes them too, but the child's assertion holds of the empty resource. Otherwise
`SyncEndOk` and the assertion at the status the step leads to (`syncStatusAssn`). -/
def syncNextAssn (L : Lens σ μ) (i : Tid) (x : X) (v : SyncV X Blk Loc Cell Info) :
    Next σ μ C R → SAssn Blk Loc Cell Info σ E
  | .spawn c₀ s₀ k .sync => fun o s h a =>
    ∀ o', v.1 (i.child v.2.2.2) = none →
      ∃ (x' : X) (Q : Perms X) (W : BarView Blk Loc Cell Info) (U : RdvView Blk Loc Cell Info),
        Q.Sub v.1 ∧ W.Sub v.2.1 ∧ U.Sub v.2.2.1 ∧
        (Inv i x ((v.1.without Q).add (i.child v.2.2.2) x', v.2.1.without W,
              v.2.2.1.without U, v.2.2.2 + 1) (k (i.child v.2.2.2)) o s h ∗
          Inv (i.child v.2.2.2) x' (Q, W, U, 0) c₀ o' (L.set (L.get s) s₀) []) a
  | .spawn c₀ s₀ k .unsync => fun o s h a =>
    ∀ o', v.1 (i.child v.2.2.2) = none →
      ∃ (x' : X) (Q : Perms X) (W : BarView Blk Loc Cell Info) (U : RdvView Blk Loc Cell Info),
        Q.Sub v.1 ∧ W.Sub v.2.1 ∧ U.Sub v.2.2.1 ∧
        Inv i x ((v.1.without Q).add (i.child v.2.2.2) x', v.2.1.without W,
            v.2.2.1.without U, v.2.2.2 + 1) (k (i.child v.2.2.2)) o s h a ∧
          Inv (i.child v.2.2.2) x' (Q, W, U, 0) c₀ o' (L.set (L.get s) s₀) [] Res.emp
  | nx => fun o s h a =>
    SyncEndOk v nx ∧ syncStatusAssn Inv Post Wt carryIn meetIn i x v (nx.status i) o s h a

end Assn

/-! ## The specification -/

/-- **What a step's end owes the hand-overs `hd`**: nothing without them; at `some es`, a finishing
step holds what it hands over (`HandEnd`). Provisional. -/
def HandEndO (hd : Option (X → Option (Perms X))) (x : X) (v : SyncV X Blk Loc Cell Info)
    (nx : Next σ μ C R) : Prop :=
  match hd with
  | none => True
  | some es => HandEnd es x v nx

/-- Provisional: the end condition with hand-overs, from its two parts. -/
theorem SyncEndOkH.of {hd : Option (X → Option (Perms X))} {x : X} {v : SyncV X Blk Loc Cell Info}
    {nx : Next σ μ C R} (hq : SyncEndOk v nx) (hh : HandEndO hd x v nx) :
    SyncEndOkH none hd x v nx := by
  cases hd with
  | none => exact hq
  | some _ => exact ⟨hq, hh⟩

/-- **A specification with barriers and rendezvous by its parts**, over specification indices `X`
and hand-overs `hd` (none by default): the front end of the combined logic (`SyncSpec.toSyncPSpec`).
Provisional: the parameter `hd` (CONTRIBUTING, "Stability tiers"). As `PSpec` at `syncGhost`, with
each step's postcondition saying how the step may end (`syncNextAssn`, with `SyncEndOk`), stability
asked of each of the three assertions (the logic derives it for both kinds' request assertions,
`syncStatusAssn_stable`), what barrier phases carry between their members (`carryIn`, `carryOut`,
`carry_split`, as in `BarSpec`; nothing by default), and two more rules: `leave`, a thread waiting
for a barrier's phase, once it has completed, takes out what the protocol gives it and its share of
what the phase carried, and resumes; `gathered`, a thread waiting for a meeting, once it has
completed, takes out what the protocol gives it on the meeting's gather and resumes with that
gather. -/
structure SyncSpec (p : Prog σ μ ε E C R M) (X : Type)
    (hd : Option (X → Option (Perms X)) := none) where
  /-- the shared resource at a memory, owned by no thread -/
  S : μ → MProp Blk Loc Cell Info
  /-- a running thread's assertion, for its id, index and view, at a control -/
  Inv : Tid → X → SyncV X Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E
  /-- a finished thread's assertion at its result; a join hands it to the joiner -/
  Post : Tid → X → R → SAssn Blk Loc Cell Info σ E
  /-- a blocked thread's assertion, for the reason it waits -/
  Wt : Tid → X → SyncV X Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E
  /-- a thread's error assertion, for a step from its assertion at an index, a view and a
  control -/
  QE : Tid → X → SyncV X Blk Loc Cell Info → C → SEAssn Blk Loc Cell Info ε σ E
  /-- a thread's divergence postcondition; adequacy never reads it -/
  D : Tid → DivPost E
  /-- a thread's guarantee: how one of its steps may change the shared memory -/
  G : Tid → μ → μ → Prop
  /-- what slot `s` of a barrier of protocol `π` may hand in at its arrival at phase `n`, for the
  phase to carry to the members (`BarCarry.carryIn`); nothing by default -/
  carryIn : BarProtocol Blk Loc Cell Info → Nat → Nat → BarView Blk Loc Cell Info → Prop :=
    fun _ _ _ W => W = BarView.empty
  /-- what slot `s` takes out at its leave of phase `n`, given what each slot handed in
  (`BarCarry.carryOut`); nothing by default -/
  carryOut : BarProtocol Blk Loc Cell Info → Nat → Nat → (Nat → BarView Blk Loc Cell Info) →
    BarView Blk Loc Cell Info → Prop := fun _ _ _ _ G => G = BarView.empty
  /-- **the share-out**: some partition of what the slots handed in gives each slot what it takes
  out (`BarCarry.split`); by default, nothing is handed in and nothing taken out -/
  carry_split : ∀ (π : BarProtocol Blk Loc Cell Info) n (Ws : Nat → BarView Blk Loc Cell Info),
    n < π.phases → (∀ s, s < π.slots → carryIn π n s (Ws s)) →
    ∃ G, BarView.Shares π.slots Ws G ∧ ∀ s, s < π.slots → carryOut π n s Ws (G s) := by
    intro π n Ws _ h
    exact ⟨fun _ => BarView.empty, ⟨fun _ _ _ _ _ e => (by cases e), fun s₀ hs₀ _ _ _ e => (by
      have h' : Ws s₀ = BarView.empty := h s₀ hs₀
      rw [h'] at e; cases e), fun _ _ _ _ _ _ _ => .inl rfl⟩, fun _ _ => rfl⟩
  /-- what member `t` of a rendezvous of protocol `π` may hand in at meeting `j` with payload `v`,
  for the meeting to carry to its members (`RdvCarry.meetIn`); nothing by default -/
  meetIn : RdvProtocol Blk Loc Cell Info → Nat → Tid → List Nat → BarView Blk Loc Cell Info →
    Prop := fun _ _ _ _ W => W = BarView.empty
  /-- what member `t` takes out of meeting `j`, given its gather and what each member handed in
  (`RdvCarry.meetOut`); nothing by default -/
  meetOut : RdvProtocol Blk Loc Cell Info → Nat → Tid → Gather →
    (Tid → BarView Blk Loc Cell Info) → BarView Blk Loc Cell Info → Prop :=
    fun _ _ _ _ _ G => G = BarView.empty
  /-- **the share-out of a meeting**: for every choice of payloads, some partition of what the
  attending members handed in gives each what it takes out (`RdvCarry.meet_split`); by default,
  nothing is handed in and nothing taken out -/
  meet_split : ∀ (π : RdvProtocol Blk Loc Cell Info) j (vals : Tid → List Nat)
    (Ws : Tid → BarView Blk Loc Cell Info), j < π.meetings →
    (∀ t ∈ π.live j, meetIn π j t (vals t) (Ws t)) →
    ∃ G, BarView.SharesL (π.live j) Ws G ∧
      ∀ t ∈ π.live j, meetOut π j t (π.gatherOf j vals) Ws (G t) := by
    intro π j vals Ws _ h
    exact ⟨fun _ => BarView.empty, ⟨fun _ _ _ _ _ e => (by cases e), fun t ht _ _ _ e => (by
      have h' : Ws t = BarView.empty := h t ht
      rw [h'] at e; cases e), fun _ _ _ _ _ _ _ => .inl rfl⟩, fun _ _ => rfl⟩
  /-- every step satisfies the local triple, with the shared resource around it -/
  triple : ∀ i x v c, LTriple p.L (p.step i c) (withS p.L S (Inv i x v c))
    (fun nx => withS p.L S (syncNextAssn Inv Post Wt carryIn meetIn p.L i x v nx)) (QE i x v c)
      (D i)
  /-- every returning step from a state where the stepping thread owns its assertion, with the
  shared resource, keeps the guarantee -/
  guar : ∀ i x v c o s h l r s', Wf (p.L.get s) →
    own (withS p.L S (Inv i x v c) o s h) (p.L.get s) →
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
  /-- Provisional: the parameter `hd` (CONTRIBUTING, "Stability tiers"), read by `syncJoined`; at
  its default `none` the joiner resumes without the permission alone. A join under the permission
  `v.1 t = some xt` hands the joined thread's postcondition; the joiner resumes without the
  permission, with the permissions the joined thread hands over besides (`syncJoined`: none
  without hand-overs) -/
  join : ∀ i x v t f xt r o s h o' s' h' a, v.1 t = some xt →
    (Wt i x v (.join t f) o s h ∗ Post t xt r o' s' h') a →
    Inv i x (syncJoined hd v t) (f r) o s h a
  /-- Provisional: with hand-overs, every returning step from the thread's assertion that finishes
  holds what the thread hands over (`HandEndO`); nothing to show without them -/
  hands_end : ∀ i x v c o s h l nx s', Wf (p.L.get s) →
    own (withS p.L S (Inv i x v c) o s h) (p.L.get s) →
    (p.step i c).run o s = .ret l (.ok nx, s') → HandEndO hd x v nx := by intros; trivial
  /-- a wake-up on a condition that holds turns the blocked assertion into the resumption's -/
  wake : ∀ i x v q c o s h a, q (p.L.get s) = true → Wt i x v (.cond q c) o s h a →
    Inv i x v c o s h a
  /-- **the leave of a phase** (the first half of `syncObligation`): a thread waiting for phase
  `n` of `b`, holding slot `sl` of `b` (now at phase `n + 1`), takes out `post n sl` and its share
  `G` of what the slots handed in (`Ws`), which `carryOut` describes and which holds observer
  rights of other barriers only (`BarView.Carried`), and resumes at its control with the share in
  its barrier view -/
  leave : ∀ i x (v : SyncV X Blk Loc Cell Info) b n c sl (π : BarProtocol Blk Loc Cell Info) o s
    h a, v.2.1 b sl = some (π, n + 1) → ∀ Ws G, carryOut π n sl Ws G → G.Carried b →
    (Wt i x v (.bar (.phase b n c)) o s h ∗ π.post n sl) a →
    Inv i x (v.1, v.2.1.union G, v.2.2.1, v.2.2.2) c o s h a
  /-- **the leave of a meeting** (the second half of `syncObligation`): a thread waiting for a
  meeting of `r` whose slot `i` is at position `j + 1`, having brought payload `val`, once the
  meeting has completed with gather `g` (every member with the payload it brought, so the thread's
  own entry is `val`), takes out `post j i g` and its share `G` of what the members handed in
  (`Ws`), which `meetOut` describes and which a meeting may carry (`BarView.MCarried`), and resumes
  at its control applied to `g`, with the share in its barrier view -/
  gathered : ∀ i x (v : SyncV X Blk Loc Cell Info) r n val f (π : RdvProtocol Blk Loc Cell Info) j
    g o s h a, v.2.2.1 r i = some (π, j + 1) → (∃ vals, g = π.gatherOf j vals ∧ vals i = val) →
    ∀ Ws G, meetOut π j i g Ws G → G.MCarried →
    (Wt i x v (.bar (.rdv (.gathered r n val f))) o s h ∗ π.post j i g) a →
    Inv i x (v.1, v.2.1.union G, v.2.2.1, v.2.2.2) (f g) o s h a

variable {p : Prog σ μ ε E C R M} {hd : Option (X → Option (Perms X))}

/-- **What a specification's barrier phases carry** (`BarCarry`): its `carryIn`, `carryOut` and
share-out. -/
def SyncSpec.carry (sp : SyncSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) p X hd) :
    BarCarry Blk Loc Cell Info :=
  ⟨sp.carryIn, sp.carryOut, sp.carry_split⟩

/-- **What a specification's meetings carry** (`RdvCarry`): its `meetIn`, `meetOut` and
share-out. -/
def SyncSpec.rcarry (sp : SyncSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) p X hd) :
    RdvCarry Blk Loc Cell Info :=
  ⟨sp.meetIn, sp.meetOut, sp.meet_split⟩

/-- **Stability at every status**, from that of each of the three assertions: a barrier or
rendezvous request's assertion is stable because the assertions it holds are, and the level rule
across kinds it carries at an arrival does not read the memory. -/
theorem syncStatusAssn_stable (sp : SyncSpec p X hd) {i j : Tid} (hij : i ≠ j) {x : X}
    {v : SyncV X Blk Loc Cell Info} {o : Orc} {s : σ} {hs : List E} {a : Res Blk Loc Cell Info}
    {m' : μ} (hg : sp.G i (p.L.get s) m') (hwf : Wf m') (ha : ViewPart a m') :
    ∀ st : Status μ C R, syncStatusAssn sp.Inv sp.Post sp.Wt sp.carryIn sp.meetIn j x v st o s hs a →
      syncStatusAssn sp.Inv sp.Post sp.Wt sp.carryIn sp.meetIn j x v st o (p.L.set m' s) hs a
  | .run c, h => sp.stableInv i j hij x v c o s hs a m' hg hwf ha h
  | .done r, h => sp.stablePost i j hij x r o s hs a m' hg hwf ha h
  | .blocked (.join _ _), h => ⟨h.1, sp.stableWt i j hij x v _ o s hs a m' hg hwf ha h.2⟩
  | .blocked (.cond _ _), h => sp.stableWt i j hij x v _ o s hs a m' hg hwf ha h
  | .blocked (.detach _ _), h => ⟨h.1, sp.stableInv i j hij x _ _ o s hs a m' hg hwf ha h.2⟩
  | .blocked (.bar (.new _ _ _ _)), h => fun hb =>
    let ⟨π, h1, h2, h3⟩ := h hb
    ⟨π, h1, h2, sp.stableInv i j hij x _ _ o s hs a m' hg hwf ha h3⟩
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
        exact ⟨h0, sl, π, n, h1, h2, h3, h4, h5, h6, hp, hk, W, hW1, hW2, hW3, sep_conv (fun _ _ h => h)
          (fun a' ha' h' => sp.stableWt i j hij x _ _ o s hs a' m' hg hwf ha' h') a ha h7⟩
      | false =>
        simp only [hwt] at h ⊢
        obtain ⟨h0, sl, π, n, h1, h2, h3, h4, h5, hk, W, hW1, hW2, hW3, h7⟩ := h
        exact ⟨h0, sl, π, n, h1, h2, h3, h4, h5, hk, W, hW1, hW2, hW3, sep_conv (fun _ _ h => h)
          (fun a' ha' h' => sp.stableInv i j hij x _ _ o s hs a' m' hg hwf ha' h') a ha h7⟩
    | false =>
      simp only [barRequestAssn, har] at h ⊢
      obtain ⟨h0, cr, π, n, h1, h2, h3, hb, h4⟩ := h
      exact ⟨h0, cr, π, n, h1, h2, h3, hb, sep_conv (fun _ _ h => h)
        (fun a' ha' h' => sp.stableInv i j hij x _ _ o s hs a' m' hg hwf ha' h') a ha h4⟩
  | .blocked (.bar (.phase _ _ _)), h => sp.stableWt i j hij x v _ o s hs a m' hg hwf ha h
  | .blocked (.bar (.drop _ _ _)), h => by
    obtain ⟨sl, π, h1, h0, h2, h3⟩ := h
    exact ⟨sl, π, h1, h0, h2, sp.stableInv i j hij x _ _ o s hs a m' hg hwf ha h3⟩
  | .blocked (.bar (.test _ _ _)), h => by
    rcases h with ⟨sl, π, n, h1, h2, h3, h4⟩ | ⟨c, π, h1, h2, h3, h4⟩ |
      ⟨c, π, n, h1, h2, h3, h4, h5, h6, h7⟩
    · exact .inl ⟨sl, π, n, h1, h2, sp.stableInv i j hij x _ _ o s hs a m' hg hwf ha h3,
        sp.stableWt i j hij x _ _ o s hs a m' hg hwf ha h4⟩
    · exact .inr (.inl ⟨c, π, h1, h2, sp.stableInv i j hij x _ _ o s hs a m' hg hwf ha h3,
        sp.stableInv i j hij x _ _ o s hs a m' hg hwf ha h4⟩)
    · exact .inr (.inr ⟨c, π, n, h1, h2, h3, h4, h5,
        sp.stableInv i j hij x _ _ o s hs a m' hg hwf ha h6,
        sp.stableInv i j hij x _ _ o s hs a m' hg hwf ha h7⟩)
  | .blocked (.bar (.free _ _)), h => ⟨h.1, sp.stableInv i j hij x _ _ o s hs a m' hg hwf ha h.2⟩
  | .blocked (.bar (.rdv (.new _ _ _))), h =>
    let ⟨π, h1, h2, h3⟩ := h
    ⟨π, h1, h2, sp.stableInv i j hij x _ _ o s hs a m' hg hwf ha h3⟩
  | .blocked (.bar (.rdv (.meet _ _ _ _ _ _))), h => by
    obtain ⟨hc, W, hW1, hW2, hW3, π, q, n, h1, h2, h3, h4, h5, h6, h7, h8, h10⟩ := h
    exact ⟨hc, W, hW1, hW2, hW3, π, q, n, h1, h2, h3, h4, h5, h6, h7, h8, sep_conv (fun _ _ h => h)
      (fun a' ha' h' n' => sp.stableWt i j hij x _ _ o s hs a' m' hg hwf ha' (h' n')) a ha h10⟩
  | .blocked (.bar (.rdv (.gathered _ _ _ _))), h =>
    sp.stableWt i j hij x _ _ o s hs a m' hg hwf ha h
  | .blocked (.bar (.rdv (.quit _ _ _))), h =>
    let ⟨π, q, h1, h2, h4⟩ := h
    ⟨π, q, h1, h2, sp.stableInv i j hij x _ _ o s hs a m' hg hwf ha h4⟩

/-! ## The front end -/

section Front

variable {Inv : Tid → X → SyncV X Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E}
  {Post : Tid → X → R → SAssn Blk Loc Cell Info σ E}
  {Wt : Tid → X → SyncV X Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E}
  {cy : BarCarry Blk Loc Cell Info} {rc : RdvCarry Blk Loc Cell Info}

/-- A step's end as `syncNextAssn` says ends as `SyncEndOk` says. -/
theorem syncNextAssn_syncEndOk {L : Lens σ μ} {i : Tid} {x : X} {v : SyncV X Blk Loc Cell Info}
    {nx : Next σ μ C R} {o : Orc} {s : σ} {h : List E} {a : Res Blk Loc Cell Info}
    (hn : syncNextAssn Inv Post Wt cy.carryIn rc.meetIn L i x v nx o s h a) : SyncEndOk v nx := by
  cases nx with
  | spawn => trivial
  | cont => exact hn.1
  | done => exact hn.1
  | block => exact hn.1

/-- **`syncNextAssn` is the component's assertion after a step's end** (`nxK` at `syncGhost`),
with the step's end condition besides: the fresh id of a spawn is the one the count names. -/
theorem syncNextAssn_nxK {L : Lens σ μ} {i : Tid} {x : X} {v : SyncV X Blk Loc Cell Info}
    {nx : Next σ μ C R} {o : Orc} {s : σ} {h : List E} {a : Res Blk Loc Cell Info}
    (hn : syncNextAssn Inv Post Wt cy.carryIn rc.meetIn L i x v nx o s h a) :
    nxK (syncGhost X cy rc none hd) L Inv Post Wt i x v nx o s h a := by
  cases nx with
  | spawn c₀ s₀ f kd =>
    cases kd <;> rintro n o' - ⟨hP, rfl⟩ <;> obtain ⟨x', Q, W, U, hQ, hW, hU, hA⟩ := hn o' hP <;>
      exact ⟨x', (Q, W, U), ⟨hQ, hW, hU⟩, hA⟩
  | cont c => exact hn.2
  | done r => exact hn.2
  | block w => exact hn.2

/-- Conversely, the component's assertion after a step's end (`nxK` at `syncGhost`) and the end
condition give `syncNextAssn`: a spawn's fresh id is the child the count names, which is not the
spawning thread (`Tid.child_ne_self`). -/
theorem syncNextAssn_of_nxK {L : Lens σ μ} {i : Tid} {x : X} {v : SyncV X Blk Loc Cell Info}
    {nx : Next σ μ C R} {o : Orc} {s : σ} {h : List E} {a : Res Blk Loc Cell Info}
    (he : SyncEndOk v nx) (hn : nxK (syncGhost X cy rc none hd) L Inv Post Wt i x v nx o s h a) :
    syncNextAssn Inv Post Wt cy.carryIn rc.meetIn L i x v nx o s h a := by
  cases nx with
  | spawn c₀ s₀ f kd =>
    cases kd <;> intro o' hP <;>
      obtain ⟨x', ⟨Q, W, U⟩, ⟨hQ, hW, hU⟩, hA⟩ := hn _ o' (Tid.child_ne_self _ _) ⟨hP, rfl⟩ <;>
      exact ⟨x', Q, W, U, hQ, hW, hU, hA⟩
  | cont c => exact ⟨he, hn⟩
  | done r => exact ⟨he, hn⟩
  | block w => exact ⟨he, hn⟩

end Front

/-- **The pool specification of a `SyncSpec`**: its parts; the step triples' postconditions
without the end condition (`syncNextAssn_nxK`), which gives `ends` (`syncNextAssn_syncEndOk`);
stability at every status from that of each assertion (`syncStatusAssn_stable`); the two leaves
as `ob` (`syncObligation`). -/
def SyncSpec.toSyncPSpec (sp : SyncSpec p X hd) :
    SyncPSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) p X sp.carry sp.rcarry none hd where
  S := sp.S
  Inv := sp.Inv
  Post := sp.Post
  Wt := sp.Wt
  QE := sp.QE
  D := sp.D
  G := sp.G
  triple i x v c := (sp.triple i x v c).post fun _ _ _ _ _ ⟨a₁, a₂, h12, hS, hB⟩ =>
    ⟨a₁, a₂, h12, hS, syncNextAssn_nxK (cy := sp.carry) (rc := sp.rcarry) hB⟩
  guar := sp.guar
  stable _ _ hij _ _ st _ _ _ _ _ hg hwf hv hst := syncStatusAssn_stable sp hij hg hwf hv st hst
  join := sp.join
  wake := sp.wake
  ends i x v c o s h l nx s' hwf hown hr := by
    have hw := (sp.triple i x v c emp).le_wp o s h ⟨hwf, by rw [emp_sep]; exact hown⟩
    rw [SemM.wp_eq, hr] at hw
    obtain ⟨-, hown'⟩ := hw
    exact SyncEndOkH.of (own_elim hown' fun _ hr => sep_elim_right hr fun _ hb => sep_elim_right hb
      fun _ ha => syncNextAssn_syncEndOk (cy := sp.carry) (rc := sp.rcarry) ha)
      (sp.hands_end i x v c o s h l nx s' hwf hown hr)
  ob := ⟨sp.leave, sp.gathered⟩

/-- **The invariant at the start** of a pool of one thread, of index `x₀`, holding no permission
and no slot of either kind, at count `0`: its precondition next to the shared resource
(`PInv.init`). -/
theorem SyncSpec.init (sp : SyncSpec p X hd) (po : POrc) {m : μ} {s₀ : σ} {c₀ : C} (x₀ : X)
    (hwf : Wf m) (h : own (sp.S m ∗ sp.Inv .root x₀
      (Perms.empty, BarView.empty, RdvView.empty, 0) c₀ (po.thr .root) (p.L.set m s₀) []) m) :
    PInv sp.toSyncPSpec po ((Ghost.start fun _ => x₀, BarGhost.empty, RdvGhost.empty,
      fun _ => 0) : SyncG X Blk Loc Cell Info) (Cfg.init (E := E) m s₀ c₀) :=
  PInv.init sp.toSyncPSpec po x₀ hwf h

end FVM.Concurrency
