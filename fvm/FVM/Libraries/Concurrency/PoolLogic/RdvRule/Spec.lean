import FVM.Libraries.Concurrency.PoolLogic.RdvRule

/-!
# The meeting rule's front end: a specification by its parts

`RdvSpec` is to the meeting rule (`RdvPSpec`, the pool logic at `rdvGhost`) what `BarSpec` is to
the phase rule: a specification written by its parts, from which the pool specification follows
(`RdvSpec.toRdvPSpec`). Its assertions take the thread's view of the component (`RdvV`: its join
permissions, its slots and its count of creations); each step satisfies a local triple whose
postcondition is `rdvNextAssn`; stability is asked of each of the three assertions (`stableInv`,
`stablePost`, `stableWt`), and the leave of a meeting is a field (`gathered`, the obligation
`rdvObligation`). The front end derives the rest of the pool specification:

* stability at every status, the rendezvous requests' assertions (`rdvRequestAssn`) included,
  from the three (`rdvStatusAssn_stable`);
* how a step ends (`ends`, `RdvEndOk`), which `rdvNextAssn` carries beside the assertion
  (`rdvNextAssn_rdvEndOk`);
* the component's assertion after a step's end (`nxK` at `rdvGhost`), which `rdvNextAssn` is up
  to that end condition (`rdvNextAssn_nxK`). Its spawns name the child's id, `i.child kids`, which
  the thread's count gives (`rdvGhost`'s `Fresh`), so a specification need not quantify over it.

The invariant at the start follows from the start thread's precondition (`RdvSpec.init`).
-/

namespace FVM.Concurrency

open Lean.Order Std.WP
open FVM FVM.Memory FVM.SemM MemModel LawfulMemModel MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R M X : Type}

/-! ## The assertions -/

section Assn

variable (Inv : Tid → X → RdvV X Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E)
  (Post : Tid → X → R → SAssn Blk Loc Cell Info σ E)
  (Wt : Tid → X → RdvV X Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E)

/-- **Thread `j`'s assertion at a status** at the meeting rule's component, at index `x` and view
`v`: the component's (`stK` at `rdvGhost`), so a rendezvous request has its assertion as
`rdvRequestAssn` says and a barrier request has `False`. -/
abbrev rdvStatusAssn (j : Tid) (x : X) (v : RdvV X Blk Loc Cell Info) :
    Status μ C R → SAssn Blk Loc Cell Info σ E :=
  stK (rdvGhost (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) X) Inv Post Wt j x v

/-- **Thread `i`'s assertion after a step's end**, at index `x` and view `v`. A spawn: as in the
pool's logic (`nxK` at `rdvGhost`), at the id the pool gives the child, `i.child kids`, the count
`kids` being the view's; the parent's permissions name no thread there, the parent passes the
child some of its permissions `Q` and slots `W`, keeps the others and the right to join the child,
and its count moves on; the child starts at count `0`. A spawn that orders nothing passes them
too, but the child's assertion holds of the empty resource. Otherwise `RdvEndOk` and the assertion
at the status the step leads to (`rdvStatusAssn`). -/
def rdvNextAssn (L : Lens σ μ) (i : Tid) (x : X) (v : RdvV X Blk Loc Cell Info) :
    Next σ μ C R → SAssn Blk Loc Cell Info σ E
  | .spawn c₀ s₀ k .sync => fun o s h a =>
    ∀ o', v.1 (i.child v.2.2) = none →
      ∃ (x' : X) (Q : Perms X) (W : RdvView Blk Loc Cell Info), Q.Sub v.1 ∧ W.Sub v.2.1 ∧
        (Inv i x ((v.1.without Q).add (i.child v.2.2) x', v.2.1.without W, v.2.2 + 1)
            (k (i.child v.2.2)) o s h ∗
          Inv (i.child v.2.2) x' (Q, W, 0) c₀ o' (L.set (L.get s) s₀) []) a
  | .spawn c₀ s₀ k .unsync => fun o s h a =>
    ∀ o', v.1 (i.child v.2.2) = none →
      ∃ (x' : X) (Q : Perms X) (W : RdvView Blk Loc Cell Info), Q.Sub v.1 ∧ W.Sub v.2.1 ∧
        Inv i x ((v.1.without Q).add (i.child v.2.2) x', v.2.1.without W, v.2.2 + 1)
            (k (i.child v.2.2)) o s h a ∧
          Inv (i.child v.2.2) x' (Q, W, 0) c₀ o' (L.set (L.get s) s₀) [] Res.emp
  | nx => fun o s h a =>
    RdvEndOk v.2.1 nx ∧ rdvStatusAssn Inv Post Wt i x v (nx.status i) o s h a

end Assn

/-! ## The specification -/

/-- **A rendezvous specification by its parts**, over specification indices `X`: the front end of
the meeting rule (`RdvSpec.toRdvPSpec`). As `PSpec` at `rdvGhost`, with each step's postcondition
saying how the step may end (`rdvNextAssn`, with `RdvEndOk`), stability asked of each of the three
assertions (the logic derives it for the rendezvous requests' assertions, `rdvStatusAssn_stable`),
and one more rule, `gathered`: a thread waiting for a meeting, once it has completed, takes out
what the protocol gives it on the meeting's gather and resumes with that gather. -/
structure RdvSpec (p : Prog σ μ ε E C R M) (X : Type) where
  /-- the shared resource at a memory, owned by no thread -/
  S : μ → MProp Blk Loc Cell Info
  /-- a running thread's assertion, for its id, index and view, at a control -/
  Inv : Tid → X → RdvV X Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E
  /-- a finished thread's assertion at its result; a join hands it to the joiner -/
  Post : Tid → X → R → SAssn Blk Loc Cell Info σ E
  /-- a blocked thread's assertion, for the reason it waits -/
  Wt : Tid → X → RdvV X Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E
  /-- a thread's error assertion, for a step from its assertion at an index, a view and a
  control -/
  QE : Tid → X → RdvV X Blk Loc Cell Info → C → SEAssn Blk Loc Cell Info ε σ E
  /-- a thread's divergence postcondition; adequacy never reads it -/
  D : Tid → DivPost E
  /-- a thread's guarantee: how one of its steps may change the shared memory -/
  G : Tid → μ → μ → Prop
  /-- every step satisfies the local triple, with the shared resource around it -/
  triple : ∀ i x v c, LTriple p.L (p.step i c) (withS p.L S (Inv i x v c))
    (fun nx => withS p.L S (rdvNextAssn Inv Post Wt p.L i x v nx)) (QE i x v c) (D i)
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
  /-- a join under the permission `v.1 t = some xt` hands the joined thread's postcondition; the
  joiner resumes without the permission -/
  join : ∀ i x v t f xt r o s h o' s' h' a, v.1 t = some xt →
    (Wt i x v (.join t f) o s h ∗ Post t xt r o' s' h') a →
    Inv i x (v.1.erase t, v.2.1, v.2.2) (f r) o s h a
  /-- a wake-up on a condition that holds turns the blocked assertion into the resumption's -/
  wake : ∀ i x v q c o s h a, q (p.L.get s) = true → Wt i x v (.cond q c) o s h a →
    Inv i x v c o s h a
  /-- **the leave of a meeting** (`rdvObligation`): a thread waiting for a meeting of `r` whose
  slot `i` is at position `j + 1`, having brought payload `val`, once the meeting has completed
  with gather `g` (every member with the payload it brought, so the thread's own entry is `val`),
  takes out `post j i g` and resumes at its control applied to `g` -/
  gathered : ∀ i x (v : RdvV X Blk Loc Cell Info) r n val f (π : RdvProtocol Blk Loc Cell Info) j
    g o s h a, v.2.1 r i = some (π, j + 1) → (∃ vals, g = π.gatherOf j vals ∧ vals i = val) →
    (Wt i x v (.bar (.rdv (.gathered r n val f))) o s h ∗ π.post j i g) a →
    Inv i x v (f g) o s h a

variable {p : Prog σ μ ε E C R M}

/-- **Stability at every status**, from that of each of the three assertions: a rendezvous
request's assertion is stable because the assertions it holds are. -/
theorem rdvStatusAssn_stable (sp : RdvSpec p X) {i j : Tid} (hij : i ≠ j) {x : X}
    {v : RdvV X Blk Loc Cell Info} {o : Orc} {s : σ} {hs : List E} {a : Res Blk Loc Cell Info}
    {m' : μ} (hg : sp.G i (p.L.get s) m') (hwf : Wf m') (ha : ViewPart a m') :
    ∀ st : Status μ C R, rdvStatusAssn sp.Inv sp.Post sp.Wt j x v st o s hs a →
      rdvStatusAssn sp.Inv sp.Post sp.Wt j x v st o (p.L.set m' s) hs a
  | .run c, h => sp.stableInv i j hij x v c o s hs a m' hg hwf ha h
  | .done r, h => sp.stablePost i j hij x r o s hs a m' hg hwf ha h
  | .blocked (.join _ _), h => ⟨h.1, sp.stableWt i j hij x v _ o s hs a m' hg hwf ha h.2⟩
  | .blocked (.cond _ _), h => sp.stableWt i j hij x v _ o s hs a m' hg hwf ha h
  | .blocked (.detach _ _), h => ⟨h.1, sp.stableInv i j hij x _ _ o s hs a m' hg hwf ha h.2⟩
  | .blocked (.bar (.rdv (.new _ _ _))), h =>
    let ⟨π, h1, h2, h3⟩ := h
    ⟨π, h1, h2, sp.stableInv i j hij x _ _ o s hs a m' hg hwf ha h3⟩
  | .blocked (.bar (.rdv (.meet _ _ _ _ _ _))), h => by
    obtain ⟨π, q, n, h1, h2, h3, h4, h5, h6, h7, h8, h10⟩ := h
    exact ⟨π, q, n, h1, h2, h3, h4, h5, h6, h7, h8, sep_conv (fun _ _ h => h)
      (fun a' ha' h' n' => sp.stableWt i j hij x _ _ o s hs a' m' hg hwf ha' (h' n')) a ha h10⟩
  | .blocked (.bar (.rdv (.gathered _ _ _ _))), h =>
    sp.stableWt i j hij x v _ o s hs a m' hg hwf ha h
  | .blocked (.bar (.rdv (.quit _ _ _))), h =>
    let ⟨π, q, h1, h2, h4⟩ := h
    ⟨π, q, h1, h2, sp.stableInv i j hij x _ _ o s hs a m' hg hwf ha h4⟩
  | .blocked (.bar (.new _ _ _ _)), h => False.elim h
  | .blocked (.bar (.arrive _ _ _ _)), h => False.elim h
  | .blocked (.bar (.phase _ _ _)), h => False.elim h
  | .blocked (.bar (.drop _ _ _)), h => False.elim h

/-! ## The front end -/

section Front

variable {Inv : Tid → X → RdvV X Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E}
  {Post : Tid → X → R → SAssn Blk Loc Cell Info σ E}
  {Wt : Tid → X → RdvV X Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E}

/-- A step's end as `rdvNextAssn` says ends as `RdvEndOk` says. -/
theorem rdvNextAssn_rdvEndOk {L : Lens σ μ} {i : Tid} {x : X} {v : RdvV X Blk Loc Cell Info}
    {nx : Next σ μ C R} {o : Orc} {s : σ} {h : List E} {a : Res Blk Loc Cell Info}
    (hn : rdvNextAssn Inv Post Wt L i x v nx o s h a) : RdvEndOk v.2.1 nx := by
  cases nx with
  | spawn => trivial
  | cont => exact hn.1
  | done => exact hn.1
  | block => exact hn.1

/-- **`rdvNextAssn` is the component's assertion after a step's end** (`nxK` at `rdvGhost`), with
the step's end condition besides: the fresh id of a spawn is the one the count names. -/
theorem rdvNextAssn_nxK {L : Lens σ μ} {i : Tid} {x : X} {v : RdvV X Blk Loc Cell Info}
    {nx : Next σ μ C R} {o : Orc} {s : σ} {h : List E} {a : Res Blk Loc Cell Info}
    (hn : rdvNextAssn Inv Post Wt L i x v nx o s h a) :
    nxK (rdvGhost X) L Inv Post Wt i x v nx o s h a := by
  cases nx with
  | spawn c₀ s₀ f kd =>
    cases kd <;> rintro n o' - ⟨hP, rfl⟩ <;> obtain ⟨x', Q, W, hQ, hW, hA⟩ := hn o' hP <;>
      exact ⟨x', (Q, W), ⟨hQ, hW⟩, hA⟩
  | cont c => exact hn.2
  | done r => exact hn.2
  | block w => exact hn.2

/-- Conversely, the component's assertion after a step's end (`nxK` at `rdvGhost`) and the end
condition give `rdvNextAssn`: a spawn's fresh id is the child the count names, which is not the
spawning thread (`Tid.child_ne_self`). -/
theorem rdvNextAssn_of_nxK {L : Lens σ μ} {i : Tid} {x : X} {v : RdvV X Blk Loc Cell Info}
    {nx : Next σ μ C R} {o : Orc} {s : σ} {h : List E} {a : Res Blk Loc Cell Info}
    (he : RdvEndOk v.2.1 nx) (hn : nxK (rdvGhost X) L Inv Post Wt i x v nx o s h a) :
    rdvNextAssn Inv Post Wt L i x v nx o s h a := by
  cases nx with
  | spawn c₀ s₀ f kd =>
    cases kd <;> intro o' hP <;>
      obtain ⟨x', ⟨Q, W⟩, ⟨hQ, hW⟩, hA⟩ := hn _ o' (Tid.child_ne_self _ _) ⟨hP, rfl⟩ <;>
      exact ⟨x', Q, W, hQ, hW, hA⟩
  | cont c => exact ⟨he, hn⟩
  | done r => exact ⟨he, hn⟩
  | block w => exact ⟨he, hn⟩

end Front

/-- **The pool specification of an `RdvSpec`**: its parts; the step triples' postconditions
without the end condition (`rdvNextAssn_nxK`), which gives `ends` (`rdvNextAssn_rdvEndOk`);
stability at every status from that of each assertion (`rdvStatusAssn_stable`); the leave of a
meeting as `ob`. -/
def RdvSpec.toRdvPSpec (sp : RdvSpec p X) :
    RdvPSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) p X where
  S := sp.S
  Inv := sp.Inv
  Post := sp.Post
  Wt := sp.Wt
  QE := sp.QE
  D := sp.D
  G := sp.G
  triple i x v c := (sp.triple i x v c).post fun _ _ _ _ _ ⟨a₁, a₂, h12, hS, hB⟩ =>
    ⟨a₁, a₂, h12, hS, rdvNextAssn_nxK hB⟩
  guar := sp.guar
  stable _ _ hij _ _ st _ _ _ _ _ hg hwf hv hst := rdvStatusAssn_stable sp hij hg hwf hv st hst
  join := sp.join
  wake := sp.wake
  ends i x v c o s h l nx s' hwf hown hr := by
    have hw := (sp.triple i x v c emp).le_wp o s h ⟨hwf, by rw [emp_sep]; exact hown⟩
    rw [SemM.wp_eq, hr] at hw
    obtain ⟨-, hown'⟩ := hw
    exact own_elim hown' fun _ hr => sep_elim_right hr fun _ hb => sep_elim_right hb
      fun _ ha => rdvNextAssn_rdvEndOk ha
  ob := sp.gathered

/-- **The invariant at the start** of a pool of one thread, of index `x₀`, holding no permission
and no slot, at count `0`: its precondition next to the shared resource (`PInv.init`). -/
theorem RdvSpec.init (sp : RdvSpec p X) (po : POrc) {m : μ} {s₀ : σ} {c₀ : C} (x₀ : X)
    (hwf : Wf m) (h : own (sp.S m ∗ sp.Inv .root x₀ (Perms.empty, RdvView.empty, 0) c₀
      (po.thr .root) (p.L.set m s₀) []) m) :
    PInv sp.toRdvPSpec po ((Ghost.start fun _ => x₀, RdvGhost.empty, fun _ => 0) :
      RdvG X Blk Loc Cell Info) (Cfg.init (E := E) m s₀ c₀) :=
  PInv.init sp.toRdvPSpec po x₀ hwf h

end FVM.Concurrency
