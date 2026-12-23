import FVM.Libraries.Concurrency.PoolLogic.AgreedMeet.Act
import FVM.Libraries.Concurrency.PoolLogic.AgreedMeet.Ghost

/-!
# Agreed groups closed at a meeting: the rule

Provisional: no language uses this module yet, so a release may change it without an alias.

The pool logic (`PoolLogic.Logic`) at the barriers' and rendezvous's component with the groups
meetings close beside it (`agMeetGhost`; docs: pool logic, "Agreed groups closed at a meeting").
In a specification of the rule (`AgMSpec`) a thread's assertions read its view at the combined
component and its view of the groups (`AgMV`); its step's triple is the pool specification's, the
shared resource around it, with what the step uses of a group (`uses`, `AgMUse`) lent beside it
(`AgMV.lent`), and its postcondition says what the step did to the groups (`AgMAct`) and gives back
what that asks (`AgMAct.back`):
* a thread holding the slot of a member, past the opening meeting and not past the closing one,
  writes the group's cells, leaving each at its old value or at the group's value at the step's
  end, the cells it says it wrote at the group's value. As at the agreed rule, the values are
  checked at the step's end, not at each write: a deviation from the exact form, in which every
  write to the cells carries the group's value (docs: pool logic, "Agreed groups");
* the opener, before its arrival at the opening meeting, hands the cells in full to the group;
* a thread attending the closing meeting, its own slot past it, takes its share, as the plan
  splits the cells; once the closing meeting completed, every cell holds the group's value.
An arrival owes the groups what `AgMArrive` says: the opener opened before the opening meeting, a
member wrote every cell of its write set (`AgMeet.Wm`, every cell by default) before the closing
one; each cell being in some member's write set (`AgPlan.cover`), every cell holds the group's
value once the closing meeting completed. The invariant (`AgMInv`) is the pool invariant at
`agMeetGhost`, and **adequacy** holds for any number of threads (`AgMSpec.adequacy`,
`AgMSpec.adequacy_done`): every configuration reached satisfies the invariant; so do safety and the
absence of join and of barrier and rendezvous faults.

The groups change at running steps only; the combined component answers the requests, the
threads' assertions read at their views of the groups. Opening and taking are a step's acts, not
what a meeting carries, and neither the plan, the arrival owed nor the agreement reads a meeting's
or a spawn's kind: the cells reach a writer across meetings whose arrivals order nothing, and a
thread an unordered spawn started, given a member's slot, writes them or takes a share, though the
pool logic passes no memory at such a spawn or meeting. These are deviations, named in the manual;
the logic's proofs do not need the order. Race freedom is not the logic's, and the rule gives none
of what the graph route needs: `Binding.DRF.Agreed` lets writes of one value to one location go
unordered, but asks each read of a group's cell to be ordered, under the order it is given,
against the other members' writes, which a client proves on the run's graph. A writer borrows
every cell of the group, so it may read cells the other members are writing, and such a read
races with their writes.
-/

namespace FVM.Concurrency

open Lean.Order Std.WP
open FVM FVM.Memory FVM.SemM MemModel LawfulMemModel MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R M X : Type}

/-- **A specification of the rule for groups meetings close**, over specification indices `X`, for
what barrier phases carry `cy`, what meetings carry `rc` and the groups the plan `ap` names
(nothing by default), at the combined component with the groups beside it (`agMeetGhost`). The
fields are the pool specification's (`PSpec`), the assertions reading the thread's view at the
combined component and its view of the groups, but for the steps: `uses i x v c` names what thread
`i`'s step at control `c` uses of a group (`AgMUse`), and the step's triple has what it borrows lent
beside its precondition (`AgMV.lent`), at any values `u` (`none` when nothing is lent), and gives
back what its act asks (`AgMAct.back`), its assertion after the step at its view after the act
(`AgMAct.view`); every step ends as `SyncEndOk` says, and both leaves are owed at every view of the
groups (`syncObligation`). -/
structure AgMSpec (p : Prog σ μ ε E C R M) (X : Type)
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
  uses : Tid → X → SyncV X Blk Loc Cell Info × AgMV Loc → C → Option AgMUse := fun _ _ _ _ => none
  /-- every step satisfies the local triple, with the shared resource around it and the cells of
  the group it uses lent beside it; it gives back what its act on the groups asks -/
  triple : ∀ i x v c u, LTriple p.L (p.step i c)
    (fun o s h => S (p.L.get s) ∗ (AgMV.lent ap v.1.2.2.1 v.2 i (uses i x v c) u ∗ Inv i x v c o s h))
    (fun nx o s h => S (p.L.get s) ∗ fun r => ∃ e : AgMAct Loc Cell,
      (AgMAct.back ap v.1.2.2.1 v.2 i (uses i x v c) u e ∗
        nxK (agMeetGhost X cy rc ap) p.L Inv Post Wt i x
          (v.1, AgMAct.view ap v.1.2.2.1 v.2 (uses i x v c) e) nx o s h) r)
    (QE i x v c) (D i)
  /-- every returning step from a state where the stepping thread owns its assertion, with the
  shared resource and what it borrows, keeps the guarantee -/
  guar : ∀ i x v c u o s h l r s', Wf (p.L.get s) →
    own (S (p.L.get s) ∗ (AgMV.lent ap v.1.2.2.1 v.2 i (uses i x v c) u ∗ Inv i x v c o s h)) (p.L.get s) →
    (p.step i c).run o s = .ret l (.ok r, s') → G i (p.L.get s) (p.L.get s')
  /-- thread `j`'s assertions are stable under another thread's guarantee, for a resource that
  stays part of the view -/
  stable : ∀ i j, i ≠ j → ∀ x v (st : Status μ C R) o s h a m', G i (p.L.get s) m' → Wf m' →
    ViewPart a m' → stK (agMeetGhost X cy rc ap) Inv Post Wt j x v st o s h a →
    stK (agMeetGhost X cy rc ap) Inv Post Wt j x v st o (p.L.set m' s) h a
  /-- a join under the right `v.1.1 t = some xt` hands the joined thread's postcondition at index
  `xt` to the joiner, at its view after the join -/
  join : ∀ i x v t f xt r o s h o' s' h' a, v.1.1 t = some xt →
    (Wt i x v (.join t f) o s h ∗ Post t xt r o' s' h') a → Inv i x ((v.1.1.erase t, v.1.2.1, v.1.2.2.1, v.1.2.2.2), v.2) (f r) o s h a
  /-- a wake-up on a condition that holds of the thread's memory turns its blocked assertion into
  its assertion at the control it resumes at -/
  wake : ∀ i x v q c o s h a, q (p.L.get s) = true → Wt i x v (.cond q c) o s h a →
    Inv i x v c o s h a
  /-- every returning step from the thread's assertion ends as `SyncEndOk` allows -/
  ends : ∀ i x v c u o s h l nx s', Wf (p.L.get s) →
    own (S (p.L.get s) ∗ (AgMV.lent ap v.1.2.2.1 v.2 i (uses i x v c) u ∗ Inv i x v c o s h)) (p.L.get s) →
    (p.step i c).run o s = .ret l (.ok nx, s') → SyncEndOk v.1 nx
  /-- both leaves, owed at every view of the groups -/
  ob : ∀ a, syncObligation cy rc (agmFix Inv a) (agmFix Wt a)

variable {p : Prog σ μ ε E C R M} {cy : BarCarry Blk Loc Cell Info}
  {rc : RdvCarry Blk Loc Cell Info} {ap : AgPlan Blk Loc Cell Info}

/-- The component of the rule, at the section's carries and plan. -/
local notation "AMK" => agMeetGhost (σ := σ) (μ := μ) (E := E) (C := C) (R := R) (Blk := Blk)
  (Loc := Loc) (Cell := Cell) (Info := Info) X cy rc ap

namespace AgMSpec



/-- Thread `j`'s assertion in a configuration, at the ghost state `g`; a joined thread holds
nothing. -/
def threadAssn (sp : AgMSpec p X cy rc ap) (po : POrc) (g : (AMK).St) (k : Cfg σ μ E C R)
    (j : Tid) : MProp Blk Loc Cell Info :=
  match k.get j with
  | none => emp
  | some th =>
    if th.joined then emp
    else stK AMK sp.Inv sp.Post sp.Wt j ((AMK).ix g j) ((AMK).view g j)
      th.status (po.thr j) (k.stateOf p th) th.hist

end AgMSpec



/-- **The invariant of the rule for groups meetings close**: the pool invariant at `agMeetGhost`,
whose resources held are the barriers' and rendezvous's and what the groups hold. -/
def AgMInv (sp : AgMSpec p X cy rc ap) (po : POrc) (g : (AMK).St) (k : Cfg σ μ E C R) : Prop :=
  Wf k.mem ∧ JoinedDone k ∧ (AMK).Ok g k ∧
    own (sp.S k.mem ∗ (sepAll (k.thr.map Thr.id) (sp.threadAssn po g k) ∗
      (AMK).Hold g k)) k.mem ∧ k.IdsOk

namespace AgMSpec

/-- Thread `j`'s assertion, for a thread that exists and has not been joined. -/
theorem threadAssn_of {sp : AgMSpec p X cy rc ap} {po : POrc} {g : (AMK).St}
    {k : Cfg σ μ E C R} {j : Tid} {th : Thr σ μ E C R} (h : k.get j = some th)
    (hj : th.joined = false) :
    sp.threadAssn po g k j =
      stK AMK sp.Inv sp.Post sp.Wt j ((AMK).ix g j) ((AMK).view g j) th.status
        (po.thr j) (k.stateOf p th) th.hist := by
  simp [threadAssn, h, hj]

end AgMSpec

/-- **The invariant at the start** of a pool of one thread, of index `x₀`, with no group: its
precondition next to the shared resource. -/
theorem AgMInv.init (sp : AgMSpec p X cy rc ap) (po : POrc) {m : μ} {s₀ : σ} {c₀ : C} (x₀ : X) (hwf : Wf m)
    (h : own (sp.S m ∗ sp.Inv .root x₀ ((Perms.empty, BarView.empty, RdvView.empty, 0), fun _ => AgMTv.none) c₀ (po.thr .root) (p.L.set m s₀) [])
      m) :
    AgMInv sp po ((AMK).start x₀) (Cfg.init (E := E) m s₀ c₀) := by
  refine ⟨hwf, fun j th hj hjt => ?_, (AMK).start_ok x₀ m s₀ c₀, ?_, Cfg.init_idsOk _ _ _⟩
  · have hf : th.joined = false := by
      simp only [Cfg.init, Cfg.get, List.find?_cons, List.find?_nil] at hj
      split at hj <;> cases hj; rfl
    rw [hf] at hjt; cases hjt
  · have hTA : sepAll ((Cfg.init (R := R) (E := E) m s₀ c₀).thr.map Thr.id)
        (sp.threadAssn po ((AMK).start x₀) (Cfg.init m s₀ c₀)) =
        (sp.Inv .root x₀ ((Perms.empty, BarView.empty, RdvView.empty, 0), fun _ => AgMTv.none) c₀ (po.thr .root) (p.L.set m s₀) [] ∗ emp) := by
      simp [sepAll, AgMSpec.threadAssn, Cfg.init, Cfg.get, stK, stOf, Cfg.stateOf,
        (AMK).start_ix, (AMK).start_view] <;> rfl
    rw [hTA, sep_emp, (AMK).start_hold, sep_emp]
    exact h

namespace AgMSpec

/-- The others' assertions, carried to the memory after thread `i`'s step by stability, and to a
ghost state that agrees with the old one on them. -/
theorem others_conv (sp : AgMSpec p X cy rc ap) (po : POrc) {g g' : (AMK).St}
    {k k' : Cfg σ μ E C R} {i : Tid} {ts : List Tid} (hg : sp.G i k.mem k'.mem) (hwf : Wf k'.mem)
    (hsame : ∀ j ∈ ts, j ≠ i → k'.get j = k.get j)
    (hgh : ∀ j ∈ ts, j ≠ i → (AMK).ix g' j = (AMK).ix g j ∧
      (AMK).view g' j = (AMK).view g j) :
    ∀ a, ViewPart a k'.mem → sepAll ts (upd (sp.threadAssn po g k) i emp) a →
      sepAll ts (upd (sp.threadAssn po g' k') i emp) a := by
  refine sepAll_conv fun j hj a ha hA => ?_
  by_cases hij : j = i
  · subst hij; simpa using hA
  rw [upd_ne _ _ hij] at hA ⊢
  obtain ⟨hx, hP⟩ := hgh j hj hij
  unfold threadAssn at hA ⊢
  rw [hsame j hj hij, hx, hP]
  cases hth : k.get j with
  | none => rw [hth] at hA; exact hA
  | some th =>
    rw [hth] at hA
    dsimp only at hA ⊢
    by_cases hjt : th.joined = true
    · simpa [hjt] using hA
    · simp only [hjt, ite_false, Bool.false_eq_true] at hA ⊢
      have := sp.stable i j (Ne.symm hij) ((AMK).ix g j) ((AMK).view g j) th.status
        (po.thr j) (k.stateOf p th) th.hist a k'.mem
        (by simp only [Cfg.stateOf, p.L.get_set]; exact hg) hwf ha hA
      simpa only [Cfg.stateOf, p.L.set_set] using this

/-- The stepping thread's precondition, with the shared resource; the other threads and the
resources the ghost state holds are the frame. -/
theorem pre (sp : AgMSpec p X cy rc ap) {po : POrc} {g : (AMK).St} {k : Cfg σ μ E C R} {i : Tid}
    {th : Thr σ μ E C R} {c : C} (hk : AgMInv sp po g k) (hth : k.get i = some th)
    (hst : th.status = .run c) :
    Wf (p.L.get (k.stateOf p th)) ∧ own ((sepAll (k.thr.map Thr.id)
      (upd (sp.threadAssn po g k) i emp) ∗ (AMK).Hold g k) ∗ withS p.L sp.S
        (sp.Inv i ((AMK).ix g i) ((AMK).view g i) c) (po.thr i) (k.stateOf p th)
          th.hist)
        (p.L.get (k.stateOf p th)) := by
  obtain ⟨hwf, hjd, -, hown, hok⟩ := hk
  have hthj : th.joined = false := joined_false hjd hth (by rw [hst]; intro r h; cases h)
  have hget : p.L.get (k.stateOf p th) = k.mem := p.L.get_set _ _
  rw [sepAll_pick _ (Cfg.mem_ids_of_get hth) hok.nodup, threadAssn_of hth hthj, hst] at hown
  rw [hget]
  refine ⟨hwf, own_congr ?_ hown⟩
  simp only [withS, hget, stK, stOf]
  rw [pinv_pre_eq]

/-- Rearranging the precondition: the borrowed cells beside the thread's assertion. -/
theorem ag_pre_eq (O Kh Ln Rs S I : MProp Blk Loc Cell Info) :
    ((O ∗ (Kh ∗ (Ln ∗ Rs))) ∗ (S ∗ I)) = ((O ∗ (Kh ∗ Rs)) ∗ (S ∗ (Ln ∗ I))) := by ac_rfl

/-- Rearranging the postcondition: what the step gives back beside the rest. -/
theorem ag_post_eq (O Kh Rs S Bk N : MProp Blk Loc Cell Info) :
    ((O ∗ (Kh ∗ Rs)) ∗ (S ∗ (Bk ∗ N))) = ((O ∗ (Kh ∗ (Bk ∗ Rs))) ∗ (S ∗ N)) := by ac_rfl

/-- An existential inside the stepping thread's part comes out. -/
theorem own_sep_sep_exists {Y : Type} {A B : MProp Blk Loc Cell Info}
    {Q : Y → MProp Blk Loc Cell Info} {m : μ} (h : own (A ∗ (B ∗ fun r => ∃ y, Q y r)) m) :
    ∃ y, own (A ∗ (B ∗ Q y)) m := by
  obtain ⟨b, c, hj, a₁, a₂, hb, hA, b₁, b₂, hb₂, hB, y, hQ⟩ := h
  exact ⟨y, b, c, hj, a₁, a₂, hb, hA, b₁, b₂, hb₂, hB, hQ⟩


end AgMSpec

open AgMSpec in
/-- **One move keeps the invariant of the rule for groups meetings close**, at a ghost state that keeps the indices of
the threads there were. A running thread's step: the cells of the group it uses come out of what
the ghost state holds and are lent to its triple, beside the shared resource; what it gives back
is what the ghost state holds after its act (`AgMG.act`), the other threads' views stay; then the
move goes on as the pool logic's (`PInv.step`), at the ghost state after the act. Every other move
is the combined component's, the groups unchanged. -/
theorem AgMInv.step (sp : AgMSpec p X cy rc ap) {po : POrc} {g : (AMK).St}
    {k k' : Cfg σ μ E C R} {i : Tid} {l : List (Ev E M)} (hk : AgMInv sp po g k)
    (hs : MoveOk p po k i l k') :
    ∃ g' : (AMK).St, AgMInv sp po g' k' ∧
      ∀ j ∈ k.thr.map Thr.id, (AMK).ix g' j = (AMK).ix g j := by
  have hok' : k'.IdsOk := hs.cases.idsOk hk.2.2.2.2
  cases hs.cases with
  | @step th c l₁ nx s' hth hst hr hf =>
    have hpre := sp.pre hk hth hst
    obtain ⟨hwf, hjd, hgo, -, hok⟩ := hk
    have hid := Cfg.get_id hth
    have hi := Cfg.mem_ids_of_get hth
    have hthm := Cfg.get_mem hth
    have hthj : th.joined = false := joined_false hjd hth (by rw [hst]; intro r h; cases h)
    have hget : p.L.get (k.stateOf p th) = k.mem := p.L.get_set _ _
    -- the group the step uses, lent out of what the ghost state holds
    obtain ⟨u, Rst, hheld, hact⟩ := AgMG.act hgo.2 hgo.1.2.2.1 hth hst
      (sp.uses i ((AMK).ix g i) ((AMK).view g i) c)
    have hpre2 : own ((sepAll (k.thr.map Thr.id) (upd (sp.threadAssn po g k) i emp) ∗
        (syncHeld g.1 k ∗ Rst)) ∗ (sp.S (p.L.get (k.stateOf p th)) ∗
          (AgMV.lent ap ((AMK).view g i).1.2.2.1 ((AMK).view g i).2 i
            (sp.uses i ((AMK).ix g i) ((AMK).view g i) c) u ∗ sp.Inv i ((AMK).ix g i) ((AMK).view g i) c (po.thr i)
              (k.stateOf p th) th.hist))) (p.L.get (k.stateOf p th)) := by
      have := hpre.2
      simp only [withS] at this
      rw [show (AMK).Hold g k = (syncHeld g.1 k ∗ g.2.held) from rfl] at this
      have := own_mono (fun r hr => sep_mono_l (sep_mono (sep_mono fun b hb => hheld b hb)) hr) this
      rw [ag_pre_eq] at this
      exact this
    have hw := (sp.triple i ((AMK).ix g i) ((AMK).view g i) c u
      (sepAll (k.thr.map Thr.id) (upd (sp.threadAssn po g k) i emp) ∗
        (syncHeld g.1 k ∗ Rst))).le_wp (po.thr i) (k.stateOf p th) th.hist ⟨hpre.1, hpre2⟩
    rw [SemM.wp_eq, hr] at hw
    obtain ⟨hwf', hown₀⟩ := hw
    dsimp only at hown₀
    obtain ⟨e, hown₁⟩ := own_sep_sep_exists hown₀
    rw [ag_post_eq] at hown₁
    obtain ⟨b₀, hb₀⟩ : ∃ b, (AgMAct.back ap ((AMK).view g i).1.2.2.1 ((AMK).view g i).2 i
        (sp.uses i ((AMK).ix g i) ((AMK).view g i) c) u e ∗ Rst) b :=
      own_elim hown₁ fun _ hr => sep_elim_left hr fun _ ha => sep_elim_right ha fun _ hb =>
        sep_elim_right hb fun b' hb' => ⟨b', hb'⟩
    obtain ⟨-, hOk', hvi', hvo'⟩ := hact e b₀ hb₀
    -- the ghost state after the act
    obtain ⟨g', hg'⟩ : ∃ g' : (AMK).St, g' =
        (g.1, AgMAct.st ap g.1.2.2.1 g.2 i (sp.uses i ((AMK).ix g i) ((AMK).view g i) c) e) :=
      ⟨_, rfl⟩
    have hgo' : (AMK).Ok g' k := by rw [hg']; exact ⟨hgo.1, hOk'⟩
    have hix : ∀ j, (AMK).ix g' j = (AMK).ix g j := fun _ => by rw [hg']; rfl
    have hvi : (AMK).view g' i = (((AMK).view g i).1,
        AgMAct.view ap ((AMK).view g i).1.2.2.1 ((AMK).view g i).2
          (sp.uses i ((AMK).ix g i) ((AMK).view g i) c) e) := by
      rw [hg']; show (_, _) = (_, _); rw [hvi']; rfl
    have hvo : ∀ j, j ≠ i → (AMK).view g' j = (AMK).view g j := fun j hji => by
      rw [hg']; show (_, _) = (_, _); rw [hvo' j hji]
    have hown'' : own ((sepAll (k.thr.map Thr.id) (upd (sp.threadAssn po g k) i emp) ∗
        (AMK).Hold g' k) ∗ (sp.S (p.L.get s') ∗
          nxK AMK p.L sp.Inv sp.Post sp.Wt i ((AMK).ix g i) ((AMK).view g' i) nx
            (po.thr i) s' (th.hist ++ l₁))) (p.L.get s') := by
      rw [hvi, hg']
      exact own_mono (fun r hr => sep_mono_l (sep_mono (sep_mono fun b hb => (hact e b hb).1)) hr)
        hown₁
    clear hown₀ hown₁ hvi' hvo' hOk' hact hheld
    have hpre' := own_weaken (own_congr (sep_comm _ _) hpre2)
    have hg : sp.G i k.mem (p.L.get s') := by
      have := sp.guar i ((AMK).ix g i) ((AMK).view g i) c u (po.thr i) (k.stateOf p th)
        th.hist l₁ nx s' hpre.1 hpre' hr
      rwa [hget] at this
    have hend : (AMK).EndOk ((AMK).ix g' i) ((AMK).view g' i) nx := by
      have hix' : (AMK).ix g' i = (AMK).ix g i := by rw [hg']; rfl
      rw [hvi, hix']
      exact sp.ends i ((AMK).ix g i) ((AMK).view g i) c u (po.thr i) (k.stateOf p th) th.hist
        l₁ nx s' hpre.1 hpre' hr
    have hmem : (k.after p i th l₁ s' nx).mem = p.L.get s' := rfl
    have hbars : (k.after p i th l₁ s' nx).bars = k.bars := rfl
    have hself : (k.after p i th l₁ s' nx).get i =
        some { th with kids := nx.kids th.kids, st := s', hist := th.hist ++ l₁,
                       status := nx.status th.next } := by
      rw [Cfg.get_after p k hth, ite_eq_left rfl]
    have hview : (k.after p i th l₁ s' nx).stateOf p
        { th with kids := nx.kids th.kids, st := s', hist := th.hist ++ l₁,
                  status := nx.status th.next } = s' := by
      simp only [Cfg.stateOf, hmem, p.L.set_get]
    have hjd' := after_joinedDone p l₁ s' nx hjd hth hthj
    have hother : ∀ j ∈ k.thr.map Thr.id, j ≠ i → (k.after p i th l₁ s' nx).get j = k.get j := by
      intro j hj hji
      rw [Cfg.get_after p k hth, ite_eq_right hji]
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hj
      obtain ⟨w, hw'⟩ := Cfg.has_iff.mp (Cfg.get_isSome_of_mem hv)
      rw [hw']; rfl
    have hgh0 : ∀ j ∈ k.thr.map Thr.id, j ≠ i →
        (AMK).ix g' j = (AMK).ix g j ∧ (AMK).view g' j = (AMK).view g j :=
      fun j _ hji => ⟨hix j, hvo j hji⟩
    rw [← hix i] at hown''
    by_cases hch : nx.child (E := E) th.next = []
    · -- no spawn: the ghost state is the one after the act
      have hids : (k.after p i th l₁ s' nx).thr.map Thr.id = k.thr.map Thr.id := by
        simp only [Cfg.after, Cfg.save, hch, List.append_nil]
        exact Cfg.ids_upd _ (by simpa using hid)
      have hconv := own_frame_conv (R' := sepAll (k.thr.map Thr.id)
          (upd (sp.threadAssn po g' (k.after p i th l₁ s' nx)) i emp) ∗
            (AMK).Hold g' (k.after p i th l₁ s' nx))
        (fun a ha h => by
          rw [(AMK).hold_bars g' k _ hbars]
          exact sep_conv (AgMSpec.others_conv sp po (g := g) (g' := g') (k' := k.after p i th l₁ s' nx) hg
            (by rw [hmem]; exact hwf') hother hgh0) (fun _ _ h => h) a ha h)
        hown''
      have hTi : sp.threadAssn po g' (k.after p i th l₁ s' nx) i =
          stK AMK sp.Inv sp.Post sp.Wt i ((AMK).ix g' i) ((AMK).view g' i)
            (nx.status th.next) (po.thr i) s' (th.hist ++ l₁) := by
        rw [AgMSpec.threadAssn_of hself hthj, hview]
      refine ⟨g', ⟨hwf', hjd', (AMK).ok_step p po g' k i th c l₁ nx s' hgo' hjd hok hth hst hr
        hf hch hend, ?_, hok'⟩, fun j _ => hix j⟩
      have hnx := nxK_eq_stK (K := AMK) (L := p.L) (Inv := sp.Inv) (Post := sp.Post)
        (Wt := sp.Wt) (i := i) (x := (AMK).ix g' i) (v := (AMK).view g' i) th.next hch
      rw [hnx] at hconv
      rw [hmem, hids, sepAll_pick _ hi hok.nodup, hTi]
      exact own_congr (pinv_post_eq _ _ _ _) hconv
    · -- a spawn: the child gets the index and the view the step chose, the parent its view
      cases nx with
      | cont _ => simp [Next.child] at hch
      | done _ => simp [Next.child] at hch
      | block _ => simp [Next.child] at hch
      | spawn c₀ s₀ f kd =>
        clear hch
        -- an unordered spawn's child holds the empty resource: the form of an ordered one
        replace hown'' : own ((sepAll (k.thr.map Thr.id) (upd (sp.threadAssn po g k) i emp) ∗
            (AMK).Hold g' k) ∗ (sp.S (p.L.get s') ∗ fun a => ∀ n o', n ≠ i →
              (AMK).Fresh i ((AMK).view g' i) n → ∃ (x' : X) (q : (AMK).Gift),
                (AMK).GiftOk ((AMK).view g' i) q ∧
                (sp.Inv i ((AMK).ix g' i) ((AMK).parent ((AMK).view g' i) n x' q)
                  (f n) (po.thr i) s' (th.hist ++ l₁) ∗
                sp.Inv n x' ((AMK).child q) c₀ o' (p.L.set (p.L.get s') s₀) []) a))
            (p.L.get s') := by
          cases kd
          · exact hown''
          · refine own_mono (sep_mono (sep_mono fun a ha n o' hn hf => ?_)) hown''
            obtain ⟨x', q, hq, h1, h2⟩ := ha n o' hn hf
            exact ⟨x', q, hq, a, Res.emp, (Res.Join.emp_left_iff.2 rfl).comm, h1, h2⟩
        have hfresh : k.get th.next = none := hok.fresh hthm
        have hni : th.next ≠ i := by rw [← hid]; exact Tid.child_ne_self _ _
        have hfreeP : (AMK).Fresh i ((AMK).view g' i) th.next :=
          (AMK).fresh g' k i th c hgo' hth hst hfresh
        have hown3 := own_mono (sep_mono (sep_mono fun a ha =>
          ha th.next (po.thr th.next) hni hfreeP)) hown''
        have hown4 : own ((sepAll (k.thr.map Thr.id) (upd (sp.threadAssn po g k) i emp) ∗
            (AMK).Hold g' k) ∗
            fun r => ∃ xq : X × (AMK).Gift, (AMK).GiftOk ((AMK).view g' i) xq.2 ∧
              (sp.S (p.L.get s') ∗
              (sp.Inv i ((AMK).ix g' i) ((AMK).parent ((AMK).view g' i) th.next
                xq.1 xq.2) (f th.next) (po.thr i) s' (th.hist ++ l₁) ∗
              sp.Inv th.next xq.1 ((AMK).child xq.2) c₀ (po.thr th.next)
                (p.L.set (p.L.get s') s₀) [])) r) (p.L.get s') :=
          own_mono (sep_mono fun r ⟨a, b, hab, hS, x', q, hq, hx'⟩ =>
            ⟨(x', q), hq, a, b, hab, hS, hx'⟩) hown3
        obtain ⟨⟨x', q⟩, hown5⟩ := own_sep_exists hown4
        have hq : (AMK).GiftOk ((AMK).view g' i) q :=
          own_elim hown5 fun _ hr => sep_elim_right hr fun _ hb => hb.1
        replace hown5 := own_mono (sep_mono fun _ hb => hb.2) hown5
        obtain ⟨hvi2, hvn, hvo2⟩ := (AMK).view_spawn g' k i th c x' q hgo' hth hst hfresh hq
        have hnotin : th.next ∉ k.thr.map Thr.id := fun h => by
          obtain ⟨v, hv, hvn⟩ := List.mem_map.mp h
          have := Cfg.get_isSome_of_mem hv
          rw [hvn] at this
          simp [Cfg.has, hfresh] at this
        have hids : (k.after p i th l₁ s' (.spawn c₀ s₀ f kd)).thr.map Thr.id =
            k.thr.map Thr.id ++ [th.next] := by
          simp only [Cfg.after, Cfg.save, Next.child, List.map_append, List.map_cons, List.map_nil]
          rw [Cfg.ids_upd _ (by simpa using hid)]
        have hixo : ∀ j, j ≠ th.next →
            (AMK).ix ((AMK).spawn g' i th.next x' q) j = (AMK).ix g j :=
          fun j hj => by rw [(AMK).ix_spawn, ite_eq_right hj, hix j]
        have hgh : ∀ j ∈ k.thr.map Thr.id, j ≠ i →
            (AMK).ix ((AMK).spawn g' i th.next x' q) j = (AMK).ix g j ∧
              (AMK).view ((AMK).spawn g' i th.next x' q) j = (AMK).view g j :=
          fun j hj hji =>
            have hjn : j ≠ th.next := fun h => hnotin (h ▸ hj)
            ⟨hixo j hjn, (hvo2 j hji hjn).trans (hvo j hji)⟩
        have hconv := own_frame_conv (R' := sepAll (k.thr.map Thr.id)
            (upd (sp.threadAssn po ((AMK).spawn g' i th.next x' q)
              (k.after p i th l₁ s' (.spawn c₀ s₀ f kd))) i emp) ∗
              (AMK).Hold ((AMK).spawn g' i th.next x' q)
                (k.after p i th l₁ s' (.spawn c₀ s₀ f kd)))
          (fun a ha h => by
            rw [(AMK).hold_spawn, (AMK).hold_bars g' k _ hbars]
            exact sep_conv (AgMSpec.others_conv sp po (g := g) (g' := (AMK).spawn g' i th.next x' q)
              (k' := k.after p i th l₁ s' (.spawn c₀ s₀ f kd)) hg (by rw [hmem]; exact hwf')
              hother hgh) (fun _ _ h => h) a ha h) hown5
        have hTi : sp.threadAssn po ((AMK).spawn g' i th.next x' q)
            (k.after p i th l₁ s' (.spawn c₀ s₀ f kd)) i =
            sp.Inv i ((AMK).ix g' i) ((AMK).parent ((AMK).view g' i) th.next x' q)
              (f th.next) (po.thr i) s' (th.hist ++ l₁) := by
          rw [AgMSpec.threadAssn_of hself hthj, hview, hvi2, hixo i (Ne.symm hni), hix i]
          rfl
        have hnget : (k.after p i th l₁ s' (.spawn c₀ s₀ f kd)).get th.next =
            some { id := th.next, st := s₀, status := .run c₀ } := by
          rw [Cfg.get_after p k hth, ite_eq_right hni, hfresh]
          simp [Next.child]
        have hTn : sp.threadAssn po ((AMK).spawn g' i th.next x' q)
            (k.after p i th l₁ s' (.spawn c₀ s₀ f kd))
            th.next = sp.Inv th.next x' ((AMK).child q) c₀ (po.thr th.next)
              (p.L.set (p.L.get s') s₀) [] := by
          rw [AgMSpec.threadAssn_of hnget rfl, hvn, (AMK).ix_spawn, ite_eq_left rfl]
          simp [stK, stOf, Cfg.stateOf, hmem]
        have hO : sepAll (k.thr.map Thr.id ++ [th.next])
              (upd (sp.threadAssn po ((AMK).spawn g' i th.next x' q)
              (k.after p i th l₁ s' (.spawn c₀ s₀ f kd))) i emp) =
            (sepAll (k.thr.map Thr.id) (upd (sp.threadAssn po ((AMK).spawn g' i th.next x' q)
              (k.after p i th l₁ s' (.spawn c₀ s₀ f kd))) i emp) ∗
              sp.threadAssn po ((AMK).spawn g' i th.next x' q)
                (k.after p i th l₁ s' (.spawn c₀ s₀ f kd)) th.next) := by
          rw [sepAll_snoc, upd_ne _ _ hni]
        refine ⟨(AMK).spawn g' i th.next x' q, ⟨hwf', hjd',
          (AMK).ok_spawn p po g' k i th c l₁ c₀ s₀ f s' x' q kd hgo' hjd hok hth hst hr hq, ?_,
          hok'⟩, fun j hj => hixo j fun h => hnotin (h ▸ hj)⟩
        rw [hmem, hids, sepAll_pick (i := i) _ (List.mem_append_left _ hi)
          (by rw [← hids]; exact hok'.nodup), hO, hTi, hTn]
        exact own_congr (pinv_spawn_eq _ _ _ _ _) hconv
  | @join th u t f v hth hst hu hus huj =>
    obtain ⟨hwf, hjd, hgo, hown, hok⟩ := hk
    have hit := join_ne hth hst hu hus
    have hti : t ≠ i := Ne.symm hit
    have hi := Cfg.mem_ids_of_get hth
    have ht := Cfg.mem_ids_of_get hu
    have hthj : th.joined = false := joined_false hjd hth (by rw [hst]; intro r h; cases h)
    -- the joiner holds the right to join `t`
    rw [sepAll_pick _ hi hok.nodup, sepAll_pick (upd _ i emp) ht hok.nodup, upd_ne _ _ hti,
      AgMSpec.threadAssn_of hth hthj, AgMSpec.threadAssn_of hu huj, hst, hus] at hown
    obtain ⟨xt, hJ⟩ : ∃ xt, (AMK).Joins ((AMK).view g i) t xt :=
      own_elim hown fun r hr => sep_elim_right hr fun b hb => sep_elim_left hb fun a ha =>
        sep_elim_left ha fun _ h => h.1
    obtain rfl := (AMK).join_ix g k i t xt hgo hJ
    obtain ⟨hvi, hvo⟩ := (AMK).view_join g k i t _ u v hgo hu hus huj hJ
    have hw := Cfg.get_wake k (f v) hth hu hit
    have hids : (k.wake i t th u (f v)).thr.map Thr.id = k.thr.map Thr.id := by
      unfold Cfg.wake
      rw [Cfg.ids_upd _ (by simpa using Cfg.get_id hth),
        Cfg.ids_upd _ (by simpa using Cfg.get_id hu)]
    refine ⟨(AMK).join g i t, ⟨hwf, ?_, (AMK).ok_join g k i th u t f v _ hgo hjd hok hth hst hu hus huj hJ,
      ?_, hok'⟩, fun j _ => by rw [(AMK).ix_join]⟩
    · intro j w hw' hwj
      rw [hw] at hw'
      split at hw'
      · cases hw'; simp [hthj] at hwj
      · split at hw'
        · cases hw'; exact ⟨v, hus⟩
        · exact hjd j w hw' hwj
    · show own (sp.S k.mem ∗ (sepAll _ _ ∗ _)) k.mem
      have hTi : sp.threadAssn po ((AMK).join g i t) (k.wake i t th u (f v)) i =
          sp.Inv i ((AMK).ix g i) ((AMK).joined ((AMK).view g i) t) (f v) (po.thr i) (k.stateOf p th)
            th.hist := by
        simp only [AgMSpec.threadAssn, hw, ite_true, hthj, Bool.false_eq_true, ite_false, stK, stOf,
          Cfg.stateOf, wake_mem, hvi, (AMK).ix_join_apply]
      have hTt : sp.threadAssn po ((AMK).join g i t) (k.wake i t th u (f v)) t = emp := by
        simp [AgMSpec.threadAssn, hw, hti]
      have hrest : sepAll (k.thr.map Thr.id)
          (upd (upd (sp.threadAssn po ((AMK).join g i t) (k.wake i t th u (f v))) i emp) t emp) =
          sepAll (k.thr.map Thr.id) (upd (upd (sp.threadAssn po g k) i emp) t emp) := by
        refine sepAll_congr fun j hj => ?_
        by_cases hji : j = i
        · subst hji; simp [upd, hti.symm]
        · by_cases hjt : j = t
          · subst hjt; simp [upd]
          · simp only [upd, hji, hjt, ite_false]
            simp only [AgMSpec.threadAssn, hw, hji, hjt, ite_false, Cfg.stateOf, wake_mem, hvo j hji hjt,
              (AMK).ix_join_apply]
            try rfl
      rw [hids, sepAll_pick _ hi hok.nodup, sepAll_pick (upd _ i emp) ht hok.nodup, upd_ne _ _ hti,
        hTt, hTi, hrest, (AMK).hold_join, (AMK).hold_bars g k (k.wake i t th u (f v)) rfl]
      refine own_mono (sep_mono fun a ha => ?_) hown
      obtain ⟨b, d, hbd, hb, hd⟩ := ha
      refine ⟨b, d, hbd, ?_, hd⟩
      rw [emp_sep]
      rw [← sep_assoc] at hb
      obtain ⟨x, y, hxy, hx, hy⟩ := hb
      obtain ⟨a₁, a₂, h₁₂, ⟨-, hW⟩, hP⟩ := hx
      exact ⟨x, y, hxy, sp.join i ((AMK).ix g i) ((AMK).view g i) t f ((AMK).ix g t) v _ _ _ _ _ _ x hJ
        ⟨a₁, a₂, h₁₂, hW, hP⟩, hy⟩
  | @wake th q c hth hst hq =>
    obtain ⟨hwf, hjd, hgo, hown, hok⟩ := hk
    have hi := Cfg.mem_ids_of_get hth
    have hthj : th.joined = false := joined_false hjd hth (by rw [hst]; intro r h; cases h)
    have hu := Cfg.get_unblock k c hth
    have hids : (k.unblock i th c).thr.map Thr.id = k.thr.map Thr.id :=
      Cfg.ids_upd _ (by simpa using Cfg.get_id hth)
    refine ⟨g, ⟨hwf, fun j u hu' huj => ?_, (AMK).ok_wake g k i th q c hgo hjd hok hth hst hq, ?_,
      hok'⟩, fun _ _ => rfl⟩
    · rw [hu] at hu'
      split at hu'
      · cases hu'; simp [hthj] at huj
      · exact hjd j u hu' huj
    · show own (sp.S k.mem ∗ (sepAll _ _ ∗ _)) k.mem
      have hTi : sp.threadAssn po g (k.unblock i th c) i =
          sp.Inv i ((AMK).ix g i) ((AMK).view g i) c (po.thr i) (k.stateOf p th) th.hist := by
        simp only [AgMSpec.threadAssn, hu, ite_true, hthj, Bool.false_eq_true, ite_false, stK, stOf]
        try rfl
      have hrest : sepAll (k.thr.map Thr.id) (upd (sp.threadAssn po g (k.unblock i th c)) i emp) =
          sepAll (k.thr.map Thr.id) (upd (sp.threadAssn po g k) i emp) := by
        refine sepAll_congr fun j _ => ?_
        by_cases hji : j = i
        · subst hji; simp [upd]
        · simp only [upd, hji, ite_false, AgMSpec.threadAssn, hu]
          try rfl
      rw [sepAll_pick _ hi hok.nodup, AgMSpec.threadAssn_of hth hthj, hst] at hown
      rw [hids, sepAll_pick _ hi hok.nodup, hTi, hrest, (AMK).hold_bars g k (k.unblock i th c) rfl]
      refine own_mono (sep_mono fun a ha => ?_) hown
      obtain ⟨b, d, hbd, hb, hd⟩ := ha
      obtain ⟨x, y, hxy, hx, hy⟩ := hb
      exact ⟨b, d, hbd, ⟨x, y, hxy, sp.wake i ((AMK).ix g i) ((AMK).view g i) q c _ _ _ x
        (by simp only [Cfg.stateOf, p.L.get_set]; exact hq) hx, hy⟩, hd⟩
  | @bar th r _ _ hth hst hb =>
    obtain ⟨hwf, hjd, hgo, hown, hok⟩ := hk
    have hi := Cfg.mem_ids_of_get hth
    have hthj : th.joined = false := joined_false hjd hth (by rw [hst]; intro r h; cases h)
    obtain ⟨hmem, hids, hoth, th', hth', hst', hhist, hj'⟩ := Cfg.barMove_keeps hth hb
    have hth'j : th'.joined = false := hj'.trans hthj
    rw [sepAll_pick _ hi hok.nodup, AgMSpec.threadAssn_of hth hthj, hst, pinv_pick_eq] at hown
    obtain ⟨b, d, hv, b₁, b₂, hj₁₂, hSO, hAH⟩ := hown
    obtain ⟨g', hgo', hix, hvo, hAH'⟩ := (AMK).bar_step sp.Inv sp.Post sp.Wt sp.ob g k k' i th r l
      hgo hjd hok hth hst hb th' hth' (po.thr i) (k.stateOf p th) th.hist b₂ hAH
    have hstate : k'.stateOf p th' = k.stateOf p th := by
      simp only [Cfg.stateOf, hmem, hst']
    have hTi : sp.threadAssn po g' k' i = stOf (AMK).Joins (AMK).detached (AMK).ReqA sp.Inv sp.Post sp.Wt i
        ((AMK).ix g i)
        ((AMK).view g' i) th'.status (po.thr i) (k.stateOf p th) th.hist := by
      rw [AgMSpec.threadAssn_of hth' hth'j, hstate, hhist, hix]
    have hrest : sepAll (k.thr.map Thr.id) (upd (sp.threadAssn po g' k') i emp) =
        sepAll (k.thr.map Thr.id) (upd (sp.threadAssn po g k) i emp) := by
      refine sepAll_congr fun j _ => ?_
      by_cases hji : j = i
      · subst hji; simp [upd]
      · simp only [upd, hji, ite_false, AgMSpec.threadAssn, hoth j hji, congrFun hix j, hvo j hji,
          Cfg.stateOf, hmem]
        try rfl
    refine ⟨g', ⟨by rw [hmem]; exact hwf, fun j u hu huj => ?_, hgo', ?_, hok'⟩,
      fun j _ => by rw [hix]⟩
    · by_cases hji : j = i
      · subst hji; rw [hth'] at hu; cases hu; rw [hth'j] at huj; cases huj
      · rw [hoth j hji] at hu; exact hjd j u hu huj
    · rw [hmem, hids, sepAll_pick _ hi hok.nodup, hTi, hrest, pinv_pick_eq]
      exact ⟨b, d, hv, b₁, b₂, hj₁₂, hSO, hAH'⟩
  | @detach th u t c hth hst hu huj hud =>
    obtain ⟨hwf, hjd, hgo, hown, hok⟩ := hk
    have hi := Cfg.mem_ids_of_get hth
    have hthj : th.joined = false := joined_false hjd hth (by rw [hst]; intro r h; cases h)
    -- the detacher holds the right to join `t`
    rw [sepAll_pick _ hi hok.nodup, AgMSpec.threadAssn_of hth hthj, hst] at hown
    obtain ⟨xt, hJ⟩ : ∃ xt, (AMK).Joins ((AMK).view g i) t xt :=
      own_elim hown fun r hr => sep_elim_right hr fun b hb => sep_elim_left hb fun a ha =>
        sep_elim_left ha fun _ h => h.1
    obtain ⟨hti, -⟩ := (AMK).join_live g k i t xt hgo (Cfg.has_of_get hth) hJ
    obtain ⟨hvi, hvo⟩ := (AMK).view_detach g k i t _ hgo hJ
    have hget := Cfg.get_detachT_ne k c hth hu hti
    have hids : (k.detachT i t th u c).thr.map Thr.id = k.thr.map Thr.id :=
      Cfg.ids_detachT _ _ hth hu
    refine ⟨(AMK).detach g i t, ⟨by rw [Cfg.detachT_mem]; exact hwf, ?_,
      (AMK).ok_detach g k i th u t c xt hgo hjd hok hth hst hu huj hud hJ, ?_, hok'⟩,
      fun j _ => by rw [(AMK).ix_detach]⟩
    · intro j w hw' hwj
      rw [hget] at hw'
      split at hw'
      · cases hw'; simp [hthj] at hwj
      · split at hw'
        · cases hw'; exact hjd t u hu hwj
        · exact hjd j w hw' hwj
    · show own (sp.S (k.detachT i t th u c).mem ∗ (sepAll _ _ ∗ _)) (k.detachT i t th u c).mem
      have hTi : sp.threadAssn po ((AMK).detach g i t) (k.detachT i t th u c) i =
          sp.Inv i ((AMK).ix g i) ((AMK).detached ((AMK).view g i) t) c (po.thr i) (k.stateOf p th)
            th.hist := by
        simp only [AgMSpec.threadAssn, hget, ite_true, hthj, Bool.false_eq_true, ite_false, stK, stOf,
          Cfg.stateOf, Cfg.detachT_mem, hvi, (AMK).ix_detach_apply]
      have hrest : sepAll (k.thr.map Thr.id)
          (upd (sp.threadAssn po ((AMK).detach g i t) (k.detachT i t th u c)) i emp) =
          sepAll (k.thr.map Thr.id) (upd (sp.threadAssn po g k) i emp) := by
        refine sepAll_congr fun j _ => ?_
        by_cases hji : j = i
        · subst hji; simp [upd]
        · by_cases hjt : j = t
          · subst hjt
            simp only [upd, hji, ite_false, AgMSpec.threadAssn, hget, ite_true, hu, Cfg.stateOf,
              Cfg.detachT_mem, hvo j hji, (AMK).ix_detach_apply]
            try rfl
          · simp only [upd, hji, hjt, ite_false, AgMSpec.threadAssn, hget, Cfg.stateOf, Cfg.detachT_mem,
              hvo j hji, (AMK).ix_detach_apply]
            try rfl
      rw [Cfg.detachT_mem, hids, sepAll_pick _ hi hok.nodup, hTi, hrest, (AMK).hold_detach,
        (AMK).hold_bars g k (k.detachT i t th u c) (Cfg.detachT_bars _ _ _ _ _ _)]
      refine own_mono (sep_mono fun a ha => ?_) hown
      obtain ⟨b, d, hbd, hb, hd⟩ := ha
      obtain ⟨x, y, hxy, hx, hy⟩ := hb
      exact ⟨b, d, hbd, ⟨x, y, hxy, hx.2, hy⟩, hd⟩


/-- **Adequacy of the rule for groups meetings close**: from a configuration where its invariant holds under the pool
oracle `po`, it holds at every configuration reached by any interleaving under `po`, at a ghost
state that keeps the indices of the threads of the start. -/
theorem AgMSpec.adequacy (sp : AgMSpec p X cy rc ap) {po : POrc} {g₀ : (AMK).St}
    {k₀ k : Cfg σ μ E C R} {l : List (Ev E M)} (h₀ : AgMInv sp po g₀ k₀) (hr : Reach p po k₀ l k) :
    ∃ g, AgMInv sp po g k ∧ ∀ j ∈ k₀.thr.map Thr.id, (AMK).ix g j = (AMK).ix g₀ j := by
  induction hr with
  | refl => exact ⟨g₀, h₀, fun _ _ => rfl⟩
  | tail hr' hs ih =>
    obtain ⟨g, hg, hix⟩ := ih
    obtain ⟨g', hg', hix'⟩ := AgMInv.step sp hg hs
    exact ⟨g', hg', fun j hj => (hix' j (hr'.ids_mono hj)).trans (hix j hj)⟩

/-- **A finished thread satisfies its postcondition** in every configuration reached, until it is
joined, at its index: the start's for a thread of the start. -/
theorem AgMSpec.adequacy_done (sp : AgMSpec p X cy rc ap) {po : POrc} {g₀ : (AMK).St}
    {k₀ k : Cfg σ μ E C R} {l : List (Ev E M)} (h₀ : AgMInv sp po g₀ k₀) (hr : Reach p po k₀ l k)
    {j : Tid} {th : Thr σ μ E C R} {v : R} (hth : k.get j = some th) (hd : th.status = .done v)
    (hj : th.joined = false) :
    ∃ x, (j ∈ k₀.thr.map Thr.id → x = (AMK).ix g₀ j) ∧
      own (sp.Post j x v (po.thr j) (k.stateOf p th) th.hist) k.mem := by
  obtain ⟨g, ⟨-, -, -, hown, hok⟩, hix⟩ := sp.adequacy h₀ hr
  rw [sepAll_pick _ (Cfg.mem_ids_of_get hth) hok.nodup, AgMSpec.threadAssn_of hth hj, hd,
    pinv_out_eq] at hown
  exact ⟨(AMK).ix g j, hix j, own_weaken hown⟩

/-- **No barrier or rendezvous fault from a configuration satisfying the invariant**: the combined component's moves
do not fault from a request assertion, read at the thread's view of the groups. -/
theorem AgMInv.no_bar_fault (sp : AgMSpec p X cy rc ap) {po : POrc} {g : (AMK).St}
    {k k' : Cfg σ μ E C R} (hk : AgMInv sp po g k) {i b : Tid} {why : BarFail}
    {l : List (Ev E M)} (he : MoveFault p po k i l (.bar b why) k') : False := by
  obtain ⟨th, r, hth, hst, hb, -, -⟩ := he.bar
  obtain ⟨-, hjd, hgo, hown, hok⟩ := hk
  have hthj : th.joined = false := joined_false hjd hth (by rw [hst]; intro r h; cases h)
  rw [sepAll_pick _ (Cfg.mem_ids_of_get hth) hok.nodup, AgMSpec.threadAssn_of hth hthj, hst]
    at hown
  exact (AMK).bar_fault sp.Inv sp.Wt sp.ob g k k' i th r l b why (po.thr i) (k.stateOf p th)
    th.hist hgo hjd hok hth hst (own_elim hown fun r hr => sep_elim_right hr fun b' hb' =>
      sep_elim_left hb' fun a ha => sep_elim_left ha fun a' h => ⟨a', h⟩) hb

/-- **No barrier or rendezvous fault is reached** by any interleaving, under the rule for groups meetings close: at
the barriers' and rendezvous's component (`syncGhost`), a program whose threads also write one value
to shared cells keeps the combined logic's guarantee. -/
theorem AgMSpec.no_bar_fault (sp : AgMSpec p X cy rc ap) {po : POrc} {g₀ : (AMK).St}
    {k₀ k k' : Cfg σ μ E C R} {l l' : List (Ev E M)} (h₀ : AgMInv sp po g₀ k₀)
    (hr : Reach p po k₀ l k) {i b : Tid} {why : BarFail}
    (he : MoveFault p po k i l' (.bar b why) k') : False := by
  obtain ⟨g, hk, -⟩ := sp.adequacy h₀ hr
  exact hk.no_bar_fault sp he

/-- The stepping thread's precondition with what its step borrows: the cells of the group it uses
come out of what the ghost state holds (`AgMG.act`), beside the shared resource and its assertion;
the other threads, the barriers' and rendezvous's resources and the rest of the groups' cells are the frame. -/
theorem AgMInv.pre_lent (sp : AgMSpec p X cy rc ap) {po : POrc} {g : (AMK).St}
    {k : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R} {c : C} (hk : AgMInv sp po g k)
    (hth : k.get i = some th) (hst : th.status = .run c) :
    ∃ (u : Option (Loc → Cell)) (Rst : MProp Blk Loc Cell Info),
      Wf (p.L.get (k.stateOf p th)) ∧ own ((sepAll (k.thr.map Thr.id)
        (upd (sp.threadAssn po g k) i emp) ∗ (syncHeld g.1 k ∗ Rst)) ∗
          (sp.S (p.L.get (k.stateOf p th)) ∗ (AgMV.lent ap ((AMK).view g i).1.2.2.1
            ((AMK).view g i).2 i (sp.uses i ((AMK).ix g i) ((AMK).view g i) c) u ∗
              sp.Inv i ((AMK).ix g i) ((AMK).view g i) c (po.thr i)
                (k.stateOf p th) th.hist))) (p.L.get (k.stateOf p th)) := by
  have hpre := sp.pre hk hth hst
  obtain ⟨u, Rst, hheld, -⟩ := AgMG.act hk.2.2.1.2 hk.2.2.1.1.2.2.1 hth hst
    (sp.uses i ((AMK).ix g i) ((AMK).view g i) c)
  refine ⟨u, Rst, hpre.1, ?_⟩
  have := hpre.2
  simp only [withS] at this
  rw [show (AMK).Hold g k = (syncHeld g.1 k ∗ g.2.held) from rfl] at this
  have := own_mono (fun r hr => sep_mono_l (sep_mono (sep_mono fun b hb => hheld b hb)) hr) this
  rw [AgMSpec.ag_pre_eq] at this
  exact this

/-- **Safety of the rule for groups meetings close**: a thread error reached by any interleaving satisfies the erring
thread's error assertion for the step it took, at a ghost state at which the configuration it erred
in satisfies the invariant. -/
theorem AgMSpec.safety (sp : AgMSpec p X cy rc ap) {po : POrc} {g₀ : (AMK).St}
    {k₀ k k' : Cfg σ μ E C R} {l l' : List (Ev E M)} (h₀ : AgMInv sp po g₀ k₀)
    (hr : Reach p po k₀ l k) {i : Tid} {e : ε} (he : MoveFault p po k i l' (.err e) k') :
    ∃ (g : (AMK).St) (th : Thr σ μ E C R) (c : C) (lt : List E) (s : σ)
      (b : Res Blk Loc Cell Info),
      AgMInv sp po g k ∧ k.get i = some th ∧ th.status = .run c ∧
      (p.step i c).run (po.thr i) (k.stateOf p th) = .ret lt (.error e, s) ∧
      sp.QE i ((AMK).ix g i) ((AMK).view g i) c e s (th.hist ++ lt) b := by
  obtain ⟨g, hk, -⟩ := sp.adequacy h₀ hr
  obtain ⟨th, c, l₁, s', hth, hst, hrun⟩ := he.err
  obtain ⟨u, Rst, hwf, hpre⟩ := hk.pre_lent sp hth hst
  have hw := (sp.triple i ((AMK).ix g i) ((AMK).view g i) c u
    (sepAll (k.thr.map Thr.id) (upd (sp.threadAssn po g k) i emp) ∗ (syncHeld g.1 k ∗ Rst))).le_wp
    (po.thr i) (k.stateOf p th) th.hist ⟨hwf, hpre⟩
  rw [SemM.wp_eq, hrun] at hw
  obtain ⟨-, hown''⟩ := hw
  rw [sep_comm] at hown''
  obtain ⟨b, -, -, hb⟩ := own_weaken hown''
  exact ⟨g, th, c, l₁, s', b, hk, hth, hst, hrun, hb⟩

/-- **A thread blocked on a join or a detach of `t` holds the right to join `t`**, in a
configuration satisfying the invariant of the rule for groups meetings close. -/
theorem AgMInv.wait_right (sp : AgMSpec p X cy rc ap) {po : POrc} {g : (AMK).St}
    {k : Cfg σ μ E C R} (hk : AgMInv sp po g k) {i t : Tid} {th : Thr σ μ E C R}
    (hth : k.get i = some th)
    (hw : (∃ f, th.status = .blocked (.join t f)) ∨ ∃ c, th.status = .blocked (.detach t c)) :
    ∃ xt, (AMK).Joins ((AMK).view g i) t xt := by
  obtain ⟨-, hjd, -, hown, hok⟩ := hk
  have hthj : th.joined = false := joined_false hjd hth (by
    rcases hw with ⟨_, hst⟩ | ⟨_, hst⟩ <;> rw [hst] <;> intro r h <;> cases h)
  rw [sepAll_pick _ (Cfg.mem_ids_of_get hth) hok.nodup, AgMSpec.threadAssn_of hth hthj] at hown
  rcases hw with ⟨_, hst⟩ | ⟨_, hst⟩ <;> rw [hst] at hown <;>
  exact own_elim hown fun r hr => sep_elim_right hr fun b hb => sep_elim_left hb fun a ha =>
    sep_elim_left ha fun _ h => h.1

/-- **No join fault from a configuration satisfying the invariant** of the rule for groups meetings close: a step
blocks on a join only under the right to join, and the right is for another thread, existing and
neither joined nor detached, and one thread's at most. -/
theorem AgMInv.no_join_fault (sp : AgMSpec p X cy rc ap) {po : POrc} {g : (AMK).St}
    {k k' : Cfg σ μ E C R} (hk : AgMInv sp po g k) {i t : Tid} {why : JoinFail}
    {l : List (Ev E M)} (he : MoveFault p po k i l (.join t why) k') : False := by
  rcases he.join with ⟨th, c, l₁, s', f, hth, hst, hrun, hbad, -, -⟩ | ⟨th, hth, hw, hjt, -⟩
  · -- the step's postcondition holds the right to join `t`
    obtain ⟨u, Rst, hwf, hpre⟩ := hk.pre_lent sp hth hst
    have hw := (sp.triple i ((AMK).ix g i) ((AMK).view g i) c u
      (sepAll (k.thr.map Thr.id) (upd (sp.threadAssn po g k) i emp) ∗
        (syncHeld g.1 k ∗ Rst))).le_wp (po.thr i) (k.stateOf p th) th.hist ⟨hwf, hpre⟩
    rw [SemM.wp_eq, hrun] at hw
    obtain ⟨-, hown⟩ := hw
    obtain ⟨xt, hxt⟩ : ∃ xt, (AMK).Joins ((AMK).view g i) t xt :=
      own_elim hown fun r hr => sep_elim_right hr fun b hb => sep_elim_right hb fun a ha => by
        obtain ⟨e, a₁, a₂, -, -, h₂⟩ := ha
        exact h₂.1
    obtain ⟨htu, -⟩ := (AMK).join_live g k i t xt hk.2.2.1 (Cfg.has_of_get hth) hxt
    exact htu hbad
  · -- the blocked thread's assertion holds the right to join `t`, at a join or a detach
    obtain ⟨xt, hxt⟩ := hk.wait_right sp hth hw
    obtain ⟨-, u, hu, huj, hud⟩ := (AMK).join_live g k i t xt hk.2.2.1 (Cfg.has_of_get hth)
      hxt
    rcases hjt with ⟨hn, -⟩ | ⟨u', hu', hj', -⟩ | ⟨u', hu', hd', -⟩ | ⟨-, -, -, -, hp, -⟩
    · rw [hu] at hn; cases hn
    · rw [hu] at hu'; cases hu'; rw [hj'] at huj; cases huj
    · rw [hu] at hu'; cases hu'; rw [hd'] at hud; cases hud
    · -- two threads wait to join `t`, each with the right to join it, which is one thread's
      obtain ⟨a, b, ua, ub, hab, hua, hub, hja, hjb⟩ := Cfg.joinPending_iff.mp hp
      have hright : ∀ (j : Tid) (v : Thr σ μ E C R), k.get j = some v →
          v.status.joins t = true → ∃ x, (AMK).Joins ((AMK).view g j) t x := by
        intro j v hv hj
        refine hk.wait_right sp hv (.inl ?_)
        cases hs : v.status with
        | blocked w =>
          cases w with
          | join t' f =>
            rw [hs] at hj
            simp only [Status.joins, beq_iff_eq] at hj
            exact ⟨f, by rw [hj]⟩
          | _ => rw [hs] at hj; simp [Status.joins] at hj
        | _ => rw [hs] at hj; simp [Status.joins] at hj
      obtain ⟨xa, hxa⟩ := hright a ua hua hja
      obtain ⟨xb, hxb⟩ := hright b ub hub hjb
      exact hab ((AMK).join_one g k a b t xa xb hk.2.2.1 hxa hxb)

/-- **No join fault is reached** by any interleaving, under the rule for groups meetings close. -/
theorem AgMSpec.no_join_fault (sp : AgMSpec p X cy rc ap) {po : POrc} {g₀ : (AMK).St}
    {k₀ k k' : Cfg σ μ E C R} {l l' : List (Ev E M)} (h₀ : AgMInv sp po g₀ k₀)
    (hr : Reach p po k₀ l k) {i t : Tid} {why : JoinFail}
    (he : MoveFault p po k i l' (.join t why) k') : False := by
  obtain ⟨g, hk, -⟩ := sp.adequacy h₀ hr
  exact hk.no_join_fault sp he

/-- **Safety by kind** under the rule for groups meetings close: under `kindQE` for the program's
classifier (`Prog.kind`), a thread error reached by any interleaving has an allowed kind. -/
theorem AgMSpec.safety_kind (sp : AgMSpec p X cy rc ap) {tp : SEAssn Blk Loc Cell Info ε σ E}
    (hQE : ∀ i x v c, sp.QE i x v c = kindQE p.kind tp) {po : POrc} {g₀ : (AMK).St}
    {k₀ k k' : Cfg σ μ E C R} {l l' : List (Ev E M)} (h₀ : AgMInv sp po g₀ k₀)
    (hr : Reach p po k₀ l k) {i : Tid} {e : ε} (he : MoveFault p po k i l' (.err e) k') :
    (p.kind e).allowed = true := by
  obtain ⟨g, th, c, lt, s, b, -, -, -, -, hb⟩ := sp.safety h₀ hr he
  rw [hQE i ((AMK).ix g i) ((AMK).view g i) c] at hb
  cases hk : p.kind e <;> simp only [kindQE, hk] at hb <;> rfl

/-- **Every fault reached is a thread error of an allowed kind**, under the rule for groups
meetings close and `kindQE` for the program's classifier. -/
theorem AgMSpec.fault_kind (sp : AgMSpec p X cy rc ap) {tp : SEAssn Blk Loc Cell Info ε σ E}
    (hQE : ∀ i x v c, sp.QE i x v c = kindQE p.kind tp) {po : POrc} {g₀ : (AMK).St}
    {k₀ k k' : Cfg σ μ E C R} {l l' : List (Ev E M)} (h₀ : AgMInv sp po g₀ k₀)
    (hr : Reach p po k₀ l k) {i : Tid} {f : Fault ε} (he : MoveFault p po k i l' f k') :
    ∃ e, f = .err e ∧ (p.kind e).allowed = true := by
  cases f with
  | err e => exact ⟨e, rfl, sp.safety_kind hQE h₀ hr he⟩
  | join t => exact (sp.no_join_fault h₀ hr he).elim
  | bar b why => exact (sp.no_bar_fault h₀ hr he).elim

/-- **The scheduler-driven run is safe** under the rule for groups meetings close: under `kindQE`
for the program's classifier, a run that ends in a fault ends in a thread error of an allowed kind,
never in a join, barrier or rendezvous fault. -/
theorem AgMSpec.run_safe (sp : AgMSpec p X cy rc ap) {tp : SEAssn Blk Loc Cell Info ε σ E}
    (hQE : ∀ i x v c, sp.QE i x v c = kindQE p.kind tp) {g₀ : (AMK).St} {k₀ k' : Cfg σ μ E C R}
    (po : POrc) (h₀ : AgMInv sp po g₀ k₀) {l : List (Ev E M)} {i : Tid} {f : Fault ε}
    (h : run p po k₀ = .ret l (.error (i, f), k')) :
    ∃ e, f = .err e ∧ (p.kind e).allowed = true := by
  obtain ⟨k, l₁, l₂, hr, he, -⟩ := run_sound p po k₀ h
  exact sp.fault_kind hQE h₀ hr he

/-- **A program the rule for groups meetings close proves safe reports no UB**, under arbitrary
continuation and for every model of runs (`PostUB.Reports.first_ub`). -/
theorem AgMSpec.safe_no_report (sp : AgMSpec p X cy rc ap) {tp : SEAssn Blk Loc Cell Info ε σ E}
    (hQE : ∀ i x v c, sp.QE i x v c = kindQE p.kind tp) {po : POrc} {g₀ : (AMK).St}
    {k₀ : Cfg σ μ E C R} (h₀ : AgMInv sp po g₀ k₀) (Mdl : RunModel (Ev E M)) :
    ¬ PostUB.Reports .arb Mdl p po k₀ := by
  intro h
  obtain ⟨_, _, f, _, hk, ⟨_, _, _, _, hr, he, -⟩, -⟩ := h.first_ub
  obtain ⟨e, rfl, ha⟩ := sp.fault_kind hQE h₀ hr he
  exact ErrKind.ne_ub_of_allowed ha hk

end FVM.Concurrency
