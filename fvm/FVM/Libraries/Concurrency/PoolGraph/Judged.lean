import FVM.Libraries.Concurrency.PoolGraph.Basic
import FVM.Libraries.Concurrency.PoolGraph.Snoc
import FVM.Libraries.Concurrency.Pool.LetterFirst

/-!
# The shape of judged runs

A judged run (`RunJ`, `Pool.LetterFirst`) silences a thread at its fault of kind `ub` and keeps of
the faulting move's events what its judge says. A faulting move emits only **plain** events
(`PoolEv.Plain`: the thread's own events, accesses, a failed join, a barrier or rendezvous fault;
`MoveFault.plain`): no spawn, join or detach, and no arrival, leave or drop. So a judge that keeps a
sublist of the move's events leaves out plain events only, and the judged log is the log of a run of
arbitrary continuation (`PostUB.Reach .arb`) with plain events left out (`Thin`, `ReachJ.thin`).
What the pool's shape says of a log reads only the events that are not plain, so it carries over:

* `Judge.ubAlways_sublist`: the judgement with every reading keeps a sublist, as the next ask;
* `RunJ.logShape`: every event of a judged log is what the log before it allows (`LogShape`);
* `RunJ.slotsFirst`: every arrival is logged before every leave of its slot (`SlotsFirst`);
* `RunJ.poolRunGraph_po_cau_acyclic`: the graph of a judged run has acyclic program order and causal
  edges together, from a start that agrees with the empty log and whose objects are sound
  (`Cfg.init_shapeInv`, `Cfg.init_objsOk`), as `Reach.poolRunGraph_po_cau_acyclic` has for a run.
-/

namespace FVM.Concurrency

open FVM FVM.Memory

variable {σ μ ε E C R M : Type}

/-- **A plain pool event**: a thread's own event, an access, a failed join, or a barrier or
rendezvous fault. Provisional. The pool's shape (`LogShape`, `SlotsFirst`) reads none of them but
through the thread that emits it. -/
def PoolEv.Plain : PoolEv E M → Prop
  | .ev _ | .mem _ | .badJoin _ _ | .badBar _ _ => True
  | _ => False

/-- **A faulting move emits plain events only**: a thread error's step events and accesses, a
failed join after them or alone, a barrier or rendezvous fault alone. Provisional. -/
theorem MoveFault.plain {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} {f : Fault ε} (h : MoveFault p po k i l f k') : ∀ e ∈ l, e.2.Plain := by
  cases f with
  | err e =>
    obtain ⟨th, c, l₁, s', hth, hst, hr⟩ := MoveFault.err h
    have h' := MoveFault.of_error (p := p) (po := po) hth hst hr
    unfold MoveFault at h h'
    rw [h'] at h
    simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    intro x hx
    simp only [tagEv, tagMem, tagAccs, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;> trivial
  | join t why =>
    rcases MoveFault.join h with ⟨_, _, _, _, _, -, -, -, -, rfl, -⟩ | ⟨_, -, -, hl, -⟩
    · intro x hx
      simp only [tagEv, tagMem, tagAccs, List.mem_append, List.mem_map, List.mem_singleton] at hx
      rcases hx with (⟨_, -, rfl⟩ | ⟨_, -, rfl⟩) | rfl <;> trivial
    · rcases hl with ⟨-, rfl⟩ | ⟨_, -, -, rfl⟩ | ⟨_, -, -, rfl⟩ | ⟨_, -, -, -, -, rfl⟩ <;>
        intro x hx <;> simp only [List.mem_singleton] at hx <;> subst hx <;> trivial
  | bar b why =>
    obtain ⟨_, _, -, -, -, rfl, -⟩ := MoveFault.bar h
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    trivial

/-! ## Logs with plain events left out -/

/-- **`L` is `L'` with some plain events left out**, in order. Provisional. -/
inductive Thin : List (Ev E M) → List (Ev E M) → Prop where
  /-- the empty log -/
  | nil : Thin [] []
  /-- an event kept -/
  | keep (e : Ev E M) {L L' : List (Ev E M)} : Thin L L' → Thin (e :: L) (e :: L')
  /-- a plain event left out -/
  | skip (e : Ev E M) {L L' : List (Ev E M)} : e.2.Plain → Thin L L' → Thin L (e :: L')

namespace Thin

/-- Provisional: every log is itself with nothing left out. -/
theorem refl : ∀ L : List (Ev E M), Thin L L
  | [] => .nil
  | e :: L => .keep e (refl L)

/-- Provisional: leaving out plain events of two logs leaves them out of their concatenation. -/
theorem append {A A' B B' : List (Ev E M)} (hA : Thin A A') (hB : Thin B B') :
    Thin (A ++ B) (A' ++ B') := by
  induction hA with
  | nil => exact hB
  | keep e _ ih => exact .keep e ih
  | skip e he _ ih => exact .skip e he ih

/-- **A sublist of plain events leaves out plain events only.** Provisional. -/
theorem of_sublist {l l' : List (Ev E M)} (h : l.Sublist l') (hp : ∀ e ∈ l', e.2.Plain) :
    Thin l l' := by
  induction h with
  | slnil => exact .nil
  | cons a _ ih =>
    exact .skip a (hp a (List.mem_cons_self ..)) (ih fun e he => hp e (List.mem_cons_of_mem _ he))
  | cons_cons a _ ih => exact .keep a (ih fun e he => hp e (List.mem_cons_of_mem _ he))

/-- **The events that are not plain are the same.** Provisional. -/
theorem mem_iff {L L' : List (Ev E M)} (h : Thin L L') {e : Ev E M} (he : ¬ e.2.Plain) :
    e ∈ L ↔ e ∈ L' := by
  induction h with
  | nil => exact Iff.rfl
  | keep x _ ih => simp only [List.mem_cons, ih]
  | skip x hx _ ih =>
    rw [ih, List.mem_cons]
    exact ⟨Or.inr, fun h => h.elim (fun h => absurd (h ▸ hx) he) id⟩

/-- **Every event kept has a place in the longer log**, the log before it thinned from the log
before that place. Provisional. -/
theorem split {L L' : List (Ev E M)} (h : Thin L L') {A B : List (Ev E M)} {e : Ev E M}
    (hL : L = A ++ e :: B) : ∃ A' B', L' = A' ++ e :: B' ∧ Thin A A' := by
  induction h generalizing A with
  | nil => cases A <;> cases hL
  | keep x hT ih =>
    cases A with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hL
      obtain ⟨rfl, -⟩ := hL
      exact ⟨[], _, rfl, .nil⟩
    | cons y A =>
      simp only [List.cons_append, List.cons.injEq] at hL
      obtain ⟨rfl, hL⟩ := hL
      obtain ⟨A', B', rfl, hA⟩ := ih hL
      exact ⟨x :: A', B', rfl, .keep x hA⟩
  | skip x hx hT ih =>
    obtain ⟨A', B', rfl, hA⟩ := ih hL
    exact ⟨x :: A', B', rfl, .skip x hx hA⟩

/-- **An event is what the log before it allows when it is what a log with more plain events
allows**: the shape reads the log's spawns, joins and detaches only. Provisional. -/
theorem evOk {k₀ : Cfg σ μ E C R} {A A' : List (Ev E M)} (h : Thin A A') {e : Ev E M}
    (he : EvOk k₀ A' e) : EvOk k₀ A e := by
  have hs : ∀ u t kd, (u, PoolEv.spawn t kd) ∈ A ↔ (u, PoolEv.spawn t kd) ∈ A' :=
    fun _ _ _ => h.mem_iff id
  have hj : ∀ u t, (u, PoolEv.join t) ∈ A ↔ (u, PoolEv.join t) ∈ A' := fun _ _ => h.mem_iff id
  have hd : ∀ u t, (u, PoolEv.detach t) ∈ A ↔ (u, PoolEv.detach t) ∈ A' :=
    fun _ _ => h.mem_iff id
  obtain ⟨i, pe⟩ := e
  obtain ⟨ht, hp⟩ := he
  refine ⟨by simpa only [TagOk, hs, hj] using ht, ?_⟩
  cases pe with
  | spawn t kd => simpa only [PeOk, hs] using hp
  | join t => simpa only [PeOk, JoinOk, hs, hj, hd] using hp
  | detach t => simpa only [PeOk, hs, hj, hd] using hp
  | badJoin t why =>
    cases why with
    | self => exact hp
    | absent => simpa only [PeOk, JoinFail.Holds, hs] using hp
    | joined => simpa only [PeOk, JoinFail.Holds, hj] using hp
    | detached => simpa only [PeOk, JoinFail.Holds, hd] using hp
    | pending => simpa only [PeOk, JoinFail.Holds, hs, hd] using hp
  | _ => exact True.intro

/-- **The shape carries to a log with plain events left out.** Provisional. -/
theorem logShape {k₀ : Cfg σ μ E C R} {L L' : List (Ev E M)} (h : Thin L L')
    (hS : LogShape k₀ L') : LogShape k₀ L := by
  intro A e B hL
  obtain ⟨A', B', hL', hA⟩ := h.split hL
  exact hA.evOk (hS A' e B' hL')

/-- **So does the order of arrivals and leaves**: a plain event names no slot. Provisional. -/
theorem slotsFirst {L L' : List (Ev E M)} (h : Thin L L') (hS : SlotsFirst L') :
    SlotsFirst L := by
  refine ⟨fun A d B s hL hd x hx => ?_, fun A d B b n kd hL hd x hx m hm => ?_⟩
  · obtain ⟨A', B', hL', hA⟩ := h.split hL
    by_cases hp : x.2.Plain
    · obtain ⟨_, pe⟩ := x
      cases pe <;> simp_all [PoolEv.Plain, PoolEv.slotOut?]
    · exact hS.1 A' d B' s hL' hd x ((hA.mem_iff hp).mp hx)
  · obtain ⟨A', B', hL', hA⟩ := h.split hL
    by_cases hp : x.2.Plain
    · obtain ⟨_, pe⟩ := x
      cases pe <;> simp_all [PoolEv.Plain, PoolEv.slotOut?]
    · exact hS.2 A' d B' b n kd hL' hd x ((hA.mem_iff hp).mp hx) m hm

end Thin

/-- **Appending plain events keeps the order of arrivals and leaves.** Provisional. -/
theorem SlotsFirst.append_plain {L l : List (Ev E M)} (h : SlotsFirst L)
    (hl : ∀ e ∈ l, e.2.Plain) : SlotsFirst (L ++ l) := by
  refine ⟨fun A d B s hL hd x hx => ?_, fun A d B b n kd hL hd x hx => ?_⟩
  · rcases List.append_eq_append_iff.mp hL with ⟨a', rfl, hB⟩ | ⟨c', rfl, hc⟩
    · have hdl : d ∈ l := by rw [hB]; simp
      obtain ⟨_, pe⟩ := d
      have := hl _ hdl
      cases pe <;> simp_all [PoolEv.Plain, PoolEv.slotIn?]
    · cases c' with
      | nil =>
        simp only [List.nil_append] at hc
        have hdl : d ∈ l := by rw [← hc]; simp
        obtain ⟨_, pe⟩ := d
        have := hl _ hdl
        cases pe <;> simp_all [PoolEv.Plain, PoolEv.slotIn?]
      | cons y c'' =>
        simp only [List.cons_append, List.cons.injEq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        exact h.1 A d c'' s rfl hd x hx
  · have notl : d ∉ l := fun hdl => by have := hl _ hdl; rw [hd] at this; exact this
    rcases List.append_eq_append_iff.mp hL with ⟨a', rfl, hB⟩ | ⟨c', rfl, hc⟩
    · exact absurd (by rw [hB]; simp) notl
    · cases c' with
      | nil =>
        simp only [List.nil_append] at hc
        exact absurd (by rw [← hc]; simp) notl
      | cons y c'' =>
        simp only [List.cons_append, List.cons.injEq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        exact h.2 A d c'' b n kd rfl hd x hx

/-! ## Judged runs -/

/-- **The judgement with every reading of a faulting move keeps a sublist of its events**: all of
them, those `keep` passes, or those `drop` passes. Provisional. -/
theorem Judge.ubAlways_sublist {keep drop : Ev E M → Bool} {p : Prog σ μ ε E C R M} {po : POrc} :
    ∀ k i f l l', Judge.ubAlways keep drop p po k i f l l' → l'.Sublist l := by
  rintro _ _ _ _ _ (rfl | rfl | ⟨-, rfl⟩)
  · exact List.Sublist.refl _
  · exact List.filter_sublist
  · exact List.filter_sublist

/-- **A judged run is a run of arbitrary continuation with plain events left out**, for a judge that
keeps a sublist of a faulting move's events: the same configuration and faults. Provisional. -/
theorem ReachJ.thin {J : Judge σ μ ε E C R M} {p : Prog σ μ ε E C R M} {po : POrc}
    {k₀ k : Cfg σ μ E C R} {L : List (Ev E M)} {A : List (Tid × Fault ε)}
    (hJ : ∀ k i f l l', J k i f l l' → l'.Sublist l) (h : ReachJ J p po k₀ L k A) :
    ∃ L', PostUB.Reach .arb p po k₀ L' k A ∧ Thin L L' := by
  induction h with
  | refl => exact ⟨[], .refl, .nil⟩
  | step _ hA hs ih =>
    obtain ⟨L', hr, hT⟩ := ih
    exact ⟨_, .step hr hA hs, hT.append (Thin.refl _)⟩
  | fault hk _ hA he hj ih =>
    obtain ⟨L', hr, hT⟩ := ih
    exact ⟨_, .fault rfl hk hr hA he, hT.append (Thin.of_sublist (hJ _ _ _ _ _ hj) he.plain)⟩

/-- **Every event of a judged log is what the log before it allows**, from a start that agrees with
the empty log, for a judge that keeps a sublist of a faulting move's events (`Judge.ubAlways keep
drop` is one). Provisional. -/
theorem RunJ.logShape {J : Judge σ μ ε E C R M} {p : Prog σ μ ε E C R M} {po : POrc}
    {k₀ : Cfg σ μ E C R} {L : List (Ev E M)} {A : List (Tid × Fault ε)} (h : RunJ J p po k₀ L A)
    (h0 : ShapeInv k₀ k₀ ([] : List (Ev E M))) (hJ : ∀ k i f l l', J k i f l l' → l'.Sublist l) :
    LogShape k₀ L := by
  cases h with
  | reach hr =>
    obtain ⟨L', hr', hT⟩ := hr.thin hJ
    exact hT.logShape (hr'.shape h0).2
  | ends hr _ he hj =>
    obtain ⟨L', hr', hT⟩ := hr.thin hJ
    obtain ⟨hI, hS⟩ := hr'.shape h0
    have hT' := hT.append (Thin.of_sublist (hJ _ _ _ _ _ hj) he.plain)
    exact hT'.logShape (hS.append (hI.moveStep p po he).2)

/-- **Every arrival of a judged log is logged before every leave of its slot**, from a start that
agrees with the empty log and whose objects are sound, for a judge that keeps a sublist of a
faulting move's events. Provisional. -/
theorem RunJ.slotsFirst {J : Judge σ μ ε E C R M} {p : Prog σ μ ε E C R M} {po : POrc}
    {k₀ : Cfg σ μ E C R} {L : List (Ev E M)} {A : List (Tid × Fault ε)} (h : RunJ J p po k₀ L A)
    (h0 : ShapeInv k₀ k₀ ([] : List (Ev E M))) (hO : k₀.ObjsOk)
    (hJ : ∀ k i f l l', J k i f l l' → l'.Sublist l) : SlotsFirst L := by
  cases h with
  | reach hr =>
    obtain ⟨L', hr', hT⟩ := hr.thin hJ
    exact hT.slotsFirst (hr'.slotsFirst h0 hO)
  | ends hr _ he hj =>
    obtain ⟨L', hr', hT⟩ := hr.thin hJ
    exact (hT.slotsFirst (hr'.slotsFirst h0 hO)).append_plain fun e he' =>
      he.plain e ((hJ _ _ _ _ _ hj).subset he')

section Graph

variable {X V Md O K : Type} [LT K] [DecidableEq K] [DecidableEq X]

/-- **The graph of a judged run has acyclic program order and causal edges together**, over the
threads its log names (`numThr`), from a start that agrees with the empty log and whose objects are
sound (`Cfg.init_shapeInv`, `Cfg.init_objsOk`), for a judge that keeps a sublist of a faulting
move's events: `poolRunGraph_po_cau_acyclic` from `RunJ.logShape` and `RunJ.slotsFirst`. -/
theorem RunJ.poolRunGraph_po_cau_acyclic {J : Judge σ μ ε E C R (Access X V Md)}
    {p : Prog σ μ ε E C R (Access X V Md)} {po : POrc} {k₀ : Cfg σ μ E C R}
    {L : List (Ev E (Access X V Md))} {A : List (Tid × Fault ε)} (h : RunJ J p po k₀ L A)
    (h0 : ShapeInv k₀ k₀ ([] : List (Ev E (Access X V Md)))) (hO : k₀.ObjsOk)
    (hJ : ∀ k i f l l', J k i f l l' → l'.Sublist l) (obs : E → Option O)
    (rsrc wkey : Md → Option K) :
    Acyclic (Rel.union (poolRunGraph obs rsrc wkey L (numThr (numLog L))).po
      (poolRunGraph obs rsrc wkey L (numThr (numLog L))).cau) :=
  FVM.Concurrency.poolRunGraph_po_cau_acyclic obs rsrc wkey (h.logShape h0 hJ) (h.slotsFirst h0 hO hJ)
    fun q hq => by
      obtain ⟨e, he, hq⟩ := List.mem_filterMap.mp hq
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hq
      exact lt_nthr he

end Graph

end FVM.Concurrency
