import FVM.Libraries.Concurrency.Pool.Shape.Barrier
import FVM.Libraries.Concurrency.Pool.Barrier.Rendezvous.Moves

/-!
# What the log before an event says about rendezvous

The rendezvous properties of a pool run's log, on the shape of `Pool.Shape`, beside the barrier's
(`Pool.Shape.Barrier`). A graph orders a rendezvous's meeting as a barrier's phase, the rendezvous
in the place of the barrier (`PoolEv.lab`, `PoolEv.labVia`): every synchronising arrival at meeting
`(r, n)` precedes every leave of it. These are the facts of runs that make that ordering go forward
along the run.

* **Arrivals before leaves, per meeting** (`MeetsFirst`, `PostUB.Reach.meetInv`): every run logs
  each arrival at a meeting before every leave of it, from a start whose rendezvous number their
  meetings soundly (`Cfg.RdvsOk`): a leave waits for the meeting's result, and no arrival joins a
  meeting that has one (`Cfg.rdvMove_meet_fresh`).
* **Barrier events name barriers** (`BarsNamed`, `PostUB.Reach.barsNamed`): every barrier an
  arrival or a drop of the log names is a barrier of the configuration, from any start, since no
  move removes an object.
* **Rendezvous ids are no thread's, nor a barrier's** (`Cfg.ObjsOk`, `PostUB.Reach.objsOk`): a
  rendezvous's id is its creator's next child, as a barrier's and a spawned thread's are, so no
  thread has it, no child still to come is it or an ancestor of it, and no barrier shares it.
* **Every arrival before every leave of its slot** (`SlotsFirst`, `PostUB.Reach.slotsFirst`): an
  arrival or drop at phase `n` of a barrier, or an arrival at meeting `n` of a rendezvous, is logged
  before every leave of slot `(id, n)`, of either object, a test that found phase `n` of a barrier
  completed counting as a leave of it; the two kinds never share an id, so this is `ArrivesFirst`
  and `MeetsFirst` together (`SlotsFirst.of_inv`). It is what a graph's barrier
  edges need to go forward in the run (`FVM.Libraries.Concurrency.PoolGraph.Basic`). Whether a
  log has it is decidable, entry by entry (`slotsFirst_cons`).
-/

namespace FVM.Concurrency

open FVM FVM.Memory

variable {σ μ ε E C R M : Type}

variable {k₀ : Cfg σ μ E C R}

/-! ## Meetings: arrivals before leaves -/

section Meet

/-- **Every arrival at a meeting of a rendezvous is logged before every leave of it**: no leave of
meeting `n` of `r` comes before an arrival at it, of either kind. -/
def MeetsFirst (L : List (Ev E M)) : Prop :=
  ∀ A d B r n, L = A ++ d :: B → (∃ kd, d.2 = .rdv r (.meet n kd)) →
    ∀ e ∈ A, e.2 ≠ .rdv r (.gathered n)

/-- **The log's rendezvous events against the configuration**: the arrivals come before the leaves
of their meeting, every leave is of a meeting whose rendezvous has its result, every rendezvous
event names a rendezvous of the configuration, and every rendezvous numbers its meetings soundly. -/
structure MeetInv (k : Cfg σ μ E C R) (L : List (Ev E M)) : Prop where
  /-- the arrivals come before the leaves of their meeting -/
  first : MeetsFirst L
  /-- a leave of meeting `n` of `r` is of a meeting with a result -/
  left : ∀ e ∈ L, ∀ r n, e.2 = .rdv r (.gathered n) → ∃ o, k.rdv? r = some o ∧ (o.result n).isSome
  /-- every rendezvous event names a rendezvous of the configuration -/
  named : ∀ e ∈ L, ∀ r x, e.2 = .rdv r x → ∃ o, k.rdv? r = some o
  /-- every rendezvous numbers its meetings soundly -/
  ok : k.RdvsOk

/-- Where an entry of `L ++ l` lies: in `L`, or in `l`. -/
private theorem split_app {α : Type} {L l A B : List α} {d : α} (h : L ++ l = A ++ d :: B) :
    (∃ B', L = A ++ d :: B') ∨ ∃ A', A = L ++ A' ∧ l = A' ++ d :: B := by
  rcases List.append_eq_append_iff.mp h with ⟨as, hA, hl⟩ | ⟨bs, hL, hdB⟩
  · exact .inr ⟨as, hA, hl⟩
  · cases bs with
    | nil => exact .inr ⟨[], by simp [hL], by simpa using hdB.symm⟩
    | cons x bs =>
      simp only [List.cons_append, List.cons.injEq] at hdB
      obtain ⟨rfl, -⟩ := hdB
      exact .inl ⟨bs, hL⟩

/-- **What a move does to the pool objects, and what its events name**: every barrier and every
rendezvous stays, a rendezvous's results only grow and its numbering stays sound; an arrival or a
drop names a barrier after the move; a rendezvous event is the move's one event and names a
rendezvous after the move, a leave of a meeting one with a result, an arrival at a meeting one with
no result before the move. -/
private structure ObjMove (k k' : Cfg σ μ E C R) (l : List (Ev E M)) : Prop where
  /-- every barrier stays -/
  bars : ∀ b o, k.bar? b = some o → ∃ o', k'.bar? b = some o'
  /-- every rendezvous stays, its results only growing -/
  rdvs : ∀ r o, k.rdv? r = some o → ∃ o', k'.rdv? r = some o' ∧ ∃ d, o'.done = o.done ++ d
  /-- the numberings stay sound -/
  ok : k.RdvsOk → k'.RdvsOk
  /-- an arrival or a drop names a barrier after the move -/
  barEv : ∀ e ∈ l, ∀ b n kd, ((∃ nd, e.2 = .arrive b n kd nd) ∨ e.2 = .drop b n kd) →
    ∃ o, k'.bar? b = some o
  /-- a rendezvous event is the move's one event, and names a rendezvous after the move -/
  rdvEv : ∀ e ∈ l, ∀ r x, e.2 = .rdv r x → l = [e] ∧ ∃ o, k'.rdv? r = some o
  /-- a leave of a meeting is of a meeting with a result after the move -/
  left : ∀ e ∈ l, ∀ r n, e.2 = .rdv r (.gathered n) →
    ∃ o, k'.rdv? r = some o ∧ (o.result n).isSome
  /-- an arrival at a meeting is at one with no result before the move -/
  fresh : k.RdvsOk → ∀ e ∈ l, ∀ r n kd, e.2 = .rdv r (.meet n kd) →
    ∃ o, k.rdv? r = some o ∧ o.result n = none

/-- Barriers that stay as they were stay. -/
private theorem bars_grow_of_eq {k k' : Cfg σ μ E C R} (h : k'.bars = k.bars) :
    ∀ b o, k.bar? b = some o → ∃ o', k'.bar? b = some o' :=
  fun b o ho => ⟨o, by simpa only [Cfg.bar?, h] using ho⟩

/-- Replacing a barrier keeps every barrier. -/
private theorem setBar_grow (k : Cfg σ μ E C R) (o' : Bar) :
    ∀ b o, k.bar? b = some o → ∃ o₁, (k.setBar o').bar? b = some o₁ := by
  intro b o h
  rw [Cfg.bar?_setBar]
  split
  · exact ⟨o', by rw [h]; rfl⟩
  · exact ⟨o, h⟩

/-- Replacing a rendezvous by one with more results keeps every rendezvous, its results growing. -/
private theorem setRdv_grow {k : Cfg σ μ E C R} {r : Tid} {o o' : Rdv} (hr : k.rdv? r = some o)
    (hid : o'.id = r) (hd : ∃ d, o'.done = o.done ++ d) :
    ∀ r₁ o₁, k.rdv? r₁ = some o₁ → ∃ o₂, (k.setRdv o').rdv? r₁ = some o₂ ∧
      ∃ d, o₂.done = o₁.done ++ d := by
  intro r₁ o₁ h₁
  rw [Cfg.rdv?_setRdv]
  split
  · rename_i h
    rw [hid] at h
    subst h
    rw [hr] at h₁
    cases h₁
    exact ⟨o', by rw [hr]; rfl, hd⟩
  · exact ⟨o₁, h₁, [], by simp⟩

/-- **A move that keeps the rendezvous and emits no rendezvous event**, its barriers staying and
each arrival or drop naming one of its barriers after it. -/
private theorem ObjMove.keep {k k' : Cfg σ μ E C R} {l : List (Ev E M)}
    (hb : ∀ b o, k.bar? b = some o → ∃ o', k'.bar? b = some o') (hr : k'.rdvs = k.rdvs)
    (hbe : ∀ e ∈ l, ∀ b n kd, ((∃ nd, e.2 = .arrive b n kd nd) ∨ e.2 = .drop b n kd) →
      ∃ o, k'.bar? b = some o)
    (hl : ∀ e ∈ l, ∀ r x, e.2 ≠ .rdv r x) : ObjMove k k' l where
  bars := hb
  rdvs r o h := ⟨o, by simpa only [Cfg.rdv?, hr] using h, [], by simp⟩
  ok h q hq := h q (by rw [hr] at hq; exact hq)
  barEv := hbe
  rdvEv e he r x hx := absurd hx (hl e he r x)
  left e he r n hx := absurd hx (hl e he r _)
  fresh _ e he r n kd hx := absurd hx (hl e he r _)

/-- The one arrival or drop of a move names barrier `b₀`, which exists after the move. -/
private theorem single_bar {k' : Cfg σ μ E C R} {i b₀ : Tid} {pe : PoolEv E M}
    (h : ∃ o, k'.bar? b₀ = some o)
    (hpe : (∃ n kd nd, pe = .arrive b₀ n kd nd) ∨ ∃ n kd, pe = .drop b₀ n kd) :
    ∀ e ∈ [(i, pe)], ∀ b n kd, ((∃ nd, e.2 = .arrive b n kd nd) ∨ e.2 = .drop b n kd) →
      ∃ o, k'.bar? b = some o := by
  intro e he b n kd hd
  simp only [List.mem_singleton] at he
  subst he
  have : b = b₀ := by
    rcases hpe with ⟨n', kd', nd', rfl⟩ | ⟨n', kd', rfl⟩ <;> rcases hd with ⟨nd, hd⟩ | hd <;>
      simp only [PoolEv.arrive.injEq, PoolEv.drop.injEq, reduceCtorEq] at hd <;> exact hd.1.symm
  subst this
  exact h

/-- **A rendezvous move**: a creation adds a rendezvous, an arrival or a quit replaces one by an
object with more results, a leave is of a meeting with a result, an arrival at a meeting with
none (`Rdv.meet_fresh`); a fault changes nothing. -/
private theorem ObjMove.rdvMove {k k' : Cfg σ μ E C R} {l : List (Ev E M)} {i : Tid}
    {th : Thr σ μ E C R} {q : RdvReq C} {res : Except (Fault ε) Unit}
    (hm : k.rdvMove i th q = some (.ret l (res, k'))) : ObjMove k k' l := by
  have hok : k.RdvsOk → k'.RdvsOk := fun h => Cfg.rdvMove_rdvsOk h hm
  cases q with
  | new s f eo =>
    simp only [Cfg.rdvMove, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, -, rfl⟩ := hm
    refine ⟨bars_grow_of_eq rfl, fun r o h => ⟨o, ?_, [], by simp⟩, hok, by simp, ?_, by simp,
      by simp⟩
    · rw [Cfg.rdv?_createRdv, h]; rfl
    · intro e he r x hx
      simp only [List.mem_singleton] at he
      subst he
      simp only [PoolEv.rdv.injEq] at hx
      obtain ⟨rfl, -⟩ := hx
      refine ⟨rfl, ?_⟩
      rw [Cfg.rdv?_createRdv]
      cases h : k.rdv? th.next with
      | some o => exact ⟨o, rfl⟩
      | none => exact ⟨Rdv.mk' th.next s eo, by simp [Rdv.mk']⟩
  | meet r key ms v kd f =>
    simp only [Cfg.rdvMove] at hm
    cases hr : k.rdv? r with
    | none =>
      simp only [hr, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, -, rfl⟩ := hm
      exact ObjMove.keep (bars_grow_of_eq rfl) rfl (by simp) (by simp)
    | some o =>
      simp only [hr] at hm
      cases hme : o.meet i key ms v with
      | error w =>
        simp only [hme, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, -, rfl⟩ := hm
        exact ObjMove.keep (bars_grow_of_eq rfl) rfl (by simp) (by simp)
      | ok p =>
        obtain ⟨o', n⟩ := p
        simp only [hme, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, -, rfl⟩ := hm
        have hg := setRdv_grow hr ((Rdv.meet_id hme).trans (Cfg.rdv?_id hr)) (Rdv.meet_done hme)
        refine ⟨bars_grow_of_eq rfl, hg, hok, by simp, ?_, by simp, ?_⟩
        · intro e he r' x hx
          simp only [List.mem_singleton] at he
          subst he
          simp only [PoolEv.rdv.injEq] at hx
          obtain ⟨rfl, -⟩ := hx
          obtain ⟨o₂, ho₂, -⟩ := hg r o hr
          exact ⟨rfl, o₂, ho₂⟩
        · intro h e he r' n' kd' hx
          simp only [List.mem_singleton] at he
          subst he
          simp only [PoolEv.rdv.injEq, RdvEv.meet.injEq] at hx
          obtain ⟨rfl, rfl, -⟩ := hx
          refine ⟨o, hr, ?_⟩
          cases hres : o.result n with
          | none => rfl
          | some g => exact absurd rfl (Rdv.meet_fresh (h o (Cfg.rdv?_mem hr)) hres hme)
  | gathered r n _ f =>
    simp only [Cfg.rdvMove] at hm
    cases hr : k.rdv? r with
    | none => simp [hr] at hm
    | some o =>
      simp only [hr] at hm
      cases hres : o.result n with
      | some g =>
        simp only [hres, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, -, rfl⟩ := hm
        refine ⟨bars_grow_of_eq rfl, fun r₁ o₁ h₁ => ⟨o₁, h₁, [], by simp⟩, hok, by simp, ?_, ?_,
          by simp⟩
        · intro e he r' x hx
          simp only [List.mem_singleton] at he
          subst he
          simp only [PoolEv.rdv.injEq] at hx
          obtain ⟨rfl, -⟩ := hx
          exact ⟨rfl, o, hr⟩
        · intro e he r' n' hx
          simp only [List.mem_singleton] at he
          subst he
          simp only [PoolEv.rdv.injEq, RdvEv.gathered.injEq] at hx
          obtain ⟨rfl, rfl⟩ := hx
          exact ⟨o, hr, by rw [hres]; rfl⟩
      | none =>
        simp only [hres] at hm
        split at hm
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
          obtain ⟨rfl, -, rfl⟩ := hm
          exact ObjMove.keep (bars_grow_of_eq rfl) rfl (by simp) (by simp)
        · cases hm
  | quit r kd c =>
    simp only [Cfg.rdvMove] at hm
    cases hr : k.rdv? r with
    | none =>
      simp only [hr, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, -, rfl⟩ := hm
      exact ObjMove.keep (bars_grow_of_eq rfl) rfl (by simp) (by simp)
    | some o =>
      simp only [hr] at hm
      cases hq : o.quit i with
      | error w =>
        simp only [hq, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, -, rfl⟩ := hm
        exact ObjMove.keep (bars_grow_of_eq rfl) rfl (by simp) (by simp)
      | ok o' =>
        simp only [hq, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, -, rfl⟩ := hm
        have hg := setRdv_grow hr ((Rdv.quit_id hq).trans (Cfg.rdv?_id hr)) (Rdv.quit_done hq)
        refine ⟨bars_grow_of_eq rfl, hg, hok, by simp, ?_, by simp, by simp⟩
        intro e he r' x hx
        simp only [List.mem_singleton] at he
        subst he
        simp only [PoolEv.rdv.injEq] at hx
        obtain ⟨rfl, -⟩ := hx
        obtain ⟨o₂, ho₂, -⟩ := hg r o hr
        exact ⟨rfl, o₂, ho₂⟩

/-- **A barrier move**: a creation adds a barrier, an arrival or a drop replaces one and names it,
a leave or a test keeps them; a rendezvous request as `ObjMove.rdvMove`; a fault changes nothing. -/
private theorem ObjMove.barMove {k k' : Cfg σ μ E C R} {l : List (Ev E M)} {i : Tid}
    {th : Thr σ μ E C R} {r : BarReq C} {res : Except (Fault ε) Unit}
    (hm : k.barMove (ε := ε) (M := M) i th r = some (.ret l (res, k'))) : ObjMove k k' l := by
  cases r with
  | new n s f =>
    simp only [Cfg.barMove, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, -, rfl⟩ := hm
    refine ObjMove.keep (fun b o h => ⟨o, ?_⟩) rfl (by simp) (by simp)
    simp only [Cfg.bar?, Cfg.create, List.find?_append] at h ⊢
    rw [h]
    rfl
  | arrive b key c opt =>
    simp only [Cfg.barMove] at hm
    cases hb : k.bar? b with
    | none =>
      simp only [hb, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, -, rfl⟩ := hm
      exact ObjMove.keep (bars_grow_of_eq rfl) rfl (by simp) (by simp)
    | some o =>
      simp only [hb] at hm
      cases ha : o.arrive i (opt.arr key) with
      | error why =>
        simp only [ha, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, -, rfl⟩ := hm
        exact ObjMove.keep (bars_grow_of_eq rfl) rfl (by simp) (by simp)
      | ok o' =>
        simp only [ha, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, -, rfl⟩ := hm
        exact ObjMove.keep (setBar_grow k o') rfl
          (single_bar (setBar_grow k o' b o hb) (.inl ⟨_, _, _, rfl⟩)) (by simp)
  | phase b n c =>
    simp only [Cfg.barMove] at hm
    cases hb : k.bar? b with
    | none => simp [hb] at hm
    | some o =>
      simp only [hb] at hm
      split at hm
      · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, -, rfl⟩ := hm
        exact ObjMove.keep (bars_grow_of_eq rfl) rfl (by simp) (by simp)
      · split at hm
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
          obtain ⟨rfl, -, rfl⟩ := hm
          exact ObjMove.keep (bars_grow_of_eq rfl) rfl (by simp) (by simp)
        · cases hm
  | drop b kd c =>
    simp only [Cfg.barMove] at hm
    cases hb : k.bar? b with
    | none =>
      simp only [hb, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, -, rfl⟩ := hm
      exact ObjMove.keep (bars_grow_of_eq rfl) rfl (by simp) (by simp)
    | some o =>
      simp only [hb] at hm
      cases hd : o.drop i with
      | error why =>
        simp only [hd, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, -, rfl⟩ := hm
        exact ObjMove.keep (bars_grow_of_eq rfl) rfl (by simp) (by simp)
      | ok o' =>
        simp only [hd, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, -, rfl⟩ := hm
        exact ObjMove.keep (setBar_grow k o') rfl
          (single_bar (setBar_grow k o' b o hb) (.inr ⟨_, _, rfl⟩)) (by simp)
  | test b sel f =>
    simp only [Cfg.barMove] at hm
    cases hb : k.bar? b with
    | none =>
      simp only [hb, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, -, rfl⟩ := hm
      exact ObjMove.keep (bars_grow_of_eq rfl) rfl (by simp) (by simp)
    | some o =>
      simp only [hb] at hm
      split at hm
      · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, -, rfl⟩ := hm
        exact ObjMove.keep (bars_grow_of_eq rfl) rfl (by simp) (by simp)
      simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, -, rfl⟩ := hm
      exact ObjMove.keep (setBar_grow k (o.observe sel)) rfl (by simp) (by simp)
  | free b c =>
    simp only [Cfg.barMove] at hm
    cases hb : k.bar? b with
    | none =>
      simp only [hb, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, -, rfl⟩ := hm
      exact ObjMove.keep (bars_grow_of_eq rfl) rfl (by simp) (by simp)
    | some o =>
      simp only [hb] at hm
      split at hm
      · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, -, rfl⟩ := hm
        exact ObjMove.keep (bars_grow_of_eq rfl) rfl (by simp) (by simp)
      simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, -, rfl⟩ := hm
      exact ObjMove.keep (setBar_grow k { o with freed := true }) rfl (by simp) (by simp)
  | rdv q => exact ObjMove.rdvMove hm

/-- **The answer to a step** keeps the barriers and the rendezvous, and emits no barrier or
rendezvous event. -/
private theorem ObjMove.answer (p : Prog σ μ ε E C R M) {k k' : Cfg σ μ E C R}
    {l : List (Ev E M)} {i : Tid} {th : Thr σ μ E C R} {l₀ : List E}
    {x : Except ε (Next σ μ C R) × σ} {res : Except (Fault ε) Unit}
    (ha : k.answer p i th l₀ x = .ret l (res, k')) : ObjMove k k' l := by
  obtain ⟨r, s'⟩ := x
  have hnb := (answer_badJoins p ha).2
  refine ObjMove.keep (bars_grow_of_eq (Cfg.answer_bars ha)) (Cfg.answer_rdvs ha) ?_ ?_
  · intro e he b n kd hd
    have h := hnb e he
    rcases hd with ⟨nd, hd⟩ | hd <;> simp [hd, PoolEv.isBarOrRdv] at h
  · intro e he r x hx
    have h := hnb e he
    simp [hx, PoolEv.isBarOrRdv] at h

/-- **A wake-up**: a barrier or rendezvous request as `ObjMove.barMove`; a join, a detach or a
wait on a condition keeps the objects and emits no barrier or rendezvous event. -/
private theorem ObjMove.resume {k k' : Cfg σ μ E C R} {l : List (Ev E M)} {i : Tid}
    {th : Thr σ μ E C R} {w : Wait μ C R} {res : Except (Fault ε) Unit}
    (hr : k.resume (ε := ε) (M := M) i th w = some (.ret l (res, k'))) : ObjMove k k' l := by
  cases w with
  | bar q => exact ObjMove.barMove hr
  | join t f =>
    simp only [Cfg.resume] at hr
    repeat' split at hr
    all_goals first
      | cases hr; done
      | (simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
         obtain ⟨rfl, -, rfl⟩ := hr
         exact ObjMove.keep (bars_grow_of_eq rfl) rfl (by simp) (by simp))
  | detach t c =>
    simp only [Cfg.resume] at hr
    repeat' split at hr
    all_goals first
      | cases hr; done
      | (simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
         obtain ⟨rfl, -, rfl⟩ := hr
         exact ObjMove.keep (bars_grow_of_eq (by simp)) (by simp) (by simp) (by simp))
  | cond q c =>
    simp only [Cfg.resume] at hr
    split at hr
    · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, -, rfl⟩ := hr
      exact ObjMove.keep (bars_grow_of_eq rfl) rfl (by simp) (by simp)
    · cases hr

/-- **A move of the pool**, faulting or not. -/
private theorem ObjMove.move {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R}
    {l : List (Ev E M)} {i : Tid} {res : Except (Fault ε) Unit}
    (hm : move p po k i = some (.ret l (res, k'))) : ObjMove k k' l := by
  unfold FVM.Concurrency.move at hm
  cases hth : k.get i with
  | none => simp [hth] at hm
  | some th =>
    simp only [hth] at hm
    cases hst : th.status with
    | done r => simp [hst] at hm
    | run c =>
      simp only [hst, Option.some.injEq] at hm
      cases hr : (p.step i c).run (po.thr i) (k.stateOf p th) with
      | div s => rw [hr] at hm; cases hm
      | ret l₁ q =>
        rw [hr] at hm
        exact ObjMove.answer p hm
    | blocked w =>
      simp only [hst] at hm
      exact ObjMove.resume hm

/-- **An arbitrary move**: it ends a step, which the pool answers, or is a move of the pool. -/
private theorem ObjMove.arbStep {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R}
    {l : List (Ev E M)} {i : Tid} (h : ArbStep p po k i l k') : ObjMove k k' l := by
  cases h with
  | any _ _ ha => exact ObjMove.answer p ha
  | move hm => exact ObjMove.move hm

/-- **The empty log** meets the invariant against every configuration whose rendezvous number
their meetings soundly. -/
theorem MeetInv.nil {k : Cfg σ μ E C R} (h : k.RdvsOk) : MeetInv k ([] : List (Ev E M)) :=
  ⟨fun A d B _ _ h => (by simp at h), fun _ h => (by cases h), fun _ h => (by cases h), h⟩

/-- **A move keeps the invariant**: an arrival at a meeting is at one with no result, so no leave
of it is in the log before it, and results only grow. -/
private theorem MeetInv.step {k k' : Cfg σ μ E C R} {L l : List (Ev E M)} (hI : MeetInv k L)
    (hm : ObjMove k k' l) : MeetInv k' (L ++ l) where
  first A d B r n h hd e he hel := by
    rcases split_app h with ⟨B', hL⟩ | ⟨A', hA, hl'⟩
    · exact hI.first A d B' r n hL hd e he hel
    · have hdl : d ∈ l := by rw [hl']; simp
      obtain ⟨kd, hd⟩ := hd
      obtain ⟨hl1, -⟩ := hm.rdvEv d hdl r _ hd
      have hA' : A' = [] := by
        rw [hl1] at hl'
        cases A' with
        | nil => rfl
        | cons x A' => simp at hl'
      subst hA'
      rw [List.append_nil] at hA
      subst hA
      obtain ⟨o, ho, hn⟩ := hm.fresh hI.ok d hdl r n kd hd
      obtain ⟨o₁, ho₁, hn₁⟩ := hI.left e he r n hel
      rw [ho] at ho₁
      cases ho₁
      rw [hn] at hn₁
      cases hn₁
  left e he r n hle := by
    rcases List.mem_append.mp he with he | he
    · obtain ⟨o, ho, hn⟩ := hI.left e he r n hle
      obtain ⟨o', ho', d, hd⟩ := hm.rdvs r o ho
      refine ⟨o', ho', ?_⟩
      obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hn
      rw [Rdv.result_of_append d hd hg]
      rfl
    · exact hm.left e he r n hle
  named e he r x hx := by
    rcases List.mem_append.mp he with he | he
    · obtain ⟨o, ho⟩ := hI.named e he r x hx
      obtain ⟨o', ho', -⟩ := hm.rdvs r o ho
      exact ⟨o', ho'⟩
    · exact (hm.rdvEv e he r x hx).2
  ok := hm.ok hI.ok

/-- **Along every run, under truncation or arbitrary continuation, the log's arrivals at meetings
come before the leaves of their meeting** (`MeetInv`), from a start whose rendezvous number their
meetings soundly. -/
theorem PostUB.Reach.meetInv {u : PostUB} {p : Prog σ μ ε E C R M} {po : POrc}
    {k : Cfg σ μ E C R} {L : List (Ev E M)} {A : List (Tid × Fault ε)}
    (h : PostUB.Reach u p po k₀ L k A) (h0 : k₀.RdvsOk) : MeetInv k L := by
  induction h with
  | refl => exact MeetInv.nil h0
  | step _ _ hs ih => exact ih.step (ObjMove.move hs)
  | fault _ _ _ _ he ih => exact ih.step (ObjMove.move he)
  | arb _ _ ha ih => exact ih.step (ObjMove.arbStep ha)

/-- **A run of the pool logs every arrival at a meeting before the leaves of that meeting**, from a
start whose rendezvous number their meetings soundly. -/
theorem Reach.meetsFirst {p : Prog σ μ ε E C R M} {po : POrc} {k : Cfg σ μ E C R}
    {L : List (Ev E M)} (h : Reach p po k₀ L k) (h0 : k₀.RdvsOk) : MeetsFirst L :=
  ((h.toPostUB (ε := ε) (u := .stop)).meetInv h0).first

end Meet

/-! ## Barrier events name barriers -/

section Named

/-- **Every barrier an arrival or a drop of the log names is one of the configuration's.** -/
def BarsNamed (k : Cfg σ μ E C R) (L : List (Ev E M)) : Prop :=
  ∀ e ∈ L, ∀ b n kd, ((∃ nd, e.2 = .arrive b n kd nd) ∨ e.2 = .drop b n kd) →
    ∃ o, k.bar? b = some o

/-- **A move keeps every barrier the log names**, and names barriers that exist after it. -/
private theorem BarsNamed.step {k k' : Cfg σ μ E C R} {L l : List (Ev E M)} (hI : BarsNamed k L)
    (hm : ObjMove k k' l) : BarsNamed k' (L ++ l) := by
  intro e he b n kd hd
  rcases List.mem_append.mp he with he | he
  · obtain ⟨o, ho⟩ := hI e he b n kd hd
    exact hm.bars b o ho
  · exact hm.barEv e he b n kd hd

/-- **Along every run, under truncation or arbitrary continuation, every barrier an arrival or a
drop names is one of the configuration's**, from any start: a barrier event that does not fault
finds its barrier, and no move removes one. -/
theorem PostUB.Reach.barsNamed {u : PostUB} {p : Prog σ μ ε E C R M} {po : POrc}
    {k : Cfg σ μ E C R} {L : List (Ev E M)} {A : List (Tid × Fault ε)}
    (h : PostUB.Reach u p po k₀ L k A) : BarsNamed k L := by
  induction h with
  | refl => intro e he; cases he
  | step _ _ hs ih => exact ih.step (ObjMove.move hs)
  | fault _ _ _ _ he ih => exact ih.step (ObjMove.move he)
  | arb _ _ ha ih => exact ih.step (ObjMove.arbStep ha)

end Named

/-! ## Rendezvous ids are no thread's, nor a barrier's -/

section Ids

/-- **The rendezvous' ids are fresh against the threads**: no thread has a rendezvous's id, and no
child a thread has still to create is a rendezvous's id or one of its ancestors (as
`Cfg.BarIdsOk` for barriers). -/
def Cfg.RdvIdsOk (k : Cfg σ μ E C R) : Prop :=
  ∀ o ∈ k.rdvs, ∀ u ∈ k.thr, u.id ≠ o.id ∧ ∀ j, u.kids ≤ j → ¬ u.id.child j <:+ o.id

/-- **The pool objects of a configuration are sound**: the barriers' and the rendezvous' ids are
fresh against the threads, no barrier shares its id with a rendezvous, and every rendezvous numbers
its meetings soundly. Every move keeps it (`PostUB.Reach.objsOk`); the start's configuration meets
it (`Cfg.init_objsOk`). -/
structure Cfg.ObjsOk (k : Cfg σ μ E C R) : Prop where
  /-- the barriers' ids are fresh -/
  bars : k.BarIdsOk
  /-- the rendezvous' ids are fresh -/
  rdvs : k.RdvIdsOk
  /-- no barrier shares its id with a rendezvous -/
  apart : ∀ o ∈ k.bars, ∀ q ∈ k.rdvs, o.id ≠ q.id
  /-- every rendezvous numbers its meetings soundly -/
  meets : k.RdvsOk

/-- **The start's configuration meets `Cfg.ObjsOk`**: it has no barrier and no rendezvous. -/
theorem Cfg.init_objsOk (m : μ) (s₀ : σ) (c₀ : C) :
    (Cfg.init (R := R) (E := E) m s₀ c₀).ObjsOk where
  bars := Cfg.init_barIdsOk m s₀ c₀
  rdvs _ ho := by simp [Cfg.init] at ho
  apart _ ho := by simp [Cfg.init] at ho
  meets _ ho := by simp [Cfg.init] at ho

/-- The rendezvous of a configuration seen as barriers, each with its id: `Cfg.RdvIdsOk` is
`Cfg.BarIdsOk` of it (`Cfg.rdvIdsOk_iff`). -/
private def Cfg.rdvsAsBars (k : Cfg σ μ E C R) : Cfg σ μ E C R :=
  { k with bars := k.rdvs.map fun q => Bar.mk' q.id 0 false false }

/-- **The rendezvous' ids are fresh exactly when they are as barriers.** -/
private theorem Cfg.rdvIdsOk_iff (k : Cfg σ μ E C R) : k.RdvIdsOk ↔ k.rdvsAsBars.BarIdsOk := by
  constructor
  · intro h o ho u hu
    change o ∈ k.rdvs.map _ at ho
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ho
    exact h q hq u hu
  · intro h q hq u hu
    exact h _ (List.mem_map.mpr ⟨q, hq, rfl⟩) u hu

/-- **Threads with the same ids and numbers of creations, and rendezvous with old ids, keep the
rendezvous ids fresh.** -/
private theorem Cfg.RdvIdsOk.of_map_eq {k k' : Cfg σ μ E C R} (hr : k.RdvIdsOk)
    (h : k'.thr.map (fun u => (u.id, u.kids)) = k.thr.map fun u => (u.id, u.kids))
    (hrdvs : ∀ q' ∈ k'.rdvs, ∃ q ∈ k.rdvs, q'.id = q.id) : k'.RdvIdsOk := by
  intro q' hq' u' hu'
  obtain ⟨q, hq, hqid⟩ := hrdvs q' hq'
  have hm : (u'.id, u'.kids) ∈ k.thr.map fun u => (u.id, u.kids) := by
    rw [← h]; exact List.mem_map.mpr ⟨u', hu', rfl⟩
  obtain ⟨u, hu, huu⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at huu
  rw [hqid, ← huu.1, ← huu.2]
  exact hr q hq u hu

/-- **The end of a step keeps the rendezvous ids fresh**, as it keeps the barriers'
(`Cfg.BarIdsOk.after`). -/
private theorem Cfg.RdvIdsOk.after (p : Prog σ μ ε E C R M) {k : Cfg σ μ E C R} {i : Tid}
    {th : Thr σ μ E C R} (hth : k.get i = some th) (hk : k.IdsOk) (hr : k.RdvIdsOk) (l₁ : List E)
    (s' : σ) (nx : Next σ μ C R) : (k.after p i th l₁ s' nx).RdvIdsOk := by
  rw [Cfg.rdvIdsOk_iff] at hr ⊢
  exact Cfg.BarIdsOk.after p (k := k.rdvsAsBars) hth hk hr l₁ s' nx

/-- **A barrier's creation keeps the rendezvous ids fresh**, as a rendezvous's creation keeps the
barriers' (`Cfg.BarIdsOk.createRdv`). -/
private theorem Cfg.RdvIdsOk.create {k : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R}
    (hth : k.get i = some th) (hk : k.IdsOk) (hr : k.RdvIdsOk) (n : Nat) (s : Bool) (c : C)
    (eo : Bool) : (k.create i th n s c eo).RdvIdsOk := by
  rw [Cfg.rdvIdsOk_iff] at hr ⊢
  exact Cfg.BarIdsOk.createRdv (k := k.rdvsAsBars) hth hk hr s c eo

/-- **A rendezvous's creation keeps the rendezvous ids fresh**, as a barrier's creation keeps the
barriers' (`Cfg.BarIdsOk.create`). -/
private theorem Cfg.RdvIdsOk.createRdv {k : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R}
    (hth : k.get i = some th) (hk : k.IdsOk) (hr : k.RdvIdsOk) (s : Bool) (c : C)
    (eo : Bool) : (k.createRdv i th s c eo).RdvIdsOk := by
  rw [Cfg.rdvIdsOk_iff] at hr ⊢
  refine (Cfg.BarIdsOk.create (k := k.rdvsAsBars) hth hk hr 0 false c eo).of_map_eq rfl ?_
  intro o ho
  change o ∈ (k.rdvs ++ [Rdv.mk' th.next s eo]).map _ at ho
  rw [List.map_append, List.mem_append] at ho
  rcases ho with ho | ho
  · exact ⟨o, List.mem_append_left _ ho, rfl⟩
  · simp only [List.map_cons, List.map_nil, List.mem_singleton] at ho
    subst ho
    exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩

/-- A thread's next child is no barrier's id, when the barrier ids are fresh. -/
private theorem next_ne_bar {k : Cfg σ μ E C R} (hb : k.BarIdsOk) {th : Thr σ μ E C R}
    (hthm : th ∈ k.thr) {o : Bar} (ho : o ∈ k.bars) : th.next ≠ o.id := fun h =>
  (hb o ho th hthm).2 th.kids (Nat.le_refl _) (by rw [← h]; exact List.suffix_refl _)

/-- A thread's next child is no rendezvous's id, when the rendezvous ids are fresh. -/
private theorem next_ne_rdv {k : Cfg σ μ E C R} (hr : k.RdvIdsOk) {th : Thr σ μ E C R}
    (hthm : th ∈ k.thr) {q : Rdv} (hq : q ∈ k.rdvs) : th.next ≠ q.id := fun h =>
  (hr q hq th hthm).2 th.kids (Nat.le_refl _) (by rw [← h]; exact List.suffix_refl _)

/-- **Threads with the same ids and numbers of creations, objects with old ids, and rendezvous
numbering their meetings soundly keep the objects sound.** -/
private theorem Cfg.ObjsOk.keep {k k' : Cfg σ μ E C R} (hO : k.ObjsOk)
    (h : k'.thr.map (fun u => (u.id, u.kids)) = k.thr.map fun u => (u.id, u.kids))
    (hbars : ∀ o' ∈ k'.bars, ∃ o ∈ k.bars, o'.id = o.id)
    (hrdvs : ∀ q' ∈ k'.rdvs, ∃ q ∈ k.rdvs, q'.id = q.id) (hok : k'.RdvsOk) : k'.ObjsOk where
  bars := hO.bars.of_map_eq h hbars
  rdvs := hO.rdvs.of_map_eq h hrdvs
  apart o' ho' q' hq' := by
    obtain ⟨o, ho, h1⟩ := hbars o' ho'
    obtain ⟨q, hq, h2⟩ := hrdvs q' hq'
    rw [h1, h2]
    exact hO.apart o ho q hq
  meets := hok

/-- **The end of a step keeps the objects sound**: it leaves them as they were. -/
private theorem Cfg.ObjsOk.after (p : Prog σ μ ε E C R M) {k : Cfg σ μ E C R} {i : Tid}
    {th : Thr σ μ E C R} (hth : k.get i = some th) (hk : k.IdsOk) (hO : k.ObjsOk) (l₁ : List E)
    (s' : σ) (nx : Next σ μ C R) : (k.after p i th l₁ s' nx).ObjsOk :=
  ⟨hO.bars.after p hth hk l₁ s' nx, hO.rdvs.after p hth hk l₁ s' nx, hO.apart, hO.meets⟩

/-- **A barrier's creation keeps the objects sound**: its id, its creator's next child, is no
rendezvous's. -/
private theorem Cfg.ObjsOk.create {k : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R}
    (hth : k.get i = some th) (hk : k.IdsOk) (hO : k.ObjsOk) (n : Nat) (s : Bool) (c : C)
    (eo : Bool) : (k.create i th n s c eo).ObjsOk where
  bars := hO.bars.create hth hk n s c eo
  rdvs := hO.rdvs.create hth hk n s c eo
  apart o ho q hq := by
    change o ∈ k.bars ++ [Bar.mk' th.next n s eo] at ho
    change q ∈ k.rdvs at hq
    rcases List.mem_append.mp ho with ho | ho
    · exact hO.apart o ho q hq
    · simp only [List.mem_singleton] at ho
      subst ho
      exact next_ne_rdv hO.rdvs (Cfg.get_mem hth) hq
  meets := hO.meets

/-- **A rendezvous's creation keeps the objects sound**: its id, its creator's next child, is no
barrier's, and its numbering is sound. -/
private theorem Cfg.ObjsOk.createRdv {k : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R}
    (hth : k.get i = some th) (hk : k.IdsOk) (hO : k.ObjsOk) (s : Bool) (c : C)
    (eo : Bool) : (k.createRdv i th s c eo).ObjsOk where
  bars := hO.bars.createRdv hth hk s c eo
  rdvs := hO.rdvs.createRdv hth hk s c eo
  apart o ho q hq := by
    change o ∈ k.bars at ho
    change q ∈ k.rdvs ++ [Rdv.mk' th.next s eo] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hO.apart o ho q hq
    · simp only [List.mem_singleton] at hq
      subst hq
      exact (next_ne_bar hO.bars (Cfg.get_mem hth) ho).symm
  meets := hO.meets.createRdv i th s c eo

/-- Replacing a barrier by an object of the same id keeps the barriers' ids. -/
private theorem setBar_sameIds (k : Cfg σ μ E C R) (o : Bar) :
    ∀ o' ∈ (k.setBar o).bars, ∃ o₁ ∈ k.bars, o'.id = o₁.id := by
  intro o' ho'
  simp only [Cfg.setBar, List.mem_map] at ho'
  obtain ⟨u, hu, rfl⟩ := ho'
  refine ⟨u, hu, ?_⟩
  split
  · rename_i h; exact h.symm
  · rfl

/-- Replacing a rendezvous by an object of the same id keeps the rendezvous' ids. -/
private theorem setRdv_sameIds (k : Cfg σ μ E C R) (o : Rdv) :
    ∀ o' ∈ (k.setRdv o).rdvs, ∃ o₁ ∈ k.rdvs, o'.id = o₁.id := by
  intro o' ho'
  simp only [Cfg.setRdv, List.mem_map] at ho'
  obtain ⟨u, hu, rfl⟩ := ho'
  refine ⟨u, hu, ?_⟩
  split
  · rename_i h; exact h.symm
  · rfl

/-- **A barrier move keeps the objects sound**: a creation as above; every other answer replaces
an object by one of the same id and changes at most the moving thread's status; a fault changes
nothing. -/
private theorem Cfg.ObjsOk.barMove {k k' : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R}
    {r : BarReq C} {l : List (Ev E M)} {res : Except (Fault ε) Unit} (hth : k.get i = some th)
    (hk : k.IdsOk) (hO : k.ObjsOk)
    (hm : k.barMove (ε := ε) (M := M) i th r = some (.ret l (res, k'))) : k'.ObjsOk := by
  have hid := Cfg.get_id hth
  have hok := (ObjMove.barMove hm).ok hO.meets
  have hupd : ∀ (k₁ : Cfg σ μ E C R) (st : Status μ C R), k₁.thr = k.thr →
      (∀ o' ∈ k₁.bars, ∃ o ∈ k.bars, o'.id = o.id) →
      (∀ q' ∈ k₁.rdvs, ∃ q ∈ k.rdvs, q'.id = q.id) → (k₁.upd i { th with status := st }).RdvsOk →
      (k₁.upd i { th with status := st }).ObjsOk := fun k₁ st hthr hbars hrdvs hok₁ => by
    refine hO.keep ?_ hbars hrdvs hok₁
    have := k.map_idk_upd hth hk (th := { th with status := st }) hid rfl
    simpa only [Cfg.upd, hthr] using this
  have hsame : ∀ o ∈ k.bars, ∃ o₁ ∈ k.bars, o.id = o₁.id := fun o ho => ⟨o, ho, rfl⟩
  have hsameR : ∀ q ∈ k.rdvs, ∃ q₁ ∈ k.rdvs, q.id = q₁.id := fun q hq => ⟨q, hq, rfl⟩
  cases r with
  | new n s f eo =>
    simp only [Cfg.barMove, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
    obtain ⟨-, -, rfl⟩ := hm
    exact hO.create hth hk n s _ eo
  | rdv q =>
    cases q with
    | new s f eo =>
      simp only [Cfg.barMove, Cfg.rdvMove, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
      obtain ⟨-, -, rfl⟩ := hm
      exact hO.createRdv hth hk s _ eo
    | _ =>
      simp only [Cfg.barMove, Cfg.rdvMove] at hm
      repeat' split at hm
      all_goals first
        | cases hm; done
        | (simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
           obtain ⟨-, -, rfl⟩ := hm
           first
             | exact hO
             | exact hupd _ _ rfl hsame (setRdv_sameIds _ _) hok
             | exact hupd _ _ rfl hsame hsameR hok)
  | _ =>
    simp only [Cfg.barMove] at hm
    repeat' split at hm
    all_goals first
      | cases hm; done
      | (simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
         obtain ⟨-, -, rfl⟩ := hm
         first
           | exact hO
           | exact hupd _ _ rfl (setBar_sameIds _ _) hsameR hok
           | exact hupd _ _ rfl hsame hsameR hok)

/-- **The answer to a step keeps the objects sound.** -/
private theorem Cfg.ObjsOk.answer (p : Prog σ μ ε E C R M) {k k' : Cfg σ μ E C R}
    {l : List (Ev E M)} {i : Tid} {th : Thr σ μ E C R} {l₀ : List E}
    {x : Except ε (Next σ μ C R) × σ} {res : Except (Fault ε) Unit} (hth : k.get i = some th)
    (hk : k.IdsOk) (hO : k.ObjsOk) (ha : k.answer p i th l₀ x = .ret l (res, k')) : k'.ObjsOk := by
  have hsave : ∀ s' st, (k.save p i th l₀ s' st).ObjsOk := fun s' st =>
    hO.keep (k.map_idk_upd hth hk
      (th := { th with st := s', hist := th.hist ++ l₀, status := st })
      (Cfg.get_id hth : th.id = i) rfl) (fun o ho => ⟨o, ho, rfl⟩) (fun q hq => ⟨q, hq, rfl⟩)
      hO.meets
  obtain ⟨r, s'⟩ := x
  cases r with
  | error e =>
    simp only [Cfg.answer, T.ret.injEq, Prod.mk.injEq] at ha
    obtain ⟨-, -, rfl⟩ := ha
    exact hsave _ _
  | ok nx =>
    simp only [Cfg.answer] at ha
    split at ha
    · simp only [T.ret.injEq, Prod.mk.injEq] at ha
      obtain ⟨-, -, rfl⟩ := ha
      exact hsave _ _
    · simp only [T.ret.injEq, Prod.mk.injEq] at ha
      obtain ⟨-, -, rfl⟩ := ha
      exact hO.after p hth hk _ _ _

/-- **A wake-up keeps the objects sound.** -/
private theorem Cfg.ObjsOk.resume {k k' : Cfg σ μ E C R} {l : List (Ev E M)} {i : Tid}
    {th : Thr σ μ E C R} {w : Wait μ C R} {res : Except (Fault ε) Unit} (hth : k.get i = some th)
    (hk : k.IdsOk) (hO : k.ObjsOk)
    (hr : k.resume (ε := ε) (M := M) i th w = some (.ret l (res, k'))) : k'.ObjsOk := by
  have hsame : ∀ o ∈ k.bars, ∃ o₁ ∈ k.bars, o.id = o₁.id := fun o ho => ⟨o, ho, rfl⟩
  have hsameR : ∀ q ∈ k.rdvs, ∃ q₁ ∈ k.rdvs, q.id = q₁.id := fun q hq => ⟨q, hq, rfl⟩
  cases w with
  | bar q => exact hO.barMove hth hk hr
  | join t f =>
    simp only [Cfg.resume] at hr
    cases hu : k.get t with
    | none =>
      simp only [hu, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
      obtain ⟨-, -, rfl⟩ := hr
      exact hO
    | some u =>
      simp only [hu] at hr
      cases hus : u.status with
      | run _ | blocked _ =>
        simp only [hus] at hr
        split at hr
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
          obtain ⟨-, -, rfl⟩ := hr
          exact hO
        · split at hr
          · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
            obtain ⟨-, -, rfl⟩ := hr
            exact hO
          · cases hr
      | done v =>
        simp only [hus] at hr
        split at hr
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
          obtain ⟨-, -, rfl⟩ := hr
          exact hO
        split at hr
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
          obtain ⟨-, -, rfl⟩ := hr
          exact hO
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
          obtain ⟨-, -, rfl⟩ := hr
          have h1 := k.map_idk_upd hu hk (th := { u with joined := true })
            (by simpa using Cfg.get_id hu) rfl
          have hk1 : (k.upd t { u with joined := true }).IdsOk := Cfg.IdsOk.of_map_eq h1 hk
          have hth1 : (k.upd t { u with joined := true }).get i =
              some (if i = t then { u with joined := true } else th) := by
            rw [Cfg.get_upd _ (by simpa using Cfg.get_id hu)]
            split
            · subst_vars; simp [hu]
            · exact hth
          have h2 := (k.upd t { u with joined := true }).map_idk_upd hth1 hk1
            (th := { th with status := .run (f v) }) (by simpa using Cfg.get_id hth)
            (by split <;> simp_all)
          exact hO.keep (h2.trans h1) hsame hsameR hO.meets
  | detach t c =>
    simp only [Cfg.resume] at hr
    cases hu : k.get t with
    | none =>
      simp only [hu, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
      obtain ⟨-, -, rfl⟩ := hr
      exact hO
    | some u =>
      simp only [hu] at hr
      split at hr
      · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
        obtain ⟨-, -, rfl⟩ := hr
        exact hO
      split at hr
      · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
        obtain ⟨-, -, rfl⟩ := hr
        exact hO
      · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
        obtain ⟨-, -, rfl⟩ := hr
        exact hO.keep (k.map_idk_detachT c hth hu hk) (fun o ho => ⟨o, by simpa using ho, rfl⟩)
          (fun q hq => ⟨q, by simpa using hq, rfl⟩) fun q hq => hO.meets q (by simpa using hq)
  | cond q c =>
    simp only [Cfg.resume] at hr
    split at hr
    · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
      obtain ⟨-, -, rfl⟩ := hr
      exact hO.keep (k.map_idk_upd hth hk (th := { th with status := .run c })
        (Cfg.get_id hth : th.id = i) rfl) hsame hsameR hO.meets
    · cases hr

/-- **A move of the pool, faulting or not, keeps the objects sound.** -/
private theorem Cfg.ObjsOk.move {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R}
    {l : List (Ev E M)} {i : Tid} {res : Except (Fault ε) Unit} (hk : k.IdsOk) (hO : k.ObjsOk)
    (hm : move p po k i = some (.ret l (res, k'))) : k'.ObjsOk := by
  unfold FVM.Concurrency.move at hm
  cases hth : k.get i with
  | none => simp [hth] at hm
  | some th =>
    simp only [hth] at hm
    cases hst : th.status with
    | done r => simp [hst] at hm
    | run c =>
      simp only [hst, Option.some.injEq] at hm
      cases hr : (p.step i c).run (po.thr i) (k.stateOf p th) with
      | div s => rw [hr] at hm; cases hm
      | ret l₁ q =>
        rw [hr] at hm
        exact hO.answer p hth hk hm
    | blocked w =>
      simp only [hst] at hm
      exact hO.resume hth hk hm

/-- **An arbitrary move keeps the objects sound.** -/
private theorem Cfg.ObjsOk.arbStep {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R}
    {l : List (Ev E M)} {i : Tid} (hk : k.IdsOk) (hO : k.ObjsOk) (h : ArbStep p po k i l k') :
    k'.ObjsOk := by
  cases h with
  | any hth _ ha => exact hO.answer p hth hk ha
  | move hm => exact hO.move hk hm

/-- **Along every run, under truncation or arbitrary continuation, the pool objects stay sound**,
from a start that agrees with the empty log (`ShapeInv`, which keeps the ids a spawn tree) and
whose objects are sound. -/
theorem PostUB.Reach.objsOk {u : PostUB} {p : Prog σ μ ε E C R M} {po : POrc} {k : Cfg σ μ E C R}
    {L : List (Ev E M)} {A : List (Tid × Fault ε)} (h : PostUB.Reach u p po k₀ L k A)
    (h0 : ShapeInv k₀ k₀ ([] : List (Ev E M))) (hO : k₀.ObjsOk) : k.ObjsOk := by
  have : ShapeInv k₀ k L ∧ k.ObjsOk := by
    induction h with
    | refl => exact ⟨h0, hO⟩
    | step _ _ hs ih => exact ⟨(ih.1.moveStep p po hs).1, ih.2.move ih.1.ids hs⟩
    | fault _ _ _ _ he ih => exact ⟨(ih.1.moveStep p po he).1, ih.2.move ih.1.ids he⟩
    | arb _ _ ha ih => exact ⟨(ih.1.arbStep ha).1, ih.2.arbStep ih.1.ids ha⟩
  exact this.2

end Ids

/-! ## Slots: every arrival before every leave of its slot -/

section Slots

/-- **The slot an arrival names**: phase `n` of barrier `b` for an arrival at it or a drop during
it, of either kind, and meeting `n` of rendezvous `r` for an arrival at it, of either kind. -/
def PoolEv.slotIn? : PoolEv E M → Option (Tid × Nat)
  | .arrive b n _ _ | .drop b n _ => some (b, n)
  | .rdv r (.meet n _) => some (r, n)
  | _ => none

/-- **The slot a leave names**: phase `n` of barrier `b` for a leave of it, or for a true test of it
(`test b _ (some n)`, a test that found phase `n` completed, which leaves it as a wait for it does),
meeting `n` of rendezvous `r` for a leave of it. A false test names no slot. -/
def PoolEv.slotOut? : PoolEv E M → Option (Tid × Nat)
  | .leave b n _ => some (b, n)
  | .test b _ (some n) _ => some (b, n)
  | .rdv r (.gathered n) => some (r, n)
  | _ => none

/-- **Whether the event `e` leaves a slot the drop `d` must come before**: `d` is a drop logged at
phase `n` of `b`, and `e` leaves slot `(b, m)` with `n ≤ m` (`PoolEv.slotOut?`). A
synchronising drop precedes the leaves of the first phase it counts in, which may come after the
phase it is logged at (`Graph.barE`). -/
def PoolEv.leavesAfterDrop (e d : PoolEv E M) : Bool :=
  match d, e.slotOut? with
  | .drop b n _, some (b', m) => decide (b' = b) && decide (n ≤ m)
  | _, _ => false

/-- **Every arrival is logged before every leave of its slot**: no leave of slot `s`, of a barrier
or a rendezvous, and no true test of a barrier's phase `s`, comes before an arrival at `s` or a drop
during it; and no leave of a slot `(b, m)` comes before a drop logged at phase `n ≤ m` of `b`, since
a synchronising drop precedes the leaves of the first phase it counts in (`Graph.barE`,
`DropsFirst`). -/
def SlotsFirst (L : List (Ev E M)) : Prop :=
  (∀ A d B s, L = A ++ d :: B → d.2.slotIn? = some s → ∀ e ∈ A, e.2.slotOut? ≠ some s) ∧
    ∀ A d B b n kd, L = A ++ d :: B → d.2 = .drop b n kd → ∀ e ∈ A, ∀ m, n ≤ m →
      e.2.slotOut? ≠ some (b, m)

/-- **An event leaves no slot a drop must come before** exactly when, the drop being logged at phase
`n` of `b`, the event leaves no slot `(b, m)` with `n ≤ m`. Provisional. -/
theorem PoolEv.leavesAfterDrop_eq_false {e d : PoolEv E M} :
    e.leavesAfterDrop d = false ↔
      ∀ b n kd, d = .drop b n kd → ∀ m, n ≤ m → e.slotOut? ≠ some (b, m) := by
  cases d with
  | drop b n kd =>
    cases hs : e.slotOut? with
    | none => simp [leavesAfterDrop, hs]
    | some s =>
      obtain ⟨b', m⟩ := s
      simp only [leavesAfterDrop, hs, Bool.and_eq_false_iff, decide_eq_false_iff_not,
        PoolEv.drop.injEq, ne_eq, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro h _ _ _ ⟨rfl, rfl, rfl⟩ m' hm ⟨rfl, rfl⟩
        rcases h with h | h <;> first | exact h rfl | exact h hm
      · intro h
        by_cases hb : b' = b
        · exact .inr fun hm => h b n kd ⟨rfl, rfl, rfl⟩ m hm ⟨hb, rfl⟩
        · exact .inl hb
  | _ => simp [leavesAfterDrop]

/-- **The slots an arrival names**: an arrival at phase `n` of barrier `b` or a drop during it, or
an arrival at meeting `n` of rendezvous `b`. -/
theorem PoolEv.slotIn?_eq_some {pe : PoolEv E M} {b : Tid} {n : Nat} :
    pe.slotIn? = some (b, n) ↔ (∃ kd nd, pe = .arrive b n kd nd) ∨ (∃ kd, pe = .drop b n kd) ∨
      ∃ kd, pe = .rdv b (.meet n kd) := by
  constructor
  · intro h
    cases pe with
    | arrive b' n' kd nd =>
      simp only [PoolEv.slotIn?, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inl ⟨kd, nd, rfl⟩
    | drop b' n' kd =>
      simp only [PoolEv.slotIn?, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inr (.inl ⟨kd, rfl⟩)
    | rdv r x =>
      cases x with
      | meet n' kd =>
        simp only [PoolEv.slotIn?, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .inr (.inr ⟨kd, rfl⟩)
      | _ => simp [PoolEv.slotIn?] at h
    | _ => simp [PoolEv.slotIn?] at h
  · rintro (⟨kd, nd, rfl⟩ | ⟨kd, rfl⟩ | ⟨kd, rfl⟩) <;> rfl

/-- **The slots a leave names**: a leave of phase `n` of barrier `b`, or of meeting `n` of
rendezvous `b`, or a true test of phase `n` of barrier `b`. -/
theorem PoolEv.slotOut?_eq_some {pe : PoolEv E M} {b : Tid} {n : Nat} :
    pe.slotOut? = some (b, n) ↔
      (∃ q, pe = .leave b n q) ∨ pe = .rdv b (.gathered n) ∨ ∃ c q, pe = .test b c (some n) q := by
  constructor
  · intro h
    cases pe with
    | leave b' n' q =>
      simp only [PoolEv.slotOut?, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inl ⟨q, rfl⟩
    | test b' c m q =>
      cases m with
      | none => simp [PoolEv.slotOut?] at h
      | some m =>
        simp only [PoolEv.slotOut?, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .inr (.inr ⟨c, q, rfl⟩)
    | rdv r x =>
      cases x with
      | gathered n' =>
        simp only [PoolEv.slotOut?, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .inr (.inl rfl)
      | _ => simp [PoolEv.slotOut?] at h
    | _ => simp [PoolEv.slotOut?] at h
  · rintro (⟨q, rfl⟩ | rfl | ⟨c, q, rfl⟩) <;> rfl

/-- **The slots come first in a log whose barrier arrivals and meeting arrivals come first**, when
every barrier its arrivals, drops, leaves and true tests name, and every rendezvous its events name,
are objects of a configuration in which no barrier shares its id with a rendezvous: a barrier event
and a rendezvous event never name one slot. -/
theorem SlotsFirst.of_inv {k : Cfg σ μ E C R} {L : List (Ev E M)} (hA : ArriveInv k L)
    (hM : MeetInv k L) (hB : BarsNamed k L) (hap : ∀ o ∈ k.bars, ∀ q ∈ k.rdvs, o.id ≠ q.id) :
    SlotsFirst L := by
  have clash : ∀ b, (∃ o, k.bar? b = some o) → (∃ q, k.rdv? b = some q) → False :=
    fun b ⟨o, ho⟩ ⟨q, hq⟩ => hap o (List.mem_of_find?_eq_some ho) q (Cfg.rdv?_mem hq)
      ((Cfg.bar?_id ho).trans (Cfg.rdv?_id hq).symm)
  refine ⟨fun A d B s hL hd e he hes => ?_, fun A d B b n kd hL hd e he m hm hes => ?_⟩
  · have hdL : d ∈ L := by rw [hL]; simp
    have heL : e ∈ L := by rw [hL]; exact List.mem_append_left _ he
    obtain ⟨b, n⟩ := s
    rcases PoolEv.slotIn?_eq_some.mp hd with ⟨kd, nd, hd'⟩ | ⟨kd, hd'⟩ | ⟨kd, hd'⟩ <;>
      rcases PoolEv.slotOut?_eq_some.mp hes with ⟨q, he'⟩ | he' | ⟨c, q, he'⟩
    · exact hA.first A d B b n hL (.inl ⟨kd, nd, hd'⟩) e he (.inl ⟨q, he'⟩)
    · exact clash b (hB d hdL b n kd (.inl ⟨nd, hd'⟩)) (hM.named e heL b _ he')
    · exact hA.first A d B b n hL (.inl ⟨kd, nd, hd'⟩) e he (.inr ⟨c, q, he'⟩)
    · exact hA.first A d B b n hL (.inr ⟨kd, hd'⟩) e he (.inl ⟨q, he'⟩)
    · exact clash b (hB d hdL b n kd (.inr hd')) (hM.named e heL b _ he')
    · exact hA.first A d B b n hL (.inr ⟨kd, hd'⟩) e he (.inr ⟨c, q, he'⟩)
    · obtain ⟨o, ho, -⟩ := hA.left e heL b n (.inl ⟨q, he'⟩)
      exact clash b ⟨o, ho⟩ (hM.named d hdL b _ hd')
    · exact hM.first A d B b n hL ⟨kd, hd'⟩ e he he'
    · obtain ⟨o, ho, -⟩ := hA.left e heL b n (.inr ⟨c, q, he'⟩)
      exact clash b ⟨o, ho⟩ (hM.named d hdL b _ hd')
  · have hdL : d ∈ L := by rw [hL]; simp
    have heL : e ∈ L := by rw [hL]; exact List.mem_append_left _ he
    rcases PoolEv.slotOut?_eq_some.mp hes with ⟨q, he'⟩ | he' | ⟨c, q, he'⟩
    · exact hA.drops A d B b n kd hL hd e he m hm (.inl ⟨q, he'⟩)
    · exact clash b (hB d hdL b n kd (.inr hd)) (hM.named e heL b _ he')
    · exact hA.drops A d B b n kd hL hd e he m hm (.inr ⟨c, q, he'⟩)

/-- **Along every run, under truncation or arbitrary continuation, every arrival is logged before
every leave of its slot** (`SlotsFirst`), from a start that agrees with the empty log and whose
objects are sound: `ArrivesFirst` and `MeetsFirst`, the two kinds never sharing an id. -/
theorem PostUB.Reach.slotsFirst {u : PostUB} {p : Prog σ μ ε E C R M} {po : POrc}
    {k : Cfg σ μ E C R} {L : List (Ev E M)} {A : List (Tid × Fault ε)}
    (h : PostUB.Reach u p po k₀ L k A) (h0 : ShapeInv k₀ k₀ ([] : List (Ev E M)))
    (hO : k₀.ObjsOk) : SlotsFirst L :=
  SlotsFirst.of_inv h.arriveInv (h.meetInv hO.meets) h.barsNamed (h.objsOk h0 hO).apart

/-- **A run followed by one more move, faulting or not, logs every arrival before every leave of
its slot**, from a start that agrees with the empty log and whose objects are sound. -/
private theorem PostUB.Reach.slotsFirst_move {u : PostUB} {p : Prog σ μ ε E C R M} {po : POrc}
    {k k' : Cfg σ μ E C R} {L l : List (Ev E M)} {A : List (Tid × Fault ε)} {i : Tid}
    {res : Except (Fault ε) Unit} (h : PostUB.Reach u p po k₀ L k A)
    (h0 : ShapeInv k₀ k₀ ([] : List (Ev E M))) (hO : k₀.ObjsOk)
    (hm : move p po k i = some (.ret l (res, k'))) : SlotsFirst (L ++ l) := by
  have hom := ObjMove.move hm
  exact SlotsFirst.of_inv (h.arriveInv.move hm) ((h.meetInv hO.meets).step hom)
    (h.barsNamed.step hom) ((h.objsOk h0 hO).move (h.shape h0).1.ids hm).apart

/-- **A run of the pool logs every arrival before every leave of its slot**, from a start that
agrees with the empty log and whose objects are sound. -/
theorem Reach.slotsFirst {p : Prog σ μ ε E C R M} {po : POrc} {k : Cfg σ μ E C R}
    {L : List (Ev E M)} (h : Reach p po k₀ L k) (h0 : ShapeInv k₀ k₀ ([] : List (Ev E M)))
    (hO : k₀.ObjsOk) : SlotsFirst L :=
  (h.toPostUB (ε := ε) (u := .stop)).slotsFirst h0 hO

/-- **A run with a fault logs every arrival before every leave of its slot**, under truncation or
arbitrary continuation, from a start that agrees with the empty log and whose objects are sound. -/
theorem PostUB.FaultRun.slotsFirst {u : PostUB} {p : Prog σ μ ε E C R M} {po : POrc}
    {L : List (Ev E M)} {i : Tid} {f : Fault ε} (h : PostUB.FaultRun u p po k₀ L i f)
    (h0 : ShapeInv k₀ k₀ ([] : List (Ev E M))) (hO : k₀.ObjsOk) : SlotsFirst L := by
  cases u with
  | stop =>
    obtain ⟨l, k, l', k', hr, he, rfl⟩ := h
    exact (hr.toPostUB (u := .stop) (ε := ε)).slotsFirst_move h0 hO he
  | arb =>
    obtain ⟨A, hr, -⟩ := h
    cases hr with
    | reach hr => exact hr.slotsFirst h0 hO
    | ends hr _ he => exact hr.slotsFirst_move h0 hO he

/-- **A log with its slots first, entry by entry**: its first entry leaves no slot a later entry
arrives at, and the rest has its slots first. -/
theorem slotsFirst_cons {x : Ev E M} {L : List (Ev E M)} :
    SlotsFirst (x :: L) ↔
      (∀ d ∈ L, (d.2.slotIn? = none ∨ x.2.slotOut? ≠ d.2.slotIn?) ∧
        x.2.leavesAfterDrop d.2 = false) ∧ SlotsFirst L := by
  constructor
  · intro h
    refine ⟨fun d hd => ⟨?_, ?_⟩, fun A d B s hL hds e he => ?_,
      fun A d B b n kd hL hds e he => ?_⟩
    · cases hs : d.2.slotIn? with
      | none => exact .inl rfl
      | some s =>
        obtain ⟨A, B, rfl⟩ := List.append_of_mem hd
        exact .inr (h.1 (x :: A) d B s rfl hs x List.mem_cons_self)
    · refine PoolEv.leavesAfterDrop_eq_false.mpr fun b n kd hdb => ?_
      obtain ⟨A, B, rfl⟩ := List.append_of_mem hd
      exact h.2 (x :: A) d B b n kd rfl hdb x List.mem_cons_self
    · exact h.1 (x :: A) d B s (by rw [hL]; rfl) hds e (List.mem_cons_of_mem _ he)
    · exact h.2 (x :: A) d B b n kd (by rw [hL]; rfl) hds e (List.mem_cons_of_mem _ he)
  · rintro ⟨h1, h2⟩
    refine ⟨fun A d B s hL hds e he => ?_, fun A d B b n kd hL hds e he => ?_⟩
    · cases A with
      | nil => cases he
      | cons y A =>
        simp only [List.cons_append, List.cons.injEq] at hL
        obtain ⟨rfl, hL⟩ := hL
        rcases List.mem_cons.mp he with rfl | he
        · have hd : d ∈ L := by rw [hL]; simp
          rcases (h1 d hd).1 with h | h
          · rw [h] at hds; cases hds
          · rw [hds] at h; exact h
        · exact h2.1 A d B s hL hds e he
    · cases A with
      | nil => cases he
      | cons y A =>
        simp only [List.cons_append, List.cons.injEq] at hL
        obtain ⟨rfl, hL⟩ := hL
        rcases List.mem_cons.mp he with rfl | he
        · have hd : d ∈ L := by rw [hL]; simp
          exact PoolEv.leavesAfterDrop_eq_false.mp (h1 d hd).2 b n kd hds
        · exact h2.2 A d B b n kd hL hds e he

/-- The empty log has its slots first. -/
theorem slotsFirst_nil : SlotsFirst ([] : List (Ev E M)) :=
  ⟨fun A d B _ h => by simp at h, fun A d B _ _ _ h => by simp at h⟩

/-- **Whether a log has its slots first is decidable**, entry by entry (`slotsFirst_cons`). -/
instance SlotsFirst.decidable : (L : List (Ev E M)) → Decidable (SlotsFirst L)
  | [] => isTrue slotsFirst_nil
  | _ :: L =>
    have := SlotsFirst.decidable L
    decidable_of_iff _ slotsFirst_cons.symm

/-- **A log with its slots first logs every barrier arrival before the leaves and true tests of its
phase.** -/
theorem SlotsFirst.arrivesFirst {L : List (Ev E M)} (h : SlotsFirst L) : ArrivesFirst L := by
  intro A d B b n hL hd e he hel
  refine h.1 A d B (b, n) hL ?_ e he
    (by rcases hel with ⟨q, hel⟩ | ⟨c, q, hel⟩ <;> rw [hel] <;> rfl)
  rcases hd with ⟨kd, nd, hd⟩ | ⟨kd, hd⟩ <;> rw [hd] <;> rfl

/-- **A log with its slots first logs every arrival at a meeting before the leaves of it.** -/
theorem SlotsFirst.meetsFirst {L : List (Ev E M)} (h : SlotsFirst L) : MeetsFirst L := by
  intro A d B r n hL hd e he hel
  obtain ⟨kd, hd⟩ := hd
  exact h.1 A d B (r, n) hL (by rw [hd]; rfl) e he (by rw [hel]; rfl)

end Slots

end FVM.Concurrency
