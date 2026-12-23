import FVM.Libraries.Concurrency.Pool.Shape
import FVM.Libraries.Concurrency.Pool.Shape.Barrier
import FVM.Libraries.Concurrency.Pool.Shape.Rendezvous
import FVM.Libraries.Concurrency.Pool.Reinterleave
import FVM.Libraries.Concurrency.Pool.Replay
import FVM.Libraries.Concurrency.Pool.Commute

/-!
# Barriers and rendezvous are no thread

A barrier and a rendezvous, the pool's objects, are named like threads: an object's id is its
creator's next child (`Thr.next`), counted with the creator's spawns, so no thread has it. The
bridge from whole runs to in-order ones asks of a log with object events that its labelled entries
about a common thread or object, not both object events and none whose order it keeps from the log,
be in program order (`Binding.CommonPoNK`, `FVM.Libraries.Memory.Binding.RunPo`). An object event
that does not fault (`PoolEv.objOk?`: a barrier's creation, an arrival, a leave or a drop, and
every rendezvous event) is about its thread and its object; paired with an entry that is not an
object event, it is about its thread only when no entry of the log is the object's own and no other
event names the object (`BarApart`). A rendezvous's meeting is labelled as a barrier's phase
(`PoolEv.labVia`), so a labelled meeting event pairs with other entries as a barrier event does.
The pool's runs have `BarApart` but for a failed join that names an object: the join finds no
thread there, and its label is about the object while the graph orders it with no arrival
(`FVM.Tests.Memory.Binding.RunPo`, `not_barApart_logJB`, `not_commonPo_logJB`).

The proof: every barrier and every rendezvous of a configuration the pool reaches is no thread
(`Cfg.ObjsOk`, kept by every move, `PostUB.Reach.objsOk`), every barrier a barrier event that does
not fault names exists (`Reach.barOk_mem`), so does every rendezvous a rendezvous event names
(`MeetInv`), and an entry's thread and a thread a spawn or a join names exist (`ShapeInv`); so a
run that ends at its first fault keeps its objects apart when no thread tries to join one of them
(`NoBarJoin`; `PostUB.FaultRun.stop_barApart`, `StopMoves.barApart`). `Cfg.ObjsOk` holds at
`Cfg.init`, which has no object (`Cfg.init_objsOk`); `NoBarJoin` is left to the instance.

The barrier events of the moves before a fault do not fault (`Reach.barOk_of_isBar`): they are
creations, arrivals, leaves, drops and rendezvous events, so a run whose moves create no barrier
and emit no rendezvous event (`NoRdv`) has arrivals, leaves and drops as their only barrier events.
**The scope of that form**: from a start with no barrier, as every start the instances use, such a
run has no barrier event at all (`Reach.noBar_of_noNewBar`, `StopMoves.noBar_init`), since an
arrival or a drop at a missing barrier faults. A run with an arrival, a leave or a drop and no
creation starts from a configuration that already holds its barriers, such as one reached after the
creations. The program-wide form (`Prog.NoNewBarReq`, `StopMoves.noNewBar`) has the same scope.

**The creations of a run are fresh** (section *Fresh*): a move that does not fault emits one
creation alone, a barrier's (`StepCase.evs_cases`) or a rendezvous's (`StepCase.rdv_new`), of its
creator's next child, which is no thread, no barrier and no rendezvous of the configuration
(`Cfg.next_fresh`, `Cfg.next_fresh_rdv`), and every thread that moves exists after the run
(`ReachMoves.has`). The bridge for runs that create objects rests on it
(`Binding.stopMoves_freshUnlab`, `FVM.Libraries.Memory.Binding.RunPo`).
-/

namespace FVM.Concurrency

variable {E M : Type}

/-- **The barrier a barrier event that does not fault names**: a creation, an arrival, a leave, a
test, a drop or a free; none for a barrier fault and for every other event. -/
def PoolEv.barOk? : PoolEv E M → Option Tid
  | .newBar c | .arrive c _ _ _ | .leave c _ _ | .test c _ _ _ | .drop c _ _ | .free c => some c
  | _ => none

theorem PoolEv.isBar_of_barOk? {pe : PoolEv E M} {c : Tid} (h : pe.barOk? = some c) :
    pe.isBarOrRdv = true := by
  cases pe <;> simp_all [PoolEv.barOk?, PoolEv.isBarOrRdv]

/-- **The object an object event that does not fault names**: the barrier of a barrier event that
does not fault (`PoolEv.barOk?`: a creation, an arrival, a leave, a test, a drop or a free), and
the rendezvous of every rendezvous event (a creation, an arrival at a meeting, its leave, a quit);
none for a barrier fault and for every other event. -/
def PoolEv.objOk? : PoolEv E M → Option Tid
  | .newBar c | .arrive c _ _ _ | .leave c _ _ | .test c _ _ _ | .drop c _ _ | .free c | .rdv c _ =>
    some c
  | _ => none

/-- An event that names an object, not faulting, is a barrier event (`PoolEv.isBarOrRdv`, which counts
rendezvous events). -/
theorem PoolEv.isBar_of_objOk? {pe : PoolEv E M} {c : Tid} (h : pe.objOk? = some c) :
    pe.isBarOrRdv = true := by
  cases pe <;> simp_all [PoolEv.objOk?, PoolEv.isBarOrRdv]

/-- A barrier event that does not fault names its barrier as an object. -/
theorem PoolEv.objOk?_of_barOk? {pe : PoolEv E M} {c : Tid} (h : pe.barOk? = some c) :
    pe.objOk? = some c := by
  cases pe <;> simp_all [PoolEv.objOk?, PoolEv.barOk?]

/-- **The object an event names, by kind**: a barrier that a barrier event that does not fault
names, or the rendezvous of a rendezvous event. -/
theorem PoolEv.objOk?_cases {pe : PoolEv E M} {c : Tid} (h : pe.objOk? = some c) :
    pe.barOk? = some c ∨ ∃ e, pe = .rdv c e := by
  cases pe <;> simp_all [PoolEv.objOk?, PoolEv.barOk?]

/-- An object event names its object. -/
theorem PoolEv.names_of_objOk? {pe : PoolEv E M} {c : Tid} (h : pe.objOk? = some c) :
    pe.names c = true := by
  cases pe <;> simp_all [PoolEv.objOk?, PoolEv.names]

/-- **An object event names its object only**, but for the fault of a stuck pool, which is no
object event that does not fault. -/
theorem PoolEv.objOk?_of_names {pe : PoolEv E M} {c t : Tid} (h : pe.objOk? = some c)
    (ht : pe.names t = true) : t = c := by
  cases pe <;> simp_all [PoolEv.objOk?, PoolEv.names] <;> exact ht.symm

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency
variable {E M : Type}

/-- **The objects of the log are no thread, and only object events name them**: for every
barrier and every rendezvous an event of the log names without faulting (`PoolEv.objOk?`), no
entry of the log is that object's own and no event that is neither a barrier or rendezvous event
nor global names it. A global event, a failed join for another join of its thread pending
(`PoolEv.global`), names every object, as a stuck pool's fault does. -/
def BarApart (L : List (Ev E M)) : Prop :=
  ∀ x ∈ L, ∀ c, x.2.objOk? = some c → ∀ y ∈ L,
    y.1 ≠ c ∧ (y.2.isBarOrRdv = false → y.2.global = false → y.2.names c = false)

/-- **A log with no rendezvous event** (`PoolEv.rdv`). `PoolEv.isBarOrRdv` counts rendezvous events,
so the forms that state a log has no barrier event at all (`Reach.noBar_of_noNewBar`) ask for it. -/
def NoRdv (L : List (Ev E M)) : Prop := ∀ e ∈ L, ∀ r x, e.2 ≠ .rdv r x

/-- **The rendezvous events of a log are meetings' arrivals and leaves**: no rendezvous's creation
and no quit, the rendezvous events that have no label (`PoolEv.labVia`) and are about their
rendezvous. The form that asks every unlabelled entry to be about its own thread
(`Binding.stopMoves_unlabOwn`) asks for it. -/
def MeetsOnly (L : List (Ev E M)) : Prop :=
  ∀ e ∈ L, ∀ r x, e.2 = .rdv r x → (∃ n kd, x = .meet n kd) ∨ ∃ n, x = .gathered n

/-- **A log with no rendezvous quit**: a quit names no meeting and has no label, but is about its
rendezvous. The forms that ask every unlabelled entry about another thread to be a fresh creation
(`Binding.stopMoves_freshUnlab`) ask for it. -/
def NoQuit (L : List (Ev E M)) : Prop := ∀ e ∈ L, ∀ r kd, e.2 ≠ .rdv r (.quit kd)

/-- **A log with no test of a barrier** (`PoolEv.test`). Provisional. The bridges of `Binding.RunPo`
ask less, no test that found its phase open (`NoOpenTest`), which this gives
(`NoTest.noOpenTest`). -/
def NoTest (L : List (Ev E M)) : Prop := ∀ e ∈ L, ∀ b n m d, e.2 ≠ .test b n m d

/-- **A log with no test of a barrier that found its phase open** (`PoolEv.test b n none`).
Provisional. Such a test has no label and is about its barrier, as a quit is about its rendezvous,
so the bridges of `Binding.RunPo` ask for none (`Binding.stopMoves_freshUnlab`). A test that found
phase `m` completed is labelled, as the leave of `m` (`PoolEv.lab`), and the bridges take it. -/
def NoOpenTest (L : List (Ev E M)) : Prop := ∀ e ∈ L, ∀ b n d, e.2 ≠ .test b n none d

/-- Provisional: a log with no test of a barrier has none that found its phase open. -/
theorem NoTest.noOpenTest {L : List (Ev E M)} (h : NoTest L) : NoOpenTest L :=
  fun e he b n d => h e he b n none d

/-- **A log with no free of a barrier** (`PoolEv.free`). Provisional. A free has no label and is
about its barrier, as a test that found its phase open is, so the bridges of `Binding.RunPo` ask for
none (`Binding.stopMoves_freshUnlab`). -/
def NoFree (L : List (Ev E M)) : Prop := ∀ e ∈ L, ∀ b, e.2 ≠ .free b

/-- A log with no rendezvous event has its rendezvous events meetings' arrivals and leaves. -/
theorem NoRdv.meetsOnly {L : List (Ev E M)} (h : NoRdv L) : MeetsOnly L :=
  fun e he r x hx => absurd hx (h e he r x)

/-- A log with no rendezvous event has no quit. -/
theorem NoRdv.noQuit {L : List (Ev E M)} (h : NoRdv L) : NoQuit L :=
  fun e he r kd => h e he r (.quit kd)

/-- A log whose rendezvous events are meetings' arrivals and leaves has no quit. -/
theorem MeetsOnly.noQuit {L : List (Ev E M)} (h : MeetsOnly L) : NoQuit L := by
  intro e he r kd hq
  rcases h e he r _ hq with ⟨n, kd', h'⟩ | ⟨n, h'⟩ <;> cases h'

/-- A log with no barrier event has it. -/
theorem barApart_of_noBar {L : List (Ev E M)} (h : NoBar L) : BarApart L :=
  fun x hx _ hc => absurd (PoolEv.isBar_of_objOk? hc) (by rw [h x hx]; decide)

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding
variable {E M : Type}

/-! ## The barriers of a configuration are no thread

A barrier's id is its creator's next child (`Thr.next`), and the creator counts it with its spawns.
So every barrier of a configuration the pool reaches is no thread, and not at or below a child a
thread has yet to create (`Cfg.BarIds`): a spawn gives its child an id no barrier is at or below,
and a creation gives the barrier an id no thread has (`Cfg.IdsOk.fresh`) and none will. -/

section Ids

variable {σ μ ε C R : Type}

/-- **Every barrier is no thread, and not at or below a child a thread has yet to create**: for
every barrier and every thread, the barrier's id is not the thread's, and does not end with the
thread's `j`-th child (`IsSuffix`) for any `j` from the thread's count of creations on. Every move
of a configuration whose ids form a spawn tree keeps it (`StepCase.barIds`), and the start's
configuration has no barrier (`Cfg.init_barIds`). -/
def Cfg.BarIds (k : Cfg σ μ E C R) : Prop :=
  ∀ o ∈ k.bars, ∀ th ∈ k.thr, th.id ≠ o.id ∧ ∀ j, th.kids ≤ j → ¬ th.id.child j <:+ o.id

/-- The start's configuration has no barrier. -/
theorem Cfg.init_barIds (m : μ) (s₀ : σ) (c₀ : C) :
    (Cfg.init (R := R) (E := E) m s₀ c₀).BarIds := by
  intro o ho
  simp [Cfg.init] at ho

/-- **A barrier is no thread.** -/
theorem Cfg.BarIds.not_has {k : Cfg σ μ E C R} (hB : k.BarIds) {c : Tid}
    (hc : c ∈ k.bars.map Bar.id) : k.has c = false := by
  cases hh : k.has c with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hc
    obtain ⟨th, hth⟩ := Cfg.has_iff.mp hh
    exact (hB o ho th (Cfg.get_mem hth)).1 (Cfg.get_id hth)

/-- A barrier found by its id is one of the configuration's. -/
theorem Cfg.mem_barIds {k : Cfg σ μ E C R} {b : Tid} {o : Bar} (h : k.bar? b = some o) :
    b ∈ k.bars.map Bar.id :=
  List.mem_map.mpr ⟨o, List.mem_of_find?_eq_some h, Cfg.bar?_id h⟩

/-- A rendezvous found by its id is one of the configuration's. -/
theorem Cfg.mem_rdvIds {k : Cfg σ μ E C R} {r : Tid} {o : Rdv} (h : k.rdv? r = some o) :
    r ∈ k.rdvs.map Rdv.id :=
  List.mem_map.mpr ⟨o, List.mem_of_find?_eq_some h, Cfg.rdv?_id h⟩

/-- **Sound objects are barriers apart from the threads** (`Cfg.BarIds`, the body of
`Cfg.BarIdsOk`). -/
theorem Cfg.ObjsOk.barIds {k : Cfg σ μ E C R} (hO : k.ObjsOk) : k.BarIds := hO.bars

/-- **No object of a configuration with sound objects is a thread**: neither a barrier nor a
rendezvous. -/
theorem Cfg.ObjsOk.not_has {k : Cfg σ μ E C R} (hO : k.ObjsOk) {c : Tid}
    (hc : c ∈ k.bars.map Bar.id ∨ c ∈ k.rdvs.map Rdv.id) : k.has c = false := by
  rcases hc with hc | hc
  · exact hO.barIds.not_has hc
  · cases hh : k.has c with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hc
      obtain ⟨th, hth⟩ := Cfg.has_iff.mp hh
      exact (hO.rdvs o ho th (Cfg.get_mem hth)).1 (Cfg.get_id hth)

/-- A thread of a configuration with one entry replaced is the new entry, or an old one with
another id. -/
theorem Cfg.mem_upd {k : Cfg σ μ E C R} {t : Tid} {th u : Thr σ μ E C R}
    (h : u ∈ (k.upd t th).thr) : (u ∈ k.thr ∧ u.id ≠ t) ∨ u = th := by
  simp only [Cfg.upd, List.mem_map] at h
  obtain ⟨v, hv, rfl⟩ := h
  by_cases hvt : v.id = t
  · simp [hvt]
  · simp [hvt, hv]

/-- **Replacing a barrier keeps the barriers' ids.** -/
theorem Cfg.barIds_setBar (k : Cfg σ μ E C R) (o : Bar) :
    (k.setBar o).bars.map Bar.id = k.bars.map Bar.id := by
  simp only [Cfg.setBar, List.map_map]
  apply List.map_congr_left
  intro u _
  simp only [Function.comp_apply]
  split
  · rename_i h; exact h.symm
  · rfl

/-- **Fewer barriers, and threads with as many creations, keep the barriers apart**: a
configuration whose barriers' ids are among the old one's, and whose every thread has an old
thread's id and at least its count of creations. -/
theorem Cfg.BarIds.mono {k k' : Cfg σ μ E C R} (hk : k.BarIds)
    (hb : ∀ c ∈ k'.bars.map Bar.id, c ∈ k.bars.map Bar.id)
    (ht : ∀ u' ∈ k'.thr, ∃ u ∈ k.thr, u.id = u'.id ∧ u.kids ≤ u'.kids) : k'.BarIds := by
  intro o' ho' u' hu'
  obtain ⟨o, ho, hoid⟩ := List.mem_map.mp (hb _ (List.mem_map.mpr ⟨o', ho', rfl⟩))
  obtain ⟨u, hu, huid, hle⟩ := ht u' hu'
  obtain ⟨h1, h2⟩ := hk o ho u hu
  rw [← hoid, ← huid]
  exact ⟨h1, fun j hj => h2 j (Nat.le_trans hle hj)⟩

/-- **The barriers after a barrier move that does not fault**: its one event names a barrier of
the configuration after it, or is a rendezvous event. A creation adds barrier `th.next` and counts
it in the creator's entry; every other move keeps the barriers' ids, emits no creation, and changes
the moving thread's status only, to one that is no creation request, and its count of creations
only by a rendezvous's creation. -/
theorem Cfg.barMove_bars {k k' : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R} {r : BarReq C}
    {l : List (Ev E M)} (h : k.barMove (ε := ε) i th r = some (.ret l (.ok (), k'))) :
    (∀ x ∈ l, (∃ c, x.2.barOk? = some c ∧ c ∈ k'.bars.map Bar.id) ∨ ∃ r e, x.2 = .rdv r e) ∧
    (((∃ n s f eo, r = .new n s f eo) ∧ k'.bars.map Bar.id = k.bars.map Bar.id ++ [th.next] ∧
        ∃ st, k'.thr = (k.upd i { th with kids := th.kids + 1, status := st }).thr) ∨
      (k'.bars.map Bar.id = k.bars.map Bar.id ∧ (∀ x ∈ l, ∀ c, x.2 ≠ .newBar c) ∧
        ∃ st kd, th.kids ≤ kd ∧ (∀ n s f eo, st ≠ .blocked (.bar (.new n s f eo))) ∧
          k'.thr = (k.upd i { th with kids := kd, status := st }).thr)) := by
  cases r with
  | new n s f eo =>
    simp only [Cfg.barMove, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, rfl⟩ := h
    refine ⟨fun x hx => ?_, .inl ⟨⟨n, s, f, eo, rfl⟩, by simp [Cfg.create, Bar.mk'], _, rfl⟩⟩
    simp only [List.mem_singleton] at hx; subst hx
    exact .inl ⟨th.next, rfl, by simp [Cfg.create, Bar.mk']⟩
  | arrive b key c opt =>
    simp only [Cfg.barMove] at h
    cases hb : k.bar? b with
    | none => simp [hb] at h
    | some o =>
      simp only [hb] at h
      cases ha : o.arrive i (opt.arr key) with
      | error why => simp [ha] at h
      | ok o' =>
        simp only [ha, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -, rfl⟩ := h
        have hids : ((k.setBar o').upd i
            { th with status := opt.after b o.phase c }).bars.map Bar.id =
            k.bars.map Bar.id := k.barIds_setBar o'
        refine ⟨fun x hx => ?_, .inr ⟨hids, fun x hx => ?_, opt.after b o.phase c, th.kids,
          Nat.le_refl _, (fun _ _ _ _ h => by unfold ArrOpt.after at h; split at h <;> cases h),
          rfl⟩⟩
        · simp only [List.mem_singleton] at hx; subst hx
          exact .inl ⟨b, rfl, by rw [hids]; exact Cfg.mem_barIds hb⟩
        · simp only [List.mem_singleton] at hx; subst hx; intro c' h; cases h
  | phase b n c =>
    simp only [Cfg.barMove] at h
    cases hb : k.bar? b with
    | none => simp [hb] at h
    | some o =>
      simp only [hb] at h
      split at h
      · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -, rfl⟩ := h
        refine ⟨fun x hx => ?_, .inr ⟨rfl, fun x hx => ?_, .run c, th.kids, Nat.le_refl _,
          (fun _ _ _ _ h => by cases h), rfl⟩⟩
        · simp only [List.mem_singleton] at hx; subst hx
          exact .inl ⟨b, rfl, Cfg.mem_barIds hb⟩
        · simp only [List.mem_singleton] at hx; subst hx; intro c' h; cases h
      · split at h
        · simp at h
        · cases h
  | drop b kd c =>
    simp only [Cfg.barMove] at h
    cases hb : k.bar? b with
    | none => simp [hb] at h
    | some o =>
      simp only [hb] at h
      cases ha : o.drop i with
      | error why => simp [ha] at h
      | ok o' =>
        simp only [ha, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -, rfl⟩ := h
        have hids : ((k.setBar o').unblock i th c).bars.map Bar.id = k.bars.map Bar.id :=
          k.barIds_setBar o'
        refine ⟨fun x hx => ?_, .inr ⟨hids, fun x hx => ?_, .run c, th.kids, Nat.le_refl _,
          (fun _ _ _ _ h => by cases h), rfl⟩⟩
        · simp only [List.mem_singleton] at hx; subst hx
          exact .inl ⟨b, rfl, by rw [hids]; exact Cfg.mem_barIds hb⟩
        · simp only [List.mem_singleton] at hx; subst hx; intro c' h; cases h
  | test b sel f =>
    simp only [Cfg.barMove] at h
    cases hb : k.bar? b with
    | none => simp [hb] at h
    | some o =>
      simp only [hb] at h
      split at h
      · simp at h
      simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, rfl⟩ := h
      have hids : ((k.setBar (o.observe sel)).unblock i th (f (o.answer sel))).bars.map
          Bar.id = k.bars.map Bar.id := k.barIds_setBar (o.observe sel)
      refine ⟨fun x hx => ?_, .inr ⟨hids, fun x hx => ?_, .run _, th.kids, Nat.le_refl _,
        (fun _ _ _ _ h => by cases h), rfl⟩⟩
      · simp only [List.mem_singleton] at hx; subst hx
        exact .inl ⟨b, rfl, by rw [hids]; exact Cfg.mem_barIds hb⟩
      · simp only [List.mem_singleton] at hx; subst hx; intro c' h; cases h
  | free b c =>
    simp only [Cfg.barMove] at h
    cases hb : k.bar? b with
    | none => simp [hb] at h
    | some o =>
      simp only [hb] at h
      split at h
      · simp at h
      simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, rfl⟩ := h
      have hids : ((k.setBar { o with freed := true }).unblock i th c).bars.map Bar.id =
          k.bars.map Bar.id := k.barIds_setBar _
      refine ⟨fun x hx => ?_, .inr ⟨hids, fun x hx => ?_, .run c, th.kids, Nat.le_refl _,
        (fun _ _ _ _ h => by cases h), rfl⟩⟩
      · simp only [List.mem_singleton] at hx; subst hx
        exact .inl ⟨b, rfl, by rw [hids]; exact Cfg.mem_barIds hb⟩
      · simp only [List.mem_singleton] at hx; subst hx; intro c' h; cases h
  | rdv q =>
    -- one rendezvous event; the barriers stay, and so do the threads but for the moving one
    have one : ∀ (x : Ev E M) (r : Tid) (e : RdvEv), x ∈ [(i, PoolEv.rdv r e)] →
        ((∃ c, x.2.barOk? = some c ∧ c ∈ k'.bars.map Bar.id) ∨ ∃ r e, x.2 = .rdv r e) ∧
          ∀ c, x.2 ≠ .newBar c := fun x r e hx => by
      simp only [List.mem_singleton] at hx; subst hx
      exact ⟨.inr ⟨r, e, rfl⟩, fun c h => by cases h⟩
    simp only [Cfg.barMove, Cfg.rdvMove] at h
    cases q with
    | new s f eo =>
      simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, rfl⟩ := h
      exact ⟨fun x hx => (one x _ _ hx).1, .inr ⟨rfl, fun x hx => (one x _ _ hx).2,
        .run (f th.next), th.kids + 1, Nat.le_succ _, (fun _ _ _ _ h => by cases h), rfl⟩⟩
    | meet r key ms v kd f =>
      cases hb : k.rdv? r with
      | none => simp [hb] at h
      | some o =>
        simp only [hb] at h
        cases hm : o.meet i key ms v with
        | error why => simp [hm] at h
        | ok x =>
          obtain ⟨o', n⟩ := x
          simp only [hm, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, rfl⟩ := h
          exact ⟨fun x hx => (one x _ _ hx).1, .inr ⟨rfl, fun x hx => (one x _ _ hx).2, _,
            th.kids, Nat.le_refl _, (fun _ _ _ _ h => by cases h), rfl⟩⟩
    | gathered r n _ f =>
      cases hb : k.rdv? r with
      | none => simp [hb] at h
      | some o =>
        simp only [hb] at h
        cases hg : o.result n with
        | some g =>
          simp only [hg, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, rfl⟩ := h
          exact ⟨fun x hx => (one x _ _ hx).1, .inr ⟨rfl, fun x hx => (one x _ _ hx).2, _,
            th.kids, Nat.le_refl _, (fun _ _ _ _ h => by cases h), rfl⟩⟩
        | none =>
          simp only [hg] at h
          split at h
          · simp at h
          · cases h
    | quit r kd c =>
      cases hb : k.rdv? r with
      | none => simp [hb] at h
      | some o =>
        simp only [hb] at h
        cases hq : o.quit i with
        | error why => simp [hq] at h
        | ok o' =>
          simp only [hq, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, rfl⟩ := h
          exact ⟨fun x hx => (one x _ _ hx).1, .inr ⟨rfl, fun x hx => (one x _ _ hx).2, _,
            th.kids, Nat.le_refl _, (fun _ _ _ _ h => by cases h), rfl⟩⟩

/-- **Every move keeps the barriers apart from the threads** in a configuration whose ids form a
spawn tree: a spawn's child gets the creator's next id, which no barrier is at or below; a creation
gives the barrier that id, which no thread has (`Cfg.IdsOk.fresh`) and which is at or below no
child a thread has yet to create (the ids form a spawn tree, and the creator counts it); every
other move keeps the threads' ids, their counts and the barriers' ids. -/
theorem StepCase.barIds {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} (h : StepCase p po k i l k') (hk : k.IdsOk) (hb : k.BarIds) :
    k'.BarIds := by
  cases h with
  | @step th c l₁ nx s' hth _ _ _ =>
    have hthm := Cfg.get_mem hth
    intro o ho u hu
    obtain ⟨h1, h2⟩ := hb o ho th hthm
    simp only [Cfg.after, Cfg.save, List.mem_append] at hu
    rcases hu with hu | hu
    · rcases Cfg.mem_upd hu with ⟨hu, -⟩ | rfl
      · exact hb o ho u hu
      · refine ⟨h1, fun j hj => h2 j (Nat.le_trans ?_ hj)⟩
        cases nx <;> simp [Next.kids]
    · cases nx <;> simp [Next.child] at hu
      subst hu
      show th.next ≠ o.id ∧ ∀ j, 0 ≤ j → ¬ th.next.child j <:+ o.id
      refine ⟨fun heq => h2 th.kids (Nat.le_refl _) ?_,
        fun j _ hs => h2 th.kids (Nat.le_refl _) ((List.suffix_cons j _).trans hs)⟩
      rw [← heq]; exact List.suffix_refl _
  | @join th u t f r hth _ hu _ _ =>
    refine Cfg.BarIds.mono hb (fun c hc => hc) fun u' hu' => ?_
    unfold Cfg.wake at hu'
    rcases Cfg.mem_upd hu' with ⟨hu', -⟩ | rfl
    · rcases Cfg.mem_upd hu' with ⟨hu', -⟩ | rfl
      · exact ⟨u', hu', rfl, Nat.le_refl _⟩
      · exact ⟨u, Cfg.get_mem hu, rfl, Nat.le_refl _⟩
    · exact ⟨th, Cfg.get_mem hth, rfl, Nat.le_refl _⟩
  | @wake th q c hth _ _ =>
    refine Cfg.BarIds.mono hb (fun c hc => hc) fun u' hu' => ?_
    unfold Cfg.unblock at hu'
    rcases Cfg.mem_upd hu' with ⟨hu', -⟩ | rfl
    · exact ⟨u', hu', rfl, Nat.le_refl _⟩
    · exact ⟨th, Cfg.get_mem hth, rfl, Nat.le_refl _⟩
  | @detach th u t c hth _ hu _ _ =>
    refine Cfg.BarIds.mono hb (fun c hc => by simpa using hc) fun u' hu' => ?_
    unfold Cfg.detachT at hu'
    split at hu'
    · rcases Cfg.mem_upd hu' with ⟨hu', -⟩ | rfl
      · exact ⟨u', hu', rfl, Nat.le_refl _⟩
      · exact ⟨th, Cfg.get_mem hth, rfl, Nat.le_refl _⟩
    · rcases Cfg.mem_upd hu' with ⟨hu', -⟩ | rfl
      · rcases Cfg.mem_upd hu' with ⟨hu', -⟩ | rfl
        · exact ⟨u', hu', rfl, Nat.le_refl _⟩
        · exact ⟨u, Cfg.get_mem hu, rfl, Nat.le_refl _⟩
      · exact ⟨th, Cfg.get_mem hth, rfl, Nat.le_refl _⟩
  | @bar th r l' k'' hth _ hbm =>
    have hthm := Cfg.get_mem hth
    have hid := Cfg.get_id hth
    obtain ⟨-, hc | hc⟩ := Cfg.barMove_bars hbm
    · -- a creation: the new barrier is the creator's next child, which it now counts
      obtain ⟨-, hids, st, hthr⟩ := hc
      intro o ho u hu
      rw [hthr] at hu
      have ho' : o.id ∈ k.bars.map Bar.id ++ [th.next] := by
        rw [← hids]; exact List.mem_map.mpr ⟨o, ho, rfl⟩
      rcases List.mem_append.mp ho' with ho' | ho'
      · obtain ⟨o₀, ho₀, hoid⟩ := List.mem_map.mp ho'
        rw [← hoid]
        rcases Cfg.mem_upd hu with ⟨hu, -⟩ | rfl
        · exact hb o₀ ho₀ u hu
        · obtain ⟨h1, h2⟩ := hb o₀ ho₀ th hthm
          exact ⟨h1, fun j hj => h2 j (Nat.le_of_succ_le hj)⟩
      · simp only [List.mem_singleton] at ho'
        rw [ho']
        rcases Cfg.mem_upd hu with ⟨hu, hui⟩ | rfl
        · refine ⟨fun heq => ?_, fun j hj hs => ?_⟩
          · have := Cfg.get_isSome_of_mem hu
            rw [heq] at this
            simp [Cfg.has, hk.fresh hthm] at this
          · rcases suffix_child_child (t' := th.id) (j' := th.kids) hs with heq | hs'
            · exact hui ((Tid.child_inj.mp heq).1.trans hid)
            · exact hk.2 _ (List.mem_map.mpr ⟨u, hu, rfl⟩) _ (List.mem_map.mpr ⟨th, hthm, rfl⟩) j
                hj hs'
        · refine ⟨fun heq => Tid.child_ne_self th.id th.kids heq.symm, fun j hj hs => ?_⟩
          have hj' : th.kids + 1 ≤ j := hj
          rcases suffix_child_child (t := th.id) (j := j) (t' := th.id) (j' := th.kids) hs with
            heq | hs'
          · have := (Tid.child_inj.mp heq).2; omega
          · exact Tid.not_child_suffix_self _ _ hs'
    · -- an arrival, a leave, a drop or a rendezvous move: the ids stay, the counts do not drop
      obtain ⟨hids, -, st, kd, hkd, -, hthr⟩ := hc
      refine Cfg.BarIds.mono hb (fun c hc => by rw [← hids]; exact hc) fun u' hu' => ?_
      rw [hthr] at hu'
      rcases Cfg.mem_upd hu' with ⟨hu', -⟩ | rfl
      · exact ⟨u', hu', rfl, Nat.le_refl _⟩
      · exact ⟨th, hthm, rfl, hkd⟩

/-- **A run without a fault keeps the barriers apart from the threads**, from a start whose ids
form a spawn tree. -/
theorem Reach.barIds {p : Prog σ μ ε E C R M} {po : POrc} {k₀ k : Cfg σ μ E C R}
    {l : List (Ev E M)} (h : Reach p po k₀ l k) (hk : k₀.IdsOk) (hb : k₀.BarIds) : k.BarIds := by
  induction h with
  | refl => exact hb
  | tail hr hs ih => exact hs.cases.barIds (hr.idsOk hk) ih

end Ids

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency
variable {E M : Type}

/-! ## The barriers a run names exist

A barrier event that does not fault names a barrier that exists after it: a creation adds it, and
an arrival, a leave or a drop finds it (`Cfg.bar?`). No move removes a barrier. -/

section Exist

variable {σ μ ε C R : Type}

/-- The events of a step's answer that does not fault are no barrier events. -/
theorem step_noBar (p : Prog σ μ ε E C R M) (i n : Tid) (l₁ : List E) (m m' : μ)
    (nx : Next σ μ C R) : NoBar (tagEv i l₁ ++ tagMem p i m m' ++ nx.evs i n : List (Ev E M)) := by
  intro e he
  simp only [tagEv, tagMem, tagAccs, List.mem_append, List.mem_map] at he
  rcases he with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | he
  · rfl
  · rfl
  · cases nx <;> simp [Next.evs] at he
    subst he; rfl

end Exist

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding
variable {E M : Type}

section Exist

variable {σ μ ε C R : Type}

/-- An event that is no barrier event names no barrier. -/
theorem PoolEv.barOk?_of_isBar {pe : PoolEv E M} (h : pe.isBarOrRdv = false) : pe.barOk? = none := by
  cases pe <;> simp_all [PoolEv.barOk?, PoolEv.isBarOrRdv]

/-- **A move keeps every barrier**, and the barrier its event names exists after it. -/
theorem StepCase.barOk_mem {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} (h : StepCase p po k i l k') :
    (∀ c ∈ k.bars.map Bar.id, c ∈ k'.bars.map Bar.id) ∧
      ∀ x ∈ l, ∀ c, x.2.barOk? = some c → c ∈ k'.bars.map Bar.id := by
  cases h with
  | @step th c l₁ nx s' hth _ _ _ =>
    refine ⟨fun c hc => hc, fun x hx c hc => ?_⟩
    rw [PoolEv.barOk?_of_isBar (step_noBar p i th.next l₁ _ _ nx x hx)] at hc; cases hc
  | join =>
    refine ⟨fun c hc => hc, fun x hx c hc => ?_⟩
    simp only [List.mem_singleton] at hx; subst hx; simp [PoolEv.barOk?] at hc
  | wake => exact ⟨fun c hc => hc, fun x hx => by cases hx⟩
  | detach =>
    refine ⟨fun c hc => by simpa using hc, fun x hx c hc => ?_⟩
    simp only [List.mem_singleton] at hx; subst hx; simp [PoolEv.barOk?] at hc
  | bar _ _ hbm =>
    obtain ⟨hev, hc⟩ := Cfg.barMove_bars hbm
    refine ⟨fun c h => ?_, fun x hx c h => ?_⟩
    · rcases hc with ⟨-, hids, -⟩ | ⟨hids, -⟩ <;> rw [hids]
      · exact List.mem_append_left _ h
      · exact h
    · rcases hev x hx with ⟨c', hc', hm⟩ | ⟨r, e, he⟩
      · rw [h] at hc'; cases hc'; exact hm
      · rw [he] at h; cases h

/-- **Every barrier a run without a fault names, by an event that does not fault, exists at its
end.** -/
theorem Reach.barOk_mem {p : Prog σ μ ε E C R M} {po : POrc} {k₀ k : Cfg σ μ E C R}
    {l : List (Ev E M)} (h : Reach p po k₀ l k) :
    ∀ x ∈ l, ∀ c, x.2.barOk? = some c → c ∈ k.bars.map Bar.id := by
  induction h with
  | refl => intro x hx; cases hx
  | tail _ hs ih =>
    obtain ⟨hmono, hnew⟩ := hs.cases.barOk_mem
    intro x hx c hc
    rcases List.mem_append.mp hx with hx | hx
    · exact hmono c (ih x hx c hc)
    · exact hnew x hx c hc

/-- The moves of a run without a fault, by their log. -/
theorem ReachMoves.barOk_mem {p : Prog σ μ ε E C R M} {po : POrc} {k₀ k : Cfg σ μ E C R}
    {ms : List (Tid × List (Ev E M))} (h : ReachMoves p po k₀ ms k) :
    ∀ x ∈ logOf ms, ∀ c, x.2.barOk? = some c → c ∈ k.bars.map Bar.id :=
  h.reach.barOk_mem

/-- **A move's barrier events do not fault**: each is a creation, an arrival, a leave or a drop,
naming its barrier (`PoolEv.barOk?`), or a rendezvous event. Barrier faults come only from faulting
moves. -/
theorem StepCase.barOk_of_isBar {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R}
    {i : Tid} {l : List (Ev E M)} (h : StepCase p po k i l k') :
    ∀ e ∈ l, e.2.isBarOrRdv = true → (∃ c, e.2.barOk? = some c) ∨ ∃ r x, e.2 = .rdv r x := by
  cases h with
  | @step th c l₁ nx s' hth _ _ _ =>
    intro e he hb
    rw [step_noBar p i th.next l₁ _ _ nx e he] at hb; cases hb
  | join =>
    intro e he hb
    simp only [List.mem_singleton] at he; subst he; simp [PoolEv.isBarOrRdv] at hb
  | wake => intro e he; cases he
  | detach =>
    intro e he hb
    simp only [List.mem_singleton] at he; subst he; simp [PoolEv.isBarOrRdv] at hb
  | bar _ _ hbm =>
    intro e he _
    exact ((Cfg.barMove_bars hbm).1 e he).imp (fun ⟨c, hc, _⟩ => ⟨c, hc⟩) id

/-- **The barrier events of a run without a fault do not fault** (`StepCase.barOk_of_isBar`), or
are rendezvous events. -/
theorem Reach.barOk_of_isBar {p : Prog σ μ ε E C R M} {po : POrc} {k₀ k : Cfg σ μ E C R}
    {l : List (Ev E M)} (h : Reach p po k₀ l k) :
    ∀ e ∈ l, e.2.isBarOrRdv = true → (∃ c, e.2.barOk? = some c) ∨ ∃ r x, e.2 = .rdv r x := by
  induction h with
  | refl => intro _ h; cases h
  | tail _ hs ih =>
    intro e he
    exact (List.mem_append.mp he).elim (ih e) (hs.cases.barOk_of_isBar e)

end Exist

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency
variable {E M : Type}

/-! ## The runs that end at their first fault keep their barriers apart -/

section Apart

variable {σ μ ε C R : Type}

/-- **No failed join names an object of the log**: no entry is a failed join of a barrier or a
rendezvous that an event of the log names without faulting (`PoolEv.objOk?`). The pool's runs can
have one (a join of an object's id finds no thread there and faults with `badJoin c .absent`), and
then they do not keep their objects apart (`FVM.Tests.Memory.Binding.RunPo`); the hypothesis
excludes it. -/
def NoBarJoin (L : List (Ev E M)) : Prop :=
  ∀ x ∈ L, ∀ c, x.2.objOk? = some c → ∀ y ∈ L, ∀ why, y.2 ≠ .badJoin c why

end Apart

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding
variable {E M : Type}

section Apart

variable {σ μ ε C R : Type}

/-- **What an event that is neither a barrier event nor global names**: the thread its spawn,
join, failed join or detach names. -/
theorem PoolEv.names_of_isBar {pe : PoolEv E M} {c : Tid} (hb : pe.isBarOrRdv = false)
    (hg : pe.global = false) (h : pe.names c = true) :
    (∃ kd, pe = .spawn c kd) ∨ pe = .join c ∨ (∃ why, pe = .badJoin c why) ∨ pe = .detach c := by
  cases pe <;> simp_all [PoolEv.names, PoolEv.isBarOrRdv, PoolEv.global]

/-- **A thread a spawn, a join or a detach of the log names exists**, in a configuration that
agrees with the log. -/
theorem ShapeInv.has_of_spawnJoin {k₀ k : Cfg σ μ E C R} {L : List (Ev E M)}
    (hI : ShapeInv k₀ k L) {y : Ev E M} (hy : y ∈ L) {t : Tid}
    (ht : (∃ kd, y.2 = .spawn t kd) ∨ y.2 = .join t ∨ y.2 = .detach t) : k.has t = true := by
  obtain ⟨u, pe⟩ := y
  change (∃ kd, pe = .spawn t kd) ∨ pe = .join t ∨ pe = .detach t at ht
  rcases ht with ⟨kd, rfl⟩ | rfl | rfl
  · exact (hI.has t).mpr (.inr ⟨u, kd, hy⟩)
  · have := (hI.joined t).mpr (.inr ⟨u, hy⟩)
    cases hg : k.get t with
    | none => simp [Cfg.joinedB, hg] at this
    | some v => simp [Cfg.has, hg]
  · have := (hI.detached t).mpr (.inr ⟨u, hy⟩)
    cases hg : k.get t with
    | none => simp [Cfg.detachedB, hg] at this
    | some v => simp [Cfg.has, hg]

/-- **The events of a move that faults** are the moving thread's own events, a failed join or a
barrier fault: none is a spawn, a join, or a barrier event that does not fault. -/
theorem MoveFault.evs {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} {f : Fault ε} (h : MoveFault p po k i l f k') :
    ∀ e ∈ l, (∃ x, e.2 = .ev x) ∨ (∃ a, e.2 = .mem a) ∨ (∃ t why, e.2 = .badJoin t why) ∨
      ∃ b why, e.2 = .badBar b why := by
  unfold MoveFault move at h
  cases hth : k.get i with
  | none => simp [hth] at h
  | some th =>
    simp only [hth] at h
    cases hst : th.status with
    | done r => simp [hst] at h
    | run c =>
      simp only [hst, Option.some.injEq] at h
      cases hr : (p.step i c).run (po.thr i) (k.stateOf p th) with
      | div s => rw [hr] at h; cases h
      | ret l₁ q =>
        rw [hr] at h
        obtain ⟨r, s'⟩ := q
        have own : ∀ e ∈ (tagEv i l₁ ++ tagMem p i k.mem (p.L.get s') : List (Ev E M)),
            (∃ x, e.2 = .ev x) ∨ (∃ a, e.2 = .mem a) ∨ (∃ t why, e.2 = .badJoin t why) ∨
              ∃ b why, e.2 = .badBar b why := fun e he =>
          ((ownEvs_tag (M := M) p i l₁ k.mem (p.L.get s')) e he).2.elim .inl
            (fun h => .inr (.inl h))
        cases r with
        | error e =>
          simp only [Cfg.answerT, Cfg.answer, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, -⟩ := h
          exact own
        | ok nx =>
          simp only [Cfg.answerT, Cfg.answer] at h
          split at h
          · rename_i f' hf
            obtain ⟨t, rfl⟩ := Next.fault_join hf
            simp only [T.ret.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -, -⟩ := h
            intro e he
            rcases List.mem_append.mp he with he | he
            · exact own e he
            · simp only [Fault.evs, List.mem_singleton] at he; subst he
              exact .inr (.inr (.inl ⟨t, .self, rfl⟩))
          · simp at h
    | blocked w =>
      simp only [hst] at h
      cases w with
      | bar q =>
        obtain ⟨b, why, -, rfl, -⟩ := Cfg.barMove_err h
        intro e he; simp only [List.mem_singleton] at he; subst he
        exact .inr (.inr (.inr ⟨b, why, rfl⟩))
      | join t g =>
        simp only [Cfg.resume] at h
        intro e he
        cases hu : k.get t with
        | none =>
          simp only [hu, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, -⟩ := h
          simp only [List.mem_singleton] at he; subst he
          exact .inr (.inr (.inl ⟨t, .absent, rfl⟩))
        | some u =>
          simp only [hu] at h
          cases hus : u.status with
          | run _ | blocked _ =>
            simp only [hus] at h
            split at h
            · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, -, -⟩ := h
              simp only [List.mem_singleton] at he; subst he
              exact .inr (.inr (.inl ⟨t, .detached, rfl⟩))
            · split at h
              · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, -, -⟩ := h
                simp only [List.mem_singleton] at he; subst he
                exact .inr (.inr (.inl ⟨t, .pending, rfl⟩))
              · cases h
          | done v =>
            simp only [hus] at h
            split at h
            · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, -, -⟩ := h
              simp only [List.mem_singleton] at he; subst he
              exact .inr (.inr (.inl ⟨t, .joined, rfl⟩))
            split at h
            · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, -, -⟩ := h
              simp only [List.mem_singleton] at he; subst he
              exact .inr (.inr (.inl ⟨t, .detached, rfl⟩))
            · simp at h
      | detach t c =>
        simp only [Cfg.resume] at h
        intro e he
        repeat' split at h
        all_goals
          first
          | (simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
             obtain ⟨rfl, -, -⟩ := h
             simp only [List.mem_singleton] at he; subst he
             exact .inr (.inr (.inl ⟨_, _, rfl⟩)))
          | simp at h
      | cond q c =>
        simp only [Cfg.resume] at h
        split at h
        · simp at h
        · cases h

end Apart

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency
variable {E M : Type}

section Apart

variable {σ μ ε C R : Type}

/-- **A log keeps its objects apart** when the objects its events name without faulting are
barriers or rendezvous of a configuration whose objects are sound (`Cfg.ObjsOk`: no object is a
thread), its entries' threads and the threads its spawns, joins and detaches name are threads of
that configuration, and no thread tries to join an object of the log (`NoBarJoin`). -/
theorem barApart_of {k : Cfg σ μ E C R} {L : List (Ev E M)} (hO : k.ObjsOk)
    (hobj : ∀ x ∈ L, ∀ c, x.2.objOk? = some c → c ∈ k.bars.map Bar.id ∨ c ∈ k.rdvs.map Rdv.id)
    (htag : ∀ y ∈ L, k.has y.1 = true)
    (hnm : ∀ y ∈ L, ∀ t, (∃ kd, y.2 = .spawn t kd) ∨ y.2 = .join t ∨ y.2 = .detach t →
      k.has t = true)
    (hj : NoBarJoin L) : BarApart L := by
  intro x hx c hc y hy
  have hcb := hobj x hx c hc
  have hnot : ∀ t, k.has t = true → t ≠ c := fun t ht htc => by
    rw [htc, hO.not_has hcb] at ht; cases ht
  refine ⟨hnot _ (htag y hy), fun hyb hyg => ?_⟩
  cases hn : y.2.names c with
  | false => rfl
  | true =>
    exfalso
    rcases PoolEv.names_of_isBar hyb hyg hn with h | h | ⟨why, h⟩ | h
    · exact hnot c (hnm y hy c (.inl h)) rfl
    · exact hnot c (hnm y hy c (.inr (.inl h))) rfl
    · exact hj x hx c hc y hy why h
    · exact hnot c (hnm y hy c (.inr (.inr h))) rfl

end Apart

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding
variable {E M : Type}

section Apart

variable {σ μ ε C R : Type}

/-- **Every object a run without a fault names, by an event that does not fault, exists at its
end**: a barrier (`Reach.barOk_mem`) or a rendezvous (`MeetInv`), from a start whose rendezvous
number their meetings soundly. -/
theorem Reach.objOk_mem {p : Prog σ μ ε E C R M} {po : POrc} {k₀ k : Cfg σ μ E C R}
    {L : List (Ev E M)} (h : Reach p po k₀ L k) (h0 : k₀.RdvsOk) :
    ∀ x ∈ L, ∀ c, x.2.objOk? = some c → c ∈ k.bars.map Bar.id ∨ c ∈ k.rdvs.map Rdv.id := by
  intro x hx c hc
  rcases PoolEv.objOk?_cases hc with hb | ⟨e, he⟩
  · exact .inl (h.barOk_mem x hx c hb)
  · obtain ⟨o, ho⟩ := ((h.toPostUB (u := .stop) (ε := ε)).meetInv h0).named x hx c e he
    exact .inr (Cfg.mem_rdvIds ho)

/-- **A run without a fault keeps its objects apart**, from a start that agrees with the empty
log and whose objects are sound (`Cfg.ObjsOk`, as `Cfg.init`), when no thread tries to join an
object of the log. -/
theorem Reach.barApart {p : Prog σ μ ε E C R M} {po : POrc} {k₀ k : Cfg σ μ E C R}
    {L : List (Ev E M)} (h : Reach p po k₀ L k) (h0 : ShapeInv k₀ k₀ ([] : List (Ev E M)))
    (hO : k₀.ObjsOk) (hj : NoBarJoin L) : BarApart L := by
  have hP := h.toPostUB (u := .stop) (ε := ε)
  have hI := (hP.shape h0).1
  exact barApart_of (hP.objsOk h0 hO) (h.objOk_mem hO.meets) h.tags_has
    (fun y hy t ht => hI.has_of_spawnJoin hy ht) hj

/-- **A run that ends at its first fault keeps its objects apart**, from a start that agrees with
the empty log and whose objects are sound (`Cfg.ObjsOk`, as `Cfg.init`), when no thread tries to
join an object of the log: an entry's thread exists at the end of the run without the fault
(`Reach.tags_has`), so does a thread a spawn or a join names (`ShapeInv`), and the barriers and
rendezvous are no thread (`Cfg.ObjsOk`); the faulting move adds the moving thread's own events, a
failed join, or a barrier fault (`MoveFault.evs`). -/
theorem PostUB.FaultRun.stop_barApart {p : Prog σ μ ε E C R M} {po : POrc} {k₀ : Cfg σ μ E C R}
    {L : List (Ev E M)} {i : Tid} {f : Fault ε} (h : PostUB.FaultRun .stop p po k₀ L i f)
    (h0 : ShapeInv k₀ k₀ ([] : List (Ev E M))) (hO : k₀.ObjsOk) (hj : NoBarJoin L) :
    BarApart L := by
  obtain ⟨l, k, l', k', hr, he, rfl⟩ := h
  have hP := hr.toPostUB (u := .stop) (ε := ε)
  have hI := (hP.shape h0).1
  obtain ⟨hhas, htag', -⟩ := move_tags he
  have hev := MoveFault.evs he
  refine barApart_of (hP.objsOk h0 hO) (fun x hx c hc => ?_) (fun y hy => ?_)
    (fun y hy t ht => ?_) hj
  · rcases List.mem_append.mp hx with hx | hx
    · exact hr.objOk_mem hO.meets x hx c hc
    · exfalso
      rcases hev x hx with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
        simp [h, PoolEv.objOk?] at hc
  · rcases List.mem_append.mp hy with hy | hy
    · exact hr.tags_has y hy
    · rw [htag' y hy]; exact hhas
  · rcases List.mem_append.mp hy with hy | hy
    · exact hI.has_of_spawnJoin hy ht
    · exfalso
      rcases hev y hy with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> simp [h] at ht

/-- **The moves of a run that ends at its first fault keep their objects apart**
(`PostUB.FaultRun.stop_barApart`). -/
theorem StopMoves.barApart {p : Prog σ μ ε E C R M} {po : POrc} {k₀ : Cfg σ μ E C R}
    {ms : List (Tid × List (Ev E M))} (h : StopMoves (ε := ε) p po k₀ ms)
    (h0 : ShapeInv k₀ k₀ ([] : List (Ev E M))) (hO : k₀.ObjsOk) (hj : NoBarJoin (logOf ms)) :
    BarApart (logOf ms) := by
  obtain ⟨ms₀, k, k', i, l, f, hr, -, he, rfl⟩ := h
  have hL : logOf (ms₀ ++ [(i, l)]) = logOf ms₀ ++ l := by simp
  rw [hL] at hj ⊢
  exact PostUB.FaultRun.stop_barApart (f := f) (i := i) ⟨logOf ms₀, k, l, k', hr.reach, he, rfl⟩ h0
    hO hj

end Apart

/-! ## Programs that never request a barrier's creation -/

section NoNew

variable {σ μ ε C R : Type}

/-- **A program that never requests a barrier's creation**: no step ends blocked on one, whatever
its exit order. -/
def Prog.NoNewBarReq (p : Prog σ μ ε E C R M) : Prop :=
  ∀ i c o s l nx s', (p.step i c).run o s = .ret l (.ok nx, s') →
    ∀ n st f eo, nx ≠ .block (.bar (.new n st f eo))

/-- **No thread waits on a barrier's creation**, whatever its exit order. -/
def Cfg.NoNewBarWait (k : Cfg σ μ E C R) : Prop :=
  ∀ t th, k.get t = some th → ∀ n s f eo, th.status ≠ .blocked (.bar (.new n s f eo))

theorem Cfg.init_noNewBarWait (m : μ) (s₀ : σ) (c₀ : C) :
    (Cfg.init (R := R) (E := E) m s₀ c₀).NoNewBarWait := by
  intro t th h n s f eo hq
  simp only [Cfg.init, Cfg.get, List.find?_cons, List.find?_nil] at h
  split at h <;> cases h
  cases hq

/-- **A move of a program that never requests a barrier's creation** leaves no thread waiting on
one, and its barrier events are arrivals, leaves, drops and rendezvous events. -/
theorem StepCase.noNewBar {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} (hp : p.NoNewBarReq) (h : StepCase p po k i l k') (hk : k.NoNewBarWait) :
    k'.NoNewBarWait ∧ ∀ e ∈ l, e.2.isBarOrRdv = true →
      (∃ c, e.2.barOk? = some c ∧ ∀ c', e.2 ≠ .newBar c') ∨ ∃ r x, e.2 = .rdv r x := by
  cases h with
  | @step th c l₁ nx s' hth hst hrun _ =>
    have hnx := hp i c _ _ _ _ _ hrun
    refine ⟨fun t u h n s f eo hq => ?_, fun e he hb => ?_⟩
    · rw [Cfg.get_after p k hth] at h
      split at h
      · cases h
        cases nx with
        | block w =>
          simp only [Next.status, Status.blocked.injEq] at hq; subst hq; exact hnx n s f eo rfl
        | _ => simp [Next.status] at hq
      · cases hg : k.get t with
        | some v => rw [hg] at h; cases h; exact hk t _ hg n s f eo hq
        | none =>
          rw [hg, Option.none_or] at h
          obtain ⟨-, hm⟩ := Next.find?_child h
          cases nx <;> simp [Next.child] at hm
          subst hm; cases hq
    · rw [step_noBar p i th.next l₁ _ _ nx e he] at hb; cases hb
  | @join th u t f r hth hst hu hus _ =>
    refine ⟨fun t' v h n s g eo hq => ?_, fun e he hb => ?_⟩
    · rw [Cfg.get_wake k _ hth hu (join_ne hth hst hu hus)] at h
      split at h
      · cases h; cases hq
      · split at h
        · cases h; rw [hus] at hq; cases hq
        · exact hk t' v h n s g eo hq
    · simp only [List.mem_singleton] at he; subst he; simp [PoolEv.isBarOrRdv] at hb
  | @wake th q c hth _ _ =>
    refine ⟨fun t' v h n s g eo hq => ?_, fun e he => by cases he⟩
    rw [Cfg.get_unblock k _ hth] at h
    split at h
    · cases h; cases hq
    · exact hk t' v h n s g eo hq
  | @detach th u t c hth hst hu _ _ =>
    refine ⟨fun t' v h n s g eo hq => ?_, fun e he hb => ?_⟩
    · rw [Cfg.get_detachT k _ hth hu] at h
      split at h
      · cases h; cases hq
      · split at h
        · cases h; exact hk t u hu n s g eo hq
        · exact hk t' v h n s g eo hq
    · simp only [List.mem_singleton] at he; subst he; simp [PoolEv.isBarOrRdv] at hb
  | @bar th r l' k'' hth hst hbm =>
    obtain ⟨hev, ⟨⟨n, s, f, eo, rfl⟩, -⟩ | ⟨-, hnb, st, kd, -, hst', hthr⟩⟩ :=
      Cfg.barMove_bars hbm
    · exact absurd hst (hk _ _ hth n s f eo)
    · refine ⟨fun t v h n s f eo hq => ?_, fun e he _ => ?_⟩
      · rw [Cfg.get_of_thr hthr, Cfg.get_upd (th := { th with kids := kd, status := st }) _
          (Cfg.get_id hth : th.id = i)] at h
        split at h
        · simp [hth] at h; subst h; exact hst' n s f eo hq
        · exact hk t v h n s f eo hq
      · exact (hev e he).imp (fun ⟨c, hc, _⟩ => ⟨c, hc, hnb e he⟩) id

/-- **A run without a fault of a program that never requests a barrier's creation** has arrivals,
leaves, drops and rendezvous events as its only barrier events. -/
theorem Reach.noNewBar {p : Prog σ μ ε E C R M} {po : POrc} {k₀ k : Cfg σ μ E C R}
    {l : List (Ev E M)} (hp : p.NoNewBarReq) (h : Reach p po k₀ l k) (h0 : k₀.NoNewBarWait) :
    k.NoNewBarWait ∧ ∀ e ∈ l, e.2.isBarOrRdv = true →
      (∃ c, e.2.barOk? = some c ∧ ∀ c', e.2 ≠ .newBar c') ∨ ∃ r x, e.2 = .rdv r x := by
  induction h with
  | refl => exact ⟨h0, fun _ h => by cases h⟩
  | tail _ hs ih =>
    obtain ⟨hk, hL⟩ := ih
    obtain ⟨hk', hl⟩ := hs.cases.noNewBar hp hk
    exact ⟨hk', fun e he => (List.mem_append.mp he).elim (hL e) (hl e)⟩

/-- **A run of a program that never requests a barrier's creation, ended at its first fault**:
its moves before the fault emit arrivals, leaves, drops and rendezvous events as their only barrier
events, and the faulting move none that does not fault. -/
theorem PostUB.FaultRun.stop_noNewBar {p : Prog σ μ ε E C R M} {po : POrc} {k₀ : Cfg σ μ E C R}
    {L : List (Ev E M)} {i : Tid} {f : Fault ε} (hp : p.NoNewBarReq)
    (h : PostUB.FaultRun .stop p po k₀ L i f) (h0 : k₀.NoNewBarWait) :
    ∃ l l', L = l ++ l' ∧
      (∀ e ∈ l, e.2.isBarOrRdv = true → (∃ c, e.2.barOk? = some c ∧ ∀ c', e.2 ≠ .newBar c') ∨
        ∃ r x, e.2 = .rdv r x) ∧
      ∀ e ∈ l', e.2.barOk? = none := by
  obtain ⟨l, k, l', k', hr, he, rfl⟩ := h
  refine ⟨l, l', rfl, (hr.noNewBar hp h0).2, fun e he' => ?_⟩
  rcases MoveFault.evs he e he' with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> simp [h, PoolEv.barOk?]

/-- **The moves of a run of a program that never requests a barrier's creation, ended at its first
fault** (`PostUB.FaultRun.stop_noNewBar`): the moves `ms₀` before the fault emit arrivals, leaves,
drops and rendezvous events as their only barrier events. From a start with no barrier they emit
none (`StopMoves.noBar_init`): the statement has content only from a start that already holds
barriers. -/
theorem StopMoves.noNewBar {p : Prog σ μ ε E C R M} {po : POrc} {k₀ : Cfg σ μ E C R}
    {ms : List (Tid × List (Ev E M))} (hp : p.NoNewBarReq) (h : StopMoves (ε := ε) p po k₀ ms)
    (h0 : k₀.NoNewBarWait) :
    ∃ ms₀ i l, ms = ms₀ ++ [(i, l)] ∧
      (∀ e ∈ logOf ms₀, e.2.isBarOrRdv = true → (∃ c, e.2.barOk? = some c ∧ ∀ c', e.2 ≠ .newBar c') ∨
        ∃ r x, e.2 = .rdv r x) ∧
      ∀ e ∈ l, e.2.barOk? = none := by
  obtain ⟨ms₀, k, k', i, l, f, hr, -, he, rfl⟩ := h
  refine ⟨ms₀, i, l, rfl, (hr.reach.noNewBar hp h0).2, fun e he' => ?_⟩
  rcases MoveFault.evs he e he' with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> simp [h, PoolEv.barOk?]

/-- **A move from a configuration with no barrier, none of whose threads waits on a creation**,
that emits no rendezvous event, leaves no barrier and emits no barrier event: an arrival or a drop
at a missing barrier faults, a wait for a phase of one never moves. -/
theorem StepCase.noBar_of_nil {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R}
    {i : Tid} {l : List (Ev E M)} (h : StepCase p po k i l k') (hb : k.bars = [])
    (hk : k.NoNewBarWait) (hR : NoRdv l) : k'.bars = [] ∧ NoBar l := by
  cases h with
  | @step th c l₁ nx s' hth _ _ _ =>
    exact ⟨by simpa [Cfg.after, Cfg.save] using hb, step_noBar p i th.next l₁ _ _ nx⟩
  | join =>
    refine ⟨by simpa [Cfg.wake] using hb, fun e he => ?_⟩
    simp only [List.mem_singleton] at he; subst he; rfl
  | wake => exact ⟨by simpa [Cfg.unblock] using hb, fun e he => by cases he⟩
  | detach =>
    refine ⟨by simpa using hb, fun e he => ?_⟩
    simp only [List.mem_singleton] at he; subst he; rfl
  | @bar th r l' k'' hth hst hbm =>
    obtain ⟨hev, ⟨⟨n, s, f, eo, rfl⟩, -⟩ | ⟨hids, -⟩⟩ := Cfg.barMove_bars hbm
    · exact absurd hst (hk _ _ hth n s f eo)
    · rw [hb, List.map_nil, List.map_eq_nil_iff] at hids
      refine ⟨hids, fun e he => ?_⟩
      rcases hev e he with ⟨c, -, hc⟩ | ⟨r, x, hx⟩
      · rw [hids] at hc; cases hc
      · exact absurd hx (hR e he r x)

/-- **The scope of the forms without a creation**: from a start with no barrier (as `Cfg.init`),
a run without a fault of a program that never requests a barrier's creation, with no rendezvous
event, has no barrier event at all. So the forms that ask no creation of a run cover a run with an arrival, a leave or a drop
only from a start that already holds its barriers, such as a configuration reached after the
creations. -/
theorem Reach.noBar_of_noNewBar {p : Prog σ μ ε E C R M} {po : POrc} {k₀ k : Cfg σ μ E C R}
    {l : List (Ev E M)} (hp : p.NoNewBarReq) (h : Reach p po k₀ l k) (hb : k₀.bars = [])
    (h0 : k₀.NoNewBarWait) (hR : NoRdv l) : NoBar l := by
  suffices NoRdv l → k.bars = [] ∧ k.NoNewBarWait ∧ NoBar l from (this hR).2.2
  clear hR
  induction h with
  | refl => exact fun _ => ⟨hb, h0, fun _ h => by cases h⟩
  | tail _ hs ih =>
    intro hR
    obtain ⟨hk, hw, hL⟩ := ih fun e he => hR e (List.mem_append_left _ he)
    obtain ⟨hk', hl⟩ := hs.cases.noBar_of_nil hk hw fun e he => hR e (List.mem_append_right _ he)
    exact ⟨hk', (hs.cases.noNewBar hp hw).1, fun e he =>
      (List.mem_append.mp he).elim (hL e) (hl e)⟩

/-- **From `Cfg.init`, the moves before the fault of a program that never requests a barrier's
creation, with no rendezvous event, have no barrier event** (`Reach.noBar_of_noNewBar`). -/
theorem StopMoves.noBar_init {p : Prog σ μ ε E C R M} {po : POrc} {m : μ} {s₀ : σ} {c₀ : C}
    {ms : List (Tid × List (Ev E M))} (hp : p.NoNewBarReq)
    (h : StopMoves (ε := ε) p po (Cfg.init m s₀ c₀) ms) (hR : NoRdv (logOf ms)) :
    ∃ ms₀ i l, ms = ms₀ ++ [(i, l)] ∧ NoBar (logOf ms₀) := by
  obtain ⟨ms₀, k, k', i, l, f, hr, -, -, rfl⟩ := h
  refine ⟨ms₀, i, l, rfl, hr.reach.noBar_of_noNewBar hp rfl (Cfg.init_noNewBarWait _ _ _) ?_⟩
  exact fun e he => hR e (by simp only [logOf_append]; exact List.mem_append_left _ he)

end NoNew

/-! ## The creations of a run are fresh

A move that does not fault emits its thread's own events, its memory events and its spawn, a join,
or one barrier event that names a barrier, or one rendezvous event (`StepCase.evs_cases`); a
creation, a barrier's or a rendezvous's (`StepCase.rdv_new`), comes alone in its move, and names
its creator's next child, which is no thread, no barrier and no rendezvous of the configuration it
is made in (`Cfg.next_fresh`, `Cfg.next_fresh_rdv`). Every thread that moves exists after the run
(`ReachMoves.has`). -/

section Fresh

variable {σ μ ε C R : Type}

/-- **The events of a move that does not fault**: each is of the moving thread, and is its own
event, a memory event, a spawn of either kind, a join, an arrival of either kind, a leave, a test,
a drop, a free, a rendezvous event or a detach, or the creation of its next child, alone in the
move. -/
theorem StepCase.evs_cases {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} (h : StepCase p po k i l k') {x : Ev E M} (hx : x ∈ l) :
    x.1 = i ∧ ((∃ e, x.2 = .ev e) ∨ (∃ a, x.2 = .mem a) ∨ (∃ u kd, x.2 = .spawn u kd) ∨
      (∃ u, x.2 = .join u) ∨ (∃ th, k.get i = some th ∧ x.2 = .newBar th.next ∧ l = [x]) ∨
      (∃ c n kd nd, x.2 = .arrive c n kd nd) ∨ (∃ c n d, x.2 = .leave c n d) ∨
      (∃ c n m d, x.2 = .test c n m d) ∨ (∃ c n kd, x.2 = .drop c n kd) ∨ (∃ c, x.2 = .free c) ∨
      (∃ r e, x.2 = .rdv r e) ∨ ∃ u, x.2 = .detach u) := by
  cases h with
  | @step th c l₁ nx s' hth _ _ _ =>
    simp only [tagEv, tagMem, tagAccs, List.mem_append, List.mem_map] at hx
    rcases hx with (⟨e, -, rfl⟩ | ⟨a, -, rfl⟩) | hx
    · exact ⟨rfl, .inl ⟨e, rfl⟩⟩
    · exact ⟨rfl, .inr (.inl ⟨a, rfl⟩)⟩
    · cases nx <;> simp only [Next.evs, List.mem_singleton, List.not_mem_nil] at hx
      subst hx
      exact ⟨rfl, .inr (.inr (.inl ⟨_, _, rfl⟩))⟩
  | join =>
    simp only [List.mem_singleton] at hx; subst hx
    exact ⟨rfl, .inr (.inr (.inr (.inl ⟨_, rfl⟩)))⟩
  | wake => cases hx
  | @bar th r l k' hth _ hbm =>
    obtain ⟨pe, st, rfl, -, -, hpe⟩ := Cfg.barMove_ok hbm
    have hc := (Cfg.barMove_bars hbm).1 x hx
    simp only [List.mem_singleton] at hx; subst hx
    refine ⟨rfl, .inr (.inr (.inr (.inr ?_)))⟩
    cases pe with
    | newBar c' =>
      rcases hpe with ⟨hne, -⟩ | ⟨heq | heq, -⟩
      · exact absurd rfl (hne c').1
      · exact .inl ⟨th, hth, heq, rfl⟩
      · cases heq
    | arrive c' n kd nd => exact .inr (.inl ⟨c', n, kd, nd, rfl⟩)
    | leave c' n d => exact .inr (.inr (.inl ⟨c', n, d, rfl⟩))
    | test c' n m d => exact .inr (.inr (.inr (.inl ⟨c', n, m, d, rfl⟩)))
    | drop c' n kd => exact .inr (.inr (.inr (.inr (.inl ⟨c', n, kd, rfl⟩))))
    | free c' => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨c', rfl⟩)))))
    | rdv r' e => exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨r', e, rfl⟩))))))
    | _ =>
      rcases hc with ⟨c, hc, -⟩ | ⟨r', e, he⟩
      · simp [PoolEv.barOk?] at hc
      · cases he
  | detach =>
    simp only [List.mem_singleton] at hx; subst hx
    exact ⟨rfl, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, rfl⟩))))))))))⟩

/-- **Every thread that moves in a run without a fault exists after it.** -/
theorem ReachMoves.has {p : Prog σ μ ε E C R M} {po : POrc} {k₀ k : Cfg σ μ E C R}
    {ms : List (Tid × List (Ev E M))} (h : ReachMoves p po k₀ ms k) :
    ∀ γ ∈ ms, k.has γ.1 = true := by
  induction h with
  | refl => intro γ hγ; cases hγ
  | tail _ hs ih =>
    intro γ hγ
    rcases List.mem_append.mp hγ with hγ | hγ
    · exact hs.cases.has_mono (ih γ hγ)
    · simp only [List.mem_singleton] at hγ; subst hγ
      exact hs.cases.has_mono hs.cases.has

/-- **A move's creation is fresh**: its id, the creator's next child, is no thread and no barrier
of the configuration it is made in, when that configuration's ids form a spawn tree and its
barriers are no thread (`Cfg.IdsOk`, `Cfg.BarIds`). -/
theorem Cfg.next_fresh {k : Cfg σ μ E C R} (hk : k.IdsOk) (hb : k.BarIds) {i : Tid}
    {th : Thr σ μ E C R} (hth : k.get i = some th) :
    k.has th.next = false ∧ th.next ∉ k.bars.map Bar.id := by
  have hmem := Cfg.get_mem hth
  refine ⟨by simp [Cfg.has, hk.fresh hmem], fun hc => ?_⟩
  obtain ⟨o, ho, hoid⟩ := List.mem_map.mp hc
  exact (hb o ho th hmem).2 th.kids (Nat.le_refl _) (by rw [hoid]; exact List.suffix_refl _)

/-- **A move's creation is no rendezvous**: its id, the creator's next child, is no rendezvous of
the configuration it is made in, when that configuration's rendezvous are fresh against its threads
(`Cfg.RdvIdsOk`). -/
theorem Cfg.next_fresh_rdv {k : Cfg σ μ E C R} (hR : k.RdvIdsOk) {i : Tid}
    {th : Thr σ μ E C R} (hth : k.get i = some th) : th.next ∉ k.rdvs.map Rdv.id := by
  intro hc
  obtain ⟨o, ho, hoid⟩ := List.mem_map.mp hc
  exact (hR o ho th (Cfg.get_mem hth)).2 th.kids (Nat.le_refl _)
    (by rw [hoid]; exact List.suffix_refl _)

/-- **A rendezvous's creation comes alone in its move**, and its id is the mover's next child. -/
theorem StepCase.rdv_new {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} (h : StepCase p po k i l k') {x : Ev E M} (hx : x ∈ l) {r : Tid}
    (hr : x.2 = .rdv r .new) : ∃ th, k.get i = some th ∧ r = th.next ∧ l = [x] := by
  cases h with
  | @step th c l₁ nx s' hth _ _ _ =>
    have := step_noBar p i th.next l₁ _ _ nx x hx
    rw [hr] at this; cases this
  | join => simp only [List.mem_singleton] at hx; subst hx; cases hr
  | wake => cases hx
  | detach => simp only [List.mem_singleton] at hx; subst hx; cases hr
  | @bar th q l' k'' hth _ hbm =>
    obtain ⟨pe, st, rfl, -, -, hpe⟩ := Cfg.barMove_ok hbm
    simp only [List.mem_singleton] at hx; subst hx
    simp only at hr; subst hr
    rcases hpe with ⟨hne, -⟩ | ⟨heq | heq, -⟩
    · exact absurd rfl (hne r).2
    · cases heq
    · cases heq; exact ⟨th, hth, rfl, rfl⟩

end Fresh

end FVM.Concurrency
