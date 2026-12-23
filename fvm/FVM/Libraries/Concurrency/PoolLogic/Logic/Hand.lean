import FVM.Libraries.Concurrency.PoolLogic.Logic.Ghost
import FVM.Libraries.Concurrency.Pool.Reach

/-!
# Join permissions handed over at a join

Provisional: a thread that finishes holding the join permissions of threads it did not join loses
them (`PoolLogic.Logic.Ghost`, "The join permission"): nobody may join those threads. **The
hand-over** gives them to the thread that joins it. A component that hands over names, for each
specification index `x`, the permissions a finished thread of index `x` hands over (`estOf es x`,
for `es : X → Option (Perms X)`, nothing when `es x = none`); the step that finishes a thread must
find them in its view (the component's end condition), and the join of a thread of index `xt` moves
them to the joiner (`Ghost.joinH`), whose view after the join is its own without the joined thread's
permission, with them besides (`Perms.handed`). So a thread may join a thread spawned by a thread it
joined: a parent spawns `A`, `A` spawns `B` and finishes holding `B`'s permission, which it hands
over; the parent joins `A`, then `B`.

Holds: the hand-over's data (`Perms.handed`, `estOf`, `Ghost.joinH`), and what the agreement keeps
beside `HoldOk` for it: no chain of holders comes back (`Ghost.Acyclic`), so a joiner never receives
its own permission (`HoldOk.joinH`); and every finished thread not joined yet holds what it hands
over (`EstOk`). Every move of the pool keeps both.

Hand-overs are keyed by index, not by thread: `estOf es x` names fixed thread ids, so every thread
of index `x` hands over the permissions of the same threads. Threads that share an index cannot
each hand over a child of their own, whose id differs from one to the other, unless the index names
the child (an index type that carries the child's id). This is coarser than hand-overs per thread,
which the component does not give.
-/

namespace FVM.Concurrency

variable {σ μ E C R X : Type}

namespace Perms

/-- `P` without the permission to join `t`, with the permissions `Q` names besides (`P`'s where
both name one): the joiner's after it joined `t`, which handed it `Q` (`Ghost.joinH`). -/
def handed (P : Perms X) (t : Tid) (Q : Perms X) : Perms X :=
  fun u => if u = t then none else (P u).or (Q u)

/-- Handing nothing over is the join's erasure. -/
@[simp] theorem handed_empty (P : Perms X) (t : Tid) : P.handed t empty = P.erase t := by
  funext u; simp [handed, erase, empty]

end Perms

/-- **What a finished thread of index `x` hands over at its join**, for the hand-overs `es`: the
permissions `es x` names, none when `es x = none`. They name fixed thread ids, the same for every
thread of index `x`. -/
def estOf (es : X → Option (Perms X)) (x : X) : Perms X := (es x).getD Perms.empty

namespace Ghost

/-- **After thread `i` joined `t`, which hands over the permissions `Q` names**: nobody may join
`t` any more, and `i` may join each thread `t` might join that `Q` names. -/
def joinH (g : Ghost X) (i t : Tid) (Q : Perms X) : Ghost X :=
  { g with hold := fun u => if u = t then none
      else if g.hold u = some t ∧ (Q u).isSome = true then some i else g.hold u }

/-- `a`'s permission leads to `b` along the holders: it is held by `b`, or by a thread whose
permission leads to `b`. -/
abbrev Reach (g : Ghost X) (a b : Tid) : Prop :=
  Relation.TransGen (fun u h => g.hold u = some h) a b

/-- **No chain of holders comes back**: no thread's permission leads to itself. -/
def Acyclic (g : Ghost X) : Prop := ∀ u, ¬ g.Reach u u

/-- The start holds no permission: no chain. -/
theorem start_acyclic (ix : Tid → X) : (start ix).Acyclic := by
  intro u h
  cases h with
  | single h => simp [start] at h
  | tail _ h => simp [start] at h

/-- A ghost state each of whose holder edges is a chain of `g`'s keeps `g`'s acyclicity. -/
theorem Acyclic.of_edges {g g' : Ghost X} (h : g.Acyclic)
    (he : ∀ a b, g'.hold a = some b → g.Reach a b) : g'.Acyclic := by
  have key : ∀ a b, g'.Reach a b → g.Reach a b := by
    intro a b hr
    induction hr with
    | single hab => exact he _ _ hab
    | tail _ hbc ih => exact Relation.TransGen.trans ih (he _ _ hbc)
  exact fun u hu => h u (key u u hu)

/-- **A join or a detach keeps the holders acyclic.** -/
theorem Acyclic.join {g : Ghost X} (h : g.Acyclic) (t : Tid) : (g.join t).Acyclic :=
  h.of_edges fun a b hab => by
    simp only [Ghost.join] at hab
    split at hab
    · cases hab
    · exact .single hab

/-- **A join with a hand-over keeps the holders acyclic**: a permission `t` held goes to `t`'s
holder, along a chain there was. -/
theorem Acyclic.joinH {g : Ghost X} {i t : Tid} (Q : Perms X) (h : g.Acyclic)
    (hti : g.hold t = some i) : (g.joinH i t Q).Acyclic :=
  h.of_edges fun a b hab => by
    simp only [Ghost.joinH] at hab
    split at hab
    · cases hab
    · split at hab
      · rename_i hc
        cases hab
        exact .tail (.single hc.1) hti
      · exact .single hab

/-- **A spawn keeps the holders acyclic**: the child, which nobody held and which held nothing,
is held by the parent and holds what the parent held. -/
theorem Acyclic.spawn {g : Ghost X} {i n : Tid} {x : X} {Q : Perms X} (h : g.Acyclic)
    (hn : g.hold n = none) (hnh : ∀ t, g.hold t ≠ some n) (hin : i ≠ n)
    (hQ : Q.Sub (g.perms i)) : (g.spawn i n x Q).Acyclic := by
  have hQi : ∀ a, (Q a).isSome = true → g.hold a = some i := fun a ha => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp ha
    exact (perms_eq_some (hQ a y hy)).1
  have edge : ∀ a b, (g.spawn i n x Q).hold a = some b →
      (a = n ∧ b = i) ∨ (a ≠ n ∧ ((b = n ∧ g.hold a = some i) ∨ (b ≠ n ∧ g.hold a = some b))) := by
    intro a b hab
    simp only [Ghost.spawn] at hab
    by_cases han : a = n
    · simp only [han, ite_true, Option.some.injEq] at hab
      exact .inl ⟨han, hab.symm⟩
    · simp only [han, ite_false] at hab
      by_cases hq : (Q a).isSome = true
      · simp only [hq, ite_true, Option.some.injEq] at hab
        exact .inr ⟨han, .inl ⟨hab.symm, hQi a hq⟩⟩
      · simp only [hq, Bool.false_eq_true, ite_false] at hab
        exact .inr ⟨han, .inr ⟨fun hb => hnh a (hb ▸ hab), hab⟩⟩
  let φ : Tid → Tid := fun b => if b = n then i else b
  have hφn : φ n = i := by simp [φ]
  have hφ : ∀ b, b ≠ n → φ b = b := fun b hb => by simp [φ, hb]
  have key : ∀ a b, (g.spawn i n x Q).Reach a b →
      (a = n → b = i ∨ g.Reach i (φ b)) ∧ (a ≠ n → g.Reach a (φ b)) := by
    intro a b hr
    induction hr with
    | single hab =>
      rcases edge _ _ hab with ⟨ha, hb⟩ | ⟨ha, ⟨hb, hh⟩ | ⟨hb, hh⟩⟩
      · exact ⟨fun _ => .inl hb, fun h' => absurd ha h'⟩
      · exact ⟨fun h' => absurd h' ha, fun _ => by rw [hb, hφn]; exact .single hh⟩
      · exact ⟨fun h' => absurd h' ha, fun _ => by rw [hφ _ hb]; exact .single hh⟩
    | @tail b c _ hbc ih =>
      rcases edge _ _ hbc with ⟨hb, hc⟩ | ⟨hb, ⟨hc, hh⟩ | ⟨hc, hh⟩⟩
      · refine ⟨fun _ => .inl hc, fun ha => ?_⟩
        have := ih.2 ha
        rw [hb, hφn] at this
        rw [hc, hφ i hin]; exact this
      · subst hc
        rw [hφn]
        refine ⟨fun ha => .inr ?_, fun ha => ?_⟩
        · rcases ih.1 ha with hbi | hr
          · subst hbi; exact .single hh
          · rw [hφ _ hb] at hr; exact .tail hr hh
        · have hr := ih.2 ha
          rw [hφ _ hb] at hr
          exact .tail hr hh
      · rw [hφ _ hc]
        refine ⟨fun ha => .inr ?_, fun ha => ?_⟩
        · rcases ih.1 ha with hbi | hr
          · subst hbi; exact .single hh
          · rw [hφ _ hb] at hr; exact .tail hr hh
        · have hr := ih.2 ha
          rw [hφ _ hb] at hr
          exact .tail hr hh
  intro u hu
  by_cases hun : u = n
  · rcases (key u u hu).1 hun with hui | hr
    · exact hin (hui ▸ hun)
    · rw [hun, hφn] at hr; exact h i hr
  · have hr := (key u u hu).2 hun
    rw [hφ _ hun] at hr
    exact h u hr

/-- The joiner's permissions after a join with a hand-over of `Q`, which the joined thread held:
its own without `t`'s, with `Q`'s. -/
theorem joinH_perms_self {g : Ghost X} {i t : Tid} {Q : Perms X} (hac : g.Acyclic)
    (hhold : g.hold t = some i) (hQ : Q.Sub (g.perms t)) :
    (g.joinH i t Q).perms i = (g.perms i).handed t Q := by
  funext w
  simp only [perms, joinH, Perms.handed]
  by_cases hwt : w = t
  · simp [hwt]
  · simp only [hwt, ite_false]
    cases hq : Q w with
    | some y =>
      obtain ⟨hh, rfl⟩ := perms_eq_some (hQ w y hq)
      have hti : t ≠ i := by
        intro e; subst e; exact hac t (.single hhold)
      simp [hh, hti]
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, and_false, ite_false, Option.or_none]

/-- The other threads' permissions after a join with a hand-over: kept. -/
theorem joinH_perms_other {g : Ghost X} {i t : Tid} {Q : Perms X} (hhold : g.hold t = some i)
    {j : Tid} (hji : j ≠ i) (hjt : j ≠ t) : (g.joinH i t Q).perms j = g.perms j := by
  funext w
  simp only [perms, joinH]
  by_cases hwt : w = t
  · subst hwt; simp [hhold, Ne.symm hji]
  · simp only [hwt, ite_false]
    split
    · rename_i hc; simp [hc.1, Ne.symm hji, Ne.symm hjt]
    · rfl

end Ghost

/-- **A join with a hand-over keeps `HoldOk`**: the permissions the joined thread held that it
hands over go to the joiner, an existing thread, which is none of them since no chain of holders
comes back. -/
theorem HoldOk.joinH {g : Ghost X} {k : Cfg σ μ E C R} {i t : Tid} {th u : Thr σ μ E C R}
    {f : R → C} {r : R} (Q : Perms X) (h : HoldOk g k) (hac : g.Acyclic)
    (hhold : g.hold t = some i) (hth : k.get i = some th) (hst : th.status = .blocked (.join t f))
    (hu : k.get t = some u) (hus : u.status = .done r) :
    HoldOk (g.joinH i t Q) (k.wake i t th u (f r)) := by
  have hj := h.join hth hst hu hus
  have hi : (k.wake i t th u (f r)).has i = true := by
    unfold Cfg.wake
    rw [Cfg.has_upd _ (by simpa using Cfg.get_id hth),
      Cfg.has_upd _ (by simpa using Cfg.get_id hu)]
    exact (h t i hhold).1
  intro w j hw'
  simp only [Ghost.joinH] at hw'
  by_cases hwt : w = t
  · simp [hwt] at hw'
  · simp only [hwt, ite_false] at hw'
    split at hw'
    · rename_i hc
      cases hw'
      have hwi : w ≠ i := by
        intro e; subst e; exact hac w (.tail (.single hc.1) hhold)
      have hjw : (g.join t).hold w = some t := by simp [Ghost.join, hwt, hc.1]
      obtain ⟨-, -, u', hu', hu'j⟩ := hj w t hjw
      exact ⟨hi, hwi, u', hu', hu'j⟩
    · have hjw : (g.join t).hold w = some j := by simp [Ghost.join, hwt, hw']
      exact hj w j hjw

/-- **Every finished thread not joined yet holds what it hands over**, for the hand-overs `es`:
the permissions `estOf es` names at its index are its own. -/
def EstOk (es : X → Option (Perms X)) (g : Ghost X) (k : Cfg σ μ E C R) : Prop :=
  ∀ t th r, k.get t = some th → th.status = .done r → th.joined = false →
    (estOf es (g.ix t)).Sub (g.perms t)

/-- `EstOk` after a move: each finished thread not joined after it either was one before, with its
index and the permissions it held kept, or holds what it hands over. -/
theorem EstOk.of_threads {es : X → Option (Perms X)} {g g' : Ghost X} {k k' : Cfg σ μ E C R}
    (h : EstOk es g k)
    (hk : ∀ t th r, k'.get t = some th → th.status = .done r → th.joined = false →
      (k.get t = some th ∧ g'.ix t = g.ix t ∧
        ∀ u, g.hold u = some t → g'.hold u = some t ∧ g'.ix u = g.ix u) ∨
        (estOf es (g'.ix t)).Sub (g'.perms t)) :
    EstOk es g' k' := by
  intro t th r ht hts htj
  rcases hk t th r ht hts htj with ⟨hk0, hix, hho⟩ | hs
  · intro u y hy
    rw [hix] at hy
    obtain ⟨hh, rfl⟩ := Ghost.perms_eq_some (h t th r hk0 hts htj u y hy)
    obtain ⟨hh', hiu⟩ := hho u hh
    simp [Ghost.perms, hh', hiu]
  · exact hs

end FVM.Concurrency
