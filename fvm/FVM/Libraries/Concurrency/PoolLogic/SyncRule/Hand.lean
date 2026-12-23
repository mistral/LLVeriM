import FVM.Libraries.Concurrency.PoolLogic.Logic.Hand
import FVM.Libraries.Concurrency.PoolLogic.SyncRule.Steady

/-!
# The hand-over at barriers and rendezvous together

Provisional: the combined component (`syncGhost`) with hand-overs `hd` (`none`, the default: none,
and then the component as it was): with `some es`, a thread of index `x` that finishes holds the
permissions `estOf es x` names (`HandEnd`, in the end condition `SyncEndOkH`), and its joiner
receives them (`syncJoin`, the joiner's view `syncJoined`); the agreement adds to `SyncOkS` that no
chain of holders comes back and that every finished thread not joined yet holds what it hands over
(`SyncOkH`). A detach hands nothing over. Each move keeps the agreement (`syncGhostH_*`, the laws of
`syncGhost` at `some es`), so the pool logic's theorems hold at any hand-overs
(`SyncPSpec.no_bar_fault` among them). The hand-overs are keyed by index (`PoolLogic.Logic.Hand`):
the threads of one index hand over the permissions of the same threads (docs: pool logic,
"Hand-overs: joining a thread spawned by a thread joined").
-/

namespace FVM.Concurrency

open FVM FVM.Memory MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R M X : Type}

/-- **The joiner's view after it joined `t`**, for the hand-overs `hd`: without `t`'s permission,
with what a thread of the index its permission names hands over (`estOf`) at `some es`. -/
def syncJoined : Option (X → Option (Perms X)) → SyncV X Blk Loc Cell Info → Tid →
    SyncV X Blk Loc Cell Info
  | none, v, t => (v.1.erase t, v.2.1, v.2.2.1, v.2.2.2)
  | some es, v, t => (v.1.handed t ((v.1 t).elim Perms.empty (estOf es)), v.2.1, v.2.2.1, v.2.2.2)

/-- Without hand-overs, the joiner's view is its view without `t`'s permission. -/
@[simp] theorem syncJoined_none (v : SyncV X Blk Loc Cell Info) (t : Tid) :
    syncJoined none v t = (v.1.erase t, v.2.1, v.2.2.1, v.2.2.2) := rfl

/-- **The ghost state after thread `i` joined `t`**, for the hand-overs `hd`: `t`'s permission
consumed, and at `some es` the permissions `t` hands over moved to `i` (`Ghost.joinH`). -/
def syncJoin : Option (X → Option (Perms X)) → SyncG X Blk Loc Cell Info → Tid → Tid →
    SyncG X Blk Loc Cell Info
  | none, g, _, t => (g.1.join t, g.2.1, g.2.2.1, g.2.2.2)
  | some es, g, i, t => (g.1.joinH i t (estOf es (g.1.ix t)), g.2.1, g.2.2.1, g.2.2.2)

/-- **A finishing step holds what it hands over**: a step of a thread of index `x` and view `v`
that finishes finds the permissions `estOf es x` names in `v`. -/
def HandEnd (es : X → Option (Perms X)) (x : X) (v : SyncV X Blk Loc Cell Info) :
    Next σ μ C R → Prop
  | .done _ => (estOf es x).Sub v.1
  | _ => True

/-- **How a step may end, with hand-overs `hd`**: as `SyncEndOkS` says, and at `some es` a
finishing step holds what it hands over (`HandEnd`). -/
def SyncEndOkH (sd : Option (X → Prop)) : Option (X → Option (Perms X)) → X →
    SyncV X Blk Loc Cell Info → Next σ μ C R → Prop
  | none, x, v, nx => SyncEndOkS sd x v nx
  | some es, x, v, nx => SyncEndOkS sd x v nx ∧ HandEnd es x v nx

/-- **The agreement with hand-overs `hd`**: `SyncOkS`, and at `some es` no chain of holders comes
back (`Ghost.Acyclic`) and every finished thread not joined yet holds what it hands over
(`EstOk`). -/
def SyncOkH (cy : BarCarry Blk Loc Cell Info) (rc : RdvCarry Blk Loc Cell Info)
    (sd : Option (X → Prop)) :
    Option (X → Option (Perms X)) → SyncG X Blk Loc Cell Info → Cfg σ μ E C R → Prop
  | none, g, k => SyncOkS cy rc sd g k
  | some es, g, k => SyncOkS cy rc sd g k ∧ g.1.Acyclic ∧ EstOk es g.1 k

section Laws

variable {cy : BarCarry Blk Loc Cell Info} {rc : RdvCarry Blk Loc Cell Info}
  {sd : Option (X → Prop)}

/-- The agreement with hand-overs holds the agreement without them. -/
theorem SyncOkH.s {hd : Option (X → Option (Perms X))} {g : SyncG X Blk Loc Cell Info}
    {k : Cfg σ μ E C R} (h : SyncOkH cy rc sd hd g k) : SyncOkS cy rc sd g k := by
  cases hd with
  | none => exact h
  | some _ => exact h.1

/-- **The agreement with hand-overs where no thread has finished**: the agreement without them and
holders with no chain coming back; with no finished thread, `EstOk` asks nothing. -/
theorem SyncOkH.of_noDone {hd : Option (X → Option (Perms X))} {g : SyncG X Blk Loc Cell Info}
    {k : Cfg σ μ E C R} (hq : SyncOkS cy rc sd g k) (hac : g.1.Acyclic)
    (hnd : ∀ t th r, k.get t = some th → th.status ≠ .done r) : SyncOkH cy rc sd hd g k := by
  cases hd with
  | none => exact hq
  | some _ => exact ⟨hq, hac, fun t th r ht hts _ => (hnd t th r ht hts).elim⟩

/-- The end condition with hand-overs holds the one without them. -/
theorem SyncEndOkH.s {hd : Option (X → Option (Perms X))} {x : X} {v : SyncV X Blk Loc Cell Info}
    {nx : Next σ μ C R} (h : SyncEndOkH sd hd x v nx) : SyncEndOkS sd x v nx := by
  cases hd with
  | none => exact h
  | some _ => exact h.1

/-- A finished thread's entry after a step without a spawn of another thread: it finished by it. -/
theorem after_done_eq (p : Prog σ μ ε E C R M) {k : Cfg σ μ E C R} {i : Tid}
    {th : Thr σ μ E C R} {l : List E} {s' : σ} {nx : Next σ μ C R} (hth : k.get i = some th)
    (hch : nx.child (E := E) th.next = []) {t : Tid} {th' : Thr σ μ E C R} {r : R}
    (ht : (k.after p i th l s' nx).get t = some th') (hts : th'.status = .done r) :
    (t = i ∧ nx = .done r) ∨ (t ≠ i ∧ k.get t = some th') := by
  rw [Cfg.get_after p k hth] at ht
  by_cases hti : t = i
  · rw [ite_eq_left hti] at ht
    cases ht
    refine .inl ⟨hti, ?_⟩
    cases nx <;> simp_all [Next.status]
  · rw [ite_eq_right hti, hch] at ht
    simp only [List.find?_nil, Option.or_none] at ht
    exact .inr ⟨hti, ht⟩

/-- **A step without a spawn** keeps the hand-over's agreement: the ghost state stays, and a thread
that finishes holds what it hands over. -/
theorem EstOk.step (p : Prog σ μ ε E C R M) {es : X → Option (Perms X)} {g : Ghost X}
    {k : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R} {l : List E} {s' : σ}
    {nx : Next σ μ C R} (h : EstOk es g k) (hth : k.get i = some th)
    (hch : nx.child (E := E) th.next = [])
    (hend : ∀ r, nx = .done r → (estOf es (g.ix i)).Sub (g.perms i)) :
    EstOk es g (k.after p i th l s' nx) :=
  h.of_threads fun t th' r ht hts _ => by
    rcases after_done_eq p hth hch ht hts with ⟨rfl, hnx⟩ | ⟨-, hk⟩
    · exact .inr (hend r hnx)
    · exact .inl ⟨hk, rfl, fun _ hu => ⟨hu, rfl⟩⟩

/-- **A spawn** keeps the hand-over's agreement: a finished thread is neither the parent nor the
child, and the permissions it holds stay its own. -/
theorem EstOk.spawn (p : Prog σ μ ε E C R M) {es : X → Option (Perms X)} {g : Ghost X}
    {k : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R} {l : List E} {s' : σ} {c₀ : C} {s₀ : σ}
    {f : Tid → C} {kd : DropKind} {x : X} {Q : Perms X} (h : EstOk es g k)
    (hok : HoldOk g k) (hth : k.get i = some th) (hfresh : k.get th.next = none)
    (hQ : Q.Sub (g.perms i)) :
    EstOk es (g.spawn i th.next x Q) (k.after p i th l s' (.spawn c₀ s₀ f kd)) :=
  h.of_threads fun t th' r ht hts _ => by
    rw [Cfg.get_after p k hth] at ht
    by_cases hti : t = i
    · rw [ite_eq_left hti] at ht; cases ht; simp [Next.status] at hts
    · rw [ite_eq_right hti] at ht
      cases hk : k.get t with
      | some w =>
        rw [hk, Option.some_or] at ht
        cases ht
        have htn : t ≠ th.next := fun e => by rw [e, hfresh] at hk; cases hk
        refine .inl ⟨rfl, by simp [Ghost.spawn, htn], fun u hu => ?_⟩
        have hun : u ≠ th.next := fun e => by rw [e, hok.hold_none hfresh] at hu; cases hu
        have hq : (Q u).isSome = false := by
          cases hqu : Q u with
          | none => rfl
          | some y =>
            have := (Ghost.perms_eq_some (hQ u y hqu)).1
            rw [hu] at this; exact absurd (Option.some.inj this) hti
        simp [Ghost.spawn, hun, hq, hu]
      | none =>
        rw [hk, Option.none_or] at ht
        have hm := (Next.find?_child ht).2
        simp only [Next.child, List.mem_singleton] at hm
        subst hm; cases hts

/-- **A join with a hand-over** keeps the hand-over's agreement for the other finished threads. -/
theorem EstOk.joinH {es : X → Option (Perms X)} {g : Ghost X} {k : Cfg σ μ E C R} {i t : Tid}
    {th u : Thr σ μ E C R} {f : R → C} {r : R} (Q : Perms X) (h : EstOk es g k)
    (hhold : g.hold t = some i) (hth : k.get i = some th) (hu : k.get t = some u) (hit : i ≠ t) :
    EstOk es (g.joinH i t Q) (k.wake i t th u (f r)) :=
  h.of_threads fun t' th' r' ht hts htj => by
    rw [Cfg.get_wake k _ hth hu hit] at ht
    by_cases hti : t' = i
    · rw [ite_eq_left hti] at ht; cases ht; cases hts
    · rw [ite_eq_right hti] at ht
      by_cases htt : t' = t
      · rw [ite_eq_left htt] at ht; cases ht; simp at htj
      · rw [ite_eq_right htt] at ht
        refine .inl ⟨ht, rfl, fun w hw => ⟨?_, rfl⟩⟩
        have hwt : w ≠ t := fun e => by rw [e, hhold] at hw; exact hti (Option.some.inj hw).symm
        simp [Ghost.joinH, hwt, hw, htt]

/-- **A join without a hand-over, or a detach**, keeps the hand-over's agreement. -/
theorem EstOk.join {es : X → Option (Perms X)} {g : Ghost X} {k k' : Cfg σ μ E C R} {i t : Tid}
    (h : EstOk es g k) (hhold : g.hold t = some i)
    (hk : ∀ t' th' r', k'.get t' = some th' → th'.status = .done r' → th'.joined = false →
      t' ≠ i ∧ ∃ th₀, k.get t' = some th₀ ∧ th₀.status = th'.status ∧ th₀.joined = false) :
    EstOk es (g.join t) k' :=
  fun t' th' r' ht hts htj => by
    obtain ⟨hti, th₀, h₀, hs₀, hj₀⟩ := hk t' th' r' ht hts htj
    intro w y hy
    obtain ⟨hh, rfl⟩ := Ghost.perms_eq_some (h t' th₀ r' h₀ (hs₀.trans hts) hj₀ w y hy)
    have hwt : w ≠ t := fun e => by rw [e, hhold] at hh; exact hti (Option.some.inj hh).symm
    simp [Ghost.perms, Ghost.join, hwt, hh]

end Laws

end FVM.Concurrency
