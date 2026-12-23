import FVM.Libraries.Concurrency.Pool.Run.Ids
import FVM.Core.Memory.Prog

/-!
# The pool logic's ghost state: threads' resources, join permissions and ghost components

What the pool's program logic (`PoolLogic.Logic`) keeps beside a configuration (docs: pool logic,
"Join permissions"). Holds:

1. **Join permissions and the ghost state** (`Perms`, `Ghost`): below.
2. **Ghost components** (`PGhost`): ghost state the logic keeps beside a configuration, of which
   each thread's assertions receive a view that only the pool's moves change, with one law per
   move. The join permissions are one (`joinGhost`), the default; a barrier's slots can be another
   (docs: pool logic, "Ghost components").
The resources of every thread, one conjunct per thread id, are a separating conjunction over a
list (`MProp.sepAll`, `FVM.Core.Memory.Sep`).

## The join permission

A thread's specification is not fixed by its id. An id says where in the spawn tree a thread is
(its parent's id and its index among the parent's spawns, `Pool.Tid`), not which code runs
there: a parent spawns different code on different branches, so with one specification per id a
postcondition would have to admit the final state of every code its parent may spawn at that
index, and neither a spawner nor a joiner could conclude much about its child. So each thread has a
**specification index** `x : X`, a type the specification chooses (the roles of the threads, or
the postconditions themselves with `Post i ψ := ψ`). The proof of the spawning step's triple, not
the program, chooses the child's index `x'` for every fresh id `n` (the existential of `nxA`'s spawn
clause): the child's postcondition `Post n x'` is chosen at the spawn, and the ghost state records
it (`Ghost.ix n = x'`, fixed from then on).

The spawn also gives the parent the **join permission** of the child, `P n = some x'`. A thread's
permissions `P : Perms X` are a ghost argument of its assertions, which only the pool changes: a
spawn adds the child's (`Perms.add`) and may pass some of the parent's to the child
(`Perms.without`, so a thread can join a sibling its parent spawned), a join consumes the joined
thread's (`Perms.erase`), and so does a detach, which gives up the right and receives nothing. A
thread blocked on a join of `t`, or on a detach of `t`, holds `t`'s permission (`wtA`), so no
step's triple can block on a join or a detach it has no right to; the join of `t` under the
permission `P t = some xt` hands the joiner exactly `Post t xt r`, at `t`'s result `r`
(`PSpec.join`). The ghost state records who holds each permission (`Ghost.hold`), and the invariant
says that a held permission is held by one existing thread, for another existing thread that has
been neither joined nor detached. So the logic excludes every join fault: a self-join, a join of a
thread not created yet, a second join, two joins of one thread pending at once (one holder per
thread), a join of a detached thread, and a detach of a thread that does not exist or was joined or
detached already (`no_join_fault`); a run the logic proves safe is free of them (`run_safe`). A
thread that detaches itself holds no permission for itself, so the logic has no rule for it.

Permissions move only at a spawn, and a join or a detach consumes one: they do not pass through
memory, and a finished thread's are lost (the threads it did not join are never joined), unless a
component hands them over to its joiner (`PoolLogic.Logic.Hand`; the detach, which has its own
data, `PGhost.detach`, hands nothing over). Passing
them through memory, as a program that stores a thread's id for another thread to join, needs them
as resources, a ghost component of the memory layer's resource algebra, which it does not have.

**Credits.** The join permission follows the join handle of the spawn library of Iris (Iris's Coq
development, `iris_heap_lang/lib/spawn.v`), with the handle kept by the pool instead of a resource
algebra (docs: credits, "The pool logic").
-/

namespace FVM.Concurrency

open Lean.Order Std.WP
open FVM FVM.Memory FVM.SemM MemModel LawfulMemModel MProp

/-! ## Join permissions and the ghost state -/

/-- **The join permissions a thread holds**: `P t = some x` is the right to join thread `t`, whose
specification index is `x`. -/
abbrev Perms (X : Type) := Tid → Option X

namespace Perms

variable {X : Type}

/-- No permission: a thread's at its spawn. -/
def empty : Perms X := fun _ => none

/-- `P` with the permission to join thread `n`, of index `x`: what a spawn adds. -/
def add (P : Perms X) (n : Tid) (x : X) : Perms X := fun t => if t = n then some x else P t

/-- `P` without the permission to join thread `t`: what a join consumes. -/
def erase (P : Perms X) (t : Tid) : Perms X := fun u => if u = t then none else P u

/-- `P` without the permissions `Q` names: what a spawn leaves the parent when it gives `Q` to the
child. -/
def without (P Q : Perms X) : Perms X := fun t => if (Q t).isSome then none else P t

/-- `Q` is part of `P`: a spawn gives the child only permissions the parent holds. -/
def Sub (Q P : Perms X) : Prop := ∀ t x, Q t = some x → P t = some x

@[simp] theorem add_self (P : Perms X) (n : Tid) (x : X) : P.add n x n = some x := by simp [add]

@[simp] theorem erase_self (P : Perms X) (t : Tid) : P.erase t t = none := by simp [erase]

@[simp] theorem without_empty (P : Perms X) : P.without empty = P := by
  funext t; simp [without, empty]

theorem empty_sub (P : Perms X) : (empty : Perms X).Sub P := fun _ _ h => by cases h

end Perms

/-- **The pool's ghost state**: thread `j`'s specification index `ix j`, chosen at its spawn, and
who holds the right to join each thread (`hold t = some i`: thread `i` may join `t`). One holder
per thread, so a permission is never duplicated. -/
structure Ghost (X : Type) where
  /-- thread `j`'s specification index, fixed when it is spawned -/
  ix : Tid → X
  /-- the one thread that may join thread `t`, if any -/
  hold : Tid → Option Tid

namespace Ghost

variable {X : Type}

/-- Thread `i`'s join permissions. -/
def perms (g : Ghost X) (i : Tid) : Perms X :=
  fun t => if g.hold t = some i then some (g.ix t) else none

/-- The ghost state of a starting configuration: thread `j` has index `ix j`; no permission is
held, since no thread has spawned another. -/
def start (ix : Tid → X) : Ghost X := ⟨ix, fun _ => none⟩

/-- After thread `i` spawned thread `n` with index `x`, giving it the permissions `Q`: `n` has
index `x`, `i` may join it, and `n` may join the threads `Q` names. -/
def spawn (g : Ghost X) (i n : Tid) (x : X) (Q : Perms X) : Ghost X :=
  ⟨fun j => if j = n then x else g.ix j,
    fun t => if t = n then some i else if (Q t).isSome then some n else g.hold t⟩

/-- After a join of thread `t`: nobody may join `t` any more. -/
def join (g : Ghost X) (t : Tid) : Ghost X :=
  { g with hold := fun u => if u = t then none else g.hold u }

theorem perms_eq_some {g : Ghost X} {i t : Tid} {x : X} (h : g.perms i t = some x) :
    g.hold t = some i ∧ x = g.ix t := by
  unfold perms at h
  split at h
  · cases h; exact ⟨by assumption, rfl⟩
  · cases h

@[simp] theorem start_perms (ix : Tid → X) (i : Tid) : (start ix).perms i = Perms.empty := by
  funext t; simp [perms, start, Perms.empty]

section Spawn

/-! The ghost update of a spawn by `i` of a fresh thread `n`, held by no one and holding nothing,
giving it permissions `Q` that `i` holds. -/

variable {g : Ghost X} {i n : Tid} {x : X} {Q : Perms X}

theorem spawn_ix {j : Tid} (hj : j ≠ n) : (g.spawn i n x Q).ix j = g.ix j := by
  simp [spawn, hj]

theorem spawn_perms_self (hi : i ≠ n) :
    (g.spawn i n x Q).perms i = ((g.perms i).without Q).add n x := by
  funext t
  by_cases htn : t = n
  · subst htn; simp [perms, spawn, Perms.add]
  · simp only [perms, spawn, Perms.add, Perms.without, htn, ite_false]
    split
    · simp only [Option.some.injEq]; split
      · rename_i h; exact absurd h.symm hi
      · rfl
    · rfl

theorem spawn_perms_child (hi : i ≠ n) (hn : g.hold n = none)
    (hlt : ∀ t, g.hold t ≠ some n) (hQ : Q.Sub (g.perms i)) :
    (g.spawn i n x Q).perms n = Q := by
  funext t
  by_cases htn : t = n
  · subst htn
    have : Q t = none := by
      cases hq : Q t with
      | none => rfl
      | some y => have := (perms_eq_some (hQ t y hq)).1; rw [hn] at this; cases this
    simp only [perms, spawn, ite_true, Option.some.injEq, this]
    split
    · rename_i h; exact absurd h hi
    · rfl
  · simp only [perms, spawn, htn, ite_false]
    cases hq : Q t with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
      split
      · rename_i h; exact absurd h (hlt t)
      · rfl
    | some y =>
      obtain ⟨-, rfl⟩ := perms_eq_some (hQ t y hq)
      simp

theorem spawn_perms_other (hn : g.hold n = none) (hQ : Q.Sub (g.perms i)) {j : Tid} (hjn : j ≠ n)
    (hji : j ≠ i) : (g.spawn i n x Q).perms j = g.perms j := by
  funext t
  by_cases htn : t = n
  · subst htn; simp [perms, spawn, hn, Ne.symm hji]
  · simp only [perms, spawn, htn, ite_false]
    cases hq : Q t with
    | none => simp
    | some y =>
      have hh := (perms_eq_some (hQ t y hq)).1
      simp only [Option.isSome_some, ite_true, Option.some.injEq, hh]
      split
      · rename_i h; exact absurd h.symm hjn
      · split
        · rename_i h; exact absurd h.symm hji
        · rfl

end Spawn

end Ghost

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R M X : Type}

/-! ## Resources in the view -/

/-- A frame assertion turns into another for every resource that is part of the view. -/
theorem own_frame_conv {R R' X : MProp Blk Loc Cell Info} {m : μ}
    (hR : ∀ a, ViewPart a m → R a → R' a) (h : own (R ∗ X) m) : own (R' ∗ X) m := by
  obtain ⟨b, c, hj, hb⟩ := h
  exact ⟨b, c, hj, sep_conv hR (fun _ _ h => h) b ⟨c, hj⟩ hb⟩

theorem own_congr {P Q : MProp Blk Loc Cell Info} {m : μ} (h : P = Q) (hP : own P m) : own Q m :=
  h ▸ hP

/-- An existential on the right of an owned separating conjunction comes out. -/
theorem own_sep_exists {Y : Type} {A : MProp Blk Loc Cell Info} {Q : Y → MProp Blk Loc Cell Info}
    {m : μ} (h : own (A ∗ fun r => ∃ y, Q y r) m) : ∃ y, own (A ∗ Q y) m := by
  obtain ⟨b, c, hj, a₁, a₂, hb, hA, y, hQ⟩ := h
  exact ⟨y, b, c, hj, a₁, a₂, hb, hA, hQ⟩

/-! ## The shared resource, and what the pool knows of its threads -/

/-- `S ∗ P`, the shared resource read at the thread's memory. -/
def withS (L : Lens σ μ) (S : μ → MProp Blk Loc Cell Info) (P : SAssn Blk Loc Cell Info σ E) :
    SAssn Blk Loc Cell Info σ E :=
  fun o s h => S (L.get s) ∗ P o s h

/-- Only a finished thread has been joined. -/
def JoinedDone (k : Cfg σ μ E C R) : Prop :=
  ∀ (j : Tid) (th : Thr σ μ E C R), k.get j = some th → th.joined = true → ∃ r, th.status = .done r

/-- Every held permission is held by an existing thread, for another existing thread that has
been neither joined nor detached. -/
def HoldOk (g : Ghost X) (k : Cfg σ μ E C R) : Prop :=
  ∀ t i, g.hold t = some i → k.has i = true ∧ t ≠ i ∧
    ∃ u : Thr σ μ E C R, k.get t = some u ∧ u.joined = false ∧ u.detached = false

/-- **The joins a relation admits can move once their thread can**: for a relation `jn` between a
thread and a thread it may wait to join while it holds a slot (`BarsOk`, `MeetsOk`; none by
default), each thread `u` some thread may so wait for, whose join cannot move yet (`Cfg.joinWakes`),
exists and can move itself (`Cfg.live`). Provisional. The deadlock arguments of the barriers and the
meetings (`BarsOk.no_stuck_level`, `MeetsOk.no_stuck_level`) read a holder blocked on such a join as
a thread that can move: in a stuck pool, none is. -/
def Cfg.JoinsLive (k : Cfg σ μ E C R) (jn : Tid → Tid → Prop) : Prop :=
  ∀ t u, jn t u → k.joinWakes u = false → ∃ th, k.get u = some th ∧ k.live th.status = true

/-- Provisional. The relation that admits no join (the default of `BarsOk` and `MeetsOk`) meets
`Cfg.JoinsLive` in every configuration. -/
theorem Cfg.joinsLive_none (k : Cfg σ μ E C R) : k.JoinsLive (fun _ _ => False) :=
  fun _ _ h _ => False.elim h

theorem joined_false {k : Cfg σ μ E C R} (hk : JoinedDone k) {j : Tid} {th : Thr σ μ E C R}
    (h : k.get j = some th) (hd : ∀ r, th.status ≠ .done r) : th.joined = false := by
  cases hj : th.joined
  · rfl
  · obtain ⟨r, hr⟩ := hk j th h hj; exact absurd hr (hd r)

/-- No permission is held for a thread that does not exist. -/
theorem HoldOk.hold_none {g : Ghost X} {k : Cfg σ μ E C R} (h : HoldOk g k) {t : Tid}
    (ht : k.get t = none) : g.hold t = none := by
  cases hg : g.hold t with
  | none => rfl
  | some i =>
    obtain ⟨-, -, u, hu, -⟩ := h t i hg
    rw [ht] at hu; cases hu

/-- A thread that does not exist holds no permission. -/
theorem HoldOk.not_holder {g : Ghost X} {k : Cfg σ μ E C R} (h : HoldOk g k) {n : Tid}
    (hn : k.get n = none) : ∀ t, g.hold t ≠ some n := by
  intro t ht
  have := (h t n ht).1
  simp [Cfg.has, hn] at this

/-- A running thread's step keeps the joined and detached flags and the threads that exist. -/
theorem after_live (p : Prog σ μ ε E C R M) {k : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R}
    (l : List E) (s' : σ) (nx : Next σ μ C R) (hth : k.get i = some th) {t : Tid}
    {u : Thr σ μ E C R} (hu : k.get t = some u) (hj : u.joined = false ∧ u.detached = false) :
    ∃ u' : Thr σ μ E C R, (k.after p i th l s' nx).get t = some u' ∧
      u'.joined = false ∧ u'.detached = false := by
  rw [Cfg.get_after p k hth]
  by_cases hti : t = i
  · subst hti; rw [hth] at hu; cases hu
    exact ⟨{ th with kids := nx.kids th.kids, st := s', hist := th.hist ++ l,
                     status := nx.status th.next }, by simp, hj⟩
  · rw [ite_eq_right hti, hu]; exact ⟨u, rfl, hj⟩

theorem after_joinedDone (p : Prog σ μ ε E C R M) {k : Cfg σ μ E C R} {i : Tid}
    {th : Thr σ μ E C R} (l : List E) (s' : σ) (nx : Next σ μ C R) (hjd : JoinedDone k)
    (hth : k.get i = some th) (hthj : th.joined = false) :
    JoinedDone (k.after p i th l s' nx) := by
  intro j u hu hju
  rw [Cfg.get_after p k hth] at hu
  by_cases hij : j = i
  · rw [ite_eq_left hij] at hu; cases hu; simp [hthj] at hju
  · rw [ite_eq_right hij] at hu
    cases hg : k.get j with
    | some v => rw [hg] at hu; cases hu; exact hjd j _ hg hju
    | none =>
      rw [hg, Option.none_or] at hu
      rw [(Next.child_hist (Next.find?_child hu).2).2.2] at hju; cases hju

/-! ## Ghost components

The logic keeps ghost state beside a configuration, of which each thread's assertions receive a
**view**, which only the pool's moves change: the join permissions (`Ghost`, `Perms`) are one
such component (`joinGhost`), and a barrier's slots can be another. A component
(`PGhost`) gives its state and views, what its state says of a configuration (`Ok`), the resources
it holds itself (`Hold`, beside the threads'), what a spawn passes the child, what the right to
join a thread is, how a step may end (`EndOk`), the assertion of a thread whose request it answers
(`ReqA`), and laws: one per move of the pool, each keeping `Ok` from the move's premises. The
pool's logic (`PSpec`, `PInv`) is proved once for every component. -/

section Views

variable {V : Type}

/-- **Thread `i`'s assertion blocked for `w`**, at index `x` and view `v`, for a component whose
right to join is `Joins`, with the view `detached v t` once a detach consumed the right to join
`t`, and whose requests' assertion is `ReqA`: a thread blocked on a join holds the right to join the thread
it joins; a thread blocked on a condition has the specification's assertion for it; a thread
making a request the component answers has the component's assertion; a thread detaching `t`
holds the right to join `t` and has its assertion at its resumption, at the view without that
right (**the detach rule**: the detach consumes the right as a join does, and hands the detacher
nothing, so `t`'s postcondition goes to no one). -/
def wtOf (Joins : V → Tid → X → Prop) (detached : V → Tid → V)
    (ReqA : (Tid → X → V → C → SAssn Blk Loc Cell Info σ E) →
      (Tid → X → V → Wait μ C R → SAssn Blk Loc Cell Info σ E) → Tid → X → V → BarReq C →
      SAssn Blk Loc Cell Info σ E)
    (Inv : Tid → X → V → C → SAssn Blk Loc Cell Info σ E)
    (Wt : Tid → X → V → Wait μ C R → SAssn Blk Loc Cell Info σ E) (i : Tid) (x : X) (v : V) :
    Wait μ C R → SAssn Blk Loc Cell Info σ E
  | .join t f => fun o s h a => (∃ xt, Joins v t xt) ∧ Wt i x v (.join t f) o s h a
  | .cond q c => Wt i x v (.cond q c)
  | .bar r => ReqA Inv Wt i x v r
  | .detach t k => fun o s h a => (∃ xt, Joins v t xt) ∧ Inv i x (detached v t) k o s h a

/-- **Thread `j`'s assertion at a status**, at index `x` and view `v`. -/
def stOf (Joins : V → Tid → X → Prop) (detached : V → Tid → V)
    (ReqA : (Tid → X → V → C → SAssn Blk Loc Cell Info σ E) →
      (Tid → X → V → Wait μ C R → SAssn Blk Loc Cell Info σ E) → Tid → X → V → BarReq C →
      SAssn Blk Loc Cell Info σ E)
    (Inv : Tid → X → V → C → SAssn Blk Loc Cell Info σ E)
    (Post : Tid → X → R → SAssn Blk Loc Cell Info σ E)
    (Wt : Tid → X → V → Wait μ C R → SAssn Blk Loc Cell Info σ E) (j : Tid) (x : X) (v : V) :
    Status μ C R → SAssn Blk Loc Cell Info σ E
  | .run c => Inv j x v c
  | .done r => Post j x r
  | .blocked w => wtOf Joins detached ReqA Inv Wt j x v w

end Views

/-- **A ghost component of the pool's logic**, over specification indices `X` and configurations
`Cfg σ μ E C R`. Provisional: the fields `detached`, `detach`, `view_detach`, `ix_detach` and
`hold_detach` (CONTRIBUTING, "Stability tiers"); at the defaults `detached := joined` and
`detach := join`, the last three are laws of the join: it keeps the indices, the resources held and
every view but the joiner's, the joined thread's included. Its data: the ghost state `St` and a
thread's view of it `V`, the argument of the thread's assertions (not of its postcondition); a
thread's index (`ix`); the start (`start x₀`, the start thread's view `empty`); what the state says
of a configuration (`Ok`) and the resources it holds (`Hold`, separate from the threads'); a spawn's
(`Fresh`, what a gift `Gift` may be, `GiftOk`, the parent's and the child's views after it,
`parent`, `child`, the state after it, `spawn`); a join's (the right `Joins v t xt` to join `t`, of
index `xt`, the joiner's view after it, `joined`, the state after it, `join`); a detach's, which
consumes the same right (the detacher's view after it, `detached`, the state after it, `detach`: by
default the join's, for a component whose join hands the joiner nothing but the joined thread's
postcondition); how a step may end (`EndOk`); the assertion of a thread whose request the component
answers (`ReqA`, built from the specification's `Inv` and `Wt`), and what the specification owes
those moves (`Ob`).

Its laws, one per move of the pool (`StepCase`), from the move's premises: `Ok` is kept, the
views change as the data says and only the moving thread's (and a spawned child's), the indices
stay, and so do the resources held, except at the component's own moves (`bar_step`), which move
resources between the thread's assertion and `Hold`. `join_live`, `join_one` and `bar_fault`
exclude the faults. -/
structure PGhost (X σ μ E C R Blk Loc Cell Info : Type) where
  /-- the ghost state the logic keeps beside a configuration -/
  St : Type
  /-- a thread's view of it, the ghost argument of the thread's assertions -/
  V : Type
  /-- what a spawning step passes its child, besides the child's index -/
  Gift : Type
  /-- thread `t`'s specification index -/
  ix : St → Tid → X
  /-- thread `t`'s view -/
  view : St → Tid → V
  /-- the ghost state of a start whose thread has index `x₀` -/
  start : X → St
  /-- the start thread's view -/
  empty : V
  /-- what the ghost state says of a configuration -/
  Ok : St → Cfg σ μ E C R → Prop
  /-- the resources the ghost state holds, separate from the threads' -/
  Hold : St → Cfg σ μ E C R → MProp Blk Loc Cell Info
  /-- an id fresh for thread `i` at its view, one for which a spawn's assertion holds (`nxK`):
  freshness is the spawner's, and the law `fresh` asks it of one id only, the one `i` gives its
  next creation (`Thr.next`), when no thread has it. A component may name that id in the view, as
  a count of creations does (`rdvGhost`); its `Ok` then holds the count to the thread's
  (`Thr.kids`), which `fresh` needs. An id that no thread has need not be fresh for every view -/
  Fresh : Tid → V → Tid → Prop
  /-- a gift the view may pass to a child -/
  GiftOk : V → Gift → Prop
  /-- the parent's view after it spawned `n` of index `x`, passing the gift -/
  parent : V → Tid → X → Gift → V
  /-- the child's view at its start -/
  child : Gift → V
  /-- the ghost state after thread `i` spawned `n` of index `x`, passing the gift -/
  spawn : St → Tid → Tid → X → Gift → St
  /-- the right to join thread `t`, whose index is `xt` -/
  Joins : V → Tid → X → Prop
  /-- the joiner's view after it joined `t` -/
  joined : V → Tid → V
  /-- the ghost state after thread `i` joined `t` -/
  join : St → Tid → Tid → St
  /-- Provisional: the detacher's view after it detached `t`: by default the joiner's -/
  detached : V → Tid → V := joined
  /-- Provisional: the ghost state after thread `i` detached `t`: by default the join's -/
  detach : St → Tid → Tid → St := join
  /-- how a step of a thread of index `x` and view `v` may end -/
  EndOk : X → V → Next σ μ C R → Prop
  /-- the assertion of a thread making a request the component answers, from the
  specification's assertions -/
  ReqA : (Tid → X → V → C → SAssn Blk Loc Cell Info σ E) →
    (Tid → X → V → Wait μ C R → SAssn Blk Loc Cell Info σ E) → Tid → X → V → BarReq C →
    SAssn Blk Loc Cell Info σ E
  /-- what the specification's assertions owe the component's moves -/
  Ob : (Tid → X → V → C → SAssn Blk Loc Cell Info σ E) →
    (Tid → X → V → Wait μ C R → SAssn Blk Loc Cell Info σ E) → Prop
  /-- the start agrees with a pool of one thread -/
  start_ok : ∀ (x₀ : X) (m : μ) (s₀ : σ) (c₀ : C), Ok (start x₀) (Cfg.init m s₀ c₀)
  /-- every index at the start is the start thread's -/
  start_ix : ∀ (x₀ : X) (t : Tid), ix (start x₀) t = x₀
  /-- the start thread's view -/
  start_view : ∀ x₀ : X, view (start x₀) .root = empty
  /-- the start holds nothing -/
  start_hold : ∀ (x₀ : X) (m : μ) (s₀ : σ) (c₀ : C), Hold (start x₀) (Cfg.init m s₀ c₀) = emp
  /-- the resources held read the configuration's barriers only -/
  hold_bars : ∀ (g : St) (k k' : Cfg σ μ E C R), k'.bars = k.bars → Hold g k' = Hold g k
  /-- the id a running thread gives the next thread or object it creates (`Thr.next`), which no
  thread has, is fresh for its view; the premises of a spawn's laws (`ok_spawn`, `view_spawn`) -/
  fresh : ∀ (g : St) (k : Cfg σ μ E C R) (i : Tid) (th : Thr σ μ E C R) (c : C), Ok g k →
    k.get i = some th → th.status = .run c → k.get th.next = none → Fresh i (view g i) th.next
  /-- a running thread's step without a spawn keeps the agreement, when it ends as its view
  allows -/
  ok_step : ∀ {ε M : Type} (p : Prog σ μ ε E C R M) (po : POrc) (g : St) (k : Cfg σ μ E C R)
    (i : Tid) (th : Thr σ μ E C R) (c : C) (l : List E) (nx : Next σ μ C R) (s' : σ),
    Ok g k → JoinedDone k → k.IdsOk → k.get i = some th → th.status = .run c →
    (p.step i c).run (po.thr i) (k.stateOf p th) = .ret l (.ok nx, s') →
    nx.fault (ε := ε) i = none → nx.child (E := E) th.next = [] → EndOk (ix g i) (view g i) nx →
    Ok g (k.after p i th l s' nx)
  /-- a spawn, of either kind, keeps the agreement, at the state after it -/
  ok_spawn : ∀ {ε M : Type} (p : Prog σ μ ε E C R M) (po : POrc) (g : St) (k : Cfg σ μ E C R)
    (i : Tid) (th : Thr σ μ E C R) (c : C) (l : List E) (c₀ : C) (s₀ : σ) (f : Tid → C) (s' : σ)
    (x : X) (q : Gift) (kd : DropKind), Ok g k → JoinedDone k → k.IdsOk → k.get i = some th →
    th.status = .run c →
    (p.step i c).run (po.thr i) (k.stateOf p th) = .ret l (.ok (.spawn c₀ s₀ f kd), s') →
    GiftOk (view g i) q → Ok (spawn g i th.next x q) (k.after p i th l s' (.spawn c₀ s₀ f kd))
  /-- the views after a spawn by a running thread, of the id it gives its next creation
  (`Thr.next`), which no thread has: the parent's and the child's as the data says, the others'
  kept; the premises of `fresh` -/
  view_spawn : ∀ (g : St) (k : Cfg σ μ E C R) (i : Tid) (th : Thr σ μ E C R) (c : C) (x : X)
    (q : Gift), Ok g k → k.get i = some th → th.status = .run c → k.get th.next = none →
    GiftOk (view g i) q →
    view (spawn g i th.next x q) i = parent (view g i) th.next x q ∧
      view (spawn g i th.next x q) th.next = child q ∧
      ∀ j, j ≠ i → j ≠ th.next → view (spawn g i th.next x q) j = view g j
  /-- the indices after a spawn: the child's is the one chosen -/
  ix_spawn : ∀ (g : St) (i n : Tid) (x : X) (q : Gift) (j : Tid),
    ix (spawn g i n x q) j = if j = n then x else ix g j
  /-- a spawn keeps the resources held -/
  hold_spawn : ∀ (g : St) (i n : Tid) (x : X) (q : Gift) (k : Cfg σ μ E C R),
    Hold (spawn g i n x q) k = Hold g k
  /-- the right to join `t` names `t`'s index -/
  join_ix : ∀ (g : St) (k : Cfg σ μ E C R) (i t : Tid) (xt : X), Ok g k →
    Joins (view g i) t xt → xt = ix g t
  /-- the right to join `t` is for another thread, that exists and has been neither joined nor
  detached -/
  join_live : ∀ (g : St) (k : Cfg σ μ E C R) (i t : Tid) (xt : X), Ok g k → k.has i = true →
    Joins (view g i) t xt → t ≠ i ∧
      ∃ u : Thr σ μ E C R, k.get t = some u ∧ u.joined = false ∧ u.detached = false
  /-- the right to join `t` is one thread's at most: two joins of `t` pending at once fault
  (`JoinFail.pending`) -/
  join_one : ∀ (g : St) (k : Cfg σ μ E C R) (i j t : Tid) (xi xj : X), Ok g k →
    Joins (view g i) t xi → Joins (view g j) t xj → i = j
  /-- a join keeps the agreement, at the state after it -/
  ok_join : ∀ (g : St) (k : Cfg σ μ E C R) (i : Tid) (th u : Thr σ μ E C R) (t : Tid)
    (f : R → C) (r : R) (xt : X), Ok g k → JoinedDone k → k.IdsOk → k.get i = some th →
    th.status = .blocked (.join t f) → k.get t = some u → u.status = .done r →
    u.joined = false → Joins (view g i) t xt → Ok (join g i t) (k.wake i t th u (f r))
  /-- the views after a join of a finished thread not joined yet: the joiner's as the data says,
  the others' but the joined thread's kept (a join may take what the joined thread's view held,
  as a hand-over does) -/
  view_join : ∀ (g : St) (k : Cfg σ μ E C R) (i t : Tid) (xt : X) (u : Thr σ μ E C R) (r : R),
    Ok g k → k.get t = some u → u.status = .done r → u.joined = false →
    Joins (view g i) t xt →
    view (join g i t) i = joined (view g i) t ∧
      ∀ j, j ≠ i → j ≠ t → view (join g i t) j = view g j
  /-- a join keeps the indices -/
  ix_join : ∀ (g : St) (i t : Tid), ix (join g i t) = ix g
  /-- a join keeps the resources held -/
  hold_join : ∀ (g : St) (i t : Tid) (k : Cfg σ μ E C R), Hold (join g i t) k = Hold g k
  /-- a wake-up on a condition keeps the agreement -/
  ok_wake : ∀ (g : St) (k : Cfg σ μ E C R) (i : Tid) (th : Thr σ μ E C R) (q : μ → Bool) (c : C),
    Ok g k → JoinedDone k → k.IdsOk → k.get i = some th → th.status = .blocked (.cond q c) →
    q k.mem = true → Ok g (k.unblock i th c)
  /-- Provisional: the field `detach` it names, stable at its default `join` (CONTRIBUTING,
  "Stability tiers"): a detach under the right to join `t`, which consumes it as a join does,
  keeps the agreement, at the state after it -/
  ok_detach : ∀ (g : St) (k : Cfg σ μ E C R) (i : Tid) (th u : Thr σ μ E C R) (t : Tid) (c : C)
    (xt : X), Ok g k → JoinedDone k → k.IdsOk → k.get i = some th →
    th.status = .blocked (.detach t c) → k.get t = some u → u.joined = false →
    u.detached = false → Joins (view g i) t xt → Ok (detach g i t) (k.detachT i t th u c)
  /-- Provisional: the views after a detach: the detacher's as the data says, every other's kept
  (the detached thread runs on with its view) -/
  view_detach : ∀ (g : St) (k : Cfg σ μ E C R) (i t : Tid) (xt : X), Ok g k →
    Joins (view g i) t xt →
    view (detach g i t) i = detached (view g i) t ∧ ∀ j, j ≠ i → view (detach g i t) j = view g j
  /-- Provisional: a detach keeps the indices -/
  ix_detach : ∀ (g : St) (i t : Tid), ix (detach g i t) = ix g
  /-- Provisional: a detach keeps the resources held -/
  hold_detach : ∀ (g : St) (i t : Tid) (k : Cfg σ μ E C R), Hold (detach g i t) k = Hold g k
  /-- **the component's own moves**. Provisional: the field `detached` it names, stable at its
  default `joined` (CONTRIBUTING, "Stability tiers"). The answer to thread `i`'s request keeps the
  agreement, at a state that keeps the indices and the others' views, the thread's request
  assertion beside the resources held becoming its assertion at its new status beside the
  resources held after it -/
  bar_step : ∀ {ε M : Type} (Inv : Tid → X → V → C → SAssn Blk Loc Cell Info σ E)
    (Post : Tid → X → R → SAssn Blk Loc Cell Info σ E)
    (Wt : Tid → X → V → Wait μ C R → SAssn Blk Loc Cell Info σ E), Ob Inv Wt →
    ∀ (g : St) (k k' : Cfg σ μ E C R) (i : Tid) (th : Thr σ μ E C R) (r : BarReq C)
      (l : List (Ev E M)), Ok g k → JoinedDone k → k.IdsOk → k.get i = some th →
    th.status = .blocked (.bar r) → k.barMove (ε := ε) i th r = some (.ret l (.ok (), k')) →
    ∀ th' : Thr σ μ E C R, k'.get i = some th' →
    ∀ (o : Orc) (s : σ) (h : List E) (a : Res Blk Loc Cell Info),
    (ReqA Inv Wt i (ix g i) (view g i) r o s h ∗ Hold g k) a →
    ∃ g', Ok g' k' ∧ ix g' = ix g ∧ (∀ j, j ≠ i → view g' j = view g j) ∧
      (stOf Joins detached ReqA Inv Post Wt i (ix g i) (view g' i) th'.status o s h ∗ Hold g' k') a
  /-- the component's moves do not fault from a request assertion -/
  bar_fault : ∀ {ε M : Type} (Inv : Tid → X → V → C → SAssn Blk Loc Cell Info σ E)
    (Wt : Tid → X → V → Wait μ C R → SAssn Blk Loc Cell Info σ E), Ob Inv Wt →
    ∀ (g : St) (k k' : Cfg σ μ E C R) (i : Tid) (th : Thr σ μ E C R) (r : BarReq C)
      (l : List (Ev E M)) (b : Tid) (why : BarFail) (o : Orc) (s : σ) (h : List E),
    Ok g k → JoinedDone k → k.IdsOk → k.get i = some th → th.status = .blocked (.bar r) →
    (∃ a, ReqA Inv Wt i (ix g i) (view g i) r o s h a) →
    k.barMove (ε := ε) i th r = some (.ret l (.error (.bar b why), k')) → False

/-- A join keeps every index, pointwise. -/
theorem PGhost.ix_join_apply (K : PGhost X σ μ E C R Blk Loc Cell Info) (g : K.St) (i t j : Tid) :
    K.ix (K.join g i t) j = K.ix g j :=
  congrFun (K.ix_join g i t) j

/-- Provisional: a detach keeps every index, pointwise. -/
theorem PGhost.ix_detach_apply (K : PGhost X σ μ E C R Blk Loc Cell Info) (g : K.St)
    (i t j : Tid) : K.ix (K.detach g i t) j = K.ix g j :=
  congrFun (K.ix_detach g i t) j

/-! ## The join permissions as a ghost component -/

/-- A move that keeps the threads that exist and those neither joined nor detached keeps
`HoldOk`. -/
theorem HoldOk.of_live {g : Ghost X} {k k' : Cfg σ μ E C R} (h : HoldOk g k)
    (hmono : ∀ t, k.has t = true → k'.has t = true)
    (hlive : ∀ (t : Tid) (u : Thr σ μ E C R), k.get t = some u →
      u.joined = false ∧ u.detached = false →
      ∃ u' : Thr σ μ E C R, k'.get t = some u' ∧ u'.joined = false ∧ u'.detached = false) :
    HoldOk g k' := fun t i ht =>
  let ⟨hi, hti, u, hu, huj⟩ := h t i ht
  ⟨hmono _ hi, hti, hlive t u hu huj⟩

/-- **A spawn keeps `HoldOk`**: the parent holds the child's permission, and the child those the
parent passed it, which the parent held. -/
theorem HoldOk.spawn {g : Ghost X} {k k' : Cfg σ μ E C R} {i n : Tid} {x : X} {Q : Perms X}
    (h : HoldOk g k) (hQ : Q.Sub (g.perms i)) (hi : k.has i = true) (hni : n ≠ i)
    (hmono : ∀ t, k.has t = true → k'.has t = true)
    (hlive : ∀ (t : Tid) (u : Thr σ μ E C R), k.get t = some u →
      u.joined = false ∧ u.detached = false →
      ∃ u' : Thr σ μ E C R, k'.get t = some u' ∧ u'.joined = false ∧ u'.detached = false)
    (hn : ∃ u : Thr σ μ E C R, k'.get n = some u ∧ u.joined = false ∧ u.detached = false) :
    HoldOk (g.spawn i n x Q) k' := by
  intro t j ht
  simp only [Ghost.spawn] at ht
  by_cases htn : t = n
  · simp only [htn, ite_true, Option.some.injEq] at ht
    subst ht htn
    exact ⟨hmono _ hi, hni, hn⟩
  · simp only [htn, ite_false] at ht
    cases hq : Q t with
    | some y =>
      simp only [hq, Option.isSome_some, ite_true, Option.some.injEq] at ht
      subst ht
      obtain ⟨-, -, u, hu, huj⟩ := h t i (Ghost.perms_eq_some (hQ t y hq)).1
      obtain ⟨v, hv, -⟩ := hn
      exact ⟨Cfg.has_of_get hv, htn, hlive t u hu huj⟩
    | none =>
      simp only [hq, Option.isSome_none, Bool.false_eq_true, ite_false] at ht
      obtain ⟨hj, htj, u, hu, huj⟩ := h t j ht
      exact ⟨hmono _ hj, htj, hlive t u hu huj⟩

/-- Thread `i`'s permissions after it joined `t`, which it held. -/
theorem Ghost.join_perms_self {g : Ghost X} {i t : Tid} :
    (g.join t).perms i = (g.perms i).erase t := by
  funext w
  simp only [Ghost.perms, Ghost.join, Perms.erase]
  by_cases hwt : w = t <;> simp [hwt]

/-- The other threads' permissions after `i` joined `t`, which `i` held. -/
theorem Ghost.join_perms_other {g : Ghost X} {i t : Tid} (hhold : g.hold t = some i) {j : Tid}
    (hji : j ≠ i) : (g.join t).perms j = g.perms j := by
  funext w
  simp only [Ghost.perms, Ghost.join]
  by_cases hwt : w = t
  · subst hwt; simp [hhold, Ne.symm hji]
  · simp [hwt]

/-- **A join keeps `HoldOk`**: nobody holds the permission of the thread joined any more. -/
theorem HoldOk.join {g : Ghost X} {k : Cfg σ μ E C R} {i t : Tid} {th u : Thr σ μ E C R}
    {f : R → C} {r : R} (h : HoldOk g k) (hth : k.get i = some th)
    (hst : th.status = .blocked (.join t f)) (hu : k.get t = some u) (hus : u.status = .done r) :
    HoldOk (g.join t) (k.wake i t th u (f r)) := by
  have hit := join_ne hth hst hu hus
  have hw := Cfg.get_wake k (f r) hth hu hit
  intro w j hw'
  simp only [Ghost.join] at hw'
  by_cases hwt : w = t
  · simp [hwt] at hw'
  · simp only [hwt, ite_false] at hw'
    obtain ⟨hj, hwj, u', hu', hu'j⟩ := h w j hw'
    refine ⟨?_, hwj, ?_⟩
    · unfold Cfg.wake
      rw [Cfg.has_upd _ (by simpa using Cfg.get_id hth),
        Cfg.has_upd _ (by simpa using Cfg.get_id hu)]
      exact hj
    · rw [hw]
      by_cases hwi : w = i
      · subst hwi; rw [hth] at hu'; cases hu'
        exact ⟨{ th with status := .run (f r) }, by simp, hu'j⟩
      · simp only [hwi, hwt, ite_false]; exact ⟨u', hu', hu'j⟩

/-- **A wake-up keeps `HoldOk`.** -/
theorem HoldOk.unblock {g : Ghost X} {k : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R} {c : C}
    (h : HoldOk g k) (hth : k.get i = some th) (hthj : th.joined = false) :
    HoldOk g (k.unblock i th c) := by
  have hu := Cfg.get_unblock k c hth
  refine h.of_live (fun t ht => ?_) fun t u hu' huj => ?_
  · unfold Cfg.unblock; rw [Cfg.has_upd _ (by simpa using Cfg.get_id hth)]; exact ht
  · rw [hu]
    split
    · rename_i e; subst e; rw [hth] at hu'; cases hu'; exact ⟨_, rfl, hthj, huj.2⟩
    · exact ⟨u, hu', huj⟩

/-- **A detach keeps `HoldOk`**: the detacher held the permission of the thread it detached,
which nobody holds any more; the detacher, another thread, keeps its own flags. -/
theorem HoldOk.detach {g : Ghost X} {k : Cfg σ μ E C R} {i t : Tid} {th u : Thr σ μ E C R} {c : C}
    (h : HoldOk g k) (hth : k.get i = some th) (hu : k.get t = some u)
    (hhold : g.hold t = some i) : HoldOk (g.join t) (k.detachT i t th u c) := by
  have hti : t ≠ i := (h t i hhold).2.1
  intro w j hw'
  simp only [Ghost.join] at hw'
  by_cases hwt : w = t
  · simp [hwt] at hw'
  · simp only [hwt, ite_false] at hw'
    obtain ⟨hj, hwj, u', hu', hu'j⟩ := h w j hw'
    refine ⟨by rw [Cfg.has_detachT _ _ hth hu]; exact hj, hwj, ?_⟩
    rw [Cfg.get_detachT k c hth hu]
    by_cases hwi : w = i
    · subst hwi; rw [hth] at hu'; cases hu'
      refine ⟨_, ite_eq_left rfl, hu'j.1, ?_⟩
      simp [hti, hu'j.2]
    · simp only [hwi, hwt, ite_false]; exact ⟨u', hu', hu'j⟩

/-- **The join permissions as a ghost component**: the ghost state `Ghost X`, a thread's view its
permissions (`Ghost.perms`), a spawn's gift the permissions the parent passes, the right to join
`t` the permission `P t = some xt`; it holds no resource, every step may end as it does, and it
answers no request (a thread at a barrier has no assertion); a join and a detach consume the
permission. The default component of `PSpec`. -/
@[reducible] def joinGhost (X : Type) : PGhost X σ μ E C R Blk Loc Cell Info where
  St := Ghost X
  V := Perms X
  Gift := Perms X
  ix := Ghost.ix
  view := Ghost.perms
  start x₀ := Ghost.start fun _ => x₀
  empty := Perms.empty
  Ok := HoldOk
  Hold _ _ := emp
  Fresh _ P n := P n = none
  GiftOk P Q := Q.Sub P
  parent P n x Q := (P.without Q).add n x
  child Q := Q
  spawn g i n x Q := g.spawn i n x Q
  Joins P t xt := P t = some xt
  joined := Perms.erase
  join g _ t := g.join t
  detached := Perms.erase
  detach g _ t := g.join t
  EndOk _ _ _ := True
  ReqA _ _ _ _ _ _ := fun _ _ _ _ => False
  Ob _ _ := True
  start_ok _ _ _ _ t i ht := by simp [Ghost.start] at ht
  start_ix _ _ := rfl
  start_view _ := Ghost.start_perms _ _
  start_hold _ _ _ _ := rfl
  hold_bars _ _ _ _ := rfl
  fresh g k i th _ hok _ _ hn := by simp [Ghost.perms, hok.hold_none hn]
  ok_step p po g k i th c l nx s' hok _ _ hth hst hr hf _ _ :=
    hok.of_live (fun _ ht => (StepCase.step hth hst hr hf).has_mono ht)
      fun _ _ hu huj => after_live p l s' nx hth hu huj
  ok_spawn p po g k i th c l c₀ s₀ f s' x Q kd hok _ hids hth hst hr hQ := by
    have hcase := StepCase.step (po := po) hth hst hr rfl
    have hfresh : k.get th.next = none := hids.fresh (Cfg.get_mem hth)
    have hni : th.next ≠ i := by rw [← Cfg.get_id hth]; exact Tid.child_ne_self _ _
    refine hok.spawn hQ (Cfg.has_of_get hth) hni (fun _ ht => hcase.has_mono ht)
      (fun _ _ hu huj => after_live p l s' _ hth hu huj)
      ⟨{ id := th.next, st := s₀, status := .run c₀ }, ?_, rfl, rfl⟩
    rw [Cfg.get_after p k hth, ite_eq_right hni, hfresh]
    simp [Next.child]
  view_spawn g k i th _ x Q hok hth _ hn hQ := by
    have hni : th.next ≠ i := fun e => by rw [e, hth] at hn; cases hn
    exact ⟨Ghost.spawn_perms_self (Ne.symm hni),
      Ghost.spawn_perms_child (Ne.symm hni) (hok.hold_none hn) (hok.not_holder hn) hQ,
      fun j hji hjn => Ghost.spawn_perms_other (hok.hold_none hn) hQ hjn hji⟩
  ix_spawn _ _ _ _ _ _ := rfl
  hold_spawn _ _ _ _ _ _ := rfl
  join_ix _ _ _ _ _ _ hJ := (Ghost.perms_eq_some hJ).2
  join_live _ _ i t _ hok _ hJ :=
    let ⟨_, hti, u, hu, huj⟩ := hok t i (Ghost.perms_eq_some hJ).1
    ⟨hti, u, hu, huj⟩
  join_one _ _ _ _ _ _ _ _ hi hj :=
    Option.some.inj ((Ghost.perms_eq_some hi).1.symm.trans (Ghost.perms_eq_some hj).1)
  ok_join _ _ _ _ _ _ _ _ _ hok _ _ hth hst hu hus _ _ := hok.join hth hst hu hus
  view_join _ _ _ _ _ _ _ _ _ _ _ hJ :=
    ⟨Ghost.join_perms_self, fun _ hji _ => Ghost.join_perms_other (Ghost.perms_eq_some hJ).1 hji⟩
  ix_join _ _ _ := rfl
  hold_join _ _ _ _ := rfl
  ok_wake _ _ _ _ _ _ hok hjd _ hth hst _ :=
    hok.unblock hth (joined_false hjd hth (by rw [hst]; intro r h; cases h))
  ok_detach _ _ _ _ _ _ _ _ hok _ _ hth _ hu _ _ hJ := hok.detach hth hu (Ghost.perms_eq_some hJ).1
  view_detach _ _ _ _ _ _ hJ :=
    ⟨Ghost.join_perms_self, fun _ hji => Ghost.join_perms_other (Ghost.perms_eq_some hJ).1 hji⟩
  ix_detach _ _ _ := rfl
  hold_detach _ _ _ _ := rfl
  bar_step := by
    intros
    rename_i ha
    obtain ⟨_, _, _, h, _⟩ := ha
    exact (h : False).elim
  bar_fault := by
    intros
    rename_i ha _
    obtain ⟨_, h⟩ := ha
    exact (h : False).elim

section JoinGhost

/-! The join permissions' data, unfolded (`rfl`), for rewriting. -/

variable {P Q : Perms X} {g : Ghost X} {k : Cfg σ μ E C R} {n t : Tid} {x : X}

@[simp] theorem joinGhost_ix :
    (joinGhost X : PGhost X σ μ E C R Blk Loc Cell Info).ix g t = g.ix t := rfl

@[simp] theorem joinGhost_view :
    (joinGhost X : PGhost X σ μ E C R Blk Loc Cell Info).view g t = g.perms t := rfl

@[simp] theorem joinGhost_ok :
    (joinGhost X : PGhost X σ μ E C R Blk Loc Cell Info).Ok g k = HoldOk g k := rfl

@[simp] theorem joinGhost_hold :
    (joinGhost X : PGhost X σ μ E C R Blk Loc Cell Info).Hold g k = emp := rfl

@[simp] theorem joinGhost_fresh {i : Tid} :
    (joinGhost X : PGhost X σ μ E C R Blk Loc Cell Info).Fresh i P n = (P n = none) := rfl

@[simp] theorem joinGhost_giftOk :
    (joinGhost X : PGhost X σ μ E C R Blk Loc Cell Info).GiftOk P Q = Q.Sub P := rfl

@[simp] theorem joinGhost_parent :
    (joinGhost X : PGhost X σ μ E C R Blk Loc Cell Info).parent P n x Q = (P.without Q).add n x :=
  rfl

@[simp] theorem joinGhost_child :
    (joinGhost X : PGhost X σ μ E C R Blk Loc Cell Info).child Q = Q := rfl

@[simp] theorem joinGhost_joins :
    (joinGhost X : PGhost X σ μ E C R Blk Loc Cell Info).Joins P t x = (P t = some x) := rfl

@[simp] theorem joinGhost_joined :
    (joinGhost X : PGhost X σ μ E C R Blk Loc Cell Info).joined P t = P.erase t := rfl

end JoinGhost

end FVM.Concurrency
