import FVM.Libraries.GpuKit.Geometry
import FVM.Libraries.Concurrency.PoolGraph.Basic
import FVM.Libraries.Concurrency.Model.Scope

/-!
# Every access carries its thread's place: the graph of a launch agrees with its geometry

A memory model with scopes reads an access's scope off the place its mode carries, and the place a
launch gives the issuing thread off the thread's number (`Graph.PlacesAgree`): the two agree when
every mode of the graph carries the place of its own thread. This file proves that agreement for
the graph of a pool run (`poolRunGraph`) from what the run's threads do, in three steps.

* **The log.** The graph numbers a thread by its id's code (`Tid.enc`) and labels only the pool's
  memory events with a mode (`PoolEv.lab`, `Lab.mode?`). So, when every memory event `(t, .mem a)`
  of the run carries in its mode (`accMode`) the place the geometry gives `t`'s code (`LogPlaced`),
  the graph's modes carry their threads' places (`poolRunGraph_placesAgree`), over any number of
  threads.
* **A move.** Only a running thread's step emits memory events, all its own: those the hook reads
  off the memory before and after the step (`MoveOk.mem_step`). A join, a wake-up, a detach and a
  barrier move emit none.
* **A run.** So a language discharges the agreement step by step (`Reach.placesAgree`): an
  invariant `I` of the configurations that holds at the start and that every move keeps, under
  which every access a running thread's step appends carries the place of the stepping thread's
  code. The invariant is where a language keeps what lets a thread know its place (its state's
  coordinates, the host's count of the threads it spawned). Every run from the start then has a
  graph whose modes carry their threads' places.

Over a launch's geometry (`Geometry.geo`), the place of a thread's code is `pre` followed by the
thread's place in the grid for a launched thread `g.tidOf i`, and `other` for every other thread
(`Geometry.geo_tid_cases`). So the agreement holds when each launched thread's accesses carry its
place in the grid and the other threads' carry `other` (`Reach.placesAgree_geo`). Those places are
the ones the scopes read:

* **Places and units.** Two threads of the grid agree on their first `s` coordinates exactly when
  they are in one unit of level `s` (`Geometry.placeOf_take_eq_iff`): a scope that reads `s`
  levels of the grid, past `pre`, includes the threads of one unit. Distinct threads have distinct
  places (`Geometry.placeOf_inj`), and a unit's member of index `k` (`Geometry.memberTid`) is one of
  its threads exactly when `k` is below the unit's size (`Geometry.memberTid_mem_members_iff`).
-/

namespace FVM.GpuKit

open FVM.Concurrency

section Log

variable {E K X V Md O : Type}

/-- **The mode of a memory access**: every access carries one, a fence included. -/
def accMode : Access X V Md → Md
  | .read _ _ m | .write _ _ m | .update _ _ _ m | .fence m => m

/-- The graph's label of an access has the access's mode. -/
theorem mode?_lab (a : Access X V Md) : (a.lab : Lab Md X V O).mode? = some (accMode a) := by
  cases a <;> rfl

variable [ModeClass Md]

/-- **Every access of the run carries its thread's place** under `geo`, which gives each thread
number its place: the mode of each memory event `(t, .mem a)` carries `geo` of `t`'s code. -/
def LogPlaced (geo : Nat → Place) (L : List (Ev E (Access X V Md))) : Prop :=
  ∀ t a, (t, PoolEv.mem a) ∈ L → ModeClass.place (accMode a) = geo t.enc

/-- **Whether every access of the run carries its thread's place**, as a test computes it:
`LogPlaced` follows (`logPlaced_of_check`). -/
def LogPlaced.check (geo : Nat → Place) (L : List (Ev E (Access X V Md))) : Bool :=
  L.all fun q => match q.2 with
    | .mem a => ModeClass.place (accMode a) == geo q.1.enc
    | _ => true

/-- A run that passes the check carries its threads' places. -/
theorem logPlaced_of_check {geo : Nat → Place} {L : List (Ev E (Access X V Md))}
    (h : LogPlaced.check geo L = true) : LogPlaced geo L := fun t a ht => by
  have := List.all_eq_true.mp h _ ht
  simpa using this

variable [LT K] [DecidableEq K] [DecidableEq X]

/-- **When every access of the run carries its thread's place, so does every mode of the run's
graph**, over any number of threads `n`: the graph labels only memory events with a mode, and
numbers each thread by its id's code. -/
theorem poolRunGraph_placesAgree {obs : E → Option O} {rsrc wkey : Md → Option K}
    {L : List (Ev E (Access X V Md))} {geo : Nat → Place} (h : LogPlaced geo L) (n : Nat) :
    (poolRunGraph obs rsrc wkey L n).PlacesAgree geo := by
  intro e l m hl hm
  by_cases he : e.tid < n
  · have hl' : ((labelRun (PoolEv.lab obs) (numLog L)).graph n (fun _ => none)
        fun _ _ => False).lab e = some l := hl
    rw [lab_evAt _ _ _ _ _ e he, Option.bind_eq_some_iff] at hl'
    obtain ⟨pe, hpe, hlab⟩ := hl'
    have hmem := tid_mem_of_evAt _ hpe
    simp only [numLog, List.mem_map, numEv, Prod.mk.injEq] at hmem
    obtain ⟨⟨t, pe'⟩, ht, htid, rfl⟩ := hmem
    simp only at htid
    rw [← htid]
    cases pe' with
    | mem a =>
      simp only [PoolEv.lab, Option.some.injEq] at hlab
      subst hlab
      rw [mode?_lab, Option.some.injEq] at hm
      subst hm
      exact h t a ht
    | ev x =>
      simp only [PoolEv.lab, Option.map_eq_some_iff] at hlab
      obtain ⟨_, -, rfl⟩ := hlab
      simp [Lab.mode?] at hm
    | badJoin u why =>
      cases why <;> simp [PoolEv.lab] at hlab <;> subst hlab <;> simp [Lab.mode?] at hm
    | newBar _ | badBar _ _ | free _ => simp [PoolEv.lab] at hlab
    | test _ _ m =>
      cases m <;> simp [PoolEv.lab] at hlab
      subst hlab; simp [Lab.mode?] at hm
    | rdv _ e =>
      cases e <;> simp [PoolEv.lab] at hlab <;> subst hlab <;> simp [Lab.mode?] at hm
    | _ => simp only [PoolEv.lab, Option.some.injEq] at hlab; subst hlab; simp [Lab.mode?] at hm
  · simp [poolRunGraph, poolGraph, poolLabels, Graph.lab, LabRun.graph, he] at hl

end Log

section Run

variable {σ μ ε E C R M : Type}

/-- **A move's memory events are a running thread's step's, all its own**: they are tagged with
the moving thread `i`, which was running at a control `c` and whose step from its state in `k`
ended without a fault in a state `s'`, and they are among those the hook reads off the memory
before and after that step. A join, a wake-up, a detach and a barrier move emit none. -/
theorem MoveOk.mem_step {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} (h : MoveOk p po k i l k') {t : Tid} {a : M}
    (ht : (t, PoolEv.mem a) ∈ l) :
    t = i ∧ ∃ (th : Thr σ μ E C R) (c : C) (l₁ : List E) (nx : Next σ μ C R) (s' : σ),
      k.get i = some th ∧ th.status = .run c ∧
      (p.step i c).run (po.thr i) (k.stateOf p th) = .ret l₁ (.ok nx, s') ∧
      a ∈ p.ext k.mem (p.L.get s') := by
  cases h.cases with
  | @step th c l₁ nx s' hth hst hr _ =>
    simp only [tagEv, tagMem, tagAccs, List.mem_append, List.mem_map, Prod.mk.injEq] at ht
    rcases ht with (⟨_, -, -, h⟩ | ⟨a', ha', rfl, h⟩) | h
    · cases h
    · cases h; exact ⟨rfl, th, c, l₁, nx, s', hth, hst, hr, ha'⟩
    · cases nx <;> simp [Next.evs] at h
  | join => simp at ht
  | wake => simp at ht
  | detach => simp at ht
  | bar _ _ hb =>
    obtain ⟨pe, -, rfl, hpe, -⟩ := Cfg.barMove_ok hb
    simp only [List.mem_singleton, Prod.mk.injEq] at ht
    obtain ⟨-, rfl⟩ := ht
    simp [PoolEv.isBarOrRdv] at hpe

variable {X V Md : Type} [ModeClass Md]

/-- **A run keeps every access at its thread's place** when an invariant `I` of the
configurations holds at the start, every move keeps it, and under it every access a running
thread `i`'s step appends (read by the hook off the memory before and after the step) carries in
its mode the place `geo` gives `i`'s code. The invariant holds at the end too. -/
theorem Reach.logPlaced {p : Prog σ μ ε E C R (Access X V Md)} {po : POrc}
    {k₀ k : Cfg σ μ E C R} {l : List (Ev E (Access X V Md))} {geo : Nat → Place}
    (I : Cfg σ μ E C R → Prop) (h₀ : I k₀)
    (hI : ∀ {k₁ k₂ : Cfg σ μ E C R} {i : Tid} {l₂ : List (Ev E (Access X V Md))},
      I k₁ → MoveOk p po k₁ i l₂ k₂ → I k₂)
    (hacc : ∀ {k₁ : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R} {c : C} {l₁ : List E}
      {nx : Next σ μ C R} {s' : σ}, I k₁ → k₁.get i = some th → th.status = .run c →
      (p.step i c).run (po.thr i) (k₁.stateOf p th) = .ret l₁ (.ok nx, s') →
      ∀ a ∈ p.ext k₁.mem (p.L.get s'), ModeClass.place (accMode a) = geo i.enc)
    (h : Reach p po k₀ l k) : I k ∧ LogPlaced geo l := by
  induction h with
  | refl => exact ⟨h₀, fun _ _ ht => by simp at ht⟩
  | tail _ hs ih =>
    obtain ⟨hk, hl⟩ := ih
    refine ⟨hI hk hs, fun t a ht => ?_⟩
    rcases List.mem_append.mp ht with ht | ht
    · exact hl t a ht
    · obtain ⟨rfl, th, c, l₁, nx, s', hth, hst, hr, ha⟩ := MoveOk.mem_step hs ht
      exact hacc hk hth hst hr a ha

variable {K O : Type} [LT K] [DecidableEq K] [DecidableEq X]

/-- **The graph of every run agrees with the geometry** (`Graph.PlacesAgree`), over any number of
threads, when an invariant of the configurations holds at the start, every move keeps it, and under
it every access a running thread's step appends carries the place of the stepping thread's code
(`Reach.logPlaced`, `poolRunGraph_placesAgree`). -/
theorem Reach.placesAgree {p : Prog σ μ ε E C R (Access X V Md)} {po : POrc}
    {k₀ k : Cfg σ μ E C R} {l : List (Ev E (Access X V Md))} {geo : Nat → Place}
    (I : Cfg σ μ E C R → Prop) (h₀ : I k₀)
    (hI : ∀ {k₁ k₂ : Cfg σ μ E C R} {i : Tid} {l₂ : List (Ev E (Access X V Md))},
      I k₁ → MoveOk p po k₁ i l₂ k₂ → I k₂)
    (hacc : ∀ {k₁ : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R} {c : C} {l₁ : List E}
      {nx : Next σ μ C R} {s' : σ}, I k₁ → k₁.get i = some th → th.status = .run c →
      (p.step i c).run (po.thr i) (k₁.stateOf p th) = .ret l₁ (.ok nx, s') →
      ∀ a ∈ p.ext k₁.mem (p.L.get s'), ModeClass.place (accMode a) = geo i.enc)
    (h : Reach p po k₀ l k) (obs : E → Option O) (rsrc wkey : Md → Option K) (n : Nat) :
    (poolRunGraph obs rsrc wkey l n).PlacesAgree geo :=
  poolRunGraph_placesAgree (Reach.logPlaced I h₀ hI hacc h).2 n

end Run

/-! ## Over a launch's geometry -/

namespace Geometry

/-- **The place of a launched thread's code is its place in the grid**, after `pre`. -/
theorem geo_enc_tidOf (g : Geometry) (pre other : List Nat) {i : Nat} (hi : i < g.threads) :
    g.geo pre other (g.tidOf i).enc = pre ++ g.placeOf i := by
  simp [geo, tidOf, Tid.root, Tid.child, hi]

/-- **The place of a thread's code**: that of a launched thread `g.tidOf i` (`geo_enc_tidOf`), or
`other` for a thread the launch did not spawn as one of the grid's (the host, a barrier, a
rendezvous, a thread a launched thread spawned). -/
theorem geo_tid_cases (g : Geometry) (pre other : List Nat) (t : Tid) :
    (∃ i, i < g.threads ∧ t = g.tidOf i) ∨ g.geo pre other t.enc = other := by
  unfold geo
  rw [Tid.dec_enc]
  match t with
  | [k] =>
    by_cases hk : g.nobjs ≤ k ∧ k - g.nobjs < g.threads
    · refine .inl ⟨k - g.nobjs, hk.2, ?_⟩
      simp only [tidOf, Tid.root, Tid.child, List.cons.injEq, and_true]
      omega
    · exact .inr (by simp only [hk, ↓reduceIte])
  | [] => exact .inr rfl
  | _ :: _ :: _ => exact .inr rfl

end Geometry

section Launch

variable {σ μ ε E C R X V Md K O : Type} [ModeClass Md] [LT K] [DecidableEq K] [DecidableEq X]

/-- **The graph of every run of a launch agrees with its geometry** (`Graph.PlacesAgree` at
`g.geo pre other`), when an invariant of the configurations holds at the start and every move
keeps it, and under it every access a step of launched thread `g.tidOf i` appends carries its place
in the grid after `pre`, and every access a step of any other thread appends carries `other`
(`Reach.placesAgree`, `Geometry.geo_enc_tidOf`, `Geometry.geo_tid_cases`). -/
theorem Reach.placesAgree_geo (g : Geometry) (pre other : List Nat)
    {p : Prog σ μ ε E C R (Access X V Md)} {po : POrc}
    {k₀ k : Cfg σ μ E C R} {l : List (Ev E (Access X V Md))}
    (I : Cfg σ μ E C R → Prop) (h₀ : I k₀)
    (hI : ∀ {k₁ k₂ : Cfg σ μ E C R} {i : Tid} {l₂ : List (Ev E (Access X V Md))},
      I k₁ → MoveOk p po k₁ i l₂ k₂ → I k₂)
    (hacc : ∀ {k₁ : Cfg σ μ E C R} {t : Tid} {th : Thr σ μ E C R} {c : C} {l₁ : List E}
      {nx : Next σ μ C R} {s' : σ}, I k₁ → k₁.get t = some th → th.status = .run c →
      (p.step t c).run (po.thr t) (k₁.stateOf p th) = .ret l₁ (.ok nx, s') →
      ∀ a ∈ p.ext k₁.mem (p.L.get s'),
        (∀ i, i < g.threads → t = g.tidOf i →
          ModeClass.place (accMode a) = pre ++ g.placeOf i) ∧
        ((∀ i, i < g.threads → t ≠ g.tidOf i) → ModeClass.place (accMode a) = other))
    (h : Reach p po k₀ l k) (obs : E → Option O) (rsrc wkey : Md → Option K) (n : Nat) :
    (poolRunGraph obs rsrc wkey l n).PlacesAgree (g.geo pre other) := by
  refine Reach.placesAgree I h₀ hI (fun hk hth hst hr a ha => ?_) h obs rsrc wkey n
  rename_i t _ _ _ _ _
  obtain ⟨hl, ho⟩ := hacc hk hth hst hr a ha
  by_cases hL : ∃ i, i < g.threads ∧ t = g.tidOf i
  · obtain ⟨i, hi, rfl⟩ := hL
    rw [g.geo_enc_tidOf pre other hi]; exact hl i hi rfl
  · have hgo := (g.geo_tid_cases pre other t).resolve_left hL
    rw [hgo]
    exact ho fun i hi he => hL ⟨i, hi, he⟩

end Launch

/-! ## Places and units

A scope level `s` includes the threads whose first `s` coordinates agree (`Place.includes`); over a
launch's geometry, those are the threads of one unit of level `s` (`Geometry.placeOf_take_eq_iff`),
and two threads of the grid have distinct places (`Geometry.placeOf_inj`). A unit's members, named
by their index within it, are its threads for an index below its size and only then
(`Geometry.memberTid_mem_members_iff`). -/

namespace Geometry

/-- **A unit of level `l` splits into the units of level `l + 1`**: as many threads as the level's
size times those of one unit of the next level, for a level of the geometry. -/
theorem unitThreads_eq_mul (g : Geometry) {l : Nat} (hl : l < g.levels.length) :
    g.unitThreads l = (g.level l).size * g.unitThreads (l + 1) := by
  simp only [unitThreads, level, List.drop_eq_getElem_cons hl, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hl, Option.getD_some]
  rfl

/-- **Past the innermost level, a unit is one thread.** -/
theorem unitThreads_of_le (g : Geometry) {l : Nat} (hl : g.levels.length ≤ l) :
    g.unitThreads l = 1 := by
  simp [unitThreads, List.drop_of_length_le hl, below]

/-- **Two threads of the grid agree on their first `s` coordinates exactly when they are in one
unit of level `s`**: the threads a scope level `s` includes are those of one unit of that level.
Past the innermost level, a unit is one thread, and the whole places agree (`placeOf_inj`). -/
theorem placeOf_take_eq_iff (g : Geometry) {i i' : Nat} (hi : i < g.threads)
    (hi' : i' < g.threads) (s : Nat) :
    (g.placeOf i).take s = (g.placeOf i').take s ↔ g.unitOf s i = g.unitOf s i' := by
  induction s with
  | zero =>
    simp only [List.take_zero, true_iff, unitOf, unitThreads, List.drop_zero]
    rw [Nat.div_eq_of_lt (show i < below g.levels from hi),
      Nat.div_eq_of_lt (show i' < below g.levels from hi')]
  | succ s ih =>
    by_cases hs : s < g.levels.length
    · rw [List.take_add_one, List.take_add_one, g.placeOf_getElem? i hs, g.placeOf_getElem? i' hs]
      simp only [Option.toList_some]
      have hsplit : ∀ {A B : List Nat} {a b : Nat}, A ++ [a] = B ++ [b] ↔ A = B ∧ a = b :=
        fun {A B a b} => ⟨fun h => by
          obtain ⟨h1, h2⟩ := List.append_inj' h rfl
          exact ⟨h1, List.singleton_inj.1 h2⟩, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
      rw [hsplit, ih]
      simp only [unitOf, g.unitThreads_eq_mul hs, Nat.mul_comm (g.level s).size,
        ← Nat.div_div_eq_div_mul]
      generalize i / g.unitThreads (s + 1) = q
      generalize i' / g.unitThreads (s + 1) = q'
      constructor
      · rintro ⟨h1, h2⟩
        rw [← Nat.div_add_mod q (g.level s).size, ← Nat.div_add_mod q' (g.level s).size, h1, h2]
      · rintro rfl
        exact ⟨rfl, rfl⟩
    · have hl : g.levels.length ≤ s := Nat.le_of_not_lt hs
      have htake : ∀ j, (g.placeOf j).take (s + 1) = (g.placeOf j).take s := fun j => by
        rw [List.take_of_length_le (by rw [placeOf_length]; omega),
          List.take_of_length_le (by rw [placeOf_length]; omega)]
      rw [htake, htake, ih]
      simp only [unitOf, g.unitThreads_of_le hl, g.unitThreads_of_le (Nat.le_succ_of_le hl)]

/-- **Two threads of the grid at one place are one thread**: the places of the grid's threads are
distinct (`placeOf_take_eq_iff` past the innermost level, where a unit is one thread). -/
theorem placeOf_inj (g : Geometry) {i i' : Nat} (hi : i < g.threads) (hi' : i' < g.threads)
    (h : g.placeOf i = g.placeOf i') : i = i' := by
  have := (g.placeOf_take_eq_iff hi hi' g.levels.length).1 (by rw [h])
  simpa [unitOf, g.unitThreads_of_le (Nat.le_refl _)] using this

/-- **Member `k` of thread `i`'s unit of level `l` is one of the unit's threads exactly when `k` is
below the unit's size**: past it, `memberTid` names a thread of another unit, or past the grid. -/
theorem memberTid_mem_members_iff (g : Geometry) (l i k : Nat) :
    g.memberTid l i k ∈ g.members l i ↔ k < g.unitThreads l := by
  constructor
  · intro h
    obtain ⟨k', hk', he⟩ := List.mem_map.1 h
    have := g.tidOf_inj he
    rw [List.mem_range] at hk'
    omega
  · intro hk
    exact List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩

/-- **Member `k` of a unit, `k` below its size, is one of its threads**
(`memberTid_mem_members_iff`). -/
theorem memberTid_mem_members (g : Geometry) (l i : Nat) {k : Nat} (hk : k < g.unitThreads l) :
    g.memberTid l i k ∈ g.members l i :=
  (g.memberTid_mem_members_iff l i k).2 hk

end Geometry

end FVM.GpuKit
