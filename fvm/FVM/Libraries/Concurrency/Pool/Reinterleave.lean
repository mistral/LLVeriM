import FVM.Libraries.Concurrency.Pool.Reach
import FVM.Libraries.Concurrency.Pool.Events.Thread

/-!
# Re-interleavings that keep the common-thread order

For truncation and arbitrary continuation to report the same UB on a model of whole runs, a
consistent log is re-ordered so that each prefix is consistent, keeping each thread's events, and
the runs with a fault must be closed under such re-orderings (`ReinterleaveClosed`,
`rules_coincide'`; docs: pool, "Common-thread re-orderings"). A pool's runs are not closed under
every re-interleaving (`SameThreads`): one that puts a child's event before its `spawn` is no run
(`not_closed` in `FVM.Tests.Concurrency.Pool.PostUB`). The relation they can be closed under
keeps, besides each thread's events, the common-thread order:

* **`SameCommon L L'`**: for every thread `t`, the events about `t` (`about`: the events `t`
  emitted, and those that name it: its `spawn`, its `join`s, failed joins and detaches) are in the
  same order in both logs. A barrier or a rendezvous is named
  like a thread (its id is a node of the spawn tree, `Thr.next`), and the events about it are its
  creation, arrivals, leaves, drops or quits and faults, so a re-ordering keeps every arrival of a
  phase or a meeting before every leave of it; the fault of a pool stuck at a strict barrier, and a
  failed join for another join of its thread pending, are about every thread and object
  (`PoolEv.global`), so each keeps its place. So a child's events
  stay after its `spawn`, a `join` of `t` stays after `t`'s events and after the other joins of
  `t` before it, and a failed join of a thread before its `spawn` (its `badJoin` event,
  `Reach.join_bad`) stays before it. The events each thread emitted keep their order
  (`SameCommon.sameThreads`), so each thread's projection is the same in both logs.

Tree ids (`Pool.Tid`) make such a re-ordering name the same threads: a spawned thread's id is its
parent's next child (`Reach.spawns`), whatever the other threads did before.

**The closure** of the pool's runs under `SameCommon` holds for programs blind to the shared memory,
under the conditions of `reinterleaveClosed_sameCommon` (`Pool.Blind`), by a commutation argument
(`Pool.Commute`). This module holds the relation and the list half of that argument: **two logs
related by `SameCommon` differ by adjacent swaps of events about no common thread**
(`SameCommon.swapEq`, through `SameCommon.cons_split`: the first event of the re-ordering is
preceded in the original only by events independent of it). `SameCommon.of_threads` decides the
relation on concrete logs.

The same relation over items of any kind about indices of any kind (`SameProj`) has the same list
half (`SameProj.cons_split`): its instances are the re-orderings of whole moves (`SameBlocks`) and
of moves keeping each key's order too (`Pool.Commute`, `Pool.Keyed`).

Swaps of items independent by any relation, not only by footprints (`SwapEqBy`), are the list half
of the closure for any independence (`SwapSys`, `Pool.Swap`): the re-orderings that keep
each index's order are among them (`SameProj.swapEqBy`), and so is the re-ordering of an
interleaving of two lists into one after the other (`Merge.swapEqBy`).

**Credits.** Logs equal up to swaps of adjacent independent events are the traces of
A. Mazurkiewicz, "Concurrent Program Schemes and their Interpretations", DAIMI Report Series 6(78),
Aarhus University, 1977; here two events are independent when they are about no common thread
(docs: credits, "The pool").
-/

namespace FVM.Concurrency

variable {E M : Type}

/-- Whether a pool event names thread or barrier `t`: the `spawn`, a `join`, a failed join or a
detach of `t`; an event of barrier `t` (its creation, an arrival, a leave, a drop, a fault) or of
rendezvous `t` (`PoolEv.rdv`); and a
fault of a stuck pool, and a failed join for another join of its thread pending, name every thread
and object (`PoolEv.global`). A barrier or a rendezvous is named like a thread: its id is a node of
the spawn tree no thread has (`Thr.next`), and the events about it are those that read or change
it, so a common-thread re-ordering keeps every arrival of a phase before every leave of it, and a
fault of a stuck pool after every event before it. -/
def PoolEv.names (t : Tid) : PoolEv E M → Bool
  | .spawn u _ => u == t
  | .join u => u == t
  | .badJoin u why => u == t || why.global
  | .detach u => u == t
  | .newBar b | .arrive b _ _ _ | .leave b _ _ | .test b _ _ _ | .drop b _ _ | .free b => b == t
  | .badBar b why => b == t || why.global
  | .rdv r _ => r == t
  | .ev _ | .mem _ => false

/-- **Whether a pool event is about every thread and object**: the fault of a pool stuck at a
barrier or a rendezvous, which reads every thread (`Cfg.stuck`, `BarFail.global`), and a join's
fault for another join of its thread pending, which reads every thread's wait (`Cfg.joinPending`,
`JoinFail.global`). -/
def PoolEv.global : PoolEv E M → Bool
  | .badBar _ why => why.global
  | .badJoin _ why => why.global
  | _ => false

/-- **Whether an event is about thread `t`**: one that `t` emitted (tagged with `t`), or one that
names `t`. -/
def about (t : Tid) (e : Ev E M) : Bool := e.1 == t || e.2.names t

/-- The events about thread or object `t`, in log order (`about`). -/
def aboutProj (L : List (Ev E M)) (t : Tid) : List (Ev E M) := L.filter (about t)

/-- **`L'` re-interleaves `L` keeping the common-thread order**: for every thread, the events
about it are in the same order. -/
def SameCommon (L L' : List (Ev E M)) : Prop := ∀ t, aboutProj L t = aboutProj L' t

theorem SameCommon.refl (L : List (Ev E M)) : SameCommon L L := fun _ => rfl

theorem SameCommon.symm {L L' : List (Ev E M)} (h : SameCommon L L') : SameCommon L' L :=
  fun t => (h t).symm

theorem SameCommon.trans {L₁ L₂ L₃ : List (Ev E M)} (h₁ : SameCommon L₁ L₂)
    (h₂ : SameCommon L₂ L₃) : SameCommon L₁ L₃ :=
  fun t => (h₁ t).trans (h₂ t)

/-- Appending the same events keeps the common-thread order. -/
theorem SameCommon.append {L L' : List (Ev E M)} (h : SameCommon L L') (N : List (Ev E M)) :
    SameCommon (L ++ N) (L' ++ N) :=
  fun t => by simp only [aboutProj, List.filter_append]; rw [show L.filter (about t) =
    L'.filter (about t) from h t]

/-- The events a thread emitted, tagged with it, are about it. -/
theorem about_of_tag {t : Tid} {e : Ev E M} (h : e.1 = t) : about t e = true := by
  simp [about, h]

/-- **What an event that is neither a barrier event nor global is about**: its thread, or the
thread its spawn, join, failed join or detach names. A global event, a failed join for another join
of its thread pending (`JoinFail.global`), is about every thread. -/
theorem about_cases {t j : Tid} {pe : PoolEv E M} (hb : pe.isBarOrRdv = false)
    (hg : pe.global = false) (h : about t (j, pe) = true) :
    j = t ∨ (∃ kd, pe = .spawn t kd) ∨ pe = .join t ∨ (∃ why, pe = .badJoin t why) ∨
      pe = .detach t := by
  simp only [about, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact .inl h
  · right
    cases pe <;> simp_all [PoolEv.names, PoolEv.isBarOrRdv, PoolEv.global]

/-- **Keeping the common-thread order keeps each thread's events**: a thread's projection is the
part of its events-about that are its own. -/
theorem SameCommon.sameThreads {L L' : List (Ev E M)} (h : SameCommon L L') :
    SameThreads Prod.fst L L' := by
  intro t
  have key : ∀ N : List (Ev E M), projThr Prod.fst N t = (aboutProj N t).filter (·.1 == t) := by
    intro N
    unfold projThr aboutProj
    rw [List.filter_filter]
    apply List.filter_congr
    intro e _
    by_cases he : e.1 = t
    · simp [he, about]
    · have h' : (e.1 == t) = false := beq_false_of_ne he
      simp [h', he]
  rw [key L, key L', h t]

/-- **Keeping the common-thread order keeps the order of the `spawn` and the `join`s of each
thread.** -/
theorem SameCommon.names {L L' : List (Ev E M)} (h : SameCommon L L') (t : Tid) :
    L.filter (fun e => e.2.names t) = L'.filter (fun e => e.2.names t) := by
  have key : ∀ N : List (Ev E M), N.filter (fun e => e.2.names t) =
      (aboutProj N t).filter (fun e => e.2.names t) := by
    intro N
    unfold aboutProj
    rw [List.filter_filter]
    apply List.filter_congr
    intro e _
    cases hn : e.2.names t <;> simp [hn, about]
  rw [key L, key L', h t]

/-! ## Common-thread re-orderings are adjacent swaps of independent events -/

/-- The thread or object a pool event names, if it is a `spawn`, a `join`, a failed join, a
detach, a barrier event or a rendezvous event. -/
def PoolEv.named? : PoolEv E M → Option Tid
  | .spawn u _ => some u
  | .join u => some u
  | .badJoin u _ => some u
  | .detach u => some u
  | .newBar b | .arrive b _ _ _ | .leave b _ _ | .test b _ _ _ | .drop b _ _ | .free b | .badBar b _ =>
    some b
  | .rdv r _ => some r
  | .ev _ | .mem _ => none

/-- The threads and objects an event is about, but for every one a global event is about: its
own, and the one it names. -/
def threadsOf (e : Ev E M) : List Tid := e.1 :: e.2.named?.toList

theorem PoolEv.names_iff {t : Tid} {q : PoolEv E M} :
    q.names t = true ↔ q.named? = some t ∨ q.global = true := by
  cases q with
  | ev e => simp [PoolEv.names, PoolEv.named?, PoolEv.global]
  | mem m => simp [PoolEv.names, PoolEv.named?, PoolEv.global]
  | spawn u kd => simp [PoolEv.names, PoolEv.named?, PoolEv.global]
  | join u => simp [PoolEv.names, PoolEv.named?, PoolEv.global]
  | badJoin u why =>
    cases why <;> simp [PoolEv.names, PoolEv.named?, PoolEv.global, JoinFail.global]
  | detach u => simp [PoolEv.names, PoolEv.named?, PoolEv.global]
  | newBar b => simp [PoolEv.names, PoolEv.named?, PoolEv.global]
  | arrive b n kd => simp [PoolEv.names, PoolEv.named?, PoolEv.global]
  | leave b n => simp [PoolEv.names, PoolEv.named?, PoolEv.global]
  | test b n m => simp [PoolEv.names, PoolEv.named?, PoolEv.global]
  | drop b n kd => simp [PoolEv.names, PoolEv.named?, PoolEv.global]
  | free b => simp [PoolEv.names, PoolEv.named?, PoolEv.global]
  | badBar b why => cases why <;> simp [PoolEv.names, PoolEv.named?, PoolEv.global]
  | rdv r e => simp [PoolEv.names, PoolEv.named?, PoolEv.global]

theorem about_iff_mem {t : Tid} {e : Ev E M} :
    about t e = true ↔ t ∈ threadsOf e ∨ e.2.global = true := by
  obtain ⟨i, q⟩ := e
  simp only [about, Bool.or_eq_true, beq_iff_eq, PoolEv.names_iff, threadsOf, List.mem_cons,
    Option.mem_toList]
  constructor
  · rintro (h | h | h)
    · exact .inl (.inl h.symm)
    · exact .inl (.inr h)
    · exact .inr h
  · rintro ((h | h) | h)
    · exact .inl h.symm
    · exact .inr (.inl h)
    · exact .inr (.inr h)

theorem about_of_mem {t : Tid} {e : Ev E M} (h : t ∈ threadsOf e) : about t e = true :=
  about_iff_mem.mpr (.inl h)

/-- Whether event `d` shares a thread or an object with `e`. -/
def dep (e d : Ev E M) : Bool :=
  e.2.global || d.2.global || (threadsOf e).any fun t => about t d

theorem dep_iff {e d : Ev E M} : dep e d = true ↔ ∃ t, about t e = true ∧ about t d = true := by
  unfold dep
  simp only [Bool.or_eq_true, List.any_eq_true]
  constructor
  · rintro ((h | h) | ⟨t, ht, hd⟩)
    · exact ⟨d.1, about_iff_mem.mpr (.inr h), about_of_tag rfl⟩
    · exact ⟨e.1, about_of_tag rfl, about_iff_mem.mpr (.inr h)⟩
    · exact ⟨t, about_of_mem ht, hd⟩
  · rintro ⟨t, he, hd⟩
    rcases about_iff_mem.mp he with ht | hg
    · exact .inr ⟨t, ht, hd⟩
    · exact .inl (.inl hg)

theorem takeWhile_all {α : Type} (p : α → Bool) : ∀ (l : List α), ∀ x ∈ l.takeWhile p, p x = true
  | [], _, h => by cases h
  | a :: l, x, h => by
    unfold List.takeWhile at h
    cases hp : p a with
    | false => rw [hp] at h; cases h
    | true =>
      rw [hp] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact hp
      · exact takeWhile_all p l x h

theorem dropWhile_head {α : Type} (p : α → Bool) :
    ∀ (l : List α) {d : α} {B : List α}, l.dropWhile p = d :: B → p d = false
  | [], _, _, h => by cases h
  | a :: l, d, B, h => by
    unfold List.dropWhile at h
    cases hp : p a with
    | false => rw [hp] at h; simp only [List.cons.injEq] at h; obtain ⟨rfl, -⟩ := h; exact hp
    | true => rw [hp] at h; exact dropWhile_head p l h

/-- **The first event of a common-thread re-ordering comes first among the events it depends on**:
if `L'` starts with `e` and keeps `L`'s common-thread order, then `L` is `A ++ e :: B` with no event
of `A` about a thread `e` is about, and the rest keeps the common-thread order. So two logs related
by `SameCommon` differ by swaps of adjacent events about no common thread. -/
theorem SameCommon.cons_split {L L' : List (Ev E M)} {e : Ev E M} (h : SameCommon L (e :: L')) :
    ∃ A B, L = A ++ e :: B ∧ (∀ d ∈ A, dep e d = false) ∧ SameCommon (A ++ B) L' := by
  have hA : ∀ d ∈ L.takeWhile (fun d => !dep e d), dep e d = false := fun d hd => by
    simpa using takeWhile_all _ L d hd
  have hnone : ∀ t, about t e = true → aboutProj (L.takeWhile (fun d => !dep e d)) t = [] := by
    intro t ht
    refine List.filter_eq_nil_iff.mpr fun d hd hdt => ?_
    have := hA d hd
    rw [show dep e d = true from dep_iff.mpr ⟨t, ht, hdt⟩] at this
    cases this
  have hsplit := List.takeWhile_append_dropWhile (p := fun d => !dep e d) (l := L)
  have hself : about e.1 e = true := by simp [about]
  cases hrest : L.dropWhile (fun d => !dep e d) with
  | nil =>
    exfalso
    have h1 := h e.1
    rw [← hsplit, hrest, List.append_nil, hnone e.1 hself] at h1
    simp [aboutProj, hself] at h1
  | cons d B =>
    have hd : dep e d = true := by simpa using dropWhile_head _ L hrest
    obtain ⟨t, ht, hdt⟩ := dep_iff.mp hd
    have h1 := h t
    have h0 := hnone t ht
    rw [← hsplit, hrest] at h1
    simp only [aboutProj, List.filter_append, List.filter_cons, hdt, ht, ↓reduceIte] at h1 h0
    rw [h0, List.nil_append, List.cons.injEq] at h1
    obtain ⟨rfl, -⟩ := h1
    refine ⟨_, B, by rw [hrest] at hsplit; exact hsplit.symm, hA, fun u => ?_⟩
    have hu := h u
    rw [← hsplit, hrest] at hu
    by_cases hue : about u d = true
    · have hu0 := hnone u hue
      simp only [aboutProj, List.filter_append, List.filter_cons, hue, ↓reduceIte] at hu hu0 ⊢
      rw [hu0, List.nil_append] at hu ⊢
      simpa using hu
    · simp only [aboutProj, List.filter_append, List.filter_cons, hue, Bool.false_eq_true,
        ↓reduceIte] at hu ⊢
      exact hu

/-- **Adjacent swaps of independent events**: `L'` is `L` with, repeatedly, two adjacent events
about no common thread exchanged. -/
inductive SwapEq : List (Ev E M) → List (Ev E M) → Prop where
  /-- no swap -/
  | refl (L : List (Ev E M)) : SwapEq L L
  /-- one swap of adjacent independent events, then more -/
  | swap (A : List (Ev E M)) {d e : Ev E M} (B : List (Ev E M)) {L' : List (Ev E M)} :
      dep e d = false → SwapEq (A ++ e :: d :: B) L' → SwapEq (A ++ d :: e :: B) L'

theorem SwapEq.trans {L₁ L₂ L₃ : List (Ev E M)} (h₁ : SwapEq L₁ L₂) (h₂ : SwapEq L₂ L₃) :
    SwapEq L₁ L₃ := by
  induction h₁ with
  | refl => exact h₂
  | swap A B hd _ ih => exact .swap A B hd (ih h₂)

theorem SwapEq.cons (e : Ev E M) {L L' : List (Ev E M)} (h : SwapEq L L') :
    SwapEq (e :: L) (e :: L') := by
  induction h with
  | refl => exact .refl _
  | swap A B hd _ ih => exact .swap (e :: A) B hd ih

/-- Moving `e` to the front over events independent of it. -/
theorem SwapEq.to_front {e : Ev E M} : ∀ (A B : List (Ev E M)), (∀ d ∈ A, dep e d = false) →
    SwapEq (A ++ e :: B) (e :: (A ++ B))
  | [], B, _ => .refl _
  | d :: A, B, hA => by
    have ih := SwapEq.to_front A B fun x hx => hA x (List.mem_cons_of_mem _ hx)
    have := SwapEq.swap [] (d := d) (e := e) (A ++ B) (hA d (List.mem_cons_self ..))
      (.refl (e :: d :: (A ++ B)))
    -- `d :: (A ++ e :: B)` reaches `d :: e :: (A ++ B)`, then the swap
    exact ((ih.cons d).trans (by simpa using this))

/-- **Keeping the common-thread order, checked on the threads the logs mention**: a thread no event
of either log is about has no events about it in either. A decision procedure for concrete logs. -/
theorem SameCommon.of_threads {L L' : List (Ev E M)}
    (h : ∀ t ∈ (L ++ L').flatMap threadsOf, aboutProj L t = aboutProj L' t) : SameCommon L L' := by
  intro t
  by_cases ht : t ∈ (L ++ L').flatMap threadsOf
  · exact h t ht
  · -- such a thread has the global events only, in the order every thread sees them
    have glob : ∀ N : List (Ev E M), (∀ e ∈ N, t ∉ threadsOf e) →
        aboutProj N t = N.filter fun e => e.2.global := fun N hN =>
      List.filter_congr fun e he => by
        cases hg : e.2.global
        · cases ha : about t e
          · rfl
          · rcases about_iff_mem.mp ha with h' | h'
            · exact absurd h' (hN e he)
            · rw [hg] at h'; cases h'
        · exact about_iff_mem.mpr (.inr hg)
    have hn : ∀ e ∈ L ++ L', t ∉ threadsOf e := fun e he hte =>
      ht (List.mem_flatMap.mpr ⟨e, he, hte⟩)
    rw [glob L (fun e he => hn e (List.mem_append_left _ he)),
      glob L' (fun e he => hn e (List.mem_append_right _ he))]
    have sub : ∀ (u : Tid) (N : List (Ev E M)),
        (aboutProj N u).filter (fun e => e.2.global) = N.filter fun e => e.2.global := by
      intro u N
      unfold aboutProj
      rw [List.filter_filter]
      exact List.filter_congr fun e _ => by
        cases hg : e.2.global
        · simp
        · simp [about_iff_mem.mpr (.inr hg)]
    cases hL : L ++ L' with
    | nil =>
      have h1 := List.append_eq_nil_iff.mp hL
      rw [h1.1, h1.2]
    | cons e N =>
      have he : e.1 ∈ (L ++ L').flatMap threadsOf :=
        List.mem_flatMap.mpr ⟨e, by rw [hL]; exact List.mem_cons_self .., List.mem_cons_self ..⟩
      rw [← sub e.1 L, ← sub e.1 L', h e.1 he]

/-- A log that keeps the common-thread order of the empty log is empty: each event is about its
thread. -/
theorem SameCommon.eq_nil {L : List (Ev E M)} (h : SameCommon L []) : L = [] := by
  cases L with
  | nil => rfl
  | cons e L =>
    have := h e.1
    simp [aboutProj, about] at this

/-- **Logs related by `SameCommon` differ by adjacent swaps of independent events**: a log that
keeps another's common-thread order is reached from it by exchanges of adjacent events about no
common thread (each event belongs to the threads it is about). -/
theorem SameCommon.swapEq : ∀ {L L' : List (Ev E M)}, SameCommon L L' → SwapEq L L'
  | L, [], h => by
    rw [h.eq_nil]; exact .refl _
  | L, e :: L', h => by
    obtain ⟨A, B, rfl, hA, hAB⟩ := h.cons_split
    have := SameCommon.swapEq hAB
    exact (SwapEq.to_front A B hA).trans (this.cons e)
termination_by _ L' => L'.length

/-! ## Re-orderings of any items that keep the order each index sees

`SameCommon` keeps the common-thread order: for every thread, the order of the events about it.
The same relation over items of any kind, each about some indices (`ab t a`: threads, or any other
part of a state), is `SameProj ab`: the common-thread re-orderings of whole steps (`SameBlocks`,
`Pool.Commute`) are its instance on a run's moves, with the threads as indices. Its list half is
`SameCommon.cons_split`'s, for items each about at least one index (its `home`). -/

section Proj

variable {α ι : Type}

/-- **`L'` re-orders `L` keeping, for every index, the order of the items about it** (`ab t a`:
item `a` is about index `t`). -/
def SameProj (ab : ι → α → Bool) (L L' : List α) : Prop := ∀ t, L.filter (ab t) = L'.filter (ab t)

/-- **Two items about no common index**: a re-ordering may exchange them. -/
def Apart (ab : ι → α → Bool) (a b : α) : Prop := ∀ t, ab t a = true → ab t b = false

variable {ab : ι → α → Bool}

theorem SameProj.refl (L : List α) : SameProj ab L L := fun _ => rfl

theorem SameProj.symm {L L' : List α} (h : SameProj ab L L') : SameProj ab L' L :=
  fun t => (h t).symm

theorem SameProj.trans {L₁ L₂ L₃ : List α} (h₁ : SameProj ab L₁ L₂) (h₂ : SameProj ab L₂ L₃) :
    SameProj ab L₁ L₃ :=
  fun t => (h₁ t).trans (h₂ t)

/-- Re-ordering a prefix keeps the order of the whole. -/
theorem SameProj.append {L L' : List α} (h : SameProj ab L L') (N : List α) :
    SameProj ab (L ++ N) (L' ++ N) :=
  fun t => by rw [List.filter_append, List.filter_append, h t]

/-- Prepending the same item keeps the order. -/
theorem SameProj.cons (a : α) {L L' : List α} (h : SameProj ab L L') :
    SameProj ab (a :: L) (a :: L') :=
  fun t => by rw [List.filter_cons, List.filter_cons, h t]

/-- **Two adjacent items about no common index can be exchanged.** -/
theorem SameProj.swap_apart (A : List α) {a b : α} (B : List α) (h : Apart ab a b) :
    SameProj ab (A ++ a :: b :: B) (A ++ b :: a :: B) := by
  intro t
  simp only [List.filter_append, List.filter_cons]
  by_cases ha : ab t a = true
  · simp [ha, h t ha]
  · simp [ha]

/-- A re-ordering of no items is empty, when each item is about its `home` index. -/
theorem SameProj.eq_nil (home : α → ι) (hh : ∀ a, ab (home a) a = true) {L : List α}
    (h : SameProj ab L []) : L = [] := by
  cases L with
  | nil => rfl
  | cons a L =>
    have := h (home a)
    simp [hh a] at this

/-- **A re-ordering that keeps each index's order is a permutation**, when each item is about its
`home` index: an item occurs in the whole as often as among the items about its home. -/
theorem SameProj.perm [DecidableEq α] (home : α → ι) (hh : ∀ a, ab (home a) a = true)
    {L L' : List α} (h : SameProj ab L L') : L.Perm L' :=
  List.perm_iff_count.mpr fun a => by
    rw [← List.count_filter (l := L) (hh a), ← List.count_filter (l := L') (hh a), h (home a)]

open Classical in
/-- **The first item of a re-ordering comes first among the items it shares an index with**: if
`L'` starts with `a` and keeps `L`'s order on every index, then `L` is `A ++ a :: B` with every
item of `A` apart from `a`, and the rest keeps the order. Each item is about its `home` index. -/
theorem SameProj.cons_split (home : α → ι) (hh : ∀ a, ab (home a) a = true) {L L' : List α}
    {a : α} (h : SameProj ab L (a :: L')) :
    ∃ A B, L = A ++ a :: B ∧ (∀ d ∈ A, Apart ab a d) ∧ SameProj ab (A ++ B) L' := by
  let p : α → Bool := fun d => decide (Apart ab a d)
  have hA : ∀ d ∈ L.takeWhile p, Apart ab a d := fun d hd =>
    of_decide_eq_true (takeWhile_all p L d hd)
  have hnone : ∀ t, ab t a = true → (L.takeWhile p).filter (ab t) = [] := fun t ht =>
    List.filter_eq_nil_iff.mpr fun d hd hdt => by
      have := hA d hd t ht
      rw [this] at hdt
      cases hdt
  have hsplit := List.takeWhile_append_dropWhile (p := p) (l := L)
  cases hrest : L.dropWhile p with
  | nil =>
    exfalso
    have h1 := h (home a)
    rw [← hsplit, hrest, List.append_nil, hnone _ (hh a)] at h1
    simp [hh a] at h1
  | cons d B =>
    have hd : ¬ Apart ab a d := of_decide_eq_false (dropWhile_head p L hrest)
    obtain ⟨t, ht, hdt⟩ : ∃ t, ab t a = true ∧ ab t d = true :=
      Classical.byContradiction fun hn => hd fun t ht => by
        cases hdt : ab t d
        · rfl
        · exact absurd ⟨t, ht, hdt⟩ hn
    have h1 := h t
    have h0 := hnone t ht
    rw [← hsplit, hrest] at h1
    simp only [List.filter_append, List.filter_cons, hdt, ht, ↓reduceIte] at h1
    rw [h0, List.nil_append, List.cons.injEq] at h1
    obtain ⟨rfl, -⟩ := h1
    refine ⟨_, B, by rw [hrest] at hsplit; exact hsplit.symm, hA, fun u => ?_⟩
    have hu := h u
    rw [← hsplit, hrest] at hu
    by_cases hue : ab u d = true
    · have hu0 := hnone u hue
      simp only [List.filter_append, List.filter_cons, hue, ↓reduceIte] at hu hu0 ⊢
      rw [hu0, List.nil_append] at hu ⊢
      simpa using hu
    · simp only [List.filter_append, List.filter_cons, hue, Bool.false_eq_true,
        ↓reduceIte] at hu ⊢
      exact hu

end Proj

/-! ## Swaps of independent items

Footprints are one source of independence: two items about no common index may be exchanged
(`Apart`). A relation `I` of independence of any origin, such as two operations of a shared object
whose effects commute, gives the re-orderings by adjacent swaps of independent items
(`SwapEqBy I`); a run of a system in which independent moves commute is closed under them
(`SwapSys.reorder`, `Pool.Swap`). The re-orderings that keep each index's order are among
them, with `Apart` as the independence (`SameProj.swapEqBy`). So is the re-ordering of an
interleaving of two lists, each item of the second independent of each of the first, into the
first list followed by the second (`Merge.swapEqBy`). -/

section Swap

variable {α : Type}

/-- **Adjacent swaps of independent items**: `L'` is `L` with, repeatedly, two adjacent items
exchanged when the first is independent of the second (`I d e`). The traces of Mazurkiewicz, for an
independence relation of any origin (docs: credits, "The pool"). -/
inductive SwapEqBy (I : α → α → Prop) : List α → List α → Prop where
  /-- no swap -/
  | refl (L : List α) : SwapEqBy I L L
  /-- one swap of adjacent independent items, then more -/
  | swap (A : List α) {d e : α} (B : List α) {L' : List α} :
      I d e → SwapEqBy I (A ++ e :: d :: B) L' → SwapEqBy I (A ++ d :: e :: B) L'

variable {I : α → α → Prop}

theorem SwapEqBy.trans {L₁ L₂ L₃ : List α} (h₁ : SwapEqBy I L₁ L₂) (h₂ : SwapEqBy I L₂ L₃) :
    SwapEqBy I L₁ L₃ := by
  induction h₁ with
  | refl => exact h₂
  | swap A B hd _ ih => exact .swap A B hd (ih h₂)

/-- Swaps after a common prefix. -/
theorem SwapEqBy.append_left (C : List α) {L L' : List α} (h : SwapEqBy I L L') :
    SwapEqBy I (C ++ L) (C ++ L') := by
  induction h with
  | refl => exact .refl _
  | swap A B hd _ ih =>
    have h := SwapEqBy.swap (I := I) (C ++ A) B hd (by simpa only [List.append_assoc] using ih)
    simpa only [List.append_assoc] using h

/-- Swaps before a common suffix. -/
theorem SwapEqBy.append_right {L L' : List α} (h : SwapEqBy I L L') (C : List α) :
    SwapEqBy I (L ++ C) (L' ++ C) := by
  induction h with
  | refl => exact .refl _
  | swap A B hd _ ih =>
    have h := SwapEqBy.swap (I := I) A (B ++ C) hd (by simpa only [List.append_assoc,
      List.cons_append] using ih)
    simpa only [List.append_assoc, List.cons_append] using h

theorem SwapEqBy.cons (a : α) {L L' : List α} (h : SwapEqBy I L L') :
    SwapEqBy I (a :: L) (a :: L') :=
  h.append_left [a]

/-- **Moving an item to the back of the items after it** that it is independent of. -/
theorem SwapEqBy.to_back {a : α} : ∀ (A B : List α), (∀ d ∈ A, I a d) →
    SwapEqBy I (a :: (A ++ B)) (A ++ a :: B)
  | [], B, _ => .refl _
  | d :: A, B, hA => by
    have ih := SwapEqBy.to_back A B fun x hx => hA x (List.mem_cons_of_mem _ hx)
    have h : SwapEqBy I ([] ++ a :: d :: (A ++ B)) (d :: a :: (A ++ B)) :=
      .swap [] (A ++ B) (hA d (List.mem_cons_self ..)) (.refl _)
    exact h.trans (ih.cons d)

/-- **Moving an item to the front of the items before it** that are independent of it. -/
theorem SwapEqBy.to_front {a : α} : ∀ (A B : List α), (∀ d ∈ A, I d a) →
    SwapEqBy I (A ++ a :: B) (a :: (A ++ B))
  | [], B, _ => .refl _
  | d :: A, B, hA => by
    have ih := SwapEqBy.to_front A B fun x hx => hA x (List.mem_cons_of_mem _ hx)
    have h1 : SwapEqBy I (d :: (A ++ a :: B)) (d :: a :: (A ++ B)) := ih.cons d
    have h2 : SwapEqBy I ([] ++ d :: a :: (A ++ B)) (a :: d :: (A ++ B)) :=
      .swap [] (A ++ B) (hA d (List.mem_cons_self ..)) (.refl _)
    exact h1.trans h2

variable {ι : Type} {ab : ι → α → Bool}

/-- Two items about no common index, either way round. -/
theorem Apart.symm {a b : α} (h : Apart ab a b) : Apart ab b a := fun t hb => by
  cases ha : ab t a
  · rfl
  · rw [h t ha] at hb; cases hb

/-- **A re-ordering that keeps each index's order is made of swaps of items about no common
index**, for items each about their `home` index. -/
theorem SameProj.swapEqBy (home : α → ι) (hh : ∀ a, ab (home a) a = true) :
    ∀ {L L' : List α}, SameProj ab L L' → SwapEqBy (Apart ab) L L'
  | _, [], h => by rw [SameProj.eq_nil home hh h]; exact .refl _
  | _, a :: L', h => by
    obtain ⟨A, B, rfl, hA, hAB⟩ := SameProj.cons_split home hh h
    exact (SwapEqBy.to_front A B fun d hd => (hA d hd).symm).trans
      ((SameProj.swapEqBy home hh hAB).cons a)
termination_by _ L' => L'.length

/-- **`W` is an interleaving of `P` and `Q`**: their items, each list's in its order. -/
inductive Merge : List α → List α → List α → Prop where
  /-- nothing to interleave -/
  | nil : Merge [] [] []
  /-- the next item is the first list's -/
  | left {a : α} {P Q W : List α} : Merge P Q W → Merge (a :: P) Q (a :: W)
  /-- the next item is the second list's -/
  | right {b : α} {P Q W : List α} : Merge P Q W → Merge P (b :: Q) (b :: W)

/-- **An interleaving of two lists is made of swaps into the first followed by the second**, when
each item of the second is independent of each item of the first. -/
theorem Merge.swapEqBy {P Q W : List α} (h : Merge P Q W) (hI : ∀ a ∈ P, ∀ b ∈ Q, I b a) :
    SwapEqBy I W (P ++ Q) := by
  induction h with
  | nil => exact .refl _
  | left _ ih =>
    exact (ih fun a ha b hb => hI a (List.mem_cons_of_mem _ ha) b hb).cons _
  | @right b P Q W _ ih =>
    have ih' := ih fun a ha c hc => hI a ha c (List.mem_cons_of_mem _ hc)
    exact (ih'.cons b).trans (SwapEqBy.to_back P Q fun a ha => hI a ha b (List.mem_cons_self ..))

end Swap

end FVM.Concurrency
