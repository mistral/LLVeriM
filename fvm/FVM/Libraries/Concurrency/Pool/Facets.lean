import FVM.Libraries.Concurrency.Pool.Commute

/-!
# Facets: a detach commutes with its target's own moves

A common-thread re-ordering (`SameCommon`, `Pool.Reinterleave`) keeps the common-thread order, the
log order of every two events about a common thread, and a detach of thread `t` by another thread
names `t`, so it keeps its order with `t`'s own events. The pool allows more: a detach of `t` reads
`t`'s existence and its `joined` and `detached` flags, and writes `detached` only (`Cfg.resume`,
`Cfg.detachT`), while `t`'s own moves read and write every field of `t`'s entry but those two
flags, which they copy unchanged. So a detach of `t` and a move of `t` commute
(docs: pool, "Common-thread re-orderings").

* **Facets** (`Facet`): a thread's or barrier's own part (`own t`: its entry but the two flags, the
  barrier object of that id, the faults it took), and the right to join or detach it (`claim t`:
  its existence and its two flags). An event is about the facets it reads or changes (`aboutF`):
  `own t` for the events about `t` (`about`) but a detach of `t` by another thread; `claim t` for
  `t`'s spawn, its joins, its detaches and the failed joins and detaches that name it, but `t`'s
  failed join of itself (`PoolEv.claims`), and for a global event (the fault of a stuck pool, and
  a failed join while another join of its thread is pending).
* **Re-orderings that keep each facet's order** (`SameFacets`, `SameProj aboutF`): coarser than the
  common-thread order (`SameCommon.sameFacets`), and the same on logs whose detaches are their own
  thread's (`SelfDetaches`, `sameFacets_iff_sameCommon`). Their list half is `SameProj`'s
  (`SameFacets.cons_split`); `SameFacets.of_threads` decides them on concrete logs. The whole-move
  form keeps each facet's order of the moves touching it (`SameFacetBlocks`, `blockAboutF`), coarser
  than `SameBlocks` (`SameBlocks.sameFacetBlocks`).
* **Systems of moves local in any indices** (`MoveSysBy`): `MoveSys` (`Pool.Commute`) with the
  threads replaced by indices of any type, an event about some of them (`about`), a move about its
  thread's home index (`home`). Its runs with one event per move are closed under the re-orderings
  that keep each index's order (`MoveSysBy.reorder`), and its runs re-ordered by whole moves are
  runs (`MoveSysBy.reorderB`, through `BlockSys`). The pool with facets as indices is one
  (`Pool.Facets.Blind`).
* **Closures with the re-ordering of moves as a parameter** (`BlockClosedBy`,
  `StopBlockClosedBy`): `BlockClosed` and `StopBlockClosed` for any relation on moves; closure
  under a coarser relation gives closure under a finer one (`BlockClosedBy.mono`), so the facet
  forms give the thread forms (`BlockClosedBy.blockClosed`).

**Credits.** As `Pool.Commute`: independent moves that commute follow P. Godefroid, "Partial-Order
Methods for the Verification of Concurrent Systems", LNCS 1032, 1996; here two moves are
independent when they touch no common facet (docs: credits, "The pool").
-/

namespace FVM.Concurrency

variable {E M : Type}

/-! ## Facets -/

/-- **A facet of a thread**: its own entry, or the claim to join or detach it, the parts a move may
read or change apart from each other (docs: pool, "Common-thread re-orderings"). `own t` is thread
`t`'s entry but its `joined` and `detached` flags, the barrier or rendezvous object of id `t`, and
the faults `t` took; `claim t` is the claim to join or detach `t`: its existence and its two
flags. -/
inductive Facet where
  /-- a thread's or object's own part: everything but the right to join or detach it -/
  | own (t : Tid)
  /-- the right to join or detach thread `t`: its existence, `joined` and `detached` -/
  | claim (t : Tid)
  deriving DecidableEq, Repr

/-- The thread or barrier a facet is part of. -/
def Facet.tid : Facet → Tid
  | .own t | .claim t => t

/-- **Whether a pool event reads or changes the right to join or detach thread `t`**: `t`'s
spawn, a join of `t`, a detach of `t`, a failed join or detach of `t`, but a failed join of `t` by
`t` itself (`badJoin t .self`), which reads nothing of `t`'s claim: it faults before. -/
def PoolEv.claims (t : Tid) : PoolEv E M → Bool
  | .spawn u _ | .join u | .detach u => u == t
  | .badJoin u why => u == t && why != .self
  | _ => false

/-- Whether a pool event is a detach of thread `t`. -/
def PoolEv.detaches (t : Tid) : PoolEv E M → Bool
  | .detach u => u == t
  | _ => false

/-- **Whether an event reads or changes facet `s`**: `own t` for the events about `t` (`about`)
but a detach of `t` by another thread, which reads and changes only `t`'s claim; `claim t` for the
events that claim `t` (`PoolEv.claims`) and the global ones (the fault of a stuck pool, and a
failed join while another join of its thread is pending, which read every thread). -/
def aboutF : Facet → Ev E M → Bool
  | .own t, e => about t e && !(e.2.detaches t && e.1 != t)
  | .claim t, e => e.2.claims t || e.2.global

/-- An event is about its own thread's own facet. -/
@[simp] theorem aboutF_own_tag (e : Ev E M) : aboutF (.own e.1) e = true := by
  obtain ⟨i, q⟩ := e
  simp [aboutF, about]

/-- **An event about a facet is about its thread**: facets split the threads. -/
theorem about_of_aboutF {s : Facet} {e : Ev E M} (h : aboutF s e = true) :
    about s.tid e = true := by
  obtain ⟨i, q⟩ := e
  cases s with
  | own t =>
    simp only [aboutF, Bool.and_eq_true] at h
    exact h.1
  | claim t =>
    simp only [aboutF, Bool.or_eq_true] at h
    rcases h with h | h
    · cases q <;> simp_all [PoolEv.claims, about, PoolEv.names, Facet.tid]
    · exact about_iff_mem.mpr (.inr h)

/-- A global event is about every facet. -/
theorem aboutF_global {s : Facet} {e : Ev E M} (h : e.2.global = true) : aboutF s e = true := by
  cases s with
  | own t =>
    obtain ⟨i, q⟩ := e
    have ha : about t (i, q) = true := about_iff_mem.mpr (.inr h)
    cases q <;> simp_all [aboutF, PoolEv.detaches, PoolEv.global]
  | claim t => simp [aboutF, h]

/-- **An event about no facet of a thread it does not name is global**, or about neither facet. -/
theorem aboutF_of_not_mem {s : Facet} {e : Ev E M} (h : s.tid ∉ threadsOf e) :
    aboutF s e = e.2.global := by
  cases hg : e.2.global
  · cases ha : aboutF s e
    · rfl
    · rcases about_iff_mem.mp (about_of_aboutF ha) with h' | h'
      · exact absurd h' h
      · rw [hg] at h'; cases h'
  · exact aboutF_global hg

/-! ## Re-orderings that keep each facet's order -/

/-- **`L'` re-orders `L` keeping each facet's order**: for every facet, the events about it are in
the same order. Coarser than the common-thread order (`SameCommon.sameFacets`): a detach of `t` by
another thread may change places with `t`'s own events. -/
abbrev SameFacets (L L' : List (Ev E M)) : Prop := SameProj aboutF L L'

/-- **Keeping the common-thread order keeps each facet's order**: the events about a facet are
among those about its thread. -/
theorem SameCommon.sameFacets {L L' : List (Ev E M)} (h : SameCommon L L') : SameFacets L L' := by
  intro s
  have key : ∀ N : List (Ev E M), N.filter (aboutF s) = (aboutProj N s.tid).filter (aboutF s) := by
    intro N
    unfold aboutProj
    rw [List.filter_filter]
    exact List.filter_congr fun e _ => by
      cases ha : aboutF s e
      · simp
      · simp [about_of_aboutF ha]
  rw [key L, key L', h s.tid]

/-- **Every detach is its own thread's**: no event of the log detaches another thread. -/
def SelfDetaches (L : List (Ev E M)) : Prop := ∀ e ∈ L, ∀ t, e.2.detaches t = true → e.1 = t

/-- On an event that detaches no other thread, a thread's own facet is the thread. -/
theorem aboutF_own_eq {e : Ev E M} (h : ∀ t, e.2.detaches t = true → e.1 = t) (t : Tid) :
    aboutF (.own t) e = about t e := by
  cases hd : e.2.detaches t
  · simp [aboutF, hd]
  · simp [aboutF, hd, h t hd]

/-- An event of a log that keeps another's facet order is one of its events. -/
theorem SameFacets.mem {L L' : List (Ev E M)} (h : SameFacets L L') {e : Ev E M} (he : e ∈ L') :
    e ∈ L := by
  have h1 : e ∈ L'.filter (aboutF (.own e.1)) := List.mem_filter.mpr ⟨he, aboutF_own_tag e⟩
  rw [← h (.own e.1)] at h1
  exact (List.mem_filter.mp h1).1

/-- **Keeping each facet's order keeps each thread's events.** -/
theorem SameFacets.sameThreads {L L' : List (Ev E M)} (h : SameFacets L L') :
    SameThreads Prod.fst L L' := by
  intro t
  have key : ∀ N : List (Ev E M), projThr Prod.fst N t = (N.filter (aboutF (.own t))).filter
      (·.1 == t) := by
    intro N
    unfold projThr
    rw [List.filter_filter]
    exact List.filter_congr fun e _ => by
      by_cases he : e.1 = t
      · subst he; simp
      · have h' : (e.1 == t) = false := beq_false_of_ne he
        simp [h', he]
  rw [key L, key L', h (.own t)]

/-- **On logs whose detaches are their own thread's, keeping each facet's order is keeping the
common-thread order**: a thread's own facet is then the thread (`aboutF_own_eq`). -/
theorem sameFacets_iff_sameCommon {L L' : List (Ev E M)} (hL : SelfDetaches L) :
    SameFacets L L' ↔ SameCommon L L' := by
  refine ⟨fun h t => ?_, SameCommon.sameFacets⟩
  have hL' : SelfDetaches L' := fun e he => hL e (h.mem he)
  have own : ∀ N : List (Ev E M), SelfDetaches N → N.filter (aboutF (.own t)) = aboutProj N t :=
    fun N hN => List.filter_congr fun e he => aboutF_own_eq (hN e he) t
  rw [← own L hL, ← own L' hL', h (.own t)]

/-- **The first event of a facet re-ordering comes first among the events it shares a facet
with**: the list half of the closure (`SameProj.cons_split`), each event about its own thread's
own facet. -/
theorem SameFacets.cons_split {L L' : List (Ev E M)} {e : Ev E M} (h : SameFacets L (e :: L')) :
    ∃ A B, L = A ++ e :: B ∧ (∀ d ∈ A, Apart aboutF e d) ∧ SameFacets (A ++ B) L' :=
  SameProj.cons_split (fun e => Facet.own e.1) aboutF_own_tag h

/-- **Keeping each facet's order, checked on the facets of the threads the logs mention**: a facet
of a thread no event of either log names or emits has the global events only. A decision procedure
for concrete logs. -/
theorem SameFacets.of_threads {L L' : List (Ev E M)}
    (h : ∀ t ∈ (L ++ L').flatMap threadsOf, L.filter (aboutF (.own t)) =
      L'.filter (aboutF (.own t)) ∧ L.filter (aboutF (.claim t)) = L'.filter (aboutF (.claim t))) :
    SameFacets L L' := by
  intro s
  by_cases ht : s.tid ∈ (L ++ L').flatMap threadsOf
  · cases s with
    | own t => exact (h t ht).1
    | claim t => exact (h t ht).2
  · have hn : ∀ e ∈ L ++ L', s.tid ∉ threadsOf e := fun e he hte =>
      ht (List.mem_flatMap.mpr ⟨e, he, hte⟩)
    have glob : ∀ N : List (Ev E M), (∀ e ∈ N, s.tid ∉ threadsOf e) →
        N.filter (aboutF s) = N.filter fun e => e.2.global := fun N hN =>
      List.filter_congr fun e he => aboutF_of_not_mem (hN e he)
    rw [glob L (fun e he => hn e (List.mem_append_left _ he)),
      glob L' (fun e he => hn e (List.mem_append_right _ he))]
    have sub : ∀ (u : Tid) (N : List (Ev E M)),
        (N.filter (aboutF (.own u))).filter (fun e => e.2.global) =
          N.filter fun e => e.2.global := by
      intro u N
      rw [List.filter_filter]
      exact List.filter_congr fun e _ => by
        cases hg : e.2.global
        · simp
        · simp [aboutF_global (s := .own u) hg]
    cases hL : L ++ L' with
    | nil =>
      have h1 := List.append_eq_nil_iff.mp hL
      rw [h1.1, h1.2]
    | cons e N =>
      have he : e.1 ∈ (L ++ L').flatMap threadsOf :=
        List.mem_flatMap.mpr ⟨e, by rw [hL]; exact List.mem_cons_self .., List.mem_cons_self ..⟩
      rw [← sub e.1 L, ← sub e.1 L', (h e.1 he).1]

/-! ## Systems of moves local in any indices -/

/-- **The indices a move touches**: its thread's home index, and every index an event of the move
is about. -/
def TouchesBy {K : Type} (about : K → Ev E M → Bool) (home : Tid → K) (i : Tid)
    (l : List (Ev E M)) (x : K) : Prop :=
  x = home i ∨ ∃ e ∈ l, about x e = true

/-- **A system of moves that act locally, in any indices** (`MoveSys` with indices `K` for the
threads): an event is about some indices (`about`), a thread's events among them about its home
index (`home`, `about_home`). States `S`; a move of thread `i` emitting `l` (`step`); when two
states agree on an index (`agree`); the states the argument keeps to (`inv`). The moves are local:
a move's events are its thread's (`tags`), it leaves the indices it does not touch as they were
(`frame`), and from a state that agrees with its start on the indices it touches, the same move is
possible and ends in a state that agrees with its end there (`loc`). -/
structure MoveSysBy (S E M K : Type) where
  /-- the indices an event is about -/
  about : K → Ev E M → Bool
  /-- a thread's home index -/
  home : Tid → K
  /-- an event is about its thread's home index -/
  about_home : ∀ e : Ev E M, about (home e.1) e = true
  /-- a move of thread `i` from a state to another, emitting `l` -/
  step : S → Tid → List (Ev E M) → S → Prop
  /-- two states agree on index `x` -/
  agree : S → S → K → Prop
  /-- the states the argument keeps to -/
  inv : S → Prop
  /-- agreement is reflexive -/
  agree_refl : ∀ s x, agree s s x
  /-- agreement is symmetric -/
  agree_symm : ∀ {s s' : S} {x : K}, agree s s' x → agree s' s x
  /-- agreement is transitive -/
  agree_trans : ∀ {s₁ s₂ s₃ : S} {x : K}, agree s₁ s₂ x → agree s₂ s₃ x → agree s₁ s₃ x
  /-- a move keeps the invariant -/
  inv_step : ∀ {s s' : S} {i : Tid} {l : List (Ev E M)}, inv s → step s i l s' → inv s'
  /-- a state that agrees with one that keeps the invariant on every index keeps it -/
  inv_agree : ∀ {s s' : S}, inv s → (∀ x, agree s s' x) → inv s'
  /-- a move's events are its thread's -/
  tags : ∀ {s s' : S} {i : Tid} {l : List (Ev E M)}, step s i l s' → ∀ e ∈ l, e.1 = i
  /-- a move leaves the indices it does not touch as they were -/
  frame : ∀ {s s' : S} {i : Tid} {l : List (Ev E M)}, step s i l s' →
    ∀ x, ¬ TouchesBy about home i l x → agree s' s x
  /-- a move depends only on the indices it touches -/
  loc : ∀ {s s₁ s' : S} {i : Tid} {l : List (Ev E M)}, inv s → step s i l s₁ →
    (∀ x, TouchesBy about home i l x → agree s s' x) →
    ∃ s₁', step s' i l s₁' ∧ ∀ x, TouchesBy about home i l x → agree s₁ s₁' x

namespace MoveSysBy

variable {S K : Type}

/-- **A run**: a sequence of moves, each given by its thread and its events. -/
inductive Runs (Y : MoveSysBy S E M K) : S → List (Tid × List (Ev E M)) → S → Prop where
  /-- no move -/
  | nil (s : S) : Runs Y s [] s
  /-- a move, then a run -/
  | cons {s s₁ s₂ : S} {i : Tid} {l : List (Ev E M)} {ms : List (Tid × List (Ev E M))} :
      Y.step s i l s₁ → Runs Y s₁ ms s₂ → Runs Y s ((i, l) :: ms) s₂

variable (Y : MoveSysBy S E M K)

/-- Two states agree on every index. -/
def Eqv (s s' : S) : Prop := ∀ x, Y.agree s s' x

variable {Y}

theorem Eqv.refl (s : S) : Y.Eqv s s := fun x => Y.agree_refl s x

theorem Eqv.symm {s s' : S} (h : Y.Eqv s s') : Y.Eqv s' s := fun x => Y.agree_symm (h x)

theorem Eqv.trans {s₁ s₂ s₃ : S} (h₁ : Y.Eqv s₁ s₂) (h₂ : Y.Eqv s₂ s₃) : Y.Eqv s₁ s₃ :=
  fun x => Y.agree_trans (h₁ x) (h₂ x)

theorem Runs.append {s t u : S} {ms ms' : List (Tid × List (Ev E M))} (h : Y.Runs s ms t)
    (h' : Y.Runs t ms' u) : Y.Runs s (ms ++ ms') u := by
  induction h with
  | nil => exact h'
  | cons hs _ ih => exact .cons hs (ih h')

theorem Runs.inv {s t : S} {ms : List (Tid × List (Ev E M))} (hi : Y.inv s) (h : Y.Runs s ms t) :
    Y.inv t := by
  induction h with
  | nil => exact hi
  | cons hs _ ih => exact ih (Y.inv_step hi hs)

/-- A move touches its thread's home index. -/
theorem touches_home (i : Tid) (l : List (Ev E M)) : TouchesBy Y.about Y.home i l (Y.home i) :=
  .inl rfl

/-- A move of `i` that emits one event of `i` touches the indices that event is about. -/
theorem touches_single {i : Tid} {e : Ev E M} (he : e.1 = i) {x : K} :
    TouchesBy Y.about Y.home i [e] x ↔ Y.about x e = true := by
  constructor
  · rintro (rfl | ⟨d, hd, hx⟩)
    · rw [← he]; exact Y.about_home e
    · rw [List.mem_singleton] at hd; subst hd; exact hx
  · exact fun hx => .inr ⟨e, List.mem_singleton_self _, hx⟩

/-- **A move is possible from a state that agrees with its start on every index**, and ends in a
state that agrees with its end. -/
theorem step_sim {s s₁ s' : S} {i : Tid} {l : List (Ev E M)} (hi : Y.inv s) (hs : Y.step s i l s₁)
    (he : Y.Eqv s s') : ∃ s₁', Y.step s' i l s₁' ∧ Y.Eqv s₁ s₁' := by
  obtain ⟨s₁', h, ha⟩ := Y.loc hi hs (fun x _ => he x)
  refine ⟨s₁', h, fun x => ?_⟩
  by_cases hx : TouchesBy Y.about Y.home i l x
  · exact ha x hx
  · exact Y.agree_trans (Y.frame hs x hx) (Y.agree_trans (he x) (Y.agree_symm (Y.frame h x hx)))

/-- **A run is possible from a state that agrees with its start on every index.** -/
theorem Runs.sim {s t s' : S} {ms : List (Tid × List (Ev E M))} (hi : Y.inv s) (h : Y.Runs s ms t)
    (he : Y.Eqv s s') : ∃ t', Y.Runs s' ms t' ∧ Y.Eqv t t' := by
  induction h generalizing s' with
  | nil => exact ⟨s', .nil _, he⟩
  | cons hs _ ih =>
    obtain ⟨s₁', h₁, he₁⟩ := step_sim hi hs he
    obtain ⟨t', h₂, he₂⟩ := ih (Y.inv_step hi hs) he₁
    exact ⟨t', .cons h₁ h₂, he₂⟩

/-- **Two moves that touch no common index commute**, up to states that agree on every index. -/
theorem commute {s s₁ s₂ : S} {i j : Tid} {l l' : List (Ev E M)} (hi : Y.inv s)
    (h₁ : Y.step s i l s₁) (h₂ : Y.step s₁ j l' s₂)
    (hd : ∀ x, TouchesBy Y.about Y.home i l x → ¬ TouchesBy Y.about Y.home j l' x) :
    ∃ s₁' s₂', Y.step s j l' s₁' ∧ Y.step s₁' i l s₂' ∧ Y.Eqv s₂ s₂' := by
  have hd' : ∀ x, TouchesBy Y.about Y.home j l' x → ¬ TouchesBy Y.about Y.home i l x :=
    fun x hj hi' => hd x hi' hj
  obtain ⟨s₁', h₂', a₂⟩ := Y.loc (Y.inv_step hi h₁) h₂ (fun x hx => Y.frame h₁ x (hd' x hx))
  obtain ⟨s₂', h₁', a₁⟩ := Y.loc hi h₁ (fun x hx => Y.agree_symm (Y.frame h₂' x (hd x hx)))
  refine ⟨s₁', s₂', h₂', h₁', fun x => ?_⟩
  by_cases hxi : TouchesBy Y.about Y.home i l x
  · exact Y.agree_trans (Y.frame h₂ x (hd x hxi)) (a₁ x hxi)
  · by_cases hxj : TouchesBy Y.about Y.home j l' x
    · exact Y.agree_trans (a₂ x hxj) (Y.agree_symm (Y.frame h₁' x hxi))
    · exact Y.agree_trans (Y.frame h₂ x hxj) (Y.agree_trans (Y.frame h₁ x hxi)
        (Y.agree_trans (Y.agree_symm (Y.frame h₂' x hxj)) (Y.agree_symm (Y.frame h₁' x hxi))))

/-- **A move commutes with a run of moves that touch none of its indices**: it can be made after
them, from a state that agrees with the original end on every index. -/
theorem commute_runs {i : Tid} {l : List (Ev E M)} :
    ∀ (ms : List (Tid × List (Ev E M))) {s s₁ t : S}, Y.inv s → Y.step s i l s₁ →
      Y.Runs s₁ ms t →
      (∀ mv ∈ ms, ∀ x, TouchesBy Y.about Y.home i l x → ¬ TouchesBy Y.about Y.home mv.1 mv.2 x) →
      ∃ t₀ t₁, Y.Runs s ms t₀ ∧ Y.step t₀ i l t₁ ∧ Y.Eqv t t₁
  | [], s, s₁, t, _, h, hr, _ => by
    cases hr; exact ⟨s, s₁, .nil _, h, Eqv.refl _⟩
  | (j, l') :: ms, s, s₁, t, hi, h, hr, hd => by
    cases hr with
    | cons hj hr =>
      obtain ⟨s₁', s₂', hj', hi', e⟩ := commute hi h hj (hd _ (List.mem_cons_self ..))
      obtain ⟨t', hr', et⟩ := hr.sim (Y.inv_step (Y.inv_step hi h) hj) e
      obtain ⟨t₀, t₁, h₀, h₁, e₁⟩ := commute_runs ms (Y.inv_step hi hj') hi' hr'
        (fun mv hmv => hd mv (List.mem_cons_of_mem _ hmv))
      exact ⟨t₀, t₁, .cons hj' h₀, h₁, et.trans e₁⟩

/-- **Bringing an event to the front**: in a run whose moves emit at most one event each, an event
`e` preceded only by events about no index `e` is about is emitted by a first part made of `e`'s
move and of silent moves touching only `e`'s indices (`ms₁`), followed by the other moves in their
order (`ms₂`). -/
theorem front {e : Ev E M} :
    ∀ (ms : List (Tid × List (Ev E M))) {s t : S} {A B : List (Ev E M)},
      Y.inv s → Y.Runs s ms t → (∀ mv ∈ ms, mv.2.length ≤ 1) → logOf ms = A ++ e :: B →
      (∀ d ∈ A, Apart Y.about e d) →
      ∃ ms₁ ms₂ s₁ t', Y.Runs s ms₁ s₁ ∧ Y.Runs s₁ ms₂ t' ∧ logOf ms₁ = [e] ∧
        logOf ms₂ = A ++ B ∧ (∀ mv ∈ ms₁ ++ ms₂, mv.2.length ≤ 1) ∧
        (∀ mv ∈ ms₁, ∀ x, TouchesBy Y.about Y.home mv.1 mv.2 x → Y.about x e = true) ∧
        Y.Eqv t t'
  | [], _, _, A, B, _, _, _, hl, _ => by cases A <;> simp at hl
  | (i, l) :: ms, s, t, A, B, hi, hr, hn, hl, hA => by
    cases hr with
    | @cons _ s' _ _ _ _ hs hr =>
    have hn' : ∀ mv ∈ ms, mv.2.length ≤ 1 := fun mv h => hn mv (List.mem_cons_of_mem _ h)
    have hi' := Y.inv_step hi hs
    -- a move after which the first part is unchanged: commute it past the first part
    have after : ∀ {A' : List (Ev E M)}, logOf ms = A' ++ e :: B → (∀ d ∈ A', Apart Y.about e d) →
        (∀ x, TouchesBy Y.about Y.home i l x → ¬ Y.about x e = true) → l ++ A' = A →
        ∃ ms₁ ms₂ s₁ t', Y.Runs s ms₁ s₁ ∧ Y.Runs s₁ ms₂ t' ∧ logOf ms₁ = [e] ∧
          logOf ms₂ = A ++ B ∧ (∀ mv ∈ ms₁ ++ ms₂, mv.2.length ≤ 1) ∧
          (∀ mv ∈ ms₁, ∀ x, TouchesBy Y.about Y.home mv.1 mv.2 x → Y.about x e = true) ∧
          Y.Eqv t t' := by
      intro A' hl' hA' hx hAA
      obtain ⟨ms₁, ms₂, s₁, t', h₁, h₂, hl₁, hl₂, hn₁, ht₁, et⟩ := front ms hi' hr hn' hl' hA'
      obtain ⟨t₀, t₁, h₀, hs₁, e₁⟩ := commute_runs ms₁ hi hs h₁
        (fun mv hmv x hxi hxm => hx x hxi (ht₁ mv hmv x hxm))
      obtain ⟨t'', h₂', et'⟩ := h₂.sim (h₁.inv hi') e₁
      refine ⟨ms₁, (i, l) :: ms₂, t₀, t'', h₀, .cons hs₁ h₂', hl₁, ?_, ?_, ht₁, et.trans et'⟩
      · rw [logOf_cons, hl₂, ← hAA, List.append_assoc]
      · intro mv hmv
        rcases List.mem_append.mp hmv with hmv | hmv
        · exact hn₁ mv (List.mem_append_left _ hmv)
        · rcases List.mem_cons.mp hmv with rfl | hmv
          · exact hn _ (List.mem_cons_self ..)
          · exact hn₁ mv (List.mem_append_right _ hmv)
    match l, hn _ (List.mem_cons_self ..) with
    | [], _ =>
      rw [logOf_cons, List.nil_append] at hl
      by_cases hie : Y.about (Y.home i) e = true
      · obtain ⟨ms₁, ms₂, s₁, t', h₁, h₂, hl₁, hl₂, hn₁, ht₁, et⟩ := front ms hi' hr hn' hl hA
        refine ⟨(i, []) :: ms₁, ms₂, s₁, t', .cons hs h₁, h₂, by simpa using hl₁, hl₂, ?_, ?_, et⟩
        · intro mv hmv
          rcases List.mem_cons.mp hmv with rfl | hmv
          · simp
          · exact hn₁ mv hmv
        · intro mv hmv x hx
          rcases List.mem_cons.mp hmv with rfl | hmv
          · rcases hx with rfl | ⟨_, h, _⟩
            · exact hie
            · cases h
          · exact ht₁ mv hmv x hx
      · exact after hl hA (fun x hx hxe => by
          rcases hx with rfl | ⟨_, h, _⟩
          · exact hie hxe
          · cases h) (List.nil_append _)
    | [d], _ =>
      have hdi : d.1 = i := Y.tags hs d (List.mem_singleton_self _)
      cases A with
      | nil =>
        simp only [logOf_cons, List.cons_append, List.nil_append, List.cons.injEq] at hl
        obtain ⟨rfl, hl⟩ := hl
        refine ⟨[(i, [d])], ms, s', t, .cons hs (.nil _), hr, by simp, by simpa using hl, ?_, ?_,
          Eqv.refl _⟩
        · intro mv hmv
          rcases List.mem_append.mp hmv with hmv | hmv
          · rw [List.mem_singleton] at hmv; subst hmv; simp
          · exact hn' mv hmv
        · intro mv hmv x hx
          rw [List.mem_singleton] at hmv; subst hmv
          exact (touches_single hdi).mp hx
      | cons a A' =>
        simp only [logOf_cons, List.cons_append, List.nil_append, List.cons.injEq] at hl
        obtain ⟨rfl, hl⟩ := hl
        have hde : Apart Y.about e d := hA d (List.mem_cons_self ..)
        exact after hl (fun x hx => hA x (List.mem_cons_of_mem _ hx))
          (fun x hx hxe => by
            have := hde x hxe
            rw [(touches_single hdi).mp hx] at this
            cases this) rfl
    | _ :: _ :: _, hl' => simp at hl'

/-- **The runs are closed under the re-orderings that keep each index's order**: a run whose
moves emit at most one event each has, for every log that keeps, for every index, the order of
the events about it (`SameProj Y.about`), a run with that log, ending in a state that agrees with
its end on every index. -/
theorem reorder :
    ∀ (L' : List (Ev E M)) {ms : List (Tid × List (Ev E M))} {s t : S}, Y.inv s → Y.Runs s ms t →
      (∀ mv ∈ ms, mv.2.length ≤ 1) → SameProj Y.about (logOf ms) L' →
      ∃ ms' t', Y.Runs s ms' t' ∧ logOf ms' = L' ∧ Y.Eqv t t'
  | [], ms, s, t, _, hr, _, h =>
    ⟨ms, t, hr, SameProj.eq_nil (fun e => Y.home e.1) Y.about_home h, Eqv.refl _⟩
  | e :: L', ms, s, t, hi, hr, hn, h => by
    obtain ⟨A, B, hl, hA, hAB⟩ := SameProj.cons_split (fun e => Y.home e.1) Y.about_home h
    obtain ⟨ms₁, ms₂, s₁, t', h₁, h₂, hl₁, hl₂, hn₁, -, et⟩ := front ms hi hr hn hl hA
    obtain ⟨ms₃, t'', h₃, hl₃, et'⟩ := reorder L' (h₁.inv hi) h₂
      (fun mv hmv => hn₁ mv (List.mem_append_right _ hmv)) (by rw [hl₂]; exact hAB)
    exact ⟨ms₁ ++ ms₃, t'', h₁.append h₃, by simp [hl₁, hl₃], et.trans et'⟩

end MoveSysBy

/-- **Whether a move touches index `x`** (`TouchesBy` as a Boolean): `x` is its thread's home, or
one of its events is about `x`. -/
def blockAboutBy {K : Type} [DecidableEq K] (about : K → Ev E M → Bool) (home : Tid → K) (x : K)
    (mv : Tid × List (Ev E M)) : Bool :=
  decide (x = home mv.1) || mv.2.any (about x)

theorem blockAboutBy_iff {K : Type} [DecidableEq K] {about : K → Ev E M → Bool} {home : Tid → K}
    {x : K} {mv : Tid × List (Ev E M)} :
    blockAboutBy about home x mv = true ↔ TouchesBy about home mv.1 mv.2 x := by
  simp only [blockAboutBy, TouchesBy, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]

/-- **A whole-move re-ordering keeps each index's order of the log**: the events about an index
are those of the moves that touch it, in their order (`SameBlocks.sameCommon` for any indices). -/
theorem SameProj.logOf_blockAboutBy {K : Type} [DecidableEq K] {about : K → Ev E M → Bool}
    {home : Tid → K} {ms ms' : List (Tid × List (Ev E M))}
    (h : SameProj (blockAboutBy about home) ms ms') : SameProj about (logOf ms) (logOf ms') := by
  intro x
  have key : ∀ ns : List (Tid × List (Ev E M)),
      (logOf ns).filter (about x) = logOf ((ns.filter (blockAboutBy about home x)).map fun mv =>
        (mv.1, mv.2.filter (about x))) := by
    intro ns
    induction ns with
    | nil => rfl
    | cons mv ns ih =>
      rw [logOf_cons, List.filter_append, ih, List.filter_cons]
      cases hb : blockAboutBy about home x mv
      · have : mv.2.filter (about x) = [] := List.filter_eq_nil_iff.mpr fun e he hx => by
          have := (blockAboutBy_iff (home := home)).mpr (.inr ⟨e, he, hx⟩)
          rw [hb] at this; cases this
        simp [this]
      · simp
  rw [key, key, h x]

namespace MoveSysBy

variable {S K : Type} [DecidableEq K] {Y : MoveSysBy S E M K}

variable (Y) in
/-- **The moves as a block system**, the indices as indices: a move touches the indices it is
about (`blockAboutBy`). -/
def toBlockSys : BlockSys S (Tid × List (Ev E M)) K where
  step s mv s' := Y.step s mv.1 mv.2 s'
  touch := blockAboutBy Y.about Y.home
  agree := Y.agree
  inv := Y.inv
  agree_refl := Y.agree_refl
  agree_symm := Y.agree_symm
  agree_trans := Y.agree_trans
  inv_step := Y.inv_step
  inv_agree := Y.inv_agree
  frame h x hx := Y.frame h x fun ht => by rw [blockAboutBy_iff.mpr ht] at hx; cases hx
  loc hi h hag := by
    obtain ⟨s₁', h', ha⟩ := Y.loc hi h fun x hx => hag x (blockAboutBy_iff.mpr hx)
    exact ⟨s₁', h', fun x hx => ha x (blockAboutBy_iff.mp hx)⟩

theorem Runs.toBlock {s t : S} {ms : List (Tid × List (Ev E M))} (h : Y.Runs s ms t) :
    Y.toBlockSys.Runs s ms t := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons hs ih

theorem Runs.ofBlock {s t : S} {ms : List (Tid × List (Ev E M))} (h : Y.toBlockSys.Runs s ms t) :
    Y.Runs s ms t := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons hs ih

/-- **The runs are closed under re-orderings of whole moves**: a run has, for every re-ordering of
its moves that keeps each index's order of the moves touching it, a run with those moves, ending in
a state that agrees with its end on every index. No bound on the events a move emits. -/
theorem reorderB (ms' : List (Tid × List (Ev E M))) {ms : List (Tid × List (Ev E M))} {s t : S}
    (hi : Y.inv s) (hr : Y.Runs s ms t) (h : SameProj (blockAboutBy Y.about Y.home) ms ms') :
    ∃ t', Y.Runs s ms' t' ∧ Y.Eqv t t' :=
  let ⟨t', h', e⟩ := BlockSys.reorder (fun mv => Y.home mv.1)
    (fun _ => blockAboutBy_iff.mpr (.inl rfl)) ms' hi hr.toBlock h
  ⟨t', Runs.ofBlock h', e⟩

end MoveSysBy

/-! ## Whole moves and facets -/

/-- **Whether a move touches facet `x`**: it is the moving thread's own facet, or one of its events
is about `x` (`aboutF`). -/
abbrev blockAboutF (x : Facet) (mv : Tid × List (Ev E M)) : Bool :=
  blockAboutBy aboutF Facet.own x mv

/-- **`ms'` re-orders the moves `ms` keeping each facet's order of the moves that touch it**: a
facet re-ordering of whole moves. -/
abbrev SameFacetBlocks (ms ms' : List (Tid × List (Ev E M))) : Prop := SameProj blockAboutF ms ms'

/-- A move touches its thread's own facet. -/
theorem blockAboutF_self (mv : Tid × List (Ev E M)) : blockAboutF (.own mv.1) mv = true :=
  blockAboutBy_iff.mpr (.inl rfl)

/-- A move that touches a facet touches its thread. -/
theorem blockAbout_of_blockAboutF {x : Facet} {mv : Tid × List (Ev E M)}
    (h : blockAboutF x mv = true) : blockAbout x.tid mv = true := by
  rcases blockAboutBy_iff.mp h with rfl | ⟨e, he, hx⟩
  · exact blockAbout_self mv
  · exact blockAbout_iff.mpr (.inr ⟨e, he, about_of_aboutF hx⟩)

/-- **A whole-move common-thread re-ordering keeps each facet's order of the moves**: the moves
touching a facet are among those touching its thread. -/
theorem SameBlocks.sameFacetBlocks {ms ms' : List (Tid × List (Ev E M))} (h : SameBlocks ms ms') :
    SameFacetBlocks ms ms' := by
  intro x
  have key : ∀ ns : List (Tid × List (Ev E M)),
      ns.filter (blockAboutF x) = (ns.filter (blockAbout x.tid)).filter (blockAboutF x) := by
    intro ns
    rw [List.filter_filter]
    exact List.filter_congr fun mv _ => by
      cases hb : blockAboutF x mv
      · simp
      · simp [blockAbout_of_blockAboutF hb]
  rw [key ms, key ms', h x.tid]

/-- **A whole-move facet re-ordering keeps each facet's order of the log.** -/
theorem SameFacetBlocks.sameFacets {ms ms' : List (Tid × List (Ev E M))}
    (h : SameFacetBlocks ms ms') : SameFacets (logOf ms) (logOf ms') :=
  SameProj.logOf_blockAboutBy h

/-! ## Closures with the re-ordering of moves as a parameter -/

section Closed

variable {σ μ ε C R : Type}

/-- **The pool's runs with a `ub` fault are closed under the re-orderings `rel` of their moves**:
`BlockClosed` with the relation on moves as a parameter (`SameBlocks` there). -/
def BlockClosedBy (rel : List (Tid × List (Ev E M)) → List (Tid × List (Ev E M)) → Prop)
    (good : List (Tid × List (Ev E M)) → Prop) (p : Prog σ μ ε E C R M) (po : POrc)
    (k₀ : Cfg σ μ E C R) : Prop :=
  ∀ (L : List (Ev E M)) (i : Tid) (f : Fault ε), f.kind p.kind p.poolKinds = .ub →
    PostUB.FaultRun .arb p po k₀ L i f → ∃ ms, logOf ms = L ∧ good ms ∧
      ∀ ms', rel ms ms' →
        ∃ (i' : Tid) (f' : Fault ε), f'.kind p.kind p.poolKinds = .ub ∧
          PostUB.FaultRun .arb p po k₀ (logOf ms') i' f'

/-- **The pool's runs that end at their first fault, a `ub` one, are closed under the re-orderings
`rel` of their moves** into runs of arbitrary continuation: `StopBlockClosed` with the relation on
moves as a parameter. -/
def StopBlockClosedBy (rel : List (Tid × List (Ev E M)) → List (Tid × List (Ev E M)) → Prop)
    (good : List (Tid × List (Ev E M)) → Prop) (p : Prog σ μ ε E C R M) (po : POrc)
    (k₀ : Cfg σ μ E C R) : Prop :=
  ∀ (L : List (Ev E M)) (i : Tid) (f : Fault ε), f.kind p.kind p.poolKinds = .ub →
    PostUB.FaultRun .stop p po k₀ L i f → ∃ ms, logOf ms = L ∧ good ms ∧
      ∀ ms', rel ms ms' →
        ∃ (i' : Tid) (f' : Fault ε), f'.kind p.kind p.poolKinds = .ub ∧
          PostUB.FaultRun .arb p po k₀ (logOf ms') i' f'

variable {rel rel' : List (Tid × List (Ev E M)) → List (Tid × List (Ev E M)) → Prop}
  {good : List (Tid × List (Ev E M)) → Prop} {p : Prog σ μ ε E C R M} {po : POrc}
  {k₀ : Cfg σ μ E C R}

/-- `BlockClosed` is the closure under whole-move common-thread re-orderings. -/
theorem blockClosedBy_sameBlocks :
    BlockClosedBy SameBlocks good p po k₀ ↔ BlockClosed (ε := ε) good p po k₀ := Iff.rfl

/-- `StopBlockClosed` is the closure under whole-move common-thread re-orderings. -/
theorem stopBlockClosedBy_sameBlocks :
    StopBlockClosedBy SameBlocks good p po k₀ ↔ StopBlockClosed (ε := ε) good p po k₀ := Iff.rfl

/-- **Closure under a coarser re-ordering gives closure under a finer one.** -/
theorem BlockClosedBy.mono (hr : ∀ ms ms', rel ms ms' → rel' ms ms')
    (h : BlockClosedBy (ε := ε) rel' good p po k₀) : BlockClosedBy rel good p po k₀ :=
  fun L i f hk hf =>
    let ⟨ms, hl, hg, hc⟩ := h L i f hk hf
    ⟨ms, hl, hg, fun ms' hs => hc ms' (hr ms ms' hs)⟩

/-- **Closure under a coarser re-ordering gives closure under a finer one.** -/
theorem StopBlockClosedBy.mono (hr : ∀ ms ms', rel ms ms' → rel' ms ms')
    (h : StopBlockClosedBy (ε := ε) rel' good p po k₀) : StopBlockClosedBy rel good p po k₀ :=
  fun L i f hk hf =>
    let ⟨ms, hl, hg, hc⟩ := h L i f hk hf
    ⟨ms, hl, hg, fun ms' hs => hc ms' (hr ms ms' hs)⟩

/-- **Closure under facet re-orderings of whole moves gives `BlockClosed`.** -/
theorem BlockClosedBy.blockClosed (h : BlockClosedBy (ε := ε) SameFacetBlocks good p po k₀) :
    BlockClosed (ε := ε) good p po k₀ :=
  h.mono fun _ _ => SameBlocks.sameFacetBlocks

/-- **Closure under facet re-orderings of whole moves gives `StopBlockClosed`.** -/
theorem StopBlockClosedBy.stopBlockClosed
    (h : StopBlockClosedBy (ε := ε) SameFacetBlocks good p po k₀) :
    StopBlockClosed (ε := ε) good p po k₀ :=
  h.mono fun _ _ => SameBlocks.sameFacetBlocks

/-- **Closure under facet re-orderings of the log gives closure under common-thread
re-orderings.** -/
theorem ReinterleaveClosed.sameCommon (h : ReinterleaveClosed (ε := ε) SameFacets p po k₀) :
    ReinterleaveClosed (ε := ε) SameCommon p po k₀ :=
  fun L L' i f hk hf hs => h L L' i f hk hf hs.sameFacets

/-- **A report under one model is a report under another** when every accepted log of `good`
moves has a re-ordering `rel` the other accepts, for a program closed under such re-orderings
(`PostUB.Reports.of_blocks` for any relation). -/
theorem PostUB.Reports.of_blocksBy {Mdl Mdl' : RunModel (Ev E M)}
    (hM : ∀ ms, good ms → Mdl (.fin (logOf ms)) → ∃ ms', rel ms ms' ∧ Mdl' (.fin (logOf ms')))
    (hP : BlockClosedBy (ε := ε) rel good p po k₀) (h : PostUB.Reports (ε := ε) .arb Mdl p po k₀) :
    PostUB.Reports (ε := ε) .arb Mdl' p po k₀ := by
  obtain ⟨L, i, f, hk, hf, hm⟩ := h
  obtain ⟨ms, rfl, hg, hcl⟩ := hP L i f hk hf
  obtain ⟨ms', hs, hm'⟩ := hM ms hg hm
  obtain ⟨i', f', hk', hf'⟩ := hcl ms' hs
  exact ⟨_, i', f', hk', hf', hm'⟩

/-- **On a model each of whose accepted logs of `good` moves has a re-ordering `rel` every prefix
of which it accepts, truncation and arbitrary continuation report the same UB**, for a program
closed under such re-orderings (`rules_coincide_blocks` for any relation). -/
theorem rules_coincide_blocksBy {Mdl : RunModel (Ev E M)}
    (hM : ∀ ms, good ms → Mdl (.fin (logOf ms)) →
      ∃ ms', rel ms ms' ∧ ∀ n, Mdl (.fin ((logOf ms').take n)))
    (hP : BlockClosedBy (ε := ε) rel good p po k₀) :
    PostUB.Reports (ε := ε) .stop Mdl p po k₀ ↔ PostUB.Reports (ε := ε) .arb Mdl p po k₀ := by
  refine ⟨PostUB.Reports.stop_arb, fun ⟨L, i, f, hk, hf, hm⟩ => ?_⟩
  obtain ⟨ms, rfl, hg, hcl⟩ := hP L i f hk hf
  obtain ⟨ms', hs, hpre⟩ := hM ms hg hm
  obtain ⟨i', f', hk', hf'⟩ := hcl ms' hs
  obtain ⟨L₁, i'', f'', Rest, hf'', heq, h1⟩ := arb_to_stop hf'
  have := hpre L₁.length
  rw [heq, List.take_left] at this
  exact ⟨L₁, i'', f'', Fault.kind_of_first h1 hk', hf'', this⟩

end Closed

end FVM.Concurrency
