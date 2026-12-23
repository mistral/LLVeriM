import FVM.Libraries.Concurrency.Pool.PostUB
import FVM.Libraries.Concurrency.Pool.Reinterleave

/-!
# Re-ordering the runs of a system whose moves act on the threads they are about

The pool half of the closure under common-thread re-orderings (`Pool.Reinterleave`), stated for any
system of moves (`MoveSys`) whose moves are local (docs: pool, "Systems of local moves"): a
move of thread `i` that emits `l` reads and changes only the threads it touches (`Touches`: `i`,
and the threads the events of `l` are about), up to a relation on states that says when two states
agree on a thread (`agree`). The pool under arbitrary continuation, over a program blind to the
shared memory whose memory-event hook can emit any events, is one (`arbSys`, `Pool.Blind`); so is
any system whose moves have such footprints.

* **Two moves that touch no common thread commute** (`MoveSys.commute`), up to states that agree on
  every thread (`MoveSys.Eqv`), and a move commutes with a run of moves that touch none of its
  threads (`MoveSys.commute_runs`).
* **An event can be brought to the front** (`MoveSys.front`): in a run whose moves emit at most one
  event each, an event `e` preceded only by events about no thread `e` is about is emitted first by
  a run made of `e`'s move and the silent moves of `e`'s threads before it, followed by the other
  moves in their order.
* **The runs are closed under common-thread re-orderings** (`MoveSys.reorder`): a run whose moves
  emit at most one event each has, for every log that keeps its common-thread order (`SameCommon`),
  a run with that log, ending in a state that agrees with its end on every thread. The proof brings
  the first event of the new log to the front (`SameCommon.cons_split`), then re-orders the rest.

The bound of one event per move is needed: a move's events are emitted together, and a common-thread
re-ordering may put another thread's event between two of them. Re-ordering **whole moves** needs
no bound:

* **Systems local in any indices** (`BlockSys`): a move touches some indices (threads, keys of a
  hidden shared state), leaves the others as they were and depends only on those; its runs are
  closed under the re-orderings that keep each index's order of the moves touching it
  (`BlockSys.reorder`, on `SameProj`, `Pool.Reinterleave`), by bringing a move back over the
  moves before it that touch none of its indices (`BlockSys.commute_back`).
* **The pool's moves** with the threads as indices are one (`MoveSys.toBlockSys`): runs are closed
  under the re-orderings of whole moves that keep each thread's order (`SameBlocks`,
  `MoveSys.reorderB`), whose logs keep the common-thread order (`SameBlocks.sameCommon`).
* **The pool's runs with a fault closed under whole-move re-orderings** (`BlockClosed`) give
  truncation and arbitrary continuation the same reports on a model each of whose accepted logs of
  admitted moves has a whole-move re-ordering all of whose prefixes it accepts
  (`rules_coincide_blocks`), and carry a report from one model to
  another (`PostUB.Reports.of_blocks`), such as from a model of whole runs to one that reads a run in
  order. The same closure for the runs that end at their first fault is `StopBlockClosed`.

**Credits.** Independent moves, which touch disjoint threads (or indices) and commute, and the runs
of one trace that reach the same state, follow the independent transitions of P. Godefroid,
"Partial-Order Methods for the Verification of Concurrent Systems", LNCS 1032, 1996 (in the thesis
it revises: Definition 3.1, with its condition of disjoint processes and objects, and
Theorem 3.10) (docs: credits, "The pool").
-/

namespace FVM.Concurrency

variable {E M : Type}

/-- **The threads a move touches**: the moving thread `i`, and every thread or barrier an event of
the move is about (`about`: the child a `spawn` creates, the thread a `join` joins, the barrier a
barrier event names, every one for a fault of a stuck pool). -/
def Touches (i : Tid) (l : List (Ev E M)) (x : Tid) : Prop := x = i ∨ ∃ e ∈ l, about x e = true

/-- The log of a sequence of moves, each given by its thread and its events. -/
def logOf (ms : List (Tid × List (Ev E M))) : List (Ev E M) := ms.flatMap Prod.snd

@[simp] theorem logOf_nil : logOf ([] : List (Tid × List (Ev E M))) = [] := rfl

@[simp] theorem logOf_cons (mv : Tid × List (Ev E M)) (ms : List (Tid × List (Ev E M))) :
    logOf (mv :: ms) = mv.2 ++ logOf ms := by
  simp [logOf]

@[simp] theorem logOf_append (ms ms' : List (Tid × List (Ev E M))) :
    logOf (ms ++ ms') = logOf ms ++ logOf ms' := by
  simp [logOf]

/-- A move of `i` that emits one event of `i` touches the threads that event is about. -/
theorem touches_single {i : Tid} {e : Ev E M} (he : e.1 = i) {x : Tid} :
    Touches i [e] x ↔ about x e = true := by
  constructor
  · rintro (rfl | ⟨d, hd, hx⟩)
    · exact about_of_tag he
    · rw [List.mem_singleton] at hd; subst hd; exact hx
  · exact fun hx => .inr ⟨e, List.mem_singleton_self _, hx⟩

/-- **A system of moves that act locally.** States `S`; a move of thread `i` emitting `l`
(`step`); when two states agree on a thread (`agree`, an equivalence for each thread); the states
the argument keeps to (`inv`). The moves are local: a move's events are its thread's (`tags`), it
leaves the threads it does not touch as they were (`frame`), and from a state that agrees with its
start on the threads it touches, the same move is possible and ends in a state that agrees with
its end there (`loc`). -/
structure MoveSys (S E M : Type) where
  /-- a move of thread `i` from a state to another, emitting `l` -/
  step : S → Tid → List (Ev E M) → S → Prop
  /-- two states agree on thread `x` -/
  agree : S → S → Tid → Prop
  /-- the states the argument keeps to -/
  inv : S → Prop
  /-- agreement is reflexive -/
  agree_refl : ∀ s x, agree s s x
  /-- agreement is symmetric -/
  agree_symm : ∀ {s s' : S} {x : Tid}, agree s s' x → agree s' s x
  /-- agreement is transitive -/
  agree_trans : ∀ {s₁ s₂ s₃ : S} {x : Tid}, agree s₁ s₂ x → agree s₂ s₃ x → agree s₁ s₃ x
  /-- a move keeps the invariant -/
  inv_step : ∀ {s s' : S} {i : Tid} {l : List (Ev E M)}, inv s → step s i l s' → inv s'
  /-- a state that agrees with one that keeps the invariant on every thread keeps it -/
  inv_agree : ∀ {s s' : S}, inv s → (∀ x, agree s s' x) → inv s'
  /-- a move's events are its thread's -/
  tags : ∀ {s s' : S} {i : Tid} {l : List (Ev E M)}, step s i l s' → ∀ e ∈ l, e.1 = i
  /-- a move leaves the threads it does not touch as they were -/
  frame : ∀ {s s' : S} {i : Tid} {l : List (Ev E M)}, step s i l s' →
    ∀ x, ¬ Touches i l x → agree s' s x
  /-- a move depends only on the threads it touches -/
  loc : ∀ {s s₁ s' : S} {i : Tid} {l : List (Ev E M)}, inv s → step s i l s₁ →
    (∀ x, Touches i l x → agree s s' x) →
    ∃ s₁', step s' i l s₁' ∧ ∀ x, Touches i l x → agree s₁ s₁' x

namespace MoveSys

variable {S : Type}

/-- **A run**: a sequence of moves, each given by its thread and its events. -/
inductive Runs (Y : MoveSys S E M) : S → List (Tid × List (Ev E M)) → S → Prop where
  /-- no move -/
  | nil (s : S) : Runs Y s [] s
  /-- a move, then a run -/
  | cons {s s₁ s₂ : S} {i : Tid} {l : List (Ev E M)} {ms : List (Tid × List (Ev E M))} :
      Y.step s i l s₁ → Runs Y s₁ ms s₂ → Runs Y s ((i, l) :: ms) s₂

variable (Y : MoveSys S E M)

/-- Two states agree on every thread. -/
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

/-- **A move is possible from a state that agrees with its start on every thread**, and ends in a
state that agrees with its end. -/
theorem step_sim {s s₁ s' : S} {i : Tid} {l : List (Ev E M)} (hi : Y.inv s) (hs : Y.step s i l s₁)
    (he : Y.Eqv s s') : ∃ s₁', Y.step s' i l s₁' ∧ Y.Eqv s₁ s₁' := by
  obtain ⟨s₁', h, ha⟩ := Y.loc hi hs (fun x _ => he x)
  refine ⟨s₁', h, fun x => ?_⟩
  by_cases hx : Touches i l x
  · exact ha x hx
  · exact Y.agree_trans (Y.frame hs x hx) (Y.agree_trans (he x) (Y.agree_symm (Y.frame h x hx)))

/-- **A run is possible from a state that agrees with its start on every thread.** -/
theorem Runs.sim {s t s' : S} {ms : List (Tid × List (Ev E M))} (hi : Y.inv s) (h : Y.Runs s ms t)
    (he : Y.Eqv s s') : ∃ t', Y.Runs s' ms t' ∧ Y.Eqv t t' := by
  induction h generalizing s' with
  | nil => exact ⟨s', .nil _, he⟩
  | cons hs _ ih =>
    obtain ⟨s₁', h₁, he₁⟩ := step_sim hi hs he
    obtain ⟨t', h₂, he₂⟩ := ih (Y.inv_step hi hs) he₁
    exact ⟨t', .cons h₁ h₂, he₂⟩

/-- **Two moves that touch no common thread commute**, up to states that agree on every thread. -/
theorem commute {s s₁ s₂ : S} {i j : Tid} {l l' : List (Ev E M)} (hi : Y.inv s)
    (h₁ : Y.step s i l s₁) (h₂ : Y.step s₁ j l' s₂) (hd : ∀ x, Touches i l x → ¬ Touches j l' x) :
    ∃ s₁' s₂', Y.step s j l' s₁' ∧ Y.step s₁' i l s₂' ∧ Y.Eqv s₂ s₂' := by
  have hd' : ∀ x, Touches j l' x → ¬ Touches i l x := fun x hj hi' => hd x hi' hj
  obtain ⟨s₁', h₂', a₂⟩ := Y.loc (Y.inv_step hi h₁) h₂ (fun x hx => Y.frame h₁ x (hd' x hx))
  obtain ⟨s₂', h₁', a₁⟩ := Y.loc hi h₁ (fun x hx => Y.agree_symm (Y.frame h₂' x (hd x hx)))
  refine ⟨s₁', s₂', h₂', h₁', fun x => ?_⟩
  by_cases hxi : Touches i l x
  · exact Y.agree_trans (Y.frame h₂ x (hd x hxi)) (a₁ x hxi)
  · by_cases hxj : Touches j l' x
    · exact Y.agree_trans (a₂ x hxj) (Y.agree_symm (Y.frame h₁' x hxi))
    · exact Y.agree_trans (Y.frame h₂ x hxj) (Y.agree_trans (Y.frame h₁ x hxi)
        (Y.agree_trans (Y.agree_symm (Y.frame h₂' x hxj)) (Y.agree_symm (Y.frame h₁' x hxi))))

/-- **A move commutes with a run of moves that touch none of its threads**: it can be made after
them, from a state that agrees with the original end on every thread. -/
theorem commute_runs {i : Tid} {l : List (Ev E M)} :
    ∀ (ms : List (Tid × List (Ev E M))) {s s₁ t : S}, Y.inv s → Y.step s i l s₁ →
      Y.Runs s₁ ms t → (∀ mv ∈ ms, ∀ x, Touches i l x → ¬ Touches mv.1 mv.2 x) →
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

/-- Two events about no common thread: the threads one is about are not the other's. -/
theorem not_mem_of_dep {e d : Ev E M} (h : dep e d = false) {x : Tid} (hd : about x d = true) :
    ¬ about x e = true := fun he => by
  rw [show dep e d = true from dep_iff.mpr ⟨x, he, hd⟩] at h
  cases h

/-- **Bringing an event to the front**: in a run whose moves emit at most one event each, an event
`e` preceded only by events about no thread `e` is about is emitted by a first part made of `e`'s
move and of silent moves of `e`'s threads (`ms₁`, touching only `e`'s threads), followed by the
other moves in their order (`ms₂`). -/
theorem front {e : Ev E M} :
    ∀ (ms : List (Tid × List (Ev E M))) {s t : S} {A B : List (Ev E M)},
      Y.inv s → Y.Runs s ms t → (∀ mv ∈ ms, mv.2.length ≤ 1) → logOf ms = A ++ e :: B →
      (∀ d ∈ A, dep e d = false) →
      ∃ ms₁ ms₂ s₁ t', Y.Runs s ms₁ s₁ ∧ Y.Runs s₁ ms₂ t' ∧ logOf ms₁ = [e] ∧
        logOf ms₂ = A ++ B ∧ (∀ mv ∈ ms₁ ++ ms₂, mv.2.length ≤ 1) ∧
        (∀ mv ∈ ms₁, ∀ x, Touches mv.1 mv.2 x → about x e = true) ∧ Y.Eqv t t'
  | [], _, _, A, B, _, _, _, hl, _ => by cases A <;> simp at hl
  | (i, l) :: ms, s, t, A, B, hi, hr, hn, hl, hA => by
    cases hr with
    | @cons _ s' _ _ _ _ hs hr =>
    have hn' : ∀ mv ∈ ms, mv.2.length ≤ 1 := fun mv h => hn mv (List.mem_cons_of_mem _ h)
    have hi' := Y.inv_step hi hs
    -- a move after which the first part is unchanged: commute it past the first part
    have after : ∀ {A' : List (Ev E M)}, logOf ms = A' ++ e :: B → (∀ d ∈ A', dep e d = false) →
        (∀ x, Touches i l x → ¬ about x e = true) → l ++ A' = A →
        ∃ ms₁ ms₂ s₁ t', Y.Runs s ms₁ s₁ ∧ Y.Runs s₁ ms₂ t' ∧ logOf ms₁ = [e] ∧
          logOf ms₂ = A ++ B ∧ (∀ mv ∈ ms₁ ++ ms₂, mv.2.length ≤ 1) ∧
          (∀ mv ∈ ms₁, ∀ x, Touches mv.1 mv.2 x → about x e = true) ∧ Y.Eqv t t' := by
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
      by_cases hie : about i e = true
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
        have hde : dep e d = false := hA d (List.mem_cons_self ..)
        exact after hl (fun x hx => hA x (List.mem_cons_of_mem _ hx))
          (fun x hx => not_mem_of_dep hde ((touches_single hdi).mp hx)) rfl
    | _ :: _ :: _, hl' => simp at hl'

/-- **The runs are closed under common-thread re-orderings**: a run whose moves emit at most one
event each has, for every log that keeps its common-thread order (`SameCommon`), a run with that
log, ending in a state that agrees with its end on every thread. -/
theorem reorder :
    ∀ (L' : List (Ev E M)) {ms : List (Tid × List (Ev E M))} {s t : S}, Y.inv s → Y.Runs s ms t →
      (∀ mv ∈ ms, mv.2.length ≤ 1) → SameCommon (logOf ms) L' →
      ∃ ms' t', Y.Runs s ms' t' ∧ logOf ms' = L' ∧ Y.Eqv t t'
  | [], ms, s, t, _, hr, _, h => ⟨ms, t, hr, h.eq_nil, Eqv.refl _⟩
  | e :: L', ms, s, t, hi, hr, hn, h => by
    obtain ⟨A, B, hl, hA, hAB⟩ := h.cons_split
    obtain ⟨ms₁, ms₂, s₁, t', h₁, h₂, hl₁, hl₂, hn₁, -, et⟩ := front ms hi hr hn hl hA
    obtain ⟨ms₃, t'', h₃, hl₃, et'⟩ := reorder L' (h₁.inv hi) h₂
      (fun mv hmv => hn₁ mv (List.mem_append_right _ hmv)) (by rw [hl₂]; exact hAB)
    exact ⟨ms₁ ++ ms₃, t'', h₁.append h₃, by simp [hl₁, hl₃], et.trans et'⟩

end MoveSys

/-- **Whether a move touches thread `x`** (`Touches` as a Boolean): it is `x`'s, or one of its
events is about `x`. -/
def blockAbout (x : Tid) (mv : Tid × List (Ev E M)) : Bool := mv.1 == x || mv.2.any (about x)

theorem blockAbout_iff {x : Tid} {mv : Tid × List (Ev E M)} :
    blockAbout x mv = true ↔ Touches mv.1 mv.2 x := by
  simp only [blockAbout, Touches, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
  exact or_congr eq_comm Iff.rfl

/-- **`ms'` re-orders the moves `ms` keeping each thread's order of the moves that touch it**: a
common-thread re-ordering of whole moves, which never separates the events of one move. -/
abbrev SameBlocks (ms ms' : List (Tid × List (Ev E M))) : Prop := SameProj blockAbout ms ms'

/-- Two moves apart as blocks touch no common thread. -/
theorem apart_blockAbout {mv d : Tid × List (Ev E M)} :
    Apart blockAbout mv d ↔ ∀ x, Touches mv.1 mv.2 x → ¬ Touches d.1 d.2 x := by
  constructor
  · intro h x hx hd
    have := h x (blockAbout_iff.mpr hx)
    rw [blockAbout_iff.mpr hd] at this
    cases this
  · intro h x hx
    cases hb : blockAbout x d
    · rfl
    · exact absurd (blockAbout_iff.mp hb) (h x (blockAbout_iff.mp hx))

/-- A move touches its own thread. -/
theorem blockAbout_self (mv : Tid × List (Ev E M)) : blockAbout mv.1 mv = true := by
  simp [blockAbout]

/-- **A whole-move re-ordering keeps the common-thread order of the log**: the events about a
thread are those of the moves that touch it, in their order. -/
theorem SameBlocks.sameCommon {ms ms' : List (Tid × List (Ev E M))} (h : SameBlocks ms ms') :
    SameCommon (logOf ms) (logOf ms') := by
  intro x
  have key : ∀ ns : List (Tid × List (Ev E M)),
      aboutProj (logOf ns) x = logOf ((ns.filter (blockAbout x)).map fun mv => (mv.1,
        mv.2.filter (about x))) := by
    intro ns
    induction ns with
    | nil => rfl
    | cons mv ns ih =>
      simp only [aboutProj] at ih ⊢
      rw [logOf_cons, List.filter_append, ih, List.filter_cons]
      cases hb : blockAbout x mv
      · have : mv.2.filter (about x) = [] := List.filter_eq_nil_iff.mpr fun e he hx => by
          have := blockAbout_iff.mpr (.inr ⟨e, he, hx⟩)
          rw [hb] at this; cases this
        simp [this]
      · simp
  rw [key, key, h x]

/-! ## Systems of moves local in any indices

The block form of the argument needs nothing of the moves but their footprints: a move labelled
`a` touches the indices `x` with `touch x a` (threads, and any other part of the state a move may
read, such as the keys of a hidden shared state), a move leaves the indices it does not touch as
they were, and depends only on the indices it touches (`BlockSys`). Its runs are closed under the
re-orderings that keep, for every index, the order of the moves touching it (`BlockSys.reorder`,
on `SameProj`). The pool's moves with the threads as indices are one (`MoveSys.toBlockSys`): its
runs are closed under whole-move re-orderings (`MoveSys.reorderB`), with no bound on the events a
move emits. -/

/-- **A system of moves local in the indices they touch**: states `S`, moves labelled `A`, indices
`K`; `touch x a` when move `a` reads or changes index `x`; `agree s s' x` when two states agree on
index `x`. -/
structure BlockSys (S A K : Type) where
  /-- a move from a state to another -/
  step : S → A → S → Prop
  /-- the indices a move touches -/
  touch : K → A → Bool
  /-- two states agree on an index -/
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
  inv_step : ∀ {s s' : S} {a : A}, inv s → step s a s' → inv s'
  /-- a state that agrees with one that keeps the invariant on every index keeps it -/
  inv_agree : ∀ {s s' : S}, inv s → (∀ x, agree s s' x) → inv s'
  /-- a move leaves the indices it does not touch as they were -/
  frame : ∀ {s s' : S} {a : A}, step s a s' → ∀ x, touch x a = false → agree s' s x
  /-- a move depends only on the indices it touches -/
  loc : ∀ {s s₁ s' : S} {a : A}, inv s → step s a s₁ → (∀ x, touch x a = true → agree s s' x) →
    ∃ s₁', step s' a s₁' ∧ ∀ x, touch x a = true → agree s₁ s₁' x

namespace BlockSys

variable {S A K : Type}

/-- **A run**: a sequence of moves. -/
inductive Runs (Y : BlockSys S A K) : S → List A → S → Prop where
  /-- no move -/
  | nil (s : S) : Runs Y s [] s
  /-- a move, then a run -/
  | cons {s s₁ s₂ : S} {a : A} {as : List A} :
      Y.step s a s₁ → Runs Y s₁ as s₂ → Runs Y s (a :: as) s₂

variable (Y : BlockSys S A K)

/-- Two states agree on every index. -/
def Eqv (s s' : S) : Prop := ∀ x, Y.agree s s' x

variable {Y}

theorem Eqv.refl (s : S) : Y.Eqv s s := fun x => Y.agree_refl s x

theorem Eqv.trans {s₁ s₂ s₃ : S} (h₁ : Y.Eqv s₁ s₂) (h₂ : Y.Eqv s₂ s₃) : Y.Eqv s₁ s₃ :=
  fun x => Y.agree_trans (h₁ x) (h₂ x)

theorem Runs.append {s t u : S} {as as' : List A} (h : Y.Runs s as t) (h' : Y.Runs t as' u) :
    Y.Runs s (as ++ as') u := by
  induction h with
  | nil => exact h'
  | cons hs _ ih => exact .cons hs (ih h')

theorem Runs.inv {s t : S} {as : List A} (hi : Y.inv s) (h : Y.Runs s as t) : Y.inv t := by
  induction h with
  | nil => exact hi
  | cons hs _ ih => exact ih (Y.inv_step hi hs)

theorem Runs.split {s t : S} {as as' : List A} (h : Y.Runs s (as ++ as') t) :
    ∃ u, Y.Runs s as u ∧ Y.Runs u as' t := by
  induction as generalizing s with
  | nil => exact ⟨s, .nil _, h⟩
  | cons a as ih =>
    rw [List.cons_append] at h
    cases h with
    | cons hs hr =>
      obtain ⟨u, h₁, h₂⟩ := ih hr
      exact ⟨u, .cons hs h₁, h₂⟩

/-- **A move is possible from a state that agrees with its start on every index**, and ends in a
state that agrees with its end. -/
theorem step_sim {s s₁ s' : S} {a : A} (hi : Y.inv s) (hs : Y.step s a s₁) (he : Y.Eqv s s') :
    ∃ s₁', Y.step s' a s₁' ∧ Y.Eqv s₁ s₁' := by
  obtain ⟨s₁', h, ha⟩ := Y.loc hi hs (fun x _ => he x)
  refine ⟨s₁', h, fun x => ?_⟩
  cases hx : Y.touch x a
  · exact Y.agree_trans (Y.frame hs x hx) (Y.agree_trans (he x) (Y.agree_symm (Y.frame h x hx)))
  · exact ha x hx

/-- **A run is possible from a state that agrees with its start on every index.** -/
theorem Runs.sim {s t s' : S} {as : List A} (hi : Y.inv s) (h : Y.Runs s as t) (he : Y.Eqv s s') :
    ∃ t', Y.Runs s' as t' ∧ Y.Eqv t t' := by
  induction h generalizing s' with
  | nil => exact ⟨s', .nil _, he⟩
  | cons hs _ ih =>
    obtain ⟨s₁', h₁, he₁⟩ := step_sim hi hs he
    obtain ⟨t', h₂, he₂⟩ := ih (Y.inv_step hi hs) he₁
    exact ⟨t', .cons h₁ h₂, he₂⟩

/-- **Two moves that touch no common index commute**, up to states that agree on every index. -/
theorem commute {s s₁ s₂ : S} {a b : A} (hi : Y.inv s) (h₁ : Y.step s a s₁) (h₂ : Y.step s₁ b s₂)
    (hd : Apart Y.touch a b) : ∃ s₁' s₂', Y.step s b s₁' ∧ Y.step s₁' a s₂' ∧ Y.Eqv s₂ s₂' := by
  obtain ⟨s₁', h₂', a₂⟩ := Y.loc (Y.inv_step hi h₁) h₂ fun x hx => Y.frame h₁ x (by
    cases hxa : Y.touch x a
    · rfl
    · rw [hd x hxa] at hx; cases hx)
  obtain ⟨s₂', h₁', a₁⟩ := Y.loc hi h₁ fun x hx => Y.agree_symm (Y.frame h₂' x (hd x hx))
  refine ⟨s₁', s₂', h₂', h₁', fun x => ?_⟩
  cases hxa : Y.touch x a
  · cases hxb : Y.touch x b
    · exact Y.agree_trans (Y.frame h₂ x hxb) (Y.agree_trans (Y.frame h₁ x hxa)
        (Y.agree_trans (Y.agree_symm (Y.frame h₂' x hxb)) (Y.agree_symm (Y.frame h₁' x hxa))))
    · exact Y.agree_trans (a₂ x hxb) (Y.agree_symm (Y.frame h₁' x hxa))
  · exact Y.agree_trans (Y.frame h₂ x (hd x hxa)) (a₁ x hxa)

/-- **A move made after a run of moves that touch none of its indices can be made before them**,
the run ending in a state that agrees with the original end on every index. -/
theorem commute_back {a : A} : ∀ (as : List A) {s u u₁ : S}, Y.inv s → Y.Runs s as u →
    Y.step u a u₁ → (∀ b ∈ as, Apart Y.touch a b) →
    ∃ s₁ t, Y.step s a s₁ ∧ Y.Runs s₁ as t ∧ Y.Eqv u₁ t
  | [], s, u, u₁, _, hr, h, _ => by
    cases hr; exact ⟨u₁, u₁, h, .nil _, Eqv.refl _⟩
  | b :: as, s, u, u₁, hi, hr, h, hd => by
    cases hr with
    | cons hb hr =>
      obtain ⟨s₁, t, h₁, hr₁, e⟩ := commute_back as (Y.inv_step hi hb) hr h
        (fun c hc => hd c (List.mem_cons_of_mem _ hc))
      have hab := hd b (List.mem_cons_self ..)
      obtain ⟨c, d, hc, hd', e'⟩ := commute hi hb h₁ fun x hxb => by
        cases hxa : Y.touch x a
        · rfl
        · rw [hab x hxa] at hxb; cases hxb
      obtain ⟨t', hr', e''⟩ := hr₁.sim (Y.inv_step (Y.inv_step hi hb) h₁) e'
      exact ⟨c, t', hc, .cons hd' hr', e.trans e''⟩

/-- **The runs are closed under re-orderings that keep each index's order**: a run has, for every
re-ordering of its moves that keeps, for every index, the order of the moves touching it
(`SameProj Y.touch`), a run with those moves, ending in a state that agrees with its end on every
index. Each move touches its `home` index. -/
theorem reorder (home : A → K) (hh : ∀ a, Y.touch (home a) a = true) :
    ∀ (as' : List A) {as : List A} {s t : S}, Y.inv s → Y.Runs s as t → SameProj Y.touch as as' →
      ∃ t', Y.Runs s as' t' ∧ Y.Eqv t t'
  | [], as, s, t, _, hr, h => by
    rw [SameProj.eq_nil home hh h] at hr
    exact ⟨t, hr, Eqv.refl _⟩
  | a :: as', as, s, t, hi, hr, h => by
    obtain ⟨P, Q, rfl, hP, hPQ⟩ := SameProj.cons_split home hh h
    obtain ⟨u, hu, hr'⟩ := Runs.split hr
    cases hr' with
    | cons hs hQ =>
      obtain ⟨s₁, v, h₁, hv, e⟩ := commute_back P hi hu hs hP
      obtain ⟨t₁, hQ', e₁⟩ := hQ.sim (Y.inv_step (hu.inv hi) hs) e
      obtain ⟨t₂, hr₂, e₂⟩ := reorder home hh as' (Y.inv_step hi h₁) (hv.append hQ') hPQ
      exact ⟨t₂, .cons h₁ hr₂, e₁.trans e₂⟩

end BlockSys

namespace MoveSys

variable {S : Type} {Y : MoveSys S E M}

variable (Y) in
/-- **The pool's moves as a block system**, the threads as indices: a move touches the threads it
is about (`blockAbout`). -/
def toBlockSys : BlockSys S (Tid × List (Ev E M)) Tid where
  step s mv s' := Y.step s mv.1 mv.2 s'
  touch := blockAbout
  agree := Y.agree
  inv := Y.inv
  agree_refl := Y.agree_refl
  agree_symm := Y.agree_symm
  agree_trans := Y.agree_trans
  inv_step := Y.inv_step
  inv_agree := Y.inv_agree
  frame h x hx := Y.frame h x fun ht => by rw [blockAbout_iff.mpr ht] at hx; cases hx
  loc hi h hag := by
    obtain ⟨s₁', h', ha⟩ := Y.loc hi h fun x hx => hag x (blockAbout_iff.mpr hx)
    exact ⟨s₁', h', fun x hx => ha x (blockAbout_iff.mp hx)⟩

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
its moves that keeps each thread's order of the moves touching it (`SameBlocks`), a run with those
moves, ending in a state that agrees with its end on every thread. No bound on the events a move
emits: the moves are moved whole. -/
theorem reorderB (ms' : List (Tid × List (Ev E M))) {ms : List (Tid × List (Ev E M))} {s t : S}
    (hi : Y.inv s) (hr : Y.Runs s ms t) (h : SameBlocks ms ms') :
    ∃ t', Y.Runs s ms' t' ∧ Y.Eqv t t' :=
  let ⟨t', h', e⟩ := BlockSys.reorder Prod.fst blockAbout_self ms' hi hr.toBlock h
  ⟨t', Runs.ofBlock h', e⟩

end MoveSys

/-! ## Whole-move re-orderings of the runs with a fault -/

/-- **Each move's events are its thread's**: a decomposition of a log into the moves that emitted
it (`MoveSys.tags`). -/
def Tagged (ms : List (Tid × List (Ev E M))) : Prop := ∀ mv ∈ ms, ∀ e ∈ mv.2, e.1 = mv.1

/-- The moves of a run are tagged. -/
theorem MoveSys.Runs.tagged {S : Type} {Y : MoveSys S E M} {s t : S}
    {ms : List (Tid × List (Ev E M))} (h : Y.Runs s ms t) : Tagged ms := by
  induction h with
  | nil => intro _ h; cases h
  | cons hs _ ih =>
    intro mv hmv e he
    rcases List.mem_cons.mp hmv with rfl | hmv
    · exact Y.tags hs e he
    · exact ih mv hmv e he

/-- **A move apart from every later one can be moved last**, keeping each thread's order. -/
theorem SameProj.move_last {α ι : Type} {ab : ι → α → Bool} {A B : List α} {x : α}
    (h : ∀ d ∈ B, Apart ab x d) : SameProj ab (A ++ x :: B) (A ++ B ++ [x]) := by
  intro t
  simp only [List.filter_append, List.filter_cons, List.filter_nil]
  by_cases hx : ab t x = true
  · have hB : B.filter (ab t) = [] := List.filter_eq_nil_iff.mpr fun d hd hdt => by
      rw [h d hd t hx] at hdt; cases hdt
    simp [hx, hB]
  · simp [hx]

variable {σ μ ε C R : Type}

/-- **The pool's runs with a `ub` fault are closed under re-orderings of their moves**: the log of
every such run is that of a sequence of moves with the property `good` (the moves of a run, say),
every re-ordering of which that keeps each thread's order of the moves touching it (`SameBlocks`)
is the log of a run with a `ub` fault. Unlike `ReinterleaveClosed SameCommon`, the re-orderings
never separate the events of one move, so a step may emit several. -/
def BlockClosed (good : List (Tid × List (Ev E M)) → Prop) (p : Prog σ μ ε E C R M) (po : POrc)
    (k₀ : Cfg σ μ E C R) : Prop :=
  ∀ (L : List (Ev E M)) (i : Tid) (f : Fault ε), f.kind p.kind p.poolKinds = .ub →
    PostUB.FaultRun .arb p po k₀ L i f → ∃ ms, logOf ms = L ∧ good ms ∧
      ∀ ms', SameBlocks ms ms' →
        ∃ (i' : Tid) (f' : Fault ε), f'.kind p.kind p.poolKinds = .ub ∧
          PostUB.FaultRun .arb p po k₀ (logOf ms') i' f'

/-- **A report under one model is a report under another** when every accepted log of `good`
moves has a whole-move re-ordering the other accepts, for a program closed under such
re-orderings: a model of whole runs, for instance, against one that reads a run in order. -/
theorem PostUB.Reports.of_blocks {good : List (Tid × List (Ev E M)) → Prop} {Mdl Mdl' : RunModel (Ev E M)}
    {p : Prog σ μ ε E C R M} {po : POrc} {k₀ : Cfg σ μ E C R}
    (hM : ∀ ms, good ms → Mdl (.fin (logOf ms)) →
      ∃ ms', SameBlocks ms ms' ∧ Mdl' (.fin (logOf ms')))
    (hP : BlockClosed (ε := ε) good p po k₀) (h : PostUB.Reports (ε := ε) .arb Mdl p po k₀) :
    PostUB.Reports (ε := ε) .arb Mdl' p po k₀ := by
  obtain ⟨L, i, f, hk, hf, hm⟩ := h
  obtain ⟨ms, rfl, hg, hcl⟩ := hP L i f hk hf
  obtain ⟨ms', hs, hm'⟩ := hM ms hg hm
  obtain ⟨i', f', hk', hf'⟩ := hcl ms' hs
  exact ⟨_, i', f', hk', hf', hm'⟩

/-- **On a model each of whose accepted logs of `good` moves has a whole-move re-ordering every
prefix of which it accepts, truncation and arbitrary continuation report the same UB**, for a
program closed under such re-orderings (`rules_coincide'` with whole moves). -/
theorem rules_coincide_blocks {good : List (Tid × List (Ev E M)) → Prop} {Mdl : RunModel (Ev E M)}
    {p : Prog σ μ ε E C R M} {po : POrc} {k₀ : Cfg σ μ E C R}
    (hM : ∀ ms, good ms → Mdl (.fin (logOf ms)) →
      ∃ ms', SameBlocks ms ms' ∧ ∀ n, Mdl (.fin ((logOf ms').take n)))
    (hP : BlockClosed (ε := ε) good p po k₀) :
    PostUB.Reports (ε := ε) .stop Mdl p po k₀ ↔ PostUB.Reports (ε := ε) .arb Mdl p po k₀ := by
  refine ⟨PostUB.Reports.stop_arb, fun ⟨L, i, f, hk, hf, hm⟩ => ?_⟩
  obtain ⟨ms, rfl, hg, hcl⟩ := hP L i f hk hf
  obtain ⟨ms', hs, hpre⟩ := hM ms hg hm
  obtain ⟨i', f', hk', hf'⟩ := hcl ms' hs
  obtain ⟨L₁, i'', f'', Rest, hf'', heq, h1⟩ := arb_to_stop hf'
  have := hpre L₁.length
  rw [heq, List.take_left] at this
  exact ⟨L₁, i'', f'', Fault.kind_of_first h1 hk', hf'', this⟩

/-- **The pool's runs that end at their first fault, a `ub` one, are closed under re-orderings of
their moves** (`BlockClosed` for the runs of truncation): the log of every such run is that of a
sequence of moves with the property `good` (the moves of the run, none after the fault), every
re-ordering of which that keeps each thread's order of the moves touching it (`SameBlocks`) is the
log of a run with a `ub` fault under arbitrary continuation. -/
def StopBlockClosed (good : List (Tid × List (Ev E M)) → Prop) (p : Prog σ μ ε E C R M)
    (po : POrc) (k₀ : Cfg σ μ E C R) : Prop :=
  ∀ (L : List (Ev E M)) (i : Tid) (f : Fault ε), f.kind p.kind p.poolKinds = .ub →
    PostUB.FaultRun .stop p po k₀ L i f → ∃ ms, logOf ms = L ∧ good ms ∧
      ∀ ms', SameBlocks ms ms' →
        ∃ (i' : Tid) (f' : Fault ε), f'.kind p.kind p.poolKinds = .ub ∧
          PostUB.FaultRun .arb p po k₀ (logOf ms') i' f'

end FVM.Concurrency
