import FVM.Libraries.Concurrency.Pool.Replay

/-!
# Runs that end at their fault, re-ordered by threads and keys, at re-labelled oracles

The closure of `Pool.Blind` for programs that read the pool's memory: a run that ends at its fault
is re-ordered keeping each thread's order and the order of the moves about each key of the memory,
and run again, at the same oracle or at re-labelled ones (docs: pool, "Keyed re-orderings").

**Hidden state read at the keys its events name** (`Prog.KeyBlind`, `keySys`, `keyClosed`): a
program may read the memory at the parts the events of a step that succeeds name (an allocated
block's record, a location's history), and anywhere in a step that fails; a run that ends at its
fault is closed under the re-orderings of the moves before the fault keeping each thread's and each
key's order, the fault replayed last (`PostUB.Reports.of_keyBlocks`). A blind program is the case with no
keys (`Prog.Blind.keyBlind`).

**Choices drawn again** (`Prog.KeyRelabelOn`, `relClosedOn`, `Prog.Assembles`): a step whose
choices read more of the memory, but can each be drawn again at another oracle, keeps its runs at
re-labelled oracles, from a start whose controls a predicate admits (`Cfg.CtlOk`, `Pool.Replay`).
Both closures are stated for the runs that end at their fault: an arbitrary move after undefined
behaviour may change the hidden state at keys its events do not name.

**Assembling the per-move oracles** (`MultiRuns.assemble`, `Prog.TickLocal.assembles`,
`Prog.TickLocalOn.assembles`): a program whose threads read their oracles at counters of their own
(`Prog.TickLocal`, `Pool.Replay`) has moves that read distinct indices of their thread's oracle,
and the oracle spliced at each move's counters (`POrc.splice`) answers each index with what the
move that read it drew. So its runs re-ordered at re-labelled oracles are reported at one
(`PostUB.Reports.of_relabel_ticksOn`).
-/

namespace FVM.Concurrency

open FVM FVM.Memory

variable {σ μ ε E C R M : Type}

/-! ## Hidden state read at the keys its events name

A program may read more of the shared memory than a blind one, when a step that succeeds reads only
parts that its events name: the memory is read through `view m κ`, its part at key `κ` (an
allocated block's record, a location's history), and such a step reads and changes only the parts
at the keys its own events and memory events name (`ekey`, `mkey`; `Prog.KeyBlind`). A step that
fails emits no event naming what it checked (a bound, a liveness check that fails): it may read the
memory at any key. The moves of a run without a fault are then a system local in the threads and
the keys (`keySys`, a `BlockSys` over `Tid ⊕ K`), so the run that ends at its fault is closed
under the re-orderings of the moves before the fault that keep each thread's order and each key's,
the fault replayed last (`keyClosed`): the re-ordered moves reach a configuration that agrees with
the run's on every thread and at every key, from which the faulting step fails alike. A blind
program is the case with no keys (`Prog.Blind.keyBlind`); a part that the log determines (a record
whose history is the events about its key) is a key's part.

Two limits. (1) An arbitrary move of a thread after its undefined behaviour may change the parts
at keys its events do not name, so the closure is stated for the runs that end at their fault, from
a report under truncation to one under truncation (`PostUB.Reports.of_keyBlocks`). (2) The re-ordering
must keep each key's order besides each thread's, and the faulting move last: two moves at one key
may read each other's changes, and a fault may depend on the memory at a key it does not name. A
re-ordering that keeps only each thread's order is not enough. -/

/-- **The keys a pool event names**: its own events through `ekey`, its memory events through
`mkey`; the pool events (spawn, join, barrier) name none. -/
def PoolEv.keys {K : Type} (ekey : E → K → Bool) (mkey : M → K → Bool) : PoolEv E M → K → Bool
  | .ev e => ekey e
  | .mem a => mkey a
  | _ => fun _ => false

/-- **The keys a move's events name.** -/
def keysOf {K : Type} (ekey : E → K → Bool) (mkey : M → K → Bool) (l : List (Ev E M)) (κ : K) :
    Bool :=
  l.any fun e => PoolEv.keys ekey mkey e.2 κ

/-- **A step's own events `l₀` or memory events `as` name key `κ`.** -/
def Named {K : Type} (ekey : E → K → Bool) (mkey : M → K → Bool) (l₀ : List E) (as : List M)
    (κ : K) : Prop :=
  (∃ e ∈ l₀, ekey e κ = true) ∨ ∃ a ∈ as, mkey a κ = true

/-- **The keys the answer to a step names are those its own and memory events name.** -/
theorem Cfg.answer_keys {K : Type} (ekey : E → K → Bool) (mkey : M → K → Bool)
    {p : Prog σ μ ε E C R M} {k k₁ : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R} {l₀ : List E}
    {r : Except ε (Next σ μ C R)} {s₁ : σ} {l : List (Ev E M)} {res : Except (Fault ε) Unit}
    (h : k.answer p i th l₀ (r, s₁) = .ret l (res, k₁)) (κ : K) :
    keysOf ekey mkey l κ = true ↔ Named ekey mkey l₀ (p.ext k.mem (p.L.get s₁)) κ := by
  have hl : ∃ l₂ : List (Ev E M), l = tagEv i l₀ ++ tagMem p i k.mem (p.L.get s₁) ++ l₂ ∧
      ∀ e ∈ l₂, PoolEv.keys ekey mkey e.2 κ = false := by
    cases r with
    | error e =>
      simp only [Cfg.answer, T.ret.injEq, Prod.mk.injEq] at h
      exact ⟨[], by rw [← h.1, List.append_nil], fun _ h => by cases h⟩
    | ok nx =>
      simp only [Cfg.answer] at h
      split at h
      · rename_i f _
        simp only [T.ret.injEq, Prod.mk.injEq] at h
        refine ⟨f.evs i, h.1.symm, fun e he => ?_⟩
        cases f <;> simp [Fault.evs] at he <;> subst he <;> rfl
      · simp only [T.ret.injEq, Prod.mk.injEq] at h
        refine ⟨nx.evs i th.next, h.1.symm, fun e he => ?_⟩
        cases nx <;> simp [Next.evs] at he <;> subst he <;> rfl
  obtain ⟨l₂, rfl, hl₂⟩ := hl
  have h0 : l₂.any (fun e => PoolEv.keys ekey mkey e.2 κ) = false :=
    List.any_eq_false.mpr fun e he => by simp [hl₂ e he]
  unfold keysOf
  rw [List.any_append, h0, Bool.or_false]
  simp only [List.any_append, tagEv, tagMem, tagAccs, List.any_map, Function.comp_def, PoolEv.keys,
    Bool.or_eq_true, List.any_eq_true, Named]

/-- **A step answered without a fault returned without an error.** -/
theorem Cfg.answer_ok {p : Prog σ μ ε E C R M} {k k₁ : Cfg σ μ E C R} {i : Tid}
    {th : Thr σ μ E C R} {l₀ : List E} {r : Except ε (Next σ μ C R)} {s₁ : σ} {l : List (Ev E M)}
    (h : k.answer p i th l₀ (r, s₁) = .ret l (.ok (), k₁)) : ∃ nx, r = .ok nx := by
  cases r with
  | error e => simp [Cfg.answer] at h
  | ok nx => exact ⟨nx, rfl⟩

/-- **A program that reads the shared memory only at the keys its events name, but where it
fails** (keys `K`, the memory's part at a key `view m κ`). From the same language state with two
memories that agree at the keys a step's own and memory events name, a step that returns without an
error emits the same events, ends alike but for the memory of a spawned child's state, in states
equal but for their memory, with the same memory events, and leaves memories that agree at those
keys (`step`); it leaves the memory's parts at the other keys as they were (`frame`). A step that
returns an error may read the memory at any key: it returns that error from every memory that
agrees with its own at every key (`fail`). A step that blocks on a predicate blocks on a constant
one (`cond`). A blind program is one with no keys (`Prog.Blind.keyBlind`). For a memory whose
state keeps records a step checks (an allocated block's bounds and liveness), the keys are the
records its accesses name and `view` the record: a step that passes the check names the record in
the access it logs, a step that fails it logs nothing. -/
structure Prog.KeyBlind (p : Prog σ μ ε E C R M) {K H : Type} (ekey : E → K → Bool)
    (mkey : M → K → Bool) (view : μ → K → H) : Prop where
  /-- a step without an error reads the memory only at the keys its events name, and sets it alike
  there -/
  step : ∀ (i : Tid) (c : C) (o : Orc) (s : σ) (m m' : μ) (l : List E) (nx : Next σ μ C R)
      (s₁ : σ),
    (p.step i c).run o (p.L.set m s) = .ret l (.ok nx, s₁) →
    (∀ κ, Named ekey mkey l (p.ext m (p.L.get s₁)) κ → view m κ = view m' κ) →
    ∃ r' s₁', (p.step i c).run o (p.L.set m' s) = .ret l (r', s₁') ∧ p.REqv (.ok nx) r' ∧
      p.SEq s₁ s₁' ∧ p.ext m (p.L.get s₁) = p.ext m' (p.L.get s₁') ∧
      ∀ κ, Named ekey mkey l (p.ext m (p.L.get s₁)) κ → view (p.L.get s₁) κ = view (p.L.get s₁') κ
  /-- a step with an error returns it from every memory that agrees with its own at every key -/
  fail : ∀ (i : Tid) (c : C) (o : Orc) (s : σ) (m m' : μ) (l : List E) (e : ε) (s₁ : σ),
    (p.step i c).run o (p.L.set m s) = .ret l (.error e, s₁) → (∀ κ, view m κ = view m' κ) →
    ∃ s₁', (p.step i c).run o (p.L.set m' s) = .ret l (.error e, s₁') ∧ p.SEq s₁ s₁' ∧
      p.ext m (p.L.get s₁) = p.ext m' (p.L.get s₁')
  /-- a step without an error leaves the memory's parts at the other keys as they were -/
  frame : ∀ (i : Tid) (c : C) (o : Orc) (s : σ) (m : μ) (l : List E) (nx : Next σ μ C R)
      (s₁ : σ),
    (p.step i c).run o (p.L.set m s) = .ret l (.ok nx, s₁) →
    ∀ κ, ¬ Named ekey mkey l (p.ext m (p.L.get s₁)) κ → view (p.L.get s₁) κ = view m κ
  /-- a step blocks only on constant predicates -/
  cond : ∀ (i : Tid) (c : C) (o : Orc) (s : σ) (l : List E) (q : μ → Bool) (c' : C) (s₁ : σ),
    (p.step i c).run o s = .ret l (.ok (.block (.cond q c')), s₁) → ∀ m m', q m = q m'

/-- **A blind program reads the memory at no key.** -/
theorem Prog.Blind.keyBlind {p : Prog σ μ ε E C R M} (hB : p.Blind) :
    p.KeyBlind (K := Empty) (H := Unit) (fun _ κ => κ.elim) (fun _ κ => κ.elim)
      (fun _ _ => ()) where
  step i c o s m m' l nx s₁ h _ := by
    obtain ⟨r', s₁', h', hr, hs, hx⟩ := hB.step i c o s m m' l (.ok nx) s₁ h
    exact ⟨r', s₁', h', hr, hs, hx, fun κ => κ.elim⟩
  fail i c o s m m' l e s₁ h _ := by
    obtain ⟨r', s₁', h', hr, hs, hx⟩ := hB.step i c o s m m' l (.error e) s₁ h
    cases hr
    exact ⟨s₁', h', hs, hx⟩
  frame _ _ _ _ _ _ _ _ _ κ := κ.elim
  cond := hB.cond

/-- **A move without a fault of a program that reads the memory at the keys its events name**
depends only on the threads it touches and on the memory's parts at the keys its events name, and
sets those alike. -/
theorem move_key_local {p : Prog σ μ ε E C R M} {K H : Type} {ekey : E → K → Bool}
    {mkey : M → K → Bool} {view : μ → K → H} (hK : p.KeyBlind ekey mkey view) {po : POrc}
    {k k' k₁ : Cfg σ μ E C R} {i : Tid} {l : List (Ev E M)} (h : MoveOk p po k i l k₁)
    (hag : ∀ t, Touches i l t → Cfg.Agrees p k k' t)
    (hv : ∀ κ, keysOf ekey mkey l κ = true → view k.mem κ = view k'.mem κ)
    (hc : ∀ th q c, k.get i = some th → th.status = .blocked (.cond q c) → ∀ m m', q m = q m') :
    ∃ k₁', MoveOk p po k' i l k₁' ∧ (∀ t, Touches i l t → Cfg.Agrees p k₁ k₁' t) ∧
      ∀ κ, keysOf ekey mkey l κ = true → view k₁.mem κ = view k₁'.mem κ := by
  obtain ⟨k₁', h1, h2, h3⟩ := move_local_of (po' := po)
    (fun m m' => ∀ κ, keysOf ekey mkey l κ = true → view m κ = view m' κ)
    (fun th th' c l₀ r s₁ _ _ he _ hr ha => by
      obtain ⟨nx, rfl⟩ := Cfg.answer_ok ha
      obtain ⟨r', s₁', hr', hrr, hss, hxx, hvv⟩ :=
        hK.step i c (po.thr i) th.st k.mem k'.mem l₀ nx s₁ hr
          fun κ hκ => hv κ ((Cfg.answer_keys ekey mkey ha κ).mpr hκ)
      refine ⟨r', s₁', ?_, hrr, hss, hxx, fun κ hκ =>
        hvv κ ((Cfg.answer_keys ekey mkey ha κ).mp hκ)⟩
      rw [show k'.stateOf p th' = p.L.set k'.mem th.st from (he.st k'.mem).symm]
      exact hr') (show move p po k i = some (.ret l (.ok (), k₁)) from h) hag hc
  refine ⟨k₁', h1, h2, fun κ hκ => ?_⟩
  rcases h3 with ⟨e1, e2⟩ | h3
  · rw [e1, e2]; exact hv κ hκ
  · exact h3 κ hκ

/-- **A faulting move of a program that reads the memory at the keys its events name** is made
alike from a configuration that agrees with its own on every thread and at every key
(`Prog.KeyBlind.fail` for a step that fails). -/
theorem move_key_last {p : Prog σ μ ε E C R M} {K H : Type} {ekey : E → K → Bool}
    {mkey : M → K → Bool} {view : μ → K → H} (hK : p.KeyBlind ekey mkey view) {po : POrc}
    {k k' k₁ : Cfg σ μ E C R} {i : Tid} {l : List (Ev E M)} {f : Fault ε}
    (h : MoveFault p po k i l f k₁) (hag : ∀ t, Cfg.Agrees p k k' t)
    (hv : ∀ κ, view k.mem κ = view k'.mem κ)
    (hc : ∀ th q c, k.get i = some th → th.status = .blocked (.cond q c) → ∀ m m', q m = q m') :
    ∃ k₁', MoveFault p po k' i l f k₁' := by
  obtain ⟨k₁', h1, -⟩ := move_local_of (po' := po) (fun _ _ => True)
    (fun th th' c l₀ r s₁ _ _ he _ hr _ => by
      rw [show k'.stateOf p th' = p.L.set k'.mem th.st from (he.st k'.mem).symm]
      cases r with
      | ok nx =>
        obtain ⟨r', s₁', hr', hrr, hss, hxx, -⟩ :=
          hK.step i c (po.thr i) th.st k.mem k'.mem l₀ nx s₁ hr fun κ _ => hv κ
        exact ⟨r', s₁', hr', hrr, hss, hxx, trivial⟩
      | error e =>
        obtain ⟨s₁', hr', hss, hxx⟩ := hK.fail i c (po.thr i) th.st k.mem k'.mem l₀ e s₁ hr hv
        exact ⟨.error e, s₁', hr', Prog.REqv.refl _ _, hss, hxx, trivial⟩)
    (show move p po k i = some (.ret l (.error f, k₁)) from h) (fun t _ => hag t) hc
  exact ⟨k₁', h1⟩

/-- **A move without a fault of a thread whose controls are admitted leaves the memory's parts at
the keys its events do not name as they were**, for a program whose steps without an error from
the admitted controls do (`hframe`, the `frame` of `Prog.KeyRelabelOn`). -/
theorem move_key_frame_on {p : Prog σ μ ε E C R M} {K H : Type} {ekey : E → K → Bool}
    {mkey : M → K → Bool} {view : μ → K → H} {ok : C → Prop}
    (hframe : ∀ (i : Tid) (c : C) (o : Orc) (s : σ) (m : μ) (l : List E) (nx : Next σ μ C R)
      (s₁ : σ), ok c → (p.step i c).run o (p.L.set m s) = .ret l (.ok nx, s₁) →
      ∀ κ, ¬ Named ekey mkey l (p.ext m (p.L.get s₁)) κ → view (p.L.get s₁) κ = view m κ)
    {po : POrc} {k k₁ : Cfg σ μ E C R} {i : Tid} {l : List (Ev E M)} (hk : k.CtlOkAt ok i)
    (h : MoveOk p po k i l k₁) (κ : K) (hκ : keysOf ekey mkey l κ = false) :
    view k₁.mem κ = view k.mem κ := by
  rcases move_mem (show move p po k i = some (.ret l (.ok (), k₁)) from h) with
    e | ⟨th, c, l₀, r, s₁, hth, hst, hr, ha⟩
  · rw [e]
  · obtain ⟨nx, rfl⟩ := Cfg.answer_ok ha
    rw [Cfg.answer_mem ha]
    exact hframe i c (po.thr i) th.st k.mem l₀ nx s₁ (hk.run hth hst) hr κ fun hn => by
      rw [(Cfg.answer_keys ekey mkey ha κ).mpr hn] at hκ; cases hκ

/-- **A move without a fault leaves the memory's parts at the keys its events do not name as they
were**, for a program whose steps without an error do (`hframe`, the `frame` of `Prog.KeyBlind`
and `Prog.KeyRelabel`; `move_key_frame_on`, every control admitted). -/
theorem move_key_frame_of {p : Prog σ μ ε E C R M} {K H : Type} {ekey : E → K → Bool}
    {mkey : M → K → Bool} {view : μ → K → H}
    (hframe : ∀ (i : Tid) (c : C) (o : Orc) (s : σ) (m : μ) (l : List E) (nx : Next σ μ C R)
      (s₁ : σ), (p.step i c).run o (p.L.set m s) = .ret l (.ok nx, s₁) →
      ∀ κ, ¬ Named ekey mkey l (p.ext m (p.L.get s₁)) κ → view (p.L.get s₁) κ = view m κ)
    {po : POrc} {k k₁ : Cfg σ μ E C R} {i : Tid} {l : List (Ev E M)} (h : MoveOk p po k i l k₁)
    (κ : K) (hκ : keysOf ekey mkey l κ = false) : view k₁.mem κ = view k.mem κ :=
  move_key_frame_on (ok := fun _ => True) (fun i c o s m l nx s₁ _ => hframe i c o s m l nx s₁)
    ((Cfg.ctlOk_true k).ctlOkAt i) h κ hκ

/-- **A move without a fault leaves the memory's parts at the keys its events do not name as
they were.** -/
theorem move_key_frame {p : Prog σ μ ε E C R M} {K H : Type} {ekey : E → K → Bool}
    {mkey : M → K → Bool} {view : μ → K → H} (hK : p.KeyBlind ekey mkey view) {po : POrc}
    {k k₁ : Cfg σ μ E C R} {i : Tid} {l : List (Ev E M)} (h : MoveOk p po k i l k₁) (κ : K)
    (hκ : keysOf ekey mkey l κ = false) : view k₁.mem κ = view k.mem κ :=
  move_key_frame_of hK.frame h κ hκ

/-- **A move without a fault keeps to the waits** (`ArbMove.waitsOk_of`). -/
theorem MoveOk.waitsOk {p : Prog σ μ ε E C R M}
    (hcond : ∀ (i : Tid) (c : C) (o : Orc) (s : σ) (l : List E) (q : μ → Bool) (c' : C) (s₁ : σ),
      (p.step i c).run o s = .ret l (.ok (.block (.cond q c')), s₁) → ∀ m m', q m = q m')
    {po : POrc} {k k₁ : Cfg σ μ E C R} {i : Tid} {l : List (Ev E M)}
    (hw : k.WaitsOk ([] : List (Tid × Fault ε))) (h : MoveOk p po k i l k₁) :
    k₁.WaitsOk ([] : List (Tid × Fault ε)) :=
  (ArbMove.step (A := ([] : List (Tid × Fault ε))) (fun _ h => by cases h) h).waitsOk_of hcond hw

/-- **A move without a fault leaves the threads it does not touch as they were.** -/
theorem MoveOk.frame {p : Prog σ μ ε E C R M} {po : POrc} {k k₁ : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} (h : MoveOk p po k i l k₁) (x : Tid) (hx : ¬ Touches i l x) :
    Cfg.Agrees p k₁ k x :=
  ((ArbMove.step (A := ([] : List (Tid × Fault ε))) (fun _ h => by cases h) h).frame x hx).1

/-- **What a move touches**: `inl t`, the threads it is about (`blockAbout`); `inr κ`, the keys
its events name. -/
def keyTouch {K : Type} (ekey : E → K → Bool) (mkey : M → K → Bool) :
    Tid ⊕ K → Tid × List (Ev E M) → Bool
  | .inl t, mv => blockAbout t mv
  | .inr κ, mv => keysOf ekey mkey mv.2 κ

/-- **Two configurations agree on a thread** (`Cfg.Agrees`) **or at a key** (the memory's parts
there). -/
def KAgree (p : Prog σ μ ε E C R M) {K H : Type} (view : μ → K → H) (k k' : Cfg σ μ E C R) :
    Tid ⊕ K → Prop
  | .inl x => Cfg.Agrees p k k' x
  | .inr κ => view k.mem κ = view k'.mem κ

theorem KAgree.refl (p : Prog σ μ ε E C R M) {K H : Type} (view : μ → K → H) (k : Cfg σ μ E C R) :
    ∀ x, KAgree p view k k x
  | .inl _ => Cfg.Agrees.refl p _ _
  | .inr _ => rfl

theorem KAgree.symm {p : Prog σ μ ε E C R M} {K H : Type} {view : μ → K → H}
    {k k' : Cfg σ μ E C R} : ∀ {x}, KAgree p view k k' x → KAgree p view k' k x
  | .inl _, h => Cfg.Agrees.symm h
  | .inr _, h => Eq.symm h

theorem KAgree.trans {p : Prog σ μ ε E C R M} {K H : Type} {view : μ → K → H}
    {k₁ k₂ k₃ : Cfg σ μ E C R} :
    ∀ {x}, KAgree p view k₁ k₂ x → KAgree p view k₂ k₃ x → KAgree p view k₁ k₃ x
  | .inl _, h₁, h₂ => Cfg.Agrees.trans h₁ h₂
  | .inr _, h₁, h₂ => Eq.trans h₁ h₂

/-- Configurations that agree on every thread keep to the waits when one does. -/
theorem Cfg.WaitsOk.of_agrees {p : Prog σ μ ε E C R M} {k k' : Cfg σ μ E C R}
    (hw : k.WaitsOk ([] : List (Tid × Fault ε))) (h : ∀ x, Cfg.Agrees p k k' x) :
    k'.WaitsOk ([] : List (Tid × Fault ε)) :=
  Cfg.WaitsOk.agree (s := (k, [])) (s' := (k', [])) hw fun x => ⟨h x, fun _ => Iff.rfl⟩

/-- **The pool's moves without a fault, as a system local in threads and keys**, for a program
that reads the memory at the keys its events name: states are configurations keeping to the
waits. -/
def keySys (p : Prog σ μ ε E C R M) (po : POrc) {K H : Type} {ekey : E → K → Bool}
    {mkey : M → K → Bool} {view : μ → K → H} (hK : p.KeyBlind ekey mkey view) :
    BlockSys (Cfg σ μ E C R) (Tid × List (Ev E M)) (Tid ⊕ K) where
  step k mv k' := MoveOk p po k mv.1 mv.2 k'
  touch := keyTouch ekey mkey
  agree := KAgree p view
  inv k := k.WaitsOk ([] : List (Tid × Fault ε))
  agree_refl k x := KAgree.refl p view k x
  agree_symm h := KAgree.symm h
  agree_trans h₁ h₂ := KAgree.trans h₁ h₂
  inv_step hw h := MoveOk.waitsOk hK.cond hw h
  inv_agree hw h := hw.of_agrees fun x => h (.inl x)
  frame := by
    intro k k' mv h x hx
    cases x with
    | inl t =>
      exact MoveOk.frame h t fun ht => by
        rw [show keyTouch ekey mkey (.inl t) mv = true from blockAbout_iff.mpr ht] at hx; cases hx
    | inr κ => exact move_key_frame hK h κ hx
  loc := by
    intro k k₁ k' mv hw h hag
    obtain ⟨k₁', hs', hag', hv'⟩ := move_key_local hK h
      (fun t ht => hag (.inl t) (blockAbout_iff.mpr ht)) (fun κ hκ => hag (.inr κ) hκ)
      (fun th q c hth hst => (hw mv.1 th hth).1 q c hst fun _ h => by cases h)
    refine ⟨k₁', hs', fun x hx => ?_⟩
    cases x with
    | inl t => exact hag' t (blockAbout_iff.mp hx)
    | inr κ => exact hv' κ hx

/-- **The moves of a run without a fault are a run of the keyed system.** -/
theorem ReachMoves.keyRuns {p : Prog σ μ ε E C R M} {K H : Type} {ekey : E → K → Bool}
    {mkey : M → K → Bool} {view : μ → K → H} (hK : p.KeyBlind ekey mkey view) {po : POrc}
    {k₀ k : Cfg σ μ E C R} {ms : List (Tid × List (Ev E M))} (h : ReachMoves p po k₀ ms k) :
    (keySys p po hK).Runs k₀ ms k := by
  induction h with
  | refl => exact .nil _
  | tail _ hs ih => exact ih.append (.cons hs (.nil _))

/-- **A run of the keyed system continues a run without a fault.** -/
theorem keySys_reach {p : Prog σ μ ε E C R M} {K H : Type} {ekey : E → K → Bool}
    {mkey : M → K → Bool} {view : μ → K → H} {hK : p.KeyBlind ekey mkey view} {po : POrc}
    {k₀ k k' : Cfg σ μ E C R} {ms : List (Tid × List (Ev E M))}
    (h : (keySys p po hK).Runs k ms k') :
    ∀ {L₀ : List (Ev E M)}, Reach p po k₀ L₀ k → Reach p po k₀ (L₀ ++ logOf ms) k' := by
  induction h with
  | nil => intro L₀ h; simpa using h
  | cons hs _ ih =>
    intro L₀ h₀
    rw [logOf_cons, ← List.append_assoc]
    exact ih (.tail h₀ hs)

/-- **A run that ends at its fault is closed under re-orderings of the moves before the fault that
keep each thread's and each key's order**, the fault replayed last, for a program that reads the
memory at the keys its events name but where it fails, from a configuration that keeps to the
waits: the re-ordered moves reach a configuration that agrees with the run's on every thread and at
every key (`BlockSys.reorder`), from which the faulting move is made alike (`move_key_last`). -/
theorem keyClosed {p : Prog σ μ ε E C R M} {K H : Type} {ekey : E → K → Bool}
    {mkey : M → K → Bool} {view : μ → K → H} (hK : p.KeyBlind ekey mkey view) {po : POrc}
    {k₀ k k₁ : Cfg σ μ E C R} (hw : k₀.WaitsOk ([] : List (Tid × Fault ε)))
    {ms : List (Tid × List (Ev E M))} {i : Tid} {l : List (Ev E M)} {f : Fault ε}
    (hr : ReachMoves p po k₀ ms k) (he : MoveFault p po k i l f k₁)
    (ms' : List (Tid × List (Ev E M)))
    (hs : SameProj (keyTouch ekey mkey) ms ms') : PostUB.FaultRun .stop p po k₀ (logOf ms' ++ l) i f := by
  have hms := hr.keyRuns hK
  obtain ⟨t, ht, e⟩ := BlockSys.reorder (fun mv => .inl mv.1) (fun mv => blockAbout_self mv) ms'
    hw hms hs
  have hwk : k.WaitsOk ([] : List (Tid × Fault ε)) := hms.inv hw
  obtain ⟨t₁, he'⟩ := move_key_last hK he (fun x => e (.inl x)) (fun κ => e (.inr κ))
    (fun th q c hth hst => (hwk i th hth).1 q c hst fun _ h => by cases h)
  have hr' := keySys_reach ht (k₀ := k₀) (L₀ := []) (.refl _)
  rw [List.nil_append] at hr'
  exact ⟨_, t, l, t₁, hr', he', rfl⟩

/-- **A report under one model by truncation is a report under another**, for a program that reads
the memory at the keys its events name but where it fails, when every accepted log of the moves of
a run that ends at its first fault (`StopMoves`) has a re-ordering of the moves before the fault
keeping each thread's and each key's order, the fault last, that the other model accepts. -/
theorem PostUB.Reports.of_keyBlocks {p : Prog σ μ ε E C R M} {K H : Type} {ekey : E → K → Bool}
    {mkey : M → K → Bool} {view : μ → K → H} (hK : p.KeyBlind ekey mkey view) {po : POrc}
    {k₀ : Cfg σ μ E C R} (hw : k₀.WaitsOk ([] : List (Tid × Fault ε)))
    {Mdl Mdl' : RunModel (Ev E M)}
    (hM : ∀ ms mv, StopMoves p po k₀ (ms ++ [mv]) → Mdl (.fin (logOf (ms ++ [mv]))) →
      ∃ ms', SameProj (keyTouch ekey mkey) ms ms' ∧ Mdl' (.fin (logOf (ms' ++ [mv]))))
    (h : PostUB.Reports (ε := ε) .stop Mdl p po k₀) : PostUB.Reports (ε := ε) .stop Mdl' p po k₀ := by
  obtain ⟨L, i, f, hk, ⟨l, k, l', k₁, hr, he, rfl⟩, hm⟩ := h
  obtain ⟨ms, hms, rfl⟩ := hr.moves
  obtain ⟨ms', hs, hm'⟩ := hM ms (i, l') ⟨ms, k, k₁, i, l', f, hms, hk, he, rfl⟩ (by simpa using hm)
  exact ⟨_, i, f, hk, keyClosed hK hw hms he ms' hs, by simpa using hm'⟩

/-! ## Choices drawn again at another oracle

A step may draw a choice from the shared memory beyond the keys its events name (a memory that picks
a read's value from the latest write in log order, or numbers a write by the log's length): a fixed
oracle then draws differently after a re-ordering. The runs are still closed under re-orderings at
**re-labelled oracles** (docs: pool, "Re-labelled oracles") when each outcome of a step from
one memory is drawn at some oracle from any memory that agrees with it at the keys the step's events
name, and each error at some oracle from any memory that agrees with it at every key: a choice may
depend on anything, as long as it can be drawn again. Each move of the re-ordered run then runs at
its own pool oracle (`MultiRuns`, `relClosedOn`); the instance makes them one (`Prog.Assembles`: a
thread reads each index of its oracle once, so the indices its moves read can be given the answers
they drew; `PostUB.Reports.of_relabelOn`). A program that reads the memory only at the keys its events name
draws the same choices at the same oracle (`Prog.KeyBlind.keyRelabelOn`, `keyClosed`).

**On the controls a predicate admits** (`Prog.KeyRelabelOn`, as `Prog.TickLocalOn`): a control may
carry a predicate its step blocks on, and a program whose controls may carry any predicate has a
non-constant one, which no step from an admitted control need create. The conditions are asked of
the admitted controls, the steps from those ending at admitted controls (`Prog.RedrawOn` for the
draws); the moves of the re-ordered run are moves of threads whose controls are admitted
(`relSysOn`), from a start whose controls are (`relClosedOn`, `PostUB.Reports.of_relabelOn`). Every
control admitted (`fun _ => True`) is the plain case. Asked of every control, the conditions are
`Prog.KeyRelabel`, which such a program fails. -/

/-- **A program whose steps draw their choices again at another oracle, from every control**: from
two memories that agree at the keys a step's own and memory events name, the outcome of a step
without an error from the first is drawn from the second at some oracle (`step`), and it leaves the
memory's parts at the other keys as they were (`frame`); from two memories that agree at every key,
a step's error from the first is drawn from the second at some oracle (`fail`); a step blocks only
on constant predicates (`cond`). The results are stated for `Prog.KeyRelabelOn`, which asks the
same of the admitted controls; a program whose controls may carry any predicate to block on fails
this form (`cond`). -/
structure Prog.KeyRelabel (p : Prog σ μ ε E C R M) {K H : Type} (ekey : E → K → Bool)
    (mkey : M → K → Bool) (view : μ → K → H) : Prop where
  /-- a step's outcome without an error is drawn again, at some oracle, from a memory agreeing at
  its keys -/
  step : ∀ (i : Tid) (c : C) (o : Orc) (s : σ) (m m' : μ) (l : List E) (nx : Next σ μ C R)
      (s₁ : σ),
    (p.step i c).run o (p.L.set m s) = .ret l (.ok nx, s₁) →
    (∀ κ, Named ekey mkey l (p.ext m (p.L.get s₁)) κ → view m κ = view m' κ) →
    ∃ o' r' s₁', (p.step i c).run o' (p.L.set m' s) = .ret l (r', s₁') ∧ p.REqv (.ok nx) r' ∧
      p.SEq s₁ s₁' ∧ p.ext m (p.L.get s₁) = p.ext m' (p.L.get s₁') ∧
      ∀ κ, Named ekey mkey l (p.ext m (p.L.get s₁)) κ → view (p.L.get s₁) κ = view (p.L.get s₁') κ
  /-- a step's error is drawn again, at some oracle, from a memory agreeing at every key -/
  fail : ∀ (i : Tid) (c : C) (o : Orc) (s : σ) (m m' : μ) (l : List E) (e : ε) (s₁ : σ),
    (p.step i c).run o (p.L.set m s) = .ret l (.error e, s₁) → (∀ κ, view m κ = view m' κ) →
    ∃ o' s₁', (p.step i c).run o' (p.L.set m' s) = .ret l (.error e, s₁') ∧ p.SEq s₁ s₁' ∧
      p.ext m (p.L.get s₁) = p.ext m' (p.L.get s₁')
  /-- a step without an error leaves the memory's parts at the other keys as they were -/
  frame : ∀ (i : Tid) (c : C) (o : Orc) (s : σ) (m : μ) (l : List E) (nx : Next σ μ C R)
      (s₁ : σ),
    (p.step i c).run o (p.L.set m s) = .ret l (.ok nx, s₁) →
    ∀ κ, ¬ Named ekey mkey l (p.ext m (p.L.get s₁)) κ → view (p.L.get s₁) κ = view m κ
  /-- a step blocks only on constant predicates -/
  cond : ∀ (i : Tid) (c : C) (o : Orc) (s : σ) (l : List E) (q : μ → Bool) (c' : C) (s₁ : σ),
    (p.step i c).run o s = .ret l (.ok (.block (.cond q c')), s₁) → ∀ m m', q m = q m'

/-- **A program whose steps from the controls `ok` admits draw their choices again**: `step`,
`fail` and `frame` of `Prog.KeyRelabel` asked of those controls only. From an admitted control, a
step's outcome without an error is drawn again from a memory agreeing at its keys (`step`), its
error from one agreeing at every key (`fail`), and it leaves the other keys' parts as they were
(`frame`). -/
structure Prog.RedrawOn (p : Prog σ μ ε E C R M) {K H : Type} (ekey : E → K → Bool)
    (mkey : M → K → Bool) (view : μ → K → H) (ok : C → Prop) : Prop where
  /-- from an admitted control, a step's outcome without an error is drawn again, at some oracle,
  from a memory agreeing at its keys -/
  step : ∀ (i : Tid) (c : C) (o : Orc) (s : σ) (m m' : μ) (l : List E) (nx : Next σ μ C R)
      (s₁ : σ), ok c →
    (p.step i c).run o (p.L.set m s) = .ret l (.ok nx, s₁) →
    (∀ κ, Named ekey mkey l (p.ext m (p.L.get s₁)) κ → view m κ = view m' κ) →
    ∃ o' r' s₁', (p.step i c).run o' (p.L.set m' s) = .ret l (r', s₁') ∧ p.REqv (.ok nx) r' ∧
      p.SEq s₁ s₁' ∧ p.ext m (p.L.get s₁) = p.ext m' (p.L.get s₁') ∧
      ∀ κ, Named ekey mkey l (p.ext m (p.L.get s₁)) κ → view (p.L.get s₁) κ = view (p.L.get s₁') κ
  /-- from an admitted control, a step's error is drawn again, at some oracle, from a memory
  agreeing at every key -/
  fail : ∀ (i : Tid) (c : C) (o : Orc) (s : σ) (m m' : μ) (l : List E) (e : ε) (s₁ : σ), ok c →
    (p.step i c).run o (p.L.set m s) = .ret l (.error e, s₁) → (∀ κ, view m κ = view m' κ) →
    ∃ o' s₁', (p.step i c).run o' (p.L.set m' s) = .ret l (.error e, s₁') ∧ p.SEq s₁ s₁' ∧
      p.ext m (p.L.get s₁) = p.ext m' (p.L.get s₁')
  /-- from an admitted control, a step without an error leaves the memory's parts at the other keys
  as they were -/
  frame : ∀ (i : Tid) (c : C) (o : Orc) (s : σ) (m : μ) (l : List E) (nx : Next σ μ C R)
      (s₁ : σ), ok c →
    (p.step i c).run o (p.L.set m s) = .ret l (.ok nx, s₁) →
    ∀ κ, ¬ Named ekey mkey l (p.ext m (p.L.get s₁)) κ → view (p.L.get s₁) κ = view m κ

/-- **A program whose steps from the controls `ok` admits draw their choices again**
(`Prog.KeyRelabel` asked of those controls only): they draw their outcomes again
(`Prog.RedrawOn`), block only on constant predicates (`cond`), and end at admitted controls
(`close`). A program whose controls may carry any predicate to block on (a wait's) has controls
`cond` fails on, which its runs need not reach. -/
structure Prog.KeyRelabelOn (p : Prog σ μ ε E C R M) {K H : Type} (ekey : E → K → Bool)
    (mkey : M → K → Bool) (view : μ → K → H) (ok : C → Prop) : Prop
    extends p.RedrawOn ekey mkey view ok where
  /-- from an admitted control, a step blocks only on constant predicates -/
  cond : ∀ (i : Tid) (c : C) (o : Orc) (s : σ) (l : List E) (q : μ → Bool) (c' : C) (s₁ : σ),
    ok c → (p.step i c).run o s = .ret l (.ok (.block (.cond q c')), s₁) → ∀ m m', q m = q m'
  /-- a step from an admitted control ends at admitted controls -/
  close : ∀ (i : Tid) (c : C) (o : Orc) (s : σ) (l : List E) (nx : Next σ μ C R) (s₁ : σ),
    ok c → (p.step i c).run o s = .ret l (.ok nx, s₁) → nx.CtlOk ok

/-- **Reading the memory only at the keys its events name, a step draws the same choices at the
same oracle**, from every control. -/
theorem Prog.KeyBlind.keyRelabelOn {p : Prog σ μ ε E C R M} {K H : Type} {ekey : E → K → Bool}
    {mkey : M → K → Bool} {view : μ → K → H} (hK : p.KeyBlind ekey mkey view) :
    p.KeyRelabelOn ekey mkey view fun _ => True where
  step i c o s m m' l nx s₁ _ h hv := ⟨o, hK.step i c o s m m' l nx s₁ h hv⟩
  fail i c o s m m' l e s₁ _ h hv := ⟨o, hK.fail i c o s m m' l e s₁ h hv⟩
  frame i c o s m l nx s₁ _ := hK.frame i c o s m l nx s₁
  cond i c o s l q c' s₁ _ := hK.cond i c o s l q c' s₁
  close _ _ _ _ _ nx _ _ _ := Next.ctlOk_true nx

/-- **A move without a fault of a thread whose controls are admitted, for a program whose steps from
them draw their choices again**, is made from a configuration that agrees at the threads and keys
it touches, at the pool oracle with the moving thread's oracle re-labelled, and ends alike there. -/
theorem move_relabel_local_on {p : Prog σ μ ε E C R M} {K H : Type} {ekey : E → K → Bool}
    {mkey : M → K → Bool} {view : μ → K → H} {ok : C → Prop}
    (hR : p.KeyRelabelOn ekey mkey view ok) {po : POrc} {k k' k₁ : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} (hk : k.CtlOkAt ok i) (h : MoveOk p po k i l k₁)
    (hag : ∀ t, Touches i l t → Cfg.Agrees p k k' t)
    (hv : ∀ κ, keysOf ekey mkey l κ = true → view k.mem κ = view k'.mem κ)
    (hc : ∀ th q c, k.get i = some th → th.status = .blocked (.cond q c) → ∀ m m', q m = q m') :
    ∃ po' k₁', MoveOk p po' k' i l k₁' ∧ (∀ t, Touches i l t → Cfg.Agrees p k₁ k₁' t) ∧
      ∀ κ, keysOf ekey mkey l κ = true → view k₁.mem κ = view k₁'.mem κ := by
  have h' : move p po k i = some (.ret l (.ok (), k₁)) := h
  have key : ∀ (po' : POrc) (k₁' : Cfg σ μ E C R), move p po' k' i = some (.ret l (.ok (), k₁')) →
      (∀ t, Touches i l t → Cfg.Agrees p k₁ k₁' t) →
      ((k₁.mem = k.mem ∧ k₁'.mem = k'.mem) ∨
        ∀ κ, keysOf ekey mkey l κ = true → view k₁.mem κ = view k₁'.mem κ) →
      ∃ po' k₁', MoveOk p po' k' i l k₁' ∧ (∀ t, Touches i l t → Cfg.Agrees p k₁ k₁' t) ∧
        ∀ κ, keysOf ekey mkey l κ = true → view k₁.mem κ = view k₁'.mem κ := by
    intro po' k₁' h1 h2 h3
    refine ⟨po', k₁', h1, h2, fun κ hκ => ?_⟩
    rcases h3 with ⟨e1, e2⟩ | h3
    · rw [e1, e2]; exact hv κ hκ
    · exact h3 κ hκ
  by_cases hs : ∃ th c l₀ r s₁, k.get i = some th ∧ th.status = .run c ∧
      (p.step i c).run (po.thr i) (k.stateOf p th) = .ret l₀ (r, s₁) ∧
      k.answer p i th l₀ (r, s₁) = .ret l (.ok (), k₁)
  · -- a step: draw its choices again from `k'`
    obtain ⟨th, c, l₀, r, s₁, hth, hst, hr, ha⟩ := hs
    obtain ⟨nx, rfl⟩ := Cfg.answer_ok ha
    have hi := (hag i (touches_self i l)).1
    rw [hth] at hi
    obtain ⟨th', hth', he⟩ := hi.some_left
    obtain ⟨o', r', s₁', hr', hrr, hss, hxx, hvv⟩ :=
      hR.step i c (po.thr i) th.st k.mem k'.mem l₀ nx s₁ (hk.run hth hst) hr
        fun κ hκ => hv κ ((Cfg.answer_keys ekey mkey ha κ).mpr hκ)
    obtain ⟨k₁', h1, h2, h3⟩ := move_local_of (po' := po.setThr i o')
      (fun m m' => ∀ κ, keysOf ekey mkey l κ = true → view m κ = view m' κ)
      (fun th₀ th₀' c₀ l₀' r₀ s₀ hth₀ hth₀' _ hst₀ hr₀ _ => by
        rw [hth] at hth₀; cases hth₀
        rw [hth'] at hth₀'; cases hth₀'
        rw [hst] at hst₀; cases hst₀
        rw [hr] at hr₀; cases hr₀
        refine ⟨r', s₁', ?_, hrr, hss, hxx, fun κ hκ =>
          hvv κ ((Cfg.answer_keys ekey mkey ha κ).mp hκ)⟩
        rw [POrc.setThr_thr, show k'.stateOf p th' = p.L.set k'.mem th.st from (he.st k'.mem).symm]
        exact hr') h' hag hc
    exact key _ k₁' h1 h2 h3
  · -- not a step: the move reads no oracle
    obtain ⟨k₁', h1, h2, h3⟩ := move_local_of (po' := po) (fun _ _ => False)
      (fun th₀ _ c₀ l₀' r₀ s₀ hth₀ _ _ hst₀ hr₀ ha₀ =>
        absurd ⟨th₀, c₀, l₀', r₀, s₀, hth₀, hst₀, hr₀, ha₀⟩ hs) h' hag hc
    exact key _ k₁' h1 h2 (h3.elim .inl fun h => h.elim)

/-- **A faulting move of a thread whose controls are admitted, for a program whose steps from them
draw their choices again**, is made, at some pool oracle, from a configuration that agrees with its
own on every thread and at every key. -/
theorem move_relabel_last_on {p : Prog σ μ ε E C R M} {K H : Type} {ekey : E → K → Bool}
    {mkey : M → K → Bool} {view : μ → K → H} {ok : C → Prop}
    (hR : p.KeyRelabelOn ekey mkey view ok) {po : POrc} {k k' k₁ : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} {f : Fault ε} (hk : k.CtlOkAt ok i) (h : MoveFault p po k i l f k₁)
    (hag : ∀ t, Cfg.Agrees p k k' t) (hv : ∀ κ, view k.mem κ = view k'.mem κ)
    (hc : ∀ th q c, k.get i = some th → th.status = .blocked (.cond q c) → ∀ m m', q m = q m') :
    ∃ po' k₁', MoveFault p po' k' i l f k₁' := by
  have h' : move p po k i = some (.ret l (.error f, k₁)) := h
  by_cases hs : ∃ th c l₀ r s₁, k.get i = some th ∧ th.status = .run c ∧
      (p.step i c).run (po.thr i) (k.stateOf p th) = .ret l₀ (r, s₁) ∧
      k.answer p i th l₀ (r, s₁) = .ret l (.error f, k₁)
  · -- a step: draw its outcome again from `k'`
    obtain ⟨th, c, l₀, r, s₁, hth, hst, hr, -⟩ := hs
    have hi := (hag i).1
    rw [hth] at hi
    obtain ⟨th', hth', he⟩ := hi.some_left
    have hok := hk.run hth hst
    obtain ⟨o', r', s₁', hr', hrr, hss, hxx⟩ : ∃ o' r' s₁',
        (p.step i c).run o' (p.L.set k'.mem th.st) = .ret l₀ (r', s₁') ∧ p.REqv r r' ∧
          p.SEq s₁ s₁' ∧ p.ext k.mem (p.L.get s₁) = p.ext k'.mem (p.L.get s₁') := by
      cases r with
      | ok nx =>
        obtain ⟨o', r', s₁', hr', hrr, hss, hxx, -⟩ :=
          hR.step i c (po.thr i) th.st k.mem k'.mem l₀ nx s₁ hok hr fun κ _ => hv κ
        exact ⟨o', r', s₁', hr', hrr, hss, hxx⟩
      | error e =>
        obtain ⟨o', s₁', hr', hss, hxx⟩ :=
          hR.fail i c (po.thr i) th.st k.mem k'.mem l₀ e s₁ hok hr hv
        exact ⟨o', .error e, s₁', hr', Prog.REqv.refl _ _, hss, hxx⟩
    obtain ⟨k₁', h1, -⟩ := move_local_of (po' := po.setThr i o') (fun _ _ => True)
      (fun th₀ th₀' c₀ l₀' r₀ s₀ hth₀ hth₀' _ hst₀ hr₀ _ => by
        rw [hth] at hth₀; cases hth₀
        rw [hth'] at hth₀'; cases hth₀'
        rw [hst] at hst₀; cases hst₀
        rw [hr] at hr₀; cases hr₀
        refine ⟨r', s₁', ?_, hrr, hss, hxx, trivial⟩
        rw [POrc.setThr_thr, show k'.stateOf p th' = p.L.set k'.mem th.st from (he.st k'.mem).symm]
        exact hr') h' (fun t _ => hag t) hc
    exact ⟨_, k₁', h1⟩
  · -- not a step: the move reads no oracle
    obtain ⟨k₁', h1, -⟩ := move_local_of (po' := po) (fun _ _ => False)
      (fun th₀ _ c₀ l₀' r₀ s₀ hth₀ _ _ hst₀ hr₀ ha₀ =>
        absurd ⟨th₀, c₀, l₀', r₀, s₀, hth₀, hst₀, hr₀, ha₀⟩ hs) h' (fun t _ => hag t) hc
    exact ⟨po, k₁', h1⟩

/-- **A sequence of moves without a fault, each at its own pool oracle.** -/
inductive MultiRuns (p : Prog σ μ ε E C R M) :
    Cfg σ μ E C R → List (Tid × List (Ev E M)) → Cfg σ μ E C R → Prop where
  /-- no move -/
  | nil (k : Cfg σ μ E C R) : MultiRuns p k [] k
  /-- a move at the pool oracle `po`, then more -/
  | cons {k k₁ k₂ : Cfg σ μ E C R} {a : Tid × List (Ev E M)} {as : List (Tid × List (Ev E M))}
      (po : POrc) : MoveOk p po k a.1 a.2 k₁ → MultiRuns p k₁ as k₂ → MultiRuns p k (a :: as) k₂

/-- **The pool's moves without a fault, each at its own pool oracle, as a system local in threads
and keys**, for a program whose steps from the controls `ok` admits draw their choices again: a move
is one of a thread whose controls are admitted, and the states keep to the waits and admit every
thread's controls. -/
def relSysOn (p : Prog σ μ ε E C R M) {K H : Type} {ekey : E → K → Bool} {mkey : M → K → Bool}
    {view : μ → K → H} {ok : C → Prop} (hR : p.KeyRelabelOn ekey mkey view ok) :
    BlockSys (Cfg σ μ E C R) (Tid × List (Ev E M)) (Tid ⊕ K) where
  step k a k' := k.CtlOkAt ok a.1 ∧ ∃ po, MoveOk p po k a.1 a.2 k'
  touch := keyTouch ekey mkey
  agree := KAgree p view
  inv k := k.WaitsOk ([] : List (Tid × Fault ε)) ∧ k.CtlOk ok
  agree_refl k x := KAgree.refl p view k x
  agree_symm h := KAgree.symm h
  agree_trans h₁ h₂ := KAgree.trans h₁ h₂
  inv_step := by
    rintro k k' a ⟨hw, hk⟩ ⟨hi, po, h⟩
    exact ⟨MoveOk.waitsOk_on hR.cond hi hw h, h.cases.ctlOk_of hR.close hk⟩
  inv_agree := by
    rintro k k' ⟨hw, hk⟩ h
    exact ⟨hw.of_agrees fun x => h (.inl x), hk.of_agrees fun x => h (.inl x)⟩
  frame := by
    rintro k k' mv ⟨hi, po, h⟩ x hx
    cases x with
    | inl t =>
      exact MoveOk.frame h t fun ht => by
        rw [show keyTouch ekey mkey (.inl t) mv = true from blockAbout_iff.mpr ht] at hx; cases hx
    | inr κ => exact move_key_frame_on hR.frame hi h κ hx
  loc := by
    rintro k k₁ k' mv ⟨hw, -⟩ ⟨hi, po, h⟩ hag
    have hag₀ : ∀ t, Touches mv.1 mv.2 t → Cfg.Agrees p k k' t :=
      fun t ht => hag (.inl t) (blockAbout_iff.mpr ht)
    obtain ⟨po', k₁', hs', hag', hv'⟩ := move_relabel_local_on hR hi h hag₀
      (fun κ hκ => hag (.inr κ) hκ)
      (fun th q c hth hst => (hw mv.1 th hth).1 q c hst fun _ h => by cases h)
    refine ⟨k₁', ⟨hi.of_agrees (hag₀ mv.1 (touches_self _ _)), po', hs'⟩, fun x hx => ?_⟩
    cases x with
    | inl t => exact hag' t (blockAbout_iff.mp hx)
    | inr κ => exact hv' κ hx

theorem relSysOn_runs_multi {p : Prog σ μ ε E C R M} {K H : Type} {ekey : E → K → Bool}
    {mkey : M → K → Bool} {view : μ → K → H} {ok : C → Prop}
    {hR : p.KeyRelabelOn ekey mkey view ok} {k t : Cfg σ μ E C R}
    {ms : List (Tid × List (Ev E M))} (h : (relSysOn p hR).Runs k ms t) : MultiRuns p k ms t := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih => obtain ⟨-, po, hs⟩ := hs; exact .cons po hs ih

/-- The moves of a run without a fault from admitted controls are a run of the re-labelled
system. -/
theorem ReachMoves.relRunsOn {p : Prog σ μ ε E C R M} {K H : Type} {ekey : E → K → Bool}
    {mkey : M → K → Bool} {view : μ → K → H} {ok : C → Prop}
    (hR : p.KeyRelabelOn ekey mkey view ok) {po : POrc} {k₀ k : Cfg σ μ E C R}
    {ms : List (Tid × List (Ev E M))} (hk₀ : k₀.CtlOk ok) (h : ReachMoves p po k₀ ms k) :
    (relSysOn p hR).Runs k₀ ms k := by
  induction h with
  | refl => exact .nil _
  | tail hr hs ih =>
    exact ih.append (.cons ⟨(hr.ctlOk_of hR.close hk₀).ctlOkAt _, _, hs⟩ (.nil _))

/-- **A run that ends at its fault, from a start whose controls are admitted, is closed under
re-orderings of the moves before the fault that keep each thread's and each key's order, at
re-labelled oracles**, the fault replayed last, for a program whose steps from the admitted controls
draw their choices again, from a configuration that keeps to the waits: the re-ordered moves are
moves each at its own oracle, and the faulting move is made at some oracle from the configuration
they reach. -/
theorem relClosedOn {p : Prog σ μ ε E C R M} {K H : Type} {ekey : E → K → Bool}
    {mkey : M → K → Bool} {view : μ → K → H} {ok : C → Prop}
    (hR : p.KeyRelabelOn ekey mkey view ok) {po : POrc} {k₀ k k₁ : Cfg σ μ E C R}
    (hk₀ : k₀.CtlOk ok) (hw : k₀.WaitsOk ([] : List (Tid × Fault ε)))
    {ms : List (Tid × List (Ev E M))} {i : Tid} {l : List (Ev E M)} {f : Fault ε}
    (hr : ReachMoves p po k₀ ms k) (he : MoveFault p po k i l f k₁)
    (ms' : List (Tid × List (Ev E M)))
    (hs : SameProj (keyTouch ekey mkey) ms ms') :
    ∃ (t t₁ : Cfg σ μ E C R) (po' : POrc), MultiRuns p k₀ ms' t ∧ MoveFault p po' t i l f t₁ := by
  have hms := hr.relRunsOn hR hk₀
  have hi₀ : (relSysOn p hR).inv k₀ := ⟨hw, hk₀⟩
  obtain ⟨t, ht, e⟩ := BlockSys.reorder (fun mv => .inl mv.1) (fun mv => blockAbout_self mv) ms'
    hi₀ hms hs
  have hwk : k.WaitsOk ([] : List (Tid × Fault ε)) ∧ k.CtlOk ok := hms.inv hi₀
  obtain ⟨po', t₁, he'⟩ := move_relabel_last_on hR (hwk.2.ctlOkAt i) he (fun x => e (.inl x))
    (fun κ => e (.inr κ)) (fun th q c hth hst => (hwk.1 i th hth).1 q c hst fun _ h => by cases h)
  exact ⟨t, t₁, po', relSysOn_runs_multi ht, he'⟩

/-- **Moves each at its own pool oracle, then a fault at its own, make a run that ends at that
fault at one oracle**: the instance's obligation for re-labelled oracles. A program whose threads
read each index of their own oracle once along a run meets it (`Prog.TickLocal.assembles`): the
indices its moves read can be given the answers they drew. -/
def Prog.Assembles (p : Prog σ μ ε E C R M) (k₀ : Cfg σ μ E C R) : Prop :=
  ∀ (ms : List (Tid × List (Ev E M))) (k k₁ : Cfg σ μ E C R) (po₁ : POrc) (i : Tid)
    (l : List (Ev E M)) (f : Fault ε), MultiRuns p k₀ ms k → MoveFault p po₁ k i l f k₁ →
    ∃ po, PostUB.FaultRun .stop p po k₀ (logOf ms ++ l) i f

/-- **A report by truncation is a report by truncation at a re-labelled oracle**, for a program
whose steps from the controls `ok` admits draw their choices again and whose per-move oracles
assemble, from a start whose controls are admitted, when every accepted log of the moves of a run
that ends at its first fault has a re-ordering of the moves before the fault keeping each thread's
and each key's order, the fault last, that the other model accepts. -/
theorem PostUB.Reports.of_relabelOn {p : Prog σ μ ε E C R M} {K H : Type} {ekey : E → K → Bool}
    {mkey : M → K → Bool} {view : μ → K → H} {ok : C → Prop}
    (hR : p.KeyRelabelOn ekey mkey view ok) {po : POrc} {k₀ : Cfg σ μ E C R} (hk₀ : k₀.CtlOk ok)
    (hw : k₀.WaitsOk ([] : List (Tid × Fault ε))) (hA : p.Assembles k₀)
    {Mdl Mdl' : RunModel (Ev E M)}
    (hM : ∀ ms mv, StopMoves p po k₀ (ms ++ [mv]) → Mdl (.fin (logOf (ms ++ [mv]))) →
      ∃ ms', SameProj (keyTouch ekey mkey) ms ms' ∧ Mdl' (.fin (logOf (ms' ++ [mv]))))
    (h : PostUB.Reports (ε := ε) .stop Mdl p po k₀) : ∃ po', PostUB.Reports (ε := ε) .stop Mdl' p po' k₀ := by
  obtain ⟨L, i, f, hk, ⟨l, k, l', k₁, hr, he, rfl⟩, hm⟩ := h
  obtain ⟨ms, hms, rfl⟩ := hr.moves
  obtain ⟨ms', hs, hm'⟩ := hM ms (i, l') ⟨ms, k, k₁, i, l', f, hms, hk, he, rfl⟩ (by simpa using hm)
  obtain ⟨t, t₁, po₁, ht, he'⟩ := relClosedOn hR hk₀ hw hms he ms' hs
  obtain ⟨po', hf⟩ := hA ms' t t₁ po₁ i l' f ht he'
  exact ⟨po', _, i, f, hk, hf, by simpa using hm'⟩

/-! ## Oracles read at a thread's own counters assemble

A thread that reads its oracle at counters in its own language state reads each index in at most
one step of a run (`Prog.TickLocal`, `move_window`; docs: pool, "Oracles read at a thread's
own counters"). The per-move oracles of a re-ordered run then make one:
at the indices less than a thread's counters, the oracle its earlier moves read; from them on, the
one its next move reads (`POrc.splice`). So such a program assembles from every start
(`Prog.TickLocal.assembles`), and on the controls a predicate admits from a start whose controls
are admitted (`Prog.TickLocalOn.assembles`): the obligation `PostUB.Reports.of_relabelOn` leaves to the
instance. -/

/-- **Moves each at its own pool oracle, after a run at one oracle, make a run at one oracle**,
for a program whose threads read their oracles at counters of their own: each move in turn, at the
oracle spliced at the counters the threads have before it (`POrc.splice`). -/
theorem MultiRuns.assemble {p : Prog σ μ ε E C R M} {tk : σ → Ticks} (hT : p.TickLocal tk)
    {k k₂ : Cfg σ μ E C R} {ms : List (Tid × List (Ev E M))} (h : MultiRuns p k ms k₂) :
    ∀ {po₀ : POrc} {k₀ : Cfg σ μ E C R} {ms₀ : List (Tid × List (Ev E M))},
      ReachMoves p po₀ k₀ ms₀ k → ∃ po, ReachMoves p po k₀ (ms₀ ++ ms) k₂ := by
  induction h with
  | nil => intro po₀ _ _ hr; exact ⟨po₀, by simpa using hr⟩
  | cons po hs _ ih =>
    intro po₀ k₀ ms₀ hr
    have hr' := hr.orcBelow hT (po' := POrc.splice (Cfg.ticksOf tk _) po₀ po)
      fun t kd n hn => (Orc.splice_lt hn).symm
    have hs' := move_window hT hs (po' := POrc.splice (Cfg.ticksOf tk _) po₀ po)
      fun kd n hn _ => (Orc.splice_ge hn).symm
    obtain ⟨po', h'⟩ := ih (hr'.tail hs')
    exact ⟨po', by simpa using h'⟩

/-- **A program whose threads read their oracles at counters of their own assembles**, from every
start (`Prog.Assembles`): the moves at their own oracles make a run at one (`MultiRuns.assemble`),
and the faulting move is made at that oracle spliced at the counters before it. -/
theorem Prog.TickLocal.assembles {p : Prog σ μ ε E C R M} {tk : σ → Ticks} (hT : p.TickLocal tk)
    (k₀ : Cfg σ μ E C R) : p.Assembles k₀ := by
  intro ms k k₁ po₁ i l f hm he
  obtain ⟨po, hr⟩ := hm.assemble hT (po₀ := po₁) (ReachMoves.refl k₀)
  rw [List.nil_append] at hr
  exact ⟨POrc.splice (Cfg.ticksOf tk k) po po₁, logOf ms, k, l, k₁,
    (hr.orcBelow hT fun t kd n hn => (Orc.splice_lt hn).symm).reach,
    move_window hT he fun kd n hn _ => (Orc.splice_ge hn).symm, rfl⟩

/-- **Moves each at its own pool oracle, after a run at one oracle from admitted controls, make a
run at one oracle** (`MultiRuns.assemble`). -/
theorem MultiRuns.assemble_on {p : Prog σ μ ε E C R M} {tk : σ → Ticks} {ok : C → Prop}
    (hT : p.TickLocalOn tk ok) {k k₂ : Cfg σ μ E C R} {ms : List (Tid × List (Ev E M))}
    (h : MultiRuns p k ms k₂) :
    ∀ {po₀ : POrc} {k₀ : Cfg σ μ E C R} {ms₀ : List (Tid × List (Ev E M))}, k₀.CtlOk ok →
      ReachMoves p po₀ k₀ ms₀ k → ∃ po, ReachMoves p po k₀ (ms₀ ++ ms) k₂ := by
  induction h with
  | nil => intro po₀ _ _ _ hr; exact ⟨po₀, by simpa using hr⟩
  | cons po hs _ ih =>
    intro po₀ k₀ ms₀ hk₀ hr
    have hk := hr.ctlOk hT hk₀
    have hr' := hr.orcBelow_on hT hk₀ (po' := POrc.splice (Cfg.ticksOf tk _) po₀ po)
      fun t kd n hn => (Orc.splice_lt hn).symm
    have hs' := move_window_on hT hk hs (po' := POrc.splice (Cfg.ticksOf tk _) po₀ po)
      fun kd n hn _ => (Orc.splice_ge hn).symm
    obtain ⟨po', h'⟩ := ih hk₀ (hr'.tail hs')
    exact ⟨po', by simpa using h'⟩

/-- **A program whose threads read their oracles at counters of their own on the controls `ok`
admits assembles from every start whose controls are admitted** (`Prog.TickLocal.assembles`). -/
theorem Prog.TickLocalOn.assembles {p : Prog σ μ ε E C R M} {tk : σ → Ticks} {ok : C → Prop}
    (hT : p.TickLocalOn tk ok) {k₀ : Cfg σ μ E C R} (hk₀ : k₀.CtlOk ok) : p.Assembles k₀ := by
  intro ms k k₁ po₁ i l f hm he
  obtain ⟨po, hr⟩ := hm.assemble_on hT (po₀ := po₁) hk₀ (ReachMoves.refl k₀)
  rw [List.nil_append] at hr
  have hk := hr.ctlOk hT hk₀
  exact ⟨POrc.splice (Cfg.ticksOf tk k) po po₁, logOf ms, k, l, k₁,
    (hr.orcBelow_on hT hk₀ fun t kd n hn => (Orc.splice_lt hn).symm).reach,
    move_window_on hT hk he fun kd n hn _ => (Orc.splice_ge hn).symm, rfl⟩

/-- **A report by truncation is a report by truncation at a re-labelled oracle**, for a program
whose steps draw their choices again on the controls `okR` admits and whose threads read their
oracles at counters of their own on the controls `okT` admits, from a start whose controls both
admit (`PostUB.Reports.of_relabelOn`, `Prog.TickLocalOn.assembles`). -/
theorem PostUB.Reports.of_relabel_ticksOn {p : Prog σ μ ε E C R M} {K H : Type} {ekey : E → K → Bool}
    {mkey : M → K → Bool} {view : μ → K → H} {okR : C → Prop}
    (hR : p.KeyRelabelOn ekey mkey view okR) {tk : σ → Ticks} {okT : C → Prop}
    (hT : p.TickLocalOn tk okT) {po : POrc} {k₀ : Cfg σ μ E C R} (hkR : k₀.CtlOk okR)
    (hkT : k₀.CtlOk okT) (hw : k₀.WaitsOk ([] : List (Tid × Fault ε)))
    {Mdl Mdl' : RunModel (Ev E M)}
    (hM : ∀ ms mv, StopMoves p po k₀ (ms ++ [mv]) → Mdl (.fin (logOf (ms ++ [mv]))) →
      ∃ ms', SameProj (keyTouch ekey mkey) ms ms' ∧ Mdl' (.fin (logOf (ms' ++ [mv]))))
    (h : PostUB.Reports (ε := ε) .stop Mdl p po k₀) : ∃ po', PostUB.Reports (ε := ε) .stop Mdl' p po' k₀ :=
  PostUB.Reports.of_relabelOn hR hkR hw (hT.assembles hkT) hM h

end FVM.Concurrency
