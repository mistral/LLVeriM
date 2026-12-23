import FVM.Libraries.Concurrency.Pool.Erase
import FVM.Libraries.Concurrency.Pool.LetterFirst

/-!
# A pool run transported along a projection

Two programs run the same code over different states: `q` over a larger language state `σ'` and
memory `μ'` (a memory that keeps a log beside the values, say), `p` over `σ` and `μ`, related by
projections `πσ : σ' → σ` and `πμ : μ' → μ` that agree with the lenses (`Prog.Proj`). When each
step of `q` that a run takes, projected, is `p`'s step (`Prog.StepProj`: the same events, the same
error or a corresponding end, `Next.Proj`), the run of `q` is a run of `p` from the projected start
(`Cfg.Proj`): the same moves of the same threads at the same oracle, its memory events dropped
(`eraseMem`), the same faults, and the configurations projected.

* `Wait.comapMem`, `Status.comapMem`: `p`'s wait read on `q`'s memory (a condition through `πμ`);
  `Next.Proj`, `Thr.Proj`, `Thrs.Proj`, `Cfg.Proj`: the step ends, threads and configurations of
  `q` and `p` that correspond.
* `Prog.Proj`: the lenses agree with the projections, and the fault kinds are the same.
* `skel`: a log's events other than its memory events, at any memory events' type.
* `Prog.StepProj q p πσ πμ i c o s`: `q`'s step of thread `i` at control `c`, oracle `o`, from
  state `s`, if it ends, ends as `p`'s from `πσ s` does.

**The theorems.** Corresponding configurations agree on what the pool reads of them: entries
(`Cfg.Proj.get`), barriers and rendezvous, pending joins, the stuck test (`Cfg.Proj.stuck`); and
every configuration a move builds keeps the correspondence (`Cfg.Proj.save`, `after`, `wake`,
`unblock`, `detachT`, `create`, `createRdv`, `setBar`, `setRdv`). So a wake-up
(`Cfg.Proj.resume`), a barrier or rendezvous move (`Cfg.Proj.barMove`, `rdvMove`) and a step
that `p`'s matches give the same outcome and events, memory events aside (`move_proj`). Along a
judged run (`ReachJ.proj`, `RunJ.proj`): every judged run of `q` whose running steps `p`'s match,
asked only at the moves the run takes (each with its whole events and its judged events, the log so
far with them a prefix of the run's), is one of `p` from the corresponding start
(`Cfg.Proj.init`), at the same oracle, with the same faults and the same events but memory
events; `q`'s faulting moves are judged with every reading, whose filters keep the events that are
not memory events (`skel_ubAlways`), and `p`'s keep all their events.
-/

namespace FVM.Concurrency

open FVM FVM.Memory

variable {σ σ' μ μ' ε E C R M M' : Type}

/-- **A pool event read without the memory events' type**: a memory event is dropped (`none`),
any other is kept, at the memory events' type `N`. -/
def PoolEv.noMem {N : Type} : PoolEv E M → Option (PoolEv E N)
  | .ev e => some (.ev e)
  | .mem _ => none
  | .spawn t kd => some (.spawn t kd)
  | .join t => some (.join t)
  | .badJoin t why => some (.badJoin t why)
  | .detach t => some (.detach t)
  | .newBar b => some (.newBar b)
  | .arrive b n kd a => some (.arrive b n kd a)
  | .leave b n d => some (.leave b n d)
  | .drop b n kd => some (.drop b n kd)
  | .badBar b why => some (.badBar b why)
  | .test b n m d => some (.test b n m d)
  | .free b => some (.free b)
  | .rdv r e => some (.rdv r e)

/-- **The events of a log other than its memory events**, read at the memory events' type `N`, so
that logs with memory events of two types compare. -/
def skel {N : Type} (L : List (Ev E M)) : List (Ev E N) :=
  L.filterMap fun e => e.2.noMem.map (e.1, ·)

/-- **`p`'s wait read on `q`'s memory**: a condition through `πμ`; the other waits read no
memory. -/
def Wait.comapMem (πμ : μ' → μ) : Wait μ C R → Wait μ' C R
  | .join t k => .join t k
  | .cond c k => .cond (c ∘ πμ) k
  | .bar r => .bar r
  | .detach t k => .detach t k

/-- **`p`'s status read on `q`'s memory** (`Wait.comapMem`). -/
def Status.comapMem (πμ : μ' → μ) : Status μ C R → Status μ' C R
  | .run c => .run c
  | .done r => .done r
  | .blocked w => .blocked (w.comapMem πμ)

/-- **A step end of `q` and one of `p` correspond**: the same control, result or wait, a spawn's
language state projected, a wait's condition read through `πμ`. -/
def Next.Proj (πσ : σ' → σ) (πμ : μ' → μ) : Next σ' μ' C R → Next σ μ C R → Prop
  | .cont c, nx => nx = .cont c
  | .done r, nx => nx = .done r
  | .spawn c₀ s₀ k kd, nx => nx = .spawn c₀ (πσ s₀) k kd
  | .block w', nx => ∃ w, nx = .block w ∧ w' = w.comapMem πμ

/-- **A thread of `q` and one of `p` correspond**: the same id, events, flags and count, the
language state projected, the status `p`'s read on `q`'s memory. -/
structure Thr.Proj (πσ : σ' → σ) (πμ : μ' → μ) (th' : Thr σ' μ' E C R) (th : Thr σ μ E C R) :
    Prop where
  /-- the same id -/
  id : th.id = th'.id
  /-- the language state projected -/
  st : th.st = πσ th'.st
  /-- the status, `p`'s read on `q`'s memory -/
  status : th'.status = th.status.comapMem πμ
  /-- the same events -/
  hist : th.hist = th'.hist
  /-- joined alike -/
  joined : th.joined = th'.joined
  /-- detached alike -/
  detached : th.detached = th'.detached
  /-- the same count of creations -/
  kids : th.kids = th'.kids

/-- **Two lists of threads correspond, one by one** (`Thr.Proj`). -/
inductive Thrs.Proj (πσ : σ' → σ) (πμ : μ' → μ) :
    List (Thr σ' μ' E C R) → List (Thr σ μ E C R) → Prop where
  /-- no thread -/
  | nil : Thrs.Proj πσ πμ [] []
  /-- a corresponding thread before corresponding lists -/
  | cons {th' : Thr σ' μ' E C R} {th : Thr σ μ E C R} {l' l} :
      Thr.Proj πσ πμ th' th → Thrs.Proj πσ πμ l' l → Thrs.Proj πσ πμ (th' :: l') (th :: l)

/-- **A configuration of `q` and one of `p` correspond**: the memory projected, the threads
corresponding one by one, the same barriers and rendezvous. -/
structure Cfg.Proj (πσ : σ' → σ) (πμ : μ' → μ) (k' : Cfg σ' μ' E C R) (k : Cfg σ μ E C R) :
    Prop where
  /-- the memory projected -/
  mem : k.mem = πμ k'.mem
  /-- the threads, one by one -/
  thr : Thrs.Proj πσ πμ k'.thr k.thr
  /-- the same barriers -/
  bars : k.bars = k'.bars
  /-- the same rendezvous -/
  rdvs : k.rdvs = k'.rdvs

/-- **The projections agree with the programs**: reading the memory of a projected state is
projecting the memory read; writing a projected memory into a projected state is projecting the
write; the fault kinds are the same. -/
structure Prog.Proj (q : Prog σ' μ' ε E C R M') (p : Prog σ μ ε E C R M) (πσ : σ' → σ)
    (πμ : μ' → μ) : Prop where
  /-- reading commutes with the projections -/
  get : ∀ s, p.L.get (πσ s) = πμ (q.L.get s)
  /-- writing commutes with the projections -/
  set : ∀ m s, πσ (q.L.set m s) = p.L.set (πμ m) (πσ s)
  /-- the same kinds of thread errors -/
  kind : q.kind = p.kind
  /-- the same kinds of pool faults -/
  poolKinds : q.poolKinds = p.poolKinds

/-- **`q`'s step, if it ends, ends as `p`'s from the projected state**: thread `i`'s step at
control `c` and oracle `o` from `s`, ending with events `l`, a result and a state `s'`, is `p`'s
from `πσ s`, with the same events, the same error or a corresponding end (`Next.Proj`), and the
state `πσ s'`. -/
def Prog.StepProj (q : Prog σ' μ' ε E C R M') (p : Prog σ μ ε E C R M) (πσ : σ' → σ)
    (πμ : μ' → μ) (i : Tid) (c : C) (o : Orc) (s : σ') : Prop :=
  ∀ l r s', (q.step i c).run o s = .ret l (r, s') →
    ∃ r₀, (p.step i c).run o (πσ s) = .ret l (r₀, πσ s') ∧
      match r, r₀ with
      | .error e, .error e₀ => e₀ = e
      | .ok nx, .ok nx₀ => Next.Proj πσ πμ nx nx₀
      | _, _ => False


/-! ## Corresponding threads and configurations -/

section Lemmas

variable {πσ : σ' → σ} {πμ : μ' → μ}

/-- **Corresponding lists of threads find corresponding threads**: by id, both none, or both
some, corresponding. -/
theorem Thrs.Proj.find {l' : List (Thr σ' μ' E C R)} {l : List (Thr σ μ E C R)}
    (h : Thrs.Proj πσ πμ l' l) (t : Tid) :
    (l'.find? (·.id == t) = none ∧ l.find? (·.id == t) = none) ∨
      ∃ th' th, l'.find? (·.id == t) = some th' ∧ l.find? (·.id == t) = some th ∧
        Thr.Proj πσ πμ th' th := by
  induction h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons th' th l' l hth _ ih =>
    by_cases ht : th.id = t
    · refine .inr ⟨th', th, ?_, ?_, hth⟩
      · simp [← hth.id, ht]
      · simp [ht]
    · have ht' : th'.id ≠ t := by rw [← hth.id]; exact ht
      simpa [List.find?_cons, ht, ht'] using ih

/-- **`all` over corresponding lists of threads** agrees when the tests agree on corresponding
threads. -/
theorem Thrs.Proj.all {l' : List (Thr σ' μ' E C R)} {l : List (Thr σ μ E C R)}
    (h : Thrs.Proj πσ πμ l' l) {f : Thr σ' μ' E C R → Bool} {g : Thr σ μ E C R → Bool}
    (hfg : ∀ th' th, Thr.Proj πσ πμ th' th → f th' = g th) : l'.all f = l.all g := by
  induction h with
  | nil => rfl
  | cons hth _ ih => simp only [List.all_cons, hfg _ _ hth, ih]

/-- **`any` over corresponding lists of threads** agrees when the tests agree on corresponding
threads. -/
theorem Thrs.Proj.any {l' : List (Thr σ' μ' E C R)} {l : List (Thr σ μ E C R)}
    (h : Thrs.Proj πσ πμ l' l) {f : Thr σ' μ' E C R → Bool} {g : Thr σ μ E C R → Bool}
    (hfg : ∀ th' th, Thr.Proj πσ πμ th' th → f th' = g th) : l'.any f = l.any g := by
  induction h with
  | nil => rfl
  | cons hth _ ih => simp only [List.any_cons, hfg _ _ hth, ih]

/-- **Corresponding lists, an entry replaced by corresponding threads, correspond.** -/
theorem Thrs.Proj.upd {l' : List (Thr σ' μ' E C R)} {l : List (Thr σ μ E C R)}
    (h : Thrs.Proj πσ πμ l' l) (t : Tid) {th' : Thr σ' μ' E C R} {th : Thr σ μ E C R}
    (hth : Thr.Proj πσ πμ th' th) :
    Thrs.Proj πσ πμ (l'.map fun u => if u.id = t then th' else u)
      (l.map fun u => if u.id = t then th else u) := by
  induction h with
  | nil => exact .nil
  | @cons u' u _ _ hu _ ih =>
    simp only [List.map_cons]
    refine .cons ?_ ih
    by_cases ht : u.id = t
    · rw [ite_eq_left ht, ite_eq_left (hu.id ▸ ht)]; exact hth
    · rw [ite_eq_right ht, ite_eq_right (fun h' => ht (hu.id ▸ h'))]; exact hu

/-- **Corresponding lists, each extended by corresponding lists, correspond.** -/
theorem Thrs.Proj.append {l₁' l₂' : List (Thr σ' μ' E C R)} {l₁ l₂ : List (Thr σ μ E C R)}
    (h₁ : Thrs.Proj πσ πμ l₁' l₁) (h₂ : Thrs.Proj πσ πμ l₂' l₂) :
    Thrs.Proj πσ πμ (l₁' ++ l₂') (l₁ ++ l₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons h _ ih => exact .cons h ih

variable {k' : Cfg σ' μ' E C R} {k : Cfg σ μ E C R}

/-- **Corresponding configurations have corresponding entries**, both missing or both there. -/
theorem Cfg.Proj.get (hk : Cfg.Proj πσ πμ k' k) (t : Tid) :
    (k'.get t = none ∧ k.get t = none) ∨
      ∃ th' th, k'.get t = some th' ∧ k.get t = some th ∧ Thr.Proj πσ πμ th' th :=
  hk.thr.find t

/-- An entry of `q`'s configuration has a corresponding entry in `p`'s. -/
theorem Cfg.Proj.get_some (hk : Cfg.Proj πσ πμ k' k) {t : Tid} {th' : Thr σ' μ' E C R}
    (h : k'.get t = some th') : ∃ th, k.get t = some th ∧ Thr.Proj πσ πμ th' th := by
  rcases hk.get t with ⟨h', -⟩ | ⟨u', u, h1, h2, h3⟩
  · rw [h] at h'; cases h'
  · rw [h] at h1; cases h1; exact ⟨u, h2, h3⟩

/-- A missing entry of `q`'s configuration is missing in `p`'s. -/
theorem Cfg.Proj.get_none (hk : Cfg.Proj πσ πμ k' k) {t : Tid} (h : k'.get t = none) :
    k.get t = none := by
  rcases hk.get t with ⟨-, h'⟩ | ⟨u', u, h1, -, -⟩
  · exact h'
  · rw [h] at h1; cases h1

/-- The same barriers are found. -/
theorem Cfg.Proj.bar? (hk : Cfg.Proj πσ πμ k' k) (b : Tid) : k.bar? b = k'.bar? b := by
  simp [Cfg.bar?, hk.bars]

/-- The same rendezvous are found. -/
theorem Cfg.Proj.rdv? (hk : Cfg.Proj πσ πμ k' k) (r : Tid) : k.rdv? r = k'.rdv? r := by
  simp [Cfg.rdv?, hk.rdvs]

/-- **Corresponding configurations, an entry replaced by corresponding threads, correspond.** -/
theorem Cfg.Proj.upd (hk : Cfg.Proj πσ πμ k' k) (t : Tid) {th' : Thr σ' μ' E C R}
    {th : Thr σ μ E C R} (hth : Thr.Proj πσ πμ th' th) :
    Cfg.Proj πσ πμ (k'.upd t th') (k.upd t th) :=
  ⟨hk.mem, hk.thr.upd t hth, hk.bars, hk.rdvs⟩

/-- **A barrier replaced alike keeps the correspondence.** -/
theorem Cfg.Proj.setBar (hk : Cfg.Proj πσ πμ k' k) (o : Bar) :
    Cfg.Proj πσ πμ (k'.setBar o) (k.setBar o) :=
  ⟨hk.mem, hk.thr, by simp [Cfg.setBar, hk.bars], hk.rdvs⟩

/-- **A rendezvous replaced alike keeps the correspondence.** -/
theorem Cfg.Proj.setRdv (hk : Cfg.Proj πσ πμ k' k) (o : Rdv) :
    Cfg.Proj πσ πμ (k'.setRdv o) (k.setRdv o) :=
  ⟨hk.mem, hk.thr, hk.bars, by simp [Cfg.setRdv, hk.rdvs]⟩

/-- A status read on `q`'s memory joins the same thread. -/
@[simp] theorem Status.joins_comapMem (s : Status μ C R) (t : Tid) :
    (s.comapMem πμ).joins t = s.joins t := by
  cases s with
  | blocked w => cases w <;> rfl
  | _ => rfl

/-- **A test of an entry agrees on corresponding configurations** when it agrees on
corresponding threads (`Option.any`). -/
theorem Cfg.Proj.get_any (hk : Cfg.Proj πσ πμ k' k) (t : Tid) {f : Thr σ' μ' E C R → Bool}
    {g : Thr σ μ E C R → Bool} (hfg : ∀ u' u, Thr.Proj πσ πμ u' u → f u' = g u) :
    (k'.get t).any f = (k.get t).any g := by
  rcases hk.get t with ⟨h1, h2⟩ | ⟨u', u, h1, h2, h3⟩
  · rw [h1, h2]; rfl
  · rw [h1, h2]; exact hfg u' u h3

/-- The same, for `Option.all`. -/
theorem Cfg.Proj.get_all (hk : Cfg.Proj πσ πμ k' k) (t : Tid) {f : Thr σ' μ' E C R → Bool}
    {g : Thr σ μ E C R → Bool} (hfg : ∀ u' u, Thr.Proj πσ πμ u' u → f u' = g u) :
    (k'.get t).all f = (k.get t).all g := by
  rcases hk.get t with ⟨h1, h2⟩ | ⟨u', u, h1, h2, h3⟩
  · rw [h1, h2]; rfl
  · rw [h1, h2]; exact hfg u' u h3

/-- **Two pending joins** are pending in both configurations. -/
theorem Cfg.Proj.joinPending (hk : Cfg.Proj πσ πμ k' k) (t : Tid) :
    k'.joinPending t = k.joinPending t := by
  unfold Cfg.joinPending
  refine hk.thr.any fun a' a ha => ?_
  rw [hk.get_any a'.id (g := fun u => u.status.joins t) fun u' u hu => by
      rw [hu.status, Status.joins_comapMem], ← ha.id]
  congr 1
  refine hk.thr.any fun b' b hb => ?_
  rw [hk.get_any b'.id (g := fun u => u.status.joins t) fun u' u hu => by
      rw [hu.status, Status.joins_comapMem], ← hb.id]

/-- **A join wakes** in both configurations alike. -/
theorem Cfg.Proj.joinWakes (hk : Cfg.Proj πσ πμ k' k) (t : Tid) :
    k'.joinWakes t = k.joinWakes t := by
  unfold Cfg.joinWakes
  rcases hk.get t with ⟨h1, h2⟩ | ⟨u', u, h1, h2, h3⟩
  · rw [h1, h2]
  · rw [h1, h2]
    dsimp only
    rw [h3.status, h3.detached, hk.joinPending]
    cases u.status with
    | done r => rfl
    | run c => rfl
    | blocked w => rfl

/-- **A status can move by a rule other than the stuck rule** in both configurations alike. -/
theorem Cfg.Proj.live (hk : Cfg.Proj πσ πμ k' k) (st : Status μ C R) :
    k'.live (st.comapMem πμ) = k.live st := by
  cases st with
  | run c => rfl
  | done r => rfl
  | blocked w =>
    cases w with
    | join t f => exact hk.joinWakes t
    | cond c f => rfl
    | detach t c => rfl
    | bar r =>
      cases r with
      | phase b n c =>
        simp only [Status.comapMem, Wait.comapMem, Cfg.live, hk.bar?]
      | rdv q =>
        cases q with
        | gathered r n v f =>
          simp only [Status.comapMem, Wait.comapMem, Cfg.live, hk.rdv?]
        | _ => rfl
      | _ => rfl

/-- **The pool is stuck** in both configurations alike. -/
theorem Cfg.Proj.stuck (hk : Cfg.Proj πσ πμ k' k) : k'.stuck = k.stuck := by
  unfold Cfg.stuck
  refine hk.thr.all fun th' th hth => ?_
  rw [← hth.id]
  exact hk.get_all th.id (f := fun u => !k'.live u.status) (g := fun u => !k.live u.status)
    fun u' u hu => by simp only [hu.status, hk.live]

/-- Corresponding threads give their next child the same id. -/
theorem Thr.Proj.next {th' : Thr σ' μ' E C R} {th : Thr σ μ E C R} (h : Thr.Proj πσ πμ th' th) :
    th.next = th'.next := by
  simp only [Thr.next, h.id, h.kids]

/-- **A step's save keeps the correspondence**: the memory read off the projected state, the
thread's state projected, its events extended alike, its status `p`'s read on `q`'s memory. -/
theorem Cfg.Proj.save {q : Prog σ' μ' ε E C R M'} {p : Prog σ μ ε E C R M}
    (hP : q.Proj p πσ πμ) (hk : Cfg.Proj πσ πμ k' k) (i : Tid) {th' : Thr σ' μ' E C R}
    {th : Thr σ μ E C R} (hth : Thr.Proj πσ πμ th' th) (l : List E) (s' : σ')
    {st' : Status μ' C R} {st : Status μ C R} (hst : st' = st.comapMem πμ) :
    Cfg.Proj πσ πμ (k'.save q i th' l s' st') (k.save p i th l (πσ s') st) :=
  ⟨hP.get s', (hk.upd i (th' := { th' with st := s', hist := th'.hist ++ l, status := st' })
      (th := { th with st := πσ s', hist := th.hist ++ l, status := st })
      ⟨hth.id, rfl, hst, by simp [hth.hist], hth.joined, hth.detached, hth.kids⟩).thr,
    hk.bars, hk.rdvs⟩

/-- A step's state read through the projected memory is the projected state. -/
theorem Cfg.Proj.stateOf {q : Prog σ' μ' ε E C R M'} {p : Prog σ μ ε E C R M}
    (hP : q.Proj p πσ πμ) (hk : Cfg.Proj πσ πμ k' k) {th' : Thr σ' μ' E C R}
    {th : Thr σ μ E C R} (hth : Thr.Proj πσ πμ th' th) :
    k.stateOf p th = πσ (k'.stateOf q th') := by
  simp only [Cfg.stateOf, hP.set, hk.mem, hth.st]

/-- Corresponding step ends fault alike. -/
theorem Next.Proj.fault {nx' : Next σ' μ' C R} {nx : Next σ μ C R} (h : Next.Proj πσ πμ nx' nx)
    (i : Tid) : nx'.fault (ε := ε) i = nx.fault i := by
  cases nx' with
  | cont c => rw [show nx = _ from h]; rfl
  | done r => rw [show nx = _ from h]; rfl
  | spawn c₀ s₀ f kd => rw [show nx = _ from h]; rfl
  | block w' =>
    obtain ⟨w, rfl, rfl⟩ := h
    cases w <;> rfl

/-- Corresponding step ends count creations alike. -/
theorem Next.Proj.kids {nx' : Next σ' μ' C R} {nx : Next σ μ C R} (h : Next.Proj πσ πμ nx' nx)
    (n : Nat) : nx'.kids n = nx.kids n := by
  cases nx' with
  | cont c => rw [show nx = _ from h]; rfl
  | done r => rw [show nx = _ from h]; rfl
  | spawn c₀ s₀ f kd => rw [show nx = _ from h]; rfl
  | block w' => obtain ⟨w, rfl, rfl⟩ := h; rfl

/-- Corresponding step ends leave corresponding statuses. -/
theorem Next.Proj.status {nx' : Next σ' μ' C R} {nx : Next σ μ C R}
    (h : Next.Proj πσ πμ nx' nx) (n : Tid) : nx'.status n = (nx.status n).comapMem πμ := by
  cases nx' with
  | cont c => rw [show nx = _ from h]; rfl
  | done r => rw [show nx = _ from h]; rfl
  | spawn c₀ s₀ f kd => rw [show nx = _ from h]; rfl
  | block w' => obtain ⟨w, rfl, rfl⟩ := h; rfl

/-- Corresponding step ends create corresponding children. -/
theorem Next.Proj.child {nx' : Next σ' μ' C R} {nx : Next σ μ C R}
    (h : Next.Proj πσ πμ nx' nx) (n : Tid) :
    Thrs.Proj πσ πμ (nx'.child (E := E) n) (nx.child n) := by
  cases nx' with
  | cont c => rw [show nx = _ from h]; exact .nil
  | done r => rw [show nx = _ from h]; exact .nil
  | spawn c₀ s₀ f kd =>
    rw [show nx = _ from h]
    exact .cons ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ .nil
  | block w' => obtain ⟨w, rfl, rfl⟩ := h; exact .nil

/-- **A step's end keeps the correspondence** (`Cfg.after`): the save, the creation counted, the
child appended. -/
theorem Cfg.Proj.after {q : Prog σ' μ' ε E C R M'} {p : Prog σ μ ε E C R M}
    (hP : q.Proj p πσ πμ) (hk : Cfg.Proj πσ πμ k' k) (i : Tid) {th' : Thr σ' μ' E C R}
    {th : Thr σ μ E C R} (hth : Thr.Proj πσ πμ th' th) (l : List E) (s' : σ')
    {nx' : Next σ' μ' C R} {nx : Next σ μ C R} (hnx : Next.Proj πσ πμ nx' nx) :
    Cfg.Proj πσ πμ (k'.after q i th' l s' nx') (k.after p i th l (πσ s') nx) := by
  have hth' : Thr.Proj πσ πμ { th' with kids := nx'.kids th'.kids }
      { th with kids := nx.kids th.kids } :=
    ⟨hth.id, hth.st, hth.status, hth.hist, hth.joined, hth.detached, by rw [hnx.kids, hth.kids]⟩
  have hs := hk.save hP i hth' l s' (hnx.status th.next)
  unfold Cfg.after
  rw [hth.next] at hs ⊢
  exact ⟨hs.mem, hs.thr.append (hnx.child th'.next), hs.bars, hs.rdvs⟩

/-- **A wake-up from a join keeps the correspondence.** -/
theorem Cfg.Proj.wake (hk : Cfg.Proj πσ πμ k' k) (i t : Tid) {th' u' : Thr σ' μ' E C R}
    {th u : Thr σ μ E C R} (hth : Thr.Proj πσ πμ th' th) (hu : Thr.Proj πσ πμ u' u) (c : C) :
    Cfg.Proj πσ πμ (k'.wake i t th' u' c) (k.wake i t th u c) :=
  (hk.upd t (th' := { u' with joined := true }) (th := { u with joined := true })
      ⟨hu.id, hu.st, hu.status, hu.hist, rfl, hu.detached, hu.kids⟩).upd i
    (th' := { th' with status := .run c }) (th := { th with status := .run c })
    ⟨hth.id, hth.st, rfl, hth.hist, hth.joined, hth.detached, hth.kids⟩

/-- **A thread resumed keeps the correspondence.** -/
theorem Cfg.Proj.unblock (hk : Cfg.Proj πσ πμ k' k) (i : Tid) {th' : Thr σ' μ' E C R}
    {th : Thr σ μ E C R} (hth : Thr.Proj πσ πμ th' th) (c : C) :
    Cfg.Proj πσ πμ (k'.unblock i th' c) (k.unblock i th c) :=
  hk.upd i (th' := { th' with status := .run c }) (th := { th with status := .run c })
    ⟨hth.id, hth.st, rfl, hth.hist, hth.joined, hth.detached, hth.kids⟩

/-- **A detach keeps the correspondence.** -/
theorem Cfg.Proj.detachT (hk : Cfg.Proj πσ πμ k' k) (i t : Tid) {th' u' : Thr σ' μ' E C R}
    {th u : Thr σ μ E C R} (hth : Thr.Proj πσ πμ th' th) (hu : Thr.Proj πσ πμ u' u) (c : C) :
    Cfg.Proj πσ πμ (k'.detachT i t th' u' c) (k.detachT i t th u c) := by
  unfold Cfg.detachT
  split
  · exact hk.upd i (th' := { th' with detached := true, status := .run c })
      (th := { th with detached := true, status := .run c })
      ⟨hth.id, hth.st, rfl, hth.hist, hth.joined, rfl, hth.kids⟩
  · exact (hk.upd t (th' := { u' with detached := true }) (th := { u with detached := true })
      ⟨hu.id, hu.st, hu.status, hu.hist, hu.joined, rfl, hu.kids⟩).upd i
      (th' := { th' with status := .run c }) (th := { th with status := .run c })
      ⟨hth.id, hth.st, rfl, hth.hist, hth.joined, hth.detached, hth.kids⟩

/-- **A barrier's creation keeps the correspondence.** -/
theorem Cfg.Proj.create (hk : Cfg.Proj πσ πμ k' k) (i : Tid) {th' : Thr σ' μ' E C R}
    {th : Thr σ μ E C R} (hth : Thr.Proj πσ πμ th' th) (n : Nat) (s : Bool) (c : C)
    (eo : Bool) : Cfg.Proj πσ πμ (k'.create i th' n s c eo) (k.create i th n s c eo) := by
  have h := hk.upd i (th' := { th' with kids := th'.kids + 1, status := .run c })
    (th := { th with kids := th.kids + 1, status := .run c })
    ⟨hth.id, hth.st, rfl, hth.hist, hth.joined, hth.detached, by rw [hth.kids]⟩
  exact ⟨h.mem, h.thr, by simp [Cfg.create, hk.bars, hth.next], h.rdvs⟩

/-- **A rendezvous's creation keeps the correspondence.** -/
theorem Cfg.Proj.createRdv (hk : Cfg.Proj πσ πμ k' k) (i : Tid) {th' : Thr σ' μ' E C R}
    {th : Thr σ μ E C R} (hth : Thr.Proj πσ πμ th' th) (s : Bool) (c : C) (eo : Bool) :
    Cfg.Proj πσ πμ (k'.createRdv i th' s c eo) (k.createRdv i th s c eo) := by
  have h := hk.upd i (th' := { th' with kids := th'.kids + 1, status := .run c })
    (th := { th with kids := th.kids + 1, status := .run c })
    ⟨hth.id, hth.st, rfl, hth.hist, hth.joined, hth.detached, by rw [hth.kids]⟩
  exact ⟨h.mem, h.thr, h.bars, by simp [Cfg.createRdv, hk.rdvs, hth.next]⟩

/-! ## The moves -/

/-- **`skel` of a concatenation** is the concatenation of `skel`s. -/
@[simp] theorem skel_append {N : Type} (l₁ l₂ : List (Ev E M)) :
    skel (N := N) (l₁ ++ l₂) = skel l₁ ++ skel l₂ := List.filterMap_append

/-- A thread's own events are kept, whatever the memory events' type. -/
@[simp] theorem skel_tagEv {N : Type} (i : Tid) (l : List E) :
    skel (N := N) (tagEv (M := M) i l) = l.map fun e => (i, .ev e) := by
  induction l with
  | nil => rfl
  | cons e l ih => exact congrArg _ ih

/-- Memory events are dropped. -/
@[simp] theorem skel_tagAccs {N : Type} (i : Tid) (as : List M) :
    skel (N := N) (tagAccs (E := E) i as) = [] := by
  induction as with
  | nil => rfl
  | cons a as ih => exact ih

/-- A step's memory events are dropped. -/
@[simp] theorem skel_tagMem {N : Type} (p : Prog σ μ ε E C R M) (i : Tid) (m m' : μ) :
    skel (N := N) (tagMem p i m m') = [] :=
  skel_tagAccs i _

/-- A fault's events are kept alike, whatever the memory events' type. -/
theorem skel_faultEvs {N : Type} (i : Tid) (f : Fault ε) :
    skel (N := N) (f.evs (E := E) (M := M) i) = skel (f.evs (E := E) (M := M') i) := by
  cases f <;> rfl

/-- Corresponding step ends' events are kept alike. -/
theorem Next.Proj.skel_evs {N : Type} {nx' : Next σ' μ' C R} {nx : Next σ μ C R}
    (h : Next.Proj πσ πμ nx' nx) (i n : Tid) :
    skel (N := N) (nx.evs (E := E) (M := M) i n) = skel (nx'.evs (E := E) (M := M') i n) := by
  cases nx' with
  | cont c => rw [show nx = _ from h]; rfl
  | done r => rw [show nx = _ from h]; rfl
  | spawn c₀ s₀ f kd => rw [show nx = _ from h]; rfl
  | block w' => obtain ⟨w, rfl, rfl⟩ := h; rfl

/-- An arrival's status after it, read on `q`'s memory, is the same. -/
theorem ArrOpt.after_comapMem (a : ArrOpt) (b : Tid) (n : Nat) (c : C) :
    (a.after b n c : Status μ' C R) = (a.after (R := R) b n c : Status μ C R).comapMem πμ := by
  unfold ArrOpt.after; split <;> rfl

/-- **A rendezvous move keeps the correspondence**: the same events and outcome from
corresponding configurations and threads. -/
theorem Cfg.Proj.rdvMove (hk : Cfg.Proj πσ πμ k' k) {i : Tid} {th' : Thr σ' μ' E C R}
    {th : Thr σ μ E C R} (hth : Thr.Proj πσ πμ th' th) (r : RdvReq C) {l' : List (Ev E M')}
    {res : Except (Fault ε) Unit} {k'' : Cfg σ' μ' E C R}
    (h : k'.rdvMove i th' r = some (.ret l' (res, k''))) :
    ∃ (l : List (Ev E M)) (k₁ : Cfg σ μ E C R), k.rdvMove i th r = some (.ret l (res, k₁)) ∧
      skel (N := Empty) l = skel l' ∧ Cfg.Proj πσ πμ k'' k₁ := by
  cases r with
  | new s f eo =>
    simp only [Cfg.rdvMove, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨_, _, rfl, by simp [skel, PoolEv.noMem, hth.next], ?_⟩
    rw [hth.next]; exact hk.createRdv i hth s (f th'.next) eo
  | meet r key ms v kd f =>
    simp only [Cfg.rdvMove, hk.rdv?] at h ⊢
    cases hr : k'.rdv? r with
    | none =>
      rw [hr] at h; simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨_, _, rfl, rfl, hk⟩
    | some o =>
      rw [hr] at h; dsimp only at h ⊢
      cases hm : o.meet i key ms v with
      | error why =>
        rw [hm] at h; simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨_, _, rfl, rfl, hk⟩
      | ok x =>
        obtain ⟨o', n⟩ := x
        rw [hm] at h; simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨_, _, rfl, rfl, (hk.setRdv o').upd i
          ⟨hth.id, hth.st, rfl, hth.hist, hth.joined, hth.detached, hth.kids⟩⟩
  | gathered r n v f =>
    simp only [Cfg.rdvMove, hk.rdv?, hk.stuck] at h ⊢
    cases hr : k'.rdv? r with
    | none => rw [hr] at h; cases h
    | some o =>
      rw [hr] at h; dsimp only at h ⊢
      cases hg : o.result n with
      | some g =>
        rw [hg] at h; simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨_, _, rfl, rfl, hk.unblock i hth (f g)⟩
      | none =>
        rw [hg] at h; dsimp only at h ⊢
        split at h
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          rw [ite_eq_left (by assumption)]
          exact ⟨_, _, rfl, rfl, hk⟩
        · cases h
  | quit r kd c =>
    simp only [Cfg.rdvMove, hk.rdv?] at h ⊢
    cases hr : k'.rdv? r with
    | none =>
      rw [hr] at h; simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨_, _, rfl, rfl, hk⟩
    | some o =>
      rw [hr] at h; dsimp only at h ⊢
      cases hq : o.quit i with
      | error why =>
        rw [hq] at h; simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨_, _, rfl, rfl, hk⟩
      | ok o' =>
        rw [hq] at h; simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨_, _, rfl, rfl, (hk.setRdv o').unblock i hth c⟩

/-- **A barrier move keeps the correspondence**: the same events and outcome from corresponding
configurations and threads; a rendezvous request by `Cfg.Proj.rdvMove`. -/
theorem Cfg.Proj.barMove (hk : Cfg.Proj πσ πμ k' k) {i : Tid} {th' : Thr σ' μ' E C R}
    {th : Thr σ μ E C R} (hth : Thr.Proj πσ πμ th' th) (r : BarReq C) {l' : List (Ev E M')}
    {res : Except (Fault ε) Unit} {k'' : Cfg σ' μ' E C R}
    (h : k'.barMove i th' r = some (.ret l' (res, k''))) :
    ∃ (l : List (Ev E M)) (k₁ : Cfg σ μ E C R), k.barMove i th r = some (.ret l (res, k₁)) ∧
      skel (N := Empty) l = skel l' ∧ Cfg.Proj πσ πμ k'' k₁ := by
  cases r with
  | new n s f eo =>
    simp only [Cfg.barMove, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨_, _, rfl, by simp [skel, PoolEv.noMem, hth.next], ?_⟩
    rw [hth.next]; exact hk.create i hth n s (f th'.next) eo
  | arrive b key c opt =>
    simp only [Cfg.barMove, hk.bar?] at h ⊢
    cases hb : k'.bar? b with
    | none =>
      rw [hb] at h; simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨_, _, rfl, rfl, hk⟩
    | some o =>
      rw [hb] at h; dsimp only at h ⊢
      cases ha : o.arrive i (opt.arr key) with
      | error why =>
        rw [ha] at h; simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨_, _, rfl, rfl, hk⟩
      | ok o' =>
        rw [ha] at h; simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨_, _, rfl, rfl, (hk.setBar o').upd i
          ⟨hth.id, hth.st, ArrOpt.after_comapMem opt b o.phase c, hth.hist, hth.joined,
            hth.detached, hth.kids⟩⟩
  | phase b n c =>
    simp only [Cfg.barMove, hk.bar?, hk.stuck] at h ⊢
    cases hb : k'.bar? b with
    | none => rw [hb] at h; cases h
    | some o =>
      rw [hb] at h; dsimp only at h ⊢
      split at h
      · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [ite_eq_left (by assumption)]
        exact ⟨_, _, rfl, rfl, hk.unblock i hth c⟩
      · rw [ite_eq_right (by assumption)]
        split at h
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          rw [ite_eq_left (by assumption)]
          exact ⟨_, _, rfl, rfl, hk⟩
        · cases h
  | drop b kd c =>
    simp only [Cfg.barMove, hk.bar?] at h ⊢
    cases hb : k'.bar? b with
    | none =>
      rw [hb] at h; simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨_, _, rfl, rfl, hk⟩
    | some o =>
      rw [hb] at h; dsimp only at h ⊢
      cases hd : o.drop i with
      | error why =>
        rw [hd] at h; simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨_, _, rfl, rfl, hk⟩
      | ok o' =>
        rw [hd] at h; simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨_, _, rfl, rfl, (hk.setBar o').unblock i hth c⟩
  | test b sel f =>
    simp only [Cfg.barMove, hk.bar?] at h ⊢
    cases hb : k'.bar? b with
    | none =>
      rw [hb] at h; simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨_, _, rfl, rfl, hk⟩
    | some o =>
      rw [hb] at h; dsimp only at h ⊢
      split at h
      · rw [ite_eq_left (by assumption)]
        simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨_, _, rfl, rfl, hk⟩
      · rw [ite_eq_right (by assumption)]
        simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨_, _, rfl, rfl, (hk.setBar _).unblock i hth _⟩
  | free b c =>
    simp only [Cfg.barMove, hk.bar?] at h ⊢
    cases hb : k'.bar? b with
    | none =>
      rw [hb] at h; simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨_, _, rfl, rfl, hk⟩
    | some o =>
      rw [hb] at h; dsimp only at h ⊢
      split at h
      · rw [ite_eq_left (by assumption)]
        simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨_, _, rfl, rfl, hk⟩
      · rw [ite_eq_right (by assumption)]
        simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨_, _, rfl, rfl, (hk.setBar _).unblock i hth c⟩
  | rdv q => exact hk.rdvMove hth q h

/-- **A wake-up keeps the correspondence**: a blocked thread's wake-up in `q`'s configuration, its
wait `p`'s read on `q`'s memory, is the wake-up in `p`'s, with the same events and outcome. -/
theorem Cfg.Proj.resume (hk : Cfg.Proj πσ πμ k' k) {i : Tid} {th' : Thr σ' μ' E C R}
    {th : Thr σ μ E C R} (hth : Thr.Proj πσ πμ th' th) (w : Wait μ C R) {l' : List (Ev E M')}
    {res : Except (Fault ε) Unit} {k'' : Cfg σ' μ' E C R}
    (h : k'.resume i th' (w.comapMem πμ) = some (.ret l' (res, k''))) :
    ∃ (l : List (Ev E M)) (k₁ : Cfg σ μ E C R), k.resume i th w = some (.ret l (res, k₁)) ∧
      skel (N := Empty) l = skel l' ∧ Cfg.Proj πσ πμ k'' k₁ := by
  cases w with
  | join t f =>
    simp only [Wait.comapMem, Cfg.resume] at h ⊢
    rcases hk.get t with ⟨h1, h2⟩ | ⟨u', u, h1, h2, hu⟩
    · rw [h1] at h; rw [h2]
      simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨_, _, rfl, rfl, hk⟩
    · rw [h1] at h; rw [h2]
      dsimp only at h ⊢
      rw [hu.status, ← hu.joined, ← hu.detached, hk.joinPending] at h
      cases hus : u.status with
      | done r =>
        rw [hus] at h; simp only [Status.comapMem] at h ⊢
        cases hj : u.joined
        · cases hd : u.detached
          · simp only [hj, hd, Bool.false_eq_true, ite_false] at h ⊢
            simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact ⟨_, _, rfl, rfl, hk.wake i t hth hu (f r)⟩
          · simp only [hj, hd, Bool.false_eq_true, ite_false, ite_true] at h ⊢
            simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact ⟨_, _, rfl, rfl, hk⟩
        · simp only [hj, ite_true] at h ⊢
          simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨_, _, rfl, rfl, hk⟩
      | run c =>
        rw [hus] at h; simp only [Status.comapMem] at h ⊢
        split at h
        · rw [ite_eq_left (by assumption)]
          simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨_, _, rfl, rfl, hk⟩
        · rw [ite_eq_right (by assumption)]
          split at h
          · rw [ite_eq_left (by assumption)]
            simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact ⟨_, _, rfl, rfl, hk⟩
          · cases h
      | blocked w =>
        rw [hus] at h; simp only [Status.comapMem] at h ⊢
        split at h
        · rw [ite_eq_left (by assumption)]
          simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨_, _, rfl, rfl, hk⟩
        · rw [ite_eq_right (by assumption)]
          split at h
          · rw [ite_eq_left (by assumption)]
            simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact ⟨_, _, rfl, rfl, hk⟩
          · cases h
  | cond c f =>
    simp only [Wait.comapMem, Cfg.resume, Function.comp_apply, ← hk.mem] at h ⊢
    split at h
    · rw [ite_eq_left (by assumption)]
      simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨_, _, rfl, rfl, hk.unblock i hth f⟩
    · cases h
  | bar r => exact hk.barMove hth r h
  | detach t c =>
    simp only [Wait.comapMem, Cfg.resume] at h ⊢
    rcases hk.get t with ⟨h1, h2⟩ | ⟨u', u, h1, h2, hu⟩
    · rw [h1] at h; rw [h2]
      simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨_, _, rfl, rfl, hk⟩
    · rw [h1] at h; rw [h2]
      dsimp only at h ⊢
      rw [← hu.joined, ← hu.detached] at h
      cases hj : u.joined
      · cases hd : u.detached
        · simp only [hj, hd, Bool.false_eq_true, ite_false] at h ⊢
          simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨_, _, rfl, rfl, hk.detachT i t hth hu c⟩
        · simp only [hj, hd, Bool.false_eq_true, ite_false, ite_true] at h ⊢
          simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨_, _, rfl, rfl, hk⟩
      · simp only [hj, ite_true] at h ⊢
        simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨_, _, rfl, rfl, hk⟩

/-- **One move of `q` is one of `p`**: from corresponding configurations, a move of `q` whose
step, if the thread runs, `p`'s matches (`Prog.StepProj`), is `p`'s move of the same thread,
with the same outcome, the same events but memory events (`skel`), and corresponding
configurations after it. -/
theorem move_proj {q : Prog σ' μ' ε E C R M'} {p : Prog σ μ ε E C R M} (hP : q.Proj p πσ πμ)
    {po : POrc} (hk : Cfg.Proj πσ πμ k' k) {i : Tid}
    (hgood : ∀ th c, k'.get i = some th → th.status = .run c →
      q.StepProj p πσ πμ i c (po.thr i) (k'.stateOf q th))
    {l' : List (Ev E M')} {res : Except (Fault ε) Unit} {k'' : Cfg σ' μ' E C R}
    (h : move q po k' i = some (.ret l' (res, k''))) :
    ∃ (l : List (Ev E M)) (k₁ : Cfg σ μ E C R), move p po k i = some (.ret l (res, k₁)) ∧
      skel (N := Empty) l = skel l' ∧ Cfg.Proj πσ πμ k'' k₁ := by
  unfold move at h ⊢
  rcases hk.get i with ⟨h1, -⟩ | ⟨th', th, h1, h2, hth⟩
  · rw [h1] at h; cases h
  · rw [h1] at h; rw [h2]
    dsimp only at h ⊢
    rw [hth.status] at h
    cases hs : th.status with
    | done r => rw [hs] at h; cases h
    | blocked w => rw [hs] at h; exact hk.resume hth w h
    | run c =>
      rw [hs] at h
      simp only [Status.comapMem] at h
      have hgo := hgood th' c h1 (by rw [hth.status, hs]; rfl)
      cases hq : (q.step i c).run (po.thr i) (k'.stateOf q th') with
      | div s₀ => rw [hq] at h; simp [Cfg.answerT] at h
      | ret l₀ x =>
        obtain ⟨r, s''⟩ := x
        obtain ⟨r₀, hp, hr⟩ := hgo l₀ r s'' hq
        rw [hq] at h
        rw [hk.stateOf hP hth]
        dsimp only
        rw [hp]
        simp only [Cfg.answerT, Option.some.injEq] at h ⊢
        cases r with
        | error e =>
          cases r₀ with
          | ok _ => exact hr.elim
          | error e₀ =>
            obtain rfl : e₀ = e := hr
            simp only [Cfg.answer, T.ret.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact ⟨_, _, rfl, by simp, hk.save hP i hth l₀ s'' hth.status⟩
        | ok nx =>
          cases r₀ with
          | error _ => exact hr.elim
          | ok nx₀ =>
            have hnx : Next.Proj πσ πμ nx nx₀ := hr
            simp only [Cfg.answer] at h ⊢
            rw [hnx.fault i] at h
            cases hf : nx₀.fault (ε := ε) i with
            | some f =>
              rw [hf] at h; simp only [T.ret.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              refine ⟨_, _, rfl, ?_, hk.save hP i hth l₀ s'' hth.status⟩
              simp only [skel_append, skel_tagEv, skel_tagMem, skel_faultEvs (M := M) (M' := M')]
            | none =>
              rw [hf] at h; simp only [T.ret.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              refine ⟨_, _, rfl, ?_, hk.after hP i hth l₀ s'' hnx⟩
              simp only [skel_append, skel_tagEv, skel_tagMem, hth.next]
              rw [hnx.skel_evs (N := Empty) (M := M) (M' := M')]

/-- A pool event is dropped by `PoolEv.noMem` exactly when it is a memory event. -/
theorem PoolEv.noMem_eq_none {N : Type} {pe : PoolEv E M} :
    pe.noMem (N := N) = none ↔ pe.isMem = true := by
  cases pe <;> simp [PoolEv.noMem, PoolEv.isMem]

/-- **A filter that keeps every event but memory events keeps `skel`.** -/
theorem skel_filter {N : Type} {keep : Ev E M → Bool}
    (hkeep : ∀ e, e.2.isMem = false → keep e = true) (l : List (Ev E M)) :
    skel (N := N) (l.filter keep) = skel l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    cases hm : e.2.isMem
    · rw [List.filter_cons_of_pos (hkeep e hm)]
      simp only [skel, List.filterMap_cons] at ih ⊢
      rw [ih]
    · have hn : e.2.noMem (N := N) = none := PoolEv.noMem_eq_none.mpr hm
      by_cases hk : keep e = true
      · rw [List.filter_cons_of_pos hk]
        simp only [skel, List.filterMap_cons, hn, Option.map_none] at ih ⊢
        exact ih
      · rw [List.filter_cons_of_neg hk]
        simp only [skel, List.filterMap_cons, hn, Option.map_none] at ih ⊢
        exact ih

end Lemmas


/-! ## Runs -/

section Runs

variable {πσ : σ' → σ} {πμ : μ' → μ} {q : Prog σ' μ' ε E C R M'} {p : Prog σ μ ε E C R M}

/-- **The starts correspond**: the start of `q` and the start of `p` at the projected memory and
state. -/
theorem Cfg.Proj.init (m : μ') (s₀ : σ') (c₀ : C) :
    Cfg.Proj πσ πμ (Cfg.init (E := E) (R := R) m s₀ c₀) (Cfg.init (πμ m) (πσ s₀) c₀) :=
  ⟨rfl, .cons ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ .nil, rfl, rfl⟩

/-- **The events a judgement with every reading keeps of a faulting move have its `skel`**, when
the filters keep every event that is not a memory event. -/
theorem skel_ubAlways {keep drop : Ev E M' → Bool}
    (hkeep : ∀ e, e.2.isMem = false → keep e = true)
    (hdrop : ∀ e, e.2.isMem = false → drop e = true) {po : POrc} {k : Cfg σ' μ' E C R}
    {i : Tid} {f : Fault ε} {l l'' : List (Ev E M')}
    (hj : Judge.ubAlways keep drop q po k i f l l'') : skel (N := Empty) l'' = skel l := by
  rcases hj with rfl | rfl | ⟨-, rfl⟩
  · rfl
  · exact skel_filter hkeep l
  · exact skel_filter hdrop l

/-- **A judged run of `q` is one of `p`** (`ReachJ` form): every judged run of `q` whose running
steps `p`'s match (`hgood`: at the moves the run takes, a move of `i` from a judged run whose log,
with that move's judged events `l''`, is a prefix of `L`; the move's whole events `l'` given) is a
judged run of `p`
from the corresponding start, at the same oracle, with the same silenced threads and faults, the
same events but memory events, and a corresponding configuration. `q`'s faulting moves are
judged with every reading, whose filters keep every event that is not a memory event (`hkeep`,
`hdrop`); `p`'s keep all their events. -/
theorem ReachJ.proj (hP : q.Proj p πσ πμ) {keep drop : Ev E M' → Bool}
    {keep' drop' : Ev E M → Bool} (hkeep : ∀ e, e.2.isMem = false → keep e = true)
    (hdrop : ∀ e, e.2.isMem = false → drop e = true) {po : POrc} {k₀' : Cfg σ' μ' E C R}
    {k₀ : Cfg σ μ E C R} (h₀ : Cfg.Proj πσ πμ k₀' k₀) {L : List (Ev E M')}
    {k' : Cfg σ' μ' E C R} {A : List (Tid × Fault ε)}
    (h : ReachJ (Judge.ubAlways keep drop q po) q po k₀' L k' A)
    (hgood : ∀ L₁ k₁ A₁ i th c l' res k₂ l'',
      ReachJ (Judge.ubAlways keep drop q po) q po k₀' L₁ k₁ A₁ → (∀ f, (i, f) ∉ A₁) →
      k₁.get i = some th → th.status = .run c → move q po k₁ i = some (.ret l' (res, k₂)) →
      (res = .ok () ∧ l'' = l' ∨
        ∃ f, res = .error f ∧ Judge.ubAlways keep drop q po k₁ i f l' l'') →
      L₁ ++ l'' <+: L → q.StepProj p πσ πμ i c (po.thr i) (k₁.stateOf q th)) :
    ∃ (L₀ : List (Ev E M)) (k : Cfg σ μ E C R),
      ReachJ (Judge.ubAlways keep' drop' p po) p po k₀ L₀ k A ∧
        skel (N := Empty) L₀ = skel L ∧ Cfg.Proj πσ πμ k' k := by
  suffices H : ∀ {L₁ k₁ A₁}, ReachJ (Judge.ubAlways keep drop q po) q po k₀' L₁ k₁ A₁ →
      L₁ <+: L → ∃ (L₀ : List (Ev E M)) (k : Cfg σ μ E C R),
        ReachJ (Judge.ubAlways keep' drop' p po) p po k₀ L₀ k A₁ ∧
          skel (N := Empty) L₀ = skel L₁ ∧ Cfg.Proj πσ πμ k₁ k from H h (List.prefix_refl L)
  intro L₁ k₁ A₁ hr
  induction hr with
  | refl => exact fun _ => ⟨[], k₀, .refl, rfl, h₀⟩
  | @step l l' k k'' i A hr hA hs ih =>
    intro hpre
    have hpre' : l <+: L := (List.prefix_append l l').trans hpre
    obtain ⟨L₀, kk, hr₀, hsk, hkk⟩ := ih hpre'
    obtain ⟨lp, k₂, hm, hsk', hk₂⟩ := move_proj hP hkk
      (fun th c hth hst => hgood _ _ _ i th c l' _ k'' l' hr hA hth hst hs (.inl ⟨rfl, rfl⟩)
        hpre) hs
    exact ⟨L₀ ++ lp, k₂, .step hr₀ hA hm, by simp [hsk, hsk'], hk₂⟩
  | @fault l l' l'' k k'' i f A hkind hr hA hm hj ih =>
    intro hpre
    have hpre' : l <+: L := (List.prefix_append l l'').trans hpre
    obtain ⟨L₀, kk, hr₀, hsk, hkk⟩ := ih hpre'
    obtain ⟨lp, k₂, hm', hsk', hk₂⟩ := move_proj hP hkk
      (fun th c hth hst => hgood _ _ _ i th c l' _ k'' l'' hr hA hth hst hm
        (.inr ⟨f, rfl, hj⟩) hpre) hm
    refine ⟨L₀ ++ lp, k₂, .fault (by rw [← hP.kind, ← hP.poolKinds]; exact hkind) hr₀ hA hm'
      (.inl rfl), ?_, hk₂⟩
    simp only [skel_append, hsk, hsk', skel_ubAlways hkeep hdrop hj]

/-- **A judged run of `q` is one of `p`** (`RunJ` form, which `SimUB` and `SimFault` read): the
same oracle, the same faults, the same events but memory events. -/
theorem RunJ.proj (hP : q.Proj p πσ πμ) {keep drop : Ev E M' → Bool}
    {keep' drop' : Ev E M → Bool} (hkeep : ∀ e, e.2.isMem = false → keep e = true)
    (hdrop : ∀ e, e.2.isMem = false → drop e = true) {po : POrc} {k₀' : Cfg σ' μ' E C R}
    {k₀ : Cfg σ μ E C R} (h₀ : Cfg.Proj πσ πμ k₀' k₀) {L : List (Ev E M')}
    {A : List (Tid × Fault ε)} (h : RunJ (Judge.ubAlways keep drop q po) q po k₀' L A)
    (hgood : ∀ L₁ k₁ A₁ i th c l' res k₂ l'',
      ReachJ (Judge.ubAlways keep drop q po) q po k₀' L₁ k₁ A₁ → (∀ f, (i, f) ∉ A₁) →
      k₁.get i = some th → th.status = .run c → move q po k₁ i = some (.ret l' (res, k₂)) →
      (res = .ok () ∧ l'' = l' ∨
        ∃ f, res = .error f ∧ Judge.ubAlways keep drop q po k₁ i f l' l'') →
      L₁ ++ l'' <+: L → q.StepProj p πσ πμ i c (po.thr i) (k₁.stateOf q th)) :
    ∃ L₀ : List (Ev E M), RunJ (Judge.ubAlways keep' drop' p po) p po k₀ L₀ A ∧
      skel (N := Empty) L₀ = skel L := by
  cases h with
  | reach hr =>
    obtain ⟨L₀, k, hr₀, hsk, -⟩ := ReachJ.proj (keep' := keep') (drop' := drop') hP hkeep hdrop h₀
      hr hgood
    exact ⟨L₀, .reach hr₀, hsk⟩
  | @ends l l' l'' k k'' A i f hr hA hm hj =>
    have hpre : l <+: l ++ l'' := List.prefix_append l l''
    obtain ⟨L₀, kk, hr₀, hsk, hkk⟩ := ReachJ.proj (keep' := keep') (drop' := drop') hP hkeep
      hdrop h₀ hr fun L₁ k₁ A₁ j th c m res k₂ m' h1 h2 h3 h4 h5 h6 h7 =>
        hgood L₁ k₁ A₁ j th c m res k₂ m' h1 h2 h3 h4 h5 h6 (h7.trans hpre)
    obtain ⟨lp, k₂, hm', hsk', -⟩ := move_proj hP hkk
      (fun th c hth hst => hgood _ _ _ i th c l' _ k'' l'' hr hA hth hst hm (.inr ⟨f, rfl, hj⟩)
        (List.prefix_refl _)) hm
    refine ⟨L₀ ++ lp, .ends hr₀ hA hm' (.inl rfl), ?_⟩
    simp only [skel_append, hsk, hsk', skel_ubAlways hkeep hdrop hj]

end Runs

end FVM.Concurrency
