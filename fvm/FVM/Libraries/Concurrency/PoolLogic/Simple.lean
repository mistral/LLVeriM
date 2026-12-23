import FVM.Libraries.Concurrency.PoolLogic.Kit

/-!
# A simpler front end to the pool logic: assertions on the owned memory only

A `PSpec` asks for seven components and five obligations, besides two with defaults (docs: pool
logic, "Specifications on the owned memory"); most clients fill three of the obligations and the
divergence postcondition the same way. Their assertions read only
the owned memory (not the oracle, the thread's state or its history), so they are stable under any
change of the memory by another thread (`stable`, by cases and `rfl`); their guarantee is `True`
(`guar`); a thread blocked on a condition has its assertion at the control it resumes at (`wake`,
the identity); their divergence postcondition is `True`. This module states such a specification
(`SSpec`) and builds the `PSpec` once (`SSpec.toPSpec`):

* the assertions are `MProp`s (`Inv`, `Post`, and `Jn` for a thread blocked on a join),
  read as the logic's through `lift`;
* the remaining obligations are the step triples (`SSpec.triple`) and the join (`SSpec.join`),
  stated without the oracle, state and history the logic quantifies over;
* the spawn clause of a step's postcondition has a default (`nxA_spawn`: the child gets no
  permissions; for a spawn that orders nothing, `nxA_spawnU`: the child gets no permissions and
  holds the empty resource) and a join has a builder (`joinTo`, `joinTo_join`: the joined
  thread's index and the control resumed, beside an owned part).

`PSpec.transport` moves a specification to a program that differs only in what the logic does not
read: its logging hook (`Prog.ext`) and its error classifier (`Prog.kind`). A program that logs its
memory events (for a model of runs that reads them) is specified by the specification of the program
that does not.
-/

namespace FVM.Concurrency

open Lean.Order Std.WP
open FVM FVM.Memory FVM.SemM MemModel MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R M M' X : Type}
  {K : PGhost X σ μ E C R Blk Loc Cell Info}

/-! ## Transport -/

/-- **A specification of `p` is one of `p'`** when the two have the same lens and the same steps:
the logic reads nothing else of a program (not its logging hook `ext`, not its classifier
`kind`). The data of the specification is unchanged, so the start's invariant and every
consequence carry over by definition. -/
def PSpec.transport {p : Prog σ μ ε E C R M} (sp : PSpec p X K) (p' : Prog σ μ ε E C R M')
    (hL : p'.L = p.L) (hs : p'.step = p.step) : PSpec p' X K where
  S := sp.S
  Inv := sp.Inv
  Post := sp.Post
  Wt := sp.Wt
  QE := sp.QE
  D := sp.D
  G := sp.G
  triple := by rw [hL, hs]; exact sp.triple
  guar := by rw [hL, hs]; exact sp.guar
  stable := by rw [hL]; exact sp.stable
  join := sp.join
  wake := by rw [hL]; exact sp.wake
  ends := by rw [hL, hs]; exact sp.ends
  ob := sp.ob

/-! ## Specifications on the owned memory -/

/-- An assertion on the owned memory, read as one of the logic's: it ignores the oracle, the state
and the history. -/
def _root_.FVM.Memory.MProp.lift (A : MProp Blk Loc Cell Info) : SAssn Blk Loc Cell Info σ E := fun _ _ _ => A

/-- The blocked assertion of an `SSpec`: a thread blocked on a join of `t`, resuming at `f`, has
`Jn i x P t f`; a thread blocked on a condition has its assertion at the control it resumes at;
a thread at a barrier has none. A thread detaching a thread has the logic's own assertion
(`wtA`), which reads no blocked assertion, so the last case is never read. -/
def simpleWt (Inv : Tid → X → Perms X → C → MProp Blk Loc Cell Info)
    (Jn : Tid → X → Perms X → Tid → (R → C) → MProp Blk Loc Cell Info) (i : Tid) (x : X)
    (P : Perms X) : Wait μ C R → SAssn Blk Loc Cell Info σ E
  | .join t f => MProp.lift (Jn i x P t f)
  | .cond _ c => MProp.lift (Inv i x P c)
  | .bar _ => fun _ _ _ _ => False
  | .detach _ _ => fun _ _ _ _ => False

/-- The assertion after a step's end, for assertions on the owned memory (`nxA`). -/
abbrev nxS (L : Lens σ μ) (Inv : Tid → X → Perms X → C → MProp Blk Loc Cell Info)
    (Post : Tid → X → R → MProp Blk Loc Cell Info)
    (Jn : Tid → X → Perms X → Tid → (R → C) → MProp Blk Loc Cell Info) (i : Tid) (x : X)
    (P : Perms X) : Next σ μ C R → SAssn Blk Loc Cell Info σ E :=
  nxA L (fun i x P c => MProp.lift (Inv i x P c)) (fun i x r => MProp.lift (Post i x r)) (simpleWt Inv Jn) i x P

/-- **A pool specification whose assertions read only the owned memory**, with guarantee `True`,
a thread blocked on a condition at its assertion at the control resumed, divergence
postcondition `True`. `Jn i x P t f`: the assertion of thread `i` blocked on a join of `t`,
resuming at `f`; by default it never holds (no thread joins). -/
structure SSpec (p : Prog σ μ ε E C R M) (X : Type) where
  /-- the shared resource at a memory, owned by no thread -/
  S : μ → MProp Blk Loc Cell Info
  /-- a running thread's assertion, for its id, index and join permissions, at a control -/
  Inv : Tid → X → Perms X → C → MProp Blk Loc Cell Info
  /-- a finished thread's assertion at its result -/
  Post : Tid → X → R → MProp Blk Loc Cell Info
  /-- a thread's assertion blocked on a join of `t`, resuming at `f` -/
  Jn : Tid → X → Perms X → Tid → (R → C) → MProp Blk Loc Cell Info := fun _ _ _ _ _ _ => False
  /-- a thread's error assertion -/
  QE : Tid → SEAssn Blk Loc Cell Info ε σ E
  /-- every step satisfies the local triple, with the shared resource around it -/
  triple : ∀ i x P c, LTriple p.L (p.step i c) (withS p.L S (MProp.lift (Inv i x P c)))
    (fun nx => withS p.L S (nxS p.L Inv Post Jn i x P nx)) (QE i) (fun _ => True)
  /-- a join under the permission `P t = some xt` hands the joined thread's postcondition to the
  joiner -/
  join : ∀ i x P t f xt v a, P t = some xt → (Jn i x P t f ∗ Post t xt v) a →
    Inv i x (P.erase t) (f v) a

variable {p : Prog σ μ ε E C R M}

/-- **The pool specification of an `SSpec`**: stability by cases, each case by definition, since
no assertion reads the state; the guarantee and the wake-up trivial. -/
def SSpec.toPSpec (sp : SSpec p X) : PSpec p X where
  S := sp.S
  Inv i x P c := MProp.lift (sp.Inv i x P c)
  Post i x r := MProp.lift (sp.Post i x r)
  Wt := simpleWt sp.Inv sp.Jn
  QE i _ _ _ := sp.QE i
  D _ _ := True
  G _ _ _ := True
  triple := sp.triple
  guar _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  stable _ _ _ _ _ st _ _ _ _ _ _ _ _ h := by
    rcases st with _ | _ | (_ | _ | _) <;> exact h
  join i x P t f xt v _ _ _ _ _ _ a hxt h := sp.join i x P t f xt v a hxt h
  wake _ _ _ _ _ _ _ _ _ _ h := h

/-- A finished thread's postcondition, owned in the memory reached (`adequacy_done`). -/
theorem SSpec.adequacy_done (sp : SSpec p X) {po : POrc} {g₀ : Ghost X} {k₀ k : Cfg σ μ E C R}
    {l : List (Ev E M)} (h₀ : PInv sp.toPSpec po g₀ k₀) (hr : Reach p po k₀ l k) {j : Tid}
    {th : Thr σ μ E C R} {v : R} (hth : k.get j = some th) (hd : th.status = .done v)
    (hj : th.joined = false) :
    ∃ x, (j ∈ k₀.thr.map Thr.id → x = g₀.ix j) ∧ own (sp.Post j x v) k.mem :=
  _root_.FVM.Concurrency.adequacy_done sp.toPSpec h₀ hr hth hd hj

/-- **The start's invariant**, from the shared resource beside the first thread's assertion. -/
theorem SSpec.init (sp : SSpec p X) (po : POrc) {m : μ} {s₀ : σ} {c₀ : C} (x₀ : X) (hwf : Wf m)
    (h : own (sp.S m ∗ sp.Inv .root x₀ Perms.empty c₀) m) :
    PInv sp.toPSpec po (Ghost.start fun _ => x₀) (Cfg.init (E := E) m s₀ c₀) :=
  PInv.init sp.toPSpec po x₀ hwf h

/-! ## Defaults for the spawn and the join -/

section Defaults

variable {L : Lens σ μ} {Inv : Tid → X → Perms X → C → MProp Blk Loc Cell Info}
  {Post : Tid → X → R → MProp Blk Loc Cell Info}
  {Jn : Tid → X → Perms X → Tid → (R → C) → MProp Blk Loc Cell Info} {i : Tid} {x : X}
  {P : Perms X}

/-- **A spawn whose child gets no permissions**: the parent's assertion at its resumption with
the child's permission, beside the child's at its start, at index `x'`, for every fresh id. -/
theorem nxA_spawn {c₀ : C} {s₀ : σ} {k : Tid → C} (x' : X) {o : Orc} {s : σ} {h : List E}
    {a : Res Blk Loc Cell Info}
    (hs : ∀ n, n ≠ i → P n = none → (Inv i x (P.add n x') (k n) ∗ Inv n x' Perms.empty c₀) a) :
    nxS L Inv Post Jn i x P (.spawn c₀ s₀ k) o s h a :=
  fun n _ hn hP =>
    ⟨x', Perms.empty, Perms.empty_sub _, by rw [Perms.without_empty]; exact hs n hn hP⟩

/-- **An unordered spawn whose child gets no permissions**: the parent's assertion at its
resumption with the child's permission, on the whole resource, and the child's at its start, at
index `x'`, on the empty resource, for every fresh id. -/
theorem nxA_spawnU {c₀ : C} {s₀ : σ} {k : Tid → C} (x' : X) {o : Orc} {s : σ} {h : List E}
    {a : Res Blk Loc Cell Info}
    (hs : ∀ n, n ≠ i → P n = none →
      Inv i x (P.add n x') (k n) a ∧ Inv n x' Perms.empty c₀ Res.emp) :
    nxS L Inv Post Jn i x P (.spawn c₀ s₀ k .unsync) o s h a :=
  fun n _ hn hP =>
    ⟨x', Perms.empty, Perms.empty_sub _, by rw [Perms.without_empty]; exact hs n hn hP⟩

/-- **A join assertion**: the joined thread `t` has index `xt` and the thread resumes at `k`,
owning `A`. -/
def joinTo (P : Perms X) (t : Tid) (f : R → C) (xt : X) (k : R → C) (A : MProp Blk Loc Cell Info) :
    MProp Blk Loc Cell Info :=
  fun r => (P t = some xt ∧ ∀ v, f v = k v) ∧ A r

/-- **The join of a `joinTo` assertion**: the joined thread's postcondition beside the owned part
gives the assertion at the control resumed. -/
theorem joinTo_join {t : Tid} {f k : R → C} {xt xt' : X} {A : MProp Blk Loc Cell Info} {v : R}
    {a : Res Blk Loc Cell Info} (hxt : P t = some xt')
    (h : (joinTo P t f xt k A ∗ Post t xt' v) a)
    (hk : ∀ a, (A ∗ Post t xt v) a → Inv i x (P.erase t) (k v) a) :
    Inv i x (P.erase t) (f v) a := by
  obtain ⟨b, c, hj, ⟨⟨hP, hf⟩, hb⟩, hc⟩ := h
  rw [hP] at hxt
  cases hxt
  rw [hf v]
  exact hk a ⟨b, c, hj, hb, hc⟩

end Defaults

end FVM.Concurrency
