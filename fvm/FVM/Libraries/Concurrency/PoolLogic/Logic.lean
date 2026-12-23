import FVM.Libraries.Concurrency.PoolLogic.Logic.Ghost
import FVM.Libraries.Concurrency.Pool.PostUB

/-!
# The pool's program logic: adequacy for any number of threads, with `spawn` and `join`

A program logic for the threads of a configuration, any number of them, created by `spawn` and
awaited by `join` (docs: pool logic, "The pool specification"), over the join permissions, the
ghost state and the ghost components of `PoolLogic.Logic.Ghost`. Holds:

1. **The specification** `PSpec p X K`, at a component `K` (by default `joinGhost X`): each
   thread's steps satisfy the local triple `LTriple` of the memory layer unchanged, with a shared
   resource `S m` (owned by no thread, re-established by every step; for a lock, its word, with
   the data it protects while the lock is free)
   around the pre- and postcondition. Thread `i` of specification index `x` and view `v` (at the
   join permissions, the permissions `P` it holds) has the assertion `Inv i x v c` at control `c`,
   `Post i x r` after result `r`, `Wt i x v w` blocked for `w`, and the error assertion
   `QE i x v c` for a step from `Inv i x v c`. A step that spawns gives the parent's assertion at
   its resumption, at its view after the spawn (with the child's permission), next to the child's
   at its start, with the child's index and the view the gift gives it (`nxK`). A spawn that
   orders nothing (of kind `unsync`, starting a thread that runs beside its parent) is the same
   but for the memory: the child's assertion holds of the empty resource, since what the parent
   would pass it is not ordered before the child's events; only ghost data (its view) and pure
   facts pass. A join hands the joined thread's postcondition to the joiner, for the index its
   right names (`PSpec.join`). A thread blocked on a detach of `t` holds the right to join `t` and
   its assertion at its resumption without it (`wtOf`): the detach consumes the right and hands
   the detacher nothing. A thread blocked on a condition on the shared memory (`Wait.cond q c`)
   has `Wt i x v (.cond q c)`; its wake-up, which changes no memory, turns it into `Inv i x v c`
   once `q` holds (`PSpec.wake`). Each thread keeps a guarantee `G i` on the memory, asked of its
   steps from its assertion (`PSpec.guar`), and every thread's assertions, a blocked thread's
   included, are stable under the other threads' guarantees, for a resource that stays part of the
   memory's resource (its view).
2. **The pool invariant** `PInv sp po g k` at ghost state `g` (docs: pool logic, "The pool
   invariant"): the memory is well formed, a joined
   thread has finished, the ghost state agrees with the configuration (`K.Ok`; at the join
   permissions, `HoldOk`: every held permission is for an existing thread neither joined nor
   detached yet and held by another existing thread), the memory's resource holds the shared
   resource, every thread's assertion and the ghost state's resources, separately (`sepAll` over
   the threads' ids); a joined thread holds nothing, since its resources went to its joiner; and
   the ids form a spawn tree
   (`Cfg.IdsOk`), so the thread a spawn creates has an id no thread has.
3. **Adequacy** (`adequacy`), for every component (docs: pool logic, "Adequacy and safety"): from a
   configuration satisfying `PInv` under a pool oracle, every configuration reached by any
   interleaving under the same oracle satisfies it, at a ghost state that keeps the indices of the
   threads of the start; so a finished thread not joined satisfies its postcondition
   (`adequacy_done`), a thread error reached satisfies the erring thread's error assertion
   (`safety`), under `kindQE` for the program's own classifier (`Prog.kind`, the one the post-UB
   rule reads) it has an allowed kind, never `ub` nor `unsupported` (`safety_kind`), no join fault,
   a failed detach included, is reached (`no_join_fault`), nor a barrier fault (`no_bar_fault`; at
   the join permissions a thread at a barrier has no assertion, `PInv.no_bar_wait`), the
   scheduler-driven run ends in neither (`run_safe`), and neither rule reports UB for any model
   (`safe_no_report`), which is the hypothesis of `arb_sound`.
4. **The memory model's rely as a guarantee** (`guar_of_viaRun`): for a lawful memory model, a
   step built from requests, settled reads and blind steps that end on every run (`ViaRun`) that
   starts from an invariant state and returns a value keeps `GRel` on the global part.

The other threads' resources are the frame of the stepping thread's `LTriple`: the memory
layer's frame quantification is what makes their ownership survive the step.

**Credits.** The shared resource, owned by no thread and re-established by every step, follows the
resource invariant of P. W. O'Hearn, "Resources, Concurrency, and Local Reasoning", TCS 375, 2007;
the guarantees, and assertions stable under the other threads' guarantees, follow the
rely-guarantee reasoning of C. B. Jones, "Tentative Steps Toward a Development Method for
Interfering Programs", TOPLAS 5(4), 1983, beside separation as in V. Vafeiadis and M. Parkinson,
"A Marriage of Rely/Guarantee and Separation Logic", CONCUR 2007 (docs: credits, "The pool
logic").
-/

namespace FVM.Concurrency

open Lean.Order Std.WP
open FVM FVM.Memory FVM.SemM MemModel LawfulMemModel MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R M X : Type}

/-! ## The specification -/

/-- Provisional: the field `detached` of `K` it reads, stable at its default `joined`
(CONTRIBUTING, "Stability tiers"). Thread `i`'s assertion blocked for `w`, at index `x` and view
`v` (`wtOf` at the component): a thread blocked on a join holds the right to join the thread it
joins; a thread blocked on a condition has the specification's assertion for it; a thread making a
request has the component's assertion for it; a thread blocked on a detach holds the right to join
the thread it detaches, and its assertion at its resumption without that right. At the join
permissions it is `wtA`. -/
abbrev wtK (K : PGhost X σ μ E C R Blk Loc Cell Info)
    (Inv : Tid → X → K.V → C → SAssn Blk Loc Cell Info σ E)
    (Wt : Tid → X → K.V → Wait μ C R → SAssn Blk Loc Cell Info σ E) (i : Tid) (x : X) (v : K.V) :
    Wait μ C R → SAssn Blk Loc Cell Info σ E :=
  wtOf K.Joins K.detached K.ReqA Inv Wt i x v

/-- Provisional: the field `detached` of `K` it reads, stable at its default `joined`
(CONTRIBUTING, "Stability tiers"). Thread `j`'s assertion at a status, at index `x` and view `v`
(`stOf` at the component); at the join permissions, `stA`. -/
abbrev stK (K : PGhost X σ μ E C R Blk Loc Cell Info)
    (Inv : Tid → X → K.V → C → SAssn Blk Loc Cell Info σ E)
    (Post : Tid → X → R → SAssn Blk Loc Cell Info σ E)
    (Wt : Tid → X → K.V → Wait μ C R → SAssn Blk Loc Cell Info σ E) (j : Tid) (x : X) (v : K.V) :
    Status μ C R → SAssn Blk Loc Cell Info σ E :=
  stOf K.Joins K.detached K.ReqA Inv Post Wt j x v

/-- Thread `i`'s assertion after a step's end. A spawn gives the parent's assertion at its
resumption, at its view after the spawn, next to the child's at its start, at the view the gift
gives it, at an index `x'` the step chooses, whatever the child's oracle and for every id other
than the parent's that is fresh for the parent's view (`PGhost.Fresh`): at the join permissions,
one for which the view holds no permission. The pool's child id is the parent's next child
(`Thr.next`), which no thread has (`Cfg.IdsOk.fresh`) and which the component's law `fresh` makes
fresh for the parent's view; freshness is the spawner's, so another id that no thread has need not
be fresh. The child sees the parent's memory through its own state `s₀`. At the join permissions
the gift is the permissions the parent passes the child, and the parent keeps the others and the
child's (`nxA`).

**The unordered spawn** (kind `unsync`, starting a thread that runs beside its parent): the same,
but the child's assertion holds of the empty resource (`Res.emp`) and the parent's of the whole of
it. What the parent owns is not ordered before the child's events, so the child may receive ghost
data (its view) and pure facts only; it gets memory later by means that order it, such as the
shared resource at a guard (taken by an acquiring update after a releasing one, `PSpec.Guarded`),
a barrier, or a join. -/
def nxK (K : PGhost X σ μ E C R Blk Loc Cell Info) (L : Lens σ μ)
    (Inv : Tid → X → K.V → C → SAssn Blk Loc Cell Info σ E)
    (Post : Tid → X → R → SAssn Blk Loc Cell Info σ E)
    (Wt : Tid → X → K.V → Wait μ C R → SAssn Blk Loc Cell Info σ E) (i : Tid) (x : X) (v : K.V) :
    Next σ μ C R → SAssn Blk Loc Cell Info σ E
  | .cont c => Inv i x v c
  | .done r => Post i x r
  | .block w => wtK K Inv Wt i x v w
  | .spawn c₀ s₀ k .sync => fun o s h a =>
    ∀ n o', n ≠ i → K.Fresh i v n → ∃ (x' : X) (q : K.Gift), K.GiftOk v q ∧
      (Inv i x (K.parent v n x' q) (k n) o s h ∗ Inv n x' (K.child q) c₀ o' (L.set (L.get s) s₀) [])
        a
  | .spawn c₀ s₀ k .unsync => fun o s h a =>
    ∀ n o', n ≠ i → K.Fresh i v n → ∃ (x' : X) (q : K.Gift), K.GiftOk v q ∧
      Inv i x (K.parent v n x' q) (k n) o s h a ∧
        Inv n x' (K.child q) c₀ o' (L.set (L.get s) s₀) [] Res.emp

/-! ### At the join permissions

The assertion formers at the join permissions (`joinGhost`), by cases as their own definitions:
each is the component's (`wtK`, `stK`, `nxK` at `joinGhost X`) up to unfolding. -/

/-- Thread `i`'s assertion blocked for `w`, at index `x` with permissions `P`: a thread blocked on
a join holds the permission of the thread it joins; a thread blocked on a condition has the
specification's assertion for it. A thread at a barrier has none (`False`): the join permissions
answer no request, so a specified step never makes a barrier request (`nxA`), and a configuration
satisfying the invariant has no thread at a barrier (`PInv.no_bar_wait`). A thread detaching `t`
holds the permission to join `t`, and has its assertion at its resumption without it: the detach
consumes the permission, as a join does, and hands the detacher nothing. -/
def wtA (Inv : Tid → X → Perms X → C → SAssn Blk Loc Cell Info σ E)
    (Wt : Tid → X → Perms X → Wait μ C R → SAssn Blk Loc Cell Info σ E) (i : Tid) (x : X)
    (P : Perms X) : Wait μ C R → SAssn Blk Loc Cell Info σ E
  | .join t f => fun o s h a => (∃ xt, P t = some xt) ∧ Wt i x P (.join t f) o s h a
  | .cond q c => Wt i x P (.cond q c)
  | .bar _ => fun _ _ _ _ => False
  | .detach t k => fun o s h a => (∃ xt, P t = some xt) ∧ Inv i x (P.erase t) k o s h a

/-- Thread `j`'s assertion at a status, at index `x` with permissions `P`. -/
def stA (Inv : Tid → X → Perms X → C → SAssn Blk Loc Cell Info σ E)
    (Post : Tid → X → R → SAssn Blk Loc Cell Info σ E)
    (Wt : Tid → X → Perms X → Wait μ C R → SAssn Blk Loc Cell Info σ E) (j : Tid) (x : X)
    (P : Perms X) : Status μ C R → SAssn Blk Loc Cell Info σ E
  | .run c => Inv j x P c
  | .done r => Post j x r
  | .blocked w => wtA Inv Wt j x P w

/-- Thread `i`'s assertion after a step's end, at the join permissions. A spawn gives the parent's
assertion at its resumption, with the permission to join the child, next to the child's at its
start, with the permissions `Q` the parent passes it, at an index `x'` the step chooses, whatever
the child's oracle and for every fresh id: one other than the parent's, for which the parent holds
no permission yet (the pool's child id is the parent's next child, which no thread has,
`Cfg.IdsOk.fresh`). The child sees the parent's memory through its own state `s₀`. A spawn that
orders nothing passes the child no resource: its assertion holds of the empty resource, as at
every component (`nxK`). -/
def nxA (L : Lens σ μ) (Inv : Tid → X → Perms X → C → SAssn Blk Loc Cell Info σ E)
    (Post : Tid → X → R → SAssn Blk Loc Cell Info σ E)
    (Wt : Tid → X → Perms X → Wait μ C R → SAssn Blk Loc Cell Info σ E) (i : Tid) (x : X)
    (P : Perms X) : Next σ μ C R → SAssn Blk Loc Cell Info σ E
  | .cont c => Inv i x P c
  | .done r => Post i x r
  | .block w => wtA Inv Wt i x P w
  | .spawn c₀ s₀ k .sync => fun o s h a =>
    ∀ n o', n ≠ i → P n = none → ∃ (x' : X) (Q : Perms X), Q.Sub P ∧
      (Inv i x ((P.without Q).add n x') (k n) o s h ∗ Inv n x' Q c₀ o' (L.set (L.get s) s₀) []) a
  | .spawn c₀ s₀ k .unsync => fun o s h a =>
    ∀ n o', n ≠ i → P n = none → ∃ (x' : X) (Q : Perms X), Q.Sub P ∧
      Inv i x ((P.without Q).add n x') (k n) o s h a ∧
        Inv n x' Q c₀ o' (L.set (L.get s) s₀) [] Res.emp

/-- Without a spawn, the assertion after a step's end is the one at the status it leads to. -/
theorem nxA_eq_stA {L : Lens σ μ} {Inv : Tid → X → Perms X → C → SAssn Blk Loc Cell Info σ E}
    {Post : Tid → X → R → SAssn Blk Loc Cell Info σ E}
    {Wt : Tid → X → Perms X → Wait μ C R → SAssn Blk Loc Cell Info σ E} {i : Tid} {x : X}
    {P : Perms X} {nx : Next σ μ C R} (n : Tid) (h : nx.child (E := E) n = []) :
    nxA L Inv Post Wt i x P nx = stA Inv Post Wt i x P (nx.status n) := by
  cases nx <;> simp_all [Next.child, nxA, stA, Next.status]

/-- **A pool specification**, over specification indices `X`, at a ghost component `K` (by
default the join permissions, `joinGhost`). `S m`: the shared resource at memory `m`, owned by no
thread; `Inv i x v c`, `Post i x r`, `Wt i x v w`: the assertion of thread `i` of index `x` and
view `v`, at control `c`, after result `r`, blocked for `w`; `QE i x v c`: its error assertion for
a step from `Inv i x v c`, so it is guarded by the precondition's index, view and control; `G i`:
its guarantee on the memory, any relation, asked of the steps from the thread's assertion only.
`D i` is the divergence postcondition the triples carry; adequacy never uses it (a diverging step
has no successor), so any `D i` will do.

A thread blocked on a condition `q` (`Wait.cond q c`) has the assertion `Wt i x v (.cond q c)`,
stable under the other threads' guarantees like every other assertion (`stable`): while it waits,
the others change the memory. Its wake-up changes no memory and emits nothing, so it transfers no
resource: it only learns that `q` holds of the memory, and turns its assertion into `Inv` at the
control it resumes at (`wake`). The access that blocked (a lock's read-modify-write) is retried
by a step of its own, whose triple moves the resources. A step ends only as the component allows
(`ends`), and the component's moves get what they need of the assertions (`ob`); both hold by
default at the join permissions. -/
structure PSpec (p : Prog σ μ ε E C R M) (X : Type)
    (K : PGhost X σ μ E C R Blk Loc Cell Info := joinGhost X) where
  /-- the shared resource at a memory, owned by no thread -/
  S : μ → MProp Blk Loc Cell Info
  /-- a running thread's assertion, for its id, index and view, at a control -/
  Inv : Tid → X → K.V → C → SAssn Blk Loc Cell Info σ E
  /-- a finished thread's assertion at its result; a join hands it to the joiner -/
  Post : Tid → X → R → SAssn Blk Loc Cell Info σ E
  /-- a blocked thread's assertion, for the reason it waits -/
  Wt : Tid → X → K.V → Wait μ C R → SAssn Blk Loc Cell Info σ E
  /-- a thread's error assertion, for a step from its assertion at an index, a view and a
  control -/
  QE : Tid → X → K.V → C → SEAssn Blk Loc Cell Info ε σ E
  /-- a thread's divergence postcondition; adequacy never reads it -/
  D : Tid → DivPost E
  /-- a thread's guarantee: how one of its steps may change the shared memory -/
  G : Tid → μ → μ → Prop
  /-- every step satisfies the local triple, with the shared resource around it -/
  triple : ∀ i x v c, LTriple p.L (p.step i c) (withS p.L S (Inv i x v c))
    (fun nx => withS p.L S (nxK K p.L Inv Post Wt i x v nx)) (QE i x v c) (D i)
  /-- every returning step from a state where the stepping thread owns its assertion, with the
  shared resource, keeps the guarantee -/
  guar : ∀ i x v c o s h l r s', Wf (p.L.get s) →
    own (withS p.L S (Inv i x v c) o s h) (p.L.get s) →
    (p.step i c).run o s = .ret l (.ok r, s') → G i (p.L.get s) (p.L.get s')
  /-- thread `j`'s assertions are stable under another thread's guarantee, for a resource that
  stays part of the view -/
  stable : ∀ i j, i ≠ j → ∀ x v (st : Status μ C R) o s h a m', G i (p.L.get s) m' → Wf m' →
    ViewPart a m' → stK K Inv Post Wt j x v st o s h a →
    stK K Inv Post Wt j x v st o (p.L.set m' s) h a
  /-- a join under the right `K.Joins v t xt` hands the joined thread's postcondition at index
  `xt` to the joiner, at its view after the join -/
  join : ∀ i x v t f xt r o s h o' s' h' a, K.Joins v t xt →
    (Wt i x v (.join t f) o s h ∗ Post t xt r o' s' h') a → Inv i x (K.joined v t) (f r) o s h a
  /-- a wake-up on a condition that holds of the thread's memory turns its blocked assertion into
  its assertion at the control it resumes at -/
  wake : ∀ i x v q c o s h a, q (p.L.get s) = true → Wt i x v (.cond q c) o s h a →
    Inv i x v c o s h a
  /-- every returning step from the thread's assertion ends as its view allows -/
  ends : ∀ i x v c o s h l nx s', Wf (p.L.get s) →
    own (withS p.L S (Inv i x v c) o s h) (p.L.get s) →
    (p.step i c).run o s = .ret l (.ok nx, s') → K.EndOk x v nx := by intros; trivial
  /-- what the assertions owe the component's moves -/
  ob : K.Ob Inv Wt := by exact trivial

variable {p : Prog σ μ ε E C R M} {K : PGhost X σ μ E C R Blk Loc Cell Info}

/-- Without a spawn, the assertion after a step's end is the one at the status it leads to. -/
theorem nxK_eq_stK {L : Lens σ μ} {Inv : Tid → X → K.V → C → SAssn Blk Loc Cell Info σ E}
    {Post : Tid → X → R → SAssn Blk Loc Cell Info σ E}
    {Wt : Tid → X → K.V → Wait μ C R → SAssn Blk Loc Cell Info σ E} {i : Tid} {x : X}
    {v : K.V} {nx : Next σ μ C R} (n : Tid) (h : nx.child (E := E) n = []) :
    nxK K L Inv Post Wt i x v nx = stK K Inv Post Wt i x v (nx.status n) := by
  cases nx <;> simp_all [Next.child, nxK, stK, wtK, stOf, Next.status]

/-- Thread `j`'s assertion in a configuration, at the ghost state `g`; a joined thread holds
nothing. -/
def threadAssn (sp : PSpec p X K) (po : POrc) (g : K.St) (k : Cfg σ μ E C R) (j : Tid) :
    MProp Blk Loc Cell Info :=
  match k.get j with
  | none => emp
  | some th =>
    if th.joined then emp
    else stK K sp.Inv sp.Post sp.Wt j (K.ix g j) (K.view g j) th.status (po.thr j)
      (k.stateOf p th) th.hist

/-- **The pool invariant** at ghost state `g`: the memory satisfies `Wf`, only finished threads
have been joined, the ghost state agrees with the configuration (`K.Ok`; at the join permissions,
`HoldOk`), the view holds the shared resource, every thread's assertion and the resources the
ghost state holds, separately, and the ids form a spawn tree. -/
def PInv (sp : PSpec p X K) (po : POrc) (g : K.St) (k : Cfg σ μ E C R) : Prop :=
  Wf k.mem ∧ JoinedDone k ∧ K.Ok g k ∧
    own (sp.S k.mem ∗ (sepAll (k.thr.map Thr.id) (threadAssn sp po g k) ∗ K.Hold g k)) k.mem ∧
      k.IdsOk

theorem threadAssn_of {sp : PSpec p X K} {po : POrc} {g : K.St} {k : Cfg σ μ E C R} {j : Tid}
    {th : Thr σ μ E C R} (h : k.get j = some th) (hj : th.joined = false) :
    threadAssn sp po g k j =
      stK K sp.Inv sp.Post sp.Wt j (K.ix g j) (K.view g j) th.status (po.thr j) (k.stateOf p th)
        th.hist := by
  simp [threadAssn, h, hj]

section Rearrange

variable {Blk Loc Cell Info : Type}

theorem pinv_pre_eq (S A O B : MProp Blk Loc Cell Info) :
    (S ∗ ((A ∗ O) ∗ B)) = ((O ∗ B) ∗ (S ∗ A)) := by ac_rfl

theorem pinv_post_eq (S A O B : MProp Blk Loc Cell Info) :
    ((O ∗ B) ∗ (S ∗ A)) = (S ∗ ((A ∗ O) ∗ B)) := by ac_rfl

theorem pinv_spawn_eq (S A O B N : MProp Blk Loc Cell Info) :
    ((O ∗ B) ∗ (S ∗ (A ∗ N))) = (S ∗ ((A ∗ (O ∗ N)) ∗ B)) := by ac_rfl

theorem pinv_pick_eq (S A O B : MProp Blk Loc Cell Info) :
    (S ∗ ((A ∗ O) ∗ B)) = ((S ∗ O) ∗ (A ∗ B)) := by ac_rfl

theorem pinv_out_eq (S A O B : MProp Blk Loc Cell Info) :
    (S ∗ ((A ∗ O) ∗ B)) = (A ∗ (S ∗ (O ∗ B))) := by ac_rfl

end Rearrange

/-- **The invariant at the start** of a pool of one thread, of index `x₀`: its precondition next
to the shared resource. -/
theorem PInv.init (sp : PSpec p X K) (po : POrc) {m : μ} {s₀ : σ} {c₀ : C} (x₀ : X) (hwf : Wf m)
    (h : own (sp.S m ∗ sp.Inv .root x₀ K.empty c₀ (po.thr .root) (p.L.set m s₀) []) m) :
    PInv sp po (K.start x₀) (Cfg.init (E := E) m s₀ c₀) := by
  refine ⟨hwf, fun j th hj hjt => ?_, K.start_ok x₀ m s₀ c₀, ?_, Cfg.init_idsOk _ _ _⟩
  · have hf : th.joined = false := by
      simp only [Cfg.init, Cfg.get, List.find?_cons, List.find?_nil] at hj
      split at hj <;> cases hj; rfl
    rw [hf] at hjt; cases hjt
  · have hTA : sepAll ((Cfg.init (R := R) (E := E) m s₀ c₀).thr.map Thr.id)
        (threadAssn sp po (K.start x₀) (Cfg.init m s₀ c₀)) =
        (sp.Inv .root x₀ K.empty c₀ (po.thr .root) (p.L.set m s₀) [] ∗ emp) := by
      simp [sepAll, threadAssn, Cfg.init, Cfg.get, stK, stOf, Cfg.stateOf, K.start_ix,
        K.start_view] <;> rfl
    rw [hTA, sep_emp, K.start_hold, sep_emp]
    exact h

/-! ## One move -/

/-- The others' assertions, carried to the memory after thread `i`'s step by stability, and to a
ghost state that agrees with the old one on them. -/
theorem others_conv (sp : PSpec p X K) (po : POrc) {g g' : K.St} {k k' : Cfg σ μ E C R}
    {i : Tid} {ts : List Tid} (hg : sp.G i k.mem k'.mem) (hwf : Wf k'.mem)
    (hsame : ∀ j ∈ ts, j ≠ i → k'.get j = k.get j)
    (hgh : ∀ j ∈ ts, j ≠ i → K.ix g' j = K.ix g j ∧ K.view g' j = K.view g j) :
    ∀ a, ViewPart a k'.mem → sepAll ts (upd (threadAssn sp po g k) i emp) a →
      sepAll ts (upd (threadAssn sp po g' k') i emp) a := by
  refine sepAll_conv fun j hj a ha hA => ?_
  by_cases hij : j = i
  · subst hij; simpa using hA
  rw [upd_ne _ _ hij] at hA ⊢
  obtain ⟨hx, hP⟩ := hgh j hj hij
  unfold threadAssn at hA ⊢
  rw [hsame j hj hij, hx, hP]
  cases hth : k.get j with
  | none => rw [hth] at hA; exact hA
  | some th =>
    rw [hth] at hA
    dsimp only at hA ⊢
    by_cases hjt : th.joined = true
    · simpa [hjt] using hA
    · simp only [hjt, ite_false, Bool.false_eq_true] at hA ⊢
      have := sp.stable i j (Ne.symm hij) (K.ix g j) (K.view g j) th.status (po.thr j)
        (k.stateOf p th) th.hist a k'.mem (by simp only [Cfg.stateOf, p.L.get_set]; exact hg) hwf
        ha hA
      simpa only [Cfg.stateOf, p.L.set_set] using this

@[simp] theorem wake_mem (k : Cfg σ μ E C R) (i t : Tid) (th u : Thr σ μ E C R) (c : C) :
    (k.wake i t th u c).mem = k.mem := rfl

@[simp] theorem unblock_mem (k : Cfg σ μ E C R) (i : Tid) (th : Thr σ μ E C R) (c : C) :
    (k.unblock i th c).mem = k.mem := rfl

/-- The stepping thread's precondition, with the shared resource; the other threads and the
resources the ghost state holds are the frame. -/
theorem PInv.pre (sp : PSpec p X K) {po : POrc} {g : K.St} {k : Cfg σ μ E C R} {i : Tid}
    {th : Thr σ μ E C R} {c : C} (hk : PInv sp po g k) (hth : k.get i = some th)
    (hst : th.status = .run c) :
    Wf (p.L.get (k.stateOf p th)) ∧ own ((sepAll (k.thr.map Thr.id)
      (upd (threadAssn sp po g k) i emp) ∗ K.Hold g k) ∗ withS p.L sp.S
        (sp.Inv i (K.ix g i) (K.view g i) c) (po.thr i) (k.stateOf p th) th.hist)
        (p.L.get (k.stateOf p th)) := by
  obtain ⟨hwf, hjd, -, hown, hok⟩ := hk
  have hthj : th.joined = false := joined_false hjd hth (by rw [hst]; intro r h; cases h)
  have hget : p.L.get (k.stateOf p th) = k.mem := p.L.get_set _ _
  rw [sepAll_pick _ (Cfg.mem_ids_of_get hth) hok.nodup, threadAssn_of hth hthj, hst] at hown
  rw [hget]
  refine ⟨hwf, own_congr ?_ hown⟩
  simp only [withS, hget, stK, stOf]
  rw [pinv_pre_eq]

/-- **A barrier move that does not fault** keeps the memory, the threads' ids and every other
thread's entry, and the moving thread's state, history and joined flag. -/
theorem Cfg.barMove_keeps {k k' : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R} {r : BarReq C}
    {l : List (Ev E M)} (hth : k.get i = some th)
    (h : k.barMove (ε := ε) i th r = some (.ret l (.ok (), k'))) :
    k'.mem = k.mem ∧ k'.thr.map Thr.id = k.thr.map Thr.id ∧ (∀ j, j ≠ i → k'.get j = k.get j) ∧
      ∃ th' : Thr σ μ E C R, k'.get i = some th' ∧ th'.st = th.st ∧ th'.hist = th.hist ∧
        th'.joined = th.joined := by
  obtain ⟨pe, st, -, -, hmem, hthr⟩ := Cfg.barMove_ok h
  have key : ∀ th₁ : Thr σ μ E C R, th₁.id = th.id → th₁.st = th.st → th₁.hist = th.hist →
      th₁.joined = th.joined → k'.thr = (k.upd i th₁).thr →
      k'.thr.map Thr.id = k.thr.map Thr.id ∧ (∀ j, j ≠ i → k'.get j = k.get j) ∧
        ∃ th' : Thr σ μ E C R, k'.get i = some th' ∧ th'.st = th.st ∧ th'.hist = th.hist ∧
          th'.joined = th.joined := by
    intro th₁ hid hs hh hj ht
    have hid' : th₁.id = i := hid.trans (Cfg.get_id hth)
    refine ⟨by rw [ht]; exact Cfg.ids_upd _ hid', fun j hji => ?_, th₁, ?_, hs, hh, hj⟩
    · rw [Cfg.get_of_thr (k := k.upd i th₁) ht, Cfg.get_upd_ne _ hid' hji]
    · rw [Cfg.get_of_thr (k := k.upd i th₁) ht, Cfg.get_upd_self hth hid']
  refine ⟨hmem, ?_⟩
  rcases hthr with ⟨-, h⟩ | ⟨-, h⟩
  · exact key { th with status := st } rfl rfl rfl rfl h
  · exact key { th with kids := th.kids + 1, status := st } rfl rfl rfl rfl h

/-- **A detach of another thread**: the detacher running at `c`, the detached thread marked, the
others as they were. -/
theorem Cfg.get_detachT_ne (k : Cfg σ μ E C R) {i t : Tid} {th u : Thr σ μ E C R} (c : C)
    (hth : k.get i = some th) (hu : k.get t = some u) (hti : t ≠ i) (j : Tid) :
    (k.detachT i t th u c).get j =
      if j = i then some { th with status := .run c }
      else if j = t then some { u with detached := true } else k.get j := by
  rw [Cfg.get_detachT k c hth hu]
  simp [hti]

/-- **A thread blocked on a join or a detach of `t` holds the right to join `t`**, in a
configuration satisfying the invariant (`wtOf`). -/
theorem PInv.wait_right (sp : PSpec p X K) {po : POrc} {g : K.St} {k : Cfg σ μ E C R}
    (hk : PInv sp po g k) {i t : Tid} {th : Thr σ μ E C R} (hth : k.get i = some th)
    (hw : (∃ f, th.status = .blocked (.join t f)) ∨ ∃ c, th.status = .blocked (.detach t c)) :
    ∃ xt, K.Joins (K.view g i) t xt := by
  obtain ⟨-, hjd, -, hown, hok⟩ := hk
  have hthj : th.joined = false := joined_false hjd hth (by
    rcases hw with ⟨_, hst⟩ | ⟨_, hst⟩ <;> rw [hst] <;> intro r h <;> cases h)
  rw [sepAll_pick _ (Cfg.mem_ids_of_get hth) hok.nodup, threadAssn_of hth hthj] at hown
  rcases hw with ⟨_, hst⟩ | ⟨_, hst⟩ <;> rw [hst] at hown <;>
  exact own_elim hown fun r hr => sep_elim_right hr fun b hb => sep_elim_left hb fun a ha =>
    sep_elim_left ha fun _ h => h.1

/-- **One move keeps the pool invariant**, at a ghost state that keeps the indices of the threads
there were. A running thread's step: the other threads' assertions and the resources the ghost
state holds are the frame of its `LTriple`, the others carried to the new memory by stability and
the guarantee; a spawned child's assertion, its index and view come from the step's
postcondition and the component's spawn (`K.spawn`); the child's id, the parent's next child,
is one no thread has (`Cfg.IdsOk.fresh`), so fresh for the parent's view (`K.fresh`). A join: the
joiner's right is consumed (`K.join`), and the joined thread's postcondition at the index the right
names goes to the joiner. A wake-up on a condition: the memory and the others stay, and the
thread's blocked assertion becomes its assertion at its resumption (`PSpec.wake`). An answer to a
request: the component's move (`K.bar_step`). A detach: the detacher's right is consumed
(`K.ok_detach`, at the join's ghost update), and its assertion at its resumption, on the same
resource, is the one its blocked assertion carries. -/
theorem PInv.step (sp : PSpec p X K) {po : POrc} {g : K.St} {k k' : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} (hk : PInv sp po g k) (hs : MoveOk p po k i l k') :
    ∃ g' : K.St, PInv sp po g' k' ∧ ∀ j ∈ k.thr.map Thr.id, K.ix g' j = K.ix g j := by
  have hok' : k'.IdsOk := hs.cases.idsOk hk.2.2.2.2
  cases hs.cases with
  | @step th c l₁ nx s' hth hst hr hf =>
    have hpre := hk.pre sp hth hst
    obtain ⟨hwf, hjd, hgo, -, hok⟩ := hk
    have hid := Cfg.get_id hth
    have hi := Cfg.mem_ids_of_get hth
    have hthm := Cfg.get_mem hth
    have hthj : th.joined = false := joined_false hjd hth (by rw [hst]; intro r h; cases h)
    have hget : p.L.get (k.stateOf p th) = k.mem := p.L.get_set _ _
    have hw := (sp.triple i (K.ix g i) (K.view g i) c
      (sepAll (k.thr.map Thr.id) (upd (threadAssn sp po g k) i emp) ∗ K.Hold g k)).le_wp (po.thr i)
      (k.stateOf p th) th.hist hpre
    rw [SemM.wp_eq, hr] at hw
    obtain ⟨hwf', hown''⟩ := hw
    dsimp only at hown''
    have hpre' := own_weaken (own_congr (sep_comm _ _) hpre.2)
    have hg : sp.G i k.mem (p.L.get s') := by
      have := sp.guar i (K.ix g i) (K.view g i) c (po.thr i) (k.stateOf p th) th.hist l₁ nx s'
        hpre.1 hpre' hr
      rwa [hget] at this
    have hend : K.EndOk (K.ix g i) (K.view g i) nx :=
      sp.ends i (K.ix g i) (K.view g i) c (po.thr i) (k.stateOf p th) th.hist l₁ nx s' hpre.1 hpre'
        hr
    have hmem : (k.after p i th l₁ s' nx).mem = p.L.get s' := rfl
    have hbars : (k.after p i th l₁ s' nx).bars = k.bars := rfl
    have hself : (k.after p i th l₁ s' nx).get i =
        some { th with kids := nx.kids th.kids, st := s', hist := th.hist ++ l₁,
                       status := nx.status th.next } := by
      rw [Cfg.get_after p k hth, ite_eq_left rfl]
    have hview : (k.after p i th l₁ s' nx).stateOf p
        { th with kids := nx.kids th.kids, st := s', hist := th.hist ++ l₁,
                  status := nx.status th.next } = s' := by
      simp only [Cfg.stateOf, hmem, p.L.set_get]
    have hjd' := after_joinedDone p l₁ s' nx hjd hth hthj
    have hother : ∀ j ∈ k.thr.map Thr.id, j ≠ i → (k.after p i th l₁ s' nx).get j = k.get j := by
      intro j hj hji
      rw [Cfg.get_after p k hth, ite_eq_right hji]
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hj
      obtain ⟨w, hw'⟩ := Cfg.has_iff.mp (Cfg.get_isSome_of_mem hv)
      rw [hw']; rfl
    simp only [withS] at hown''
    by_cases hch : nx.child (E := E) th.next = []
    · -- no spawn: the ghost state stays
      have hids : (k.after p i th l₁ s' nx).thr.map Thr.id = k.thr.map Thr.id := by
        simp only [Cfg.after, Cfg.save, hch, List.append_nil]
        exact Cfg.ids_upd _ (by simpa using hid)
      have hconv := own_frame_conv (R' := sepAll (k.thr.map Thr.id)
          (upd (threadAssn sp po g (k.after p i th l₁ s' nx)) i emp) ∗
            K.Hold g (k.after p i th l₁ s' nx))
        (fun a ha h => by
          rw [K.hold_bars g k _ hbars]
          exact sep_conv (others_conv sp po (g' := g) (k' := k.after p i th l₁ s' nx) hg
            (by rw [hmem]; exact hwf') hother fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ h => h) a ha h)
        hown''
      have hTi : threadAssn sp po g (k.after p i th l₁ s' nx) i =
          stK K sp.Inv sp.Post sp.Wt i (K.ix g i) (K.view g i) (nx.status th.next) (po.thr i) s'
            (th.hist ++ l₁) := by
        rw [threadAssn_of hself hthj, hview]
      refine ⟨g, ⟨hwf', hjd', K.ok_step p po g k i th c l₁ nx s' hgo hjd hok hth hst hr hf hch hend,
        ?_, hok'⟩, fun _ _ => rfl⟩
      rw [nxK_eq_stK th.next hch] at hconv
      rw [hmem, hids, sepAll_pick _ hi hok.nodup, hTi]
      exact own_congr (pinv_post_eq _ _ _ _) hconv
    · -- a spawn: the child gets the index and the view the step chose, the parent its view
      cases nx with
      | cont _ => simp [Next.child] at hch
      | done _ => simp [Next.child] at hch
      | block _ => simp [Next.child] at hch
      | spawn c₀ s₀ f kd =>
        clear hch
        -- an unordered spawn's child holds the empty resource: the form of an ordered one
        replace hown'' : own ((sepAll (k.thr.map Thr.id) (upd (threadAssn sp po g k) i emp) ∗
            K.Hold g k) ∗ (sp.S (p.L.get s') ∗ fun a => ∀ n o', n ≠ i →
              K.Fresh i (K.view g i) n → ∃ (x' : X) (q : K.Gift), K.GiftOk (K.view g i) q ∧
                (sp.Inv i (K.ix g i) (K.parent (K.view g i) n x' q) (f n) (po.thr i) s'
                  (th.hist ++ l₁) ∗
                sp.Inv n x' (K.child q) c₀ o' (p.L.set (p.L.get s') s₀) []) a))
            (p.L.get s') := by
          cases kd
          · exact hown''
          · refine own_mono (sep_mono (sep_mono fun a ha n o' hn hf => ?_)) hown''
            obtain ⟨x', q, hq, h1, h2⟩ := ha n o' hn hf
            exact ⟨x', q, hq, a, Res.emp, (Res.Join.emp_left_iff.2 rfl).comm, h1, h2⟩
        have hfresh : k.get th.next = none := hok.fresh hthm
        have hni : th.next ≠ i := by rw [← hid]; exact Tid.child_ne_self _ _
        have hfreeP : K.Fresh i (K.view g i) th.next :=
          K.fresh g k i th c hgo hth hst hfresh
        have hown3 := own_mono (sep_mono (sep_mono fun a ha =>
          ha th.next (po.thr th.next) hni hfreeP)) hown''
        have hown4 : own ((sepAll (k.thr.map Thr.id) (upd (threadAssn sp po g k) i emp) ∗
            K.Hold g k) ∗
            fun r => ∃ xq : X × K.Gift, K.GiftOk (K.view g i) xq.2 ∧ (sp.S (p.L.get s') ∗
              (sp.Inv i (K.ix g i) (K.parent (K.view g i) th.next xq.1 xq.2) (f th.next)
                (po.thr i) s' (th.hist ++ l₁) ∗
              sp.Inv th.next xq.1 (K.child xq.2) c₀ (po.thr th.next) (p.L.set (p.L.get s') s₀)
                [])) r) (p.L.get s') :=
          own_mono (sep_mono fun r ⟨a, b, hab, hS, x', q, hq, hx'⟩ =>
            ⟨(x', q), hq, a, b, hab, hS, hx'⟩) hown3
        obtain ⟨⟨x', q⟩, hown5⟩ := own_sep_exists hown4
        have hq : K.GiftOk (K.view g i) q :=
          own_elim hown5 fun _ hr => sep_elim_right hr fun _ hb => hb.1
        replace hown5 := own_mono (sep_mono fun _ hb => hb.2) hown5
        obtain ⟨hvi, hvn, hvo⟩ := K.view_spawn g k i th c x' q hgo hth hst hfresh hq
        have hnotin : th.next ∉ k.thr.map Thr.id := fun h => by
          obtain ⟨v, hv, hvn⟩ := List.mem_map.mp h
          have := Cfg.get_isSome_of_mem hv
          rw [hvn] at this
          simp [Cfg.has, hfresh] at this
        have hids : (k.after p i th l₁ s' (.spawn c₀ s₀ f kd)).thr.map Thr.id =
            k.thr.map Thr.id ++ [th.next] := by
          simp only [Cfg.after, Cfg.save, Next.child, List.map_append, List.map_cons, List.map_nil]
          rw [Cfg.ids_upd _ (by simpa using hid)]
        have hixo : ∀ j, j ≠ th.next → K.ix (K.spawn g i th.next x' q) j = K.ix g j :=
          fun j hj => by rw [K.ix_spawn, ite_eq_right hj]
        have hgh : ∀ j ∈ k.thr.map Thr.id, j ≠ i →
            K.ix (K.spawn g i th.next x' q) j = K.ix g j ∧
              K.view (K.spawn g i th.next x' q) j = K.view g j :=
          fun j hj hji =>
            have hjn : j ≠ th.next := fun h => hnotin (h ▸ hj)
            ⟨hixo j hjn, hvo j hji hjn⟩
        have hconv := own_frame_conv (R' := sepAll (k.thr.map Thr.id)
            (upd (threadAssn sp po (K.spawn g i th.next x' q)
              (k.after p i th l₁ s' (.spawn c₀ s₀ f kd))) i emp) ∗
              K.Hold (K.spawn g i th.next x' q) (k.after p i th l₁ s' (.spawn c₀ s₀ f kd)))
          (fun a ha h => by
            rw [K.hold_spawn, K.hold_bars g k _ hbars]
            exact sep_conv (others_conv sp po (g' := K.spawn g i th.next x' q)
              (k' := k.after p i th l₁ s' (.spawn c₀ s₀ f kd)) hg (by rw [hmem]; exact hwf')
              hother hgh) (fun _ _ h => h) a ha h) hown5
        have hTi : threadAssn sp po (K.spawn g i th.next x' q)
            (k.after p i th l₁ s' (.spawn c₀ s₀ f kd)) i =
            sp.Inv i (K.ix g i) (K.parent (K.view g i) th.next x' q) (f th.next) (po.thr i) s'
              (th.hist ++ l₁) := by
          rw [threadAssn_of hself hthj, hview, hvi, hixo i (Ne.symm hni)]
          rfl
        have hnget : (k.after p i th l₁ s' (.spawn c₀ s₀ f kd)).get th.next =
            some { id := th.next, st := s₀, status := .run c₀ } := by
          rw [Cfg.get_after p k hth, ite_eq_right hni, hfresh]
          simp [Next.child]
        have hTn : threadAssn sp po (K.spawn g i th.next x' q)
            (k.after p i th l₁ s' (.spawn c₀ s₀ f kd))
            th.next = sp.Inv th.next x' (K.child q) c₀ (po.thr th.next)
              (p.L.set (p.L.get s') s₀) [] := by
          rw [threadAssn_of hnget rfl, hvn, K.ix_spawn, ite_eq_left rfl]
          simp [stK, stOf, Cfg.stateOf, hmem]
        have hO : sepAll (k.thr.map Thr.id ++ [th.next])
              (upd (threadAssn sp po (K.spawn g i th.next x' q)
              (k.after p i th l₁ s' (.spawn c₀ s₀ f kd))) i emp) =
            (sepAll (k.thr.map Thr.id) (upd (threadAssn sp po (K.spawn g i th.next x' q)
              (k.after p i th l₁ s' (.spawn c₀ s₀ f kd))) i emp) ∗
              threadAssn sp po (K.spawn g i th.next x' q) (k.after p i th l₁ s' (.spawn c₀ s₀ f kd))
                th.next) := by
          rw [sepAll_snoc, upd_ne _ _ hni]
        refine ⟨K.spawn g i th.next x' q, ⟨hwf', hjd',
          K.ok_spawn p po g k i th c l₁ c₀ s₀ f s' x' q kd hgo hjd hok hth hst hr hq, ?_, hok'⟩,
          fun j hj => hixo j fun h => hnotin (h ▸ hj)⟩
        rw [hmem, hids, sepAll_pick (i := i) _ (List.mem_append_left _ hi)
          (by rw [← hids]; exact hok'.nodup), hO, hTi, hTn]
        exact own_congr (pinv_spawn_eq _ _ _ _ _) hconv
  | @join th u t f v hth hst hu hus huj =>
    obtain ⟨hwf, hjd, hgo, hown, hok⟩ := hk
    have hit := join_ne hth hst hu hus
    have hti : t ≠ i := Ne.symm hit
    have hi := Cfg.mem_ids_of_get hth
    have ht := Cfg.mem_ids_of_get hu
    have hthj : th.joined = false := joined_false hjd hth (by rw [hst]; intro r h; cases h)
    -- the joiner holds the right to join `t`
    rw [sepAll_pick _ hi hok.nodup, sepAll_pick (upd _ i emp) ht hok.nodup, upd_ne _ _ hti,
      threadAssn_of hth hthj, threadAssn_of hu huj, hst, hus] at hown
    obtain ⟨xt, hJ⟩ : ∃ xt, K.Joins (K.view g i) t xt :=
      own_elim hown fun r hr => sep_elim_right hr fun b hb => sep_elim_left hb fun a ha =>
        sep_elim_left ha fun _ h => h.1
    obtain rfl := K.join_ix g k i t xt hgo hJ
    obtain ⟨hvi, hvo⟩ := K.view_join g k i t _ u v hgo hu hus huj hJ
    have hw := Cfg.get_wake k (f v) hth hu hit
    have hids : (k.wake i t th u (f v)).thr.map Thr.id = k.thr.map Thr.id := by
      unfold Cfg.wake
      rw [Cfg.ids_upd _ (by simpa using Cfg.get_id hth),
        Cfg.ids_upd _ (by simpa using Cfg.get_id hu)]
    refine ⟨K.join g i t, ⟨hwf, ?_, K.ok_join g k i th u t f v _ hgo hjd hok hth hst hu hus huj hJ,
      ?_, hok'⟩, fun j _ => by rw [K.ix_join]⟩
    · intro j w hw' hwj
      rw [hw] at hw'
      split at hw'
      · cases hw'; simp [hthj] at hwj
      · split at hw'
        · cases hw'; exact ⟨v, hus⟩
        · exact hjd j w hw' hwj
    · show own (sp.S k.mem ∗ (sepAll _ _ ∗ _)) k.mem
      have hTi : threadAssn sp po (K.join g i t) (k.wake i t th u (f v)) i =
          sp.Inv i (K.ix g i) (K.joined (K.view g i) t) (f v) (po.thr i) (k.stateOf p th)
            th.hist := by
        simp only [threadAssn, hw, ite_true, hthj, Bool.false_eq_true, ite_false, stK, stOf,
          Cfg.stateOf, wake_mem, hvi, K.ix_join_apply]
      have hTt : threadAssn sp po (K.join g i t) (k.wake i t th u (f v)) t = emp := by
        simp [threadAssn, hw, hti]
      have hrest : sepAll (k.thr.map Thr.id)
          (upd (upd (threadAssn sp po (K.join g i t) (k.wake i t th u (f v))) i emp) t emp) =
          sepAll (k.thr.map Thr.id) (upd (upd (threadAssn sp po g k) i emp) t emp) := by
        refine sepAll_congr fun j hj => ?_
        by_cases hji : j = i
        · subst hji; simp [upd, hti.symm]
        · by_cases hjt : j = t
          · subst hjt; simp [upd]
          · simp only [upd, hji, hjt, ite_false]
            simp only [threadAssn, hw, hji, hjt, ite_false, Cfg.stateOf, wake_mem, hvo j hji hjt,
              K.ix_join_apply]
            try rfl
      rw [hids, sepAll_pick _ hi hok.nodup, sepAll_pick (upd _ i emp) ht hok.nodup, upd_ne _ _ hti,
        hTt, hTi, hrest, K.hold_join, K.hold_bars g k (k.wake i t th u (f v)) rfl]
      refine own_mono (sep_mono fun a ha => ?_) hown
      obtain ⟨b, d, hbd, hb, hd⟩ := ha
      refine ⟨b, d, hbd, ?_, hd⟩
      rw [emp_sep]
      rw [← sep_assoc] at hb
      obtain ⟨x, y, hxy, hx, hy⟩ := hb
      obtain ⟨a₁, a₂, h₁₂, ⟨-, hW⟩, hP⟩ := hx
      exact ⟨x, y, hxy, sp.join i (K.ix g i) (K.view g i) t f (K.ix g t) v _ _ _ _ _ _ x hJ
        ⟨a₁, a₂, h₁₂, hW, hP⟩, hy⟩
  | @wake th q c hth hst hq =>
    obtain ⟨hwf, hjd, hgo, hown, hok⟩ := hk
    have hi := Cfg.mem_ids_of_get hth
    have hthj : th.joined = false := joined_false hjd hth (by rw [hst]; intro r h; cases h)
    have hu := Cfg.get_unblock k c hth
    have hids : (k.unblock i th c).thr.map Thr.id = k.thr.map Thr.id :=
      Cfg.ids_upd _ (by simpa using Cfg.get_id hth)
    refine ⟨g, ⟨hwf, fun j u hu' huj => ?_, K.ok_wake g k i th q c hgo hjd hok hth hst hq, ?_,
      hok'⟩, fun _ _ => rfl⟩
    · rw [hu] at hu'
      split at hu'
      · cases hu'; simp [hthj] at huj
      · exact hjd j u hu' huj
    · show own (sp.S k.mem ∗ (sepAll _ _ ∗ _)) k.mem
      have hTi : threadAssn sp po g (k.unblock i th c) i =
          sp.Inv i (K.ix g i) (K.view g i) c (po.thr i) (k.stateOf p th) th.hist := by
        simp only [threadAssn, hu, ite_true, hthj, Bool.false_eq_true, ite_false, stK, stOf]
        try rfl
      have hrest : sepAll (k.thr.map Thr.id) (upd (threadAssn sp po g (k.unblock i th c)) i emp) =
          sepAll (k.thr.map Thr.id) (upd (threadAssn sp po g k) i emp) := by
        refine sepAll_congr fun j _ => ?_
        by_cases hji : j = i
        · subst hji; simp [upd]
        · simp only [upd, hji, ite_false, threadAssn, hu]
          try rfl
      rw [sepAll_pick _ hi hok.nodup, threadAssn_of hth hthj, hst] at hown
      rw [hids, sepAll_pick _ hi hok.nodup, hTi, hrest, K.hold_bars g k (k.unblock i th c) rfl]
      refine own_mono (sep_mono fun a ha => ?_) hown
      obtain ⟨b, d, hbd, hb, hd⟩ := ha
      obtain ⟨x, y, hxy, hx, hy⟩ := hb
      exact ⟨b, d, hbd, ⟨x, y, hxy, sp.wake i (K.ix g i) (K.view g i) q c _ _ _ x
        (by simp only [Cfg.stateOf, p.L.get_set]; exact hq) hx, hy⟩, hd⟩
  | @bar th r _ _ hth hst hb =>
    obtain ⟨hwf, hjd, hgo, hown, hok⟩ := hk
    have hi := Cfg.mem_ids_of_get hth
    have hthj : th.joined = false := joined_false hjd hth (by rw [hst]; intro r h; cases h)
    obtain ⟨hmem, hids, hoth, th', hth', hst', hhist, hj'⟩ := Cfg.barMove_keeps hth hb
    have hth'j : th'.joined = false := hj'.trans hthj
    rw [sepAll_pick _ hi hok.nodup, threadAssn_of hth hthj, hst, pinv_pick_eq] at hown
    obtain ⟨b, d, hv, b₁, b₂, hj₁₂, hSO, hAH⟩ := hown
    obtain ⟨g', hgo', hix, hvo, hAH'⟩ := K.bar_step sp.Inv sp.Post sp.Wt sp.ob g k k' i th r l
      hgo hjd hok hth hst hb th' hth' (po.thr i) (k.stateOf p th) th.hist b₂ hAH
    have hstate : k'.stateOf p th' = k.stateOf p th := by
      simp only [Cfg.stateOf, hmem, hst']
    have hTi : threadAssn sp po g' k' i = stOf K.Joins K.detached K.ReqA sp.Inv sp.Post sp.Wt i
        (K.ix g i)
        (K.view g' i) th'.status (po.thr i) (k.stateOf p th) th.hist := by
      rw [threadAssn_of hth' hth'j, hstate, hhist, hix]
    have hrest : sepAll (k.thr.map Thr.id) (upd (threadAssn sp po g' k') i emp) =
        sepAll (k.thr.map Thr.id) (upd (threadAssn sp po g k) i emp) := by
      refine sepAll_congr fun j _ => ?_
      by_cases hji : j = i
      · subst hji; simp [upd]
      · simp only [upd, hji, ite_false, threadAssn, hoth j hji, congrFun hix j, hvo j hji,
          Cfg.stateOf, hmem]
        try rfl
    refine ⟨g', ⟨by rw [hmem]; exact hwf, fun j u hu huj => ?_, hgo', ?_, hok'⟩,
      fun j _ => by rw [hix]⟩
    · by_cases hji : j = i
      · subst hji; rw [hth'] at hu; cases hu; rw [hth'j] at huj; cases huj
      · rw [hoth j hji] at hu; exact hjd j u hu huj
    · rw [hmem, hids, sepAll_pick _ hi hok.nodup, hTi, hrest, pinv_pick_eq]
      exact ⟨b, d, hv, b₁, b₂, hj₁₂, hSO, hAH'⟩
  | @detach th u t c hth hst hu huj hud =>
    obtain ⟨hwf, hjd, hgo, hown, hok⟩ := hk
    have hi := Cfg.mem_ids_of_get hth
    have hthj : th.joined = false := joined_false hjd hth (by rw [hst]; intro r h; cases h)
    -- the detacher holds the right to join `t`
    rw [sepAll_pick _ hi hok.nodup, threadAssn_of hth hthj, hst] at hown
    obtain ⟨xt, hJ⟩ : ∃ xt, K.Joins (K.view g i) t xt :=
      own_elim hown fun r hr => sep_elim_right hr fun b hb => sep_elim_left hb fun a ha =>
        sep_elim_left ha fun _ h => h.1
    obtain ⟨hti, -⟩ := K.join_live g k i t xt hgo (Cfg.has_of_get hth) hJ
    obtain ⟨hvi, hvo⟩ := K.view_detach g k i t _ hgo hJ
    have hget := Cfg.get_detachT_ne k c hth hu hti
    have hids : (k.detachT i t th u c).thr.map Thr.id = k.thr.map Thr.id :=
      Cfg.ids_detachT _ _ hth hu
    refine ⟨K.detach g i t, ⟨by rw [Cfg.detachT_mem]; exact hwf, ?_,
      K.ok_detach g k i th u t c xt hgo hjd hok hth hst hu huj hud hJ, ?_, hok'⟩,
      fun j _ => by rw [K.ix_detach]⟩
    · intro j w hw' hwj
      rw [hget] at hw'
      split at hw'
      · cases hw'; simp [hthj] at hwj
      · split at hw'
        · cases hw'; exact hjd t u hu hwj
        · exact hjd j w hw' hwj
    · show own (sp.S (k.detachT i t th u c).mem ∗ (sepAll _ _ ∗ _)) (k.detachT i t th u c).mem
      have hTi : threadAssn sp po (K.detach g i t) (k.detachT i t th u c) i =
          sp.Inv i (K.ix g i) (K.detached (K.view g i) t) c (po.thr i) (k.stateOf p th)
            th.hist := by
        simp only [threadAssn, hget, ite_true, hthj, Bool.false_eq_true, ite_false, stK, stOf,
          Cfg.stateOf, Cfg.detachT_mem, hvi, K.ix_detach_apply]
      have hrest : sepAll (k.thr.map Thr.id)
          (upd (threadAssn sp po (K.detach g i t) (k.detachT i t th u c)) i emp) =
          sepAll (k.thr.map Thr.id) (upd (threadAssn sp po g k) i emp) := by
        refine sepAll_congr fun j _ => ?_
        by_cases hji : j = i
        · subst hji; simp [upd]
        · by_cases hjt : j = t
          · subst hjt
            simp only [upd, hji, ite_false, threadAssn, hget, ite_true, hu, Cfg.stateOf,
              Cfg.detachT_mem, hvo j hji, K.ix_detach_apply]
            try rfl
          · simp only [upd, hji, hjt, ite_false, threadAssn, hget, Cfg.stateOf, Cfg.detachT_mem,
              hvo j hji, K.ix_detach_apply]
            try rfl
      rw [Cfg.detachT_mem, hids, sepAll_pick _ hi hok.nodup, hTi, hrest, K.hold_detach,
        K.hold_bars g k (k.detachT i t th u c) (Cfg.detachT_bars _ _ _ _ _ _)]
      refine own_mono (sep_mono fun a ha => ?_) hown
      obtain ⟨b, d, hbd, hb, hd⟩ := ha
      obtain ⟨x, y, hxy, hx, hy⟩ := hb
      exact ⟨b, d, hbd, ⟨x, y, hxy, hx.2, hy⟩, hd⟩

/-! ## Adequacy and safety -/

/-- No thread of a configuration satisfying the invariant is at a barrier, at the join
permissions (`PInv.no_bar_wait`). -/
theorem PInv.no_bar_wait' {sp : PSpec p X} {po : POrc} {g : Ghost X} {k : Cfg σ μ E C R}
    (hk : PInv sp po g k) {i : Tid} {th : Thr σ μ E C R} {r : BarReq C} (hth : k.get i = some th)
    (hst : th.status = .blocked (.bar r)) : False := by
  obtain ⟨-, hjd, -, hown, hok⟩ := hk
  have hthj : th.joined = false := joined_false hjd hth (by rw [hst]; intro r h; cases h)
  rw [sepAll_pick _ (Cfg.mem_ids_of_get hth) hok.nodup, threadAssn_of hth hthj, hst] at hown
  exact own_elim hown fun r hr => sep_elim_right hr fun b hb => sep_elim_left hb fun a ha =>
    sep_elim_left ha fun _ h => h

/-- **No thread of a configuration satisfying the invariant is at a barrier**, at the join
permissions: the logic gives no assertion to a thread at a barrier (`wtA`). -/
theorem PInv.no_bar_wait (sp : PSpec p X) {po : POrc} {g : Ghost X} {k : Cfg σ μ E C R}
    (hk : PInv sp po g k) {i : Tid} {th : Thr σ μ E C R} {r : BarReq C} (hth : k.get i = some th)
    (hst : th.status = .blocked (.bar r)) : False :=
  hk.no_bar_wait' hth hst

/-- **No barrier fault from a configuration satisfying the invariant**: the component's moves do
not fault from a request assertion (`K.bar_fault`). -/
theorem PInv.no_bar_fault (sp : PSpec p X K) {po : POrc} {g : K.St} {k k' : Cfg σ μ E C R}
    (hk : PInv sp po g k) {i b : Tid} {why : BarFail} {l : List (Ev E M)}
    (he : MoveFault p po k i l (.bar b why) k') : False := by
  obtain ⟨th, r, hth, hst, hb, -, -⟩ := he.bar
  obtain ⟨-, hjd, hgo, hown, hok⟩ := hk
  have hthj : th.joined = false := joined_false hjd hth (by rw [hst]; intro r h; cases h)
  rw [sepAll_pick _ (Cfg.mem_ids_of_get hth) hok.nodup, threadAssn_of hth hthj, hst] at hown
  exact K.bar_fault sp.Inv sp.Wt sp.ob g k k' i th r l b why (po.thr i) (k.stateOf p th) th.hist
    hgo hjd hok hth hst (own_elim hown fun r hr => sep_elim_right hr fun b' hb' =>
      sep_elim_left hb' fun a ha => sep_elim_left ha fun a' h => ⟨a', h⟩) hb

/-- **Adequacy**: from a configuration where the pool invariant holds under the pool oracle `po`, it
holds at every configuration reached by any interleaving under `po`, at a ghost state that keeps
the indices of the threads of the start. -/
theorem adequacy (sp : PSpec p X K) {po : POrc} {g₀ : K.St} {k₀ k : Cfg σ μ E C R}
    {l : List (Ev E M)} (h₀ : PInv sp po g₀ k₀) (hr : Reach p po k₀ l k) :
    ∃ g, PInv sp po g k ∧ ∀ j ∈ k₀.thr.map Thr.id, K.ix g j = K.ix g₀ j := by
  induction hr with
  | refl => exact ⟨g₀, h₀, fun _ _ => rfl⟩
  | tail hr' hs ih =>
    obtain ⟨g, hg, hix⟩ := ih
    obtain ⟨g', hg', hix'⟩ := hg.step sp hs
    exact ⟨g', hg', fun j hj => (hix' j (hr'.ids_mono hj)).trans (hix j hj)⟩

/-- **A finished thread satisfies its postcondition** in every configuration reached, until it is
joined, at its index: the start's for a thread of the start. -/
theorem adequacy_done (sp : PSpec p X K) {po : POrc} {g₀ : K.St} {k₀ k : Cfg σ μ E C R}
    {l : List (Ev E M)} (h₀ : PInv sp po g₀ k₀) (hr : Reach p po k₀ l k) {j : Tid}
    {th : Thr σ μ E C R} {v : R} (hth : k.get j = some th) (hd : th.status = .done v)
    (hj : th.joined = false) :
    ∃ x, (j ∈ k₀.thr.map Thr.id → x = K.ix g₀ j) ∧
      own (sp.Post j x v (po.thr j) (k.stateOf p th) th.hist) k.mem := by
  obtain ⟨g, ⟨-, -, -, hown, hok⟩, hix⟩ := adequacy sp h₀ hr
  rw [sepAll_pick _ (Cfg.mem_ids_of_get hth) hok.nodup, threadAssn_of hth hj, hd,
    pinv_out_eq] at hown
  exact ⟨K.ix g j, hix j, own_weaken hown⟩

/-- **Safety**: a thread error reached by any interleaving satisfies the erring thread's error
assertion for the step it took. At a ghost state `g` at which the configuration it erred in
satisfies the invariant, the thread runs at control `c`, its step from there ends in the error at
state `s` after events `lt`, and its error assertion at its index and view at `g` and at `c` holds
of `s` and its history, for some owned resource. -/
theorem safety (sp : PSpec p X K) {po : POrc} {g₀ : K.St} {k₀ k k' : Cfg σ μ E C R}
    {l l' : List (Ev E M)} (h₀ : PInv sp po g₀ k₀) (hr : Reach p po k₀ l k) {i : Tid} {e : ε}
    (he : MoveFault p po k i l' (.err e) k') :
    ∃ (g : K.St) (th : Thr σ μ E C R) (c : C) (lt : List E) (s : σ) (b : Res Blk Loc Cell Info),
      PInv sp po g k ∧ k.get i = some th ∧ th.status = .run c ∧
      (p.step i c).run (po.thr i) (k.stateOf p th) = .ret lt (.error e, s) ∧
      sp.QE i (K.ix g i) (K.view g i) c e s (th.hist ++ lt) b := by
  obtain ⟨g, hk, -⟩ := adequacy sp h₀ hr
  obtain ⟨th, c, l₁, s', hth, hst, hrun⟩ := he.err
  have hw := (sp.triple i (K.ix g i) (K.view g i) c
    (sepAll (k.thr.map Thr.id) (upd (threadAssn sp po g k) i emp) ∗ K.Hold g k)).le_wp (po.thr i)
    (k.stateOf p th) th.hist (hk.pre sp hth hst)
  rw [SemM.wp_eq, hrun] at hw
  obtain ⟨-, hown''⟩ := hw
  rw [sep_comm] at hown''
  obtain ⟨b, -, -, hb⟩ := own_weaken hown''
  exact ⟨g, th, c, l₁, s', b, hk, hth, hst, hrun, hb⟩

/-- **Safety by kind**: under `kindQE` for the program's classifier (`Prog.kind`), a thread error
reached by any interleaving has an allowed kind (never `ub`, never `unsupported`). The classifier is
the program's, so that the kind the logic excludes is the kind the post-UB rule continues and
reports (`safe_no_report`); a specification under another classifier would prove nothing about
the program's UB. -/
theorem safety_kind (sp : PSpec p X K) {tp : SEAssn Blk Loc Cell Info ε σ E}
    (hQE : ∀ i x v c, sp.QE i x v c = kindQE p.kind tp) {po : POrc} {g₀ : K.St}
    {k₀ k k' : Cfg σ μ E C R} {l l' : List (Ev E M)} (h₀ : PInv sp po g₀ k₀)
    (hr : Reach p po k₀ l k) {i : Tid} {e : ε} (he : MoveFault p po k i l' (.err e) k') :
    (p.kind e).allowed = true := by
  obtain ⟨g, th, c, lt, s, b, -, -, -, -, hb⟩ := safety sp h₀ hr he
  rw [hQE] at hb
  cases hk : p.kind e <;> simp only [kindQE, hk] at hb <;> rfl

/-- **No join fault from a configuration satisfying the invariant**: a thread that blocks on a
join or a detach holds the right to join a thread that exists, is another and has been neither
joined nor detached (`K.join_live`), a right one thread holds at most (`K.join_one`), so no two
threads wait to join one thread. -/
theorem PInv.no_join_fault (sp : PSpec p X K) {po : POrc} {g : K.St} {k k' : Cfg σ μ E C R}
    (hk : PInv sp po g k) {i t : Tid} {why : JoinFail} {l : List (Ev E M)}
    (he : MoveFault p po k i l (.join t why) k') :
    False := by
  rcases he.join with ⟨th, c, l₁, s', f, hth, hst, hrun, hbad, -, -⟩ | ⟨th, hth, hw, hjt, -⟩
  · -- the step's postcondition holds the right to join `t`
    have hw := (sp.triple i (K.ix g i) (K.view g i) c
      (sepAll (k.thr.map Thr.id) (upd (threadAssn sp po g k) i emp) ∗ K.Hold g k)).le_wp (po.thr i)
      (k.stateOf p th) th.hist (hk.pre sp hth hst)
    rw [SemM.wp_eq, hrun] at hw
    obtain ⟨-, hown⟩ := hw
    obtain ⟨xt, hxt⟩ : ∃ xt, K.Joins (K.view g i) t xt :=
      own_elim hown fun r hr => sep_elim_right hr fun b hb => sep_elim_right hb fun a ha => ha.1
    obtain ⟨htu, -⟩ := K.join_live g k i t xt hk.2.2.1 (Cfg.has_of_get hth) hxt
    exact htu hbad
  · -- the blocked thread's assertion holds the right to join `t`, at a join or a detach
    obtain ⟨xt, hxt⟩ := hk.wait_right sp hth hw
    obtain ⟨-, u, hu, huj, hud⟩ := K.join_live g k i t xt hk.2.2.1 (Cfg.has_of_get hth) hxt
    rcases hjt with ⟨hn, -⟩ | ⟨u', hu', hj', -⟩ | ⟨u', hu', hd', -⟩ | ⟨-, -, -, -, hp, -⟩
    · rw [hu] at hn; cases hn
    · rw [hu] at hu'; cases hu'; rw [hj'] at huj; cases huj
    · rw [hu] at hu'; cases hu'; rw [hd'] at hud; cases hud
    · -- two threads wait to join `t`, each with the right to join it, which is one thread's
      obtain ⟨a, b, ua, ub, hab, hua, hub, hja, hjb⟩ := Cfg.joinPending_iff.mp hp
      have hright : ∀ (j : Tid) (v : Thr σ μ E C R), k.get j = some v →
          v.status.joins t = true → ∃ x, K.Joins (K.view g j) t x := by
        intro j v hv hj
        refine hk.wait_right sp hv (.inl ?_)
        cases hs : v.status with
        | blocked w =>
          cases w with
          | join t' f =>
            rw [hs] at hj
            simp only [Status.joins, beq_iff_eq] at hj
            exact ⟨f, by rw [hj]⟩
          | _ => rw [hs] at hj; simp [Status.joins] at hj
        | _ => rw [hs] at hj; simp [Status.joins] at hj
      obtain ⟨xa, hxa⟩ := hright a ua hua hja
      obtain ⟨xb, hxb⟩ := hright b ub hub hjb
      exact hab (K.join_one g k a b t xa xb hk.2.2.1 hxa hxb)

/-- **No join fault is reached** by any interleaving. -/
theorem no_join_fault (sp : PSpec p X K) {po : POrc} {g₀ : K.St} {k₀ k k' : Cfg σ μ E C R}
    {l l' : List (Ev E M)} (h₀ : PInv sp po g₀ k₀) (hr : Reach p po k₀ l k) {i t : Tid}
    {why : JoinFail} (he : MoveFault p po k i l' (.join t why) k') : False := by
  obtain ⟨g, hk, -⟩ := adequacy sp h₀ hr
  exact hk.no_join_fault sp he

/-- **No barrier fault is reached** by any interleaving. -/
theorem no_bar_fault (sp : PSpec p X K) {po : POrc} {g₀ : K.St} {k₀ k k' : Cfg σ μ E C R}
    {l l' : List (Ev E M)} (h₀ : PInv sp po g₀ k₀) (hr : Reach p po k₀ l k) {i b : Tid}
    {why : BarFail} (he : MoveFault p po k i l' (.bar b why) k') : False := by
  obtain ⟨g, hk, -⟩ := adequacy sp h₀ hr
  exact hk.no_bar_fault sp he

/-- **Every fault reached is a thread error of an allowed kind**, under `kindQE` for the program's
classifier. -/
theorem fault_kind (sp : PSpec p X K) {tp : SEAssn Blk Loc Cell Info ε σ E}
    (hQE : ∀ i x v c, sp.QE i x v c = kindQE p.kind tp) {po : POrc} {g₀ : K.St}
    {k₀ k k' : Cfg σ μ E C R} {l l' : List (Ev E M)} (h₀ : PInv sp po g₀ k₀)
    (hr : Reach p po k₀ l k) {i : Tid} {f : Fault ε} (he : MoveFault p po k i l' f k') :
    ∃ e, f = .err e ∧ (p.kind e).allowed = true := by
  cases f with
  | err e => exact ⟨e, rfl, safety_kind sp hQE h₀ hr he⟩
  | join t => exact (no_join_fault sp h₀ hr he).elim
  | bar b why => exact (no_bar_fault sp h₀ hr he).elim

/-- **The scheduler-driven run is safe**: under `kindQE` for the program's classifier, a run that
ends in a fault ends in a thread error of an allowed kind, never in a join or barrier fault, at
every pool oracle under which the start satisfies the pool invariant. -/
theorem run_safe (sp : PSpec p X K) {tp : SEAssn Blk Loc Cell Info ε σ E}
    (hQE : ∀ i x v c, sp.QE i x v c = kindQE p.kind tp) {g₀ : K.St} {k₀ k' : Cfg σ μ E C R}
    (po : POrc) (h₀ : PInv sp po g₀ k₀) {l : List (Ev E M)} {i : Tid} {f : Fault ε}
    (h : run p po k₀ = .ret l (.error (i, f), k')) :
    ∃ e, f = .err e ∧ (p.kind e).allowed = true := by
  obtain ⟨k, l₁, l₂, hr, he, -⟩ := run_sound p po k₀ h
  exact fault_kind sp hQE h₀ hr he

/-- **A program the logic proves safe reports no UB**, under arbitrary continuation (so under
truncation too, `PostUB.Reports.stop_arb`) and for every model of runs: every run that ends in its first
fault ends in an allowed kind (`fault_kind`), and a report starts with one that ends in a `ub` fault
(`PostUB.Reports.first_ub`). This discharges the hypothesis of `arb_sound`. -/
theorem safe_no_report (sp : PSpec p X K) {tp : SEAssn Blk Loc Cell Info ε σ E}
    (hQE : ∀ i x v c, sp.QE i x v c = kindQE p.kind tp) {po : POrc} {g₀ : K.St}
    {k₀ : Cfg σ μ E C R} (h₀ : PInv sp po g₀ k₀) (Mdl : RunModel (Ev E M)) :
    ¬ PostUB.Reports .arb Mdl p po k₀ := by
  intro h
  obtain ⟨_, _, f, _, hk, ⟨_, _, _, _, hr, he, -⟩, -⟩ := h.first_ub
  obtain ⟨e, rfl, ha⟩ := fault_kind sp hQE h₀ hr he
  exact ErrKind.ne_ub_of_allowed ha hk

/-! ## The memory model's rely as a guarantee -/

/-- **A step built from requests, settled reads and blind steps that end on every run keeps the
memory model's rely** on the global part, for a lawful memory model (`ViaRun.rely`): from an
invariant state, a run of it that returns a value, not an error, moves `glob` only within `GRel`.
So a thread whose steps are all built this way may take `G i := GRel` on `glob` as its
guarantee. -/
theorem guar_of_viaRun [LawfulMemModel μ] {L : Lens σ μ} {ι : Err → ε} {α : Type}
    {x : SemM ε σ E α} (hx : ViaRun L ι x) {o : Orc} {s : σ} {l : List E} {r : α} {s' : σ}
    (hwf : Wf (L.get s)) (hrun : x.run o s = .ret l (.ok r, s')) :
    GRel (μ := μ) (glob (L.get s)) (glob (L.get s')) := by
  have hw := (hx.rely (glob (L.get s)) (fun _ => True) (fun _ => admissible_const_true)).le_wp
    o s [] ⟨hwf, rfl⟩
  rw [SemM.wp_eq, hrun] at hw
  exact hw.2

end FVM.Concurrency
