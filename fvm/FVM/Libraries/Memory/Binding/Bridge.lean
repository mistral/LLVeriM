import FVM.Libraries.Memory.Binding.Whole
import FVM.Libraries.Memory.Binding.DRF.Basic
import FVM.Libraries.Concurrency.Graph.Construct
import FVM.Libraries.Concurrency.Pool.Reinterleave
import FVM.Libraries.Concurrency.Pool.Commute
import FVM.Libraries.Concurrency.Pool.Facets

/-!
# The bridge: a log consistent as a whole has a common-thread re-ordering consistent in order

The whole-run and the in-order judgement report the same UB when the log of every run with a `ub`
fault that is consistent as a whole has a re-ordering consistent in order that is again the log of
such a run. Not every log consistent as a whole has one (`PrefixReachableBy SameCommon WCons` is
false for the toy binding to SC, `FVM.Tests.Memory.Binding.Whole`,
`not_prefixReachable`). This module proves that a log consistent as a whole has a common-thread
re-ordering (`SameCommon`) consistent in order (`prefixReachable_whole`) for a truncation-exact
model, a binding whose model threads are the pool's (`thr` injective), and logs with two
properties:

* **`CommonPo`**: of two labelled entries about a common thread (`dep`), the earlier one's event
  is before the later one's in the program order of the log's graph (`evAfter`: an entry's event,
  its model thread and its rank among that thread's labelled entries);
* **`UnlabOwn`**: an unlabelled entry is about its own thread only.

`CommonPo` is the restriction the proof needs: a common-thread re-ordering keeps the common-thread
order of the entries, and a re-ordering consistent in order must follow the graph's `po ∪ rf`; the
two can be met at once when the first order is inside the second. Two failed joins of one thread for
the same reason by two threads are about that thread and unordered by the graph, which breaks it
(`FVM.Tests.Memory.Binding.Whole`, `logF`): a pool run whose log has at most one failed
join per thread and reason has no such pair. Closing the gap needs a closure under re-orderings
that also commutes such failed joins (a trace equivalence finer than `SameCommon`), not done.

**Whole steps** (`prefixReachable_wholeB`). A step that logs several accesses emits them together,
and `SameCommon` may separate them, which no run emits. Read as a sequence of blocks (the moves that
emitted it), a log consistent as a whole has a re-ordering of whole blocks (`SameBlocks`)
consistent in order under one more condition: its blocks are acyclic along `po ∪ rf`
(`BlockAcyclic`), which a model does not give (two steps `[write y; read x]` and `[write x; read y]`
reading each other's write, `FVM.Tests.Memory.Binding.Bridge`). Blocks of at most one
event each are acyclic (`blockAcyclic_of_one`), and so are blocks whose labels read before they
write (`blockAcyclic_of_readsFirst`): no label that may leave a step along an edge to another
thread (a write, a creation, a join) comes before one at which such an edge may enter it (a read, a
join), the shape `Lab.ReadsFirst`.

**Along a relation** (`reorder_wholeB_via`). The re-ordering of whole blocks can follow any relation
`r` on the graph's events that contains `po ∪ rf` and is acyclic among them, when the blocks are
acyclic along the steps of `r` between them (`BlockStepVia`): the block moved last is maximal for
those steps (`exists_moveB_via`), so its events keep their successors along `r` (`TailClosedVia`),
and every prefix of the re-ordered log is closed along `r`: of an edge of `r` into the prefix from
an event of the graph, the source is in the prefix. `po ∪ rf` itself is the plain case
(`reorder_wholeB`). A judgement checked along an order of the run (address reuse,
`FVM.Libraries.Memory.Binding.Liveness`) takes `r` as `po ∪ rf` with that order, so that every
prefix of the re-ordered log keeps an initial part of it (`Binding.reorder_wholeB_addrOk`).

**Unlabelled entries about another thread** (`reorder_wholeB_fresh`). A barrier's creation is
unlabelled and about its barrier, so a log that creates one has no `UnlabOwn`. The whole-block
re-ordering holds when each unlabelled entry about another thread than its own is fresh
(`FreshUnlab`: alone in its block, about a thread no block is of, that no earlier entry and no
later unlabelled entry is about) and two labelled entries joined through one are joined along `r`,
as two about a common thread are (`CommonPoViaU`). The block to move last may then be such an
entry: it touches the maximal labelled block only at its own thread, nothing before it being about
the other one, and a later labelled block about the other thread would be ordered after the
maximal block across it (`exists_moveB_dep`). The forms with `UnlabOwn` are its corollaries
(`exists_moveB_via`, `reorder_wholeB_via`).

**Along a dependency** (`reorder_wholeB_dep`, `prefixReachable_wholeB_dep`). As over entries
(`reorder_whole_dep`), the threads can be replaced by any indices each entry is about, its
thread's own among them: the blocks are then re-ordered keeping each index's order of the blocks
touching it (`SameProj (blockAboutBy ab own)`), with fresh entries (`FreshUnlabBy`) and pairs
joined along `r` (`CommonPoDepU`) read for the indices. The facets of the pool are such indices
(`FVM.Libraries.Concurrency.Pool.Facets`), which the bridges of
`FVM.Libraries.Memory.Binding.RunPo` take, along `po ∪ rf ∪ cau`; a cycle of blocks along it is
excluded for steps that read before they write by the same pivots, the causal edges' ends counted
as entering and leaving labels (`blockAcyclicC_of_readsFirst`).

**Which runs.** `CommonPo` and `UnlabOwn` hold of the runs that end at their first fault
(`FVM.Libraries.Memory.Binding.RunPo`, `stop_commonPo_of`), which are closed under whole-block
re-orderings (`stopBlockClosed`, `FVM.Libraries.Concurrency.Pool.Blind`), so under truncation the
two judgements report the same undefined behaviour whatever the number of accesses an operation
logs, when the blocks are acyclic (`reports_stop_whole_iff_blocks`). They fail under arbitrary
continuation: a thread that has faulted may create a barrier (`PostUB.Reach.arb_newBar`), an
unlabelled entry about the barrier, so a hypothesis asking `UnlabOwn` of every run of arbitrary
continuation with a `ub` fault holds of no program with a reachable one
(`FVM.Tests.Memory.Binding.RunPo`, `not_hP`, `not_hP_blocks`). From a whole-run report under
arbitrary continuation to one under truncation is open: a log consistent as a whole may use the
events after the fault.

**The proof** (`reorder_whole`), by induction on the log: a non-empty log has an entry that no
later entry depends on and that is unlabelled or whose event has no `po ∪ rf` successor
(`exists_move`: the last labelled entry of the thread of a `po ∪ rf`-maximal event, or else the
last unlabelled entry depending on it). Moving it last keeps the common-thread order
(`SameCommon.move_last`) and the graph; without it the log's graph is the graph with that event
dropped (`poolGraph_take`), consistent by truncation-exactness (`drop_maximal`), and the property
carries over (`commonPoN_erase`); the re-ordering of the rest, then the entry, is consistent in
order. Graphs are taken over a fixed number of model threads (`graphN`) and brought back to the
log's own at the end, for a model that reads only events (`graphN_shrink`).
-/

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open Graph

/-! ## Lists -/

section Lists

variable {E M : Type}

/-- **An entry that no later entry depends on can be moved last**, keeping the common-thread
order. -/
theorem SameCommon.move_last {A B : List (Ev E M)} {x : Ev E M} (h : ∀ d ∈ B, dep x d = false) :
    SameCommon (A ++ x :: B) (A ++ B ++ [x]) := by
  intro t
  simp only [aboutProj, List.filter_append, List.filter_cons, List.filter_nil]
  by_cases hx : about t x = true
  · have hB : B.filter (about t) = [] := List.filter_eq_nil_iff.mpr fun d hd hdt => by
      have := h d hd
      rw [dep_iff.mpr ⟨t, hx, hdt⟩] at this
      cases this
    simp [hx, hB]
  · simp [hx]

/-- Two elements apart for `ab` are about no common index. -/
theorem not_apart_of {α ι : Type} {ab : ι → α → Bool} {i : ι} {d e : α} (hd : ab i d = true)
    (he : ab i e = true) : ¬ Apart ab d e := fun h => by rw [h i hd] at he; cases he

/-- Two elements not apart for `ab` are about a common index. -/
theorem exists_of_not_apart {α ι : Type} {ab : ι → α → Bool} {d e : α} (h : ¬ Apart ab d e) :
    ∃ i, ab i d = true ∧ ab i e = true :=
  Classical.byContradiction fun hn => h fun i hi => by
    cases he : ab i e
    · rfl
    · exact absurd ⟨i, hi, he⟩ hn

/-- **Two moves apart as blocks for indices touch no common index** (`apart_blockAbout` for any
indices). -/
theorem apart_blockAboutBy {K : Type} [DecidableEq K] {ab : K → Ev E M → Bool} {home : Tid → K}
    {mv d : Tid × List (Ev E M)} :
    Apart (blockAboutBy ab home) mv d ↔
      ∀ x, TouchesBy ab home mv.1 mv.2 x → ¬ TouchesBy ab home d.1 d.2 x := by
  constructor
  · intro h x hx hd
    have := h x (blockAboutBy_iff.mpr hx)
    rw [blockAboutBy_iff.mpr hd] at this
    cases this
  · intro h x hx
    cases hb : blockAboutBy ab home x d
    · rfl
    · exact absurd (blockAboutBy_iff.mp hb) (h x (blockAboutBy_iff.mp hx))

/-- **Two moves apart as blocks for indices are of two threads**: a move touches its thread's home
index. -/
theorem fst_ne_of_apart_blockAboutBy {K : Type} [DecidableEq K] {ab : K → Ev E M → Bool}
    {home : Tid → K} {mv d : Tid × List (Ev E M)} (h : Apart (blockAboutBy ab home) mv d) :
    mv.1 ≠ d.1 := by
  intro he
  have := h (home mv.1) (blockAboutBy_iff.mpr (.inl rfl))
  rw [blockAboutBy_iff.mpr (.inl (congrArg home he))] at this
  cases this

/-- **The threads as indices** (`about`, each thread its own home) give `blockAbout`. -/
theorem blockAboutBy_about : blockAboutBy (about (E := E) (M := M)) id = blockAbout := by
  funext x mv
  rw [Bool.eq_iff_iff, blockAboutBy_iff, blockAbout_iff]
  rfl

end Lists

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Graph

section Lists

variable {E M : Type}

/-- **The last element of a list with a property**, with what precedes and follows it. -/
theorem exists_split_last {α : Type} (P : α → Prop) :
    ∀ L : List α, (∃ x ∈ L, P x) → ∃ A x B, L = A ++ x :: B ∧ P x ∧ ∀ d ∈ B, ¬ P d
  | [], ⟨_, h, _⟩ => absurd h List.not_mem_nil
  | y :: L, h => by
    by_cases hL : ∃ x ∈ L, P x
    · obtain ⟨A, x, B, rfl, hx, hB⟩ := exists_split_last P L hL
      exact ⟨y :: A, x, B, rfl, hx, hB⟩
    · obtain ⟨x, hx, hPx⟩ := h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨[], x, L, rfl, hPx, fun d hd hPd => hL ⟨d, hd, hPd⟩⟩
      · exact absurd ⟨x, hx, hPx⟩ hL

/-- **Inserting `x` at a position of `A ++ B`**, read against a decomposition around an element
`e`: `x` lands before `e`, or after it. -/
theorem split_insert {α : Type} {A B P C : List α} {e : α} (x : α) (h : A ++ B = P ++ e :: C) :
    (∃ P₂, P = A ++ P₂ ∧ B = P₂ ++ e :: C ∧ A ++ x :: B = (A ++ x :: P₂) ++ e :: C) ∨
      (∃ A₂, A = P ++ e :: A₂ ∧ C = A₂ ++ B ∧ A ++ x :: B = P ++ e :: (A₂ ++ x :: B)) := by
  rcases List.append_eq_append_iff.mp h with ⟨a', hP, hB⟩ | ⟨c', hA, hC⟩
  · exact .inl ⟨a', hP, hB, by simp [hB]⟩
  · cases c' with
    | nil =>
      have hA' : P = A := by simpa using hA.symm
      have hB : B = e :: C := by simpa using hC.symm
      subst hA' hB
      exact .inl ⟨[], by simp, by simp, by simp⟩
    | cons c c' =>
      simp only [List.cons_append, List.cons.injEq] at hC
      obtain ⟨rfl, rfl⟩ := hC
      exact .inr ⟨c', hA, rfl, by simp [hA]⟩

/-- **A maximal element of a finite set closed under an acyclic relation's successors.** -/
theorem exists_maximal_gen {α : Type} (r : α → α → Prop) (S : List α) (hS : ∀ a c, r a c → c ∈ S)
    (hac : ∀ a, ¬ Relation.TransGen r a a) (a : α) (ha : a ∈ S) : ∃ e ∈ S, ∀ c, ¬ r e c := by
  classical
  let f : α → Nat := fun x => S.countP fun c => decide (Relation.TransGen r x c)
  have key : ∀ x c, r x c → f c < f x := by
    intro x c hxc
    apply countP_lt (x := c)
    · intro d _ hd
      simp only [decide_eq_true_eq] at hd ⊢
      exact Relation.TransGen.trans (.single hxc) hd
    · exact hS x c hxc
    · simpa using Relation.TransGen.single hxc
    · simpa using hac c
  have : ∀ k a, a ∈ S → f a ≤ k → ∃ e ∈ S, ∀ c, ¬ r e c := by
    intro k
    induction k with
    | zero => intro a ha hk; exact ⟨a, ha, fun c hac => by have := key a c hac; omega⟩
    | succ k ih =>
      intro a ha hk
      by_cases h : ∃ c, r a c
      · obtain ⟨c, hac⟩ := h
        exact ih c (hS a c hac) (by have := key a c hac; omega)
      · exact ⟨a, ha, fun c hc => h ⟨c, hc⟩⟩
  exact this _ a ha (Nat.le_refl _)

/-- **Two positions of one list**: the element at the earlier one is in the later one's prefix. -/
theorem split_two {α : Type} {P₁ P₂ Q₁ Q₂ : List α} {a₁ a₂ : α}
    (h : P₁ ++ a₁ :: Q₁ = P₂ ++ a₂ :: Q₂) (hlt : P₁.length < P₂.length) :
    ∃ M, P₂ = P₁ ++ a₁ :: M ∧ Q₁ = M ++ a₂ :: Q₂ := by
  rcases List.append_eq_append_iff.mp h with ⟨a', hP, hB⟩ | ⟨c', hA, -⟩
  · cases a' with
    | nil => rw [hP, List.append_nil] at hlt; exact absurd hlt (Nat.lt_irrefl _)
    | cons c M =>
      simp only [List.cons_append, List.cons.injEq] at hB
      obtain ⟨rfl, hQ⟩ := hB
      exact ⟨M, hP, hQ⟩
  · have := congrArg List.length hA
    simp only [List.length_append] at this
    omega

/-- Two decompositions of one list at one position are the same. -/
theorem split_same {α : Type} {P₁ P₂ Q₁ Q₂ : List α} {a₁ a₂ : α}
    (h : P₁ ++ a₁ :: Q₁ = P₂ ++ a₂ :: Q₂) (hl : P₁.length = P₂.length) :
    P₁ = P₂ ∧ a₁ = a₂ ∧ Q₁ = Q₂ := by
  obtain ⟨h1, h2⟩ := List.append_inj h hl
  simp only [List.cons.injEq] at h2
  exact ⟨h1, h2.1, h2.2⟩

/-- An element of `A ++ B` is one of `A ++ x :: B`. -/
theorem mem_insert_of_mem {α : Type} {A B : List α} {y : α} (x : α) (h : y ∈ A ++ B) :
    y ∈ A ++ x :: B := by
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

/-- **The block of an entry**: an entry of the log of a sequence of moves is in one of them, after
the moves before it and the entries of its move before it. -/
theorem exists_block {x : Ev E M} : ∀ {ms : List (Tid × List (Ev E M))} {A B : List (Ev E M)},
    logOf ms = A ++ x :: B →
      ∃ P β Q A₁ B₁, ms = P ++ β :: Q ∧ β.2 = A₁ ++ x :: B₁ ∧ A = logOf P ++ A₁
  | [], A, B, h => by simp at h
  | β :: ms, A, B, h => by
    rw [logOf_cons] at h
    rcases List.append_eq_append_iff.mp h with ⟨a', hA, hms⟩ | ⟨c', hβ, hxB⟩
    · obtain ⟨P, γ, Q, A₁, B₁, rfl, hγ, ha⟩ := exists_block hms
      exact ⟨β :: P, γ, Q, A₁, B₁, rfl, hγ, by rw [hA, ha]; simp⟩
    · cases c' with
      | nil =>
        rw [List.append_nil] at hβ
        rw [List.nil_append] at hxB
        obtain ⟨P, γ, Q, A₁, B₁, rfl, hγ, ha⟩ := exists_block (A := []) hxB.symm
        have h0 := List.append_eq_nil_iff.mp ha.symm
        exact ⟨β :: P, γ, Q, A₁, B₁, rfl, hγ, by simp [hβ, h0.1, h0.2]⟩
      | cons c c'' =>
        simp only [List.cons_append, List.cons.injEq] at hxB
        obtain ⟨rfl, -⟩ := hxB
        exact ⟨[], β, ms, A, c'', rfl, hβ, by simp⟩

/-- A common-thread re-ordering has the original's entries. -/
theorem mem_of_sameCommon {L L' : List (Ev E M)} (h : SameCommon L L') {y : Ev E M} (hy : y ∈ L') :
    y ∈ L := by
  have := h.sameThreads y.1
  have h1 : y ∈ Concurrency.projThr Prod.fst L' y.1 := by simp [Concurrency.projThr, hy]
  rw [← this] at h1
  simpa [Concurrency.projThr] using h1

/-- **A pivot of a list in which no `q`-element comes before a `p`-element**: an `r`-element before
which no element is a `q`-element and after which none is a `p`-element, when some element is an
`r`-element and every `p`- and `q`-element is one. -/
theorem exists_pivot {α : Type} (p q r : α → Bool) (hp : ∀ a, p a = true → r a = true)
    (hq : ∀ a, q a = true → r a = true) :
    ∀ l : List α, l.Pairwise (fun a c => q a = true → p c = false) → (∃ a ∈ l, r a = true) →
      ∃ A x B, l = A ++ x :: B ∧ r x = true ∧ (∀ y ∈ A, q y = false) ∧ ∀ y ∈ B, p y = false
  | [], _, ⟨_, h, _⟩ => absurd h List.not_mem_nil
  | a :: l, hl, hr => by
    rw [List.pairwise_cons] at hl
    by_cases hP : ∃ c ∈ l, p c = true
    · -- the pivot is in `l`; `a` is no `q`-element, a `p`-element following it
      obtain ⟨c, hc, hpc⟩ := hP
      obtain ⟨A, x, B, rfl, hx, hA, hB⟩ := exists_pivot p q r hp hq l hl.2 ⟨c, hc, hp c hpc⟩
      refine ⟨a :: A, x, B, rfl, hx, fun y hy => ?_, hB⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · cases hqy : q y with
        | false => rfl
        | true => have := hl.1 c hc hqy; rw [hpc] at this; cases this
      · exact hA y hy
    · have hP' : ∀ y ∈ l, p y = false := fun y hy => by
        cases h : p y with
        | false => rfl
        | true => exact absurd ⟨y, hy, h⟩ hP
      by_cases hra : r a = true
      · exact ⟨[], a, l, rfl, hra, fun _ h => absurd h List.not_mem_nil, hP'⟩
      · -- `a` is neither a `p`- nor a `q`-element: the pivot is in `l`
        obtain ⟨c, hc, hrc⟩ := hr
        rcases List.mem_cons.mp hc with rfl | hc
        · exact absurd hrc hra
        obtain ⟨A, x, B, rfl, hx, hA, hB⟩ := exists_pivot p q r hp hq l hl.2 ⟨c, hc, hrc⟩
        refine ⟨a :: A, x, B, rfl, hx, fun y hy => ?_, hB⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · cases hqy : q y with
          | false => rfl
          | true => exact absurd (hq y hqy) hra
        · exact hA y hy

end Lists

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open Graph

/-! ## Where a step is entered and left

A cycle of blocks along `po ∪ rf` enters each block at an event with an edge from another block and
leaves it at an event with an edge to another block. Most edges between blocks fix the labels of
both ends: reads-from, from a write to a read (`wr`, `upd`; `rd`, `upd`); a `spawn u` before a
`join u`; the failed-join edges, from a join of `u` attempted before `u` was created to the
`spawn u`, and from a `join u` to a join of `u` attempted after it; the barrier edges, from an
arrival or a synchronising drop to a leave of its phase. Two fix one end only: a `spawn u` before
every event of `u`, every event of `u` before a `join u`; and program order within a thread fixes
none. The causal edges (`Graph.cau`) fix both ends but one, an unsynchronised `spawn u` before every
event of `u`: an unsynchronised spawn before a `join u` or a `detach u`, a join attempted before
`u` was created before an unsynchronised `spawn u`, a `spawn u` before a `detach u`, a `detach u`
before a failed join that found `u` detached, an unsynchronised arrival or drop before a leave of
its phase. -/

namespace Lab

variable {Md X V O : Type}

/-- **A label at which an edge of `po ∪ rf ∪ cau` from another thread may end**, an edge that fixes
its label: a read and a read-modify-write (reads-from), a join (thread join, spawn to join), a
creation of either kind (a join of the thread attempted before it), a join attempted after the
thread was joined or detached, a leave of a barrier phase, a detach (the spawn of its thread). -/
def entering : Lab Md X V O → Bool
  | rd .. | upd .. | join _ | spawn _ _ | rejoin _ | leave _ _ _ | detach _ => true
  | _ => false

/-- **A label from which an edge of `po ∪ rf ∪ cau` to another thread may start**, an edge that
fixes its label: a write and a read-modify-write (reads-from), a creation of either kind (thread
creation, spawn to join or to detach), a join (to a join attempted after it), a join attempted
before the thread's creation, an arrival at a barrier phase and a drop of either kind (to the
phase's leaves), a detach (to a join or detach that found the thread detached). -/
def leaving : Lab Md X V O → Bool
  | wr .. | upd .. | spawn _ _ | join _ | early _ | arrive _ _ _ | drop _ _ _ | detach _ => true
  | _ => false

/-- **The labels of a step read before they write**: no label that may leave the step
(`leaving`) comes before one that may enter it (`entering`). A label that is both, a
read-modify-write, a creation, a join or a detach, is then the last entering label and the first
leaving one, so a step has at most one. Under this shape a cycle of steps along `po ∪ rf`, or along
`po ∪ rf ∪ cau`, is a cycle of events (`Binding.blockAcyclic_of_readsFirst`,
`Binding.blockAcyclicC_of_readsFirst`). -/
def ReadsFirst (ls : List (Lab Md X V O)) : Prop :=
  ls.Pairwise fun l l' => l.leaving = true → l'.entering = false

instance (ls : List (Lab Md X V O)) : Decidable (ReadsFirst ls) :=
  inferInstanceAs (Decidable (List.Pairwise _ ls))

/-- A step of at most one label reads before it writes. -/
theorem readsFirst_of_length {ls : List (Lab Md X V O)} (h : ls.length ≤ 1) : ReadsFirst ls := by
  match ls, h with
  | [], _ => exact List.Pairwise.nil
  | [_], _ => exact List.pairwise_singleton _ _

/-- A label that reads may enter. -/
theorem entering_of_isR {l : Lab Md X V O} (h : l.isR = true) : l.entering = true := by
  cases l <;> simp_all [isR, entering]

/-- A label that writes may leave. -/
theorem leaving_of_isW {l : Lab Md X V O} (h : l.isW = true) : l.leaving = true := by
  cases l <;> simp_all [isW, leaving]

end Lab

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Graph

namespace Binding

variable {Q : Type → Type} {Err E Md X V O : Type} [DecidableEq X] (b : Binding Q Err E Md X V O)

/-! ## Events of entries -/

/-- The graph of a log over `n` model threads (`Binding.graph` takes as many as the log uses). -/
abbrev graphN (L : List (Ev E (Access X V b.AMd))) (n : Nat) : Graph Md X V O :=
  poolGraph b.plab (PoolEv.src b.rsrc) (PoolEv.key b.wkey) (b.mlog L) n

/-- **The event of the entry `x` logged after `A`**: at its model thread, numbered among the
labelled entries of that thread in `A`. -/
def evAfter (A : List (Ev E (Access X V b.AMd))) (x : Ev E (Access X V b.AMd)) : Eid :=
  ⟨b.thr x.1, labCount b.plab (b.mlog A) (b.thr x.1)⟩

/-- **Entries about a common thread are in program order**, over `n` model threads: of two
labelled entries of the log about a common thread, the earlier one's event is before the later
one's in the program order of the log's graph. -/
def CommonPoN (L : List (Ev E (Access X V b.AMd))) (n : Nat) : Prop :=
  ∀ A d B e C, L = A ++ d :: B ++ e :: C → dep d e = true → (b.lab d).isSome →
    (b.lab e).isSome → (b.graphN L n).po (b.evAfter A d) (b.evAfter (A ++ d :: B) e)

/-- **Entries about a common thread are in program order** in the log's graph (`CommonPoN` over
the log's model threads). -/
abbrev CommonPo (L : List (Ev E (Access X V b.AMd))) : Prop := b.CommonPoN L (numThr (b.mlog L))

/-- **Every unlabelled entry is about its own thread only**: a thread's unobservable own event, a
self-join. -/
def UnlabOwn (L : List (Ev E (Access X V b.AMd))) : Prop :=
  ∀ x ∈ L, b.lab x = none → ∀ t, about t x = true → t = x.1

variable {b}

/-- **`CommonPoN` checked on pairs of positions** of the log. -/
theorem commonPoN_of_index {L : List (Ev E (Access X V b.AMd))} {n : Nat}
    (h : ∀ i j d e, i < j → L[i]? = some d → L[j]? = some e → dep d e = true →
      (b.lab d).isSome → (b.lab e).isSome →
      (b.graphN L n).po (b.evAfter (L.take i) d) (b.evAfter (L.take j) e)) :
    b.CommonPoN L n := by
  intro A d B e C hL hdep hd he
  subst hL
  have h1 : (A ++ d :: B ++ e :: C)[A.length]? = some d := by
    rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]; simp
  have h2 : (A ++ d :: B ++ e :: C)[(A ++ d :: B).length]? = some e := by
    rw [List.getElem?_append_right (Nat.le_refl _)]; simp
  have := h A.length (A ++ d :: B).length d e (by simp) h1 h2 hdep hd he
  rwa [show (A ++ d :: B ++ e :: C).take A.length = A by simp, List.take_left' rfl] at this

omit [DecidableEq X] in
theorem labCount_append {P : Type} (lab : P → Option (Lab Md X V O)) (L₁ L₂ : List (Nat × P))
    (t : Nat) : labCount lab (L₁ ++ L₂) t = labCount lab L₁ t + labCount lab L₂ t := by
  simp [labCount, labEvs, Concurrency.projThr, List.filter_append]

omit [DecidableEq X] in
theorem labCount_mlog_append (L₁ L₂ : List (Ev E (Access X V b.AMd))) (t : Nat) :
    labCount b.plab (b.mlog (L₁ ++ L₂)) t =
      labCount b.plab (b.mlog L₁) t + labCount b.plab (b.mlog L₂) t := by
  rw [show b.mlog (L₁ ++ L₂) = b.mlog L₁ ++ b.mlog L₂ from List.map_append ..,
    labCount_append]

omit [DecidableEq X] in
theorem labCount_mlog_single (x : Ev E (Access X V b.AMd)) (t : Nat) :
    labCount b.plab (b.mlog [x]) t = if b.thr x.1 = t ∧ (b.lab x).isSome then 1 else 0 := by
  by_cases h1 : b.thr x.1 = t <;> cases h2 : b.plab x.2 <;>
    simp [labCount, labEvs, Concurrency.projThr, Binding.mlog, Binding.lab, h1, h2]

omit [DecidableEq X] in
/-- An entry whose model thread is not `t`, or that is unlabelled, counts nothing at `t`. -/
theorem labCount_mlog_single_zero {x : Ev E (Access X V b.AMd)} {t : Nat}
    (h : b.thr x.1 ≠ t ∨ b.lab x = none) : labCount b.plab (b.mlog [x]) t = 0 := by
  rw [labCount_mlog_single]
  rcases h with h | h
  · simp [h]
  · simp [h]

omit [DecidableEq X] in
/-- A log none of whose entries is labelled at model thread `t` counts nothing there. -/
theorem labCount_mlog_zero {L : List (Ev E (Access X V b.AMd))} {t : Nat}
    (h : ∀ d ∈ L, ¬ (b.thr d.1 = t ∧ (b.lab d).isSome)) : labCount b.plab (b.mlog L) t = 0 := by
  induction L with
  | nil => rfl
  | cons d L ih =>
    rw [show d :: L = [d] ++ L from rfl, labCount_mlog_append, labCount_mlog_single,
      ih fun d' hd' => h d' (List.mem_cons_of_mem _ hd')]
    simp [h d (List.mem_cons_self ..)]

/-- **The length of a thread of the graph is its number of labelled entries.** -/
theorem len_graphN {L : List (Ev E (Access X V b.AMd))} {n : Nat}
    (htag : ∀ q ∈ b.mlog L, q.1 < n) (u : Nat) :
    (b.graphN L n).len u = labCount b.plab (b.mlog L) u := by
  unfold Graph.len
  simp only [graphN, poolGraph, poolLabels, LabRun.graph, List.getElem?_map]
  by_cases hu : u < n
  · simp only [List.getElem?_range hu, Option.map_some, Option.getD_some, labelRun_proj, labCount,
      labEvs, List.length_filterMap_eq_countP, List.countP_eq_length_filter]
  · rw [List.getElem?_eq_none (by simpa using hu)]
    simp only [Option.map_none, Option.getD_none]
    have h0 : Concurrency.projThr Prod.fst (b.mlog L) u = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro q hq
      simp only [Concurrency.projThr, List.mem_filter, beq_iff_eq] at hq
      exact hu (hq.2 ▸ htag q hq.1)
    simp [labCount, labEvs, h0]

/-! ## Moving an entry -/

omit [DecidableEq X] in
/-- **Re-orderings that keep each thread's order keep the model's threads**, for a binding whose
model threads are the pool's. -/
theorem mlog_sameThreads_of (hthr : Function.Injective b.thr)
    {L L' : List (Ev E (Access X V b.AMd))} (hs : SameThreads Prod.fst L L') :
    SameThreads Prod.fst (b.mlog L) (b.mlog L') := by
  intro u
  by_cases hu : ∃ t, b.thr t = u
  · obtain ⟨t, rfl⟩ := hu
    have key : ∀ N : List (Ev E (Access X V b.AMd)),
        Concurrency.projThr Prod.fst (b.mlog N) (b.thr t) = b.mlog (Concurrency.projThr Prod.fst N t) := by
      intro N
      simp only [Concurrency.projThr, Binding.mlog, List.filter_map, Function.comp_def]
      congr 1
      apply List.filter_congr
      intro y _
      rw [Bool.eq_iff_iff]
      simp [hthr.eq_iff]
    rw [key, key, hs t]
  · have key : ∀ N : List (Ev E (Access X V b.AMd)), Concurrency.projThr Prod.fst (b.mlog N) u = [] := by
      intro N
      simp only [Concurrency.projThr, Binding.mlog, List.filter_map, Function.comp_def,
        List.map_eq_nil_iff, List.filter_eq_nil_iff]
      exact fun e _ he => hu ⟨e.1, by simpa using he⟩
    rw [key, key]

omit [DecidableEq X] in
/-- **Common-thread re-orderings keep the model's threads**, for a binding whose model threads are
the pool's. -/
theorem mlog_sameThreads (hthr : Function.Injective b.thr) {L L' : List (Ev E (Access X V b.AMd))}
    (h : SameCommon L L') : SameThreads Prod.fst (b.mlog L) (b.mlog L') :=
  mlog_sameThreads_of hthr h.sameThreads

/-- Common-thread re-orderings keep the graph. -/
theorem graphN_sameCommon (hthr : Function.Injective b.thr) {L L' : List (Ev E (Access X V b.AMd))}
    (h : SameCommon L L') (n : Nat) : b.graphN L n = b.graphN L' n :=
  poolGraph_of_sameThreads _ _ _ (mlog_sameThreads hthr h) n

/-- **An unlabelled entry does not change the graph.** -/
theorem graphN_erase_unlab {A B : List (Ev E (Access X V b.AMd))} {x : Ev E (Access X V b.AMd)}
    (hx : b.lab x = none) (n : Nat) : b.graphN (A ++ x :: B) n = b.graphN (A ++ B) n := by
  have hx' : b.plab x.2 = none := hx
  have hm : b.mlog (A ++ x :: B) = b.mlog A ++ (b.thr x.1, x.2) :: b.mlog B := by
    simp [Binding.mlog]
  have hm' : b.mlog (A ++ B) = b.mlog A ++ b.mlog B := by simp [Binding.mlog]
  have hl : labelRun b.plab (b.mlog (A ++ x :: B)) = labelRun b.plab (b.mlog (A ++ B)) := by
    rw [hm, hm']; simp [labelRun, List.filterMap_append, hx']
  have he : evAt b.plab (b.mlog (A ++ x :: B)) = evAt b.plab (b.mlog (A ++ B)) := by
    funext e
    rw [hm, hm']
    simp only [evAt, Concurrency.projThr, List.filter_append, List.filter_cons]
    split <;> simp [hx']
  have hG : poolLabels b.plab (b.mlog (A ++ x :: B)) n = poolLabels b.plab (b.mlog (A ++ B)) n := by
    simp only [poolLabels, hl]
  have hk : keyAt b.plab (PoolEv.key b.wkey) (b.mlog (A ++ x :: B)) =
      keyAt b.plab (PoolEv.key b.wkey) (b.mlog (A ++ B)) := by
    funext e; simp only [keyAt, he]
  have hs : srcOf b.plab (PoolEv.src b.rsrc) (PoolEv.key b.wkey) (b.mlog (A ++ x :: B)) n =
      srcOf b.plab (PoolEv.src b.rsrc) (PoolEv.key b.wkey) (b.mlog (A ++ B)) n := by
    funext r; unfold srcOf; rw [he, hG, hk]
  simp only [graphN, poolGraph, hs, hk, hG]

/-! ## Carrying `CommonPo` over the removal of an entry -/

omit [DecidableEq X] in
/-- An entry after `x`, with `x` last in the common-thread order, is of another pool thread. -/
theorem thr_ne_of_last {x d : Ev E (Access X V b.AMd)} (hthr : Function.Injective b.thr)
    (h : dep x d = false) : b.thr x.1 ≠ b.thr d.1 := by
  intro he
  have := hthr he
  rw [dep_iff.mpr ⟨x.1, about_of_tag rfl, about_of_tag this.symm⟩] at h
  cases h

omit [DecidableEq X] in
/-- **Inserting before `d` an entry last in the common-thread order does not change `d`'s
event.** -/
theorem evAfter_insert {A P : List (Ev E (Access X V b.AMd))} {x d : Ev E (Access X V b.AMd)}
    (hthr : Function.Injective b.thr) (h : dep x d = false) :
    b.evAfter (A ++ x :: P) d = b.evAfter (A ++ P) d := by
  simp only [evAfter, Eid.mk.injEq, true_and]
  rw [show A ++ x :: P = A ++ [x] ++ P from by simp, labCount_mlog_append, labCount_mlog_append,
    labCount_mlog_append, labCount_mlog_single_zero (.inl (thr_ne_of_last hthr h)), Nat.add_zero]

/-- **`CommonPo` survives the removal of an entry last in the common-thread order**, when the
program order of the graph without it contains that of the graph between events other than its
event. -/
theorem commonPoN_erase {A B : List (Ev E (Access X V b.AMd))} {x : Ev E (Access X V b.AMd)}
    {n : Nat} (hthr : Function.Injective b.thr) (hlast : ∀ d ∈ B, dep x d = false)
    (hC : b.CommonPoN (A ++ x :: B) n)
    (hpo : ∀ a c, (b.graphN (A ++ x :: B) n).po a c → ((b.lab x).isSome → c ≠ b.evAfter A x) →
      (b.graphN (A ++ B) n).po a c)
    (hne : ∀ A₁ e A₂, A = A₁ ++ e :: A₂ → (b.lab e).isSome → (b.lab x).isSome →
      b.evAfter A₁ e ≠ b.evAfter A x) :
    b.CommonPoN (A ++ B) n := by
  intro A' d B' e C hL hdep hd he
  -- the event of an entry after `x` is not `x`'s: another model thread
  have hneB : ∀ P y C', B = P ++ y :: C' → b.evAfter (A ++ x :: P) y ≠ b.evAfter A x := by
    intro P y C' hB heq
    have hy : y ∈ B := by rw [hB] <;> simp
    exact thr_ne_of_last hthr (hlast y hy) (congrArg Eid.tid heq).symm
  rcases split_insert x hL with ⟨P₂, hP, hB, hL'⟩ | ⟨A₂, hA, hC', hL'⟩
  · -- `x` before `e`
    have hxe : dep x e = false := hlast e (by rw [hB] <;> simp)
    rcases split_insert x hP.symm with ⟨P₃, hA', hP₂, hL''⟩ | ⟨A₃, hA, hB', hL''⟩
    · -- `x` before `d`
      have hxd : dep x d = false := hlast d (by rw [hB, hP₂] <;> simp)
      have hpoL := hC (A ++ x :: P₃) d B' e C (by simp [hL', hL'']) hdep hd he
      have h1 : b.evAfter (A ++ x :: P₃) d = b.evAfter A' d := by
        rw [evAfter_insert hthr hxd, hA']
      have hx2 : A ++ x :: P₃ ++ d :: B' = A ++ x :: (P₃ ++ d :: B') := by simp
      have h2 : b.evAfter (A ++ x :: P₃ ++ d :: B') e = b.evAfter (A' ++ d :: B') e := by
        rw [hx2, evAfter_insert hthr hxe]; simp [hA']
      rw [h1, h2] at hpoL
      refine hpo _ _ hpoL fun _ => ?_
      rw [← h2, hx2]
      exact hneB (P₃ ++ d :: B') e C (by rw [hB, hP₂] <;> simp)
    · -- `x` between `d` and `e`
      have hpoL := hC A' d (A₃ ++ x :: P₂) e C (by rw [hL', hA] <;> simp) hdep hd he
      have hB'' : A' ++ d :: (A₃ ++ x :: P₂) = A ++ x :: P₂ := by rw [hA] <;> simp
      rw [hB'', evAfter_insert hthr hxe] at hpoL
      rw [show A' ++ d :: B' = A ++ P₂ by rw [hA, hB'] <;> simp]
      refine hpo _ _ hpoL fun _ => ?_
      rw [← evAfter_insert hthr hxe]
      exact hneB P₂ e C hB
  · -- `x` after `e`
    have hpoL := hC A' d B' e (A₂ ++ x :: B) (by simp [hL']) hdep hd he
    exact hpo _ _ hpoL fun hx => hne (A' ++ d :: B') e A₂ hA he hx

/-! ## Fewer model threads -/

omit [DecidableEq X] in
/-- A log whose model threads are below `n` uses at most `n` of them. -/
theorem nthr_le_of {P : Type} : ∀ {L : List (Nat × P)} {n : Nat}, (∀ q ∈ L, q.1 < n) → numThr L ≤ n
  | [], _, _ => Nat.zero_le _
  | q :: L, n, h => by
    have ih := nthr_le_of (L := L) fun q' hq' => h q' (List.mem_cons_of_mem _ hq')
    have hq := h q (List.mem_cons_self ..)
    simp only [numThr, List.map_cons, List.foldr_cons] at ih ⊢
    omega

omit [DecidableEq X] in
/-- Over more model threads the events of a log's labels are the same. -/
theorem events_poolLabels {P : Type} (lab : P → Option (Lab Md X V O)) {L : List (Nat × P)}
    {n : Nat} (htag : ∀ q ∈ L, q.1 < n) (k : Nat) :
    (poolLabels lab L (n + k)).events = (poolLabels lab L n).events := by
  have hlen : ∀ m t, t < m → (poolLabels lab L m).len t = ((labelRun lab L).proj t).length := by
    intro m t ht
    simp [Graph.len, poolLabels, LabRun.graph, List.getElem?_range ht]
  have hnil : ∀ t, n ≤ t → (labelRun lab L).proj t = [] := by
    intro t ht
    rw [labelRun_proj]
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro l hl
    obtain ⟨q, hq, -⟩ := List.mem_filterMap.mp hl
    simp only [Concurrency.projThr, List.mem_filter, beq_iff_eq] at hq
    exact absurd (hq.2 ▸ htag q hq.1) (by omega)
  unfold Graph.events
  have h1 : (poolLabels lab L (n + k)).thr.length = n + k := by simp [poolLabels, LabRun.graph]
  have h2 : (poolLabels lab L n).thr.length = n := by simp [poolLabels, LabRun.graph]
  rw [h1, h2, List.range_add, List.flatMap_append]
  have h3 : ((List.range k).map (n + ·)).flatMap (fun t =>
      (List.range ((poolLabels lab L (n + k)).len t)).map fun i => (⟨t, i⟩ : Eid)) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro t ht
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
    rw [List.mem_range] at hi
    rw [hlen (n + k) (n + i) (by omega), hnil _ (by omega)]
    rfl
  rw [h3, List.append_nil]
  unfold List.flatMap
  congr 1
  apply List.map_congr_left
  intro t ht
  rw [List.mem_range] at ht
  rw [hlen (n + k) t (by omega), hlen n t ht]

omit [DecidableEq X] in
/-- A graph with the labels, reads-from and coherence of a well-formed graph is well formed. -/
theorem wf_congr {G H : Graph Md X V O} (hl : G.lab = H.lab) (hr : G.rf = H.rf) (hc : G.co = H.co)
    (h : G.Wf) : H.Wf := by
  have hhas : ∀ p e, G.has p e ↔ H.has p e := fun p e => by simp only [Graph.has, hl]
  have hloc : ∀ e, G.loc? e = H.loc? e := fun e => by simp only [Graph.loc?, hl]
  have hsame : ∀ a c, G.sameLoc a c ↔ H.sameLoc a c := fun a c => by
    simp only [Graph.sameLoc, hloc]
  refine ⟨fun r w hrw => ?_, fun a c hac => ?_, fun a => ?_, fun a c d h1 h2 => ?_,
    fun a c ha hc' hs hne => ?_⟩
  · rw [← hr] at hrw
    obtain ⟨h1, h2, h3⟩ := h.rf_dom r w hrw
    exact ⟨(hhas _ _).mp h1, (hhas _ _).mp h2, (hsame _ _).mp h3⟩
  · rw [← hc] at hac
    obtain ⟨h1, h2, h3⟩ := h.co_dom a c hac
    exact ⟨(hhas _ _).mp h1, (hhas _ _).mp h2, (hsame _ _).mp h3⟩
  · rw [← hc]; exact h.co_irrefl a
  · rw [← hc] at h1 h2 ⊢; exact h.co_trans a c d h1 h2
  · rw [← hc]
    exact h.co_total a c ((hhas _ _).mpr ha) ((hhas _ _).mpr hc') ((hsame _ _).mpr hs) hne

/-- **Over fewer model threads, all the log's, the graph has the same labels, reads-from and
coherence** as over more, when it is well formed over more: they do not depend on the threads with
no event. -/
theorem graphN_shrink_eq {L : List (Ev E (Access X V b.AMd))} {n N : Nat} (hn : n ≤ N)
    (htag : ∀ q ∈ b.mlog L, q.1 < n) (hW : (b.graphN L N).Wf) :
    (b.graphN L N).lab = (b.graphN L n).lab ∧ (b.graphN L N).rf = (b.graphN L n).rf ∧
      (b.graphN L N).co = (b.graphN L n).co := by
  obtain ⟨k, rfl⟩ : ∃ k, N = n + k := ⟨N - n, by omega⟩
  have hev := events_poolLabels b.plab htag k
  have hlab : (b.graphN L (n + k)).lab = (b.graphN L n).lab := by
    funext e
    show (poolLabels b.plab (b.mlog L) (n + k)).lab e = (poolLabels b.plab (b.mlog L) n).lab e
    by_cases he : e.tid < n
    · rw [lab_evAt _ _ _ _ _ _ (by omega), lab_evAt _ _ _ _ _ _ he]
    · have h1 : ¬ (poolLabels b.plab (b.mlog L) n).mem e := fun hm => by
        have := (mem_iff e).mp hm
        change e.idx < (b.graphN L n).len e.tid at this
        rw [len_graphN htag] at this
        have h0 := labCount_mlog_zero (b := b) (L := L) (t := e.tid) fun d hd hdl => by
          have := htag (b.thr d.1, d.2) (List.mem_map.mpr ⟨d, hd, rfl⟩)
          simp only at this; omega
        omega
      have h2 : ¬ (poolLabels b.plab (b.mlog L) (n + k)).mem e := fun hm => by
        have := (mem_iff e).mp hm
        change e.idx < (b.graphN L (n + k)).len e.tid at this
        rw [len_graphN (fun q hq => Nat.lt_of_lt_of_le (htag q hq) (by omega))] at this
        have h0 := labCount_mlog_zero (b := b) (L := L) (t := e.tid) fun d hd hdl => by
          have := htag (b.thr d.1, d.2) (List.mem_map.mpr ⟨d, hd, rfl⟩)
          simp only at this; omega
        omega
      have e1 : (poolLabels b.plab (b.mlog L) n).lab e = none := by simpa [Graph.mem] using h1
      have e2 : (poolLabels b.plab (b.mlog L) (n + k)).lab e = none := by simpa [Graph.mem] using h2
      rw [e1, e2]
  have hlab' : ∀ e, (poolLabels b.plab (b.mlog L) (n + k)).lab e =
      (poolLabels b.plab (b.mlog L) n).lab e := fun e => congrFun hlab e
  have hloc : ∀ e, (poolLabels b.plab (b.mlog L) (n + k)).loc? e =
      (poolLabels b.plab (b.mlog L) n).loc? e := fun e => by simp only [Graph.loc?, hlab']
  have hco : (b.graphN L (n + k)).co = (b.graphN L n).co := by
    funext a c
    simp only [graphN, poolGraph, Graph.isW, Graph.has, Graph.sameLoc, hlab', hloc]
  have hrf : (b.graphN L (n + k)).rf = (b.graphN L n).rf := by
    funext r
    show srcOf b.plab (PoolEv.src b.rsrc) (PoolEv.key b.wkey) (b.mlog L) (n + k) r =
      srcOf b.plab (PoolEv.src b.rsrc) (PoolEv.key b.wkey) (b.mlog L) n r
    have hW' := hW
    unfold srcOf at hW' ⊢
    cases hk : (evAt b.plab (b.mlog L) r).bind (PoolEv.src b.rsrc) with
    | none => rfl
    | some key =>
      simp only [hev, hlab', hloc]
      cases hf : ((poolLabels b.plab (b.mlog L) n).events.find? fun w =>
          ((poolLabels b.plab (b.mlog L) n).lab w).any Lab.isW &&
            (poolLabels b.plab (b.mlog L) n).loc? w == (poolLabels b.plab (b.mlog L) n).loc? r &&
              keyAt b.plab (PoolEv.key b.wkey) (b.mlog L) w == some key) with
      | some w => rfl
      | none =>
        exfalso
        refine not_wf_of_srcOf_missing (lab := b.plab) (src := PoolEv.src b.rsrc)
          (key := PoolEv.key b.wkey) (L := b.mlog L) (n := n + k) (r := r) ?_ hW
        unfold srcOf
        simp only [hk, hev, hlab', hloc, hf, Option.getD_none]
  exact ⟨hlab, hrf, hco⟩

/-- **Over fewer model threads, all the log's, the graph is consistent when it is over more**, for
a model that reads only events: the labels, the reads-from of a well-formed graph and coherence
do not depend on the threads with no event (`graphN_shrink_eq`). -/
theorem graphN_shrink (hext : ReadsEvents b.model.cons) {L : List (Ev E (Access X V b.AMd))}
    {n N : Nat} (hn : n ≤ N) (htag : ∀ q ∈ b.mlog L, q.1 < n) (hW : (b.graphN L N).Wf)
    (hc : b.model.cons (b.graphN L N)) :
    (b.graphN L n).Wf ∧ b.model.cons (b.graphN L n) := by
  obtain ⟨hlab, hrf, hco⟩ := graphN_shrink_eq hn htag hW
  exact ⟨wf_congr hlab hrf hco hW, hext _ _ hlab hrf hco hc⟩

/-! ## The entry to move last -/

omit [DecidableEq X] in
/-- A thread with labelled entries counted has a labelled entry. -/
theorem exists_lab_of_labCount {L : List (Ev E (Access X V b.AMd))} {t : Nat}
    (h : 0 < labCount b.plab (b.mlog L) t) : ∃ x ∈ L, b.thr x.1 = t ∧ (b.lab x).isSome := by
  refine Classical.byContradiction fun hn => ?_
  have h0 : labCount b.plab (b.mlog L) t = 0 := labCount_mlog_zero fun d hd hdl => hn ⟨d, hd, hdl⟩
  omega

/-- **The event of a labelled entry is an event of the graph.** -/
theorem mem_evAfter {A B : List (Ev E (Access X V b.AMd))} {x : Ev E (Access X V b.AMd)} {n : Nat}
    (htag : ∀ q ∈ b.mlog (A ++ x :: B), q.1 < n) (hx : (b.lab x).isSome) :
    (b.graphN (A ++ x :: B) n).mem (b.evAfter A x) := by
  rw [mem_iff, len_graphN htag, show A ++ x :: B = A ++ [x] ++ B by simp, labCount_mlog_append,
    labCount_mlog_append, labCount_mlog_single]
  simp [evAfter, hx] <;> omega

omit [DecidableEq X] in
/-- A thread's labelled events in an appended log. -/
theorem labEvs_mlog_append (L₁ L₂ : List (Ev E (Access X V b.AMd))) (t : Nat) :
    labEvs b.plab (b.mlog (L₁ ++ L₂)) t = labEvs b.plab (b.mlog L₁) t ++ labEvs b.plab (b.mlog L₂) t := by
  simp [labEvs, Binding.mlog, Concurrency.projThr, List.filter_append]

/-- **The label of a labelled entry's event is the entry's label.** -/
theorem lab_evAfter {A B : List (Ev E (Access X V b.AMd))} {x : Ev E (Access X V b.AMd)} {n : Nat}
    (htag : b.thr x.1 < n) (hx : (b.lab x).isSome) :
    (b.graphN (A ++ x :: B) n).lab (b.evAfter A x) = b.lab x := by
  show (poolLabels b.plab (b.mlog (A ++ x :: B)) n).lab _ = _
  rw [lab_evAt _ _ _ _ _ _ htag]
  have hx' : (b.plab x.2).isSome = true := hx
  have h1 : labEvs b.plab (b.mlog [x]) (b.thr x.1) = [(b.thr x.1, x.2)] := by
    simp [labEvs, Binding.mlog, Concurrency.projThr, hx']
  change ((labEvs b.plab (b.mlog (A ++ x :: B)) (b.thr x.1))[labCount b.plab (b.mlog A)
    (b.thr x.1)]?.map Prod.snd).bind b.plab = b.lab x
  rw [show A ++ x :: B = A ++ [x] ++ B by simp, labEvs_mlog_append, labEvs_mlog_append, h1,
    List.append_assoc, List.getElem?_append_right (by simp [labCount])]
  simp [labCount, Binding.lab]

/-- **A non-empty log has an entry to move last**: no later entry depends on it, and it is
unlabelled or its event has no `po ∪ rf` successor. -/
theorem exists_move (hte : b.model.TruncExact) {L : List (Ev E (Access X V b.AMd))} {n : Nat}
    (htag : ∀ q ∈ b.mlog L, q.1 < n) (hU : b.UnlabOwn L) (hC : b.CommonPoN L n)
    (hW : (b.graphN L n).Wf) (hc : b.model.cons (b.graphN L n)) (hne : L ≠ []) :
    ∃ A x B, L = A ++ x :: B ∧ (∀ d ∈ B, dep x d = false) ∧
      ((b.lab x).isSome → (b.graphN L n).mem (b.evAfter A x) ∧
        ∀ c, ¬ (b.graphN L n).porfStep (b.evAfter A x) c) := by
  by_cases hlab : ∃ x ∈ L, (b.lab x).isSome
  · -- a `po ∪ rf`-maximal event, and the last labelled entry of its thread
    obtain ⟨A₀, x₀, B₀, hL₀, hx₀, -⟩ := exists_split_last _ L hlab
    have hm₀ : (b.graphN L n).mem (b.evAfter A₀ x₀) := by
      subst hL₀; exact mem_evAfter htag hx₀
    have hac : Acyclic (b.graphN L n).porfStep := fun a h =>
      hte.porf.porf _ hW hc.1 a (transGen_mono (fun _ _ h => h.elim (fun h => .inl (.single h))
        (fun h => .inr h)) h)
    obtain ⟨m, hm, hmax⟩ := exists_maximal (b.graphN L n).porfStep (b.graphN L n).events
      (fun _ c h => (mem_events c).mpr (mem_of_porfStep hW h).2) hac (b.evAfter A₀ x₀)
      ((mem_events _).mpr hm₀)
    have hmm : (b.graphN L n).mem m := (mem_events m).mp hm
    haveI := hte.prefixClosed
    have hlast := (drop_maximal (m := b.model.toModel) hW hc hmm hmax).1
    have hpos : 0 < labCount b.plab (b.mlog L) m.tid := by
      have := (mem_iff m).mp hmm; rw [len_graphN htag] at this; omega
    obtain ⟨A, x, B, hL, ⟨hxt, hx⟩, hB⟩ := exists_split_last
      (fun y => b.thr y.1 = m.tid ∧ (b.lab y).isSome) L (exists_lab_of_labCount hpos)
    have hev : b.evAfter A x = m := by
      have hc' : labCount b.plab (b.mlog L) m.tid = labCount b.plab (b.mlog A) m.tid + 1 := by
        rw [hL, show A ++ x :: B = A ++ [x] ++ B by simp, labCount_mlog_append,
          labCount_mlog_append, labCount_mlog_single, labCount_mlog_zero hB]
        simp [hxt, hx]
      rw [hlast]
      simp only [evAfter, lastOf, hxt, len_graphN htag, hc', Nat.add_sub_cancel]
    by_cases hK : ∃ d ∈ B, dep x d = true
    · -- the last later entry depending on `x`: unlabelled, about its own thread only
      obtain ⟨B₁, y, B₂, hB₁, hxy, hB₂⟩ := exists_split_last (fun d => dep x d = true) B hK
      have hL' : L = A ++ x :: B₁ ++ y :: B₂ := by rw [hL, hB₁] <;> simp
      have hy : b.lab y = none := by
        cases hyl : b.lab y with
        | none => rfl
        | some l =>
          exfalso
          have hpo := hC A x B₁ y B₂ hL' hxy hx (by simp [hyl])
          rw [hev] at hpo
          obtain ⟨c, hc⟩ := transGen_head hpo
          exact hmax c (.inl hc)
      have hyown := hU y (by rw [hL'] <;> simp) hy
      obtain ⟨t, htx, hty⟩ := dep_iff.mp hxy
      have ht := hyown t hty
      subst ht
      refine ⟨A ++ x :: B₁, y, B₂, by rw [hL'] <;> simp, fun d hd => ?_, fun h => by simp [hy] at h⟩
      cases hyd : dep y d with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨t', hty', htd⟩ := dep_iff.mp hyd
        rw [hyown t' hty'] at htd
        exact hB₂ d hd (dep_iff.mpr ⟨y.1, htx, htd⟩)
    · refine ⟨A, x, B, hL, fun d hd => ?_, fun _ => ⟨hev ▸ hmm, hev ▸ hmax⟩⟩
      cases hxd : dep x d with
      | false => rfl
      | true => exact absurd ⟨d, hd, hxd⟩ hK
  · -- no labelled entry: the last entry
    obtain ⟨A, z, rfl⟩ := List.eq_nil_or_concat L |>.resolve_left hne
    refine ⟨A, z, [], by simp, fun d hd => absurd hd List.not_mem_nil, fun hz => ?_⟩
    exact absurd ⟨z, by simp, hz⟩ hlab

/-! ## Removing it -/

/-- **Without a labelled entry moved last, the graph is the graph with its event dropped**,
consistent, with fewer `po ∪ rf` edges, and `CommonPo` carries over. -/
theorem erase_lab (hte : b.model.TruncExact) (hthr : Function.Injective b.thr)
    {A B : List (Ev E (Access X V b.AMd))} {x : Ev E (Access X V b.AMd)} {n : Nat}
    (htag : ∀ q ∈ b.mlog (A ++ x :: B), q.1 < n)
    (hW : (b.graphN (A ++ x :: B) n).Wf) (hc : b.model.cons (b.graphN (A ++ x :: B) n))
    (hlast : ∀ d ∈ B, dep x d = false) (hx : (b.lab x).isSome)
    (hmem : (b.graphN (A ++ x :: B) n).mem (b.evAfter A x))
    (hmax : ∀ c, ¬ (b.graphN (A ++ x :: B) n).porfStep (b.evAfter A x) c) :
    (b.graphN (A ++ B) n).Wf ∧ b.model.cons (b.graphN (A ++ B) n) ∧
      (b.CommonPoN (A ++ x :: B) n → b.CommonPoN (A ++ B) n) ∧
      Rel.Sub (b.graphN (A ++ B) n).porfStep (b.graphN (A ++ x :: B) n).porfStep := by
  obtain ⟨G, hG⟩ : ∃ G, G = b.graphN (A ++ x :: B) n := ⟨_, rfl⟩
  rw [← hG] at hW hc hmem hmax
  obtain ⟨t, ht⟩ : ∃ t, t = b.thr x.1 := ⟨_, rfl⟩
  -- `B` has no entry of `x`'s model thread
  have hB0 : labCount b.plab (b.mlog B) t = 0 := labCount_mlog_zero fun d hd hdt => by
    rw [ht] at hdt
    exact thr_ne_of_last hthr (hlast d hd) hdt.1.symm
  have hlen : ∀ u, G.len u = labCount b.plab (b.mlog A) u + labCount b.plab (b.mlog [x]) u +
      labCount b.plab (b.mlog B) u := fun u => by
    rw [hG, len_graphN htag, show A ++ x :: B = A ++ [x] ++ B by simp, labCount_mlog_append,
      labCount_mlog_append]
  have hx1 : labCount b.plab (b.mlog [x]) t = 1 := by rw [labCount_mlog_single]; simp [← ht, hx]
  have hlastOf : b.evAfter A x = G.lastOf t := by
    have h1 : G.len t - 1 = labCount b.plab (b.mlog A) t := by rw [hlen t, hx1, hB0]; omega
    simp only [evAfter, lastOf, ← ht, h1]
  haveI := hte.prefixClosed
  obtain ⟨-, hWd, hcd⟩ := drop_maximal (m := b.model.toModel) hW hc hmem hmax
  have htid : (b.evAfter A x).tid = t := ht.symm
  rw [htid] at hWd hcd
  -- the closed prefix without the event
  have hPC : G.PorfClosed (G.lensDrop t) := fun a c h _ =>
    lt_lensDrop (mem_of_porfStep hW h).1 (fun ha => hmax c (hlastOf ▸ ha ▸ h))
  have hcount : labCount b.plab (b.mlog (A ++ B)) = G.lensDrop t := by
    funext u
    rw [labCount_mlog_append]
    simp only [Graph.lensDrop, hlen]
    by_cases hu : u = t
    · subst hu; simp [hx1, hB0]
    · rw [labCount_mlog_single_zero (t := u) (.inl (by rw [← ht]; exact Ne.symm hu))]; simp [hu]
  have hsc := SameCommon.move_last (A := A) hlast
  have hGs : G = poolGraph b.plab (PoolEv.src b.rsrc) (PoolEv.key b.wkey)
      (b.mlog (A ++ B ++ [x])) n := hG.trans (graphN_sameCommon hthr hsc n)
  have hdrop : b.graphN (A ++ B) n = G.dropLast t := by
    have htake : (b.mlog (A ++ B ++ [x])).take (A ++ B).length = b.mlog (A ++ B) := by
      rw [show b.mlog (A ++ B ++ [x]) = b.mlog (A ++ B) ++ b.mlog [x] from List.map_append ..,
        show (A ++ B).length = (b.mlog (A ++ B)).length by simp [Binding.mlog],
        List.take_append_of_le_length (Nat.le_refl _), List.take_length]
    have h := poolGraph_take b.plab (src := PoolEv.src b.rsrc) (key := PoolEv.key b.wkey)
      (L := b.mlog (A ++ B ++ [x])) (n := n) (A ++ B).length (by rw [← hGs]; exact hW)
      (by rw [← hGs, htake, hcount]; exact hPC.rfClosed)
    rw [htake] at h
    rw [show b.graphN (A ++ B) n = _ from h, ← hGs, hcount]
    rfl
  refine ⟨hdrop ▸ hWd, hdrop ▸ hcd, fun hC => commonPoN_erase hthr hlast hC
    (fun a c hac hcne => ?_) (fun A₁ e A₂ hA he _ heq => ?_), fun a c h => ?_⟩
  · -- program order between events other than `x`'s survives
    rw [← hG] at hac
    rw [hdrop]
    have hmemc := (mem_of_po hac).2
    have hmema := (mem_of_po hac).1
    have hc' : c ≠ G.lastOf t := hlastOf ▸ hcne hx
    have ha' : a ≠ G.lastOf t := fun ha => by
      obtain ⟨c', hc'⟩ := transGen_head hac
      exact hmax c' (.inl (hlastOf ▸ ha ▸ hc'))
    have := RE.Back.po.restrict G (G.lensDrop t) hPC a c (lt_lensDrop hmema ha')
      (lt_lensDrop hmemc hc') (by rw [RE.den_po]; exact hac)
    rw [RE.den_po] at this
    exact this
  · -- an earlier labelled entry has an earlier event
    have hti := congrArg Eid.tid heq
    have hix := congrArg Eid.idx heq
    simp only [evAfter] at hti hix
    rw [hti, hA, show A₁ ++ e :: A₂ = A₁ ++ [e] ++ A₂ by simp, labCount_mlog_append,
      labCount_mlog_append, labCount_mlog_single] at hix
    simp [hti, he] at hix
    omega
  · -- the edges of the graph without the event are edges of the graph
    rw [hdrop] at h
    rw [← hG]
    exact Graph.porfStep_restrict (G := G) _ a c h

/-- **An unlabelled entry moved last leaves the graph as it is**, and `CommonPo` carries over. -/
theorem erase_unlab (hthr : Function.Injective b.thr) {A B : List (Ev E (Access X V b.AMd))}
    {x : Ev E (Access X V b.AMd)} {n : Nat} (hC : b.CommonPoN (A ++ x :: B) n)
    (hlast : ∀ d ∈ B, dep x d = false) (hx : b.lab x = none) : b.CommonPoN (A ++ B) n :=
  commonPoN_erase hthr hlast hC (fun a c h _ => by rwa [← graphN_erase_unlab hx])
    (fun _ _ _ _ _ h => by simp [hx] at h)

/-! ## Along a dependency and a relation

The argument holds for any dependency between entries that keeps each thread's entries in order,
and along any relation `r` on events that contains `po ∪ rf` and is acyclic among the graph's
events. A dependency is given by indices: `ab i x`, entry `x` is about index `i`, every entry
being about its thread's own index `own x.1`; a re-ordering keeps, for every index, the order of
the entries about it (`SameProj ab`), so each thread's order and the graph (`graphN_sameProj`).
The threads, each entry about the threads it names (`about`), are one such dependency
(`SameCommon`); a finer one lets a re-ordering exchange two entries about a common thread that
read and write disjoint parts of its state. The bridge then asks of a log that its unlabelled
entries be about their thread's own index only (`UnlabOwnBy`) and that two labelled entries about
a common index be joined along `r` (`CommonPoDep`), and moves last an entry whose event has no
successor along `r` (`exists_move_dep`); a path along `r` between the other events avoids it
(`commonPoDep_erase`). -/

section Dep

variable {ι : Type}

omit [DecidableEq X] in
/-- **A re-ordering that keeps every index's order keeps every thread's**, when each entry is
about its thread's own index. -/
theorem sameThreads_of_sameProj {own : Tid → ι} {ab : ι → Ev E (Access X V b.AMd) → Bool}
    (hown : ∀ e, ab (own e.1) e = true) {L L' : List (Ev E (Access X V b.AMd))}
    (h : SameProj ab L L') : SameThreads Prod.fst L L' := by
  have bl : ∀ p q : Bool, (p = true → q = true) → p = (p && q) := by
    intro p q h; cases p <;> cases q <;> simp_all
  have key : ∀ (N : List (Ev E (Access X V b.AMd))) (t : Tid),
      Concurrency.projThr Prod.fst N t = Concurrency.projThr Prod.fst (N.filter (ab (own t))) t := by
    intro N t
    simp only [Concurrency.projThr, List.filter_filter]
    apply List.filter_congr
    intro e _
    refine bl _ _ fun hp => ?_
    have he : e.1 = t := of_decide_eq_true hp
    subst he
    exact hown e
  intro t
  rw [key L t, key L' t, h (own t)]

omit [DecidableEq X] in
/-- A re-ordering that keeps each thread's order has the original's entries. -/
theorem mem_of_sameThreads {L L' : List (Ev E (Access X V b.AMd))}
    (h : SameThreads Prod.fst L L') {y : Ev E (Access X V b.AMd)} (hy : y ∈ L') : y ∈ L := by
  have h1 : y ∈ Concurrency.projThr Prod.fst L' y.1 := by simp [Concurrency.projThr, hy]
  rw [← h y.1] at h1
  simpa [Concurrency.projThr] using h1

/-- **Re-orderings that keep each index's order keep the graph**, when each entry is about its
thread's own index. -/
theorem graphN_sameProj (hthr : Function.Injective b.thr) {own : Tid → ι}
    {ab : ι → Ev E (Access X V b.AMd) → Bool} (hown : ∀ e, ab (own e.1) e = true)
    {L L' : List (Ev E (Access X V b.AMd))} (h : SameProj ab L L') (n : Nat) :
    b.graphN L n = b.graphN L' n :=
  poolGraph_of_sameThreads _ _ _ (mlog_sameThreads_of hthr (sameThreads_of_sameProj hown h)) n

omit [DecidableEq X] in
/-- Two entries about no common index are of two model threads. -/
theorem thr_ne_of_apart (hthr : Function.Injective b.thr) {own : Tid → ι}
    {ab : ι → Ev E (Access X V b.AMd) → Bool} (hown : ∀ e, ab (own e.1) e = true)
    {x d : Ev E (Access X V b.AMd)} (h : Apart ab x d) : b.thr x.1 ≠ b.thr d.1 := by
  intro he
  have h1 := h (own x.1) (hown x)
  rw [hthr he, hown d] at h1
  cases h1

omit [DecidableEq X] in
/-- **Inserting an entry of another model thread, or an unlabelled one, before `d` does not change
`d`'s event.** -/
theorem evAfter_insert_of {A P : List (Ev E (Access X V b.AMd))} {x d : Ev E (Access X V b.AMd)}
    (h : b.thr x.1 ≠ b.thr d.1 ∨ b.lab x = none) :
    b.evAfter (A ++ x :: P) d = b.evAfter (A ++ P) d := by
  simp only [evAfter, Eid.mk.injEq, true_and]
  rw [show A ++ x :: P = A ++ [x] ++ P from by simp, labCount_mlog_append, labCount_mlog_append,
    labCount_mlog_append, labCount_mlog_single_zero h, Nat.add_zero]

omit [DecidableEq X] in
/-- Two entries are about a common thread exactly when they are not apart for `about`. -/
theorem dep_eq_true_iff {d e : Ev E (Access X V b.AMd)} : dep d e = true ↔ ¬ Apart about d e := by
  rw [dep_iff]
  constructor
  · rintro ⟨t, hd, he⟩ h
    rw [h t hd] at he
    cases he
  · intro h
    refine Classical.byContradiction fun hn => h fun t ht => ?_
    cases he : about t e
    · rfl
    · exact absurd ⟨t, ht, he⟩ hn

variable (b) in
/-- **Every unlabelled entry is about its thread's own index only**, for the dependency `ab`
whose own index of thread `t` is `own t`. `UnlabOwn` is the case of threads (`about`,
`own := id`). -/
def UnlabOwnBy (own : Tid → ι) (ab : ι → Ev E (Access X V b.AMd) → Bool)
    (L : List (Ev E (Access X V b.AMd))) : Prop :=
  ∀ x ∈ L, b.lab x = none → ∀ i, ab i x = true → i = own x.1

variable (b) in
/-- **Entries about a common index are joined along `r`**: of two labelled entries of the log
about a common index of `ab` (not `Apart ab`), the earlier one's event reaches the later one's
along `r` among the graph's events, over `n` model threads. With `about`, it is `CommonPoVia r`
(`commonPoDep_about_iff`); `CommonPoN` gives it along `po ∪ rf` (`CommonPoN.dep`). -/
def CommonPoDep (ab : ι → Ev E (Access X V b.AMd) → Bool) (r : Rel)
    (L : List (Ev E (Access X V b.AMd))) (n : Nat) : Prop :=
  ∀ A d B e C, L = A ++ d :: B ++ e :: C → ¬ Apart ab d e → (b.lab d).isSome →
    (b.lab e).isSome → Relation.TransGen
      (fun x y => r x y ∧ (b.graphN L n).mem x ∧ (b.graphN L n).mem y)
      (b.evAfter A d) (b.evAfter (A ++ d :: B) e)

/-- **`CommonPo` joins entries about a common thread along `po ∪ rf`.** -/
theorem CommonPoN.dep {L : List (Ev E (Access X V b.AMd))} {n : Nat} (hC : b.CommonPoN L n) :
    b.CommonPoDep about (b.graphN L n).porfStep L n :=
  fun A d B e C hL hdep hd he => transGen_mono (fun _ _ h => ⟨.inl h,
    (mem_of_poStep h).1, (mem_of_poStep h).2⟩) (hC A d B e C hL (dep_eq_true_iff.mpr hdep) hd he)

/-- **`CommonPoDep` along a relation is `CommonPoDep` along a larger one.** -/
theorem CommonPoDep.mono {ab : ι → Ev E (Access X V b.AMd) → Bool} {r r' : Rel}
    {L : List (Ev E (Access X V b.AMd))} {n : Nat} (hC : b.CommonPoDep ab r L n)
    (h : ∀ a c, r a c → r' a c) : b.CommonPoDep ab r' L n :=
  fun A d B e C hL hdep hd he =>
    transGen_mono (fun _ _ h' => ⟨h _ _ h'.1, h'.2⟩) (hC A d B e C hL hdep hd he)

/-- **Without a labelled entry whose event is `po ∪ rf`-maximal, the graph is the graph with that
event dropped**, when no later entry is of its model thread: consistent, with fewer `po ∪ rf`
edges, its events those of the graph but the dropped one (`erase_lab` for later entries of other
threads, whatever they are about). -/
theorem erase_lab_thr (hte : b.model.TruncExact) (hthr : Function.Injective b.thr)
    {A B : List (Ev E (Access X V b.AMd))} {x : Ev E (Access X V b.AMd)} {n : Nat}
    (htag : ∀ q ∈ b.mlog (A ++ x :: B), q.1 < n)
    (hW : (b.graphN (A ++ x :: B) n).Wf) (hc : b.model.cons (b.graphN (A ++ x :: B) n))
    (hB : ∀ d ∈ B, b.thr x.1 ≠ b.thr d.1) (hx : (b.lab x).isSome)
    (hmem : (b.graphN (A ++ x :: B) n).mem (b.evAfter A x))
    (hmax : ∀ c, ¬ (b.graphN (A ++ x :: B) n).porfStep (b.evAfter A x) c) :
    (b.graphN (A ++ B) n).Wf ∧ b.model.cons (b.graphN (A ++ B) n) ∧
      Rel.Sub (b.graphN (A ++ B) n).porfStep (b.graphN (A ++ x :: B) n).porfStep ∧
      ∀ e, (b.graphN (A ++ B) n).mem e ↔
        (b.graphN (A ++ x :: B) n).mem e ∧ e ≠ b.evAfter A x := by
  obtain ⟨G, hG⟩ : ∃ G, G = b.graphN (A ++ x :: B) n := ⟨_, rfl⟩
  rw [← hG] at hW hc hmem hmax ⊢
  obtain ⟨t, ht⟩ : ∃ t, t = b.thr x.1 := ⟨_, rfl⟩
  have hB0 : labCount b.plab (b.mlog B) t = 0 := labCount_mlog_zero fun d hd hdt => by
    rw [ht] at hdt
    exact hB d hd hdt.1.symm
  have hlen : ∀ u, G.len u = labCount b.plab (b.mlog A) u + labCount b.plab (b.mlog [x]) u +
      labCount b.plab (b.mlog B) u := fun u => by
    rw [hG, len_graphN htag, show A ++ x :: B = A ++ [x] ++ B by simp, labCount_mlog_append,
      labCount_mlog_append]
  have hx1 : labCount b.plab (b.mlog [x]) t = 1 := by rw [labCount_mlog_single]; simp [← ht, hx]
  have hlastOf : b.evAfter A x = G.lastOf t := by
    have h1 : G.len t - 1 = labCount b.plab (b.mlog A) t := by rw [hlen t, hx1, hB0]; omega
    simp only [evAfter, lastOf, ← ht, h1]
  haveI := hte.prefixClosed
  obtain ⟨-, hWd, hcd⟩ := drop_maximal (m := b.model.toModel) hW hc hmem hmax
  have htid : (b.evAfter A x).tid = t := ht.symm
  rw [htid] at hWd hcd
  have hPC : G.PorfClosed (G.lensDrop t) := fun a c h _ =>
    lt_lensDrop (mem_of_porfStep hW h).1 (fun ha => hmax c (hlastOf ▸ ha ▸ h))
  have hcount : labCount b.plab (b.mlog (A ++ B)) = G.lensDrop t := by
    funext u
    rw [labCount_mlog_append]
    simp only [Graph.lensDrop, hlen]
    by_cases hu : u = t
    · subst hu; simp [hx1, hB0]
    · rw [labCount_mlog_single_zero (t := u) (.inl (by rw [← ht]; exact Ne.symm hu))]; simp [hu]
  -- `x` moved last keeps each thread's order: no later entry is of its thread
  have hst : SameThreads Prod.fst (A ++ x :: B) (A ++ B ++ [x]) :=
    sameThreads_of_sameProj (own := id)
      (ab := fun u (e : Ev E (Access X V b.AMd)) => decide (e.1 = u))
      (fun e => decide_eq_true rfl) (SameProj.move_last fun d hd u hu => by
        have hne : x.1 ≠ d.1 := fun h => hB d hd (by rw [h])
        rw [decide_eq_true_iff] at hu
        subst hu
        exact decide_eq_false (Ne.symm hne))
  have hGs : G = poolGraph b.plab (PoolEv.src b.rsrc) (PoolEv.key b.wkey)
      (b.mlog (A ++ B ++ [x])) n :=
    hG.trans (poolGraph_of_sameThreads _ _ _ (mlog_sameThreads_of hthr hst) n)
  have hdrop : b.graphN (A ++ B) n = G.dropLast t := by
    have htake : (b.mlog (A ++ B ++ [x])).take (A ++ B).length = b.mlog (A ++ B) := by
      rw [show b.mlog (A ++ B ++ [x]) = b.mlog (A ++ B) ++ b.mlog [x] from List.map_append ..,
        show (A ++ B).length = (b.mlog (A ++ B)).length by simp [Binding.mlog],
        List.take_append_of_le_length (Nat.le_refl _), List.take_length]
    have h := poolGraph_take b.plab (src := PoolEv.src b.rsrc) (key := PoolEv.key b.wkey)
      (L := b.mlog (A ++ B ++ [x])) (n := n) (A ++ B).length (by rw [← hGs]; exact hW)
      (by rw [← hGs, htake, hcount]; exact hPC.rfClosed)
    rw [htake] at h
    rw [show b.graphN (A ++ B) n = _ from h, ← hGs, hcount]
    rfl
  refine ⟨hdrop ▸ hWd, hdrop ▸ hcd, fun a c h => ?_, fun e => ?_⟩
  · rw [hdrop] at h
    exact Graph.porfStep_restrict (G := G) _ a c h
  · rw [hdrop, mem_dropLast, hlastOf]

/-- **`CommonPoDep` survives the removal of an entry**, when every later entry is of another model
thread or the entry is unlabelled, and a path along `r` between two events of the smaller graph
runs among its events. -/
theorem commonPoDep_erase {ab : ι → Ev E (Access X V b.AMd) → Bool} {r : Rel}
    {A B : List (Ev E (Access X V b.AMd))} {x : Ev E (Access X V b.AMd)} {n : Nat}
    (hins : ∀ d ∈ B, b.thr x.1 ≠ b.thr d.1 ∨ b.lab x = none)
    (htag₀ : ∀ q ∈ b.mlog (A ++ B), q.1 < n) (hC : b.CommonPoDep ab r (A ++ x :: B) n)
    (hpath : ∀ a c, Relation.TransGen (fun u v => r u v ∧ (b.graphN (A ++ x :: B) n).mem u ∧
        (b.graphN (A ++ x :: B) n).mem v) a c → (b.graphN (A ++ B) n).mem a →
      (b.graphN (A ++ B) n).mem c → Relation.TransGen (fun u v => r u v ∧
        (b.graphN (A ++ B) n).mem u ∧ (b.graphN (A ++ B) n).mem v) a c) :
    b.CommonPoDep ab r (A ++ B) n := by
  intro A' d B' e C hL hdep hd he
  have hLd : A ++ B = A' ++ d :: (B' ++ e :: C) := by rw [hL]; simp
  have hmd : (b.graphN (A ++ B) n).mem (b.evAfter A' d) := by
    have h := mem_evAfter (A := A') (B := B' ++ e :: C) (n := n) (by rw [← hLd]; exact htag₀) hd
    rwa [← hLd] at h
  have hme : (b.graphN (A ++ B) n).mem (b.evAfter (A' ++ d :: B') e) := by
    have h := mem_evAfter (A := A' ++ d :: B') (B := C) (n := n) (by rw [← hL]; exact htag₀) he
    rwa [← hL] at h
  refine hpath _ _ ?_ hmd hme
  rcases split_insert x hL with ⟨P₂, hP, hB, hL'⟩ | ⟨A₂, hA, hC', hL'⟩
  · -- `x` before `e`
    have hxe := hins e (by rw [hB]; simp)
    rcases split_insert x hP.symm with ⟨P₃, hA', hP₂, hL''⟩ | ⟨A₃, hA, hB', hL''⟩
    · -- `x` before `d`
      have hxd := hins d (by rw [hB, hP₂]; simp)
      have hp := hC (A ++ x :: P₃) d B' e C (by simp [hL', hL'']) hdep hd he
      have h1 : b.evAfter (A ++ x :: P₃) d = b.evAfter A' d := by
        rw [evAfter_insert_of hxd, hA']
      have hx2 : A ++ x :: P₃ ++ d :: B' = A ++ x :: (P₃ ++ d :: B') := by simp
      have h2 : b.evAfter (A ++ x :: P₃ ++ d :: B') e = b.evAfter (A' ++ d :: B') e := by
        rw [hx2, evAfter_insert_of hxe]; simp [hA']
      rwa [h1, h2] at hp
    · -- `x` between `d` and `e`
      have hp := hC A' d (A₃ ++ x :: P₂) e C (by rw [hL', hA] <;> simp) hdep hd he
      have hB'' : A' ++ d :: (A₃ ++ x :: P₂) = A ++ x :: P₂ := by rw [hA] <;> simp
      rw [hB'', evAfter_insert_of hxe] at hp
      rwa [show A' ++ d :: B' = A ++ P₂ by rw [hA, hB'] <;> simp]
  · -- `x` after `e`
    exact hC A' d B' e (A₂ ++ x :: B) (by simp [hL']) hdep hd he

/-- **A non-empty log has an entry to move last, along `r` and the dependency `ab`**: no later
entry shares an index with it, and it is unlabelled or its event has no successor along `r` among
the graph's events. It is the last labelled entry of the thread of an `r`-maximal event, or else
the last later entry sharing an index with it: unlabelled by `CommonPoDep`, so about its thread's
own index only (`UnlabOwnBy`), which the maximal entry is about too, so no entry after it shares
an index with it. -/
theorem exists_move_dep (hte : b.model.TruncExact) {own : Tid → ι}
    {ab : ι → Ev E (Access X V b.AMd) → Bool} (r : Rel) {L : List (Ev E (Access X V b.AMd))}
    {n : Nat} (htag : ∀ q ∈ b.mlog L, q.1 < n) (hU : b.UnlabOwnBy own ab L)
    (hC : b.CommonPoDep ab r L n) (hr : Rel.Sub (b.graphN L n).porfStep r)
    (hac : Acyclic (fun a c => r a c ∧ (b.graphN L n).mem a ∧ (b.graphN L n).mem c))
    (hW : (b.graphN L n).Wf) (hc : b.model.cons (b.graphN L n)) (hne : L ≠ []) :
    ∃ A x B, L = A ++ x :: B ∧ (∀ d ∈ B, Apart ab x d) ∧
      ((b.lab x).isSome → (b.graphN L n).mem (b.evAfter A x) ∧
        ∀ c, (b.graphN L n).mem c → ¬ r (b.evAfter A x) c) := by
  classical
  by_cases hlab : ∃ x ∈ L, (b.lab x).isSome
  · -- an `r`-maximal event, and the last labelled entry of its thread
    obtain ⟨A₀, x₀, B₀, hL₀, hx₀, -⟩ := exists_split_last _ L hlab
    have hm₀ : (b.graphN L n).mem (b.evAfter A₀ x₀) := by
      subst hL₀; exact mem_evAfter htag hx₀
    obtain ⟨m, hm, hmax⟩ := exists_maximal
      (fun a c => r a c ∧ (b.graphN L n).mem a ∧ (b.graphN L n).mem c) (b.graphN L n).events
      (fun _ c h => (mem_events c).mpr h.2.2) hac (b.evAfter A₀ x₀) ((mem_events _).mpr hm₀)
    have hmm : (b.graphN L n).mem m := (mem_events m).mp hm
    have hmaxr : ∀ c, (b.graphN L n).mem c → ¬ r m c := fun c hmc hrc => hmax c ⟨hrc, hmm, hmc⟩
    have hmaxp : ∀ c, ¬ (b.graphN L n).porfStep m c := fun c h =>
      hmaxr c (mem_of_porfStep hW h).2 (hr m c h)
    haveI := hte.prefixClosed
    have hlast := (drop_maximal (m := b.model.toModel) hW hc hmm hmaxp).1
    have hpos : 0 < labCount b.plab (b.mlog L) m.tid := by
      have := (mem_iff m).mp hmm; rw [len_graphN htag] at this; omega
    obtain ⟨A, x, B, hL, ⟨hxt, hx⟩, hB⟩ := exists_split_last
      (fun y => b.thr y.1 = m.tid ∧ (b.lab y).isSome) L (exists_lab_of_labCount hpos)
    have hev : b.evAfter A x = m := by
      have hc' : labCount b.plab (b.mlog L) m.tid = labCount b.plab (b.mlog A) m.tid + 1 := by
        rw [hL, show A ++ x :: B = A ++ [x] ++ B by simp, labCount_mlog_append,
          labCount_mlog_append, labCount_mlog_single, labCount_mlog_zero hB]
        simp [hxt, hx]
      rw [hlast]
      simp only [evAfter, lastOf, hxt, len_graphN htag, hc', Nat.add_sub_cancel]
    by_cases hK : ∃ d ∈ B, ¬ Apart ab x d
    · -- the last later entry sharing an index with `x`: unlabelled, about its own index only
      obtain ⟨B₁, y, B₂, hB₁, hxy, hB₂⟩ := exists_split_last (fun d => ¬ Apart ab x d) B hK
      have hL' : L = A ++ x :: B₁ ++ y :: B₂ := by rw [hL, hB₁] <;> simp
      have hy : b.lab y = none := by
        cases hyl : b.lab y with
        | none => rfl
        | some l =>
          exfalso
          have hp := hC A x B₁ y B₂ hL' hxy hx (by simp [hyl])
          rw [hev] at hp
          obtain ⟨c, hc⟩ := transGen_head hp
          exact hmax c hc
      have hyown := hU y (by rw [hL'] <;> simp) hy
      obtain ⟨i, hix, hiy⟩ : ∃ i, ab i x = true ∧ ab i y = true :=
        Classical.byContradiction fun hn => hxy fun i hi => by
          cases h : ab i y
          · rfl
          · exact absurd ⟨i, hi, h⟩ hn
      have hi := hyown i hiy
      subst hi
      refine ⟨A ++ x :: B₁, y, B₂, by rw [hL'] <;> simp, fun d hd j hj => ?_,
        fun h => by simp [hy] at h⟩
      rw [hyown j hj]
      cases hd' : ab (own y.1) d with
      | false => rfl
      | true =>
        exact absurd (fun h => by have := h _ hix; rw [hd'] at this; cases this) (hB₂ d hd)
    · refine ⟨A, x, B, hL, fun d hd => Classical.byContradiction fun h => hK ⟨d, hd, h⟩,
        fun _ => ⟨by rw [hev]; exact hmm, by rw [hev]; exact hmaxr⟩⟩
  · -- no labelled entry: the last entry
    obtain ⟨A, z, rfl⟩ := List.eq_nil_or_concat L |>.resolve_left hne
    refine ⟨A, z, [], by simp, fun d hd => absurd hd List.not_mem_nil, fun hz => ?_⟩
    exact absurd ⟨z, by simp, hz⟩ hlab

/-- **A log consistent as a whole over `n` model threads has a re-ordering keeping each index's
order, each prefix of which is consistent over `n` threads**, under a truncation-exact model, for a
dependency `ab` each entry being about its thread's own index, along a relation `r` that contains
`po ∪ rf` and is acyclic among the graph's events, when the log's unlabelled entries are about
their thread's own index only (`UnlabOwnBy`) and its labelled entries about a common index are
joined along `r` (`CommonPoDep`). `reorder_whole` is the case of threads along `po ∪ rf`. -/
theorem reorder_whole_dep (hte : b.model.TruncExact) (hthr : Function.Injective b.thr)
    {own : Tid → ι} {ab : ι → Ev E (Access X V b.AMd) → Bool}
    (hown : ∀ e, ab (own e.1) e = true) (n : Nat) (r : Rel) :
    ∀ (k : Nat) (L : List (Ev E (Access X V b.AMd))), L.length = k → (∀ q ∈ b.mlog L, q.1 < n) →
      b.UnlabOwnBy own ab L → b.CommonPoDep ab r L n → Rel.Sub (b.graphN L n).porfStep r →
      Acyclic (fun a c => r a c ∧ (b.graphN L n).mem a ∧ (b.graphN L n).mem c) →
      (b.graphN L n).Wf → b.model.cons (b.graphN L n) →
      ∃ L', SameProj ab L L' ∧
        ∀ m, (b.graphN (L'.take m) n).Wf ∧ b.model.cons (b.graphN (L'.take m) n) := by
  intro k
  induction k with
  | zero =>
    intro L hk _ _ _ _ _ hW hc
    obtain rfl := List.eq_nil_of_length_eq_zero hk
    exact ⟨[], SameProj.refl _, fun m => by simpa using ⟨hW, hc⟩⟩
  | succ k ih =>
    intro L hk htag hU hC hr hac hW hc
    obtain ⟨A, x, B, rfl, hlast, hmax⟩ :=
      exists_move_dep hte r htag hU hC hr hac hW hc (by rintro rfl; simp at hk)
    have hk0 : (A ++ B).length = k := by simp at hk ⊢; omega
    have hsub : ∀ y ∈ A ++ B, y ∈ A ++ x :: B := fun y hy => mem_insert_of_mem x hy
    have htag0 : ∀ q ∈ b.mlog (A ++ B), q.1 < n := fun q hq => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
      exact htag _ (List.mem_map.mpr ⟨y, hsub y hy, rfl⟩)
    have hU0 : b.UnlabOwnBy own ab (A ++ B) := fun y hy => hU y (hsub y hy)
    have hthrB : ∀ d ∈ B, b.thr x.1 ≠ b.thr d.1 := fun d hd =>
      thr_ne_of_apart hthr hown (hlast d hd)
    obtain ⟨hW0, hc0, hs0, hmem0, hpath⟩ : (b.graphN (A ++ B) n).Wf ∧
        b.model.cons (b.graphN (A ++ B) n) ∧
        Rel.Sub (b.graphN (A ++ B) n).porfStep (b.graphN (A ++ x :: B) n).porfStep ∧
        (∀ e, (b.graphN (A ++ B) n).mem e → (b.graphN (A ++ x :: B) n).mem e) ∧
        (∀ a c, Relation.TransGen (fun u v => r u v ∧ (b.graphN (A ++ x :: B) n).mem u ∧
          (b.graphN (A ++ x :: B) n).mem v) a c → (b.graphN (A ++ B) n).mem a →
          (b.graphN (A ++ B) n).mem c → Relation.TransGen (fun u v => r u v ∧
            (b.graphN (A ++ B) n).mem u ∧ (b.graphN (A ++ B) n).mem v) a c) := by
      cases hx : b.lab x with
      | none =>
        rw [← graphN_erase_unlab (A := A) (B := B) hx]
        exact ⟨hW, hc, fun _ _ h => h, fun _ h => h, fun _ _ h _ _ => h⟩
      | some l =>
        have hxs : (b.lab x).isSome := by simp [hx]
        obtain ⟨hmx, hmaxr⟩ := hmax hxs
        obtain ⟨hW', hc', hs', hiff⟩ := erase_lab_thr hte hthr htag hW hc hthrB hxs hmx
          fun c h => hmaxr c (mem_of_porfStep hW h).2 (hr _ _ h)
        refine ⟨hW', hc', hs', fun e he => ((hiff e).mp he).1, fun a c hp _ hcm => ?_⟩
        have hp' := transGen_avoid (e := b.evAfter A x) (fun y h => hmaxr y h.2.2 h.1) hp
          ((hiff c).mp hcm).2
        exact transGen_mono (fun u v h => ⟨h.1.1, (hiff u).mpr ⟨h.1.2.1, h.2.1⟩,
          (hiff v).mpr ⟨h.1.2.2, h.2.2⟩⟩) hp'
    have hC0 : b.CommonPoDep ab r (A ++ B) n :=
      commonPoDep_erase (fun d hd => .inl (hthrB d hd)) htag0 hC hpath
    obtain ⟨L₀', hs, hcons⟩ := ih (A ++ B) hk0 htag0 hU0 hC0 (fun a c h => hr a c (hs0 a c h))
      (Acyclic.mono (fun a c h => ⟨h.1, hmem0 a h.2.1, hmem0 c h.2.2⟩) hac) hW0 hc0
    have hsc : SameProj ab (A ++ x :: B) (L₀' ++ [x]) :=
      (SameProj.move_last hlast).trans (hs.append [x])
    refine ⟨L₀' ++ [x], hsc, fun m => ?_⟩
    by_cases hm : m ≤ L₀'.length
    · rw [List.take_append_of_le_length hm]; exact hcons m
    · rw [List.take_of_length_le (by simp; omega), ← graphN_sameProj hthr hown hsc]
      exact ⟨hW, hc⟩

/-- **The bridge along a dependency and a relation**: under a truncation-exact model that reads
only events, for a binding whose model threads are the pool's and a dependency `ab` each entry
being about its thread's own index, a log consistent as a whole whose unlabelled entries are about
their thread's own index only (`UnlabOwnBy`) and whose labelled entries about a common index are
joined along a relation `r` that contains `po ∪ rf` and is acyclic among the graph's events
(`CommonPoDep`) has a re-ordering keeping each index's order consistent in order. -/
theorem prefixReachable_whole_dep (hte : b.model.TruncExact) (hext : ReadsEvents b.model.cons)
    (hthr : Function.Injective b.thr) {own : Tid → ι} {ab : ι → Ev E (Access X V b.AMd) → Bool}
    (hown : ∀ e, ab (own e.1) e = true) (r : Rel) {L : List (Ev E (Access X V b.AMd))}
    (hU : b.UnlabOwnBy own ab L) (hC : b.CommonPoDep ab r L (numThr (b.mlog L)))
    (hr : Rel.Sub (b.graph L).porfStep r)
    (hac : Acyclic (fun a c => r a c ∧ (b.graph L).mem a ∧ (b.graph L).mem c))
    (hw : b.WCons L) : ∃ L', SameProj ab L L' ∧ b.Cons L' := by
  obtain ⟨hW, hc⟩ := hw
  have htag : ∀ q ∈ b.mlog L, q.1 < numThr (b.mlog L) := fun q hq => lt_nthr hq
  obtain ⟨L', hs, hcons⟩ := reorder_whole_dep hte hthr hown (numThr (b.mlog L)) r L.length L rfl
    htag hU hC hr hac hW hc
  refine ⟨L', hs, fun m => ?_⟩
  have hmem : ∀ y ∈ L'.take m, y ∈ L := fun y hy =>
    mem_of_sameThreads (sameThreads_of_sameProj hown hs) (List.mem_of_mem_take hy)
  have htag' : ∀ q ∈ b.mlog (L'.take m), q.1 < numThr (b.mlog (L'.take m)) := fun q hq => lt_nthr hq
  have hle : numThr (b.mlog (L'.take m)) ≤ numThr (b.mlog L) := nthr_le_of fun q hq => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
    exact htag _ (List.mem_map.mpr ⟨y, hmem y hy, rfl⟩)
  exact graphN_shrink hext hle htag' (hcons m).1 (hcons m).2

end Dep

/-! ## The bridge -/

/-- **A log consistent as a whole over `n` model threads has a common-thread re-ordering each prefix
of which is consistent over `n` threads**, under a truncation-exact model, when its labelled entries
about a common thread are in program order (`CommonPoN`) and its unlabelled entries are about their
own thread only (`UnlabOwn`): `reorder_whole_dep` for the threads, along `po ∪ rf`. -/
theorem reorder_whole (hte : b.model.TruncExact) (hthr : Function.Injective b.thr) (n : Nat) :
    ∀ (k : Nat) (L : List (Ev E (Access X V b.AMd))), L.length = k → (∀ q ∈ b.mlog L, q.1 < n) →
      b.UnlabOwn L → b.CommonPoN L n → (b.graphN L n).Wf → b.model.cons (b.graphN L n) →
      ∃ L', SameCommon L L' ∧
        ∀ m, (b.graphN (L'.take m) n).Wf ∧ b.model.cons (b.graphN (L'.take m) n) :=
  fun k L hk htag hU hC hW hc => reorder_whole_dep hte hthr (own := id) (ab := about)
    (fun _ => about_of_tag rfl) n (b.graphN L n).porfStep k L hk htag hU hC.dep (fun _ _ h => h)
    (Acyclic.mono (fun _ _ h => h.1) fun a h => hte.porf.porf _ hW hc.1 a
      (transGen_mono (fun _ _ h => h.elim (fun h => .inl (.single h)) (fun h => .inr h)) h)) hW hc

/-- **The bridge**: under a truncation-exact model that reads only events, for a binding whose
model threads are the pool's, a log consistent as a whole whose labelled entries about a common
thread are in program order (`CommonPo`) and whose unlabelled entries are about their own thread
only (`UnlabOwn`) has a common-thread re-ordering consistent in order. -/
theorem prefixReachable_whole (hte : b.model.TruncExact) (hext : ReadsEvents b.model.cons)
    (hthr : Function.Injective b.thr) {L : List (Ev E (Access X V b.AMd))} (hU : b.UnlabOwn L)
    (hC : b.CommonPo L) (hw : b.WCons L) : ∃ L', SameCommon L L' ∧ b.Cons L' := by
  obtain ⟨hW, hc⟩ := hw
  have htag : ∀ q ∈ b.mlog L, q.1 < numThr (b.mlog L) := fun q hq => lt_nthr hq
  obtain ⟨L', hs, hcons⟩ := reorder_whole hte hthr (numThr (b.mlog L)) L.length L rfl htag hU hC hW hc
  refine ⟨L', hs, fun m => ?_⟩
  have hmem : ∀ y ∈ L'.take m, y ∈ L := fun y hy => by
    have hy' := List.mem_of_mem_take hy
    have := hs.sameThreads y.1
    have h1 : y ∈ Concurrency.projThr Prod.fst L' y.1 := by simp [Concurrency.projThr, hy']
    rw [← this] at h1
    simpa [Concurrency.projThr] using h1
  have htag' : ∀ q ∈ b.mlog (L'.take m), q.1 < numThr (b.mlog (L'.take m)) := fun q hq => lt_nthr hq
  have hle : numThr (b.mlog (L'.take m)) ≤ numThr (b.mlog L) := nthr_le_of fun q hq => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
    exact htag _ (List.mem_map.mpr ⟨y, hmem y hy, rfl⟩)
  exact graphN_shrink hext hle htag' (hcons m).1 (hcons m).2

/-! ## Whole steps

A step that logs several accesses emits its events together, and a common-thread re-ordering of the
log may put another thread's event between them (`SameCommon`), which no run emits. Restated over
whole steps, the bridge reads the log as a sequence of blocks (`ms`, the moves that emitted it, each
a thread's events, `Tagged`) and re-orders the blocks whole (`SameBlocks`). Moving a block last
removes all its events at once, so every `po ∪ rf` edge out of it must stay in it: **the blocks are
acyclic along `po ∪ rf`** (`BlockAcyclic`). That is a condition on the log that the model does not
give: two steps `[write y; read x]` and `[write x; read y]` that each read the other's write give a
log consistent as a whole under sequential consistency (its events interleave), but no order of the
two steps is consistent in order (`FVM.Tests.Memory.Binding.Bridge`, `msSB`). A cycle of
blocks enters each block at an event with an edge from another block (a read, a join) and leaves
it at one with an edge to another block (a write, a spawn); when every step's entering events come
before its leaving ones (`Lab.ReadsFirst`), a cycle of blocks is a cycle of events, which a
truncation-exact model excludes (`blockAcyclic_of_readsFirst`).

The argument is the entries' (`reorder_whole`) with blocks for entries: a non-empty sequence has a
block to move last (`exists_moveB`: a `BlockStep`-maximal block, or else the last block depending
on it, which is unlabelled), removing it keeps the log consistent (`erase_block`: its events are the
tail of its thread, which keeps its `po ∪ rf` successors, `TailClosed`), and the re-ordering of the
rest, then the block, is consistent in order, the prefixes inside the block included. -/

variable (b) in
/-- **A `po ∪ rf` step from block `k₁` to block `k₂`** of a sequence of blocks: two distinct
positions, a labelled entry of the first block whose event has an immediate `po ∪ rf` edge to the
event of a labelled entry of the second, in the graph of the log over `n` model threads. -/
def BlockStep (ms : List (Tid × List (Ev E (Access X V b.AMd)))) (n k₁ k₂ : Nat) : Prop :=
  ∃ (P₁ : List (Tid × List (Ev E (Access X V b.AMd)))) (β₁ : Tid × List (Ev E (Access X V b.AMd)))
    (Q₁ P₂ : List (Tid × List (Ev E (Access X V b.AMd)))) (β₂ : Tid × List (Ev E (Access X V b.AMd)))
    (Q₂ : List (Tid × List (Ev E (Access X V b.AMd)))) (A₁ : List (Ev E (Access X V b.AMd)))
    (d : Ev E (Access X V b.AMd)) (B₁ A₂ : List (Ev E (Access X V b.AMd)))
    (e : Ev E (Access X V b.AMd)) (B₂ : List (Ev E (Access X V b.AMd))),
    ms = P₁ ++ β₁ :: Q₁ ∧ ms = P₂ ++ β₂ :: Q₂ ∧ P₁.length = k₁ ∧ P₂.length = k₂ ∧ k₁ ≠ k₂ ∧
    β₁.2 = A₁ ++ d :: B₁ ∧ β₂.2 = A₂ ++ e :: B₂ ∧ (b.lab d).isSome ∧ (b.lab e).isSome ∧
    (b.graphN (logOf ms) n).porfStep (b.evAfter (logOf P₁ ++ A₁) d) (b.evAfter (logOf P₂ ++ A₂) e)

variable (b) in
/-- **The blocks are acyclic along `po ∪ rf`**: no block reaches itself by `BlockStep`s. A cycle of
blocks need not be a cycle of events: a block may be entered at an event after the one it is left
from. -/
def BlockAcyclic (ms : List (Tid × List (Ev E (Access X V b.AMd)))) (n : Nat) : Prop :=
  ∀ k, ¬ Relation.TransGen (b.BlockStep ms n) k k

variable (b) in
/-- **A step of the relation `r` on events from block `k₁` to block `k₂`**: `BlockStep` with the
edge of `r` in place of `po ∪ rf`. The re-ordering of whole blocks along `r`
(`reorder_wholeB_via`) asks the blocks to be acyclic along these steps; `BlockStep` is the case of
`po ∪ rf` (`blockStep_iff_via`). -/
def BlockStepVia (r : Rel) (ms : List (Tid × List (Ev E (Access X V b.AMd)))) (k₁ k₂ : Nat) :
    Prop :=
  ∃ (P₁ : List (Tid × List (Ev E (Access X V b.AMd)))) (β₁ : Tid × List (Ev E (Access X V b.AMd)))
    (Q₁ P₂ : List (Tid × List (Ev E (Access X V b.AMd)))) (β₂ : Tid × List (Ev E (Access X V b.AMd)))
    (Q₂ : List (Tid × List (Ev E (Access X V b.AMd)))) (A₁ : List (Ev E (Access X V b.AMd)))
    (d : Ev E (Access X V b.AMd)) (B₁ A₂ : List (Ev E (Access X V b.AMd)))
    (e : Ev E (Access X V b.AMd)) (B₂ : List (Ev E (Access X V b.AMd))),
    ms = P₁ ++ β₁ :: Q₁ ∧ ms = P₂ ++ β₂ :: Q₂ ∧ P₁.length = k₁ ∧ P₂.length = k₂ ∧ k₁ ≠ k₂ ∧
    β₁.2 = A₁ ++ d :: B₁ ∧ β₂.2 = A₂ ++ e :: B₂ ∧ (b.lab d).isSome ∧ (b.lab e).isSome ∧
    r (b.evAfter (logOf P₁ ++ A₁) d) (b.evAfter (logOf P₂ ++ A₂) e)

omit [DecidableEq X] in
/-- **A step along `r` is one along a larger relation.** -/
theorem BlockStepVia.mono {r r' : Rel} (h : Rel.Sub r r')
    {ms : List (Tid × List (Ev E (Access X V b.AMd)))} {k₁ k₂ : Nat}
    (hs : b.BlockStepVia r ms k₁ k₂) : b.BlockStepVia r' ms k₁ k₂ := by
  obtain ⟨P₁, β₁, Q₁, P₂, β₂, Q₂, A₁, d, B₁, A₂, e, B₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    hs
  exact ⟨P₁, β₁, Q₁, P₂, β₂, Q₂, A₁, d, B₁, A₂, e, B₂, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h _ _ h10⟩

omit [DecidableEq X] in
/-- **Blocks acyclic along a relation are acyclic along a smaller one.** -/
theorem blockStepVia_acyclic_mono {r r' : Rel} (h : Rel.Sub r r')
    {ms : List (Tid × List (Ev E (Access X V b.AMd)))}
    (hA : ∀ k, ¬ Relation.TransGen (b.BlockStepVia r' ms) k k) :
    ∀ k, ¬ Relation.TransGen (b.BlockStepVia r ms) k k := by
  have key : ∀ a c, Relation.TransGen (b.BlockStepVia r ms) a c →
      Relation.TransGen (b.BlockStepVia r' ms) a c := by
    intro a c hac
    induction hac with
    | single h' => exact .single (h'.mono h)
    | tail _ h' ih => exact .tail ih (h'.mono h)
  exact fun k hk => hA k (key k k hk)

/-- A `po ∪ rf` step between blocks is a step of `po ∪ rf` as a relation (`BlockStepVia`). -/
theorem blockStep_iff_via {ms : List (Tid × List (Ev E (Access X V b.AMd)))} {n k₁ k₂ : Nat} :
    b.BlockStep ms n k₁ k₂ ↔ b.BlockStepVia (b.graphN (logOf ms) n).porfStep ms k₁ k₂ :=
  Iff.rfl

/-- **Blocks ranked along `po ∪ rf` are acyclic**: a rank of the positions that every `BlockStep`
increases. -/
theorem blockAcyclic_of_rank {ms : List (Tid × List (Ev E (Access X V b.AMd)))} {n : Nat}
    (rk : Nat → Nat) (h : ∀ k₁ k₂, b.BlockStep ms n k₁ k₂ → rk k₁ < rk k₂) :
    b.BlockAcyclic ms n := by
  intro k hk
  have : ∀ a c, Relation.TransGen (b.BlockStep ms n) a c → rk a < rk c := by
    intro a c hac
    induction hac with
    | single h' => exact h _ _ h'
    | tail _ h' ih => exact Nat.lt_trans ih (h _ _ h')
  exact Nat.lt_irrefl _ (this k k hk)

omit [DecidableEq X] in
/-- **The events of model thread `t` from its `c`-th on keep their `po ∪ rf` successors**: the tail
of a thread that a block ends, which removing the block drops. -/
def TailClosed (G : Graph Md X V O) (t c : Nat) : Prop :=
  ∀ a d, G.porfStep a d → a.tid = t → c ≤ a.idx → d.tid = t ∧ c ≤ d.idx

omit [DecidableEq X] in
/-- A shorter tail of an acyclic graph keeps its successors too: an edge back into the longer
tail's part before it would close a cycle with program order. -/
theorem TailClosed.mono {G : Graph Md X V O} {t c₀ c₁ : Nat} (h : TailClosed G t c₀)
    (hac : Acyclic G.porfStep) (hW : G.Wf) (hle : c₀ ≤ c₁) : TailClosed G t c₁ := by
  intro a d had hat hca
  obtain ⟨hdt, hdc⟩ := h a d had hat (Nat.le_trans hle hca)
  refine ⟨hdt, Nat.le_of_not_lt fun hlt => ?_⟩
  exact hac _ (.tail (.single had)
    (.inl (Graph.poStep_iff_union.mpr (.inl ⟨hdt.trans hat.symm, by omega, (mem_of_porfStep hW had).1⟩))))

omit [DecidableEq X] in
/-- A path from the tail stays in it. -/
theorem TailClosed.path {G : Graph Md X V O} {t c : Nat} (h : TailClosed G t c) {a d : Eid}
    (hp : Relation.TransGen G.porfStep a d) (ha : a.tid = t) (hc : c ≤ a.idx) :
    d.tid = t ∧ c ≤ d.idx := by
  induction hp with
  | single h' => exact h _ _ h' ha hc
  | tail _ h' ih => exact h _ _ h' ih.1 ih.2

omit [DecidableEq X] in
/-- **The events of model thread `t` from its `c`-th on keep their successors along `r`** among
the graph's events: `TailClosed` for a relation `r` other than `po ∪ rf`. -/
def TailClosedVia (G : Graph Md X V O) (r : Rel) (t c : Nat) : Prop :=
  ∀ a d, r a d → G.mem a → G.mem d → a.tid = t → c ≤ a.idx → d.tid = t ∧ c ≤ d.idx

omit [DecidableEq X] in
/-- A tail closed along a relation that contains `po ∪ rf` is closed along `po ∪ rf`. -/
theorem TailClosedVia.tailClosed {G : Graph Md X V O} {r : Rel} {t c : Nat}
    (h : TailClosedVia G r t c) (hr : Rel.Sub G.porfStep r) (hW : G.Wf) : TailClosed G t c :=
  fun a d had hat hca =>
    let ⟨hma, hmd⟩ := mem_of_porfStep hW had
    h a d (hr a d had) hma hmd hat hca

omit [DecidableEq X] in
/-- A path along `r` among the graph's events from a tail closed along `r` stays in it. -/
theorem TailClosedVia.path {G : Graph Md X V O} {r : Rel} {t c : Nat} (h : TailClosedVia G r t c)
    {a d : Eid} (hp : Relation.TransGen (fun x y => r x y ∧ G.mem x ∧ G.mem y) a d)
    (ha : a.tid = t) (hc : c ≤ a.idx) : d.tid = t ∧ c ≤ d.idx := by
  induction hp with
  | single h' => exact h _ _ h'.1 h'.2.1 h'.2.2 ha hc
  | tail _ h' ih => exact h _ _ h'.1 h'.2.1 h'.2.2 ih.1 ih.2

variable (b) in
/-- **Entries about a common thread are ordered along `r`**: of two labelled entries of the log
about a common thread or barrier, the earlier one's event reaches the later one's along `r` among
the graph's events, over `n` model threads. `CommonPoN` is the case of `po` (`CommonPoN.via`); a log
with barriers has it with `r` containing each barrier's log order (`Binding.commonPoVia_of`). -/
def CommonPoVia (r : Rel) (L : List (Ev E (Access X V b.AMd))) (n : Nat) : Prop :=
  ∀ A d B e C, L = A ++ d :: B ++ e :: C → dep d e = true → (b.lab d).isSome →
    (b.lab e).isSome → Relation.TransGen
      (fun x y => r x y ∧ (b.graphN L n).mem x ∧ (b.graphN L n).mem y)
      (b.evAfter A d) (b.evAfter (A ++ d :: B) e)

/-- **`CommonPo` is `CommonPo` along any relation that contains `po ∪ rf`.** -/
theorem CommonPoN.via {L : List (Ev E (Access X V b.AMd))} {n : Nat} {r : Rel}
    (hC : b.CommonPoN L n) (hr : Rel.Sub (b.graphN L n).porfStep r) : b.CommonPoVia r L n :=
  fun A d B e C hL hdep hd he => transGen_mono (fun x y h => ⟨hr x y (.inl h),
    (mem_of_poStep h).1, (mem_of_poStep h).2⟩) (hC A d B e C hL hdep hd he)

variable (b) in
/-- **The unlabelled entries about another thread are fresh**: an unlabelled entry about a thread
`t` other than its own is alone in its block, no block is `t`'s, no earlier entry is about `t`, and
no later unlabelled entry is. A barrier's creation is one, about its barrier, which no thread is and
which nothing names before it; an unlabelled entry about its own thread only asks nothing
(`FreshUnlab.of_unlabOwn`). Such an entry joins the blocks about its creator to those about its
barrier, which the re-ordering keeps in order: the bridge then asks a path along `r` across it
(`CommonPoViaU`). -/
def FreshUnlab (ms : List (Tid × List (Ev E (Access X V b.AMd)))) : Prop :=
  ∀ P β Q, ms = P ++ β :: Q → ∀ x ∈ β.2, b.lab x = none → ∀ t, about t x = true → t ≠ x.1 →
    β.2 = [x] ∧ (∀ γ ∈ ms, γ.1 ≠ t) ∧ (∀ y ∈ logOf P, about t y = false) ∧
      ∀ y ∈ logOf Q, b.lab y = none → about t y = false

variable (b) in
/-- **Entries about a common thread, or joined through an unlabelled entry between them, are
ordered along `r`**: `CommonPoVia`, and of two labelled entries with an unlabelled entry between
them that depends on both (a barrier's creation between an entry about its creator and one about
the barrier), the earlier one's event reaches the later one's along `r` among the graph's events.
With unlabelled entries about their own thread only it is `CommonPoVia` (`CommonPoVia.toU`). -/
def CommonPoViaU (r : Rel) (L : List (Ev E (Access X V b.AMd))) (n : Nat) : Prop :=
  ∀ A d B e C, L = A ++ d :: B ++ e :: C →
    (dep d e = true ∨ ∃ x ∈ B, b.lab x = none ∧ dep d x = true ∧ dep x e = true) →
    (b.lab d).isSome → (b.lab e).isSome → Relation.TransGen
      (fun x y => r x y ∧ (b.graphN L n).mem x ∧ (b.graphN L n).mem y)
      (b.evAfter A d) (b.evAfter (A ++ d :: B) e)

variable (b) in
/-- **Labelled entries joined through an unlabelled entry between them are ordered along `r`**
among the events of a graph `G`: the second half of `CommonPoViaU`, for the part of a log before a
move kept last, whose paths run in the whole log's graph (`Binding.reorder_wholeB_last_fresh`). -/
def ThruVia (r : Rel) (G : Graph Md X V O) (L : List (Ev E (Access X V b.AMd))) : Prop :=
  ∀ A d B e C, L = A ++ d :: B ++ e :: C →
    (∃ x ∈ B, b.lab x = none ∧ dep d x = true ∧ dep x e = true) →
    (b.lab d).isSome → (b.lab e).isSome → Relation.TransGen (fun x y => r x y ∧ G.mem x ∧ G.mem y)
      (b.evAfter A d) (b.evAfter (A ++ d :: B) e)

omit [DecidableEq X] in
/-- Unlabelled entries about their own thread only are fresh: none is about another thread. -/
theorem FreshUnlab.of_unlabOwn {ms : List (Tid × List (Ev E (Access X V b.AMd)))}
    (hU : b.UnlabOwn (logOf ms)) : b.FreshUnlab ms := by
  intro P β Q hms x hx hxl t ht hne
  exact absurd (hU x (List.mem_flatMap.mpr ⟨β, by rw [hms]; simp, hx⟩) hxl t ht) hne

/-- **With unlabelled entries about their own thread only, `CommonPoVia` is `CommonPoViaU`**: an
unlabelled entry that depends on two entries is about its thread, and so are both. -/
theorem CommonPoVia.toU {r : Rel} {L : List (Ev E (Access X V b.AMd))} {n : Nat}
    (hU : b.UnlabOwn L) (hC : b.CommonPoVia r L n) : b.CommonPoViaU r L n := by
  intro A d B e C hL hdep hd he
  refine hC A d B e C hL ?_ hd he
  rcases hdep with h | ⟨x, hx, hxl, hdx, hxe⟩
  · exact h
  · have hxL : x ∈ L := by rw [hL]; simp [hx]
    obtain ⟨t, htd, htx⟩ := dep_iff.mp hdx
    obtain ⟨u, hux, hue⟩ := dep_iff.mp hxe
    have h1 := hU x hxL hxl t htx
    have h2 := hU x hxL hxl u hux
    exact dep_iff.mpr ⟨t, htd, by rw [h1, ← h2]; exact hue⟩

/-! ### Along a dependency

The argument over whole blocks holds for any dependency `ab` with each thread's own index `own`, as
the one over entries does (`reorder_whole_dep`): the blocks are re-ordered keeping each index's
order of the blocks that touch it (`SameProj (blockAboutBy ab own)`), the unlabelled entries about
an index other than their thread's own are fresh (`FreshUnlabBy`), and two labelled entries about
a common index, or joined through an unlabelled entry between them, are joined along `r`
(`CommonPoDepU`). The threads (`about`, `own := id`) give `FreshUnlab`, `CommonPoViaU`,
`ThruVia` and `SameBlocks` (`FreshUnlab.dep`, `CommonPoViaU.dep`, `ThruVia.dep`,
`blockAboutBy_about`). -/

section DepB

variable {ι : Type} {own : Tid → ι} {ab : ι → Ev E (Access X V b.AMd) → Bool}

variable (b) in
/-- **The unlabelled entries about another index than their thread's own are fresh**: alone in
their block, about an index no block's thread owns, that no earlier entry and no later unlabelled
entry is about. `FreshUnlab` is the case of threads (`FreshUnlab.dep`). -/
def FreshUnlabBy (own : Tid → ι) (ab : ι → Ev E (Access X V b.AMd) → Bool)
    (ms : List (Tid × List (Ev E (Access X V b.AMd)))) : Prop :=
  ∀ P β Q, ms = P ++ β :: Q → ∀ x ∈ β.2, b.lab x = none → ∀ i, ab i x = true → i ≠ own x.1 →
    β.2 = [x] ∧ (∀ γ ∈ ms, own γ.1 ≠ i) ∧ (∀ y ∈ logOf P, ab i y = false) ∧
      ∀ y ∈ logOf Q, b.lab y = none → ab i y = false

variable (b) in
/-- **Entries about a common index, or joined through an unlabelled entry between them, are joined
along `r`**: `CommonPoDep`, and of two labelled entries with an unlabelled entry between them about
an index in common with each, the earlier one's event reaches the later one's along `r` among the
graph's events. `CommonPoViaU` is the case of threads (`CommonPoViaU.dep`). -/
def CommonPoDepU (ab : ι → Ev E (Access X V b.AMd) → Bool) (r : Rel)
    (L : List (Ev E (Access X V b.AMd))) (n : Nat) : Prop :=
  ∀ A d B e C, L = A ++ d :: B ++ e :: C →
    (¬ Apart ab d e ∨ ∃ x ∈ B, b.lab x = none ∧ ¬ Apart ab d x ∧ ¬ Apart ab x e) →
    (b.lab d).isSome → (b.lab e).isSome → Relation.TransGen
      (fun x y => r x y ∧ (b.graphN L n).mem x ∧ (b.graphN L n).mem y)
      (b.evAfter A d) (b.evAfter (A ++ d :: B) e)

variable (b) in
/-- **Labelled entries joined through an unlabelled entry between them are joined along `r`**
among the events of a graph `G`: the second half of `CommonPoDepU`. `ThruVia` is the case of
threads (`ThruVia.dep`). -/
def ThruDep (ab : ι → Ev E (Access X V b.AMd) → Bool) (r : Rel) (G : Graph Md X V O)
    (L : List (Ev E (Access X V b.AMd))) : Prop :=
  ∀ A d B e C, L = A ++ d :: B ++ e :: C →
    (∃ x ∈ B, b.lab x = none ∧ ¬ Apart ab d x ∧ ¬ Apart ab x e) →
    (b.lab d).isSome → (b.lab e).isSome → Relation.TransGen (fun x y => r x y ∧ G.mem x ∧ G.mem y)
      (b.evAfter A d) (b.evAfter (A ++ d :: B) e)

omit [DecidableEq X] in
/-- `FreshUnlab` is `FreshUnlabBy` for the threads. -/
theorem FreshUnlab.dep {ms : List (Tid × List (Ev E (Access X V b.AMd)))}
    (h : b.FreshUnlab ms) : b.FreshUnlabBy id about ms := h

/-- `CommonPoViaU` is `CommonPoDepU` for the threads. -/
theorem CommonPoViaU.dep {r : Rel} {L : List (Ev E (Access X V b.AMd))} {n : Nat}
    (h : b.CommonPoViaU r L n) : b.CommonPoDepU about r L n :=
  fun A d B e C hL hdep hd he => h A d B e C hL (hdep.imp dep_eq_true_iff.mpr
    fun ⟨x, hx, hxl, h1, h2⟩ => ⟨x, hx, hxl, dep_eq_true_iff.mpr h1, dep_eq_true_iff.mpr h2⟩) hd he

omit [DecidableEq X] in
/-- `ThruVia` is `ThruDep` for the threads. -/
theorem ThruVia.dep {r : Rel} {G : Graph Md X V O} {L : List (Ev E (Access X V b.AMd))}
    (h : b.ThruVia r G L) : b.ThruDep about r G L :=
  fun A d B e C hL ⟨x, hx, hxl, h1, h2⟩ hd he =>
    h A d B e C hL ⟨x, hx, hxl, dep_eq_true_iff.mpr h1, dep_eq_true_iff.mpr h2⟩ hd he

omit [DecidableEq X] in
/-- Unlabelled entries about their thread's own index only are fresh: none is about another. -/
theorem FreshUnlabBy.of_unlabOwnBy {ms : List (Tid × List (Ev E (Access X V b.AMd)))}
    (hU : b.UnlabOwnBy own ab (logOf ms)) : b.FreshUnlabBy own ab ms := by
  intro P β Q hms x hx hxl i hi hne
  exact absurd (hU x (List.mem_flatMap.mpr ⟨β, by rw [hms]; simp, hx⟩) hxl i hi) hne

/-- **With unlabelled entries about their thread's own index only, `CommonPoDep` is
`CommonPoDepU`**: an unlabelled entry about an index in common with two entries is about its
thread's own index, which both are then about. -/
theorem CommonPoDep.toU {r : Rel} {L : List (Ev E (Access X V b.AMd))} {n : Nat}
    (hU : b.UnlabOwnBy own ab L) (hC : b.CommonPoDep ab r L n) : b.CommonPoDepU ab r L n := by
  intro A d B e C hL hdep hd he
  refine hC A d B e C hL ?_ hd he
  rcases hdep with h | ⟨x, hx, hxl, hdx, hxe⟩
  · exact h
  · have hxL : x ∈ L := by rw [hL]; simp [hx]
    obtain ⟨i, hid, hix⟩ := exists_of_not_apart hdx
    obtain ⟨j, hjx, hje⟩ := exists_of_not_apart hxe
    have h1 := hU x hxL hxl i hix
    have h2 := hU x hxL hxl j hjx
    subst h1 h2
    exact not_apart_of hid hje

end DepB

omit [DecidableEq X] in
/-- A consistent graph of a truncation-exact model has no `po ∪ rf` cycle. -/
theorem porf_acyclic_of_cons (hte : b.model.TruncExact) {G : Graph Md X V O} (hW : G.Wf)
    (hc : b.model.cons G) : Acyclic G.porfStep :=
  fun a h => hte.porf.porf _ hW hc.1 a (transGen_mono (fun _ _ h => h.elim
    (fun h => .inl (.single h)) (fun h => .inr h)) h)

omit [DecidableEq X] in
/-- **The entry of the `j`-th labelled event of a model thread.** -/
theorem exists_entry {t : Nat} {L : List (Ev E (Access X V b.AMd))} {j : Nat}
    (h : j < labCount b.plab (b.mlog L) t) :
    ∃ A x B, L = A ++ x :: B ∧ (b.lab x).isSome ∧ b.thr x.1 = t ∧
      labCount b.plab (b.mlog A) t = j := by
  have h0 : labCount b.plab (b.mlog ([] : List (Ev E (Access X V b.AMd)))) t = 0 :=
    labCount_mlog_zero (fun d hd => absurd hd List.not_mem_nil)
  induction L generalizing j with
  | nil => rw [h0] at h; omega
  | cons y L ih =>
    rw [show y :: L = [y] ++ L from rfl, labCount_mlog_append, labCount_mlog_single] at h
    by_cases hy : b.thr y.1 = t ∧ (b.lab y).isSome
    · rw [ite_eq_left hy] at h
      cases j with
      | zero => exact ⟨[], y, L, rfl, hy.2, hy.1, h0⟩
      | succ j =>
        obtain ⟨A, x, B, rfl, hx, ht, hc⟩ := @ih j (by omega)
        refine ⟨y :: A, x, B, rfl, hx, ht, ?_⟩
        rw [show y :: A = [y] ++ A from rfl, labCount_mlog_append, labCount_mlog_single, ite_eq_left hy,
          hc]
        omega
    · rw [ite_eq_right hy] at h
      obtain ⟨A, x, B, rfl, hx, ht, hc⟩ := @ih j (by omega)
      refine ⟨y :: A, x, B, rfl, hx, ht, ?_⟩
      rw [show y :: A = [y] ++ A from rfl, labCount_mlog_append, labCount_mlog_single, ite_eq_right hy,
        hc]
      omega

omit [DecidableEq X] in
/-- **Entries of other model threads do not move an entry's event.** -/
theorem evAfter_insert_all {A B C : List (Ev E (Access X V b.AMd))} {d : Ev E (Access X V b.AMd)}
    (h : ∀ e ∈ B, b.thr e.1 ≠ b.thr d.1) : b.evAfter (A ++ B ++ C) d = b.evAfter (A ++ C) d := by
  simp only [evAfter, Eid.mk.injEq, true_and, labCount_mlog_append]
  rw [labCount_mlog_zero (fun e he h' => h e he h'.1), Nat.add_zero]

omit [DecidableEq X] in
/-- A common-thread re-ordering keeps the number of labelled entries of each model thread. -/
theorem labCount_sameCommon (hthr : Function.Injective b.thr) {L L' : List (Ev E (Access X V b.AMd))}
    (h : SameCommon L L') (t : Nat) :
    labCount b.plab (b.mlog L) t = labCount b.plab (b.mlog L') t := by
  simp only [labCount, labEvs]
  rw [mlog_sameThreads hthr h t]

omit [DecidableEq X] in
/-- A re-ordering that keeps each index's order of a dependency keeps the number of labelled
entries of each model thread, when each entry is about its thread's own index. -/
theorem labCount_sameProj (hthr : Function.Injective b.thr) {ι : Type} {own : Tid → ι}
    {ab : ι → Ev E (Access X V b.AMd) → Bool} (hown : ∀ e, ab (own e.1) e = true)
    {L L' : List (Ev E (Access X V b.AMd))} (h : SameProj ab L L') (t : Nat) :
    labCount b.plab (b.mlog L) t = labCount b.plab (b.mlog L') t := by
  simp only [labCount, labEvs]
  rw [mlog_sameThreads_of hthr (sameThreads_of_sameProj hown h) t]

omit [DecidableEq X] in
/-- A labelled entry of model thread `t` after `A` counts at `t`. -/
theorem labCount_lt_append {A B : List (Ev E (Access X V b.AMd))} {x : Ev E (Access X V b.AMd)}
    {t : Nat} (hx : x ∈ B) (ht : b.thr x.1 = t) (hl : (b.lab x).isSome) :
    labCount b.plab (b.mlog A) t < labCount b.plab (b.mlog (A ++ B)) t := by
  obtain ⟨B₁, B₂, rfl⟩ := List.append_of_mem hx
  rw [labCount_mlog_append, show B₁ ++ x :: B₂ = B₁ ++ [x] ++ B₂ by simp, labCount_mlog_append,
    labCount_mlog_append, labCount_mlog_single, ite_eq_left ⟨ht, hl⟩]
  omega

omit [DecidableEq X] in
/-- **`pair_insert`, the entries between the pair kept**: two entries of `X ++ Y` sit in
`X ++ M ++ Y` with the same events and every entry between them still between them. -/
theorem pair_insert_mem {Xl Ml Yl A B C : List (Ev E (Access X V b.AMd))}
    {d e : Ev E (Access X V b.AMd)}
    (hM : ∀ y ∈ Yl, ∀ m ∈ Ml, b.thr m.1 ≠ b.thr y.1) (h : Xl ++ Yl = A ++ d :: B ++ e :: C) :
    ∃ A' B' C', Xl ++ Ml ++ Yl = A' ++ d :: B' ++ e :: C' ∧ b.evAfter A' d = b.evAfter A d ∧
      b.evAfter (A' ++ d :: B') e = b.evAfter (A ++ d :: B) e ∧ ∀ y ∈ B, y ∈ B' := by
  have ins : ∀ (U W : List (Ev E (Access X V b.AMd))) (y : Ev E (Access X V b.AMd)), y ∈ Yl →
      b.evAfter (U ++ Ml ++ W) y = b.evAfter (U ++ W) y :=
    fun U W y hy => evAfter_insert_all fun m hm => hM y hy m hm
  rcases List.append_eq_append_iff.mp h with ⟨a₁, hA, hY⟩ | ⟨c₁, hX, hC'⟩
  · have heY : e ∈ Yl := by rw [hY]; simp
    rcases List.append_eq_append_iff.mp hA with ⟨a₂, hX, hd⟩ | ⟨c₂, hA', ha₁⟩
    · cases a₂ with
      | nil =>
        simp only [List.append_nil, List.nil_append] at hX hd
        subst Xl
        have hdY : d ∈ Yl := by rw [hY, ← hd]; simp
        refine ⟨A ++ Ml, B, C, by rw [hY, ← hd]; simp, ?_, ?_, fun y hy => hy⟩
        · have := ins A [] d hdY; simpa using this
        · have := ins A (d :: B) e heY; simpa using this
      | cons z a₃ =>
        simp only [List.cons_append, List.cons.injEq] at hd
        obtain ⟨rfl, hB⟩ := hd
        subst hX
        refine ⟨A, a₃ ++ Ml ++ a₁, C, by rw [hY]; simp, rfl, ?_, fun y hy => ?_⟩
        · have := ins (A ++ d :: a₃) a₁ e heY
          rw [hB]; simpa using this
        · rw [hB] at hy
          rcases List.mem_append.mp hy with h | h
          · exact List.mem_append_left _ (List.mem_append_left _ h)
          · exact List.mem_append_right _ h
    · subst hA'
      have hdY : d ∈ Yl := by rw [hY, ha₁]; simp
      refine ⟨Xl ++ Ml ++ c₂, B, C, by rw [hY, ha₁]; simp, ?_, ?_, fun y hy => hy⟩
      · have := ins Xl c₂ d hdY; simpa using this
      · have := ins Xl (c₂ ++ d :: B) e heY; simpa using this
  · cases c₁ with
    | nil =>
      simp only [List.append_nil, List.nil_append] at hX hC'
      subst hX
      have heY : e ∈ Yl := by rw [← hC']; simp
      refine ⟨A, B ++ Ml, C, by rw [← hC']; simp, rfl, ?_, fun y hy => List.mem_append_left _ hy⟩
      have := ins (A ++ d :: B) [] e heY
      simpa using this
    | cons z c₃ =>
      simp only [List.cons_append, List.cons.injEq] at hC'
      obtain ⟨rfl, hC''⟩ := hC'
      subst hX hC''
      exact ⟨A, B, c₃ ++ Ml ++ Yl, by simp, rfl, rfl, fun y hy => hy⟩

omit [DecidableEq X] in
/-- **Inserting entries of other threads than a part's keeps the events of a pair of entries**:
two entries of `X ++ Y` sit in `X ++ M ++ Y` with the same events, when no entry of `M` is of the
model thread of an entry of `Y` (`pair_insert_mem`). -/
theorem pair_insert {Xl Ml Yl A B C : List (Ev E (Access X V b.AMd))}
    {d e : Ev E (Access X V b.AMd)}
    (hM : ∀ y ∈ Yl, ∀ m ∈ Ml, b.thr m.1 ≠ b.thr y.1) (h : Xl ++ Yl = A ++ d :: B ++ e :: C) :
    ∃ A' B' C', Xl ++ Ml ++ Yl = A' ++ d :: B' ++ e :: C' ∧ b.evAfter A' d = b.evAfter A d ∧
      b.evAfter (A' ++ d :: B') e = b.evAfter (A ++ d :: B) e :=
  let ⟨A', B', C', h1, h2, h3, _⟩ := pair_insert_mem hM h
  ⟨A', B', C', h1, h2, h3⟩

/-! ### Removing a block -/

/-- **Removing the entries of a block that end their thread**, the last first: the log without
them is consistent, and the graph loses edges only. Its entries are of thread `i`, every later
entry is of another model thread, and when one is labelled, the tail of `i`'s model thread from the
block's start keeps its `po ∪ rf` successors (`TailClosed`). The entries are given last first
(`rs`). -/
theorem erase_block (hte : b.model.TruncExact) (hthr : Function.Injective b.thr)
    {Pl Ql : List (Ev E (Access X V b.AMd))} {i : Tid} {n : Nat} :
    ∀ rs : List (Ev E (Access X V b.AMd)), (∀ e ∈ rs, e.1 = i) →
      (∀ e ∈ rs, ∀ d ∈ Ql, b.thr e.1 ≠ b.thr d.1) →
      (∀ q ∈ b.mlog (Pl ++ rs.reverse ++ Ql), q.1 < n) →
      (b.graphN (Pl ++ rs.reverse ++ Ql) n).Wf →
      b.model.cons (b.graphN (Pl ++ rs.reverse ++ Ql) n) →
      ((∃ x ∈ rs, (b.lab x).isSome) → TailClosed (b.graphN (Pl ++ rs.reverse ++ Ql) n) (b.thr i)
        (labCount b.plab (b.mlog Pl) (b.thr i))) →
      (b.graphN (Pl ++ Ql) n).Wf ∧ b.model.cons (b.graphN (Pl ++ Ql) n) ∧
        Rel.Sub (b.graphN (Pl ++ Ql) n).porfStep (b.graphN (Pl ++ rs.reverse ++ Ql) n).porfStep
  | [], _, _, _, hW, hc, _ => by
    simp only [List.reverse_nil, List.append_nil] at hW hc ⊢
    exact ⟨hW, hc, fun _ _ h => h⟩
  | x :: rs, hi, hd, htag, hW, hc, hT => by
    have hL : Pl ++ (x :: rs).reverse ++ Ql = Pl ++ rs.reverse ++ x :: Ql := by simp
    rw [hL] at htag hW hc hT ⊢
    have hxi : x.1 = i := hi x (List.mem_cons_self ..)
    have hlast : ∀ d ∈ Ql, b.thr x.1 ≠ b.thr d.1 := hd x (List.mem_cons_self ..)
    have hac := porf_acyclic_of_cons hte hW hc
    obtain ⟨hW₁, hc₁, hs₁⟩ : (b.graphN (Pl ++ rs.reverse ++ Ql) n).Wf ∧
        b.model.cons (b.graphN (Pl ++ rs.reverse ++ Ql) n) ∧
        Rel.Sub (b.graphN (Pl ++ rs.reverse ++ Ql) n).porfStep
          (b.graphN (Pl ++ rs.reverse ++ x :: Ql) n).porfStep := by
      cases hx : b.lab x with
      | none =>
        rw [← graphN_erase_unlab (A := Pl ++ rs.reverse) (B := Ql) hx n]
        exact ⟨hW, hc, fun _ _ h => h⟩
      | some l =>
        have hxs : (b.lab x).isSome := by simp [hx]
        refine (fun h => ⟨h.1, h.2.1, h.2.2.1⟩) (erase_lab_thr hte hthr htag hW hc hlast hxs
          (mem_evAfter htag hxs) fun c hpc => ?_)
        -- `x`'s event is the last of its thread, and its successors are in the tail
        obtain ⟨hct, hci⟩ := hT ⟨x, List.mem_cons_self .., hxs⟩ _ _ hpc
          (by simp [evAfter, hxi]) (by simp only [evAfter, hxi, labCount_mlog_append]; omega)
        have hmc := (mem_of_porfStep hW hpc).2
        rw [mem_iff, len_graphN htag, hct] at hmc
        have hQ0 : labCount b.plab (b.mlog Ql) (b.thr i) = 0 := labCount_mlog_zero fun d hd hdt =>
          hlast d hd (by rw [hxi]; exact hdt.1.symm)
        rw [show Pl ++ rs.reverse ++ x :: Ql = Pl ++ rs.reverse ++ [x] ++ Ql by simp,
          labCount_mlog_append, labCount_mlog_append, labCount_mlog_single, hQ0] at hmc
        simp only [hxi, hxs, and_self, ↓reduceIte] at hmc
        have hmx := mem_evAfter htag hxs
        rcases Nat.lt_or_ge c.idx (b.evAfter (Pl ++ rs.reverse) x).idx with hlt | hge
        · exact hac _ (.tail (.single hpc)
            (.inl (Graph.poStep_iff_union.mpr (.inl ⟨hct.trans (by simp [evAfter, hxi]), hlt, hmx⟩))))
        · have hce : c = b.evAfter (Pl ++ rs.reverse) x := by
            obtain ⟨ct, ci⟩ := c
            simp only [evAfter, hxi, Eid.mk.injEq] at hct hge hmc ⊢
            exact ⟨hct, by omega⟩
          exact hac _ (.single (hce ▸ hpc))
    have htag₁ : ∀ q ∈ b.mlog (Pl ++ rs.reverse ++ Ql), q.1 < n := fun q hq => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
      exact htag _ (List.mem_map.mpr ⟨y, mem_insert_of_mem x hy, rfl⟩)
    obtain ⟨hW₀, hc₀, hs₀⟩ := erase_block hte hthr rs
      (fun e he => hi e (List.mem_cons_of_mem _ he)) (fun e he => hd e (List.mem_cons_of_mem _ he))
      htag₁ hW₁ hc₁ (fun ⟨y, hy, hyl⟩ a c hac' => hT ⟨y, List.mem_cons_of_mem _ hy, hyl⟩ a c
        (hs₁ a c hac'))
    exact ⟨hW₀, hc₀, fun a c h => hs₁ a c (hs₀ a c h)⟩

/-! ### A block to move last -/

/-- **A non-empty sequence of blocks has a block to move last, along a relation `r` on events that
contains `po ∪ rf` and a dependency `ab`, its unlabelled entries about another index than their
thread's own fresh** (`FreshUnlabBy`): no later block touches an index it touches, and when it has a
labelled entry, the tail of its model thread from its first event keeps its successors along `r`
(its events are that tail). It is a labelled block maximal for the steps of `r` between blocks
(`BlockStepVia`), or the last later block sharing an index with one, or the last block when none is
labelled. That later block is unlabelled (`CommonPoDepU`), and touches nothing a block after it
touches: unlabelled entries about their thread's own index only touch that index of the maximal
block; a fresh entry about another index `i`, alone in its block, is not about `i` for an earlier
block, so the maximal block touches the later block's own index, and a later labelled block about
`i` would be ordered after the maximal block across it, a later unlabelled one is not about `i`.
Neither consistency nor truncation-exactness is used. -/
theorem exists_moveB_dep {ι : Type} [DecidableEq ι] {own : Tid → ι}
    {ab : ι → Ev E (Access X V b.AMd) → Bool} (hown : ∀ e, ab (own e.1) e = true) (r : Rel)
    {ms : List (Tid × List (Ev E (Access X V b.AMd)))} {n : Nat}
    (hr : Rel.Sub (b.graphN (logOf ms) n).porfStep r) (htg : Tagged ms)
    (htag : ∀ q ∈ b.mlog (logOf ms), q.1 < n) (hF : b.FreshUnlabBy own ab ms)
    (hC : b.CommonPoDepU ab r (logOf ms) n)
    (hA : ∀ k, ¬ Relation.TransGen (b.BlockStepVia r ms) k k) (hne : ms ≠ []) :
    ∃ P β Q, ms = P ++ β :: Q ∧ (∀ γ ∈ Q, Apart (blockAboutBy ab own) β γ) ∧
      ((∃ x ∈ β.2, (b.lab x).isSome) → TailClosedVia (b.graphN (logOf ms) n) r (b.thr β.1)
        (labCount b.plab (b.mlog (logOf P)) (b.thr β.1))) := by
  classical
  have hsplit : ∀ {P' : List (Tid × List (Ev E (Access X V b.AMd)))} {β'} {Q'} {A' y B'},
      ms = P' ++ β' :: Q' → β'.2 = A' ++ y :: B' →
      logOf ms = (logOf P' ++ A') ++ y :: (B' ++ logOf Q') := by
    intro P' β' Q' A' y B' h1 h2
    rw [h1, logOf_append, logOf_cons, h2]
    simp
  let Lb : Nat → Prop := fun k => ∃ (P : List (Tid × List (Ev E (Access X V b.AMd))))
    (β : Tid × List (Ev E (Access X V b.AMd))) (Q : List (Tid × List (Ev E (Access X V b.AMd)))),
    ms = P ++ β :: Q ∧ P.length = k ∧ ∃ x ∈ β.2, (b.lab x).isSome
  by_cases hlab : ∃ k, Lb k
  · obtain ⟨k₀, hk₀⟩ := hlab
    let S := (List.range ms.length).filter fun k => decide (Lb k)
    have hmemS : ∀ k, k ∈ S ↔ Lb k := fun k => by
      simp only [S, List.mem_filter, List.mem_range, decide_eq_true_eq]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        obtain ⟨P, β, Q, rfl, rfl, -⟩ := h
        simp
    have hstepS : ∀ k₁ k₂, b.BlockStepVia r ms k₁ k₂ → k₂ ∈ S := fun k₁ k₂ h => by
      obtain ⟨-, -, -, P₂, β₂, Q₂, -, -, -, A₂, e, B₂, -, h₂, -, hk₂, -, -, he₂, -, he, -⟩ := h
      exact (hmemS k₂).mpr ⟨P₂, β₂, Q₂, h₂, hk₂, e, by rw [he₂]; simp, he⟩
    obtain ⟨k, hkS, hmax⟩ := exists_maximal_gen (b.BlockStepVia r ms) S hstepS hA k₀ ((hmemS k₀).mpr hk₀)
    obtain ⟨P, β, Q, hms, hk, x, hxβ, hx⟩ := (hmemS k).mp hkS
    obtain ⟨Ax, Bx, hβx⟩ := List.append_of_mem hxβ
    have hxt : x.1 = β.1 := htg β (by rw [hms]; simp) x hxβ
    -- every labelled entry of `β`'s model thread from `β`'s start on is in `β`
    have T1 : ∀ (P' : List (Tid × List (Ev E (Access X V b.AMd))))
        (β' : Tid × List (Ev E (Access X V b.AMd))) (Q' : List (Tid × List (Ev E (Access X V b.AMd))))
        (A' : List (Ev E (Access X V b.AMd))) (y : Ev E (Access X V b.AMd))
        (B' : List (Ev E (Access X V b.AMd))), ms = P' ++ β' :: Q' →
        β'.2 = A' ++ y :: B' → (b.lab y).isSome → b.thr y.1 = b.thr β.1 →
        labCount b.plab (b.mlog (logOf P)) (b.thr β.1) ≤
          labCount b.plab (b.mlog (logOf P' ++ A')) (b.thr β.1) → P'.length = P.length := by
      intro P' β' Q' A' y B' hms' hβ' hy hyt hle
      rcases Nat.lt_trichotomy P'.length P.length with hlt | heq | hgt
      · exfalso
        obtain ⟨M, hP, -⟩ := split_two (hms'.symm.trans hms) hlt
        have hlog : logOf P = (logOf P' ++ A') ++ (y :: (B' ++ logOf M)) := by
          rw [hP]; simp [hβ']
        have := labCount_lt_append (A := logOf P' ++ A') (B := y :: (B' ++ logOf M))
          (List.mem_cons_self ..) hyt hy
        rw [← hlog] at this
        omega
      · exact heq
      · exfalso
        obtain ⟨M, hP', -⟩ := split_two (hms.symm.trans hms') hgt
        apply hmax P'.length
        have hlog : logOf P' ++ A' = (logOf P ++ Ax) ++ (x :: (Bx ++ logOf M ++ A')) := by
          rw [hP']; simp [hβx]
        have hlt' := labCount_lt_append (A := logOf P ++ Ax) (B := x :: (Bx ++ logOf M ++ A'))
          (List.mem_cons_self ..) (rfl : b.thr x.1 = b.thr x.1) hx
        rw [← hlog] at hlt'
        refine ⟨P, β, Q, P', β', Q', Ax, x, Bx, A', y, B', hms, hms', hk, rfl, by omega, hβx, hβ',
          hx, hy, hr _ _ (.inl (Graph.poStep_iff_union.mpr (.inl ⟨?_, ?_, ?_⟩)))⟩
        · simp [evAfter, hxt, hyt]
        · simp only [evAfter]
          rw [show b.thr y.1 = b.thr x.1 by rw [hyt, hxt]]
          exact hlt'
        · rw [hsplit hms' hβ']
          exact mem_evAfter (by rw [← hsplit hms' hβ']; exact htag) hy
    -- the tail of `β`'s model thread keeps its successors
    have T : TailClosedVia (b.graphN (logOf ms) n) r (b.thr β.1)
        (labCount b.plab (b.mlog (logOf P)) (b.thr β.1)) := by
      intro a d had hma hmd hat hca
      have ha' : a.idx < labCount b.plab (b.mlog (logOf ms)) a.tid := by
        rw [← len_graphN htag]; exact (mem_iff a).mp hma
      obtain ⟨A₀, y, B₀, hL, hy, hyt, hyc⟩ := exists_entry ha'
      obtain ⟨P', β', Q', A', B', hms', hβ', hA₀⟩ := exists_block hL
      have hay : b.evAfter (logOf P' ++ A') y = a := by
        rw [← hA₀]; simp only [evAfter, hyt, hyc]
      have hd' : d.idx < labCount b.plab (b.mlog (logOf ms)) d.tid := by
        rw [← len_graphN htag]; exact (mem_iff d).mp hmd
      obtain ⟨A₁, z, B₁, hL', hz, hzt, hzc⟩ := exists_entry hd'
      obtain ⟨P'', β'', Q'', A'', B'', hms'', hβ'', hA₁⟩ := exists_block hL'
      have hdz : b.evAfter (logOf P'' ++ A'') z = d := by
        rw [← hA₁]; simp only [evAfter, hzt, hzc]
      have hP' : P'.length = P.length := T1 P' β' Q' A' y B' hms' hβ' hy (hyt.trans hat)
        (by rw [← hA₀, ← hat, hyc]; rw [← hat] at hca; exact hca)
      by_cases hP'' : P''.length = P.length
      · obtain ⟨hPP, hββ, -⟩ := split_same (hms''.symm.trans hms) hP''
        have hzβ : z.1 = β.1 := hββ ▸ htg β'' (by rw [hms'']; simp) z (by rw [hβ'']; simp)
        rw [← hdz, hPP]
        refine ⟨by simp [evAfter, hzβ], ?_⟩
        simp only [evAfter, hzβ, labCount_mlog_append]
        omega
      · exfalso
        apply hmax P''.length
        refine ⟨P', β', Q', P'', β'', Q'', A', y, B', A'', z, B'', hms', hms'', hP'.trans hk,
          rfl, by omega, hβ', hβ'', hy, hz, ?_⟩
        rw [hay, hdz]; exact had
    by_cases hK : ∃ γ ∈ Q, ¬ Apart (blockAboutBy ab own) β γ
    · -- the last later block sharing an index with `β`: unlabelled
      obtain ⟨Q₁, γ, Q₂, hQ, hγ, hQ₂⟩ :=
        exists_split_last (fun γ => ¬ Apart (blockAboutBy ab own) β γ) Q hK
      have hms₂ : ms = (P ++ β :: Q₁) ++ γ :: Q₂ := by rw [hms, hQ]; simp
      obtain ⟨t, htβ, htγ⟩ : ∃ t, TouchesBy ab own β.1 β.2 t ∧ TouchesBy ab own γ.1 γ.2 t := by
        exact Classical.byContradiction fun hn =>
          hγ (apart_blockAboutBy.mpr fun t h1 h2 => hn ⟨t, h1, h2⟩)
      have hmemL : ∀ δ ∈ ms, ∀ z ∈ δ.2, z ∈ logOf ms := fun δ hδ z hz =>
        List.mem_flatMap.mpr ⟨δ, hδ, hz⟩
      -- the unlabelled entries of a labelled block are about its thread's own index only
      have ownLab : ∀ δ ∈ ms, (∃ z ∈ δ.2, (b.lab z).isSome) → ∀ z ∈ δ.2, b.lab z = none →
          ∀ u, ab u z = true → u = own z.1 := by
        intro δ hδ ⟨z₀, hz₀, hzl⟩ z hz hzn u hu
        obtain ⟨Pδ, Qδ, hδs⟩ := List.append_of_mem hδ
        refine Classical.byContradiction fun hne => ?_
        have h1 := (hF Pδ δ Qδ hδs z hz hzn u hu hne).1
        rw [h1] at hz₀
        rw [List.mem_singleton.mp hz₀, hzn] at hzl
        cases hzl
      -- a labelled block touching `t` has a labelled entry about `t`
      have labAbout : ∀ δ ∈ ms, (∃ z ∈ δ.2, (b.lab z).isSome) → ∀ u, TouchesBy ab own δ.1 δ.2 u →
          ∃ z ∈ δ.2, (b.lab z).isSome ∧ ab u z = true := by
        intro δ hδ hlδ u ht
        obtain ⟨z₀, hz₀, hzl⟩ := hlδ
        have hz₀t := htg δ hδ z₀ hz₀
        rcases ht with ht | ⟨z, hz, hzt⟩
        · exact ⟨z₀, hz₀, hzl, by rw [ht, ← hz₀t]; exact hown z₀⟩
        · cases hzl' : b.lab z with
          | some l => exact ⟨z, hz, by simp [hzl'], hzt⟩
          | none =>
            have := ownLab δ hδ ⟨z₀, hz₀, hzl⟩ z hz hzl' u hzt
            exact ⟨z₀, hz₀, hzl, by rw [this, htg δ hδ z hz, ← hz₀t]; exact hown z₀⟩
      have hβm : β ∈ ms := by rw [hms]; simp
      have hγm : γ ∈ ms := by rw [hms₂]; simp
      -- a labelled entry after `β` ordered after one of `β` along `r` is in `β`'s block
      have notAfter : ∀ (P' : List (Tid × List (Ev E (Access X V b.AMd))))
          (β' : Tid × List (Ev E (Access X V b.AMd)))
          (Q' : List (Tid × List (Ev E (Access X V b.AMd))))
          (Ad : List (Ev E (Access X V b.AMd))) (d : Ev E (Access X V b.AMd))
          (Bd : List (Ev E (Access X V b.AMd))) (e : Ev E (Access X V b.AMd))
          (Ae Be : List (Ev E (Access X V b.AMd))),
          ms = P' ++ β' :: Q' → P.length < P'.length → β.2 = Ad ++ e :: Bd → β'.2 = Ae ++ d :: Be →
          (b.lab e).isSome → (b.lab d).isSome →
          Relation.TransGen (fun x y => r x y ∧ (b.graphN (logOf ms) n).mem x ∧
            (b.graphN (logOf ms) n).mem y) (b.evAfter (logOf P ++ Ad) e)
            (b.evAfter (logOf P' ++ Ae) d) → False := by
        intro P' β' Q' Ad d Bd e Ae Be hms' hlt hβe hβ'd hel hdl hpo
        have het' : b.thr e.1 = b.thr β.1 := by rw [htg β hβm e (by rw [hβe]; simp)]
        obtain ⟨hdt', hdc'⟩ := T.path hpo
          (by simp [evAfter, het']) (by simp only [evAfter, het', labCount_mlog_append]; omega)
        simp only [evAfter] at hdt' hdc'
        have := T1 P' β' Q' Ae d Be hms' hβ'd hdl hdt'
          (by rw [← hdt']; rw [← hdt'] at hdc'; exact hdc')
        omega
      have hγu : ∀ z ∈ γ.2, b.lab z = none := by
        intro z hz
        cases hzl : b.lab z with
        | none => rfl
        | some l =>
          exfalso
          obtain ⟨e, he, hel, het⟩ := labAbout β hβm ⟨x, hxβ, hx⟩ t htβ
          obtain ⟨d, hd, hdl, hdt⟩ := labAbout γ hγm ⟨z, hz, by simp [hzl]⟩ t htγ
          obtain ⟨Ae, Be, hβe⟩ := List.append_of_mem he
          obtain ⟨Ad, Bd, hγd⟩ := List.append_of_mem hd
          have hL : logOf ms = (logOf P ++ Ae) ++ e :: (Be ++ logOf Q₁ ++ Ad) ++ d ::
              (Bd ++ logOf Q₂) := by
            rw [hms₂]; simp [logOf_append, logOf_cons, hβe, hγd]
          have hpo := hC _ e _ d _ hL (.inl (not_apart_of het hdt)) hel hdl
          exact notAfter (P ++ β :: Q₁) γ Q₂ Ae d Be e Ad Bd hms₂ (by simp) hβe hγd hel hdl
            (by rw [show logOf (P ++ β :: Q₁) ++ Ad =
                logOf P ++ Ae ++ e :: (Be ++ logOf Q₁ ++ Ad) by
              simp [hβe]]; exact hpo)
      by_cases hfor : ∃ z ∈ γ.2, ∃ u, ab u z = true ∧ u ≠ own z.1
      · -- a fresh entry about another index, alone in its block
        obtain ⟨z, hz, u₀, hu₀, hne₀⟩ := hfor
        have hzt : z.1 = γ.1 := htg γ hγm z hz
        have hγ1 : γ.2 = [z] := (hF (P ++ β :: Q₁) γ Q₂ hms₂ z hz (hγu z hz) u₀ hu₀ hne₀).1
        have hFz := fun u hu hne => hF (P ++ β :: Q₁) γ Q₂ hms₂ z hz (hγu z hz) u hu hne
        -- `β` touches `γ`'s own index
        have htγ' : t = own γ.1 := by
          refine Classical.byContradiction fun hne => ?_
          have htz : ab t z = true := by
            rcases htγ with h | ⟨z', hz', h⟩
            · exact absurd h hne
            · rw [hγ1] at hz'; rw [List.mem_singleton.mp hz'] at h; exact h
          obtain ⟨-, hno, hbef, -⟩ := hFz t htz (by rw [hzt]; exact hne)
          rcases htβ with h | ⟨y, hy, hyt⟩
          · exact hno β hβm h.symm
          · have : ab t y = false := hbef y (by simp [hy])
            rw [hyt] at this; cases this
        refine ⟨P ++ β :: Q₁, γ, Q₂, hms₂, fun δ hδ => apart_blockAboutBy.mpr fun u hu hδu => ?_,
          fun ⟨z, hz, hzl⟩ => by rw [hγu z hz] at hzl; cases hzl⟩
        have hβδ : Apart (blockAboutBy ab own) β δ := Classical.byContradiction (hQ₂ δ hδ)
        have hδm : δ ∈ ms := by rw [hms₂]; simp [hδ]
        by_cases huγ : u = own γ.1
        · exact apart_blockAboutBy.mp hβδ u (by rw [huγ, ← htγ']; exact htβ) hδu
        have huz : ab u z = true := by
          rcases hu with h | ⟨z', hz', h⟩
          · exact absurd h huγ
          · rw [hγ1] at hz'; rw [List.mem_singleton.mp hz'] at h; exact h
        obtain ⟨-, hno, -, haft⟩ := hFz u huz (by rw [hzt]; exact huγ)
        obtain ⟨Qa, Qb, hQ₂s⟩ := List.append_of_mem hδ
        by_cases hlδ : ∃ y ∈ δ.2, (b.lab y).isSome
        · -- a labelled block after `γ` about `u`: ordered after `β` through `z`
          obtain ⟨e, he, hel, het⟩ := labAbout β hβm ⟨x, hxβ, hx⟩ t htβ
          obtain ⟨d, hd, hdl, hdu⟩ := labAbout δ hδm hlδ u hδu
          obtain ⟨Ae, Be, hβe⟩ := List.append_of_mem he
          obtain ⟨Ad, Bd, hδd⟩ := List.append_of_mem hd
          have hms₃ : ms = (P ++ β :: Q₁ ++ γ :: Qa) ++ δ :: Qb := by rw [hms₂, hQ₂s]; simp
          have hL : logOf ms = (logOf P ++ Ae) ++ e :: (Be ++ logOf Q₁ ++ γ.2 ++ logOf Qa ++ Ad) ++
              d :: (Bd ++ logOf Qb) := by
            rw [hms₃]; simp [logOf_append, logOf_cons, hβe, hδd]
          have hdz : ¬ Apart ab e z := not_apart_of het (by rw [htγ', ← hzt]; exact hown z)
          have hzd : ¬ Apart ab z d := not_apart_of huz hdu
          have hpo := hC _ e _ d _ hL (.inr ⟨z, by simp [hγ1], hγu z hz, hdz, hzd⟩) hel hdl
          exact notAfter (P ++ β :: Q₁ ++ γ :: Qa) δ Qb Ae d Be e Ad Bd hms₃ (by simp) hβe hδd hel
            hdl (by rw [show logOf (P ++ β :: Q₁ ++ γ :: Qa) ++ Ad = logOf P ++ Ae ++ e ::
              (Be ++ logOf Q₁ ++ γ.2 ++ logOf Qa ++ Ad) by simp [hβe]]; exact hpo)
        · -- an unlabelled block after `γ` touching `u`
          rcases hδu with h | ⟨y, hy, hyu⟩
          · exact hno δ hδm h.symm
          · have hyl : b.lab y = none := by
              cases h : b.lab y with
              | none => rfl
              | some l => exact absurd ⟨y, hy, by simp [h]⟩ hlδ
            have := haft y (List.mem_flatMap.mpr ⟨δ, hδ, hy⟩) hyl
            rw [hyu] at this; cases this
      · -- unlabelled entries about `γ`'s own index only
        have hγown : ∀ u, TouchesBy ab own γ.1 γ.2 u → u = own γ.1 := by
          rintro u (rfl | ⟨z, hz, hzu⟩)
          · rfl
          · refine Classical.byContradiction fun hne => ?_
            exact hfor ⟨z, hz, u, hzu, fun h => hne (h.trans (congrArg own (htg γ hγm z hz)))⟩
        have htγ' := hγown t htγ
        subst htγ'
        refine ⟨P ++ β :: Q₁, γ, Q₂, hms₂, fun δ hδ => apart_blockAboutBy.mpr fun u hu hδu => ?_,
          fun ⟨z, hz, hzl⟩ => by rw [hγu z hz] at hzl; cases hzl⟩
        have hu' := hγown u hu
        subst hu'
        have hβδ : Apart (blockAboutBy ab own) β δ := Classical.byContradiction (hQ₂ δ hδ)
        exact apart_blockAboutBy.mp hβδ _ htβ hδu
    · refine ⟨P, β, Q, hms, fun γ hγ => Classical.byContradiction fun h => hK ⟨γ, hγ, h⟩,
        fun _ => T⟩
  · -- no labelled block: the last block
    obtain ⟨P, β, hms⟩ := List.eq_nil_or_concat ms |>.resolve_left hne
    refine ⟨P, β, [], by simp [hms], fun _ h => absurd h List.not_mem_nil,
      fun ⟨x, hx, hxl⟩ => absurd ⟨P.length, P, β, [], by simp [hms], rfl, x, hx, hxl⟩ hlab⟩

/-- **A non-empty sequence of blocks has a block to move last, along a relation `r` on events that
contains `po ∪ rf`**: no later block touches a thread it touches, and when it has a labelled entry,
the tail of its model thread from its first event keeps its successors along `r` (its events are
that tail). It is a labelled block maximal for the steps of `r` between blocks (`BlockStepVia`), or
the last later block depending on one, unlabelled by `CommonPo`, or the last block when none is
labelled: `exists_moveB_dep` for the threads, whose unlabelled entries about another thread are
none (`UnlabOwn`). The consistency hypotheses are not used. -/
theorem exists_moveB_via (hte : b.model.TruncExact) (r : Rel)
    {ms : List (Tid × List (Ev E (Access X V b.AMd)))} {n : Nat}
    (hr : Rel.Sub (b.graphN (logOf ms) n).porfStep r) (htg : Tagged ms)
    (htag : ∀ q ∈ b.mlog (logOf ms), q.1 < n) (hU : b.UnlabOwn (logOf ms))
    (hC : b.CommonPoVia r (logOf ms) n) (hA : ∀ k, ¬ Relation.TransGen (b.BlockStepVia r ms) k k)
    (hW : (b.graphN (logOf ms) n).Wf) (hc : b.model.cons (b.graphN (logOf ms) n)) (hne : ms ≠ []) :
    ∃ P β Q, ms = P ++ β :: Q ∧ (∀ γ ∈ Q, Apart blockAbout β γ) ∧
      ((∃ x ∈ β.2, (b.lab x).isSome) → TailClosedVia (b.graphN (logOf ms) n) r (b.thr β.1)
        (labCount b.plab (b.mlog (logOf P)) (b.thr β.1))) := by
  have _ := porf_acyclic_of_cons hte hW hc
  obtain ⟨P, β, Q, h1, h2, h3⟩ := exists_moveB_dep (own := id) (ab := about)
    (fun _ => about_of_tag rfl) r hr htg htag (FreshUnlab.of_unlabOwn hU).dep (hC.toU hU).dep hA hne
  exact ⟨P, β, Q, h1, fun γ hγ => by rw [← blockAboutBy_about]; exact h2 γ hγ, h3⟩

/-- **A non-empty sequence of blocks has a block to move last**: no later block touches a thread it
touches, and when it has a labelled entry, the tail of its model thread from its first event keeps
its `po ∪ rf` successors (its events are that tail). It is a `BlockStep`-maximal labelled block, or
the last later block depending on one, unlabelled by `CommonPo`, or the last block when none is
labelled (`exists_moveB_via` along `po ∪ rf`). -/
theorem exists_moveB (hte : b.model.TruncExact)
    {ms : List (Tid × List (Ev E (Access X V b.AMd)))} {n : Nat} (htg : Tagged ms)
    (htag : ∀ q ∈ b.mlog (logOf ms), q.1 < n) (hU : b.UnlabOwn (logOf ms))
    (hC : b.CommonPoN (logOf ms) n) (hA : b.BlockAcyclic ms n) (hW : (b.graphN (logOf ms) n).Wf)
    (hc : b.model.cons (b.graphN (logOf ms) n)) (hne : ms ≠ []) :
    ∃ P β Q, ms = P ++ β :: Q ∧ (∀ γ ∈ Q, Apart blockAbout β γ) ∧
      ((∃ x ∈ β.2, (b.lab x).isSome) → TailClosed (b.graphN (logOf ms) n) (b.thr β.1)
        (labCount b.plab (b.mlog (logOf P)) (b.thr β.1))) := by
  obtain ⟨P, β, Q, h1, h2, h3⟩ := exists_moveB_via hte (b.graphN (logOf ms) n).porfStep
    (fun _ _ h => h) htg htag hU (hC.via fun _ _ h => h) hA hW hc hne
  exact ⟨P, β, Q, h1, h2, fun hx => (h3 hx).tailClosed (fun _ _ h => h) hW⟩

/-! ### Carrying the hypotheses over the removal of a block -/

omit [DecidableEq X] in
/-- **A block of `P ++ Q` read in `P ++ β :: Q`**, for a block `β` of another thread than every
later block: at the same position before `β`, one further after it, with the same events. -/
theorem relocate (hthr : Function.Injective b.thr) {P Q P₁ Q₁ : List (Tid × List (Ev E (Access X V b.AMd)))}
    {β β₁ : Tid × List (Ev E (Access X V b.AMd))} (htg : Tagged (P ++ β :: Q))
    (hap : ∀ γ ∈ Q, β.1 ≠ γ.1) (h : P ++ Q = P₁ ++ β₁ :: Q₁)
    {A₁ B₁ : List (Ev E (Access X V b.AMd))} {d : Ev E (Access X V b.AMd)}
    (hd : β₁.2 = A₁ ++ d :: B₁) :
    ∃ P₁' Q₁', P ++ β :: Q = P₁' ++ β₁ :: Q₁' ∧
      P₁'.length = (if P₁.length < P.length then P₁.length else P₁.length + 1) ∧
      b.evAfter (logOf P₁' ++ A₁) d = b.evAfter (logOf P₁ ++ A₁) d := by
  rcases split_insert β h with ⟨P₂, hP₁, hQ, hms⟩ | ⟨A₂, hP, hQ₁, hms⟩
  · subst hP₁
    refine ⟨P ++ β :: P₂, Q₁, hms, ?_, ?_⟩
    · have : ¬ (P ++ P₂).length < P.length := by simp only [List.length_append]; omega
      rw [ite_eq_right this]
      simp only [List.length_append, List.length_cons]
      omega
    · -- `β`'s entries are of another thread than `d`
      have hβ₁ : β₁ ∈ Q := by rw [hQ]; simp
      have hne : β.1 ≠ β₁.1 := hap β₁ hβ₁
      have hdt : d.1 = β₁.1 := htg β₁ (by simp [hQ]) d (by rw [hd]; simp)
      have e1 : logOf (P ++ β :: P₂) ++ A₁ = logOf P ++ β.2 ++ (logOf P₂ ++ A₁) := by simp
      have e2 : logOf (P ++ P₂) ++ A₁ = logOf P ++ (logOf P₂ ++ A₁) := by simp
      rw [e1, e2]
      exact evAfter_insert_all fun e he hte =>
        hne ((htg β (by simp) e he).symm.trans ((hthr hte).trans hdt))
  · refine ⟨P₁, A₂ ++ β :: Q, hms, ?_, rfl⟩
    have : P₁.length < P.length := by rw [hP]; simp
    simp [this]

/-- **Acyclic blocks stay acyclic without a block no later one depends on**, when the graph
without it has fewer `po ∪ rf` edges. -/
theorem blockAcyclic_erase (hthr : Function.Injective b.thr)
    {P Q : List (Tid × List (Ev E (Access X V b.AMd)))} {β : Tid × List (Ev E (Access X V b.AMd))}
    {n : Nat} (htg : Tagged (P ++ β :: Q)) (hap : ∀ γ ∈ Q, Apart blockAbout β γ)
    (hsub : Rel.Sub (b.graphN (logOf (P ++ Q)) n).porfStep
      (b.graphN (logOf (P ++ β :: Q)) n).porfStep)
    (hA : b.BlockAcyclic (P ++ β :: Q) n) : b.BlockAcyclic (P ++ Q) n := by
  let g : Nat → Nat := fun k => if k < P.length then k else k + 1
  have hg : ∀ k₁ k₂, k₁ ≠ k₂ → g k₁ ≠ g k₂ := fun k₁ k₂ h => by
    simp only [g]; split <;> split <;> omega
  have hmap : ∀ k₁ k₂, b.BlockStep (P ++ Q) n k₁ k₂ → b.BlockStep (P ++ β :: Q) n (g k₁) (g k₂) := by
    intro k₁ k₂ ⟨P₁, β₁, Q₁, P₂, β₂, Q₂, A₁, d, B₁, A₂, e, B₂, h₁, h₂, hk₁, hk₂, hne, hd₁, he₂, hd,
      he, hp⟩
    have hap' : ∀ γ ∈ Q, β.1 ≠ γ.1 := fun γ hγ =>
      fst_ne_of_apart_blockAboutBy (ab := about) (home := id)
        (by rw [blockAboutBy_about]; exact hap γ hγ)
    obtain ⟨P₁', Q₁', h₁', hl₁, hev₁⟩ := relocate hthr htg hap' h₁ hd₁
    obtain ⟨P₂', Q₂', h₂', hl₂, hev₂⟩ := relocate hthr htg hap' h₂ he₂
    refine ⟨P₁', β₁, Q₁', P₂', β₂, Q₂', A₁, d, B₁, A₂, e, B₂, h₁', h₂', by rw [hl₁, hk₁],
      by rw [hl₂, hk₂], hg _ _ hne, hd₁, he₂, hd, he, ?_⟩
    rw [hev₁, hev₂]
    exact hsub _ _ hp
  intro k hk
  have lift : ∀ a c, Relation.TransGen (b.BlockStep (P ++ Q) n) a c →
      Relation.TransGen (b.BlockStep (P ++ β :: Q) n) (g a) (g c) := by
    intro a c h
    induction h with
    | single h => exact .single (hmap _ _ h)
    | tail _ h ih => exact .tail ih (hmap _ _ h)
  exact hA _ (lift _ _ hk)

omit [DecidableEq X] in
/-- **Blocks acyclic along a relation stay acyclic without a block of another thread than every
later block** (`blockAcyclic_erase` for the steps of a fixed relation `r`, `BlockStepVia`). -/
theorem blockAcyclic_erase_via (hthr : Function.Injective b.thr) {r : Rel}
    {P Q : List (Tid × List (Ev E (Access X V b.AMd)))} {β : Tid × List (Ev E (Access X V b.AMd))}
    (htg : Tagged (P ++ β :: Q)) (hap : ∀ γ ∈ Q, β.1 ≠ γ.1)
    (hA : ∀ k, ¬ Relation.TransGen (b.BlockStepVia r (P ++ β :: Q)) k k) :
    ∀ k, ¬ Relation.TransGen (b.BlockStepVia r (P ++ Q)) k k := by
  let g : Nat → Nat := fun k => if k < P.length then k else k + 1
  have hg : ∀ k₁ k₂, k₁ ≠ k₂ → g k₁ ≠ g k₂ := fun k₁ k₂ h => by
    simp only [g]; split <;> split <;> omega
  have hmap : ∀ k₁ k₂, b.BlockStepVia r (P ++ Q) k₁ k₂ →
      b.BlockStepVia r (P ++ β :: Q) (g k₁) (g k₂) := by
    intro k₁ k₂ ⟨P₁, β₁, Q₁, P₂, β₂, Q₂, A₁, d, B₁, A₂, e, B₂, h₁, h₂, hk₁, hk₂, hne, hd₁, he₂, hd,
      he, hp⟩
    obtain ⟨P₁', Q₁', h₁', hl₁, hev₁⟩ := relocate hthr htg hap h₁ hd₁
    obtain ⟨P₂', Q₂', h₂', hl₂, hev₂⟩ := relocate hthr htg hap h₂ he₂
    refine ⟨P₁', β₁, Q₁', P₂', β₂, Q₂', A₁, d, B₁, A₂, e, B₂, h₁', h₂', by rw [hl₁, hk₁],
      by rw [hl₂, hk₂], hg _ _ hne, hd₁, he₂, hd, he, ?_⟩
    rw [hev₁, hev₂]
    exact hp
  intro k hk
  have lift : ∀ a c, Relation.TransGen (b.BlockStepVia r (P ++ Q)) a c →
      Relation.TransGen (b.BlockStepVia r (P ++ β :: Q)) (g a) (g c) := by
    intro a c h
    induction h with
    | single h => exact .single (hmap _ _ h)
    | tail _ h ih => exact .tail ih (hmap _ _ h)
  exact hA _ (lift _ _ hk)

omit [DecidableEq X] in
/-- An entry of the moves without a block is one of the moves with it. -/
theorem mem_logOf_insert {P Q : List (Tid × List (Ev E (Access X V b.AMd)))}
    {β : Tid × List (Ev E (Access X V b.AMd))} {y : Ev E (Access X V b.AMd)}
    (h : y ∈ logOf (P ++ Q)) : y ∈ logOf (P ++ β :: Q) := by
  obtain ⟨γ, hγ, hy⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨γ, mem_insert_of_mem β hγ, hy⟩

omit [DecidableEq X] in
/-- **Fresh unlabelled entries stay fresh without a block.** -/
theorem FreshUnlabBy.erase {ι : Type} {own : Tid → ι} {ab : ι → Ev E (Access X V b.AMd) → Bool}
    {P Q : List (Tid × List (Ev E (Access X V b.AMd)))}
    {β : Tid × List (Ev E (Access X V b.AMd))} (h : b.FreshUnlabBy own ab (P ++ β :: Q)) :
    b.FreshUnlabBy own ab (P ++ Q) := by
  intro P₁ β₁ Q₁ hms x hx hxl t ht hne
  rcases split_insert β hms with ⟨P₂, hP₁, -, hms'⟩ | ⟨A₂, -, hQ₁, hms'⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h _ β₁ Q₁ hms' x hx hxl t ht hne
    refine ⟨h1, fun γ hγ => h2 γ (mem_insert_of_mem β hγ),
      fun y hy => h3 y (mem_logOf_insert (by rw [← hP₁]; exact hy)), h4⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h P₁ β₁ _ hms' x hx hxl t ht hne
    refine ⟨h1, fun γ hγ => h2 γ (mem_insert_of_mem β hγ), h3,
      fun y hy hyl => h4 y (mem_logOf_insert (by rw [← hQ₁]; exact hy)) hyl⟩

omit [DecidableEq X] in
/-- Fresh unlabelled entries about another thread stay fresh without a block. -/
theorem FreshUnlab.erase {P Q : List (Tid × List (Ev E (Access X V b.AMd)))}
    {β : Tid × List (Ev E (Access X V b.AMd))} (h : b.FreshUnlab (P ++ β :: Q)) :
    b.FreshUnlab (P ++ Q) :=
  FreshUnlabBy.erase (own := id) (ab := about) h

/-! ### The bridge over whole steps -/

/-- **Lemma 3 of the bridge along a dependency, its unlabelled entries about another index fresh:
a log of blocks consistent as a whole over `n` model threads has a whole-block re-ordering keeping
each index's order, each prefix of which is consistent over `n` threads and closed along a
relation `r` on events**, under a truncation-exact model, for a dependency `ab` each entry being
about its thread's own index `own`, when the log's labelled entries about a common index, or
joined through an unlabelled entry between them, are joined along `r` (`CommonPoDepU`), its
unlabelled entries about another index than their thread's own are fresh (`FreshUnlabBy`: a
barrier's creation), `r` contains `po ∪ rf`, `r` is acyclic among the graph's events, and the
blocks are acyclic along the steps of `r` between them (`BlockStepVia`). The re-ordering keeps each
index's blocks in order (`SameProj (blockAboutBy ab own)`), so a creation stays after its
creator's earlier blocks and before its barrier's blocks; the path along `r` across it
(`CommonPoDepU`) keeps the two in that order. -/
theorem reorder_wholeB_dep (hte : b.model.TruncExact) (hthr : Function.Injective b.thr)
    {ι : Type} [DecidableEq ι] {own : Tid → ι} {ab : ι → Ev E (Access X V b.AMd) → Bool}
    (hown : ∀ e, ab (own e.1) e = true) (n : Nat) (r : Rel) :
    ∀ (k : Nat) (ms : List (Tid × List (Ev E (Access X V b.AMd)))), ms.length = k → Tagged ms →
      (∀ q ∈ b.mlog (logOf ms), q.1 < n) → b.FreshUnlabBy own ab ms →
      b.CommonPoDepU ab r (logOf ms) n → Rel.Sub (b.graphN (logOf ms) n).porfStep r →
      Acyclic (fun a c => r a c ∧ (b.graphN (logOf ms) n).mem a ∧ (b.graphN (logOf ms) n).mem c) →
      (∀ k, ¬ Relation.TransGen (b.BlockStepVia r ms) k k) →
      (b.graphN (logOf ms) n).Wf → b.model.cons (b.graphN (logOf ms) n) →
      ∃ ms', SameProj (blockAboutBy ab own) ms ms' ∧
        (∀ m, (b.graphN ((logOf ms').take m) n).Wf ∧
          b.model.cons (b.graphN ((logOf ms').take m) n)) ∧
        ∀ m a c, r a c → (b.graphN (logOf ms) n).mem a →
          c.idx < labCount b.plab (b.mlog ((logOf ms').take m)) c.tid →
          a.idx < labCount b.plab (b.mlog ((logOf ms').take m)) a.tid := by
  intro k
  induction k with
  | zero =>
    intro ms hk _ _ _ _ _ _ _ hW hc
    obtain rfl := List.eq_nil_of_length_eq_zero hk
    refine ⟨[], SameProj.refl _, fun m => by simpa using ⟨hW, hc⟩, fun m a c _ _ hcm => ?_⟩
    have h0 : labCount b.plab (b.mlog ((logOf ([] : List (Tid × List (Ev E (Access X V b.AMd))))).take
        m)) c.tid = 0 := labCount_mlog_zero fun d hd => by simp at hd
    omega
  | succ k ih =>
    intro ms hk htg htag hU hC hr hac hA hW hc
    obtain ⟨P, β, Q, rfl, hap, hT⟩ :=
      exists_moveB_dep hown r hr htg htag hU hC hA (by rintro rfl; simp at hk)
    have hβm : β ∈ P ++ β :: Q := by simp
    have htgβ : ∀ e ∈ β.2.reverse, e.1 = β.1 := fun e he => htg β hβm e (List.mem_reverse.mp he)
    have hβne : ∀ γ ∈ Q, β.1 ≠ γ.1 := fun γ hγ => fst_ne_of_apart_blockAboutBy (hap γ hγ)
    -- every entry of a later block is of another model thread than `β`'s
    have hQt : ∀ y ∈ logOf Q, b.thr β.1 ≠ b.thr y.1 := fun y hy hyt => by
      obtain ⟨γ, hγ, hyγ⟩ := List.mem_flatMap.mp hy
      exact hβne γ hγ ((hthr hyt).trans (htg γ (by simp [hγ]) y hyγ))
    have hdep : ∀ e ∈ β.2.reverse, ∀ d ∈ logOf Q, b.thr e.1 ≠ b.thr d.1 := fun e he d hd => by
      rw [htgβ e he]; exact hQt d hd
    have hlog : logOf (P ++ β :: Q) = logOf P ++ β.2.reverse.reverse ++ logOf Q := by simp
    have hlog₀ : logOf (P ++ Q) = logOf P ++ logOf Q := logOf_append _ _
    obtain ⟨hW₀, hc₀, hs₀⟩ := erase_block hte hthr (Pl := logOf P) (Ql := logOf Q) (i := β.1)
      β.2.reverse htgβ hdep (by rw [← hlog]; exact htag) (by rw [← hlog]; exact hW)
      (by rw [← hlog]; exact hc)
      (fun ⟨x, hx, hxl⟩ => by
        rw [← hlog]; exact (hT ⟨x, List.mem_reverse.mp hx, hxl⟩).tailClosed hr hW)
    rw [← hlog₀] at hW₀ hc₀ hs₀
    rw [← hlog] at hs₀
    have hsub : ∀ y ∈ logOf (P ++ Q), y ∈ logOf (P ++ β :: Q) := fun y hy => by
      rw [hlog₀] at hy; rw [hlog, List.reverse_reverse]
      rcases List.mem_append.mp hy with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · exact List.mem_append_right _ h
    have htag₀ : ∀ q ∈ b.mlog (logOf (P ++ Q)), q.1 < n := fun q hq => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
      exact htag _ (List.mem_map.mpr ⟨y, hsub y hy, rfl⟩)
    -- the labelled entries of each model thread, by part
    have hlog' : logOf (P ++ β :: Q) = logOf P ++ β.2 ++ logOf Q := by simp
    have hcount : ∀ u, labCount b.plab (b.mlog (logOf (P ++ β :: Q))) u =
        labCount b.plab (b.mlog (logOf P)) u + labCount b.plab (b.mlog β.2) u +
          labCount b.plab (b.mlog (logOf Q)) u := fun u => by
      rw [hlog', labCount_mlog_append, labCount_mlog_append]
    have hcount₀ : ∀ u, labCount b.plab (b.mlog (logOf (P ++ Q))) u =
        labCount b.plab (b.mlog (logOf P)) u + labCount b.plab (b.mlog (logOf Q)) u := fun u => by
      rw [hlog₀, labCount_mlog_append]
    have hQ0 : labCount b.plab (b.mlog (logOf Q)) (b.thr β.1) = 0 := labCount_mlog_zero
      fun d hd hdt => hQt d hd hdt.1.symm
    have hβ0 : ∀ u, u ≠ b.thr β.1 → labCount b.plab (b.mlog β.2) u = 0 := fun u hu =>
      labCount_mlog_zero fun d hd hdt => hu (by rw [← hdt.1, htg β hβm d hd])
    have hmem₀ : ∀ e, (b.graphN (logOf (P ++ Q)) n).mem e →
        (b.graphN (logOf (P ++ β :: Q)) n).mem e := by
      intro e he
      rw [mem_iff, len_graphN htag₀, hcount₀] at he
      rw [mem_iff, len_graphN htag, hcount]
      omega
    -- `CommonPo` along `r` without `β`: a path between events of the other blocks avoids `β`'s,
    -- which keep their successors along `r`
    have hβev : ∀ e, (b.graphN (logOf (P ++ β :: Q)) n).mem e →
        ¬ (b.graphN (logOf (P ++ Q)) n).mem e →
        (∃ x ∈ β.2, (b.lab x).isSome) ∧ e.tid = b.thr β.1 ∧
          labCount b.plab (b.mlog (logOf P)) (b.thr β.1) ≤ e.idx := by
      intro e he he₀
      rw [mem_iff, len_graphN htag, hcount] at he
      rw [mem_iff, len_graphN htag₀, hcount₀] at he₀
      by_cases het : e.tid = b.thr β.1
      · rw [het, hQ0] at he
        rw [het, hQ0] at he₀
        have h3 : 0 < labCount b.plab (b.mlog β.2) (b.thr β.1) := by omega
        obtain ⟨x, hx, -, hxl⟩ := exists_lab_of_labCount h3
        exact ⟨⟨x, hx, hxl⟩, het, by omega⟩
      · rw [hβ0 _ het] at he
        omega
    have havoid : ∀ a, (b.graphN (logOf (P ++ Q)) n).mem a → ∀ c, Relation.TransGen
        (fun x y => r x y ∧ (b.graphN (logOf (P ++ β :: Q)) n).mem x ∧
          (b.graphN (logOf (P ++ β :: Q)) n).mem y) a c →
        (b.graphN (logOf (P ++ Q)) n).mem c → Relation.TransGen
          (fun x y => r x y ∧ (b.graphN (logOf (P ++ Q)) n).mem x ∧
            (b.graphN (logOf (P ++ Q)) n).mem y) a c := by
      intro a ha₀ c hp
      induction hp with
      | single h' => exact fun hc₀ => .single ⟨h'.1, ha₀, hc₀⟩
      | tail _ h' ih =>
        rename_i y c' _
        intro hc₀
        by_cases hy₀ : (b.graphN (logOf (P ++ Q)) n).mem y
        · exact .tail (ih hy₀) ⟨h'.1, hy₀, hc₀⟩
        · exfalso
          obtain ⟨hl, hyt, hyc⟩ := hβev y h'.2.1 hy₀
          obtain ⟨hct, hcc⟩ := hT hl y c' h'.1 h'.2.1 h'.2.2 hyt hyc
          rw [mem_iff, len_graphN htag₀, hcount₀, hct, hQ0] at hc₀
          omega
    have hQt' : ∀ y ∈ logOf Q, ∀ m ∈ β.2, b.thr m.1 ≠ b.thr y.1 := fun y hy m hm => by
      rw [htg β hβm m hm]; exact hQt y hy
    have hCv₀ : b.CommonPoDepU ab r (logOf (P ++ Q)) n := by
      intro A d B e C hL hdep hd he
      have hL₀ : logOf P ++ logOf Q = A ++ d :: B ++ e :: C := by rw [← hlog₀]; exact hL
      obtain ⟨A', B', C', hL', he1, he2, hBB⟩ := pair_insert_mem (Ml := β.2) hQt' hL₀
      have hp := hC A' d B' e C' (by rw [hlog']; exact hL')
        (hdep.imp id fun ⟨x, hx, h⟩ => ⟨x, hBB x hx, h⟩) hd he
      rw [he1, he2] at hp
      have hLd : logOf (P ++ Q) = A ++ d :: (B ++ e :: C) := by rw [hL]; simp
      have hmd : (b.graphN (logOf (P ++ Q)) n).mem (b.evAfter A d) := by
        have h := mem_evAfter (A := A) (B := B ++ e :: C) (n := n) (by rw [← hLd]; exact htag₀) hd
        rwa [← hLd] at h
      have hme : (b.graphN (logOf (P ++ Q)) n).mem (b.evAfter (A ++ d :: B) e) := by
        have h := mem_evAfter (A := A ++ d :: B) (B := C) (n := n) (by rw [← hL]; exact htag₀) he
        rwa [← hL] at h
      exact havoid _ hmd _ hp hme
    obtain ⟨ms₀', hs, hcons, hclos⟩ := ih (P ++ Q) (by simp at hk ⊢; omega)
      (fun γ hγ => htg γ (mem_insert_of_mem β hγ)) htag₀
      hU.erase hCv₀ (fun a c h => hr a c (hs₀ a c h))
      (Acyclic.mono (fun a c h => ⟨h.1, hmem₀ a h.2.1, hmem₀ c h.2.2⟩) hac)
      (blockAcyclic_erase_via hthr htg hβne hA) hW₀ hc₀
    have hsb : SameProj (blockAboutBy ab own) (P ++ β :: Q) (ms₀' ++ [β]) :=
      (SameProj.move_last hap).trans (SameProj.append hs [β])
    have hl' : logOf (ms₀' ++ [β]) = logOf ms₀' ++ β.2 := by simp
    have hsc : SameProj ab (logOf (P ++ β :: Q)) (logOf ms₀' ++ β.2) :=
      hl' ▸ SameProj.logOf_blockAboutBy hsb
    have hms₀ : ∀ u, labCount b.plab (b.mlog (logOf ms₀')) u =
        labCount b.plab (b.mlog (logOf (P ++ Q))) u :=
      fun u => (labCount_sameProj hthr hown (SameProj.logOf_blockAboutBy hs) u).symm
    refine ⟨ms₀' ++ [β], hsb, fun m => ?_, fun m a c hrac hma hcm => ?_⟩
    rotate_left
    · -- closed along `r`
      rw [hl'] at hcm ⊢
      have hmaL : a.idx < labCount b.plab (b.mlog (logOf (P ++ β :: Q))) a.tid := by
        rw [← len_graphN htag]; exact (mem_iff a).mp hma
      by_cases hβa : a.tid = b.thr β.1 ∧ labCount b.plab (b.mlog (logOf P)) (b.thr β.1) ≤ a.idx
      · -- `a` is an event of `β`: so is `c`, after `a` in `β`, or `r` closes a cycle
        have hβl : ∃ x ∈ β.2, (b.lab x).isSome := by
          have h1 := hcount (b.thr β.1)
          rw [hQ0] at h1
          have h2 := hmaL
          rw [hβa.1] at h2
          have h3 : 0 < labCount b.plab (b.mlog β.2) (b.thr β.1) := by have := hβa.2; omega
          obtain ⟨x, hx, -, hxl⟩ := exists_lab_of_labCount h3
          exact ⟨x, hx, hxl⟩
        have hcL : c.idx < labCount b.plab (b.mlog (logOf (P ++ β :: Q))) c.tid := by
          have h1 := labCount_mlog_append ((logOf ms₀' ++ β.2).take m)
            ((logOf ms₀' ++ β.2).drop m) c.tid
          rw [List.take_append_drop] at h1
          rw [labCount_sameProj hthr hown hsc c.tid]
          omega
        have hmc : (b.graphN (logOf (P ++ β :: Q)) n).mem c :=
          (mem_iff c).mpr (by rw [len_graphN htag]; exact hcL)
        obtain ⟨hct, -⟩ := hT hβl a c hrac hma hmc hβa.1 hβa.2
        by_cases hle : a.idx ≤ c.idx
        · rw [hβa.1]; rw [hct] at hcm; omega
        · exfalso
          have hsb' : (b.graphN (logOf (P ++ β :: Q)) n).porfStep c a :=
            .inl (Graph.poStep_iff_union.mpr (.inl ⟨hct.trans hβa.1.symm, by omega, hma⟩))
          exact hac a (.tail (.single ⟨hrac, hma, hmc⟩) ⟨hr c a hsb', hmc, hma⟩)
      · -- `a` is an event of the other blocks
        have hma₀ : (b.graphN (logOf (P ++ Q)) n).mem a := by
          rw [mem_iff, len_graphN htag₀, hcount₀]
          rw [hcount] at hmaL
          by_cases hat : a.tid = b.thr β.1
          · have := not_and.mp hβa hat
            rw [hat] at hmaL ⊢
            omega
          · rw [hβ0 a.tid hat] at hmaL
            omega
        by_cases hm : m ≤ (logOf ms₀').length
        · rw [List.take_append_of_le_length hm] at hcm ⊢
          exact hclos m a c hrac hma₀ hcm
        · rw [List.take_append, List.take_of_length_le (show (logOf ms₀').length ≤ m by omega),
            labCount_mlog_append]
          have := (mem_iff a).mp hma₀
          rw [len_graphN htag₀, ← hms₀] at this
          omega
    rw [hl']
    by_cases hm : m ≤ (logOf ms₀').length
    · rw [List.take_append_of_le_length hm]; exact hcons m
    · -- inside `β`: drop the rest of `β` from the whole re-ordered log
      have h1 : (logOf ms₀').take m = logOf ms₀' := List.take_of_length_le (by omega)
      rw [List.take_append, h1]
      have hG := graphN_sameProj hthr hown hsc n
      have hW' : (b.graphN (logOf ms₀' ++ β.2) n).Wf := hG ▸ hW
      have hc' : b.model.cons (b.graphN (logOf ms₀' ++ β.2) n) := hG ▸ hc
      have hj : logOf ms₀' ++ β.2 = logOf ms₀' ++ β.2.take (m - (logOf ms₀').length) ++
          (β.2.drop (m - (logOf ms₀').length)).reverse.reverse ++ [] := by simp
      obtain ⟨hWj, hcj, -⟩ := erase_block hte hthr
        (Pl := logOf ms₀' ++ β.2.take (m - (logOf ms₀').length))
        (Ql := []) (i := β.1) (β.2.drop (m - (logOf ms₀').length)).reverse
        (fun e he => htg β hβm e (List.mem_of_mem_drop (List.mem_reverse.mp he)))
        (fun _ _ d hd => absurd hd List.not_mem_nil)
        (by
          rw [← hj]
          intro q hq
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
          exact htag _ (List.mem_map.mpr
            ⟨y, mem_of_sameThreads (sameThreads_of_sameProj hown hsc) hy, rfl⟩))
        (by rw [← hj]; exact hW') (by rw [← hj]; exact hc')
        (fun ⟨x, hx, hxl⟩ => by
          rw [← hj]
          have hT' := (hT ⟨x, List.mem_of_mem_drop (List.mem_reverse.mp hx), hxl⟩).tailClosed hr hW
          rw [hG] at hT'
          refine hT'.mono (porf_acyclic_of_cons hte hW' hc') hW' ?_
          rw [labCount_mlog_append,
            ← labCount_sameProj hthr hown (SameProj.logOf_blockAboutBy hs), hlog₀,
            labCount_mlog_append]
          omega)
      rw [List.append_nil] at hWj hcj
      exact ⟨hWj, hcj⟩

/-- **Lemma 3 of the bridge, its unlabelled entries about another thread fresh**:
`reorder_wholeB_dep` for the threads, the re-ordering keeping each thread's blocks in order
(`SameBlocks`), when the log's labelled entries about a common thread, or joined through an
unlabelled entry between them, are joined along `r` (`CommonPoViaU`) and its unlabelled entries
about another thread than their own are fresh (`FreshUnlab`: a barrier's or a rendezvous's
creation). -/
theorem reorder_wholeB_fresh (hte : b.model.TruncExact) (hthr : Function.Injective b.thr) (n : Nat)
    (r : Rel) :
    ∀ (k : Nat) (ms : List (Tid × List (Ev E (Access X V b.AMd)))), ms.length = k → Tagged ms →
      (∀ q ∈ b.mlog (logOf ms), q.1 < n) → b.FreshUnlab ms → b.CommonPoViaU r (logOf ms) n →
      Rel.Sub (b.graphN (logOf ms) n).porfStep r →
      Acyclic (fun a c => r a c ∧ (b.graphN (logOf ms) n).mem a ∧ (b.graphN (logOf ms) n).mem c) →
      (∀ k, ¬ Relation.TransGen (b.BlockStepVia r ms) k k) →
      (b.graphN (logOf ms) n).Wf → b.model.cons (b.graphN (logOf ms) n) →
      ∃ ms', SameBlocks ms ms' ∧
        (∀ m, (b.graphN ((logOf ms').take m) n).Wf ∧
          b.model.cons (b.graphN ((logOf ms').take m) n)) ∧
        ∀ m a c, r a c → (b.graphN (logOf ms) n).mem a →
          c.idx < labCount b.plab (b.mlog ((logOf ms').take m)) c.tid →
          a.idx < labCount b.plab (b.mlog ((logOf ms').take m)) a.tid := by
  intro k ms hk htg htag hU hC hr hac hA hW hc
  obtain ⟨ms', hs, h⟩ := reorder_wholeB_dep hte hthr (own := id) (ab := about)
    (fun _ => about_of_tag rfl) n r k ms hk htg htag hU.dep hC.dep hr hac hA hW hc
  exact ⟨ms', show SameProj blockAbout ms ms' by rw [← blockAboutBy_about]; exact hs, h⟩

/-- **Lemma 3 of the bridge: a log of blocks consistent as a whole over `n` model threads has a
whole-block re-ordering each prefix of which is consistent over `n` threads and closed along a
relation `r` on events**, under a truncation-exact model, when its labelled entries about a common
thread are in program order (`CommonPoN`), its unlabelled entries are about their own thread only
(`UnlabOwn`), `r` contains `po ∪ rf`, `r` is acyclic among the graph's events, and the blocks are
acyclic along the steps of `r` between them (`BlockStepVia`). **Closed along `r`**: of an edge of
`r` from an event of the graph to an event of a prefix, the source is an event of the prefix too.
The events are those of the log's graph, which a whole-block re-ordering keeps
(`graphN_sameCommon`). With `r := po ∪ rf` this is `reorder_wholeB`; with `r` an order that a
judgement checks along a run (the liveness order of `FVM.Libraries.Memory.Binding.Liveness`), every
prefix of the re-ordered log lists an initial part of that order. It is `reorder_wholeB_fresh` with
no unlabelled entry about another thread. -/
theorem reorder_wholeB_via (hte : b.model.TruncExact) (hthr : Function.Injective b.thr) (n : Nat)
    (r : Rel) :
    ∀ (k : Nat) (ms : List (Tid × List (Ev E (Access X V b.AMd)))), ms.length = k → Tagged ms →
      (∀ q ∈ b.mlog (logOf ms), q.1 < n) → b.UnlabOwn (logOf ms) → b.CommonPoVia r (logOf ms) n →
      Rel.Sub (b.graphN (logOf ms) n).porfStep r →
      Acyclic (fun a c => r a c ∧ (b.graphN (logOf ms) n).mem a ∧ (b.graphN (logOf ms) n).mem c) →
      (∀ k, ¬ Relation.TransGen (b.BlockStepVia r ms) k k) →
      (b.graphN (logOf ms) n).Wf → b.model.cons (b.graphN (logOf ms) n) →
      ∃ ms', SameBlocks ms ms' ∧
        (∀ m, (b.graphN ((logOf ms').take m) n).Wf ∧
          b.model.cons (b.graphN ((logOf ms').take m) n)) ∧
        ∀ m a c, r a c → (b.graphN (logOf ms) n).mem a →
          c.idx < labCount b.plab (b.mlog ((logOf ms').take m)) c.tid →
          a.idx < labCount b.plab (b.mlog ((logOf ms').take m)) a.tid :=
  fun k ms hk htg htag hU hC => reorder_wholeB_fresh hte hthr n r k ms hk htg htag
    (.of_unlabOwn hU) (hC.toU hU)

/-- **A log of blocks consistent as a whole over `n` model threads has a whole-block re-ordering
each prefix of which is consistent over `n` threads**, under a truncation-exact model, when its
labelled entries about a common thread are in program order (`CommonPoN`), its unlabelled entries
are about their own thread only (`UnlabOwn`), and its blocks are acyclic along `po ∪ rf`
(`BlockAcyclic`): `reorder_wholeB_via` along `po ∪ rf`. -/
theorem reorder_wholeB (hte : b.model.TruncExact) (hthr : Function.Injective b.thr) (n : Nat) :
    ∀ (k : Nat) (ms : List (Tid × List (Ev E (Access X V b.AMd)))), ms.length = k → Tagged ms →
      (∀ q ∈ b.mlog (logOf ms), q.1 < n) → b.UnlabOwn (logOf ms) → b.CommonPoN (logOf ms) n →
      b.BlockAcyclic ms n → (b.graphN (logOf ms) n).Wf → b.model.cons (b.graphN (logOf ms) n) →
      ∃ ms', SameBlocks ms ms' ∧
        ∀ m, (b.graphN ((logOf ms').take m) n).Wf ∧ b.model.cons (b.graphN ((logOf ms').take m) n) := by
  intro k ms hk htg htag hU hC hA hW hc
  obtain ⟨ms', hs, hcons, -⟩ := reorder_wholeB_via hte hthr n (b.graphN (logOf ms) n).porfStep k ms
    hk htg htag hU (hC.via fun _ _ h => h) (fun _ _ h => h)
    (Acyclic.mono (fun _ _ h => h.1) (porf_acyclic_of_cons hte hW hc)) hA hW hc
  exact ⟨ms', hs, hcons⟩

/-- **The bridge over whole steps**: under a truncation-exact model that reads only events, for a
binding whose model threads are the pool's, a log of blocks consistent as a whole whose labelled
entries about a common thread are in program order (`CommonPo`), whose unlabelled entries are about
their own thread only (`UnlabOwn`), and whose blocks are acyclic along `po ∪ rf` (`BlockAcyclic`)
has a re-ordering of whole blocks consistent in order. The re-ordering never separates the events
of one step, so a step may log several accesses. -/
theorem prefixReachable_wholeB (hte : b.model.TruncExact) (hext : ReadsEvents b.model.cons)
    (hthr : Function.Injective b.thr) {ms : List (Tid × List (Ev E (Access X V b.AMd)))}
    (htg : Tagged ms) (hU : b.UnlabOwn (logOf ms)) (hC : b.CommonPo (logOf ms))
    (hA : b.BlockAcyclic ms (numThr (b.mlog (logOf ms)))) (hw : b.WCons (logOf ms)) :
    ∃ ms', SameBlocks ms ms' ∧ b.Cons (logOf ms') := by
  obtain ⟨hW, hc⟩ := hw
  have htag : ∀ q ∈ b.mlog (logOf ms), q.1 < numThr (b.mlog (logOf ms)) := fun q hq => lt_nthr hq
  obtain ⟨ms', hs, hcons⟩ :=
    reorder_wholeB hte hthr _ ms.length ms rfl htg htag hU hC hA hW hc
  refine ⟨ms', hs, fun m => ?_⟩
  have hmem : ∀ y ∈ (logOf ms').take m, y ∈ logOf ms := fun y hy =>
    mem_of_sameCommon hs.sameCommon (List.mem_of_mem_take hy)
  have htag' : ∀ q ∈ b.mlog ((logOf ms').take m), q.1 < numThr (b.mlog ((logOf ms').take m)) :=
    fun q hq => lt_nthr hq
  have hle : numThr (b.mlog ((logOf ms').take m)) ≤ numThr (b.mlog (logOf ms)) := nthr_le_of fun q hq => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
    exact htag _ (List.mem_map.mpr ⟨y, hmem y hy, rfl⟩)
  exact graphN_shrink hext hle htag' (hcons m).1 (hcons m).2

/-- **The bridge over whole steps along a dependency and a relation**: under a truncation-exact
model that reads only events, for a binding whose model threads are the pool's and a dependency
`ab` each entry being about its thread's own index `own`, a log of blocks consistent as a whole has
a re-ordering of whole blocks keeping each index's order of the blocks that touch it, consistent in
order, when its unlabelled entries about another index than their thread's own are fresh
(`FreshUnlabBy`), its labelled entries about a common index, or joined through an unlabelled entry,
are joined along a relation `r` (`CommonPoDepU`) that contains `po ∪ rf` and is acyclic among the
graph's events, and its blocks are acyclic along the steps of `r` between them (`BlockStepVia`).
`prefixReachable_wholeB` is the case of threads along `po ∪ rf`. -/
theorem prefixReachable_wholeB_dep (hte : b.model.TruncExact) (hext : ReadsEvents b.model.cons)
    (hthr : Function.Injective b.thr) {ι : Type} [DecidableEq ι] {own : Tid → ι}
    {ab : ι → Ev E (Access X V b.AMd) → Bool} (hown : ∀ e, ab (own e.1) e = true) (r : Rel)
    {ms : List (Tid × List (Ev E (Access X V b.AMd)))} (htg : Tagged ms)
    (hF : b.FreshUnlabBy own ab ms)
    (hC : b.CommonPoDepU ab r (logOf ms) (numThr (b.mlog (logOf ms))))
    (hr : Rel.Sub (b.graph (logOf ms)).porfStep r)
    (hac : Acyclic (fun a c => r a c ∧ (b.graph (logOf ms)).mem a ∧ (b.graph (logOf ms)).mem c))
    (hA : ∀ k, ¬ Relation.TransGen (b.BlockStepVia r ms) k k) (hw : b.WCons (logOf ms)) :
    ∃ ms', SameProj (blockAboutBy ab own) ms ms' ∧ b.Cons (logOf ms') := by
  obtain ⟨hW, hc⟩ := hw
  have htag : ∀ q ∈ b.mlog (logOf ms), q.1 < numThr (b.mlog (logOf ms)) := fun q hq => lt_nthr hq
  obtain ⟨ms', hs, hcons, -⟩ :=
    reorder_wholeB_dep hte hthr hown _ r ms.length ms rfl htg htag hF hC hr hac hA hW hc
  refine ⟨ms', hs, fun m => ?_⟩
  have hmem : ∀ y ∈ (logOf ms').take m, y ∈ logOf ms := fun y hy =>
    mem_of_sameThreads (sameThreads_of_sameProj hown (SameProj.logOf_blockAboutBy hs))
      (List.mem_of_mem_take hy)
  have htag' : ∀ q ∈ b.mlog ((logOf ms').take m), q.1 < numThr (b.mlog ((logOf ms').take m)) :=
    fun q hq => lt_nthr hq
  have hle : numThr (b.mlog ((logOf ms').take m)) ≤ numThr (b.mlog (logOf ms)) := nthr_le_of fun q hq => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
    exact htag _ (List.mem_map.mpr ⟨y, hmem y hy, rfl⟩)
  exact graphN_shrink hext hle htag' (hcons m).1 (hcons m).2

/-- **Blocks of at most one event each are acyclic along `po ∪ rf`** in a consistent graph of a
truncation-exact model: a cycle of blocks is then a cycle of their events. -/
theorem blockAcyclic_of_one (hte : b.model.TruncExact)
    {ms : List (Tid × List (Ev E (Access X V b.AMd)))} {n : Nat} (h1 : ∀ mv ∈ ms, mv.2.length ≤ 1)
    (hW : (b.graphN (logOf ms) n).Wf) (hc : b.model.cons (b.graphN (logOf ms) n)) :
    b.BlockAcyclic ms n := by
  let f : Nat → Eid := fun k => match ms[k]? with
    | some (_, [d]) => b.evAfter (logOf (ms.take k)) d
    | _ => ⟨0, 0⟩
  have hf : ∀ (P : List (Tid × List (Ev E (Access X V b.AMd)))) (β : Tid × List (Ev E (Access X V b.AMd)))
      (Q : List (Tid × List (Ev E (Access X V b.AMd)))) (A : List (Ev E (Access X V b.AMd)))
      (d : Ev E (Access X V b.AMd)) (B : List (Ev E (Access X V b.AMd))),
      ms = P ++ β :: Q → β.2 = A ++ d :: B → b.evAfter (logOf P ++ A) d = f P.length := by
    intro P β Q A d B hms hβ
    have hl := h1 β (by rw [hms]; simp)
    rw [hβ] at hl
    have hA : A = [] := by
      cases A with
      | nil => rfl
      | cons _ _ => simp at hl
    subst hA
    have hB : B = [] := by
      cases B with
      | nil => rfl
      | cons _ _ => simp at hl
    subst hB
    obtain ⟨t, l⟩ := β
    simp only at hβ
    subst hβ
    simp [f, hms]
  have hstep : ∀ k₁ k₂, b.BlockStep ms n k₁ k₂ →
      (b.graphN (logOf ms) n).porfStep (f k₁) (f k₂) := by
    rintro k₁ k₂ ⟨P₁, β₁, Q₁, P₂, β₂, Q₂, A₁, d, B₁, A₂, e, B₂, h₁, h₂, rfl, rfl, -, hβ₁, hβ₂, -, -, hs⟩
    rwa [hf P₁ β₁ Q₁ A₁ d B₁ h₁ hβ₁, hf P₂ β₂ Q₂ A₂ e B₂ h₂ hβ₂] at hs
  intro k hk
  have hpath : ∀ a c, Relation.TransGen (b.BlockStep ms n) a c →
      Relation.TransGen (b.graphN (logOf ms) n).porfStep (f a) (f c) := by
    intro a c hac
    induction hac with
    | single h' => exact .single (hstep _ _ h')
    | tail _ h' ih => exact .tail ih (hstep _ _ h')
  exact porf_acyclic_of_cons hte hW hc _ (hpath k k hk)

/-- **Blocks of at most one event each are acyclic along a relation `r` acyclic among the graph's
events**: a cycle of blocks is a cycle of their events (`blockAcyclic_of_one` along `r`). -/
theorem blockStepVia_acyclic_of_one {r : Rel} {ms : List (Tid × List (Ev E (Access X V b.AMd)))}
    {n : Nat} (h1 : ∀ mv ∈ ms, mv.2.length ≤ 1) (htag : ∀ q ∈ b.mlog (logOf ms), q.1 < n)
    (hac : Acyclic (fun a c => r a c ∧ (b.graphN (logOf ms) n).mem a ∧
      (b.graphN (logOf ms) n).mem c)) :
    ∀ k, ¬ Relation.TransGen (b.BlockStepVia r ms) k k := by
  let f : Nat → Eid := fun k => match ms[k]? with
    | some (_, [d]) => b.evAfter (logOf (ms.take k)) d
    | _ => ⟨0, 0⟩
  have hf : ∀ (P : List (Tid × List (Ev E (Access X V b.AMd))))
      (β : Tid × List (Ev E (Access X V b.AMd)))
      (Q : List (Tid × List (Ev E (Access X V b.AMd)))) (A : List (Ev E (Access X V b.AMd)))
      (d : Ev E (Access X V b.AMd)) (B : List (Ev E (Access X V b.AMd))),
      ms = P ++ β :: Q → β.2 = A ++ d :: B → b.evAfter (logOf P ++ A) d = f P.length := by
    intro P β Q A d B hms hβ
    have hl := h1 β (by rw [hms]; simp)
    rw [hβ] at hl
    have hA : A = [] := by
      cases A with
      | nil => rfl
      | cons _ _ => simp at hl
    subst hA
    have hB : B = [] := by
      cases B with
      | nil => rfl
      | cons _ _ => simp at hl
    subst hB
    obtain ⟨t, l⟩ := β
    simp only at hβ
    subst hβ
    simp [f, hms]
  have hmem : ∀ (P : List (Tid × List (Ev E (Access X V b.AMd))))
      (β : Tid × List (Ev E (Access X V b.AMd)))
      (Q : List (Tid × List (Ev E (Access X V b.AMd)))) (A : List (Ev E (Access X V b.AMd)))
      (d : Ev E (Access X V b.AMd)) (B : List (Ev E (Access X V b.AMd))),
      ms = P ++ β :: Q → β.2 = A ++ d :: B → (b.lab d).isSome →
      (b.graphN (logOf ms) n).mem (b.evAfter (logOf P ++ A) d) := by
    intro P β Q A d B hms hβ hd
    have hL : logOf ms = (logOf P ++ A) ++ d :: (B ++ logOf Q) := by rw [hms]; simp [hβ]
    have h := mem_evAfter (A := logOf P ++ A) (B := B ++ logOf Q) (n := n)
      (by rw [← hL]; exact htag) hd
    rwa [← hL] at h
  have hstep : ∀ k₁ k₂, b.BlockStepVia r ms k₁ k₂ →
      r (f k₁) (f k₂) ∧ (b.graphN (logOf ms) n).mem (f k₁) ∧
        (b.graphN (logOf ms) n).mem (f k₂) := by
    rintro k₁ k₂ ⟨P₁, β₁, Q₁, P₂, β₂, Q₂, A₁, d, B₁, A₂, e, B₂, h₁, h₂, rfl, rfl, -, hβ₁, hβ₂, hd,
      he, hs⟩
    rw [hf P₁ β₁ Q₁ A₁ d B₁ h₁ hβ₁, hf P₂ β₂ Q₂ A₂ e B₂ h₂ hβ₂] at hs
    exact ⟨hs, hf P₁ β₁ Q₁ A₁ d B₁ h₁ hβ₁ ▸ hmem P₁ β₁ Q₁ A₁ d B₁ h₁ hβ₁ hd,
      hf P₂ β₂ Q₂ A₂ e B₂ h₂ hβ₂ ▸ hmem P₂ β₂ Q₂ A₂ e B₂ h₂ hβ₂ he⟩
  intro k hk
  have hpath : ∀ a c, Relation.TransGen (b.BlockStepVia r ms) a c →
      Relation.TransGen (fun x y => r x y ∧ (b.graphN (logOf ms) n).mem x ∧
        (b.graphN (logOf ms) n).mem y) (f a) (f c) := by
    intro a c hac
    induction hac with
    | single h' => exact .single (hstep _ _ h')
    | tail _ h' ih => exact .tail ih (hstep _ _ h')
  exact hac _ (hpath k k hk)

/-! ### Steps that read before they write

A cycle of blocks is a cycle of events when each block on it is entered no later than it is left.
A block whose labels read before they write (`Lab.ReadsFirst`) has a **pivot** (`BlockPivot`): the
event of a labelled entry with every entering label (`Lab.entering`) at or before it and every
leaving one (`Lab.leaving`) at or after it. A `BlockStep` leads from a pivot of its first block to
one of its second along `po ∪ rf` (`pivot_step`): through its edge when the edge fixes the labels
of both ends; the edges that fix one end or none are re-routed, since a `spawn u` precedes every
event of `u`, so the pivot of `u`'s block, every event of `u`, so the pivot of `u`'s block,
precedes a `join u`, and program order between two blocks of one thread orders all their events,
so their pivots. A cycle of blocks is then a cycle of pivots (`blockAcyclic_of_readsFirst`). -/

variable (b) in
/-- **Every block's labels read before they write** (`Lab.ReadsFirst`), its unlabelled entries
skipped. -/
def ReadsFirst (ms : List (Tid × List (Ev E (Access X V b.AMd)))) : Prop :=
  ∀ mv ∈ ms, Lab.ReadsFirst (mv.2.filterMap b.lab)

variable (b) in
/-- **A pivot of the block at position `k`**: the event of a labelled entry of it such that no entry
before it has a label that may leave (`Lab.leaving`) and none after it one that may enter
(`Lab.entering`). -/
def BlockPivot (ms : List (Tid × List (Ev E (Access X V b.AMd)))) (k : Nat) (p : Eid) : Prop :=
  ∃ (P : List (Tid × List (Ev E (Access X V b.AMd)))) (β : Tid × List (Ev E (Access X V b.AMd)))
    (Q : List (Tid × List (Ev E (Access X V b.AMd)))) (A : List (Ev E (Access X V b.AMd)))
    (x : Ev E (Access X V b.AMd)) (B : List (Ev E (Access X V b.AMd))),
    ms = P ++ β :: Q ∧ P.length = k ∧ β.2 = A ++ x :: B ∧ (b.lab x).isSome ∧
      (∀ y ∈ A, (b.lab y).any Lab.leaving = false) ∧
      (∀ y ∈ B, (b.lab y).any Lab.entering = false) ∧ p = b.evAfter (logOf P ++ A) x

omit [DecidableEq X] in
/-- **A labelled entry's event is before that of a later entry of its model thread.** -/
theorem evAfter_lt {A M : List (Ev E (Access X V b.AMd))} {x y : Ev E (Access X V b.AMd)}
    (hx : (b.lab x).isSome) (ht : b.thr x.1 = b.thr y.1) :
    (b.evAfter A x).idx < (b.evAfter (A ++ x :: M) y).idx := by
  show labCount b.plab (b.mlog A) (b.thr x.1) < labCount b.plab (b.mlog (A ++ x :: M)) (b.thr y.1)
  rw [← ht]
  exact labCount_lt_append (List.mem_cons_self ..) rfl hx

omit [DecidableEq X] in
/-- **Two entries of one block**: the event of the earlier one, when labelled, is that of the later
one or before it in program order. -/
theorem block_le {P : List (Tid × List (Ev E (Access X V b.AMd)))}
    {β : Tid × List (Ev E (Access X V b.AMd))} (htg : ∀ e ∈ β.2, e.1 = β.1)
    {A B A₁ B₁ : List (Ev E (Access X V b.AMd))} {x d : Ev E (Access X V b.AMd)}
    (hβ : β.2 = A ++ x :: B) (hβ₁ : β.2 = A₁ ++ d :: B₁) (hx : (b.lab x).isSome)
    (hle : A.length ≤ A₁.length) {G : Graph Md X V O} (hm : G.mem (b.evAfter (logOf P ++ A₁) d)) :
    b.evAfter (logOf P ++ A) x = b.evAfter (logOf P ++ A₁) d ∨
      G.porfStep (b.evAfter (logOf P ++ A) x) (b.evAfter (logOf P ++ A₁) d) := by
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · obtain ⟨M, rfl, -⟩ := split_two (hβ.symm.trans hβ₁) hlt
    have ht : b.thr x.1 = b.thr d.1 := by
      rw [htg x (by rw [hβ]; simp), htg d (by rw [hβ₁]; simp)]
    refine .inr (.inl (Graph.poStep_iff_union.mpr (.inl ⟨ht, ?_, hm⟩)))
    rw [← List.append_assoc]
    exact evAfter_lt hx ht
  · obtain ⟨rfl, rfl, -⟩ := split_same (hβ.symm.trans hβ₁) heq
    exact .inl rfl

omit [DecidableEq X] in
/-- **Two blocks of one model thread**: the events of the earlier block's labelled entries are
before those of the later block's entries. -/
theorem blocks_lt {ms P₁ Q₁ P₂ Q₂ : List (Tid × List (Ev E (Access X V b.AMd)))}
    {β₁ β₂ : Tid × List (Ev E (Access X V b.AMd))} (h₁ : ms = P₁ ++ β₁ :: Q₁)
    (h₂ : ms = P₂ ++ β₂ :: Q₂) (hlt : P₁.length < P₂.length)
    {A₁ B₁ A₂ : List (Ev E (Access X V b.AMd))} {x y : Ev E (Access X V b.AMd)}
    (hβ₁ : β₁.2 = A₁ ++ x :: B₁) (hx : (b.lab x).isSome) (ht : b.thr x.1 = b.thr y.1) :
    (b.evAfter (logOf P₁ ++ A₁) x).idx < (b.evAfter (logOf P₂ ++ A₂) y).idx := by
  obtain ⟨M, rfl, -⟩ := split_two (h₁.symm.trans h₂) hlt
  have hl : logOf (P₁ ++ β₁ :: M) ++ A₂ = logOf P₁ ++ A₁ ++ x :: (B₁ ++ logOf M ++ A₂) := by
    simp [hβ₁]
  rw [hl]
  exact evAfter_lt hx ht

/-- **The event of a labelled entry of a block** is an event of the graph, with the entry's
label. -/
theorem block_ev {ms P Q : List (Tid × List (Ev E (Access X V b.AMd)))}
    {β : Tid × List (Ev E (Access X V b.AMd))} {A B : List (Ev E (Access X V b.AMd))}
    {x : Ev E (Access X V b.AMd)} {n : Nat} (h : ms = P ++ β :: Q) (hβ : β.2 = A ++ x :: B)
    (htag : ∀ q ∈ b.mlog (logOf ms), q.1 < n) (hx : (b.lab x).isSome) :
    (b.graphN (logOf ms) n).lab (b.evAfter (logOf P ++ A) x) = b.lab x ∧
      (b.graphN (logOf ms) n).mem (b.evAfter (logOf P ++ A) x) := by
  have hL : logOf ms = logOf P ++ A ++ x :: (B ++ logOf Q) := by simp [h, hβ]
  rw [hL] at htag ⊢
  exact ⟨lab_evAfter (htag _ (List.mem_map.mpr ⟨x, by simp, rfl⟩)) hx, mem_evAfter htag hx⟩

omit [DecidableEq X] in
/-- **A block with a labelled entry whose labels read before they write has a pivot**: the last
entry whose label may enter, or the first labelled entry when none may (`exists_pivot`). -/
theorem exists_blockPivot {ms P Q : List (Tid × List (Ev E (Access X V b.AMd)))}
    {β : Tid × List (Ev E (Access X V b.AMd))} {A B : List (Ev E (Access X V b.AMd))}
    {d : Ev E (Access X V b.AMd)} (hR : b.ReadsFirst ms) (h : ms = P ++ β :: Q)
    (hβ : β.2 = A ++ d :: B) (hd : (b.lab d).isSome) : ∃ p, b.BlockPivot ms P.length p := by
  have hp : β.2.Pairwise fun y z =>
      (b.lab y).any Lab.leaving = true → (b.lab z).any Lab.entering = false := by
    refine (List.pairwise_filterMap.mp (hR β (by rw [h]; simp))).imp fun {y z} hyz hy => ?_
    cases hly : b.lab y with
    | none => rw [hly] at hy; cases hy
    | some l =>
      cases hlz : b.lab z with
      | none => rfl
      | some l' =>
        rw [hly] at hy
        exact hyz l hly l' hlz hy
  obtain ⟨A', x, B', hx', hxl, hA', hB'⟩ := exists_pivot (fun y => (b.lab y).any Lab.entering)
    (fun y => (b.lab y).any Lab.leaving) (fun y => (b.lab y).isSome)
    (fun y _ => by cases hy : b.lab y <;> simp_all) (fun y _ => by cases hy : b.lab y <;> simp_all)
    β.2 hp ⟨d, by rw [hβ]; simp, hd⟩
  exact ⟨_, P, β, Q, A', x, B', h, rfl, hx', hxl, hA', hB', rfl⟩

/-- **A `BlockStep` leads from a pivot of its first block to one of its second along `po ∪ rf`**,
for blocks of their threads' entries: from the pivot to the step's first event, which may leave,
then along the step's edge to its second event, which may enter, then to the second pivot; a step
whose edge fixes one end or none is re-routed through the pivot at the other end. -/
theorem pivot_step {ms : List (Tid × List (Ev E (Access X V b.AMd)))} {n k₁ k₂ : Nat}
    {p₁ p₂ : Eid} (htg : Tagged ms) (htag : ∀ q ∈ b.mlog (logOf ms), q.1 < n)
    (hW : (b.graphN (logOf ms) n).Wf) (hs : b.BlockStep ms n k₁ k₂)
    (hp₁ : b.BlockPivot ms k₁ p₁) (hp₂ : b.BlockPivot ms k₂ p₂) :
    Relation.TransGen (b.graphN (logOf ms) n).porfStep p₁ p₂ := by
  obtain ⟨P₁, β₁, Q₁, P₂, β₂, Q₂, A₁, d, B₁, A₂, e, B₂, h₁, h₂, rfl, rfl, hne, hd₁, he₂, hd, he,
    hs⟩ := hs
  obtain ⟨P, β, Q, A, x, B, h, hl, hβ, hx, hA, -, rfl⟩ := hp₁
  obtain ⟨rfl, rfl, rfl⟩ := split_same (h.symm.trans h₁) hl
  obtain ⟨P', β', Q', A', x', B', h', hl', hβ', hx', -, hB', rfl⟩ := hp₂
  obtain ⟨rfl, rfl, rfl⟩ := split_same (h'.symm.trans h₂) hl'
  obtain ⟨hla, hma⟩ := block_ev h hd₁ htag hd
  obtain ⟨hlc, -⟩ := block_ev h' he₂ htag he
  obtain ⟨-, hm₁⟩ := block_ev h hβ htag hx
  obtain ⟨-, hm₂⟩ := block_ev h' hβ' htag hx'
  have htg₁ : ∀ y ∈ β.2, y.1 = β.1 := htg β (by rw [h]; simp)
  have htg₂ : ∀ y ∈ β'.2, y.1 = β'.1 := htg β' (by rw [h']; simp)
  have hxd : x.1 = d.1 := (htg₁ x (by rw [hβ]; simp)).trans (htg₁ d (by rw [hd₁]; simp)).symm
  have hxe : x'.1 = e.1 := (htg₂ x' (by rw [hβ']; simp)).trans (htg₂ e (by rw [he₂]; simp)).symm
  -- from the first pivot to a leaving first event, from an entering second event to the second
  have hsrc : (b.lab d).any Lab.leaving = true →
      b.evAfter (logOf P ++ A) x = b.evAfter (logOf P ++ A₁) d ∨
        (b.graphN (logOf ms) n).porfStep (b.evAfter (logOf P ++ A) x)
          (b.evAfter (logOf P ++ A₁) d) := fun hl => by
    refine block_le htg₁ hβ hd₁ hx (Nat.le_of_not_lt fun hlt => ?_) hma
    obtain ⟨M, hAe, -⟩ := split_two (hd₁.symm.trans hβ) hlt
    have := hA d (by rw [hAe]; simp)
    rw [hl] at this; cases this
  have htgt : (b.lab e).any Lab.entering = true →
      b.evAfter (logOf P' ++ A₂) e = b.evAfter (logOf P' ++ A') x' ∨
        (b.graphN (logOf ms) n).porfStep (b.evAfter (logOf P' ++ A₂) e)
          (b.evAfter (logOf P' ++ A') x') := fun hl => by
    refine block_le htg₂ he₂ hβ' he (Nat.le_of_not_lt fun hlt => ?_) hm₂
    obtain ⟨M, -, hBe⟩ := split_two (hβ'.symm.trans he₂) hlt
    have := hB' e (by rw [hBe]; simp)
    rw [hl] at this; cases this
  have around : ∀ {a c : Eid}, (b.evAfter (logOf P ++ A) x = a ∨
      (b.graphN (logOf ms) n).porfStep (b.evAfter (logOf P ++ A) x) a) →
      (b.graphN (logOf ms) n).porfStep a c →
      (c = b.evAfter (logOf P' ++ A') x' ∨
        (b.graphN (logOf ms) n).porfStep c (b.evAfter (logOf P' ++ A') x')) →
      Relation.TransGen (b.graphN (logOf ms) n).porfStep (b.evAfter (logOf P ++ A) x)
        (b.evAfter (logOf P' ++ A') x') := by
    rintro a c (rfl | h1) h2 (rfl | h3)
    · exact .single h2
    · exact .tail (.single h2) h3
    · exact .tail (.single h1) h2
    · exact .tail (.tail (.single h1) h2) h3
  have hs' := hs
  simp only [Graph.porfStep, Graph.poStep_iff_union, Rel.union] at hs
  rcases hs with (hsb | hsp | hjn | hsj | hbad | hbar) | hrf
  · -- program order between two blocks of one thread: the pivots are in that order too
    obtain ⟨htid, hidx, -⟩ := hsb
    have ht : b.thr x.1 = b.thr x'.1 := by rw [hxd, hxe]; exact htid
    refine .single (.inl (Graph.poStep_iff_union.mpr (.inl ⟨ht, ?_, hm₂⟩)))
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact blocks_lt h h' hlt hβ hx ht
    · have := blocks_lt (A₂ := A₁) (y := d) h' h hlt he₂ he htid.symm
      exact absurd hidx (Nat.lt_asymm this)
  · -- a `spawn u` before every event of `u`: on to the second pivot
    obtain ⟨hl, -⟩ := hsp
    refine around (hsrc (by rw [← hla, hl]; rfl)) (.inl (Graph.poStep_iff_union.mpr (.inr (.inl ⟨?_, hm₂⟩)))) (.inl rfl)
    rw [hl]
    show some (Lab.spawn (b.thr e.1)) = some (Lab.spawn (b.thr x'.1))
    rw [hxe]
  · -- every event of `u` before a `join u`: from the first pivot
    obtain ⟨hl, -⟩ := hjn
    refine around (.inl rfl) (.inl (Graph.poStep_iff_union.mpr (.inr (.inr (.inl ⟨?_, hm₁⟩))))) (htgt (by rw [← hlc, hl]; rfl))
    rw [hl]
    show some (Lab.join (b.thr d.1)) = some (Lab.join (b.thr x.1))
    rw [hxd]
  · obtain ⟨u, ha, hc⟩ := hsj
    exact around (hsrc (by rw [← hla, ha]; rfl)) hs' (htgt (by rw [← hlc, hc]; rfl))
  · rcases hbad with ⟨u, ha, hc⟩ | ⟨u, ha, hc⟩
    · exact around (hsrc (by rw [← hla, ha]; rfl)) hs' (htgt (by rw [← hlc, hc]; rfl))
    · exact around (hsrc (by rw [← hla, ha]; rfl)) hs' (htgt (by rw [← hlc, hc]; rfl))
  · obtain ⟨_, _, ⟨ha, _, hc⟩ | ⟨ha, _, _, hc, -⟩⟩ := hbar <;>
      exact around (hsrc (by rw [← hla, ha]; rfl)) hs' (htgt (by rw [← hlc, hc]; rfl))
  · -- reads-from, from a write to a read
    obtain ⟨⟨l, hl, hlr⟩, ⟨l', hl', hlw⟩, -⟩ := hW.rf_dom _ _ hrf
    exact around (hsrc (by rw [← hla, hl']; exact Lab.leaving_of_isW hlw)) hs'
      (htgt (by rw [← hlc, hl]; exact Lab.entering_of_isR hlr))

/-- **Steps that read before they write are acyclic along `po ∪ rf`**: in a consistent graph of a
truncation-exact model, blocks of their threads' entries whose labels each read before they write
(`ReadsFirst`) have no cycle of `BlockStep`s, since a cycle of blocks leads from pivot to pivot
(`pivot_step`) along a cycle of events. The steps that write before they read, the store-buffering
shape, have a cycle (`FVM.Tests.Memory.Binding.Bridge`, `msSB`). -/
theorem blockAcyclic_of_readsFirst (hte : b.model.TruncExact)
    {ms : List (Tid × List (Ev E (Access X V b.AMd)))} {n : Nat} (htg : Tagged ms)
    (hR : b.ReadsFirst ms) (htag : ∀ q ∈ b.mlog (logOf ms), q.1 < n)
    (hW : (b.graphN (logOf ms) n).Wf) (hc : b.model.cons (b.graphN (logOf ms) n)) :
    b.BlockAcyclic ms n := by
  have hfst : ∀ k₁ k₂, b.BlockStep ms n k₁ k₂ → ∃ p, b.BlockPivot ms k₁ p := by
    rintro _ _ ⟨P₁, β₁, Q₁, _, _, _, A₁, d, B₁, _, _, _, h₁, _, rfl, _, _, hd₁, _, hd, _, _⟩
    exact exists_blockPivot hR h₁ hd₁ hd
  have hhead : ∀ k₁ k₂, Relation.TransGen (b.BlockStep ms n) k₁ k₂ → ∃ p, b.BlockPivot ms k₁ p := by
    intro k₁ k₂ h
    induction h with
    | single h => exact hfst _ _ h
    | tail _ _ ih => exact ih
  have hpath : ∀ k₁ k₂, Relation.TransGen (b.BlockStep ms n) k₁ k₂ → ∀ p₁ p₂,
      b.BlockPivot ms k₁ p₁ → b.BlockPivot ms k₂ p₂ →
      Relation.TransGen (b.graphN (logOf ms) n).porfStep p₁ p₂ := by
    intro k₁ k₂ h
    induction h with
    | single h => exact fun p₁ p₂ h₁ h₂ => pivot_step htg htag hW h h₁ h₂
    | tail _ h ih =>
      intro p₁ p₂ h₁ h₂
      obtain ⟨p, hp⟩ := hfst _ _ h
      exact (ih p₁ p h₁ hp).trans (pivot_step htg htag hW h hp h₂)
  intro k hk
  obtain ⟨p, hp⟩ := hhead k k hk
  exact porf_acyclic_of_cons hte hW hc p (hpath k k hk p p hp hp)

/-- **A step of `po ∪ rf ∪ cau` between blocks leads from a pivot of its first block to one of its
second along `po ∪ rf ∪ cau`** (`pivot_step` with the causal edges): a causal edge fixes the labels
of both ends (`Lab.leaving`, `Lab.entering` count them), but an unsynchronised spawn's edge to every
event of its thread, which is re-routed to the second pivot, as a synchronising spawn's is. -/
theorem pivot_stepC {ms : List (Tid × List (Ev E (Access X V b.AMd)))} {n k₁ k₂ : Nat}
    {p₁ p₂ : Eid} (htg : Tagged ms) (htag : ∀ q ∈ b.mlog (logOf ms), q.1 < n)
    (hW : (b.graphN (logOf ms) n).Wf)
    (hs : b.BlockStepVia (b.graphN (logOf ms) n).porfcStep ms k₁ k₂)
    (hp₁ : b.BlockPivot ms k₁ p₁) (hp₂ : b.BlockPivot ms k₂ p₂) :
    Relation.TransGen (b.graphN (logOf ms) n).porfcStep p₁ p₂ := by
  obtain ⟨P₁, β₁, Q₁, P₂, β₂, Q₂, A₁, d, B₁, A₂, e, B₂, h₁, h₂, hk₁, hk₂, hne, hd₁, he₂, hd, he,
    hs⟩ := hs
  rcases hs with hs | hs
  · exact transGen_mono (fun _ _ h => .inl h) (pivot_step htg htag hW
      ⟨P₁, β₁, Q₁, P₂, β₂, Q₂, A₁, d, B₁, A₂, e, B₂, h₁, h₂, hk₁, hk₂, hne, hd₁, he₂, hd, he, hs⟩
      hp₁ hp₂)
  subst hk₁ hk₂
  obtain ⟨P, β, Q, A, x, B, h, hl, hβ, hx, hA, -, rfl⟩ := hp₁
  obtain ⟨rfl, rfl, rfl⟩ := split_same (h.symm.trans h₁) hl
  obtain ⟨P', β', Q', A', x', B', h', hl', hβ', hx', -, hB', rfl⟩ := hp₂
  obtain ⟨rfl, rfl, rfl⟩ := split_same (h'.symm.trans h₂) hl'
  obtain ⟨hla, hma⟩ := block_ev h hd₁ htag hd
  obtain ⟨hlc, -⟩ := block_ev h' he₂ htag he
  obtain ⟨hl₂, hm₂⟩ := block_ev h' hβ' htag hx'
  have htg₁ : ∀ y ∈ β.2, y.1 = β.1 := htg β (by rw [h]; simp)
  have htg₂ : ∀ y ∈ β'.2, y.1 = β'.1 := htg β' (by rw [h']; simp)
  have hxe : x'.1 = e.1 := (htg₂ x' (by rw [hβ']; simp)).trans (htg₂ e (by rw [he₂]; simp)).symm
  have hsrc : (b.lab d).any Lab.leaving = true →
      b.evAfter (logOf P ++ A) x = b.evAfter (logOf P ++ A₁) d ∨
        (b.graphN (logOf ms) n).porfcStep (b.evAfter (logOf P ++ A) x)
          (b.evAfter (logOf P ++ A₁) d) := fun hl => by
    refine (block_le htg₁ hβ hd₁ hx (Nat.le_of_not_lt fun hlt => ?_) hma).imp id .inl
    obtain ⟨M, hAe, -⟩ := split_two (hd₁.symm.trans hβ) hlt
    have := hA d (by rw [hAe]; simp)
    rw [hl] at this; cases this
  have htgt : (b.lab e).any Lab.entering = true →
      b.evAfter (logOf P' ++ A₂) e = b.evAfter (logOf P' ++ A') x' ∨
        (b.graphN (logOf ms) n).porfcStep (b.evAfter (logOf P' ++ A₂) e)
          (b.evAfter (logOf P' ++ A') x') := fun hl => by
    refine (block_le htg₂ he₂ hβ' he (Nat.le_of_not_lt fun hlt => ?_) hm₂).imp id .inl
    obtain ⟨M, -, hBe⟩ := split_two (hβ'.symm.trans he₂) hlt
    have := hB' e (by rw [hBe]; simp)
    rw [hl] at this; cases this
  have around : ∀ {a c : Eid}, (b.evAfter (logOf P ++ A) x = a ∨
      (b.graphN (logOf ms) n).porfcStep (b.evAfter (logOf P ++ A) x) a) →
      (b.graphN (logOf ms) n).porfcStep a c →
      (c = b.evAfter (logOf P' ++ A') x' ∨
        (b.graphN (logOf ms) n).porfcStep c (b.evAfter (logOf P' ++ A') x')) →
      Relation.TransGen (b.graphN (logOf ms) n).porfcStep (b.evAfter (logOf P ++ A) x)
        (b.evAfter (logOf P' ++ A') x') := by
    rintro a c (rfl | h1) h2 (rfl | h3)
    · exact .single h2
    · exact .tail (.single h2) h3
    · exact .tail (.single h1) h2
    · exact .tail (.tail (.single h1) h2) h3
  have hs' : (b.graphN (logOf ms) n).porfcStep (b.evAfter (logOf P ++ A₁) d)
      (b.evAfter (logOf P' ++ A₂) e) := .inr hs
  obtain ⟨la, lb, ha, hb', hc⟩ := hs
  have hld : b.lab d = some la := by rw [← hla, ha]
  have hle : b.lab e = some lb := by rw [← hlc, hb']
  rcases hc with ⟨u, rfl, hct⟩ | ⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩ | ⟨u, k, rfl, rfl⟩ | ⟨u, rfl, rfl⟩ |
    ⟨β₀, m, ⟨hla', _, rfl⟩ | ⟨hla', _, _, rfl, -⟩⟩
  · -- an unsynchronised spawn before every event of its thread: on to the second pivot
    obtain ⟨l₂, hl₂'⟩ := Option.isSome_iff_exists.mp hx'
    refine around (hsrc (by rw [hld]; rfl)) (.inr ⟨_, l₂, ha, by rw [hl₂, hl₂'], .inl ⟨u, rfl, ?_⟩⟩)
      (.inl rfl)
    rw [← hct]
    show b.thr x'.1 = b.thr e.1
    rw [hxe]
  · exact around (hsrc (by rw [hld]; rfl)) hs' (htgt (by rw [hle]; rfl))
  · exact around (hsrc (by rw [hld]; rfl)) hs' (htgt (by rw [hle]; rfl))
  · exact around (hsrc (by rw [hld]; cases k <;> rfl)) hs' (htgt (by rw [hle]; rfl))
  · exact around (hsrc (by rw [hld]; rfl)) hs' (htgt (by rw [hle]; rfl))
  · subst hla'; exact around (hsrc (by rw [hld]; rfl)) hs' (htgt (by rw [hle]; rfl))
  · subst hla'; exact around (hsrc (by rw [hld]; rfl)) hs' (htgt (by rw [hle]; rfl))

/-- **Steps that read before they write are acyclic along `po ∪ rf ∪ cau`**, in a graph with no
cycle of `po ∪ rf ∪ cau` (a model with the causal axiom): `blockAcyclic_of_readsFirst` with the
causal edges, a cycle of blocks leading from pivot to pivot along them (`pivot_stepC`). -/
theorem blockAcyclicC_of_readsFirst {ms : List (Tid × List (Ev E (Access X V b.AMd)))} {n : Nat}
    (htg : Tagged ms) (hR : b.ReadsFirst ms) (htag : ∀ q ∈ b.mlog (logOf ms), q.1 < n)
    (hW : (b.graphN (logOf ms) n).Wf) (hac : Acyclic (b.graphN (logOf ms) n).porfcStep) :
    ∀ k, ¬ Relation.TransGen (b.BlockStepVia (b.graphN (logOf ms) n).porfcStep ms) k k := by
  have hfst : ∀ k₁ k₂, b.BlockStepVia (b.graphN (logOf ms) n).porfcStep ms k₁ k₂ →
      ∃ p, b.BlockPivot ms k₁ p := by
    rintro _ _ ⟨P₁, β₁, Q₁, _, _, _, A₁, d, B₁, _, _, _, h₁, _, rfl, _, _, hd₁, _, hd, _, _⟩
    exact exists_blockPivot hR h₁ hd₁ hd
  have hhead : ∀ k₁ k₂, Relation.TransGen (b.BlockStepVia (b.graphN (logOf ms) n).porfcStep ms)
      k₁ k₂ → ∃ p, b.BlockPivot ms k₁ p := by
    intro k₁ k₂ h
    induction h with
    | single h => exact hfst _ _ h
    | tail _ _ ih => exact ih
  have hpath : ∀ k₁ k₂, Relation.TransGen (b.BlockStepVia (b.graphN (logOf ms) n).porfcStep ms)
      k₁ k₂ → ∀ p₁ p₂, b.BlockPivot ms k₁ p₁ → b.BlockPivot ms k₂ p₂ →
      Relation.TransGen (b.graphN (logOf ms) n).porfcStep p₁ p₂ := by
    intro k₁ k₂ h
    induction h with
    | single h => exact fun p₁ p₂ h₁ h₂ => pivot_stepC htg htag hW h h₁ h₂
    | tail _ h ih =>
      intro p₁ p₂ h₁ h₂
      obtain ⟨p, hp⟩ := hfst _ _ h
      exact (ih p₁ p h₁ hp).trans (pivot_stepC htg htag hW h hp h₂)
  intro k hk
  obtain ⟨p, hp⟩ := hhead k k hk
  exact hac p (hpath k k hk p p hp hp)

/-- **`CommonPoVia` is `CommonPoDep` for the threads**: two entries are about a common thread
exactly when they are not apart for `about`. -/
theorem commonPoDep_about_iff {r : Rel} {L : List (Ev E (Access X V b.AMd))} {n : Nat} :
    b.CommonPoDep about r L n ↔ b.CommonPoVia r L n :=
  ⟨fun h A d B e C hL hdep hd he => h A d B e C hL (dep_eq_true_iff.mp hdep) hd he,
    fun h A d B e C hL hdep hd he => h A d B e C hL (dep_eq_true_iff.mpr hdep) hd he⟩

omit [DecidableEq X] in
/-- **Edges into a sink close no cycle**: a relation acyclic among a graph's events stays acyclic
with edges from every other event into one with no successor among them (a failed join that ends
a run, whose order after every event the bridge may then take from the log). -/
theorem acyclic_union_sink {G : Graph Md X V O} {r : Rel} {f : Eid}
    (hac : Acyclic (fun a c => r a c ∧ G.mem a ∧ G.mem c)) (hf : ∀ c, G.mem c → ¬ r f c) :
    Acyclic (fun a c => (r a c ∨ (c = f ∧ a ≠ f)) ∧ G.mem a ∧ G.mem c) := by
  have hsink : ∀ c, ¬ ((r f c ∨ (c = f ∧ f ≠ f)) ∧ G.mem f ∧ G.mem c) := by
    rintro c ⟨h | ⟨-, h⟩, -, hc⟩
    · exact hf c hc h
    · exact h rfl
  intro a h
  by_cases ha : a = f
  · subst ha
    obtain ⟨c, hc⟩ := transGen_head h
    exact hsink c hc
  · have h' := transGen_avoid (e := f) hsink h ha
    exact hac a (transGen_mono (fun x y hxy => ⟨hxy.1.1.resolve_right fun h => hxy.2.2 h.1,
      hxy.1.2⟩) h')

end Binding

end FVM.Memory.Binding
