import FVM.Libraries.Memory.Binding.RunPo

/-!
# When the kept log order keeps `po ∪ rf` acyclic

The bridges that keep a log order (`Binding.prefixReachable_wholeB_bar`,
`FVM.Libraries.Memory.Binding.RunPo`) keep the log order of the pairs the graph may leave unordered
(`Binding.KeptLog`: two barrier events, or a pair with a detach, a failed join or a spawn that
orders nothing) and ask `po ∪ rf ∪ KeptLog` to be acyclic, a hypothesis on the run. This module says
when it holds (`Binding.acyclic_keptLog`): for a log whose graph is well formed and porf-acyclic,
as the graph of a log consistent as a whole under a truncation-exact model is, when

* **the barrier events follow the phases** (`Graph.BarChain`): no drop and no arrival that
  synchronises with nothing; a thread's event after its arrival at a phase, if any, is its leave of
  that phase, and a joined thread has one; a leave comes right after the thread's arrival at that
  phase; and a thread arrives at a phase after the first only once it has left the one before, so
  that it took part in every phase before;
* **the barriers and rendezvous are no thread** (`BarApart`, which the pool's runs have,
  `FVM.Libraries.Memory.Binding.BarShape`);
* **the barrier events are logged in phase order** (`PhaseSorted`): the arrivals of a phase, then
  its leaves, then the next phase's arrivals; at a rendezvous, whose meetings are labelled as a
  barrier's phases (`PoolEv.labVia`), the meetings in number order (a sufficient condition: the
  graph orders no meeting before another);
* **only barrier events are kept in log order**: no labelled entry is a detach, a failed join or a
  spawn that orders nothing (`PoolEv.logKept`), so that every kept pair is a pair of barrier events.

**Along facets** (`Binding.acyclic_keptBar`) the bridges keep the barrier pairs only
(`Binding.KeptBar`): a pair with a detach, a failed join or a spawn that orders nothing is a causal
edge, about no common facet, or an edge into the log's last failed join
(`Binding.commonPoFB_of_shape`). Then `po ∪ rf ∪ cau ∪ KeptBar` is acyclic for a graph with no cycle
of `po ∪ rf ∪ cau` under the first three conditions alone, the barrier steps absorbed along
`po ∪ rf ∪ cau` (`Graph.BarChain.absorbsC`). An arrival that synchronises with nothing, logged after
another arrival at its phase, reaches only the phase's leaves by its causal edge, not its own
thread's next event, and a log consistent as a whole closes a cycle through it (`logUA`, in
`FVM.Tests.Memory.Binding.BarAcyclic`), while a spawn that orders nothing is covered (`logLBg`,
there). **Such arrivals are allowed** (`Binding.acyclic_keptBarU`) when the pairs from an arrival to
a later unsynchronised arrival at its phase are not kept (`Binding.KeptBarU`, `Lab.UnsyncPair`), the
pairs that commute in the pool when they name one count (`PoolEv.BarIndep`; the graph's labels drop
the count, so a bridge leaving them out needs the log to say each unsynchronised arrival names its
phase's count, `logUAc`, there), and when such an arrival at a phase after the first follows its
thread's leave of the phase before (`Graph.BarChainUnsync`): without that chain condition, the
arrival that completed the phase before is ordered before it by the pool and by no edge of the
graph (`logUA1`, there).

The bridges for logs that create barriers also keep the order across each creation
(`Binding.UnlabLog`); their relation stays acyclic when each step of that order is a path of
`po ∪ rf ∪ KeptLog` (`Binding.acyclic_keptLog_unlabLog`), as when the creator creates the barrier's
users after creating it.

How the pool moves gives the parts about a thread waiting at its phase (`arrive_next`,
`join_left`: a thread that arrives waits, and its next move leaves the phase); they are not proved
here of its runs. A bare wait for a phase (`BarReq.phase` with no arrival), a drop, an arrival that
synchronises with nothing and an arrival that skips a phase are the program's. Phase order is a
condition on the interleaving: the pool logs a phase's arrivals before its leaves and the phases in
order, but a thread may leave a phase after another has arrived at the next one.

**Each condition is needed**: a drop after an arrival (`logDS`, in
`FVM.Tests.Memory.Binding.RunPo`), an arrival at a phase with no part in the one before (`logF`,
there), a leave logged after another thread's arrival at the next phase (`logLA`, in
`FVM.Tests.Memory.Binding.BarAcyclic`) and a spawn that orders nothing (`logAg`, in
`FVM.Tests.Memory.Binding.RunPo`) each close a cycle of `po ∪ rf ∪ KeptLog` while `po ∪ rf` has
none, the first three on logs consistent as a whole; the last is a cycle of `po ∪ rf ∪ cau`, which
SC's causal axiom rejects and the bridges along facets leave to the model. So
no drop and phase-chained arrivals do not suffice: in `logLA` a thread leaves phase `0`, reads, and
arrives at phase `1` before the other leaves phase `0` and writes what was read. No
re-ordering that keeps the barrier's log order is consistent in order; an in-order run of the same
moves logs the leave first, a re-ordering the pool's closures (`SameBlocks`) do not make.

**The proof** (`acyclic_union_absorb`): a union `S ∪ B` is acyclic when `S` is, `B` has no loop,
two `B`-steps in a row make one or contain a path of `S`, and each `B`-step is absorbed
(`Absorbs`): it is a path of `S`, or every step of `S` into its source reaches its target, or its
source reaches every step of `S` out of its target. Then every path of `S ∪ B` is a path of `S`
with a `B`-step at most at each end (`AbsorbedPath`), and a cycle is one of `S`. A kept step within
a thread is program order; between two threads it is a pair of events of one barrier or one
rendezvous (`BarApart`) in phase order (`PhaseSorted`), which `BarChain` absorbs
(`Graph.BarChain.absorbs`): an arrival before another at its phase reaches every step out of the
later one, which goes to a leave of the phase; a leave before another leave or an arrival at a
later phase is reached from every step into it, which comes from an arrival at the phase; an
arrival before a later phase's event precedes it in program order, through the later thread's
leave of the phase.
-/

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
/-! ## Absorbed edges -/

section Absorb

variable {α : Type} {S B : α → α → Prop}

/-- The last step of a path. -/
theorem transGen_split_last {a c : α} (h : Relation.TransGen S a c) :
    S a c ∨ ∃ p, Relation.TransGen S a p ∧ S p c := by
  cases h with
  | single h => exact .inl h
  | tail h1 h2 => exact .inr ⟨_, h1, h2⟩

/-- The first step of a path. -/
theorem transGen_split_first {a c : α} (h : Relation.TransGen S a c) :
    S a c ∨ ∃ s, S a s ∧ Relation.TransGen S s c := by
  induction h with
  | single h => exact .inl h
  | tail _ h2 ih =>
    rcases ih with h | ⟨s, has, hsc⟩
    · exact .inr ⟨_, h, .single h2⟩
    · exact .inr ⟨s, has, hsc.tail h2⟩

/-- An edge `B u v` absorbed: a path, or absorbed by any step into `u`, or by any step out of
`v`. -/
def Absorbs (S B : α → α → Prop) : Prop :=
  ∀ u v, B u v → Relation.TransGen S u v ∨ (∀ p, S p u → Relation.TransGen S p v) ∨
    (∀ s, S v s → Relation.TransGen S u s)

/-- A path with its `B`-edges absorbed but possibly the first and the last. -/
def AbsorbedPath (S B : α → α → Prop) (a c : α) : Prop :=
  Relation.TransGen S a c ∨ B a c ∨ (∃ x, B a x ∧ Relation.TransGen S x c) ∨
    (∃ y, Relation.TransGen S a y ∧ B y c) ∨
    ∃ x y, B a x ∧ Relation.TransGen S x y ∧ B y c

theorem Absorbs.through (hB : Absorbs S B) {a y c d : α} (hay : Relation.TransGen S a y)
    (hyc : B y c) (hcd : Relation.TransGen S c d) : Relation.TransGen S a d := by
  rcases hB y c hyc with h | h | h
  · exact hay.trans (h.trans hcd)
  · rcases transGen_split_last hay with h1 | ⟨p, hap, hpy⟩
    · exact (h a h1).trans hcd
    · exact hap.trans ((h p hpy).trans hcd)
  · rcases transGen_split_first hcd with h1 | ⟨s, hcs, hsd⟩
    · exact hay.trans (h d h1)
    · exact hay.trans ((h s hcs).trans hsd)

theorem AbsorbedPath.tail (hB : Absorbs S B)
    (hBB : ∀ u v w, B u v → B v w → B u w ∨ Relation.TransGen S u v ∨ Relation.TransGen S v w)
    {a c d : α} (h : AbsorbedPath S B a c) (hcd : S c d ∨ B c d) : AbsorbedPath S B a d := by
  rcases hcd with hcd | hcd
  · rcases h with h | h | ⟨x, hax, hxc⟩ | ⟨y, hay, hyc⟩ | ⟨x, y, hax, hxy, hyc⟩
    · exact .inl (h.tail hcd)
    · rcases hB a c h with h1 | h1 | h1
      · exact .inl (h1.tail hcd)
      · exact .inr (.inr (.inl ⟨c, h, .single hcd⟩))
      · exact .inl (h1 d hcd)
    · exact .inr (.inr (.inl ⟨x, hax, hxc.tail hcd⟩))
    · exact .inl (Absorbs.through hB hay hyc (.single hcd))
    · exact .inr (.inr (.inl ⟨x, hax, Absorbs.through hB hxy hyc (.single hcd)⟩))
  · rcases h with h | h | ⟨x, hax, hxc⟩ | ⟨y, hay, hyc⟩ | ⟨x, y, hax, hxy, hyc⟩
    · exact .inr (.inr (.inr (.inl ⟨c, h, hcd⟩)))
    · rcases hBB a c d h hcd with h1 | h1 | h1
      · exact .inr (.inl h1)
      · exact .inr (.inr (.inr (.inl ⟨c, h1, hcd⟩)))
      · exact .inr (.inr (.inl ⟨c, h, h1⟩))
    · exact .inr (.inr (.inr (.inr ⟨x, c, hax, hxc, hcd⟩)))
    · rcases hBB y c d hyc hcd with h1 | h1 | h1
      · exact .inr (.inr (.inr (.inl ⟨y, hay, h1⟩)))
      · exact .inr (.inr (.inr (.inl ⟨c, hay.trans h1, hcd⟩)))
      · exact .inl (Absorbs.through hB hay hyc h1)
    · rcases hBB y c d hyc hcd with h1 | h1 | h1
      · exact .inr (.inr (.inr (.inr ⟨x, y, hax, hxy, h1⟩)))
      · exact .inr (.inr (.inr (.inr ⟨x, c, hax, hxy.trans h1, hcd⟩)))
      · exact .inr (.inr (.inl ⟨x, hax, Absorbs.through hB hxy hyc h1⟩))

theorem AbsorbedPath.of_path (hB : Absorbs S B)
    (hBB : ∀ u v w, B u v → B v w → B u w ∨ Relation.TransGen S u v ∨ Relation.TransGen S v w)
    {a c : α} (h : Relation.TransGen (fun x y => S x y ∨ B x y) a c) : AbsorbedPath S B a c := by
  induction h with
  | single h => exact h.elim (fun h => .inl (.single h)) (fun h => .inr (.inl h))
  | tail _ h ih => exact AbsorbedPath.tail hB hBB ih h

/-- A `B`-edge closing a path of `S` closes a cycle of `S`. -/
theorem Absorbs.no_cycle (hS : ∀ a, ¬ Relation.TransGen S a a) (hB : Absorbs S B) {a x : α}
    (hax : B a x) (hxa : Relation.TransGen S x a) : False := by
  rcases hB a x hax with h | h | h
  · exact hS a (h.trans hxa)
  · rcases transGen_split_last hxa with h1 | ⟨p, hxp, hpa⟩
    · exact hS x (h x h1)
    · exact hS x (hxp.trans (h p hpa))
  · rcases transGen_split_first hxa with h1 | ⟨s, hxs, hsa⟩
    · exact hS a (h a h1)
    · exact hS a ((h s hxs).trans hsa)

/-- **A union `S ∪ B` is acyclic when `S` is, `B` has no loop, two `B`-edges in a row make one or
contain a path of `S`, and every `B`-edge is absorbed** (`Absorbs`): a path of `S`, or a path of
`S` from every predecessor of its source to its target, or from its source to every successor of
its target. -/
theorem acyclic_union_absorb (hS : ∀ a, ¬ Relation.TransGen S a a) (hBi : ∀ a, ¬ B a a)
    (hB : Absorbs S B)
    (hBB : ∀ u v w, B u v → B v w → B u w ∨ Relation.TransGen S u v ∨ Relation.TransGen S v w) :
    ∀ a, ¬ Relation.TransGen (fun x y => S x y ∨ B x y) a a := by
  intro a h
  rcases AbsorbedPath.of_path hB hBB h with h | h | ⟨x, hax, hxa⟩ | ⟨y, hay, hya⟩ |
    ⟨x, y, hax, hxy, hya⟩
  · exact hS a h
  · exact hBi a h
  · exact Absorbs.no_cycle hS hB hax hxa
  · exact Absorbs.no_cycle hS hB hya hay
  · rcases hBB y a x hya hax with h1 | h1 | h1
    · exact Absorbs.no_cycle hS hB h1 hxy
    · exact Absorbs.no_cycle hS hB hax (hxy.trans h1)
    · exact Absorbs.no_cycle hS hB hya (h1.trans hxy)

/-- **Edges inside the transitive closure keep a relation acyclic**: when `N ⊆ R⁺`, `R ∪ N` has the
cycles of `R`. -/
theorem acyclic_union_of_sub {R N : α → α → Prop} (hR : ∀ a, ¬ Relation.TransGen R a a)
    (hN : ∀ a c, N a c → Relation.TransGen R a c) :
    ∀ a, ¬ Relation.TransGen (fun x y => R x y ∨ N x y) a a := by
  have h : ∀ a c, Relation.TransGen (fun x y => R x y ∨ N x y) a c → Relation.TransGen R a c := by
    intro a c hac
    induction hac with
    | single h => exact h.elim .single (hN _ _)
    | tail _ h ih => exact ih.trans (h.elim .single (hN _ _))
  exact fun a hc => hR a (h a a hc)
end Absorb

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
/-- **The phase key of a barrier label**: its barrier, and `2 n` for an arrival at phase `n`, of
either kind, or a drop logged at it, `2 n + 1` for the leave of phase `n`. -/
def Lab.phaseKey? {Md X V O : Type} : Lab Md X V O → Option (Nat × Nat)
  | .arrive b n _ => some (b, 2 * n)
  | .leave b n _ => some (b, 2 * n + 1)
  | .drop b n _ => some (b, 2 * n)
  | _ => none

/-- **An arrival, then an arrival that synchronises with nothing, at one barrier and phase**: the
pairs of barrier events that a graph whose arrivals may synchronise with nothing does not absorb
(`Graph.BarChainUnsync.absorbsU`), and that commute in the pool when they name one count
(`PoolEv.BarIndep`). -/
def Lab.UnsyncPair {Md X V O : Type} : Option (Lab Md X V O) → Option (Lab Md X V O) → Prop
  | some (.arrive b n _), some (.arrive b' n' .unsync) => b' = b ∧ n' = n
  | _, _ => False

/-- An arrival-then-unsynchronised-arrival pair, unfolded. -/
theorem Lab.UnsyncPair.elim {Md X V O : Type} {lu lw : Option (Lab Md X V O)}
    (h : Lab.UnsyncPair lu lw) :
    ∃ b n kd, lu = some (.arrive b n kd) ∧ lw = some (.arrive b n .unsync) := by
  unfold Lab.UnsyncPair at h
  split at h
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, _, _, rfl, rfl⟩
  · exact h.elim

/-- **A barrier event between an arrival and a later arrival that synchronises with nothing at its
phase**, in phase order and not a drop, is an arrival at that phase too. -/
theorem Lab.UnsyncPair.mid {Md X V O : Type} {lu lv lw : Option (Lab Md X V O)} {β k₁ k₂ k₃ : Nat}
    (hu : lu.bind Lab.phaseKey? = some (β, k₁)) (hv : lv.bind Lab.phaseKey? = some (β, k₂))
    (hw : lw.bind Lab.phaseKey? = some (β, k₃)) (h₁ : k₁ ≤ k₂) (h₂ : k₂ ≤ k₃)
    (hnd : ∀ b n kd, lv ≠ some (.drop b n kd)) (hp : Lab.UnsyncPair lu lw) :
    Lab.UnsyncPair lv lw := by
  obtain ⟨b, n, kd, rfl, rfl⟩ := hp.elim
  simp only [Option.bind_some, Lab.phaseKey?, Option.some.injEq, Prod.mk.injEq] at hu hw
  obtain ⟨rfl, rfl⟩ := hu
  obtain ⟨-, rfl⟩ := hw
  cases lv with
  | none => cases hv
  | some l =>
    cases l with
    | arrive b' m kd' =>
      simp only [Option.bind_some, Lab.phaseKey?, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      exact ⟨rfl, by omega⟩
    | leave b' m _ =>
      simp only [Option.bind_some, Lab.phaseKey?, Option.some.injEq, Prod.mk.injEq] at hv
      omega
    | drop b' m kd' => exact absurd rfl (hnd b' m kd')
    | _ => simp [Lab.phaseKey?] at hv

namespace Graph

variable {Md X V O : Type} {G : Graph Md X V O}

/-- **The barrier events of a graph follow the phases**: no drop and no arrival that synchronises
with nothing; the event after an arrival in its thread, if any, is the leave of that phase, and a
joined thread has one; a leave comes right after its thread's arrival at that phase; and a thread
arrives at a phase after the first only once it has left the phase before. -/
structure BarChain (G : Graph Md X V O) : Prop where
  /-- no drop -/
  noDrop : ∀ e b n k, G.lab e ≠ some (.drop b n k)
  /-- no arrival that synchronises with nothing: it would precede no leave of its phase -/
  noUnsync : ∀ e b n, G.lab e ≠ some (.arrive b n .unsync)
  /-- after an arrival, the thread's next event is the leave of that phase -/
  arrive_next : ∀ e b n, G.lab e = some (.arrive b n) → G.mem ⟨e.tid, e.idx + 1⟩ →
    ∃ d, G.lab ⟨e.tid, e.idx + 1⟩ = some (.leave b n d)
  /-- a joined thread does not end at an arrival -/
  join_left : ∀ a e b n, G.lab a = some (.join e.tid) → G.lab e = some (.arrive b n) →
    G.mem ⟨e.tid, e.idx + 1⟩
  /-- a leave comes right after its thread's arrival at that phase -/
  leave_prev : ∀ e b n d, G.lab e = some (.leave b n d) →
    ∃ j, e.idx = j + 1 ∧ G.lab ⟨e.tid, j⟩ = some (.arrive b n)
  /-- an arrival at a phase after the first follows its thread's leave of the phase before -/
  arrive_chain : ∀ e b m, G.lab e = some (.arrive b (m + 1)) →
    ∃ j < e.idx, ∃ d, G.lab ⟨e.tid, j⟩ = some (.leave b m d)

/-- **The barrier events of a graph follow the phases, arrivals that synchronise with nothing
included**: `BarChain` without `noUnsync`; an arrival that synchronises with nothing at a phase
after the first follows its thread's leave of the phase before, as a synchronising one does
(`arrive_chain`). A leave still comes right after a synchronising arrival, so an arrival that
synchronises with nothing is one its thread does not wait at, and a thread that arrives so at a
phase after the first waited at the phase before: a producer that signals every phase without
waiting is outside it (`logP`, in this module's tests). -/
structure BarChainUnsync (G : Graph Md X V O) : Prop where
  /-- no drop -/
  noDrop : ∀ e b n k, G.lab e ≠ some (.drop b n k)
  /-- after a synchronising arrival, the thread's next event is the leave of that phase -/
  arrive_next : ∀ e b n, G.lab e = some (.arrive b n) → G.mem ⟨e.tid, e.idx + 1⟩ →
    ∃ d, G.lab ⟨e.tid, e.idx + 1⟩ = some (.leave b n d)
  /-- a joined thread does not end at a synchronising arrival -/
  join_left : ∀ a e b n, G.lab a = some (.join e.tid) → G.lab e = some (.arrive b n) →
    G.mem ⟨e.tid, e.idx + 1⟩
  /-- a leave comes right after its thread's synchronising arrival at that phase -/
  leave_prev : ∀ e b n d, G.lab e = some (.leave b n d) →
    ∃ j, e.idx = j + 1 ∧ G.lab ⟨e.tid, j⟩ = some (.arrive b n)
  /-- a synchronising arrival at a phase after the first follows its thread's leave of the phase
  before -/
  arrive_chain : ∀ e b m, G.lab e = some (.arrive b (m + 1)) →
    ∃ j < e.idx, ∃ d, G.lab ⟨e.tid, j⟩ = some (.leave b m d)
  /-- so does an arrival that synchronises with nothing -/
  unsync_chain : ∀ e b m, G.lab e = some (.arrive b (m + 1) .unsync) →
    ∃ j < e.idx, ∃ d, G.lab ⟨e.tid, j⟩ = some (.leave b m d)

/-- Barrier events with no arrival that synchronises with nothing follow the phases with them
allowed. -/
theorem BarChain.toUnsync (hG : G.BarChain) : G.BarChainUnsync :=
  ⟨hG.noDrop, hG.arrive_next, hG.join_left, hG.leave_prev, hG.arrive_chain,
    fun e b m he => absurd he (hG.noUnsync e b (m + 1))⟩

theorem mem_of_mem_le {t i j : Nat} (h : G.mem ⟨t, j⟩) (hij : i ≤ j) : G.mem ⟨t, i⟩ := by
  rw [mem_iff] at h ⊢; exact Nat.lt_of_le_of_lt hij h

/-- **A thread arriving at a phase left every earlier one before.** -/
theorem BarChainUnsync.left_before (hG : G.BarChainUnsync) :
    ∀ (m : Nat) (e : Eid) (b n : Nat), G.lab e = some (.arrive b m) → n < m →
      ∃ j < e.idx, ∃ d, G.lab ⟨e.tid, j⟩ = some (.leave b n d)
  | 0, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, e, b, n, he, hn => by
    obtain ⟨j, hj, d, hl⟩ := hG.arrive_chain e b m he
    by_cases hnm : n = m
    · exact ⟨j, hj, d, hnm ▸ hl⟩
    · obtain ⟨j', hj', ha⟩ := hG.leave_prev _ b m d hl
      simp only at hj'
      obtain ⟨j'', hj'', d', hl'⟩ := hG.left_before m ⟨e.tid, j'⟩ b n ha (by omega)
      exact ⟨j'', by simp at hj''; omega, d', hl'⟩

/-- **A thread leaving a phase left every earlier one before.** -/
theorem BarChainUnsync.left_before_leave (hG : G.BarChainUnsync) {e : Eid} {b m n : Nat}
    {d : Option Nat} (he : G.lab e = some (.leave b m d)) (hn : n < m) :
    ∃ j < e.idx, ∃ d', G.lab ⟨e.tid, j⟩ = some (.leave b n d') := by
  obtain ⟨j', hj', ha⟩ := hG.leave_prev e b m d he
  obtain ⟨j, hj, d', hl⟩ := hG.left_before m ⟨e.tid, j'⟩ b n ha hn
  exact ⟨j, by simp at hj; omega, d', hl⟩

theorem porfStep_barE {a c : Eid} {b n : Nat} {d : Option Nat} (ha : G.lab a = some (.arrive b n))
    (hc : G.lab c = some (.leave b n d)) : G.porfStep a c :=
  .inl (Graph.poStep_iff_union.mpr (.inr (.inr (.inr (.inr (.inr ⟨b, n, .inl ⟨ha, d, hc⟩⟩))))))

theorem porfStep_sb {a c : Eid} (ht : a.tid = c.tid) (hi : a.idx < c.idx) (hc : G.mem c) :
    G.porfStep a c :=
  .inl (Graph.poStep_iff_union.mpr (.inl ⟨ht, hi, hc⟩))

/-- A path of `sb` steps or none, then one step: a path. -/
theorem transGen_sb_le {a c : Eid} (ht : a.tid = c.tid) (hi : a.idx ≤ c.idx) (hc : G.mem c)
    {d : Eid} (hcd : G.porfStep c d) : Relation.TransGen G.porfStep a d := by
  rcases Nat.lt_or_eq_of_le hi with hlt | heq
  · exact .tail (.single (porfStep_sb ht hlt hc)) hcd
  · have : a = c := by cases a; cases c; simp_all
    subst this; exact .single hcd

/-- **Every step into a leave of a phase reaches every leave of that phase**: the step comes from
the thread's arrival at the phase or before it, from its creation, or from an arrival at the phase,
each of which precedes every leave of the phase. -/
theorem BarChainUnsync.pred_leave (hW : G.Wf) (hG : G.BarChainUnsync) {u v p : Eid}
    {b n : Nat} {d d' : Option Nat}
    (hu : G.lab u = some (.leave b n d)) (hv : G.lab v = some (.leave b n d'))
    (hp : G.porfStep p u) : Relation.TransGen G.porfStep p v := by
  obtain ⟨j, hj, ha⟩ := hG.leave_prev u b n d hu
  have hav : G.porfStep ⟨u.tid, j⟩ v := porfStep_barE ha hv
  rcases Or.imp_left Graph.poStep_iff_union.mp hp with (hp | hp | hp | hp | hp | hp) | hp
  · obtain ⟨ht, hi, -⟩ := hp
    exact transGen_sb_le (c := ⟨u.tid, j⟩) ht (by simp; omega) (mem_of_lab ha) hav
  · obtain ⟨hl, -⟩ := hp
    exact .tail (.single (show G.porfStep p ⟨u.tid, j⟩ from
      .inl (Graph.poStep_iff_union.mpr (.inr (.inl ⟨hl, mem_of_lab ha⟩))))) hav
  · obtain ⟨hl, -⟩ := hp; rw [hu] at hl; cases hl
  · obtain ⟨t, -, hl⟩ := hp; rw [hu] at hl; cases hl
  · rcases hp with ⟨t, -, hl⟩ | ⟨t, -, hl⟩ <;> rw [hu] at hl <;> cases hl
  · obtain ⟨b', n', ⟨hp', d₀, hl⟩ | ⟨hp', -⟩⟩ := hp
    · rw [hu] at hl
      simp only [Option.some.injEq, Lab.leave.injEq] at hl
      obtain ⟨rfl, rfl, -⟩ := hl
      exact .single (porfStep_barE hp' hv)
    · exact absurd hp' (hG.noDrop p b' n' .sync)
  · obtain ⟨hr, -, -⟩ := hW.rf_dom u p hp
    obtain ⟨l, hl, hl'⟩ := hr
    rw [hu] at hl; cases hl; cases hl'

/-- **Every step out of an arrival at a phase is reached from every arrival at that phase**: the
step goes to the thread's leave of the phase or after it, to a join of the thread, which comes
after that leave, or to a leave of the phase, each of which every arrival at the phase precedes. -/
theorem BarChainUnsync.succ_arrive (hW : G.Wf) (hG : G.BarChainUnsync) {u v s : Eid}
    {b n : Nat}
    (hu : G.lab u = some (.arrive b n)) (hv : G.lab v = some (.arrive b n))
    (hs : G.porfStep v s) : Relation.TransGen G.porfStep u s := by
  rcases Or.imp_left Graph.poStep_iff_union.mp hs with (hs | hs | hs | hs | hs | hs) | hs
  · obtain ⟨ht, hi, hm⟩ := hs
    have hm1 : G.mem ⟨v.tid, v.idx + 1⟩ := mem_of_mem_le (t := v.tid) (j := s.idx) (by
      cases s; simp_all) (by omega)
    obtain ⟨_, hl⟩ := hG.arrive_next v b n hv hm1
    rcases Nat.lt_or_eq_of_le (show v.idx + 1 ≤ s.idx by omega) with hlt | heq
    · exact .tail (.single (porfStep_barE hu hl)) (porfStep_sb (by simp [ht]) hlt hm)
    · have : s = ⟨v.tid, v.idx + 1⟩ := by cases s; simp_all
      subst this; exact .single (porfStep_barE hu hl)
  · obtain ⟨hl, -⟩ := hs; rw [hv] at hl; cases hl
  · obtain ⟨hl, -⟩ := hs
    have hm1 := hG.join_left s v b n hl hv
    obtain ⟨_, hl1⟩ := hG.arrive_next v b n hv hm1
    exact .tail (.single (porfStep_barE hu hl1))
      (.inl (Graph.poStep_iff_union.mpr (.inr (.inr (.inl ⟨hl, hm1⟩)))))
  · obtain ⟨t, hl, -⟩ := hs; rw [hv] at hl; cases hl
  · rcases hs with ⟨t, hl, -⟩ | ⟨t, hl, -⟩ <;> rw [hv] at hl <;> cases hl
  · obtain ⟨b', n', ⟨hv', _, hl⟩ | ⟨hv', -⟩⟩ := hs <;> rw [hv] at hv'
    · simp only [Option.some.injEq, Lab.arrive.injEq] at hv'
      obtain ⟨rfl, rfl, -⟩ := hv'
      exact .single (porfStep_barE hu hl)
    · cases hv'
  · obtain ⟨-, hw, -⟩ := hW.rf_dom s v hs
    obtain ⟨l, hl, hl'⟩ := hw
    rw [hv] at hl; cases hl; cases hl'

/-- **Every step of `po ∪ rf ∪ cau` into a leave of a phase reaches every leave of that phase**
(`pred_leave` with the causal edges): the causal edges into a leave come from a spawn that orders
nothing of its thread, which precedes the thread's arrival at the phase by a causal edge too, or
from an arrival or a drop that synchronises with nothing, which there is none of. -/
theorem BarChainUnsync.pred_leaveC (hW : G.Wf) (hG : G.BarChainUnsync) {u v p : Eid}
    {b n : Nat} {d d' : Option Nat}
    (hu : G.lab u = some (.leave b n d)) (hv : G.lab v = some (.leave b n d'))
    (hp : G.porfcStep p u) : Relation.TransGen G.porfcStep p v := by
  rcases hp with hp | ⟨la, lb, ha, hb, hc⟩
  · exact transGen_mono (fun _ _ h => .inl h) (hG.pred_leave hW hu hv hp)
  · rw [hu] at hb
    obtain rfl := Option.some.inj hb
    obtain ⟨j, hj, harr⟩ := hG.leave_prev u b n d hu
    rcases hc with ⟨w, rfl, hct⟩ | ⟨w, -, h2⟩ | ⟨w, -, h3⟩ | ⟨w, k, -, h4⟩ | ⟨w, -, h5⟩ |
      ⟨β, m, ⟨h6, _, h7⟩ | ⟨h6, -⟩⟩
    · exact .tail (.single (.inr ⟨_, _, ha, harr, .inl ⟨w, rfl, hct⟩⟩))
        (.inl (porfStep_barE harr hv))
    · cases h2
    · cases h3
    · cases h4
    · cases h5
    · simp only [Lab.leave.injEq] at h7
      obtain ⟨rfl, rfl, -⟩ := h7
      subst h6
      exact .single
        (.inr ⟨_, _, ha, hv, .inr (.inr (.inr (.inr (.inr ⟨b, n, .inl ⟨rfl, _, rfl⟩⟩))))⟩)
    · exact absurd (by rw [← h6]; exact ha) (hG.noDrop p β m .unsync)

/-- **Every step of `po ∪ rf ∪ cau` out of an arrival at a phase is reached from every arrival at
that phase** (`succ_arrive` with the causal edges): no causal edge leaves a synchronising
arrival. -/
theorem BarChainUnsync.succ_arriveC (hW : G.Wf) (hG : G.BarChainUnsync) {u v s : Eid}
    {b n : Nat}
    (hu : G.lab u = some (.arrive b n)) (hv : G.lab v = some (.arrive b n))
    (hs : G.porfcStep v s) : Relation.TransGen G.porfcStep u s := by
  rcases hs with hs | ⟨la, lb, ha, hb, hc⟩
  · exact transGen_mono (fun _ _ h => .inl h) (hG.succ_arrive hW hu hv hs)
  · rw [hv] at ha
    obtain rfl := Option.some.inj ha
    rcases hc with ⟨w, h1, -⟩ | ⟨w, h1, -⟩ | ⟨w, h1, -⟩ | ⟨w, k, h1, -⟩ | ⟨w, h1, -⟩ |
      ⟨β, m, ⟨h1, -⟩ | ⟨h1, -⟩⟩ <;> cases h1

/-- **A pair of barrier events of one barrier in phase order is absorbed** (`Absorbs`): an arrival
before a later phase's arrival or a leave of the phase or later precedes it in program order; an
arrival before another arrival at the phase reaches every step out of it; a leave before an arrival
at a later phase or another leave reaches it from every step into it. -/
theorem BarChain.absorbs (hW : G.Wf) (hG : G.BarChain) {u v : Eid} {b k k' : Nat}
    (hu : (G.lab u).bind Lab.phaseKey? = some (b, k))
    (hv : (G.lab v).bind Lab.phaseKey? = some (b, k'))
    (hk : k ≤ k') :
    Relation.TransGen G.porfStep u v ∨ (∀ p, G.porfStep p u → Relation.TransGen G.porfStep p v) ∨
      (∀ s, G.porfStep v s → Relation.TransGen G.porfStep u s) := by
  have hU := hG.toUnsync
  cases hlu : G.lab u with
  | none => rw [hlu] at hu; cases hu
  | some lu =>
  cases hlv : G.lab v with
  | none => rw [hlv] at hv; cases hv
  | some lv =>
  rw [hlu] at hu; rw [hlv] at hv
  simp only [Option.bind_some] at hu hv
  have hmv : G.mem v := mem_of_lab hlv
  cases lu with
  | arrive b₁ n kd =>
    obtain rfl : kd = .sync := by
      cases kd with
      | sync => rfl
      | unsync => exact absurd hlu (hG.noUnsync u b₁ n)
    simp only [Lab.phaseKey?, Option.some.injEq, Prod.mk.injEq] at hu
    obtain ⟨rfl, rfl⟩ := hu
    cases lv with
    | arrive b₂ m kd =>
      obtain rfl : kd = .sync := by
        cases kd with
        | sync => rfl
        | unsync => exact absurd hlv (hG.noUnsync v b₂ m)
      simp only [Lab.phaseKey?, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      rcases Nat.lt_or_eq_of_le (show n ≤ m by omega) with hlt | rfl
      · obtain ⟨j, hj, _, hl⟩ := hU.left_before m v _ n hlv hlt
        exact .inl (.tail (.single (porfStep_barE hlu hl))
          (porfStep_sb (a := ⟨v.tid, j⟩) rfl hj hmv))
      · exact .inr (.inr fun s hs => hU.succ_arrive hW hlu hlv hs)
    | leave b₂ m _ =>
      simp only [Lab.phaseKey?, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      rcases Nat.lt_or_eq_of_le (show n ≤ m by omega) with hlt | rfl
      · obtain ⟨j, hj, _, hl⟩ := hU.left_before_leave hlv hlt
        exact .inl (.tail (.single (porfStep_barE hlu hl))
          (porfStep_sb (a := ⟨v.tid, j⟩) rfl hj hmv))
      · exact .inl (.single (porfStep_barE hlu hlv))
    | drop b₂ m kd => exact absurd hlv (hG.noDrop v b₂ m kd)
    | _ => simp [Lab.phaseKey?] at hv
  | leave b₁ n _ =>
    simp only [Lab.phaseKey?, Option.some.injEq, Prod.mk.injEq] at hu
    obtain ⟨rfl, rfl⟩ := hu
    cases lv with
    | arrive b₂ m kd =>
      obtain rfl : kd = .sync := by
        cases kd with
        | sync => rfl
        | unsync => exact absurd hlv (hG.noUnsync v b₂ m)
      simp only [Lab.phaseKey?, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      obtain ⟨j, hj, _, hl⟩ := hU.left_before m v _ n hlv (by omega)
      exact .inr (.inl fun p hp => .tail (hU.pred_leave hW hlu hl hp)
        (porfStep_sb (a := ⟨v.tid, j⟩) rfl hj hmv))
    | leave b₂ m _ =>
      simp only [Lab.phaseKey?, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      rcases Nat.lt_or_eq_of_le (show n ≤ m by omega) with hlt | rfl
      · obtain ⟨j, hj, _, hl⟩ := hU.left_before_leave hlv hlt
        exact .inr (.inl fun p hp => .tail (hU.pred_leave hW hlu hl hp)
          (porfStep_sb (a := ⟨v.tid, j⟩) rfl hj hmv))
      · exact .inr (.inl fun p hp => hU.pred_leave hW hlu hlv hp)
    | drop b₂ m kd => exact absurd hlv (hG.noDrop v b₂ m kd)
    | _ => simp [Lab.phaseKey?] at hv
  | drop b₁ n kd => exact absurd hlu (hG.noDrop u b₁ n kd)
  | _ => simp [Lab.phaseKey?] at hu

/-- **A pair of barrier events of one barrier in phase order is absorbed along `po ∪ rf ∪ cau`**
(`absorbs` with the causal edges, `pred_leaveC`, `succ_arriveC`). -/
theorem BarChain.absorbsC (hW : G.Wf) (hG : G.BarChain) {u v : Eid} {b k k' : Nat}
    (hu : (G.lab u).bind Lab.phaseKey? = some (b, k))
    (hv : (G.lab v).bind Lab.phaseKey? = some (b, k'))
    (hk : k ≤ k') :
    Relation.TransGen G.porfcStep u v ∨
      (∀ p, G.porfcStep p u → Relation.TransGen G.porfcStep p v) ∨
      (∀ s, G.porfcStep v s → Relation.TransGen G.porfcStep u s) := by
  have hU := hG.toUnsync
  cases hlu : G.lab u with
  | none => rw [hlu] at hu; cases hu
  | some lu =>
  cases hlv : G.lab v with
  | none => rw [hlv] at hv; cases hv
  | some lv =>
  rw [hlu] at hu; rw [hlv] at hv
  simp only [Option.bind_some] at hu hv
  have hmv : G.mem v := mem_of_lab hlv
  cases lu with
  | arrive b₁ n kd =>
    obtain rfl : kd = .sync := by
      cases kd with
      | sync => rfl
      | unsync => exact absurd hlu (hG.noUnsync u b₁ n)
    simp only [Lab.phaseKey?, Option.some.injEq, Prod.mk.injEq] at hu
    obtain ⟨rfl, rfl⟩ := hu
    cases lv with
    | arrive b₂ m kd =>
      obtain rfl : kd = .sync := by
        cases kd with
        | sync => rfl
        | unsync => exact absurd hlv (hG.noUnsync v b₂ m)
      simp only [Lab.phaseKey?, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      rcases Nat.lt_or_eq_of_le (show n ≤ m by omega) with hlt | rfl
      · obtain ⟨j, hj, _, hl⟩ := hU.left_before m v _ n hlv hlt
        exact .inl (.tail (.single (.inl (porfStep_barE hlu hl)))
          (.inl (porfStep_sb (a := ⟨v.tid, j⟩) rfl hj hmv)))
      · exact .inr (.inr fun s hs => hU.succ_arriveC hW hlu hlv hs)
    | leave b₂ m _ =>
      simp only [Lab.phaseKey?, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      rcases Nat.lt_or_eq_of_le (show n ≤ m by omega) with hlt | rfl
      · obtain ⟨j, hj, _, hl⟩ := hU.left_before_leave hlv hlt
        exact .inl (.tail (.single (.inl (porfStep_barE hlu hl)))
          (.inl (porfStep_sb (a := ⟨v.tid, j⟩) rfl hj hmv)))
      · exact .inl (.single (.inl (porfStep_barE hlu hlv)))
    | drop b₂ m kd => exact absurd hlv (hG.noDrop v b₂ m kd)
    | _ => simp [Lab.phaseKey?] at hv
  | leave b₁ n _ =>
    simp only [Lab.phaseKey?, Option.some.injEq, Prod.mk.injEq] at hu
    obtain ⟨rfl, rfl⟩ := hu
    cases lv with
    | arrive b₂ m kd =>
      obtain rfl : kd = .sync := by
        cases kd with
        | sync => rfl
        | unsync => exact absurd hlv (hG.noUnsync v b₂ m)
      simp only [Lab.phaseKey?, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      obtain ⟨j, hj, _, hl⟩ := hU.left_before m v _ n hlv (by omega)
      exact .inr (.inl fun p hp => .tail (hU.pred_leaveC hW hlu hl hp)
        (.inl (porfStep_sb (a := ⟨v.tid, j⟩) rfl hj hmv)))
    | leave b₂ m _ =>
      simp only [Lab.phaseKey?, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      rcases Nat.lt_or_eq_of_le (show n ≤ m by omega) with hlt | rfl
      · obtain ⟨j, hj, _, hl⟩ := hU.left_before_leave hlv hlt
        exact .inr (.inl fun p hp => .tail (hU.pred_leaveC hW hlu hl hp)
          (.inl (porfStep_sb (a := ⟨v.tid, j⟩) rfl hj hmv)))
      · exact .inr (.inl fun p hp => hU.pred_leaveC hW hlu hlv hp)
    | drop b₂ m kd => exact absurd hlv (hG.noDrop v b₂ m kd)
    | _ => simp [Lab.phaseKey?] at hv
  | drop b₁ n kd => exact absurd hlu (hG.noDrop u b₁ n kd)
  | _ => simp [Lab.phaseKey?] at hu

/-- **A thread arriving at a phase without synchronising left every earlier one before.** -/
theorem BarChainUnsync.left_before_unsync (hG : G.BarChainUnsync) {e : Eid} {b m n : Nat}
    (he : G.lab e = some (.arrive b m .unsync)) (hn : n < m) :
    ∃ j < e.idx, ∃ d, G.lab ⟨e.tid, j⟩ = some (.leave b n d) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨j, hj, d, hl⟩ := hG.unsync_chain e b m' he
  by_cases hnm : n = m'
  · exact ⟨j, hj, d, hnm ▸ hl⟩
  · obtain ⟨j', hj', d', hl'⟩ := hG.left_before_leave hl (show n < m' by omega)
    exact ⟨j', by simp at hj'; omega, d', hl'⟩

/-- **A thread arriving at a phase, of either kind, left every earlier one before.** -/
theorem BarChainUnsync.left_before_any (hG : G.BarChainUnsync) {e : Eid} {b m n : Nat}
    {kd : DropKind} (he : G.lab e = some (.arrive b m kd)) (hn : n < m) :
    ∃ j < e.idx, ∃ d, G.lab ⟨e.tid, j⟩ = some (.leave b n d) := by
  cases kd with
  | sync => exact hG.left_before m e b n he hn
  | unsync => exact hG.left_before_unsync he hn

/-- **An arrival of either kind precedes every leave of its phase** along `po ∪ rf ∪ cau`: by a
barrier edge, or by a causal edge when it synchronises with nothing. -/
theorem porfcStep_toLeave {a c : Eid} {b n : Nat} {kd : DropKind} {d : Option Nat}
    (ha : G.lab a = some (.arrive b n kd)) (hc : G.lab c = some (.leave b n d)) :
    G.porfcStep a c := by
  cases kd with
  | sync => exact .inl (porfStep_barE ha hc)
  | unsync =>
    exact .inr ⟨_, _, ha, hc, .inr (.inr (.inr (.inr (.inr ⟨b, n, .inl ⟨rfl, d, rfl⟩⟩))))⟩

/-- **Every step out of a synchronising arrival at a phase is reached from every arrival at that
phase, of either kind** (`succ_arriveC`): the arrival precedes the leaves of the phase, which every
such step leads through. -/
theorem BarChainUnsync.succ_arriveU (hW : G.Wf) (hG : G.BarChainUnsync) {u v s : Eid}
    {b n : Nat} {kd : DropKind} (hu : G.lab u = some (.arrive b n kd))
    (hv : G.lab v = some (.arrive b n)) (hs : G.porfcStep v s) :
    Relation.TransGen G.porfcStep u s := by
  rcases hs with hs | ⟨la, lb, ha, hb, hc⟩
  · rcases Or.imp_left Graph.poStep_iff_union.mp hs with (hs | hs | hs | hs | hs | hs) | hs
    · obtain ⟨ht, hi, hm⟩ := hs
      have hm1 : G.mem ⟨v.tid, v.idx + 1⟩ := mem_of_mem_le (t := v.tid) (j := s.idx) (by
        cases s; simp_all) (by omega)
      obtain ⟨_, hl⟩ := hG.arrive_next v b n hv hm1
      rcases Nat.lt_or_eq_of_le (show v.idx + 1 ≤ s.idx by omega) with hlt | heq
      · exact .tail (.single (porfcStep_toLeave hu hl)) (.inl (porfStep_sb (by simp [ht]) hlt hm))
      · have : s = ⟨v.tid, v.idx + 1⟩ := by cases s; simp_all
        subst this; exact .single (porfcStep_toLeave hu hl)
    · obtain ⟨hl, -⟩ := hs; rw [hv] at hl; cases hl
    · obtain ⟨hl, -⟩ := hs
      have hm1 := hG.join_left s v b n hl hv
      obtain ⟨_, hl1⟩ := hG.arrive_next v b n hv hm1
      exact .tail (.single (porfcStep_toLeave hu hl1))
        (.inl (.inl (Graph.poStep_iff_union.mpr (.inr (.inr (.inl ⟨hl, hm1⟩))))))
    · obtain ⟨t, hl, -⟩ := hs; rw [hv] at hl; cases hl
    · rcases hs with ⟨t, hl, -⟩ | ⟨t, hl, -⟩ <;> rw [hv] at hl <;> cases hl
    · obtain ⟨b', n', ⟨hv', _, hl⟩ | ⟨hv', -⟩⟩ := hs <;> rw [hv] at hv'
      · simp only [Option.some.injEq, Lab.arrive.injEq] at hv'
        obtain ⟨rfl, rfl, -⟩ := hv'
        exact .single (porfcStep_toLeave hu hl)
      · cases hv'
    · obtain ⟨-, hw, -⟩ := hW.rf_dom s v hs
      obtain ⟨l, hl, hl'⟩ := hw
      rw [hv] at hl; cases hl; cases hl'
  · rw [hv] at ha
    obtain rfl := Option.some.inj ha
    rcases hc with ⟨w, h1, -⟩ | ⟨w, h1, -⟩ | ⟨w, h1, -⟩ | ⟨w, k, h1, -⟩ | ⟨w, h1, -⟩ |
      ⟨β, m, ⟨h1, -⟩ | ⟨h1, -⟩⟩ <;> cases h1

/-- **A pair of barrier events of one barrier in phase order is absorbed along `po ∪ rf ∪ cau`,
arrivals that synchronise with nothing included** (`absorbsC`), unless it is an arrival, then an
arrival that synchronises with nothing at its phase (`Lab.UnsyncPair`): an arrival that
synchronises with nothing precedes the leaves of its phase by its causal edges, and its thread left
the phase before (`unsync_chain`), so a later phase's events and a leave of its phase are absorbed
as for a synchronising one. -/
theorem BarChainUnsync.absorbsU (hW : G.Wf) (hG : G.BarChainUnsync) {u v : Eid} {b k k' : Nat}
    (hu : (G.lab u).bind Lab.phaseKey? = some (b, k))
    (hv : (G.lab v).bind Lab.phaseKey? = some (b, k')) (hk : k ≤ k')
    (hnu : ¬ Lab.UnsyncPair (G.lab u) (G.lab v)) :
    Relation.TransGen G.porfcStep u v ∨
      (∀ p, G.porfcStep p u → Relation.TransGen G.porfcStep p v) ∨
      (∀ s, G.porfcStep v s → Relation.TransGen G.porfcStep u s) := by
  cases hlu : G.lab u with
  | none => rw [hlu] at hu; cases hu
  | some lu =>
  cases hlv : G.lab v with
  | none => rw [hlv] at hv; cases hv
  | some lv =>
  rw [hlu, hlv] at hnu
  rw [hlu] at hu; rw [hlv] at hv
  simp only [Option.bind_some] at hu hv
  have hmv : G.mem v := mem_of_lab hlv
  cases lu with
  | arrive b₁ n kd =>
    simp only [Lab.phaseKey?, Option.some.injEq, Prod.mk.injEq] at hu
    obtain ⟨rfl, rfl⟩ := hu
    cases lv with
    | arrive b₂ m kd' =>
      simp only [Lab.phaseKey?, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      rcases Nat.lt_or_eq_of_le (show n ≤ m by omega) with hlt | rfl
      · obtain ⟨j, hj, _, hl⟩ := hG.left_before_any hlv hlt
        exact .inl (.tail (.single (porfcStep_toLeave hlu hl))
          (.inl (porfStep_sb (a := ⟨v.tid, j⟩) rfl hj hmv)))
      · cases kd' with
        | sync => exact .inr (.inr fun s hs => hG.succ_arriveU hW hlu hlv hs)
        | unsync => exact absurd ⟨rfl, rfl⟩ hnu
    | leave b₂ m _ =>
      simp only [Lab.phaseKey?, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      rcases Nat.lt_or_eq_of_le (show n ≤ m by omega) with hlt | rfl
      · obtain ⟨j, hj, _, hl⟩ := hG.left_before_leave hlv hlt
        exact .inl (.tail (.single (porfcStep_toLeave hlu hl))
          (.inl (porfStep_sb (a := ⟨v.tid, j⟩) rfl hj hmv)))
      · exact .inl (.single (porfcStep_toLeave hlu hlv))
    | drop b₂ m kd' => exact absurd hlv (hG.noDrop v b₂ m kd')
    | _ => simp [Lab.phaseKey?] at hv
  | leave b₁ n _ =>
    simp only [Lab.phaseKey?, Option.some.injEq, Prod.mk.injEq] at hu
    obtain ⟨rfl, rfl⟩ := hu
    cases lv with
    | arrive b₂ m kd' =>
      simp only [Lab.phaseKey?, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      obtain ⟨j, hj, _, hl⟩ := hG.left_before_any hlv (show n < m by omega)
      exact .inr (.inl fun p hp => .tail (hG.pred_leaveC hW hlu hl hp)
        (.inl (porfStep_sb (a := ⟨v.tid, j⟩) rfl hj hmv)))
    | leave b₂ m _ =>
      simp only [Lab.phaseKey?, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      rcases Nat.lt_or_eq_of_le (show n ≤ m by omega) with hlt | rfl
      · obtain ⟨j, hj, _, hl⟩ := hG.left_before_leave hlv hlt
        exact .inr (.inl fun p hp => .tail (hG.pred_leaveC hW hlu hl hp)
          (.inl (porfStep_sb (a := ⟨v.tid, j⟩) rfl hj hmv)))
      · exact .inr (.inl fun p hp => hG.pred_leaveC hW hlu hlv hp)
    | drop b₂ m kd' => exact absurd hlv (hG.noDrop v b₂ m kd')
    | _ => simp [Lab.phaseKey?] at hv
  | drop b₁ n kd => exact absurd hlu (hG.noDrop u b₁ n kd)
  | _ => simp [Lab.phaseKey?] at hu

end Graph

/-- **The phase key of a barrier event that does not fault, or of a meeting event**: its barrier,
and `2 n` for an arrival at phase `n`, of either kind, or a drop logged at it, `2 n + 1` for the
leave of phase `n` or a test that found it completed; its rendezvous, and `2 n` for an arrival at
meeting `n`, of either kind,
`2 n + 1` for the leave of meeting `n`, as their labels (`PoolEv.labVia`, `Lab.phaseKey?`). -/
def PoolEv.phaseKey? {E M : Type} : PoolEv E M → Option (Tid × Nat)
  | .arrive c n _ _ => some (c, 2 * n)
  | .leave c n _ => some (c, 2 * n + 1)
  | .test c _ (some n) _ => some (c, 2 * n + 1)
  | .drop c n _ => some (c, 2 * n)
  | .rdv r (.meet n _) => some (r, 2 * n)
  | .rdv r (.gathered n) => some (r, 2 * n + 1)
  | _ => none

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
/-- **The barrier events of a log are in phase order**: of two entries with a key at one object, the
earlier one's key is at most the later one's: the arrivals and drops of a phase, then its leaves,
then the next phase's arrivals; at a rendezvous, the arrivals at a meeting, then its leaves, then
the next meeting's arrivals. Not every run of the pool has it: a thread may leave a phase after
another has arrived at the next one, and a drop by a member that arrived in a phase is logged at the
next phase (`Bar.dropPhase`), before the leaves of the phase it arrived in. The theorems that ask it
are about logs without drops (`Graph.BarChain.noDrop`). At a rendezvous it asks the meetings in
number order, which a rendezvous serving several groups at once need not keep. -/
def PhaseSorted {E M : Type} (L : List (Ev E M)) : Prop :=
  L.Pairwise fun d e => ∀ c k k', d.2.phaseKey? = some (c, k) → e.2.phaseKey? = some (c, k') →
    k ≤ k'

namespace Binding

variable {Q : Type → Type} {Err E Md X V O : Type} [DecidableEq X] {b : Binding Q Err E Md X V O}

omit [DecidableEq X] in
/-- A labelled barrier event: an arrival, a leave or a drop at its barrier, or an arrival at a
meeting or its leave at its rendezvous, about its thread and that object only, with the key its
label has. -/
theorem barEv_of {x : Ev E (Access X V b.AMd)} (hb : x.2.isBarOrRdv = true) (hl : (b.lab x).isSome) :
    ∃ c k, x.2.objOk? = some c ∧ x.2.phaseKey? = some (c, k) ∧
      (b.lab x).bind Lab.phaseKey? = some (b.thr c, k) ∧
      ∀ t, about t x = true → t = x.1 ∨ t = c := by
  obtain ⟨i, pe⟩ := x
  cases pe with
  | arrive c n kd =>
    refine ⟨c, 2 * n, rfl, rfl, by simp [Binding.lab, plab, PoolEv.labVia, Lab.phaseKey?], ?_⟩
    intro t ht; simp only [about, PoolEv.names, Bool.or_eq_true, beq_iff_eq] at ht
    exact ht.imp Eq.symm Eq.symm
  | leave c n _ =>
    refine ⟨c, 2 * n + 1, rfl, rfl, by simp [Binding.lab, plab, PoolEv.labVia, Lab.phaseKey?], ?_⟩
    intro t ht; simp only [about, PoolEv.names, Bool.or_eq_true, beq_iff_eq] at ht
    exact ht.imp Eq.symm Eq.symm
  | drop c n kd =>
    refine ⟨c, 2 * n, rfl, rfl, by simp [Binding.lab, plab, PoolEv.labVia, Lab.phaseKey?], ?_⟩
    intro t ht; simp only [about, PoolEv.names, Bool.or_eq_true, beq_iff_eq] at ht
    exact ht.imp Eq.symm Eq.symm
  | rdv c e =>
    cases e with
    | meet n kd =>
      refine ⟨c, 2 * n, rfl, rfl, by simp [Binding.lab, plab, PoolEv.labVia, Lab.phaseKey?], ?_⟩
      intro t ht; simp only [about, PoolEv.names, Bool.or_eq_true, beq_iff_eq] at ht
      exact ht.imp Eq.symm Eq.symm
    | gathered n =>
      refine ⟨c, 2 * n + 1, rfl, rfl, by simp [Binding.lab, plab, PoolEv.labVia, Lab.phaseKey?],
        ?_⟩
      intro t ht; simp only [about, PoolEv.names, Bool.or_eq_true, beq_iff_eq] at ht
      exact ht.imp Eq.symm Eq.symm
    | new | quit _ => simp [Binding.lab, plab, PoolEv.labVia] at hl
  | newBar c => simp [Binding.lab, plab, PoolEv.labVia] at hl
  | badBar c why => simp [Binding.lab, plab, PoolEv.labVia] at hl
  | free c => simp [Binding.lab, plab, PoolEv.labVia] at hl
  | test c n' m _ =>
    cases m with
    | none => simp [Binding.lab, plab, PoolEv.labVia] at hl
    | some n =>
      refine ⟨c, 2 * n + 1, rfl, rfl, by simp [Binding.lab, plab, PoolEv.labVia, Lab.phaseKey?],
        ?_⟩
      intro t ht; simp only [about, PoolEv.names, Bool.or_eq_true, beq_iff_eq] at ht
      exact ht.imp Eq.symm Eq.symm
  | _ => simp [PoolEv.isBarOrRdv] at hb

omit [DecidableEq X] in
/-- **Two labelled entries of a log with one event are at one position.** -/
theorem evAfter_pos {L A A' B B' : List (Ev E (Access X V b.AMd))} {x x' : Ev E (Access X V b.AMd)}
    (h : L = A ++ x :: B) (h' : L = A' ++ x' :: B') (hx : (b.lab x).isSome)
    (hx' : (b.lab x').isSome) (he : b.evAfter A x = b.evAfter A' x') : A.length = A'.length := by
  simp only [evAfter, Eid.mk.injEq] at he
  obtain ⟨ht, hc⟩ := he
  rcases Nat.lt_trichotomy A.length A'.length with hlt | heq | hgt
  · exfalso
    obtain ⟨M, hA', -⟩ := split_two (h.symm.trans h') hlt
    have := labCount_lt_append (b := b) (A := A) (B := x :: M) (List.mem_cons_self ..) rfl hx
    rw [← hA', ht] at this; rw [ht] at hc; omega
  · exact heq
  · exfalso
    obtain ⟨M, hA, -⟩ := split_two (h'.symm.trans h) hgt
    have := labCount_lt_append (b := b) (A := A') (B := x' :: M) (List.mem_cons_self ..) rfl hx'
    rw [← hA] at this; rw [ht] at hc; omega

/-- **A step of the kept log order between two barrier entries is a step of program order within a
thread, or between two threads' events at one barrier or rendezvous**, when no entry is an
object's own (`BarApart`). -/
theorem keptLog_bar_cases {L A B C : List (Ev E (Access X V b.AMd))}
    {d e : Ev E (Access X V b.AMd)} (hB : BarApart L) (hL : L = A ++ d :: B ++ e :: C)
    (hdb : d.2.isBarOrRdv = true) (heb : e.2.isBarOrRdv = true) (hdep : dep d e = true)
    (hd : (b.lab d).isSome) (he : (b.lab e).isSome) :
    (b.graph L).porfStep (b.evAfter A d) (b.evAfter (A ++ d :: B) e) ∨
      d.1 ≠ e.1 ∧ ∃ c k k', d.2.objOk? = some c ∧ e.2.objOk? = some c ∧
        d.2.phaseKey? = some (c, k) ∧ e.2.phaseKey? = some (c, k') ∧
        ((b.graph L).lab (b.evAfter A d)).bind Lab.phaseKey? = some (b.thr c, k) ∧
        ((b.graph L).lab (b.evAfter (A ++ d :: B) e)).bind Lab.phaseKey? = some (b.thr c, k') := by
  have htag : ∀ q ∈ b.mlog L, q.1 < numThr (b.mlog L) := fun q hq => lt_nthr hq
  have hLd : L = A ++ d :: (B ++ e :: C) := by rw [hL]; simp
  have hme : (b.graph L).mem (b.evAfter (A ++ d :: B) e) := by
    have h := mem_evAfter (A := A ++ d :: B) (B := C) (n := numThr (b.mlog L))
      (by rw [← hL]; exact htag) he
    rwa [← hL] at h
  by_cases hde : d.1 = e.1
  · refine .inl (.inl (Graph.poStep_iff_union.mpr (.inl ⟨by simp [evAfter, hde], ?_, hme⟩)))
    simp only [evAfter]
    rw [← hde]
    exact labCount_lt_append (List.mem_cons_self ..) rfl hd
  · right
    refine ⟨hde, ?_⟩
    obtain ⟨c, k, hdc, hdk, hdl, hda⟩ := barEv_of hdb hd
    obtain ⟨c', k', hec, hek, hel, hea⟩ := barEv_of heb he
    have hdL : d ∈ L := by rw [hL]; simp
    have heL : e ∈ L := by rw [hL]; simp
    obtain ⟨t, htd, hte⟩ := dep_iff.mp hdep
    have hcc : c = c' := by
      rcases hda t htd with rfl | rfl <;> rcases hea _ hte with h | h
      · exact absurd h hde
      · exact absurd h (hB e heL c' hec d hdL).1
      · exact absurd h.symm (hB d hdL _ hdc e heL).1
      · exact h
    subst hcc
    have hld := lab_evAfter (A := A) (B := B ++ e :: C) (n := numThr (b.mlog L))
      (htag _ (List.mem_map.mpr ⟨d, hdL, rfl⟩)) hd
    have hle := lab_evAfter (A := A ++ d :: B) (B := C) (n := numThr (b.mlog L))
      (htag _ (List.mem_map.mpr ⟨e, heL, rfl⟩)) he
    rw [← hLd] at hld
    rw [← hL] at hle
    refine ⟨c, k, k', hdc, hec, hdk, hek, ?_, ?_⟩
    · show ((b.graphN L (numThr (b.mlog L))).lab _).bind _ = _
      rw [hld, hdl]
    · show ((b.graphN L (numThr (b.mlog L))).lab _).bind _ = _
      rw [hle, hel]

omit [DecidableEq X] in
/-- A barrier event is about the barrier it names. -/
theorem about_of_barOk {x : Ev E (Access X V b.AMd)} {c : Tid} (h : x.2.barOk? = some c) :
    about c x = true := by
  obtain ⟨i, pe⟩ := x
  cases pe <;> simp_all [PoolEv.barOk?, about, PoolEv.names]

omit [DecidableEq X] in
/-- A barrier or rendezvous event is about the object it names. -/
theorem about_of_objOk {x : Ev E (Access X V b.AMd)} {c : Tid} (h : x.2.objOk? = some c) :
    about c x = true := by
  obtain ⟨i, pe⟩ := x
  cases pe <;> simp_all [PoolEv.objOk?, about, PoolEv.names]

omit [DecidableEq X] in
/-- Two entries of a list, in order, are related by a pairwise relation of the list. -/
theorem pairwise_of_split {α : Type} {R : α → α → Prop} {L A B C : List α} {d e : α}
    (hP : L.Pairwise R) (hL : L = A ++ d :: B ++ e :: C) : R d e := by
  rw [hL, List.append_assoc, List.pairwise_append] at hP
  exact List.rel_of_pairwise_cons hP.2.1 (by simp)

omit [DecidableEq X] in
/-- **With no labelled entry kept for another reason, a kept pair is a pair of barrier entries**:
the pair is kept as two barrier events, or for an entry whose order the graph does not give
(`PoolEv.logKept`), which no labelled entry is. -/
theorem isBar_of_kept {L : List (Ev E (Access X V b.AMd))} {d e : Ev E (Access X V b.AMd)}
    (hK : ∀ x ∈ L, (b.lab x).isSome → x.2.logKept = false) (hdL : d ∈ L) (heL : e ∈ L)
    (hd : (b.lab d).isSome) (he : (b.lab e).isSome)
    (hk : d.2.isBarOrRdv = true ∧ e.2.isBarOrRdv = true ∨ d.2.logKept = true ∨ e.2.logKept = true) :
    d.2.isBarOrRdv = true ∧ e.2.isBarOrRdv = true := by
  rcases hk with h | h | h
  · exact h
  · rw [hK d hdL hd] at h; cases h
  · rw [hK e heL he] at h; cases h

/-- **`po ∪ rf ∪ KeptLog` is acyclic** for a log whose graph is well formed and has no `po ∪ rf`
cycle, whose barrier events follow the phases (`Graph.BarChain`: no drop and no arrival that
synchronises with nothing, an arrival followed in its thread by its leave, a thread arriving at a
phase after the first only once it has left the one before), whose barriers are no thread
(`BarApart`), whose barrier events are logged in phase order (`PhaseSorted`), and whose labelled
entries are kept in log order only as barrier events (no detach, failed join or spawn that orders
nothing, `PoolEv.logKept`), so that every kept pair is a pair of barrier events. Each such step is a
step of program order, or is absorbed by the steps around it (`Graph.BarChain.absorbs`): an arrival
before another at its phase reaches every step out of the later one, which leads to a leave of the
phase; a leave before another leave or an arrival at a later phase is reached from every step into
it, which comes from an arrival at the phase. So a cycle with such steps gives one of `po ∪ rf`
(`acyclic_union_absorb`). Each hypothesis is needed: a drop after an arrival, an arrival with no
part in the phase before and a spawn that orders nothing (`FVM.Tests.Memory.Binding.RunPo`,
`logDS`, `logF`, `logAg`), and a leave logged after another thread's arrival at the next phase
(`logLA`, in this module's tests) each close a cycle on a log whose graph has none, consistent as a
whole but for the spawn's, which the causal axiom rejects. -/
theorem acyclic_keptLog {L : List (Ev E (Access X V b.AMd))} (hW : (b.graph L).Wf)
    (hac : ∀ a, ¬ Relation.TransGen (b.graph L).porfStep a a) (hG : (b.graph L).BarChain)
    (hB : BarApart L) (hP : PhaseSorted L)
    (hK : ∀ x ∈ L, (b.lab x).isSome → x.2.logKept = false) :
    Acyclic (fun a c => ((b.graph L).porfStep a c ∨ b.KeptLog L a c) ∧ (b.graph L).mem a ∧
      (b.graph L).mem c) := by
  have mem2 : ∀ {A B C : List (Ev E (Access X V b.AMd))} {d e : Ev E (Access X V b.AMd)},
      L = A ++ d :: B ++ e :: C → d ∈ L ∧ e ∈ L := fun hL => ⟨by rw [hL]; simp, by rw [hL]; simp⟩
  have key : ∀ a, ¬ Relation.TransGen
      (fun x y => (b.graph L).porfStep x y ∨ b.KeptLog L x y) a a := by
    refine acyclic_union_absorb hac ?_ ?_ ?_
    · rintro a ⟨A, d, B, e, C, hL, -, -, hd, he, rfl, hc⟩
      have := evAfter_pos (L := L) (A := A) (B := B ++ e :: C) (A' := A ++ d :: B) (B' := C)
        (by rw [hL]; simp) hL hd he hc
      simp at this
    · rintro u v ⟨A, d, B, e, C, hL, hk, hdep, hd, he, rfl, rfl⟩
      obtain ⟨hdb, heb⟩ := isBar_of_kept hK (mem2 hL).1 (mem2 hL).2 hd he hk
      rcases keptLog_bar_cases hB hL hdb heb hdep hd he with
        h | ⟨-, c, k, k', -, -, hdk, hek, hu, hv⟩
      · exact .inl (.single h)
      · exact hG.absorbs hW hu hv (pairwise_of_split hP hL c k k' hdk hek)
    · rintro u v w ⟨A₁, d, B₁, e, C₁, hL₁, hk₁, hde, hd, he, rfl, hv⟩
        ⟨A₂, e', B₂, f, C₂, hL₂, hk₂, hef, he', hf, hv', rfl⟩
      have hL₂' : L = A₂ ++ e' :: (B₂ ++ f :: C₂) := by rw [hL₂]; simp
      have hpos := evAfter_pos hL₁ hL₂' he he' (hv.symm.trans hv')
      obtain ⟨hA, hrest⟩ := List.append_inj (hL₁.symm.trans hL₂') hpos
      obtain ⟨rfl, -⟩ := List.cons.inj hrest
      subst hA
      obtain ⟨hdb, heb⟩ := isBar_of_kept hK (mem2 hL₁).1 (mem2 hL₁).2 hd he hk₁
      obtain ⟨-, hfb⟩ := isBar_of_kept hK (mem2 hL₂).1 (mem2 hL₂).2 he hf hk₂
      rcases keptLog_bar_cases hB hL₁ hdb heb hde hd he with
        h1 | ⟨-, c, -, -, hdc, hec, -, -, -, -⟩
      · exact .inr (.inl (.single (hv ▸ h1)))
      · rcases keptLog_bar_cases hB hL₂ heb hfb hef he hf with
          h2 | ⟨-, c', -, -, hec', hfc, -, -, -, -⟩
        · exact .inr (.inr (.single (hv' ▸ h2)))
        · rw [hec] at hec'
          cases hec'
          refine .inl ⟨A₁, d, B₁ ++ e :: B₂, f, C₂, by rw [hL₂]; simp, .inl ⟨hdb, hfb⟩,
            dep_iff.mpr ⟨c, about_of_objOk hdc, about_of_objOk hfc⟩, hd, hf, rfl, by simp⟩
  intro a h
  exact key a (transGen_mono (fun x y h => h.1) h)

/-- **`po ∪ rf ∪ cau ∪ KeptBar` is acyclic** for a log whose graph is well formed and has no
`po ∪ rf ∪ cau` cycle, whose barrier events follow the phases (`Graph.BarChain`), whose barriers
are no thread (`BarApart`) and whose barrier events are logged in phase order (`PhaseSorted`):
`acyclic_keptLog` for the order the bridges along facets keep (`KeptBar`, the barrier pairs only),
with no condition on the other labelled entries. A detach, a failed join or a spawn that orders
nothing is then on no kept pair: its pairs are causal edges, about no common facet, or edges into
the log's last failed join (`Binding.commonPoFB_of_shape`). Each kept step is a step of program
order, or is absorbed along `po ∪ rf ∪ cau` (`Graph.BarChain.absorbsC`): the causal edges into a
leave come from a spawn that orders nothing of its thread, which reaches the thread's arrival, and
none leaves a synchronising arrival. An arrival that synchronises with nothing stays excluded
(`Graph.BarChain.noUnsync`): kept after another arrival at its phase, it reaches only the leaves of
the phase by its causal edge, not its own thread's next event, and a log consistent as a whole
closes a cycle through it (`logUA`, in this module's tests). -/
theorem acyclic_keptBar {L : List (Ev E (Access X V b.AMd))} (hW : (b.graph L).Wf)
    (hac : ∀ a, ¬ Relation.TransGen (b.graph L).porfcStep a a) (hG : (b.graph L).BarChain)
    (hB : BarApart L) (hP : PhaseSorted L) :
    Acyclic (fun a c => ((b.graph L).porfcStep a c ∨ b.KeptBar L a c) ∧ (b.graph L).mem a ∧
      (b.graph L).mem c) := by
  have key : ∀ a, ¬ Relation.TransGen
      (fun x y => (b.graph L).porfcStep x y ∨ b.KeptBar L x y) a a := by
    refine acyclic_union_absorb hac ?_ ?_ ?_
    · rintro a ⟨A, d, B, e, C, hL, -, -, -, hd, he, rfl, hc⟩
      have := evAfter_pos (L := L) (A := A) (B := B ++ e :: C) (A' := A ++ d :: B) (B' := C)
        (by rw [hL]; simp) hL hd he hc
      simp at this
    · rintro u v ⟨A, d, B, e, C, hL, hdb, heb, hdep, hd, he, rfl, rfl⟩
      rcases keptLog_bar_cases hB hL hdb heb hdep hd he with
        h | ⟨-, c, k, k', -, -, hdk, hek, hu, hv⟩
      · exact .inl (.single (.inl h))
      · exact hG.absorbsC hW hu hv (pairwise_of_split hP hL c k k' hdk hek)
    · rintro u v w ⟨A₁, d, B₁, e, C₁, hL₁, hdb, heb, hde, hd, he, rfl, hv⟩
        ⟨A₂, e', B₂, f, C₂, hL₂, -, hfb, hef, he', hf, hv', rfl⟩
      have hL₂' : L = A₂ ++ e' :: (B₂ ++ f :: C₂) := by rw [hL₂]; simp
      have hpos := evAfter_pos hL₁ hL₂' he he' (hv.symm.trans hv')
      obtain ⟨hA, hrest⟩ := List.append_inj (hL₁.symm.trans hL₂') hpos
      obtain ⟨rfl, -⟩ := List.cons.inj hrest
      subst hA
      rcases keptLog_bar_cases hB hL₁ hdb heb hde hd he with
        h1 | ⟨-, c, -, -, hdc, hec, -, -, -, -⟩
      · exact .inr (.inl (.single (hv ▸ .inl h1)))
      · rcases keptLog_bar_cases hB hL₂ heb hfb hef he hf with
          h2 | ⟨-, c', -, -, hec', hfc, -, -, -, -⟩
        · exact .inr (.inr (.single (hv' ▸ .inl h2)))
        · rw [hec] at hec'
          cases hec'
          exact .inl ⟨A₁, d, B₁ ++ e :: B₂, f, C₂, by rw [hL₂]; simp, hdb, hfb,
            dep_iff.mpr ⟨c, about_of_objOk hdc, about_of_objOk hfc⟩, hd, hf, rfl, by simp⟩
  intro a h
  exact key a (transGen_mono (fun x y h => h.1) h)

variable (b) in
/-- **The barrier pairs of the log order but an arrival's pair with a later arrival that
synchronises with nothing at its phase** (`Lab.UnsyncPair`): the order the bridges along facets
would keep among the barrier pairs (`KeptBar`) if such pairs could be swapped. They commute in the pool
when they name one count (`PoolEv.BarIndep`); the graph's labels do not carry the count, so the
pairs left out also include ones that do not commute (`logUAc`, in this module's tests), and a
bridge keeping only these needs the log to say that each unsynchronised arrival names its phase's
count. -/
def KeptBarU (L : List (Ev E (Access X V b.AMd))) : Rel := fun a c =>
  b.KeptBar L a c ∧ ¬ Lab.UnsyncPair ((b.graph L).lab a) ((b.graph L).lab c)

/-- **`po ∪ rf ∪ cau ∪ KeptBarU` is acyclic, arrivals that synchronise with nothing included**,
for a log whose graph is well formed and has no `po ∪ rf ∪ cau` cycle, whose barrier events follow
the phases with such arrivals allowed (`Graph.BarChainUnsync`: one at a phase after the first
follows its thread's leave of the phase before), whose barriers are no thread (`BarApart`) and whose
barrier events are logged in phase order (`PhaseSorted`): `acyclic_keptBar` without `noUnsync`, for
the barrier pairs but those from an arrival to a later arrival that synchronises with nothing at its
phase (`KeptBarU`). Each kept step is a step of program order, or is absorbed along
`po ∪ rf ∪ cau` (`Graph.BarChainUnsync.absorbsU`); two kept steps in a row make one, since an event
between an arrival and a later unsynchronised arrival at its phase is an arrival at that phase
(`Lab.UnsyncPair.mid`). The chain condition is needed: an unsynchronised arrival at the next phase
by a thread that did not leave the phase before closes a cycle with the arrival that completed it
(`logUA1`, in this module's tests). -/
theorem acyclic_keptBarU {L : List (Ev E (Access X V b.AMd))} (hW : (b.graph L).Wf)
    (hac : ∀ a, ¬ Relation.TransGen (b.graph L).porfcStep a a) (hG : (b.graph L).BarChainUnsync)
    (hB : BarApart L) (hP : PhaseSorted L) :
    Acyclic (fun a c => ((b.graph L).porfcStep a c ∨ b.KeptBarU L a c) ∧ (b.graph L).mem a ∧
      (b.graph L).mem c) := by
  have key : ∀ a, ¬ Relation.TransGen
      (fun x y => (b.graph L).porfcStep x y ∨ b.KeptBarU L x y) a a := by
    refine acyclic_union_absorb hac ?_ ?_ ?_
    · rintro a ⟨⟨A, d, B, e, C, hL, -, -, -, hd, he, rfl, hc⟩, -⟩
      have := evAfter_pos (L := L) (A := A) (B := B ++ e :: C) (A' := A ++ d :: B) (B' := C)
        (by rw [hL]; simp) hL hd he hc
      simp at this
    · rintro u v ⟨⟨A, d, B, e, C, hL, hdb, heb, hdep, hd, he, rfl, rfl⟩, hnu⟩
      rcases keptLog_bar_cases hB hL hdb heb hdep hd he with
        h | ⟨-, c, k, k', -, -, hdk, hek, hu, hv⟩
      · exact .inl (.single (.inl h))
      · exact hG.absorbsU hW hu hv (pairwise_of_split hP hL c k k' hdk hek) hnu
    · rintro u v w ⟨⟨A₁, d, B₁, e, C₁, hL₁, hdb, heb, hde, hd, he, rfl, hv⟩, -⟩
        ⟨⟨A₂, e', B₂, f, C₂, hL₂, -, hfb, hef, he', hf, hv', rfl⟩, hnu₂⟩
      have hL₂' : L = A₂ ++ e' :: (B₂ ++ f :: C₂) := by rw [hL₂]; simp
      have hpos := evAfter_pos hL₁ hL₂' he he' (hv.symm.trans hv')
      obtain ⟨hA, hrest⟩ := List.append_inj (hL₁.symm.trans hL₂') hpos
      obtain ⟨rfl, -⟩ := List.cons.inj hrest
      subst hA
      rcases keptLog_bar_cases hB hL₁ hdb heb hde hd he with
        h1 | ⟨-, c, k₁, k₂, hdc, hec, hdk, hek, hku, hkv⟩
      · exact .inr (.inl (.single (hv ▸ .inl h1)))
      · rcases keptLog_bar_cases hB hL₂ heb hfb hef he hf with
          h2 | ⟨-, c', k₃, k₄, hec', hfc, hek', hfk, hkv', hkw⟩
        · exact .inr (.inr (.single (hv' ▸ .inl h2)))
        · rw [hec] at hec'
          cases hec'
          rw [hek] at hek'
          cases hek'
          refine .inl ⟨⟨A₁, d, B₁ ++ e :: B₂, f, C₂, by rw [hL₂]; simp, hdb, hfb,
            dep_iff.mpr ⟨c, about_of_objOk hdc, about_of_objOk hfc⟩, hd, hf, rfl, by simp⟩, ?_⟩
          intro hp
          rw [← hv] at hkv'
          exact hnu₂ (Lab.UnsyncPair.mid hku hkv' hkw
            (pairwise_of_split hP hL₁ c k₁ k₂ hdk hek)
            (pairwise_of_split hP hL₂ c k₂ k₄ hek hfk)
            (fun b' n kd => hG.noDrop _ b' n kd) hp)
  intro a h
  exact key a (transGen_mono (fun x y h => h.1) h)

/-- **`po ∪ rf ∪ KeptLog ∪ UnlabLog` is acyclic** (the relation of the bridges for logs that create
barriers, `prefixReachable_wholeB_bar_fresh`) under `acyclic_keptLog`'s conditions, when each
creation's order is one of `po ∪ rf ∪ KeptLog`: every step of the order across an unlabelled
entry (`UnlabLog`) is a path of `po ∪ rf ∪ KeptLog`, as when the creator creates the barrier's
users after creating it. Without it a cycle may close (`not_acyclic_logNG`, in this module's
tests). -/
theorem acyclic_keptLog_unlabLog {L : List (Ev E (Access X V b.AMd))} (hW : (b.graph L).Wf)
    (hac : ∀ a, ¬ Relation.TransGen (b.graph L).porfStep a a) (hG : (b.graph L).BarChain)
    (hB : BarApart L) (hP : PhaseSorted L)
    (hK : ∀ x ∈ L, (b.lab x).isSome → x.2.logKept = false)
    (hU : ∀ a c, b.UnlabLog L a c →
      Relation.TransGen (fun x y => (b.graph L).porfStep x y ∨ b.KeptLog L x y) a c) :
    Acyclic (fun a c => ((b.graph L).porfStep a c ∨ b.KeptLog L a c ∨ b.UnlabLog L a c) ∧
      (b.graph L).mem a ∧ (b.graph L).mem c) := by
  have h1 := acyclic_keptLog hW hac hG hB hP hK
  have h2 : ∀ a, ¬ Relation.TransGen
      (fun x y => (b.graph L).porfStep x y ∨ b.KeptLog L x y) a a := by
    intro a h
    -- every step of the union is between events of the graph
    have hmem : ∀ x y, ((b.graph L).porfStep x y ∨ b.KeptLog L x y) →
        (b.graph L).mem x ∧ (b.graph L).mem y := by
      rintro x y (h | ⟨A, d, B', e, C, hL, -, -, hd, he, rfl, rfl⟩)
      · exact Graph.mem_of_porfStep hW h
      · have htag : ∀ q ∈ b.mlog L, q.1 < numThr (b.mlog L) := fun q hq => lt_nthr hq
        have hLd : L = A ++ d :: (B' ++ e :: C) := by rw [hL]; simp
        refine ⟨?_, ?_⟩
        · have h := mem_evAfter (A := A) (B := B' ++ e :: C) (n := numThr (b.mlog L))
            (by rw [← hLd]; exact htag) hd
          rwa [← hLd] at h
        · have h := mem_evAfter (A := A ++ d :: B') (B := C) (n := numThr (b.mlog L))
            (by rw [← hL]; exact htag) he
          rwa [← hL] at h
    exact h1 a (transGen_mono (fun x y h => ⟨h, hmem x y h⟩) h)
  intro a h
  have h3 := acyclic_union_of_sub h2 hU a
  exact h3 (transGen_mono (fun x y h => h.1.elim (fun h => .inl (.inl h))
    (fun h => h.elim (fun h => .inl (.inr h)) .inr)) h)
end Binding

end FVM.Memory.Binding
