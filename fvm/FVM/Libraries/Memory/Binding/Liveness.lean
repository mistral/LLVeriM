import FVM.Libraries.Memory.Binding.Basic
import FVM.Libraries.Concurrency.Graph.Lin
import FVM.Libraries.Concurrency.Graph.Prefix

/-!
# Block liveness judged on the graph: address reuse, checked on every prefix

An instance whose blocks are allocated, ended and reused at run time records their liveness in
its log, as ordinary accesses: each block has a **lifetime byte** (alive or dead) and an **end
byte** (live or gone), written by what starts and ends its lifetime and by what frees it, and an
allocation is marked by an event carrying the block. Whether two blocks may hold the same
addresses at once is then a property of the run's graph, judged beside the memory model and
intersected with it, not a check of the step that draws the address: a step that reads only
through requests cannot see which blocks are alive.

**The view** (`LiveView`): which labels mark a block's allocation, which locations are a block's
liveness bytes, what a value written there means (on: alive, live; off: dead, gone), each block's
initial liveness and its address range (`Span`). The instance supplies it; nothing here names a
language.

**The order** (`Graph.AddrOk`, `Graph.AddrOkByC`). The liveness events of a graph are its allocation
markers and its writes of liveness bytes. `AddrOk` asks for a strict total order on them, a list,
along which, whenever an event makes a block alive (its marker, or a write that turns one of its
bytes on), no other block alive then overlaps it, unless both are managed blocks of the reuse rule
(`Graph.KeepsApart`, `Graph.ApartAlong`). A block is alive from its marker while both its bytes are
on (`Graph.aliveAfter`). With `R := po ∪ rf ∪ co_L ∪ fr_L` (`Graph.LiveStep`: program order,
reads-from, and coherence and from-reads between accesses of liveness bytes), the order extends:
* `R⁺` between the strongly connected parts of `R`: `a` before `c` when `R⁺ a c` and not `R⁺ c a`,
  unless `a` is open, that is, a dangling read reaches it (`Graph.Open`, *Dangling reads* below);
* `(hb ∪ co_L ∪ fr_L)⁺` everywhere (`Graph.LocHb`), `hb` the model's happens-before
  (`SplitModel.hb`), which orders the liveness events inside a part.

`R` is in the order so that the order is that of an interleaving, which the bridge's re-ordering
follows (`Binding.reorder_wholeB_via`); `rf` is in `R` for that reason, not for a reuse rule, which
may read reads-from itself. `co_L` and `fr_L` are in it so that a liveness read comes before the
write that overwrites the value it read: without them, a thread that saw a block alive after
another block's allocation could still have the first block's end ordered before that allocation.
`fr_L` needs the read to name a source (`Graph.fr`): a read of the initial value names none and has
no `fr` edge, so only `hb` orders it before a later write, as a race rule does for such a read that
does not race with the write (the read would otherwise see the write).

A cycle of `R` through a liveness event does not refute `AddrOk`: a model with load buffering
(coherence-only) accepts such cycles, a call with a stack slot on one of them included, and
dropping those runs would drop the undefined behaviour they carry. Inside a cycle only
`hb ∪ co_L ∪ fr_L` orders. On a graph with no cycle of `R` through a liveness event and no dangling
read the order is the one extending `R⁺` (`Graph.AddrOkBy`, `Graph.addrOkByC_iff_of_noCycle`), the
form the bridge carries over a re-ordering. A cycle of `hb ∪ co_L ∪ fr_L` through a liveness event
refutes `AddrOk` (`Graph.AddrOk.not_cycle`); without the race rule, RC11 accepts such a cycle
through two liveness writes (store buffering on two lifetime bytes), and so drops that run. The
judgement reads the judged graph, not a revaluation of its racing reads, whose invented sources
would close such cycles.

**Managed blocks and the reuse rule** (`ReuseRule`). A runtime that hands out storage (an
allocator) reuses it under its own protocol, which a rule supplied beside the view judges: the rule
names the blocks it manages (`ReuseRule.managed`), and the order exempts two of them from its
check, so a managed block's reuse adds no race. The exemption is the rule's, so a block is exempt
only where a rule judges it: a rule that manages blocks owes their reuse a judgement, and the order
judges every other pair. The rule is a judgement of graphs that survives a prefix keeping the
sources of its reads (`ReuseRule.restrict`) and reads the labels, reads-from and coherence only
(`ReuseRule.congr`): the two facts the bridge needs to carry it over a re-ordering. A language with
no managed block takes `ReuseRule.accept`, which manages no block and so exempts nothing. The rule
of C and C++, the allocator's synchronisation (C11 7.22.3p2, C++ [new.delete.dataraces]/1), is a
runtime library's.

**On every prefix** (`Binding.everyPrefix`, `Binding.addrOk`). `AddrOk` is not monotone in the log:
removing an end can break it. The judgement checks the order and the rule's judgement on the graph
of every prefix of the log, with the model's happens-before on that graph, so it is prefix-closed by
definition (`Binding.everyPrefix_prefixClosed`) and the Core's coincidences of the post-UB rules
apply to a model intersected with it. Of a log whose last move is judged filtered (`notWrite`,
`notAccess`), the prefixes before that move are those of the unfiltered log
(`Binding.everyPrefix_append_iff`): only the prefixes that end inside the last move are judged
again.

**Dangling reads** (`Graph.Dangles`, `Graph.Open`). The graph of a prefix may hold a read logged
before the write it reads from: its named source is not an event of the prefix's graph. That
write, once logged, may close a cycle of `R` through the events the read reaches, inside which
`R⁺` does not order, and may add the happens-before edges that order a pair there (a release
sequence continued by an update not yet logged). A constraint of `R⁺` from such an event would then
bind on the prefix and not on the whole graph. It can reject every interleaving of a run whose
whole graph keeps the blocks apart: a stack slot reused inside a load-buffering cycle, or after an
end that happens before the reuse through such a release sequence, where every log has a prefix
that shows one half of a cycle and not the other. So `R⁺` orders only from events that are not
open, and `hb ∪ co_L ∪ fr_L` still orders everywhere. The clause only drops constraints, so it
rejects no log that the order without it accepts. Without a dangling read no event is open and the
order is the one without the clause: on every well-formed graph (`Graph.not_dangles_of_wf`), the
whole graph of a run consistent as a whole among them, and on every prefix of an in-order log, in
which each read follows its source. That the clause keeps every run whose whole graph has the order
is not proved.

**Infinite runs.** A run that does not end is judged on its finite prefixes
(`Binding.everyPrefix_inf_iff`), and there the clause has a gap. In a run with an endless chain of
reads from writes logged later, every finite prefix holds a dangling read; a marker the chain
reaches stays open on every prefix, so an `R⁺` constraint from it never binds, and the judgement
can accept a genuine overlap that the order on the whole run rejects. That is an over-report; no
report of undefined behaviour reads a run that does not end, since the reports judge the finite log
of a run with a fault (`PostUB.Reports`, `ReportsJ`). Judging such a run on its whole graph instead would
not be decidable.

**Facts.** A renaming of events that keeps labels and the order's edges keeps the order along `R`
(`Graph.AddrOkR.of_rename`). On a finite graph, the order is decidable when coherence and `hb` are
(`Graph.decAddrOk`; with a decided rule, `Graph.decLiveOk`), and so is the absence of a cycle of `R`
through a liveness event (`Graph.decNoLiveCycle`), through a decision of `TransGen` on a finite
carrier (`FinReach.transGen_iff`) and the permutations of a list (`FinReach.mem_perms_of_perm`); the
graph of a binding's log has decidable coherence when its keys' order is decidable
(`Binding.decCo`). The decision of `TransGen` computes each round of reaching once, from the
previous one (`FinReach.reachStep`), so a query is polynomial in the carrier, and `Graph.decAddrOk`
computes each closure once per graph, as reach lists that every query looks up (`FinReach.reachTbl`,
`FinReach.decTransGenOf`). The search over the permutations of the liveness events stays factorial
in their number.
-/

namespace FVM.Memory.Binding

open FVM FVM.Concurrency
/-! ## Reachability and permutations on a finite carrier -/

namespace FinReach

variable {α : Type} [DecidableEq α]

/-- **A list without duplicates with the members of `l`.** -/
def dedup : List α → List α
  | [] => []
  | a :: l => if a ∈ dedup l then dedup l else a :: dedup l

theorem mem_dedup : ∀ {l : List α} {x : α}, x ∈ dedup l ↔ x ∈ l
  | [], _ => by simp [dedup]
  | a :: l, x => by
    unfold dedup
    split
    · rename_i h
      rw [mem_dedup, List.mem_cons]
      exact ⟨.inr, fun h' => h'.elim (fun e => e ▸ mem_dedup.mp h) id⟩
    · rw [List.mem_cons, mem_dedup, List.mem_cons]

theorem nodup_dedup : ∀ l : List α, (dedup l).Nodup
  | [] => .nil
  | a :: l => by
    unfold dedup
    split
    · exact nodup_dedup l
    · rename_i h
      exact List.nodup_cons.mpr ⟨h, nodup_dedup l⟩

/-- **The lists made by inserting `a` at each position of a list.** -/
def insertions (a : α) : List α → List (List α)
  | [] => [[a]]
  | b :: l => (a :: b :: l) :: (insertions a l).map (b :: ·)

omit [DecidableEq α] in
theorem mem_insertions (a : α) : ∀ xs ys : List α, xs ++ a :: ys ∈ insertions a (xs ++ ys)
  | [], [] => by simp [insertions]
  | [], _ :: _ => by simp [insertions]
  | x :: xs, ys => by
    simp only [List.cons_append, insertions, List.mem_cons, List.mem_map]
    exact .inr ⟨_, mem_insertions a xs ys, rfl⟩

/-- **The permutations of a list.** -/
def perms : List α → List (List α)
  | [] => [[]]
  | a :: l => (perms l).flatMap (insertions a)

omit [DecidableEq α] in
/-- **Every permutation of `S` is listed by `perms S`.** -/
theorem mem_perms_of_perm : ∀ (S : List α) {l : List α}, l.Perm S → l ∈ perms S
  | [], l, h => by rw [List.perm_nil.mp h]; simp [perms]
  | a :: S, l, h => by
    have ha : a ∈ l := h.mem_iff.mpr (by simp)
    obtain ⟨xs, ys, rfl⟩ := List.append_of_mem ha
    have h' : (xs ++ ys).Perm S := (List.perm_middle.symm.trans h).cons_inv
    simp only [perms, List.mem_flatMap]
    exact ⟨xs ++ ys, mem_perms_of_perm S h', mem_insertions a xs ys⟩

variable (S : List α) (r : α → α → Bool)

/-- **One round of reaching**: the elements of `S` in `s` or one step of `r` from it. The list `s`
is an argument, so a round computes the previous one once. -/
def reachStep (s : List α) : List α := S.filter fun c => decide (c ∈ s) || s.any fun x => r x c

/-- **The elements of `S` reached from `a` in at most `k + 1` steps of `r`.** Each round is
computed once and passed to the next (`reachStep`), so a query costs a number of steps polynomial in
`|S|`; computing the previous round inside the filter's predicate would compute it again for each
element of `S`, a cost exponential in `|S|`. -/
def reachSet (a : α) : Nat → List α
  | 0 => S.filter (r a)
  | k + 1 => reachStep S r (reachSet a k)

variable {S r}

theorem mem_reachSet_zero {a c : α} : c ∈ reachSet S r a 0 ↔ c ∈ S ∧ r a c = true := by
  simp [reachSet]

theorem mem_reachSet_succ {a c : α} {k : Nat} :
    c ∈ reachSet S r a (k + 1) ↔
      c ∈ S ∧ (c ∈ reachSet S r a k ∨ ∃ x ∈ reachSet S r a k, r x c = true) := by
  simp [reachSet, reachStep]

theorem mem_of_reachSet {a c : α} : ∀ {k : Nat}, c ∈ reachSet S r a k → c ∈ S
  | 0, h => (mem_reachSet_zero.mp h).1
  | _ + 1, h => (mem_reachSet_succ.mp h).1

theorem reachSet_sound {a : α} : ∀ {k : Nat} {c : α}, c ∈ reachSet S r a k →
    Relation.TransGen (fun x y => r x y = true) a c
  | 0, _, h => .single (mem_reachSet_zero.mp h).2
  | _ + 1, _, h => by
    rcases (mem_reachSet_succ.mp h).2 with h | ⟨x, hx, hxc⟩
    · exact reachSet_sound h
    · exact .tail (reachSet_sound hx) hxc

theorem reachSet_succ_of {a c : α} {k : Nat} (h : c ∈ reachSet S r a k) :
    c ∈ reachSet S r a (k + 1) :=
  mem_reachSet_succ.mpr ⟨mem_of_reachSet h, .inl h⟩

theorem reachSet_mono {a c : α} {k k' : Nat} (hk : k ≤ k') (h : c ∈ reachSet S r a k) :
    c ∈ reachSet S r a k' := by
  induction hk with
  | refl => exact h
  | step _ ih => exact reachSet_succ_of ih

theorem exists_reachSet (hS : ∀ x y, r x y = true → y ∈ S) {a c : α}
    (h : Relation.TransGen (fun x y => r x y = true) a c) : ∃ k, c ∈ reachSet S r a k := by
  induction h with
  | single h => exact ⟨0, mem_reachSet_zero.mpr ⟨hS _ _ h, h⟩⟩
  | tail _ hbc ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, mem_reachSet_succ.mpr ⟨hS _ _ hbc, .inr ⟨_, hk, hbc⟩⟩⟩

/-- **Step `k + 1` reaches nothing new.** -/
def Stable (a : α) (k : Nat) : Prop := ∀ x, x ∈ reachSet S r a (k + 1) → x ∈ reachSet S r a k

theorem reachSet_stable {a : α} {k : Nat} (hs : Stable (S := S) (r := r) a k) :
    ∀ m c, c ∈ reachSet S r a (k + m) ↔ c ∈ reachSet S r a k
  | 0, _ => Iff.rfl
  | m + 1, c => by
    have ih := reachSet_stable hs m
    show c ∈ reachSet S r a (k + m + 1) ↔ _
    rw [mem_reachSet_succ]
    simp only [ih]
    rw [← mem_reachSet_succ]
    exact ⟨hs c, reachSet_succ_of⟩

omit [DecidableEq α] in
theorem length_filter_le_of {p q : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = true → q x = true) → (l.filter p).length ≤ (l.filter q).length
  | [], _ => Nat.le_refl _
  | y :: l, h => by
    have ih := length_filter_le_of (l := l) fun x hx => h x (List.mem_cons_of_mem _ hx)
    cases hp : p y <;> cases hq : q y <;> simp [hp, hq] <;> try omega
    exact absurd (h y (by simp) hp) (by simp [hq])

omit [DecidableEq α] in
theorem length_filter_lt_of {p q : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = true → q x = true) → (∃ x ∈ l, q x = true ∧ p x = false) →
      (l.filter p).length < (l.filter q).length
  | [], _, ⟨_, hx, _⟩ => absurd hx List.not_mem_nil
  | y :: l, h, ⟨x, hx, hqx, hpx⟩ => by
    have hle := length_filter_le_of (l := l) fun x hx => h x (List.mem_cons_of_mem _ hx)
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [hqx, hpx]; omega
    · have ih := length_filter_lt_of (l := l) (fun x hx => h x (List.mem_cons_of_mem _ hx))
        ⟨x, hx, hqx, hpx⟩
      cases hp : p y <;> cases hq : q y <;> simp [hp, hq] <;> try omega
      exact absurd (h y (by simp) hp) (by simp [hq])

/-- The number of elements of `S` reached in at most `k + 1` steps. -/
def count (S : List α) (r : α → α → Bool) (a : α) (k : Nat) : Nat :=
  (S.filter fun x => decide (x ∈ reachSet S r a k)).length

theorem count_lt {a : α} {k : Nat} (hn : ¬ Stable (S := S) (r := r) a k) :
    count S r a k < count S r a (k + 1) := by
  have : ∃ x ∈ S, x ∈ reachSet S r a (k + 1) ∧ x ∉ reachSet S r a k :=
    Classical.byContradiction fun h' => hn fun x hx =>
      Classical.byContradiction fun hk => h' ⟨x, mem_of_reachSet hx, hx, hk⟩
  obtain ⟨x, hxS, hx1, hx0⟩ := this
  exact length_filter_lt_of (fun y _ hy => decide_eq_true (reachSet_succ_of (of_decide_eq_true hy)))
    ⟨x, hxS, decide_eq_true hx1, decide_eq_false hx0⟩

theorem le_count {a : α} : ∀ k, (∀ j < k, ¬ Stable (S := S) (r := r) a j) → k ≤ count S r a k
  | 0, _ => Nat.zero_le _
  | k + 1, h =>
    Nat.lt_of_le_of_lt (le_count k fun j hj => h j (by omega)) (count_lt (h k (by omega)))

theorem exists_stable (a : α) : ∃ j ≤ S.length, Stable (S := S) (r := r) a j := by
  refine Classical.byContradiction fun h => ?_
  have h1 := le_count (S := S) (r := r) (a := a) (S.length + 1)
    fun j hj hs => h ⟨j, by omega, hs⟩
  have h2 : count S r a (S.length + 1) ≤ S.length := List.length_filter_le _ _
  omega

/-- **`TransGen` on a finite carrier is reaching in `|S|` rounds**, for a relation whose edges end
in `S`. -/
theorem transGen_iff (hS : ∀ x y, r x y = true → y ∈ S) {a c : α} :
    Relation.TransGen (fun x y => r x y = true) a c ↔ c ∈ reachSet S r a S.length := by
  refine ⟨fun h => ?_, reachSet_sound⟩
  obtain ⟨k, hk⟩ := exists_reachSet hS h
  obtain ⟨j, hj, hs⟩ := exists_stable (S := S) (r := r) a
  by_cases hkl : k ≤ S.length
  · exact reachSet_mono hkl hk
  · have e := reachSet_stable hs (k - j) c
    rw [Nat.add_sub_cancel' (by omega)] at e
    exact reachSet_mono hj (e.mp hk)

/-- **`TransGen` of a decidable relation whose edges end in a finite list is decidable.** -/
def decTransGen {R : α → α → Prop} [DecidableRel R] (S : List α) (hS : ∀ x y, R x y → y ∈ S)
    (a c : α) : Decidable (Relation.TransGen R a c) :=
  decidable_of_iff (c ∈ reachSet S (fun x y => decide (R x y)) a S.length) (by
    rw [← transGen_iff (fun x y h => hS x y (of_decide_eq_true h))]
    simp only [decide_eq_true_eq])

/-- **The reach list of each element of `S`**, computed once and looked up. -/
def reachTbl (S : List α) (r : α → α → Bool) : List (α × List α) :=
  S.map fun x => (x, reachSet S r x S.length)

/-- **`TransGen` on a finite carrier is a look-up in the reach lists**, for a relation whose edges
start and end in `S`. -/
theorem transGen_iff_tbl (hS : ∀ x y, r x y = true → y ∈ S) (hS' : ∀ x y, r x y = true → x ∈ S)
    {a c : α} : Relation.TransGen (fun x y => r x y = true) a c ↔
      ∃ p ∈ reachTbl S r, p.1 = a ∧ c ∈ p.2 := by
  unfold reachTbl
  constructor
  · intro h
    have ha : a ∈ S := by
      induction h with
      | single h => exact hS' _ _ h
      | tail _ _ ih => exact ih
    exact ⟨(a, reachSet S r a S.length), List.mem_map.mpr ⟨a, ha, rfl⟩, rfl, (transGen_iff hS).mp h⟩
  · rintro ⟨p, hp, rfl, hc⟩
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hp
    exact (transGen_iff hS).mpr hc

/-- **`TransGen` decided by a look-up in reach lists `tbl` computed once** (`reachTbl`), for a
decidable relation whose edges start and end in a finite list: a search decides many pairs of one
graph, and each looks its source's list up instead of searching again. -/
def decTransGenOf {R : α → α → Prop} [DecidableRel R] (S : List α) (hS : ∀ x y, R x y → y ∈ S)
    (hS' : ∀ x y, R x y → x ∈ S) (tbl : List (α × List α))
    (htbl : tbl = reachTbl S fun x y => decide (R x y)) (a c : α) :
    Decidable (Relation.TransGen R a c) :=
  decidable_of_iff (∃ p ∈ tbl, p.1 = a ∧ c ∈ p.2) (by
    subst htbl
    rw [← transGen_iff_tbl (fun x y h => hS x y (of_decide_eq_true h))
      (fun x y h => hS' x y (of_decide_eq_true h))]
    simp only [decide_eq_true_eq])

end FinReach

/-! ## The liveness view -/

/-- **An address range**: `size` addresses from `base`, in the address space `space`. An instance
with one address space leaves `space` at its default, `0`. -/
structure Span where
  /-- the first address -/
  base : Nat
  /-- the number of addresses -/
  size : Nat
  /-- the address space: ranges of two spaces share no address -/
  space : Nat := 0
  deriving DecidableEq, Repr

/-- **Two ranges share an address**: they lie in one address space and their addresses meet; an
empty range shares none. Ranges of two spaces never do, so an instance whose spaces alias (a
generic space through which others are reached) maps each block into the space its addresses are
compared in. -/
def Span.Overlap (r s : Span) : Prop :=
  r.space = s.space ∧ 0 < r.size ∧ 0 < s.size ∧ r.base < s.base + s.size ∧
    s.base < r.base + r.size

instance (r s : Span) : Decidable (r.Overlap s) := by unfold Span.Overlap; infer_instance

theorem Span.Overlap.symm {r s : Span} (h : r.Overlap s) : s.Overlap r := by
  unfold Span.Overlap at *; omega

/-- **The two liveness bytes of a block.** -/
inductive LiveByte where
  /-- the lifetime byte: on is alive, off is dead -/
  | lifetime
  /-- the end byte: on is live, off is gone (freed, ended, hidden) -/
  | ending
  deriving DecidableEq, Repr

/-- **A liveness view of labels** over blocks `B`: which labels mark a block's allocation, which
locations are a block's liveness bytes, what a value written at one means, and each block's
initial liveness and range. The instance supplies it, decoding the block's fixed fields from its
identity. Which blocks a runtime manages is the reuse rule's (`ReuseRule.managed`). -/
structure LiveView (Md X V O B : Type) where
  /-- the block whose allocation a label marks, if any -/
  marker : Lab Md X V O → Option B
  /-- the block and liveness byte a location is, if any -/
  byteAt : X → Option (B × LiveByte)
  /-- whether a value written at a liveness byte turns it on: alive, live -/
  on : LiveByte → V → Bool
  /-- whether a block's liveness byte is on before any write -/
  init : B → LiveByte → Bool
  /-- the block's address range -/
  span : B → Span

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding
/-- **A label orders nothing**: a fence whose mode neither releases, acquires nor is sequentially
consistent, and orders no pair of access kinds (`ModeClass.orders`). A model that reads modes
through `ModeClass`, as the Core's do, draws no edge of happens-before or of an ordering model's
preserved program order from it, and having no location it never races or is read. -/
def Lab.OrdersNothing {Md X V O : Type} [ModeClass Md] : Lab Md X V O → Prop
  | .fence m => ModeClass.rel m = false ∧ ModeClass.acq m = false ∧ ModeClass.sc m = false ∧
      ∀ k k', ModeClass.orders m k k' = false
  | _ => False

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency
/-- **The liveness view's law: allocation markers order nothing** (`Lab.OrdersNothing`). Marking
an allocation is bookkeeping for the judgement of address reuse: a marker that released or
acquired would add synchronisation the program does not perform, and hide races. The judgement
does not need the law; an instance proves it of its view. -/
def LiveView.MarkersOrderNothing {Md X V O B : Type} [ModeClass Md] (lv : LiveView Md X V O B) :
    Prop :=
  ∀ l b, lv.marker l = some b → l.OrdersNothing

/-- **A rule for the reuse of managed blocks**: the blocks `B` a runtime manages, and a judgement
of graphs that takes over from the order for them. The order exempts two blocks the rule manages
(`Graph.KeepsApart`), and only those, so a rule that manages a block owes its reuse a judgement.
It comes with the two facts the bridge needs to carry the judgement over a re-ordering: it survives
a prefix that keeps the sources of its reads (`restrict`), and it reads a graph through its labels,
reads-from and coherence only (`congr`). A runtime library supplies it (C's and C++'s allocator
synchronisation: `FVM.SyncObjects.allocatorRule`); a language with no managed block takes
`ReuseRule.accept`. -/
structure ReuseRule (Md X V O B : Type) where
  /-- whether the rule manages the block: the order does not judge its reuse with another managed
  block, the judgement does -/
  managed : B → Bool
  /-- the judgement -/
  holds : Graph Md X V O → Prop
  /-- it survives a prefix that keeps the sources of its reads -/
  restrict : ∀ {G : Graph Md X V O} {c : Nat → Nat}, holds G → G.RfClosed c → holds (G.restrict c)
  /-- it reads the labels, reads-from and coherence only -/
  congr : ∀ {G G' : Graph Md X V O}, G'.lab = G.lab → G'.rf = G.rf → G'.co = G.co →
    (holds G' ↔ holds G)

/-- **The rule of a language with no managed block**: it manages no block, so the order exempts
nothing and judges every pair of blocks, and it accepts every graph. -/
def ReuseRule.accept {Md X V O B : Type} : ReuseRule Md X V O B where
  managed _ := false
  holds _ := True
  restrict _ _ := trivial
  congr _ _ _ := Iff.rfl

@[simp] theorem ReuseRule.accept_managed {Md X V O B : Type} (b : B) :
    (ReuseRule.accept : ReuseRule Md X V O B).managed b = false := rfl

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding
namespace Graph

variable {Md X V O B : Type} (lv : LiveView Md X V O B) (rr : ReuseRule Md X V O B)
  (G : Graph Md X V O)

/-! ## The liveness events of a graph -/

/-- **The block whose allocation event `e` marks.** -/
def markOf (e : Eid) : Option B := (G.lab e).bind lv.marker

/-- **The liveness byte event `e` writes**, with its block and whether the value turns it on. -/
def liveWrite (e : Eid) : Option (B × LiveByte × Bool) :=
  match G.lab e with
  | some (.wr _ x v) => (lv.byteAt x).map fun p => (p.1, p.2, lv.on p.2 v)
  | some (.upd _ x _ v) => (lv.byteAt x).map fun p => (p.1, p.2, lv.on p.2 v)
  | _ => none

/-- **The liveness byte event `e` accesses**, read or written. -/
def liveAt (e : Eid) : Option (B × LiveByte) := (G.loc? e).bind lv.byteAt

/-- **A liveness event**: an allocation marker or a write of a liveness byte. -/
def IsLive (e : Eid) : Prop := G.mem e ∧ ((G.markOf lv e).isSome ∨ (G.liveWrite lv e).isSome)

instance (e : Eid) : Decidable (G.IsLive lv e) := by unfold IsLive; infer_instance

/-- **An immediate edge of `po ∪ rf ∪ co_L ∪ fr_L`** between events of the graph: program order,
reads-from, and coherence and from-reads between accesses of liveness bytes. -/
def LiveStep : Rel := fun a c => G.mem a ∧ G.mem c ∧
  (G.poStep a c ∨ G.rfE a c ∨
    ((G.liveAt lv a).isSome ∧ (G.liveAt lv c).isSome ∧ (G.co a c ∨ G.fr a c)))

/-- **A dangling read**: an event of the graph whose named source is not one of its events. In the
graph of a prefix of a log, it is a read logged before its source; a later prefix may add the
source, and with it an edge of `rf` that closes a cycle of `R` or completes a happens-before edge.
A read that names no source (`rf` is `none`: a read of the initial value) does not dangle. A
well-formed graph has none (`Graph.not_dangles_of_wf`), nor has any prefix of a log in which each
read follows its source. -/
def Dangles (r : Eid) : Prop := G.mem r ∧ ∃ w, G.rf r = some w ∧ ¬ G.mem w

instance (r : Eid) : Decidable (G.Dangles r) :=
  match h : G.rf r with
  | none => isFalse fun ⟨_, _, hw, _⟩ => by rw [h] at hw; cases hw
  | some w => decidable_of_iff (G.mem r ∧ ¬ G.mem w)
      ⟨fun ⟨hr, hw⟩ => ⟨hr, w, h, hw⟩,
        fun ⟨hr, w', hw', hn⟩ => ⟨hr, by rw [h] at hw'; cases hw'; exact hn⟩⟩

/-- **Event `a` is open**: it is a dangling read, or one reaches it along `R⁺`. The source of that
read, once logged, may close a cycle of `R` through `a`, and inside a cycle `R⁺` does not order; so
`R⁺` does not yet order `a` before anything (`AddrOkByC.ext`). On a run that does not end, an
endless chain of reads from later writes can keep an event open on every finite prefix, so that
`R⁺` never orders it (the module doc's *Infinite runs*). -/
def Open (a : Eid) : Prop :=
  ∃ r, G.Dangles r ∧ (r = a ∨ Relation.TransGen (G.LiveStep lv) r a)

/-! ## Liveness along an order -/

variable [DecidableEq B]

/-- **Whether byte `k` of block `b` is on after the events `l`**, in order: what the last write of
it among them wrote, or its initial liveness. -/
def byteOn (l : List Eid) (b : B) (k : LiveByte) : Bool :=
  l.foldl (fun on e => match G.liveWrite lv e with
    | some (b', k', v) => if b' = b ∧ k' = k then v else on
    | none => on) (lv.init b k)

/-- **Whether block `b`'s allocation is marked among `l`.** -/
def marked (l : List Eid) (b : B) : Bool := l.any fun e => G.markOf lv e == some b

/-- **Block `b` is alive after `l`**: its allocation is marked and both its bytes are on. -/
def aliveAfter (l : List Eid) (b : B) : Bool :=
  G.marked lv l b && G.byteOn lv l b .lifetime && G.byteOn lv l b .ending

/-- **The block event `e` may make alive**: the block it marks, or the block of a liveness byte it
turns on. -/
def wakes (e : Eid) : Option B :=
  match G.markOf lv e with
  | some b => some b
  | none => match G.liveWrite lv e with
    | some (b, _, true) => some b
    | _ => none

/-- **Event `e`, after `l`, keeps the blocks apart**: when it makes a block `b` alive, no other
block alive then overlaps `b`, unless the reuse rule `rr` manages both. -/
def KeepsApart (l : List Eid) (e : Eid) : Prop :=
  ∀ b ∈ (G.wakes lv e).toList, G.aliveAfter lv (l ++ [e]) b = true →
    ∀ e' ∈ l ++ [e], ∀ b' ∈ (G.markOf lv e').toList, b' ≠ b →
      G.aliveAfter lv (l ++ [e]) b' = true → (lv.span b).Overlap (lv.span b') →
        rr.managed b = true ∧ rr.managed b' = true

instance (l : List Eid) (e : Eid) : Decidable (G.KeepsApart lv rr l e) := by
  unfold KeepsApart; infer_instance

/-- **Blocks kept apart along the order `l`**: each event, after those before it, keeps the blocks
apart. -/
def ApartAlong (l : List Eid) : Prop := ∀ i (h : i < l.length), G.KeepsApart lv rr (l.take i) l[i]

instance (l : List Eid) : Decidable (G.ApartAlong lv rr l) := by unfold ApartAlong; infer_instance

/-! ## The order -/

/-- **Address reuse is consistent with the graph along the order `l`**: `l` lists the liveness
events of `G` once each, in a strict total order extending `(po ∪ rf ∪ co_L ∪ fr_L)⁺` restricted to
them, and keeps the blocks apart along it. -/
structure AddrOkBy (l : List Eid) : Prop where
  /-- each event once -/
  nodup : l.Nodup
  /-- the liveness events of the graph -/
  mem_iff : ∀ e, e ∈ l ↔ G.IsLive lv e
  /-- the order extends `(po ∪ rf ∪ co_L ∪ fr_L)⁺` -/
  ext : ∀ a c, a ∈ l → c ∈ l → Relation.TransGen (G.LiveStep lv) a c → Before l a c
  /-- the blocks are kept apart along it -/
  apart : G.ApartAlong lv rr l

/-- **Address reuse is consistent with the graph along an order of `R⁺`**: some order of `AddrOkBy`.
It is `AddrOk` on a graph with no cycle of `R` through a liveness event, no dangling read, and `hb`
within `R⁺` (`addrOkR_iff_of_noCycle`), and the form the bridge carries over a re-ordering
(`AddrOkR.of_initial`). -/
def AddrOkR : Prop := ∃ l : List Eid, G.AddrOkBy lv rr l

/-- **Happens-before with coherence and from-reads at liveness bytes**, between events of the
graph: `hb ∪ co_L ∪ fr_L`, the relation that orders liveness events inside a strongly connected
part of `R`. -/
def LocHb (hb : Rel) : Rel := fun a c => G.mem a ∧ G.mem c ∧
  (hb a c ∨ ((G.liveAt lv a).isSome ∧ (G.liveAt lv c).isSome ∧ (G.co a c ∨ G.fr a c)))

/-- **Address reuse is consistent with the graph along `l`, with happens-before `hb`**: `l` lists
the liveness events of `G` once each, in a strict total order that extends `R⁺` between the
strongly connected parts of `R`, from events no dangling read reaches, and `(hb ∪ co_L ∪ fr_L)⁺`
everywhere, and keeps the blocks apart along it. -/
structure AddrOkByC (hb : Rel) (l : List Eid) : Prop where
  /-- each event once -/
  nodup : l.Nodup
  /-- the liveness events of the graph -/
  mem_iff : ∀ e, e ∈ l ↔ G.IsLive lv e
  /-- the order extends `R⁺` between the strongly connected parts of `R`, from events that are not
  open -/
  ext : ∀ a c, a ∈ l → c ∈ l → ¬ G.Open lv a → Relation.TransGen (G.LiveStep lv) a c →
    ¬ Relation.TransGen (G.LiveStep lv) c a → Before l a c
  /-- the order extends `(hb ∪ co_L ∪ fr_L)⁺` -/
  extHb : ∀ a c, a ∈ l → c ∈ l → Relation.TransGen (G.LocHb lv hb) a c → Before l a c
  /-- the blocks are kept apart along it -/
  apart : G.ApartAlong lv rr l

/-- **Address reuse is consistent with the graph, with happens-before `hb`**: some strict total
order on the liveness events of `G`, extending `R⁺` between the strongly connected parts of
`R = po ∪ rf ∪ co_L ∪ fr_L`, from events no dangling read reaches (`Open`), and
`(hb ∪ co_L ∪ fr_L)⁺` everywhere, keeps the blocks apart along it:
whenever an event makes a block alive, no other block alive then overlaps it, unless the reuse
rule `rr` manages both (`AddrOkByC`). -/
def AddrOk (hb : Rel) : Prop := ∃ l : List Eid, G.AddrOkByC lv rr hb l

/-- **No cycle of `R = po ∪ rf ∪ co_L ∪ fr_L` passes through a liveness event.** -/
def NoLiveCycle : Prop := ∀ e, G.IsLive lv e → ¬ Relation.TransGen (G.LiveStep lv) e e

/-- **Address reuse judged on the graph, with happens-before `hb`**: the order for every block
(`AddrOk`, which exempts two blocks `rr` manages), and the reuse rule `rr`'s judgement for them. -/
def LiveOk (hb : Rel) : Prop := G.AddrOk lv rr hb ∧ rr.holds G

variable {lv rr G}

/-! ## Facts -/

omit [DecidableEq B] in
/-- A marked event is an event of the graph. -/
theorem mem_of_markOf {e : Eid} {b : B} (h : G.markOf lv e = some b) : G.mem e := by
  unfold markOf at h
  cases hl : G.lab e with
  | none => rw [hl] at h; cases h
  | some l => exact mem_of_lab hl

/-- **Along an order of `R⁺`, no cycle of `R` passes through a liveness event.** -/
theorem AddrOkR.not_cycle (h : G.AddrOkR lv rr) {e : Eid} (he : G.IsLive lv e) :
    ¬ Relation.TransGen (G.LiveStep lv) e e := by
  obtain ⟨l, hnd, hmem, hord, -⟩ := h
  exact fun hc => before_irrefl hnd (hord e e ((hmem e).mpr he) ((hmem e).mpr he) hc)

/-- **No cycle of `hb ∪ co_L ∪ fr_L` passes through a liveness event of a graph with `AddrOk`.** -/
theorem AddrOk.not_cycle {hb : Rel} (h : G.AddrOk lv rr hb) {e : Eid} (he : G.IsLive lv e) :
    ¬ Relation.TransGen (G.LocHb lv hb) e e := by
  obtain ⟨l, hnd, hmem, -, hord, -⟩ := h
  exact fun hc => before_irrefl hnd (hord e e ((hmem e).mpr he) ((hmem e).mpr he) hc)

omit [DecidableEq B] in
/-- **`hb ∪ co_L ∪ fr_L` is within `R⁺`** when `hb` is, between events of the graph. -/
theorem locHb_sub {hb : Rel}
    (hhb : ∀ a c, G.mem a → G.mem c → hb a c → Relation.TransGen (G.LiveStep lv) a c) {a c : Eid}
    (h : G.LocHb lv hb a c) : Relation.TransGen (G.LiveStep lv) a c := by
  obtain ⟨ha, hc, h | ⟨hla, hlc, h⟩⟩ := h
  · exact hhb a c ha hc h
  · exact .single ⟨ha, hc, .inr (.inr ⟨hla, hlc, h⟩)⟩

/-- **An order of `R⁺` is an order of `AddrOkByC`** when `hb` is within `R⁺`: it extends `R⁺`, so
it extends it between parts, and `(hb ∪ co_L ∪ fr_L)⁺` within it. -/
theorem AddrOkByC.of_addrOkBy {hb : Rel} {l : List Eid} (h : G.AddrOkBy lv rr l)
    (hhb : ∀ a c, G.mem a → G.mem c → hb a c → Relation.TransGen (G.LiveStep lv) a c) :
    G.AddrOkByC lv rr hb l :=
  ⟨h.nodup, h.mem_iff, fun a c ha hc _ hp _ => h.ext a c ha hc hp,
    fun a c ha hc hp => h.ext a c ha hc (transGen_flatten (transGen_mono
      (fun _ _ h' => locHb_sub hhb h') hp)),
    h.apart⟩

omit [DecidableEq B] in
/-- **A well-formed graph has no dangling read**: the source a read names is an event of it. -/
theorem not_dangles_of_wf (hW : G.Wf) (r : Eid) : ¬ G.Dangles r :=
  fun ⟨_, w, hw, hn⟩ => hn (mem_of_has (hW.rf_dom r w hw).2.1)

/-- **With no cycle of `R` through a liveness event and no dangling read, an order of `AddrOkByC`
is one of `R⁺`**, and conversely when `hb` is within `R⁺`: no event is open, and a pair of liveness
events in `R⁺` is not in `R⁺` the other way. So on such graphs `AddrOk` is the order of `R⁺`. No
read dangles in a well-formed graph (`Graph.not_dangles_of_wf`), nor in a prefix of a log in which
each read follows its source. The absence of the cycle is the instance's to show or to decide
(`Graph.decNoLiveCycle`): porf-acyclicity alone does not give it, since store buffering on two
lifetime bytes closes such a cycle through `fr_L`. -/
theorem addrOkByC_iff_of_noCycle {hb : Rel} {l : List Eid} (hnc : G.NoLiveCycle lv)
    (hnd : ∀ r, ¬ G.Dangles r)
    (hhb : ∀ a c, G.mem a → G.mem c → hb a c → Relation.TransGen (G.LiveStep lv) a c) :
    G.AddrOkByC lv rr hb l ↔ G.AddrOkBy lv rr l := by
  refine ⟨fun h => ⟨h.nodup, h.mem_iff, fun a c ha hc hp => h.ext a c ha hc
    (fun ⟨r, hr, _⟩ => hnd r hr) hp fun hp' => hnc a ((h.mem_iff a).mp ha) (hp.trans hp'),
    h.apart⟩, fun h => AddrOkByC.of_addrOkBy h hhb⟩

/-- **`AddrOk` is the order of `R⁺` on a graph with no cycle of `R` through a liveness event, no
dangling read, and `hb` within `R⁺`.** -/
theorem addrOkR_iff_of_noCycle {hb : Rel} (hnc : G.NoLiveCycle lv) (hnd : ∀ r, ¬ G.Dangles r)
    (hhb : ∀ a c, G.mem a → G.mem c → hb a c → Relation.TransGen (G.LiveStep lv) a c) :
    G.AddrOk lv rr hb ↔ G.AddrOkR lv rr :=
  exists_congr fun _ => addrOkByC_iff_of_noCycle hnc hnd hhb

omit [DecidableEq B] in
/-- **`hb` within `po ∪ rf`, on a well-formed graph, is within `R⁺`.** -/
theorem hb_sub_liveStep {hb : Rel} (hW : G.Wf) (hhb : ∀ a c, hb a c → Relation.TransGen G.porfStep a c)
    (a c : Eid) (_ : G.mem a) (_ : G.mem c) (h : hb a c) : Relation.TransGen (G.LiveStep lv) a c :=
  transGen_mono (fun _ _ hxy => ⟨(mem_of_porfStep hW hxy).1, (mem_of_porfStep hW hxy).2,
    match hxy with
    | .inl h' => .inl h'
    | .inr h' => .inr (.inl h')⟩) (hhb a c h)

omit [DecidableEq B] in
theorem markOf_rename {G' : Graph Md X V O} {f : Eid → Eid}
    (hlab : ∀ e, G'.lab (f e) = G.lab e) (e : Eid) : G'.markOf lv (f e) = G.markOf lv e := by
  simp [markOf, hlab]

omit [DecidableEq B] in
theorem liveWrite_rename {G' : Graph Md X V O} {f : Eid → Eid}
    (hlab : ∀ e, G'.lab (f e) = G.lab e) (e : Eid) : G'.liveWrite lv (f e) = G.liveWrite lv e := by
  simp [liveWrite, hlab]

theorem mem_rename {G' : Graph Md X V O} {f : Eid → Eid}
    (hlab : ∀ e, G'.lab (f e) = G.lab e) (e : Eid) : G'.mem (f e) ↔ G.mem e := by
  simp [mem, hlab]

theorem aliveAfter_rename {G' : Graph Md X V O} {f : Eid → Eid}
    (hlab : ∀ e, G'.lab (f e) = G.lab e) (l : List Eid) (b : B) :
    G'.aliveAfter lv (l.map f) b = G.aliveAfter lv l b := by
  simp only [aliveAfter, marked, byteOn, List.any_map, List.foldl_map, Function.comp_def,
    markOf_rename hlab, liveWrite_rename hlab]

theorem keepsApart_rename {G' : Graph Md X V O} {f : Eid → Eid}
    (hlab : ∀ e, G'.lab (f e) = G.lab e) (l : List Eid) (e : Eid) :
    G'.KeepsApart lv rr (l.map f) (f e) ↔ G.KeepsApart lv rr l e := by
  have hw : G'.wakes lv (f e) = G.wakes lv e := by
    simp only [wakes, markOf_rename hlab, liveWrite_rename hlab]
  unfold KeepsApart
  rw [show l.map f ++ [f e] = (l ++ [e]).map f by simp]
  simp only [hw, aliveAfter_rename hlab, List.forall_mem_map, markOf_rename hlab]

/-- **A renaming of events that keeps the labels and the order's edges keeps `AddrOkR`** (an order
of `R⁺`): an injective map onto the events of `G'`, with the labels of `G`, under which the edges of
`po ∪ rf ∪ co_L ∪ fr_L` correspond. -/
theorem AddrOkR.of_rename {G' : Graph Md X V O} (f : Eid → Eid) (hf : ∀ a c, f a = f c → a = c)
    (hlab : ∀ e, G'.lab (f e) = G.lab e) (honto : ∀ e', G'.mem e' → ∃ e, f e = e')
    (hstep : ∀ a c, G'.LiveStep lv (f a) (f c) ↔ G.LiveStep lv a c) (h : G.AddrOkR lv rr) :
    G'.AddrOkR lv rr := by
  obtain ⟨l, hnd, hmem, hord, hap⟩ := h
  have hlive : ∀ e, G'.IsLive lv (f e) ↔ G.IsLive lv e := by
    intro e
    simp only [IsLive, mem_rename hlab, markOf_rename hlab, liveWrite_rename hlab]
  -- a path between images is the image of a path
  have hpull : ∀ a c', Relation.TransGen (G'.LiveStep lv) (f a) c' →
      ∀ c, c' = f c → Relation.TransGen (G.LiveStep lv) a c := by
    intro a c' hp
    induction hp with
    | single h1 => intro c hc; subst hc; exact .single ((hstep _ _).mp h1)
    | tail hp h2 ih =>
      intro c hc; subst hc
      obtain ⟨y, rfl⟩ := honto _ h2.1
      exact .tail (ih y rfl) ((hstep _ _).mp h2)
  refine ⟨l.map f, List.Pairwise.map f (fun a c hne he => hne (hf a c he)) hnd, fun e' => ?_, ?_, ?_⟩
  · constructor
    · intro he'
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
      exact (hlive e).mpr ((hmem e).mp he)
    · intro he'
      obtain ⟨e, rfl⟩ := honto e' he'.1
      exact List.mem_map.mpr ⟨e, (hmem e).mpr ((hlive e).mp he'), rfl⟩
  · intro a' c' ha' hc' hp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨i, j, hij, hi, hj⟩ := hord a c ha hc (hpull a _ hp c rfl)
    exact ⟨i, j, hij, by simp [hi], by simp [hj]⟩
  · intro i hi
    simp only [List.length_map] at hi
    rw [List.getElem_map, ← List.map_take, keepsApart_rename hlab]
    exact hap i hi

/-! ## Initial segments of the order

A prefix of a run in order keeps a prefix of each thread's events (`Graph.restrict`). When the
liveness events it keeps are an initial segment of an order of `AddrOkBy`, that segment is an order
for the prefix (`AddrOkBy.restrict`): the prefix's edges are the graph's (`liveStep_restrict`),
and liveness along the segment reads the labels of its events only (`keepsApart_congr`). This is
the part of the bridge's re-ordering lemma (lemma 3) that concerns `AddrOkR`: a re-ordering that
lists the liveness events along the order keeps `AddrOkR` on every prefix. -/

omit [DecidableEq B] in
theorem markOf_congr {G' : Graph Md X V O} {e : Eid} (h : G'.lab e = G.lab e) :
    G'.markOf lv e = G.markOf lv e := by
  simp [markOf, h]

omit [DecidableEq B] in
theorem liveWrite_congr {G' : Graph Md X V O} {e : Eid} (h : G'.lab e = G.lab e) :
    G'.liveWrite lv e = G.liveWrite lv e := by
  simp [liveWrite, h]

/-- The bytes' liveness after a list reads the labels of its events only. -/
theorem foldl_byteOn_congr {G' : Graph Md X V O} :
    ∀ {l : List Eid}, (∀ e ∈ l, G'.lab e = G.lab e) → ∀ (b : B) (k : LiveByte) (init : Bool),
      l.foldl (fun on e => match G'.liveWrite lv e with
        | some (b', k', v) => if b' = b ∧ k' = k then v else on
        | none => on) init =
      l.foldl (fun on e => match G.liveWrite lv e with
        | some (b', k', v) => if b' = b ∧ k' = k then v else on
        | none => on) init
  | [], _, _, _, _ => rfl
  | e :: l, h, b, k, init => by
    simp only [List.foldl_cons]
    rw [liveWrite_congr (h e (by simp))]
    exact foldl_byteOn_congr (fun e' he' => h e' (List.mem_cons_of_mem _ he')) b k _

theorem marked_congr {G' : Graph Md X V O} :
    ∀ {l : List Eid}, (∀ e ∈ l, G'.lab e = G.lab e) → ∀ b : B, G'.marked lv l b = G.marked lv l b
  | [], _, _ => rfl
  | e :: l, h, b => by
    simp only [marked, List.any_cons]
    rw [markOf_congr (h e (by simp))]
    congr 1
    exact marked_congr (fun e' he' => h e' (List.mem_cons_of_mem _ he')) b

/-- **Liveness after a list reads the labels of its events only.** -/
theorem aliveAfter_congr {G' : Graph Md X V O} {l : List Eid} (h : ∀ e ∈ l, G'.lab e = G.lab e)
    (b : B) : G'.aliveAfter lv l b = G.aliveAfter lv l b := by
  unfold aliveAfter byteOn
  rw [marked_congr h, foldl_byteOn_congr h, foldl_byteOn_congr h]

/-- **Whether an event keeps the blocks apart reads the labels of the events up to it only.** -/
theorem keepsApart_congr {G' : Graph Md X V O} {l : List Eid} {e : Eid}
    (h : ∀ e' ∈ l ++ [e], G'.lab e' = G.lab e') : G'.KeepsApart lv rr l e ↔ G.KeepsApart lv rr l e := by
  have hw : G'.wakes lv e = G.wakes lv e := by
    simp only [wakes, markOf_congr (h e (by simp)), liveWrite_congr (h e (by simp))]
  unfold KeepsApart
  rw [hw]
  simp only [aliveAfter_congr h]
  constructor
  · intro H b hb ha e' he' b' hb' hne ha' hov
    exact H b hb ha e' he' b' (by rwa [markOf_congr (h e' he')]) hne ha' hov
  · intro H b hb ha e' he' b' hb' hne ha' hov
    exact H b hb ha e' he' b' (by rwa [markOf_congr (h e' he')] at hb') hne ha' hov

omit [DecidableEq B] in
/-- **The order's edges of a restriction are edges of the graph.** -/
theorem liveStep_restrict (c : Nat → Nat) :
    Rel.Sub ((G.restrict c).LiveStep lv) (G.LiveStep lv) := by
  rintro a d ⟨ha, hd, h⟩
  have hlive : ∀ e, ((G.restrict c).liveAt lv e).isSome = true → (G.liveAt lv e).isSome = true := by
    intro e he
    unfold liveAt at he ⊢
    rw [loc?_restrict] at he
    split at he
    · exact he
    · simp at he
  refine ⟨((mem_restrict c a).mp ha).1, ((mem_restrict c d).mp hd).1, ?_⟩
  rcases h with h | h | ⟨hla, hld, h | ⟨hne, w0, hw0, hco⟩⟩
  · exact .inl (poStep_restrict c a d h)
  · exact .inr (.inl (rf_restrict_some h).2)
  · exact .inr (.inr ⟨hlive a hla, hlive d hld, .inl h.1⟩)
  · exact .inr (.inr ⟨hlive a hla, hlive d hld, .inr ⟨hne, w0, (rf_restrict_some hw0).2, hco.1⟩⟩)

/-- A member of a shorter prefix of a list is a member of a longer one. -/
theorem mem_take_of_le {α : Type} {l : List α} {i j : Nat} (hij : i ≤ j) {x : α}
    (hx : x ∈ l.take i) : x ∈ l.take j := by
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp hx
  have hpi : p < i := by
    have := (List.getElem?_eq_some_iff.mp hp).1
    simp only [List.length_take] at this
    omega
  rw [List.getElem?_take_of_lt hpi] at hp
  exact List.mem_iff_getElem?.mpr ⟨p, by rw [List.getElem?_take_of_lt (by omega)]; exact hp⟩

/-- **An order restricted to an initial segment keeps its order between the segment's events.** -/
theorem before_take {l : List Eid} (hnd : l.Nodup) {j : Nat} {a c : Eid} (ha : a ∈ l.take j)
    (hc : c ∈ l.take j) (h : Before l a c) : Before (l.take j) a c := by
  have pos : ∀ {x : Eid} {p : Nat}, x ∈ l.take j → l[p]? = some x → p < j := by
    intro x p hx hp
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hx
    have hqj : q < j := by
      have := (List.getElem?_eq_some_iff.mp hq).1
      simp only [List.length_take] at this
      omega
    rw [List.getElem?_take_of_lt hqj] at hq
    have hpl : p < l.length := (List.getElem?_eq_some_iff.mp hp).1
    have := (hnd.getElem?_inj hpl).mp (hp.trans hq.symm)
    omega
  obtain ⟨i, i', hii, hi, hi'⟩ := h
  exact ⟨i, i', hii, by rw [List.getElem?_take_of_lt (pos ha hi)]; exact hi,
    by rw [List.getElem?_take_of_lt (pos hc hi')]; exact hi'⟩

/-- **An initial segment of an order is an order for a restriction whose liveness events it
lists**: the restriction's edges are the graph's, and liveness along the segment reads the labels
of its events, which the restriction keeps. -/
theorem AddrOkBy.restrict {l : List Eid} (h : G.AddrOkBy lv rr l) (c : Nat → Nat) (j : Nat)
    (hj : ∀ e, e ∈ l.take j ↔ (G.restrict c).IsLive lv e) : (G.restrict c).AddrOkBy lv rr (l.take j) := by
  have hlab : ∀ e ∈ l.take j, (G.restrict c).lab e = G.lab e := fun e he =>
    lab_restrict_of_lt ((mem_restrict c e).mp ((hj e).mp he).1).2
  refine ⟨h.nodup.sublist (List.take_sublist j l), hj, fun a d ha hd hp => ?_, fun i hi => ?_⟩
  · exact before_take h.nodup ha hd (h.ext a d (List.mem_of_mem_take ha) (List.mem_of_mem_take hd)
      (transGen_mono (liveStep_restrict c) hp))
  · have hij : i < j := by simp only [List.length_take] at hi; omega
    have hil : i < l.length := by simp only [List.length_take] at hi; omega
    have e1 : (l.take j).take i = l.take i := by
      rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hij)]
    have e2 : (l.take j)[i] = l[i] := by simp
    rw [e1, e2, keepsApart_congr fun e he => hlab e ?_]
    · exact h.apart i hil
    · rcases List.mem_append.mp he with he | he
      · exact mem_take_of_le (Nat.le_of_lt hij) he
      · rw [List.mem_singleton.mp he]
        exact List.mem_iff_getElem?.mpr ⟨i, by rw [List.getElem?_take_of_lt hij]; simp⟩

/-- **The order of `R⁺` on a restriction whose liveness events are an initial segment of an order
of the graph** (`AddrOkBy.restrict`). -/
theorem AddrOkR.of_initial {l : List Eid} (h : G.AddrOkBy lv rr l) (c : Nat → Nat) (j : Nat)
    (hj : ∀ e, e ∈ l.take j ↔ (G.restrict c).IsLive lv e) : (G.restrict c).AddrOkR lv rr :=
  ⟨_, h.restrict c j hj⟩

/-! ## The order with `po ∪ rf`, and the prefixes closed along it

The bridge's re-ordering along a relation (`Binding.reorder_wholeB_via`) asks the relation to
contain `po ∪ rf` and to be acyclic among the graph's events. For an order of `AddrOkBy` the
relation is `po ∪ rf` with the order (`acyclic_porf_before`): a cycle through an edge of the order
reaches a liveness event, and the order extends `po ∪ rf` between liveness events. A prefix closed
along the order lists an initial segment of it (`exists_take_of_closed`), which is an order for the
prefix (`AddrOkBy.restrict`). -/

/-- An order of a list without duplicates is transitive. -/
theorem before_trans {l : List Eid} (hnd : l.Nodup) {a c d : Eid} (h1 : Before l a c)
    (h2 : Before l c d) : Before l a d := by
  obtain ⟨i, j, hij, hi, hj⟩ := h1
  obtain ⟨i', j', hij', hi', hj'⟩ := h2
  have hjl : j < l.length := (List.getElem?_eq_some_iff.mp hj).1
  have := (hnd.getElem?_inj hjl).mp (hj.trans hi'.symm)
  exact ⟨i, j', by omega, hi, hj'⟩

theorem mem_of_before_left {l : List Eid} {a c : Eid} (h : Before l a c) : a ∈ l :=
  let ⟨i, _, _, hi, _⟩ := h; List.mem_iff_getElem?.mpr ⟨i, hi⟩

theorem mem_of_before_right {l : List Eid} {a c : Eid} (h : Before l a c) : c ∈ l :=
  let ⟨_, j, _, _, hj⟩ := h; List.mem_iff_getElem?.mpr ⟨j, hj⟩

omit [DecidableEq B] in
/-- `po ∪ rf` between events of the graph is an edge of the order's relation. -/
theorem liveStep_of_porfStep {a c : Eid} (h : G.porfStep a c) (ha : G.mem a) (hc : G.mem c) :
    G.LiveStep lv a c := by
  rcases h with h | h
  · exact ⟨ha, hc, .inl h⟩
  · exact ⟨ha, hc, .inr (.inl h)⟩

/-- **`po ∪ rf` with an order of `AddrOkBy` is acyclic among the graph's events**, when `po ∪ rf`
is: a cycle that takes an edge of the order goes through a liveness event, and from there every
`po ∪ rf` path between liveness events, being one of `(po ∪ rf ∪ co_L ∪ fr_L)⁺`, goes forward in the
order. -/
theorem acyclic_porf_before {l : List Eid} (h : G.AddrOkBy lv rr l) (hac : Acyclic G.porfStep) :
    Acyclic (fun a c => (G.porfStep a c ∨ Before l a c) ∧ G.mem a ∧ G.mem c) := by
  let R : Rel := fun a c => (G.porfStep a c ∨ Before l a c) ∧ G.mem a ∧ G.mem c
  let Pf : Rel := fun a c => G.porfStep a c ∧ G.mem a ∧ G.mem c
  have snoc : ∀ {r : Rel} {a b c : Eid}, (a = b ∨ Relation.TransGen r a b) → r b c →
      Relation.TransGen r a c := by
    rintro r a b c (rfl | h) hbc
    · exact .single hbc
    · exact .tail h hbc
  have app : ∀ {r : Rel} {a b c : Eid}, Relation.TransGen r a b → (b = c ∨ Relation.TransGen r b c) →
      Relation.TransGen r a c := by
    rintro r a b c h (rfl | h')
    · exact h
    · exact h.trans h'
  -- a `po ∪ rf` path between liveness events goes forward in the order
  have fwd : ∀ u w, Relation.TransGen Pf u w → u ∈ l → w ∈ l → Before l u w := fun u w hp hu hw =>
    h.ext u w hu hw (transGen_mono (fun a c hpf => liveStep_of_porfStep hpf.1 hpf.2.1 hpf.2.2) hp)
  have fwd' : ∀ u w, (u = w ∨ Relation.TransGen Pf u w) → u ∈ l → w ∈ l → u = w ∨ Before l u w := by
    rintro u w (rfl | hp) hu hw
    · exact .inl rfl
    · exact .inr (fwd u w hp hu hw)
  have porf_ac : ∀ x, ¬ Relation.TransGen Pf x x := fun x hx =>
    hac x (transGen_mono (fun _ _ h => h.1) hx)
  -- from a liveness event: no edge of the order yet, or one, and `po ∪ rf` since
  have inv : ∀ x y, Relation.TransGen R x y → x ∈ l →
      Relation.TransGen Pf x y ∨ ∃ z, Before l x z ∧ (z = y ∨ Relation.TransGen Pf z y) := by
    intro x y hp hx
    induction hp with
    | single h1 =>
      rcases h1 with ⟨hpf | hb, ha, hc⟩
      · exact .inl (.single ⟨hpf, ha, hc⟩)
      · exact .inr ⟨_, hb, .inl rfl⟩
    | tail _ h1 ih =>
      rename_i y' w _
      rcases h1 with ⟨hpf | hb, ha, hc⟩
      · rcases ih with ih | ⟨z, hz, hzy⟩
        · exact .inl (.tail ih ⟨hpf, ha, hc⟩)
        · exact .inr ⟨z, hz, .inr (snoc hzy ⟨hpf, ha, hc⟩)⟩
      · have hy' := mem_of_before_left hb
        rcases ih with ih | ⟨z, hz, hzy⟩
        · exact .inr ⟨w, before_trans h.nodup (fwd x y' ih hx hy') hb, .inl rfl⟩
        · have hzl := mem_of_before_right hz
          rcases fwd' z y' hzy hzl hy' with rfl | hzy'
          · exact .inr ⟨w, before_trans h.nodup hz hb, .inl rfl⟩
          · exact .inr ⟨w, before_trans h.nodup (before_trans h.nodup hz hzy') hb, .inl rfl⟩
  -- no cycle through a liveness event
  have at_l : ∀ x, x ∈ l → ¬ Relation.TransGen R x x := fun x hx hcyc => by
    rcases inv x x hcyc hx with hp | ⟨z, hz, hzx⟩
    · exact porf_ac x hp
    · rcases fwd' z x hzx (mem_of_before_right hz) hx with rfl | hzx'
      · exact before_irrefl h.nodup hz
      · exact before_asymm h.nodup hz hzx'
  -- the first edge of the order on a path
  have first : ∀ x y, Relation.TransGen R x y →
      Relation.TransGen Pf x y ∨ ∃ u v, (x = u ∨ Relation.TransGen Pf x u) ∧ Before l u v ∧
        R u v ∧ (v = y ∨ Relation.TransGen R v y) := by
    intro x y hp
    induction hp with
    | single h1 =>
      rcases h1 with ⟨hpf | hb, ha, hc⟩
      · exact .inl (.single ⟨hpf, ha, hc⟩)
      · exact .inr ⟨x, _, .inl rfl, hb, ⟨.inr hb, ha, hc⟩, .inl rfl⟩
    | tail _ h1 ih =>
      rename_i y' w _
      rcases ih with ih | ⟨u, v, hxu, huv, hR, hvy⟩
      · rcases h1 with ⟨hpf | hb, ha, hc⟩
        · exact .inl (.tail ih ⟨hpf, ha, hc⟩)
        · exact .inr ⟨y', w, .inr ih, hb, ⟨.inr hb, ha, hc⟩, .inl rfl⟩
      · exact .inr ⟨u, v, hxu, huv, hR, .inr (snoc hvy h1)⟩
  intro x hcyc
  rcases first x x hcyc with hp | ⟨u, v, hxu, huv, hR, hvx⟩
  · exact porf_ac x hp
  · -- rotate the cycle to start at `u`, a liveness event
    have hxu' : x = u ∨ Relation.TransGen R x u :=
      hxu.imp id (transGen_mono fun _ _ h => ⟨.inl h.1, h.2.1, h.2.2⟩)
    exact at_l u (mem_of_before_left huv) (app (app (.single hR) hvx) hxu')

/-- **A prefix closed along the order lists an initial segment of it**: on a list without
duplicates, a property that every element before one that has it has, is had by the elements of an
initial segment. -/
theorem exists_take_of_closed {l : List Eid} (hnd : l.Nodup) (P : Eid → Prop) [DecidablePred P]
    (hcl : ∀ a c, Before l a c → P c → P a) : ∃ j, ∀ e, e ∈ l.take j ↔ e ∈ l ∧ P e := by
  induction l with
  | nil => exact ⟨0, fun e => by simp⟩
  | cons x l ih =>
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    have hcl' : ∀ a c, Before l a c → P c → P a := fun a c ⟨i, j, hij, hi, hj⟩ =>
      hcl a c ⟨i + 1, j + 1, by omega, by simpa using hi, by simpa using hj⟩
    by_cases hPx : P x
    · obtain ⟨j, hj⟩ := ih hnd' hcl'
      refine ⟨j + 1, fun e => ?_⟩
      simp only [List.take_succ_cons, List.mem_cons, hj]
      constructor
      · rintro (rfl | ⟨he, hPe⟩)
        · exact ⟨.inl rfl, hPx⟩
        · exact ⟨.inr he, hPe⟩
      · rintro ⟨rfl | he, hPe⟩
        · exact .inl rfl
        · exact .inr ⟨he, hPe⟩
    · refine ⟨0, fun e => ?_⟩
      simp only [List.take_zero, List.not_mem_nil, false_iff, not_and]
      intro hmem hPe
      rcases List.mem_cons.mp hmem with rfl | he
      · exact hPx hPe
      · obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp he
        exact hPx (hcl x e ⟨0, p + 1, by omega, by simp, by simpa using hp⟩ hPe)

omit [DecidableEq B] in
/-- **The liveness events of a restriction are the graph's that it keeps.** -/
theorem isLive_restrict (c : Nat → Nat) (e : Eid) :
    (G.restrict c).IsLive lv e ↔ G.IsLive lv e ∧ e.idx < c e.tid := by
  by_cases h : e.idx < c e.tid
  · have hl := lab_restrict_of_lt (G := G) h
    simp only [IsLive, markOf, liveWrite, mem, hl, h, and_true]
  · have hl : (G.restrict c).lab e = none := by rw [lab_restrict]; simp [h]
    simp [IsLive, mem, hl, h]

/-- **A restriction closed along an order of `AddrOkBy` has `AddrOkR`** (an order of `R⁺`): the
liveness events it keeps are an initial segment of the order (`exists_take_of_closed`,
`AddrOkR.of_initial`). -/
theorem AddrOkBy.restrict_closed {l : List Eid} (h : G.AddrOkBy lv rr l) (c : Nat → Nat)
    (hcl : ∀ a d, Before l a d → d.idx < c d.tid → a.idx < c a.tid) : (G.restrict c).AddrOkR lv rr := by
  obtain ⟨j, hj⟩ := exists_take_of_closed h.nodup (fun e => e.idx < c e.tid) hcl
  refine AddrOkR.of_initial h c j fun e => ?_
  rw [hj, isLive_restrict, h.mem_iff]

/-! ## Graphs with the same labels and edges

The order reads a graph only through its labels, reads-from and coherence, and the reuse rule does
by its `congr` (`liveOk_congr`), so both agree on the graphs of one log over more or fewer model
threads. -/

omit [DecidableEq B] in
/-- The order's edges read the labels, reads-from and coherence only. -/
theorem liveStep_congr {G' : Graph Md X V O} (hlab : G'.lab = G.lab) (hrf : G'.rf = G.rf)
    (hco : G'.co = G.co) : G'.LiveStep lv = G.LiveStep lv := by
  funext a c
  simp only [LiveStep, mem, poStep_iff_union, Rel.union, sb, spawnE, joinE, sjE, badE, barE, rfE, liveAt,
    loc?, fr, hlab, hrf, hco]

omit [DecidableEq B] in
theorem isLive_congr {G' : Graph Md X V O} (hlab : G'.lab = G.lab) (e : Eid) :
    G'.IsLive lv e ↔ G.IsLive lv e := by
  simp only [IsLive, mem, markOf, liveWrite, hlab]

/-- **An order of `AddrOkBy` reads the labels, reads-from and coherence only.** -/
theorem addrOkBy_congr {G' : Graph Md X V O} (hlab : G'.lab = G.lab) (hrf : G'.rf = G.rf)
    (hco : G'.co = G.co) {l : List Eid} : G'.AddrOkBy lv rr l ↔ G.AddrOkBy lv rr l := by
  have hs := liveStep_congr (lv := lv) hlab hrf hco
  constructor
  · intro h
    exact ⟨h.nodup, fun e => (h.mem_iff e).trans (isLive_congr hlab e),
      fun a c ha hc hp => h.ext a c ha hc (by rw [hs]; exact hp),
      fun i hi => (keepsApart_congr fun e _ => congrFun hlab e).mp (h.apart i hi)⟩
  · intro h
    exact ⟨h.nodup, fun e => (h.mem_iff e).trans (isLive_congr hlab e).symm,
      fun a c ha hc hp => h.ext a c ha hc (by rw [← hs]; exact hp),
      fun i hi => (keepsApart_congr fun e _ => congrFun hlab e).mpr (h.apart i hi)⟩

omit [DecidableEq B] in
theorem locHb_congr {G' : Graph Md X V O} (hlab : G'.lab = G.lab) (hrf : G'.rf = G.rf)
    (hco : G'.co = G.co) (hb : Rel) : G'.LocHb lv hb = G.LocHb lv hb := by
  funext a c
  simp only [LocHb, mem, liveAt, loc?, fr, hlab, hrf, hco]

omit [DecidableEq B] in
/-- Whether an event is open reads the labels, reads-from and coherence only. -/
theorem open_congr {G' : Graph Md X V O} (hlab : G'.lab = G.lab) (hrf : G'.rf = G.rf)
    (hco : G'.co = G.co) (a : Eid) : G'.Open lv a ↔ G.Open lv a := by
  simp only [Open, Dangles, mem, hlab, hrf, liveStep_congr (lv := lv) hlab hrf hco]

/-- **An order of `AddrOkByC` reads the labels, reads-from and coherence only**, for one `hb`. -/
theorem addrOkByC_congr {G' : Graph Md X V O} (hlab : G'.lab = G.lab) (hrf : G'.rf = G.rf)
    (hco : G'.co = G.co) {hb : Rel} {l : List Eid} : G'.AddrOkByC lv rr hb l ↔ G.AddrOkByC lv rr hb l := by
  have hs := liveStep_congr (lv := lv) hlab hrf hco
  have hh := locHb_congr (lv := lv) hlab hrf hco hb
  have ho := open_congr (lv := lv) hlab hrf hco
  constructor
  · intro h
    exact ⟨h.nodup, fun e => (h.mem_iff e).trans (isLive_congr hlab e),
      fun a c ha hc hO hp hn => h.ext a c ha hc (fun hO' => hO ((ho a).mp hO'))
        (by rw [hs]; exact hp) (by rw [hs]; exact hn),
      fun a c ha hc hp => h.extHb a c ha hc (by rw [hh]; exact hp),
      fun i hi => (keepsApart_congr fun e _ => congrFun hlab e).mp (h.apart i hi)⟩
  · intro h
    exact ⟨h.nodup, fun e => (h.mem_iff e).trans (isLive_congr hlab e).symm,
      fun a c ha hc hO hp hn => h.ext a c ha hc (fun hO' => hO ((ho a).mpr hO'))
        (by rw [← hs]; exact hp) (by rw [← hs]; exact hn),
      fun a c ha hc hp => h.extHb a c ha hc (by rw [← hh]; exact hp),
      fun i hi => (keepsApart_congr fun e _ => congrFun hlab e).mpr (h.apart i hi)⟩

/-- **The order and the rule read the labels, reads-from and coherence only**, for one `hb`. -/
theorem liveOk_congr {G' : Graph Md X V O} (hlab : G'.lab = G.lab) (hrf : G'.rf = G.rf)
    (hco : G'.co = G.co) {hb : Rel} :
    G'.LiveOk lv rr hb ↔ G.LiveOk lv rr hb :=
  and_congr (exists_congr fun _ => addrOkByC_congr hlab hrf hco) (rr.congr hlab hrf hco)

/-! ## Decidability on a finite graph -/

section Dec

variable (lv rr G)

omit [DecidableEq B] in
theorem liveStep_mem {a c : Eid} (h : G.LiveStep lv a c) : c ∈ G.events :=
  (mem_events c).mpr h.2.1

/-- From-reads, through the read's source. -/
theorem fr_iff (r w : Eid) : G.fr r w ↔ r ≠ w ∧ ∃ w0 ∈ (G.rf r).toList, G.co w0 w := by
  unfold fr; simp

variable [DecidableEq Md] [DecidableEq X] [DecidableEq V] [DecidableEq O]

/-- **The order's edges are decidable** when coherence is. -/
def decLiveStep (hco : ∀ a c, Decidable (G.co a c)) (a c : Eid) : Decidable (G.LiveStep lv a c) :=
  have : ∀ r w, Decidable (G.fr r w) := fun r w => decidable_of_iff _ (fr_iff G r w).symm
  by unfold LiveStep; infer_instance

/-- **`Before` is decidable**, through positions below the list's length. -/
instance (l : List Eid) (a c : Eid) : Decidable (Before l a c) :=
  decidable_of_iff (∃ j, j < l.length ∧ ∃ i, i < j ∧ l[i]? = some a ∧ l[j]? = some c) (by
    constructor
    · rintro ⟨j, -, i, hij, ha, hc⟩; exact ⟨i, j, hij, ha, hc⟩
    · rintro ⟨i, j, hij, ha, hc⟩; exact ⟨j, (List.getElem?_eq_some_iff.mp hc).1, i, hij, ha, hc⟩)

/-- The liveness events of the graph, each once. -/
def liveEvents : List Eid := (FinReach.dedup G.events).filter fun e => decide (G.IsLive lv e)

omit [DecidableEq B] [DecidableEq Md] [DecidableEq X] [DecidableEq V] [DecidableEq O] in
theorem mem_liveEvents (e : Eid) : e ∈ G.liveEvents lv ↔ G.IsLive lv e := by
  simp only [liveEvents, List.mem_filter, FinReach.mem_dedup, mem_events, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

omit [DecidableEq B] [DecidableEq Md] [DecidableEq X] [DecidableEq V] [DecidableEq O] in
theorem nodup_liveEvents : (G.liveEvents lv).Nodup := (FinReach.nodup_dedup _).filter _

omit [DecidableEq Md] [DecidableEq X] [DecidableEq V] [DecidableEq O] in
/-- **The order of `R⁺` over the permutations of the liveness events.** -/
theorem addrOkR_iff_perms :
    G.AddrOkR lv rr ↔ ∃ l ∈ FinReach.perms (G.liveEvents lv), l.Nodup ∧ (∀ e ∈ l, G.IsLive lv e) ∧
      (∀ e ∈ G.liveEvents lv, e ∈ l) ∧
      (∀ a ∈ l, ∀ c ∈ l, Relation.TransGen (G.LiveStep lv) a c → Before l a c) ∧
      G.ApartAlong lv rr l := by
  constructor
  · rintro ⟨l, hnd, hmem, hord, hap⟩
    have hp : l.Perm (G.liveEvents lv) :=
      (List.perm_ext_iff_of_nodup hnd (G.nodup_liveEvents lv)).mpr fun e => by
        rw [hmem, mem_liveEvents]
    exact ⟨l, FinReach.mem_perms_of_perm _ hp, hnd, fun e he => (hmem e).mp he,
      fun e he => (hmem e).mpr ((G.mem_liveEvents lv e).mp he),
      fun a ha c hc => hord a c ha hc, hap⟩
  · rintro ⟨l, -, hnd, hin, hall, hord, hap⟩
    exact ⟨l, hnd, fun e => ⟨hin e, fun he => hall e ((G.mem_liveEvents lv e).mpr he)⟩,
      fun a c ha hc => hord a ha c hc, hap⟩

/-- **The order of `R⁺` is decidable on a graph whose coherence is.** -/
def decAddrOkR (hco : ∀ a c, Decidable (G.co a c)) : Decidable (G.AddrOkR lv rr) :=
  have : DecidableRel (G.LiveStep lv) := G.decLiveStep lv hco
  have : ∀ a c, Decidable (Relation.TransGen (G.LiveStep lv) a c) :=
    FinReach.decTransGen G.events (fun _ _ h => G.liveStep_mem lv h)
  decidable_of_iff _ (G.addrOkR_iff_perms lv rr).symm

omit [DecidableEq B] [DecidableEq Md] [DecidableEq X] [DecidableEq V] [DecidableEq O] in
/-- An open event, through a dangling read among the events of the graph. -/
theorem open_iff (a : Eid) : G.Open lv a ↔
    ∃ r ∈ G.events, G.Dangles r ∧ (r = a ∨ Relation.TransGen (G.LiveStep lv) r a) :=
  ⟨fun ⟨r, ⟨hm, hw⟩, h⟩ => ⟨r, (mem_events r).mpr hm, ⟨hm, hw⟩, h⟩,
    fun ⟨r, _, hr, h⟩ => ⟨r, hr, h⟩⟩

omit [DecidableEq Md] [DecidableEq X] [DecidableEq V] [DecidableEq O] in
/-- **`AddrOk` over the permutations of the liveness events.** -/
theorem addrOk_iff_perms (hb : Rel) :
    G.AddrOk lv rr hb ↔ ∃ l ∈ FinReach.perms (G.liveEvents lv), l.Nodup ∧ (∀ e ∈ l, G.IsLive lv e) ∧
      (∀ e ∈ G.liveEvents lv, e ∈ l) ∧
      (∀ a ∈ l, ∀ c ∈ l, ¬ G.Open lv a → Relation.TransGen (G.LiveStep lv) a c →
        ¬ Relation.TransGen (G.LiveStep lv) c a → Before l a c) ∧
      (∀ a ∈ l, ∀ c ∈ l, Relation.TransGen (G.LocHb lv hb) a c → Before l a c) ∧
      G.ApartAlong lv rr l := by
  constructor
  · rintro ⟨l, hnd, hmem, hord, hordHb, hap⟩
    have hp : l.Perm (G.liveEvents lv) :=
      (List.perm_ext_iff_of_nodup hnd (G.nodup_liveEvents lv)).mpr fun e => by
        rw [hmem, mem_liveEvents]
    exact ⟨l, FinReach.mem_perms_of_perm _ hp, hnd, fun e he => (hmem e).mp he,
      fun e he => (hmem e).mpr ((G.mem_liveEvents lv e).mp he),
      fun a ha c hc => hord a c ha hc, fun a ha c hc => hordHb a c ha hc, hap⟩
  · rintro ⟨l, -, hnd, hin, hall, hord, hordHb, hap⟩
    exact ⟨l, hnd, fun e => ⟨hin e, fun he => hall e ((G.mem_liveEvents lv e).mpr he)⟩,
      fun a c ha hc => hord a ha c hc, fun a c ha hc => hordHb a ha c hc, hap⟩

omit [DecidableEq B] [DecidableEq Md] [DecidableEq X] [DecidableEq V] [DecidableEq O] in
theorem locHb_mem {hb : Rel} {a c : Eid} (h : G.LocHb lv hb a c) : c ∈ G.events :=
  (mem_events c).mpr h.2.1

/-- **`AddrOk` is decidable on a graph whose coherence and happens-before are.** The closures of
`R` and of `hb ∪ co_L ∪ fr_L` are computed once per graph, as reach lists (`FinReach.reachTbl`),
and every query of the search over permutations looks one up (`FinReach.decTransGenOf`). -/
def decAddrOk (hco : ∀ a c, Decidable (G.co a c)) {hb : Rel} (hhb : ∀ a c, Decidable (hb a c)) :
    Decidable (G.AddrOk lv rr hb) :=
  have : DecidableRel (G.LiveStep lv) := G.decLiveStep lv hco
  -- each closure is computed once, as reach lists, and every query of the search looks it up
  have : ∀ a c, Decidable (Relation.TransGen (G.LiveStep lv) a c) :=
    FinReach.decTransGenOf G.events (fun _ _ h => G.liveStep_mem lv h)
      (fun _ _ h => (mem_events _).mpr h.1) (FinReach.reachTbl G.events fun x y =>
        decide (G.LiveStep lv x y)) rfl
  have : ∀ r w, Decidable (G.fr r w) := fun r w => decidable_of_iff _ (fr_iff G r w).symm
  have : DecidableRel (G.LocHb lv hb) := fun a c => by unfold LocHb; infer_instance
  have : ∀ a c, Decidable (Relation.TransGen (G.LocHb lv hb) a c) :=
    FinReach.decTransGenOf G.events (fun _ _ h => G.locHb_mem lv h)
      (fun _ _ h => (mem_events _).mpr h.1) (FinReach.reachTbl G.events fun x y =>
        decide (G.LocHb lv hb x y)) rfl
  have : ∀ a, Decidable (G.Open lv a) := fun a => decidable_of_iff _ (G.open_iff lv a).symm
  decidable_of_iff _ (G.addrOk_iff_perms lv rr hb).symm

/-- **Whether a cycle of `R` passes through a liveness event is decidable** on a graph whose
coherence is: the restriction under which, with no dangling read, `AddrOk` is the order of `R⁺`. -/
def decNoLiveCycle (hco : ∀ a c, Decidable (G.co a c)) : Decidable (G.NoLiveCycle lv) :=
  have : DecidableRel (G.LiveStep lv) := G.decLiveStep lv hco
  have : ∀ a c, Decidable (Relation.TransGen (G.LiveStep lv) a c) :=
    FinReach.decTransGen G.events (fun _ _ h => G.liveStep_mem lv h)
  decidable_of_iff (∀ e ∈ G.liveEvents lv, ¬ Relation.TransGen (G.LiveStep lv) e e) (by
    simp only [mem_liveEvents]; rfl)

/-- **The order and a decided rule are decidable on a graph whose coherence and happens-before
are.** -/
def decLiveOk (hco : ∀ a c, Decidable (G.co a c)) {hb : Rel} (hhb : ∀ a c, Decidable (hb a c))
    (hrr : Decidable (rr.holds G)) : Decidable (G.LiveOk lv rr hb) :=
  have := G.decAddrOk lv rr hco hhb
  inferInstanceAs (Decidable (_ ∧ _))

end Dec

end Graph

/-! ## Closed parts -/

namespace Graph

variable {Md X V O : Type} {G : Graph Md X V O}

/-- **`G'` is a closed part of `G`**: its labels, reads-from and coherence are those of `G`'s
restriction to a part closed along `po ∪ rf` (`restrict`, `PorfClosed`), whatever its number of
threads. The graph of each prefix of a log re-ordered along `po ∪ rf` is one of the log's
(`Binding.everyPrefix_of_prefixesClosed`). -/
def ClosedPart (G' G : Graph Md X V O) : Prop :=
  ∃ n, G.PorfClosed n ∧ G'.lab = (G.restrict n).lab ∧ G'.rf = (G.restrict n).rf ∧
    G'.co = (G.restrict n).co

/-- **A closed part holds every `po ∪ rf` path into it.** -/
theorem PorfClosed.transGen {n : Nat → Nat} (hn : G.PorfClosed n) {a c : Eid}
    (h : Relation.TransGen G.porfStep a c) (hc : c.idx < n c.tid) : a.idx < n a.tid := by
  induction h with
  | single h => exact hn _ _ h hc
  | tail _ h ih => exact ih (hn _ _ h hc)

/-- **Happens-before is local**: it is a `po ∪ rf` path, and a closed part computes it between its
events exactly (RC11's and SC's are, `Graph.hbLocal_rc11`, `Graph.hbLocal_sc`). A judgement read
through it whose witnesses happen before the events they judge keeps holding on closed parts, which
hold those witnesses; one that asks for events after a kept one need not. -/
def HbLocal (hb : Graph Md X V O → Rel) : Prop :=
  (∀ G a c, hb G a c → Relation.TransGen G.porfStep a c) ∧
    ∀ G G' : Graph Md X V O, G.Wf → G'.ClosedPart G → ∀ a c, G'.mem a → G'.mem c →
      (hb G' a c ↔ hb G a c)

end Graph

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency
/-! ## On every prefix of a binding's log -/

namespace Binding

variable {Q : Type → Type} {Err E Md X V O : Type} (b : Binding Q Err E Md X V O) [DecidableEq X]

/-- **A judgement of the graph of every prefix of a run**: a run that ends is accepted when the
graph of each prefix of its log has `P`; a run that does not end, when the graph of each finite
prefix has it. -/
def everyPrefix (P : Graph Md X V O → Prop) : RunModel (Ev E (Access X V b.AMd))
  | .fin L => ∀ n, P (b.graph (L.take n))
  | .inf s => ∀ n, P (b.graph (Run.pre s n))

/-- **Checking every prefix is prefix-closed**, whatever the property. -/
theorem everyPrefix_prefixClosed (P : Graph Md X V O → Prop) :
    PrefixClosed fun L => b.everyPrefix P (.fin L) :=
  prefixClosed_take fun L => P (b.graph L)

/-- **A run that does not end is accepted iff each of its finite prefixes is.** -/
theorem everyPrefix_inf_iff (P : Graph Md X V O → Prop) (s : Nat → Ev E (Access X V b.AMd)) :
    b.everyPrefix P (.inf s) ↔ ∀ n, b.everyPrefix P (.fin (Run.pre s n)) := by
  constructor
  · intro h n m
    by_cases hm : m ≤ n
    · rw [Run.pre_take s hm]; exact h m
    · rw [List.take_of_length_le (by simp; omega)]; exact h n
  · intro h n
    have := h n n
    rwa [List.take_of_length_le (by simp)] at this

/-- **The prefixes of a log are those of its first part and those that end in its second.** -/
theorem everyPrefix_append_iff (P : Graph Md X V O → Prop) (A B : List (Ev E (Access X V b.AMd))) :
    b.everyPrefix P (.fin (A ++ B)) ↔
      b.everyPrefix P (.fin A) ∧ ∀ j, j ≤ B.length → P (b.graph (A ++ B.take j)) := by
  constructor
  · intro h
    refine ⟨fun n => ?_, fun j _ => ?_⟩
    · by_cases hn : n ≤ A.length
      · have := h n; rwa [List.take_append_of_le_length hn] at this
      · have := h A.length
        rw [List.take_left] at this
        rwa [List.take_of_length_le (by omega)]
    · have := h (A.length + j)
      rwa [List.take_length_add_append] at this
  · rintro ⟨hA, hB⟩ n
    by_cases hn : n ≤ A.length
    · rw [List.take_append_of_le_length hn]; exact hA n
    · have e : n = A.length + (n - A.length) := by omega
      rw [e, List.take_length_add_append]
      by_cases hj : n - A.length ≤ B.length
      · exact hB _ hj
      · rw [List.take_of_length_le (show B.length ≤ n - A.length by omega)]
        have := hB B.length (Nat.le_refl _)
        rwa [List.take_of_length_le (Nat.le_refl _)] at this

/-- **A log whose last move is judged filtered keeps the verdicts on the prefixes before that
move**: the filtered log is accepted when the unfiltered one is and the prefixes that end inside
the filtered move are. -/
theorem everyPrefix_filter_last (P : Graph Md X V O → Prop) {A l : List (Ev E (Access X V b.AMd))}
    (keep : Ev E (Access X V b.AMd) → Bool) (h : b.everyPrefix P (.fin (A ++ l)))
    (hl : ∀ j, j ≤ (l.filter keep).length → P (b.graph (A ++ (l.filter keep).take j))) :
    b.everyPrefix P (.fin (A ++ l.filter keep)) :=
  (b.everyPrefix_append_iff P A _).mpr ⟨((b.everyPrefix_append_iff P A l).mp h).1, hl⟩

/-- **A judgement of every prefix of a finite log is decidable** when the property is, on the
graphs of logs. -/
def decEveryPrefix (P : Graph Md X V O → Prop) (hP : ∀ L, Decidable (P (b.graph L)))
    (L : List (Ev E (Access X V b.AMd))) : Decidable (b.everyPrefix P (.fin L)) :=
  decidable_of_iff (∀ n, n < L.length + 1 → P (b.graph (L.take n))) (by
    constructor
    · intro h n
      by_cases hn : n < L.length + 1
      · exact h n hn
      · rw [List.take_of_length_le (show L.length ≤ n by omega)]
        have := h L.length (by omega)
        rwa [List.take_of_length_le (Nat.le_refl _)] at this
    · exact fun h n _ => h n)

/-- **The coherence of a log's graph is decidable** when the keys' order is. -/
def decCo (hlt : ∀ x y : b.K, Decidable (x < y)) (L : List (Ev E (Access X V b.AMd))) (a c : Eid) :
    Decidable ((b.graph L).co a c) :=
  have : ∀ x y : Option b.K, Decidable (∃ ka kb, x = some ka ∧ y = some kb ∧ ka < kb) :=
    fun x y => match x, y with
    | some ka, some kb =>
      if h : ka < kb then .isTrue ⟨ka, kb, rfl, rfl, h⟩
      else .isFalse fun ⟨_, _, h1, h2, h3⟩ => by cases h1; cases h2; exact h h3
    | none, _ => .isFalse fun ⟨_, _, h1, _⟩ => by cases h1
    | some _, none => .isFalse fun ⟨_, _, _, h2, _⟩ => by cases h2
  by unfold Binding.graph poolGraph; infer_instance

variable {B : Type} [DecidableEq B]

/-- **Address reuse judged on every prefix** of a binding's runs, through the liveness view `lv`:
the order, which exempts two blocks the reuse rule `rr` manages, and `rr`'s judgement, on the graph
of each prefix of the log (`Graph.LiveOk`), with the model's happens-before on that graph
(`SplitModel.hb`). An instance intersects its judgement with it. A run that does not end is judged
on its finite prefixes, where an endless chain of reads from later writes can leave a genuine
overlap accepted (the module doc's *Infinite runs*). -/
def addrOk (lv : LiveView Md X V O B) (rr : ReuseRule Md X V O B) :
    RunModel (Ev E (Access X V b.AMd)) :=
  b.everyPrefix fun G => G.LiveOk lv rr (b.model.hb G)

/-- **Address reuse judged on every prefix is decidable on a finite log** when the keys' order,
the model's happens-before and the rule on the graphs of logs are. -/
def decAddrOk [DecidableEq Md] [DecidableEq V] [DecidableEq O]
    (hlt : ∀ x y : b.K, Decidable (x < y)) (hhb : ∀ G a c, Decidable (b.model.hb G a c))
    (lv : LiveView Md X V O B) (rr : ReuseRule Md X V O B)
    (hrr : ∀ L, Decidable (rr.holds (b.graph L))) (L : List (Ev E (Access X V b.AMd))) :
    Decidable (b.addrOk lv rr (.fin L)) :=
  b.decEveryPrefix (fun G => G.LiveOk lv rr (b.model.hb G))
    (fun L' => (b.graph L').decLiveOk lv rr (b.decCo hlt L') (hhb _) (hrr L')) L

/-- **Address reuse judged on every prefix is prefix-closed.** -/
theorem addrOk_prefixClosed (lv : LiveView Md X V O B) (rr : ReuseRule Md X V O B) :
    PrefixClosed fun L => b.addrOk lv rr (.fin L) :=
  b.everyPrefix_prefixClosed _

end Binding

end FVM.Memory.Binding
