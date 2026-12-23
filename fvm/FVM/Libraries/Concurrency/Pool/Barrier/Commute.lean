import FVM.Libraries.Concurrency.Pool.Barrier.Basic

/-!
# Barrier operations that commute

Two threads' operations on one barrier always touch a common object, the barrier, so a re-ordering
that keeps the order of every thread and barrier never swaps them. Yet a phase counts its arrivals
and members gone, so two of its operations that complete nothing add to the count in either order.
This module states when (docs: pool, "Barrier operations that commute"):

* **A barrier operation** (`BarOp`): an arrival, with its key and the count it names, or a drop.
  An arrival may also be an operation on the phase's pending count alone (`BarOp.arrives` false):
  it counts no arrival and names no count, and only changes the pending count (`BarOp.tx`).
  The barrier answers an operation when it is allowed (`BarOp.Allowed`), with it recorded and the
  phase closed if complete (`BarOp.apply_ok_iff`).
* **Two barriers equal up to order** (`Bar.Perm`): the same but for the order of the phase's
  arrivals and of the members gone, which the barrier reads only as sets and counts; the barrier
  answers each operation alike on both, and faults for the same reason (`BarOp.apply_perm`,
  `BarOp.apply_perm_error`).
* **Two operations commute within their phase** (`BarOp.commute`): when the first completes no
  phase and the second, counted first, would complete none either, in the other order both are
  answered, each records the phase it recorded before, and the two barriers they end in are equal
  up to order. Those two conditions are exactly when both orders leave the phase open
  (`BarOp.commute_iff`); that theorem does not say that no other pair commutes in another sense.
  The checks that read the pending count and the completion (`BarOp.Fits`: a bound an operation
  names, an arrival that must not complete its phase, one that must not exceed what its phase still
  expects) may pass in one order and not in the other,
  so `commute` asks them of the other order. Pending counts add up in either order. When the first is an arrival, two counts that leave the
  phase's count the same (neither names one, both name the same, or the phase has one already),
  and two operations that change the pending count alike, give the second condition
  (`BarOp.full_record_of_arrive`): an arrival counts one, and any operation at most one. A drop
  first does not give it: a drop by a member that arrived in the phase counts in the next phase
  only, so it may complete nothing where the other operation, counted first, completes the phase.
  Two drops whose events log them at one phase give both conditions (`BarOp.drops_open`): their
  members both arrived in the phase or neither did. When the second operation
  completes the phase, they end in the same barrier, unless both are drops, whose order the
  members gone keep (`BarOp.commute_eq`); two arrivals end alike but for the order of the phase's
  arrivals (`Bar.arrive_commute`). The kind of an arrival or a drop plays no part: the barrier does
  not read it.

Each condition is needed. When the first operation completes its phase, the second records the
next phase, and swapped it would record this one. When the second, counted first, would complete
the phase, as an arrival that names a smaller count may, it records this phase and the first the
next. An arrival and then a drop of one thread do not commute: once the thread has gone it may not
arrive; two arrivals of one thread do. The barriers are equal up to order only: the phase's
arrivals are kept in the order they came.

**Credits.** Operations that commute because their effects on a shared object commute, rather than
because they touch disjoint objects, follow the commutativity of operations on abstract data types
of W. E. Weihl, "Commutativity-Based Concurrency Control for Abstract Data Types", IEEE
Transactions on Computers 37(12), 1988 (docs: credits, "The pool").
-/

namespace FVM.Concurrency

/-- **A barrier operation** of a thread (docs: pool, "The barrier object"): an arrival, as the
barrier reads it (`BarArr`, `Bar.arrive`), or a drop (`Bar.drop`). The kind of either is not part
of it: the barrier does not read it. -/
inductive BarOp where
  /-- thread `i` makes the arrival `a`, with its key and the count it names -/
  | arrive (i : Tid) (a : BarArr)
  /-- thread `i` leaves the members for good -/
  | drop (i : Tid)
  deriving DecidableEq, Repr

namespace BarOp

/-- **The arrival an operation makes**, as the barrier reads it; none for a drop. -/
def arr? : BarOp → Option BarArr
  | .arrive _ a => some a
  | .drop _ => none

/-- The thread that makes the operation. -/
def tid : BarOp → Tid
  | .arrive i _ => i
  | .drop i => i

/-- The count the operation names for its phase; a drop names none, nor does an operation on the
pending count alone, whose count the barrier does not read. -/
def need : BarOp → Option Nat
  | .arrive _ a => if a.arrives then a.need else none
  | .drop _ => none

/-- Whether the operation is a drop. -/
def isDrop : BarOp → Bool
  | .arrive .. => false
  | .drop _ => true

/-- **Whether the operation is an arrival the phase counts**: an arrival's `BarArr.arrives`; an
operation on the pending count alone and a drop are not. -/
def arrives : BarOp → Bool
  | .arrive _ a => a.arrives
  | .drop _ => false

/-- **The change the operation makes to its phase's pending count** (`BarArr.tx`); a drop makes
none. -/
def tx : BarOp → Int
  | .arrive _ a => a.tx
  | .drop _ => 0

/-- **The barrier's answer to an operation**: `Bar.arrive` or `Bar.drop`. -/
def apply : BarOp → Bar → Except BarFail Bar
  | .arrive i a, o => o.arrive i a
  | .drop i, o => o.drop i

/-- The barrier with the operation counted, before its phase may close (`Bar.settle`): an arrival
recorded (`Bar.record`), or the thread among the members gone (`Bar.recordDrop`). -/
def record : BarOp → Bar → Bar
  | .arrive i a, o => o.record i a
  | .drop i, o => o.recordDrop i

/-- **The phase an operation is logged at**, the first phase it may count in: an arrival's is the
barrier's phase; a drop's is that phase, or the next one when its member has arrived in it
(`Bar.dropPhase`). -/
def evPhase : BarOp → Bar → Nat
  | .arrive .., o => o.phase
  | .drop i, o => o.dropPhase i

/-- **The checks of an operation that read the pending count and the completion**
(`Bar.arrive`): an operation that names a bound leaves the pending count within it
(`BarArr.txOut`), an arrival that must not complete its phase does not complete it, and an arrival
that must not exceed what its phase still expects comes before the phase's arrivals are all in
(`Bar.excess`). A drop asks none. Unlike the other checks, these may pass in one order
of two operations and not in the other (`BarOp.commute`). -/
def Fits : BarOp → Bar → Prop
  | .arrive i a, o => a.txOut (o.tx + a.tx) = false ∧
      (a.arrives = true → a.noComplete = true → (o.record i a).full = false) ∧
      (a.arrives = true → o.excess a = false)
  | .drop _, _ => True

/-- **When the barrier answers an operation**: the thread has not gone; with exit order, an arrival
comes after no member has gone, and a drop while the phase has no arrival; at a strict barrier, an
arrival carries the key of every arrival of the phase; an arrival names no count that differs
from the phase's; an arrival that needs a test finds one (`Bar.untested`); the checks on the
pending count and the completion pass (`Fits`); and the barrier was not freed (`Bar.freed`). An
operation on the pending count alone is no arrival: only the first check, the bound and the free
apply to it. -/
def Allowed : BarOp → Bar → Prop
  | .arrive i a, o => i ∉ o.exited ∧ ¬(a.arrives = true ∧ o.exitOrd = true ∧ o.exited ≠ []) ∧
      (a.arrives = true → o.strict = true → ∀ p ∈ o.arrived, p.2.key = a.key) ∧
      (a.arrives = true → o.needClash a.need = false) ∧
      (a.arrives = true → o.untested a = false) ∧ (BarOp.arrive i a).Fits o ∧ o.freed = false
  | .drop i, o => i ∉ o.exited ∧ ¬(o.exitOrd = true ∧ o.arrived ≠ []) ∧ o.freed = false

/-- **The barrier answers an operation that is allowed**, with it recorded and the phase closed if
complete, and faults on any other. -/
theorem apply_ok_iff {x : BarOp} {o o' : Bar} :
    x.apply o = .ok o' ↔ x.Allowed o ∧ o' = (x.record o).settle := by
  cases x with
  | arrive i a =>
    simp only [apply, Allowed, Fits, record, Bar.arrive]
    split
    · simp_all
    split
    · simp_all
    split
    · simp_all
    split
    · rename_i h3
      simp only [Bool.and_eq_true, List.any_eq_true, bne_iff_ne, ne_eq] at h3
      obtain ⟨⟨ha, hs⟩, p, hp, hk⟩ := h3
      simp only [reduceCtorEq, false_iff]
      exact fun ⟨⟨_, _, hall, _⟩, _⟩ => hk (hall ha hs p hp)
    split
    · simp_all
    split
    · simp_all
    split
    · simp_all
    split
    · simp_all
    split
    · simp_all
    · rename_i h0 h1 h2 h3 h4 h5 he h6 h7
      simp only [Except.ok.injEq]
      refine ⟨fun h => ⟨⟨h1, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, by simpa using h0⟩, h.symm⟩,
        fun h => h.2.symm⟩
      · simpa using h2
      · simpa using h3
      · simpa using h4
      · simpa using h5
      · simpa using h6
      · simpa using h7
      · simpa using he
  | drop i =>
    simp only [apply, Allowed, record, Bar.drop]
    split
    · simp_all
    split
    · simp_all
    split
    · simp_all
    · rename_i h0 h1 h2
      simp only [Except.ok.injEq]
      exact ⟨fun h => ⟨⟨h1, by simpa using h2, by simpa using h0⟩, h.symm⟩, fun h => h.2.symm⟩

/-- Recording an operation keeps the phase. -/
@[simp] theorem record_phase (x : BarOp) (o : Bar) : (x.record o).phase = o.phase := by
  cases x with
  | arrive => simp [record]
  | drop => rfl

/-- Recording an arrival or a drop counts one more arrival or member gone; an operation on the
pending count alone counts none (`record_of_not`). -/
theorem record_length (x : BarOp) (o : Bar) (hx : x.arrives = true ∨ x.isDrop = true) :
    (x.record o).arrived.length + (x.record o).exited.length =
      o.arrived.length + o.exited.length + 1 := by
  cases x with
  | arrive i a =>
    simp only [arrives, isDrop, Bool.false_eq_true, or_false] at hx
    simp only [record, Bar.record_arrived o i hx, Bar.record_exited, List.length_append,
      List.length_singleton]
    omega
  | drop => simp only [record, Bar.recordDrop, List.length_append, List.length_singleton]; omega

/-- **An operation on the pending count alone** records only the change of the count: it counts no
arrival, adds no member gone and names no count. Provisional. -/
theorem record_of_not {x : BarOp} (hx : x.arrives = false) (hd : x.isDrop = false) (o : Bar) :
    x.record o = { o with tx := o.tx + x.tx } := by
  cases x with
  | arrive i a => exact Bar.record_of_not o i hx
  | drop => cases hd

/-- Recording an operation sets the phase's count to the one it names, if the phase has none. -/
@[simp] theorem record_need (x : BarOp) (o : Bar) : (x.record o).need = o.need.or x.need := by
  cases x with
  | arrive i a => cases ha : a.arrives <;> simp [record, need, Bar.record_need, ha]
  | drop => simp [record, need]

/-- **Recording an operation changes the phase's pending count by the change it makes** (`tx`):
changes add up, so two operations leave the same pending count in either order. Provisional. -/
@[simp] theorem record_tx (x : BarOp) (o : Bar) : (x.record o).tx = o.tx + x.tx := by
  cases x with
  | arrive => simp [record, tx]
  | drop => simp [record, tx]

/-- Recording an operation keeps the expected number. -/
@[simp] theorem record_expected (x : BarOp) (o : Bar) : (x.record o).expected = o.expected := by
  cases x with
  | arrive => simp [record]
  | drop => rfl

/-- Recording an operation keeps exit order. -/
@[simp] theorem record_exitOrd (x : BarOp) (o : Bar) : (x.record o).exitOrd = o.exitOrd := by
  cases x with
  | arrive => simp [record]
  | drop => rfl

/-- Recording an operation keeps whether the barrier is strict. -/
@[simp] theorem record_strict (x : BarOp) (o : Bar) : (x.record o).strict = o.strict := by
  cases x with
  | arrive => simp [record]
  | drop => rfl

/-- Recording an operation keeps the phase's arrivals, and may add one. -/
theorem arrived_sub_record (x : BarOp) (o : Bar) : o.arrived ⊆ (x.record o).arrived := by
  cases x with
  | arrive i a =>
    cases ha : a.arrives
    · simp only [record, Bar.record_arrived_of_not o i ha]; exact List.Subset.refl _
    · simp only [record, Bar.record_arrived o i ha]; exact List.subset_append_left _ _
  | drop => exact List.Subset.refl _

/-- Recording an operation keeps the members gone, and may add one. -/
theorem exited_sub_record (x : BarOp) (o : Bar) : o.exited ⊆ (x.record o).exited := by
  cases x with
  | arrive i a => simp only [record, Bar.record_exited]; exact List.Subset.refl _
  | drop => exact List.subset_append_left _ _

/-- Provisional: recording an operation keeps whether a test observed the phase before. -/
@[simp] theorem record_tested (x : BarOp) (o : Bar) : (x.record o).tested = o.tested := by
  cases x with
  | arrive => simp [record]
  | drop => simp [record]

/-- Provisional: recording an operation keeps whether the barrier was freed. -/
@[simp] theorem record_freed (x : BarOp) (o : Bar) : (x.record o).freed = o.freed := by
  cases x with
  | arrive => simp [record]
  | drop => simp [record]

/-- **Whether an arrival lacks its test reads the phase and `tested` only**, which recording an
operation keeps. Provisional. -/
@[simp] theorem untested_record (x : BarOp) (o : Bar) (a : BarArr) :
    (x.record o).untested a = o.untested a := by
  simp [Bar.untested]

end BarOp

/-- **Two barriers equal up to order**: `o'` is `o` with the phase's arrivals and the members gone
in another order. The barrier reads the arrivals only for who arrived, their keys and number, and
the members gone for who and how many, so it answers each operation alike on both
(`BarOp.apply_perm`). -/
def Bar.Perm (o o' : Bar) : Prop :=
  ∃ A X, o' = { o with arrived := A, exited := X } ∧ o.arrived.Perm A ∧ o.exited.Perm X

namespace Bar.Perm

/-- A barrier is equal up to order to itself. -/
theorem refl (o : Bar) : o.Perm o := ⟨o.arrived, o.exited, rfl, .refl _, .refl _⟩

/-- Equality up to order is symmetric. -/
theorem symm {o o' : Bar} (h : o.Perm o') : o'.Perm o := by
  obtain ⟨A, X, rfl, hA, hX⟩ := h
  exact ⟨o.arrived, o.exited, rfl, hA.symm, hX.symm⟩

/-- Equality up to order is transitive. -/
theorem trans {o₁ o₂ o₃ : Bar} (h₁ : o₁.Perm o₂) (h₂ : o₂.Perm o₃) :
    o₁.Perm o₃ := by
  obtain ⟨A, X, rfl, hA, hX⟩ := h₁
  obtain ⟨A', X', rfl, hA', hX'⟩ := h₂
  exact ⟨A', X', rfl, hA.trans hA', hX.trans hX'⟩

/-- Barriers equal up to order are at one phase. -/
theorem phase {o o' : Bar} (h : o.Perm o') : o'.phase = o.phase := by
  obtain ⟨A, X, rfl, -, -⟩ := h; rfl

/-- Provisional: barriers equal up to order have the same named phases. -/
theorem named {o o' : Bar} (h : o.Perm o') : o'.named = o.named := by
  obtain ⟨A, X, rfl, -, -⟩ := h; rfl

/-- Provisional: barriers equal up to order give every leave the same drops to follow. -/
theorem dropsFrom {o o' : Bar} (h : o.Perm o') : o'.dropsFrom = o.dropsFrom :=
  funext fun _ => Bar.dropsFrom_congr fun _ _ => by rw [h.named]

/-- Barriers equal up to order have the same count and pending count, and are complete
together. -/
theorem full {o o' : Bar} (h : o.Perm o') : o'.full = o.full := by
  obtain ⟨A, X, rfl, hA, hX⟩ := h
  simp only [Bar.full, Bar.counted, hA.length_eq, hX.length_eq]

/-- Barriers equal up to order log an operation at one phase. -/
theorem evPhase {o o' : Bar} (h : o.Perm o') (x : BarOp) : x.evPhase o' = x.evPhase o := by
  cases x with
  | arrive => exact h.phase
  | drop i =>
    have hf := h.full
    obtain ⟨A, X, rfl, hA, -⟩ := h
    have hm : i ∈ A.map Prod.fst ↔ i ∈ o.arrived.map Prod.fst := ((hA.map Prod.fst).mem_iff).symm
    simp only [BarOp.evPhase, Bar.dropPhase] at hf ⊢
    simp only [hf, hm]

/-- **Closing a phase keeps equality up to order.** -/
theorem settle {o o' : Bar} (h : o.Perm o') : o.settle.Perm o'.settle := by
  have hf := h.full
  obtain ⟨A, X, rfl, hA, hX⟩ := h
  unfold Bar.settle
  rw [hf]
  cases o.full
  · exact ⟨A, X, rfl, hA, hX⟩
  · exact ⟨[], X, rfl, .refl _, hX⟩

/-- **A test keeps equality up to order**: it reads the phase only, and changes `tested` alike.
Provisional. -/
theorem observe {o o' : Bar} (h : o.Perm o') (sel : BarSel) :
    (o.observe sel).Perm (o'.observe sel) := by
  obtain ⟨A, X, rfl, hA, hX⟩ := h
  refine ⟨A, X, ?_, by simpa using hA, by simpa using hX⟩
  have ht' : ({ o with arrived := A, exited := X } : Bar).testDone sel = o.testDone sel :=
    Bar.testDone_congr rfl sel
  unfold Bar.observe
  by_cases ht : o.testDone sel = some (o.phase - 1) <;> simp [ht, ht']

/-- Provisional: barriers equal up to order are freed alike. -/
theorem freed {o o' : Bar} (h : o.Perm o') : o'.freed = o.freed := by
  obtain ⟨A, X, rfl, -, -⟩ := h; rfl

/-- **A free keeps equality up to order**: it changes the flag `freed` alike. Provisional. -/
theorem free {o o' : Bar} (h : o.Perm o') :
    ({ o with freed := true } : Bar).Perm { o' with freed := true } := by
  obtain ⟨A, X, rfl, hA, hX⟩ := h
  exact ⟨A, X, rfl, hA, hX⟩

/-- Barriers equal up to order have one id. -/
theorem id {o o' : Bar} (h : o.Perm o') : o'.id = o.id := by
  obtain ⟨A, X, rfl, -, -⟩ := h; rfl

/-- Barriers equal up to order are strict alike. -/
theorem strict {o o' : Bar} (h : o.Perm o') : o'.strict = o.strict := by
  obtain ⟨A, X, rfl, -, -⟩ := h; rfl

/-- **Barriers equal up to order whose arrivals and members gone are in the same order are
equal.** -/
theorem eq {o o' : Bar} (h : o.Perm o') (ha : o'.arrived = o.arrived)
    (hx : o'.exited = o.exited) : o' = o := by
  obtain ⟨A, X, rfl, -, -⟩ := h
  simp only at ha hx
  subst ha hx
  rfl

end Bar.Perm

namespace BarOp

/-- Recording an operation keeps equality up to order. -/
theorem record_perm (x : BarOp) {o o' : Bar} (h : o.Perm o') : (x.record o).Perm (x.record o') := by
  obtain ⟨A, X, rfl, hA, hX⟩ := h
  cases x with
  | arrive i a =>
    obtain ⟨k, n, t, b, nc, tb, nt⟩ := a
    cases b
    · exact ⟨A, X, rfl, hA, hX⟩
    · exact ⟨A ++ [(i, _)], X, rfl, hA.append_right _, hX⟩
  | drop i =>
    refine ⟨A, X ++ [i], ?_, hA, hX.append_right _⟩
    simp only [record, Bar.recordDrop, ((hA.map Prod.fst).mem_iff (a := i))]

/-- **Whether a pending count lies outside an operation's bound reads only the bound.**
Provisional. -/
theorem _root_.FVM.Concurrency.BarArr.txOut_congr {a a' : BarArr} (h : a'.txBound = a.txBound)
    (t : Int) : a'.txOut t = a.txOut t := by
  simp only [BarArr.txOut, h]

/-- **An operation is allowed alike at two barriers equal up to order.** -/
theorem allowed_perm {x : BarOp} {o o' : Bar} (h : o.Perm o') (hx : x.Allowed o) :
    x.Allowed o' := by
  have hf := (record_perm x h).full
  obtain ⟨A, X, rfl, hA, hX⟩ := h
  cases x with
  | arrive i a =>
    obtain ⟨h1, h2, h3, h4, h5, ⟨h6, h7, h9⟩, h8⟩ := hx
    refine ⟨fun hi => h1 (hX.mem_iff.mpr hi), fun ⟨ha, he, hn⟩ => h2 ⟨ha, he, ?_⟩,
      fun ha hs p hp => h3 ha hs p (hA.mem_iff.mpr hp), h4, h5,
      ⟨h6, fun ha hn => ?_, fun ha => ?_⟩, h8⟩
    · intro h0; apply hn; simp_all
    · exact hf.trans (h7 ha hn)
    · have := h9 ha
      simp only [Bar.excess, Bar.counted, hA.length_eq, hX.length_eq] at this ⊢
      exact this
  | drop i =>
    obtain ⟨h1, h2, h3⟩ := hx
    refine ⟨fun hi => h1 (hX.mem_iff.mpr hi), fun ⟨he, hn⟩ => h2 ⟨he, ?_⟩, h3⟩
    intro h0; apply hn; simp_all

/-- **The barrier answers an operation alike at two barriers equal up to order**, and ends in two
barriers equal up to order. -/
theorem apply_perm {x : BarOp} {o o' o₁ : Bar} (h : o.Perm o') (h₁ : x.apply o = .ok o₁) :
    ∃ o₁', x.apply o' = .ok o₁' ∧ o₁.Perm o₁' := by
  obtain ⟨hx, rfl⟩ := apply_ok_iff.mp h₁
  exact ⟨_, apply_ok_iff.mpr ⟨allowed_perm h hx, rfl⟩, (record_perm x h).settle⟩

/-- **A barrier faults alike at two barriers equal up to order**, for the same reason: each check
reads the arrivals and the members gone only for who is among them, their keys and how many there
are. -/
theorem apply_perm_error {x : BarOp} {o o' : Bar} {w : BarFail} (h : o.Perm o')
    (hf : x.apply o = .error w) : x.apply o' = .error w := by
  obtain ⟨A, X, rfl, hA, hX⟩ := h
  have e1 : ∀ t, (t ∈ X) = (t ∈ o.exited) := fun t => propext hX.mem_iff.symm
  cases x with
  | arrive i a =>
    have e2 : ({ o with arrived := A, exited := X } : Bar).needClash a.need = o.needClash a.need :=
      rfl
    have e3 : ({ o with arrived := A, exited := X } : Bar).untested a = o.untested a := rfl
    have e4 : (({ o with arrived := A, exited := X } : Bar).record i a).full =
        (o.record i a).full := (record_perm (.arrive i a) ⟨A, X, rfl, hA, hX⟩).full
    have e5 : ({ o with arrived := A, exited := X } : Bar).excess a = o.excess a := by
      simp only [Bar.excess, Bar.counted, hA.length_eq, hX.length_eq]
    simp only [apply, Bar.arrive, e1, e2, e3, e4, e5, ← hX.isEmpty_eq, ← hA.any_eq] at hf ⊢
    revert hf
    (repeat' split) <;> simp
  | drop i =>
    simp only [apply, Bar.drop, e1, ← hA.isEmpty_eq] at hf ⊢
    (repeat' split) <;> simp_all

/-- An operation the barrier answers keeps its id. -/
theorem apply_id {x : BarOp} {o o₁ : Bar} (h : x.apply o = .ok o₁) : o₁.id = o.id := by
  cases x
  · exact Bar.arrive_id h
  · exact Bar.drop_id h

/-- **An operation the barrier answers never lowers the phase.** -/
theorem apply_phase {x : BarOp} {o o₁ : Bar} (h : x.apply o = .ok o₁) : o.phase ≤ o₁.phase := by
  cases x
  · rcases Bar.arrive_phase h with h | h <;> omega
  · rcases Bar.drop_phase h with h | h <;> omega

/-- **An operation keeps what a leave of a completed phase follows** (`Bar.dropsFrom`).
Provisional. -/
theorem apply_dropsFrom {x : BarOp} {o o₁ : Bar} (h : x.apply o = .ok o₁) {m : Nat}
    (hm : m < o.phase) : o₁.dropsFrom m = o.dropsFrom m := by
  cases x
  · exact Bar.dropsFrom_arrive h hm
  · exact Bar.dropsFrom_drop h hm

end BarOp

/-! ## Two operations that commute -/

namespace Bar

/-- A phase that is not complete stays open when the barrier settles. -/
theorem settle_of_not_full {o : Bar} (h : o.full = false) :
    o.settle = o := by
  simp [Bar.settle, h]

/-- **A barrier whose phase stays when it settles was not complete.** -/
theorem not_full_of_settle {o : Bar} (h : o.settle.phase = o.phase) :
    o.full = false := by
  unfold Bar.settle at h; split at h <;> simp_all

/-- Whether a count clashes reads only the phase's count. -/
theorem needClash_of_need {o o' : Bar} (h : o'.need = o.need) (m : Option Nat) :
    o'.needClash m = o.needClash m := by
  unfold Bar.needClash; rw [h]

/-- A count that clashes with none once the phase's count may be set clashes with none before. -/
theorem needClash_of_or {o o' : Bar} {n m : Option Nat} (hn : o'.need = o.need.or n)
    (h : o'.needClash m = false) : o.needClash m = false := by
  cases m with
  | none => rfl
  | some k => cases ho : o.need <;> simp_all [Bar.needClash]

/-- A count that clashes with none of the phase's clashes with none once the phase's count is set by
it. -/
theorem needClash_or_self {o : Bar} {n : Option Nat} (h : o.needClash n = false) :
    { o with need := o.need.or n }.needClash n = false := by
  cases n <;> cases hn : o.need <;> simp_all [Bar.needClash]


/-- Closing a phase keeps the members gone. -/
@[simp] theorem settle_exited (o : Bar) : o.settle.exited = o.exited := by
  unfold Bar.settle; split <;> rfl

/-- **A barrier whose phase closes when it settles has no arrival left.** -/
theorem settle_arrived {o : Bar} (h : o.settle.phase ≠ o.phase) : o.settle.arrived = [] := by
  unfold Bar.settle at h ⊢; split at h <;> simp_all

/-- **Two counts that each clash with nothing before them** set the phase's count alike in either
order, and the first clashes with nothing once the second is set: two counts both named are
equal. -/
theorem needClash_swap {o o₁ o₂ : Bar} {n m : Option Nat} (h₁ : o₁.need = o.need.or n)
    (h₂ : o₂.need = o.need.or m) (hn : o.needClash n = false) (hm : o₁.needClash m = false) :
    o₂.needClash n = false ∧ (o.need.or n).or m = (o.need.or m).or n := by
  simp only [Bar.needClash] at *
  rw [h₁] at hm
  rw [h₂]
  cases n <;> cases m <;> cases h : o.need <;> simp_all

end Bar

namespace BarOp

/-- A list with a member is not empty, nor any list that holds its members. -/
private theorem ne_nil_of_subset {α : Type} {l l' : List α} (hs : l ⊆ l') (hl : l ≠ []) :
    l' ≠ [] :=
  let ⟨_, ht⟩ := List.exists_mem_of_ne_nil _ hl
  List.ne_nil_of_mem (hs ht)

/-- Recording an operation keeps the count of members gone late, or adds one. -/
theorem record_late (x : BarOp) (o : Bar) :
    (x.record o).late = o.late ∨ (x.record o).late = o.late + 1 := by
  cases x with
  | arrive => exact .inl (Bar.record_late ..)
  | drop i => simp only [record, Bar.recordDrop]; split <;> simp

/-- Recording an operation adds at most one arrival. -/
private theorem record_arrived_length_le (x : BarOp) (o : Bar) :
    (x.record o).arrived.length ≤ o.arrived.length + 1 := by
  cases x with
  | arrive i a =>
    cases ha : a.arrives
    · simp [record, ha]
    · simp [record, ha]
  | drop => simp [record]

/-- Recording an operation adds at most one arrival or member gone. -/
private theorem record_length_le (x : BarOp) (o : Bar) :
    (x.record o).arrived.length + (x.record o).exited.length ≤
      o.arrived.length + o.exited.length + 1 := by
  cases hx : x.arrives || x.isDrop
  · simp only [Bool.or_eq_false_iff] at hx
    rw [record_of_not hx.1 hx.2]; exact Nat.le_succ _
  · exact Nat.le_of_eq (record_length x o (by simpa using hx))

/-- **An arrival that completes no phase, and an operation whose count leaves the phase's count
the same and which changes the pending count alike**: the operation, counted first, completes none
either, since an arrival counts one and an operation at most one (a drop by a member that arrived
in the phase counts none, nor does an operation on the pending count alone), and the two leave one
pending count. This is a sufficient condition for `commute`'s `(y.record o).full = false`: the first
is an arrival the phase counts (`hx`); neither names a count, both name the same, or the phase has
one (`hn`); and the two change the pending count by the same amount (`ht`). -/
theorem full_record_of_arrive {x y : BarOp} {o : Bar} (hx : x.arrives = true)
    (hn : o.need.or x.need = o.need.or y.need) (ht : x.tx = y.tx)
    (hf : (x.record o).full = false) : (y.record o).full = false := by
  have h1 := record_length x o (.inl hx)
  have h2 := record_length_le y o
  have h4 := record_arrived_length_le y o
  have h5 : (x.record o).arrived.length = o.arrived.length + 1 := by
    cases x with
    | arrive i a => simp [record, Bar.record_arrived o i hx]
    | drop => cases hx
  have hl : (x.record o).late = o.late := by
    cases x with
    | arrive => exact Bar.record_late ..
    | drop => cases hx
  have hn' : (y.record o).need = (x.record o).need := by rw [record_need, record_need, hn]
  have ht' : (y.record o).tx = (x.record o).tx := by rw [record_tx, record_tx, ht]
  unfold Bar.full Bar.counted at hf ⊢
  rw [hn', ht']
  cases htx : decide ((x.record o).tx = 0)
  · rfl
  · simp only [htx, Bool.true_and] at hf ⊢
    split <;> rename_i e <;> simp only [e, record_expected, decide_eq_false_iff_not,
      Nat.not_le] at hf ⊢ <;> rcases record_late y o with h3 | h3 <;> omega

/-- **An operation allowed after another is allowed before it**, when its checks on the pending
count and the completion pass before it (`hf`): recording an operation only adds an arrival or a
member gone, sets the phase's count if it had none, and keeps the phase and `tested`. -/
theorem allowed_of_record {x y : BarOp} {o : Bar} (hy : y.Allowed (x.record o)) (hf : y.Fits o) :
    y.Allowed o := by
  have hA := arrived_sub_record x o
  have hX := exited_sub_record x o
  cases y with
  | arrive j aj =>
    obtain ⟨h1, h2, h3, h4, h5, -, h8⟩ := hy
    simp only [record_exitOrd, record_strict] at h2 h3
    exact ⟨fun h => h1 (hX h), fun ⟨ha, he, hn⟩ => h2 ⟨ha, he, ne_nil_of_subset hX hn⟩,
      fun ha hs p hp => h3 ha hs p (hA hp),
      fun ha => Bar.needClash_of_or (record_need x o) (h4 ha),
      fun ha => by rw [← untested_record x]; exact h5 ha, hf, by simpa using h8⟩
  | drop j =>
    obtain ⟨h1, h2, h3⟩ := hy
    simp only [record_exitOrd] at h2
    exact ⟨fun h => h1 (hX h), fun ⟨he, hn⟩ => h2 ⟨he, ne_nil_of_subset hA hn⟩,
      by simpa using h3⟩

/-- **An operation that is allowed names no count that differs from the phase's**: an arrival names
none that does, and a drop or an operation on the pending count alone names none. Provisional. -/
theorem allowed_needClash {x : BarOp} {o : Bar} (hx : x.Allowed o) :
    o.needClash x.need = false := by
  cases x with
  | arrive i a =>
    cases ha : a.arrives
    · simp [need, ha]
    · simpa [need, ha] using hx.2.2.2.1 ha
  | drop => rfl

/-- **An operation allowed before another, which is allowed after it, is allowed after it in the
other order**, when its checks on the pending count and the completion pass there (`hf`), unless the
first is an arrival and the second a drop of the same thread: at a strict barrier the other arrival
carried this one's key, two counts both named are equal, and with exit order an arrival the phase
counts and a drop are never both allowed in one phase. -/
theorem allowed_swap {x y : BarOp} {o : Bar} (hxy : x.tid ≠ y.tid ∨ y.isDrop = false)
    (hx : x.Allowed o) (hy : y.Allowed (x.record o)) (hf : x.Fits (y.record o)) :
    x.Allowed (y.record o) := by
  have hn := (Bar.needClash_swap (record_need x o) (record_need y o) (allowed_needClash hx)
    (allowed_needClash hy)).1
  cases x with
  | arrive i ai =>
    obtain ⟨h1, h2, h3, h4, h5, -, h8⟩ := hx
    cases y with
    | arrive j aj =>
      obtain ⟨-, -, h3', -⟩ := hy
      refine ⟨by simpa [record] using h1, by simpa [record] using h2, fun ha hs p hp => ?_,
        fun ha => ?_, fun ha => by rw [untested_record]; exact h5 ha, hf, by simpa using h8⟩
      · simp only [record, Bar.record_strict] at hs hp
        cases haj : aj.arrives
        · rw [Bar.record_arrived_of_not o j haj] at hp
          exact h3 ha hs p hp
        · rw [Bar.record_arrived o j haj, List.mem_append, List.mem_singleton] at hp
          rcases hp with hp | rfl
          · exact h3 ha hs p hp
          · exact (h3' haj (by simpa [record] using hs) (i, ai) (by simp [record, ha])).symm
      · simpa [need, ha] using hn
    | drop j =>
      obtain ⟨-, h2', -⟩ := hy
      refine ⟨?_, fun ⟨ha, he, _⟩ => h2' ⟨by rw [record_exitOrd]; exact he, by simp [record, ha]⟩,
        h3, h4, h5, hf, by simpa using h8⟩
      simp only [record, Bar.recordDrop, List.mem_append, List.mem_singleton, not_or]
      exact ⟨h1, hxy.resolve_right (by simp [isDrop])⟩
  | drop i =>
    obtain ⟨h1, h2, h3⟩ := hx
    cases y with
    | arrive j aj =>
      obtain ⟨-, h2', -, -⟩ := hy
      refine ⟨by simpa [record] using h1, fun ⟨he, hne⟩ => ?_, by simpa using h3⟩
      simp only [record, Bar.record_exitOrd] at he hne
      cases haj : aj.arrives
      · rw [Bar.record_arrived_of_not o j haj] at hne
        exact h2 ⟨he, hne⟩
      · exact h2' ⟨haj, he, by simp [record, Bar.recordDrop]⟩
    | drop j =>
      refine ⟨?_, h2, h3⟩
      simp only [record, Bar.recordDrop, List.mem_append, List.mem_singleton, not_or]
      exact ⟨h1, hxy.resolve_right (by simp [isDrop])⟩

/-- **Two operations recorded in either order give barriers equal up to order**, when each is
allowed in the first order: two counts both named are equal, so the phase's count ends alike, and
pending counts add up in either order. -/
theorem record_comm {x y : BarOp} {o : Bar} (hxy : x.tid ≠ y.tid ∨ y.isDrop = false)
    (hx : x.Allowed o) (hy : y.Allowed (x.record o)) :
    (y.record (x.record o)).Perm (x.record (y.record o)) := by
  have hn := (Bar.needClash_swap (record_need x o) (record_need y o) (allowed_needClash hx)
    (allowed_needClash hy)).2
  cases x with
  | arrive i ai =>
    cases y with
    | arrive j aj =>
      obtain ⟨ki, ni, ti, bi, ci, di, ei, xi⟩ := ai
      obtain ⟨kj, nj, tj, bj, cj, dj, ej, xj⟩ := aj
      simp only [need] at hn
      cases bi <;> cases bj
      · refine ⟨_, _, ?_, .refl _, .refl _⟩
        have e : o.tx + tj + ti = o.tx + ti + tj := by omega
        simp [record, Bar.record, e]
      · refine ⟨_, _, ?_, .refl _, .refl _⟩
        have e : o.tx + tj + ti = o.tx + ti + tj := by omega
        simp [record, Bar.record, e]
      · refine ⟨_, _, ?_, .refl _, .refl _⟩
        have e : o.tx + tj + ti = o.tx + ti + tj := by omega
        simp [record, Bar.record, e]
      · refine ⟨o.arrived ++ [(j, ⟨kj, nj, tj, true, cj, dj, ej, xj⟩)] ++
          [(i, ⟨ki, ni, ti, true, ci, di, ei, xi⟩)], o.exited, ?_,
          ?_, .refl _⟩
        · simp only [record, Bar.record, ↓reduceIte, Bar.mk.injEq]
          simp_all
          omega
        · simp only [record, Bar.record, ↓reduceIte, List.append_assoc, List.cons_append,
            List.nil_append]
          exact List.Perm.append_left _ (List.Perm.swap _ _ _)
    | drop j =>
      have hij : i ≠ j := hxy.resolve_right (by simp [isDrop])
      have hm : (j ∈ (o.record i ai).arrived.map Prod.fst) ↔ j ∈ o.arrived.map Prod.fst := by
        unfold Bar.record; split <;> simp [Ne.symm hij]
      refine ⟨_, _, ?_, .refl _, .refl _⟩
      simp only [record, Bar.recordDrop, hm]
      unfold Bar.record; split <;> rfl
  | drop i =>
    cases y with
    | arrive j aj =>
      have hij : j ≠ i := fun e => hy.1 (by simp [record, Bar.recordDrop, e])
      have hm : (i ∈ (o.record j aj).arrived.map Prod.fst) ↔ i ∈ o.arrived.map Prod.fst := by
        unfold Bar.record; split <;> simp [Ne.symm hij]
      refine ⟨_, _, ?_, .refl _, .refl _⟩
      simp only [record, Bar.recordDrop, hm]
      unfold Bar.record; split <;> rfl
    | drop j =>
      refine ⟨o.arrived, o.exited ++ [j] ++ [i], ?_, .refl _, ?_⟩
      · simp only [record, Bar.recordDrop]
        by_cases hi : i ∈ o.arrived.map Prod.fst <;> by_cases hj : j ∈ o.arrived.map Prod.fst <;>
          simp only [hi, hj, ↓reduceIte]
      simp only [record, Bar.recordDrop, List.append_assoc, List.cons_append, List.nil_append]
      exact List.Perm.append_left _ (List.Perm.swap _ _ _)

/-- **Two operations at one barrier commute** when the first completes no phase and the second,
counted first, would complete none either (`hc`), and their checks on the pending count and the
completion pass in the other order (`hs`), unless the first is an arrival and the second a drop of
the same thread: in the other order the barrier answers both, each records the phase it recorded
before, and the barriers they end in are equal up to order. Both conditions on the phase are needed:
otherwise one of the two records the next phase in one order and not in the other. Two counts
leaving the phase's count the same, and two equal changes of the pending count, give `hc` when the
first is an arrival the phase counts (`full_record_of_arrive`). This is the backward commutativity
of W. E. Weihl, "Commutativity-Based Concurrency Control for Abstract Data Types", 1988 (docs:
credits, "The pool"), up to the order of the arrivals and members gone. -/
theorem commute {x y : BarOp} {o o₁ o₂ : Bar} (hxy : x.tid ≠ y.tid ∨ y.isDrop = false)
    (h₁ : x.apply o = .ok o₁) (h₂ : y.apply o₁ = .ok o₂) (hp : o₁.phase = o.phase)
    (hc : (y.record o).full = false) (hs : y.Fits o ∧ x.Fits (y.record o)) :
    ∃ o₁' o₂', y.apply o = .ok o₁' ∧ o₁'.phase = o.phase ∧ x.apply o₁' = .ok o₂' ∧
      o₂.Perm o₂' := by
  obtain ⟨hx, rfl⟩ := apply_ok_iff.mp h₁
  have hf : (x.record o).full = false := Bar.not_full_of_settle (by simpa using hp)
  rw [Bar.settle_of_not_full hf] at h₂
  obtain ⟨hy, rfl⟩ := apply_ok_iff.mp h₂
  exact ⟨y.record o, _,
    apply_ok_iff.mpr ⟨allowed_of_record hy hs.1, (Bar.settle_of_not_full hc).symm⟩,
    record_phase y o, apply_ok_iff.mpr ⟨allowed_swap hxy hx hy hs.2, rfl⟩,
    (record_comm hxy hx hy).settle⟩

/-- **An operation completes no phase exactly when, counted, it does not fill the phase.** -/
theorem apply_phase_eq_iff {x : BarOp} {o o₁ : Bar} (h : x.apply o = .ok o₁) :
    o₁.phase = o.phase ↔ (x.record o).full = false := by
  obtain ⟨-, rfl⟩ := apply_ok_iff.mp h
  constructor
  · intro hp
    exact Bar.not_full_of_settle (by simpa using hp)
  · intro hf
    rw [Bar.settle_of_not_full hf]
    exact record_phase x o

/-- **An operation is logged at the barrier's phase, or at the next one when it closes none.** -/
theorem evPhase_apply {x : BarOp} {o o₁ : Bar} (h : x.apply o = .ok o₁) :
    x.evPhase o = o.phase ∨ (x.evPhase o = o.phase + 1 ∧ o₁.phase = o.phase) := by
  cases x with
  | arrive => exact .inl rfl
  | drop i =>
    rcases o.dropPhase_cases i with h' | ⟨h', -⟩
    · exact .inl h'
    · exact .inr ⟨h', Bar.drop_phase_of_late h h'⟩

/-- An operation counts from the barrier's phase on. -/
theorem phase_le_evPhase (x : BarOp) (o : Bar) : o.phase ≤ x.evPhase o := by
  cases x with
  | arrive => exact Nat.le_refl _
  | drop i => exact o.phase_le_dropPhase i

/-- **Another thread's operation, counted, leaves the phase an operation counts in**, when neither,
counted first, completes the phase. -/
theorem evPhase_record {x y : BarOp} {o : Bar} (hxy : x.tid ≠ y.tid)
    (hx : (x.record o).full = false) (hy : (y.record o).full = false) :
    y.evPhase (x.record o) = y.evPhase o := by
  cases y with
  | arrive => exact record_phase x o
  | drop j =>
    have hm : j ∈ (x.record o).arrived.map Prod.fst ↔ j ∈ o.arrived.map Prod.fst := by
      cases x with
      | arrive i a =>
        simp only [tid] at hxy
        cases ha : a.arrives
        · simp only [record, Bar.record_arrived_of_not o i ha]
        · simp only [record, Bar.record_arrived o i ha, List.map_append, List.map_cons,
            List.map_nil, List.mem_append, List.mem_singleton]
          exact ⟨fun h => h.resolve_right (fun e => hxy e.symm), .inl⟩
      | drop i => simp only [record, Bar.recordDrop_arrived]
    rw [evPhase, evPhase, Bar.dropPhase, Bar.dropPhase, hx, record_phase]
    by_cases hj : j ∈ o.arrived.map Prod.fst
    · have hf : o.full = false := by rw [← Bar.full_recordDrop_of_mem hj]; exact hy
      simp [hm, hj, hf]
    · simp [hm, hj]

/-- **Another thread's operation that completes no phase leaves the phase an operation counts
in**, when the operation, counted first, would complete none either. -/
theorem evPhase_apply_other {x y : BarOp} {o o₁ : Bar} (hxy : x.tid ≠ y.tid)
    (h : x.apply o = .ok o₁) (hp : o₁.phase = o.phase) (hy : (y.record o).full = false) :
    y.evPhase o₁ = y.evPhase o := by
  have hf := (apply_phase_eq_iff h).mp hp
  obtain ⟨-, rfl⟩ := apply_ok_iff.mp h
  rw [Bar.settle_of_not_full hf]
  exact evPhase_record hxy hf hy

/-- **Two drops logged at one phase, in a row, meet `commute`'s conditions**: the first completes
no phase, and the second, counted first, would complete none either. Logged at one phase, the two
members both arrived in it, and both drops count from the next phase on, or neither did, and both
count in it; either way each, counted first, leaves the phase as the other does. -/
theorem drops_open {i j : Tid} {o o₁ : Bar} (h : (drop i).apply o = .ok o₁)
    (he : (drop j).evPhase o₁ = (drop i).evPhase o) :
    o₁.phase = o.phase ∧ ((drop j).record o).full = false := by
  have hp : o₁.phase = o.phase := by
    have h1 := apply_phase h
    have h2 := phase_le_evPhase (drop j) o₁
    rcases evPhase_apply h with h3 | ⟨-, h3⟩ <;> omega
  refine ⟨hp, ?_⟩
  have hx : ((drop i).record o).full = false := (apply_phase_eq_iff h).mp hp
  obtain ⟨-, rfl⟩ := apply_ok_iff.mp h
  rw [Bar.settle_of_not_full hx] at he
  have ho : o.full = false := by
    cases hf : o.full
    · rfl
    · have := Bar.full_recordDrop i hf; simp only [record] at hx; rw [hx] at this; cases this
  by_cases hj : j ∈ o.arrived.map Prod.fst
  · simp only [record]; rw [Bar.full_recordDrop_of_mem hj]; exact ho
  · have hn : (drop j).evPhase ((drop i).record o) = o.phase := by
      simp only [evPhase, record]
      rw [Bar.dropPhase_of_not_mem (by simpa using hj)]; rfl
    have hi : i ∉ o.arrived.map Prod.fst := by
      intro hi
      have : (drop i).evPhase o = o.phase + 1 := by simp [evPhase, Bar.dropPhase, ho, hi]
      omega
    simp only [record] at hx ⊢
    rw [Bar.recordDrop_of_not_mem hi] at hx
    rw [Bar.recordDrop_of_not_mem hj]
    have : ({ o with exited := o.exited ++ [j] } : Bar).full =
        ({ o with exited := o.exited ++ [i] } : Bar).full := by
      simp only [Bar.full, Bar.counted, List.length_append, List.length_singleton]
    rw [this]; exact hx

/-- **Two operations commute within their phase exactly when neither, counted first, completes
it**: both orders leave the phase open and end in barriers equal up to order when the first
completes no phase and the second, counted first, would complete none either (`commute`, given that
the checks on the pending count and the completion pass in the other order, `hs`), and only
then. The left side is this narrow sense of commuting; pairs outside it may still end alike in
both orders, which this theorem does not cover. -/
theorem commute_iff {x y : BarOp} {o o₁ o₂ : Bar} (hxy : x.tid ≠ y.tid ∨ y.isDrop = false)
    (h₁ : x.apply o = .ok o₁) (h₂ : y.apply o₁ = .ok o₂) (hs : y.Fits o ∧ x.Fits (y.record o)) :
    (o₁.phase = o.phase ∧ ∃ o₁' o₂', y.apply o = .ok o₁' ∧ o₁'.phase = o.phase ∧
      x.apply o₁' = .ok o₂' ∧ o₂.Perm o₂') ↔
      (x.record o).full = false ∧ (y.record o).full = false := by
  constructor
  · rintro ⟨hp, o₁', -, hy, hp', -⟩
    exact ⟨(apply_phase_eq_iff h₁).mp hp, (apply_phase_eq_iff hy).mp hp'⟩
  · rintro ⟨hx, hy⟩
    have hp := (apply_phase_eq_iff h₁).mpr hx
    exact ⟨hp, commute hxy h₁ h₂ hp hy hs⟩

/-- **Two operations that commute end in the same barrier when the second completes the phase**,
unless both are drops (given `commute`'s conditions): closing the phase clears its arrivals, and only
the members gone, which outlive the phase, keep the order of two drops. -/
theorem commute_eq {x y : BarOp} {o o₁ o₂ : Bar} (hxy : x.tid ≠ y.tid ∨ y.isDrop = false)
    (h₁ : x.apply o = .ok o₁) (h₂ : y.apply o₁ = .ok o₂) (hp : o₁.phase = o.phase)
    (hc : (y.record o).full = false) (hs : y.Fits o ∧ x.Fits (y.record o))
    (hl : o₂.phase ≠ o.phase) (hd : x.isDrop = false ∨ y.isDrop = false) :
    ∃ o₁', y.apply o = .ok o₁' ∧ o₁'.phase = o.phase ∧ x.apply o₁' = .ok o₂ := by
  obtain ⟨hx, rfl⟩ := apply_ok_iff.mp h₁
  have hf : (x.record o).full = false := Bar.not_full_of_settle (by simpa using hp)
  rw [Bar.settle_of_not_full hf] at h₂
  obtain ⟨hy, rfl⟩ := apply_ok_iff.mp h₂
  refine ⟨y.record o, apply_ok_iff.mpr ⟨allowed_of_record hy hs.1, (Bar.settle_of_not_full hc).symm⟩,
    record_phase y o, apply_ok_iff.mpr ⟨allowed_swap hxy hx hy hs.2, ?_⟩⟩
  have hP := (record_comm hxy hx hy).settle
  have hl' : (x.record (y.record o)).settle.phase ≠ (x.record (y.record o)).phase := by
    rw [hP.phase]; simpa using hl
  refine (hP.eq ?_ ?_).symm
  · rw [Bar.settle_arrived hl', Bar.settle_arrived (by simpa using hl)]
  · simp only [Bar.settle_exited]
    cases x <;> cases y <;> simp_all [record, isDrop, Bar.recordDrop]

end BarOp

/-- **Two arrivals at one barrier commute up to the order of the phase's arrivals** when the first
completes no phase and the second, counted first, would complete none either, and their checks on
the pending count and the completion pass in the other order: the members gone are the same in
both orders, also for two arrivals of one thread. -/
theorem Bar.arrive_commute {o o₁ o₂ : Bar} {i j : Tid} {ai aj : BarArr}
    (h₁ : o.arrive i ai = .ok o₁) (h₂ : o₁.arrive j aj = .ok o₂) (hp : o₁.phase = o.phase)
    (hc : (o.record j aj).full = false)
    (hs : (BarOp.arrive j aj).Fits o ∧ (BarOp.arrive i ai).Fits (o.record j aj)) :
    ∃ o₁' o₂', o.arrive j aj = .ok o₁' ∧ o₁'.phase = o.phase ∧ o₁'.arrive i ai = .ok o₂' ∧
      o₂.Perm o₂' ∧ o₂'.exited = o₂.exited := by
  obtain ⟨o₁', o₂', h₁', hp', h₂', hP⟩ :=
    BarOp.commute (x := .arrive i ai) (y := .arrive j aj) (.inr rfl) h₁ h₂ hp hc hs
  refine ⟨o₁', o₂', h₁', hp', h₂', hP, ?_⟩
  rw [Bar.arrive_ok' (h₂' : o₁'.arrive i ai = .ok o₂'),
    Bar.arrive_ok' (h₁' : o.arrive j aj = .ok o₁'), Bar.arrive_ok' h₂, Bar.arrive_ok' h₁]
  simp

end FVM.Concurrency
