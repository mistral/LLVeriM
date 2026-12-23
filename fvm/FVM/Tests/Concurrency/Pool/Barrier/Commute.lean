import FVM.Libraries.Concurrency.Pool.Barrier.Commute

/-!
# Tests of barrier operations that commute

* **Two arrivals of one phase** commute (`BarOp.commute`, applied at a concrete barrier), of two
  threads and of one (`Bar.arrive_commute`): in either order both record phase `0`. The barriers
  they end in differ, by the order of the phase's arrivals only, so the theorem's barriers are
  equal up to order (`Bar.Perm`), not equal. An arrival naming a count that, counted first,
  completes no phase commutes with one naming none, although their counts differ, also once a
  member has gone, since a member gone does not count toward a count an arrival names. An arrival
  and a drop commute at a barrier without exit order, also when the member that drops arrived in
  the phase, its drop then recorded at the next phase in either order; at one with exit order they
  are never both answered in one phase.
* **Each condition is needed**: when the first completes its phase, the second records the next
  phase, and swapped they record other phases; when the second, counted first, completes the
  phase, as an arrival naming a smaller count does, it records this phase and the first the next;
  one thread's arrival then drop, swapped, is an arrival of a member gone.
* **When the second completes the phase** (`BarOp.commute_eq`), two arrivals end in the same
  barrier in either order, and two drops do not.
* **Equal up to order** (`BarOp.apply_perm`): two barriers whose phase's arrivals came in another
  order answer an arrival alike.
-/

namespace FVM.Tests.Concurrency.Pool.Barrier.Commute

open FVM.Concurrency

/-- The thread and the phase each operation records, in order, or `none` at the first fault. -/
def trace : Bar → List BarOp → Option (List (Tid × Nat))
  | _, [] => some []
  | o, x :: xs =>
    match x.apply o with
    | .ok o' => ((x.tid, o.phase) :: ·) <$> trace o' xs
    | .error _ => none

/-- The barrier the operations end in, or `none` at the first fault. -/
def finish : Bar → List BarOp → Option Bar
  | o, [] => some o
  | o, x :: xs =>
    match x.apply o with
    | .ok o' => finish o' xs
    | .error _ => none

/-- A barrier expecting `n` members, not strict, without exit order. -/
def loose (n : Nat) : Bar := Bar.mk' [9] n false false

/-- An arrival recorded with key `[]`, naming no count. -/
def k0 : BarArr := { key := [] }

/-- Thread `[t]`'s arrival with the empty key, naming the count `nd`. -/
def arr (t : Nat) (nd : Option Nat := none) : BarOp := .arrive [t] { key := [], need := nd }

/-! ## Two operations that commute -/

-- two arrivals at a barrier expecting three: phase `0` both ways
#guard trace (loose 3) [arr 1, arr 2] = some [([1], 0), ([2], 0)]
#guard trace (loose 3) [arr 2, arr 1] = some [([2], 0), ([1], 0)]

-- the barriers they end in differ by the order of the arrivals only
#guard finish (loose 3) [arr 1, arr 2] != finish (loose 3) [arr 2, arr 1]
#guard (finish (loose 3) [arr 1, arr 2]).map (·.arrived.length) = some 2
#guard (finish (loose 3) [arr 2, arr 1]).map (·.phase) = some 0

-- at a barrier expecting two, the second completes the phase, in either order alike
#guard finish (loose 2) [arr 1, arr 2] = finish (loose 2) [arr 2, arr 1]
#guard (finish (loose 2) [arr 1, arr 2]).map (·.phase) = some 1

/-- **`BarOp.commute` at a barrier expecting three**: `[1]`'s arrival, then `[2]`'s, swapped. -/
example : ∃ o₁' o₂', (arr 2).apply (loose 3) = .ok o₁' ∧ o₁'.phase = (loose 3).phase ∧
    (arr 1).apply o₁' = .ok o₂' ∧
      Bar.Perm { loose 3 with arrived := [([1], k0), ([2], k0)] } o₂' :=
  BarOp.commute (o₁ := { loose 3 with arrived := [([1], k0)] }) (.inl (by decide)) rfl rfl rfl
    rfl (by refine ⟨⟨rfl, ?_, ?_⟩, ⟨rfl, ?_, ?_⟩⟩ <;> intro _ <;> first | rfl | intro h; cases h)

/-- **`Bar.arrive_commute` for one thread**: `[1]` arrives twice, as a thread may with arrivals
that do not wait; the barriers differ by the order of the phase's arrivals only. -/
example := Bar.arrive_commute (o := loose 3) (o₁ := { loose 3 with arrived := [([1], k0)] })
  (i := [1]) (j := [1]) (ai := { key := [] }) (aj := { key := [] }) rfl rfl rfl rfl
  (by refine ⟨⟨rfl, ?_, ?_⟩, ⟨rfl, ?_, ?_⟩⟩ <;> intro _ <;> first | rfl | intro h; cases h)

-- an arrival naming the count 3 and one naming none commute at a barrier expecting five
#guard trace (loose 5) [arr 1, arr 2 (some 3)] = some [([1], 0), ([2], 0)]
#guard trace (loose 5) [arr 2 (some 3), arr 1] = some [([2], 0), ([1], 0)]
#guard (loose 5).need.or (arr 1).need != (loose 5).need.or (arr 2 (some 3)).need

/-- **`BarOp.commute` with counts that differ**: the arrival naming 3, counted first, completes
no phase. -/
example := BarOp.commute (x := arr 1) (y := arr 2 (some 3)) (o := loose 5)
  (o₁ := { loose 5 with arrived := [([1], k0)] }) (.inl (by decide)) rfl rfl rfl rfl
  (by refine ⟨⟨rfl, ?_, ?_⟩, ⟨rfl, ?_, ?_⟩⟩ <;> intro _ <;> first | rfl | intro h; cases h)

-- with a member gone, an arrival naming 2 and one naming none still commute: a member gone does
-- not count toward a count an arrival names
#guard trace { loose 5 with exited := [[7]] } [arr 1, arr 2 (some 2)] = some [([1], 0), ([2], 0)]
#guard trace { loose 5 with exited := [[7]] } [arr 2 (some 2), arr 1] = some [([2], 0), ([1], 0)]
-- an arrival naming the count 1 does not commute with another: counted first, it completes the
-- phase alone
#guard trace (loose 5) [arr 1, arr 2 (some 1)] = some [([1], 0), ([2], 0)]
#guard trace (loose 5) [arr 2 (some 1), arr 1] = some [([2], 0), ([1], 1)]

/-- **`BarOp.commute_iff`**: two arrivals at a barrier expecting three commute, neither completing
the phase counted first. -/
example := (BarOp.commute_iff (x := arr 1) (y := arr 2) (o := loose 3)
  (o₁ := { loose 3 with arrived := [([1], k0)] })
  (o₂ := { loose 3 with arrived := [([1], k0), ([2], k0)] }) (.inl (by decide)) rfl rfl
  (by refine ⟨⟨rfl, ?_, ?_⟩, ⟨rfl, ?_, ?_⟩⟩ <;> intro _ <;> first | rfl | intro h; cases h)).mpr
  ⟨rfl, rfl⟩

-- an arrival, then a drop by a member that arrived in the phase: the drop counts from the next
-- phase in either order, and the phase stays open
#guard (finish { loose 3 with arrived := [([2], k0)] } [arr 1, .drop [2]]).map
  (fun o => (o.phase, (BarOp.drop [2]).evPhase { loose 3 with arrived := [([2], k0)] }, o.late)) =
  some (0, 1, 1)
example := BarOp.commute (x := arr 1) (y := .drop [2])
  (o := { loose 3 with arrived := [([2], k0)] })
  (o₁ := { loose 3 with arrived := [([2], k0), ([1], k0)] }) (.inl (by decide)) rfl rfl rfl rfl
-- two drops logged at one phase meet `commute`'s conditions (`BarOp.drops_open`)
example := BarOp.drops_open (i := [1]) (j := [2]) (o := loose 3)
  (o₁ := { loose 3 with exited := [[1]] }) rfl rfl
example := BarOp.drops_open (i := [1]) (j := [2])
  (o := { loose 3 with arrived := [([1], k0), ([2], k0)] })
  (o₁ := { loose 3 with arrived := [([1], k0), ([2], k0)], exited := [[1]], late := 1 }) rfl rfl

-- an arrival and a drop of two threads, without exit order: both ways at phase `0`
#guard trace (loose 3) [arr 1, .drop [2]] = some [([1], 0), ([2], 0)]
#guard trace (loose 3) [.drop [2], arr 1] = some [([2], 0), ([1], 0)]

-- with exit order (a strict barrier keeps it), an arrival and a drop are never both answered in
-- one phase
#guard trace (Bar.mk' [9] 3 true true) [arr 1, .drop [2]] = none
#guard trace (Bar.mk' [9] 3 true true) [.drop [2], arr 1] = none
-- in two phases they are: the arrival completes phase `0`, and the drop comes in phase `1`
#guard trace (Bar.mk' [9] 1 true true) [arr 1, .drop [2]] = some [([1], 0), ([2], 1)]

/-! ## Each condition is needed -/

-- the first completes its phase: the second records the next one, and swapped the phases change
#guard trace (loose 1) [arr 1, arr 2] = some [([1], 0), ([2], 1)]
#guard trace (loose 1) [arr 2, arr 1] = some [([2], 0), ([1], 1)]

-- the second, counted first, completes the phase: an arrival naming the count 1
#guard trace (loose 2) [arr 1, arr 2 (some 1)] = some [([1], 0), ([2], 0)]
#guard trace (loose 2) [arr 2 (some 1), arr 1] = some [([2], 0), ([1], 1)]
#guard ((arr 2 (some 1)).record (loose 2)).full

-- both name the same count: neither, counted first, completes the phase
#guard trace (loose 3) [arr 1 (some 2), arr 2 (some 2)] = some [([1], 0), ([2], 0)]
#guard trace (loose 3) [arr 2 (some 2), arr 1 (some 2)] = some [([2], 0), ([1], 0)]

-- one thread's arrival and drop: swapped, it arrives after it has gone
#guard trace (loose 3) [arr 1, .drop [1]] = some [([1], 0), ([1], 0)]
#guard trace (loose 3) [.drop [1], arr 1] = none

/-! ## Equal up to order -/

/-- **`BarOp.apply_perm`**: a barrier whose phase's arrivals came in the other order answers
`[3]`'s arrival too. -/
example : ∃ o₁', (arr 3).apply { loose 4 with arrived := [([2], k0), ([1], k0)] } = .ok o₁' ∧
    Bar.Perm { loose 4 with arrived := [([1], k0), ([2], k0), ([3], k0)] } o₁' :=
  BarOp.apply_perm (o := { loose 4 with arrived := [([1], k0), ([2], k0)] })
    ⟨[([2], k0), ([1], k0)], [], rfl, .swap _ _ _, .nil⟩ rfl

/-- **`BarOp.apply_perm_error`**: at a strict barrier, an arrival whose key differs from the phase's
faults for a divergence, whatever the order of the phase's arrivals. -/
example : (BarOp.arrive [3] { key := [5] }).apply
    { Bar.mk' [9] 4 true true with arrived := [([2], k0), ([1], k0)] } = .error .diverge :=
  BarOp.apply_perm_error (o := { Bar.mk' [9] 4 true true with arrived := [([1], k0), ([2], k0)] })
    ⟨[([2], k0), ([1], k0)], [], rfl, .swap _ _ _, .nil⟩ rfl

/-! ## When the second completes the phase -/

/-- **`BarOp.commute_eq`**: at a barrier expecting two, `[2]`'s arrival completes the phase, and the
two arrivals end in the same barrier in either order. -/
example : ∃ o₁', (arr 2).apply (loose 2) = .ok o₁' ∧ o₁'.phase = (loose 2).phase ∧
    (arr 1).apply o₁' = .ok { loose 2 with phase := 1 } :=
  BarOp.commute_eq (o₁ := { loose 2 with arrived := [([1], k0)] }) (.inl (by decide)) rfl rfl rfl
    rfl (by refine ⟨⟨rfl, ?_, ?_⟩, ⟨rfl, ?_, ?_⟩⟩ <;> intro _ <;> first | rfl | intro h; cases h)
    (by decide) (.inl rfl)

-- two drops completing a phase end in barriers whose members gone differ in order
#guard (finish (loose 2) [.drop [1], .drop [2]]).map (·.phase) = some 1
#guard finish (loose 2) [.drop [1], .drop [2]] != finish (loose 2) [.drop [2], .drop [1]]

end FVM.Tests.Concurrency.Pool.Barrier.Commute
