import FVM.Libraries.Concurrency.PoolLogic.TxRule

/-!
# GpuKit: a barrier whose phases wait for transactions, from a plan

Provisional: no language uses this module yet, so it may change without an alias. A barrier whose
phases complete on arrivals and on transaction counts (docs: pool logic, "Pending counts") has a
protocol with many obligations: balance, positive amounts, an owner for each completion right,
levels that rise with the phases, and the transaction rule. For the common shape, one member that
arrives at each phase raising the count by the amount it expects, and completion rights that each
lower it by their transaction's amount and hand in their transaction's resource, a language gives a
**transaction plan** (`TransactionPlan`): its phases and their levels, the rights and their amounts,
the expected amount, what the member hands in, what the rights hand in, what the member takes out of
them (the payload), and the observers. The plan's facts are about its numbers, and that what the
member and the rights hand in gives the member's leave, in the transaction rule's exact form
(`TransactionPlan.payload_of`; `TransactionPlan.payload_of_rights` builds it from a fact on the
rights' resources alone); from them this module proves the obligations once (docs: GPU kernel
launches, "Barriers that wait for transactions"):

* `TransactionPlan.toBarProtocol`: the barrier protocol of the pool logic's barriers' component
  (`BarProtocol`, with its transaction fields), the expectation made with the arrival;
* `TransactionPlan.toTxProtocol`: the transaction protocol that judges a phase on the barrier
  object (`TxProtocol`, `PoolLogic.TxRule`), with the expectation made with the arrival or apart
  from it, before it;
* `TransactionPlan.full_rule`: the member leaving a phase takes out what it handed in and the
  payload, from what it and every right handed in.

**Notes.** The shape is that of processors whose asynchronous copies report the bytes they move to
a barrier that a thread armed with the number of bytes it expects: a right is a copy, its amount
the copy's bytes, and its resource the memory the copy wrote.
-/

namespace FVM.GpuKit

open FVM FVM.Memory FVM.Concurrency MProp

/-- **A transaction plan**: a barrier with one member, whose phases complete when the member has
arrived and the completion rights of the phase have lowered the pending count by what the member
raised it (docs: GPU kernel launches, "Barriers that wait for transactions"). Provisional: it may
change without an alias. The member arrives at each phase raising the count by `expected n` and
handing in `hand n`; each of the `rights` completion rights of a phase lowers it by `amount n c` and
hands in `give n c`; the member leaving takes out `hand n ∗ payload n`. The facts are those the
barrier protocol asks, on the plan's numbers, and its transaction rule at one slot (`payload_of`).
-/
structure TransactionPlan (Blk Loc Cell Info : Type) where
  /-- the number of phases the member arrives at -/
  phases : Nat
  /-- the level of phase `n` (`BarProtocol.level`) -/
  level : Nat → Nat
  /-- the number of completion rights of each phase -/
  rights : Nat
  /-- the amount completion right `c` lowers the pending count by at phase `n` -/
  amount : Nat → Nat → Nat
  /-- the amount the member raises the pending count by at phase `n`, the one it expects -/
  expected : Nat → Nat
  /-- what the member hands in with its arrival at phase `n` -/
  hand : Nat → MProp Blk Loc Cell Info
  /-- what completion right `c` hands in at phase `n`: what its transaction made -/
  give : Nat → Nat → MProp Blk Loc Cell Info
  /-- what the member takes out of the rights' resources at phase `n`; all of them, side by side,
  by default -/
  payload : Nat → MProp Blk Loc Cell Info := fun n => sepAll (List.range rights) (give n)
  /-- the number of observer rights (`BarProtocol.observers`); none by default -/
  observers : Nat := 0
  /-- **balance**: the member expects at each phase what the rights lower -/
  balanced : ∀ n, ((List.range rights).map (amount n)).sum = expected n
  /-- every completion right lowers the count by a positive amount -/
  amount_pos : ∀ n c, c < rights → 0 < amount n c
  /-- a plan with completion rights has a phase -/
  rights_phases : 0 < rights → 0 < phases
  /-- with completion rights, each phase is of a lower level than the next -/
  level_lt : 0 < rights → ∀ n, n + 1 < phases → level n < level (n + 1)
  /-- the transaction rule at one slot: what the member and the rights hand in at a phase gives
  what the member takes out, its own resource beside the payload; exact, so that the payload may
  state what the two give only together (`payload_of_rights` builds it from the rights alone) -/
  payload_of : ∀ n, n < phases → ∀ r, (hand n ∗ sepAll (List.range rights) (give n)) r →
    (hand n ∗ payload n) r := by
    intro _ _ _ h; exact h

namespace TransactionPlan

variable {Blk Loc Cell Info : Type}

/-- **A payload from the rights alone**: a payload that the rights' resources give without the
member's gives the plan's fact `payload_of`, the member's resource kept beside it. Provisional: it
may change without an alias. -/
theorem payload_of_rights {phases rights : Nat} {hand payload : Nat → MProp Blk Loc Cell Info}
    {give : Nat → Nat → MProp Blk Loc Cell Info}
    (h : ∀ n, n < phases → ∀ r, sepAll (List.range rights) (give n) r → payload n r) :
    ∀ n, n < phases → ∀ r, (hand n ∗ sepAll (List.range rights) (give n)) r →
      (hand n ∗ payload n) r :=
  fun n hn => sep_mono (h n hn)

/-- **The barrier protocol of a plan**: one slot, the plan's phases and levels, not strict; the slot
raises the pending count by `P.expected n` with its arrival and hands in `P.hand n`; right `c`
lowers it by `P.amount n c` and hands in `P.give n c`, every right owned by the slot; the slot takes
out `P.hand n ∗ P.payload n`, so the phase rule is the identity and the transaction rule is
`P.payload_of`. Provisional: it may change without an alias. The slot polls no phase (`polls`), so
its arrivals cannot ask a test of the phase before (`ArrOpt.needTested`); the barrier's over slots
do not move (`moves`). A wait's leave sets no `Bar.tested` flag, so an arrival that asks
`needTested` after its thread waited for the phase faults where a barrier that counts a wait as the
observation does not (docs: GPU kernel launches, "Limits"). -/
def toBarProtocol (P : TransactionPlan Blk Loc Cell Info) : BarProtocol Blk Loc Cell Info where
  slots := 1
  phases := P.phases
  level := P.level
  strict := false
  key _ := []
  pre n _ := P.hand n ∗ P.payload n
  post n _ := P.hand n ∗ P.payload n
  phase_rule _ _ _ h := h
  hand n _ := P.hand n
  up n _ := P.expected n
  rights := P.rights
  down := P.amount
  give := P.give
  rights_strict _ := rfl
  owner _ := 0
  owner_lt _ _ := Nat.one_pos
  rights_phases := P.rights_phases
  rights_level := P.level_lt
  down_pos := P.amount_pos
  balanced n := by
    simp only [List.range_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero]
    exact (P.balanced n).symm
  tx_rule n hn r h := by
    simp only [List.range_one, sepAll, sep_emp] at h ⊢
    exact P.payload_of n hn r h
  observers := P.observers
  polls _ _ := false
  moves := false

/-- **What the slots raise together** at phase `n` of a plan's barrier protocol is the amount the
member expects: the bound that a check of the pending count at an arrival must reach. Provisional:
it may change without an alias. -/
theorem toBarProtocol_up_sum (P : TransactionPlan Blk Loc Cell Info) (n : Nat) :
    ((List.range P.toBarProtocol.slots).map (P.toBarProtocol.up n)).sum = P.expected n := by
  simp [toBarProtocol]

/-- **The transaction protocol of a plan**, which judges a phase on the barrier object: one slot,
the plan's phases; the completions of phase `n` are the rights' amounts; the slot hands in
`P.hand n` and takes out `P.hand n ∗ P.payload n`, and completion `c` hands in `P.give n c`.
Provisional: it may change without an alias. The slot raises `P.expected n` with its arrival, or,
with `apart`, before it by an operation on the count alone (`TxProtocol.early`). -/
def toTxProtocol (P : TransactionPlan Blk Loc Cell Info) (apart : Bool := false) :
    TxProtocol Blk Loc Cell Info where
  slots := 1
  phases := P.phases
  up n _ := if apart then 0 else P.expected n
  early n _ := if apart then P.expected n else 0
  down n := (List.range P.rights).map (P.amount n)
  pre n _ := P.hand n
  post n _ := P.hand n ∗ P.payload n
  give := P.give
  down_pos n x hx := by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    exact P.amount_pos n c (List.mem_range.1 hc)
  balanced n := by
    rw [P.balanced n]
    cases apart <;> simp
  tx_rule n hn r h := by
    simp only [List.range_one, List.length_map, List.length_range, sepAll, sep_emp] at h ⊢
    exact P.payload_of n hn r h

/-- **The phase rule of a plan**: the member leaving phase `n` takes out what it handed in and the
payload, from what it handed in and what every completion right handed in (`BarProtocol.full_rule`
at `P.toBarProtocol`, which is `P.payload_of`). Provisional: it may change without an alias.
-/
theorem full_rule (P : TransactionPlan Blk Loc Cell Info) {n : Nat} (hn : n < P.phases)
    {r : Res Blk Loc Cell Info} (h : (P.hand n ∗ sepAll (List.range P.rights) (P.give n)) r) :
    (P.hand n ∗ P.payload n) r := by
  have h' := P.toBarProtocol.full_rule hn (a := r)
    (by simpa only [toBarProtocol, List.range_one, sepAll, sep_emp] using h)
  simpa only [toBarProtocol, List.range_one, sepAll, sep_emp] using h'

end TransactionPlan

end FVM.GpuKit
