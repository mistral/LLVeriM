import FVM.Libraries.GpuKit.TransactionPlan

/-!
# Tests of transaction plans

A toy client of `FVM.GpuKit.TransactionPlan`: a made-up double-buffered copy loop. A thread runs
four iterations over two buffers; iteration `i` uses tile `i` in buffer `i % 2`, which two
asynchronous copies fill, one per half, each reporting 64 (its bytes, say), while the copies of
tile `i + 1` fill the other buffer. Each buffer has a barrier, whose phase `n` is iteration
`2 * n + b`'s: the thread arrives expecting 128, hands in nothing, and the two copies complete the
phase, each handing in its half, `A i h` (any assertions, standing for what each copy wrote); the
thread takes out the whole tile, `T i`, which the two halves give (`hT`). The plan's only proofs
are about its numbers and its payload, the latter from the rights alone
(`TransactionPlan.payload_of_rights`).

* The plans give the protocols intended: one slot, not strict, two rights of 64 owned by the slot,
  128 raised with the arrival (or apart from it), and the levels of the loop's order, iteration `i`
  at level `i`.
* The phase rule of the plan gives the thread the tile (`TransactionPlan.full_rule`), and a new
  barrier of the plan's protocol agrees with it (`BarOk.create`).
* On the barrier object, the accounting of a phase under the plan's transaction protocol
  (`TxAcct`): the thread's arrival and the two copies' completions close the phase, and the thread
  leaving takes out the tile; so it does with the expectation made apart, before the arrival, and
  at phase `1`, after phase `0` closes into it.
* Two one-phase plans cover the rest: one where the member hands in a resource, the copies are
  uneven (96 and 32) and the payload and its fact are the defaults; one whose payload the member's
  resource and the copies' give only together, which the exact form of `payload_of` admits.
-/

namespace FVM.Tests.GpuKit.TransactionPlan

open FVM FVM.Memory FVM.Concurrency FVM.GpuKit MProp

variable {Blk Loc Cell Info : Type}

/-- **The plan of buffer `b`'s barrier**: two phases (iterations `b` and `b + 2`) at levels `b`
and `b + 2`; two rights of 64, the copies of the halves `A i 0` and `A i 1` of tile `i`; the thread
expects 128, hands in nothing and takes out the tile `T i`. -/
def plan (A : Nat → Nat → MProp Blk Loc Cell Info) (T : Nat → MProp Blk Loc Cell Info)
    (hT : ∀ i r, (A i 0 ∗ A i 1) r → T i r) (b : Nat) : TransactionPlan Blk Loc Cell Info where
  phases := 2
  level n := 2 * n + b
  rights := 2
  amount _ _ := 64
  expected _ := 128
  hand _ := emp
  give n h := A (2 * n + b) h
  payload n := T (2 * n + b)
  balanced _ := rfl
  amount_pos _ _ _ := by decide
  rights_phases _ := by decide
  level_lt _ _ _ := by omega
  payload_of := TransactionPlan.payload_of_rights fun n _ r h => by
    have e : List.range 2 = [0, 1] := rfl
    rw [e] at h
    simp only [sepAll, sep_emp] at h
    exact hT _ r h

/-- The toy's plans at concrete types, with `emp` for every half and tile, for the checks that
compute. -/
def toy (b : Nat) : TransactionPlan Nat (Nat × Nat) Nat Nat :=
  plan (fun _ _ => emp) (fun _ => emp) (fun _ r h => by rwa [emp_sep] at h) b

-- The barrier protocol: one slot, not strict, two phases, two rights of 64 owned by slot 0, 128
-- raised with the arrival, no observer.
#guard (toy 0).toBarProtocol.slots == 1 && !(toy 0).toBarProtocol.strict &&
  (toy 0).toBarProtocol.phases == 2 && (toy 0).toBarProtocol.rights == 2 &&
  (toy 0).toBarProtocol.down 1 1 == 64 && (toy 0).toBarProtocol.owner 1 == 0 &&
  (toy 0).toBarProtocol.up 1 0 == 128 && (toy 0).toBarProtocol.observers == 0

-- The loop's order: iteration `i` waits at buffer `i % 2`'s phase `i / 2`, at level `i`.
#guard (List.range 4).map (fun i => (toy (i % 2)).toBarProtocol.level (i / 2)) == [0, 1, 2, 3]

-- The transaction protocol: the completions of a phase are the rights' amounts, and the 128 is
-- raised with the arrival, or apart from it.
#guard (toy 1).toTxProtocol.down 0 == [64, 64] && (toy 1).toTxProtocol.up 0 0 == 128 &&
  (toy 1).toTxProtocol.early 0 0 == 0
#guard ((toy 1).toTxProtocol true).up 0 0 == 0 && ((toy 1).toTxProtocol true).early 0 0 == 128

variable (A : Nat → Nat → MProp Blk Loc Cell Info) (T : Nat → MProp Blk Loc Cell Info)
  (hT : ∀ i r, (A i 0 ∗ A i 1) r → T i r)

/-- **The thread takes out the tile**: at phase `n` of buffer `b`'s barrier, from the two halves
the copies handed in, the tile of iteration `2 * n + b`. -/
example {b n : Nat} (hn : n < 2) {r : Res Blk Loc Cell Info}
    (h : (emp ∗ A (2 * n + b) 0 ∗ A (2 * n + b) 1 ∗ emp) r) : (emp ∗ T (2 * n + b)) r :=
  (plan A T hT b).full_rule hn h

/-- **A new barrier of the plan's protocol agrees with it**: its creator holds the slot and both
rights of phase `0` (entries `1` and `2`), all idle at phase `0`. -/
example (b : Nat) (c i : Tid) (eo : Bool) :
    BarOk (plan A T hT b).toBarProtocol (Bar.mk' c 1 false eo)
      (fun s => if s < 3 then some (.idle i 0) else none) :=
  BarOk.create

/-- The barrier, created by thread `[0]`: one member expected, not strict, without exit order. -/
def b0 : Bar := Bar.mk' [0] 1 false false

/-- The thread's arrival, raising the pending count by 128. -/
def arr128 : BarArr := { key := [], tx := 128 }

/-- A copy's completion, lowering the count by 64: an operation on the count alone. -/
def done64 : BarArr := { key := [], tx := -64, arrives := false }

/-- The thread's expectation apart from its arrival, raising the count by 128. -/
def exp128 : BarArr := { key := [], tx := 128, arrives := false }

-- The barrier answers the arrival and the first copy with the phase open, and the second copy by
-- closing it.
#guard (b0.arrive [1] arr128).toOption == some (b0.record [1] arr128)
#guard ((b0.record [1] arr128).arrive [9] done64).toOption ==
  some ((b0.record [1] arr128).record [9] done64)
#guard (((b0.record [1] arr128).record [9] done64).arrive [9] done64).toOption ==
  some (((b0.record [1] arr128).record [9] done64).record [9] done64).settle

/-- **The thread leaving phase `0` takes out the tile**, after its arrival and both copies'
completions, by the accounting of the plan's transaction protocol. -/
theorem leave_tile (b : Nat) {r : Res Blk Loc Cell Info}
    (hr : (plan A T hT b).toTxProtocol.held 0 [true] [true, true] r) : T b r := by
  have h0 := TxAcct.mk' (plan A T hT b).toTxProtocol [0] false false
  have h1 := h0.arrive (s := 0) (i := [1]) (a := arr128) rfl (.inr rfl) rfl rfl rfl
  have h2 := h1.complete (c := 0) (x := 64) (i := [9]) (a := done64) rfl rfl rfl rfl
  have h3 := h2.complete (c := 1) (x := 64) (i := [9]) (a := done64) rfl rfl rfl rfl
  have h := h3.leave rfl Nat.zero_lt_two hr
  have e : List.range (plan A T hT b).toTxProtocol.slots = [0] := rfl
  rw [e] at h
  simpa only [TransactionPlan.toTxProtocol, plan, sepAll, sep_emp, emp_sep, Nat.mul_zero,
    Nat.zero_add] using h

/-- **Phase `1` too**: phase `0` closes into phase `1`'s accounting, where the thread's arrival and
the copies of tile `b + 2` close it again, and the thread leaving takes out that tile. -/
theorem leave_tile_next (b : Nat) {r : Res Blk Loc Cell Info}
    (hr : (plan A T hT b).toTxProtocol.held 1 [true] [true, true] r) : T (2 + b) r := by
  have h0 := TxAcct.mk' (plan A T hT b).toTxProtocol [0] false false
  have h1 := h0.arrive (s := 0) (i := [1]) (a := arr128) rfl (.inr rfl) rfl rfl rfl
  have h2 := h1.complete (c := 0) (x := 64) (i := [9]) (a := done64) rfl rfl rfl rfl
  have h3 := h2.complete (c := 1) (x := 64) (i := [9]) (a := done64) rfl rfl rfl rfl
  rcases h3.settle_cases with ⟨hf, -⟩ | ⟨-, -, -, -, h4⟩
  · exact Bool.noConfusion hf
  have h5 := h4.arrive (s := 0) (i := [1]) (a := arr128) rfl (.inr rfl) rfl rfl rfl
  have h6 := h5.complete (c := 0) (x := 64) (i := [9]) (a := done64) rfl rfl rfl rfl
  have h7 := h6.complete (c := 1) (x := 64) (i := [9]) (a := done64) rfl rfl rfl rfl
  have h := h7.leave rfl Nat.one_lt_two hr
  have e : List.range (plan A T hT b).toTxProtocol.slots = [0] := rfl
  rw [e] at h
  simpa only [TransactionPlan.toTxProtocol, plan, sepAll, sep_emp, emp_sep, Nat.mul_one] using h

/-- **The same with the expectation apart**: the thread raises 128 alone, the copies complete,
then it arrives raising nothing, and leaving takes out the tile. -/
theorem leave_tile_apart (b : Nat) {r : Res Blk Loc Cell Info}
    (hr : ((plan A T hT b).toTxProtocol true).held 0 [true] [true, true] r) : T b r := by
  have h0 := TxAcct.mk' ((plan A T hT b).toTxProtocol true) [0] false false
  have h1 := h0.expect (s := 0) (i := [1]) (a := exp128) rfl rfl rfl
  have h2 := h1.complete (c := 0) (x := 64) (i := [9]) (a := done64) rfl rfl rfl rfl
  have h3 := h2.complete (c := 1) (x := 64) (i := [9]) (a := done64) rfl rfl rfl rfl
  have h4 := h3.arrive (s := 0) (i := [1]) (a := { key := [] }) rfl (.inl rfl) rfl rfl rfl
  have h := h4.leave rfl Nat.zero_lt_two hr
  have e : List.range ((plan A T hT b).toTxProtocol true).slots = [0] := rfl
  rw [e] at h
  simpa only [TransactionPlan.toTxProtocol, plan, sepAll, sep_emp, emp_sep, Nat.mul_zero,
    Nat.zero_add] using h

/-- **A plan with a resource handed in and uneven copies**: one phase; the member hands in `H`;
two rights of 96 and 32 hand in `B 0` and `B 1`; the payload and its fact are the defaults, the
rights' resources side by side. -/
def planUneven (H : MProp Blk Loc Cell Info) (B : Nat → MProp Blk Loc Cell Info) :
    TransactionPlan Blk Loc Cell Info where
  phases := 1
  level _ := 0
  rights := 2
  amount _ c := if c = 0 then 96 else 32
  expected _ := 128
  hand _ := H
  give _ c := B c
  balanced _ := rfl
  amount_pos _ c _ := by show 0 < (if c = 0 then 96 else 32); split <;> omega
  rights_phases _ := Nat.one_pos
  level_lt _ _ h := absurd h (by omega)

-- The uneven copies are the completions of the phase, and the slot raises their sum.
#guard (planUneven (Blk := Nat) (Loc := Nat × Nat) (Cell := Nat) (Info := Nat) emp
  fun _ => emp).toTxProtocol.down 0 == [96, 32]
#guard (planUneven (Blk := Nat) (Loc := Nat × Nat) (Cell := Nat) (Info := Nat) emp
  fun _ => emp).toBarProtocol.down 0 1 == 32

/-- What the slot raises is what it expects (`TransactionPlan.toBarProtocol_up_sum`). -/
example (H : MProp Blk Loc Cell Info) (B : Nat → MProp Blk Loc Cell Info) :
    ((List.range (planUneven H B).toBarProtocol.slots).map
      ((planUneven H B).toBarProtocol.up 0)).sum = 128 :=
  (planUneven H B).toBarProtocol_up_sum 0

/-- **The member keeps what it handed in** and takes out both copies' resources, the default
payload, by the default fact. -/
example (H : MProp Blk Loc Cell Info) (B : Nat → MProp Blk Loc Cell Info)
    {r : Res Blk Loc Cell Info} (h : (H ∗ B 0 ∗ B 1 ∗ emp) r) : (H ∗ B 0 ∗ B 1 ∗ emp) r :=
  (planUneven H B).full_rule Nat.one_pos h

/-- **A payload that needs the member's resource**: the payload `P` is what `H` and the copies'
resources give together (`hHP`), not the copies' alone, as when the member's share of a cell and
the copies' shares agree on its value. The exact form of `payload_of` admits it. -/
def planJoint (H P : MProp Blk Loc Cell Info) (B : Nat → MProp Blk Loc Cell Info)
    (hHP : ∀ r, (H ∗ B 0 ∗ B 1 ∗ emp) r → (H ∗ P) r) : TransactionPlan Blk Loc Cell Info :=
  { planUneven H B with payload := fun _ => P, payload_of := fun _ _ r h => hHP r h }

/-- The member leaving takes out `H ∗ P`. -/
example (H P : MProp Blk Loc Cell Info) (B : Nat → MProp Blk Loc Cell Info)
    (hHP : ∀ r, (H ∗ B 0 ∗ B 1 ∗ emp) r → (H ∗ P) r) {r : Res Blk Loc Cell Info}
    (h : (H ∗ B 0 ∗ B 1 ∗ emp) r) : (H ∗ P) r :=
  (planJoint H P B hHP).full_rule Nat.one_pos h

end FVM.Tests.GpuKit.TransactionPlan
