import FVM.Libraries.Concurrency.PoolLogic.TxRule

/-!
# Tests of the accounting of a phase's pending count

A toy client of `PoolLogic.TxRule`, verified through it on the barrier object itself: one member
and one phase; the member arrives raising the pending count by 8 and hands in nothing; two
completions of 4 each, made by a thread that is not a member, hand in `A 0` and `A 1` (any two
assertions, standing for what each transaction wrote); the member takes out `A 0 ∗ A 1`.

* The accounting holds after each operation (`TxAcct.mk'`, `TxAcct.arrive`, `TxAcct.complete`),
  and the barrier states it reads are the barrier's answers to the operations (`Bar.arrive`).
* After the arrival and the first completion the phase is open: a completion is missing
  (`TxAcct.not_full_of_missing`).
* The second completion completes the phase; the member leaving takes out `A 0 ∗ A 1` from what
  was handed in (`TxAcct.leave`), and the phase closes into the next phase's accounting
  (`TxAcct.settle_cases`).
* A barrier protocol with transactions (`BarProtocol`'s fields `hand`, `up`, `rights`, `down`,
  `give`): its transaction rule and the phase rule give the member what the rights hand in
  (`BarProtocol.full_rule`).
* With the completions first, the count goes below `0`, the phase waits for the arrival, and the
  same judgement holds; and so it does with the member's expectation made apart from its arrival,
  by an operation on the count alone (`TxAcct.expect`).
-/

namespace FVM.Tests.Concurrency.PoolLogic.TxRule

open FVM FVM.Memory FVM.Concurrency MProp

/-- The toy protocol over the assertions `A`: one slot, one phase; the slot raises 8 with its
arrival and hands in nothing; two completions of 4 hand in `A 0` and `A 1`; the slot takes out
both. -/
def proto {Blk Loc Cell Info : Type} (A : Nat → MProp Blk Loc Cell Info) :
    TxProtocol Blk Loc Cell Info where
  slots := 1
  phases := 1
  up := fun _ _ => 8
  down := fun _ => [4, 4]
  pre := fun _ _ => emp
  post := fun _ _ => A 0 ∗ A 1
  give := fun _ c => A c
  down_pos := fun _ x hx => by simp at hx; omega
  balanced := fun _ => rfl
  tx_rule := fun _ _ r hr => by
    have e1 : List.range 1 = [0] := rfl
    have e2 : List.range ([4, 4] : List Nat).length = [0, 1] := rfl
    rw [e1, e2] at hr; rw [e1]
    simpa only [sepAll, emp_sep, sep_emp] using hr

/-- The barrier: one member expected, not strict, without exit order. -/
def b0 : Bar := Bar.mk' [0] 1 false false

/-- The member's arrival, raising the pending count by 8. -/
def arr8 : BarArr := { key := [], tx := 8 }

/-- A completion of 4: an operation on the pending count alone. -/
def done4 : BarArr := { key := [], tx := -4, arrives := false }

/-- The barrier after the member's arrival. -/
def b1 : Bar := b0.record [1] arr8

/-- The barrier after the first completion, by thread `[9]`, not a member. -/
def b2 : Bar := b1.record [9] done4

/-- The barrier after the second completion. -/
def b3 : Bar := b2.record [9] done4

-- The barrier answers each operation with these states, the first two phases left open, the last
-- one closed.
#guard (b0.arrive [1] arr8).toOption == some b1
#guard (b1.arrive [9] done4).toOption == some b2
#guard (b2.arrive [9] done4).toOption == some b3.settle
#guard !b1.full && !b2.full && b3.full && b3.settle.phase == 1

variable {Blk Loc Cell Info : Type} (A : Nat → MProp Blk Loc Cell Info)

/-- The accounting after the member's arrival. -/
theorem acct1 : TxAcct (proto A) 0 [false] [true] [false, false] b1 :=
  (TxAcct.mk' (proto A) [0] false false).arrive (s := 0) rfl (.inr rfl) rfl rfl rfl

/-- The accounting after the first completion. -/
theorem acct2 : TxAcct (proto A) 0 [false] [true] [true, false] b2 :=
  (acct1 A).complete (c := 0) (x := 4) rfl rfl rfl rfl

/-- The accounting after the second completion. -/
theorem acct3 : TxAcct (proto A) 0 [false] [true] [true, true] b3 :=
  (acct2 A).complete (c := 1) (x := 4) rfl rfl rfl rfl

/-- **With a completion missing, the phase is open.** -/
theorem open2 : b2.full = false :=
  (acct2 (Blk := Unit) (Loc := Unit) (Cell := Unit) (Info := Unit) fun _ => emp).not_full_of_missing
    (by simp)

/-- **The member leaving the phase takes out both completions' resources.** -/
theorem leave_both {r : Res Blk Loc Cell Info} (hr : (proto A).held 0 [true] [true, true] r) :
    (A 0 ∗ A 1) r := by
  have h := (acct3 A).leave (by decide) Nat.zero_lt_one hr
  have e1 : List.range (proto A).slots = [0] := rfl
  rw [e1] at h
  simpa only [proto, sepAll, sep_emp] using h

/-- **The phase closes into the next phase's accounting**, every completion in. -/
theorem closes : b3.settle.phase = 1 ∧
    TxAcct (proto A) 1 [false] [false] [false, false] b3.settle := by
  rcases (acct3 A).settle_cases with ⟨hf, -⟩ | ⟨-, -, -, hp, h⟩
  · exact absurd hf (by decide)
  · exact ⟨hp, h⟩

/-- The completions first: the barrier after them, its count at `-8`. -/
def c2 : Bar := (b0.record [9] done4).record [9] done4

-- The count is below `0`, and the phase waits for the member's arrival, which completes it.
#guard c2.tx == -8 && !c2.full && (c2.record [1] arr8).full

/-- **The same judgement with the completions first**: the member leaving takes out both. -/
theorem leave_both' {r : Res Blk Loc Cell Info}
    (hr : (proto A).held 0 [true] [true, true] r) : (A 0 ∗ A 1) r := by
  have h0 := TxAcct.mk' (proto A) [0] false false
  have h1 := h0.complete (c := 0) (x := 4) (i := [9]) (a := done4) rfl rfl rfl rfl
  have h2 := h1.complete (c := 1) (x := 4) (i := [9]) (a := done4) rfl rfl rfl rfl
  have h3 := h2.arrive (s := 0) (i := [1]) (a := arr8) rfl (.inr rfl) rfl rfl rfl
  have h := h3.leave rfl Nat.zero_lt_one hr
  have e1 : List.range (proto A).slots = [0] := rfl
  rw [e1] at h
  simpa only [proto, sepAll, sep_emp] using h

/-- The toy protocol with the expectation apart: the slot raises 8 by an operation on the count
alone before its arrival, and nothing with it. -/
def protoE {Blk Loc Cell Info : Type} (A : Nat → MProp Blk Loc Cell Info) :
    TxProtocol Blk Loc Cell Info :=
  { proto A with up := fun _ _ => 0, early := fun _ _ => 8, balanced := fun _ => rfl }

/-- The member's expectation apart, of 8. -/
def exp8 : BarArr := { key := [], tx := 8, arrives := false }

/-- **An expectation apart from the arrival**: the member raises 8 alone, the two completions come,
then the member arrives, raising nothing; the member leaving takes out both completions'
resources. -/
theorem leave_early {r : Res Blk Loc Cell Info}
    (hr : (protoE A).held 0 [true] [true, true] r) : (A 0 ∗ A 1) r := by
  have h0 := TxAcct.mk' (protoE A) [0] false false
  have h1 := h0.expect (s := 0) (i := [1]) (a := exp8) rfl rfl rfl
  have h2 := h1.complete (c := 0) (x := 4) (i := [9]) (a := done4) rfl rfl rfl rfl
  have h3 := h2.complete (c := 1) (x := 4) (i := [9]) (a := done4) rfl rfl rfl rfl
  have h4 := h3.arrive (s := 0) (i := [1]) (a := { key := [] }) rfl (.inl rfl) rfl rfl rfl
  have h := h4.leave rfl Nat.zero_lt_one hr
  have e1 : List.range (protoE A).slots = [0] := rfl
  rw [e1] at h
  simpa only [protoE, proto, sepAll, sep_emp] using h

/-- **A barrier protocol with transactions** (`BarProtocol`'s transaction fields): one member that
hands in nothing and raises 8 with its arrival, two completion rights of 4 that hand in `A 0` and
`A 1`, and the member's `pre` and `post` both of them. Its transaction rule is proved; the phase
rule is the identity. -/
def barProto {Blk Loc Cell Info : Type} (A : Nat → MProp Blk Loc Cell Info) :
    BarProtocol Blk Loc Cell Info where
  slots := 1
  phases := 1
  level := fun _ => 0
  strict := false
  key := fun _ => []
  pre := fun _ _ => A 0 ∗ A 1
  post := fun _ _ => A 0 ∗ A 1
  phase_rule _ _ _ h := h
  hand := fun _ _ => emp
  up := fun _ _ => 8
  rights := 2
  down := fun _ _ => 4
  give := fun _ c => A c
  down_pos := fun _ _ _ => by decide
  rights_strict := fun _ => rfl
  owner_lt := fun _ _ => by decide
  rights_phases := fun _ => Nat.one_pos
  rights_level := fun _ _ h => absurd h (by omega)
  balanced := fun _ => rfl
  tx_rule := fun _ _ r hr => by
    have e1 : List.range 1 = [0] := rfl
    have e2 : List.range 2 = [0, 1] := rfl
    rw [e1, e2] at hr; rw [e1]
    simpa only [sepAll, emp_sep, sep_emp] using hr

/-- The toy protocol with rights is not strict, and has one phase. -/
example : (barProto A).strict = false ∧ (barProto A).phases = 1 := ⟨rfl, rfl⟩

/-- **A new barrier of the toy protocol agrees with it**: its creator holds the member's slot and
both completion rights (indices `1` and `2`), all idle at phase `0`. -/
example (b i : Tid) (eo : Bool) :
    BarOk (barProto A) (Bar.mk' b 1 false eo) (fun s => if s < 3 then some (.idle i 0) else none) :=
  BarOk.create

/-- **The judgement at the toy protocol**: with its member waiting at phase `0` and the pending
count back at `0`, what the member raised (8) was lowered by both completion rights, so both are
spent. -/
example (o : Bar) (sl : Nat → Option BarSlot) (ho : o.phase = 0)
    (hw : BarSlot.waitAt 0 (sl 0) = true)
    (htx : ((barProto A).raised o sl : Int) - (barProto A).spent o sl = 0) :
    sl 1 = none ∧ sl 2 = none := by
  have h := BarProtocol.spent_all (π := barProto A) (fun s hs => by
    obtain rfl := Nat.lt_one_iff.1 (hs : s < 1); rw [ho]; exact hw) htx
  have h0 := h 0 Nat.zero_lt_two
  have h1 := h 1 Nat.one_lt_two
  rw [ho] at h0 h1
  exact ⟨h0.1, h1.1⟩

/-- **The phase rule with transactions** at that protocol: what the rights hand in is what the
member takes out. -/
example {r : Res Blk Loc Cell Info} (h : (sepAll [0] (fun _ => emp) ∗ (A 0 ∗ (A 1 ∗ emp))) r) :
    sepAll (List.range (barProto A).slots) ((barProto A).post 0) r :=
  (barProto A).full_rule Nat.zero_lt_one h

end FVM.Tests.Concurrency.PoolLogic.TxRule
