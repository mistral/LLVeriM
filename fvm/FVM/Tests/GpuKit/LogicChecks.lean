import FVM.Libraries.GpuKit.LogicSync
import FVM.Libraries.GpuKit.Book
import FVM.Tests.Concurrency.PoolLogic.Logic

/-!
# Tests of `FVM.GpuKit.LaunchSpec`: an arrival that asks the checks reading the barrier's state

The launch (`toy`), over the memory layer's toy: the host creates one strict barrier `B` of three
members, without exit order, spawns three threads and joins them; thread `i` holds slot `i` of `B`
(`tl.slot`). `B`'s protocol (`protoB`): two phases, both of level 0, nothing handed in or taken out
as resources.

Thread 0 drives a barrier `A` with a pending count (`protoA`): one member slot, two phases of levels
0 and 1, not strict, one completion right per phase owned by the slot, the slot raising the count by
1 at each phase and the right lowering it by 1, two observer rights, and its slot polls every phase
(`BarProtocol.polls`): it arrives without waiting and leaves each phase by a test.

* **Thread 0** creates `A` and checks the id the pool gave it: if it is `a₀`, it goes on; otherwise
  it spins for ever and never arrives at `B`. It spawns a child with the completion right of phase
  0; it arrives at phase 0 of `A` **without waiting**, raising the pending count by 1 and asking the
  checks that read the barrier's state (`optA`): a bound of 1 on the count (`txBound`), a test of
  the phase before (`needTested`), and not exceeding what the phase expects (`noExcess`). It arrives
  at phase 0 of `B` handing in both observer rights of `A` for the phase to carry
  (`BarSpec.carryIn`), waits and leaves; it tests phase 0 of `A` until the answer is true, whose
  leave issues it the right of phase 1 (`BarView.arriveSet`); it spawns a second child with that
  right; it arrives at phase 1 of `B`, waits, and at its leave takes both observer rights back
  (`BarSpec.carryOut`); it arrives at phase 1 of `A` without waiting, with the same checks, and
  tests phase 1 until the answer is true. It then holds every entry of `A` there is
  (`BarView.HoldsAll`): its slot, past both phases, and both observer rights; so it frees `A`
  (`BarReq.free`) and finishes with `0`, holding its slot of `B` alone, past both phases.
* **A child** spends the right it holds: a completion that lowers the pending count of `A` by 1,
  does not wait and names the bound 1 on the count (`ArrOpt.Completes`), then finishes with `0`.
* **The siblings**, threads 1 and 2: thread `i` arrives at phase 0 of `B` handing in nothing, and at
  its leave takes out observer right `i - 1` of `A` (`BarProtocol.oIdx`); it tests `A` by parity,
  as an observer, until the last completed phase is even, which phase 0's completion makes it; it
  arrives at phase 1 of `B` handing the right back, waits, leaves and finishes with `0`.

**Every check the arrivals ask is discharged by the rule** (`BarProtocol.ArrAsks`): the bound 1 is
what the slot raises the count by at each phase (`BarProtocol.upSum`); the test of the phase before
asked at phase 1 holds since the slot polls phase 0 (`polls 0 0`), its true test there having
observed the completion; not exceeding the phase needs nothing. The rule shows that none of them
faults, so the launch's theorems below cover them.

The level rule holds at each wait, all at `B` (thread 0 never waits at `A`): thread 0 waits at
phase 0 of `B` (level 0) holding its slot of `A` pending at phase 0, at phase 1 next (level 1), and
at phase 1 of `B` holding it idle at phase 1 (level 1), the right of phase 1 passed to the second
child before; a sibling's observer right is past every phase.

**What `B`'s phases carry**, keyed by the protocol (`cin`, `cout`): at phase 0, slot 0 hands in both
observer rights of `a₀` and slot `s` of 1 and 2 takes out right `s - 1`; at phase 1, slot `s` of 1
and 2 hands in right `s - 1` and slot 0 takes out both; any other protocol carries nothing. The
share-out (`split`) is the threads' obligation.

**The ids.** As in `Tests.GpuKit.LogicCarry`: the pool gives thread 0's first creation the id `a₀`,
its first child's (`a₀_eq`), which the logic does not see, so thread 0 checks the id it got; a
sibling names `A` by `a₀` and learns that `B` is not `a₀` from the leave of phase 0 of `B`
(`BarView.Carried`).

The threads' specification (`tspec`) and the launch's (`tl`) give, under every interleaving, by the
launch rule (`LaunchSpec.toSync`): no barrier fault, `stuck` included, and so none of the checks the
arrivals ask (`toy_no_bar_fault`); no join fault (`toy_no_join_fault`); and the host's end with `0`
and the shared resource back (`toy_done_of`). Runs under three fair schedules end with the host,
the three threads and both children finished with `0` (`outs`): thread 0's polls end only once a
child has run, so a schedule that always runs the first ready thread would poll for ever. The
theorems' axioms are locked.
-/

open FVM.GpuKit

namespace FVM.Tests.GpuKit.LogicChecks

open FVM FVM.Memory FVM.SemM FVM.Concurrency FVM.Tests.Core.Memory.Toy MemModel MProp
open FVM.Tests.Concurrency.Pool.Toy (mem₀)
open FVM.Tests.Concurrency.PoolLogic.Logic (L MP SA mem₀_wf)

/-! ## The launch -/

/-- **`A`'s id in every run**: thread 0's first creation, the first child of thread 0's id
(`a₀_eq`). -/
def a₀ : Tid := (Tid.root.child 1).child 0

/-- **Thread 0's arrivals at `A`**: they do not wait, raise the pending count by 1, and ask the
checks that read the barrier's state: a bound of 1 on the count, a test of the phase before, and not
exceeding what the phase expects. -/
abbrev optA : ArrOpt :=
  { kd := .sync, tx := 1, wait := false, txBound := some 1, needTested := true, noExcess := true }

/-- **A child's completion**: it lowers the pending count of `A` by 1, does not wait, and names the
bound 1 on the count, as thread 0's arrivals do. -/
abbrev optK : ArrOpt := { kd := .sync, tx := -1, wait := false, arrives := false, txBound := some 1 }

/-- A thread's controls: thread 0's (`t0` to `t10`), a child's (`k0`, `k1`) and a sibling's (`s0`
to `s3`), each of thread 0's and a sibling's with `B`'s id `b`, and the spin of a thread that got an
id it does not expect. -/
inductive TC where
  /-- thread 0 creates `A` -/
  | t0 (b : Tid)
  /-- a thread spins for ever -/
  | spin
  /-- thread 0 spawns the child of phase 0 -/
  | t1 (b : Tid)
  /-- thread 0 arrives at phase 0 of `A`, without waiting -/
  | t2 (b : Tid)
  /-- thread 0 arrives at phase 0 of `B`, handing in both observer rights of `A` -/
  | t3 (b : Tid)
  /-- thread 0 tests phase 0 of `A` -/
  | t4 (b : Tid)
  /-- thread 0 spawns the child of phase 1 -/
  | t5 (b : Tid)
  /-- thread 0 arrives at phase 1 of `B` -/
  | t6 (b : Tid)
  /-- thread 0 arrives at phase 1 of `A`, without waiting -/
  | t7 (b : Tid)
  /-- thread 0 tests phase 1 of `A` -/
  | t8 (b : Tid)
  /-- thread 0 frees `A` -/
  | t9 (b : Tid)
  /-- thread 0 finishes -/
  | t10 (b : Tid)
  /-- a child spends the completion right of phase `n` of `A` -/
  | k0 (n : Nat)
  /-- a child finishes -/
  | k1
  /-- a sibling arrives at phase 0 of `B` -/
  | s0 (b : Tid)
  /-- a sibling tests `A` by parity, as an observer -/
  | s1 (b : Tid)
  /-- a sibling arrives at phase 1 of `B`, handing its observer right back -/
  | s2 (b : Tid)
  /-- a sibling finishes -/
  | s3 (b : Tid)

/-- A thread's step. Thread 0 checks the id of the barrier it creates: at `a₀` it goes on, at
another id it spins; its tests of `A` loop back while the answer is false, as does a sibling's. -/
def tstep : Tid → TC → SemM TErr TM Nat (Next TM TM TC Nat)
  | _, .t0 b => pure (.block (.bar (.new 1 false (fun a => if a = a₀ then .t1 b else .spin) false)))
  | _, .spin => pure (.cont .spin)
  | _, .t1 b => pure (.spawn (.k0 0) mem₀ (fun _ => .t2 b) .sync)
  | _, .t2 b => pure (.block (.bar (.arrive a₀ [] (.t3 b) optA)))
  | _, .t3 b => pure (.block (.bar (.arrive b [0] (.t4 b))))
  | _, .t4 b => pure (.block (.bar (.test a₀ (.phase 0) fun t => if t then .t5 b else .t4 b)))
  | _, .t5 b => pure (.spawn (.k0 1) mem₀ (fun _ => .t6 b) .sync)
  | _, .t6 b => pure (.block (.bar (.arrive b [0] (.t7 b))))
  | _, .t7 b => pure (.block (.bar (.arrive a₀ [] (.t8 b) optA)))
  | _, .t8 b => pure (.block (.bar (.test a₀ (.phase 1) fun t => if t then .t9 b else .t8 b)))
  | _, .t9 b => pure (.block (.bar (.free a₀ (.t10 b))))
  | _, .t10 _ => pure (.done 0)
  | _, .k0 _ => pure (.block (.bar (.arrive a₀ [] .k1 optK)))
  | _, .k1 => pure (.done 0)
  | _, .s0 b => pure (.block (.bar (.arrive b [0] (.s1 b))))
  | _, .s1 b => pure (.block (.bar (.test a₀ (.parity false true) fun t => if t then .s2 b else .s1 b)))
  | _, .s2 b => pure (.block (.bar (.arrive b [0] (.s3 b))))
  | _, .s3 _ => pure (.done 0)

/-- The thread program. -/
def tprog : Prog TM TM TErr Nat TC Nat Unit := { L := L, step := tstep, kind := TErr.kind }

/-- **The launch**: one strict barrier `B` of three members, three threads; thread 0 starts at its
creation of `A`, a sibling at its arrival at `B`. -/
def toy : Launch TM TM TErr Nat TC Nat Unit where
  plan := [{ size := 3, strict := true, exitOrd := false }]
  threads := 3
  tp := tprog
  init i bars := if i = 0 then .t0 (bars.getD 0 .root) else .s0 (bars.getD 0 .root)
  st _ _ := mem₀
  ok := 0
  check := none

/-- **`a₀` is thread 0's first child**, the id the pool gives its first creation. -/
theorem a₀_eq : a₀ = (toy.tid 0).child 0 := rfl

/-! ## The protocols and the views -/

/-- **Barrier `A`**: one slot, two phases of levels 0 and 1, not strict, one completion right per
phase owned by the slot, the slot raising the pending count by 1 at each phase and the right
lowering it by 1, nothing handed in, two observer rights (entries 3 and 4, `BarProtocol.oIdx`), and
the slot polls every phase. -/
def protoA : BarProtocol Nat (Nat × Nat) Nat Nat where
  slots := 1
  phases := 2
  level n := n
  strict := false
  key _ := []
  pre _ _ := emp
  post _ _ := emp
  phase_rule _ _ _ h := h
  hand _ _ := emp
  up _ _ := 1
  rights := 1
  down _ _ := 1
  give _ _ := emp
  owner _ := 0
  down_pos _ _ _ := Nat.one_pos
  rights_strict _ := rfl
  owner_lt _ _ := Nat.one_pos
  rights_phases _ := by decide
  rights_level _ n _ := Nat.lt_succ_self n
  balanced _ := rfl
  tx_rule _ _ r hr := by
    have e1 : List.range 1 = [0] := rfl
    rw [e1] at hr ⊢
    simpa only [sepAll, emp_sep, sep_emp] using hr
  observers := 2
  polls _ _ := true

/-- **Barrier `B`**: three slots, two phases of level 0, strict, key `[0]`, nothing handed in. -/
def protoB : BarProtocol Nat (Nat × Nat) Nat Nat where
  slots := 3
  phases := 2
  level _ := 0
  strict := true
  key _ := [0]
  pre _ _ := emp
  post _ _ := emp
  phase_rule _ _ _ h := h

/-- A view of the barriers. -/
abbrev BV := BarView Nat (Nat × Nat) Nat Nat

/-- Observer right `c` of `A` is its entry `c + 3`, past the slot and the two banks of rights. -/
theorem oIdx_A (c : Nat) : protoA.oIdx c = c + 3 := by
  simp only [BarProtocol.oIdx, protoA]; omega

/-- The completion right of phase `n < 2` of `A` is at entry `n + 1`, after the slot. -/
theorem rIdx_A {n : Nat} (hn : n < 2) : protoA.rIdx n 0 = n + 1 := by
  obtain rfl | rfl : n = 0 ∨ n = 1 := (by omega)
  all_goals decide

/-- The rights the slot's arrival at phase 0 issues: the right of phase 1, at entry 2. -/
theorem issues0 (s : Nat) : protoA.issues 0 0 s = true ↔ s = 2 := by
  rw [BarProtocol.issues_iff]
  constructor
  · rintro ⟨-, c, hc, -, rfl⟩
    obtain rfl : c = 0 := by have h1 : c < 1 := hc; omega
    decide
  · rintro rfl; exact ⟨by decide, 0, Nat.one_pos, rfl, by decide⟩

/-- **Every check thread 0's arrivals ask is discharged**: the bound 1 is what the slot raises the
count by (`BarProtocol.upSum`); the test of the phase before holds since the slot polls every
phase; the arrival does not ask `noComplete`. -/
theorem optA_asks (V : BV) (b : Tid) (n : Nat) : protoA.ArrAsks V b 0 n optA := by
  refine ⟨fun B hB => ?_, fun _ _ => rfl, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  have e : B = 1 := (Option.some.inj hB).symm
  subst e
  show ((List.range 1).map fun _ => 1).sum ≤ 1
  decide

/-- **A child's bound is discharged as thread 0's is**: 1 is what the slot raises the count by
(`BarProtocol.upSum`), what the completion's right lowers it by. -/
theorem optK_bound (n : Nat) : ∀ B, optK.txBound = some B → protoA.upSum n ≤ B := by
  intro B hB
  have e : B = 1 := (Option.some.inj hB).symm
  subst e
  show ((List.range 1).map fun _ => 1).sum ≤ 1
  decide

/-- The observer right of `a₀` slot `s` of `B` (1 or 2) takes out, right `s - 1` at entry `s + 2`,
past `A`'s phases. -/
def ob (s : Nat) : BV := fun b' s' => if b' = a₀ ∧ s' = s + 2 then some (protoA, 3) else none

/-- Both observer rights of `a₀`, entries 3 and 4, past `A`'s phases. -/
def ob2 : BV := fun b' s' => if b' = a₀ ∧ (s' = 3 ∨ s' = 4) then some (protoA, 3) else none

/-- **A sibling's view**: slot `x` of `b` at entry `e`, and the observer right of `a₀` at entry
`x + 2` while `o` (right `x - 1`). Thread 0's view at its start is `sv b 0 0 false`. -/
def sv (b : Tid) (x e : Nat) (o : Bool) : BV := fun b' s =>
  if b' = b ∧ s = x then some (protoB, e)
  else if b' = a₀ ∧ s = x + 2 ∧ o = true then some (protoA, 3) else none

/-- **Thread 0's view once `A` exists**: slot 0 of `a₀` at entry `ea`, the completion right of
phase `ea` at entry `ea + 1` while `rt`, both observer rights while `o`, slot 0 of `b` at entry
`eb`. -/
def tv (b : Tid) (ea : Nat) (rt : Bool) (eb : Nat) (o : Bool) : BV := fun b' s =>
  if b' = a₀ then
    (if s = 0 then some (protoA, ea)
      else if s = ea + 1 ∧ rt = true then some (protoA, ea)
      else if (s = 3 ∨ s = 4) ∧ o = true then some (protoA, 3) else none)
  else if b' = b ∧ s = 0 then some (protoB, eb) else none

/-- **A child's view**: the completion right of phase `n` of `a₀`, at entry `n + 1`. -/
def cv (n : Nat) : BV := fun b' s => if b' = a₀ ∧ s = n + 1 then some (protoA, n) else none

/-! ## What `B`'s phases carry -/

/-- **What slot `s` hands in at phase `n`** of a barrier of protocol `π`: at a barrier of three
slots, slot 0 both observer rights of `a₀` at phase 0, slot `s` of 1 and 2 right `s - 1` at phase
1; nothing otherwise. -/
def gIn (π : BarProtocol Nat (Nat × Nat) Nat Nat) (n s : Nat) : BV :=
  if π.slots = 3 ∧ n = 0 ∧ s = 0 then ob2
  else if π.slots = 3 ∧ n = 1 ∧ (s = 1 ∨ s = 2) then ob s
  else BarView.empty

/-- **What slot `s` takes out at its leave of phase `n`** of a barrier of protocol `π`: at a barrier
of three slots, slot `s` of 1 and 2 right `s - 1` of `a₀` at phase 0, slot 0 both rights at phase
1; nothing otherwise. -/
def gOut (π : BarProtocol Nat (Nat × Nat) Nat Nat) (n s : Nat) : BV :=
  if π.slots = 3 ∧ n = 0 ∧ (s = 1 ∨ s = 2) then ob s
  else if π.slots = 3 ∧ n = 1 ∧ s = 0 then ob2
  else BarView.empty

/-- **What a slot may hand in** (`BarSpec.carryIn`): `gIn`. -/
def cin (π : BarProtocol Nat (Nat × Nat) Nat Nat) (n s : Nat) (W : BV) : Prop := W = gIn π n s

/-- **What a slot takes out** (`BarSpec.carryOut`): `gOut`, whatever the slots handed in. -/
def cout (π : BarProtocol Nat (Nat × Nat) Nat Nat) (n s : Nat) (_ : Nat → BV) (G : BV) : Prop :=
  G = gOut π n s

/-- An entry a slot hands in is an observer right of `a₀` at entry 3 or 4: both from slot 0 at
phase 0, its own from slot `s` at phase 1. -/
theorem gIn_some {π : BarProtocol Nat (Nat × Nat) Nat Nat} {n s : Nat} {b' : Tid} {s' : Nat}
    {y : BarProtocol Nat (Nat × Nat) Nat Nat × Nat} (h : gIn π n s b' s' = some y) :
    π.slots = 3 ∧ b' = a₀ ∧ y = (protoA, 3) ∧ (s' = 3 ∨ s' = 4) ∧
      ((n = 0 ∧ s = 0) ∨ (n = 1 ∧ s' = s + 2)) := by
  unfold gIn at h
  split at h
  · rename_i hc
    unfold ob2 at h; split at h
    · rename_i he; cases h; exact ⟨hc.1, he.1, rfl, he.2, .inl hc.2⟩
    · cases h
  · split at h
    · rename_i _ hc
      obtain ⟨h3, h1, hs⟩ := hc
      unfold ob at h; split at h
      · rename_i he; obtain ⟨hb, hs'⟩ := he; cases h
        exact ⟨h3, hb, rfl, by omega, .inr ⟨h1, hs'⟩⟩
      · cases h
    · cases h

/-- An entry a slot takes out is an observer right of `a₀` at entry 3 or 4: its own by slot `s` at
phase 0, both by slot 0 at phase 1. -/
theorem gOut_some {π : BarProtocol Nat (Nat × Nat) Nat Nat} {n s : Nat} {b' : Tid} {s' : Nat}
    {y : BarProtocol Nat (Nat × Nat) Nat Nat × Nat} (h : gOut π n s b' s' = some y) :
    π.slots = 3 ∧ b' = a₀ ∧ y = (protoA, 3) ∧ (s' = 3 ∨ s' = 4) ∧
      ((n = 0 ∧ s' = s + 2) ∨ (n = 1 ∧ s = 0)) := by
  unfold gOut at h
  split at h
  · rename_i hc
    obtain ⟨h3, h0, hs⟩ := hc
    unfold ob at h; split at h
    · rename_i he; obtain ⟨hb, hs'⟩ := he; cases h
      exact ⟨h3, hb, rfl, by omega, .inl ⟨h0, hs'⟩⟩
    · cases h
  · split at h
    · rename_i _ hc
      unfold ob2 at h; split at h
      · rename_i he; cases h; exact ⟨hc.1, he.1, rfl, he.2, .inr hc.2⟩
      · cases h
    · cases h

/-- At a barrier of three slots, slot 0 hands in both rights at phase 0. -/
theorem gIn_0 {π : BarProtocol Nat (Nat × Nat) Nat Nat} (h3 : π.slots = 3) {s' : Nat}
    (hs : s' = 3 ∨ s' = 4) : gIn π 0 0 a₀ s' = some (protoA, 3) := by
  simp [gIn, ob2, h3, hs]

/-- At a barrier of three slots, slot `s' - 2` of 1 and 2 hands in its right, entry `s'`, at
phase 1. -/
theorem gIn_1 {π : BarProtocol Nat (Nat × Nat) Nat Nat} (h3 : π.slots = 3) {s' : Nat}
    (hs : s' = 3 ∨ s' = 4) : gIn π 1 (s' - 2) a₀ s' = some (protoA, 3) := by
  rcases hs with rfl | rfl <;> simp [gIn, ob, h3]

/-- At a barrier of three slots, slot `s' - 2` of 1 and 2 takes out its right, entry `s'`, at
phase 0. -/
theorem gOut_0 {π : BarProtocol Nat (Nat × Nat) Nat Nat} (h3 : π.slots = 3) {s' : Nat}
    (hs : s' = 3 ∨ s' = 4) : gOut π 0 (s' - 2) a₀ s' = some (protoA, 3) := by
  rcases hs with rfl | rfl <;> simp [gOut, ob, h3]

/-- At a barrier of three slots, slot 0 takes out both rights at phase 1. -/
theorem gOut_1 {π : BarProtocol Nat (Nat × Nat) Nat Nat} (h3 : π.slots = 3) {s' : Nat}
    (hs : s' = 3 ∨ s' = 4) : gOut π 1 0 a₀ s' = some (protoA, 3) := by
  simp [gOut, ob2, h3, hs]

/-- **The share-out** (`BarSpec.carry_split`): what each slot takes out (`gOut`) partitions what the
slots handed in (`gIn`): at phase 0 slot 0's two rights go one to each sibling's slot, at phase 1
the siblings' rights go both to slot 0. -/
theorem split (π : BarProtocol Nat (Nat × Nat) Nat Nat) (n : Nat) (Ws : Nat → BV)
    (_ : n < π.phases) (h : ∀ s, s < π.slots → cin π n s (Ws s)) :
    ∃ G, BarView.Shares π.slots Ws G ∧ ∀ s, s < π.slots → cout π n s Ws (G s) := by
  refine ⟨gOut π n, ⟨fun s _ b' s' y hy => ?_, fun s₀ hs₀ b' s' y hy => ?_,
    fun s₁ s₂ _ _ hne b' s' => ?_⟩, fun _ _ => rfl⟩
  · obtain ⟨h3, rfl, rfl, hs', hc⟩ := gOut_some hy
    rcases hc with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨0, by omega, by rw [h 0 (by omega)]; exact gIn_0 h3 hs'⟩
    · exact ⟨s' - 2, by omega, by rw [h (s' - 2) (by omega)]; exact gIn_1 h3 hs'⟩
  · rw [h s₀ hs₀] at hy
    obtain ⟨h3, rfl, rfl, hs', hc⟩ := gIn_some hy
    rcases hc with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨s' - 2, by omega, gOut_0 h3 hs'⟩
    · exact ⟨0, by omega, gOut_1 h3 hs'⟩
  · cases h₁ : gOut π n s₁ b' s' with
    | none => exact .inl rfl
    | some y₁ =>
      cases h₂ : gOut π n s₂ b' s' with
      | none => exact .inr rfl
      | some y₂ =>
        obtain ⟨-, -, -, -, c₁⟩ := gOut_some h₁
        obtain ⟨-, -, -, -, c₂⟩ := gOut_some h₂
        omega

/-! ## The views' lemmas -/

section Views

variable {b : Tid}

/-- A barrier with no entry in a view of a slot of `b` is not `b`. -/
theorem sv_fresh {a : Tid} {x : Nat} (h : ∀ sl, sv b x 0 false a sl = none) : a ≠ b := by
  rintro rfl; have := h x; simp [sv] at this

/-- **Thread 0's view after the creation of `A`** (`BarView.add`): its slot of `A`, the completion
right of phase 0 and both observer rights, beside its slot of `B`. -/
theorem add_A : (sv b 0 0 false).add a₀ protoA = tv b 0 true 0 true := by
  funext b' s
  by_cases h1 : b' = a₀
  · subst h1
    have e1 : protoA.slots + protoA.rights = 2 := rfl
    have e2 : protoA.slots + 2 * protoA.rights = 3 := rfl
    have e3 : protoA.observers = 2 := rfl
    have e4 : protoA.obsAt 0 = 3 := rfl
    simp only [BarView.add, tv, ite_true, e1, e2, e3, e4]
    rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ 5 ≤ s by omega)
      with rfl | rfl | rfl | rfl | rfl | h
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
  · simp [BarView.add, tv, sv, h1]

/-- **Thread 0 passes the completion right of phase `ea` to a child**: the child's view is part of
thread 0's, which keeps the rest. -/
theorem pass_child {ea : Nat} (hea : ea < 2) (eb : Nat) (o : Bool) :
    (cv ea).Sub (tv b ea true eb o) ∧ (tv b ea true eb o).without (cv ea) = tv b ea false eb o := by
  refine ⟨fun b' s y hy => ?_, ?_⟩
  · unfold cv at hy
    split at hy
    · rename_i he; obtain ⟨rfl, rfl⟩ := he; cases hy; simp [tv]
    · cases hy
  · funext b' s
    by_cases h : b' = a₀ ∧ s = ea + 1
    · obtain ⟨rfl, rfl⟩ := h
      obtain rfl | rfl : ea = 0 ∨ ea = 1 := (by omega)
      all_goals simp [BarView.without, cv, tv]
    · simp only [BarView.without, cv, h, ite_false, Option.isSome_none, Bool.false_eq_true]
      unfold tv
      by_cases h1 : b' = a₀
      · subst h1
        have : ¬ s = ea + 1 := fun e => h ⟨rfl, e⟩
        simp [this]
      · simp [h1]

/-- Thread 0's view, holding no right, with its slot of `A` set. -/
theorem tv_setA (ea ea' eb : Nat) (o : Bool) :
    (tv b ea false eb o).set a₀ 0 (some (protoA, ea')) = tv b ea' false eb o := by
  funext b' s
  by_cases h1 : b' = a₀
  · subst h1; by_cases h2 : s = 0 <;> simp [BarView.set, tv, h2]
  · simp [BarView.set, tv, h1]

/-- Thread 0's view with its slot of `B` set. -/
theorem tv_setB (hb : a₀ ≠ b) (ea : Nat) (rt : Bool) (eb eb' : Nat) (o : Bool) :
    (tv b ea rt eb o).set b 0 (some (protoB, eb')) = tv b ea rt eb' o := by
  funext b' s
  by_cases h1 : b' = b ∧ s = 0
  · obtain ⟨rfl, rfl⟩ := h1; simp [BarView.set, tv, Ne.symm hb]
  · simp only [BarView.set, h1, ite_false]
    unfold tv
    by_cases h2 : b' = a₀
    · simp [h2]
    · simp [h2, h1]

/-- Thread 0's view, holding no right, without both observer rights. -/
theorem tv_without (ea eb : Nat) :
    (tv b ea false eb true).without ob2 = tv b ea false eb false := by
  funext b' s
  by_cases h1 : b' = a₀
  · subst h1
    by_cases h2 : s = 3 ∨ s = 4
    · rcases h2 with rfl | rfl <;> simp [BarView.without, ob2, tv]
    · simp [BarView.without, ob2, tv, h2]
  · simp [BarView.without, ob2, tv, h1]

/-- **Thread 0's view with what `B` carried back to it**: both observer rights rejoin it. -/
theorem tv_union (hb : a₀ ≠ b) (ea eb : Nat) :
    (tv b ea false eb false).union ob2 = tv b ea false eb true := by
  funext b' s
  by_cases h1 : b' = a₀
  · subst h1
    by_cases h2 : s = 3 ∨ s = 4
    · rcases h2 with rfl | rfl <;> simp [BarView.union, ob2, tv]
    · by_cases h3 : s = 0
      · subst h3; simp [BarView.union, tv]
      · simp [BarView.union, ob2, tv, h2, h3]
  · by_cases h2 : b' = b ∧ s = 0
    · obtain ⟨rfl, rfl⟩ := h2; simp [BarView.union, tv, h1]
    · simp [BarView.union, ob2, tv, h1, h2]

/-- **The true answer of thread 0's test of phase 0**: its slot of `A` moves on to phase 1 and the
right of phase 1 it owns is issued to it (`BarView.arriveSet`). -/
theorem arrive0 : (tv b 4 false 1 false).arriveSet protoA a₀ 0 0 = tv b 1 true 1 false := by
  funext b' s
  rw [BarView.arriveSet_apply]
  by_cases hb' : b' = a₀
  · subst hb'
    by_cases h2 : s = 2
    · subst h2; simp [tv, (issues0 2).2 rfl]
    · have hi : protoA.issues 0 0 s = false := by
        cases h : protoA.issues 0 0 s
        · rfl
        · exact absurd ((issues0 s).1 h) h2
      by_cases h0 : s = 0
      · subst h0; simp [tv]
      · simp [tv, hi, h0, h2]
  · simp [tv, hb']

/-- Thread 0's entries of `B`: its slot 0, alone. -/
theorem tv_at_b (hb : a₀ ≠ b) {ea : Nat} {rt : Bool} {eb : Nat} {o : Bool} {sl : Nat}
    {y : BarProtocol Nat (Nat × Nat) Nat Nat × Nat} (h : tv b ea rt eb o b sl = some y) :
    sl = 0 ∧ y = (protoB, eb) := by
  simp only [tv, Ne.symm hb, ite_false, true_and] at h
  split at h
  · rename_i h0; cases h; exact ⟨h0, rfl⟩
  · cases h

/-- Thread 0's entries of `A`: of protocol `protoA`; its slot 0 or its right at entry `ea`, or an
observer right past the phases. -/
theorem tv_at_a {ea : Nat} {rt : Bool} {eb : Nat} {o : Bool} {sl : Nat}
    {π : BarProtocol Nat (Nat × Nat) Nat Nat} {e : Nat} (h : tv b ea rt eb o a₀ sl = some (π, e)) :
    π = protoA ∧ ((sl = 0 ∧ e = ea) ∨ (rt = true ∧ e = ea) ∨ e = 3) := by
  simp only [tv, ite_true] at h
  split at h
  · rename_i h0; cases h; exact ⟨rfl, .inl ⟨h0, rfl⟩⟩
  · split at h
    · rename_i h0; cases h; exact ⟨rfl, .inr (.inl ⟨h0.2, rfl⟩)⟩
    · split at h
      · cases h; exact ⟨rfl, .inr (.inr rfl)⟩
      · cases h

/-- **The level rule at `B`**, for thread 0 holding no right: its slot of `A`, pending at phase 0
(entry 4) or idle at phase 1 (entry 1), is at phase 1 next, of level 1; its observer rights are
past every phase. -/
theorem tv_level_B (hb : a₀ ≠ b) {ea : Nat} (hea : ea = 1 ∨ ea = 4) (eb : Nat) (o : Bool) :
    (tv b ea false eb o).LevelOk b 0 0 := by
  intro b' s' π' n' hne h hn
  by_cases h1 : b' = a₀
  · subst h1
    obtain ⟨rfl, hc⟩ := tv_at_a h
    rcases hc with ⟨-, rfl⟩ | ⟨hrt, -⟩ | rfl
    · rcases hea with rfl | rfl <;> decide
    · cases hrt
    · exact absurd hn (by decide)
  · by_cases h2 : b' = b
    · subst h2; obtain ⟨rfl, -⟩ := tv_at_b hb h; exact absurd ⟨rfl, rfl⟩ hne
    · simp [tv, h1, h2] at h

/-- **Thread 0 holds every entry of `A`** once phase 1 of `B` handed both observer rights back and
its test found phase 1 of `A` completed (`BarView.HoldsAll`): its slot 0 at entry 2, past both
phases, and both observer rights, `A`'s entries 3 and 4, at entry 3; the completion rights are
spent. -/
theorem tv_holdsAll (eb : Nat) : (tv b 2 false eb true).HoldsAll a₀ protoA := by
  refine ⟨Nat.one_pos, fun s hs => ?_, fun c hc => ?_⟩
  · obtain rfl : s = 0 := by change s < 1 at hs; omega
    show tv b 2 false eb true a₀ 0 = some (protoA, 2)
    simp [tv]
  · show tv b 2 false eb true a₀ (protoA.oIdx c) = some (protoA, 3)
    rw [oIdx_A]
    rcases (show c = 0 ∨ c = 1 by change c < 2 at hc; omega) with rfl | rfl <;> simp [tv]

/-- **Thread 0's view once it freed `A`** (`BarView.clear`): its slot of `B` alone, as a view of a
slot of `B` with no observer right. -/
theorem tv_clear (hb : a₀ ≠ b) (ea : Nat) (rt : Bool) (eb : Nat) (o : Bool) :
    (tv b ea rt eb o).clear a₀ = sv b 0 eb false := by
  funext b' s
  by_cases h1 : b' = a₀
  · subst h1; simp [BarView.clear, sv, hb]
  · simp [BarView.clear, tv, sv, h1]

/-- What thread 0 hands in at phase 0 of `B`: both observer rights, in its view, of another
barrier. -/
theorem ob2_in (hb : a₀ ≠ b) : ob2.Sub (tv b 4 false 0 true) ∧ ob2.Carried b := by
  refine ⟨fun b' s y hy => ?_, fun s => ?_, fun b' s π' e hy => ?_⟩
  · unfold ob2 at hy
    split at hy
    · rename_i he; obtain ⟨rfl, hs⟩ := he; cases hy
      rcases hs with rfl | rfl <;> simp [tv]
    · cases hy
  · simp [ob2, Ne.symm hb]
  · unfold ob2 at hy
    split at hy
    · cases hy; rfl
    · cases hy

/-- A child holds the completion right of its phase. -/
theorem cv_right {n : Nat} (hn : n < 2) : cv n a₀ (protoA.rIdx n 0) = some (protoA, n) := by
  rw [rIdx_A hn]; simp [cv]

/-- **A child's completion leaves it no entry**: every slot's phases are over. -/
theorem cv_spend {n : Nat} (hn : n < 2) : ((cv n).set a₀ (protoA.rIdx n 0) none).Idle := by
  have e : (cv n).set a₀ (protoA.rIdx n 0) none = BarView.empty := by
    rw [rIdx_A hn]
    funext b' s
    by_cases h : b' = a₀ ∧ s = n + 1
    · simp [BarView.set, h, BarView.empty]
    · simp [BarView.set, cv, BarView.empty, h]
  rw [e]; exact BarView.empty_idle

/-- A sibling's view with its slot of `B` set. -/
theorem sv_set (x e e' : Nat) (o : Bool) :
    (sv b x e o).set b x (some (protoB, e')) = sv b x e' o := by
  funext b' s
  by_cases h1 : b' = b ∧ s = x
  · simp [BarView.set, sv, h1]
  · simp only [BarView.set, h1, ite_false]; unfold sv; rw [ite_eq_right h1, ite_eq_right h1]

/-- A sibling's view without its observer right. -/
theorem sv_without (hb : a₀ ≠ b) (x e : Nat) : (sv b x e true).without (ob x) = sv b x e false := by
  funext b' s
  by_cases h1 : b' = a₀ ∧ s = x + 2
  · obtain ⟨rfl, rfl⟩ := h1; simp [BarView.without, ob, sv, hb]
  · simp only [BarView.without, ob, h1, ite_false, Option.isSome_none, Bool.false_eq_true]
    unfold sv
    split
    · rfl
    · rw [ite_eq_right (fun h => h1 ⟨h.1, h.2.1⟩), ite_eq_right (fun h => by simp at h)]

/-- **A sibling's view with what `B` carried to it**: its observer right joins it. -/
theorem sv_union (hb : a₀ ≠ b) (x e : Nat) : (sv b x e false).union (ob x) = sv b x e true := by
  funext b' s
  by_cases h1 : b' = b ∧ s = x
  · obtain ⟨rfl, rfl⟩ := h1; simp [BarView.union, sv]
  · by_cases h2 : b' = a₀ ∧ s = x + 2
    · obtain ⟨rfl, rfl⟩ := h2; simp [BarView.union, sv, ob, hb]
    · simp only [BarView.union, sv, h1, ite_false]
      rw [ite_eq_right (fun h => by simp at h), ite_eq_right (fun h => h2 ⟨h.1, h.2.1⟩)]
      simp only [ob, ite_eq_right h2]

/-- A sibling's entries of `B`: its slot `x`, alone. -/
theorem sv_at_b (hb : a₀ ≠ b) {x e : Nat} {o : Bool} {sl : Nat}
    {y : BarProtocol Nat (Nat × Nat) Nat Nat × Nat} (h : sv b x e o b sl = some y) :
    sl = x ∧ y = (protoB, e) := by
  unfold sv at h
  split at h
  · rename_i h0; cases h; exact ⟨h0.2, rfl⟩
  · rw [ite_eq_right (fun h => hb h.1.symm)] at h; cases h

/-- A sibling's view without its observer right has at `b` its slot alone, whatever `b` is. -/
theorem sv_at_b_off {x e : Nat} {sl : Nat} {y : BarProtocol Nat (Nat × Nat) Nat Nat × Nat}
    (h : sv b x e false b sl = some y) : sl = x ∧ y = (protoB, e) := by
  unfold sv at h
  split at h
  · rename_i h0; cases h; exact ⟨h0.2, rfl⟩
  · simp at h

/-- **The level rule at `B`**, for a sibling: its observer right is past every phase. -/
theorem sv_level (x e : Nat) (o : Bool) (lv : Nat) : (sv b x e o).LevelOk b x lv := by
  intro b' s' π' n' hne h hn
  unfold sv at h
  rw [ite_eq_right hne] at h
  split at h
  · cases h; exact absurd hn (by decide)
  · cases h

/-- A sibling's view at its end, or thread 0's, has every slot's phases over. -/
theorem sv_idle (x : Nat) (o : Bool) : (sv b x 2 o).Idle := by
  intro b' s π n h
  unfold sv at h
  split at h
  · cases h; decide
  · split at h
    · cases h; decide
    · cases h

/-- A sibling holds observer right `x - 1` of `A` once `B` carried it. -/
theorem sv_obs (hb : a₀ ≠ b) {x : Nat} (hx : x = 1 ∨ x = 2) (e : Nat) :
    sv b x e true a₀ (protoA.oIdx (x - 1)) = some (protoA, protoA.phases + 1) := by
  rw [oIdx_A, show x - 1 + 3 = x + 2 by omega]
  simp [sv, hb]; rfl

/-- What a sibling hands back at phase 1 of `B`: its observer right, in its view, of another
barrier. -/
theorem ob_in (hb : a₀ ≠ b) (x : Nat) : (ob x).Sub (sv b x 1 true) ∧ (ob x).Carried b := by
  refine ⟨fun b' s y hy => ?_, fun s => ?_, fun b' s π' e hy => ?_⟩
  · unfold ob at hy
    split at hy
    · rename_i he; obtain ⟨rfl, rfl⟩ := he; cases hy; simp [sv, hb]
    · cases hy
  · simp [ob, Ne.symm hb]
  · unfold ob at hy
    split at hy
    · cases hy; rfl
    · cases hy

end Views

/-! ## The threads' specification -/

/-- What a thread knows and owns at a control, for its index `x`: its view; a sibling's index is 1
or 2, and thread 0 or a sibling past its start knows that `B` is not `a₀`. A child holds the
completion right of its phase until it spends it. -/
def IvR : Nat → BV → TC → MP
  | _, V, .t0 b => fun r => V = sv b 0 0 false ∧ emp r
  | _, _, .spin => emp
  | _, V, .t1 b => fun r => (a₀ ≠ b ∧ V = tv b 0 true 0 true) ∧ emp r
  | _, V, .t2 b => fun r => (a₀ ≠ b ∧ V = tv b 0 false 0 true) ∧ emp r
  | _, V, .t3 b => fun r => (a₀ ≠ b ∧ V = tv b 4 false 0 true) ∧ emp r
  | _, V, .t4 b => fun r => (a₀ ≠ b ∧ V = tv b 4 false 1 false) ∧ emp r
  | _, V, .t5 b => fun r => (a₀ ≠ b ∧ V = tv b 1 true 1 false) ∧ emp r
  | _, V, .t6 b => fun r => (a₀ ≠ b ∧ V = tv b 1 false 1 false) ∧ emp r
  | _, V, .t7 b => fun r => (a₀ ≠ b ∧ V = tv b 1 false 2 true) ∧ emp r
  | _, V, .t8 b => fun r => (a₀ ≠ b ∧ V = tv b 5 false 2 true) ∧ emp r
  | _, V, .t9 b => fun r => (a₀ ≠ b ∧ V = tv b 2 false 2 true) ∧ emp r
  | _, V, .t10 b => fun r => V = sv b 0 2 false ∧ emp r
  | _, V, .k0 n => fun r => (n < 2 ∧ V = cv n) ∧ emp r
  | _, V, .k1 => fun r => V.Idle ∧ emp r
  | x, V, .s0 b => fun r => ((x = 1 ∨ x = 2) ∧ V = sv b x 0 false) ∧ emp r
  | x, V, .s1 b => fun r => ((x = 1 ∨ x = 2) ∧ a₀ ≠ b ∧ V = sv b x 1 true) ∧ emp r
  | x, V, .s2 b => fun r => ((x = 1 ∨ x = 2) ∧ a₀ ≠ b ∧ V = sv b x 1 true) ∧ emp r
  | x, V, .s3 b => fun r => ((x = 1 ∨ x = 2) ∧ a₀ ≠ b ∧ V = sv b x 2 false) ∧ emp r

/-- The threads' assertions: `IvR`, reading no memory. -/
def Iv (_ : Tid) (x : Nat) (_ : Perms Nat) (V : BV) (c : TC) : SA := fun _ _ _ => IvR x V c

/-- The waits: thread 0 at phases 0 and 1 of `B`, and in the true answers of its tests of `A`
(phase 0, its slot moved on and the right of phase 1 issued, and phase 1); a sibling at phases 0
and 1 of `B`. -/
def WtP : Nat → BV → Wait TM TC Nat → Prop
  | _, V, .bar (.phase b' n (.t4 b)) => n = 0 ∧ b' = b ∧ a₀ ≠ b ∧ V = tv b 4 false 1 false
  | _, V, .bar (.phase b' n (.t5 b)) => n = 0 ∧ b' = a₀ ∧ a₀ ≠ b ∧ V = tv b 1 true 1 false
  | _, V, .bar (.phase b' n (.t7 b)) => n = 1 ∧ b' = b ∧ a₀ ≠ b ∧ V = tv b 1 false 2 false
  | _, V, .bar (.phase b' n (.t9 b)) => n = 1 ∧ b' = a₀ ∧ a₀ ≠ b ∧ V = tv b 2 false 2 true
  | x, V, .bar (.phase b' n (.s1 b)) =>
      n = 0 ∧ b' = b ∧ (x = 1 ∨ x = 2) ∧ V = sv b x 1 false
  | x, V, .bar (.phase b' n (.s3 b)) =>
      n = 1 ∧ b' = b ∧ (x = 1 ∨ x = 2) ∧ a₀ ≠ b ∧ V = sv b x 2 false
  | _, _, _ => False

/-- The threads' assertions when blocked, owning nothing. -/
def Wt' (_ : Tid) (x : Nat) (_ : Perms Nat) (V : BV) (w : Wait TM TC Nat) : SA :=
  fun _ _ _ r => WtP x V w ∧ emp r

/-- Every thread finishes owning nothing. -/
def Po (_ : Tid) (_ : Nat) (_ : Nat) : SA := fun _ _ _ r => emp r

/-- No shared resource. -/
def S0 : TM → MProp Nat (Nat × Nat) Nat Nat := fun _ => emp

/-- No shared resource around an assertion is the assertion. -/
theorem withS_S0 (L' : Lens TM TM) (P : SA) : withS L' S0 P = P := by
  funext o s h; simp only [withS, S0, emp_sep]

/-- A step that returns `a` at once, by its postcondition at `a`. -/
theorem tpure {α : Type} (a : α) {P : SA} {Q : α → SA}
    {QE : SEAssn Nat (Nat × Nat) Nat Nat TErr TM Nat} {D : DivPost Nat}
    (h : ∀ o s hi r, P o s hi r → Q a o s hi r) :
    LTriple L (pure a : SemM TErr TM Nat α) P Q QE D :=
  (LTriple.pure (Q := Q) a).conseq h (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)

/-- A resource joined with the empty one. -/
theorem join_emp (r : Res Nat (Nat × Nat) Nat Nat) : Res.Join r Res.emp r :=
  (Res.Join.emp_left_iff.2 rfl).comm

/-- A step that is a `pure`, from what its precondition gives. -/
theorem triple_pure (i : Tid) (x : Nat) (P : Perms Nat) (V : BV) (c : TC)
    (nx : Next TM TM TC Nat) (hs : tstep i c = pure nx)
    (h : ∀ o s hi r, Iv i x P V c o s hi r → barNextAssn Iv Po Wt' cin L i x P V nx o s hi r) :
    LTriple L (tstep i c) (Iv i x P V c) (barNextAssn Iv Po Wt' cin L i x P V)
      (fun _ _ _ _ => False) (fun _ => True) := by
  rw [hs]; exact tpure nx h

/-- **The threads' specification**, of the thread program alone: thread 0's arrivals at `A` ask
the checks that read the barrier's state, under `optA_asks`; thread 0 hands both observer rights of
`A` in at phase 0 of `B` and takes them back at phase 1, then frees `A`; the siblings take one each
at phase 0 and hand it back at phase 1 (`cin`, `cout`, `split`). -/
def tspec : BarSpec tprog Nat where
  S := S0
  Inv := Iv
  Post := Po
  Wt := Wt'
  QE _ _ _ _ _ := fun _ _ _ _ => False
  D _ _ := True
  G _ _ _ := True
  carryIn := cin
  carryOut := cout
  carry_split := split
  triple i x P V c := by
    simp only [withS_S0]
    cases c with
    | t0 b =>
      -- thread 0 creates `A`, and goes on only at `a₀`
      refine triple_pure i x P V (.t0 b) _ rfl fun _ _ _ r ⟨hV, hr⟩ =>
        ⟨trivial, fun a ha => ⟨protoA, rfl, rfl, ?_⟩⟩
      by_cases e : a = a₀
      · subst e
        have hb : a₀ ≠ b := sv_fresh (by rw [← hV]; exact ha)
        show IvR x _ (if a₀ = a₀ then .t1 b else .spin) r
        rw [ite_eq_left rfl, hV, add_A]
        exact ⟨⟨hb, rfl⟩, hr⟩
      · show IvR x _ (if a = a₀ then .t1 b else .spin) r
        rw [ite_eq_right e]
        exact hr
    | spin => exact triple_pure i x P V .spin _ rfl fun _ _ _ _ hr => ⟨trivial, hr⟩
    | t1 b =>
      -- thread 0 spawns the child of phase 0, passing it the completion right of phase 0
      exact triple_pure i x P V (.t1 b) _ rfl fun _ _ _ r ⟨⟨hb, hV⟩, hr⟩ _ _ _ _ =>
        ⟨0, Perms.empty, cv 0, Perms.empty_sub _,
          by rw [hV]; exact (pass_child (by decide) 0 true).1,
          r, Res.emp, join_emp r,
          ⟨⟨hb, by rw [hV, (pass_child (by decide) 0 true).2]⟩, hr⟩, ⟨⟨by decide, rfl⟩, rfl⟩⟩
    | t2 b =>
      -- thread 0's arrival at phase 0 of `A`, without waiting, asking the checks
      exact triple_pure i x P V (.t2 b) _ rfl fun _ _ _ r ⟨⟨hb, hV⟩, hr⟩ =>
        ⟨trivial, rfl, 0, protoA, 0, by rw [hV]; simp [tv], Nat.one_pos, by decide,
          fun h => absurd h (by decide), rfl, optA_asks _ _ _,
          BarView.empty, BarView.empty_sub _, BarView.empty_carried _,
          by simp [cin, gIn, protoA], Res.emp, r, (join_emp r).comm, rfl,
          ⟨hb, by rw [hV, BarView.without_empty]; exact tv_setA 0 4 0 true⟩, hr⟩
    | t3 b =>
      -- thread 0's arrival at phase 0 of `B`, handing in both observer rights of `A`
      exact triple_pure i x P V (.t3 b) _ rfl fun _ _ _ r ⟨⟨hb, hV⟩, hr⟩ =>
        ⟨trivial, rfl, 0, protoB, 0, by rw [hV]; simp [tv, Ne.symm hb], by decide, by decide,
          fun _ => rfl, by rw [hV]; exact tv_level_B hb (.inr rfl) 0 true, rfl, rfl,
          BarProtocol.arrAsks_of_plain _ _ _ _ _ rfl rfl rfl,
          ob2, by rw [hV]; exact (ob2_in hb).1, (ob2_in hb).2, by simp [cin, gIn, protoB],
          Res.emp, r, (join_emp r).comm, rfl,
          ⟨⟨rfl, rfl, hb, by
            rw [hV, BarView.arriveSet_eq_set rfl, tv_without]
            exact tv_setB hb 4 false 0 1 false⟩, hr⟩⟩
    | t4 b =>
      -- thread 0's test of phase 0 of `A`: false, it polls again; true, it leaves the phase
      exact triple_pure i x P V (.t4 b) _ rfl fun _ _ _ r ⟨⟨hb, hV⟩, hr⟩ =>
        ⟨trivial, .inl ⟨0, protoA, 0, by rw [hV]; simp [tv, protoA], rfl, ⟨⟨hb, hV⟩, hr⟩,
          ⟨rfl, rfl, hb, by rw [hV]; exact arrive0⟩, hr⟩⟩
    | t5 b =>
      -- thread 0 spawns the child of phase 1, passing it the right its test was issued
      exact triple_pure i x P V (.t5 b) _ rfl fun _ _ _ r ⟨⟨hb, hV⟩, hr⟩ _ _ _ _ =>
        ⟨0, Perms.empty, cv 1, Perms.empty_sub _,
          by rw [hV]; exact (pass_child (by decide) 1 false).1,
          r, Res.emp, join_emp r,
          ⟨⟨hb, by rw [hV, (pass_child (by decide) 1 false).2]⟩, hr⟩, ⟨⟨by decide, rfl⟩, rfl⟩⟩
    | t6 b =>
      -- thread 0's arrival at phase 1 of `B`, handing in nothing
      exact triple_pure i x P V (.t6 b) _ rfl fun _ _ _ r ⟨⟨hb, hV⟩, hr⟩ =>
        ⟨trivial, rfl, 0, protoB, 1, by rw [hV]; simp [tv, Ne.symm hb], by decide, by decide,
          fun _ => rfl, by rw [hV]; exact tv_level_B hb (.inl rfl) 1 false, rfl, rfl,
          BarProtocol.arrAsks_of_plain _ _ _ _ _ rfl rfl rfl,
          BarView.empty, BarView.empty_sub _, BarView.empty_carried _,
          by simp [cin, gIn, protoB], Res.emp, r, (join_emp r).comm, rfl,
          ⟨⟨rfl, rfl, hb, by
            rw [hV, BarView.without_empty, BarView.arriveSet_eq_set rfl]
            exact tv_setB hb 1 false 1 2 false⟩, hr⟩⟩
    | t7 b =>
      -- thread 0's arrival at phase 1 of `A`, without waiting, asking the checks: its test of the
      -- phase before is discharged by `polls 0 0`
      exact triple_pure i x P V (.t7 b) _ rfl fun _ _ _ r ⟨⟨hb, hV⟩, hr⟩ =>
        ⟨trivial, rfl, 0, protoA, 1, by rw [hV]; simp [tv], Nat.one_pos, by decide,
          fun h => absurd h (by decide), rfl, optA_asks _ _ _,
          BarView.empty, BarView.empty_sub _, BarView.empty_carried _,
          by simp [cin, gIn, protoA], Res.emp, r, (join_emp r).comm, rfl,
          ⟨hb, by rw [hV, BarView.without_empty]; exact tv_setA 1 5 2 true⟩, hr⟩
    | t8 b =>
      -- thread 0's test of phase 1 of `A`, the last: the true answer issues nothing
      exact triple_pure i x P V (.t8 b) _ rfl fun _ _ _ r ⟨⟨hb, hV⟩, hr⟩ =>
        ⟨trivial, .inl ⟨0, protoA, 1, by rw [hV]; simp [tv, protoA], rfl, ⟨⟨hb, hV⟩, hr⟩,
          ⟨rfl, rfl, hb, by
            rw [hV, BarView.arriveSet_last (π := protoA) (n := 1) (Nat.le_refl _)]
            exact tv_setA 5 2 2 true⟩, hr⟩⟩
    | t9 b =>
      -- thread 0 frees `A`, holding every entry of it, and resumes without them
      exact triple_pure i x P V (.t9 b) _ rfl fun _ _ _ _ ⟨⟨hb, hV⟩, hr⟩ =>
        ⟨trivial, ⟨protoA, by rw [hV]; exact tv_holdsAll 2⟩, by rw [hV, tv_clear hb], hr⟩
    | t10 b =>
      exact triple_pure i x P V (.t10 b) _ rfl fun _ _ _ _ ⟨hV, hr⟩ =>
        ⟨by rw [hV]; exact sv_idle 0 false, hr⟩
    | k0 n =>
      -- a child spends the completion right of its phase
      exact triple_pure i x P V (.k0 n) _ rfl fun _ _ _ r ⟨⟨hn, hV⟩, hr⟩ =>
        ⟨trivial, rfl, 0, protoA, n, by rw [hV]; exact cv_right hn, Nat.one_pos, rfl,
          optK_bound n, r, Res.emp, join_emp r, hr, by rw [hV]; exact cv_spend hn, rfl⟩
    | k1 =>
      exact triple_pure i x P V .k1 _ rfl fun _ _ _ _ ⟨hV, hr⟩ => ⟨hV, hr⟩
    | s0 b =>
      -- a sibling's arrival at phase 0 of `B`, handing in nothing
      exact triple_pure i x P V (.s0 b) _ rfl fun _ _ _ r ⟨⟨hx, hV⟩, hr⟩ =>
        ⟨trivial, rfl, x, protoB, 0, by rw [hV]; simp [sv], show x < 3 by omega, by decide,
          fun _ => rfl, by rw [hV]; exact sv_level x 0 false _, rfl, rfl,
          BarProtocol.arrAsks_of_plain _ _ _ _ _ rfl rfl rfl,
          BarView.empty, BarView.empty_sub _, BarView.empty_carried _,
          by rcases hx with rfl | rfl <;> simp [cin, gIn, protoB], Res.emp, r, (join_emp r).comm,
          rfl, ⟨⟨rfl, rfl, hx, by
            rw [hV, BarView.without_empty, BarView.arriveSet_eq_set rfl]
            exact sv_set x 0 1 false⟩, hr⟩⟩
    | s1 b =>
      -- a sibling's test of `A` by parity with the observer right `B` carried to it
      exact triple_pure i x P V (.s1 b) _ rfl fun _ _ _ r ⟨⟨hx, hb, hV⟩, hr⟩ =>
        ⟨trivial, .inr (.inl ⟨x - 1, protoA, by rw [hV]; exact sv_obs hb hx 1,
          show x - 1 < 2 by omega, ⟨⟨hx, hb, hV⟩, hr⟩, ⟨⟨hx, hb, hV⟩, hr⟩⟩)⟩
    | s2 b =>
      -- a sibling's arrival at phase 1 of `B`, handing its observer right back
      exact triple_pure i x P V (.s2 b) _ rfl fun _ _ _ r ⟨⟨hx, hb, hV⟩, hr⟩ =>
        ⟨trivial, rfl, x, protoB, 1, by rw [hV]; simp [sv], show x < 3 by omega, by decide,
          fun _ => rfl, by rw [hV]; exact sv_level x 1 true _, rfl, rfl,
          BarProtocol.arrAsks_of_plain _ _ _ _ _ rfl rfl rfl,
          ob x, by rw [hV]; exact (ob_in hb x).1, (ob_in hb x).2,
          by rcases hx with rfl | rfl <;> simp [cin, gIn, protoB], Res.emp, r, (join_emp r).comm,
          rfl, ⟨⟨rfl, rfl, hx, hb, by
            rw [hV, BarView.arriveSet_eq_set rfl, sv_without hb]
            exact sv_set x 1 2 false⟩, hr⟩⟩
    | s3 b =>
      exact triple_pure i x P V (.s3 b) _ rfl fun _ _ _ _ ⟨⟨_, _, hV⟩, hr⟩ =>
        ⟨by rw [hV]; exact sv_idle x false, hr⟩
  guar _ _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  stableInv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  stablePost _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  stableWt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  join _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha := by
    obtain ⟨_, _, _, hf, _⟩ := ha; exact hf.1.elim
  wake _ _ _ _ _ _ _ _ _ _ _ h := h.1.elim
  leave _ x _ V b n c sl π _ _ _ a hv Ws G hG hC ha := by
    obtain ⟨_, d, hj, ⟨hw, rfl⟩, hd⟩ := ha
    rw [Res.Join.emp_left_iff.1 hj]
    cases c with
    | t4 b' =>
      -- thread 0 leaves phase 0 of `B`: nothing carried to slot 0
      obtain ⟨rfl, rfl, hb, rfl⟩ := hw
      obtain ⟨rfl, e⟩ := tv_at_b hb hv; cases e
      obtain rfl : G = BarView.empty := by simpa [cout, gOut, protoB] using hG
      rw [BarView.union_empty]
      exact ⟨⟨hb, rfl⟩, hd⟩
    | t5 b' =>
      -- thread 0 leaves phase 0 of `A` by its true test: nothing carried
      obtain ⟨rfl, rfl, hb, rfl⟩ := hw
      obtain ⟨rfl, -⟩ := tv_at_a hv
      obtain rfl : G = BarView.empty := by simpa [cout, gOut, protoA] using hG
      rw [BarView.union_empty]
      exact ⟨⟨hb, rfl⟩, hd⟩
    | t7 b' =>
      -- thread 0 leaves phase 1 of `B`: both observer rights carried back to slot 0
      obtain ⟨rfl, rfl, hb, rfl⟩ := hw
      obtain ⟨rfl, e⟩ := tv_at_b hb hv; cases e
      obtain rfl : G = ob2 := by simpa [cout, gOut, protoB] using hG
      rw [tv_union hb]
      exact ⟨⟨hb, rfl⟩, hd⟩
    | t9 b' =>
      -- thread 0 leaves phase 1 of `A` by its true test: nothing carried
      obtain ⟨rfl, rfl, hb, rfl⟩ := hw
      obtain ⟨rfl, -⟩ := tv_at_a hv
      obtain rfl : G = BarView.empty := by simpa [cout, gOut, protoA] using hG
      rw [BarView.union_empty]
      exact ⟨⟨hb, rfl⟩, hd⟩
    | s1 b' =>
      -- a sibling leaves phase 0 of `B`: its observer right carried to it, of another barrier
      -- than `B` (`hC`), so `B` is not `a₀`
      obtain ⟨rfl, rfl, hx, rfl⟩ := hw
      obtain ⟨rfl, e⟩ := sv_at_b_off hv; cases e
      obtain rfl : G = ob sl := by
        rcases hx with rfl | rfl <;> simpa [cout, gOut, protoB] using hG
      have hb : a₀ ≠ b := fun e => by
        have := hC.1 (sl + 2); rw [← e] at this; simp [ob] at this
      rw [sv_union hb]
      exact ⟨⟨hx, hb, rfl⟩, hd⟩
    | s3 b' =>
      -- a sibling leaves phase 1 of `B`: nothing carried to it
      obtain ⟨rfl, rfl, hx, hb, rfl⟩ := hw
      obtain ⟨rfl, e⟩ := sv_at_b hb hv; cases e
      obtain rfl : G = BarView.empty := by
        rcases hx with rfl | rfl <;> simpa [cout, gOut, protoB] using hG
      rw [BarView.union_empty]
      exact ⟨⟨hx, hb, rfl⟩, hd⟩
    | _ => exact hw.elim

/-! ## The launch's specification -/

/-- Thread `i`'s slot of the plan's barrier `k`: slot `i` of `B`. -/
def tslot (i k : Nat) : Option Nat := if k = 0 then some i else none

/-- **Thread `i`'s view at its start**: slot `i` of `B` alone, at phase 0. -/
theorem start_view (i : Nat) (b : Tid) :
    slotView (fun _ => protoB) (fun k s => tslot i k = some s) [b] = sv b i 0 false := by
  funext b' s
  by_cases h : b' = b
  · subst h
    have e := slotView_getElem (fun _ => protoB) (sel := fun k s => tslot i k = some s)
      (bars := [b']) (by simp) (k := 0) (by simp) s
    simp only [List.getElem_singleton] at e
    rw [e]
    by_cases hs : s = i
    · subst hs; simp [tslot, sv]
    · simp [tslot, sv, hs, Ne.symm hs]
  · rw [slotView_not_mem _ (by simpa using h)]
    simp [sv, h]

/-- **The launch's specification by the language**: thread `i` of index `i`, holding slot `i` of
`B`, no resource. -/
def tl : LaunchSpec toy Nat where
  ts := tspec
  y i := i
  proto _ := protoB
  slot := tslot
  pre _ := emp
  proto_ok k b hb := by
    match k with
    | 0 => simp [toy] at hb; subst hb; exact ⟨rfl, rfl, by decide⟩
    | k + 1 => simp [toy] at hb
  slot_lt i k s hi h := by
    unfold tslot at h
    split at h
    · rename_i hk; cases h; subst hk; exact ⟨by decide, hi⟩
    · cases h
  slot_inj i i' k s _ _ h h' := by
    unfold tslot at h h'
    split at h
    · cases h; simp_all
    · cases h
  slot_all k s hk hs := by
    change k < 1 at hk
    exact ⟨s, hs, by simp [tslot, show k = 0 by omega]⟩
  start i bars t o m a hi hlen hnd ha := by
    rcases bars with _ | ⟨b, _ | ⟨_, _⟩⟩
    · simp [toy] at hlen
    · change i < 3 at hi
      change IvR i (slotView (fun _ => protoB) (fun k s => tslot i k = some s) [b])
        (toy.init i [b]) a
      rw [start_view]
      simp only [toy, List.getD_cons_zero]
      by_cases h0 : i = 0
      · subst h0; exact ⟨rfl, ha⟩
      · rw [ite_eq_right h0]; exact ⟨⟨by omega, rfl⟩, ha⟩
    · simp [toy] at hlen
  S₀ _ s _ := tspec.S (L.get s) ∗ sepAll (List.range toy.threads) fun _ => emp
  QE₀ _ _ _ _ := False
  setup_ok := SyncLaunchSpec.tpure () fun _ _ _ _ h => h

/-- The host owns the threads' resources after the set-up: none. -/
theorem own_start : own (tspec.S mem₀ ∗ sepAll (List.range toy.threads) tl.pre) mem₀ := by
  change own (emp ∗ sepAll [0, 1, 2] fun _ => emp) mem₀
  simp only [sepAll, sep_emp]
  exact ⟨Res.emp, view mem₀, (Res.Join.emp_left_iff.2 rfl).comm, rfl⟩

/-- The host owns `S₀` at the start, whatever its oracle: the toy has no set-up. -/
theorem own_setup (o : Orc) : own (tl.S₀ o (L.set mem₀ mem₀) []) mem₀ := by
  change own (tspec.S (L.get (L.set mem₀ mem₀)) ∗ _) mem₀
  rw [L.get_set]
  exact own_start

/-! ## Every interleaving -/

/-- **No barrier fault, `stuck` included, under every interleaving of the launch**: in particular
none of the checks thread 0's arrivals at `A` ask (`txRange`, `untested`, `excess`) faults, each
discharged by the rule (`optA_asks`); the siblings' tests of `A` are made with the observer rights
`B` carried to them from thread 0. -/
theorem toy_no_bar_fault (po : POrc) {k k' : Cfg TM TM Nat (LaunchCtl TC) Nat}
    {l l' : List (Ev Nat Unit)} {i b : Tid} {why : BarFail}
    (hr : Reach (launchProg toy) po (Cfg.init mem₀ mem₀ .setup) l k)
    (he : MoveFault (launchProg toy) po k i l' (.bar b why) k') : False :=
  launch_no_bar_fault tl po mem₀ mem₀_wf (own_setup _) hr he

/-- **No join fault under every interleaving of the launch.** -/
theorem toy_no_join_fault (po : POrc) {k k' : Cfg TM TM Nat (LaunchCtl TC) Nat}
    {l l' : List (Ev Nat Unit)} {i t : Tid}
    (hr : Reach (launchProg toy) po (Cfg.init mem₀ mem₀ .setup) l k)
    {why : JoinFail} (he : MoveFault (launchProg toy) po k i l' (.join t why) k') : False :=
  launch_no_join_fault tl po mem₀ mem₀_wf (own_setup _) hr he

/-- **The host's end**: once the host has finished, under every interleaving, its status is `0`
and the shared resource is back beside nothing per thread. -/
theorem toy_done_of (po : POrc) {k : Cfg TM TM Nat (LaunchCtl TC) Nat} {l : List (Ev Nat Unit)}
    (hr : Reach (launchProg toy) po (Cfg.init mem₀ mem₀ .setup) l k)
    {th : Thr TM TM Nat (LaunchCtl TC) Nat} {r : Nat} (hth : k.get Tid.root = some th)
    (hd : th.status = .done r) :
    r = 0 ∧ own (tspec.S k.mem ∗ sepAll (List.range 3) fun _ => emp) k.mem :=
  launch_done_of tl (fun _ _ _ _ _ _ _ _ ha => ha) po rfl mem₀ mem₀_wf (own_setup _) hr hth hd

/-! ## Runs of the launch -/

/-- **The results of the threads `ts`** when the scheduler-driven run of the launch from the
host's first configuration, under schedule `sch`, stops: `some r` for a thread finished with `r`,
`none` for one not finished; `[]` if the run stops in a fault. -/
def outs (ts : List Tid) (sch : List Nat) : List (Option Nat) :=
  match run (launchProg toy) ⟨fun _ => Orc.zero, fun n => sch.getD n 0⟩
      (Cfg.init mem₀ mem₀ .setup) with
  | .ret _ (.ok (), k) => ts.map fun t => (k.get t).bind fun th => match th.status with
    | .done r => some r
    | _ => none
  | _ => []

/-- The host, the three threads and thread 0's two children. -/
def everyone : List Tid :=
  [.root, toy.tid 0, toy.tid 1, toy.tid 2, (toy.tid 0).child 1, (toy.tid 0).child 2]

-- the host, the three threads and both children finish with `0` under three fair schedules, the
-- ready threads taken in turn by the step's number, by seven times it, and by thirteen times it
-- plus one (no more than six threads are ever ready, so each schedule reaches every ready thread
-- while the others poll)
#guard outs everyone (List.range 1000) == [some 0, some 0, some 0, some 0, some 0, some 0]
#guard outs everyone ((List.range 1000).map (· * 7)) ==
  [some 0, some 0, some 0, some 0, some 0, some 0]
#guard outs everyone ((List.range 1000).map (· * 13 + 1)) ==
  [some 0, some 0, some 0, some 0, some 0, some 0]

/-! ## Axioms -/

-- No axiom beyond the standard ones.

/--
info: 'FVM.Tests.GpuKit.LogicChecks.toy_no_bar_fault' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_no_bar_fault

/--
info: 'FVM.Tests.GpuKit.LogicChecks.toy_no_join_fault' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_no_join_fault

/--
info: 'FVM.Tests.GpuKit.LogicChecks.toy_done_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_done_of

/--
info: 'FVM.Tests.GpuKit.LogicChecks.optA_asks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms optA_asks

/--
info: 'FVM.Tests.GpuKit.LogicChecks.optK_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms optK_bound

end FVM.Tests.GpuKit.LogicChecks
