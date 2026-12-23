import FVM.Tests.Concurrency.PoolLogic.Logic
import FVM.Libraries.Concurrency.PoolLogic.PhaseRule

/-!
# Tests of `FVM.Libraries.Concurrency.PoolLogic.PhaseRule`: observers, one producer and two pollers

The program, over the memory layer's toy (block 0 of four cells):

* **main** creates barrier `A` (one member, one completion right, two observer rights, `protoA`)
  and barrier `B` (three members, `protoB`); it spawns two pollers with spawns that order (`sync`),
  passing poller `s` (`s = 1, 2`) observer right `s - 1` of `A` and slot `s` of `B`, then the agent,
  passing it the right of `A` and cell `(0,0)`; it arrives at `A` raising its pending count by 1
  **without waiting**, tests the phase of `A` until the answer is true, takes the cell out, arrives
  at `B` handing it in and waits; then it joins poller 1 and finishes with what it read;
* **the agent** writes 1 into cell `(0,0)`, then spends the right: a completion that lowers the
  pending count of `A` by 1 and hands the cell to `A`; then it finishes;
* **poller `s`** tests the last completed phase of `A` by parity until the answer is true, without
  ever arriving at `A`: it holds an observer right, not a slot (`BarProtocol.oIdx`), and takes
  nothing out; then it arrives at `B` and waits; poller 1 takes the cell out of `B`, reads it and
  finishes with what it read, poller 2 finishes with nothing.

`A` has one arriver (main), an agent's completion and two pollers that do not arrive; `B`
redistributes: main hands the cell in, poller 1 takes it out. What poller 1 reads reaches it through
`B`, not through its test of `A`.

Proved with the barrier logic (`BarPSpec`), under every schedule: main finishes with 1, the value
the agent wrote and poller 1 read, and cell `(0,0)` holds it (`main_result`); no barrier fault,
`stuck` included (`no_bar_fault`); no join fault (`no_join_fault`, `run_ok`).
-/

namespace FVM.Tests.Concurrency.PoolLogic.TxObservers

open Lean.Order Std.WP
open FVM FVM.SemM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy
  FVM.Tests.Core.Memory.Bridge MemModel MProp
open FVM.Tests.Concurrency.Pool.Toy (mem₀ acc)
open FVM.Tests.Concurrency.PoolLogic.Logic (L MP SA QEk store_fr load_fr triple_of_false own_ownPt
  mem₀_wf)

/-! ## The program -/

/-- The controls. Main creates `A` (`m0`) and `B` (`m1 a`), spawns poller 1 (`m2 a b`), poller 2
(`m3 a b d`, `d` poller 1) and the agent (`m4 a b d`), arrives at `A` without waiting
(`m5 a b d`), tests `A` until it is through (`m6 a b d`), arrives at `B` (`m7 a b d`), joins poller
1 (`m8 a b d`) and finishes (`m9 x`); poller `s` tests `A` (`p0 a b s`), arrives at `B`
(`p1 a b s`) and reads the cell or finishes (`p2 a b s`); the agent writes the cell and makes the
completion (`g0 a`), then finishes (`g1`). -/
inductive K where
  /-- main creates barrier `A` -/
  | m0
  /-- main creates barrier `B` -/
  | m1 (a : Tid)
  /-- main spawns poller 1 -/
  | m2 (a b : Tid)
  /-- main spawns poller 2, poller 1 being `d` -/
  | m3 (a b d : Tid)
  /-- main spawns the agent -/
  | m4 (a b d : Tid)
  /-- main arrives at `A` without waiting -/
  | m5 (a b d : Tid)
  /-- main tests the phase of `A` -/
  | m6 (a b d : Tid)
  /-- main arrives at `B`, handing the cell in -/
  | m7 (a b d : Tid)
  /-- main joins poller 1 -/
  | m8 (a b d : Tid)
  /-- main finishes with `x` -/
  | m9 (x : Nat)
  /-- poller `s` tests the last completed phase of `A` -/
  | p0 (a b : Tid) (s : Nat)
  /-- poller `s` arrives at `B` -/
  | p1 (a b : Tid) (s : Nat)
  /-- poller `s` reads the cell (poller 1) or finishes (poller 2) -/
  | p2 (a b : Tid) (s : Nat)
  /-- the agent writes the cell and makes the completion at `A` -/
  | g0 (a : Tid)
  /-- the agent finishes -/
  | g1

/-- One step of a thread. Main's arrival at `A` raises the pending count by 1 and does not wait;
its test of phase 0 of `A` resumes at `m7` on a true answer and at `m6` again on a false one. A
poller's test of `A` by parity resumes at `p1` on a true answer and at `p0` again on a false
one. -/
def step : Tid → K → SemM TErr TM Nat (Next TM TM K Nat)
  | _, .m0 => pure (.block (.bar (.new 1 false (fun a => .m1 a) false)))
  | _, .m1 a => pure (.block (.bar (.new 3 false (fun b => .m2 a b) false)))
  | _, .m2 a b => pure (.spawn (.p0 a b 1) mem₀ (fun d => .m3 a b d) .sync)
  | _, .m3 a b d => pure (.spawn (.p0 a b 2) mem₀ (fun _ => .m4 a b d) .sync)
  | _, .m4 a b d => pure (.spawn (.g0 a) mem₀ (fun _ => .m5 a b d) .sync)
  | _, .m5 a b d => pure (.block (.bar (.arrive a [] (.m6 a b d)
      { kd := .sync, tx := 1, wait := false })))
  | _, .m6 a b d => pure (.block (.bar (.test a (.phase 0)
      (fun t => if t then .m7 a b d else .m6 a b d))))
  | _, .m7 a b d => pure (.block (.bar (.arrive b [] (.m8 a b d))))
  | _, .m8 _ _ d => pure (.block (.join d .m9))
  | _, .m9 x => pure (.done x)
  | _, .p0 a b s => pure (.block (.bar (.test a (.parity false false)
      (fun t => if t then .p1 a b s else .p0 a b s))))
  | _, .p1 a b s => pure (.block (.bar (.arrive b [] (.p2 a b s))))
  | _, .p2 _ _ s => if s = 1 then acc (.load (0, 0)) >>= fun x => pure (.done x)
      else pure (.done 0)
  | _, .g0 a => acc (.store (0, 0) 1) >>= fun _ =>
      pure (.block (.bar (.arrive a [] .g1
        { kd := .sync, tx := -1, wait := false, arrives := false })))
  | _, .g1 => pure (.done 0)

/-- The program. -/
def prog : Prog TM TM TErr Nat K Nat Unit := { L := L, step, kind := TErr.kind }

/-! ## The protocols -/

/-- Cell `(0,0)` holding `x`, in full. -/
abbrev cl (x : Nat) : MP := cellPt (0, 0) Perm.full x

/-- Cell `(0,0)` at any value, in full. -/
def anyc : MP := fun r => ∃ x, cl x r

/-- **Barrier `A`**: one slot, one phase, not strict, one completion right and two observer
rights. The member hands in nothing with its arrival and raises the pending count by 1; the right
lowers it by 1 and hands in cell `(0,0)` holding 1, which the member takes out. The observer rights
(entries 3 and 4, `BarProtocol.oIdx`) take nothing out. -/
def protoA : BarProtocol Nat (Nat × Nat) Nat Nat where
  slots := 1
  phases := 1
  level _ := 0
  strict := false
  key _ := []
  pre _ _ := cl 1
  post _ _ := cl 1
  phase_rule _ _ _ h := h
  hand _ _ := emp
  up _ _ := 1
  rights := 1
  down _ _ := 1
  give _ _ := cl 1
  down_pos _ _ _ := Nat.one_pos
  rights_strict _ := rfl
  owner_lt _ _ := Nat.one_pos
  rights_phases _ := Nat.one_pos
  rights_level _ _ h := absurd h (by omega)
  balanced _ := rfl
  tx_rule _ _ r hr := by
    have e1 : List.range 1 = [0] := rfl
    rw [e1] at hr ⊢
    simpa only [sepAll, emp_sep, sep_emp] using hr
  observers := 2

/-- **Barrier `B`**: three slots, one phase, not strict. Slot `0` (main) hands in cell `(0,0)`
holding 1, slot `1` (poller 1) takes it out; slot `2` (poller 2) hands in and takes out nothing. -/
def protoB : BarProtocol Nat (Nat × Nat) Nat Nat where
  slots := 3
  phases := 1
  level _ := 0
  strict := false
  key _ := []
  pre _ s := if s = 0 then cl 1 else emp
  post _ s := if s = 1 then cl 1 else emp
  phase_rule _ _ r h := by
    have e1 : List.range 3 = [0, 1, 2] := rfl
    rw [e1] at h ⊢
    simp only [sepAll, sep_emp, ite_true, show (1 : Nat) ≠ 0 from by decide,
      show (2 : Nat) ≠ 0 from by decide, show (0 : Nat) ≠ 1 from by decide,
      show (2 : Nat) ≠ 1 from by decide, ite_false, emp_sep] at h ⊢
    exact h

/-! ## The specification -/

/-- The threads' roles. -/
inductive Role where
  /-- the main thread -/
  | main
  /-- poller `s`, which holds observer right `s - 1` of `A` and slot `s` of `B` -/
  | poller (s : Nat)
  /-- the agent, which holds the completion right of `A` -/
  | agent

/-- A view of the barriers. -/
abbrev BV := BarView Nat (Nat × Nat) Nat Nat

/-- A view with no slot. -/
def NoSlot (V : BV) : Prop := ∀ b s, V b s = none

/-- Main's view after creating `A`: its slot and its right (entries 0 and 1) at phase 0, and the
two observer rights (entries 3 and 4) past the phase. -/
def vA (a : Tid) : BV := fun b' s =>
  if b' = a then
    (if s < 2 then some (protoA, 0) else if s = 3 ∨ s = 4 then some (protoA, 2) else none)
  else none

/-- **Main's view** once both barriers exist, after `k` of its three spawns: slot `0` of `A` at
entry `ea`, the right of `A` (entry 1) until the agent's spawn, observer right `s - 1` of `A`
(entry `s + 2`) and slot `s` of `B` until poller `s`'s spawn; slot `0` of `B` at entry `eb`. -/
def mv (a b : Tid) (ea k eb : Nat) : BV := fun b' s =>
  if b' = a then
    (if s = 0 then some (protoA, ea)
      else if s = 1 ∧ k < 3 then some (protoA, 0)
      else if s = 3 ∧ k < 1 then some (protoA, 2)
      else if s = 4 ∧ k < 2 then some (protoA, 2)
      else none)
  else if b' = b then
    (if s = 0 then some (protoB, eb)
      else if s = 1 ∧ k < 1 then some (protoB, 0)
      else if s = 2 ∧ k < 2 then some (protoB, 0)
      else none)
  else none

/-- Poller `s`'s view: observer right `s - 1` of `A` (entry `s + 2`, past the phase) and slot `s`
of `B` at entry `e`. -/
def vP (a b : Tid) (s e : Nat) : BV := fun b' s' =>
  if b' = a ∧ s' = s + 2 then some (protoA, 2)
  else if b' = b ∧ s' = s then some (protoB, e) else none

/-- The agent's view: the right of `A` (entry `1`), at phase 0. -/
def vG (a : Tid) : BV := BarView.empty.set a 1 (some (protoA, 0))

/-- What a thread owns and knows at a control. Main: the cell until it passes it to the agent;
nothing while it arrives at `A` and polls; the cell holding 1 after the true answer; nothing after
its arrival at `B`; the cell holding 1 again after the join, with poller 1's result 1. Poller `s`:
nothing, then what `B` gives slot `s` (the cell holding 1 for poller 1). The agent: the right and
the cell, then nothing. -/
def IvR : Role → Perms Role → BV → K → MP
  | .main, _, V, .m0 => fun r => NoSlot V ∧ anyc r
  | .main, _, V, .m1 a => fun r => V = vA a ∧ anyc r
  | .main, _, V, .m2 a b => fun r => (a ≠ b ∧ V = mv a b 0 0 0) ∧ anyc r
  | .main, P, V, .m3 a b d => fun r =>
      (a ≠ b ∧ V = mv a b 0 1 0 ∧ P d = some (.poller 1)) ∧ anyc r
  | .main, P, V, .m4 a b d => fun r =>
      (a ≠ b ∧ V = mv a b 0 2 0 ∧ P d = some (.poller 1)) ∧ anyc r
  | .main, P, V, .m5 a b d => fun r =>
      (a ≠ b ∧ V = mv a b 0 3 0 ∧ P d = some (.poller 1)) ∧ emp r
  | .main, P, V, .m6 a b d => fun r =>
      (a ≠ b ∧ V = mv a b 3 3 0 ∧ P d = some (.poller 1)) ∧ emp r
  | .main, P, V, .m7 a b d => fun r =>
      (a ≠ b ∧ V = mv a b 1 3 0 ∧ P d = some (.poller 1)) ∧ cl 1 r
  | .main, P, V, .m8 a b d => fun r =>
      (a ≠ b ∧ V = mv a b 1 3 1 ∧ P d = some (.poller 1)) ∧ emp r
  | .main, _, V, .m9 x => fun r => (V.Idle ∧ x = 1) ∧ cl 1 r
  | .poller s, _, V, .p0 a b s' => fun r => (s' = s ∧ a ≠ b ∧ (s = 1 ∨ s = 2) ∧ V = vP a b s 0) ∧
      emp r
  | .poller s, _, V, .p1 a b s' => fun r => (s' = s ∧ a ≠ b ∧ (s = 1 ∨ s = 2) ∧ V = vP a b s 0) ∧
      emp r
  | .poller s, _, V, .p2 a b s' => fun r => (s' = s ∧ a ≠ b ∧ (s = 1 ∨ s = 2) ∧ V = vP a b s 1) ∧
      protoB.post 0 s r
  | .agent, _, V, .g0 a => fun r => V = vG a ∧ anyc r
  | .agent, _, V, .g1 => fun r => NoSlot V ∧ emp r
  | _, _, _, _ => fun _ => False

/-- The threads' assertions: `IvR`, reading no memory. -/
def Iv (_ : Tid) (x : Role) (P : Perms Role) (V : BV) (c : K) : SA := fun _ _ _ => IvR x P V c

/-- Main and poller 1 finish with 1 and the cell holding it; poller 2 and the agent with
nothing. -/
def PoR : Role → Nat → MP
  | .main, x => fun r => x = 1 ∧ cl 1 r
  | .poller s, x => fun r => if s = 1 then x = 1 ∧ cl 1 r else emp r
  | .agent, _ => emp

/-- The threads' postconditions: `PoR`, reading no memory. -/
def Po (_ : Tid) (x : Role) (r : Nat) : SA := fun _ _ _ => PoR x r

/-- The waits, owning nothing: main for phase 0 of `A` (the true answer of its test, with its slot
moved on) and of `B`, and for poller 1's end; poller `s` for phase 0 of `B`. -/
def WtP : Role → Perms Role → BV → Wait TM K Nat → Prop
  | .main, P, V, .bar (.phase a' n (.m7 a b d)) =>
      n = 0 ∧ a' = a ∧ a ≠ b ∧ V = mv a b 1 3 0 ∧ P d = some (.poller 1)
  | .main, P, V, .bar (.phase b' n (.m8 a b d)) =>
      n = 0 ∧ b' = b ∧ a ≠ b ∧ V = mv a b 1 3 1 ∧ P d = some (.poller 1)
  | .main, P, V, .join d f => f = .m9 ∧ V.Idle ∧ P d = some (.poller 1)
  | .poller s, _, V, .bar (.phase b' n (.p2 a b s')) =>
      n = 0 ∧ b' = b ∧ s' = s ∧ a ≠ b ∧ (s = 1 ∨ s = 2) ∧ V = vP a b s 1
  | _, _, _, _ => False

/-- The threads' assertions when blocked, owning nothing. -/
def Wt' (_ : Tid) (x : Role) (P : Perms Role) (V : BV) (w : Wait TM K Nat) : SA :=
  fun _ _ _ r => WtP x P V w ∧ emp r

/-- No shared resource. -/
def S0 : TM → MP := fun _ => emp

/-- With no shared resource, an assertion is unchanged. -/
theorem withS_S0 (L' : Lens TM TM) (P : SA) : withS L' S0 P = P := by
  funext o s h; simp only [withS, S0, emp_sep]

/-! ## The views -/

/-- An entry index is one of the five a view here uses, or past them. -/
theorem five (s : Nat) : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ 5 ≤ s := by omega

/-- Main's views have no entry past the fifth. -/
theorem mv_big {a b b' : Tid} {ea k eb s : Nat} (h : 5 ≤ s) : mv a b ea k eb b' s = none := by
  have h0 : s ≠ 0 := by omega
  have h1 : ¬ (s = 1 ∧ k < 3) := by omega
  have h3 : ¬ (s = 3 ∧ k < 1) := by omega
  have h4 : ¬ (s = 4 ∧ k < 2) := by omega
  have h1' : ¬ (s = 1 ∧ k < 1) := by omega
  have h2 : ¬ (s = 2 ∧ k < 2) := by omega
  simp only [mv, h0, h1, h3, h4, h1', h2, ite_false, ite_self]

/-- A poller's view has no entry past the fifth. -/
theorem vP_big {a b b' : Tid} {s e s' : Nat} (h : 5 ≤ s') (hs : s = 1 ∨ s = 2) :
    vP a b s e b' s' = none := by
  unfold vP
  rw [ite_eq_right (fun h' => by have := h'.2; omega),
    ite_eq_right (fun h' => by have := h'.2; omega)]

/-- A view with no slot has every slot's phases over. -/
theorem idle_of {V : BV} (h : NoSlot V) : V.Idle := fun _ _ _ _ h' => by rw [h] at h'; cases h'

/-- Main's entries of `A` once the agent is spawned: its slot, alone. -/
theorem mv_a {a b : Tid} {ea eb sl : Nat} {y : BarProtocol Nat (Nat × Nat) Nat Nat × Nat}
    (h : mv a b ea 3 eb a sl = some y) : sl = 0 ∧ y = (protoA, ea) := by
  simp only [mv, ite_true] at h
  split at h
  · rename_i h0; cases h; exact ⟨h0, rfl⟩
  · split at h
    · rename_i h1; exact absurd h1.2 (by decide)
    · split at h
      · rename_i h1; exact absurd h1.2 (by decide)
      · split at h
        · rename_i h1; exact absurd h1.2 (by decide)
        · cases h

/-- Main's entries of `B` once the pollers are spawned: its slot, alone. -/
theorem mv_b {a b : Tid} (hab : a ≠ b) {ea eb sl : Nat}
    {y : BarProtocol Nat (Nat × Nat) Nat Nat × Nat}
    (h : mv a b ea 3 eb b sl = some y) : sl = 0 ∧ y = (protoB, eb) := by
  simp only [mv, Ne.symm hab, ite_true, ite_false] at h
  split at h
  · rename_i h0; cases h; exact ⟨h0, rfl⟩
  · split at h
    · rename_i h1; exact absurd h1.2 (by decide)
    · split at h
      · rename_i h1; exact absurd h1.2 (by decide)
      · cases h

/-- Main's view has no entry of another barrier. -/
theorem mv_other {a b b' : Tid} {ea k eb s : Nat} (h1 : b' ≠ a) (h2 : b' ≠ b) :
    mv a b ea k eb b' s = none := by
  simp [mv, h1, h2]

/-- Main's view after both phases has every slot's phases over. -/
theorem mv_idle {a b : Tid} (hab : a ≠ b) : (mv a b 1 3 1).Idle := by
  intro b' s π n h
  by_cases h1 : b' = a
  · subst h1; obtain ⟨-, e⟩ := mv_a h; cases e; decide
  · by_cases h2 : b' = b
    · subst h2; obtain ⟨-, e⟩ := mv_b hab h; cases e; decide
    · rw [mv_other h1 h2] at h; cases h

/-- Setting slot `0` of `A` in main's view. -/
theorem mv_set_a (a b : Tid) (ea ea' eb : Nat) :
    (mv a b ea 3 eb).set a 0 (some (protoA, ea')) = mv a b ea' 3 eb := by
  funext b' s
  by_cases h1 : b' = a
  · subst h1; by_cases h2 : s = 0 <;> simp [BarView.set, mv, h2]
  · simp [BarView.set, mv, h1]

/-- Setting slot `0` of `B` in main's view. -/
theorem mv_set_b {a b : Tid} (hab : a ≠ b) (ea eb eb' : Nat) :
    (mv a b ea 3 eb).set b 0 (some (protoB, eb')) = mv a b ea 3 eb' := by
  funext b' s
  by_cases h1 : b' = b
  · subst h1; by_cases h2 : s = 0 <;> simp [BarView.set, mv, h2, Ne.symm hab]
  · simp [BarView.set, mv, h1]

/-- **Main's view after the creation of `A`**: its slot, its right of phase 0 and both observer
rights (`BarView.add`). -/
theorem add_A {V : BV} (hV : NoSlot V) (a : Tid) : V.add a protoA = vA a := by
  funext b' s
  by_cases hb : b' = a
  · subst hb
    have h1 : protoA.slots + protoA.rights = 2 := rfl
    have h2 : protoA.slots + 2 * protoA.rights = 3 := rfl
    have h3 : protoA.observers = 2 := rfl
    have h4 : protoA.obsAt 0 = 2 := rfl
    simp only [BarView.add, vA, ite_true, h1, h2, h3, h4]
    rcases five s with rfl | rfl | rfl | rfl | rfl | h
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
  · simp [BarView.add, vA, hb, hV b' s]

/-- **Main's view after the creation of `B`**: its slots of `B` beside its entries of `A`. -/
theorem vA_add {a b : Tid} (hb : ∀ s, vA a b s = none) :
    a ≠ b ∧ (vA a).add b protoB = mv a b 0 0 0 := by
  have hab : a ≠ b := by
    rintro rfl; have := hb 0; simp [vA] at this
  refine ⟨hab, ?_⟩
  funext b' s
  by_cases h1 : b' = b
  · subst h1
    have h2 : protoB.slots + protoB.rights = 3 := rfl
    have h3 : protoB.observers = 0 := rfl
    simp only [BarView.add, ite_true, mv, Ne.symm hab, ite_false, h2, h3, Nat.not_lt_zero,
      false_and]
    rcases five s with rfl | rfl | rfl | rfl | rfl | h
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
  · simp only [BarView.add, h1, ite_false, vA, mv]
    by_cases h3 : b' = a
    · subst h3
      simp only [ite_true]
      rcases five s with rfl | rfl | rfl | rfl | rfl | h
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · simp [h3]

/-- **Poller `s`'s entries, passed at its spawn**: part of main's view, which keeps the rest. -/
theorem pass_p {a b : Tid} (hab : a ≠ b) {s : Nat} (hs : s = 1 ∨ s = 2) :
    (vP a b s 0).Sub (mv a b 0 (s - 1) 0) ∧
      (mv a b 0 (s - 1) 0).without (vP a b s 0) = mv a b 0 s 0 := by
  refine ⟨fun b' s' y hy => ?_, ?_⟩
  · simp only [vP] at hy
    split at hy
    · rename_i he; obtain ⟨rfl, rfl⟩ := he; cases hy
      rcases hs with rfl | rfl <;> simp [mv]
    · split at hy
      · rename_i he; obtain ⟨rfl, rfl⟩ := he; cases hy
        rcases hs with rfl | rfl <;> simp [mv, Ne.symm hab]
      · cases hy
  · funext b' s'
    rcases five s' with h | h | h | h | h | h
    rotate_right
    · simp [BarView.without, vP_big h hs, mv_big h]
    all_goals subst h
    all_goals
      by_cases h1 : b' = a
      · subst h1; rcases hs with rfl | rfl <;> simp [BarView.without, vP, mv, hab]
      · by_cases h2 : b' = b
        · subst h2; rcases hs with rfl | rfl <;> simp [BarView.without, vP, mv, h1]
        · simp [BarView.without, vP, mv, h1, h2]

/-- The agent's right, passed at its spawn: part of main's view, which keeps the rest. -/
theorem pass_agent {a b : Tid} (hab : a ≠ b) :
    (vG a).Sub (mv a b 0 2 0) ∧ (mv a b 0 2 0).without (vG a) = mv a b 0 3 0 := by
  refine ⟨fun b' s y hy => ?_, ?_⟩
  · simp only [vG, BarView.set, BarView.empty] at hy
    split at hy
    · rename_i he; obtain ⟨rfl, rfl⟩ := he; cases hy; simp [mv]
    · cases hy
  · funext b' s
    by_cases h : b' = a ∧ s = 1
    · obtain ⟨rfl, rfl⟩ := h; simp [BarView.without, vG, BarView.set, mv]
    · simp only [BarView.without, vG, BarView.set, BarView.empty, h, ite_false, Option.isSome_none,
        Bool.false_eq_true]
      simp only [mv]
      by_cases h1 : b' = a
      · subst h1; have : s ≠ 1 := fun e => h ⟨rfl, e⟩; simp [this]
      · simp [h1]

/-- The level rule at `B`, for main: its slot of `A` is past its phase. -/
theorem mv_level {a b : Tid} (hab : a ≠ b) :
    (mv a b 1 3 0).LevelOk b 0 (protoB.level 0) := by
  intro b' s' π' n' hne h hn
  by_cases h1 : b' = a
  · subst h1; obtain ⟨-, e⟩ := mv_a h; cases e; exact absurd hn (by decide)
  · by_cases h2 : b' = b
    · subst h2; obtain ⟨rfl, -⟩ := mv_b hab h; exact absurd ⟨rfl, rfl⟩ hne
    · rw [mv_other h1 h2] at h; cases h

/-- Poller `s` holds slot `s` of `B`. -/
theorem vP_b {a b : Tid} (hab : a ≠ b) (s e : Nat) : vP a b s e b s = some (protoB, e) := by
  simp [vP, Ne.symm hab]

/-- Poller `s`'s entries of `B`: its slot, alone. -/
theorem vP_at_b {a b : Tid} (hab : a ≠ b) {s e sl : Nat}
    {y : BarProtocol Nat (Nat × Nat) Nat Nat × Nat} (h : vP a b s e b sl = some y) :
    sl = s ∧ y = (protoB, e) := by
  simp only [vP, Ne.symm hab, false_and, ite_false, true_and] at h
  split at h
  · rename_i h0; cases h; exact ⟨h0, rfl⟩
  · cases h

/-- **Poller `s` holds observer right `s - 1` of `A`**, past every phase. -/
theorem vP_obs (a b : Tid) {s : Nat} (hs : s = 1 ∨ s = 2) (e : Nat) :
    vP a b s e a (protoA.oIdx (s - 1)) = some (protoA, protoA.phases + 1) := by
  have h : protoA.oIdx (s - 1) = s + 2 := by
    show 1 + 2 * 1 + (s - 1) = s + 2; omega
  rw [h]; unfold vP; rw [ite_eq_left ⟨rfl, rfl⟩]; rfl

/-- The level rule at `B`, for poller `s`: its observer right of `A` is past every phase. -/
theorem vP_level (a b : Tid) (s : Nat) :
    (vP a b s 0).LevelOk b s (protoB.level 0) := by
  intro b' s' π' n' hne h hn
  unfold vP at h
  by_cases h1 : b' = a ∧ s' = s + 2
  · rw [ite_eq_left h1] at h; cases h; exact absurd hn (by decide)
  · rw [ite_eq_right h1, ite_eq_right hne] at h; cases h

/-- Poller `s`'s arrival at `B` moves its slot on. -/
theorem vP_arrive (a b : Tid) (s : Nat) : (vP a b s 0).arriveSet protoB b s 0 = vP a b s 1 := by
  rw [BarView.arriveSet_eq_set rfl]
  funext b' s'
  by_cases h1 : b' = b ∧ s' = s
  · obtain ⟨rfl, rfl⟩ := h1
    simp [BarView.set, vP]
  · simp only [BarView.set, h1, ite_false]
    unfold vP
    rw [ite_eq_right h1, ite_eq_right h1]

/-- Poller `s`'s view after `B` has every slot's phases over: its observer right is past every
phase. -/
theorem vP_idle (a b : Tid) (s : Nat) : (vP a b s 1).Idle := by
  intro b' s' π n h
  unfold vP at h
  split at h
  · cases h; decide
  · split at h
    · cases h; decide
    · cases h

/-- The agent's completion leaves it no slot. -/
theorem vG_spend (a : Tid) : NoSlot ((vG a).set a 1 none) := by
  intro b' s'
  by_cases he : b' = a ∧ s' = 1
  · simp [BarView.set, he]
  · simp [BarView.set, vG, BarView.empty, he]

/-- What main hands in with its arrival at `B`: the cell. -/
theorem hand0 {r : Res Nat (Nat × Nat) Nat Nat} (h : cl 1 r) : protoB.handIn .sync 0 0 r := h

/-- What a poller hands in with its arrival at `B`: nothing. -/
theorem hand_p {s : Nat} (hs : s = 1 ∨ s = 2) {r : Res Nat (Nat × Nat) Nat Nat} (h : emp r) :
    protoB.handIn .sync 0 s r := by
  show (if s = 0 then cl 1 else emp) r
  rw [ite_eq_right (by omega)]; exact h

/-! ## The steps -/

/-- A step that is a `pure` value. -/
theorem tpure {α : Type} (a : α) {P : SA} {Q : α → SA}
    {QE : SEAssn Nat (Nat × Nat) Nat Nat TErr TM Nat}
    {D : DivPost Nat} (h : ∀ o s hi r, P o s hi r → Q a o s hi r) :
    LTriple L (pure a : SemM TErr TM Nat α) P Q QE D :=
  (LTriple.pure (Q := Q) a).conseq h (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)

/-- A resource joined with the empty one. -/
theorem join_emp (r : Res Nat (Nat × Nat) Nat Nat) : Res.Join r Res.emp r :=
  (Res.Join.emp_left_iff.2 rfl).comm

/-- A step that is a `pure`, from what its precondition gives. -/
theorem triple_pure (i : Tid) (x : Role) (P : Perms Role) (V : BV) (c : K)
    (nx : Next TM TM K Nat) (hs : prog.step i c = pure nx)
    (h : ∀ o s hi r, Iv i x P V c o s hi r →
      barNextAssn Iv Po Wt' (fun _ _ _ W => W = BarView.empty) L i x P V nx o s hi r) :
    LTriple L (prog.step i c) (Iv i x P V c)
      (barNextAssn Iv Po Wt' (fun _ _ _ W => W = BarView.empty) L i x P V) (QEk i)
      (fun _ => True) := by
  rw [hs]; exact tpure nx h

/-- **Poller `s`'s end**: poller 1 loads 1 from the cell it took out of `B` and finishes with it;
poller 2 finishes with nothing. -/
theorem triple_p2 (i : Tid) (s : Nat) (P : Perms Role) (V : BV) (a b : Tid) (s' : Nat) :
    LTriple L (prog.step i (.p2 a b s')) (Iv i (.poller s) P V (.p2 a b s'))
      (barNextAssn Iv Po Wt' (fun _ _ _ W => W = BarView.empty) L i (.poller s) P V) (QEk i)
      (fun _ => True) := by
  by_cases hf : s' = s ∧ a ≠ b ∧ (s = 1 ∨ s = 2) ∧ V = vP a b s 1
  · obtain ⟨rfl, hab, hs, rfl⟩ := hf
    rcases hs with rfl | rfl
    · show LTriple L (_ >>= _) _ _ _ _
      refine LTriple.bind (Q := fun x _ _ _ r => x = 1 ∧ (cl 1 ∗ emp) r)
        ((load_fr (0, 0) 1 emp _ _).conseq (fun _ _ _ r h => by rw [sep_emp]; exact h.2)
          (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)) fun x => ?_
      refine tpure _ fun _ _ _ r ⟨hx, hr⟩ => ⟨vP_idle a b 1, ?_⟩
      rw [sep_emp] at hr
      show if 1 = 1 then x = 1 ∧ cl 1 r else emp r
      rw [ite_eq_left rfl]; exact ⟨hx, hr⟩
    · exact triple_pure i _ P _ _ (.done 0) rfl fun _ _ _ r ⟨_, hr⟩ =>
        ⟨vP_idle a b 2, hr⟩
  · exact triple_of_false fun _ _ _ _ h => hf h.1

/-- **The agent's step**: it writes 1 into the cell and spends the right it holds, a completion
lowering the pending count of `A` by 1 and handing the cell in; it holds no slot after. -/
theorem triple_g0 (i : Tid) (P : Perms Role) (V : BV) (a : Tid) :
    LTriple L (prog.step i (.g0 a)) (Iv i .agent P V (.g0 a))
      (barNextAssn Iv Po Wt' (fun _ _ _ W => W = BarView.empty) L i .agent P V) (QEk i)
      (fun _ => True) := by
  by_cases hf : V = vG a
  · subst hf
    show LTriple L (_ >>= _) _ _ _ _
    refine LTriple.bind (Q := fun _ _ _ _ r => (cl 1 ∗ emp) r)
      ((store_fr (0, 0) 1 emp _ _).conseq (fun _ _ _ r h => ?_) (fun _ _ _ _ _ h => h)
        (fun _ _ _ _ h => h)) fun _ => ?_
    · obtain ⟨x, hx⟩ := h.2; exact ⟨x, by rw [sep_emp]; exact hx⟩
    · refine tpure _ fun _ _ _ r hr => ⟨trivial, rfl, 0, protoA, 0, by simp [vG, BarView.set,
        BarProtocol.rIdx, protoA], Nat.one_pos, rfl, (fun _ h => by cases h),
        r, Res.emp, join_emp r, ?_, vG_spend a, rfl⟩
      rw [sep_emp] at hr; exact hr
  · exact triple_of_false fun _ _ _ _ h => hf h.1

/-- **The specification** in the barrier logic, by its parts. -/
def specB : BarSpec prog Role where
  S := S0
  Inv := Iv
  Post := Po
  Wt := Wt'
  QE i _ _ _ _ := QEk i
  D _ _ := True
  G _ _ _ := True
  triple i x P V c := by
    simp only [withS_S0]
    cases x <;> cases c
    case main.m0 =>
      exact triple_pure i _ P V _ _ rfl fun _ _ _ _ ⟨hV, hr⟩ =>
        ⟨trivial, fun a _ => ⟨protoA, rfl, rfl, add_A hV a, hr⟩⟩
    case main.m1 a =>
      exact triple_pure i _ P V _ _ rfl fun _ _ _ _ ⟨hV, hr⟩ =>
        ⟨trivial, fun b hb => ⟨protoB, rfl, rfl,
          ⟨(vA_add (by rw [← hV]; exact hb)).1,
            by rw [hV]; exact (vA_add (by rw [← hV]; exact hb)).2⟩, hr⟩⟩
    case main.m2 a b =>
      -- poller 1 gets observer right 0 of `A` and slot 1 of `B`
      exact triple_pure i _ P V _ _ rfl fun _ _ _ r ⟨⟨hab, hV⟩, hr⟩ n _ _ _ =>
        ⟨.poller 1, Perms.empty, vP a b 1 0, Perms.empty_sub _,
          by rw [hV]; exact (pass_p hab (.inl rfl)).1, r, Res.emp, join_emp r,
          ⟨⟨hab, by rw [hV]; exact (pass_p hab (.inl rfl)).2, by simp⟩, hr⟩,
          ⟨⟨rfl, hab, .inl rfl, rfl⟩, rfl⟩⟩
    case main.m3 a b d =>
      -- poller 2 gets observer right 1 of `A` and slot 2 of `B`
      refine triple_pure i _ P V _ _ rfl fun _ _ _ r ⟨⟨hab, hV, hd⟩, hr⟩ n _ hn hPn =>
        ⟨.poller 2, Perms.empty, vP a b 2 0, Perms.empty_sub _,
          by rw [hV]; exact (pass_p hab (.inr rfl)).1, r, Res.emp, join_emp r,
          ⟨⟨hab, by rw [hV]; exact (pass_p hab (.inr rfl)).2, ?_⟩, hr⟩,
          ⟨⟨rfl, hab, .inr rfl, rfl⟩, rfl⟩⟩
      have hdn : d ≠ n := fun e => by rw [e, hPn] at hd; cases hd
      simp [Perms.add, Perms.without, Perms.empty, hdn, hd]
    case main.m4 a b d =>
      -- the agent gets the right of `A` and the cell
      refine triple_pure i _ P V _ _ rfl fun _ _ _ r ⟨⟨hab, hV, hd⟩, hr⟩ n _ hn hPn =>
        ⟨.agent, Perms.empty, vG a, Perms.empty_sub _, by rw [hV]; exact (pass_agent hab).1,
          Res.emp, r, (join_emp r).comm,
          ⟨⟨hab, by rw [hV, (pass_agent hab).2], ?_⟩, rfl⟩, ⟨rfl, hr⟩⟩
      have hdn : d ≠ n := fun e => by rw [e, hPn] at hd; cases hd
      simp [Perms.add, Perms.without, Perms.empty, hdn, hd]
    case main.m5 a b d =>
      -- the arrival at `A` that does not wait: the slot is pending at phase 0
      exact triple_pure i _ P V _ _ rfl fun _ _ _ r ⟨⟨hab, hV, hd⟩, hr⟩ =>
        ⟨trivial, rfl, 0, protoA, 0, by rw [hV]; simp [mv], Nat.one_pos, Nat.one_pos,
          fun h => absurd h (by decide), rfl,
          BarProtocol.arrAsks_of_plain _ _ _ _ _ rfl rfl rfl,
          BarView.empty, BarView.empty_sub _, BarView.empty_carried _, rfl,
          Res.emp, r, (join_emp r).comm, rfl,
          ⟨hab, by rw [hV]; exact mv_set_a a b 0 3 0, hd⟩, hr⟩
    case main.m6 a b d =>
      -- the member's test of phase 0 of `A`: false, it polls again; true, it leaves the phase
      exact triple_pure i _ P V _ _ rfl fun _ _ _ r ⟨⟨hab, hV, hd⟩, hr⟩ =>
        ⟨trivial, .inl ⟨0, protoA, 0, by rw [hV]; simp [mv, protoA], rfl, ⟨⟨hab, hV, hd⟩, hr⟩,
          ⟨rfl, rfl, hab,
            by
              rw [hV, BarView.arriveSet_last (π := protoA) (n := 0) (Nat.le_refl _)]
              exact mv_set_a a b 3 1 0, hd⟩, hr⟩⟩
    case main.m7 a b d =>
      -- the arrival at `B`, handing the cell in
      exact triple_pure i _ P V _ _ rfl fun _ _ _ r ⟨⟨hab, hV, hd⟩, hr⟩ =>
        ⟨trivial, rfl, 0, protoB, 0, by rw [hV]; simp [mv, Ne.symm hab], by decide, Nat.one_pos,
          fun h => absurd h (by decide), by rw [hV]; exact mv_level hab, rfl,
          rfl, BarProtocol.arrAsks_of_plain _ _ _ _ _ rfl rfl rfl,
          BarView.empty, BarView.empty_sub _, BarView.empty_carried _, rfl,
          r, Res.emp, join_emp r, hand0 hr,
          ⟨⟨rfl, rfl, hab, by rw [hV, BarView.arriveSet_eq_set rfl]; exact mv_set_b hab 1 0 1,
            hd⟩, rfl⟩⟩
    case main.m8 a b d =>
      -- the join of poller 1, every slot's phases over
      exact triple_pure i _ P V _ _ rfl fun _ _ _ r ⟨⟨hab, hV, hd⟩, hr⟩ =>
        ⟨by rw [hV]; exact mv_idle hab, ⟨_, hd⟩, ⟨rfl, by rw [hV]; exact mv_idle hab, hd⟩, hr⟩
    case main.m9 x =>
      exact triple_pure i _ P V _ _ rfl fun _ _ _ _ ⟨⟨hV, hx⟩, hr⟩ => ⟨hV, hx, hr⟩
    case poller.p0 s a b s' =>
      -- the observer's test of `A`: either answer, nothing taken out, the view unchanged
      exact triple_pure i _ P V _ _ rfl fun _ _ _ r ⟨⟨hs', hab, hs, hV⟩, hr⟩ =>
        ⟨trivial, .inr (.inl ⟨s - 1, protoA, by rw [hV]; exact vP_obs a b hs 0,
          show s - 1 < 2 by omega, ⟨⟨hs', hab, hs, hV⟩, hr⟩, ⟨⟨hs', hab, hs, hV⟩, hr⟩⟩)⟩
    case poller.p1 s a b s' =>
      -- the arrival at `B`, handing nothing in
      exact triple_pure i _ P V _ _ rfl fun _ _ _ r ⟨⟨hs', hab, hs, hV⟩, hr⟩ =>
        ⟨trivial, rfl, s, protoB, 0, by rw [hV]; exact vP_b hab s 0,
          show s < 3 by omega, Nat.one_pos, fun h => absurd h (by decide),
          by rw [hV]; exact vP_level a b s, rfl,
          rfl, BarProtocol.arrAsks_of_plain _ _ _ _ _ rfl rfl rfl,
          BarView.empty, BarView.empty_sub _, BarView.empty_carried _, rfl,
          Res.emp, r, (join_emp r).comm, hand_p hs rfl,
          ⟨⟨rfl, rfl, hs', hab, hs, by rw [hV]; exact vP_arrive a b s⟩, hr⟩⟩
    case poller.p2 s a b s' => exact triple_p2 i s P V a b s'
    case agent.g0 a => exact triple_g0 i P V a
    case agent.g1 =>
      exact triple_pure i _ P V _ _ rfl fun _ _ _ _ ⟨hV, hr⟩ => ⟨idle_of hV, hr⟩
    all_goals exact triple_of_false fun _ _ _ _ h => h
  guar _ _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  stableInv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  stablePost _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  stableWt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  join _ x P V t f xt v _ _ _ _ _ _ a hP ha := by
    cases x with
    | main =>
      obtain ⟨_, a₂, hj, ⟨⟨rfl, hI, hd⟩, rfl⟩, hp⟩ := ha
      rw [hd] at hP; cases hP
      rw [Res.Join.emp_left_iff.1 hj]
      have hp' : v = 1 ∧ cl 1 a₂ := hp
      exact ⟨⟨hI, hp'.1⟩, hp'.2⟩
    | _ => exact sep_elim_left ha fun _ h => False.elim h.1
  wake _ x _ _ _ _ _ _ _ _ _ h := by cases x <;> exact False.elim h.1
  leave _ x P V b n c sl π _ _ _ a hv _ G hG _ ha := by
    obtain rfl : G = BarView.empty := hG
    rw [BarView.union_empty]
    obtain ⟨_, d, hj, ⟨hw, rfl⟩, hd⟩ := ha
    rw [Res.Join.emp_left_iff.1 hj]
    cases x with
    | main =>
      cases c with
      | m7 a b' r =>
        obtain ⟨rfl, rfl, hab, rfl, hP⟩ := hw
        obtain ⟨rfl, e⟩ := mv_a hv; cases e
        exact ⟨⟨hab, rfl, hP⟩, hd⟩
      | m8 a b' r =>
        obtain ⟨rfl, rfl, hab, rfl, hP⟩ := hw
        obtain ⟨rfl, e⟩ := mv_b hab hv; cases e
        exact ⟨⟨hab, rfl, hP⟩, hd⟩
      | _ => exact hw.elim
    | poller s =>
      cases c with
      | p2 a b' s' =>
        obtain ⟨rfl, rfl, rfl, hab, hs, rfl⟩ := hw
        obtain ⟨rfl, e⟩ := vP_at_b hab hv; cases e
        exact ⟨⟨rfl, hab, hs, rfl⟩, hd⟩
      | _ => exact hw.elim
    | agent => exact hw.elim

/-- **The specification** in the barrier logic. -/
def spec : BarPSpec prog Role specB.carry := specB.toBarPSpec

/-! ## Every schedule: the value the agent wrote, read by poller 1, and no fault -/

/-- The start: main alone. -/
def k₀ : Cfg TM TM Nat K Nat := Cfg.init mem₀ mem₀ .m0

/-- Main owns cell `(0,0)` at the start. -/
theorem own_cell : own anyc mem₀ := by
  have ho := own_ownPt mem₀ (· = (0, 0)) (fun _ => 0) (by rintro l rfl; rfl)
  rw [← cellPt_eq_ownPt] at ho
  exact own_mono (fun r h => ⟨0, h⟩) ho

/-- **The invariant at the start**, main alone with the cell, no barrier yet. -/
theorem start_inv (po : POrc) :
    BarPInv spec po (Ghost.start fun _ => .main) BarGhost.empty k₀ := by
  refine BarPInv.init spec po .main mem₀_wf ?_
  show own (emp ∗ _) mem₀
  rw [emp_sep]
  exact own_mono (fun r h => ⟨fun _ _ => rfl, h⟩) own_cell

/-- **Main finishes with 1, the value the agent wrote and poller 1 read**, and cell `(0,0)` holds
it, in every interleaving: the agent's completion handed the cell to `A`, main's poll took it out
when its test found the phase completed, `B` passed it to poller 1, whose own polls of `A` as an
observer took nothing, and main's join took the cell with poller 1's result. -/
theorem main_result (po : POrc) {l : List (Ev Nat Unit)} {k : Cfg TM TM Nat K Nat}
    (hr : Reach prog po k₀ l k) {th : Thr TM TM Nat K Nat} {x : Nat}
    (hth : k.get .root = some th) (hd : th.status = .done x) (hj : th.joined = false) :
    x = 1 ∧ TM.cell k.mem (0, 0) = some 1 := by
  obtain ⟨y, hy, hown⟩ := spec.adequacy_done (start_inv po) hr hth hd hj
  obtain rfl : y = .main := hy (by decide)
  obtain ⟨b, c, hjn, hx, hb⟩ := hown
  exact ⟨hx, Res.cell_of_join hjn hb.1⟩

/-- **No barrier fault, `stuck` included**, in every interleaving: a poller's test of `A` names a
barrier that exists (its observer right shows it); main's slot of `A`, pending after its arrival,
has arrived, so nothing waits on it; `B`'s phase waits on main, which polls until the agent's
completion, and the pollers' observer rights bind them to no phase of `A`. -/
theorem no_bar_fault (po : POrc) {l l' : List (Ev Nat Unit)} {k k' : Cfg TM TM Nat K Nat}
    {i b : Tid} {why : BarFail} (hr : Reach prog po k₀ l k)
    (he : MoveFault prog po k i l' (.bar b why) k') : False :=
  spec.no_bar_fault (start_inv po) hr he

/-- **No join fault** in every interleaving. -/
theorem no_join_fault (po : POrc) {l l' : List (Ev Nat Unit)} {k k' : Cfg TM TM Nat K Nat}
    {i t : Tid} (hr : Reach prog po k₀ l k) {why : JoinFail}
    (he : MoveFault prog po k i l' (.join t why) k') :
    False :=
  spec.no_join_fault (start_inv po) hr he

/-- **The scheduler-driven run ends in no join fault, no barrier fault and no disallowed
error**, at every pool oracle. -/
theorem run_ok (po : POrc) {l : List (Ev Nat Unit)} {k' : Cfg TM TM Nat K Nat} {i : Tid}
    {f : Fault TErr} (h : run prog po k₀ = .ret l (.error (i, f), k')) :
    ∃ e, f = .err e ∧ (TErr.kind e).allowed = true :=
  spec.run_safe (fun _ _ _ _ => rfl) po (start_inv po) h

end FVM.Tests.Concurrency.PoolLogic.TxObservers
