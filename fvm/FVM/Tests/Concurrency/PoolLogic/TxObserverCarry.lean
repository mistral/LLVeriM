import FVM.Tests.Concurrency.PoolLogic.Logic
import FVM.Libraries.Concurrency.PoolLogic.PhaseRule

/-!
# Tests of `FVM.Libraries.Concurrency.PoolLogic.PhaseRule`: an observer right carried by a phase

A group of two sibling threads, over the memory layer's toy (block 0 of four cells):

* **main** creates barrier `A` (one member, one completion right, one observer right, `protoA`)
  and the group barrier `C` (three members, `protoC a`, whose key names `A`); it spawns sibling 0,
  passing it every entry of `A` and slot 0 of `C`, then sibling 1, passing it slot 1 of `C` only; it
  arrives at `C` handing in cell `(0,0)` and waits; then it joins sibling 0 and finishes with what
  sibling 0 read;
* **sibling 0** arrives at `C` handing in the observer right of `A` for the phase to carry
  (`BarSpec.carryIn`), and waits; it takes the cell out of `C`, spawns the agent with the right of
  `A` and the cell, arrives at `A` raising its pending count by 1 without waiting, tests phase 0 of
  `A` until the answer is true, takes the cell out of `A`, reads it and finishes with what it read;
* **sibling 1** arrives at `C` and waits; at its leave it takes out the observer right sibling 0
  handed in (`BarSpec.carryOut`, `BarSpec.leave`), and tests the last completed phase of `A` by
  parity until the answer is true, then finishes;
* **the agent** writes 1 into cell `(0,0)` and spends the right of `A`, handing the cell in.

Sibling 1 is sibling 0's sibling, not its child: a spawn could not give it its observer right; the
phase of `C` carries it. Sibling 1 names `A` because main, its parent, created it; what it may
test reaches it through `C`.

Proved with the barrier logic (`BarPSpec`), under every schedule: main finishes with 1, the value
the agent wrote and sibling 0 read, and cell `(0,0)` holds it (`main_result`); no barrier fault,
`stuck` included (`no_bar_fault`); no join fault (`no_join_fault`).
-/

namespace FVM.Tests.Concurrency.PoolLogic.TxObserverCarry

open Lean.Order Std.WP
open FVM FVM.SemM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy
  FVM.Tests.Core.Memory.Bridge MemModel MProp
open FVM.Tests.Concurrency.Pool.Toy (mem₀ acc)
open FVM.Tests.Concurrency.PoolLogic.Logic (L MP SA QEk store_fr load_fr triple_of_false own_ownPt
  mem₀_wf)

/-! ## The program -/

/-- The controls: main (`m0` … `m6`), sibling 0 (`l0` … `l4`), sibling 1 (`q0` … `q2`), the
agent (`g0`, `g1`). -/
inductive K where
  /-- main creates barrier `A` -/
  | m0
  /-- main creates barrier `C` -/
  | m1 (a : Tid)
  /-- main spawns sibling 0 -/
  | m2 (a c : Tid)
  /-- main spawns sibling 1, sibling 0 being `d` -/
  | m3 (a c d : Tid)
  /-- main arrives at `C` -/
  | m4 (a c d : Tid)
  /-- main joins sibling 0 -/
  | m5 (a c d : Tid)
  /-- main finishes with `x` -/
  | m6 (x : Nat)
  /-- sibling 0 arrives at `C` -/
  | l0 (a c : Tid)
  /-- sibling 0 spawns the agent -/
  | l1 (a c : Tid)
  /-- sibling 0 arrives at `A` without waiting -/
  | l2 (a c : Tid)
  /-- sibling 0 tests phase 0 of `A` -/
  | l3 (a c : Tid)
  /-- sibling 0 reads the cell -/
  | l4 (a c : Tid)
  /-- sibling 1 arrives at `C` -/
  | q0 (a c : Tid)
  /-- sibling 1 tests the last completed phase of `A` -/
  | q1 (a c : Tid)
  /-- sibling 1 finishes -/
  | q2 (a c : Tid)
  /-- the agent writes the cell and makes the completion at `A` -/
  | g0 (a : Tid)
  /-- the agent finishes -/
  | g1

/-- One step of a thread. -/
def step : Tid → K → SemM TErr TM Nat (Next TM TM K Nat)
  | _, .m0 => pure (.block (.bar (.new 1 false (fun a => .m1 a) false)))
  | _, .m1 a => pure (.block (.bar (.new 3 false (fun c => .m2 a c) false)))
  | _, .m2 a c => pure (.spawn (.l0 a c) mem₀ (fun d => .m3 a c d) .sync)
  | _, .m3 a c d => pure (.spawn (.q0 a c) mem₀ (fun _ => .m4 a c d) .sync)
  | _, .m4 a c d => pure (.block (.bar (.arrive c [] (.m5 a c d))))
  | _, .m5 _ _ d => pure (.block (.join d .m6))
  | _, .m6 x => pure (.done x)
  | _, .l0 a c => pure (.block (.bar (.arrive c [] (.l1 a c))))
  | _, .l1 a c => pure (.spawn (.g0 a) mem₀ (fun _ => .l2 a c) .sync)
  | _, .l2 a c => pure (.block (.bar (.arrive a [] (.l3 a c)
      { kd := .sync, tx := 1, wait := false })))
  | _, .l3 a c => pure (.block (.bar (.test a (.phase 0)
      (fun t => if t then .l4 a c else .l3 a c))))
  | _, .l4 _ _ => acc (.load (0, 0)) >>= fun x => pure (.done x)
  | _, .q0 a c => pure (.block (.bar (.arrive c [] (.q1 a c))))
  | _, .q1 a c => pure (.block (.bar (.test a (.parity false false)
      (fun t => if t then .q2 a c else .q1 a c))))
  | _, .q2 _ _ => pure (.done 0)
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

/-- **Barrier `A`**: one slot, one phase of level 1, one completion right and one observer right
(entry 3, `BarProtocol.oIdx`). The member hands in nothing and raises the pending count by 1; the
right lowers it by 1 and hands in the cell holding 1, which the member takes out. -/
def protoA : BarProtocol Nat (Nat × Nat) Nat Nat where
  slots := 1
  phases := 1
  level _ := 1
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
  observers := 1

/-- **The group barrier `C`**, for barrier `a`: three slots, one phase of level 0, not strict, its
key naming `a` (a barrier that is not strict reads no key). Slot 2 (main) hands in the cell, slot 0
(sibling 0) takes it out. -/
def protoC (a : Tid) : BarProtocol Nat (Nat × Nat) Nat Nat where
  slots := 3
  phases := 1
  level _ := 0
  strict := false
  key _ := a
  pre _ s := if s = 2 then anyc else emp
  post _ s := if s = 0 then anyc else emp
  phase_rule _ _ r h := by
    have e1 : List.range 3 = [0, 1, 2] := rfl
    rw [e1] at h ⊢
    simp only [sepAll, sep_emp, ite_true, show (0 : Nat) ≠ 2 from by decide,
      show (1 : Nat) ≠ 2 from by decide, show (1 : Nat) ≠ 0 from by decide,
      show (2 : Nat) ≠ 0 from by decide, ite_false, emp_sep] at h ⊢
    exact h

/-! ## What `C` carries -/

/-- A view of the barriers. -/
abbrev BV := BarView Nat (Nat × Nat) Nat Nat

/-- The observer right of barrier `a` (entry 3), past its phase. -/
def obsA (a : Tid) : BV := BarView.empty.set a 3 (some (protoA, 2))

/-- **What a slot may hand in**: at a barrier of three slots (`C`), slot 0 hands in the observer
right of the barrier its key names; anything else hands in nothing. -/
def cin (π : BarProtocol Nat (Nat × Nat) Nat Nat) (_ s : Nat) (W : BV) : Prop :=
  if π.slots = 3 ∧ s = 0 then W = obsA (π.key 0) else W = BarView.empty

/-- **What a slot takes out**: at a barrier of three slots, slot 1 takes out what slot 0 handed in,
the observer right of the barrier the key names; anything else takes out nothing. -/
def cout (π : BarProtocol Nat (Nat × Nat) Nat Nat) (_ s : Nat) (Ws : Nat → BV) (G : BV) : Prop :=
  if π.slots = 3 ∧ s = 1 then G = Ws 0 ∧ Ws 0 = obsA (π.key 0) else G = BarView.empty

/-- **The share-out**: slot 1 gets what slot 0 handed in, the others nothing. -/
theorem split (π : BarProtocol Nat (Nat × Nat) Nat Nat) (n : Nat) (Ws : Nat → BV)
    (_ : n < π.phases) (h : ∀ s, s < π.slots → cin π n s (Ws s)) :
    ∃ G, BarView.Shares π.slots Ws G ∧ ∀ s, s < π.slots → cout π n s Ws (G s) := by
  have hz : ∀ s, s < π.slots → ¬ (π.slots = 3 ∧ s = 0) → Ws s = BarView.empty := fun s hs hc => by
    have := h s hs; unfold cin at this; rw [ite_eq_right hc] at this; exact this
  refine ⟨fun s => if π.slots = 3 ∧ s = 1 then Ws 0 else BarView.empty,
    ⟨fun s hs b' s' y hy => ?_, fun s₀ hs₀ b' s' y hy => ?_, fun s₁ s₂ _ _ hne b' s' => ?_⟩,
    fun s hs => ?_⟩
  · dsimp only at hy
    by_cases hc : π.slots = 3 ∧ s = 1
    · rw [ite_eq_left hc] at hy; exact ⟨0, by omega, hy⟩
    · rw [ite_eq_right hc] at hy; cases hy
  · by_cases hc : π.slots = 3 ∧ s₀ = 0
    · obtain ⟨h3, rfl⟩ := hc
      exact ⟨1, by omega, by dsimp only; rw [ite_eq_left ⟨h3, rfl⟩]; exact hy⟩
    · rw [hz s₀ hs₀ hc] at hy; cases hy
  · by_cases h1 : π.slots = 3 ∧ s₁ = 1
    · have h2 : ¬ (π.slots = 3 ∧ s₂ = 1) := fun h2 => hne (h1.2.trans h2.2.symm)
      exact .inr (by simp only [ite_eq_right h2]; rfl)
    · exact .inl (by simp only [ite_eq_right h1]; rfl)
  · unfold cout
    dsimp only
    by_cases hc : π.slots = 3 ∧ s = 1
    · rw [ite_eq_left hc, ite_eq_left hc]
      refine ⟨rfl, ?_⟩
      have := h 0 (by omega); unfold cin at this
      rw [ite_eq_left ⟨hc.1, rfl⟩] at this; exact this
    · rw [ite_eq_right hc, ite_eq_right hc]

/-! ## The specification -/

/-- The threads' roles. -/
inductive Role where
  /-- the main thread -/
  | main
  /-- sibling 0 -/
  | sib0
  /-- sibling 1 -/
  | sib1
  /-- the agent, which holds the completion right of `A` -/
  | agent

/-- A view with no slot. -/
def NoSlot (V : BV) : Prop := ∀ b s, V b s = none

/-- Main's view after creating `A`: its slot and its right at phase 0, its observer right past the
phase. -/
def vA (a : Tid) : BV := fun b' s =>
  if b' = a then (if s < 2 then some (protoA, 0) else if s = 3 then some (protoA, 2) else none)
  else none

/-- **Main's view** once both barriers exist, after `k` of its two spawns: every entry of `A` and
slots 0 and 1 of `C` before them, slot 2 of `C` at entry `e`. -/
def mv (a c : Tid) (k e : Nat) : BV := fun b' s =>
  if b' = a then
    (if k = 0 then (if s < 2 then some (protoA, 0) else if s = 3 then some (protoA, 2) else none)
      else none)
  else if b' = c then
    (if s = 0 ∧ k = 0 then some (protoC a, 0)
      else if s = 1 ∧ k < 2 then some (protoC a, 0)
      else if s = 2 then some (protoC a, e)
      else none)
  else none

/-- Sibling 0's view at its spawn: every entry of `A`, slot 0 of `C`. -/
def vL0 (a c : Tid) : BV := fun b' s =>
  if b' = a then (if s < 2 then some (protoA, 0) else if s = 3 then some (protoA, 2) else none)
  else if b' = c ∧ s = 0 then some (protoC a, 0) else none

/-- **Sibling 0's view** after its arrival at `C`: slot 0 of `A` at entry `ea`, the right of `A`
while `r`, slot 0 of `C` at entry 1; the observer right handed in. -/
def vL (a c : Tid) (r : Bool) (ea : Nat) : BV := fun b' s =>
  if b' = a then (if s = 0 then some (protoA, ea) else if s = 1 ∧ r = true then some (protoA, 0)
    else none)
  else if b' = c ∧ s = 0 then some (protoC a, 1) else none

/-- **Sibling 1's view**: slot 1 of `C` at entry `e`, and the observer right of `A` once `o`. -/
def vQ (a c : Tid) (e : Nat) (o : Bool) : BV := fun b' s =>
  if b' = c ∧ s = 1 then some (protoC a, e)
  else if b' = a ∧ s = 3 ∧ o = true then some (protoA, 2) else none

/-- The agent's view: the right of `A` (entry `1`), at phase 0. -/
def vG (a : Tid) : BV := BarView.empty.set a 1 (some (protoA, 0))

/-- What a thread owns and knows at a control. -/
def IvR : Role → Perms Role → BV → K → MP
  | .main, _, V, .m0 => fun r => NoSlot V ∧ anyc r
  | .main, _, V, .m1 a => fun r => V = vA a ∧ anyc r
  | .main, _, V, .m2 a c => fun r => (a ≠ c ∧ V = mv a c 0 0) ∧ anyc r
  | .main, P, V, .m3 a c d => fun r =>
      (a ≠ c ∧ V = mv a c 1 0 ∧ P d = some .sib0) ∧ anyc r
  | .main, P, V, .m4 a c d => fun r =>
      (a ≠ c ∧ V = mv a c 2 0 ∧ P d = some .sib0) ∧ anyc r
  | .main, P, V, .m5 a c d => fun r =>
      (a ≠ c ∧ V = mv a c 2 1 ∧ P d = some .sib0) ∧ emp r
  | .main, _, V, .m6 x => fun r => (V.Idle ∧ x = 1) ∧ cl 1 r
  | .sib0, _, V, .l0 a c => fun r => (a ≠ c ∧ V = vL0 a c) ∧ emp r
  | .sib0, _, V, .l1 a c => fun r => (a ≠ c ∧ V = vL a c true 0) ∧ anyc r
  | .sib0, _, V, .l2 a c => fun r => (a ≠ c ∧ V = vL a c false 0) ∧ emp r
  | .sib0, _, V, .l3 a c => fun r => (a ≠ c ∧ V = vL a c false 3) ∧ emp r
  | .sib0, _, V, .l4 a c => fun r => (a ≠ c ∧ V = vL a c false 1) ∧ cl 1 r
  | .sib1, _, V, .q0 a c => fun r => (a ≠ c ∧ V = vQ a c 0 false) ∧ emp r
  | .sib1, _, V, .q1 a c => fun r => (a ≠ c ∧ V = vQ a c 1 true) ∧ emp r
  | .sib1, _, V, .q2 a c => fun r => (a ≠ c ∧ V = vQ a c 1 true) ∧ emp r
  | .agent, _, V, .g0 a => fun r => V = vG a ∧ anyc r
  | .agent, _, V, .g1 => fun r => NoSlot V ∧ emp r
  | _, _, _, _ => fun _ => False

/-- The threads' assertions: `IvR`, reading no memory. -/
def Iv (_ : Tid) (x : Role) (P : Perms Role) (V : BV) (c : K) : SA := fun _ _ _ => IvR x P V c

/-- Main and sibling 0 finish with 1 and the cell holding it; sibling 1 and the agent with
nothing. -/
def PoR : Role → Nat → MP
  | .main, x => fun r => x = 1 ∧ cl 1 r
  | .sib0, x => fun r => x = 1 ∧ cl 1 r
  | _, _ => emp

/-- The threads' postconditions: `PoR`, reading no memory. -/
def Po (_ : Tid) (x : Role) (r : Nat) : SA := fun _ _ _ => PoR x r

/-- The waits, owning nothing: at phase 0 of `C` (each thread), at phase 0 of `A` (sibling 0, the
true answer of its test), and main's join of sibling 0. -/
def WtP : Role → Perms Role → BV → Wait TM K Nat → Prop
  | .main, P, V, .bar (.phase c' n (.m5 a c d)) =>
      n = 0 ∧ c' = c ∧ a ≠ c ∧ V = mv a c 2 1 ∧ P d = some .sib0
  | .main, P, V, .join d f => f = .m6 ∧ V.Idle ∧ P d = some .sib0
  | .sib0, _, V, .bar (.phase c' n (.l1 a c)) => n = 0 ∧ c' = c ∧ a ≠ c ∧ V = vL a c true 0
  | .sib0, _, V, .bar (.phase a' n (.l4 a c)) => n = 0 ∧ a' = a ∧ a ≠ c ∧ V = vL a c false 1
  | .sib1, _, V, .bar (.phase c' n (.q1 a c)) => n = 0 ∧ c' = c ∧ a ≠ c ∧ V = vQ a c 1 false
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

/-- An entry index is one of the four a view here uses, or past them. -/
theorem four (s : Nat) : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ 4 ≤ s := by omega

/-- An entry index past the four is none of them. -/
theorem big {s : Nat} (h : 4 ≤ s) : ¬ s < 2 ∧ s ≠ 0 ∧ s ≠ 1 ∧ s ≠ 2 ∧ s ≠ 3 := by omega

/-- A view with no slot has every slot's phases over. -/
theorem idle_of {V : BV} (h : NoSlot V) : V.Idle := fun _ _ _ _ h' => by rw [h] at h'; cases h'

/-- **Main's view after the creation of `A`** (`BarView.add`). -/
theorem add_A {V : BV} (hV : NoSlot V) (a : Tid) : V.add a protoA = vA a := by
  funext b' s
  by_cases hb : b' = a
  · subst hb
    have h1 : protoA.slots + protoA.rights = 2 := rfl
    have h2 : protoA.slots + 2 * protoA.rights = 3 := rfl
    have h3 : protoA.observers = 1 := rfl
    have h4 : protoA.obsAt 0 = 2 := rfl
    simp only [BarView.add, vA, ite_true, h1, h2, h3, h4]
    rcases four s with rfl | rfl | rfl | rfl | h
    · rfl
    · rfl
    · rfl
    · rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
  · simp [BarView.add, vA, hb, hV b' s]

/-- **Main's view after the creation of `C`**: its slots of `C` beside its entries of `A`. -/
theorem vA_add {a c : Tid} (hc : ∀ s, vA a c s = none) :
    a ≠ c ∧ (vA a).add c (protoC a) = mv a c 0 0 := by
  have hac : a ≠ c := by
    rintro rfl; have := hc 0; simp [vA] at this
  refine ⟨hac, ?_⟩
  funext b' s
  by_cases h1 : b' = c
  · subst h1
    have h2 : (protoC a).slots + (protoC a).rights = 3 := rfl
    have h3 : (protoC a).observers = 0 := rfl
    simp only [BarView.add, ite_true, mv, Ne.symm hac, ite_false, h2, h3, Nat.not_lt_zero,
      false_and]
    rcases four s with rfl | rfl | rfl | rfl | h
    · rfl
    · rfl
    · rfl
    · rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
  · simp only [BarView.add, h1, ite_false, vA, mv]
    by_cases h3 : b' = a
    · subst h3; simp
    · simp [h3]

/-- **Sibling 0's entries, passed at its spawn**: part of main's view, which keeps the rest. -/
theorem pass_l0 {a c : Tid} (hac : a ≠ c) :
    (vL0 a c).Sub (mv a c 0 0) ∧ (mv a c 0 0).without (vL0 a c) = mv a c 1 0 := by
  refine ⟨fun b' s y hy => ?_, ?_⟩
  · unfold vL0 at hy
    by_cases h1 : b' = a
    · subst h1; simp only [ite_true] at hy; simp only [mv, ite_true]; exact hy
    · rw [ite_eq_right h1] at hy
      by_cases h2 : b' = c ∧ s = 0
      · obtain ⟨rfl, rfl⟩ := h2; rw [ite_eq_left ⟨rfl, rfl⟩] at hy; cases hy
        simp [mv, Ne.symm hac]
      · rw [ite_eq_right h2] at hy; cases hy
  · funext b' s
    by_cases h1 : b' = a
    · subst h1
      rcases four s with rfl | rfl | rfl | rfl | h
      iterate 4 simp [BarView.without, vL0, mv]
      obtain ⟨e1, e2, e3, e4, e5⟩ := big h
      simp [BarView.without, vL0, mv, e1, e5]
    · by_cases h2 : b' = c
      · subst h2
        rcases four s with rfl | rfl | rfl | rfl | h
        iterate 4 simp [BarView.without, vL0, mv, h1]
        obtain ⟨e1, e2, e3, e4, e5⟩ := big h
        simp [BarView.without, vL0, mv, h1, e2, e3, e4]
      · simp [BarView.without, vL0, mv, h1, h2]

/-- **Sibling 1's slot, passed at its spawn**: part of main's view, which keeps the rest. -/
theorem pass_l1 {a c : Tid} (hac : a ≠ c) :
    (vQ a c 0 false).Sub (mv a c 1 0) ∧ (mv a c 1 0).without (vQ a c 0 false) = mv a c 2 0 := by
  refine ⟨fun b' s y hy => ?_, ?_⟩
  · unfold vQ at hy
    by_cases h1 : b' = c ∧ s = 1
    · obtain ⟨rfl, rfl⟩ := h1; rw [ite_eq_left ⟨rfl, rfl⟩] at hy; cases hy
      simp [mv, Ne.symm hac]
    · rw [ite_eq_right h1, ite_eq_right (fun h => by simp at h)] at hy; cases hy
  · funext b' s
    by_cases h1 : b' = a
    · subst h1; simp [BarView.without, vQ, mv, hac]
    · by_cases h2 : b' = c
      · subst h2
        rcases four s with rfl | rfl | rfl | rfl | h
        iterate 4 simp [BarView.without, vQ, mv, h1]
        obtain ⟨e1, e2, e3, e4, e5⟩ := big h
        simp [BarView.without, vQ, mv, h1, e2, e3, e4, e5]
      · simp [BarView.without, vQ, mv, h1, h2]

/-- The agent's right, passed at its spawn by sibling 0, which keeps the rest. -/
theorem pass_agent {a c : Tid} (hac : a ≠ c) :
    (vG a).Sub (vL a c true 0) ∧ (vL a c true 0).without (vG a) = vL a c false 0 := by
  refine ⟨fun b' s y hy => ?_, ?_⟩
  · simp only [vG, BarView.set, BarView.empty] at hy
    split at hy
    · rename_i he; obtain ⟨rfl, rfl⟩ := he; cases hy; simp [vL]
    · cases hy
  · funext b' s
    by_cases h : b' = a ∧ s = 1
    · obtain ⟨rfl, rfl⟩ := h; simp [BarView.without, vG, BarView.set, vL]
    · simp only [BarView.without, vG, BarView.set, BarView.empty, h, ite_false,
        Option.isSome_none, Bool.false_eq_true]
      simp only [vL]
      by_cases h1 : b' = a
      · subst h1; have : s ≠ 1 := fun e => h ⟨rfl, e⟩; simp [this]
      · simp [h1]

/-- What sibling 0 hands in at `C`: the observer right of `A`, in its view, of another barrier. -/
theorem obs_in {a c : Tid} (hac : a ≠ c) :
    (obsA a).Sub (vL0 a c) ∧ (obsA a).Carried c := by
  refine ⟨fun b' s y hy => ?_, fun s => ?_, fun b' s π' e hy => ?_⟩
  · simp only [obsA, BarView.set, BarView.empty] at hy
    split at hy
    · rename_i he; obtain ⟨rfl, rfl⟩ := he; cases hy; simp [vL0]
    · cases hy
  · simp [obsA, BarView.set, BarView.empty, Ne.symm hac]
  · simp only [obsA, BarView.set, BarView.empty] at hy
    split at hy
    · cases hy; rfl
    · cases hy

/-- **Sibling 0's arrival at `C`**: the observer right handed in, its slot moved on. -/
theorem l0_arrive {a c : Tid} (hac : a ≠ c) :
    ((vL0 a c).without (obsA a)).arriveSet (protoC a) c 0 0 = vL a c true 0 := by
  rw [BarView.arriveSet_eq_set rfl]
  funext b' s
  by_cases h1 : b' = a
  · subst h1
    rcases four s with rfl | rfl | rfl | rfl | h
    iterate 4 simp [BarView.set, BarView.without, vL0, vL, obsA, BarView.empty, hac]
    obtain ⟨e1, e2, e3, e4, e5⟩ := big h
    simp [BarView.set, BarView.without, vL0, vL, obsA, BarView.empty, hac, e1, e2, e3, e5]
  · by_cases h2 : b' = c
    · subst h2
      rcases four s with rfl | rfl | rfl | rfl | h
      iterate 4 simp [BarView.set, BarView.without, vL0, vL, obsA, BarView.empty, h1]
      obtain ⟨e1, e2, e3, e4, e5⟩ := big h
      simp [BarView.set, BarView.without, vL0, vL, obsA, BarView.empty, h1, e2, e5]
    · simp [BarView.set, BarView.without, vL0, vL, obsA, BarView.empty, h1, h2]

/-- The level rule at `C`, for sibling 0: its entries of `A` are of a higher level. -/
theorem l0_level {a c : Tid} : (vL0 a c).LevelOk c 0 ((protoC a).level 0) := by
  intro b' s' π' n' hne h hn
  unfold vL0 at h
  by_cases h1 : b' = a
  · rw [ite_eq_left h1] at h
    split at h
    · cases h; show 0 < 1; decide
    · split at h
      · cases h; exact absurd hn (by decide)
      · cases h
  · rw [ite_eq_right h1] at h
    split at h
    · rename_i he; exact absurd he hne
    · cases h

/-- Main's entries of `C` once both siblings are spawned: its slot, alone. -/
theorem mv_c {a c : Tid} (hac : a ≠ c) {e sl : Nat}
    {y : BarProtocol Nat (Nat × Nat) Nat Nat × Nat} (h : mv a c 2 e c sl = some y) :
    sl = 2 ∧ y = (protoC a, e) := by
  simp only [mv, Ne.symm hac, ite_true, ite_false] at h
  split at h
  · rename_i h0; exact absurd h0.2 (by decide)
  · split at h
    · rename_i h0; exact absurd h0.2 (by decide)
    · split at h
      · rename_i h0; cases h; exact ⟨h0, rfl⟩
      · cases h

/-- Main's view after both siblings: slot 2 of `C`, alone. -/
theorem mv_only {a c b' : Tid} (hac : a ≠ c) {e s : Nat} (h : b' ≠ c) : mv a c 2 e b' s = none := by
  by_cases h1 : b' = a
  · subst h1; simp [mv]
  · simp [mv, h1, h]

/-- The level rule at `C`, for main: no other entry. -/
theorem mv_level {a c : Tid} (hac : a ≠ c) : (mv a c 2 0).LevelOk c 2 ((protoC a).level 0) := by
  intro b' s' π' n' hne h _
  by_cases h1 : b' = c
  · subst h1; obtain ⟨rfl, -⟩ := mv_c hac h; exact absurd ⟨rfl, rfl⟩ hne
  · rw [mv_only hac h1] at h; cases h

/-- Main's arrival at `C` moves its slot on. -/
theorem mv_arrive {a c : Tid} (hac : a ≠ c) :
    ((mv a c 2 0).without BarView.empty).arriveSet (protoC a) c 2 0 = mv a c 2 1 := by
  rw [BarView.without_empty, BarView.arriveSet_eq_set rfl]
  funext b' s
  by_cases h1 : b' = c ∧ s = 2
  · obtain ⟨rfl, rfl⟩ := h1; simp [BarView.set, mv, Ne.symm hac]
  · simp only [BarView.set, h1, ite_false]
    by_cases h2 : b' = c
    · subst h2
      have : s ≠ 2 := fun e => h1 ⟨rfl, e⟩
      simp [mv, Ne.symm hac, this]
    · rw [mv_only hac h2, mv_only hac h2]

/-- Main's view after `C` has every slot's phases over. -/
theorem mv_idle {a c : Tid} (hac : a ≠ c) : (mv a c 2 1).Idle := by
  intro b' s π n h
  by_cases h1 : b' = c
  · subst h1; obtain ⟨-, e⟩ := mv_c hac h; cases e; simp [BarProtocol.nextAt, protoC]
  · rw [mv_only hac h1] at h; cases h

/-- Sibling 0's entries of `C`: its slot, alone. -/
theorem vL_c {a c : Tid} (hac : a ≠ c) {r : Bool} {ea sl : Nat}
    {y : BarProtocol Nat (Nat × Nat) Nat Nat × Nat} (h : vL a c r ea c sl = some y) :
    sl = 0 ∧ y = (protoC a, 1) := by
  simp only [vL, Ne.symm hac, ite_false, true_and] at h
  split at h
  · rename_i h0; cases h; exact ⟨h0, rfl⟩
  · cases h

/-- Sibling 0's entries of `A` once the right is passed: its slot, alone. -/
theorem vL_a {a c : Tid} {ea sl : Nat} {y : BarProtocol Nat (Nat × Nat) Nat Nat × Nat}
    (h : vL a c false ea a sl = some y) : sl = 0 ∧ y = (protoA, ea) := by
  simp only [vL, ite_true] at h
  split at h
  · rename_i h0; cases h; exact ⟨h0, rfl⟩
  · split at h
    · rename_i h0; exact absurd h0.2 (by decide)
    · cases h

/-- Sibling 0's view with its slot of `A` set. -/
theorem vL_set {a c : Tid} (ea ea' : Nat) :
    (vL a c false ea).set a 0 (some (protoA, ea')) = vL a c false ea' := by
  funext b' s
  by_cases h1 : b' = a
  · subst h1; by_cases h2 : s = 0 <;> simp [BarView.set, vL, h2]
  · simp [BarView.set, vL, h1]

/-- Sibling 0's view at its end has every slot's phases over. -/
theorem vL_idle {a c : Tid} (hac : a ≠ c) : (vL a c false 1).Idle := by
  intro b' s π n h
  by_cases h1 : b' = a
  · subst h1; obtain ⟨-, e⟩ := vL_a h; cases e; decide
  · by_cases h2 : b' = c
    · subst h2; obtain ⟨-, e⟩ := vL_c hac h; cases e; simp [BarProtocol.nextAt, protoC]
    · simp [vL, h1, h2] at h

/-- Sibling 1's entries of `C`: its slot, alone. -/
theorem vQ_c {a c : Tid} (hac : a ≠ c) {e sl : Nat} {o : Bool}
    {y : BarProtocol Nat (Nat × Nat) Nat Nat × Nat} (h : vQ a c e o c sl = some y) :
    sl = 1 ∧ y = (protoC a, e) := by
  unfold vQ at h
  by_cases h1 : c = c ∧ sl = 1
  · rw [ite_eq_left h1] at h; cases h; exact ⟨h1.2, rfl⟩
  · rw [ite_eq_right h1, ite_eq_right (fun h' => hac h'.1.symm)] at h; cases h

/-- The level rule at `C`, for sibling 1: no other entry. -/
theorem vQ_level {a c : Tid} : (vQ a c 0 false).LevelOk c 1 ((protoC a).level 0) := by
  intro b' s' π' n' hne h _
  unfold vQ at h
  rw [ite_eq_right hne, ite_eq_right (fun h' => by simp at h')] at h; cases h

/-- Sibling 1's arrival at `C` moves its slot on. -/
theorem vQ_arrive {a c : Tid} :
    ((vQ a c 0 false).without BarView.empty).arriveSet (protoC a) c 1 0 = vQ a c 1 false := by
  rw [BarView.without_empty, BarView.arriveSet_eq_set rfl]
  funext b' s
  by_cases h1 : b' = c ∧ s = 1
  · obtain ⟨rfl, rfl⟩ := h1; simp [BarView.set, vQ]
  · simp only [BarView.set, h1, ite_false]; unfold vQ; rw [ite_eq_right h1, ite_eq_right h1]

/-- **Sibling 1's view with what `C` carried to it**: the observer right of `A` joins it. -/
theorem vQ_union {a c : Tid} (hac : a ≠ c) : (vQ a c 1 false).union (obsA a) = vQ a c 1 true := by
  funext b' s
  by_cases h1 : b' = c ∧ s = 1
  · obtain ⟨rfl, rfl⟩ := h1; simp [BarView.union, vQ]
  · by_cases h2 : b' = a ∧ s = 3
    · obtain ⟨rfl, rfl⟩ := h2
      simp [BarView.union, vQ, obsA, BarView.set, hac]
    · simp only [BarView.union, vQ, h1, ite_false]
      rw [ite_eq_right (fun h => by simp at h), ite_eq_right (fun h => h2 ⟨h.1, h.2.1⟩)]
      simp only [obsA, BarView.set, BarView.empty]
      rw [ite_eq_right (fun h => h2 h)]

/-- Sibling 1 holds the observer right of `A` after `C`. -/
theorem vQ_obs {a c : Tid} (hac : a ≠ c) :
    vQ a c 1 true a (protoA.oIdx 0) = some (protoA, protoA.phases + 1) := by
  show vQ a c 1 true a 3 = some (protoA, 2)
  simp [vQ, hac]

/-- Sibling 1's view after `C` has every slot's phases over. -/
theorem vQ_idle {a c : Tid} : (vQ a c 1 true).Idle := by
  intro b' s π n h
  unfold vQ at h
  split at h
  · cases h; simp [BarProtocol.nextAt, protoC]
  · split at h
    · cases h; decide
    · cases h

/-- The agent's completion leaves it no slot. -/
theorem vG_spend (a : Tid) : NoSlot ((vG a).set a 1 none) := by
  intro b' s'
  by_cases he : b' = a ∧ s' = 1
  · simp [BarView.set, he]
  · simp [BarView.set, vG, BarView.empty, he]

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
    (h : ∀ o s hi r, Iv i x P V c o s hi r → barNextAssn Iv Po Wt' cin L i x P V nx o s hi r) :
    LTriple L (prog.step i c) (Iv i x P V c) (barNextAssn Iv Po Wt' cin L i x P V) (QEk i)
      (fun _ => True) := by
  rw [hs]; exact tpure nx h

/-- **Sibling 0's end**: it loads 1 from the cell it took out of `A` and finishes with it. -/
theorem triple_l4 (i : Tid) (P : Perms Role) (V : BV) (a c : Tid) :
    LTriple L (prog.step i (.l4 a c)) (Iv i .sib0 P V (.l4 a c))
      (barNextAssn Iv Po Wt' cin L i .sib0 P V) (QEk i) (fun _ => True) := by
  by_cases hf : a ≠ c ∧ V = vL a c false 1
  · obtain ⟨hac, rfl⟩ := hf
    show LTriple L (_ >>= _) _ _ _ _
    refine LTriple.bind (Q := fun x _ _ _ r => x = 1 ∧ (cl 1 ∗ emp) r)
      ((load_fr (0, 0) 1 emp _ _).conseq (fun _ _ _ r h => by rw [sep_emp]; exact h.2)
        (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)) fun x => ?_
    refine tpure _ fun _ _ _ r ⟨hx, hr⟩ => ⟨vL_idle hac, ?_⟩
    rw [sep_emp] at hr
    exact ⟨hx, hr⟩
  · exact triple_of_false fun _ _ _ _ h => hf h.1

/-- **The agent's step**: it writes 1 into the cell and spends the right it holds. -/
theorem triple_g0 (i : Tid) (P : Perms Role) (V : BV) (a : Tid) :
    LTriple L (prog.step i (.g0 a)) (Iv i .agent P V (.g0 a))
      (barNextAssn Iv Po Wt' cin L i .agent P V) (QEk i) (fun _ => True) := by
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

/-- The parent keeps its permission to join sibling 0 across a spawn. -/
theorem perm_keep {P : Perms Role} {d n : Tid} {x' : Role} (hd : P d = some .sib0)
    (hPn : P n = none) : ((P.without Perms.empty).add n x') d = some .sib0 := by
  have hdn : d ≠ n := fun e => by rw [e, hPn] at hd; cases hd
  simp [Perms.add, Perms.without, Perms.empty, hdn, hd]

/-- **The specification** in the barrier logic, by its parts: sibling 0 hands in the observer right
of `A` at `C`, sibling 1 takes it out. -/
def specB : BarSpec prog Role where
  S := S0
  Inv := Iv
  Post := Po
  Wt := Wt'
  QE i _ _ _ _ := QEk i
  D _ _ := True
  G _ _ _ := True
  carryIn := cin
  carryOut := cout
  carry_split := split
  triple i x P V c := by
    simp only [withS_S0]
    cases x <;> cases c
    case main.m0 =>
      exact triple_pure i _ P V _ _ rfl fun _ _ _ _ ⟨hV, hr⟩ =>
        ⟨trivial, fun a _ => ⟨protoA, rfl, rfl, add_A hV a, hr⟩⟩
    case main.m1 a =>
      exact triple_pure i _ P V _ _ rfl fun _ _ _ _ ⟨hV, hr⟩ =>
        ⟨trivial, fun c hc => ⟨protoC a, rfl, rfl,
          ⟨(vA_add (by rw [← hV]; exact hc)).1,
            by rw [hV]; exact (vA_add (by rw [← hV]; exact hc)).2⟩, hr⟩⟩
    case main.m2 a c =>
      -- sibling 0 gets every entry of `A` and slot 0 of `C`
      exact triple_pure i _ P V _ _ rfl fun _ _ _ r ⟨⟨hac, hV⟩, hr⟩ n _ _ _ =>
        ⟨.sib0, Perms.empty, vL0 a c, Perms.empty_sub _,
          by rw [hV]; exact (pass_l0 hac).1, r, Res.emp, join_emp r,
          ⟨⟨hac, by rw [hV]; exact (pass_l0 hac).2, by simp⟩, hr⟩, ⟨⟨hac, rfl⟩, rfl⟩⟩
    case main.m3 a c d =>
      -- sibling 1 gets slot 1 of `C` only
      exact triple_pure i _ P V _ _ rfl fun _ _ _ r ⟨⟨hac, hV, hd⟩, hr⟩ n _ _ hPn =>
        ⟨.sib1, Perms.empty, vQ a c 0 false, Perms.empty_sub _,
          by rw [hV]; exact (pass_l1 hac).1, r, Res.emp, join_emp r,
          ⟨⟨hac, by rw [hV]; exact (pass_l1 hac).2, perm_keep hd hPn⟩, hr⟩, ⟨⟨hac, rfl⟩, rfl⟩⟩
    case main.m4 a c d =>
      -- main's arrival at `C`, handing the cell in, nothing for the phase to carry
      exact triple_pure i _ P V _ _ rfl fun _ _ _ r ⟨⟨hac, hV, hd⟩, hr⟩ =>
        ⟨trivial, rfl, 2, protoC a, 0, by rw [hV]; simp [mv, Ne.symm hac], show 2 < 3 by decide,
          Nat.one_pos, fun h => (by cases h), by rw [hV]; exact mv_level hac, rfl,
          rfl, BarProtocol.arrAsks_of_plain _ _ _ _ _ rfl rfl rfl,
          BarView.empty, BarView.empty_sub _, BarView.empty_carried _, by simp [cin, protoC],
          r, Res.emp, join_emp r, (show (if (2 : Nat) = 2 then anyc else emp) r from hr),
          ⟨⟨rfl, rfl, hac, by rw [hV]; exact mv_arrive hac, hd⟩, rfl⟩⟩
    case main.m5 a c d =>
      exact triple_pure i _ P V _ _ rfl fun _ _ _ r ⟨⟨hac, hV, hd⟩, hr⟩ =>
        ⟨by rw [hV]; exact mv_idle hac, ⟨_, hd⟩, ⟨rfl, by rw [hV]; exact mv_idle hac, hd⟩, hr⟩
    case main.m6 x =>
      exact triple_pure i _ P V _ _ rfl fun _ _ _ _ ⟨⟨hV, hx⟩, hr⟩ => ⟨hV, hx, hr⟩
    case sib0.l0 a c =>
      -- sibling 0's arrival at `C`, handing in the observer right of `A` for the phase to carry
      exact triple_pure i _ P V _ _ rfl fun _ _ _ r ⟨⟨hac, hV⟩, hr⟩ =>
        ⟨trivial, rfl, 0, protoC a, 0, by rw [hV]; simp [vL0, Ne.symm hac], show 0 < 3 by decide,
          Nat.one_pos, fun h => (by cases h), by rw [hV]; exact l0_level, rfl,
          rfl, BarProtocol.arrAsks_of_plain _ _ _ _ _ rfl rfl rfl,
          obsA a, by rw [hV]; exact (obs_in hac).1, (obs_in hac).2,
          by simp [cin, protoC],
          Res.emp, r, (join_emp r).comm, rfl,
          ⟨⟨rfl, rfl, hac, by rw [hV]; exact l0_arrive hac⟩, hr⟩⟩
    case sib0.l1 a c =>
      -- the agent gets the right of `A` and the cell
      exact triple_pure i _ P V _ _ rfl fun _ _ _ r ⟨⟨hac, hV⟩, hr⟩ n _ _ _ =>
        ⟨.agent, Perms.empty, vG a, Perms.empty_sub _, by rw [hV]; exact (pass_agent hac).1,
          Res.emp, r, (join_emp r).comm,
          ⟨⟨hac, by rw [hV, (pass_agent hac).2]⟩, rfl⟩, ⟨rfl, hr⟩⟩
    case sib0.l2 a c =>
      -- sibling 0's arrival at `A` that does not wait: its slot pending at phase 0
      exact triple_pure i _ P V _ _ rfl fun _ _ _ r ⟨⟨hac, hV⟩, hr⟩ =>
        ⟨trivial, rfl, 0, protoA, 0, by rw [hV]; simp [vL], Nat.one_pos, Nat.one_pos,
          fun h => (by cases h), rfl,
          BarProtocol.arrAsks_of_plain _ _ _ _ _ rfl rfl rfl,
          BarView.empty, BarView.empty_sub _, BarView.empty_carried _, by simp [cin, protoA],
          Res.emp, r, (join_emp r).comm, rfl,
          ⟨hac, by rw [hV, BarView.without_empty]; exact vL_set 0 3⟩, hr⟩
    case sib0.l3 a c =>
      -- sibling 0's test of phase 0 of `A`: false, it polls again; true, it leaves the phase
      exact triple_pure i _ P V _ _ rfl fun _ _ _ r ⟨⟨hac, hV⟩, hr⟩ =>
        ⟨trivial, .inl ⟨0, protoA, 0, by rw [hV]; simp [vL, protoA], rfl, ⟨⟨hac, hV⟩, hr⟩,
          ⟨rfl, rfl, hac,
            by
              rw [hV, BarView.arriveSet_last (π := protoA) (n := 0) (Nat.le_refl _)]
              exact vL_set 3 1⟩, hr⟩⟩
    case sib0.l4 a c => exact triple_l4 i P V a c
    case sib1.q0 a c =>
      -- sibling 1's arrival at `C`, handing nothing in
      exact triple_pure i _ P V _ _ rfl fun _ _ _ r ⟨⟨hac, hV⟩, hr⟩ =>
        ⟨trivial, rfl, 1, protoC a, 0, by rw [hV]; simp [vQ], show 1 < 3 by decide, Nat.one_pos,
          fun h => (by cases h), by rw [hV]; exact vQ_level, rfl,
          rfl, BarProtocol.arrAsks_of_plain _ _ _ _ _ rfl rfl rfl,
          BarView.empty, BarView.empty_sub _, BarView.empty_carried _, by simp [cin, protoC],
          Res.emp, r, (join_emp r).comm, rfl,
          ⟨⟨rfl, rfl, hac, by rw [hV]; exact vQ_arrive⟩, hr⟩⟩
    case sib1.q1 a c =>
      -- sibling 1's test of `A` with the observer right `C` carried to it
      exact triple_pure i _ P V _ _ rfl fun _ _ _ r ⟨⟨hac, hV⟩, hr⟩ =>
        ⟨trivial, .inr (.inl ⟨0, protoA, by rw [hV]; exact vQ_obs hac, Nat.one_pos,
          ⟨⟨hac, hV⟩, hr⟩, ⟨⟨hac, hV⟩, hr⟩⟩)⟩
    case sib1.q2 a c =>
      exact triple_pure i _ P V _ _ rfl fun _ _ _ _ ⟨⟨_, hV⟩, hr⟩ =>
        ⟨by rw [hV]; exact vQ_idle, hr⟩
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
  leave _ x P V b n c sl π _ _ _ a hv Ws G hG _ ha := by
    obtain ⟨_, d, hj, ⟨hw, rfl⟩, hd⟩ := ha
    rw [Res.Join.emp_left_iff.1 hj]
    cases x with
    | main =>
      cases c with
      | m5 a' c' d' =>
        obtain ⟨rfl, rfl, hac, rfl, hP⟩ := hw
        obtain ⟨rfl, e⟩ := mv_c hac hv; cases e
        obtain rfl : G = BarView.empty := by simpa [cout, protoC] using hG
        rw [BarView.union_empty]
        exact ⟨⟨hac, rfl, hP⟩, hd⟩
      | _ => exact hw.elim
    | sib0 =>
      cases c with
      | l1 a' c' =>
        obtain ⟨rfl, rfl, hac, rfl⟩ := hw
        obtain ⟨rfl, e⟩ := vL_c hac hv; cases e
        obtain rfl : G = BarView.empty := by simpa [cout, protoC] using hG
        rw [BarView.union_empty]
        exact ⟨⟨hac, rfl⟩, hd⟩
      | l4 a' c' =>
        obtain ⟨rfl, rfl, hac, rfl⟩ := hw
        obtain ⟨rfl, e⟩ := vL_a hv; cases e
        obtain rfl : G = BarView.empty := by simpa [cout, protoA] using hG
        rw [BarView.union_empty]
        exact ⟨⟨hac, rfl⟩, hd⟩
      | _ => exact hw.elim
    | sib1 =>
      cases c with
      | q1 a' c' =>
        obtain ⟨rfl, rfl, hac, rfl⟩ := hw
        obtain ⟨rfl, e⟩ := vQ_c hac hv; cases e
        -- the share `C` carried to slot 1: the observer right sibling 0 handed in
        have hG' : G = Ws 0 ∧ Ws 0 = obsA a' := by simpa [cout, protoC] using hG
        rw [hG'.1, hG'.2, vQ_union hac]
        exact ⟨⟨hac, rfl⟩, hd⟩
      | _ => exact hw.elim
    | agent => exact hw.elim

/-- **The specification** in the barrier logic. -/
def spec : BarPSpec prog Role specB.carry := specB.toBarPSpec

/-! ## Every schedule: the value the agent wrote, read by sibling 0, and no fault -/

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

/-- **Main finishes with 1, the value the agent wrote and sibling 0 read**, and cell `(0,0)` holds
it, in every interleaving. -/
theorem main_result (po : POrc) {l : List (Ev Nat Unit)} {k : Cfg TM TM Nat K Nat}
    (hr : Reach prog po k₀ l k) {th : Thr TM TM Nat K Nat} {x : Nat}
    (hth : k.get .root = some th) (hd : th.status = .done x) (hj : th.joined = false) :
    x = 1 ∧ TM.cell k.mem (0, 0) = some 1 := by
  obtain ⟨y, hy, hown⟩ := spec.adequacy_done (start_inv po) hr hth hd hj
  obtain rfl : y = .main := hy (by decide)
  obtain ⟨b, c, hjn, hx, hb⟩ := hown
  exact ⟨hx, Res.cell_of_join hjn hb.1⟩

/-- **No barrier fault, `stuck` included**, in every interleaving: sibling 1's tests of `A` are made
with the observer right `C` carried to it from its sibling. -/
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

end FVM.Tests.Concurrency.PoolLogic.TxObserverCarry
