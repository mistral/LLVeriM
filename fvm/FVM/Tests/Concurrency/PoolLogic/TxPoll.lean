import FVM.Tests.Concurrency.PoolLogic.Logic
import FVM.Libraries.Concurrency.PoolLogic.PhaseRule

/-!
# Tests of `FVM.Libraries.Concurrency.PoolLogic.PhaseRule`: an arrival that does not wait, a poll

The program, over the memory layer's toy (block 0 of four cells):

* **main** creates barrier `A` (one member, one completion right, `protoA`) and barrier `B` (two
  members, `protoB`), spawns the reader with a spawn that orders (`sync`), passing it the second
  slot of `B`, and the agent, passing it the right of `A` and cell `(0,0)`; it arrives at `A`
  raising its pending count by 1 **without waiting**, then tests the phase of `A` until the answer
  is true (a loop), takes the cell out, arrives at `B` handing it in and waits; then it joins the
  reader and finishes with what the reader read;
* **the agent** writes 1 into cell `(0,0)`, then spends the right: a completion that lowers the
  pending count of `A` by 1 and hands the cell to `A`; then it finishes;
* **the reader** arrives at `B` and waits, takes the cell out, reads it and finishes with what it
  read.

Main's slot of `A` is pending at phase 0 after its arrival (its entry `protoA.phases + 2`,
`BarSlot.entry`), so main runs on; the true answer of its test is the slot's leave, which hands it
`A`'s `post`, the cell. `B` redistributes: main hands the cell in, the reader takes it out.

Proved with the barrier logic (`BarPSpec`), under every schedule: main finishes with 1, the value
the agent wrote and the reader read, and cell `(0,0)` holds it (`main_result`); no barrier fault,
`stuck` included (`no_bar_fault`); no join fault (`no_join_fault`, `run_ok`).
-/

namespace FVM.Tests.Concurrency.PoolLogic.TxPoll

open Lean.Order Std.WP
open FVM FVM.SemM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy
  FVM.Tests.Core.Memory.Bridge MemModel MProp
open FVM.Tests.Concurrency.Pool.Toy (mem₀ acc)
open FVM.Tests.Concurrency.PoolLogic.Logic (L MP SA QEk store_fr load_fr triple_of_false own_ownPt
  mem₀_wf)

/-! ## The program -/

/-- The controls. Main creates `A` (`m0`) and `B` (`m1 a`), spawns the reader (`m2 a b`) and the
agent (`m3 a b d`, `d` the reader), arrives at `A` without waiting (`m4 a b d`), tests `A` until it
is through (`m5 a b d`), arrives at `B` (`m6 a b d`), joins the reader (`m7 a b d`) and finishes
(`m8 x`); the reader arrives at `B` (`r0 b`) and reads the cell (`r1 b`); the agent writes the cell
and makes the completion (`g0 a`), then finishes (`g1`). -/
inductive K where
  /-- main creates barrier `A` -/
  | m0
  /-- main creates barrier `B` -/
  | m1 (a : Tid)
  /-- main spawns the reader -/
  | m2 (a b : Tid)
  /-- main spawns the agent, the reader being `d` -/
  | m3 (a b d : Tid)
  /-- main arrives at `A` without waiting -/
  | m4 (a b d : Tid)
  /-- main tests the phase of `A` -/
  | m5 (a b d : Tid)
  /-- main arrives at `B`, handing the cell in -/
  | m6 (a b d : Tid)
  /-- main joins the reader -/
  | m7 (a b d : Tid)
  /-- main finishes with `x` -/
  | m8 (x : Nat)
  /-- the reader arrives at `B` -/
  | r0 (b : Tid)
  /-- the reader reads the cell and finishes -/
  | r1 (b : Tid)
  /-- the agent writes the cell and makes the completion at `A` -/
  | g0 (a : Tid)
  /-- the agent finishes -/
  | g1

/-- One step of a thread. Main's arrival at `A` raises the pending count by 1 and does not wait;
its test of phase 0 of `A` resumes at `m6` on a true answer and at `m5` again on a false one. -/
def step : Tid → K → SemM TErr TM Nat (Next TM TM K Nat)
  | _, .m0 => pure (.block (.bar (.new 1 false (fun a => .m1 a) false)))
  | _, .m1 a => pure (.block (.bar (.new 2 false (fun b => .m2 a b) false)))
  | _, .m2 a b => pure (.spawn (.r0 b) mem₀ (fun d => .m3 a b d) .sync)
  | _, .m3 a b d => pure (.spawn (.g0 a) mem₀ (fun _ => .m4 a b d) .sync)
  | _, .m4 a b d => pure (.block (.bar (.arrive a [] (.m5 a b d)
      { kd := .sync, tx := 1, wait := false })))
  | _, .m5 a b d => pure (.block (.bar (.test a (.phase 0)
      (fun t => if t then .m6 a b d else .m5 a b d))))
  | _, .m6 a b d => pure (.block (.bar (.arrive b [] (.m7 a b d))))
  | _, .m7 _ _ d => pure (.block (.join d .m8))
  | _, .m8 x => pure (.done x)
  | _, .r0 b => pure (.block (.bar (.arrive b [] (.r1 b))))
  | _, .r1 _ => acc (.load (0, 0)) >>= fun x => pure (.done x)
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

/-- **Barrier `A`**: one slot, one phase, not strict, one completion right. The member hands in
nothing with its arrival and raises the pending count by 1; the right lowers it by 1 and hands in
cell `(0,0)` holding 1, which the member takes out. -/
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

/-- **Barrier `B`**: two slots, one phase, not strict. Slot `0` (main) hands in cell `(0,0)`
holding 1, slot `1` (the reader) takes it out. -/
def protoB : BarProtocol Nat (Nat × Nat) Nat Nat where
  slots := 2
  phases := 1
  level _ := 0
  strict := false
  key _ := []
  pre _ s := if s = 0 then cl 1 else emp
  post _ s := if s = 1 then cl 1 else emp
  phase_rule _ _ r h := by
    have e1 : List.range 2 = [0, 1] := rfl
    rw [e1] at h ⊢
    simp only [sepAll, sep_emp, ite_true, show (1 : Nat) ≠ 0 from by decide,
      show (0 : Nat) ≠ 1 from by decide, ite_false, emp_sep] at h ⊢
    exact h

/-! ## The specification -/

/-- The threads' roles. -/
inductive Role where
  /-- the main thread -/
  | main
  /-- the reader, a member of `B` -/
  | reader
  /-- the agent, which holds the completion right of `A` -/
  | agent

/-- A view of the barriers. -/
abbrev BV := BarView Nat (Nat × Nat) Nat Nat

/-- A view with no slot. -/
def NoSlot (V : BV) : Prop := ∀ b s, V b s = none

/-- Main's view after creating `A`: its slot and its right, at phase 0. -/
def vA (a : Tid) : BV := fun b' s => if b' = a ∧ s < 2 then some (protoA, 0) else none

/-- **Main's view** once both barriers exist: slot `0` of `A` at entry `ea` and its right (entry
`1`) at phase 0 if `ra`; slot `0` of `B` at entry `eb` and slot `1` of `B` at phase 0 if `rb`. -/
def mv (a b : Tid) (ea : Nat) (ra : Bool) (eb : Nat) (rb : Bool) : BV := fun b' s =>
  if b' = a then
    (if s = 0 then some (protoA, ea) else if s = 1 ∧ ra = true then some (protoA, 0) else none)
  else if b' = b then
    (if s = 0 then some (protoB, eb) else if s = 1 ∧ rb = true then some (protoB, 0) else none)
  else none

/-- The reader's view: slot `1` of `B`, at entry `n`. -/
def vR (b : Tid) (n : Nat) : BV := BarView.empty.set b 1 (some (protoB, n))

/-- The agent's view: the right of `A` (entry `1`), at phase 0. -/
def vG (a : Tid) : BV := BarView.empty.set a 1 (some (protoA, 0))

/-- What a thread owns and knows at a control. Main: the cell until it passes it to the agent;
nothing while it arrives at `A` and polls; the cell holding 1 after the true answer; nothing after
its arrival at `B`; the cell holding 1 again after the join, with the reader's result 1. The
reader: nothing, then the cell holding 1. The agent: the right and the cell, then nothing. -/
def IvR : Role → Perms Role → BV → K → MP
  | .main, _, V, .m0 => fun r => NoSlot V ∧ anyc r
  | .main, _, V, .m1 a => fun r => V = vA a ∧ anyc r
  | .main, _, V, .m2 a b => fun r => (a ≠ b ∧ V = mv a b 0 true 0 true) ∧ anyc r
  | .main, P, V, .m3 a b d => fun r =>
      (a ≠ b ∧ V = mv a b 0 true 0 false ∧ P d = some .reader) ∧ anyc r
  | .main, P, V, .m4 a b d => fun r =>
      (a ≠ b ∧ V = mv a b 0 false 0 false ∧ P d = some .reader) ∧ emp r
  | .main, P, V, .m5 a b d => fun r =>
      (a ≠ b ∧ V = mv a b 3 false 0 false ∧ P d = some .reader) ∧ emp r
  | .main, P, V, .m6 a b d => fun r =>
      (a ≠ b ∧ V = mv a b 1 false 0 false ∧ P d = some .reader) ∧ cl 1 r
  | .main, P, V, .m7 a b d => fun r =>
      (a ≠ b ∧ V = mv a b 1 false 1 false ∧ P d = some .reader) ∧ emp r
  | .main, _, V, .m8 x => fun r => (V.Idle ∧ x = 1) ∧ cl 1 r
  | .reader, _, V, .r0 b => fun r => V = vR b 0 ∧ emp r
  | .reader, _, V, .r1 b => fun r => V = vR b 1 ∧ cl 1 r
  | .agent, _, V, .g0 a => fun r => V = vG a ∧ anyc r
  | .agent, _, V, .g1 => fun r => NoSlot V ∧ emp r
  | _, _, _, _ => fun _ => False

/-- The threads' assertions: `IvR`, reading no memory. -/
def Iv (_ : Tid) (x : Role) (P : Perms Role) (V : BV) (c : K) : SA := fun _ _ _ => IvR x P V c

/-- Main and the reader finish with 1 and the cell holding it; the agent with nothing. -/
def PoR : Role → Nat → MP
  | .main, x => fun r => x = 1 ∧ cl 1 r
  | .reader, x => fun r => x = 1 ∧ cl 1 r
  | .agent, _ => emp

/-- The threads' postconditions: `PoR`, reading no memory. -/
def Po (_ : Tid) (x : Role) (r : Nat) : SA := fun _ _ _ => PoR x r

/-- The waits, owning nothing: main for phase 0 of `A` (the true answer of its test, with its slot
moved on) and of `B`, and for the reader's end; the reader for phase 0 of `B`. -/
def WtP : Role → Perms Role → BV → Wait TM K Nat → Prop
  | .main, P, V, .bar (.phase a' n (.m6 a b d)) =>
      n = 0 ∧ a' = a ∧ a ≠ b ∧ V = mv a b 1 false 0 false ∧ P d = some .reader
  | .main, P, V, .bar (.phase b' n (.m7 a b d)) =>
      n = 0 ∧ b' = b ∧ a ≠ b ∧ V = mv a b 1 false 1 false ∧ P d = some .reader
  | .main, P, V, .join d f => f = .m8 ∧ V.Idle ∧ P d = some .reader
  | .reader, _, V, .bar (.phase b' n (.r1 b)) => n = 0 ∧ b' = b ∧ V = vR b 1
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

/-- A view with no slot has every slot's phases over. -/
theorem idle_of {V : BV} (h : NoSlot V) : V.Idle := fun _ _ _ _ h' => by rw [h] at h'; cases h'

/-- Main's view after both phases has every slot's phases over. -/
theorem mv_idle (a b : Tid) : (mv a b 1 false 1 false).Idle := by
  intro b' s π n h
  simp only [mv] at h
  split at h
  · split at h
    · cases h; decide
    · simp at h
  · split at h
    · split at h
      · cases h; decide
      · simp at h
    · cases h

/-- Setting slot `0` of `A` in main's view. -/
theorem mv_set_a {a b : Tid} (hab : a ≠ b) (ea ea' : Nat) (eb : Nat) :
    (mv a b ea false eb false).set a 0 (some (protoA, ea')) = mv a b ea' false eb false := by
  funext b' s
  by_cases h1 : b' = a
  · subst h1; by_cases h2 : s = 0 <;> simp [BarView.set, mv, h2]
  · simp [BarView.set, mv, h1]

/-- Setting slot `0` of `B` in main's view. -/
theorem mv_set_b {a b : Tid} (hab : a ≠ b) (ea : Nat) (eb eb' : Nat) :
    (mv a b ea false eb false).set b 0 (some (protoB, eb')) = mv a b ea false eb' false := by
  funext b' s
  by_cases h1 : b' = b
  · subst h1; by_cases h2 : s = 0 <;> simp [BarView.set, mv, h2, Ne.symm hab]
  · simp [BarView.set, mv, h1]

/-- Main's view after the creation of `B`. -/
theorem vA_add {a b : Tid} (hb : ∀ s, vA a b s = none) :
    a ≠ b ∧ (vA a).add b protoB = mv a b 0 true 0 true := by
  have hab : a ≠ b := by
    rintro rfl; have := hb 0; simp [vA] at this
  refine ⟨hab, ?_⟩
  funext b' s
  by_cases h1 : b' = b
  · subst h1
    have h2 : protoB.slots + protoB.rights = 2 := rfl
    have h3 : protoB.observers = 0 := rfl
    simp only [BarView.add, ite_true, mv, Ne.symm hab, ite_false, h2, h3, Nat.not_lt_zero,
      false_and]
    rcases Nat.lt_or_ge s 2 with h | h
    · rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp
    · simp [show ¬ s < 2 by omega, show s ≠ 0 by omega, show s ≠ 1 by omega]
  · simp only [BarView.add, h1, ite_false, vA, mv]
    by_cases h3 : b' = a
    · subst h3
      rcases Nat.lt_or_ge s 2 with h | h
      · rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp
      · simp [show ¬ s < 2 by omega, show s ≠ 0 by omega, show s ≠ 1 by omega]
    · simp [h3]

/-- The reader's slot, passed at its spawn: part of main's view, which keeps the rest. -/
theorem pass_reader {a b : Tid} (hab : a ≠ b) :
    (vR b 0).Sub (mv a b 0 true 0 true) ∧
      (mv a b 0 true 0 true).without (vR b 0) = mv a b 0 true 0 false := by
  refine ⟨fun b' s y hy => ?_, ?_⟩
  · simp only [vR, BarView.set, BarView.empty] at hy
    split at hy
    · rename_i he; obtain ⟨rfl, rfl⟩ := he; cases hy; simp [mv, Ne.symm hab]
    · cases hy
  · funext b' s
    by_cases h : b' = b ∧ s = 1
    · obtain ⟨rfl, rfl⟩ := h; simp [BarView.without, vR, BarView.set, mv, Ne.symm hab]
    · simp only [BarView.without, vR, BarView.set, BarView.empty, h, ite_false, Option.isSome_none,
        Bool.false_eq_true]
      simp only [mv]
      by_cases h1 : b' = a
      · simp [h1]
      · by_cases h2 : b' = b
        · subst h2; have : s ≠ 1 := fun e => h ⟨rfl, e⟩; simp [h1, this]
        · simp [h1, h2]

/-- The agent's right, passed at its spawn: part of main's view, which keeps the rest. -/
theorem pass_agent {a b : Tid} (hab : a ≠ b) :
    (vG a).Sub (mv a b 0 true 0 false) ∧
      (mv a b 0 true 0 false).without (vG a) = mv a b 0 false 0 false := by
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
    (mv a b 1 false 0 false).LevelOk b 0 (protoB.level 0) := by
  intro b' s' π' n' hne h hn
  simp only [mv] at h
  split at h
  · split at h
    · cases h; exact absurd hn (by decide)
    · simp at h
  · split at h
    · rename_i h2; subst h2
      split at h
      · rename_i h3; exact absurd ⟨rfl, h3⟩ hne
      · simp at h
    · cases h

/-- The reader's view is its slot of `B` alone: the level rule holds, its phases are over at 1, and
its arrival moves it on. -/
theorem vR_facts (b : Tid) :
    (vR b 0).LevelOk b 1 (protoB.level 0) ∧ (vR b 1).Idle ∧
      (vR b 0).arriveSet protoB b 1 0 = vR b 1 := by
  refine ⟨fun b' s' π' n' hne h _ => ?_, fun b' s π n h => ?_, ?_⟩
  · simp only [vR, BarView.set, BarView.empty] at h
    split at h
    · rename_i he; exact absurd he hne
    · cases h
  · simp only [vR, BarView.set, BarView.empty] at h
    split at h
    · cases h; decide
    · cases h
  · rw [BarView.arriveSet_eq_set rfl]
    funext b' s; by_cases h : b' = b ∧ s = 1 <;> simp [vR, BarView.set, h]

/-- The agent's completion leaves it no slot. -/
theorem vG_spend (a : Tid) : NoSlot ((vG a).set a 1 none) := by
  intro b' s'
  by_cases he : b' = a ∧ s' = 1
  · simp [BarView.set, he]
  · simp [BarView.set, vG, BarView.empty, he]

/-- What main hands in with its arrival at `B`: the cell. -/
theorem hand0 {r : Res Nat (Nat × Nat) Nat Nat} (h : cl 1 r) : protoB.handIn .sync 0 0 r := h

/-- What the reader hands in with its arrival at `B`: nothing. -/
theorem hand1 {r : Res Nat (Nat × Nat) Nat Nat} (h : emp r) : protoB.handIn .sync 0 1 r := h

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

/-- **The reader's read**: it loads 1 from the cell it took out of `B` and finishes with it. -/
theorem triple_r1 (i : Tid) (P : Perms Role) (V : BV) (b : Tid) :
    LTriple L (prog.step i (.r1 b)) (Iv i .reader P V (.r1 b))
      (barNextAssn Iv Po Wt' (fun _ _ _ W => W = BarView.empty) L i .reader P V) (QEk i)
      (fun _ => True) := by
  by_cases hf : V = vR b 1
  · subst hf
    show LTriple L (_ >>= _) _ _ _ _
    refine LTriple.bind (Q := fun x _ _ _ r => x = 1 ∧ (cl 1 ∗ emp) r)
      ((load_fr (0, 0) 1 emp _ _).conseq (fun _ _ _ r h => by rw [sep_emp]; exact h.2)
        (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)) fun x => ?_
    refine tpure _ fun _ _ _ r ⟨hx, hr⟩ => ⟨(vR_facts b).2.1, hx, ?_⟩
    rw [sep_emp] at hr; exact hr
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
      refine triple_pure i _ P V _ _ rfl fun _ _ _ _ ⟨hV, hr⟩ =>
        ⟨trivial, fun a _ => ⟨protoA, rfl, rfl, ?_, hr⟩⟩
      funext b' s
      have h2 : protoA.slots + protoA.rights = 2 := rfl
      have h3 : protoA.observers = 0 := rfl
      by_cases hb : b' = a
      · subst hb; simp [BarView.add, vA, h2, h3]
      · simp [BarView.add, vA, hb, hV b' s]
    case main.m1 a =>
      exact triple_pure i _ P V _ _ rfl fun _ _ _ _ ⟨hV, hr⟩ =>
        ⟨trivial, fun b hb => ⟨protoB, rfl, rfl,
          ⟨(vA_add (by rw [← hV]; exact hb)).1,
            by rw [hV]; exact (vA_add (by rw [← hV]; exact hb)).2⟩, hr⟩⟩
    case main.m2 a b =>
      -- the reader gets slot `1` of `B` and nothing else
      refine triple_pure i _ P V _ _ rfl fun _ _ _ r ⟨⟨hab, hV⟩, hr⟩ n _ _ _ =>
        ⟨.reader, Perms.empty, vR b 0, Perms.empty_sub _, by rw [hV]; exact (pass_reader hab).1,
          r, Res.emp, join_emp r,
          ⟨⟨hab, by rw [hV, (pass_reader hab).2], by simp⟩, hr⟩, ⟨rfl, rfl⟩⟩
    case main.m3 a b d =>
      -- the agent gets the right of `A` and the cell
      refine triple_pure i _ P V _ _ rfl fun _ _ _ r ⟨⟨hab, hV, hd⟩, hr⟩ n _ hn hPn =>
        ⟨.agent, Perms.empty, vG a, Perms.empty_sub _, by rw [hV]; exact (pass_agent hab).1,
          Res.emp, r, (join_emp r).comm,
          ⟨⟨hab, by rw [hV, (pass_agent hab).2], ?_⟩, rfl⟩, ⟨rfl, hr⟩⟩
      have hdn : d ≠ n := fun e => by rw [e, hPn] at hd; cases hd
      simp [Perms.add, Perms.without, Perms.empty, hdn, hd]
    case main.m4 a b d =>
      -- the arrival at `A` that does not wait: the slot is pending at phase 0
      exact triple_pure i _ P V _ _ rfl fun _ _ _ r ⟨⟨hab, hV, hd⟩, hr⟩ =>
        ⟨trivial, rfl, 0, protoA, 0, by rw [hV]; simp [mv], Nat.one_pos, Nat.one_pos,
          fun h => absurd h (by decide), rfl,
          BarProtocol.arrAsks_of_plain _ _ _ _ _ rfl rfl rfl,
          BarView.empty, BarView.empty_sub _, BarView.empty_carried _, rfl,
          Res.emp, r, (join_emp r).comm, rfl,
          ⟨hab, by rw [hV]; exact mv_set_a hab 0 3 0, hd⟩, hr⟩
    case main.m5 a b d =>
      -- the test of phase 0 of `A`: false, it polls again; true, it leaves the phase
      exact triple_pure i _ P V _ _ rfl fun _ _ _ r ⟨⟨hab, hV, hd⟩, hr⟩ =>
        ⟨trivial, .inl ⟨0, protoA, 0, by rw [hV]; simp [mv, protoA], rfl, ⟨⟨hab, hV, hd⟩, hr⟩,
          ⟨rfl, rfl, hab,
            by
              rw [hV, BarView.arriveSet_last (π := protoA) (n := 0) (Nat.le_refl _)]
              exact mv_set_a hab 3 1 0, hd⟩, hr⟩⟩
    case main.m6 a b d =>
      -- the arrival at `B`, handing the cell in
      exact triple_pure i _ P V _ _ rfl fun _ _ _ r ⟨⟨hab, hV, hd⟩, hr⟩ =>
        ⟨trivial, rfl, 0, protoB, 0, by rw [hV]; simp [mv, Ne.symm hab], by decide, Nat.one_pos,
          fun h => absurd h (by decide), by rw [hV]; exact mv_level hab, rfl,
          rfl, BarProtocol.arrAsks_of_plain _ _ _ _ _ rfl rfl rfl,
          BarView.empty, BarView.empty_sub _, BarView.empty_carried _, rfl,
          r, Res.emp, join_emp r, hand0 hr,
          ⟨⟨rfl, rfl, hab, by rw [hV, BarView.arriveSet_eq_set rfl]; exact mv_set_b hab 1 0 1, hd⟩,
            rfl⟩⟩
    case main.m7 a b d =>
      -- the join of the reader, every slot's phases over
      exact triple_pure i _ P V _ _ rfl fun _ _ _ r ⟨⟨_, hV, hd⟩, hr⟩ =>
        ⟨by rw [hV]; exact mv_idle a b, ⟨_, hd⟩, ⟨rfl, by rw [hV]; exact mv_idle a b, hd⟩, hr⟩
    case main.m8 x =>
      exact triple_pure i _ P V _ _ rfl fun _ _ _ _ ⟨⟨hV, hx⟩, hr⟩ => ⟨hV, hx, hr⟩
    case reader.r0 b =>
      exact triple_pure i _ P V _ _ rfl fun _ _ _ r ⟨hV, hr⟩ =>
        ⟨trivial, rfl, 1, protoB, 0, by rw [hV]; simp [vR, BarView.set], Nat.one_lt_two,
          Nat.one_pos, fun h => absurd h (by decide), by rw [hV]; exact (vR_facts b).1, rfl,
          rfl, BarProtocol.arrAsks_of_plain _ _ _ _ _ rfl rfl rfl,
          BarView.empty, BarView.empty_sub _, BarView.empty_carried _, rfl,
          Res.emp, r, (join_emp r).comm, hand1 rfl,
          ⟨⟨rfl, rfl, by rw [hV]; exact (vR_facts b).2.2⟩, hr⟩⟩
    case reader.r1 b => exact triple_r1 i P V b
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
      exact ⟨⟨hI, hp.1⟩, hp.2⟩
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
      | m6 a b' r =>
        obtain ⟨rfl, rfl, hab, rfl, hP⟩ := hw
        simp only [mv, ite_true] at hv
        split at hv
        · cases hv; exact ⟨⟨hab, rfl, hP⟩, hd⟩
        · split at hv
          · rename_i h; exact absurd h.2 (by decide)
          · cases hv
      | m7 a b' r =>
        obtain ⟨rfl, rfl, hab, rfl, hP⟩ := hw
        simp only [mv, Ne.symm hab, ite_true, ite_false] at hv
        split at hv
        · rename_i h0; subst h0; cases hv; exact ⟨⟨hab, rfl, hP⟩, hd⟩
        · split at hv
          · rename_i h; exact absurd h.2 (by decide)
          · cases hv
      | _ => exact hw.elim
    | reader =>
      cases c with
      | r1 b' =>
        obtain ⟨rfl, rfl, rfl⟩ := hw
        simp only [vR, BarView.set, BarView.empty] at hv
        split at hv
        · rename_i h; obtain ⟨-, rfl⟩ := h; cases hv; exact ⟨rfl, hd⟩
        · cases hv
      | _ => exact hw.elim
    | agent => exact hw.elim

/-- **The specification** in the barrier logic. -/
def spec : BarPSpec prog Role specB.carry := specB.toBarPSpec

/-! ## Every schedule: the value the agent wrote, and no fault -/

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

/-- **Main finishes with 1, the value the agent wrote and the reader read**, and cell `(0,0)` holds
it, in every interleaving: the agent's completion handed the cell to `A`, main's poll took it out
when its test found the phase completed, `B` passed it to the reader, and main's join took it with
the reader's result. -/
theorem main_result (po : POrc) {l : List (Ev Nat Unit)} {k : Cfg TM TM Nat K Nat}
    (hr : Reach prog po k₀ l k) {th : Thr TM TM Nat K Nat} {x : Nat}
    (hth : k.get .root = some th) (hd : th.status = .done x) (hj : th.joined = false) :
    x = 1 ∧ TM.cell k.mem (0, 0) = some 1 := by
  obtain ⟨y, hy, hown⟩ := spec.adequacy_done (start_inv po) hr hth hd hj
  obtain rfl : y = .main := hy (by decide)
  obtain ⟨b, c, hjn, hx, hb⟩ := hown
  exact ⟨hx, Res.cell_of_join hjn hb.1⟩

/-- **No barrier fault, `stuck` included**, in every interleaving: main's slot of `A`, pending
after its arrival, has arrived, so nothing waits on it; `B`'s phase waits on main, which polls
until the agent's completion. -/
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

end FVM.Tests.Concurrency.PoolLogic.TxPoll
