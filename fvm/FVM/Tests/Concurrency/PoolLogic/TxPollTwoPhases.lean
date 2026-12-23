import FVM.Tests.Concurrency.PoolLogic.Logic
import FVM.Libraries.Concurrency.PoolLogic.PhaseRule

/-!
# Tests of `FVM.Libraries.Concurrency.PoolLogic.PhaseRule`: arrivals that do not wait, two rounds

The program, over the memory layer's toy (block 0 of four cells):

* **main** creates barrier `A` (one member, two phases, one completion right per phase, `protoA`),
  which gives it the member's slot and the right of phase 0; then, in rounds `r = 0, 1`, it spawns
  an agent with a spawn that orders (`sync`), passing it the right of phase `r` and cell `(0,0)`,
  arrives at `A` at phase `r` raising its pending count by 1 **without waiting**, and tests phase
  `r` of `A` until the answer is true (a loop); after round 1 it reads the cell and finishes with
  what it read;
* **the agent of round `r`** writes `r + 1` into cell `(0,0)`, then spends its right: a completion
  that lowers the pending count of `A` by 1 and hands the cell to `A`; then it finishes. No thread
  joins it.

Main's slot of `A` is pending at phase 0 after its first arrival (its entry `protoA.phases + 2`,
`BarSlot.entry`), a phase before the last: the right of phase 1 the slot owns is not issued at that
arrival but lent (`BarProtocol.lent`). The true answer of the test is the slot's leave: it hands
main `A`'s `post 0 0`, the cell holding 1, and issues it the right of phase 1
(`BarView.arriveSet`), which main passes to the second agent. The second round ends at the last
phase, where the test issues nothing.

Proved with the barrier logic (`BarPSpec`), under every schedule: main finishes with 2, the value
the second agent wrote, and cell `(0,0)` holds it (`main_result`); no barrier fault, `stuck`
included (`no_bar_fault`); no join fault (`no_join_fault`, `run_ok`).
-/

namespace FVM.Tests.Concurrency.PoolLogic.TxPollTwoPhases

open Lean.Order Std.WP
open FVM FVM.SemM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy
  FVM.Tests.Core.Memory.Bridge MemModel MProp
open FVM.Tests.Concurrency.Pool.Toy (mem₀ acc)
open FVM.Tests.Concurrency.PoolLogic.Logic (L MP SA QEk store_fr load_fr triple_of_false own_ownPt
  mem₀_wf)

/-! ## The program -/

/-- The controls. Main creates `A` (`m0`); in round `r` it spawns the agent (`m1 a r`), arrives at
`A` without waiting (`m2 a r`) and tests `A` until phase `r` is through (`m3 a r`); after round 1
it reads the cell and finishes (`m4 a`). The agent of round `r` writes the cell and makes the
completion (`g0 a r`), then finishes (`g1`). -/
inductive K where
  /-- main creates barrier `A` -/
  | m0
  /-- main spawns the agent of round `r` -/
  | m1 (a : Tid) (r : Nat)
  /-- main arrives at `A` at phase `r` without waiting -/
  | m2 (a : Tid) (r : Nat)
  /-- main tests phase `r` of `A` -/
  | m3 (a : Tid) (r : Nat)
  /-- main reads the cell and finishes -/
  | m4 (a : Tid)
  /-- the agent of round `r` writes the cell and makes the completion at `A` -/
  | g0 (a : Tid) (r : Nat)
  /-- the agent finishes -/
  | g1

/-- One step of a thread. Main's arrival at `A` raises the pending count by 1 and does not wait;
its test of phase `r` of `A` resumes, on a true answer, at the next round after round 0 and at the
read after round 1, and at the test again on a false one. -/
def step : Tid → K → SemM TErr TM Nat (Next TM TM K Nat)
  | _, .m0 => pure (.block (.bar (.new 1 false (fun a => .m1 a 0) false)))
  | _, .m1 a r => pure (.spawn (.g0 a r) mem₀ (fun _ => .m2 a r) .sync)
  | _, .m2 a r => pure (.block (.bar (.arrive a [] (.m3 a r)
      { kd := .sync, tx := 1, wait := false })))
  | _, .m3 a r => pure (.block (.bar (.test a (.phase r)
      (fun t => if t then (if r = 0 then .m1 a 1 else .m4 a) else .m3 a r))))
  | _, .m4 _ => acc (.load (0, 0)) >>= fun x => pure (.done x)
  | _, .g0 a r => acc (.store (0, 0) (r + 1)) >>= fun _ =>
      pure (.block (.bar (.arrive a [] .g1
        { kd := .sync, tx := -1, wait := false, arrives := false })))
  | _, .g1 => pure (.done 0)

/-- The program. -/
def prog : Prog TM TM TErr Nat K Nat Unit := { L := L, step, kind := TErr.kind }

/-! ## The protocol -/

/-- Cell `(0,0)` holding `x`, in full. -/
abbrev cl (x : Nat) : MP := cellPt (0, 0) Perm.full x

/-- Cell `(0,0)` at any value, in full. -/
def anyc : MP := fun r => ∃ x, cl x r

/-- **Barrier `A`**: one slot, two phases of levels 0 and 1, not strict, one completion right per
phase, owned by the slot. At phase `n` the member hands in nothing with its arrival and raises the
pending count by 1; the right lowers it by 1 and hands in cell `(0,0)` holding `n + 1`, which the
member takes out. -/
def protoA : BarProtocol Nat (Nat × Nat) Nat Nat where
  slots := 1
  phases := 2
  level n := n
  strict := false
  key _ := []
  pre n _ := cl (n + 1)
  post n _ := cl (n + 1)
  phase_rule _ _ _ h := h
  hand _ _ := emp
  up _ _ := 1
  rights := 1
  down _ _ := 1
  give n _ := cl (n + 1)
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

/-- The right of phase `r < 2` is at entry `r + 1`, after the slot. -/
theorem rIdx_r {r : Nat} (hr : r < 2) : protoA.rIdx r 0 = r + 1 := by
  obtain rfl | rfl : r = 0 ∨ r = 1 := (by omega)
  all_goals decide

/-- The rights phase 0's arrival would issue: the right of phase 1, at entry 2. -/
theorem issues0 (s : Nat) : protoA.issues 0 0 s = true ↔ s = 2 := by
  rw [BarProtocol.issues_iff]
  constructor
  · rintro ⟨-, c, hc, -, rfl⟩
    obtain rfl : c = 0 := by have h1 : c < 1 := hc; omega
    decide
  · rintro rfl; exact ⟨by decide, 0, Nat.one_pos, rfl, by decide⟩

/-! ## The specification -/

/-- The threads' roles. -/
inductive Role where
  /-- the main thread -/
  | main
  /-- an agent, which holds a completion right of `A` -/
  | agent

/-- A view of the barriers. -/
abbrev BV := BarView Nat (Nat × Nat) Nat Nat

/-- A view with no slot. -/
def NoSlot (V : BV) : Prop := ∀ b s, V b s = none

/-- **Main's view** of `A`: its slot at entry `e` and, if `rt`, the right of phase `m` at phase `m`
(at entry `m + 1`, `rIdx_r`). -/
def mv (a : Tid) (e : Nat) (rt : Bool) (m : Nat) : BV := fun b s =>
  if b = a then
    (if s = 0 then some (protoA, e) else if s = m + 1 ∧ rt = true then some (protoA, m) else none)
  else none

/-- The agent's view: the right of phase `r` of `A`, at phase `r`. -/
def vG (a : Tid) (r : Nat) : BV := BarView.empty.set a (r + 1) (some (protoA, r))

/-- What a thread owns and knows at a control. Main: the cell (at any value, `anyc`) until it
passes it to the agent of the round; nothing while it arrives at `A` and polls; the cell again
from the true answer of round 0, and holding 2 from that of round 1. The agent: its right and the
cell, then nothing. -/
def IvR : Role → BV → K → MP
  | .main, V, .m0 => fun r => NoSlot V ∧ anyc r
  | .main, V, .m1 a n => fun r => (n < 2 ∧ V = mv a n true n) ∧ anyc r
  | .main, V, .m2 a n => fun r => (n < 2 ∧ V = mv a n false n) ∧ emp r
  | .main, V, .m3 a n => fun r => (n < 2 ∧ V = mv a (4 + n) false n) ∧ emp r
  | .main, V, .m4 a => fun r => V = mv a 2 false 1 ∧ cl 2 r
  | .agent, V, .g0 a n => fun r => (n < 2 ∧ V = vG a n) ∧ anyc r
  | .agent, V, .g1 => fun r => NoSlot V ∧ emp r
  | _, _, _ => fun _ => False

/-- The threads' assertions: `IvR`, reading no memory. -/
def Iv (_ : Tid) (x : Role) (_ : Perms Role) (V : BV) (c : K) : SA := fun _ _ _ => IvR x V c

/-- Main finishes with 2 and the cell holding it; an agent with nothing. -/
def PoR : Role → Nat → MP
  | .main, x => fun r => x = 2 ∧ cl 2 r
  | .agent, _ => emp

/-- The threads' postconditions: `PoR`, reading no memory. -/
def Po (_ : Tid) (x : Role) (r : Nat) : SA := fun _ _ _ => PoR x r

/-- The waits, owning nothing: main's for phase 0 of `A` (the true answer of its first test, its
slot moved on and the right of phase 1 issued) and for phase 1 (that of its second test). -/
def WtP : Role → BV → Wait TM K Nat → Prop
  | .main, V, .bar (.phase a' n (.m1 a r)) => n = 0 ∧ a' = a ∧ r = 1 ∧ V = mv a 1 true 1
  | .main, V, .bar (.phase a' n (.m4 a)) => n = 1 ∧ a' = a ∧ V = mv a 2 false 1
  | _, _, _ => False

/-- The threads' assertions when blocked, owning nothing. -/
def Wt' (_ : Tid) (x : Role) (_ : Perms Role) (V : BV) (w : Wait TM K Nat) : SA :=
  fun _ _ _ r => WtP x V w ∧ emp r

/-- No shared resource. -/
def S0 : TM → MP := fun _ => emp

/-- With no shared resource, an assertion is unchanged. -/
theorem withS_S0 (L' : Lens TM TM) (P : SA) : withS L' S0 P = P := by
  funext o s h; simp only [withS, S0, emp_sep]

/-! ## The views -/

/-- A view with no slot has every slot's phases over. -/
theorem idle_of {V : BV} (h : NoSlot V) : V.Idle := fun _ _ _ _ h' => by rw [h] at h'; cases h'

/-- Main's view after both rounds has every slot's phases over. -/
theorem mv_idle (a : Tid) : (mv a 2 false 1).Idle := by
  intro b' s π n h
  simp only [mv] at h
  split at h
  · split at h
    · cases h; decide
    · simp at h
  · cases h

/-- Every entry of main's view is of barrier `A`. -/
theorem mv_proto {a b : Tid} {e : Nat} {rt : Bool} {m s k : Nat}
    {π : BarProtocol Nat (Nat × Nat) Nat Nat} (h : mv a e rt m b s = some (π, k)) : π = protoA := by
  simp only [mv] at h
  split at h
  · split at h
    · cases h; rfl
    · split at h
      · cases h; rfl
      · cases h
  · cases h

/-- Moving main's slot of `A` on, without a right. -/
theorem mv_set0 (a : Tid) (e e' m : Nat) :
    (mv a e false m).set a 0 (some (protoA, e')) = mv a e' false m := by
  funext b' s
  by_cases h1 : b' = a
  · subst h1; by_cases h2 : s = 0 <;> simp [BarView.set, mv, h2]
  · simp [BarView.set, mv, h1]

/-- Main's view after the creation of `A`: its slot and the right of phase 0. -/
theorem add_A {V : BV} (hV : NoSlot V) (a : Tid) : V.add a protoA = mv a 0 true 0 := by
  funext b' s
  by_cases hb : b' = a
  · subst hb
    have h2 : protoA.slots + protoA.rights = 2 := rfl
    have h3 : protoA.observers = 0 := rfl
    rcases Nat.lt_or_ge s 2 with h | h
    · rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp [BarView.add, mv, h2]
    · simp [BarView.add, mv, h2, h3, show ¬ s < 2 by omega, show s ≠ 0 by omega,
        show s ≠ 1 by omega]
  · simp [BarView.add, mv, hb, hV b' s]

/-- **The true answer of the first test**: main's slot moves on to phase 1 and the right of phase 1
it owns is issued to it. -/
theorem arrive0 (a : Tid) : (mv a 4 false 0).arriveSet protoA a 0 0 = mv a 1 true 1 := by
  funext b' s
  rw [BarView.arriveSet_apply]
  by_cases hb : b' = a
  · subst hb
    by_cases h2 : s = 2
    · subst h2; simp [mv, (issues0 2).2 rfl]
    · have hi : protoA.issues 0 0 s = false := by
        cases h : protoA.issues 0 0 s
        · rfl
        · exact absurd ((issues0 s).1 h) h2
      by_cases h0 : s = 0
      · subst h0; simp [mv]
      · simp [mv, hi, h0, h2]
  · simp [mv, hb]

/-- The agent's right, passed at its spawn: part of main's view, which keeps its slot. -/
theorem pass_agent (a : Tid) (r : Nat) :
    (vG a r).Sub (mv a r true r) ∧ (mv a r true r).without (vG a r) = mv a r false r := by
  refine ⟨fun b' s y hy => ?_, ?_⟩
  · simp only [vG, BarView.set, BarView.empty] at hy
    split at hy
    · rename_i he; obtain ⟨rfl, rfl⟩ := he; cases hy; simp [mv]
    · cases hy
  · funext b' s
    by_cases h : b' = a ∧ s = r + 1
    · obtain ⟨rfl, rfl⟩ := h; simp [BarView.without, vG, BarView.set, mv]
    · simp only [BarView.without, vG, BarView.set, BarView.empty, h, ite_false, Option.isSome_none,
        Bool.false_eq_true]
      simp only [mv]
      by_cases h1 : b' = a
      · subst h1; have : s ≠ r + 1 := fun e => h ⟨rfl, e⟩; simp [this]
      · simp [h1]

/-- The agent holds the right of its round. -/
theorem vG_right (a : Tid) {r : Nat} (hr : r < 2) :
    vG a r a (protoA.rIdx r 0) = some (protoA, r) := by
  rw [rIdx_r hr]; simp [vG, BarView.set]

/-- The agent's completion leaves it no slot. -/
theorem vG_spend (a : Tid) {r : Nat} (hr : r < 2) :
    NoSlot ((vG a r).set a (protoA.rIdx r 0) none) := by
  rw [rIdx_r hr]
  intro b' s'
  by_cases he : b' = a ∧ s' = r + 1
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
    (h : ∀ o s hi r, Iv i x P V c o s hi r →
      barNextAssn Iv Po Wt' (fun _ _ _ W => W = BarView.empty) L i x P V nx o s hi r) :
    LTriple L (prog.step i c) (Iv i x P V c)
      (barNextAssn Iv Po Wt' (fun _ _ _ W => W = BarView.empty) L i x P V) (QEk i)
      (fun _ => True) := by
  rw [hs]; exact tpure nx h

/-- **Main's read**: it loads 2 from the cell it took out of `A` and finishes with it. -/
theorem triple_m4 (i : Tid) (P : Perms Role) (V : BV) (a : Tid) :
    LTriple L (prog.step i (.m4 a)) (Iv i .main P V (.m4 a))
      (barNextAssn Iv Po Wt' (fun _ _ _ W => W = BarView.empty) L i .main P V) (QEk i)
      (fun _ => True) := by
  by_cases hf : V = mv a 2 false 1
  · subst hf
    show LTriple L (_ >>= _) _ _ _ _
    refine LTriple.bind (Q := fun x _ _ _ r => x = 2 ∧ (cl 2 ∗ emp) r)
      ((load_fr (0, 0) 2 emp _ _).conseq (fun _ _ _ r h => by rw [sep_emp]; exact h.2)
        (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)) fun x => ?_
    refine tpure _ fun _ _ _ r ⟨hx, hr⟩ => ⟨mv_idle a, hx, ?_⟩
    rw [sep_emp] at hr; exact hr
  · exact triple_of_false fun _ _ _ _ h => hf h.1

/-- **The agent's step**: it writes `r + 1` into the cell and spends the right it holds, a
completion lowering the pending count of `A` by 1 and handing the cell in; it holds no slot
after. -/
theorem triple_g0 (i : Tid) (P : Perms Role) (V : BV) (a : Tid) (r : Nat) :
    LTriple L (prog.step i (.g0 a r)) (Iv i .agent P V (.g0 a r))
      (barNextAssn Iv Po Wt' (fun _ _ _ W => W = BarView.empty) L i .agent P V) (QEk i)
      (fun _ => True) := by
  by_cases hf : r < 2 ∧ V = vG a r
  · obtain ⟨hr2, rfl⟩ := hf
    show LTriple L (_ >>= _) _ _ _ _
    refine LTriple.bind (Q := fun _ _ _ _ res => (cl (r + 1) ∗ emp) res)
      ((store_fr (0, 0) (r + 1) emp _ _).conseq (fun _ _ _ res h => ?_) (fun _ _ _ _ _ h => h)
        (fun _ _ _ _ h => h)) fun _ => ?_
    · obtain ⟨x, hx⟩ := h.2; exact ⟨x, by rw [sep_emp]; exact hx⟩
    · refine tpure _ fun _ _ _ res hres => ⟨trivial, rfl, 0, protoA, r, vG_right a hr2, Nat.one_pos,
        rfl, (fun _ h => by cases h), res, Res.emp, join_emp res, ?_, vG_spend a hr2, rfl⟩
      rw [sep_emp] at hres; exact hres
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
        ⟨trivial, fun a _ => ⟨protoA, rfl, rfl, ⟨by decide, add_A hV a⟩, hr⟩⟩
    case main.m1 a r =>
      -- the agent gets the right of phase `r` and the cell
      exact triple_pure i _ P V _ _ rfl fun _ _ _ res ⟨⟨hr2, hV⟩, hres⟩ _ _ _ _ =>
        ⟨.agent, Perms.empty, vG a r, Perms.empty_sub _, by rw [hV]; exact (pass_agent a r).1,
          Res.emp, res, (join_emp res).comm,
          ⟨⟨hr2, by rw [hV, (pass_agent a r).2]⟩, rfl⟩, ⟨⟨hr2, rfl⟩, hres⟩⟩
    case main.m2 a r =>
      -- the arrival at `A` that does not wait: the slot is pending at phase `r`
      exact triple_pure i _ P V _ _ rfl fun _ _ _ res ⟨⟨hr2, hV⟩, hres⟩ =>
        ⟨trivial, rfl, 0, protoA, r, by rw [hV]; simp [mv], Nat.one_pos, hr2,
          fun h => absurd h (by decide), rfl,
          BarProtocol.arrAsks_of_plain _ _ _ _ _ rfl rfl rfl,
          BarView.empty, BarView.empty_sub _, BarView.empty_carried _, rfl,
          Res.emp, res, (join_emp res).comm, rfl,
          ⟨hr2, by rw [hV]; exact mv_set0 a r (4 + r) r⟩, hres⟩
    case main.m3 a r =>
      -- the test of phase `r` of `A`: false, it polls again; true, it leaves the phase
      refine triple_pure i _ P V _ _ rfl fun _ _ _ res ⟨⟨hr2, hV⟩, hres⟩ => ?_
      obtain rfl | rfl : r = 0 ∨ r = 1 := (by omega)
      · exact ⟨trivial, .inl ⟨0, protoA, 0, by rw [hV]; simp [mv, protoA], rfl,
          ⟨⟨hr2, hV⟩, hres⟩, ⟨rfl, rfl, rfl, by rw [hV]; exact arrive0 a⟩, hres⟩⟩
      · exact ⟨trivial, .inl ⟨0, protoA, 1, by rw [hV]; simp [mv, protoA], rfl,
          ⟨⟨hr2, hV⟩, hres⟩, ⟨rfl, rfl, by
            rw [hV, BarView.arriveSet_last (π := protoA) (n := 1) (Nat.le_refl _)]
            exact mv_set0 a 5 2 1⟩, hres⟩⟩
    case main.m4 a => exact triple_m4 i P V a
    case agent.g0 a r => exact triple_g0 i P V a r
    case agent.g1 =>
      exact triple_pure i _ P V _ _ rfl fun _ _ _ _ ⟨hV, hr⟩ => ⟨idle_of hV, hr⟩
    all_goals exact triple_of_false fun _ _ _ _ h => h
  guar _ _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  stableInv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  stablePost _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  stableWt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  join _ x _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha := by
    cases x <;> exact sep_elim_left ha fun _ h => False.elim h.1
  wake _ x _ _ _ _ _ _ _ _ _ h := by cases x <;> exact False.elim h.1
  leave _ x _ _ _ _ c _ _ _ _ _ _ hv _ G hG _ ha := by
    obtain rfl : G = BarView.empty := hG
    rw [BarView.union_empty]
    obtain ⟨_, d, hj, ⟨hw, rfl⟩, hd⟩ := ha
    rw [Res.Join.emp_left_iff.1 hj]
    cases x with
    | main =>
      cases c with
      | m1 a r =>
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hw
        obtain rfl := mv_proto hv
        exact ⟨⟨by decide, rfl⟩, 1, hd⟩
      | m4 a =>
        obtain ⟨rfl, rfl, rfl⟩ := hw
        obtain rfl := mv_proto hv
        exact ⟨rfl, hd⟩
      | _ => exact hw.elim
    | agent => exact hw.elim

/-- **The specification** in the barrier logic. -/
def spec : BarPSpec prog Role specB.carry := specB.toBarPSpec

/-! ## Every schedule: the value the second agent wrote, and no fault -/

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

/-- **Main finishes with 2, the value the second agent wrote**, and cell `(0,0)` holds it, in
every interleaving: each agent's completion handed the cell to `A`, and main's poll took it out
when its test found the phase completed, the first time with the right of phase 1, which main
passed to the second agent. -/
theorem main_result (po : POrc) {l : List (Ev Nat Unit)} {k : Cfg TM TM Nat K Nat}
    (hr : Reach prog po k₀ l k) {th : Thr TM TM Nat K Nat} {x : Nat}
    (hth : k.get .root = some th) (hd : th.status = .done x) (hj : th.joined = false) :
    x = 2 ∧ TM.cell k.mem (0, 0) = some 2 := by
  obtain ⟨y, hy, hown⟩ := spec.adequacy_done (start_inv po) hr hth hd hj
  obtain rfl : y = .main := hy (by decide)
  obtain ⟨b, c, hjn, hx, hb⟩ := hown
  exact ⟨hx, Res.cell_of_join hjn hb.1⟩

/-- **No barrier fault, `stuck` included**, in every interleaving: main's slot of `A`, pending
after each arrival, has arrived, so nothing waits on it, and main polls until the agent's
completion; the right of phase 1 is issued to main only by the test that finds phase 0 completed,
so no thread spends it before phase 1 opens. -/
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

end FVM.Tests.Concurrency.PoolLogic.TxPollTwoPhases
