import FVM.Tests.Concurrency.PoolLogic.Logic
import FVM.Libraries.Concurrency.PoolLogic.PhaseRule

/-!
# Tests of `FVM.Libraries.Concurrency.PoolLogic.PhaseRule`: a completion with a bound on the count

`TxPool`'s program, but the child's completion names a bound on the pending count, `1`
(`ArrOpt.txBound`): the barrier faults (`BarFail.txRange`) when the count after it lies outside
`[-1, 1]`. The rule covers it
(`ArrOpt.Completes`) and asks the bound to be at least what the slots raise the count by together
(`BarProtocol.upSum`, here `1`): the child may complete before main arrives, the count then `-1`,
or after, the count then `0`; either lies within the bound (`BarOk.spend_txOut_false`).

The program, over the memory layer's toy (block 0 of four cells):

* **main** creates a barrier of one member, not strict, with one completion right (`proto`),
  spawns a child with a spawn that orders (`sync`), passing it the right and cell `(0,0)`,
  arrives at the barrier raising its pending count by 1 and waits for the phase, reads cell
  `(0,0)`, drops its slot, detaches the child and finishes with what it read;
* **the child** writes 1 into cell `(0,0)`, then spends the right: a completion, an operation on
  the pending count alone that lowers it by 1, within the bound `1`, and does not wait, handing
  the cell to the barrier; then it finishes.

Main passes the right on before it arrives: a right counts as a slot at phase 0 for the level rule
(`BarView.add`), so a thread holding it beside its slot could not wait at the phase.

The protocol (`proto`): one slot, one phase, one completion right. The member hands in nothing
with its arrival (`hand`) and raises the count by 1 (`up`); the right lowers it by 1 (`down`) and
hands in the cell holding 1 (`give`); the member's `pre` and `post` are that cell. The transaction
rule turns what the right hands in into the member's `pre`, and the phase rule is the identity.

Proved with the barrier logic (`BarPSpec`), under every schedule: main finishes with 1, the value
the child wrote, and cell `(0,0)` holds it (`main_result`); no barrier fault, `stuck` and
`txRange` included (`no_bar_fault`); no join fault (`no_join_fault`, `run_ok`). Two runs of the
scheduler end with 1 (`mainOut`).
-/

namespace FVM.Tests.Concurrency.PoolLogic.TxBound

open Lean.Order Std.WP
open FVM FVM.SemM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy
  FVM.Tests.Core.Memory.Bridge MemModel MProp
open FVM.Tests.Concurrency.Pool.Toy (mem₀ acc)
open FVM.Tests.Concurrency.PoolLogic.Logic (L MP SA QEk store_fr load_fr triple_of_false own_ownPt
  mem₀_wf)

/-! ## The program -/

/-- The controls. Main creates the barrier (`m0`), spawns the child (`m1 b`), arrives at `b`
(`m2 b a`, `a` the child), reads cell `(0,0)` and drops its slot (`m3 b a`), detaches the child
(`m4 a x`, `x` what it read) and finishes (`m5 x`); the child writes the cell and makes the
completion (`c0 b`), then finishes (`c1`). -/
inductive K where
  /-- main creates the barrier -/
  | m0
  /-- main spawns the child, for barrier `b` -/
  | m1 (b : Tid)
  /-- main arrives at `b`, the child being `a` -/
  | m2 (b a : Tid)
  /-- main reads cell `(0,0)` and drops its slot of `b` -/
  | m3 (b a : Tid)
  /-- main detaches the child `a`, having read `x` -/
  | m4 (a : Tid) (x : Nat)
  /-- main finishes with `x` -/
  | m5 (x : Nat)
  /-- the child writes cell `(0,0)` and makes the completion at `b` -/
  | c0 (b : Tid)
  /-- the child finishes -/
  | c1

/-- One step of a thread. Main's arrival raises the pending count by 1 (`tx := 1`) and waits; the
child's completion lowers it by 1 within the bound `1` and neither waits nor arrives. -/
def step : Tid → K → SemM TErr TM Nat (Next TM TM K Nat)
  | _, .m0 => pure (.block (.bar (.new 1 false (fun b => .m1 b) false)))
  | _, .m1 b => pure (.spawn (.c0 b) mem₀ (fun a => .m2 b a) .sync)
  | _, .m2 b a => pure (.block (.bar (.arrive b [] (.m3 b a) { kd := .sync, tx := 1 })))
  | _, .m3 b a => acc (.load (0, 0)) >>= fun x =>
      pure (.block (.bar (.drop b .unsync (.m4 a x))))
  | _, .m4 a x => pure (.block (.detach a (.m5 x)))
  | _, .m5 x => pure (.done x)
  | _, .c0 b => acc (.store (0, 0) 1) >>= fun _ =>
      pure (.block (.bar (.arrive b [] .c1
        { kd := .sync, tx := -1, wait := false, arrives := false, txBound := some 1 })))
  | _, .c1 => pure (.done 0)

/-- The child's completion is one the rule covers, its bound included (`ArrOpt.Completes`). -/
example : ({ kd := .sync, tx := -1, wait := false, arrives := false, txBound := some 1 } :
    ArrOpt).Completes := rfl

/-- The program. -/
def prog : Prog TM TM TErr Nat K Nat Unit := { L := L, step, kind := TErr.kind }

/-! ## The protocol -/

/-- Cell `(0,0)` holding `x`, in full. -/
abbrev cl (x : Nat) : MP := cellPt (0, 0) Perm.full x

/-- Cell `(0,0)` at any value, in full. -/
def anyc : MP := fun r => ∃ x, cl x r

/-- **The protocol**: one slot, one phase, not strict, one completion right. The member hands in
nothing with its arrival and raises the pending count by 1; the right lowers it by 1 and hands in
cell `(0,0)` holding 1, which the member takes out. -/
def proto : BarProtocol Nat (Nat × Nat) Nat Nat where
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

/-! ## The specification -/

/-- The threads' roles: main and the child. -/
inductive Role where
  /-- the main thread -/
  | main
  /-- the child, which holds the completion right -/
  | child

/-- A view of the barriers. -/
abbrev BV := BarView Nat (Nat × Nat) Nat Nat

/-- A view with no slot. -/
def NoSlot (V : BV) : Prop := ∀ b s, V b s = none

/-- A view holding the slot (`0`) and the right (`1`) of `b` at phase 0, and nothing else: the
creator's. -/
def Both (V : BV) (b : Tid) : Prop :=
  V b 0 = some (proto, 0) ∧ V b 1 = some (proto, 0) ∧ ∀ b' s, ¬ (b' = b ∧ s < 2) → V b' s = none

/-- A view holding entry `j` of `b` alone, at phase `n`. -/
def Solo (V : BV) (b : Tid) (j n : Nat) : Prop :=
  V b j = some (proto, n) ∧ ∀ b' s, ¬ (b' = b ∧ s = j) → V b' s = none

/-- What a thread owns and knows at a control. Main: no slot and the cell before the barrier; the
slot and the right while it spawns; the slot alone, the permission to join the child and nothing
else up to its arrival; the cell holding 1 after its leave, until it finishes with 1. The child:
the right alone and the cell, then nothing. -/
def IvR : Role → Perms Role → BV → K → MP
  | .main, _, V, .m0 => fun r => NoSlot V ∧ anyc r
  | .main, _, V, .m1 b => fun r => Both V b ∧ anyc r
  | .main, P, V, .m2 b a => fun r => (Solo V b 0 0 ∧ P a = some .child) ∧ emp r
  | .main, P, V, .m3 b a => fun r => (Solo V b 0 1 ∧ P a = some .child) ∧ cl 1 r
  | .main, P, V, .m4 a x => fun r => (NoSlot V ∧ P a = some .child ∧ x = 1) ∧ cl 1 r
  | .main, _, V, .m5 x => fun r => (NoSlot V ∧ x = 1) ∧ cl 1 r
  | .child, _, V, .c0 b => fun r => Solo V b 1 0 ∧ anyc r
  | .child, _, V, .c1 => fun r => NoSlot V ∧ emp r
  | _, _, _, _ => fun _ => False

/-- The threads' assertions: `IvR`, reading no memory. -/
def Iv (_ : Tid) (x : Role) (P : Perms Role) (V : BV) (c : K) : SA := fun _ _ _ => IvR x P V c

/-- Main finishes with 1 and the cell holding it; the child with nothing. -/
def PoR : Role → Nat → MP
  | .main, x => fun r => x = 1 ∧ cl 1 r
  | .child, _ => emp

/-- The threads' postconditions: `PoR`, reading no memory. -/
def Po (_ : Tid) (x : Role) (r : Nat) : SA := fun _ _ _ => PoR x r

/-- Main waits only for the phase, its slot moved on, to resume at its read; it owns nothing
there. -/
def WtP : Role → Perms Role → BV → Wait TM K Nat → Prop
  | .main, P, V, .bar (.phase b _ c) => ∃ a, c = .m3 b a ∧ Solo V b 0 1 ∧ P a = some .child
  | _, _, _, _ => False

/-- The threads' assertions when blocked, owning nothing. -/
def Wt' (_ : Tid) (x : Role) (P : Perms Role) (V : BV) (w : Wait TM K Nat) : SA :=
  fun _ _ _ r => WtP x P V w ∧ emp r

/-- No shared resource. -/
def S0 : TM → MP := fun _ => emp

/-- With no shared resource, an assertion is unchanged. -/
theorem withS_S0 (L' : Lens TM TM) (P : SA) : withS L' S0 P = P := by
  funext o s h; simp only [withS, S0, emp_sep]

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

/-- A view with no slot has every slot's phases over. -/
theorem idle_of {V : BV} (h : NoSlot V) : V.Idle := fun _ _ _ _ h' => by rw [h] at h'; cases h'

/-- An arrival with slot `0` of `b` alone, at phase 0: the level rule holds, and the slot is alone
at phase 1 after, the last phase's arrival issuing no right (`BarView.arriveSet_last`). -/
theorem arrive_ok {V : BV} {b : Tid} (hS : Solo V b 0 0) :
    V.LevelOk b 0 (proto.level 0) ∧ Solo (V.arriveSet proto b 0 0) b 0 1 := by
  rw [BarView.arriveSet_last (π := proto) (Nat.le_refl _)]
  exact ⟨(fun b' s' _ _ hne h' _ => by rw [hS.2 b' s' hne] at h'; cases h'),
    by simp [BarView.set], fun b' s' h => by simp [BarView.set, h, hS.2 b' s' h]⟩

/-- A drop of slot `0` of `b`, alone and its phase over: the request's conditions, and no slot
after. -/
theorem drop_ok {V : BV} {b : Tid} (hS : Solo V b 0 1) :
    V b 0 = some (proto, proto.phases) ∧ V.Only b 0 ∧ NoSlot (V.set b 0 none) := by
  refine ⟨hS.1, fun s' hne => hS.2 b s' fun h => hne h.2, fun b' s' => ?_⟩
  by_cases he : b' = b ∧ s' = 0
  · simp [BarView.set, he]
  · simp only [BarView.set, he, ite_false]; exact hS.2 b' s' he

/-- A completion with entry `j` of `b` alone: no slot after. -/
theorem spend_ok {V : BV} {b : Tid} {j : Nat} (hS : Solo V b j 0) : NoSlot (V.set b j none) := by
  intro b' s'
  by_cases he : b' = b ∧ s' = j
  · simp [BarView.set, he]
  · simp only [BarView.set, he, ite_false]; exact hS.2 b' s' he

/-- A step that is a `pure`, from what its precondition gives. -/
theorem triple_pure (i : Tid) (x : Role) (P : Perms Role) (V : BV) (c : K)
    (nx : Next TM TM K Nat) (hs : prog.step i c = pure nx)
    (h : ∀ o s hi r, Iv i x P V c o s hi r →
      barNextAssn Iv Po Wt' (fun _ _ _ W => W = BarView.empty) L i x P V nx o s hi r) :
    LTriple L (prog.step i c) (Iv i x P V c)
      (barNextAssn Iv Po Wt' (fun _ _ _ W => W = BarView.empty) L i x P V) (QEk i)
      (fun _ => True) := by
  rw [hs]; exact tpure nx h

/-- Main's step after its leave: it loads 1 from the cell and drops its slot, all its phases over,
keeping the cell. -/
theorem triple_m3 (i : Tid) (P : Perms Role) (V : BV) (b a : Tid) :
    LTriple L (prog.step i (.m3 b a)) (Iv i .main P V (.m3 b a))
      (barNextAssn Iv Po Wt' (fun _ _ _ W => W = BarView.empty) L i .main P V) (QEk i)
      (fun _ => True) := by
  by_cases hf : Solo V b 0 1 ∧ P a = some .child
  · obtain ⟨hS, ha⟩ := hf
    obtain ⟨h1, h2, h3⟩ := drop_ok hS
    show LTriple L (_ >>= _) _ _ _ _
    refine LTriple.bind (Q := fun x _ _ _ r => x = 1 ∧ (cl 1 ∗ emp) r)
      ((load_fr (0, 0) 1 emp _ _).conseq (fun _ _ _ r h => by rw [sep_emp]; exact h.2)
        (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)) fun x => ?_
    refine tpure _ fun _ _ _ r ⟨hx, hr⟩ => ⟨trivial, 0, proto, h1, rfl, h2, ⟨h3, ha, hx⟩, ?_⟩
    rw [sep_emp] at hr; exact hr
  · exact triple_of_false fun _ _ _ _ h => hf h.1

/-- **The child's step**: it writes 1 into the cell and spends the right it holds, a completion
lowering the pending count by 1 and handing the cell in; its bound, `1`, is what the member raises
the count by (`BarProtocol.upSum`); it holds no slot after. -/
theorem triple_c0 (i : Tid) (P : Perms Role) (V : BV) (b : Tid) :
    LTriple L (prog.step i (.c0 b)) (Iv i .child P V (.c0 b))
      (barNextAssn Iv Po Wt' (fun _ _ _ W => W = BarView.empty) L i .child P V) (QEk i)
      (fun _ => True) := by
  by_cases hf : Solo V b 1 0
  · show LTriple L (_ >>= _) _ _ _ _
    refine LTriple.bind (Q := fun _ _ _ _ r => (cl 1 ∗ emp) r)
      ((store_fr (0, 0) 1 emp _ _).conseq (fun _ _ _ r h => ?_) (fun _ _ _ _ _ h => h)
        (fun _ _ _ _ h => h)) fun _ => ?_
    · obtain ⟨x, hx⟩ := h.2; exact ⟨x, by rw [sep_emp]; exact hx⟩
    · refine tpure _ fun _ _ _ r hr => ⟨trivial, rfl, 0, proto, 0, hf.1, Nat.one_pos, rfl,
        fun _ h => by cases h; exact Nat.le_refl 1, r, Res.emp, join_emp r, ?_, spend_ok hf, rfl⟩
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
        ⟨trivial, fun b _ => ⟨proto, rfl, rfl, ⟨?_, ?_, fun b' s' hn => ?_⟩, hr⟩⟩
      · simp [BarView.add, proto]
      · simp [BarView.add, proto]
      · by_cases hb' : b' = b
        · subst hb'
          have : ¬ s' < 2 := fun h => hn ⟨rfl, h⟩
          simp [BarView.add, this, proto]
        · simp only [BarView.add, hb', ite_false]; exact hV b' s'
    case main.m1 b =>
      -- the child gets the right (entry 1) and the cell; main keeps the slot (entry 0)
      refine triple_pure i _ P V _ _ rfl fun _ _ _ r ⟨⟨h0, h1, ho⟩, hr⟩ n _ _ _ =>
        ⟨.child, Perms.empty, BarView.empty.set b 1 (some (proto, 0)), Perms.empty_sub _,
          fun b' s' y hy => ?_, Res.emp, r, (join_emp r).comm,
          ⟨⟨⟨?_, fun b' s' hn => ?_⟩, Perms.add_self _ _ _⟩, rfl⟩,
          ⟨⟨by simp [BarView.set], fun b' s' h => by simp [BarView.set, BarView.empty, h]⟩, hr⟩⟩
      · simp only [BarView.set, BarView.empty] at hy
        split at hy
        · rename_i he; obtain ⟨rfl, rfl⟩ := he; cases hy; exact h1
        · cases hy
      · simp [BarView.without, BarView.set, BarView.empty, h0]
      · by_cases he : b' = b ∧ s' = 1
        · obtain ⟨rfl, rfl⟩ := he; simp [BarView.without, BarView.set]
        · simp only [BarView.without, BarView.set, BarView.empty, he, ite_false,
            Option.isSome_none, Bool.false_eq_true]
          refine ho b' s' fun ⟨hb, hs⟩ => he ⟨hb, ?_⟩
          have : s' ≠ 0 := fun e => hn ⟨hb, e⟩
          omega
    case main.m2 b a =>
      -- the arrival raises the count by 1 and hands in nothing
      exact triple_pure i _ P V _ _ rfl fun _ _ _ r ⟨⟨hS, ha⟩, hr⟩ =>
        ⟨trivial, rfl, 0, proto, 0, hS.1, Nat.one_pos, Nat.one_pos, fun _ => rfl,
          (arrive_ok hS).1, rfl, rfl,
          BarProtocol.arrAsks_of_plain _ _ _ _ _ rfl rfl rfl, BarView.empty, BarView.empty_sub _,
          BarView.empty_carried _, rfl, r, Res.emp, join_emp r, hr,
          ⟨⟨a, rfl, (arrive_ok hS).2, ha⟩, rfl⟩⟩
    case main.m3 b a => exact triple_m3 i P V b a
    case main.m4 a x =>
      -- the detach: the permission to join the child, consumed
      exact triple_pure i _ P V _ _ rfl fun _ _ _ _ ⟨⟨hV, ha, hx⟩, hr⟩ =>
        ⟨trivial, ⟨_, ha⟩, ⟨hV, hx⟩, hr⟩
    case main.m5 x =>
      exact triple_pure i _ P V _ _ rfl fun _ _ _ _ ⟨⟨hV, hx⟩, hr⟩ => ⟨idle_of hV, hx, hr⟩
    case child.c0 b => exact triple_c0 i P V b
    case child.c1 =>
      exact triple_pure i _ P V _ _ rfl fun _ _ _ _ ⟨hV, hr⟩ => ⟨idle_of hV, hr⟩
    all_goals exact triple_of_false fun _ _ _ _ h => h
  guar _ _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  stableInv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  stablePost _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  stableWt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  join _ x _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha := by
    cases x <;> exact sep_elim_left ha fun _ h => False.elim h.1
  wake _ x _ _ _ _ _ _ _ _ _ h := by cases x <;> exact False.elim h.1
  leave _ x P V b n c sl π _ _ _ a hv _ G hG _ ha := by
    obtain rfl : G = BarView.empty := hG
    rw [BarView.union_empty]
    cases x with
    | main =>
      obtain ⟨_, d, hj, ⟨⟨a', rfl, hS, hP⟩, rfl⟩, hd⟩ := ha
      have hsl : sl = 0 := by
        by_cases hne : sl = 0
        · exact hne
        · rw [hS.2 b sl fun h => hne h.2] at hv; cases hv
      subst hsl
      rw [hS.1] at hv; cases hv
      rw [Res.Join.emp_left_iff.1 hj]
      exact ⟨⟨hS, hP⟩, hd⟩
    | child => exact sep_elim_left ha fun _ h => False.elim h.1

/-- **The specification** in the barrier logic. -/
def spec : BarPSpec prog Role specB.carry := specB.toBarPSpec

/-! ## Every schedule: the value the child wrote, and no fault -/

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

/-- **Main finishes with 1, the value the child wrote**, and cell `(0,0)` holds it, in every
interleaving: the child's completion handed the cell to the barrier, and main's leave took it
out. -/
theorem main_result (po : POrc) {l : List (Ev Nat Unit)} {k : Cfg TM TM Nat K Nat}
    (hr : Reach prog po k₀ l k) {th : Thr TM TM Nat K Nat} {x : Nat}
    (hth : k.get .root = some th) (hd : th.status = .done x) (hj : th.joined = false) :
    x = 1 ∧ TM.cell k.mem (0, 0) = some 1 := by
  obtain ⟨y, hy, hown⟩ := spec.adequacy_done (start_inv po) hr hth hd hj
  obtain rfl : y = .main := hy (by decide)
  obtain ⟨b, c, hjn, hx, hb⟩ := hown
  exact ⟨hx, Res.cell_of_join hjn hb.1⟩

/-- **No barrier fault, `stuck` and `txRange` included**, in every interleaving: the phase waits on
the child's completion, and the child, which holds the right, never finishes or waits before
spending it; the count after the completion, `-1` or `0`, lies within its bound. -/
theorem no_bar_fault (po : POrc) {l l' : List (Ev Nat Unit)} {k k' : Cfg TM TM Nat K Nat}
    {i b : Tid} {why : BarFail} (hr : Reach prog po k₀ l k)
    (he : MoveFault prog po k i l' (.bar b why) k') : False :=
  spec.no_bar_fault (start_inv po) hr he

/-- **No join fault**, the detach's included, in every interleaving. -/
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

/-- Main's result, if the scheduler-driven run stops with main finished. -/
def mainOut (sch : List Nat) : Option Nat :=
  match run prog ⟨fun _ => Orc.zero, fun n => sch.getD n 0⟩ k₀ with
  | .ret _ (.ok (), k) => (k.get .root).bind fun th => match th.status with
    | .done r => some r
    | _ => none
  | _ => none

-- under two schedules, main finishes with 1
#guard mainOut [] = some 1
#guard mainOut [1, 0, 1, 0, 1, 0, 1] = some 1

end FVM.Tests.Concurrency.PoolLogic.TxBound
