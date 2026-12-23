import FVM.Tests.Concurrency.PoolLogic.Logic
import FVM.Libraries.Concurrency.PoolLogic.PhaseRule

/-!
# Tests of `FVM.Libraries.Concurrency.PoolLogic.PhaseRule`: completion rights at every phase

The program, over the memory layer's toy (block 0 of four cells):

* **main** creates a barrier of one member, not strict, of two phases, with one completion right
  per phase (`proto`); at each phase `n` it spawns a child with a spawn that orders (`sync`),
  passing it the right of phase `n` and cell `(0,n)`, arrives at the barrier raising its pending
  count by 1, waits for the phase and reads cell `(0,n)`; it finishes with the sum of what it read;
* **the child of phase `n`** writes `n + 1` into cell `(0,n)`, then spends its right: a completion
  that lowers the pending count by 1 and hands the cell to the barrier; then it finishes.

The right of phase `0` is the creator's (`BarView.add`, entry `1`). The right of phase `1` (entry
`2`, the other bank) is issued to main, the member of the right's owner slot (`0`, the default
`owner`), at its arrival at phase `0` (`BarView.arriveSet`): main waits at phase `0` holding it,
and passes it to the second child after its leave, before it arrives at phase `1`.

The protocol (`proto`): one slot, two phases of levels `0` and `1`, one completion right per phase.
At phase `n` the member hands in nothing with its arrival and raises the count by 1; the right
lowers it by 1 and hands in cell `(0,n)` holding `n + 1`, which the member takes out.

Proved with the barrier logic (`BarPSpec`), under every schedule: main finishes with 3, the sum of
the children's writes 1 and 2 (`main_result`); no barrier fault, `stuck` included
(`no_bar_fault`); no join fault (`no_join_fault`, `run_ok`). Two runs of the scheduler end with
3 (`mainOut`).
-/

namespace FVM.Tests.Concurrency.PoolLogic.TxTwoPhases

open Lean.Order Std.WP
open FVM FVM.SemM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy
  FVM.Tests.Core.Memory.Bridge MemModel MProp
open FVM.Tests.Concurrency.Pool.Toy (mem₀ acc)
open FVM.Tests.Concurrency.PoolLogic.Logic (L MP SA QEk store_fr load_fr triple_of_false own_two
  mem₀_wf)

/-! ## The program -/

/-- The controls. Main creates the barrier (`m0`), spawns the child of phase `0` (`m1 b`), arrives
at `b` (`m2 b`), reads cell `(0,0)` and spawns the child of phase `1` (`m3 b`), arrives at `b`
having read `x` (`m4 b x`), reads cell `(0,1)` and finishes (`m5 x`); the child of phase `n`
writes cell `(0,n)` and makes the completion (`c b n`), then finishes (`cd`). -/
inductive K where
  /-- main creates the barrier -/
  | m0
  /-- main spawns the child of phase `0`, for barrier `b` -/
  | m1 (b : Tid)
  /-- main arrives at `b`, phase `0` -/
  | m2 (b : Tid)
  /-- main reads cell `(0,0)` and spawns the child of phase `1` -/
  | m3 (b : Tid)
  /-- main arrives at `b`, phase `1`, having read `x` -/
  | m4 (b : Tid) (x : Nat)
  /-- main reads cell `(0,1)` and finishes, having read `x` before -/
  | m5 (x : Nat)
  /-- the child of phase `n` writes cell `(0,n)` and makes the completion at `b` -/
  | c (b : Tid) (n : Nat)
  /-- a child finishes -/
  | cd

/-- One step of a thread. Main's arrivals raise the pending count by 1 (`tx := 1`) and wait; a
child's completion lowers it by 1 and neither waits nor arrives. -/
def step : Tid → K → SemM TErr TM Nat (Next TM TM K Nat)
  | _, .m0 => pure (.block (.bar (.new 1 false (fun b => .m1 b) false)))
  | _, .m1 b => pure (.spawn (.c b 0) mem₀ (fun _ => .m2 b) .sync)
  | _, .m2 b => pure (.block (.bar (.arrive b [] (.m3 b) { kd := .sync, tx := 1 })))
  | _, .m3 b => acc (.load (0, 0)) >>= fun x =>
      pure (.spawn (.c b 1) mem₀ (fun _ => .m4 b x) .sync)
  | _, .m4 b x => pure (.block (.bar (.arrive b [] (.m5 x) { kd := .sync, tx := 1 })))
  | _, .m5 x => acc (.load (0, 1)) >>= fun y => pure (.done (x + y))
  | _, .c b n => acc (.store (0, n) (n + 1)) >>= fun _ =>
      pure (.block (.bar (.arrive b [] .cd
        { kd := .sync, tx := -1, wait := false, arrives := false })))
  | _, .cd => pure (.done 0)

/-- The program. -/
def prog : Prog TM TM TErr Nat K Nat Unit := { L := L, step, kind := TErr.kind }

/-! ## The protocol -/

/-- Cell `(0,n)` holding `x`, in full. -/
abbrev cl (n x : Nat) : MP := cellPt (0, n) Perm.full x

/-- Cell `(0,n)` at any value, in full. -/
def anyc (n : Nat) : MP := fun r => ∃ x, cl n x r

/-- **The protocol**: one slot, two phases of levels `0` and `1`, not strict, one completion right
per phase, owned by slot `0`. At phase `n` the member hands in nothing with its arrival and raises
the pending count by 1; the right lowers it by 1 and hands in cell `(0,n)` holding `n + 1`, which
the member takes out. -/
def proto : BarProtocol Nat (Nat × Nat) Nat Nat where
  slots := 1
  phases := 2
  level n := n
  strict := false
  key _ := []
  pre n _ := cl n (n + 1)
  post n _ := cl n (n + 1)
  phase_rule _ _ _ h := h
  hand _ _ := emp
  up _ _ := 1
  rights := 1
  down _ _ := 1
  give n _ := cl n (n + 1)
  rights_level _ n _ := Nat.lt_succ_self n
  down_pos _ _ _ := Nat.one_pos
  rights_strict _ := rfl
  owner_lt _ _ := Nat.one_pos
  rights_phases _ := by decide
  balanced _ := rfl
  tx_rule _ _ r hr := by
    have e1 : List.range 1 = [0] := rfl
    rw [e1] at hr ⊢
    simpa only [sepAll, emp_sep, sep_emp] using hr

/-! ## The specification -/

/-- The threads' roles: main and a child. -/
inductive Role where
  /-- the main thread -/
  | main
  /-- a child, which holds a completion right -/
  | child

/-- A view of the barriers. -/
abbrev BV := BarView Nat (Nat × Nat) Nat Nat

/-- A view with no slot. -/
def NoSlot (V : BV) : Prop := ∀ b s, V b s = none

/-- A view holding entries `j` and `j'` of `b` at phase `n`, and nothing else. -/
def Pair (V : BV) (b : Tid) (j j' n : Nat) : Prop :=
  V b j = some (proto, n) ∧ V b j' = some (proto, n) ∧
    ∀ b' s, ¬ (b' = b ∧ (s = j ∨ s = j')) → V b' s = none

/-- A view holding entry `j` of `b` alone, at phase `n`. -/
def Solo (V : BV) (b : Tid) (j n : Nat) : Prop :=
  V b j = some (proto, n) ∧ ∀ b' s, ¬ (b' = b ∧ s = j) → V b' s = none

/-- What a thread owns and knows at a control. Main: no slot and both cells before the barrier;
the slot and the right of phase `0` (entries `0`, `1`) while it spawns; the slot alone and cell
`(0,1)` up to its first arrival; the slot and the right of phase `1` (entries `0`, `2`) at phase
`1` after its leave, with both cells, the first holding 1; the slot alone with the first cell after
the second spawn, having read 1; the slot past the phases and both cells, holding 2 and 1, after its
second leave. A child of phase `n`: the right of phase `n` alone (entry `n + 1`) and cell `(0,n)`,
then nothing. -/
def IvR : Role → BV → K → MP
  | .main, V, .m0 => fun r => NoSlot V ∧ (anyc 0 ∗ anyc 1) r
  | .main, V, .m1 b => fun r => Pair V b 0 1 0 ∧ (anyc 0 ∗ anyc 1) r
  | .main, V, .m2 b => fun r => Solo V b 0 0 ∧ anyc 1 r
  | .main, V, .m3 b => fun r => Pair V b 0 2 1 ∧ (cl 0 1 ∗ anyc 1) r
  | .main, V, .m4 b x => fun r => (Solo V b 0 1 ∧ x = 1) ∧ cl 0 1 r
  | .main, V, .m5 x => fun r => ((∃ b, Solo V b 0 2) ∧ x = 1) ∧ (cl 1 2 ∗ cl 0 1) r
  | .child, V, .c b n => fun r => (n < 2 ∧ Solo V b (n + 1) n) ∧ anyc n r
  | .child, V, .cd => fun r => NoSlot V ∧ emp r
  | _, _, _ => fun _ => False

/-- The threads' assertions: `IvR`, reading no memory. -/
def Iv (_ : Tid) (x : Role) (_ : Perms Role) (V : BV) (c : K) : SA := fun _ _ _ => IvR x V c

/-- Main finishes with 3 and both cells; a child with nothing. -/
def PoR : Role → Nat → MP
  | .main, x => fun r => x = 3 ∧ (cl 1 2 ∗ cl 0 1) r
  | .child, _ => emp

/-- The threads' postconditions: `PoR`, reading no memory. -/
def Po (_ : Tid) (x : Role) (r : Nat) : SA := fun _ _ _ => PoR x r

/-- Main waits only for the phases. At phase `0`, to resume at its read, holding the slot and the
right of phase `1` issued at its arrival, and cell `(0,1)`; at phase `1`, to resume at its last
read, its slot past the phases, holding cell `(0,0)`. -/
def WtP : Role → BV → Wait TM K Nat → MP
  | .main, V, .bar (.phase b 0 c) => fun r => (c = .m3 b ∧ Pair V b 0 2 1) ∧ anyc 1 r
  | .main, V, .bar (.phase b 1 c) => fun r => (∃ x, c = .m5 x ∧ x = 1 ∧ Solo V b 0 2) ∧ cl 0 1 r
  | _, _, _ => fun _ => False

/-- The threads' assertions when blocked. -/
def Wt' (_ : Tid) (x : Role) (_ : Perms Role) (V : BV) (w : Wait TM K Nat) : SA :=
  fun _ _ _ r => WtP x V w r

/-- No shared resource. -/
def S0 : TM → MP := fun _ => emp

/-- With no shared resource, an assertion is unchanged. -/
theorem withS_S0 (L' : Lens TM TM) (P : SA) : withS L' S0 P = P := by
  funext o s h; simp only [withS, S0, emp_sep]

/-! ## The views -/

/-- A view with no slot has every slot's phases over. -/
theorem idle_of {V : BV} (h : NoSlot V) : V.Idle := fun _ _ _ _ h' => by rw [h] at h'; cases h'

/-- A view holding a slot past the phases alone has every slot's phases over. -/
theorem idle_of_solo {V : BV} {b : Tid} (h : Solo V b 0 2) : V.Idle := fun b' s π n h' => by
  by_cases hb : b' = b ∧ s = 0
  · obtain ⟨rfl, rfl⟩ := hb; rw [h.1] at h'; cases h'; exact Nat.le_refl _
  · rw [h.2 b' s hb] at h'; cases h'

/-- The protocol of an entry of a pair. -/
theorem Pair.proto_of {V : BV} {b : Tid} {j j' n sl m : Nat}
    {π : BarProtocol Nat (Nat × Nat) Nat Nat} (h : Pair V b j j' n) (hv : V b sl = some (π, m)) :
    π = proto ∧ m = n := by
  by_cases hs : sl = j ∨ sl = j'
  · rcases hs with rfl | rfl
    · rw [h.1] at hv; cases hv; exact ⟨rfl, rfl⟩
    · rw [h.2.1] at hv; cases hv; exact ⟨rfl, rfl⟩
  · rw [h.2.2 b sl fun e => hs e.2] at hv; cases hv

/-- The protocol of the entry of a solo view. -/
theorem Solo.proto_of {V : BV} {b : Tid} {j n sl m : Nat}
    {π : BarProtocol Nat (Nat × Nat) Nat Nat} (h : Solo V b j n) (hv : V b sl = some (π, m)) :
    π = proto ∧ m = n := by
  by_cases hs : sl = j
  · subst hs; rw [h.1] at hv; cases hv; exact ⟨rfl, rfl⟩
  · rw [h.2 b sl fun e => hs e.2] at hv; cases hv

/-- **The first arrival issues the right of phase `1`**: slot `0`, alone at phase `0`, moves on,
and main is issued entry `2`, the right of phase `1` that slot `0` owns. -/
theorem arrive0 {V : BV} {b : Tid} (hS : Solo V b 0 0) :
    Pair (V.arriveSet proto b 0 0) b 0 2 1 := by
  have hi : ∀ s, proto.issues 0 0 s = true ↔ s = 2 := fun s => by
    rw [BarProtocol.issues_iff]
    constructor
    · rintro ⟨-, c, hc, -, rfl⟩
      obtain rfl : c = 0 := Nat.lt_one_iff.1 hc
      rfl
    · rintro rfl; exact ⟨by decide, 0, Nat.one_pos, rfl, rfl⟩
  refine ⟨?_, ?_, fun b' s hn => ?_⟩
  · rw [BarView.arriveSet_apply]; simp
  · rw [BarView.arriveSet_apply, ite_eq_left ⟨rfl, .inr ((hi 2).2 rfl)⟩]
  · rw [BarView.arriveSet_apply, ite_eq_right ?_]
    · exact hS.2 b' s fun h => hn ⟨h.1, .inl h.2⟩
    · rintro ⟨rfl, h | h⟩
      · exact hn ⟨rfl, .inl h⟩
      · exact hn ⟨rfl, .inr ((hi s).1 h)⟩

/-- **The second arrival, at the last phase, issues nothing**: slot `0` moves on past the
phases. -/
theorem arrive1 {V : BV} {b : Tid} (hS : Solo V b 0 1) : Solo (V.arriveSet proto b 0 1) b 0 2 := by
  rw [BarView.arriveSet_last (π := proto) (Nat.le_refl _)]
  exact ⟨by simp [BarView.set], fun b' s' h => by simp [BarView.set, h, hS.2 b' s' h]⟩

/-- A completion with entry `j` of `b` alone: no slot after. -/
theorem spend_ok {V : BV} {b : Tid} {j n : Nat} (hS : Solo V b j n) : NoSlot (V.set b j none) := by
  intro b' s'
  by_cases he : b' = b ∧ s' = j
  · simp [BarView.set, he]
  · simp only [BarView.set, he, ite_false]; exact hS.2 b' s' he

/-- What a spawn leaves the parent of a pair, passing the second entry: the first alone. -/
theorem keep_first {V : BV} {b : Tid} {j' n : Nat} (hj' : j' ≠ 0) (h : Pair V b 0 j' n) :
    Solo (V.without (BarView.empty.set b j' (some (proto, n)))) b 0 n := by
  refine ⟨by simp [BarView.without, BarView.set, BarView.empty, h.1, Ne.symm hj'],
    fun b' s' hn => ?_⟩
  by_cases he : b' = b ∧ s' = j'
  · obtain ⟨rfl, rfl⟩ := he; simp [BarView.without, BarView.set]
  · simp only [BarView.without, BarView.set, BarView.empty, he, ite_false,
      Option.isSome_none, Bool.false_eq_true]
    exact h.2.2 b' s' fun ⟨hb, hs⟩ => by
      rcases hs with hs | hs
      · exact hn ⟨hb, hs⟩
      · exact he ⟨hb, hs⟩

/-- What a spawn passes the child, the second entry of a pair: a part of the parent's view. -/
theorem pass_sub {V : BV} {b : Tid} {j j' n : Nat} (h : Pair V b j j' n) :
    (BarView.empty.set b j' (some (proto, n))).Sub V := fun b' s' y hy => by
  simp only [BarView.set, BarView.empty] at hy
  split at hy
  · rename_i he; obtain ⟨rfl, rfl⟩ := he; cases hy; exact h.2.1
  · cases hy

/-- The view a spawn passes the child: entry `j` of `b` alone, at phase `n`. -/
theorem pass_solo (b : Tid) (j n : Nat) : Solo (BarView.empty.set b j (some (proto, n))) b j n :=
  ⟨by simp [BarView.set], fun b' s' h => by simp [BarView.set, BarView.empty, h]⟩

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

/-- **Main's step after its first leave**: it loads 1 from cell `(0,0)` and spawns the child of
phase `1`, passing it the right of phase `1` (entry `2`) and cell `(0,1)`. -/
theorem triple_m3 (i : Tid) (P : Perms Role) (V : BV) (b : Tid) :
    LTriple L (prog.step i (.m3 b)) (Iv i .main P V (.m3 b))
      (barNextAssn Iv Po Wt' (fun _ _ _ W => W = BarView.empty) L i .main P V) (QEk i)
      (fun _ => True) := by
  by_cases hf : Pair V b 0 2 1
  · show LTriple L (_ >>= _) _ _ _ _
    refine LTriple.bind (Q := fun x _ _ _ r => x = 1 ∧ (cl 0 1 ∗ anyc 1) r)
      ((load_fr (0, 0) 1 (anyc 1) _ _).conseq (fun _ _ _ r h => h.2)
        (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)) fun x => ?_
    refine tpure _ fun _ _ _ r ⟨hx, hr⟩ n _ _ _ => ?_
    obtain ⟨a₀, a₁, h01, ha₀, ha₁⟩ := hr
    exact ⟨.child, Perms.empty, BarView.empty.set b 2 (some (proto, 1)), Perms.empty_sub _,
      pass_sub hf, a₀, a₁, h01, ⟨⟨keep_first (by decide) hf, hx⟩, ha₀⟩,
      ⟨⟨by decide, pass_solo b 2 1⟩, ha₁⟩⟩
  · exact triple_of_false fun _ _ _ _ h => hf h.1

/-- **Main's last step**: it loads 2 from cell `(0,1)` and finishes with 3, its slot past the
phases. -/
theorem triple_m5 (i : Tid) (P : Perms Role) (V : BV) (x : Nat) :
    LTriple L (prog.step i (.m5 x)) (Iv i .main P V (.m5 x))
      (barNextAssn Iv Po Wt' (fun _ _ _ W => W = BarView.empty) L i .main P V) (QEk i)
      (fun _ => True) := by
  by_cases hf : (∃ b, Solo V b 0 2) ∧ x = 1
  · obtain ⟨⟨b, hS⟩, hx⟩ := hf
    show LTriple L (_ >>= _) _ _ _ _
    refine LTriple.bind (Q := fun y _ _ _ r => y = 2 ∧ (cl 1 2 ∗ cl 0 1) r)
      ((load_fr (0, 1) 2 (cl 0 1) _ _).conseq (fun _ _ _ r h => h.2)
        (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)) fun y => ?_
    exact tpure _ fun _ _ _ r ⟨hy, hr⟩ => ⟨idle_of_solo hS, by omega, hr⟩
  · exact triple_of_false fun _ _ _ _ h => hf h.1

/-- **A child's step**: it writes `n + 1` into cell `(0,n)` and spends the right of phase `n` it
holds (entry `n + 1`), a completion lowering the pending count by 1 and handing the cell in; it
holds no slot after. -/
theorem triple_c (i : Tid) (P : Perms Role) (V : BV) (b : Tid) (n : Nat) :
    LTriple L (prog.step i (.c b n)) (Iv i .child P V (.c b n))
      (barNextAssn Iv Po Wt' (fun _ _ _ W => W = BarView.empty) L i .child P V) (QEk i)
      (fun _ => True) := by
  by_cases hf : n < 2 ∧ Solo V b (n + 1) n
  · obtain ⟨hn, hS⟩ := hf
    have hidx : proto.rIdx n 0 = n + 1 := by
      show 1 + n % 2 * 1 + 0 = n + 1; omega
    show LTriple L (_ >>= _) _ _ _ _
    refine LTriple.bind (Q := fun _ _ _ _ r => (cl n (n + 1) ∗ emp) r)
      ((store_fr (0, n) (n + 1) emp _ _).conseq (fun _ _ _ r h => ?_) (fun _ _ _ _ _ h => h)
        (fun _ _ _ _ h => h)) fun _ => ?_
    · obtain ⟨x, hx⟩ := h.2; exact ⟨x, by rw [sep_emp]; exact hx⟩
    · refine tpure _ fun _ _ _ r hr => ⟨trivial, rfl, 0, proto, n, by rw [hidx]; exact hS.1,
        Nat.one_pos, rfl, (fun _ h => by cases h),
        r, Res.emp, join_emp r, ?_, by rw [hidx]; exact spend_ok hS, rfl⟩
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
          have : ¬ s' < 2 := fun h => hn ⟨rfl, by omega⟩
          simp [BarView.add, this, proto]
        · simp only [BarView.add, hb', ite_false]; exact hV b' s'
    case main.m1 b =>
      -- the child gets the right of phase `0` (entry 1) and cell `(0,0)`; main keeps the slot
      refine triple_pure i _ P V _ _ rfl fun _ _ _ r ⟨hp, hr⟩ n _ _ _ => ?_
      obtain ⟨a₀, a₁, h01, ha₀, ha₁⟩ := hr
      exact ⟨.child, Perms.empty, BarView.empty.set b 1 (some (proto, 0)), Perms.empty_sub _,
        pass_sub hp, a₁, a₀, h01.comm, ⟨keep_first (by decide) hp, ha₁⟩,
        ⟨⟨by decide, pass_solo b 1 0⟩, ha₀⟩⟩
    case main.m2 b =>
      -- the first arrival raises the count by 1, hands in nothing, and is issued the right of
      -- phase `1`
      exact triple_pure i _ P V _ _ rfl fun _ _ _ r ⟨hS, hr⟩ =>
        ⟨trivial, rfl, 0, proto, 0, hS.1, Nat.one_pos, by decide, fun _ => rfl,
          (fun b' s' _ _ hne h' _ => by rw [hS.2 b' s' hne] at h'; cases h'), rfl,
          rfl, BarProtocol.arrAsks_of_plain _ _ _ _ _ rfl rfl rfl,
          BarView.empty, BarView.empty_sub _, BarView.empty_carried _, rfl, Res.emp, r,
          (join_emp r).comm, rfl, ⟨rfl, arrive0 hS⟩, hr⟩
    case main.m3 b => exact triple_m3 i P V b
    case main.m4 b x =>
      -- the second arrival, at the last phase, issues nothing
      exact triple_pure i _ P V _ _ rfl fun _ _ _ r ⟨⟨hS, hx⟩, hr⟩ =>
        ⟨trivial, rfl, 0, proto, 1, hS.1, Nat.one_pos, by decide, fun _ => rfl,
          (fun b' s' _ _ hne h' _ => by rw [hS.2 b' s' hne] at h'; cases h'), rfl,
          rfl, BarProtocol.arrAsks_of_plain _ _ _ _ _ rfl rfl rfl,
          BarView.empty, BarView.empty_sub _, BarView.empty_carried _, rfl, Res.emp, r,
          (join_emp r).comm, rfl, ⟨x, rfl, hx, arrive1 hS⟩, hr⟩
    case main.m5 x => exact triple_m5 i P V x
    case child.c b n => exact triple_c i P V b n
    case child.cd =>
      exact triple_pure i _ P V _ _ rfl fun _ _ _ _ ⟨hV, hr⟩ => ⟨idle_of hV, hr⟩
    all_goals exact triple_of_false fun _ _ _ _ h => h
  guar _ _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  stableInv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  stablePost _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  stableWt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  join _ x _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha := by
    cases x <;> exact sep_elim_left ha fun _ h => h.elim
  wake _ x _ _ _ _ _ _ _ _ _ h := by cases x <;> exact h.elim
  leave _ x P V b n c sl π _ _ _ a hv _ G hG _ ha := by
    obtain rfl : G = BarView.empty := hG
    rw [BarView.union_empty]
    cases x with
    | main =>
      obtain ⟨a₁, a₂, hj, hw, hp⟩ := ha
      match n, hw with
      | 0, ⟨⟨hc, hP⟩, hw₀⟩ =>
        subst hc
        obtain ⟨rfl, -⟩ := hP.proto_of hv
        exact ⟨hP, a₂, a₁, hj.comm, hp, hw₀⟩
      | 1, ⟨⟨x', hc, hx, hS⟩, hw₁⟩ =>
        subst hc
        obtain ⟨rfl, -⟩ := hS.proto_of hv
        exact ⟨⟨⟨b, hS⟩, hx⟩, a₂, a₁, hj.comm, hp, hw₁⟩
      | _ + 2, hw => exact hw.elim
    | child => exact sep_elim_left ha fun _ h => h.elim

/-- **The specification** in the barrier logic. -/
def spec : BarPSpec prog Role specB.carry := specB.toBarPSpec

/-! ## Every schedule: the sum of the children's writes, and no fault -/

/-- The start: main alone. -/
def k₀ : Cfg TM TM Nat K Nat := Cfg.init mem₀ mem₀ .m0

/-- **The invariant at the start**, main alone with cells `(0,0)` and `(0,1)`, no barrier yet. -/
theorem start_inv (po : POrc) :
    BarPInv spec po (Ghost.start fun _ => .main) BarGhost.empty k₀ := by
  refine BarPInv.init spec po .main mem₀_wf ?_
  show own (emp ∗ _) mem₀
  rw [emp_sep]
  exact own_mono (fun r h => ⟨fun _ _ => rfl, h⟩)
    (own_two (0, 0) (0, 1) ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ (by decide))

/-- **Main finishes with 3, the sum of the children's writes**, in every interleaving: each child's
completion handed its cell to the barrier at its phase, and main's leave of that phase took it
out; the right of the second phase was issued to main at its first arrival. -/
theorem main_result (po : POrc) {l : List (Ev Nat Unit)} {k : Cfg TM TM Nat K Nat}
    (hr : Reach prog po k₀ l k) {th : Thr TM TM Nat K Nat} {x : Nat}
    (hth : k.get .root = some th) (hd : th.status = .done x) (hj : th.joined = false) :
    x = 3 := by
  obtain ⟨y, hy, hown⟩ := spec.adequacy_done (start_inv po) hr hth hd hj
  obtain rfl : y = .main := hy (by decide)
  obtain ⟨_, _, _, hx, _⟩ := hown
  exact hx

/-- **No barrier fault, `stuck` included**, in every interleaving: each phase waits on its child's
completion, and the child, which holds the phase's right, never finishes or waits before spending
it; main, which holds the right of phase `1` while it waits at phase `0`, passes it on after its
leave. -/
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

/-- Main's result, if the scheduler-driven run stops with main finished. -/
def mainOut (sch : List Nat) : Option Nat :=
  match run prog ⟨fun _ => Orc.zero, fun n => sch.getD n 0⟩ k₀ with
  | .ret _ (.ok (), k) => (k.get .root).bind fun th => match th.status with
    | .done r => some r
    | _ => none
  | _ => none

-- under two schedules, main finishes with 3
#guard mainOut [] = some 3
#guard mainOut [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] = some 3

end FVM.Tests.Concurrency.PoolLogic.TxTwoPhases
