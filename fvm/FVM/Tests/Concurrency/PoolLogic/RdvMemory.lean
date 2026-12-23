import FVM.Tests.Concurrency.PoolLogic.RdvRule
import FVM.Libraries.Concurrency.PoolLogic.RdvRule.Spec

/-!
# Tests of `FVM.Libraries.Concurrency.PoolLogic.RdvRule`: memory at a meeting, changing groups

Two toy programs proved with the meeting rule, for every input and under every schedule, beside
those of `FVM.Tests.Concurrency.PoolLogic.RdvRule`, whose protocols are strict, hand in and take
out pure facts only, and whose arrivals all synchronise:

* **A cell handed through a meeting** (`Handoff`): one member hands a cell in at a meeting and
  another takes it out and reads it, while a third member's arrival synchronises with nothing,
  handing in its `pre` on the empty resource.
* **Groups that change** (`Regroup`): four threads meet in pairs, then all together, at a
  rendezvous that is not strict, since their member lists do not nest.
-/

/-!
## A cell handed through a meeting, one member synchronising with nothing

A toy program over the memory layer's toy (block 0 of four cells), proved with the meeting rule
through its front end (`RdvSpec`, `RdvSpec.toRdvPSpec`), for every input `v` and under every
schedule. Main owns cell `(0,0)` at the start.

* **main** creates a strict rendezvous keeping exit order (its child `0`), then spawns `A`, `B`
  and `C` (its children `1`, `2`, `3`), passing each its own slot and `A` the cell `(0,0)`, and
  finishes with `0`;
* **`A`** stores `v` into the cell and meets with member list `[A, B, C]`, an arrival that
  synchronises; it finishes with `0`;
* **`B`** meets, an arrival that synchronises with nothing (`DropKind.unsync`), and finishes
  with `0`;
* **`C`** meets, an arrival that synchronises, then loads the cell and finishes with what it
  read.

The protocol (`proto`): one meeting of the three, at level `0`; `A` hands in the cell holding `v`,
`C` takes it out, and the others hand in and take out nothing. The meeting rule is a reassociation
of the three members' resources (`proto.rule`). `B`'s arrival hands in its `pre` on the empty
resource (`RdvProtocol.handIn`), which here is nothing; an arrival of that kind could not hand in
the cell (`handIn_unsync_noCell`, `handIn_unsync_A`).

Proved, for every input and under every schedule: **`C` reads the input** (`c_result`: whenever
`C` has finished, unjoined, its result is `v`), and **no rendezvous fault** is reached, `stuck`
included (`no_bar_fault`). Two schedules are also run (`outs`): `C` ends with the input.
-/

namespace FVM.Tests.Concurrency.PoolLogic.RdvMemory.Handoff

open Lean.Order Std.WP
open FVM FVM.SemM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy
  FVM.Tests.Core.Memory.Bridge MemModel MProp
open FVM.Tests.Concurrency.Pool.Toy (mem₀ acc)
open FVM.Tests.Concurrency.PoolLogic.Logic (L MP SA QEk store_fr load_fr triple_of_false own_ownPt
  mem₀_wf)
open FVM.Tests.Concurrency.PoolLogic.RdvRule

/-! ### The program -/

/-- Thread `A`, main's child `1`: it hands the cell in. -/
abbrev tA : Tid := ch 1

/-- Thread `B`, main's child `2`: its arrival synchronises with nothing. -/
abbrev tB : Tid := ch 2

/-- Thread `C`, main's child `3`: it takes the cell out. -/
abbrev tC : Tid := ch 3

/-- The meeting's member list. -/
abbrev abc : List Tid := [tA, tB, tC]

/-- `B` is not `A`. -/
theorem tB_ne_tA : tB ≠ tA := by decide

/-- `C` is not `A`. -/
theorem tC_ne_tA : tC ≠ tA := by decide

/-- `A` is not `C`. -/
theorem tA_ne_tC : tA ≠ tC := by decide

/-- `B` is not `C`. -/
theorem tB_ne_tC : tB ≠ tC := by decide

/-- The controls: main creates the rendezvous (`m0`), then has spawned `n` workers (`ms r n`);
`A` stores and meets (`a r`), `B` meets (`b r`), `C` meets (`c r`), then loads the cell (`cl`); a
worker finishes with `y` (`fin y`). -/
inductive K where
  /-- main creates the rendezvous -/
  | m0
  /-- main has spawned `n` workers, for rendezvous `r` -/
  | ms (r : Tid) (n : Nat)
  /-- `A` stores the input into the cell, then meets at `r` -/
  | a (r : Tid)
  /-- `B` meets at `r`, an arrival that synchronises with nothing -/
  | b (r : Tid)
  /-- `C` meets at `r` -/
  | c (r : Tid)
  /-- `C` loads the cell and finishes with what it read -/
  | cl
  /-- a worker finishes with `y` -/
  | fin (y : Nat)

/-- The control main's `n`-th spawn starts its child at: `A`, then `B`, then `C`. -/
def kid (r : Tid) : Nat → K
  | 0 => .a r
  | 1 => .b r
  | _ => .c r

/-- A meeting at `r` with member list `[A, B, C]` and the empty payload, of kind `kd`, resuming
at `k` whatever it gathered. -/
def meet (r : Tid) (kd : DropKind) (k : K) : Next TM TM K Nat :=
  .block (.bar (.rdv (.meet r [] abc [] kd fun _ => k)))

/-- **One step of a thread**, for input `v`: main creates a strict rendezvous keeping exit order,
spawns three workers, then finishes with `0`; `A` stores `v` into `(0,0)` and meets; `B` meets,
synchronising with nothing; `C` meets, then loads `(0,0)` and finishes with it. -/
def step (v : Nat) : Tid → K → SemM TErr TM Nat (Next TM TM K Nat)
  | _, .m0 => pure (.block (.bar (.rdv (.new true (fun r => .ms r 0) true))))
  | _, .ms r n => if n < 3 then pure (.spawn (kid r n) mem₀ fun _ => .ms r (n + 1))
    else pure (.done 0)
  | _, .a r => acc (.store (0, 0) v) >>= fun _ => pure (meet r .sync (.fin 0))
  | _, .b r => pure (meet r .unsync (.fin 0))
  | _, .c r => pure (meet r .sync .cl)
  | _, .cl => acc (.load (0, 0)) >>= fun x => pure (.done x)
  | _, .fin y => pure (.done y)

/-- The program, for input `v`. -/
def prog (v : Nat) : Prog TM TM TErr Nat K Nat Unit :=
  { L := L, step := step v, kind := TErr.kind }

/-! ### The protocol -/

/-- Cell `(0,0)` holding `x`, in full. -/
abbrev cell0 (x : Nat) : MP := cellPt (0, 0) Perm.full x

/-- Cell `(0,0)` at any value. -/
def anyCell : MP := fun r => ∃ x, cell0 x r

/-- **The meeting's rule**: `A`'s cell, beside nothing from `B` and `C`, is `C`'s cell beside
nothing for `A` and `B`. -/
theorem handoff_rule (v : Nat) (a : Res Nat (Nat × Nat) Nat Nat)
    (h : sepAll abc (fun t => if t = tA then cell0 v else emp) a) :
    sepAll abc (fun t => if t = tC then cell0 v else emp) a := by
  simp only [sepAll, eq_self, tB_ne_tA, tC_ne_tA, tA_ne_tC, tB_ne_tC, ↓reduceIte, emp_sep,
    sep_emp] at h ⊢
  exact h

/-- **The handoff's protocol**, for input `v`: members `A`, `B` and `C`, one meeting of the three
at level `0`, strict and keeping exit order; `A` hands in the cell holding `v`, `C` takes it out,
the others hand in and take out nothing, whatever the payloads and the gather. -/
def proto (v : Nat) : RdvProtocol Nat (Nat × Nat) Nat Nat where
  slots := abc
  meetings := 1
  level _ := 0
  strict := true
  exitOrd := true
  key _ := []
  mem _ := abc
  pre _ t _ := if t = tA then cell0 v else emp
  post _ t _ := if t = tC then cell0 v else emp
  slots_nodup := by decide
  mem_nodup _ _ := by decide
  mem_slots _ _ _ h := h
  uniform _ _ _ _ _ _ _ h := h
  level_mono _ _ _ _ _ _ _ := Nat.le_refl _
  rule _ _ _ a h := handoff_rule v a h

/-- **An arrival that synchronises with nothing hands in no cell**: where a protocol's `pre` owns
a cell, what such an arrival hands in holds of no resource. -/
theorem handIn_unsync_noCell (π : RdvProtocol Nat (Nat × Nat) Nat Nat) (l : Nat × Nat) (j : Nat)
    (t : Tid) (w : List Nat) (hp : ∀ r, π.pre j t w r → ∃ x, cellPt l Perm.full x r)
    (r : Res Nat (Nat × Nat) Nat Nat) : ¬ π.handIn .unsync j t w r := fun ⟨he, hpre⟩ => by
  obtain ⟨x, hx⟩ := hp r hpre
  subst he
  exact absurd hx.1 (by simp [Res.emp, Frag.emp])

/-- **`A` could not hand the cell in synchronising with nothing**: such an arrival of `A` hands
in nothing that holds. -/
theorem handIn_unsync_A (v : Nat) (w : List Nat) (r : Res Nat (Nat × Nat) Nat Nat) :
    ¬ (proto v).handIn .unsync 0 tA w r :=
  handIn_unsync_noCell (proto v) (0, 0) 0 tA w (fun r h => ⟨v, by
    have e : (proto v).pre 0 tA w = cell0 v := by
      show (if tA = tA then cell0 v else emp) = cell0 v; exact ite_eq_left rfl
    rw [e] at h; exact h⟩) r

/-! ### The specification -/

/-- What thread `i` knows at a control, with view `V`. Main: it is the root; before the creation,
its count is `0` and it holds no slot; having spawned `n` workers, its count is `n + 1` and it
holds the slots of the workers not spawned yet. `A`, `B`, `C` before the meeting: their own slot
alone. `C` after it: no slot has a meeting ahead. A finished worker other than `C`: likewise. -/
def IvP (v : Nat) (i : Tid) (V : RV) : K → Prop
  | .m0 => i = Tid.root ∧ V.2.2 = 0 ∧ NoSlot V.2.1
  | .ms r n => i = Tid.root ∧ n ≤ 3 ∧ V.2.2 = n + 1 ∧ Holds (proto v) V.2.1 r (abc.drop n)
  | .a r => i = tA ∧ Solo (proto v) V.2.1 r tA 0
  | .b r => i = tB ∧ Solo (proto v) V.2.1 r tB 0
  | .c r => i = tC ∧ Solo (proto v) V.2.1 r tC 0
  | .cl => i = tC ∧ V.2.1.Idle
  | .fin _ => i ≠ tC ∧ V.2.1.Idle

/-- What a thread owns at a control, for input `v`: main the cell (at any value) until it passes
it to `A`; `A` the cell until it hands it in; `C` the cell holding `v` once it has taken it out;
nothing otherwise. -/
def IvR (v : Nat) : K → MP
  | .m0 => anyCell
  | .ms _ 0 => anyCell
  | .a _ => anyCell
  | .cl => cell0 v
  | _ => emp

/-- A worker waits for the meeting, its slot moved past it: `A` and `B` to finish with `0`, `C` to
load the cell. -/
def WtP (v : Nat) (i : Tid) (V : RV) : Wait TM K Nat → Prop
  | .bar (.rdv (.gathered r _ _ f)) => Solo (proto v) V.2.1 r i 1 ∧
    ((i = tA ∨ i = tB) ∧ (∀ g, f g = .fin 0) ∨ i = tC ∧ ∀ g, f g = .cl)
  | _ => False

/-- The threads' assertions: what they know, beside what they own. -/
def Iv (v : Nat) (i : Tid) (_ : Unit) (V : RV) (c : K) : SA :=
  fun _ _ _ a => IvP v i V c ∧ IvR v c a

/-- `C` finishes with `v` and the cell holding it; the others own nothing at their end. -/
def Po (v : Nat) (i : Tid) (_ : Unit) (y : Nat) : SA :=
  fun _ _ _ a => (i = tC → y = v ∧ cell0 v a) ∧ (i ≠ tC → emp a)

/-- The threads' assertions when blocked, owning nothing: they handed in all they had. -/
def Wt' (v : Nat) (i : Tid) (_ : Unit) (V : RV) (w : Wait TM K Nat) : SA :=
  fun _ _ _ a => WtP v i V w ∧ emp a

/-! ### The steps' triples -/

section Triples

variable (v : Nat)

/-- The postcondition of a thread's step at the meeting rule's front end. -/
abbrev NB (i : Tid) (x : Unit) (V : RV) : Next TM TM K Nat → SA :=
  rdvNextAssn (Iv v) (Po v) (Wt' v) L i x V

/-- A step that is a `pure`, from what its precondition gives. -/
theorem tpure {α : Type} (a : α) {P : SA} {Q : α → SA}
    {QE : SEAssn Nat (Nat × Nat) Nat Nat TErr TM Nat}
    {D : DivPost Nat} (h : ∀ o s hi r, P o s hi r → Q a o s hi r) :
    LTriple L (pure a : SemM TErr TM Nat α) P Q QE D :=
  (LTriple.pure (Q := Q) a).conseq h (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)

/-- Main's creation of the rendezvous: it then holds every slot. -/
theorem triple_m0 (i : Tid) (x : Unit) (V : RV) :
    LTriple L ((prog v).step i .m0) (Iv v i x V .m0) (NB v i x V) (QEk i) (fun _ => True) :=
  tpure _ fun _ _ _ _ ⟨⟨hi, hc, hN⟩, ha⟩ =>
    ⟨trivial, proto v, rfl, rfl, ⟨hi, Nat.zero_le _, by rw [hc], holds_add (proto v) hN _⟩,
      ha⟩

/-- Main's spawns: `A` gets its slot and the cell, `B` and `C` their slots; then main finishes. -/
theorem triple_ms (i : Tid) (x : Unit) (V : RV) (r : Tid) (n : Nat) :
    LTriple L ((prog v).step i (.ms r n)) (Iv v i x V (.ms r n)) (NB v i x V) (QEk i)
      (fun _ => True) := by
  by_cases hn : n < 3
  · have e : (prog v).step i (.ms r n) =
        pure (.spawn (kid r n) mem₀ fun _ => .ms r (n + 1)) := by
      simp [prog, step, hn]
    rw [e]
    refine tpure _ fun o s hi a ⟨⟨hi', hn3, hc, hW⟩, ha⟩ o' _ => ?_
    obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    · obtain ⟨hq, hW', hS⟩ := holds_give (proto v) hW (by decide)
      exact ⟨(), Perms.empty, RdvView.empty.set r tA (some (proto v, 0)), Perms.empty_sub _, hq,
        Res.emp, a, Res.Join.emp_left_iff.2 rfl,
        ⟨⟨hi', by omega, by rw [hc], hW'⟩, rfl⟩, ⟨⟨by rw [hi', hc], hS⟩, ha⟩⟩
    · obtain ⟨hq, hW', hS⟩ := holds_give (proto v) hW (by decide)
      exact ⟨(), Perms.empty, RdvView.empty.set r tB (some (proto v, 0)), Perms.empty_sub _, hq,
        a, Res.emp, join_emp a,
        ⟨⟨hi', by omega, by rw [hc], hW'⟩, ha⟩, ⟨⟨by rw [hi', hc], hS⟩, rfl⟩⟩
    · obtain ⟨hq, hW', hS⟩ := holds_give (proto v) hW (by decide)
      exact ⟨(), Perms.empty, RdvView.empty.set r tC (some (proto v, 0)), Perms.empty_sub _, hq,
        a, Res.emp, join_emp a,
        ⟨⟨hi', by omega, by rw [hc], hW'⟩, ha⟩, ⟨⟨by rw [hi', hc], hS⟩, rfl⟩⟩
  · have e : (prog v).step i (.ms r n) = pure (.done 0) := by simp [prog, step, hn]
    rw [e]
    refine tpure _ fun o s hi a ⟨⟨hi', hn3, _, hW⟩, ha⟩ => ?_
    obtain rfl : n = 3 := by omega
    exact ⟨idle_of_noSlot (noSlot_of_holds _ hW), fun h => absurd (hi'.symm.trans h) (by decide),
      fun _ => ha⟩

/-- `A`'s step: it stores the input into the cell, then arrives, handing the cell in. -/
theorem triple_a (i : Tid) (x : Unit) (V : RV) (r : Tid) :
    LTriple L ((prog v).step i (.a r)) (Iv v i x V (.a r)) (NB v i x V) (QEk i)
      (fun _ => True) := by
  by_cases hf : i = tA ∧ Solo (proto v) V.2.1 r tA 0
  · obtain ⟨rfl, hS⟩ := hf
    refine LTriple.bind (Q := fun _ _ _ _ a => (cell0 v ∗ emp) a)
      ((store_fr (0, 0) v emp _ _).conseq (fun _ _ _ a h => ?_) (fun _ _ _ _ _ h => h)
        (fun _ _ _ _ h => h)) fun _ => ?_
    · obtain ⟨y, hy⟩ := h.2; exact ⟨y, by rw [sep_emp]; exact hy⟩
    · refine tpure _ fun o s hi a ⟨a₁, a₂, h12, h1, h2⟩ => ⟨trivial, proto v, 0, 0, hS.1,
        Nat.le_refl _, Nat.zero_lt_one, by show _ ∈ abc; decide,
        fun _ _ h => absurd h (Nat.not_lt_zero _), rfl, rfl, levelOk_of_solo _ hS _,
        a₁, a₂, h12, ?_,
        fun _ => ⟨⟨solo_set _ hS 1, Or.inl ⟨Or.inl rfl, fun _ => rfl⟩⟩, h2⟩⟩
      show (if tA = tA then cell0 v else emp) a₁
      rw [ite_eq_left rfl]; exact h1
  · exact triple_of_false fun _ _ _ _ h => hf h.1

/-- `B`'s step: it arrives synchronising with nothing, handing in nothing. -/
theorem triple_b (i : Tid) (x : Unit) (V : RV) (r : Tid) :
    LTriple L ((prog v).step i (.b r)) (Iv v i x V (.b r)) (NB v i x V) (QEk i)
      (fun _ => True) := by
  by_cases hf : i = tB ∧ Solo (proto v) V.2.1 r tB 0
  · obtain ⟨rfl, hS⟩ := hf
    refine tpure _ fun o s hi a ⟨_, ha⟩ => ⟨trivial, proto v, 0, 0, hS.1,
      Nat.le_refl _, Nat.zero_lt_one, by show _ ∈ abc; decide,
      fun _ _ h => absurd h (Nat.not_lt_zero _), rfl, rfl, levelOk_of_solo _ hS _,
      Res.emp, a, Res.Join.emp_left_iff.2 rfl, ⟨rfl, ?_⟩,
      fun _ => ⟨⟨solo_set _ hS 1, Or.inl ⟨Or.inr rfl, fun _ => rfl⟩⟩, ha⟩⟩
    show (if tB = tA then cell0 v else emp) Res.emp
    rw [ite_eq_right tB_ne_tA]; rfl
  · exact triple_of_false fun _ _ _ _ h => hf h.1

/-- `C`'s step: it arrives, handing in nothing. -/
theorem triple_c (i : Tid) (x : Unit) (V : RV) (r : Tid) :
    LTriple L ((prog v).step i (.c r)) (Iv v i x V (.c r)) (NB v i x V) (QEk i)
      (fun _ => True) := by
  by_cases hf : i = tC ∧ Solo (proto v) V.2.1 r tC 0
  · obtain ⟨rfl, hS⟩ := hf
    refine tpure _ fun o s hi a ⟨_, ha⟩ => ⟨trivial, proto v, 0, 0, hS.1,
      Nat.le_refl _, Nat.zero_lt_one, by show _ ∈ abc; decide,
      fun _ _ h => absurd h (Nat.not_lt_zero _), rfl, rfl, levelOk_of_solo _ hS _,
      Res.emp, a, Res.Join.emp_left_iff.2 rfl, ?_,
      fun _ => ⟨⟨solo_set _ hS 1, Or.inr ⟨rfl, fun _ => rfl⟩⟩, ha⟩⟩
    show (if tC = tA then cell0 v else emp) Res.emp
    rw [ite_eq_right tC_ne_tA]; rfl
  · exact triple_of_false fun _ _ _ _ h => hf h.1

/-- `C`'s load after the meeting: it reads `v`, and finishes with it and the cell. -/
theorem triple_cl (i : Tid) (x : Unit) (V : RV) :
    LTriple L ((prog v).step i .cl) (Iv v i x V .cl) (NB v i x V) (QEk i) (fun _ => True) := by
  by_cases hf : i = tC ∧ V.2.1.Idle
  · obtain ⟨rfl, hI⟩ := hf
    refine LTriple.bind (Q := fun y _ _ _ a => y = v ∧ (cell0 v ∗ emp) a)
      ((load_fr (0, 0) v emp _ _).conseq (fun _ _ _ a h => by rw [sep_emp]; exact h.2)
        (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)) fun y => ?_
    by_cases hy : y = v
    · subst hy
      exact tpure _ fun o s hi a ⟨_, ha⟩ =>
        ⟨hI, fun _ => ⟨rfl, by rw [sep_emp] at ha; exact ha⟩, fun h => absurd rfl h⟩
    · exact triple_of_false fun _ _ _ _ h => hy h.1
  · exact triple_of_false fun _ _ _ _ h => hf h.1

/-- A worker's end. -/
theorem triple_fin (i : Tid) (x : Unit) (V : RV) (y : Nat) :
    LTriple L ((prog v).step i (.fin y)) (Iv v i x V (.fin y)) (NB v i x V) (QEk i)
      (fun _ => True) :=
  tpure _ fun _ _ _ _ ⟨⟨hne, hI⟩, ha⟩ => ⟨hI, fun h => absurd h hne, fun _ => ha⟩

/-- **Every step of the program** satisfies its triple. -/
theorem triple (i : Tid) (x : Unit) (V : RV) (c : K) :
    LTriple L ((prog v).step i c) (Iv v i x V c) (NB v i x V) (QEk i) (fun _ => True) := by
  cases c with
  | m0 => exact triple_m0 v i x V
  | ms r n => exact triple_ms v i x V r n
  | a r => exact triple_a v i x V r
  | b r => exact triple_b v i x V r
  | c r => exact triple_c v i x V r
  | cl => exact triple_cl v i x V
  | fin y => exact triple_fin v i x V y

end Triples

/-- **The leave of the meeting**: `A` and `B` take out nothing and finish; `C` takes out the cell
holding `v` and goes on to load it. -/
theorem gathered_ok (v : Nat) (i : Tid) (x : Unit) (V : RV) (r : Tid) (n : Nat) (val : List Nat)
    (f : Gather → K) (π : RdvProtocol Nat (Nat × Nat) Nat Nat) (j : Nat) (g : Gather) (o : Orc)
    (s : TM) (hs : List Nat) (a : Res Nat (Nat × Nat) Nat Nat)
    (hv : V.2.1 r i = some (π, j + 1))
    (ha : (Wt' v i x V (.bar (.rdv (.gathered r n val f))) o s hs ∗ π.post j i g) a) :
    Iv v i x V (f g) o s hs a := by
  obtain ⟨a₁, a₂, hj, ⟨⟨hS, hrole⟩, he⟩, hp⟩ := ha
  rw [hS.1] at hv
  simp only [Option.some.injEq, Prod.mk.injEq] at hv
  obtain ⟨rfl, -⟩ := hv
  have e₁ : a₁ = Res.emp := he
  subst e₁
  obtain rfl := Res.Join.emp_left_iff.1 hj
  rcases hrole with ⟨hi, hf⟩ | ⟨rfl, hf⟩
  · rw [hf]
    have hne : i ≠ tC := by rcases hi with rfl | rfl <;> decide
    refine ⟨⟨hne, idle_of_solo (proto v) hS⟩, ?_⟩
    have e : (proto v).post j i g = emp := by
      show (if i = tC then cell0 v else emp) = emp; exact ite_eq_right hne
    rw [e] at hp; exact hp
  · rw [hf]
    refine ⟨⟨rfl, idle_of_solo (proto v) hS⟩, ?_⟩
    have e : (proto v).post j tC g = cell0 v := by
      show (if tC = tC then cell0 v else emp) = cell0 v; exact ite_eq_left rfl
    rw [e] at hp; exact hp

/-- **The handoff's specification** with the meeting rule, by its parts, for input `v`. -/
def spec (v : Nat) : RdvSpec (prog v) Unit where
  S := S0
  Inv := Iv v
  Post := Po v
  Wt := Wt' v
  QE i _ _ _ := QEk i
  D _ _ := True
  G _ _ _ := True
  triple i x V c := by
    simp only [withS_S0]
    exact triple v i x V c
  guar _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  stableInv _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  stablePost _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  stableWt _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  join _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha := sep_elim_left ha fun _ h => False.elim h.1
  wake _ _ _ _ _ _ _ _ _ _ h := False.elim h.1
  gathered i x V r n val f π j g o s hs a hv _ ha :=
    gathered_ok v i x V r n val f π j g o s hs a hv ha

/-- The start: main alone. -/
def k₀ : Cfg TM TM Nat K Nat := Cfg.init mem₀ mem₀ .m0

/-- Main owns cell `(0,0)` of the start's memory. -/
theorem own_cell : own anyCell mem₀ := by
  have ho := own_ownPt mem₀ (· = (0, 0)) (fun _ => 0) (by rintro l rfl; rfl)
  rw [← cellPt_eq_ownPt] at ho
  exact own_mono (fun a h => ⟨0, h⟩) ho

/-- **The invariant at the start**, main alone, holding no slot and owning the cell
(`RdvSpec.init`). -/
theorem start_inv (v : Nat) (po : POrc) :
    PInv (spec v).toRdvPSpec po ((KG K).start ()) k₀ := by
  refine RdvSpec.init (spec v) po () mem₀_wf ?_
  show own (emp ∗ fun a =>
    IvP v Tid.root (Perms.empty, RdvView.empty, 0) .m0 ∧ anyCell a) mem₀
  rw [emp_sep]
  exact own_mono (fun a h => ⟨⟨rfl, rfl, fun _ _ => rfl⟩, h⟩) own_cell

/-- **`C` reads the input**, under every schedule: whenever `C` has finished, unjoined, its result
is `v`, the value `A` stored before handing the cell in at the meeting. -/
theorem c_result (v : Nat) (po : POrc) {l : List (Ev Nat Unit)} {k : Cfg TM TM Nat K Nat}
    (hr : Reach (prog v) po k₀ l k) {th : Thr TM TM Nat K Nat} {y : Nat}
    (hth : k.get tC = some th) (hd : th.status = .done y) (hj : th.joined = false) : y = v := by
  obtain ⟨_, _, hown⟩ := adequacy_done (spec v).toRdvPSpec (start_inv v po) hr hth hd hj
  exact own_elim hown fun _ h => (h.1 rfl).1

/-- **No rendezvous fault, `stuck` included, under every schedule.** -/
theorem no_bar_fault (v : Nat) (po : POrc) {l l' : List (Ev Nat Unit)}
    {k k' : Cfg TM TM Nat K Nat} {i b : Tid} {why : BarFail} (hr : Reach (prog v) po k₀ l k)
    (he : MoveFault (prog v) po k i l' (.bar b why) k') : False :=
  RdvPSpec.no_bar_fault (spec v).toRdvPSpec (start_inv v po) hr he

-- two schedules: `C` ends with the input `42`, `A` and `B` with `0`
#guard outs (prog 42) k₀ [tA, tB, tC] [] == [some 0, some 0, some 42]
#guard outs (prog 42) k₀ [tA, tB, tC] [3, 2, 1, 0, 3, 2, 1, 1] == [some 0, some 0, some 42]

end FVM.Tests.Concurrency.PoolLogic.RdvMemory.Handoff

/-!
## Groups that change at a rendezvous that is not strict

Four peers meet in pairs, then all together, at one rendezvous that is not strict, proved with the
meeting rule (`RdvPSpec`, the pool logic at `rdvGhost`) for every input and under every schedule.
Main creates the rendezvous, not strict and keeping exit order, spawns four peers `P0 … P3` (its
children `1 … 4`) with inputs `v 0 … v 3`, and finishes. Meeting `0` lists `[P0, P1]` and meeting
`1` lists `[P2, P3]`: each peer brings its input and adds its partner's payload, read off the
gather. Meeting `2` lists all four: each brings its pair's sum and finishes with the sum of the
payloads of `P0` and `P2`, read off the gather, which is `v 0 + v 1 + v 2 + v 3`.

Meeting `2`'s list shares threads with meeting `0`'s, none known gone, and `P2`, which attends
meeting `2`, is not listed at meeting `0`, so the lists do not nest (`lists_do_not_nest`): a strict rendezvous's protocol could not have them
(`RdvProtocol.uniform`), and the object itself refuses the regrouping at a strict rendezvous, a
peer of the first pair arriving at the group's meeting while the second pair's meeting is pending
(`clashes`). The protocol is not strict, so `uniform` asks nothing. Nothing is handed in or taken
out but pure facts (`fixedGather`, `fixed_rule`): the values travel in the payloads. The levels,
`0` for the pairs' meetings and `1` for the group's, never decrease along a member's meetings.

Proved: every peer that has finished, unjoined, ends with `v 0 + v 1 + v 2 + v 3`
(`peer_result`), and no rendezvous fault is reached (`no_bar_fault`). Three runs of the scheduler
end with the sum (`outs`).
-/

namespace FVM.Tests.Concurrency.PoolLogic.RdvMemory.Regroup

open FVM FVM.SemM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy MemModel MProp
open FVM.Tests.Concurrency.Pool.Toy (mem₀)
open FVM.Tests.Concurrency.PoolLogic.Logic (L SA QEk mem₀_wf)
open FVM.Tests.Concurrency.PoolLogic.RdvRule (pf RV KG S0 withS_S0 join_emp NoSlot idle_of_noSlot
  other fixedGather fixed_rule outs Solo Holds holds_add noSlot_of_holds holds_give idle_of_solo
  levelOk_of_solo solo_set)
open FVM.Tests.Concurrency.PoolLogic.RdvRule.Butterfly (peer peers idx pick idx_peer drop_peers
  peer_mem)

/-! ### The program -/

/-- **Meeting `j`'s member list**: the first pair at meeting `0`, the second at meeting `1`, all
four peers at meeting `2`. -/
def memOf : Nat → List Tid
  | 0 => [peer 0, peer 1]
  | 1 => [peer 2, peer 3]
  | _ => peers

/-- The meeting peer `l` goes to at stage `k`: its pair's at stage `0`, the group's after. -/
def meetOf (l k : Nat) : Nat := if k = 0 then l / 2 else 2

/-- The position of peer `l`'s slot at stage `k`: no meeting behind it at stage `0`, its pair's
meeting behind it at stage `1`, every meeting behind it at stage `2`. -/
def posOf (l k : Nat) : Nat := if k = 0 then 0 else if k = 1 then l / 2 + 1 else 3

/-- What peer `l` holds after stage `k`'s meeting, holding `x` before it and reading gather `g`:
after its pair's meeting, `x` and its partner's payload; after the group's, the payloads of `P0`
and `P2`. -/
def after (l k x : Nat) (g : Gather) : Nat :=
  if k = 0 then x + other (peer l) g else pick 0 g + pick 2 g

/-- The controls: main creates the rendezvous (`m0`), then has spawned `n` peers (`ms r n`); peer
`l` of rendezvous `r` at stage `k`, holding `x` (`p r l k x`). -/
inductive K where
  /-- main creates the rendezvous -/
  | m0
  /-- main has spawned `n` peers, for rendezvous `r` -/
  | ms (r : Tid) (n : Nat)
  /-- peer `l` of rendezvous `r` at stage `k`, holding `x` -/
  | p (r : Tid) (l k x : Nat)

/-- **What a step of thread `i` at a control ends in**, for inputs `v`: main creates a rendezvous
that is not strict, spawns peer `n` (its child `n + 1`) with input `v n`, for `n < 4`, then
finishes with `0`; at stage `k < 2`, peer `l` meets with the list of stage `k`'s meeting, bringing
what it holds, and resumes with `after`; at stage `2` it finishes with what it holds. -/
def nxOf (v : Nat → Nat) : Tid → K → Next TM TM K Nat
  | _, .m0 => .block (.bar (.rdv (.new false (fun r => .ms r 0) true)))
  | _, .ms r n => if n < 4 then .spawn (.p r n 0 (v n)) mem₀ fun _ => .ms r (n + 1) else .done 0
  | _, .p r l k x =>
    if k < 2 then
      .block (.bar (.rdv (.meet r [] (memOf (meetOf l k)) [x] .sync fun g =>
        .p r l (k + 1) (after l k x g))))
    else .done x

/-- The program, for inputs `v`: pure steps. -/
def prog (v : Nat → Nat) : Prog TM TM TErr Nat K Nat Unit :=
  { L := L, step := fun i c => pure (nxOf v i c), kind := TErr.kind }

/-! ### The protocol -/

/-- The value of peer `l` at stage `k`, for inputs `v`: its input, then its pair's sum, then the
sum of the four inputs. -/
def sv (v : Nat → Nat) : Nat → Nat → Nat
  | 0, l => v l
  | 1, l => v l + v (l ^^^ 1)
  | _, _ => (v 0 + v 1) + (v 2 + v 3)

/-- What thread `t` ends with: main with `0`, a peer with the sum. -/
def res (v : Nat → Nat) (t : Tid) : Nat := if t = Tid.root then 0 else sv v 2 0

/-- What meeting `j` gathers: each member's value at the meeting's stage (`j / 2`), in member
order. -/
def gath (v : Nat → Nat) (j : Nat) : Gather := fixedGather (memOf j) fun t => [sv v (j / 2) (idx t)]

/-- Every member of a meeting is a peer. -/
theorem memOf_peers : ∀ j, ∀ t ∈ memOf j, t ∈ peers := by
  intro j
  unfold memOf
  split <;> decide

/-- **The regrouping's protocol**: the four peers, three meetings (the two pairs, then the group),
not strict and keeping exit order, of levels `0`, `0`, `1`; at meeting `j` each member brings its
value at stage `j / 2`; nothing handed in or taken out but the facts that each member brings that
value and that the meeting gathers those values (`gath`). Not strict, it asks no nesting of the
lists (`uniform`). -/
def proto (v : Nat → Nat) : RdvProtocol Nat (Nat × Nat) Nat Nat where
  slots := peers
  meetings := 3
  level j := j / 2
  strict := false
  exitOrd := true
  key _ := []
  mem := memOf
  pre j t w := pf (w = [sv v (j / 2) (idx t)])
  post j _ g := pf (g = gath v j)
  slots_nodup := by decide
  mem_nodup j _ := by unfold memOf; split <;> decide
  mem_slots j _ t h := memOf_peers j t h
  uniform h := by cases h
  level_mono _ _ _ h _ _ _ := Nat.div_le_div_right h
  rule _ _ _ _ h := fixed_rule h

/-- **The lists do not nest**: meeting `2`'s list shares `P0` with meeting `0`'s, and every member
attends every meeting, so `P0` is known gone at neither; yet `P2`, attending meeting `2`, is not
listed at meeting `0`. So a protocol with these lists cannot be strict (`RdvProtocol.uniform`). -/
theorem lists_do_not_nest :
    ¬ ∀ j j', j < j' → j' < 3 →
      (∃ u, u ∈ memOf j ∧ u ∈ memOf j' ∧ ¬ RdvProtocol.GoneAt memOf memOf u j ∧
        ¬ RdvProtocol.GoneAt memOf memOf u j') → ∀ t ∈ memOf j', t ∈ memOf j := fun h =>
  absurd (h 0 2 (by decide) (by decide)
    ⟨peer 0, by decide, by decide, fun hg => by
      obtain ⟨j₀, hlt, -⟩ := hg (peer 0) (by decide)
      omega, fun hg => by
      obtain ⟨_, -, -, hm, hn⟩ := hg (peer 0) (by decide)
      exact hn hm⟩ (peer 2) (by decide)) (by decide)

/-- **Whether the object refuses the regrouping**: at a rendezvous strict when `st`, `P2` arrives
at its pair's meeting, then `P0` at the group's while `P2`'s arrival pends; whether that arrival
faults with `diverge`. -/
def clashes (st : Bool) : Bool :=
  match (Rdv.mk' Tid.root st true).meet (peer 2) [] (memOf 1) [1] with
  | .ok (o, _) => match o.meet (peer 0) [] (memOf 2) [2] with
    | .error .diverge => true
    | _ => false
  | .error _ => false

-- a strict rendezvous refuses the regrouping, one that is not strict takes it
#guard clashes true
#guard !clashes false

-- inputs 1, 10, 100, 1000: the pairs' meetings gather the inputs, the group's the pairs' sums
#guard gath (fun n => 10 ^ n) 0 == [(peer 0, [1]), (peer 1, [10])]
#guard gath (fun n => 10 ^ n) 1 == [(peer 2, [100]), (peer 3, [1000])]
#guard gath (fun n => 10 ^ n) 2 ==
  [(peer 0, [11]), (peer 1, [11]), (peer 2, [1100]), (peer 3, [1100])]
#guard (List.range 4).all fun l => after l 1 (sv (fun n => 10 ^ n) 1 l)
  (gath (fun n => 10 ^ n) 2) == 1111

/-- No meeting from `a` to before `b` lists `t`, from the bounded statement, which `decide`
checks. -/
theorem skip_of_bounded {a b : Nat} {t : Tid} (h : ∀ j' < b, a ≤ j' → t ∉ memOf j') :
    ∀ j', a ≤ j' → j' < b → t ∉ memOf j' := fun j' h1 h2 => h j' h2 h1

/-- **Where peer `l` goes at stage `k < 2`**: its slot's position is at most the meeting's, which
is one of the protocol's and lists it, no meeting in between lists it, the meeting's stage is `k`,
and the meeting is right behind the slot's position at stage `k + 1`. -/
theorem meet_facts {l k : Nat} (hl : l < 4) (hk : k < 2) :
    posOf l k ≤ meetOf l k ∧ meetOf l k < 3 ∧ peer l ∈ memOf (meetOf l k) ∧
      (∀ j', posOf l k ≤ j' → j' < meetOf l k → peer l ∉ memOf j') ∧ meetOf l k / 2 = k ∧
      posOf l (k + 1) = meetOf l k + 1 := by
  obtain rfl | rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  all_goals obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  all_goals exact ⟨by decide, by decide, by decide, skip_of_bounded (by decide), by decide,
    by decide⟩

/-- **What a peer reads of stage `k`'s meeting**: its value at stage `k + 1`. -/
theorem after_gath (v : Nat → Nat) {l k : Nat} (hl : l < 4) (hk : k < 2) :
    after l k (sv v k l) (gath v (meetOf l k)) = sv v (k + 1) l := by
  obtain rfl | rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  all_goals obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  all_goals rfl

/-- What thread `i` knows at a control, with view `V`. Main: it is the root; before the creation,
its count is `0` and it holds no slot; having spawned `n` peers, its count is `n + 1` and it holds
the slots of the peers not spawned yet. Peer `l` at stage `k`: it is `peer l`, holds its value at
stage `k`, and its slot alone, at its position at stage `k`. -/
def IvP (v : Nat → Nat) (i : Tid) (V : RV) : K → Prop
  | .m0 => i = Tid.root ∧ V.2.2 = 0 ∧ NoSlot V.2.1
  | .ms r n => i = Tid.root ∧ n ≤ 4 ∧ V.2.2 = n + 1 ∧ Holds (proto v) V.2.1 r (peers.drop n)
  | .p r l k x => l < 4 ∧ i = peer l ∧ k ≤ 2 ∧ x = sv v k l ∧ Solo (proto v) V.2.1 r i (posOf l k)

/-- Peer `l` waits for stage `k`'s meeting, its slot at its position at stage `k + 1`, to resume
with what it reads of the gather. -/
def WtP (v : Nat → Nat) (i : Tid) (V : RV) : Wait TM K Nat → Prop
  | .bar (.rdv (.gathered r _ _ f)) => ∃ l k, l < 4 ∧ i = peer l ∧ k < 2 ∧
    Solo (proto v) V.2.1 r i (posOf l (k + 1)) ∧ ∀ g, f g = .p r l (k + 1) (after l k (sv v k l) g)
  | _ => False

/-- The threads' assertions: what they know, owning nothing. -/
def Iv (v : Nat → Nat) (i : Tid) (_ : Unit) (V : RV) (c : K) : SA :=
  fun _ _ _ => pf (IvP v i V c)

/-- Each thread finishes with its result (`res`). -/
def Po (v : Nat → Nat) (i : Tid) (_ : Unit) (y : Nat) : SA := fun _ _ _ => pf (y = res v i)

/-- The threads' assertions when blocked, owning nothing. -/
def Wt' (v : Nat → Nat) (i : Tid) (_ : Unit) (V : RV) (w : Wait TM K Nat) : SA :=
  fun _ _ _ => pf (WtP v i V w)

/-- A step that is a `pure`, from what its precondition gives. -/
theorem triple_pure (v : Nat → Nat) (i : Tid) (x : Unit) (V : RV) (c : K)
    (h : ∀ o s hi r, Iv v i x V c o s hi r →
      nxK (KG K) L (Iv v) (Po v) (Wt' v) i x V (nxOf v i c) o s hi r) :
    LTriple L ((prog v).step i c) (Iv v i x V c) (nxK (KG K) L (Iv v) (Po v) (Wt' v) i x V)
      (QEk i) (fun _ => True) :=
  (LTriple.pure (Q := nxK (KG K) L (Iv v) (Po v) (Wt' v) i x V) (nxOf v i c)).conseq h
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)

/-- **Every step of the program** ends as its assertion says. -/
theorem nx_ok (v : Nat → Nat) (i : Tid) (x : Unit) (V : RV) (c : K) (o : Orc) (s : TM)
    (hi : List Nat) (a : Res Nat (Nat × Nat) Nat Nat) (h : Iv v i x V c o s hi a) :
    nxK (KG K) L (Iv v) (Po v) (Wt' v) i x V (nxOf v i c) o s hi a := by
  obtain ⟨hp, ha⟩ := h
  cases c with
  | m0 =>
    obtain ⟨rfl, hc, hN⟩ := hp
    exact ⟨proto v, rfl, rfl, ⟨rfl, Nat.zero_le _, by rw [hc], holds_add (proto v) hN _⟩, ha⟩
  | ms r n =>
    obtain ⟨rfl, hn4, hc, hW⟩ := hp
    by_cases hn : n < 4
    · have e : nxOf v Tid.root (.ms r n) = .spawn (.p r n 0 (v n)) mem₀ fun _ => .ms r (n + 1) :=
        ite_eq_left hn
      rw [e]
      intro t _ _ ⟨_, ht⟩
      have ht' : t = peer n := by rw [ht, hc]
      subst ht'
      obtain ⟨hd, hnm⟩ := drop_peers hn
      rw [hd] at hW
      obtain ⟨hq, hW', hS⟩ := holds_give (proto v) hW hnm
      exact ⟨(), (Perms.empty, RdvView.empty.set r (peer n) (some (proto v, 0))),
        ⟨Perms.empty_sub _, hq⟩, a, Res.emp, join_emp a,
        ⟨⟨rfl, by omega, by show V.2.2 + 1 = _; omega, hW'⟩, ha⟩,
        ⟨⟨hn, rfl, Nat.zero_le _, rfl, hS⟩, rfl⟩⟩
    · have e : nxOf v Tid.root (.ms r n) = .done 0 := ite_eq_right hn
      rw [e]
      exact ⟨(ite_eq_left rfl).symm, ha⟩
  | p r l k y =>
    obtain ⟨hl, rfl, hk2, hy, hS⟩ := hp
    by_cases hk : k < 2
    · have e : nxOf v (peer l) (.p r l k y) = .block (.bar (.rdv (.meet r []
          (memOf (meetOf l k)) [y] .sync fun g => .p r l (k + 1) (after l k y g)))) :=
        ite_eq_left hk
      rw [e]
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := meet_facts hl hk
      refine ⟨proto v, posOf l k, meetOf l k, hS.1, h1, h2, h3, h4, rfl, rfl,
        levelOk_of_solo _ hS _, Res.emp, a, Res.Join.emp_left_iff.2 rfl,
        ⟨?_, rfl⟩, fun _ => ⟨⟨l, k, hl, rfl, hk, ?_, fun _ => by rw [hy]⟩, ha⟩⟩
      · show [y] = [sv v (meetOf l k / 2) (idx (peer l))]
        rw [h5, idx_peer, hy]
      · rw [h6]; exact solo_set _ hS _
    · have e : nxOf v (peer l) (.p r l k y) = .done y := ite_eq_right hk
      rw [e]
      obtain rfl : k = 2 := by omega
      exact ⟨by rw [hy]; exact (ite_eq_right (Tid.child_ne_root _ _)).symm, ha⟩

/-- **Every step ends as the component allows**: a thread finishes only with no meeting ahead. -/
theorem end_ok (v : Nat → Nat) (i : Tid) (V : RV) (c : K) (h : IvP v i V c) :
    RdvEndOk V.2.1 (nxOf v i c) := by
  cases c with
  | m0 => trivial
  | ms r n =>
    obtain ⟨_, hn4, _, hW⟩ := h
    by_cases hn : n < 4
    · have e : nxOf v i (.ms r n) = .spawn (.p r n 0 (v n)) mem₀ fun _ => .ms r (n + 1) :=
        ite_eq_left hn
      rw [e]; trivial
    · have e : nxOf v i (.ms r n) = .done 0 := ite_eq_right hn
      rw [e]
      obtain rfl : n = 4 := by omega
      exact idle_of_noSlot (noSlot_of_holds _ hW)
  | p r l k y =>
    obtain ⟨_, _, hk2, _, hS⟩ := h
    by_cases hk : k < 2
    · have e : nxOf v i (.p r l k y) = .block (.bar (.rdv (.meet r []
          (memOf (meetOf l k)) [y] .sync fun g => .p r l (k + 1) (after l k y g)))) :=
        ite_eq_left hk
      rw [e]; trivial
    · have e : nxOf v i (.p r l k y) = .done y := ite_eq_right hk
      rw [e]
      obtain rfl : k = 2 := by omega
      exact idle_of_solo (proto v) hS

/-- **The regrouping's specification** with the meeting rule, for inputs `v`. -/
def spec (v : Nat → Nat) : RdvPSpec (prog v) Unit where
  S := S0
  Inv := Iv v
  Post := Po v
  Wt := Wt' v
  QE i _ _ _ := QEk i
  D _ _ := True
  G _ _ _ := True
  triple i x V c := by
    simp only [withS_S0]
    exact triple_pure v i x V c (nx_ok v i x V c)
  guar _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  stable _ _ _ _ _ st _ _ _ _ _ _ _ _ h := by
    rcases st with c | r | (⟨t, f⟩ | ⟨q, c⟩ | (_ | _ | _ | _ | _ | _ | (_ | _ | _ | _)) | ⟨t, c⟩) <;>
      exact h
  join _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha := sep_elim_left ha fun _ h => False.elim h.1
  wake _ _ _ _ _ _ _ _ _ _ h := False.elim h.1
  ends i _ V c _ _ _ _ nx _ _ hown hr := by
    simp only [prog, SemM.run_pure, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at hr
    obtain ⟨-, rfl, -⟩ := hr
    exact end_ok v i V c (own_elim hown fun _ h => sep_elim_right h fun _ h => h.1)
  ob i x V r n _ f π j g o s hs a hv _ ha := by
    obtain ⟨a₁, a₂, hj, ⟨⟨l, k, hl, rfl, hk, hS, hf⟩, he⟩, hp⟩ := ha
    rw [hS.1] at hv
    simp only [Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨rfl, hjk⟩ := hv
    obtain ⟨-, -, -, -, -, h6⟩ := meet_facts hl hk
    obtain rfl : j = meetOf l k := by omega
    obtain ⟨rfl, hp⟩ := hp
    rw [hf]
    refine ⟨⟨hl, rfl, hk, after_gath v hl hk, hS⟩, ?_⟩
    subst he
    rw [Res.Join.emp_left_iff.1 hj]
    exact hp

/-- The start: main alone. -/
def k₀ : Cfg TM TM Nat K Nat := Cfg.init mem₀ mem₀ .m0

/-- **The invariant at the start**, main alone, holding no slot and owning nothing. -/
theorem start_inv (v : Nat → Nat) (po : POrc) : PInv (spec v) po ((KG K).start ()) k₀ := by
  refine PInv.init (spec v) po () mem₀_wf ?_
  show own (emp ∗ pf (IvP v Tid.root (Perms.empty, RdvView.empty, 0) .m0)) mem₀
  rw [emp_sep]
  exact ⟨Res.emp, view mem₀, (Res.Join.emp_left_iff.2 rfl).comm, ⟨rfl, rfl, fun _ _ => rfl⟩, rfl⟩

/-- **Every peer ends with the sum of the four inputs**, under every schedule: whenever peer `l`
has finished, unjoined, its result is `v 0 + v 1 + v 2 + v 3`. -/
theorem peer_result (v : Nat → Nat) (po : POrc) {l : List (Ev Nat Unit)}
    {k : Cfg TM TM Nat K Nat} (hr : Reach (prog v) po k₀ l k) {ln : Nat}
    {th : Thr TM TM Nat K Nat} {y : Nat} (hth : k.get (peer ln) = some th)
    (hd : th.status = .done y) (hj : th.joined = false) : y = v 0 + v 1 + v 2 + v 3 := by
  obtain ⟨_, _, hown⟩ := adequacy_done (spec v) (start_inv v po) hr hth hd hj
  rw [own_elim hown fun _ h => h.1, res, ite_eq_right (Tid.child_ne_root _ _)]
  show (v 0 + v 1) + (v 2 + v 3) = _
  omega

/-- **No rendezvous fault under every schedule**: no peer arrives without its slot, with a list
that does not name it or after a quit, and no quit breaks exit order. -/
theorem no_bar_fault (v : Nat → Nat) (po : POrc) {l l' : List (Ev Nat Unit)}
    {k k' : Cfg TM TM Nat K Nat} {i b : Tid} {why : BarFail} (hr : Reach (prog v) po k₀ l k)
    (he : MoveFault (prog v) po k i l' (.bar b why) k') : False :=
  RdvPSpec.no_bar_fault (spec v) (start_inv v po) hr he

-- three schedules: every peer ends with 1 + 10 + 100 + 1000
#guard outs (prog fun n => 10 ^ n) k₀ peers [] == List.replicate 4 (some 1111)
#guard outs (prog fun n => 10 ^ n) k₀ peers [4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 2, 2, 1] ==
  List.replicate 4 (some 1111)
#guard outs (prog fun n => 10 ^ n) k₀ peers [1, 3, 0, 2, 4, 1, 1, 3, 0, 2, 4, 3] ==
  List.replicate 4 (some 1111)

end FVM.Tests.Concurrency.PoolLogic.RdvMemory.Regroup
