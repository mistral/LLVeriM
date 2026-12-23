import FVM.Tests.Concurrency.PoolLogic.SyncRule
import FVM.Tests.Concurrency.PoolLogic.Agreed
import FVM.Libraries.Concurrency.PoolLogic.AgreedMeet

/-!
# Tests of agreed groups closed at a meeting: a program

A toy program of the pool tests whose two threads write one value into a cell with no order
between their writes, between two meetings of a rendezvous, the second of which closes the group;
proved with the rule (`AgMSpec`, `PoolLogic.AgreedMeet`) under every schedule.

* **main** owns the cell (0,0); it creates a rendezvous of members `A` and `B` (its child `0`, two
  meetings listing both, `pr`), spawns `A` (child `1`), passing it the cell and its slot, then `B`
  (child `2`), passing it its slot, and finishes with `0`;
* **`A`** opens the group on the cell, of value `5` (`AgMAct.opn`), and arrives at meeting `0`, in
  one step; then it writes `5` into the cell, borrowing it from the group (`AgMAct.stay`), and
  arrives at meeting `1`, which closes the group, in one step; then it takes its share, the cell in
  full (`AgMAct.take`), reads it and finishes with what it read;
* **`B`** arrives at meeting `0`; writes `5` into the cell, borrowing it from the group, and
  arrives at meeting `1`; then finishes with `0`.

The plan (`apl`) names the group meeting `1` closes: opened before meeting `0` by `A`, members `A`
and `B`, the cell (0,0) of value `5`; `A` takes the cell in full out of the closing meeting, `B`
nothing. Each arrival owes the groups what `AgMArrive` says: `A`'s at meeting `0` that it opened
the group, each member's at meeting `1` that it wrote the cell, which the act of the step that
arrives records in the thread's view just before.

Proved under every schedule: `A` finishes with `5` (`A_result`), the value both threads wrote,
though their writes have no order; no barrier or rendezvous fault (`no_bar_fault`). The program is
also run under a few schedules (`outs`).
-/

namespace FVM.Tests.Concurrency.PoolLogic.AgreedMeetRun

open FVM FVM.SemM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy MemModel MProp
open FVM.Tests.Concurrency.Pool.Toy (mem₀ acc)
open FVM.Tests.Concurrency.PoolLogic.Logic (L MP SA QEk store_fr load_fr mem₀_wf own_ownPt
  triple_of_false)
open FVM.Tests.Concurrency.PoolLogic.RdvRule (ch join_emp NoSlot idle_of_noSlot outs Solo Holds
  holds_add noSlot_of_holds holds_give idle_of_solo levelOk_of_solo solo_set)
open FVM.Tests.Concurrency.PoolLogic.SyncRule (SV BNone)
open FVM.Tests.Concurrency.PoolLogic.Agreed (W₀ V₀ ownPt_W₀ emp_split sep_emp_r sep_emp_r')

/-! ## The rendezvous and the plan -/

/-- Member `A`, main's child `1` (after the rendezvous, its child `0`). -/
abbrev tA : Tid := ch 1

/-- Member `B`, main's child `2`. -/
abbrev tB : Tid := ch 2

/-- `A` and `B` are distinct. -/
theorem tA_ne_tB : tA ≠ tB := by decide

/-- **The rendezvous's protocol**: members `A` and `B`, two meetings listing both, of level `0`,
nothing handed in or taken out. -/
def pr : RdvProtocol Nat (Nat × Nat) Nat Nat where
  slots := [tA, tB]
  meetings := 2
  level _ := 0
  strict := false
  exitOrd := false
  key _ := []
  mem _ := [tA, tB]
  pre _ _ _ := emp
  post _ _ _ := emp
  slots_nodup := by decide
  mem_nodup _ _ := by decide
  mem_slots _ _ _ h := h
  uniform h := by cases h
  level_mono _ _ _ _ _ _ _ := Nat.le_refl 0
  rule _ _ _ _ h := h

/-- **The group meeting `1` closes**: opened before meeting `0` by `A`, members `A` and `B`, the
cell (0,0) of value `5`; `A` takes the cell in full out of the closing meeting, `B` nothing. -/
def Ag : AgMeet Nat (Nat × Nat) Nat Nat where
  openAt := 0
  opener := tA
  W := W₀
  V := V₀
  M := [tA, tB]
  out t := if t = tA then ownPt W₀ (fun _ => Perm.full) V₀ else emp

open Classical in
/-- **The plan**: at `pr`, meeting `1` closes `Ag`; nothing else. -/
noncomputable def apl : AgPlan Nat (Nat × Nat) Nat Nat where
  grp π j := if π = pr ∧ j = 1 then some Ag else none
  lt π j A h := by
    split at h
    · rename_i e; obtain ⟨rfl, rfl⟩ := e; cases h; exact ⟨by decide, by decide⟩
    · cases h
  opener_live π j A h := by
    split at h
    · rename_i e; obtain ⟨rfl, rfl⟩ := e; cases h; simp [pr, Ag]
    · cases h
  M_ne π j A h := by
    split at h
    · cases h; simp [Ag]
    · cases h
  M_live π j A h := by
    split at h
    · rename_i e; obtain ⟨rfl, rfl⟩ := e; cases h; intro t ht; exact ⟨ht, ht⟩
    · cases h
  cover π j A h := by
    split at h
    · cases h; exact AgPlan.cover_whole (by simp [Ag]) fun _ _ hl => hl
    · cases h
  split π j A h r hr := by
    split at h
    · rename_i e; obtain ⟨rfl, rfl⟩ := e; cases h
      refine ⟨r, Res.emp, (Res.Join.emp_left_iff.2 rfl).comm, by simpa [Ag] using hr, ?_⟩
      refine ⟨Res.emp, Res.emp, Res.Join.emp_left_iff.2 rfl, ?_, rfl⟩
      simp [Ag, Ne.symm tA_ne_tB, emp]
    · cases h

/-- The plan names `Ag` at `pr`'s meeting `1`. -/
theorem apl_grp : apl.grp pr 1 = some Ag := by
  simp [apl]

/-- **What the plan names**: `Ag`, at `pr`'s meeting `1`, and nothing else. -/
theorem apl_inv {π : RdvProtocol Nat (Nat × Nat) Nat Nat} {j : Nat}
    {A : AgMeet Nat (Nat × Nat) Nat Nat} (h : apl.grp π j = some A) :
    π = pr ∧ j = 1 ∧ A = Ag := by
  simp only [apl] at h
  split at h
  · rename_i e; cases h; exact ⟨e.1, e.2, rfl⟩
  · cases h

/-- The group's cells at values `u` are the cell (0,0) at `u (0, 0)`. -/
theorem ag_pt {u : Nat × Nat → Nat} {a : Res Nat (Nat × Nat) Nat Nat} :
    ownPt Ag.W (fun _ => Perm.full) u a ↔ cellPt (0, 0) Perm.full (u (0, 0)) a := by
  rw [show Ag.W = W₀ from rfl, ownPt_W₀]

/-- **A member, its slot alone between the meetings, may write the group** closed at meeting `1`. -/
theorem writes_of {W : RdvView Nat (Nat × Nat) Nat Nat} {r i : Tid} (hS : Solo pr W r i 1)
    (hi : i = tA ∨ i = tB) : AgMWrites apl W (r, 1) pr Ag := by
  refine ⟨apl_grp, ⟨i, 1, hS.1, by rcases hi with rfl | rfl <;> simp [Ag], Nat.one_pos,
    Nat.le_refl 1⟩, fun t π' p' h => ?_⟩
  by_cases ht : t = i
  · subst ht; rw [hS.1] at h; cases h; rfl
  · rw [hS.2 r t (fun e => ht e.2)] at h; cases h

/-- **`A`, its slot alone past the closing meeting, may take its share.** -/
theorem takes_of {W : RdvView Nat (Nat × Nat) Nat Nat} {r : Tid} (hS : Solo pr W r tA 2) :
    AgMTakes apl W tA (r, 1) pr Ag :=
  ⟨apl_grp, ⟨2, hS.1, show 1 < 2 by decide⟩, show tA ∈ [tA, tB] by decide⟩

/-! ## The program -/

/-- The controls: main creates the rendezvous (`m0`), spawns `A` (`m1 r`), spawns `B` (`m2 r`),
finishes (`m3`); `A` opens the group and meets (`a0 r`), writes and meets (`a1 r`), takes its share
and reads (`a2 r`); `B` meets (`b0 r`), writes and meets (`b1 r`); a thread finishes with `y`
(`fin y`). -/
inductive K where
  /-- main creates the rendezvous -/
  | m0
  /-- main spawns `A`, having created rendezvous `r` -/
  | m1 (r : Tid)
  /-- main spawns `B` -/
  | m2 (r : Tid)
  /-- main finishes -/
  | m3
  /-- `A` opens the group and arrives at meeting `0` of `r` -/
  | a0 (r : Tid)
  /-- `A` writes the cell and arrives at meeting `1` -/
  | a1 (r : Tid)
  /-- `A` takes its share, reads the cell and finishes with it -/
  | a2 (r : Tid)
  /-- `B` arrives at meeting `0` of `r` -/
  | b0 (r : Tid)
  /-- `B` writes the cell and arrives at meeting `1` -/
  | b1 (r : Tid)
  /-- a thread finishes with `y` -/
  | fin (y : Nat)

/-- An arrival of a member at a meeting of `r`, with member list `[A, B]` and nothing brought, to
resume at `c`. -/
abbrev meet (r : Tid) (c : K) : Next TM TM K Nat :=
  .block (.bar (.rdv (.meet r [] [tA, tB] [] .sync fun _ => c)))

/-- The steps. -/
def step : Tid → K → SemM TErr TM Nat (Next TM TM K Nat)
  | _, .m0 => pure (.block (.bar (.rdv (.new false (fun r => .m1 r) false))))
  | _, .m1 r => pure (.spawn (.a0 r) mem₀ fun _ => .m2 r)
  | _, .m2 r => pure (.spawn (.b0 r) mem₀ fun _ => .m3)
  | _, .m3 => pure (.done 0)
  | _, .a0 r => pure (meet r (.a1 r))
  | _, .a1 r => acc (.store (0, 0) 5) >>= fun _ => pure (meet r (.a2 r))
  | _, .a2 _ => acc (.load (0, 0)) >>= fun v => pure (.done v)
  | _, .b0 r => pure (meet r (.b1 r))
  | _, .b1 r => acc (.store (0, 0) 5) >>= fun _ => pure (meet r (.fin 0))
  | _, .fin y => pure (.done y)

/-- The program. -/
def prog : Prog TM TM TErr Nat K Nat Unit := { L := L, step, kind := TErr.kind }

/-! ## The specification -/

/-- The groups' view over the toy's cells. -/
abbrev GV := AgMV (Nat × Nat)

/-- The component of the rule over the toy, with unit indices, at the plan. -/
local notation "KG" => agMeetGhost (σ := TM) (μ := TM) (E := Nat) (C := K) (R := Nat) (Blk := Nat)
  (Loc := Nat × Nat) (Cell := Nat) (Info := Nat) Unit BarCarry.none RdvCarry.none apl

/-- What thread `i` knows at a control, at view `V` of the combined component and `q` of the
groups. Main: it is the root, holds no barrier entry, and its count names its next child; it holds
no slot before the creation, then the slots of the members not spawned yet. `A` and `B`: each holds
its own slot alone, at the meeting it arrives at next; `A` sees the group not opened before it
opens it, and its share not taken until it takes it. At `B`'s end: its value is `0` and no slot has
a meeting ahead. -/
def IvP (i : Tid) (V : SV) (q : GV) : K → Prop
  | .m0 => i = Tid.root ∧ V.2.2.2 = 0 ∧ BNone V.2.1 ∧ NoSlot V.2.2.1
  | .m1 r => i = Tid.root ∧ V.2.2.2 = 1 ∧ BNone V.2.1 ∧ Holds pr V.2.2.1 r [tA, tB]
  | .m2 r => i = Tid.root ∧ V.2.2.2 = 2 ∧ BNone V.2.1 ∧ Holds pr V.2.2.1 r [tB]
  | .m3 => i = Tid.root ∧ BNone V.2.1 ∧ NoSlot V.2.2.1
  | .a0 r => i = tA ∧ BNone V.2.1 ∧ Solo pr V.2.2.1 r tA 0 ∧ q (r, 1) = AgMTv.none
  | .a1 r => i = tA ∧ BNone V.2.1 ∧ Solo pr V.2.2.1 r tA 1 ∧ (q (r, 1)).taken = false
  | .a2 r => i = tA ∧ BNone V.2.1 ∧ Solo pr V.2.2.1 r tA 2 ∧ (q (r, 1)).taken = false
  | .b0 r => i = tB ∧ BNone V.2.1 ∧ Solo pr V.2.2.1 r tB 0
  | .b1 r => i = tB ∧ BNone V.2.1 ∧ Solo pr V.2.2.1 r tB 1
  | .fin y => i = tB ∧ y = 0 ∧ BNone V.2.1 ∧ V.2.2.1.Idle

/-- The cell (0,0) in full, at some value. -/
def cell : MP := fun r => ∃ x, cellPt (0, 0) Perm.full x r

/-- What a thread owns at a control: the cell, for main until it spawns `A` and for `A` until it
opens the group; nothing otherwise. -/
def IvR : K → MP
  | .m0 => cell
  | .m1 _ => cell
  | .a0 _ => cell
  | _ => emp

/-- The threads' assertions: what they know, owning what `IvR` says. -/
def Iv (i : Tid) (_ : Unit) (V : SV × GV) (c : K) : SA :=
  fun _ _ _ r => IvP i V.1 V.2 c ∧ IvR c r

/-- `A` finishes with `5`, owning the cell, which holds `5`; the others own nothing. -/
def Po (i : Tid) (_ : Unit) (y : Nat) : SA :=
  fun _ _ _ r => (i = tA → y = 5 ∧ cellPt (0, 0) Perm.full 5 r) ∧ (i ≠ tA → emp r)

/-- A thread waits only for a meeting of a rendezvous whose slot it holds under `pr`, with its
assertion at its resumption whatever the gather. -/
def Wt' (i : Tid) (x : Unit) (V : SV × GV) : Wait TM K Nat → SA
  | .bar (.rdv (.gathered r _ _ f)) => fun o s h a =>
    (∃ p, V.1.2.2.1 r i = some (pr, p)) ∧ ∀ g, Iv i x V (f g) o s h a
  | _ => fun _ _ _ _ => False

/-- The steps that write or take: the writes use the group meeting `1` closes, and so does `A`'s
take. -/
def Us : Tid → Unit → SV × GV → K → Option AgMUse
  | _, _, _, .a1 r => some (.w (r, 1))
  | _, _, _, .b1 r => some (.w (r, 1))
  | _, _, _, .a2 r => some (.take (r, 1))
  | _, _, _, _ => none

/-- The postcondition of a step under the rule, for this specification. -/
abbrev PostM (i : Tid) (x : Unit) (V : SV × GV) (us : Option AgMUse)
    (u : Option (Nat × Nat → Nat)) : Next TM TM K Nat → SA := fun nx o s h =>
  (emp : MP) ∗ fun r => ∃ e : AgMAct (Nat × Nat) Nat,
    (AgMAct.back apl V.1.2.2.1 V.2 i us u e ∗
      nxK KG L Iv Po Wt' i x (V.1, AgMAct.view apl V.1.2.2.1 V.2 us e) nx o s h) r

/-- Building a postcondition: what the act gives back from one part, the assertion after it from
the other. -/
theorem post_build {Y : Type} {A B : Y → MP} {r a b : Res Nat (Nat × Nat) Nat Nat} (y : Y)
    (hj : Res.Join a b r) (hA : A y a) (hB : B y b) :
    ((emp : MP) ∗ fun r => ∃ y, (A y ∗ B y) r) r :=
  ⟨Res.emp, r, Res.Join.emp_left_iff.2 rfl, rfl, y, a, b, hj, hA, hB⟩

/-- A barrier view with no entry has every entry's phases over. -/
theorem bnone_idle {W : BarView Nat (Nat × Nat) Nat Nat} (h : BNone W) : W.Idle :=
  fun b s _ _ h' => by rw [h b s] at h'; cases h'

/-- **What an arrival at a meeting of `r` owes the groups**, for a member holding its slot alone at
position `p`: at meeting `0`, `A` has opened the group; at meeting `1`, the member wrote the
cell. -/
theorem arrive_of {i r : Tid} {V : SV} {q : GV} {p : Nat} {f : Gather → K}
    (hS : Solo pr V.2.2.1 r i p) (hi : i = tA ∨ i = tB)
    (hop : p = 0 → i = tA → (q (r, 1)).op = true) (hws : p = 1 → (q (r, 1)).ws (0, 0)) :
    AgMArrive apl i V q (.rdv (.meet r [] [tA, tB] [] .sync f)) := by
  intro π p' j' hv hpj _ _ hfirst j A hA
  rw [hS.1] at hv
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hv)
  obtain ⟨-, rfl, rfl⟩ := apl_inv hA
  have hjp : j' = p := by
    refine Classical.byContradiction fun hne => hfirst p (Nat.le_refl _) (by omega) ?_
    show i ∈ [tA, tB]
    rcases hi with rfl | rfl <;> decide
  subst hjp
  refine ⟨fun h0 h1 => hop h0.symm h1.symm, fun h1 _ l hl _ => ?_⟩
  have hl' : l = (0, 0) := hl
  subst hl'
  exact hws h1.symm

/-- **An arrival at a meeting of `r`**, by a member holding its slot alone at position `p`, before
the last meeting, holding no barrier entry and owing the groups what it owes: the request
assertion, given its assertion at its resumption with the slot at `p + 1`. -/
theorem meet_ok {i : Tid} {x : Unit} {V : SV} {q : GV} {r : Tid} {p : Nat} {c : K} {o : Orc}
    {s : TM} {hi : List Nat} {a : Res Nat (Nat × Nat) Nat Nat} (hi' : i = tA ∨ i = tB)
    (hp : p < 2) (hB : BNone V.2.1) (hS : Solo pr V.2.2.1 r i p)
    (harr : AgMArrive apl i V q (.rdv (.meet r [] [tA, tB] [] .sync fun _ => c)))
    (hc : Iv i x ((V.1, V.2.1, V.2.2.1.set r i (some (pr, p + 1)), V.2.2.2), q) c o s hi a) :
    nxK KG L Iv Po Wt' i x (V, q) (meet r c) o s hi a := by
  refine ⟨harr, syncRequestAssn_meet_of (carryIn := BarCarry.none.carryIn) ?_
    ⟨pr, p, p, hS.1, Nat.le_refl _, hp, ?_, fun _ h1 h2 => absurd h2 (by omega), rfl, rfl,
      levelOk_of_solo _ hS _, Res.emp, a, Res.Join.emp_left_iff.2 rfl, rfl,
      fun _ => ⟨⟨p + 1, by simp [RdvView.set]⟩, fun _ => hc⟩⟩⟩
  · intro _ _ _ _ _ _ _ _ b s' _ _ hb
    rw [hB b s'] at hb; cases hb
  · show i ∈ [tA, tB]
    rcases hi' with rfl | rfl <;> decide

/-- A step that is a `pure` and uses no group, from what its precondition gives: it gives nothing
back and keeps its view of the groups. -/
theorem triple_plain (i : Tid) (x : Unit) (V : SV × GV) (c : K) (nx : Next TM TM K Nat)
    (u : Option (Nat × Nat → Nat)) (QE : SEAssn Nat (Nat × Nat) Nat Nat TErr TM Nat)
    (D : DivPost Nat)
    (h : ∀ o s hi r, Iv i x V c o s hi r → nxK KG L Iv Po Wt' i x V nx o s hi r) :
    LTriple L (pure nx : SemM TErr TM Nat (Next TM TM K Nat))
      (fun o s h => (emp : MP) ∗ (AgMV.lent apl V.1.2.2.1 V.2 i none u ∗ Iv i x V c o s h))
      (PostM i x V none u) QE D := by
  refine (LTriple.pure (Q := PostM i x V none u) nx).conseq ?_ (fun _ _ _ _ _ h => h)
    (fun _ _ _ _ h => h)
  rintro o s hi r ⟨a, b, hab, rfl, b₁, b₂, h12, rfl, hI⟩
  rw [Res.Join.emp_left_iff.1 hab, Res.Join.emp_left_iff.1 h12]
  exact post_build (A := fun e => AgMAct.back apl V.1.2.2.1 V.2 i none u e)
    (B := fun e => nxK KG L Iv Po Wt' i x (V.1, AgMAct.view apl V.1.2.2.1 V.2 none e) nx o s hi)
    (.stay (fun _ => 0) fun _ => False) (Res.Join.emp_left_iff.2 rfl) rfl (h o s hi _ hI)

/-- **`A` opens the group and arrives at meeting `0`**: it hands the cell it owns, at its value, to
the group (`AgMAct.opn`), its slot before the opening meeting; its arrival owes the opening, which
its view after the act shows. -/
theorem open_triple (i : Tid) (x : Unit) (V : SV × GV) (r : Tid) (u : Option (Nat × Nat → Nat))
    (QE : SEAssn Nat (Nat × Nat) Nat Nat TErr TM Nat) (D : DivPost Nat) :
    LTriple L (pure (meet r (.a1 r)) : SemM TErr TM Nat (Next TM TM K Nat))
      (fun o s h => (emp : MP) ∗
        (AgMV.lent apl V.1.2.2.1 V.2 i none u ∗ Iv i x V (.a0 r) o s h))
      (PostM i x V none u) QE D := by
  refine (LTriple.pure (Q := PostM i x V none u) _).conseq ?_ (fun _ _ _ _ _ h => h)
    (fun _ _ _ _ h => h)
  rintro o s hi a ⟨a₀, b, hab, rfl, b₁, b₂, h12, rfl, ⟨rfl, hB, hS, hq⟩, y, hy⟩
  rw [Res.Join.emp_left_iff.1 hab, Res.Join.emp_left_iff.1 h12]
  refine post_build (A := fun e => AgMAct.back apl V.1.2.2.1 V.2 tA none u e)
    (B := fun e => nxK KG L Iv Po Wt' tA x (V.1, AgMAct.view apl V.1.2.2.1 V.2 none e)
      (meet r (.a1 r)) o s hi)
    (.opn (r, 1) fun _ => y) (join_emp _)
    ⟨pr, Ag, 0, hS.1, apl_grp, Nat.le_refl _, rfl, by rw [hq]; rfl, ag_pt.2 hy⟩ ?_
  refine meet_ok (Or.inl rfl) (by decide) hB hS
    (arrive_of hS (Or.inl rfl) (fun _ _ => by simp [AgMAct.view]) (fun h => absurd h (by decide)))
    ⟨⟨rfl, hB, solo_set _ hS 1, by simp [AgMAct.view, hq, AgMTv.none]⟩, rfl⟩

/-- **A member writes `5` into the cell and arrives at meeting `1`**: it borrows the cell from the
group, its slot between the meetings, and gives it back at `5`, having written it
(`AgMAct.stay`); its arrival owes the cell written, which its view after the act shows. -/
theorem write_triple {i : Tid} {x : Unit} {V : SV × GV} {r : Tid} {c : K} {φ : Prop}
    (u : Option (Nat × Nat → Nat)) (hi : i = tA ∨ i = tB) (hB : BNone V.1.2.1)
    (hS : Solo pr V.1.2.2.1 r i 1)
    (hc : ∀ q : GV, (q (r, 1)).taken = (V.2 (r, 1)).taken → ∀ o s h,
      Iv i x ((V.1.1, V.1.2.1, V.1.2.2.1.set r i (some (pr, 2)), V.1.2.2.2), q) c o s h Res.emp)
    (QE : SEAssn Nat (Nat × Nat) Nat Nat TErr TM Nat) (D : DivPost Nat) :
    LTriple L (acc (.store (0, 0) 5) >>= fun _ => pure (meet r c))
      (fun _ _ _ => (emp : MP) ∗ (AgMV.lent apl V.1.2.2.1 V.2 i (some (.w (r, 1))) u ∗
        fun r => φ ∧ emp r))
      (PostM i x V (some (.w (r, 1))) u) QE D := by
  have hW := writes_of hS hi
  cases u with
  | none =>
    refine triple_of_false fun _ _ _ _ hr => ?_
    obtain ⟨hl, -⟩ := emp_split hr
    rcases hl with ⟨_, _, _, _, h, _⟩ | ⟨hn, -⟩
    · cases h
    · exact hn ⟨pr, Ag, hW⟩
  | some u =>
    refine LTriple.bind (Q := fun _ _ _ _ r => (cellPt (0, 0) Perm.full 5 ∗ emp) r)
      ((store_fr (0, 0) 5 emp _ _).conseq ?_ (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h))
      fun _ => (LTriple.pure (Q := PostM i x V (some (.w (r, 1))) (some u)) (meet r c)).conseq ?_
        (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · intro o s h a ha
      obtain ⟨hl, -⟩ := emp_split ha
      rcases hl with ⟨π, A, hw, u₁, hu, hpt, -⟩ | ⟨hn, -⟩
      · obtain ⟨rfl, -, rfl⟩ := apl_inv hw.1
        obtain rfl : u = u₁ := Option.some.inj hu
        exact ⟨u (0, 0), sep_emp_r' (ag_pt.1 hpt)⟩
      · exact absurd ⟨pr, Ag, hW⟩ hn
    · intro o s h a ha
      have hv : AgMAct.view apl V.1.2.2.1 V.2 (some (.w (r, 1))) (.stay (fun _ => 5) W₀) =
          fun δ => if δ = (r, 1) then { V.2 (r, 1) with ws := W₀ } else V.2 δ := by
        have hex : ∃ π A, AgMWrites apl V.1.2.2.1 (r, 1) π A := ⟨pr, Ag, hW⟩
        simp only [AgMAct.view, hex, ite_true]
      refine post_build
        (A := fun e => AgMAct.back apl V.1.2.2.1 V.2 i (some (.w (r, 1))) (some u) e)
        (B := fun e => nxK KG L Iv Po Wt' i x
          (V.1, AgMAct.view apl V.1.2.2.1 V.2 (some (.w (r, 1))) e) (meet r c) o s h)
        (.stay (fun _ => 5) W₀) (join_emp a)
        (.inl ⟨pr, Ag, hW, u, rfl, ag_pt.2 (sep_emp_r ha), fun _ _ => .inr rfl,
          fun _ hl => ⟨hl, rfl⟩⟩) ?_
      show nxK KG L Iv Po Wt' i x (V.1, AgMAct.view apl V.1.2.2.1 V.2 (some (.w (r, 1)))
        (.stay (fun _ => 5) W₀)) (meet r c) o s h Res.emp
      rw [hv]
      exact meet_ok hi (by decide) hB hS
        (arrive_of hS hi (fun h => absurd h (by decide)) (fun _ => by simp [W₀]))
        (hc _ (by simp) o s h)

/-- **`A` takes its share and reads the cell**: past the closing meeting, its share not taken, it
takes the cell in full (`AgMAct.take`), which holds `5`, and finishes with it, owning the cell. -/
theorem take_triple {x : Unit} {V : SV × GV} {r : Tid} {φ : Prop}
    (u : Option (Nat × Nat → Nat))
    (hS : Solo pr V.1.2.2.1 r tA 2) (htk : (V.2 (r, 1)).taken = false)
    (QE : SEAssn Nat (Nat × Nat) Nat Nat TErr TM Nat) (D : DivPost Nat) :
    LTriple L (acc (.load (0, 0)) >>= fun v => pure (.done v))
      (fun _ _ _ => (emp : MP) ∗ (AgMV.lent apl V.1.2.2.1 V.2 tA (some (.take (r, 1))) u ∗
        fun r => φ ∧ emp r))
      (PostM tA x V (some (.take (r, 1))) u) QE D := by
  have hT := takes_of hS
  refine LTriple.bind (Q := fun w _ _ _ a => w = 5 ∧ (cellPt (0, 0) Perm.full 5 ∗ emp) a)
    ((load_fr (0, 0) 5 emp _ _).conseq ?_ (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h))
    fun w => (LTriple.pure (Q := PostM tA x V (some (.take (r, 1))) u) (Next.done w)).conseq ?_
      (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
  · intro o s h a ha
    obtain ⟨hl, -⟩ := emp_split ha
    rcases hl with ⟨π, A, hT', -, hout⟩ | ⟨hn, -⟩
    · obtain ⟨rfl, -, rfl⟩ := apl_inv hT'.1
      have h' : ownPt Ag.W (fun _ => Perm.full) V₀ a := by simpa [Ag] using hout
      exact sep_emp_r' (ag_pt.1 h')
    · exact absurd ⟨pr, Ag, hT, htk⟩ hn
  · rintro o s h a ⟨rfl, ha⟩
    exact post_build (A := fun e => AgMAct.back apl V.1.2.2.1 V.2 tA (some (.take (r, 1))) u e)
      (B := fun e => nxK KG L Iv Po Wt' tA x
        (V.1, AgMAct.view apl V.1.2.2.1 V.2 (some (.take (r, 1))) e) (Next.done 5) o s h)
      .take (Res.Join.emp_left_iff.2 rfl) ⟨rfl, pr, Ag, hT, htk⟩
      ⟨fun _ => ⟨rfl, sep_emp_r ha⟩, fun h => absurd rfl h⟩

/-- An access followed by `f` that ends well ran the access successfully. -/
theorem run_acc_bind {β γ : Type} {op : TOp β} {f : β → SemM TErr TM Nat γ} {o : Orc}
    {s : TM} {l : List Nat} {x : γ} {s' : TM} (h : (acc op >>= f).run o s = .ret l (.ok x, s')) :
    ∃ v m, TOp.run op s = .ok (v, m) ∧ (f v).run o m = .ret l (.ok x, s') := by
  rw [run_bind, run_memOp] at h
  split at h
  · rename_i v m hm
    simp only [T.ret_bind, T.prepend_nil] at h
    exact ⟨v, m, hm, h⟩
  · simp only [T.ret_bind, T.pure_eq, T.prepend_ret] at h
    cases h

/-- A step that is `pure nx₀` ends at `nx₀`. -/
theorem pure_ok {nx₀ nx : Next TM TM K Nat} {o : Orc} {s s' : TM} {l : List Nat}
    (h : (pure nx₀ : SemM TErr TM Nat (Next TM TM K Nat)).run o s = .ret l (.ok nx, s')) :
    nx = nx₀ := by
  rw [run_pure] at h
  cases h; rfl

/-- **The program's specification** under the rule for groups meetings close, at the plan `apl`:
the writes borrow the cell from the group, `A`'s take keeps it. -/
def spec : AgMSpec prog Unit BarCarry.none RdvCarry.none apl where
  S _ := emp
  Inv := Iv
  Post := Po
  Wt := Wt'
  QE i _ _ _ := QEk i
  D _ _ := True
  G _ _ _ := True
  uses := Us
  triple i x v c u := by
    cases c with
    | m0 =>
      refine triple_plain i x v .m0 _ u _ _ ?_
      rintro o s hi a ⟨⟨rfl, hc, hB, hN⟩, hcl⟩
      exact ⟨trivial, pr, rfl, rfl, ⟨rfl, by show v.1.2.2.2 + 1 = 1; omega, hB,
        holds_add pr hN _⟩, hcl⟩
    | m1 r =>
      refine triple_plain i x v (.m1 r) _ u _ _ ?_
      rintro o s hi a ⟨⟨rfl, hc, hB, hW⟩, hcl⟩
      intro n _ _ ⟨_, hn⟩
      rw [hc] at hn
      subst hn
      obtain ⟨hq, hW', hS⟩ := holds_give pr hW (by decide)
      exact ⟨(), (Perms.empty, BarView.empty, RdvView.empty.set r tA (some (pr, 0))),
        ⟨Perms.empty_sub _, BarView.empty_sub _, hq⟩, Res.emp, a, Res.Join.emp_left_iff.2 rfl,
        ⟨⟨rfl, by show v.1.2.2.2 + 1 = 2; omega, by
          show BNone (v.1.2.1.without BarView.empty); rw [BarView.without_empty]; exact hB, hW'⟩,
          rfl⟩,
        ⟨⟨rfl, fun _ _ => rfl, hS, rfl⟩, hcl⟩⟩
    | m2 r =>
      refine triple_plain i x v (.m2 r) _ u _ _ ?_
      rintro o s hi a ⟨⟨rfl, hc, hB, hW⟩, ha⟩
      intro n _ _ ⟨_, hn⟩
      rw [hc] at hn
      subst hn
      obtain ⟨hq, hW', hS⟩ := holds_give pr hW (by decide)
      exact ⟨(), (Perms.empty, BarView.empty, RdvView.empty.set r tB (some (pr, 0))),
        ⟨Perms.empty_sub _, BarView.empty_sub _, hq⟩, a, Res.emp, join_emp a,
        ⟨⟨rfl, by
          show BNone (v.1.2.1.without BarView.empty); rw [BarView.without_empty]; exact hB,
          noSlot_of_holds _ hW'⟩, ha⟩,
        ⟨⟨rfl, fun _ _ => rfl, hS⟩, rfl⟩⟩
    | m3 =>
      refine triple_plain i x v .m3 _ u _ _ ?_
      rintro o s hi a ⟨⟨rfl, -, -⟩, ha⟩
      exact ⟨fun h => absurd h (by decide), fun _ => ha⟩
    | a0 r => exact open_triple i x v r u _ _
    | a1 r =>
      by_cases hp : IvP i v.1 v.2 (.a1 r)
      · obtain ⟨rfl, hB, hS, htk⟩ := hp
        exact write_triple (c := .a2 r) (φ := IvP tA v.1 v.2 (.a1 r)) u (Or.inl rfl) hB hS
          (fun q hq _ _ _ => ⟨⟨rfl, hB, solo_set _ hS 2, hq.trans htk⟩, rfl⟩) _ _
      · exact triple_of_false fun _ _ _ _ hr => hp (emp_split hr).2
    | a2 r =>
      by_cases hp : IvP i v.1 v.2 (.a2 r)
      · obtain ⟨rfl, -, hS, htk⟩ := hp
        exact take_triple (φ := IvP tA v.1 v.2 (.a2 r)) u hS htk _ _
      · exact triple_of_false fun _ _ _ _ hr => hp (emp_split hr).2
    | b0 r =>
      refine triple_plain i x v (.b0 r) _ u _ _ ?_
      rintro o s hi a ⟨⟨rfl, hB, hS⟩, ha⟩
      exact meet_ok (Or.inr rfl) (by decide) hB hS
        (arrive_of hS (Or.inr rfl) (fun _ h => absurd h (by decide))
          (fun h => absurd h (by decide)))
        ⟨⟨rfl, hB, solo_set _ hS 1⟩, ha⟩
    | b1 r =>
      by_cases hp : IvP i v.1 v.2 (.b1 r)
      · obtain ⟨rfl, hB, hS⟩ := hp
        exact write_triple (c := .fin 0) (φ := IvP tB v.1 v.2 (.b1 r)) u (Or.inr rfl) hB hS
          (fun _ _ _ _ _ => ⟨⟨rfl, rfl, hB, idle_of_solo _ (solo_set _ hS 2)⟩, rfl⟩) _ _
      · exact triple_of_false fun _ _ _ _ hr => hp (emp_split hr).2
    | fin y =>
      refine triple_plain i x v (.fin y) _ u _ _ ?_
      rintro o s hi a ⟨⟨rfl, rfl, -, -⟩, ha⟩
      exact ⟨fun h => absurd h (by decide), fun _ => ha⟩
  guar _ _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  stable _ _ _ _ _ st _ _ _ _ _ _ _ _ h := by
    rcases st with c | r | (⟨t, f⟩ | ⟨q, c⟩ |
      (_ | ⟨_, _, _, ⟨_, _ | _, _, _, _ | _⟩⟩ | _ | _ | _ | _ | (_ | _ | _ | _)) |
      ⟨t, c⟩) <;> exact h
  join _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha := sep_elim_left ha fun _ h => False.elim h
  wake _ _ _ _ _ _ _ _ _ _ h := False.elim h
  ends i x v c u o s h l nx s' _ hown hr := by
    have hp : IvP i v.1 v.2 c :=
      own_elim hown fun _ h => sep_elim_right h fun _ h => sep_elim_right h fun _ h => h.1
    cases c with
    | m3 => obtain rfl := pure_ok hr; exact ⟨bnone_idle hp.2.1, idle_of_noSlot hp.2.2⟩
    | a1 r =>
      obtain ⟨_, _, _, h2⟩ := run_acc_bind hr
      simp only [run_pure] at h2
      cases h2; trivial
    | a2 r =>
      obtain ⟨_, _, _, h2⟩ := run_acc_bind hr
      simp only [run_pure] at h2
      cases h2; exact ⟨bnone_idle hp.2.1, idle_of_solo _ hp.2.2.1⟩
    | b1 r =>
      obtain ⟨_, _, _, h2⟩ := run_acc_bind hr
      simp only [run_pure] at h2
      cases h2; trivial
    | fin y => obtain rfl := pure_ok hr; exact ⟨bnone_idle hp.2.2.1, hp.2.2.2⟩
    | m0 => obtain rfl := pure_ok hr; trivial
    | m1 r => obtain rfl := pure_ok hr; trivial
    | m2 r => obtain rfl := pure_ok hr; trivial
    | a0 r => obtain rfl := pure_ok hr; trivial
    | b0 r => obtain rfl := pure_ok hr; trivial
  ob a := by
    refine ⟨fun i x V b n c sl π o s hs r hv Ws G hG _ ha => ?_,
      fun i x V rr n val f π j g o s hs r hv _ Ws G hG _ ha => ?_⟩
    · exact sep_elim_left ha fun _ h => False.elim h
    · -- the meeting's leave: nothing taken out, the thread resumes as it said it would
      obtain rfl : G = BarView.empty := hG
      rw [BarView.union_empty]
      obtain ⟨a₁, a₂, hj, ⟨⟨p, hp⟩, hI⟩, hpost⟩ := ha
      have hp' : V.2.2.1 rr i = some (pr, p) := hp
      rw [hp'] at hv
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hv)
      have ha₂ : a₂ = Res.emp := hpost
      subst ha₂
      obtain rfl := Res.Join.emp_left_iff.1 hj.comm
      exact hI g

/-- The start: main alone, at `m0`. -/
def k₀ : Cfg TM TM Nat K Nat := Cfg.init mem₀ mem₀ .m0

/-- **The invariant at the start**: main alone, owning the cell, holding no slot, no group
opened. -/
theorem start_inv (po : POrc) : AgMInv spec po ((KG).start ()) k₀ :=
  AgMInv.init spec po () mem₀_wf (own_mono (fun r h => ⟨Res.emp, r,
    Res.Join.emp_left_iff.2 rfl, rfl, ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩, 0,
    by rw [cellPt_eq_ownPt]; exact h⟩)
    (own_ownPt mem₀ (· = (0, 0)) (fun _ => 0) (fun _ h => by subst h; rfl)))

/-- **`A` finishes with `5`**, under every schedule: both members wrote `5` into the cell with no
order between their writes, before the closing meeting; `A` took the cell in full out of it and
read `5`. -/
theorem A_result (po : POrc) {l : List (Ev Nat Unit)} {k : Cfg TM TM Nat K Nat}
    (hr : Reach prog po k₀ l k) {th : Thr TM TM Nat K Nat} {y : Nat} (hth : k.get tA = some th)
    (hd : th.status = .done y) (hj : th.joined = false) : y = 5 := by
  obtain ⟨_, _, hown⟩ := spec.adequacy_done (start_inv po) hr hth hd hj
  exact own_elim hown fun _ h => (h.1 rfl).1

/-- **No barrier or rendezvous fault, under every schedule.** -/
theorem no_bar_fault (po : POrc) {l l' : List (Ev Nat Unit)} {k k' : Cfg TM TM Nat K Nat}
    (hr : Reach prog po k₀ l k) {i b : Tid} {why : BarFail}
    (he : MoveFault prog po k i l' (.bar b why) k') : False :=
  spec.no_bar_fault (start_inv po) hr he

-- three schedules: `A` ends with 5, `B` with 0
#guard outs prog k₀ [tA, tB] [] == [some 5, some 0]
#guard outs prog k₀ [tA, tB] [2, 1, 0, 2, 1, 0, 1, 2, 1] == [some 5, some 0]
#guard outs prog k₀ [tA, tB] [1, 2, 2, 1, 0, 1, 2, 0, 1] == [some 5, some 0]

/--
info: 'FVM.Tests.Concurrency.PoolLogic.AgreedMeetRun.A_result' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms A_result

/--
info: 'FVM.Tests.Concurrency.PoolLogic.AgreedMeetRun.no_bar_fault' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms no_bar_fault

end FVM.Tests.Concurrency.PoolLogic.AgreedMeetRun
