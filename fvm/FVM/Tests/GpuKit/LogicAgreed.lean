import FVM.Libraries.GpuKit.LogicAgreed
import FVM.Libraries.Concurrency.PoolLogic.AgreedMeet.Parts
import FVM.Tests.Concurrency.PoolLogic.AgreedMeetRun
import FVM.Tests.GpuKit.LogicSync

/-!
# Tests of `FVM.Libraries.GpuKit.LogicAgreed`: two threads write one value between two meetings

The launch (`toy`), over the memory layer's toy, of the pool test's program
(`PoolLogic.AgreedMeetRun`) with the host's part played by the launch: the host declares no
barrier and one rendezvous, not strict and without exit order, which it creates as its child `0`;
it spawns two threads, its children `1` and `2` (`Launch.tid`), handing thread `A` the cell (0,0)
(`pre 0`) and thread `B` nothing, and joins them.

* **`A`** opens the group on the cell, of value `5` (`AgMAct.opn`), and arrives at meeting `0`, in
  one step; then it writes `5` into the cell, borrowing it from the group (`AgMAct.stay`), and
  arrives at meeting `1`, which closes the group, in one step; then it takes its share, the cell in
  full (`AgMAct.take`), reads it and finishes with `some` of what it read;
* **`B`** arrives at meeting `0`; writes `5` into the cell, borrowing it from the group, and
  arrives at meeting `1`; then finishes with `some 0`.

The two writes have no order between them. The rendezvous's protocol, the group and the plan are
the pool test's (`pr`, `Ag`, `apl`): meeting `1` closes the group opened before meeting `0` by `A`,
of members `A` and `B`, the cell (0,0) of value `5`; `A` takes the cell in full out of the closing
meeting, `B` nothing.

The language's part is the thread specification (`tspec`, an `AgMSyncSpec` of the thread program
alone at the plan): a thread holds its own rendezvous slot alone, at the meeting it arrives at
next, and no barrier slot; `A` owns the cell until it opens the group, and sees its share not taken
until it takes it. Its step triples are the pool test's, at the threads' controls and with the
assertion after a step `agmNextAssn`, the writer's view after its write read off
`AgMAct.view_stay`.

The launch rule (`agmLaunchSpec`, from the launch's specification `tl`) gives, under every
interleaving: no barrier or rendezvous fault, a stuck pool's included (`toy_no_bar_fault`), no join
fault (`toy_no_join_fault`), the host's end with the launch's status and every thread's
postcondition (`toy_done`), and `A`'s result, `5`, the value both threads wrote though their
writes have no order (`toy_result`, from the rule's invariant after the set-up, `agm_launch_start`,
and the rule's adequacy). Results are `Option Nat`, as in `GpuKit.LogicSync`'s test, so that the
host's status, `none`, and a thread's result are told apart: adequacy gives a finished thread's
postcondition at its index, the host's or a thread's, and `toy_result` reads `some n` in either.

Safety by kind has an instance (`tlK`, errors by `kindQE` of the thread program's classifier): every
thread error has an allowed kind (`toy_safety_kind`) and a scheduler-driven run that faults ends in
one (`toy_run_safe`). The launch runs under three schedules, three interleavings, each stopping
with no fault, the host at `none`, `A` at `some 5` and `B` at `some 0` (`launchOuts`). The
theorems' axioms are locked.
-/

open FVM.GpuKit

namespace FVM.Tests.GpuKit.LogicAgreed

open FVM FVM.Memory FVM.SemM FVM.Concurrency FVM.Tests.Core.Memory.Toy MemModel MProp
open FVM.Tests.Concurrency.Pool.Toy (mem₀ acc)
open FVM.Tests.Concurrency.PoolLogic.Logic (L MP SA store_fr load_fr mem₀_wf own_ownPt
  triple_of_false)
open FVM.Tests.Concurrency.PoolLogic.RdvRule (ch join_emp Solo idle_of_solo levelOk_of_solo
  solo_set)
open FVM.Tests.Concurrency.PoolLogic.SyncRule (SV BNone bp)
open FVM.Tests.Concurrency.PoolLogic.Agreed (W₀ V₀ emp_split sep_emp_r sep_emp_r')
open FVM.Tests.Concurrency.PoolLogic.AgreedMeetRun (tA tB tA_ne_tB pr Ag apl apl_grp apl_inv ag_pt
  writes_of takes_of GV cell post_build bnone_idle)
open FVM.Tests.GpuKit.LogicSync (start_solo trapQ launchOuts launchTags)

/-! ## The launch -/

/-- A thread's controls: `A` opens the group and meets (`a0 r`), writes and meets (`a1 r`), takes
its share and reads (`a2 r`); `B` meets (`b0 r`), writes and meets (`b1 r`); a thread finishes with
`y` (`fin y`). -/
inductive TC where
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
  | fin (y : Option Nat)

/-- An arrival of a member at a meeting of `r`, with member list `[A, B]` and nothing brought, to
resume at `c`. -/
abbrev meet (r : Tid) (c : TC) : Next TM TM TC (Option Nat) :=
  .block (.bar (.rdv (.meet r [] [tA, tB] [] .sync fun _ => c)))

/-- The thread program's steps. -/
def step : Tid → TC → SemM TErr TM Nat (Next TM TM TC (Option Nat))
  | _, .a0 r => pure (meet r (.a1 r))
  | _, .a1 r => acc (.store (0, 0) 5) >>= fun _ => pure (meet r (.a2 r))
  | _, .a2 _ => acc (.load (0, 0)) >>= fun v => pure (.done (some v))
  | _, .b0 r => pure (meet r (.b1 r))
  | _, .b1 r => acc (.store (0, 0) 5) >>= fun _ => pure (meet r (.fin (some 0)))
  | _, .fin y => pure (.done y)

/-- The thread program. -/
def tprog : Prog TM TM TErr Nat TC (Option Nat) Unit := { L := L, step, kind := TErr.kind }

/-- **The launch**: no barrier, one rendezvous (not strict, no exit order), two threads, thread
`0` (`A`) starting at the opening, thread `1` (`B`) at its first arrival; the status `none`. -/
def toy : Launch TM TM TErr Nat TC (Option Nat) Unit where
  plan := []
  threads := 2
  tp := tprog
  init i ids := if i = 0 then .a0 (ids.getD 0 .root) else .b0 (ids.getD 0 .root)
  st _ _ := mem₀
  ok := none
  check := none
  rdvs := [{ strict := false, exitOrd := false }]

-- The threads' ids are the members of the pool test's rendezvous.
example : toy.tid 0 = tA ∧ toy.tid 1 = tB ∧ pr.slots = [toy.tid 0, toy.tid 1] :=
  ⟨rfl, rfl, rfl⟩

/-! ## The threads' specification -/

/-- What thread `i` knows at a control, at view `V` of the combined component and `q` of the
groups: no barrier slot; `A` and `B` each hold their own rendezvous slot alone, at the meeting they
arrive at next; `A` sees the group not opened before it opens it, and its share not taken until it
takes it. At `B`'s end: its result is `some 0` and no slot has a meeting ahead. -/
def IvP (i : Tid) (V : SV) (q : GV) : TC → Prop
  | .a0 r => i = tA ∧ BNone V.2.1 ∧ Solo pr V.2.2.1 r tA 0 ∧ q (r, 1) = AgMTv.none
  | .a1 r => i = tA ∧ BNone V.2.1 ∧ Solo pr V.2.2.1 r tA 1 ∧ (q (r, 1)).taken = false
  | .a2 r => i = tA ∧ BNone V.2.1 ∧ Solo pr V.2.2.1 r tA 2 ∧ (q (r, 1)).taken = false
  | .b0 r => i = tB ∧ BNone V.2.1 ∧ Solo pr V.2.2.1 r tB 0
  | .b1 r => i = tB ∧ BNone V.2.1 ∧ Solo pr V.2.2.1 r tB 1
  | .fin y => i = tB ∧ y = some 0 ∧ BNone V.2.1 ∧ V.2.2.1.Idle

/-- What a thread owns at a control: the cell, for `A` until it opens the group; nothing
otherwise. -/
def IvR : TC → MP
  | .a0 _ => cell
  | _ => emp

/-- The threads' assertions: what they know, owning what `IvR` says. -/
def Iv (i : Tid) (_ : Unit) (V : SV × GV) (c : TC) : SA :=
  fun _ _ _ r => IvP i V.1 V.2 c ∧ IvR c r

/-- `A` finishes with `some 5`, owning the cell, which holds `5`; the others own nothing. -/
def Po (i : Tid) (_ : Unit) (y : Option Nat) : SA :=
  fun _ _ _ r => (i = tA → y = some 5 ∧ cellPt (0, 0) Perm.full 5 r) ∧ (i ≠ tA → emp r)

/-- A thread waits only for a meeting of a rendezvous whose slot it holds under `pr`, with its
assertion at its resumption whatever the gather. -/
def Wt' (i : Tid) (x : Unit) (V : SV × GV) (w : Wait TM TC (Option Nat)) : SA := fun o s h a =>
  match w with
  | .bar (.rdv (.gathered r _ _ f)) =>
    (∃ p, V.1.2.2.1 r i = some (pr, p)) ∧ ∀ g, Iv i x V (f g) o s h a
  | _ => False

/-- The steps that write or take: the writes use the group meeting `1` closes, and so does `A`'s
take. -/
def Us : Tid → Unit → SV × GV → TC → Option AgMUse
  | _, _, _, .a1 r => some (.w (r, 1))
  | _, _, _, .b1 r => some (.w (r, 1))
  | _, _, _, .a2 r => some (.take (r, 1))
  | _, _, _, _ => none

/-- Thread `i`'s assertion after a step's end under the rule, at the plan. -/
abbrev NxA (i : Tid) (x : Unit) (V : SV × GV) : Next TM TM TC (Option Nat) → SA :=
  agmNextAssn BarCarry.none RdvCarry.none apl Iv Po Wt' L i x V

/-- The postcondition of a step under the rule, for this specification. -/
abbrev PostA (i : Tid) (x : Unit) (V : SV × GV) (us : Option AgMUse)
    (u : Option (Nat × Nat → Nat)) : Next TM TM TC (Option Nat) → SA := fun nx o s h =>
  (emp : MP) ∗ fun r => ∃ e : AgMAct (Nat × Nat) Nat,
    (AgMAct.back apl V.1.2.2.1 V.2 i us u e ∗
      NxA i x (V.1, AgMAct.view apl V.1.2.2.1 V.2 us e) nx o s h) r

/-- **What an arrival at a meeting of `r` owes the groups**, for a member holding its slot alone at
position `p`: at meeting `0`, `A` has opened the group; at meeting `1`, the member wrote the
cell (as the pool test's `arrive_of`, at the threads' controls). -/
theorem arrive_of {i r : Tid} {V : SV} {q : GV} {p : Nat} {f : Gather → TC}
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
the last meeting, holding no barrier slot and owing the groups what it owes: the assertion after
the step, given its assertion at its resumption with the slot at `p + 1`. -/
theorem meet_ok {i : Tid} {x : Unit} {V : SV} {q : GV} {r : Tid} {p : Nat} {c : TC} {o : Orc}
    {s : TM} {hi : List Nat} {a : Res Nat (Nat × Nat) Nat Nat} (hi' : i = tA ∨ i = tB)
    (hp : p < 2) (hB : BNone V.2.1) (hS : Solo pr V.2.2.1 r i p)
    (harr : AgMArrive apl i V q (.rdv (.meet r [] [tA, tB] [] .sync fun _ => c)))
    (hc : Iv i x ((V.1, V.2.1, V.2.2.1.set r i (some (pr, p + 1)), V.2.2.2), q) c o s hi a) :
    NxA i x (V, q) (meet r c) o s hi a := by
  refine ⟨trivial, harr, syncRequestAssn_meet_of (carryIn := BarCarry.none.carryIn) ?_
    ⟨pr, p, p, hS.1, Nat.le_refl _, hp, ?_, fun _ h1 h2 => absurd h2 (by omega), rfl, rfl,
      levelOk_of_solo _ hS _, Res.emp, a, Res.Join.emp_left_iff.2 rfl, rfl,
      fun _ => ⟨⟨p + 1, by simp [RdvView.set]⟩, fun _ => hc⟩⟩⟩
  · intro _ _ _ _ _ _ _ _ b s' _ _ hb
    rw [hB b s'] at hb; cases hb
  · show i ∈ [tA, tB]
    rcases hi' with rfl | rfl <;> decide

/-- A step that is a `pure` and uses no group, from what its precondition gives: it gives nothing
back (`AgMAct.stay` at no cell written) and keeps its view of the groups. -/
theorem triple_plain (i : Tid) (x : Unit) (V : SV × GV) (c : TC) (nx : Next TM TM TC (Option Nat))
    (u : Option (Nat × Nat → Nat)) (QE : SEAssn Nat (Nat × Nat) Nat Nat TErr TM Nat)
    (D : DivPost Nat) (h : ∀ o s hi r, Iv i x V c o s hi r → NxA i x V nx o s hi r) :
    LTriple L (pure nx : SemM TErr TM Nat (Next TM TM TC (Option Nat)))
      (fun o s h => (emp : MP) ∗ (AgMV.lent apl V.1.2.2.1 V.2 i none u ∗ Iv i x V c o s h))
      (PostA i x V none u) QE D := by
  refine (LTriple.pure (Q := PostA i x V none u) nx).conseq ?_ (fun _ _ _ _ _ h => h)
    (fun _ _ _ _ h => h)
  rintro o s hi r ⟨a, b, hab, rfl, b₁, b₂, h12, rfl, hI⟩
  rw [Res.Join.emp_left_iff.1 hab, Res.Join.emp_left_iff.1 h12]
  exact post_build (A := fun e => AgMAct.back apl V.1.2.2.1 V.2 i none u e)
    (B := fun e => NxA i x (V.1, AgMAct.view apl V.1.2.2.1 V.2 none e) nx o s hi)
    (.stay (fun _ => 0) fun _ => False) (Res.Join.emp_left_iff.2 rfl) rfl (h o s hi _ hI)

/-- **`A` opens the group and arrives at meeting `0`**: it hands the cell it owns, at its value, to
the group (`AgMAct.opn`), its slot before the opening meeting; its arrival owes the opening, which
its view after the act shows. -/
theorem open_triple (i : Tid) (x : Unit) (V : SV × GV) (r : Tid) (u : Option (Nat × Nat → Nat))
    (QE : SEAssn Nat (Nat × Nat) Nat Nat TErr TM Nat) (D : DivPost Nat) :
    LTriple L (pure (meet r (.a1 r)) : SemM TErr TM Nat (Next TM TM TC (Option Nat)))
      (fun o s h => (emp : MP) ∗
        (AgMV.lent apl V.1.2.2.1 V.2 i none u ∗ Iv i x V (.a0 r) o s h))
      (PostA i x V none u) QE D := by
  refine (LTriple.pure (Q := PostA i x V none u) _).conseq ?_ (fun _ _ _ _ _ h => h)
    (fun _ _ _ _ h => h)
  rintro o s hi a ⟨a₀, b, hab, rfl, b₁, b₂, h12, rfl, ⟨rfl, hB, hS, hq⟩, y, hy⟩
  rw [Res.Join.emp_left_iff.1 hab, Res.Join.emp_left_iff.1 h12]
  refine post_build (A := fun e => AgMAct.back apl V.1.2.2.1 V.2 tA none u e)
    (B := fun e => NxA tA x (V.1, AgMAct.view apl V.1.2.2.1 V.2 none e) (meet r (.a1 r)) o s hi)
    (.opn (r, 1) fun _ => y) (join_emp _)
    ⟨pr, Ag, 0, hS.1, apl_grp, Nat.le_refl _, rfl, by rw [hq]; rfl, ag_pt.2 hy⟩ ?_
  rw [AgMAct.view_opn]
  refine meet_ok (Or.inl rfl) (by decide) hB hS
    (arrive_of hS (Or.inl rfl) (fun _ _ => by simp) (fun h => absurd h (by decide)))
    ⟨⟨rfl, hB, solo_set _ hS 1, by simp [hq, AgMTv.none]⟩, rfl⟩

/-- **A member writes `5` into the cell and arrives at meeting `1`**: it borrows the cell from the
group, its slot between the meetings, and gives it back at `5`, having written it
(`AgMAct.stay`); its arrival owes the cell written, which its view after the act shows
(`AgMAct.view_stay`). -/
theorem write_triple {i : Tid} {x : Unit} {V : SV × GV} {r : Tid} {c : TC} {φ : Prop}
    (u : Option (Nat × Nat → Nat)) (hi : i = tA ∨ i = tB) (hB : BNone V.1.2.1)
    (hS : Solo pr V.1.2.2.1 r i 1)
    (hc : ∀ q : GV, (q (r, 1)).taken = (V.2 (r, 1)).taken → ∀ o s h,
      Iv i x ((V.1.1, V.1.2.1, V.1.2.2.1.set r i (some (pr, 2)), V.1.2.2.2), q) c o s h Res.emp)
    (QE : SEAssn Nat (Nat × Nat) Nat Nat TErr TM Nat) (D : DivPost Nat) :
    LTriple L (acc (.store (0, 0) 5) >>= fun _ => pure (meet r c))
      (fun _ _ _ => (emp : MP) ∗ (AgMV.lent apl V.1.2.2.1 V.2 i (some (.w (r, 1))) u ∗
        fun r => φ ∧ emp r))
      (PostA i x V (some (.w (r, 1))) u) QE D := by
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
      fun _ => (LTriple.pure (Q := PostA i x V (some (.w (r, 1))) (some u)) (meet r c)).conseq ?_
        (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · intro o s h a ha
      obtain ⟨hl, -⟩ := emp_split ha
      rcases hl with ⟨π, A, hw, u₁, hu, hpt, -⟩ | ⟨hn, -⟩
      · obtain ⟨rfl, -, rfl⟩ := apl_inv hw.1
        obtain rfl : u = u₁ := Option.some.inj hu
        exact ⟨u (0, 0), sep_emp_r' (ag_pt.1 hpt)⟩
      · exact absurd ⟨pr, Ag, hW⟩ hn
    · intro o s h a ha
      refine post_build
        (A := fun e => AgMAct.back apl V.1.2.2.1 V.2 i (some (.w (r, 1))) (some u) e)
        (B := fun e => NxA i x (V.1, AgMAct.view apl V.1.2.2.1 V.2 (some (.w (r, 1))) e)
          (meet r c) o s h)
        (.stay (fun _ => 5) W₀) (join_emp a)
        (.inl ⟨pr, Ag, hW, u, rfl, ag_pt.2 (sep_emp_r ha), fun _ _ => .inr rfl,
          fun _ hl => ⟨hl, rfl⟩⟩) ?_
      show NxA i x (V.1, AgMAct.view apl V.1.2.2.1 V.2 (some (.w (r, 1)))
        (.stay (fun _ => 5) W₀)) (meet r c) o s h Res.emp
      rw [AgMAct.view_stay hW]
      exact meet_ok hi (by decide) hB hS
        (arrive_of hS hi (fun h => absurd h (by decide)) (fun _ => by simp [W₀]))
        (hc _ (by simp) o s h)

/-- **`A` takes its share and reads the cell**: past the closing meeting, its share not taken, it
takes the cell in full (`AgMAct.take`), which holds `5`, and finishes with `some 5`, owning the
cell, holding no slot with a meeting ahead. -/
theorem take_triple {x : Unit} {V : SV × GV} {r : Tid} {φ : Prop}
    (u : Option (Nat × Nat → Nat)) (hB : BNone V.1.2.1)
    (hS : Solo pr V.1.2.2.1 r tA 2) (htk : (V.2 (r, 1)).taken = false)
    (QE : SEAssn Nat (Nat × Nat) Nat Nat TErr TM Nat) (D : DivPost Nat) :
    LTriple L (acc (.load (0, 0)) >>= fun v => pure (.done (some v)))
      (fun _ _ _ => (emp : MP) ∗ (AgMV.lent apl V.1.2.2.1 V.2 tA (some (.take (r, 1))) u ∗
        fun r => φ ∧ emp r))
      (PostA tA x V (some (.take (r, 1))) u) QE D := by
  have hT := takes_of hS
  refine LTriple.bind (Q := fun w _ _ _ a => w = 5 ∧ (cellPt (0, 0) Perm.full 5 ∗ emp) a)
    ((load_fr (0, 0) 5 emp _ _).conseq ?_ (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h))
    fun w => (LTriple.pure (Q := PostA tA x V (some (.take (r, 1))) u)
      (Next.done (some w))).conseq ?_ (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
  · intro o s h a ha
    obtain ⟨hl, -⟩ := emp_split ha
    rcases hl with ⟨π, A, hT', -, hout⟩ | ⟨hn, -⟩
    · obtain ⟨rfl, -, rfl⟩ := apl_inv hT'.1
      have h' : ownPt Ag.W (fun _ => Perm.full) V₀ a := by simpa [Ag] using hout
      exact sep_emp_r' (ag_pt.1 h')
    · exact absurd ⟨pr, Ag, hT, htk⟩ hn
  · rintro o s h a ⟨rfl, ha⟩
    exact post_build (A := fun e => AgMAct.back apl V.1.2.2.1 V.2 tA (some (.take (r, 1))) u e)
      (B := fun e => NxA tA x (V.1, AgMAct.view apl V.1.2.2.1 V.2 (some (.take (r, 1))) e)
        (Next.done (some 5)) o s h)
      .take (Res.Join.emp_left_iff.2 rfl) ⟨rfl, pr, Ag, hT, htk⟩
      ⟨⟨bnone_idle hB, idle_of_solo _ hS⟩, fun _ => ⟨rfl, sep_emp_r ha⟩,
        fun h => absurd rfl h⟩

/-- **The threads' specification** by its parts under the rule for groups meetings close, at the
plan `apl`, of the thread program alone: the writes borrow the cell from the group, `A`'s take
keeps it; the assertions read no memory, so they are stable; a thread waits only at a meeting,
which takes nothing out. -/
def tspec : AgMSyncSpec tprog Unit BarCarry.none RdvCarry.none apl where
  S _ := emp
  Inv := Iv
  Post := Po
  Wt := Wt'
  QE _ _ _ _ := fun _ _ _ _ => False
  D _ _ := True
  G _ _ _ := True
  uses := Us
  triple i x v c u := by
    cases c with
    | a0 r => exact open_triple i x v r u _ _
    | a1 r =>
      by_cases hp : IvP i v.1 v.2 (.a1 r)
      · obtain ⟨rfl, hB, hS, htk⟩ := hp
        exact write_triple (c := .a2 r) (φ := IvP tA v.1 v.2 (.a1 r)) u (Or.inl rfl) hB hS
          (fun q hq _ _ _ => ⟨⟨rfl, hB, solo_set _ hS 2, hq.trans htk⟩, rfl⟩) _ _
      · exact triple_of_false fun _ _ _ _ hr => hp (emp_split hr).2
    | a2 r =>
      by_cases hp : IvP i v.1 v.2 (.a2 r)
      · obtain ⟨rfl, hB, hS, htk⟩ := hp
        exact take_triple (φ := IvP tA v.1 v.2 (.a2 r)) u hB hS htk _ _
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
        exact write_triple (c := .fin (some 0)) (φ := IvP tB v.1 v.2 (.b1 r)) u (Or.inr rfl) hB hS
          (fun _ _ _ _ _ => ⟨⟨rfl, rfl, hB, idle_of_solo _ (solo_set _ hS 2)⟩, rfl⟩) _ _
      · exact triple_of_false fun _ _ _ _ hr => hp (emp_split hr).2
    | fin y =>
      refine triple_plain i x v (.fin y) _ u _ _ ?_
      rintro o s hi a ⟨⟨rfl, rfl, hB, hI⟩, ha⟩
      exact ⟨⟨bnone_idle hB, hI⟩, fun h => absurd h (by decide), fun _ => ha⟩
  guar _ _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  stableInv _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  stablePost _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  stableWt _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  join _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha := sep_elim_left ha fun _ h => False.elim h
  wake _ _ _ _ _ _ _ _ _ _ h := False.elim h
  leave _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha := sep_elim_left ha fun _ h => False.elim h
  gathered i x v r n val f π j g o s h a hv _ _ G hG _ ha := by
    obtain rfl : G = BarView.empty := hG
    rw [BarView.union_empty]
    obtain ⟨a₁, a₂, hj, ⟨⟨p, hp⟩, hI⟩, hpost⟩ := ha
    rw [hp] at hv
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hv)
    have ha₂ : a₂ = Res.emp := hpost
    subst ha₂
    obtain rfl := Res.Join.emp_left_iff.1 hj.comm
    exact hI g

/-! ## The launch rule -/

/-- What the host hands thread `i`: the cell (0,0), at some value, to `A` (thread `0`); nothing to
`B`. -/
def preA : Nat → MP
  | 0 => cell
  | _ => emp

/-- **The launch's specification by the language**: the threads' specification, the pool test's
rendezvous protocol `pr`, no barrier, the cell handed to `A`. -/
def tl : AgMLaunchSpec toy Unit BarCarry.none RdvCarry.none apl where
  ts := tspec
  y _ := ()
  proto _ := bp
  slot _ _ := none
  pre := preA
  proto_ok _ _ hb := by simp [toy] at hb
  slot_lt _ _ _ _ h := by cases h
  slot_inj _ _ _ _ _ _ h _ := by cases h
  slot_all _ _ hk _ := absurd hk (Nat.not_lt_zero _)
  rproto _ := pr
  rproto_ok k r hr := by
    match k with
    | 0 => simp [toy] at hr; subst hr; exact ⟨rfl, rfl⟩
    | k + 1 => simp [toy] at hr
  rmembers _ t _ ht := by
    change t ∈ [tA, tB] at ht
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl
    · exact ⟨0, Nat.zero_lt_two, rfl⟩
    · exact ⟨1, Nat.one_lt_two, rfl⟩
  start i ids o m a hi _ _ hids ha := by
    change ids = [ch 0] at hids
    subst hids
    change i < 2 at hi
    have hB : BNone (slotView (fun _ => bp) (fun _ s => (none : Option Nat) = some s)
        (List.take 0 [ch 0])) := by
      rw [List.take_zero, slotView_nil]; exact fun _ _ => rfl
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact ⟨⟨rfl, hB, start_solo (show tA ∈ pr.slots by decide), rfl⟩, ha⟩
    · exact ⟨⟨rfl, hB, start_solo (show tB ∈ pr.slots by decide)⟩, ha⟩
  S₀ _ s _ := tspec.S (L.get s) ∗ sepAll (List.range 2) preA
  QE₀ _ _ _ _ := False
  setup_ok := SyncLaunchSpec.tpure () fun _ _ _ _ h => h

/-- The host owns `S₀` at the start, whatever its oracle: the memory holds the cell (0,0). -/
theorem own_setup (o : Orc) : own (tl.S₀ o (L.set mem₀ mem₀) []) mem₀ := by
  change own ((emp : MP) ∗ (cell ∗ ((emp : MP) ∗ emp))) mem₀
  rw [emp_sep, sep_emp, sep_emp]
  exact own_mono (fun r h => ⟨0, by rw [cellPt_eq_ownPt]; exact h⟩)
    (own_ownPt mem₀ (· = (0, 0)) (fun _ => 0) (fun _ h => by subst h; rfl))

/-- **No barrier or rendezvous fault, a stuck pool's included, under every interleaving of the
launch.** -/
theorem toy_no_bar_fault (po : POrc) {k k' : Cfg TM TM Nat (LaunchCtl TC) (Option Nat)}
    {l l' : List (Ev Nat Unit)} {i b : Tid} {why : BarFail}
    (hr : Reach (launchProg toy) po (Cfg.init mem₀ mem₀ .setup) l k)
    (he : MoveFault (launchProg toy) po k i l' (.bar b why) k') : False :=
  agm_launch_no_bar_fault tl po mem₀ mem₀_wf (own_setup _) hr he

/-- **No join fault under every interleaving of the launch.** -/
theorem toy_no_join_fault (po : POrc) {k k' : Cfg TM TM Nat (LaunchCtl TC) (Option Nat)}
    {l l' : List (Ev Nat Unit)} {i t : Tid}
    (hr : Reach (launchProg toy) po (Cfg.init mem₀ mem₀ .setup) l k)
    {why : JoinFail} (he : MoveFault (launchProg toy) po k i l' (.join t why) k') : False :=
  agm_launch_no_join_fault tl po mem₀ mem₀_wf (own_setup _) hr he

/-- **The host's end**: once the host has finished, under every interleaving, its status is the
launch's, `none`, and every thread's postcondition is back beside the shared resource. -/
theorem toy_done (po : POrc) {k : Cfg TM TM Nat (LaunchCtl TC) (Option Nat)}
    {l : List (Ev Nat Unit)} (hr : Reach (launchProg toy) po (Cfg.init mem₀ mem₀ .setup) l k)
    {th : Thr TM TM Nat (LaunchCtl TC) (Option Nat)} {r : Option Nat}
    (hth : k.get Tid.root = some th) (hd : th.status = .done r) :
    r = none ∧ own (tspec.S k.mem ∗ sepAll (List.range 2) tl.doneR) k.mem :=
  agm_launch_done tl po rfl mem₀ mem₀_wf (own_setup _) hr hth hd

/-- **`A` ends with `5`**: under every interleaving, when `A` has finished and is not joined, with a
result `some n` (a launched thread's; the host's is `none`), `n = 5`, the value both threads wrote,
though their writes have no order. From the rule's invariant after the set-up
(`agm_launch_start`) and the rule's adequacy. -/
theorem toy_result (po : POrc) {k : Cfg TM TM Nat (LaunchCtl TC) (Option Nat)}
    {l : List (Ev Nat Unit)} (hr : Reach (launchProg toy) po (Cfg.init mem₀ mem₀ .setup) l k)
    {th : Thr TM TM Nat (LaunchCtl TC) (Option Nat)} {r : Option Nat}
    (hth : k.get tA = some th) (hd : th.status = .done r) (hj : th.joined = false) {n : Nat}
    (hn : r = some n) : n = 5 := by
  rcases agm_launch_start tl po mem₀ mem₀_wf (own_setup _) hr with
    rfl | ⟨_, _, hck, -, -⟩ | ⟨_, _, _, _, -, h₀, hr'⟩
  · obtain ⟨-, rfl⟩ := init_get_some hth; cases hd
  · cases hck
  · obtain ⟨x, -, hown⟩ := (agmLaunchSpec tl).toAgMSpec.adequacy_done h₀ hr' hth hd hj
    cases x with
    | host =>
      have h1 : r = toy.ok := own_elim hown fun _ h => h.1
      rw [hn] at h1; cases h1
    | thread _ =>
      have h1 : r = some 5 := own_elim hown fun _ h => (h.1 rfl).1
      rw [hn] at h1; cases h1; rfl

/-! ## Safety by kind

The launch with errors by kind (`tlK`): its threads' specification (`tspecK`) is `tspec` whose
error assertion is `kindQE` of the thread program's classifier (`TErr.kind`) and a trap assertion
that asks nothing (`trapQ`), and the set-up's error assertion is the same. The hypotheses of
safety by kind hold by `rfl`, so every thread error of the launch, under every interleaving, has an
allowed kind (`toy_safety_kind`), and a scheduler-driven run that faults ends in such an error
(`toy_run_safe`). -/

/-- **The threads' specification with errors by kind**: `tspec`, its error assertion `kindQE` of
the thread program's classifier; its triples are `tspec`'s, whose error assertion, `False`, is
stronger. -/
def tspecK : AgMSyncSpec tprog Unit BarCarry.none RdvCarry.none apl :=
  { tspec with
    QE := fun _ _ _ _ => kindQE tprog.kind trapQ
    triple := fun i x v c u => (tspec.triple i x v c u).conseq (fun _ _ _ _ h => h)
      (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => False.elim h) }

/-- **The launch's specification with errors by kind**: `tl` over `tspecK`, the set-up's error
assertion `kindQE` of the thread program's classifier too. -/
def tlK : AgMLaunchSpec toy Unit BarCarry.none RdvCarry.none apl :=
  { tl with
    ts := tspecK
    QE₀ := kindQE tprog.kind trapQ
    setup_ok := SyncLaunchSpec.tpure () fun _ _ _ _ h => h }

/-- **Every thread error has an allowed kind, under every interleaving of the launch.** -/
theorem toy_safety_kind (po : POrc) {k k' : Cfg TM TM Nat (LaunchCtl TC) (Option Nat)}
    {l l' : List (Ev Nat Unit)} {i : Tid} {e : TErr}
    (hr : Reach (launchProg toy) po (Cfg.init mem₀ mem₀ .setup) l k)
    (he : MoveFault (launchProg toy) po k i l' (.err e) k') : (TErr.kind e).allowed = true :=
  agm_launch_safety_kind tlK (fun _ _ _ _ => rfl) rfl po mem₀ mem₀_wf
    (own_setup (po.thr .root)) hr he

/-- **The scheduler-driven run of the launch is safe**: a run that ends in a fault ends in a thread
error of an allowed kind, never in a join, barrier or rendezvous fault. -/
theorem toy_run_safe (po : POrc) {k' : Cfg TM TM Nat (LaunchCtl TC) (Option Nat)}
    {l : List (Ev Nat Unit)} {i : Tid} {f : Fault TErr}
    (hrun : run (launchProg toy) po (Cfg.init mem₀ mem₀ .setup) = .ret l (.error (i, f), k')) :
    ∃ e, f = .err e ∧ (TErr.kind e).allowed = true :=
  agm_launch_run_safe tlK (fun _ _ _ _ => rfl) rfl po mem₀ mem₀_wf
    (own_setup (po.thr .root)) hrun

/-! ## Runs of the launch

The theorems hold of every interleaving, so they would hold of a launch whose threads never finish
too. The scheduler-driven run of the launch from the host's first configuration (`launchOuts`,
from `GpuKit.LogicSync`'s test) stops with no fault under three schedules, with the host finished
at the launch's status, `none`, `A` at `some 5` and `B` at `some 0`. The schedules give three
interleavings (`launchTags`): the host runs until it waits on its first join, then always the first
ready thread, so `A` acts first; a thread runs as soon as it is spawned; the host runs until it
waits, then the second ready thread, so `B` acts first. -/

-- the host ends with `none`, `A` with `some 5`, `B` with `some 0`, under three schedules
#guard launchOuts toy [.root, tA, tB] [] == [some none, some (some 5), some (some 0)]
#guard launchOuts toy [.root, tA, tB] (.replicate 20 1) ==
  [some none, some (some 5), some (some 0)]
#guard launchOuts toy [.root, tA, tB] (.replicate 8 0 ++ .replicate 20 1) ==
  [some none, some (some 5), some (some 0)]
-- three interleavings: `A` acts first under the first schedule, `B` under the third
#guard [launchTags toy [], launchTags toy (.replicate 20 1),
  launchTags toy (.replicate 8 0 ++ .replicate 20 1)].Nodup
#guard (launchTags toy []).find? (· != .root) == some tA
#guard (launchTags toy (.replicate 8 0 ++ .replicate 20 1)).find? (· != .root) == some tB

/-! ## Axioms -/

-- No axiom beyond the standard ones.

/--
info: 'FVM.Tests.GpuKit.LogicAgreed.toy_no_bar_fault' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_no_bar_fault

/--
info: 'FVM.Tests.GpuKit.LogicAgreed.toy_no_join_fault' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_no_join_fault

/--
info: 'FVM.Tests.GpuKit.LogicAgreed.toy_done' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_done

/--
info: 'FVM.Tests.GpuKit.LogicAgreed.toy_result' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_result

/--
info: 'FVM.Tests.GpuKit.LogicAgreed.toy_safety_kind' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_safety_kind

/--
info: 'FVM.Tests.GpuKit.LogicAgreed.toy_run_safe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_run_safe

end FVM.Tests.GpuKit.LogicAgreed
