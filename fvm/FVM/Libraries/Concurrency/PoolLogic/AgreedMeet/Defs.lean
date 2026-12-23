import FVM.Libraries.Concurrency.PoolLogic.SyncRule
import FVM.Libraries.Concurrency.PoolLogic.AgreedRule

/-!
# Agreed groups closed at a meeting: the plan and the ghost state

An agreed group (`PoolLogic.AgreedRule`) whose members meet: the cells `W` that several threads
write, with no order between their writes, all with one value `V`, opened before a meeting of a
rendezvous and closed by a later meeting of it, whose members each take out a share of `W`
(docs: pool logic, "Agreed groups closed at a meeting"). Provisional: no language uses this module
yet, so a release may change it without an alias.

**The plan** (`AgPlan`), keyed by the rendezvous's protocol as what meetings carry is
(`RdvCarry`), names for a meeting `j` the group it closes (`AgMeet`): the meeting `j₀ < j` before
which it opens (`openAt`), the member that opens it (`opener`), its cells and value, its members
(`M`, members of both meetings that attend both), the cells each member writes (`Wm`, every cell
by default; each cell some member's, `AgPlan.cover`) and what each attending member of `j` takes
out (`out`), a split of `W` in full at `V`. The value is a cell's: cells written by different
members may hold different values, so one group can hold several sets of cells, each written by
its own members.

**The right to write is the right to arrive.** A thread holding the rendezvous slot of a member,
past the opening meeting and not past the closing one, borrows `W` at a step, as a holder of a
token does in the agreed rule; a member arrives at the closing meeting only having written every
cell of its own set (`AgMArrive`). No token moves: slots move as the meeting rule moves them
(spawns, arrivals, leaves). Once the closing meeting completed, no member's slot is before it, so
nobody writes `W` any more and every cell, in the set of a member that arrived, holds `V`; a thread
that attended the closing meeting takes its share out at a step, the first one splitting `W` as the
plan says.

The ghost state (`AgMG`) keeps, for each group opened, its protocol and plan entry, the values its
cells hold now (`AgMSt.u`), the cells each thread wrote, whether `W` was split and who took its
share. A thread's view of the groups (`AgMV`) is, for each group, the cells it wrote, whether it
took its share and whether it opened it, all three as a thread sees a group not opened.
-/

namespace FVM.Concurrency

open FVM FVM.Memory MProp

/-- **A group a meeting closes**, as a plan names it: the meeting before which it opens, the
member that opens it, its cells, the value its members write to each, its members, the cells each
member writes before it arrives at the closing meeting (`Wm`, every cell unless the plan says
otherwise), and what each attending member of the closing meeting takes out. -/
structure AgMeet (Blk Loc Cell Info : Type) where
  /-- the meeting before which the group opens -/
  openAt : Nat
  /-- the member that opens it -/
  opener : Tid
  /-- the group's cells -/
  W : Loc → Prop
  /-- the value its members write to each cell -/
  V : Loc → Cell
  /-- its members -/
  M : List Tid
  /-- the cells member `m` writes before it arrives at the closing meeting (those of `W` in
  `Wm m`); by default every cell -/
  Wm : Tid → Loc → Prop := fun _ => W
  /-- what each attending member of the closing meeting takes out -/
  out : Tid → MProp Blk Loc Cell Info

/-- **The groups meetings close**, keyed by the rendezvous's protocol: for meeting `j`, the group
it closes, if any. The group opens at an earlier meeting attended by its opener and its members,
who attend the closing meeting too; it has a member; each of its cells is in some member's write
set; and what the attending members of the closing meeting take out is a split of its cells, in
full, at its value. -/
structure AgPlan (Blk Loc Cell Info : Type) where
  /-- the group meeting `j` of a rendezvous of protocol `π` closes -/
  grp : RdvProtocol Blk Loc Cell Info → Nat → Option (AgMeet Blk Loc Cell Info)
  /-- the opening meeting is before the closing one, which is one of the protocol's -/
  lt : ∀ π j A, grp π j = some A → A.openAt < j ∧ j < π.meetings
  /-- the opener attends the opening meeting -/
  opener_live : ∀ π j A, grp π j = some A → A.opener ∈ π.live A.openAt
  /-- the group has a member -/
  M_ne : ∀ π j A, grp π j = some A → A.M ≠ []
  /-- its members attend both meetings -/
  M_live : ∀ π j A, grp π j = some A → ∀ t ∈ A.M, t ∈ π.live A.openAt ∧ t ∈ π.live j
  /-- each cell is in some member's write set -/
  cover : ∀ π j A, grp π j = some A → ∀ l, A.W l → ∃ m ∈ A.M, A.Wm m l
  /-- **the split**: what the attending members of the closing meeting take out is the group's
  cells in full at its value -/
  split : ∀ π j A, grp π j = some A → ∀ a,
    ownPt A.W (fun _ => Perm.full) A.V a → sepAll (π.live j) A.out a

namespace AgPlan

variable {Blk Loc Cell Info : Type}

/-- **No meeting closes a group.** -/
def none : AgPlan Blk Loc Cell Info where
  grp _ _ := Option.none
  lt _ _ _ h := by cases h
  opener_live _ _ _ h := by cases h
  M_ne _ _ _ h := by cases h
  M_live _ _ _ h := by cases h
  cover _ _ _ h := by cases h
  split _ _ _ h := by cases h

/-- **A group whose members each write every cell covers its cells**: the form in which every
member writes the whole group, `AgMeet.Wm`'s default, gives `cover` from a member. -/
theorem cover_whole {A : AgMeet Blk Loc Cell Info} (hM : A.M ≠ [])
    (hW : ∀ m l, A.W l → A.Wm m l) : ∀ l, A.W l → ∃ m ∈ A.M, A.Wm m l := by
  intro l hl
  obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ hM
  exact ⟨m, hm, hW m l hl⟩

end AgPlan

/-- **An opened group, as the ghost state keeps it**: its rendezvous's protocol and plan entry, the
values its cells hold now, the cells each thread wrote, whether its cells were split, and which
threads took their share. -/
structure AgMSt (Blk Loc Cell Info : Type) where
  /-- the rendezvous's protocol -/
  π : RdvProtocol Blk Loc Cell Info
  /-- the plan's entry for the group -/
  A : AgMeet Blk Loc Cell Info
  /-- the value each cell holds now -/
  u : Loc → Cell
  /-- the cells each thread wrote -/
  ws : Tid → Loc → Prop
  /-- whether the cells were split into the members' shares -/
  split : Bool
  /-- the threads that took their share -/
  taken : Tid → Bool

/-- **What a thread sees of a group**: the cells it wrote, whether it took its share, whether it
opened the group. -/
structure AgMTv (Loc : Type) where
  /-- the cells the thread wrote -/
  ws : Loc → Prop
  /-- whether it took its share -/
  taken : Bool
  /-- whether it opened the group -/
  op : Bool

/-- What a thread sees of a group not opened: no cell written, no share taken, not opened. -/
def AgMTv.none {Loc : Type} : AgMTv Loc := ⟨fun _ => False, false, false⟩

/-- **A thread's view of the groups meetings close**, by name: the rendezvous and the closing
meeting. -/
abbrev AgMV (Loc : Type) := Tid × Nat → AgMTv Loc

/-- **The ghost state of the groups meetings close**: the groups opened, by name (the rendezvous
and the closing meeting), and a list holding every opened group's name. -/
structure AgMG (Blk Loc Cell Info : Type) where
  /-- the opened groups -/
  st : Tid × Nat → Option (AgMSt Blk Loc Cell Info)
  /-- a list holding every opened group's name -/
  ids : List (Tid × Nat)

variable {Blk Loc Cell Info : Type}

namespace AgMSt

/-- What thread `t` sees of the opened group. -/
def tv (s : AgMSt Blk Loc Cell Info) (t : Tid) : AgMTv Loc :=
  ⟨s.ws t, s.taken t, decide (s.A.opener = t)⟩

/-- **What the ghost state holds of an opened group**: its cells in full at their values until
they are split, then the shares not yet taken. -/
def cells (s : AgMSt Blk Loc Cell Info) (j : Nat) : MProp Blk Loc Cell Info :=
  if s.split then sepAll (s.π.live j) (fun t => if s.taken t then emp else s.A.out t)
  else ownPt s.A.W (fun _ => Perm.full) s.u

end AgMSt

namespace AgMG

/-- The ghost state with no group opened. -/
def empty : AgMG Blk Loc Cell Info := ⟨fun _ => Option.none, []⟩

/-- **Thread `t`'s view**: what it sees of each opened group, nothing of the others. -/
def view (G : AgMG Blk Loc Cell Info) (t : Tid) : AgMV Loc := fun γ =>
  match G.st γ with
  | some s => s.tv t
  | Option.none => AgMTv.none

/-- What the ghost state holds of group `γ`. -/
def part (G : AgMG Blk Loc Cell Info) (γ : Tid × Nat) : MProp Blk Loc Cell Info :=
  match G.st γ with
  | some s => s.cells γ.2
  | Option.none => emp

/-- **What the ghost state holds**: for every opened group, its cells or the shares not taken. -/
def held (G : AgMG Blk Loc Cell Info) : MProp Blk Loc Cell Info := sepAll G.ids G.part

/-- What the ghost state holds but group `γ`'s part. -/
def rest (G : AgMG Blk Loc Cell Info) (γ : Tid × Nat) : MProp Blk Loc Cell Info :=
  sepAll G.ids (upd G.part γ emp)

/-- Group `γ` now `s`. -/
def set (G : AgMG Blk Loc Cell Info) (γ : Tid × Nat) (s : AgMSt Blk Loc Cell Info) :
    AgMG Blk Loc Cell Info :=
  { G with st := fun δ => if δ = γ then some s else G.st δ }

/-- **Group `γ` opened**, of protocol `π` and plan entry `A`, its cells at `u₀`. -/
def opn (G : AgMG Blk Loc Cell Info) (γ : Tid × Nat) (π : RdvProtocol Blk Loc Cell Info)
    (A : AgMeet Blk Loc Cell Info) (u₀ : Loc → Cell) : AgMG Blk Loc Cell Info where
  st δ := if δ = γ then some ⟨π, A, u₀, fun _ _ => False, false, fun _ => false⟩ else G.st δ
  ids := γ :: G.ids

/-- **The groups agree with the rendezvous's ghost state `rg`**, under plan `ap`, and with a
configuration `k`:
* the names are listed once, each opened group under its rendezvous's protocol and plan entry;
* **a group not opened has its opener's slot before the opening meeting** (so a member past the
  opening meeting, which completed, finds it opened);
* a cell some thread wrote is the group's, at its value, and once the slot of a member whose
  write set holds a cell reached the closing meeting, that cell holds the value;
* the cells are split only once every member's slot reached the closing meeting; a thread that
  took its share attends it;
* a thread that does not exist wrote nothing, took nothing and opened nothing. -/
structure Ok {σ μ E C R : Type} (ap : AgPlan Blk Loc Cell Info) (G : AgMG Blk Loc Cell Info)
    (rg : RdvGhost Blk Loc Cell Info) (k : Cfg σ μ E C R) : Prop where
  /-- the names are listed once -/
  nodup : G.ids.Nodup
  /-- every opened group is listed -/
  listed : ∀ γ s, G.st γ = some s → γ ∈ G.ids
  /-- every listed group is opened -/
  ids_some : ∀ γ ∈ G.ids, (G.st γ).isSome
  /-- an opened group is under its rendezvous's protocol and its plan entry -/
  plan : ∀ γ s, G.st γ = some s → rg.protocol γ.1 = some s.π ∧ ap.grp s.π γ.2 = some s.A
  /-- **a group not opened has its opener's slot before the opening meeting** -/
  closed : ∀ r π j A, rg.protocol r = some π → ap.grp π j = some A → G.st (r, j) = Option.none →
    ¬ RSlot.reached A.openAt (rg.slot r A.opener)
  /-- **a cell some thread wrote is the group's, at its value** -/
  agreed : ∀ γ s t l, G.st γ = some s → s.ws t l → s.A.W l ∧ s.u l = s.A.V l
  /-- once the slot of a member whose write set holds a cell reached the closing meeting, that cell
  holds the value -/
  full : ∀ γ s, G.st γ = some s → ∀ l, s.A.W l →
    (∃ m ∈ s.A.M, s.A.Wm m l ∧ RSlot.reached γ.2 (rg.slot γ.1 m)) → s.u l = s.A.V l
  /-- the cells are split only once every member's slot reached the closing meeting -/
  splitAll : ∀ γ s, G.st γ = some s → s.split = true →
    ∀ m ∈ s.A.M, RSlot.reached γ.2 (rg.slot γ.1 m)
  /-- a thread that took its share attends the closing meeting, and the cells were split -/
  taken : ∀ γ s t, G.st γ = some s → s.taken t = true → s.split = true ∧ t ∈ s.π.live γ.2
  /-- a thread that does not exist wrote nothing, took nothing and opened nothing -/
  absent : ∀ t, k.get t = Option.none → ∀ γ s, G.st γ = some s →
    (∀ l, ¬ s.ws t l) ∧ s.taken t = false ∧ s.A.opener ≠ t

end AgMG

/-- **What an arrival at a meeting owes the groups**, for thread `i` at its views `v` (the
combined component's) and `a` (the groups'): at the meeting the arrival is at (the first meeting
at or after its slot's position that lists it), the opener of a group that opens before that
meeting has opened it, and a member of a group that meeting closes has written every cell of its
write set (`AgMeet.Wm`; `AgMArrive_whole` for a group whose members each write every cell). Any
other request owes nothing. -/
def AgMArrive {X C : Type} (ap : AgPlan Blk Loc Cell Info) (i : Tid)
    (v : SyncV X Blk Loc Cell Info) (a : AgMV Loc) : BarReq C → Prop
  | .rdv (.meet r _ _ _ _ _) => ∀ (π : RdvProtocol Blk Loc Cell Info) p j', v.2.2.1 r i = some (π, p) →
      p ≤ j' → j' < π.meetings → i ∈ π.mem j' → (∀ j'', p ≤ j'' → j'' < j' → i ∉ π.mem j'') →
      ∀ j A, ap.grp π j = some A →
        (A.openAt = j' → A.opener = i → (a (r, j)).op = true) ∧
        (j = j' → i ∈ A.M → ∀ l, A.W l → A.Wm i l → (a (r, j)).ws l)
  | _ => True

/-- **The arrival owed when each member writes every cell**: when every group of the plan has its
members each write every cell (`AgMeet.Wm`'s default), a member arriving at a group's closing
meeting owes every cell of the group written. -/
theorem AgMArrive_whole {X C : Type} {ap : AgPlan Blk Loc Cell Info} {i : Tid}
    {v : SyncV X Blk Loc Cell Info} {a : AgMV Loc} {r : Tid} {key ms val kd} {f : Gather → C}
    (hW : ∀ π j A, ap.grp π j = some A → ∀ m l, A.W l → A.Wm m l) :
    AgMArrive ap i v a (.rdv (.meet r key ms val kd f)) ↔
      ∀ (π : RdvProtocol Blk Loc Cell Info) p j', v.2.2.1 r i = some (π, p) →
        p ≤ j' → j' < π.meetings → i ∈ π.mem j' → (∀ j'', p ≤ j'' → j'' < j' → i ∉ π.mem j'') →
        ∀ j A, ap.grp π j = some A →
          (A.openAt = j' → A.opener = i → (a (r, j)).op = true) ∧
          (j = j' → i ∈ A.M → ∀ l, A.W l → (a (r, j)).ws l) := by
  simp only [AgMArrive]
  refine forall_congr' fun π => forall_congr' fun p => forall_congr' fun j' =>
    forall_congr' fun hv => forall_congr' fun hp => forall_congr' fun hj => forall_congr' fun hm =>
    forall_congr' fun hf => forall_congr' fun j => forall_congr' fun A => forall_congr' fun hA => ?_
  refine and_congr Iff.rfl (forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun l => ?_)
  exact ⟨fun h hl => h hl (hW π j A hA i l hl), fun h hl _ => h hl⟩

end FVM.Concurrency
