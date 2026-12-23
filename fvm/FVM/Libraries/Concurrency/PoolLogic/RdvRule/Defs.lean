import FVM.Libraries.Concurrency.PoolLogic.PhaseRule
import FVM.Libraries.Concurrency.Pool.Barrier.Rendezvous.Moves

/-!
# The pool logic at rendezvous: protocols, slots, views and the ghost state

The definitions of the meeting rule (`PoolLogic.RdvRule`), the rendezvous's counterpart of the
phase rule (`PoolLogic.PhaseRule`). A rendezvous (`Rdv`, `Pool.Barrier.Rendezvous`) holds meetings
named by their member lists, each gathering its participants' payloads; its members are threads,
named by their ids.

Each rendezvous has a **rendezvous protocol** (`RdvProtocol`), chosen by the proof of the step
that creates it and fixed from then on: its members (`slots`, thread ids), its meetings in one
global order, each with its key and member list as the program passes them and its level, and for
each meeting `j` and member `t` the resource `pre j t v` it hands in when it brings payload `v` and
the resource
`post j t g` it takes out of a meeting that gathered `g`. The payload is whatever the arriving
thread brings, so it may depend on the run. A meeting's **attending members** (`live`, all its
members by default) are those that arrive at it; the others quit before it, and it completes
without them once they have. **The meeting rule**: the attending members of a meeting
redistribute their resources through it, provided `∗ₜ pre j t (vals t) ⊢ ∗ₜ post j t g` over them
for every choice of payloads `vals`, where `g` lists every attending member with its payload, in
member order (`RdvProtocol.rule`, `RdvProtocol.gatherOf`); each resumes with that gather.

A slot is a ghost right named by its member's thread id (`RSlot`): the creator holds all, a spawn
passes some to the child, as barrier slots, and only thread `t` arrives with slot `t`, since the
object counts arrivals by thread id. A slot's **position** is the number of meetings, in the global
order, behind it; it arrives at the next meeting that lists it.
-/

namespace FVM.Concurrency

open FVM FVM.Memory MProp

/-! ## Protocols -/

/-- **Member `u` is known gone at meeting `j`**, read off the meetings' member lists `mem` and
attending members `live`: every member attending `j` is listed at an earlier meeting that lists `u`
and that `u` does not attend. That earlier meeting completes only once `u` has quit, and each
member attending `j` gets past it before it arrives at `j`, so `u` has quit before any arrival at
`j`: the order of the protocol's meetings tells it, whatever the run. -/
def RdvProtocol.GoneAt (mem live : Nat → List Tid) (u : Tid) (j : Nat) : Prop :=
  ∀ i ∈ live j, ∃ j₀, j₀ < j ∧ i ∈ mem j₀ ∧ u ∈ mem j₀ ∧ u ∉ live j₀

/-- **A rendezvous protocol**, fixed at the rendezvous's creation: its members by thread id
(`slots`), its meetings `0 … meetings - 1` in one global order, the level of each meeting (on the
barriers' scale, never decreasing along each member's meetings), whether it is strict and keeps exit
order, and for each meeting `j` its key, its member list as the program passes it, its attending
members (`live j`, the members that arrive at it, all of them by default), and for each member `t`
the resource it hands in with a payload `v` (`pre j t v`) and the one it takes out of a meeting that
gathered `g` (`post j t g`). A member listed at a meeting it does not attend quits the rendezvous
before it (`RdvProtocol.Quits`), and the meeting completes without it once it has: the pool counts a
member that quit as arrived. At a strict rendezvous, of two meetings whose member lists share a
thread not known gone at either (`RdvProtocol.GoneAt`), the later one's attending members are
members of the earlier (`uniform`), so no arrival clashes: a pending arrival whose list shares a
thread that has not quit with an arrival's is at the same meeting (keys may differ from meeting to
meeting), since that thread, having not quit, is known gone at neither meeting, and of two different
meetings, the thread at the later one attends it, so is a member of the earlier one, which it has
passed, so that the earlier one has completed. The meeting rule (`rule`): whatever
payloads the attending members bring, what they hand in is what they take out of the meeting's
gather, redistributed. -/
structure RdvProtocol (Blk Loc Cell Info : Type) where
  /-- the members, by thread id -/
  slots : List Tid
  /-- the number of meetings -/
  meetings : Nat
  /-- the level of meeting `j`: a thread arrives at meeting `j` only if each other slot it holds is
  of a higher level at every meeting ahead of it (`RdvView.LevelOk`) -/
  level : Nat → Nat
  /-- whether the rendezvous is strict -/
  strict : Bool
  /-- whether the rendezvous keeps exit order -/
  exitOrd : Bool
  /-- the key every arrival at meeting `j` carries -/
  key : Nat → BKey
  /-- meeting `j`'s member list, as the program passes it -/
  mem : Nat → List Tid
  /-- meeting `j`'s attending members, in member order: the members that arrive at it, the others
  quitting before it; all its members by default -/
  live : Nat → List Tid := mem
  /-- what member `t` hands in at meeting `j` when it brings payload `v` -/
  pre : Nat → Tid → List Nat → MProp Blk Loc Cell Info
  /-- what member `t` takes out of meeting `j`, read on the meeting's gather -/
  post : Nat → Tid → Gather → MProp Blk Loc Cell Info
  /-- the members are distinct -/
  slots_nodup : slots.Nodup
  /-- a meeting's members are distinct -/
  mem_nodup : ∀ j, j < meetings → (mem j).Nodup
  /-- a meeting's members are members of the rendezvous -/
  mem_slots : ∀ j, j < meetings → ∀ t ∈ mem j, t ∈ slots
  /-- a meeting's attending members are some of its members, in member order -/
  live_sub : ∀ j, j < meetings → (live j).Sublist (mem j) := by
    intro _ _; exact List.Sublist.refl _
  /-- at a strict rendezvous, of two meetings whose lists share a thread not known gone at either
  (`RdvProtocol.GoneAt`), the later one's attending members are members of the earlier (its list is
  the earlier one, a sub-group of it, or names besides members that do not attend it); lists that
  share only threads known gone ask nothing -/
  uniform : strict = true → ∀ j j', j < j' → j' < meetings →
    (∃ u, u ∈ mem j ∧ u ∈ mem j' ∧ ¬ RdvProtocol.GoneAt mem live u j ∧
      ¬ RdvProtocol.GoneAt mem live u j') → ∀ t ∈ live j', t ∈ mem j
  /-- the levels never decrease along each member's meetings: of two meetings that list a thread,
  the later is of a level at least the earlier's -/
  level_mono : ∀ t j j', j ≤ j' → j' < meetings → t ∈ mem j → t ∈ mem j' → level j ≤ level j'
  /-- **the meeting rule**: whatever payloads `vals` a meeting's attending members bring, the
  resources they hand in are those they take out of the meeting's gather -/
  rule : ∀ j, j < meetings → ∀ (vals : Tid → List Nat) a,
    sepAll (live j) (fun t => pre j t (vals t)) a →
      sepAll (live j) (fun t => post j t ((live j).map fun u => (u, vals u))) a

namespace RdvProtocol

variable {Blk Loc Cell Info : Type}

/-- **What meeting `j` gathers** when each attending member `t` brings payload `vals t`: each
attending member with its payload, in member order. -/
def gatherOf (π : RdvProtocol Blk Loc Cell Info) (j : Nat) (vals : Tid → List Nat) : Gather :=
  (π.live j).map fun t => (t, vals t)

/-- **Slot `t` at position `p` has a meeting ahead**: a meeting at or after `p` lists it. -/
def ahead (π : RdvProtocol Blk Loc Cell Info) (t : Tid) (p : Nat) : Prop :=
  ∃ j, p ≤ j ∧ j < π.meetings ∧ t ∈ π.mem j

/-- **Member `t`, its slot at position `p`, may quit**: every meeting at or after `p` that lists
it is one it does not attend, at a rendezvous without exit order (with exit order, an arrival
whose list names a member that quit faults). With no meeting ahead, it may quit at any rendezvous
(`Quits.of_not_ahead`). -/
def Quits (π : RdvProtocol Blk Loc Cell Info) (t : Tid) (p : Nat) : Prop :=
  ∀ j, p ≤ j → j < π.meetings → t ∈ π.mem j → t ∉ π.live j ∧ π.exitOrd = false

/-- **A member with no meeting ahead may quit.** -/
theorem Quits.of_not_ahead {π : RdvProtocol Blk Loc Cell Info} {t : Tid} {p : Nat}
    (h : ¬ π.ahead t p) : π.Quits t p :=
  fun j hp hj ht => absurd ⟨j, hp, hj, ht⟩ h

/-- An attending member of a meeting is one of its members. -/
theorem mem_of_live (π : RdvProtocol Blk Loc Cell Info) {j : Nat} (hj : j < π.meetings)
    {t : Tid} (ht : t ∈ π.live j) : t ∈ π.mem j :=
  (π.live_sub j hj).subset ht

/-- A meeting's attending members are distinct. -/
theorem live_nodup (π : RdvProtocol Blk Loc Cell Info) {j : Nat} (hj : j < π.meetings) :
    (π.live j).Nodup :=
  (π.mem_nodup j hj).sublist (π.live_sub j hj)

/-- **Slot `t` at position `p` is above level `lv`**: every meeting at or after `p` that lists it
is of a higher level. Since levels never decrease along a member's meetings (`level_mono`), its
next meeting being above `lv` is enough (`above_of_next`); a slot with no meeting ahead is above
every level (`above_of_not_ahead`). -/
def above (π : RdvProtocol Blk Loc Cell Info) (t : Tid) (p lv : Nat) : Prop :=
  ∀ j, p ≤ j → j < π.meetings → t ∈ π.mem j → lv < π.level j

/-- A slot with no meeting ahead is above every level. -/
theorem above_of_not_ahead (π : RdvProtocol Blk Loc Cell Info) {t : Tid} {p : Nat}
    (h : ¬ π.ahead t p) (lv : Nat) : π.above t p lv :=
  fun j hp hj ht => absurd ⟨j, hp, hj, ht⟩ h

/-- **A slot is above `lv` when its next meeting is**: meeting `j₀` lists `t` and no meeting from
`p` to before `j₀` does, so every meeting at or after `p` listing `t` is of a level at least `j₀`'s
(`level_mono`). -/
theorem above_of_next (π : RdvProtocol Blk Loc Cell Info) {t : Tid} {p j₀ lv : Nat}
    (ht : t ∈ π.mem j₀) (hskip : ∀ j, p ≤ j → j < j₀ → t ∉ π.mem j)
    (hlv : lv < π.level j₀) : π.above t p lv := fun j hpj hj htj => by
  have hj₀ : j₀ ≤ j := Nat.le_of_not_lt fun h => hskip j hpj h htj
  exact Nat.lt_of_lt_of_le hlv (π.level_mono t j₀ j hj₀ hj ht htj)

/-- A slot above `lv` at position `p` is above it at every later position. -/
theorem above_mono (π : RdvProtocol Blk Loc Cell Info) {t : Tid} {p p' lv : Nat} (hp : p ≤ p')
    (h : π.above t p lv) : π.above t p' lv :=
  fun j hj => h j (Nat.le_trans hp hj)

/-- **What an arrival of kind `kd` hands in** from member `t` at meeting `j` with payload `v`:
the protocol's `pre j t v` for an arrival that synchronises; for one that synchronises with
nothing, `pre j t v` on the empty resource only, so pure facts and no memory (as
`BarProtocol.handIn`). -/
def handIn (π : RdvProtocol Blk Loc Cell Info) :
    DropKind → Nat → Tid → List Nat → MProp Blk Loc Cell Info
  | .sync, j, t, v => π.pre j t v
  | .unsync, j, t, v => fun r => r = Res.emp ∧ π.pre j t v r

/-- What an arrival hands in gives the protocol's `pre`. -/
theorem handIn_pre (π : RdvProtocol Blk Loc Cell Info) {kd : DropKind} {j : Nat} {t : Tid}
    {v : List Nat} {r : Res Blk Loc Cell Info} (h : π.handIn kd j t v r) : π.pre j t v r := by
  cases kd
  · exact h
  · exact h.2

end RdvProtocol

/-! ## Slots and views -/

/-- **The ghost state of one slot** of a rendezvous, the slot of member `t`: held by `h`, at
position `p` (the meetings before `p` are behind it), or waiting, `t` having arrived at meeting `j`
with payload `v` and not left it. A slot whose member quit has no state. -/
inductive RSlot where
  /-- held by `h`, at position `p` -/
  | idle (h : Tid) (p : Nat)
  /-- its member arrived at meeting `j` with payload `v` and has not left it -/
  | wait (j : Nat) (v : List Nat)
  deriving DecidableEq

namespace RSlot

/-- The thread holding slot `t`: a waiting slot is held by its member. -/
def who (t : Tid) : RSlot → Tid
  | .idle h _ => h
  | .wait _ _ => t

/-- The slot's position: a slot waiting at meeting `j` is at `j + 1`. -/
def pos : RSlot → Nat
  | .idle _ p => p
  | .wait j _ => j + 1

/-- The slot given to thread `n`; a waiting slot stays with its member. -/
def give (n : Tid) : RSlot → RSlot
  | .idle _ p => .idle n p
  | .wait j v => .wait j v

/-- The slot without its holder: what the object's agreement reads. -/
def shape : RSlot → Nat ⊕ (Nat × List Nat)
  | .idle _ p => .inl p
  | .wait j v => .inr (j, v)

@[simp] theorem give_pos (n : Tid) (sg : RSlot) : (sg.give n).pos = sg.pos := by cases sg <;> rfl

@[simp] theorem give_shape (n : Tid) (sg : RSlot) : (sg.give n).shape = sg.shape := by
  cases sg <;> rfl

/-- Slot states `sl` with slot `t` set to `v`. -/
def upd (sl : Tid → Option RSlot) (t : Tid) (v : Option RSlot) : Tid → Option RSlot :=
  fun t' => if t' = t then v else sl t'

@[simp] theorem upd_same (sl : Tid → Option RSlot) (t : Tid) (v : Option RSlot) :
    upd sl t v t = v := by simp [upd]

theorem upd_ne (sl : Tid → Option RSlot) {t t' : Tid} (v : Option RSlot) (h : t' ≠ t) :
    upd sl t v t' = sl t' := by simp [upd, h]

/-- **Slot state `sg` has reached meeting `j`**: it arrived at `j` or is past it, or its member
quit (`none`). -/
def reached (j : Nat) : Option RSlot → Prop
  | none => True
  | some (.idle _ p) => j < p
  | some (.wait j' _) => j ≤ j'

/-- **Slot state `sg` is past meeting `j`**: it left `j` or a later meeting. A member that quit
is past no meeting: it may be listed, absent, at meetings still open. -/
def past (j : Nat) : Option RSlot → Prop
  | none => False
  | some (.idle _ p) => j < p
  | some (.wait j' _) => j < j'

end RSlot

/-- **A thread's view of the rendezvous**: for each rendezvous and slot it holds, the protocol and
the slot's position. A ghost argument of the thread's assertions, which only the pool changes. -/
abbrev RdvView (Blk Loc Cell Info : Type) :=
  Tid → Tid → Option (RdvProtocol Blk Loc Cell Info × Nat)

namespace RdvView

variable {Blk Loc Cell Info : Type}

/-- No slot. -/
def empty : RdvView Blk Loc Cell Info := fun _ _ => none

/-- `V` with slot `t` of rendezvous `r` set to `v`. -/
def set (V : RdvView Blk Loc Cell Info) (r t : Tid)
    (v : Option (RdvProtocol Blk Loc Cell Info × Nat)) : RdvView Blk Loc Cell Info :=
  fun r' t' => if r' = r ∧ t' = t then v else V r' t'

/-- `V` with every slot of a new rendezvous `r` of protocol `π`, at position `0`: what its
creator holds. -/
def add (V : RdvView Blk Loc Cell Info) (r : Tid) (π : RdvProtocol Blk Loc Cell Info) :
    RdvView Blk Loc Cell Info :=
  fun r' t => if r' = r then (if t ∈ π.slots then some (π, 0) else none) else V r' t

/-- `W` is part of `V`: a spawn passes the child only slots the parent holds. -/
def Sub (W V : RdvView Blk Loc Cell Info) : Prop := ∀ r t y, W r t = some y → V r t = some y

/-- `V` without the slots `W` names: what a spawn leaves the parent. -/
def without (V W : RdvView Blk Loc Cell Info) : RdvView Blk Loc Cell Info :=
  fun r t => if (W r t).isSome then none else V r t

/-- **No slot has a meeting ahead**: a thread finishes, or waits for a join, only then. -/
def Idle (V : RdvView Blk Loc Cell Info) : Prop :=
  ∀ r t π p, V r t = some (π, p) → ¬ π.ahead t p

/-- **The level rule** at an arrival at rendezvous `r` with slot `t`, of level `lv` (the level of
the meeting it arrives at): every other slot is above `lv` (`RdvProtocol.above`), each meeting
ahead of it of a higher level. -/
def LevelOk (V : RdvView Blk Loc Cell Info) (r t : Tid) (lv : Nat) : Prop :=
  ∀ r' t' π' p', ¬ (r' = r ∧ t' = t) → V r' t' = some (π', p') → π'.above t' p' lv

theorem empty_sub (V : RdvView Blk Loc Cell Info) : empty.Sub V := fun _ _ _ h => by cases h

theorem empty_idle : (empty : RdvView Blk Loc Cell Info).Idle := fun _ _ _ _ h => by cases h

end RdvView

/-! ## The ghost state -/

/-- **The rendezvous's ghost state**: the rendezvous created so far, each one's protocol, the
state of each of its slots, the pool's number of each protocol meeting once opened, whether each
protocol meeting has completed, and what each completed one gathered. -/
structure RdvGhost (Blk Loc Cell Info : Type) where
  /-- the rendezvous created, in order -/
  ids : List Tid
  /-- rendezvous `r`'s protocol, once created -/
  protocol : Tid → Option (RdvProtocol Blk Loc Cell Info)
  /-- slot `t` of rendezvous `r`; none before creation or once its member quit -/
  slot : Tid → Tid → Option RSlot
  /-- the pool's number of meeting `j` of rendezvous `r`, once its first arrival opened it -/
  num : Tid → Nat → Option Nat
  /-- whether meeting `j` of rendezvous `r` has completed -/
  fin : Tid → Nat → Bool
  /-- what meeting `j` of rendezvous `r` gathered, once completed -/
  gat : Tid → Nat → Option Gather

namespace RdvGhost

variable {Blk Loc Cell Info : Type}

/-- No rendezvous: the ghost state of a pool's start. -/
def empty : RdvGhost Blk Loc Cell Info :=
  ⟨[], fun _ => none, fun _ _ => none, fun _ _ => none, fun _ _ => false, fun _ _ => none⟩

/-- **Thread `u`'s view**: the slots it holds, with their protocol and position. -/
def view (rg : RdvGhost Blk Loc Cell Info) (u : Tid) : RdvView Blk Loc Cell Info := fun r t =>
  match rg.protocol r, rg.slot r t with
  | some π, some sg => if sg.who t = u then some (π, sg.pos) else none
  | _, _ => none

/-- The ghost state with slot `t` of `r` set to `v`. -/
def setSlot (rg : RdvGhost Blk Loc Cell Info) (r t : Tid) (v : Option RSlot) :
    RdvGhost Blk Loc Cell Info :=
  { rg with slot := fun r' t' => if r' = r ∧ t' = t then v else rg.slot r' t' }

/-- The ghost state after thread `i` created rendezvous `r` of protocol `π`: it holds every slot,
at position `0`; no meeting has opened. -/
def create (rg : RdvGhost Blk Loc Cell Info) (r : Tid) (π : RdvProtocol Blk Loc Cell Info)
    (i : Tid) : RdvGhost Blk Loc Cell Info where
  ids := rg.ids ++ [r]
  protocol r' := if r' = r then some π else rg.protocol r'
  slot r' t := if r' = r then (if t ∈ π.slots then some (.idle i 0) else none) else rg.slot r' t
  num r' j := if r' = r then none else rg.num r' j
  fin r' j := if r' = r then false else rg.fin r' j
  gat r' j := if r' = r then none else rg.gat r' j

/-- The ghost state after a spawn passed thread `n` the slots `W` names. -/
def give (rg : RdvGhost Blk Loc Cell Info) (n : Tid) (W : RdvView Blk Loc Cell Info) :
    RdvGhost Blk Loc Cell Info :=
  { rg with slot := fun r t => if (W r t).isSome then (rg.slot r t).map (RSlot.give n)
      else rg.slot r t }

@[simp] theorem empty_view (u : Tid) : (empty : RdvGhost Blk Loc Cell Info).view u = .empty := by
  funext r t; simp [view, empty, RdvView.empty]

end RdvGhost

/-! ## What the rendezvous hold -/

/-- **What a rendezvous of protocol `π` holds for slot `t`**, given what each completed meeting
gathered (`gat`): a slot waiting at meeting `j` with payload `v` handed in `pre j t v` until the
meeting completes, then holds `post j t g` for its member to take out, `g` the meeting's gather;
any other holds nothing. -/
def RdvProtocol.held {Blk Loc Cell Info : Type} (π : RdvProtocol Blk Loc Cell Info)
    (gat : Nat → Option Gather) (t : Tid) : Option RSlot → MProp Blk Loc Cell Info
  | some (.wait j v) => match gat j with
    | some g => π.post j t g
    | none => π.pre j t v
  | _ => emp

/-- **The resources rendezvous `r` holds**, over its slots. -/
def rdvHeld {Blk Loc Cell Info : Type} (rg : RdvGhost Blk Loc Cell Info) (r : Tid) :
    MProp Blk Loc Cell Info :=
  match rg.protocol r with
  | some π => sepAll π.slots fun t => π.held (rg.gat r) t (rg.slot r t)
  | none => emp

/-- The resources every rendezvous holds. -/
def rdvsHeld {Blk Loc Cell Info : Type} (rg : RdvGhost Blk Loc Cell Info) :
    MProp Blk Loc Cell Info :=
  sepAll rg.ids (rdvHeld rg)

/-! ## Agreement with the object -/

/-- **Rendezvous object `o` agrees with protocol `π`**, slot states `sl`, meeting numbers `nm`,
completions `fin` and gathers `gat`:

* it is strict and keeps exit order as the protocol says, and its numbering is sound (`Rdv.Ok`);
* a member has quit exactly when it has no slot; a meeting that lists it and has not completed is
  one it does not attend, at a rendezvous without exit order;
* a waiting slot is at a meeting of the protocol that it attends, opened under a pool number;
  while the meeting is open, the slot's arrival pends there with the protocol's key and list and
  the payload the slot recorded;
* every pending arrival is such a slot's;
* a meeting has completed exactly when its gather is recorded; that gather is the meeting's result,
  lists the meeting's attending members in member order, and each member still waiting at it with
  the payload it brought;
* pool numbers are distinct and given, an open meeting has no result, an opened one is one of the
  protocol's, and an unopened one of the protocol's has no member with a slot that reached it;
* a member with a slot past a meeting it is listed in has seen it complete, a completed meeting's
  members have all reached it or quit, and an open meeting has a member that has neither quit nor
  arrived at it, and one waiting at it;
* a member's slot never passes a meeting that lists it and that it does not attend, since it
  arrives only at the first meeting ahead that lists it, one it attends. -/
structure MeetOk {Blk Loc Cell Info : Type} (π : RdvProtocol Blk Loc Cell Info) (o : Rdv)
    (sl : Tid → Option RSlot) (nm : Nat → Option Nat) (fin : Nat → Bool)
    (gat : Nat → Option Gather) : Prop where
  /-- the rendezvous is strict as the protocol says -/
  strict : o.strict = π.strict
  /-- the rendezvous keeps exit order as the protocol says -/
  exitOrd : o.exitOrd = π.exitOrd
  /-- the object's numbering is sound -/
  numbering : o.Ok
  /-- no slot beyond the members -/
  out : ∀ t, t ∉ π.slots → sl t = none
  /-- a member that quit has no slot -/
  gone : ∀ t ∈ o.gone, sl t = none
  /-- a member without a slot has quit -/
  noSlot : ∀ t ∈ π.slots, sl t = none → t ∈ o.gone
  /-- a member without a slot has seen every meeting listing it complete, but those it does not
  attend, at a rendezvous without exit order -/
  over : ∀ t, sl t = none → ∀ j, j < π.meetings → t ∈ π.mem j →
    fin j = true ∨ (t ∉ π.live j ∧ π.exitOrd = false)
  /-- a waiting slot is at a meeting of the protocol that lists it -/
  waitMem : ∀ t j v, sl t = some (.wait j v) → j < π.meetings ∧ t ∈ π.mem j
  /-- a waiting slot's member attends its meeting -/
  waitLive : ∀ t j v, sl t = some (.wait j v) → t ∈ π.live j
  /-- a waiting slot's meeting is opened, and while open, the slot's arrival pends there with the
  payload it recorded -/
  waitAt : ∀ t j v, sl t = some (.wait j v) → ∃ n, nm j = some n ∧
    (fin j = false → (n, ⟨t, π.key j, π.mem j, v⟩) ∈ o.pending)
  /-- every pending arrival is a waiting slot's, at an open meeting, as the protocol says, with the
  payload the slot recorded -/
  pend : ∀ q ∈ o.pending, ∃ j, j < π.meetings ∧ nm j = some q.1 ∧ fin j = false ∧
    sl q.2.tid = some (.wait j q.2.val) ∧ q.2 = ⟨q.2.tid, π.key j, π.mem j, q.2.val⟩
  /-- a meeting has completed exactly when its gather is recorded -/
  gatFin : ∀ j, (gat j).isSome = fin j
  /-- a completed meeting's result is its recorded gather -/
  finRes : ∀ j n g, nm j = some n → gat j = some g → o.result n = some g
  /-- a recorded gather lists the meeting's attending members, each still waiting at it with its
  payload -/
  gatOf : ∀ j g, gat j = some g → ∃ vals, g = π.gatherOf j vals ∧
    ∀ t v, sl t = some (.wait j v) → vals t = v
  /-- a completed meeting was opened -/
  finNum : ∀ j, fin j = true → (nm j).isSome
  /-- an open meeting has no result -/
  openRes : ∀ j n, nm j = some n → fin j = false → o.result n = none
  /-- pool numbers name one meeting each -/
  nmInj : ∀ j j' n, nm j = some n → nm j' = some n → j = j'
  /-- pool numbers are below the next one -/
  nmLt : ∀ j n, nm j = some n → n < o.next
  /-- an opened meeting is one of the protocol's -/
  nmMeet : ∀ j n, nm j = some n → j < π.meetings
  /-- an unopened meeting of the protocol has no member with a slot that reached it -/
  unopened : ∀ j, j < π.meetings → nm j = none → ∀ t ∈ π.mem j, sl t ≠ none →
    ¬ RSlot.reached j (sl t)
  /-- a member past a meeting that lists it has seen it complete -/
  passed : ∀ t j, j < π.meetings → t ∈ π.mem j → RSlot.past j (sl t) → fin j = true
  /-- a completed meeting's members have all reached it or quit -/
  finAll : ∀ j, fin j = true → ∀ t ∈ π.mem j, RSlot.reached j (sl t)
  /-- an open meeting has a member that has neither quit nor arrived at it -/
  notAll : ∀ j n, nm j = some n → fin j = false →
    ∃ t ∈ π.mem j, sl t ≠ none ∧ ∀ v, sl t ≠ some (.wait j v)
  /-- an open meeting has a member waiting at it -/
  openWait : ∀ j n, nm j = some n → fin j = false → ∃ t v, sl t = some (.wait j v)
  /-- a member's slot never passes a meeting that lists it and that it does not attend -/
  absent : ∀ t j sg, j < π.meetings → t ∈ π.mem j → t ∉ π.live j → sl t = some sg → sg.pos ≤ j

/-- A completed meeting has a result. -/
theorem MeetOk.result_isSome {Blk Loc Cell Info : Type} {π : RdvProtocol Blk Loc Cell Info}
    {o : Rdv} {sl : Tid → Option RSlot} {nm : Nat → Option Nat} {fin : Nat → Bool}
    {gat : Nat → Option Gather} (h : MeetOk π o sl nm fin gat) {j n : Nat} (hn : nm j = some n)
    (hf : fin j = true) : (o.result n).isSome = true := by
  have := h.gatFin j
  rw [hf] at this
  cases e : gat j
  · rw [e] at this; cases this
  · rw [h.finRes j n _ hn e]; rfl

/-! ## The pool's rendezvous wait -/

variable {σ μ ε E C R M : Type}

/-- The rendezvous and pool meeting a thread waits for, with the payload it brought, if it does. -/
def Status.rdvWait : Status μ C R → Option (Tid × Nat × List Nat)
  | .blocked (.bar (.rdv (.gathered r n v _))) => some (r, n, v)
  | _ => none

/-- The rendezvous and pool meeting thread `t` waits for, with the payload it brought, if it
does. -/
def Cfg.rdvWait (k : Cfg σ μ E C R) (t : Tid) : Option (Tid × Nat × List Nat) :=
  (k.get t).bind fun th => th.status.rdvWait

/-- **The rendezvous agree with the ghost state.** Provisional: the parameter `jn` (CONTRIBUTING,
"Stability tiers"); `MeetsOk` at the default is stable. The rendezvous created are those with a
protocol, once each; each exists and agrees with its protocol (`MeetOk`); rendezvous ids are
distinct, each the id of a creation already counted; a slot's holder exists; a thread waits for a
pool meeting exactly when its slot waits at the protocol meeting of that number, with the payload
the thread brought; a thread waiting at a meeting follows the level rule; a holder of a slot with a
meeting ahead is neither finished nor waiting for a join, except one `jn` admits (a relation between
the holder and the thread it waits to join; none by default). Threads may wait for a barrier's
phase: the meeting rule's component excludes them (`Cfg.NoPhaseWait`), a component covering barriers
too does not. -/
structure MeetsOk {Blk Loc Cell Info : Type} (rg : RdvGhost Blk Loc Cell Info)
    (k : Cfg σ μ E C R) (jn : Tid → Tid → Prop := fun _ _ => False) : Prop where
  /-- the rendezvous created are those with a protocol -/
  ids : ∀ r, r ∈ rg.ids ↔ (rg.protocol r).isSome
  /-- each once -/
  ids_nodup : rg.ids.Nodup
  /-- a rendezvous with a protocol exists and agrees with it -/
  object : ∀ r π, rg.protocol r = some π →
    ∃ o, k.rdv? r = some o ∧ MeetOk π o (rg.slot r) (rg.num r) (rg.fin r) (rg.gat r)
  /-- a slot belongs to a rendezvous with a protocol -/
  slot_protocol : ∀ r t sg, rg.slot r t = some sg → (rg.protocol r).isSome
  /-- rendezvous ids are distinct -/
  nodup : (k.rdvs.map Rdv.id).Nodup
  /-- each rendezvous's id is that of a creation already counted -/
  made : ∀ o ∈ k.rdvs, ∃ t j, j < k.kidsOf t ∧ o.id = t.child j
  /-- a slot's holder exists -/
  has : ∀ r t sg, rg.slot r t = some sg → k.has (sg.who t) = true
  /-- a thread waiting for a pool meeting has its slot waiting at the protocol meeting, with the
  payload the thread brought -/
  waits : ∀ t r n v, k.rdvWait t = some (r, n, v) →
    ∃ j, rg.slot r t = some (.wait j v) ∧ rg.num r j = some n
  /-- a waiting slot's member waits for its meeting's pool number, with the slot's payload -/
  slot_waits : ∀ r t j v, rg.slot r t = some (.wait j v) →
    ∃ n, rg.num r j = some n ∧ k.rdvWait t = some (r, n, v)
  /-- the level rule of a waiting slot's member: its idle slots are above the level of the
  meeting it waits at -/
  level : ∀ r t j v π r' t' p π', rg.slot r t = some (.wait j v) → rg.protocol r = some π →
    rg.slot r' t' = some (.idle t p) → rg.protocol r' = some π' → π'.above t' p (π.level j)
  /-- a holder of a slot with a meeting ahead is neither finished nor waiting for a join, except
  one `jn` admits -/
  active : ∀ r t h p π, rg.protocol r = some π → rg.slot r t = some (.idle h p) → π.ahead t p →
    ∃ th, k.get h = some th ∧ (∀ v, th.status ≠ .done v) ∧
      ∀ u f, th.status = .blocked (.join u f) → jn h u

/-- **Admitting more joins keeps the agreement**: each holder blocked on a join `jn` admits is
blocked on one `jn'` admits too. Provisional. -/
theorem MeetsOk.mono {Blk Loc Cell Info : Type} {rg : RdvGhost Blk Loc Cell Info}
    {k : Cfg σ μ E C R} {jn jn' : Tid → Tid → Prop} (h : MeetsOk rg k jn)
    (hjn : ∀ t th u f, k.get t = some th → th.status = .blocked (.join u f) → jn t u → jn' t u) :
    MeetsOk rg k jn' where
  ids := h.ids
  ids_nodup := h.ids_nodup
  object := h.object
  slot_protocol := h.slot_protocol
  nodup := h.nodup
  made := h.made
  has := h.has
  waits := h.waits
  slot_waits := h.slot_waits
  level := h.level
  active r t u p π hp hs ha := by
    obtain ⟨th, hth, hd, hj⟩ := h.active r t u p π hp hs ha
    exact ⟨th, hth, hd, fun u' f e => hjn u th u' f hth e (hj u' f e)⟩

/-- **No thread waits for a barrier's phase**: what the meeting rule's component (`rdvGhost`) adds
to `MeetsOk`, since it covers no barrier (a barrier request has the assertion `False`). A component
covering barriers too (whose invariant admits phase waits) keeps `MeetsOk` without it. -/
def Cfg.NoPhaseWait (k : Cfg σ μ E C R) : Prop := ∀ t, k.barWait t = none

/-- A move that changes only thread `i`'s entry, to a status waiting for no phase, keeps
`Cfg.NoPhaseWait`. -/
theorem Cfg.NoPhaseWait.upd {k k' : Cfg σ μ E C R} {i : Tid} {th' : Thr σ μ E C R}
    (h : k.NoPhaseWait) (hget : ∀ t, k'.get t = if t = i then some th' else k.get t)
    (hbw : th'.status.barWait = none) : k'.NoPhaseWait := fun t => by
  unfold Cfg.barWait; rw [hget]
  by_cases ht : t = i
  · rw [ite_eq_left ht]; exact hbw
  · rw [ite_eq_right ht]; exact h t

/-! ## The assertions -/

section Assn

variable {Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {X : Type}

/-- **A thread's view at the meeting rule's component**: its join permissions, its rendezvous
slots, and the number of threads and objects it has created (`Thr.kids`), which names the next one
(`Thr.next`). -/
abbrev RdvV (X : Type) (Blk Loc Cell Info : Type) := Perms X × RdvView Blk Loc Cell Info × Nat

variable (Inv : Tid → X → RdvV X Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E)
  (Wt : Tid → X → RdvV X Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E)

/-- **Thread `i`'s assertion at a request the meeting rule answers**, at index `x`, view `v`:

* a rendezvous's creation: a protocol of the requested strictness and exit order, and the
  thread's assertion at its resumption at the id `i.child kids` the pool gives it, holding every
  slot, its count of creations moved on;
* an arrival at `r` with key `key`, list `ms`, payload `val`: the thread holds its own slot `i` of
  `r`, at position `p`; the arrival is at the first meeting `j ≥ p` that lists `i`, one that `i`
  attends, carries its key and list, and follows the level rule; the payload is whatever the
  thread brings; its resource is what it hands in with that payload (`pre j i val`, on the empty
  resource for an arrival that synchronises with nothing) next to its assertion waiting for the
  meeting with that payload, whatever its pool number, with the slot at position `j + 1`;
* a wait for a meeting: the specification's assertion `Wt`; its leave hands it the meeting's gather
  `g`, whose entry for the thread is the payload it brought, and `post j i g` (`rdvObligation`);
* a quit: the thread holds its own slot `i`, which may quit (`RdvProtocol.Quits`: every meeting
  ahead that lists `i` is one it does not attend, at a rendezvous without exit order; with no
  meeting ahead, `Quits.of_not_ahead`), and has its assertion at its resumption without it;
* a barrier request: `False`, the component covers no barrier. -/
def rdvRequestAssn (i : Tid) (x : X) (v : RdvV X Blk Loc Cell Info) :
    BarReq C → SAssn Blk Loc Cell Info σ E
  | .rdv (.new st f eo) => fun o s h a =>
    ∃ π : RdvProtocol Blk Loc Cell Info, π.strict = st ∧ π.exitOrd = eo ∧
      Inv i x (v.1, v.2.1.add (i.child v.2.2) π, v.2.2 + 1) (f (i.child v.2.2)) o s h a
  | .rdv (.meet r key ms val kd f) => fun o s h a =>
    ∃ (π : RdvProtocol Blk Loc Cell Info) (p j : Nat), v.2.1 r i = some (π, p) ∧ p ≤ j ∧
      j < π.meetings ∧ i ∈ π.live j ∧ (∀ j', p ≤ j' → j' < j → i ∉ π.mem j') ∧
      key = π.key j ∧ ms = π.mem j ∧ v.2.1.LevelOk r i (π.level j) ∧
      (π.handIn kd j i val ∗ fun a' => ∀ n,
        Wt i x (v.1, v.2.1.set r i (some (π, j + 1)), v.2.2) (.bar (.rdv (.gathered r n val f)))
          o s h a') a
  | .rdv (.gathered r n val f) => Wt i x v (.bar (.rdv (.gathered r n val f)))
  | .rdv (.quit r _ c) => fun o s h a =>
    ∃ (π : RdvProtocol Blk Loc Cell Info) (p : Nat), v.2.1 r i = some (π, p) ∧
      π.Quits i p ∧ Inv i x (v.1, v.2.1.set r i none, v.2.2) c o s h a
  | _ => fun _ _ _ _ => False

/-- **The leave** the specification owes the rendezvous's moves: a thread waiting for a meeting of
`r` whose slot `i` is at position `j + 1`, having brought payload `val`, once the meeting has
completed with gather `g` (every attending member with the payload it brought, in member order, so
that the thread's own entry is `val`: `g = π.gatherOf j vals` with `vals i = val`), takes out
`post j i g` and resumes at its control applied to `g`. -/
def rdvObligation : Prop :=
  ∀ i x (v : RdvV X Blk Loc Cell Info) r n val f (π : RdvProtocol Blk Loc Cell Info) j g o s h a,
    v.2.1 r i = some (π, j + 1) → (∃ vals, g = π.gatherOf j vals ∧ vals i = val) →
    (Wt i x v (.bar (.rdv (.gathered r n val f))) o s h ∗ π.post j i g) a →
    Inv i x v (f g) o s h a

end Assn

/-- **The part of `RdvEndOk` the meeting rule's agreement uses** (`rdvGhost_ok_step`): a thread
finishes, or blocks on a join, only with no slot's meeting ahead, and a step never waits for a
meeting directly (only an arrival leads there); any other end, a barrier request included, is
allowed. -/
def RdvEndCore {Blk Loc Cell Info : Type} (V : RdvView Blk Loc Cell Info) : Next σ μ C R → Prop
  | .done _ => V.Idle
  | .block (.join _ _) => V.Idle
  | .block (.bar (.rdv (.gathered _ _ _ _))) => False
  | _ => True

/-- **What a step's end must satisfy at the meeting rule's component**: what its core says
(`RdvEndCore`), and never a barrier request other than a rendezvous one (the component covers no
barrier). -/
def RdvEndOk {Blk Loc Cell Info : Type} (V : RdvView Blk Loc Cell Info) : Next σ μ C R → Prop
  | nx@(.block (.bar (.rdv _))) => RdvEndCore V nx
  | .block (.bar _) => False
  | nx => RdvEndCore V nx

/-- A step's end as `RdvEndOk` says ends as its core says. -/
theorem RdvEndOk.core {Blk Loc Cell Info : Type} {V : RdvView Blk Loc Cell Info}
    {nx : Next σ μ C R} (h : RdvEndOk V nx) : RdvEndCore V nx := by
  cases nx with
  | block w =>
    cases w with
    | bar q =>
      cases q with
      | rdv => exact h
      | _ => exact h.elim
    | _ => exact h
  | _ => exact h

end FVM.Concurrency
