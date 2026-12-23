import FVM.Libraries.OS.Model
import FVM.Libraries.Memory.Product
import FVM.Tests.Core.Memory.Toy

/-!
# Tests of `FVM.Libraries.OS.Model`

The OS state over the extension `Unit` as a memory: instance search finds the model and its three
laws; the state before the start has the cells the model always has and no description, and a
fresh id taken closes the descriptions and pipes of that id. The rely on the global part lets the
parent's id change and keeps the process id. A request written outside the library
records a clock's reading (`recordClock`), with its proof of confinement, and creates the clock's
cell. Joined with the core's toy memory (`MemModel.prod`, under `open scoped
FVM.Memory.Product`), the pair has the three laws, and a request of the OS state leaves the toy
memory as it was.
-/

namespace FVM.Tests.OS.Model

open FVM.Memory FVM.OS FVM.Tests.Core.Memory.Toy
open scoped FVM.Memory.Product

example : LawfulMemModel (State Unit) := inferInstance
example : ReadDetMemModel (State Unit) := inferInstance
example : CoherentMemModel (State Unit) := inferInstance

/-- The state before the start, the model's initial state. -/
def start : State Unit := MemModel.init

/-! ## Records and lives -/

/-- What the start has a cell of: the table, the file-system context and every futex queue; no
description, clock or inode. -/
example : ((start.contents? .table).map (·.object)) = some (.table []) := rfl
example : ((start.contents? (.futex 8)).map (·.object)) = some (.futex []) := rfl
example : start.contents? (.description 0) = none := rfl
example : start.contents? (.clock 1) = none := rfl
example : start.contents? (.inode 0) = none := rfl

/-- A description with no cell has no life before its id is given out. -/
example : start.lifeAt (.description 0) = none := rfl
example : start.lifeAt .table = some .open := rfl

/-- **A fresh id closes the description and the pipe of that id**: the request answers `0`, writes
no cell, and the next fresh id grows. -/
example : MemModel.run (Request.fresh (X := Unit)) start = .ok (0, { start with next := 1 }) := rfl
example : State.lifeAt ({ start with next := 1 } : State Unit) (.description 0) = some .closed :=
  rfl
example : State.lifeAt ({ start with next := 1 } : State Unit) (.pipe 0) = some .closed := rfl
example : State.lifeAt ({ start with next := 1 } : State Unit) (.description 1) = none := rfl

/-- **The rely lets the parent's id change**, once started, and keeps the process id. -/
example : Global.Rely ⟨0, 42, 1, true, [], []⟩ ⟨0, 42, 7, true, [], []⟩ := Global.Rely.set_ppid _ 7
example : ¬ Global.Rely ⟨0, 42, 1, true, [], []⟩ ⟨0, 43, 1, true, [], []⟩ := fun h =>
  absurd (h.2 rfl).2 (by decide)

/-- Reading a cell answers it and changes nothing. -/
example :
    MemModel.run (Request.read (X := Unit) .table) start = .ok (start.contents? .table, start) :=
  rfl

/-! ## A request written outside the library -/

/-- The state with clock `c`'s reading set to `t`. -/
def setClock (s : State Unit) (c t : Nat) : State Unit := { s with clocks := setEntry s.clocks c t }

theorem contents_setClock_of_ne (s : State Unit) (c t : Nat) {k : Key} (hk : k ≠ .clock c) :
    (setClock s c t).contents? k = s.contents? k := by
  cases k with
  | clock c' =>
    have hc : c' ≠ c := fun h => hk (h ▸ rfl)
    simp [setClock, State.contents?, State.objectAt, lookup_setEntry, hc, Word.key_ne_clock]
  | _ => rfl

theorem contents_setClock_self (s : State Unit) (c t : Nat) :
    (setClock s c t).contents? (.clock c) =
      some { object := .clock t, versions := fun _ => 0, counters := fun _ => 0 } := by
  simp [setClock, State.contents?, State.objectAt, lookup_setEntry, Word.key_ne_clock]

/-- **Record clock `c`'s reading `t`**: it writes clock `c`'s cell and reads nothing else. -/
def recordClock (c t : Nat) : Request Unit Unit where
  reads := []
  writes := [.clock c]
  change s := ((), setClock s c t)
  confined :=
    { keeps := fun s k _ hk => contents_setClock_of_ne s c t (by simpa using hk)
      det := fun s₁ s₂ _ _ hg _ => ⟨rfl, hg, fun k hk => by
        simp only [List.mem_singleton] at hk
        subst hk
        rw [contents_setClock_self, contents_setClock_self]⟩
      rely := fun s _ => Global.Rely.refl s.global
      wf := fun s h k i hk hr => by
        have hne : k ≠ .clock c := fun he => by subst he; simp [Key.id?] at hk
        rw [contents_setClock_of_ne s c t hne] at hr
        exact h k i hk hr }

/-- **The request creates the clock's cell**, inside its write footprint, and gives it a life. -/
example : (setClock start 1 5).contents? (.clock 1) =
    some { object := .clock 5, versions := fun _ => 0, counters := fun _ => 0 } :=
  contents_setClock_self start 1 5
example : (setClock start 1 5).lifeAt (.clock 1) = some .open := rfl
example : MemModel.run (recordClock 1 5) start = .ok ((), setClock start 1 5) := rfl

/-! ## With a second memory -/

example : LawfulMemModel (TM × State Unit) := inferInstance
example : ReadDetMemModel (TM × State Unit) := inferInstance
example : CoherentMemModel (TM × State Unit) := inferInstance

/-- The toy's empty memory beside the state before the start. -/
def pair : TM × State Unit := MemModel.init

/-- **A request of the OS state runs on its component**: a fresh id taken in the pair answers `0`
and grows only the OS state's next fresh id. -/
example : (MemModel.run (Product.Op.inr (Request.fresh (X := Unit))) pair).toOption.map
    (fun r => (r.1, r.2.1.next, r.2.2.next)) = some (0, pair.1.next, 1) := rfl

/-- The pair's cells are the sums: the OS state's table is a right cell. -/
example : (MemModel.cell? pair (Sum.inr Key.table)).isSome := rfl

end FVM.Tests.OS.Model
