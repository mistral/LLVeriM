import FVM.Core.Memory.InPlace

/-!
# Tests for `FVM.Core.Memory.InPlace`

An array memory, whose cells are one array, so that an update of a memory held twice copies the
whole array (the toy memories of the other tests keep their cells in functions, whose updates copy
nothing). Its requests read a cell, store into a cell (and trap past the end), allocate a cell at
the end, and store into a cell for a thread, answering the thread's next count. Its instance of
`MemModel` is data only: the kit asks for no law. A language state holds the memory beside a
counter, through the lens `L`. On it:

* the requests that update the memory split into a check and a write (`store_splits`, and
  `Splits.of_ok` for the allocation, which never fails); the language's access function `access`
  is `memOp`, and its form in place `accessFast` is installed in compiled code by
  `access_eq_fast` (`@[csimp]`), proved from the splits by `memOp_eq_inPlace`; proofs keep
  `memOp` (an `example` by `rfl`);
* compiled `access` answers each request as the handler run directly, on success and on failure,
  where the state is the one before the request, memory and counter included (`#guard`s);
* **in place**: a run of `n` allocations, then `n` stores, by compiled `access`, leaves the array
  where it was at every request, and the same run through `memOp` moves it at every request
  (`#guard_msgs` on an `#eval`). The run reads the array's address before and after each request.
  An address is not a value of the logic, so that read is `unsafe` code, which only `#eval` runs
  and no definition of the toy or theorem uses. The run creates its state itself: a state that
  came from outside the run was found held a second time at the first request, which then copied
  the array. The allocations go into an array with room for them, so
  that an array updated in place never moves;
* **threaded accesses in place**: with the counter as the running thread's state (the lens `LT`),
  the threaded store splits at every count (`storeT_splits`); the language's threaded store
  `writeT` is `memOpT`, and its form in place `writeTFast` (`memOpTInPlace`) is installed by
  `writeT_eq_fast` (`@[csimp]`), proved by `memOpT_eq_inPlace`; compiled, it stores and counts, and
  fails past the end with the state as it was; and 1000 threaded stores leave the array where it
  was through `writeT`, and move it at every store through `memOpT`, whose compiled code is FVM's.
-/

namespace FVM.Tests.Core.Memory.InPlace

open FVM FVM.Memory

/-! ## The array memory -/

/-- The array memory: the cells `0, 1, …` in one array. -/
structure AM where
  cells : Array Nat
  deriving DecidableEq

/-- Its one error: a cell past the end. -/
inductive AErr where
  | past
  deriving DecidableEq

/-- Its requests. -/
inductive AOp : Type → Type where
  /-- read cell `i` -/
  | load (i : Nat) : AOp Nat
  /-- write `v` into cell `i` -/
  | store (i v : Nat) : AOp Unit
  /-- a new cell holding `v`, at the end; its index -/
  | alloc (v : Nat) : AOp Nat
  /-- write `v` into cell `i` for a thread that has made `t` such writes; the thread's next count -/
  | storeT (i v t : Nat) : AOp (Unit × Nat)

/-- The handler. -/
def AOp.run : {β : Type} → AOp β → AM → Except AErr (β × AM)
  | _, .load i, m => match m.cells[i]? with
    | some v => .ok (v, m)
    | none => .error .past
  | _, .store i v, m => if i < m.cells.size then .ok ((), ⟨m.cells.set! i v⟩) else .error .past
  | _, .alloc v, m => .ok (m.cells.size, ⟨m.cells.push v⟩)
  | _, .storeT i v t, m =>
    if i < m.cells.size then .ok (((), t + 1), ⟨m.cells.set! i v⟩) else .error .past

/-- The array memory as a memory model: one block, the cells, its size as the global part. -/
instance : MemModel AM Unit Nat Nat Unit Nat AOp AErr where
  blkOf _ := ()
  run := AOp.run
  init := ⟨#[]⟩
  cell? m i := m.cells[i]?
  info? _ _ := some ()
  glob m := m.cells.size
  fp _ _ := Footprint.empty
  Wf _ := True
  GRel g g' := g ≤ g'
  kind _ := .trap

/-- The language state: the memory, and a counter beside it. -/
structure St where
  mem : AM
  count : Nat
  deriving DecidableEq

/-- The lens onto the memory; the laws hold by `rfl`. -/
def L : Lens St AM where
  get := St.mem
  set m s := { s with mem := m }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-! ## The requests in place -/

/-- The check of `store i`: cell `i` exists. -/
def storeCheck (i : Nat) (m : AM) : Except AErr Unit :=
  if i < m.cells.size then .ok () else .error .past

/-- The write of `store i v`. -/
def storeWrite (i v : Nat) (m : AM) (_ : Unit) : Unit × AM := ((), ⟨m.cells.set! i v⟩)

/-- The write of `alloc v`: it reads the size before it extends the array. -/
def allocWrite (v : Nat) (m : AM) : Nat × AM := (m.cells.size, ⟨m.cells.push v⟩)

theorem store_splits (i v : Nat) : Splits (AOp.store i v) (storeCheck i) (storeWrite i v) := by
  intro m
  show (if i < m.cells.size then _ else _) = _
  unfold storeCheck
  split <;> rfl

theorem alloc_splits (v : Nat) :
    Splits (AOp.alloc v) (fun _ => (.ok () : Except AErr Unit)) (fun m _ => allocWrite v m) :=
  Splits.of_ok fun _ => rfl

/-- The language's access function: every request through `memOp`. -/
def access {β : Type} (o : AOp β) : SemM AErr St Unit β := memOp L id o

/-- Its form in place: the store and the allocation as their checks, then their writes. -/
def accessFast : {β : Type} → AOp β → SemM AErr St Unit β
  | _, .store i v => memOpInPlace L id (storeCheck i) (storeWrite i v)
  | _, .alloc v => memOpInPlace L id (fun _ => .ok ()) (fun m _ => allocWrite v m)
  | _, o => memOp L id o

/-- Compiled code runs `accessFast` wherever it runs `access`. -/
@[csimp] theorem access_eq_fast : @access = @accessFast := by
  funext β o
  cases o with
  | load i => rfl
  | store i v => exact memOp_eq_inPlace L id (store_splits i v)
  | alloc v => exact memOp_eq_inPlace L id (alloc_splits v)
  | storeT i v t => rfl

/-- Proofs see `access` as `memOp`. -/
example (i v : Nat) : (access (.store i v) : SemM AErr St Unit Unit) = memOp L id (.store i v) :=
  rfl

/-! ## Compiled `access` answers as the handler -/

/-- Request `o` through compiled `access`, from the memory `m` beside the counter `7`. -/
def viaAccess {β : Type} (o : AOp β) (m : AM) : Option (Except AErr β × St) :=
  match (access o).run Orc.zero ⟨m, 7⟩ with
  | .ret _ p => some p
  | .div _ => none

/-- The handler run directly from `m`: its answer and the state after it, or its error and the
state before it. -/
def viaRun {β : Type} (o : AOp β) (m : AM) : Option (Except AErr β × St) :=
  match AOp.run o m with
  | .ok (v, m') => some (.ok v, ⟨m', 7⟩)
  | .error e => some (.error e, ⟨m, 7⟩)

/-- The same answer, or the same error, and the same state after. -/
def agree {β : Type} [DecidableEq β] : Option (Except AErr β × St) → Option (Except AErr β × St) →
    Bool
  | some (.ok a, s), some (.ok b, s') => decide (a = b) && decide (s = s')
  | some (.error e, s), some (.error e', s') => decide (e = e') && decide (s = s')
  | _, _ => false

/-- A memory of three cells. -/
def m3 : AM := ⟨#[5, 6, 7]⟩

#guard agree (viaAccess (.store 1 9) m3) (viaRun (.store 1 9) m3)
#guard agree (viaAccess (.store 1 9) m3) (some (.ok (), ⟨⟨#[5, 9, 7]⟩, 7⟩))
-- a store past the end fails, and leaves the state as it was
#guard agree (viaAccess (.store 3 9) m3) (viaRun (.store 3 9) m3)
#guard agree (viaAccess (.store 3 9) m3) (some (.error .past, ⟨m3, 7⟩))
#guard agree (viaAccess (.alloc 4) m3) (viaRun (.alloc 4) m3)
#guard agree (viaAccess (.alloc 4) m3) (some (.ok 3, ⟨⟨#[5, 6, 7, 4]⟩, 7⟩))
#guard agree (viaAccess (.load 2) m3) (viaRun (.load 2) m3)
#guard agree (viaAccess (.load 5) m3) (viaRun (.load 5) m3)
-- from the empty memory
#guard agree (viaAccess (.store 0 1) ⟨#[]⟩) (viaRun (.store 0 1) ⟨#[]⟩)
#guard agree (viaAccess (.alloc 1) ⟨#[]⟩) (viaRun (.alloc 1) ⟨#[]⟩)

/-! ## In place

A run of `n` allocations, then `n` stores, with the address of the cells read before and after
each request. -/

/-- A request whose answer is dropped. -/
inductive Req where
  | store (i v : Nat)
  | alloc (v : Nat)

/-- A request through the access function `acc`. -/
def Req.run (acc : {β : Type} → AOp β → SemM AErr St Unit β) : Req → SemM AErr St Unit Unit
  | .store i v => acc (.store i v)
  | .alloc v => do let _ ← acc (.alloc v)

/-- `n` allocations, then a store into each new cell. -/
def reqs (n : Nat) : List Req :=
  (List.range n).map Req.alloc ++ (List.range n).map fun i => .store i (i + 1)

/-- The address of the cells (not a value of the logic). -/
@[noinline] unsafe def cellsAt (s : @& St) : USize := ptrAddrUnsafe s.mem.cells

/-- The address of the cells, as a step that leaves the state alone. -/
unsafe def cellsAddr : SemM AErr St Unit USize :=
  fun _ => ExceptT.mk fun s => T.ret [] (.ok (cellsAt s), s)

/-- The requests `rs` through `acc`, each with whether it left the cells where they were. -/
unsafe def stays (acc : {β : Type} → AOp β → SemM AErr St Unit β) :
    List Req → SemM AErr St Unit (List Bool)
  | [] => pure []
  | r :: rs => do
    let a ← cellsAddr
    r.run acc
    let b ← cellsAddr
    let bs ← stays acc rs
    pure ((a == b) :: bs)

/-- How many requests of the run of `reqs n` through `acc` left the cells where they were, of how
many, from an empty memory with room for `n` cells that the run creates itself. -/
unsafe def inPlace (acc : {β : Type} → AOp β → SemM AErr St Unit β) (n : Nat) : String :=
  let run : SemM AErr St Unit (List Bool) := do
    set (St.mk ⟨Array.emptyWithCapacity n⟩ 0)
    stays acc (reqs n)
  match run.run Orc.zero ⟨⟨#[]⟩, 0⟩ with
  | .ret _ (.ok bs, _) => s!"{bs.count true} of {bs.length}"
  | _ => "no run"

/-- info: "in place: 2000 of 2000 through access, 0 of 2000 through memOp" -/
#guard_msgs in
#eval s!"in place: {inPlace access 1000} through access, \
  {inPlace (fun o => memOp L id o) 1000} through memOp"

/-! ## Threaded accesses in place

The counter beside the memory is the running thread's state, through the lens `LT`. A threaded
store, `storeT i v`, reads the count, writes `v` into cell `i` and counts the write. Through
`memOpT` it runs the handler on the memory that the state still holds, inside FVM's compiled code;
the language's own function for it, `writeT`, runs as its form in place, `writeTFast`, installed by
the `@[csimp]` lemma `writeT_eq_fast`, proved from the splits at every count by
`memOpT_eq_inPlace`. -/

/-- The lens onto the counter, the running thread's state; the laws hold by `rfl`. -/
def LT : Lens St Nat where
  get := St.count
  set c s := { s with count := c }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- The write of `storeT i v t`: it answers the next count. -/
def storeTWrite (i v t : Nat) (m : AM) (_ : Unit) : (Unit × Nat) × AM :=
  (((), t + 1), ⟨m.cells.set! i v⟩)

theorem storeT_splits (i v t : Nat) :
    Splits (AOp.storeT i v t) (storeCheck i) (storeTWrite i v t) := by
  intro m
  show (if i < m.cells.size then _ else _) = _
  unfold storeCheck
  split <;> rfl

/-- The language's threaded store: through `memOpT`. -/
def writeT (i v : Nat) : SemM AErr St Unit Unit := memOpT L LT id fun t => .storeT i v t

/-- Its form in place. -/
def writeTFast (i v : Nat) : SemM AErr St Unit Unit :=
  memOpTInPlace L LT id (fun _ => storeCheck i) (storeTWrite i v)

/-- Compiled code runs `writeTFast` wherever it runs `writeT`. -/
@[csimp] theorem writeT_eq_fast : @writeT = @writeTFast := by
  funext i v
  exact memOpT_eq_inPlace L LT id fun t => storeT_splits i v t

-- compiled `writeT` stores and counts, and fails past the end, the state as it was
#guard match (writeT 1 9).run Orc.zero ⟨m3, 7⟩ with
  | .ret _ (.ok (), s) => decide (s = ⟨⟨#[5, 9, 7]⟩, 8⟩)
  | _ => false
#guard match (writeT 3 9).run Orc.zero ⟨m3, 7⟩ with
  | .ret _ (.error .past, s) => decide (s = ⟨m3, 7⟩)
  | _ => false

/-- Threaded stores through `wr` into the cells `is`, each with whether it left the cells where
they were. -/
unsafe def staysT (wr : Nat → Nat → SemM AErr St Unit Unit) :
    List Nat → SemM AErr St Unit (List Bool)
  | [] => pure []
  | i :: is => do
    let a ← cellsAddr
    wr i (i + 1)
    let b ← cellsAddr
    let bs ← staysT wr is
    pure ((a == b) :: bs)

/-- How many threaded stores through `wr`, one into each cell of an `n`-cell memory that the run
creates itself, left the cells where they were, of how many, and whether the count reached `n`. -/
unsafe def inPlaceT (wr : Nat → Nat → SemM AErr St Unit Unit) (n : Nat) : String :=
  let run : SemM AErr St Unit (List Bool) := do
    set (St.mk ⟨Array.replicate n 0⟩ 0)
    staysT wr (List.range n)
  match run.run Orc.zero ⟨⟨#[]⟩, 0⟩ with
  | .ret _ (.ok bs, s) => s!"{bs.count true} of {bs.length}{if s.count = n then "" else " (?)"}"
  | _ => "no run"

/-- info: "threaded, in place: 1000 of 1000 through writeT, 0 of 1000 through memOpT" -/
#guard_msgs in
#eval s!"threaded, in place: {inPlaceT writeT 1000} through writeT, \
  {inPlaceT (fun i v => memOpT L LT id fun t => .storeT i v t) 1000} through memOpT"

end FVM.Tests.Core.Memory.InPlace
