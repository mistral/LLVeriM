import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.Bridge

/-!
# The automata of `NoLocUnsup` and `NoXViol`

Each automaton reads one thread's labels, with its starts (`init`): `markAuto` (`NoXViol`: no
mark), `winAuto` (which function the thread is inside), `armAuto` (armed reads; `mixAuto` is
`ThreadWalk/Mix.lean`'s). The invariants each moves with and their `_init` theorems sit beside their
`Follows` (`ThreadWalk/Win.lean`, `ThreadWalk/Mix.lean`, `ThreadWalk/Mark.lean`). The call closures and
start routines `winAuto` reads are decided on the IR.
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

namespace LLVM2Lean.IR

/-- **The calls of a block**: its instructions' `call`s and its `invoke`'s, as `Module.calls`
gathers them. -/
def Block.calls (b : Block) : List Call :=
  (b.insts.filterMap fun | .call c => some c | _ => none) ++
    match b.term with
    | .invoke c .. => [c]
    | _ => []

/-- **The calls in the body of defined function `f`**; none for an id that names no definition. -/
def Module.fnCalls (m : Module) (f : FnId) : List Call :=
  match m.funcs[f]? with
  | some fn => fn.blocks.toList.flatMap Block.calls
  | none => []

/-- The defined function a call names directly (a constant callee). -/
def Call.defined? (c : Call) : Option FnId :=
  match c.callee with
  | .defined g => some g
  | _ => none

/-- **The defined functions `f` calls directly.** -/
def Module.directCallees (m : Module) (f : FnId) : List FnId :=
  (m.fnCalls f).filterMap Call.defined?

/-- One round of the closure: the functions so far, then their direct callees not yet among them. -/
def Module.closeStep (m : Module) (s : List FnId) : List FnId :=
  s ++ (s.flatMap m.directCallees).filter fun g => !s.contains g

/-- `n` rounds of the closure, by structural recursion on `n`, so that `decide` evaluates it. -/
def Module.closeN (m : Module) : Nat → List FnId → List FnId
  | 0, s => s
  | n + 1, s => m.closeN n (m.closeStep s)

/-- **The module's call closures** (`winAuto`'s static data, decided on the IR): the defined
functions a chain of direct calls from `f` reaches, `f` included. Each round adds a definition not
yet in the list, or none, so `m.funcs.size` rounds reach every one when the callees are
definitions; the conditions that read
it check that it is closed under direct calls (`Module.closureClosed`) rather than assume it. -/
def Module.fnClosure (m : Module) (f : FnId) : List FnId := m.closeN m.funcs.size [f]

/-- **A call of `pthread_create`**: of the declaration of its name and prototype
(`Decl.threadFn?`), which the semantics runs as the thread library's. -/
def Module.isCreate (m : Module) (c : Call) : Bool :=
  match c.callee with
  | .external d => (m.decls[d]?.bind Decl.threadFn?) == some .create
  | _ => false

/-- **The start routine a call gives the thread it creates**: the constant `@h` that a
`pthread_create` passes as its third argument; `none` for another call or a computed routine. -/
def Module.createdFn? (m : Module) (c : Call) : Option FnId :=
  if m.isCreate c then
    match c.args[2]?.map Arg.val with
    | some (.const (.func h)) => some h
    | _ => none
  else none

/-- **The start routines**: the constant `@h` of each `pthread_create`, one entry per create
site, in the order of the definitions and their blocks. -/
def Module.startRoutines (m : Module) : List FnId :=
  (List.range m.funcs.size).flatMap fun g => (m.fnCalls g).filterMap m.createdFn?

/-- **A call the conditions admit**: of a defined function or an intrinsic, or of a declaration of
the thread library (`Decl.threadFn?`) or a built-in (`Decl.builtin?`), none of which calls a module
function back, and a `pthread_create` with a constant start routine (`Module.createdFn?`). An
indirect call, or a call of another declaration (an environment step, which may call back any
function whose address escaped), is not admitted. -/
def Module.callOk (m : Module) (c : Call) : Bool :=
  match c.callee with
  | .defined _ | .intrinsic _ => true
  | .indirect _ => false
  | .external d => match m.decls[d]? with
    | some dc => (dc.builtin?.isSome || dc.threadFn?.isSome) && (!m.isCreate c || (m.createdFn? c).isSome)
    | none => false

/-- Every call of every definition is admitted (`Module.callOk`). -/
def Module.callsOk (m : Module) : Bool :=
  (List.range m.funcs.size).all fun g => (m.fnCalls g).all m.callOk

theorem Module.mem_closeStep_of_mem {m : Module} {s : List FnId} {g : FnId} (h : g ∈ s) :
    g ∈ m.closeStep s := List.mem_append_left _ h

theorem Module.mem_closeN_of_mem {m : Module} {s : List FnId} {g : FnId} (h : g ∈ s) :
    ∀ n, g ∈ m.closeN n s
  | 0 => h
  | n + 1 => Module.mem_closeN_of_mem (s := m.closeStep s) (Module.mem_closeStep_of_mem h) n

/-- **A function is in its own closure.** -/
theorem Module.mem_fnClosure_self (m : Module) (f : FnId) : f ∈ m.fnClosure f :=
  Module.mem_closeN_of_mem (List.mem_singleton_self f) _

end LLVM2Lean.IR

namespace LLVM2Lean.IR.ThreadWalk

variable {O : Type}

/-- **A content byte's access** in a label: the byte, whether it writes (`.wr`, `.upd`), whether
it is an update; `none` for a liveness or record byte (`recBase`). -/
def contentOf : BLab O → Option (ByteLoc × Bool × Bool)
  | .rd _ c _ => if c.2 < recBase then some (c, false, false) else none
  | .wr _ c _ => if c.2 < recBase then some (c, true, false) else none
  | .upd _ c _ _ => if c.2 < recBase then some (c, true, true) else none
  | _ => none

/-! ## The marks automaton -/

/-- **The marks automaton** (stateless): no fence marks a parameter or a rooted window's exit, the
two marks `not_xviol_of_noMarks` asks to be absent. -/
def markOk : BLab O → Prop
  | .fence md => parOfLoc md.md md.acc = none ∧ winExitOfLoc md.md md.acc = none
  | _ => True

def markAuto : ThreadAuto (BLab O) Unit where
  init _ _ := True
  step _ l _ := markOk l

/-! ## The window automaton -/

/-- **The window automaton's state**: the function the thread's first window enters (its start),
once entered (`root`); the start the thread was created at (`start`, its birth tag); the children
it created, each with the start routine it gave it (`given`, by graph thread). -/
structure WinQ where
  start : Option FnId := none
  root : Option FnId := none
  given : List (Nat × FnId) := []

instance : Nonempty WinQ := ⟨{}⟩

/-- **The window automaton**: the first window entry is of the thread's start; every later one is
in the start's closure; a spawn is the entry function's only and gives the child a start routine,
one not given before when `once` (the one-thread-per-function route, `noLocLink_of_oneThreadFns`;
Spinlock, which spawns `@worker` twice, is of the armed-children route,
`noLocLink_of_armedChildren`).
Nondeterministic at a spawn (the start routine is guessed): the step clause of `Follows` chooses
the one the move spawns. -/
def winAuto (m : Module) (f₀ : FnId) (once : Bool) : ThreadAuto (BLab O) WinQ where
  init t q := q.root = none ∧ q.given = [] ∧
    (t = Tid.root → q.start = some f₀) ∧ (t ≠ Tid.root → ∃ s ∈ m.startRoutines, q.start = some s)
  step q l q' := match l with
    | .fence md => match fnWinEntryOfLoc md.md md.acc with
      | some (_, f) => match q.root with
        | none => q.start = some f ∧ q' = { q with root := some f }
        | some r => f ∈ m.fnClosure r ∧ q' = q
      | none => q' = q
    | .spawn u _ => q.root = some f₀ ∧
        ∃ s ∈ m.startRoutines, (once = true → s ∉ q.given.map Prod.snd) ∧
          q' = { q with given := (u, s) :: q.given }
    | _ => q' = q

/-! ## The armed-reads automaton -/

/-- **The armed-reads automaton's state**: whether the thread is a child (an armed read is
refused there), and the stack of open windows, each with the first access to each content byte it
saw (`true`: a store, `.wr`). -/
structure ArmQ where
  child : Bool := false
  wins : List (Nat × List (ByteLoc × Bool)) := []

/-- Record an access to byte `c` (`wr`: a store) in every open window that has not seen `c`. -/
def ArmQ.touch (q : ArmQ) (c : ByteLoc) (wr : Bool) : ArmQ :=
  { q with wins := q.wins.map fun x =>
      if x.2.any (·.1 == c) then x else (x.1, (c, wr) :: x.2) }

/-- **The armed-reads automaton** (`ArmedFor`, `Armed`): window entries push, exits pop, a
content access is recorded in each open window that has not seen its byte (an update as a non-store,
which disarms); a plain read of a byte some open window saw stored first is refused on a child. -/
def armAuto : ThreadAuto (BLab O) ArmQ where
  init t q := q.wins = [] ∧ (q.child = true ↔ t ≠ Tid.root)
  step q l q' := match l with
    | .fence md => match fnWinEntryOfLoc md.md md.acc, fnWinExitOfLoc md.md md.acc with
      | some (w, _), _ => q' = { q with wins := (w, []) :: q.wins }
      | none, some w => q' = { q with wins := q.wins.filter (·.1 ≠ w) }
      | none, none => q' = q
    | .rd _ c _ => (c.2 < recBase → q.child = true → ∀ x ∈ q.wins, (c, true) ∉ x.2) ∧
        q' = if c.2 < recBase then q.touch c false else q
    | .wr _ c _ => q' = if c.2 < recBase then q.touch c true else q
    | .upd _ c _ _ => q' = if c.2 < recBase then q.touch c false else q
    | _ => q' = q

end LLVM2Lean.IR.ThreadWalk
