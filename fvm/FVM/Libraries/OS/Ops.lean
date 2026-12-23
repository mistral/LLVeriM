import FVM.Libraries.OS.Spec
import FVM.Core.Memory.ProgUnknown

/-!
# What an instance supplies, and the runner

An instance runs the kernel's table through what it supplies (`OSOps`), in FVM's semantic monad
over errors `ε`, state `σ` and events `E`, with shared memory `μ` (where the OS state lives from
the time threads share it), pointers `P` and the OS state's extension `X`: the OS state, read and
replaced without an access; the touches of kernel locations, which an instance that logs accesses
turns into its labels; the caller's memory; the environment's answers; and the events for the
outside world. The runner (`OSOps.run`) runs one kernel critical section through them, in the
section's order (docs: operating system, "Running a section"). Provisional: a release may change it
without an alias (CONTRIBUTING, "Stability tiers").

* **The defaults are the exact, unlogged instance.** A lock, an unlock and a store log nothing; a
  lock-free read reads the state's value (`State.wordValue`); a read-modify-write updates the drawn
  word's counter (`State.counterAt`). An instance whose OS calls run on one thread only keeps them;
  one whose threads share the OS state logs each touch at the word's location (`Word.index`), with
  the stores and the lock releases at the word's next version.
* **An instance over a lens** (`OSOps.ofLens`) reads and replaces the OS state through a lens onto
  its language state.
* **The runner** checks that the section can run (`Spec.ready`), then takes its locks, reads,
  copies in, updates, asks the environment, takes the transition, replaces the state with every
  written keyed word's version grown by one (`State.bumpAll`), copies out, stores, and releases the
  locks in reverse order: the touches of `Spec.trace`, in that order.

**Why the shape of the wait queue's.** The instance interface follows the wait queue's
(`FVM.SyncObjects.QueueOps`): a state read and replaced without an access, the state in a shared
memory for the conditions of blocked calls, and the accesses that order calls (docs: operating
system, "Running a section").
-/

namespace FVM.OS

open FVM FVM.Memory FVM.Memory.WeakModels

/-- **What an instance supplies to run the OS library**, in FVM's semantic monad over errors `ε`,
state `σ` and events `E`, with shared memory `μ`, pointers `P` and the OS state's extension `X`.
Every touch has a default, that of an instance whose calls run on one thread and log nothing. -/
structure OSOps (ε σ E μ P X : Type) where
  /-- the OS state, read without an access -/
  get : SemM ε σ E (State X)
  /-- replace the OS state, without an access -/
  set : State X → SemM ε σ E Unit
  /-- the OS state in a shared memory, for the conditions blocked calls wait on -/
  stateAt : μ → State X
  /-- **take a lock**: an acquire read of the lock word, which reads the write of the word's
  version in the state as the section starts -/
  lock : Word → SemM ε σ E Unit := fun _ => pure ()
  /-- **release a lock**: a release write of the lock word; the runner has counted it in the
  word's version (`State.bumpAll`) before it releases -/
  unlock : Word → SemM ε σ E Unit := fun _ => pure ()
  /-- **a lock-free read** of a word at an ordering: the value read, drawn -/
  peek : Word → C11Ord → SemM ε σ E Int := fun w _ => do return (← get).wordValue w
  /-- **a lock-free store** of a value to a keyed word at an ordering; the runner has counted it
  in the word's version (`State.bumpAll`) before it stores -/
  put : Word → C11Ord → Int → SemM ε σ E Unit := fun _ _ _ => pure ()
  /-- **a read-modify-write** of a drawn word at an ordering, fully ordered when the flag is set,
  by a function of the value read (`none`: no write); the value read, drawn -/
  update : Word → C11Ord → Bool → (Int → Option Int) → SemM ε σ E Int :=
    fun w _ _ f => do
    let s ← get
    let v := s.counterAt w
    match f v with
    | some v' => set (s.setCounter w v')
    | none => pure ()
    return v
  /-- the caller's bytes at a pointer, of a length, read plainly (`copy_from_user`) -/
  copyIn : P → Nat → SemM ε σ E (List UInt8)
  /-- bytes written plainly to the caller's memory at a pointer (`copy_to_user`) -/
  copyOut : P → List UInt8 → SemM ε σ E Unit
  /-- the environment's answer to a question, drawn from the oracle; an instance draws only
  answers that fit the question (`Answer.fits`) -/
  ask : Ask → SemM ε σ E Answer
  /-- an event for the outside world -/
  emit : StreamEvent → SemM ε σ E Unit

namespace OSOps

variable {ε σ E μ P X : Type}

/-- **An instance over a lens** onto the OS state in the language state, with the default
touches; the rest is the instance's. -/
def ofLens (L : Lens σ (State X)) (stateAt : μ → State X)
    (copyIn : P → Nat → SemM ε σ E (List UInt8))
    (copyOut : P → List UInt8 → SemM ε σ E Unit) (ask : Ask → SemM ε σ E Answer)
    (emit : StreamEvent → SemM ε σ E Unit) : OSOps ε σ E μ P X where
  get := do return L.get (← getThe σ)
  set s := modifyThe σ (L.set s)
  stateAt := stateAt
  copyIn := copyIn
  copyOut := copyOut
  ask := ask
  emit := emit

variable (O : OSOps ε σ E μ P X)

/-- Take the locks, in order. -/
def lockAll (ws : List Word) : SemM ε σ E Unit := ws.forM O.lock

/-- Release the locks, in order. -/
def unlockAll (ws : List Word) : SemM ε σ E Unit := ws.forM O.unlock

/-- The lock-free reads, in order: their values. -/
def peekAll (ps : List (Word × C11Ord)) : SemM ε σ E (List Int) :=
  ps.mapM fun p => O.peek p.1 p.2

/-- The lock-free stores, in order. -/
def putAll (ps : List Put) : SemM ε σ E Unit := ps.forM fun p => O.put p.word p.ordering p.value

/-- The events, in order. -/
def emitAll (es : List StreamEvent) : SemM ε σ E Unit := es.forM O.emit

/-- **One kernel critical section run** with argument `a` (docs: operating system, "Running a
section"): `none` when it cannot run yet (`Spec.ready`), for the instance to wait until it can;
otherwise the section's result, after its touches in the order of `Spec.trace` and the state
replaced by the transition's, every written keyed word's version grown by one. -/
def run {A R : Type} (sp : Spec X A P R) (a : A) : SemM ε σ E (Option R) := do
  let s ← O.get
  if sp.ready a s then
    O.lockAll (sp.locks a s)
    let vs ← O.peekAll (sp.peeks a s)
    let bytes ← match sp.copyIn a s vs with
      | some (p, n) => O.copyIn p n
      | none => pure []
    let u ← match sp.update a s vs with
      | some u => some <$> O.update u.word u.ordering u.fenced u.function.apply
      | none => pure none
    let ans ← O.ask (sp.ask a s vs)
    let s₁ ← O.get
    let (s₂, o) := sp.step a ans { peeks := vs, update := u, bytes } s₁
    O.set (s₂.bumpAll (sp.writes a s o))
    match o.copyOut with
    | some (p, b) => O.copyOut p b
    | none => pure ()
    O.putAll o.puts
    O.unlockAll (sp.locks a s).reverse
    O.emitAll o.events
    return some o.result
  else
    return none

end OSOps

end FVM.OS
