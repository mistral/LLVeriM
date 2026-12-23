import FVM.Core.Effects.Rets
import FVM.Core.Effects.TickRead
import FVM.Libraries.SyncObjects.Ops

/-!
# A registry of initialised objects

POSIX makes several uses of a mutex or a condition variable undefined that its words alone cannot
tell, since a protocol reads only the words it uses (`FVM/Libraries/SyncObjects/Mutex.lean`,
`Cond.lean`, *What it loses*):

* initialising one that is initialised: "Attempting to initialize an already initialized mutex
  results in undefined behavior" (`pthread_mutex_init`; the same of a condition variable,
  `pthread_cond_init`), whether it is free, held or waited on;
* using one that was never initialised: "If mutex does not refer to an initialized mutex object,
  the behavior of pthread_mutex_lock(), pthread_mutex_trylock(), and pthread_mutex_unlock() is
  undefined" (`pthread_mutex_lock`; the same of the other calls on either object);
* using a copy: "The effect of referring to a copy of the object when locking, unlocking, or
  destroying it is undefined" (XSH 2.9.9, "Synchronization Object Copies and Alternative
  Mappings");
* using one after its destruction other than by initialising it again ("the results of otherwise
  referencing the object after it has been destroyed are undefined", `pthread_mutex_destroy`).

An instance that keeps a registry of initialised objects (`SyncOps.note`) decides most of them
by the object's address, kind and state (`Registry.note`). Two facts are not in the address. An
object never initialised by a call whose words are all zero may have been initialised statically,
by an initialiser that leaves its words all zero, as `PTHREAD_MUTEX_INITIALIZER` and
`PTHREAD_COND_INITIALIZER` do where the platform makes them so: the registry answers `zero` there
(`Seen.zero`), a use or a destruction takes the object as initialised statically, an initialisation
as not, and the instance's reading of such an object decides what follows (`noted`). A copy of a
free mutex that no wait uses, or of a condition variable that no call has written, has zero words
too, so it is read the same way; a condition variable that a call initialised has not, since the
initialisation withdraws its record (`Cond.init`). And what a program wrote over a live object: a
copy written over a live object of the same kind passes as that object.

The calls note an object at their first step only (`noted`), not inside the protocols: a lock is
retried after a block and a condition wait releases and retakes its mutex with the mutex's own
operations, which are not new calls (docs: synchronisation objects, "The registry of
initialised objects"). So a destruction marks its object destroyed at its first step, and an
initialisation marks its object live at its first step: an initialisation between a destruction's
steps goes on, and so does a condition wait that begins between a condition variable's
initialisation's two steps (`Cond.lean`, the bullet on `Cond.signal`; `Mutex.lean`, *What it
loses*).

**Credits.** The undefined behaviour the registry decides is POSIX's (docs: credits,
"Synchronisation objects").
-/

namespace FVM.SyncObjects

open FVM

/-- The name of a kind, in messages. -/
def ObjKind.name : ObjKind → String
  | .mutex => "mutex"
  | .cond => "condition variable"

/-- **The words of an object** that tell whether it is all zero, each with its width, at the layout
`L`: the words its protocol reads. A mutex's `64`-bit word at the object (its lock word and its
count of users); a condition variable's `64`-bit word at the object (its counter and its count of
waiters), the name of its mutex and the record of its latest waiter, which an initialisation
withdraws (`Cond.withdrawn`), so that a condition variable initialised by a call is not all
zero. -/
def ObjKind.words {P : Type} (L : Layout P) : ObjKind → P → List (Nat × P)
  | .mutex, q => [(64, q)]
  | .cond, c => [(64, c), (64, L.bound c), (32, L.marked c)]

/-- **One object a registry holds**: its key (the instance's address of the object), its kind, and
whether it was destroyed. -/
structure Obj (K : Type) where
  /-- the object's address -/
  key : K
  /-- what it was initialised as -/
  kind : ObjKind
  /-- destroyed since -/
  destroyed : Bool := false
  deriving DecidableEq, Repr

namespace Registry

variable {K : Type} [DecidableEq K]

/-- **A registry's verdict on a note** `n` of the call `name` on the object of kind `k` at `key`,
in the registry `os`, `zero` whether the object's words are all zero (`ObjKind.words`): undefined
behaviour (`.error`, its message), or what it saw and the registry after the note.

* An object it holds, live, of the call's kind: an initialisation is UB; a use goes on; a
  destruction goes on and marks it destroyed (the protocol judges a held or waited-on one).
* An object it holds, live, of another kind: a use or destruction is UB (the object is not an
  initialised one of the call's kind); an initialisation, which reuses the storage of a live object
  of another kind, is a case POSIX does not address (`unknown`), and the object becomes the call's.
* An object it holds, destroyed: an initialisation makes it live again ("A destroyed mutex object
  can be reinitialized using pthread_mutex_init()"); any other reference is UB.
* An object it does not hold: an initialisation registers it, `zero` when its words are all zero;
  a use or destruction of one whose words are not all zero is UB (never initialised, or a copy);
  of one whose words are all zero, `zero`, and the object is registered (destroyed, when the note
  destroys it). -/
def note (os : List (Obj K)) (name : String) (n : Note) (k : ObjKind) (key : K) (zero : Bool) :
    Except String (Seen × List (Obj K)) :=
  let rest := os.filter (·.key != key)
  match os.find? (·.key == key) with
  | some o =>
    if o.destroyed then
      if n == .init then .ok (.known, ⟨key, k, false⟩ :: rest)
      else if n == .destroy && o.kind == k then .error s!"{name}: destroyed already"
      else .error s!"{name}: a destroyed {o.kind.name}"
    else if o.kind != k then
      if n == .init then
        .ok (.unknown s!"{name}: initialises a {k.name} over a live {o.kind.name}, a reuse of \
          its storage POSIX does not address", ⟨key, k, false⟩ :: rest)
      else .error s!"{name}: not an initialised {k.name} (a live {o.kind.name})"
    else
      match n with
      | .init => .error s!"{name}: an initialised {k.name} (POSIX: initialising an initialised \
          object is undefined)"
      | .use => .ok (.known, os)
      | .destroy => .ok (.known, ⟨key, k, true⟩ :: rest)
  | none =>
    if n == .init then .ok (if zero then .zero else .known, ⟨key, k, false⟩ :: rest)
    else if zero then .ok (.zero, ⟨key, k, n == .destroy⟩ :: rest)
    else .error s!"{name}: not an initialised {k.name} (never initialised, or a copy: POSIX XSH \
      2.9.9)"

/-- The objects of the registry `os` whose key `gone` accepts removed: those whose storage ends or
starts a new lifetime. -/
def drop (os : List (Obj K)) (gone : K → Bool) : List (Obj K) := os.filter (!gone ·.key)

end Registry

variable {ε σ E μ P V α : Type} [SyncErr ε]

/-- **A call's step on the object at `q`, noted** (`SyncOps.note`; `name` the call, `n` what it does
to the object, `k` its kind; `zero` the instance's reading of an object never initialised whose
words are all zero: `none` reads it as the registry does, `some why` refuses it): the registry's
undefined behaviour first, then the step `x` with its own, then outside the model when the registry
cannot tell, or when it saw such an object and the reading refuses it. So an instance's answer
"outside the model" comes after the step's undefined behaviour. -/
def noted (A : SyncOps ε σ E μ P V) (name : String) (n : Note) (k : ObjKind) (q : P)
    (zero : Option String) (x : SemM ε σ E α) : SemM ε σ E α := do
  let seen ← A.note name n k q
  let r ← x
  match seen, zero with
  | some (.unknown why), _ => throw (SyncErr.unsupported why)
  | some .zero, some why => throw (SyncErr.unsupported why)
  | _, _ => pure r

/-- A noted step returns what the step returns. -/
theorem noted_rets {A : SyncOps ε σ E μ P V} {name : String} {n : Note} {k : ObjKind} {q : P}
    {zero : Option String} {x : SemM ε σ E α} {Pn : α → Prop} (hx : Rets Pn x) :
    Rets Pn (noted A name n k q zero x) := by
  unfold noted
  refine Rets.bind fun _ => Rets.bind_of hx fun r hr => ?_
  split
  · exact Rets.throw _
  · exact Rets.throw _
  · exact Rets.pure hr

/-- A noted step reads its oracles only at the counters when its note and the step do. -/
theorem noted_tickRead [HasTicks σ] {A : SyncOps ε σ E μ P V} {name : String} {n : Note}
    {k : ObjKind} {q : P} {zero : Option String} {x : SemM ε σ E α}
    (hn : TickRead (A.note name n k q)) (hx : TickRead x) :
    TickRead (noted A name n k q zero x) := by
  unfold noted
  refine TickRead.bind hn fun _ => TickRead.bind hx fun _ => ?_
  split
  · exact TickRead.throw _
  · exact TickRead.throw _
  · exact TickRead.pure _

end FVM.SyncObjects
