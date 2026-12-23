import FVM.Libraries.OS.Answer

/-!
# Kernel critical sections

Provisional: a release may change it without an alias (CONTRIBUTING, "Stability tiers").

A system call runs as one or more kernel critical sections, and a row of the kernel's table
specifies one section (`Spec`), in the order in which the kernel's code touches its locations
(docs: operating system, "Kernel critical sections"):

1. its reads: the locks it takes, in the kernel's lock order, then its lock-free reads;
2. the caller's bytes it copies in;
3. at most one read-modify-write (`Update`);
4. the caller's bytes it copies out;
5. its writes: lock-free stores (`Put`), then the locks released in reverse order.

This is the order of reads, at most one update, then writes, in which a step's accesses form one
group of a run's graph; every section keeps it, since the runner (`OSOps.run`) issues the touches in
that order (`Spec.trace`, `Spec.trace_update_le_one`). A step splits where the kernel's code leaves
a section to block, or would need two updates in one.

* **Drawn values decide the transition.** A lock-free read or an update may read an older write
  than the latest one, as the kernel's code may, so the section's transition takes the values its
  reads gave (`Seen`), not the state's latest values.
* **Each touch fits its word's class** (`Spec.TouchesOk`): locks and stores at keyed words,
  updates at drawn words (`Word.drawn`), so that every execution the kernel's code allows stays one
  the model generates.
* **Results** are a value or an error number (`Result`), returned to the caller as the kernel
  returns them (`Result.raw`).
-/

namespace FVM.OS

open FVM.Concurrency FVM.Memory.WeakModels

/-- **A read-modify-write's function** on a drawn word's value, as data: an atomic addition, an
exchange, or a compare-and-exchange that writes nothing when the value differs. -/
inductive UpdateFunction where
  /-- add `k` (a negative `k` subtracts) -/
  | add (k : Int)
  /-- replace the value by `v` -/
  | exchange (v : Int)
  /-- replace the value by `new` when it is `old`; otherwise write nothing -/
  | compareExchange (old new : Int)
  deriving DecidableEq, Repr

namespace UpdateFunction

/-- The value an update writes after reading `v`, or `none` when it writes nothing (a failed
compare-and-exchange). -/
def apply : UpdateFunction → Int → Option Int
  | add k, v => some (v + k)
  | exchange x, _ => some x
  | compareExchange o n, v => if v = o then some n else none

@[simp] theorem apply_add (k v : Int) : (add k).apply v = some (v + k) := rfl

@[simp] theorem apply_exchange (x v : Int) : (exchange x).apply v = some x := rfl

@[simp] theorem apply_compareExchange (o n v : Int) :
    (compareExchange o n).apply v = if v = o then some n else none := rfl

end UpdateFunction

/-- **A section's read-modify-write**: of a drawn word, at an ordering, fully ordered (between two
sequentially consistent fences) when `fenced`. -/
structure Update where
  /-- the word updated -/
  word : Word
  /-- its ordering -/
  ordering : C11Ord
  /-- whether it sits between two sequentially consistent fences -/
  fenced : Bool
  /-- its function on the value -/
  function : UpdateFunction
  deriving DecidableEq, Repr

/-- **A section's lock-free store** of a keyed word, at an ordering, of a value. -/
structure Put where
  /-- the word stored -/
  word : Word
  /-- its ordering -/
  ordering : C11Ord
  /-- the value stored -/
  value : Int
  deriving DecidableEq, Repr

/-- **An event for the outside world**: bytes an outside stream gave or took. -/
inductive StreamEvent where
  /-- bytes read from outside stream `e` -/
  | input (e : Nat) (b : List UInt8)
  /-- bytes written to outside stream `e` -/
  | output (e : Nat) (b : List UInt8)
  deriving DecidableEq, Repr

/-- **What a section's reads gave**: its lock-free reads' values, in order, the value its update
read, and the caller's bytes it copied in. -/
structure Seen where
  /-- the lock-free reads' values, in order -/
  peeks : List Int := []
  /-- the value the update read, if the section has one -/
  update : Option Int := none
  /-- the caller's bytes copied in -/
  bytes : List UInt8 := []
  deriving DecidableEq, Repr

/-- **What a section does besides changing the state**, over pointers `P` and results `R`. -/
structure Outcome (P R : Type) where
  /-- what the section gives its caller: a result, or what the call does next -/
  result : R
  /-- its lock-free stores, in order -/
  puts : List Put := []
  /-- the caller's bytes it copies out, at a pointer -/
  copyOut : Option (P × List UInt8) := none
  /-- its events for the outside world, in order -/
  events : List StreamEvent := []

/-- **A system call's result**: a value, or an error number. -/
inductive Result where
  /-- the call succeeds with value `v` -/
  | value (v : Nat)
  /-- the call fails with error `e` -/
  | error (e : Errno)
  deriving DecidableEq, Repr

/-- The result as the kernel returns it: the value, or the error number negated. -/
def Result.raw : Result → Int
  | .value v => v
  | .error e => -(e.code : Int)

/-- **A kernel critical section** of the kernel's table, over the OS state's extension `X`,
arguments `A`, pointers `P` and results `R` (docs: operating system, "Kernel critical sections").
Each part reads the arguments and the state as the section finds it; the parts after the
lock-free reads also read those reads' values. Every part but the transition has a default that
says the section has none of it. -/
structure Spec (X A P R : Type) where
  /-- the locks the section takes, in the kernel's lock order -/
  locks : A → State X → List Word := fun _ _ => []
  /-- its lock-free reads, after the locks, each at an ordering -/
  peeks : A → State X → List (Word × C11Ord) := fun _ _ => []
  /-- the caller's bytes it copies in: a pointer and a length -/
  copyIn : A → State X → List Int → Option (P × Nat) := fun _ _ _ => none
  /-- its read-modify-write, if any -/
  update : A → State X → List Int → Option Update := fun _ _ _ => none
  /-- what it asks the environment -/
  ask : A → State X → List Int → Ask := fun _ _ _ => .none
  /-- **the transition**: from the answer, what the reads gave and the state after the update,
  the next state and what the section does -/
  step : A → Answer → Seen → State X → State X × Outcome P R
  /-- whether the section can run now; a call that cannot waits until it can -/
  ready : A → State X → Bool := fun _ _ => true

namespace Spec

variable {X A P R : Type}

/-- **The touches of one run of a section**, in the order the runner issues them: the locks
taken, the lock-free reads, the update, the stores, and the locks released in reverse order (a
release is the lock's touch again, its write). -/
def trace (sp : Spec X A P R) (a : A) (s : State X) (vs : List Int) (o : Outcome P R) :
    List (Word × Touch) :=
  (sp.locks a s).map (·, .lock) ++ (sp.peeks a s).map (fun p => (p.1, .peek p.2)) ++
    ((sp.update a s vs).map fun u => (u.word, .update u.ordering u.fenced)).toList ++
    o.puts.map (fun p => (p.word, .put p.ordering)) ++ (sp.locks a s).reverse.map (·, .lock)

/-- The keyed words a run of a section writes, in order: its stores, then its lock releases. -/
def writes (sp : Spec X A P R) (a : A) (s : State X) (o : Outcome P R) : List Word :=
  o.puts.map (·.word) ++ (sp.locks a s).reverse

/-- **Each touch of a section fits its word's class**: its locks and stores are at keyed words,
its update at a drawn word. A row of the kernel's table proves it once, and `trace_fits` gives it
for every touch of a run. That fixing keyed words' stores by their versions then loses no execution
of the kernel's code is the design's argument, not a theorem (docs: operating system, "Objects and
kernel locations"). -/
def TouchesOk (sp : Spec X A P R) : Prop :=
  (∀ a s, ∀ w ∈ sp.locks a s, Touch.fits .lock w = true) ∧
  (∀ a s vs u, sp.update a s vs = some u →
    Touch.fits (.update u.ordering u.fenced) u.word = true) ∧
  ∀ a ans seen s, ∀ p ∈ (sp.step a ans seen s).2.puts,
    Touch.fits (.put p.ordering) p.word = true

/-- Whether a touch is a read-modify-write. -/
def _root_.FVM.OS.Touch.isUpdate : Touch → Bool
  | .update .. => true
  | .lock | .peek _ | .put _ => false

/-- **A section touches its words as their classes ask**: every touch of a run of a section whose
touches fit (`TouchesOk`) fits its word, for the run's outcome `o` of the transition. -/
theorem trace_fits {sp : Spec X A P R} (h : sp.TouchesOk) (a : A) (ans : Answer) (seen : Seen)
    (s s₁ : State X) (vs : List Int) :
    ∀ t ∈ sp.trace a s vs (sp.step a ans seen s₁).2, Touch.fits t.2 t.1 = true := by
  obtain ⟨hl, hu, hp⟩ := h
  intro t ht
  simp only [trace, List.mem_append, List.mem_map, List.mem_reverse] at ht
  rcases ht with (((⟨w, hw, rfl⟩ | ⟨p, -, rfl⟩) | hut) | ⟨p, hp', rfl⟩) |
    ⟨w, hw, rfl⟩
  · exact hl a s w hw
  · rfl
  · cases hv : sp.update a s vs with
    | none => simp [hv] at hut
    | some u =>
      simp only [hv, Option.map_some, Option.toList_some, List.mem_singleton] at hut
      subst hut
      exact hu a s vs u hv
  · exact hp a ans seen s₁ p hp'
  · exact hl a s w hw

/-- **A section holds at most one update**, so that its touches read, update once at most, then
write. -/
theorem trace_update_le_one (sp : Spec X A P R) (a : A) (s : State X) (vs : List Int)
    (o : Outcome P R) :
    ((sp.trace a s vs o).filter (·.2.isUpdate)).length ≤ 1 := by
  have hf : ∀ {β : Type} (l : List β), (l.filter fun _ => false) = [] :=
    fun _ => List.filter_eq_nil_iff.mpr (by simp)
  simp only [trace]
  cases sp.update a s vs <;>
    simp [List.filter_append, List.filter_map, Function.comp_def, Touch.isUpdate, hf]

end Spec

end FVM.OS
