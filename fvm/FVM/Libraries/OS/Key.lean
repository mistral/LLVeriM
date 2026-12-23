import FVM.Libraries.Concurrency.Pool.Tid
import FVM.Libraries.Memory.WeakModels.C11Ord

/-!
# Objects, kernel locations and how a call touches them

The OS state is a set of objects (`Key`): the descriptor table, the open file descriptions, the
pipes, the file-system context, the signal state, the futex queues. Calls of two threads are ordered
only where the kernel orders them: at the locations its code synchronises on, such as a lock, a
reference count or a slot of the descriptor table. Each such kernel location is one word (`Word`),
and a call touches it as the kernel's code does (`Touch`): a lock, a lock-free read, a lock-free
store or a read-modify-write, each with its ordering (docs: operating system, "Objects and kernel
locations"). Provisional: a release may change it without an alias (CONTRIBUTING, "Stability
tiers").

* **Keyed and drawn words** (`Word.drawn`). A word that some access reads relaxed as part of an
  update (a reference count, the table's sharers' count, a futex's waiters' count, the file-mode
  creation mask) is drawn: every access of it draws its source, as a program's update does, and
  its value lives in the state's counters (`State.counters`). Every other word is keyed: its stores
  follow its version (`State.versions`), and its lock-free reads are drawn.
* **The word's number** (`Word.index`): an injective map to `Nat` (`Word.ofIndex_index`), by which
  an instance places each word at a location of its own memory that no program access reaches.

**Why one word per kernel location.** A word touched by every call would order every pair of calls
through fences, which Linux's code does not; a word per object would miss that two calls on one
open file description synchronise through its reference count. One word per location, touched as
the kernel's code touches it, gives happens-before the edges Linux's code gives (docs: operating
system, "Objects and kernel locations").
-/

namespace FVM.OS

open FVM.Concurrency FVM.Memory.WeakModels

/-- **An object of the OS state**: what the state holds one record of. -/
inductive Key where
  /-- the descriptor table -/
  | table
  /-- the open file description with id `d` -/
  | description (d : Nat)
  /-- the pipe with id `p` -/
  | pipe (p : Nat)
  /-- the file-system context: working directory and file-mode creation mask -/
  | fileSystem
  /-- the process's signal state -/
  | signals
  /-- the futex queue of the word at address `a` -/
  | futex (a : Nat)
  /-- the queue entry of a waiting thread `t` -/
  | waiter (t : Tid)
  /-- the clock with id `c`: its last reading -/
  | clock (c : Nat)
  /-- the regular file or directory with id `i`; reserved for a file-system layer -/
  | inode (i : Nat)
  /-- the instance's extension of the state (`State.extension`) -/
  | extension
  deriving DecidableEq, Repr

/-- **A kernel location**: one word per location at which the kernel's code orders system calls.
A word with a value holds what lock-free readers read (`Word.drawn`, `State.wordValue`); a lock
word holds none. -/
inductive Word where
  /-- the descriptor table's lock -/
  | tableLock
  /-- slot `k` of the descriptor table; its value: one plus the description's id, `0` when empty -/
  | slot (k : Nat)
  /-- the number of threads that share the descriptor table -/
  | tableSharers
  /-- the reference count of open file description `d` -/
  | referenceCount (d : Nat)
  /-- the lock of description `d`'s offset -/
  | offsetLock (d : Nat)
  /-- the lock of description `d`'s status flags -/
  | flagsLock (d : Nat)
  /-- the lock of pipe `p` -/
  | pipe (p : Nat)
  /-- the lock of the file-system context -/
  | fileSystemLock
  /-- the working directory; its value: the directory's id -/
  | workingDirectory
  /-- the file-mode creation mask; its value: the mask -/
  | umask
  /-- the lock of the process's signal state -/
  | signalLock
  /-- the lock of the futex queue at address `a` -/
  | futexLock (a : Nat)
  /-- the number of waiters of the futex queue at address `a` -/
  | futexWaiters (a : Nat)
  /-- whether thread `t` is queued on a futex; its value: `1` queued, `0` not -/
  | futexQueued (t : Tid)
  deriving DecidableEq, Repr

namespace Word

/-- **The drawn words**: those that some access reads relaxed as part of an update. Every access
of a drawn word draws its source and value, as a program's update does, so that no execution
consistent under a model that admits load buffering is lost; every other word is keyed, its
stores fixed by its version (docs: operating system, "Objects and kernel locations"). -/
def drawn : Word → Bool
  | referenceCount _ | tableSharers | futexWaiters _ | umask => true
  | tableLock | slot _ | offsetLock _ | flagsLock _ | pipe _ | fileSystemLock | workingDirectory
    | signalLock | futexLock _ | futexQueued _ => false

/-- The object a word belongs to. -/
def key : Word → Key
  | tableLock | slot _ | tableSharers => .table
  | referenceCount d | offsetLock d | flagsLock d => .description d
  | pipe p => .pipe p
  | fileSystemLock | workingDirectory | umask => .fileSystem
  | signalLock => .signals
  | futexLock a | futexWaiters a => .futex a
  | futexQueued t => .waiter t

/-- The word's constructor, as a number below `16`. -/
def tag : Word → Nat
  | tableLock => 0 | slot _ => 1 | tableSharers => 2 | referenceCount _ => 3 | offsetLock _ => 4
  | flagsLock _ => 5 | pipe _ => 6 | fileSystemLock => 7 | workingDirectory => 8 | umask => 9
  | signalLock => 10 | futexLock _ => 11 | futexWaiters _ => 12 | futexQueued _ => 13

/-- The word's argument as a number: a thread's through `Tid.enc`, `0` for a word without one. -/
def argument : Word → Nat
  | slot k => k | referenceCount d | offsetLock d | flagsLock d => d | pipe p => p
  | futexLock a | futexWaiters a => a
  | futexQueued t => Tid.enc t
  | tableLock | tableSharers | fileSystemLock | workingDirectory | umask | signalLock => 0

/-- **The word's number**: its tag plus sixteen times its argument. An instance places word `w`
at a location of its own computed from `w.index`, outside what a program reaches. -/
def index (w : Word) : Nat := w.tag + 16 * w.argument

/-- The word with a tag and an argument, if the tag is one. -/
def ofTagArgument (tag a : Nat) : Option Word :=
  match tag with
  | 0 => some tableLock | 1 => some (slot a) | 2 => some tableSharers | 3 => some (referenceCount a)
  | 4 => some (offsetLock a) | 5 => some (flagsLock a) | 6 => some (pipe a)
  | 7 => some fileSystemLock | 8 => some workingDirectory | 9 => some umask | 10 => some signalLock
  | 11 => some (futexLock a) | 12 => some (futexWaiters a) | 13 => some (futexQueued (Tid.dec a))
  | _ => none

/-- The word with a number, if it is one (`ofIndex_index`). -/
def ofIndex (n : Nat) : Option Word := ofTagArgument (n % 16) (n / 16)

theorem index_mod (w : Word) : w.index % 16 = w.tag := by
  have : w.tag < 16 := by cases w <;> simp [tag]
  simp only [index]
  omega

theorem index_div (w : Word) : w.index / 16 = w.argument := by
  have : w.tag < 16 := by cases w <;> simp [tag]
  simp only [index]
  omega

/-- **A word's number decodes back to the word.** -/
theorem ofIndex_index (w : Word) : ofIndex w.index = some w := by
  rw [ofIndex, index_mod, index_div]
  cases w <;> simp [tag, argument, ofTagArgument, Tid.dec_enc]

/-- **Distinct words have distinct numbers**, so an instance's locations of two words never
meet. -/
theorem index_inj {w w' : Word} (h : w.index = w'.index) : w = w' := by
  have := ofIndex_index w
  rw [h, ofIndex_index] at this
  exact (Option.some.inj this).symm

end Word

/-- **How a call touches a kernel location**, by the kernel's code (docs: operating system,
"Objects and kernel locations"). The orderings are C11's (`C11Ord`); the kernel's classes map onto
them: `READ_ONCE` and `WRITE_ONCE` relaxed, `smp_load_acquire` acquire, `smp_store_release` and
`rcu_assign_pointer` release, a value-returning atomic a relaxed update between two sequentially
consistent fences (`fenced`). -/
inductive Touch where
  /-- a lock (spinlock, mutex): an acquire read of the word first in the section, a release write
  last; at a keyed word -/
  | lock
  /-- a lock-free read at an ordering, its value drawn; at any word -/
  | peek (o : C11Ord)
  /-- a lock-free store at an ordering; at a keyed word, fixed by its version -/
  | put (o : C11Ord)
  /-- a read-modify-write at an ordering, between two sequentially consistent fences when
  `fenced`; at a drawn word -/
  | update (o : C11Ord) (fenced : Bool)
  deriving DecidableEq, Repr

namespace Touch

/-- **A touch fits its word's class**: a lock or a store at a keyed word, an update at a drawn
word, a lock-free read at any word. -/
def fits : Touch → Word → Bool
  | lock, w | put _, w => !w.drawn
  | update .., w => w.drawn
  | peek _, _ => true

end Touch

end FVM.OS
