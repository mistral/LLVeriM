import FVM.Libraries.OS.Key
import FVM.Libraries.SyncObjects.WaitQueue

/-!
# The OS state

The kernel's state of one process, as the system calls of its threads see and change it (`State`):
the descriptor table, the open file descriptions, the pipes, the file-system context, the
process's signal state, the futex queues, the credentials and kernel thread ids of its threads, the
clocks' last readings, and an instance's extension. The state is finite: every map is a list of
pairs, so that it has decidable equality when the extension has, as an instance whose configurations
it sits in needs (docs: operating system, "The OS state"). Provisional: a release may change it
without an alias (CONTRIBUTING, "Stability tiers").

* **Every field that later calls use, from the first version.** Signals, the futex queues and the
  per-thread records come with the first version, empty until the calls that use them, so that a
  later call adds declarations, not fields.
* **Versions and counters.** A keyed word's version (`State.versions`) counts the writes to it; a
  drawn word's value lives in the counters (`State.counters`), which the exact instances read and
  update (`Word.drawn`).
* **What a thread alone writes** stays out of the state: a thread's signal mask, its handlers'
  contexts and its alternate stack form `ThreadSignals`, which an instance keeps in the thread's own
  state. A pending signal another thread sends, or a thread's credentials, which a call of another
  thread may change, are here, keyed by thread id.
* **Ids are fresh** (`State.next`): a description or a pipe takes an id never used before, so that
  each kernel location belongs to one object's lifetime.
-/

namespace FVM.OS

open FVM.Concurrency FVM.SyncObjects

/-- **A set of signals**: bit `n - 1` for signal `n`, signals `1` to `64`. -/
abbrev Sigset := BitVec 64

/-- Set the entry of key `a` in an association list to `b`, in place if `a` has one, at the end
otherwise, so that two equal maps built by the same updates are equal lists. -/
def setEntry {α β : Type} [DecidableEq α] : List (α × β) → α → β → List (α × β)
  | [], a, b => [(a, b)]
  | (a', b') :: l, a, b => if a' = a then (a, b) :: l else (a', b') :: setEntry l a b

theorem lookup_setEntry {α β : Type} [DecidableEq α] (l : List (α × β)) (a a' : α) (b : β) :
    (setEntry l a b).lookup a' = if a' = a then some b else l.lookup a' := by
  have hb : ∀ x y : α, x ≠ y → (x == y) = false := fun x y h => by simpa using h
  induction l with
  | nil =>
    by_cases h : a' = a
    · subst h; simp [setEntry]
    · simp [setEntry, List.lookup, h, hb a' a h]
  | cons e l ih =>
    obtain ⟨k, v⟩ := e
    by_cases hk : k = a
    · subst hk
      by_cases h : a' = k
      · subst h; simp [setEntry]
      · simp [setEntry, List.lookup, h, hb a' k h]
    · by_cases h : a' = k
      · subst h; simp [setEntry, List.lookup, hk]
      · simp [setEntry, List.lookup, hk, hb a' k h, ih]

/-- How an open file description may be used: its access mode. -/
inductive AccessMode where
  /-- read only -/
  | read
  /-- write only -/
  | write
  /-- read and write -/
  | readWrite
  deriving DecidableEq, Repr

/-- What an open file description refers to. -/
inductive Target where
  /-- a stream of the outside world, numbered by the environment (a terminal, a file or a pipe
  the process was started with); its bytes are the environment's answers and the trace's
  events -/
  | stream (e : Nat)
  /-- the regular file with id `i`, whose contents and metadata the environment answers -/
  | file (i : Nat)
  /-- the directory with id `i` -/
  | directory (i : Nat)
  /-- the read end of pipe `p` -/
  | pipeRead (p : Nat)
  /-- the write end of pipe `p` -/
  | pipeWrite (p : Nat)
  deriving DecidableEq, Repr

/-- **An open file description**: what one or more descriptors refer to, shared by the
descriptors a duplication makes and by the threads of the process. Its reference count is the
drawn word `Word.referenceCount` (`State.counters`). -/
structure Description where
  /-- what it refers to -/
  target : Target
  /-- its access mode -/
  mode : AccessMode
  /-- each write goes at the end -/
  append : Bool := false
  /-- a call that would block fails instead -/
  nonblocking : Bool := false
  /-- the other status flags, kept as given and returned when asked -/
  flags : Nat := 0
  /-- the offset, for an object that has one -/
  offset : Option Nat := none
  deriving DecidableEq, Repr

/-- **A slot of the descriptor table.** -/
inductive Slot where
  /-- no descriptor -/
  | free
  /-- taken by a call that has not installed its description yet -/
  | reserved
  /-- a descriptor of description `d`, closed at an `exec` when `closeOnExec` -/
  | open (d : Nat) (closeOnExec : Bool)
  deriving DecidableEq, Repr

/-- **A pipe**: its buffer, as pages of bytes, oldest first, at most `capacity` of them, and how
many descriptions of each end are open. Its capacity has no default, since it decides when a write
blocks: the call that makes the pipe gives the kernel's. -/
structure Pipe where
  /-- the buffered bytes, by page, oldest first -/
  buffers : List (List UInt8) := []
  /-- the number of pages the buffer holds -/
  capacity : Nat
  /-- the open descriptions of its read end -/
  readers : Nat := 0
  /-- the open descriptions of its write end -/
  writers : Nat := 0
  deriving DecidableEq, Repr

/-- **The file-system context**: the working directory. The file-mode creation mask is the drawn
word `Word.umask`, so its value is in `State.counters`. -/
structure FileSystemContext where
  /-- the working directory's id; `0` before the start -/
  workingDirectory : Nat := 0
  deriving DecidableEq, Repr

/-- **A signal's disposition.** -/
inductive Action where
  /-- the default action -/
  | byDefault
  /-- ignored -/
  | ignore
  /-- caught by handler `h`, which runs with `mask` added to the thread's mask, under the flags
  `flags` as the kernel numbers them -/
  | catch (h : Nat) (mask : Sigset) (flags : Nat)
  deriving DecidableEq, Repr

/-- **A pending signal**: its number and what the kernel records of its sending. -/
structure Siginfo where
  /-- the signal's number -/
  signo : Nat
  /-- why it was sent, as the kernel numbers the causes -/
  code : Int := 0
  /-- the sending process -/
  pid : Nat := 0
  /-- the sender's real user id -/
  uid : Nat
  /-- the value sent with it -/
  value : Nat := 0
  deriving DecidableEq, Repr

/-- **The process's signal state**: what any thread's call may change. -/
structure ProcessSignals where
  /-- the dispositions of the signals that have one other than the default -/
  actions : List (Nat × Action) := []
  /-- the signals sent to the process, oldest first -/
  pending : List Siginfo := []
  /-- the signals sent to one thread, by thread id -/
  threadPending : List (Tid × List Siginfo) := []
  /-- the time the alarm expires, if one is set -/
  alarm : Option Nat := none
  /-- the exit status of the process, once a thread has ended it -/
  exit : Option Nat := none
  deriving DecidableEq, Repr

/-- **A thread's credentials**: user and group ids and supplementary groups. No default, since
the ids decide which calls a permission check refuses: the start gives the main thread's. -/
structure Credentials where
  /-- the real user id -/
  uid : Nat
  /-- the effective user id -/
  euid : Nat
  /-- the saved user id -/
  suid : Nat
  /-- the user id of file accesses -/
  fsuid : Nat
  /-- the real group id -/
  gid : Nat
  /-- the effective group id -/
  egid : Nat
  /-- the saved group id -/
  sgid : Nat
  /-- the group id of file accesses -/
  fsgid : Nat
  /-- the supplementary groups -/
  groups : List Nat
  deriving DecidableEq, Repr

/-- **The futex queues, finite**: the waiters at each address that has any, oldest first; the
threads a wake has dequeued that have not resumed; the threads whose wait is timed. A finite form
of the wait queue's state (`FutexQueues.state`, `FutexQueues.ofState`), so that the OS state has
decidable equality. -/
structure FutexQueues where
  /-- the waiters at each address that has any, oldest first -/
  waiting : List (Nat × List Tid) := []
  /-- dequeued by a wake, not yet resumed -/
  woken : List Tid := []
  /-- the threads whose wait may end by a timeout -/
  timed : List Tid := []
  deriving DecidableEq, Repr

namespace FutexQueues

/-- **The queues as the wait queue's state**: no waiter at an address not listed. -/
def state (q : FutexQueues) : QueueState Nat where
  waiters a := (q.waiting.lookup a).getD []
  woken := q.woken
  timed := q.timed

/-- **The finite form of a queue state `s` whose waiters lie at the addresses `as` only**: each
address of `as` with a waiter, in the order of `as`, first occurrences. -/
def ofState (s : QueueState Nat) (as : List Nat) : FutexQueues where
  waiting := as.eraseDups.filterMap fun a =>
    match s.waiters a with
    | [] => none
    | w => some (a, w)
  woken := s.woken
  timed := s.timed

/-- Whether thread `t` waits at some address. -/
def queued (q : FutexQueues) (t : Tid) : Bool := q.waiting.any fun e => t ∈ e.2

end FutexQueues

/-- **The OS state** of one process, over an instance's extension `X` (docs: operating system,
"The OS state"). Every field but the extension has a default that says the feature is absent:
`State.init` builds the state before the start's descriptors are installed (`State.started`). -/
structure State (X : Type) where
  /-- the descriptor table: slot `k` at index `k`, free past the end -/
  slots : List Slot := []
  /-- the open file descriptions, by id -/
  descriptions : List (Nat × Description) := []
  /-- the pipes, by id -/
  pipes : List (Nat × Pipe) := []
  /-- the file-system context -/
  fileSystem : FileSystemContext := {}
  /-- the process's signal state -/
  signals : ProcessSignals := {}
  /-- the futex queues -/
  futex : FutexQueues := {}
  /-- the threads' credentials, by thread id -/
  credentials : List (Tid × Credentials) := []
  /-- the threads' kernel ids, by thread id -/
  kernelTids : List (Tid × Nat) := []
  /-- each clock's last reading, by clock id -/
  clocks : List (Nat × Nat) := []
  /-- each keyed word's version, `0` when absent: the number of writes to it -/
  versions : List (Word × Nat) := []
  /-- each drawn word's value, `0` when absent -/
  counters : List (Word × Int) := []
  /-- the next fresh id of a description, a pipe or a file -/
  next : Nat := 0
  /-- the process id -/
  pid : Nat := 0
  /-- the parent's process id -/
  ppid : Nat := 0
  /-- whether the start's descriptors and ids are installed -/
  started : Bool := false
  /-- the instance's extension -/
  extension : X
  deriving DecidableEq, Repr

namespace State

variable {X : Type}

/-- **The state before the start**, with extension `x`: no descriptor, no object. -/
def init (x : X) : State X := { extension := x }

/-- Slot `k` of the descriptor table. -/
def slotAt (s : State X) (k : Nat) : Slot := s.slots.getD k .free

/-- The description with id `d`, if open. -/
def descriptionAt (s : State X) (d : Nat) : Option Description := s.descriptions.lookup d

/-- The pipe with id `p`, if any. -/
def pipeAt (s : State X) (p : Nat) : Option Pipe := s.pipes.lookup p

/-- Keyed word `w`'s version: the number of writes to it. -/
def version (s : State X) (w : Word) : Nat := (s.versions.lookup w).getD 0

/-- **A write to keyed word `w`**: its version grows by one. -/
def bump (s : State X) (w : Word) : State X :=
    { s with versions := setEntry s.versions w (s.version w + 1) }

/-- Drawn word `w`'s value. -/
def counterAt (s : State X) (w : Word) : Int := (s.counters.lookup w).getD 0

/-- Drawn word `w`'s value set to `v`. -/
def setCounter (s : State X) (w : Word) (v : Int) : State X :=
    { s with counters := setEntry s.counters w v }

/-- **The value a word holds**, as lock-free readers read it: a slot's description id plus one
(`0` when no description is installed), the working directory's id, whether a thread is queued
on a futex, a drawn word's counter; `0` for a lock word. -/
def wordValue (s : State X) : Word → Int
  | .slot k => match s.slotAt k with
    | .open d _ => d + 1
    | .free | .reserved => 0
  | .workingDirectory => s.fileSystem.workingDirectory
  | .futexQueued t => if s.futex.queued t then 1 else 0
  | w@(.referenceCount _) | w@.tableSharers | w@(.futexWaiters _) | w@.umask => s.counterAt w
  | .tableLock | .offsetLock _ | .flagsLock _ | .pipe _ | .fileSystemLock | .signalLock
    | .futexLock _ => 0

/-- **A fresh id**, and the state that will not give it again. -/
def fresh (s : State X) : Nat × State X := (s.next, { s with next := s.next + 1 })

/-- Each word of `ws` written once, in order: its version grows by one per write. -/
def bumpAll (s : State X) (ws : List Word) : State X := ws.foldl State.bump s

@[simp] theorem version_bump_self (s : State X) (w : Word) :
    (s.bump w).version w = s.version w + 1 := by
  simp [bump, version, lookup_setEntry]

theorem version_bump_of_ne (s : State X) {w w' : Word} (h : w' ≠ w) :
    (s.bump w).version w' = s.version w' := by
  simp [bump, version, lookup_setEntry, h]

/-- **Each written word's version grows by its number of writes**, and no other word's
changes. -/
theorem version_bumpAll (s : State X) (ws : List Word) (w : Word) :
    (s.bumpAll ws).version w = s.version w + ws.count w := by
  induction ws generalizing s with
  | nil => rfl
  | cons w' ws ih =>
    simp only [bumpAll, List.foldl_cons] at ih ⊢
    rw [ih, List.count_cons]
    by_cases h : w' = w
    · subst h; simp; omega
    · rw [version_bump_of_ne s (Ne.symm h)]; simp [h]

/-- Bumping versions changes nothing but the versions. -/
theorem bumpAll_eq (s : State X) (ws : List Word) :
    ∃ vs, s.bumpAll ws = { s with versions := vs } := by
  induction ws generalizing s with
  | nil => exact ⟨s.versions, rfl⟩
  | cons w ws ih =>
    obtain ⟨vs, h⟩ := ih (s.bump w)
    exact ⟨vs, by simpa [bumpAll, bump] using h⟩

@[simp] theorem counterAt_setCounter_self (s : State X) (w : Word) (v : Int) :
    (s.setCounter w v).counterAt w = v := by
  simp [setCounter, counterAt, lookup_setEntry]

theorem counterAt_setCounter_of_ne (s : State X) {w w' : Word} (v : Int) (h : w' ≠ w) :
    (s.setCounter w v).counterAt w' = s.counterAt w' := by
  simp [setCounter, counterAt, lookup_setEntry, h]

end State

/-- **A thread's own signal state**, over the instance's handler contexts `C`: what only the
thread's own calls change, kept in the thread's state rather than the OS state. A new thread
keeps its creator's mask and nothing else. -/
structure ThreadSignals (C : Type) where
  /-- the signals the thread blocks -/
  mask : Sigset := 0
  /-- the contexts of the handlers running, innermost first -/
  contexts : List C := []
  /-- whether a delivery is forced, so that the next poll takes a pending signal -/
  forced : Bool := false
  /-- the mask a call that waits for a signal saves, restored when it returns -/
  saved : Option Sigset := none
  /-- the alternate signal stack, if one is set: its base, its size and its flags -/
  alternateStack : Option (Nat × Nat × Nat) := none
  deriving DecidableEq, Repr

end FVM.OS
