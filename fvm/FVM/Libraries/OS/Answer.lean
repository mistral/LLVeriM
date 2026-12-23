import FVM.Libraries.OS.State

/-!
# The environment's answers

What a system call cannot compute from the OS state comes from the environment: the bytes an
outside stream gives, how many bytes it takes, a clock's reading, random bytes, a file's metadata
or contents, what a path names, and the state the process starts with. A kernel critical section
asks one question (`Ask`), the instance draws the answer from its oracle (`Answer`), and the
section's specification then reads it; an answer is admitted when it fits the question
(`Answer.fits`). A call the environment may fail takes any error number (`Answer.fail`) (docs:
operating system, "The environment's answers"). Provisional: a release may change it without an
alias (CONTRIBUTING, "Stability tiers").

* **The start** (`Start`, `State.start`): the descriptors the process starts with, its ids, its
  working directory, file-mode creation mask and credentials, drawn at the first call that needs
  the OS state and installed once.
* **Error numbers** (`Errno`): the kernel's codes, by number; which number names which error is
  the kernel's table, outside this module.
-/

namespace FVM.OS

open FVM.Concurrency

/-- **An error number**: the code of a failure, as the kernel numbers it. -/
structure Errno where
  /-- the code -/
  code : Nat
  deriving DecidableEq, Repr

/-- **A file's metadata**, by the kernel's numbers: its device, inode, type and permission bits,
links, owner, size, block size and blocks, and its times in nanoseconds. -/
structure Stat where
  /-- the device that holds it -/
  dev : Nat
  /-- its inode number -/
  ino : Nat
  /-- its type and permission bits -/
  mode : Nat
  /-- its number of hard links -/
  nlink : Nat
  /-- its owner's user id -/
  uid : Nat
  /-- its owner's group id -/
  gid : Nat
  /-- the device it is, for a special file -/
  rdev : Nat
  /-- its size in bytes -/
  size : Nat
  /-- the preferred block size of its input and output -/
  blksize : Nat
  /-- the number of 512-byte blocks it takes -/
  blocks : Nat
  /-- the time of its last access -/
  atime : Nat
  /-- the time of its last change of contents -/
  mtime : Nat
  /-- the time of its last change of metadata -/
  ctime : Nat
  deriving DecidableEq, Repr

/-- **The state a process starts with**, drawn once from the environment. -/
structure Start where
  /-- the descriptors open at the start, each with a description of its own -/
  descriptors : List (Nat × Description)
  /-- the process id -/
  pid : Nat
  /-- the parent's process id -/
  ppid : Nat
  /-- the working directory's id -/
  workingDirectory : Nat
  /-- the file-mode creation mask -/
  umask : Nat
  /-- the starting thread's credentials -/
  credentials : Credentials
  deriving DecidableEq, Repr

/-- **What a section asks the environment.** -/
inductive Ask where
  /-- nothing -/
  | none
  /-- the start (`Start`) -/
  | start
  /-- at most `n` bytes from outside stream `e` -/
  | input (e n : Nat)
  /-- how many of `n` bytes outside stream `e` takes -/
  | output (e n : Nat)
  /-- whether closing outside stream `e` fails -/
  | close (e : Nat)
  /-- a reading of clock `c` no earlier than `t`, its last reading -/
  | clock (c t : Nat)
  /-- at most `n` random bytes -/
  | random (n : Nat)
  /-- the parent's process id, which changes when the parent ends -/
  | ppid
  /-- the metadata of what a description refers to -/
  | stat (t : Target)
  /-- at most `n` bytes of regular file `i` from offset `o` -/
  | fileRead (i o n : Nat)
  /-- how many of `n` bytes regular file `i` takes at offset `o` -/
  | fileWrite (i o n : Nat)
  /-- what path `path` names from directory `d`, opened with flags `flags` as the kernel numbers
  them -/
  | resolve (d : Nat) (path : List UInt8) (flags : Nat)
  deriving DecidableEq, Repr

/-- **The environment's answer to a question.** -/
inductive Answer where
  /-- nothing: the answer to `Ask.none`, or a success that carries nothing -/
  | none
  /-- the start -/
  | start (st : Start)
  /-- bytes: input, random bytes, a file's contents -/
  | bytes (b : List UInt8)
  /-- a number: how many bytes were taken, a process id -/
  | number (n : Nat)
  /-- a clock's reading, in nanoseconds -/
  | time (t : Nat)
  /-- a file's metadata -/
  | stat (st : Stat)
  /-- what a path names -/
  | node (t : Target)
  /-- the call fails with error `e` -/
  | fail (e : Errno)
  deriving DecidableEq, Repr

namespace Ask

/-- Whether the environment may fail the call that asks: input and output, a close, random
bytes, a file's metadata or contents, a path's resolution. The start, a clock and the parent's id
do not fail. -/
def mayFail : Ask → Bool
  | input .. | output .. | close _ | random _ | stat _ | fileRead .. | fileWrite .. | resolve .. =>
    true
  | none | start | clock .. | ppid => false

end Ask

namespace Answer

/-- **An answer fits a question** when it has the question's form and stays within its bounds:
no more bytes than asked, a count no larger, a clock no earlier than its last reading; and a
failure, with any error number, fits a question the environment may fail (`Ask.mayFail`). -/
def fits : Ask → Answer → Bool
  | .none, .none => true
  | .start, .start _ => true
  | .input _ n, .bytes b => b.length ≤ n
  | .output _ n, .number k => k ≤ n
  | .close _, .none => true
  | .clock _ t, .time t' => t ≤ t'
  | .random n, .bytes b => b.length ≤ n
  | .ppid, .number _ => true
  | .stat _, .stat _ => true
  | .fileRead _ _ n, .bytes b => b.length ≤ n
  | .fileWrite _ _ n, .number k => k ≤ n
  | .resolve .., .node _ => true
  | q, .fail _ => q.mayFail
  | _, _ => false

end Answer

namespace State

variable {X : Type}

/-- Install descriptor `k` of description `description` under a fresh id, with one reference. -/
def install (s : State X) (k : Nat) (description : Description) : State X :=
  let (d, s) := s.fresh
  let slots := (s.slots ++ List.replicate (k + 1 - s.slots.length) Slot.free).set k (.open d false)
  { s with slots, descriptions := s.descriptions ++ [(d, description)] }.setCounter
    (.referenceCount d) 1

/-- **The start installed** by thread `t`, the starting thread: the start's descriptors, ids,
working directory, file-mode creation mask and the thread's credentials, with the table shared by
one thread. The starting thread's kernel id is the process id, as in Linux. -/
def start (s : State X) (t : Tid) (st : Start) : State X :=
  let s := st.descriptors.foldl (fun s e => s.install e.1 e.2) s
  let s := { s with
    pid := st.pid, ppid := st.ppid, fileSystem := { workingDirectory := st.workingDirectory },
    credentials := [(t, st.credentials)],
    kernelTids := [(t, st.pid)],
    started := true }
  (s.setCounter .umask st.umask).setCounter .tableSharers 1

/-- **The starting thread's kernel id is the process id**, as the start records it. -/
theorem kernelTids_start (s : State X) (t : Tid) (st : Start) :
    (s.start t st).kernelTids.lookup t = some (s.start t st).pid := by
  simp [start, setCounter]

end State

end FVM.OS
