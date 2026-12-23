import FVM.Libraries.OS.Linux.Calls.Basic

/-!
# The start, `getpid`, `gettid` and `getppid`

Provisional: a release may change it without an alias (CONTRIBUTING, "Stability tiers").

The process's ids and its start, each one section that touches no kernel location (docs:
operating system, "Calls of their own"):

* **The start** (`start`): the state the process starts with is drawn from the environment once,
  at the first section that needs the OS state, and installed (`State.start`); the instance runs
  it before a call when the state is not started.
* **`getpid`** returns the process id, constant over a run (`kernel/sys.c:999-1003`, Linux
  v6.18.66).
* **`gettid`** returns the process id, the main thread's id (`kernel/sys.c:990-998`), as the start
  records it (`State.kernelTids_start`), as `getpid` does (`gettid_eq_getpid`): a section does not
  take the calling thread, so a call from another thread gets a wrong id (docs: operating system,
  "Limits"); Linux answers the calling thread's id (`kernel/sys.c:1004-1008`).
* **`getppid`** returns the parent's process id, which changes when the parent ends and the
  process is given to another, so each call asks the environment (`kernel/sys.c:1016-1021`); the
  state keeps the last answer. What it promises (`getppid_step`): it returns the environment's
  answer, any number, and records it; two calls need not agree, and the rely on the OS state's
  global part does not keep the parent's id (`Global.Rely`). None of the three calls fails
  (reading K15).
-/

namespace FVM.OS.Linux.Process

open FVM.Concurrency

variable {X P C : Type}

/-- **The start** by thread `t`: when the state is not started, the environment's start
(`Ask.start`) installed with `t` as the starting thread (`State.start`); nothing otherwise. -/
def start (t : Tid) : Spec X Unit P Unit where
  ask _ s _ := if s.started then .none else .start
  step _ ans _ s := match ans with
    | .start st => if s.started then give s () else give (s.start t st) ()
    | _ => give s ()

/-- **`getpid`** (`kernel/sys.c:999-1003`): the process id. -/
def getpid : Spec X Unit P (Next C) where
  step _ _ _ s := give s (.done (.value s.pid))

/-- **`gettid`** (`kernel/sys.c:1004-1008`): Linux answers the calling thread's id; a section does
not take the calling thread, so this answers the main thread's id, the process id
(`kernel/sys.c:990-998`), as the start records it (`State.kernelTids_start`). -/
def gettid : Spec X Unit P (Next C) where
  step _ _ _ s := give s (.done (.value s.pid))

/-- **`gettid` answers as `getpid` does**, the main thread's id. -/
theorem gettid_eq_getpid : gettid (X := X) (P := P) (C := C) = getpid := rfl

/-- **`getppid`** (`kernel/sys.c:1016-1021`): the parent's process id, as the environment
answers it; the state keeps it. -/
def getppid : Spec X Unit P (Next C) where
  ask _ _ _ := .ppid
  step _ ans _ s := match ans with
    | .number n => give { s with ppid := n } (.done (.value n))
    | _ => give s .unsupported

/-- **What `getppid` promises**: on the environment's answer `n`, any number, it returns `n` and
records it as the parent's id, the rest of the state kept. Nothing ties `n` to an earlier answer
or to the start's: Linux gives the process to another parent when its parent ends
(`kernel/exit.c:708-741`), and the rely on the OS state's global part lets the
parent's id change (`Global.Rely`). -/
theorem getppid_step (a : Unit) (n : Nat) (seen : Seen) (s : State X) :
    (getppid (P := P) (C := C)).step a (.number n) seen s =
      give { s with ppid := n } (.done (.value n)) :=
  rfl

/-- **The start touches no kernel location.** -/
theorem start_touchesOk (t : Tid) : (start (X := X) (P := P) t).TouchesOk :=
  .of_quiet (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ _ _ _ => by
    simp only [start]
    repeat' split
    all_goals rfl

/-- **`getpid` touches no kernel location.** -/
theorem getpid_touchesOk : (getpid (X := X) (P := P) (C := C)).TouchesOk :=
  .of_quiet (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ _ _ _ => rfl

/-- **`gettid` touches no kernel location.** -/
theorem gettid_touchesOk : (gettid (X := X) (P := P) (C := C)).TouchesOk :=
  .of_quiet (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ _ _ _ => rfl

/-- **`getppid` touches no kernel location.** -/
theorem getppid_touchesOk : (getppid (X := X) (P := P) (C := C)).TouchesOk :=
  .of_quiet (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ _ _ _ => by
    simp only [getppid]
    split <;> rfl

end FVM.OS.Linux.Process
