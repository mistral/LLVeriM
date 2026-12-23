import FVM.Libraries.OS.Linux.Calls.Basic

/-!
# `exit_group`, `exit`, and a thread's share of the table

Provisional: a release may change it without an alias (CONTRIBUTING, "Stability tiers").

The ends of a thread and of a process, and the share of the descriptor table a new thread takes,
each one section (docs: operating system, "Calls of their own"):

* **`exit_group`** (`kernel/exit.c:1101-1139`, Linux v6.18.66) takes the signal lock and records
  the process's exit status, the low byte of its argument (reading K11), unless another thread
  recorded one first, whose status then wins (reading K16). The process ends at this section:
  the other threads die at their next signal check, so ending the run here is exact.
* **`exit`** (`kernel/exit.c:1091-1094`) ends the calling thread with the low byte of its
  argument. Its share of the descriptor table is dropped by a fully ordered decrement of the
  table's sharers (`exit_files`, `kernel/exit.c:980`; `put_files_struct`, `fs/file.c:506-516`).
  When that drops the last share Linux closes every descriptor; the process ends with its last
  thread then, and those closes are not modelled.
* **A thread's start** (`spawn`) takes a share of the table, a relaxed increment of its sharers
  (`copy_files`, `kernel/fork.c:1605-1606`), run by the instance when a thread starts another.

The table's sharers are drawn (`Word.drawn`): the lookup of a call on a descriptor reads them to
decide whether it may lend the description without a reference.
-/

namespace FVM.OS.Linux.Exit

variable {X P C : Type}

/-- **`exit_group`** with argument `status` (`kernel/exit.c:1101-1139`): under the signal lock,
the status already recorded, or the low byte of `status` recorded; the process ends with it. -/
def exit_group (status : Nat) : Spec X Unit P (Next C) where
  locks _ _ := [.signalLock]
  step _ _ _ s := match s.signals.exit with
    | some c => give s (.exitGroup c)
    | none =>
      give { s with signals := { s.signals with exit := some (status % 256) } }
        (.exitGroup (status % 256))

/-- The fully ordered decrement of the table's sharers a thread's end runs
(`fs/file.c:508`). -/
def leaveTable : Update :=
  { word := .tableSharers, ordering := .relaxed, fenced := true, function := .add (-1) }

/-- **`exit`** with argument `status` (`kernel/exit.c:1091-1094`): the thread's share of the
table dropped (`leaveTable`); the thread ends with the low byte of `status`. -/
def exit (status : Nat) : Spec X Unit P (Next C) where
  update _ _ _ := some leaveTable
  step _ _ _ s := give s (.exitThread (status % 256))

/-- **A thread's start**: the new thread's share of the table, a relaxed increment of its sharers
(`kernel/fork.c:1605-1606`). -/
def spawn : Spec X Unit P Unit where
  update _ _ _ := some
    { word := .tableSharers, ordering := .relaxed, fenced := false, function := .add 1 }
  step _ _ _ s := give s ()

/-- **`exit_group` fits**: the signal lock is a keyed word. -/
theorem exit_group_touchesOk (status : Nat) :
    (exit_group (X := X) (P := P) (C := C) status).TouchesOk := by
  refine ⟨fun _ _ w hw => ?_, fun _ _ _ u hu => by simp [exit_group] at hu,
    fun _ _ _ s p hp => ?_⟩
  · simp [exit_group] at hw; subst hw; rfl
  · simp only [exit_group] at hp
    split at hp <;> simp [give] at hp

/-- **`exit` fits**: the table's sharers are a drawn word. -/
theorem exit_touchesOk (status : Nat) : (exit (X := X) (P := P) (C := C) status).TouchesOk := by
  refine ⟨fun _ _ w hw => by simp [exit] at hw, fun _ _ _ u hu => ?_,
    fun _ _ _ _ p hp => by simp [exit, give] at hp⟩
  simp only [exit, Option.some.injEq] at hu
  subst hu
  rfl

/-- **A thread's start fits.** -/
theorem spawn_touchesOk : (spawn (X := X) (P := P)).TouchesOk := by
  refine ⟨fun _ _ w hw => by simp [spawn] at hw, fun _ _ _ u hu => ?_,
    fun _ _ _ _ p hp => by simp [spawn, give] at hp⟩
  simp only [spawn, Option.some.injEq] at hu
  subst hu
  rfl

end FVM.OS.Linux.Exit
