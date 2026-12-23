import FVM.Libraries.OS.Linux.Calls.Descriptor
import FVM.Libraries.OS.Linux.Calls.ReadWrite

/-!
# `lseek` on a description

Provisional: a release may change it without an alias (CONTRIBUTING, "Stability tiers").

The operation of `lseek` on the open file description a descriptor names, one kernel critical
section inside the descriptor's lookup, position lock and put (`Descriptor.sectionOf`) (docs:
operating system, "Descriptors"). It follows `ksys_lseek` and the generic seek of Linux v6.18.66
(`fs/read_write.c:55-69, :102-140, :159-185, :387-416`), as kernel reading K04 reads them:

* **The origin first**: an origin above `SEEK_HOLE` fails with `EINVAL`, before the kernel asks
  whether the description can seek; one that cannot, a description without an offset, fails with
  `ESPIPE`, for `SEEK_DATA` and `SEEK_HOLE` too.
* **The new offset** is the given offset from the start (`SEEK_SET`), from the current offset
  (`SEEK_CUR`), or from the end (`SEEK_END`), the size being the environment's answer
  (`Ask.stat`). A negative result, or one past the largest offset, fails with `EINVAL` and leaves
  the offset; a result past the end is allowed. `SEEK_DATA` and `SEEK_HOLE` on a description that
  can seek are not modelled.
* **The flags lock**: a `SEEK_CUR` that moves the offset of a description without a position
  lock takes the description's flags lock (`Word.flagsLock`), which orders it against other such
  seeks (`fs/read_write.c:168-183`, `fs/file.c:1211-1227`); a description with a position lock is
  ordered by that lock (`Descriptor.position`).
-/

namespace FVM.OS.Linux.Offset

open X86_64 ReadWrite

variable {X P : Type}

/-- **Whether a `lseek` takes the flags lock** of description `e`: a `SEEK_CUR` by a nonzero
offset, on a description that can seek and has no position lock (`file_seek_cur_needs_f_lock`,
`fs/file.c:1211-1227`). A `SEEK_CUR` by `0` reads the offset without the lock
(`fs/read_write.c:108-118`). -/
def takesFlagsLock (offset : Int) (whence : Nat) (e : Description) : Bool :=
  whence == Seek.SEEK_CUR && offset != 0 && e.offset.isSome &&
    !Descriptor.atomicPosition e.target

/-- **The offset of description `d` moved to `target`**, if it is one an offset may be
(`vfs_setpos_cookie`, `fs/read_write.c:55-69`): `EINVAL` and the offset unchanged otherwise. -/
def moveTo (s : State X) (d : Nat) (e : Description) (target : Int) :
    State X × Outcome P (Option Result) :=
  if target < 0 ∨ (largestSigned : Int) < target then give s (fails ErrorNumber.EINVAL)
  else give (s.setDescription d { e with offset := some target.toNat }) (some (.value target.toNat))

/-- **The `lseek` by `offset` from `whence`** of description `d` (`ksys_lseek`,
`fs/read_write.c:395-416`): the new offset, from the start, the current offset or the end, the
end being the size the environment answers. -/
def lseek (offset : Int) (whence : Nat) (d : Nat) : Spec X Unit P (Option Result) where
  locks _ s := match s.descriptionAt d with
    | some e => if takesFlagsLock offset whence e then [.flagsLock d] else []
    | none => []
  ask _ s _ := match s.descriptionAt d with
    | some e => if whence = Seek.SEEK_END ∧ e.offset.isSome then .stat e.target else .none
    | none => .none
  step _ ans _ s :=
    match s.descriptionAt d with
    | none => give s (fails ErrorNumber.EBADF)
    | some e =>
      if Seek.SEEK_HOLE < whence then give s (fails ErrorNumber.EINVAL)
      else match e.offset with
        | none => give s (fails ErrorNumber.ESPIPE)
        | some o =>
          if whence = Seek.SEEK_SET then moveTo s d e offset
          else if whence = Seek.SEEK_CUR then moveTo s d e (o + offset)
          else if whence = Seek.SEEK_END then
            match ans with
            | .stat st => moveTo s d e (st.size + offset)
            | .fail err => give s (some (.error err))
            | _ => give s none
          else give s none

theorem lseek_puts (offset : Int) (whence d : Nat) (ans : Answer) (seen : Seen) (s : State X) :
    ((lseek (P := P) offset whence d).step () ans seen s).2.puts = [] := by
  simp only [lseek, moveTo]
  repeat' split
  all_goals rfl

/-- **`lseek`'s touches fit**: its one lock, the flags lock, is a keyed word. -/
theorem lseek_touchesOk (offset : Int) (whence d : Nat) :
    (lseek (X := X) (P := P) offset whence d).TouchesOk := by
  refine ⟨fun _ s w hw => ?_, fun _ _ _ u hu => ?_, fun a ans seen s p hp => ?_⟩
  rotate_left
  · cases hu
  · cases a
    simp [lseek_puts] at hp
  simp only [lseek] at hw
  split at hw
  · split at hw
    · simp at hw; subst hw; rfl
    · simp at hw
  · simp at hw

end FVM.OS.Linux.Offset
