import FVM.Tests.OS.Linux.Toy
import FVM.Libraries.OS.Linux.Calls.Descriptor
import FVM.Libraries.OS.Linux.Calls.Offset

/-!
# `lseek` through a descriptor, on the toy

Whole `lseek` calls run on the toy instance (`runCall`). The checks follow kernel reading K04: a
negative result and one past the largest offset fail with `EINVAL` and leave the offset; past the
end is allowed; an unknown origin is `EINVAL` before a description that cannot seek is `ESPIPE`;
`SEEK_END` asks for the size; and a `SEEK_CUR` that moves the offset of a description without a
position lock takes its flags lock.
-/

namespace FVM.Tests.OS.Linux.OffsetCalls

open FVM.OS FVM.OS.Linux FVM.OS.Linux.Descriptor FVM.OS.Linux.X86_64 FVM.Tests.OS.Linux

/-- `lseek` as an operation on a description: the offset and the origin. -/
def seekOps : Operation Toy Nat (Int × Nat) where
  positioned _ := true
  body op d := Offset.lseek op.1 op.2 d

/-- A `lseek` of descriptor `k` by `offset` from `whence`. -/
def seekCall (k : Nat) (offset : Int) (whence : Nat) (s : State Toy) :
    Option (Next (Phase (Int × Nat)) × State Toy) :=
  runCall (sectionOf seekOps) 12 (.lookup k (offset, whence)) s

/-- Description `0`'s offset. -/
def offsetOf (s : State Toy) : Option Nat := (s.descriptionAt 0).bind (·.offset)

/-- A start with descriptor `3` on regular file `9` at offset `o`. -/
def fileAt (o : Nat) (answers : List Answer := []) : State Toy :=
  startedWith [(3, { target := .file 9, mode := .read, offset := some o })] answers

/-- A start with descriptor `3` on outside stream `7`, which can seek, at offset `10`. -/
def seekableStream : State Toy :=
  startedWith [(3, { target := .stream 7, mode := .read, offset := some 10 })]

/-- The call returned `r` and left description `0` at offset `o`. -/
def gives (r : Next (Phase (Int × Nat))) (o : Option Nat) :
    Option (Next (Phase (Int × Nat)) × State Toy) → Bool
  | some (r', s) => r' == r && offsetOf s == o
  | none => false

/-- A metadata answer with size `n`. -/
def sized (n : Nat) : Stat :=
  { dev := 1, ino := 2, mode := FileType.S_IFREG, nlink := 1, uid := 0, gid := 0, rdev := 0,
    size := n, blksize := 4096, blocks := 0, atime := 0, mtime := 0, ctime := 0 }

/-! ## A regular file at offset 10 -/

#guard gives (.done (.value 5)) (some 5) (seekCall 3 5 Seek.SEEK_SET (fileAt 10))
#guard gives (.done (.value 7)) (some 7) (seekCall 3 (-3) Seek.SEEK_CUR (fileAt 10))
-- Past the end is allowed.
#guard gives (.done (.value 1000)) (some 1000) (seekCall 3 1000 Seek.SEEK_SET (fileAt 10))
-- A negative result, or one past the largest offset: `EINVAL`, the offset unchanged.
#guard gives (Next.fail ErrorNumber.EINVAL) (some 10) (seekCall 3 (-1) Seek.SEEK_SET (fileAt 10))
#guard gives (Next.fail ErrorNumber.EINVAL) (some 10) (seekCall 3 (-11) Seek.SEEK_CUR (fileAt 10))
#guard gives (Next.fail ErrorNumber.EINVAL) (some 10)
  (seekCall 3 (2 ^ 63) Seek.SEEK_SET (fileAt 10))
-- From the end: the size the environment answers.
#guard match seekCall 3 (-10) Seek.SEEK_END (fileAt 10 [.stat (sized 100)]) with
  | some (r, s) => r == .done (.value 90) && offsetOf s == some 90 &&
      s.extension.asked == [.stat (.file 9)]
  | none => false
#guard gives (Next.fail ErrorNumber.EIO) (some 10)
  (seekCall 3 0 Seek.SEEK_END (fileAt 10 [.fail ⟨ErrorNumber.EIO⟩]))
-- `SEEK_DATA` and `SEEK_HOLE` on a file that can seek are not modelled.
#guard gives .unsupported (some 10) (seekCall 3 0 Seek.SEEK_DATA (fileAt 10))
#guard gives .unsupported (some 10) (seekCall 3 0 Seek.SEEK_HOLE (fileAt 10))
-- A regular file has a position lock, so a `SEEK_CUR` takes no flags lock.
#guard match seekCall 3 2 Seek.SEEK_CUR (fileAt 10) with
  | some (_, s) => !s.extension.log.contains (.flagsLock 0, .lock) &&
      s.extension.log.contains (.referenceCount 0, .peek .relaxed)
  | none => false

/-! ## Streams -/

-- Descriptor 0 cannot seek: `ESPIPE`, for `SEEK_DATA` and `SEEK_HOLE` too; an unknown origin is
-- `EINVAL` first.
#guard gives (Next.fail ErrorNumber.ESPIPE) none (seekCall 0 0 Seek.SEEK_CUR (t0))
#guard gives (Next.fail ErrorNumber.ESPIPE) none (seekCall 0 0 Seek.SEEK_DATA (t0))
#guard gives (Next.fail ErrorNumber.ESPIPE) none (seekCall 0 0 Seek.SEEK_HOLE (t0))
#guard gives (Next.fail ErrorNumber.EINVAL) none (seekCall 0 0 9 (t0))
#guard gives (Next.fail ErrorNumber.EBADF) none (seekCall 7 0 Seek.SEEK_SET (t0))

-- A stream that can seek has no position lock: a `SEEK_CUR` by 2 takes the flags lock, one by
-- 0 and a `SEEK_SET` do not.
#guard match seekCall 3 2 Seek.SEEK_CUR seekableStream with
  | some (r, s) => r == .done (.value 12) &&
      s.extension.log == [(.tableSharers, .peek .acquire), (.slot 3, .peek .relaxed),
        (.flagsLock 0, .lock), (.flagsLock 0, .lock)]
  | none => false
#guard match seekCall 3 0 Seek.SEEK_CUR seekableStream with
  | some (r, s) => r == .done (.value 10) && !s.extension.log.contains (.flagsLock 0, .lock)
  | none => false
#guard match seekCall 3 4 Seek.SEEK_SET seekableStream with
  | some (r, s) => r == .done (.value 4) && !s.extension.log.contains (.flagsLock 0, .lock)
  | none => false

end FVM.Tests.OS.Linux.OffsetCalls
