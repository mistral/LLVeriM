import FVM.Libraries.OS.Linux.X86_64

/-!
# Tests of `FVM.Libraries.OS.Linux.X86_64`

The tables against the named constants and against themselves: each number once, each named
constant equal to its table entry; the two layouts cover their records; `Layout.encode` puts a
field's bytes at its offset, least significant first; `MAX_RW_COUNT` is `INT_MAX & PAGE_MASK`.
Whether the numbers are Linux's is the validation's question (`FVM.Validations.OS`).
-/

namespace FVM.Tests.OS.Linux.X86_64

open FVM.OS.Linux.X86_64

/-- Whether `xs` has no element twice. -/
def nodup {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodup xs

/-! ## System-call numbers -/

#guard nodup (SystemCall.all.map (·.1))
#guard nodup (SystemCall.all.map (·.2))
#guard SystemCall.all.length == 13
#guard SystemCall.all.lookup "read" == some 0
#guard SystemCall.all.lookup "gettid" == some SystemCall.gettid
#guard SystemCall.all.lookup "clock_gettime" == some 228
#guard SystemCall.all.lookup "exit_group" == some 231
#guard SystemCall.all.lookup "getrandom" == some 318
#guard SystemCall.all.lookup "rt_sigaction" == none

/-! ## Error numbers -/

/-- The named error numbers, each with its name. -/
def namedErrors : List (String × Nat) :=
  [("EINTR", ErrorNumber.EINTR), ("EIO", ErrorNumber.EIO), ("EBADF", ErrorNumber.EBADF),
   ("EAGAIN", ErrorNumber.EAGAIN), ("EFAULT", ErrorNumber.EFAULT),
   ("ENODEV", ErrorNumber.ENODEV), ("EINVAL", ErrorNumber.EINVAL),
   ("ENOSPC", ErrorNumber.ENOSPC), ("ESPIPE", ErrorNumber.ESPIPE), ("EPIPE", ErrorNumber.EPIPE),
   ("ENOSYS", ErrorNumber.ENOSYS)]

#guard namedErrors.all fun (n, v) => ErrorNumber.all.lookup n == some v
#guard ErrorNumber.all.length == 131
#guard nodup (ErrorNumber.all.map (·.1))
-- Increasing, so each number once, from 1 to 133, with 41 and 58 missing.
#guard (ErrorNumber.all.map (·.2)) == ((List.range 134).filter (· ∉ [0, 41, 58]))
#guard ErrorNumber.all.all (·.2 ≤ ErrorNumber.MAX_ERRNO)
#guard ErrorNumber.all.lookup "EWOULDBLOCK" == none

/-! ## Named argument values -/

#guard Clock.CLOCK_AUX == Clock.MAX_CLOCKS
#guard Clock.CLOCK_AUX + Clock.MAX_AUX_CLOCKS - 1 == 23
#guard [Seek.SEEK_SET, Seek.SEEK_CUR, Seek.SEEK_END, Seek.SEEK_DATA, Seek.SEEK_HOLE] ==
  List.range 5
#guard GetRandom.GRND_NONBLOCK ||| GetRandom.GRND_RANDOM ||| GetRandom.GRND_INSECURE == 7

/-- The file types. -/
def fileTypes : List Nat :=
  [FileType.S_IFSOCK, FileType.S_IFLNK, FileType.S_IFREG, FileType.S_IFBLK, FileType.S_IFDIR,
   FileType.S_IFCHR, FileType.S_IFIFO]

#guard nodup fileTypes
#guard fileTypes.all fun t => t &&& FileType.S_IFMT == t && t != 0
#guard (FileType.S_IFREG ||| 0o644) &&& FileType.S_IFMT == FileType.S_IFREG

/-! ## Layouts -/

#guard stat.covers
#guard timespec.covers
#guard stat.size == 144 && timespec.size == 16
#guard stat.field? "st_mode" == some ⟨"st_mode", 24, 4⟩
#guard stat.field? "st_size" == some ⟨"st_size", 48, 8⟩
#guard stat.field? "st_atim" == none
-- A gap, an overlap or a short last field is caught.
#guard !({ stat with size := 152 } : Layout).covers
#guard !(⟨16, [⟨"a", 0, 8⟩, ⟨"b", 4, 8⟩]⟩ : Layout).covers
#guard !(⟨16, [⟨"a", 0, 8⟩, ⟨"b", 12, 4⟩]⟩ : Layout).covers

#guard Layout.bytesLittleEndian 4 0x81a4 == [0xa4, 0x81, 0, 0]
#guard Layout.bytesLittleEndian 2 0x12345 == [0x45, 0x23]
#guard (stat.encode fun _ => 0).length == 144
-- `st_mode` of a regular file with mode 0644 lands at offset 24, least significant byte first.
#guard ((stat.encode fun n => if n == "st_mode" then FileType.S_IFREG ||| 0o644 else 0).drop 24
  |>.take 4) == [0xa4, 0x81, 0, 0]
#guard (timespec.encode fun n => if n == "tv_sec" then 1 else 999999999) ==
  [1, 0, 0, 0, 0, 0, 0, 0, 0xff, 0xc9, 0x9a, 0x3b, 0, 0, 0, 0]

/-! ## `MAX_RW_COUNT` -/

-- `INT_MAX & PAGE_MASK` with 4096-byte pages.
#guard MAX_RW_COUNT == (2 ^ 31 - 1) - (2 ^ 31 - 1) % 4096
#guard MAX_RW_COUNT == 2147479552

end FVM.Tests.OS.Linux.X86_64
