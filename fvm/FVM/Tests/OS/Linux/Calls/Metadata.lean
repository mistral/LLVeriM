import FVM.Tests.OS.Linux.Calls.ReadWrite
import FVM.Libraries.OS.Linux.Calls.Metadata

/-!
# `fstat` through a descriptor, and the empty path, on the toy

Whole `fstat` calls run on the toy instance (`runCall`). The checks follow kernel reading K14: the
whole `stat` record written, 144 bytes, its padding zero; the type bits of `st_mode` the library's
for a regular file and the environment's for an outside stream; no position test; a failure that
writes nothing; and the first byte of `newfstatat`'s path.
-/

namespace FVM.Tests.OS.Linux.MetadataCalls

open FVM.OS FVM.OS.Linux FVM.OS.Linux.Descriptor FVM.OS.Linux.X86_64 FVM.Tests.OS.Linux
open FVM.Tests.OS.Linux.ReadWriteCalls (withMemory startedOn file9)

/-- `fstat` as an operation on a description: the buffer's address. It does not move the
offset. -/
def statOps : Operation Toy Nat Nat where
  positioned _ := false
  body buf d := Metadata.fstat buf d

/-- An `fstat` of descriptor `k` into address `buf`. -/
def statCall (k buf : Nat) (s : State Toy) : Option (Next (Phase Nat) × State Toy) :=
  runCall (sectionOf statOps) 12 (.lookup k buf) s

/-- Metadata of a character device, mode `0o20644`, its times in nanoseconds. -/
def device : Stat :=
  { dev := 2049, ino := 77, mode := 0o20644, nlink := 1, uid := 1000, gid := 100, rdev := 0x501,
    size := 100, blksize := 4096, blocks := 8, atime := 1700000000123456789, mtime := 5,
    ctime := 2000000001 }

/-- The bytes `n` to `n + k` of the toy's memory. -/
def bytesAt (s : State Toy) (n k : Nat) : List UInt8 := (s.extension.memory.drop n).take k

#guard stat.covers && (Metadata.recordOf none device).length == 144

-- A regular file: 144 bytes written, `st_mode`'s type bits `S_IFREG` (`0o100644`), the times
-- split, the padding zero; no position test, since `fstat` does not move the offset.
#guard match statCall 3 0 (startedOn file9 [.stat device]) with
  | some (r, s) => r == .done (.value 0) && s.extension.memory.length == 144 &&
      bytesAt s 0 144 == Metadata.recordOf (some FileType.S_IFREG) device &&
      bytesAt s 24 4 == [0xA4, 0x81, 0, 0] && bytesAt s 36 4 == [0, 0, 0, 0] &&
      bytesAt s 72 8 == Layout.bytesLittleEndian 8 1700000000 &&
      bytesAt s 80 8 == Layout.bytesLittleEndian 8 123456789 &&
      bytesAt s 120 24 == List.replicate 24 0 &&
      s.extension.asked == [.stat (.file 9)] &&
      s.extension.log == [(.tableSharers, .peek .acquire), (.slot 3, .peek .relaxed)]
  | none => false

-- An outside stream: the type bits as the environment answers them (`0o20644`).
#guard match statCall 1 0 (t0 [.stat device]) with
  | some (r, s) => r == .done (.value 0) && bytesAt s 24 4 == [0xA4, 0x21, 0, 0] &&
      s.extension.asked == [.stat (.stream 1)]
  | none => false

-- A failure writes nothing; a closed descriptor is `EBADF`.
#guard match statCall 1 0 (t0 [.fail ⟨ErrorNumber.EIO⟩]) with
  | some (r, s) => r == Next.fail ErrorNumber.EIO && s.extension.memory == List.replicate 64 0
  | none => false
#guard match statCall 7 0 (t0 [.stat device]) with
  | some (r, s) => r == Next.fail ErrorNumber.EBADF && s.extension.asked == []
  | none => false

-- On a shared table: the reference taken, checked and dropped, still no position test.
#guard match statCall 3 0 (shared (startedOn file9 [.stat device])) with
  | some (r, s) => r == .done (.value 0) &&
      !s.extension.log.contains (.referenceCount 0, .peek .relaxed) &&
      s.extension.log.length == 5
  | none => false

-- `newfstatat`'s path: empty when its first byte is 0.
#guard (runSection (Metadata.emptyPath 0) (withMemory (t0) [0, 1])).map (·.1) == some (some true)
#guard (runSection (Metadata.emptyPath 1) (withMemory (t0) [0, 47])).map (·.1) ==
  some (some false)

end FVM.Tests.OS.Linux.MetadataCalls
