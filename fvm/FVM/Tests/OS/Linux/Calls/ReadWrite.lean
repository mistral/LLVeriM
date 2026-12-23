import FVM.Tests.OS.Linux.Toy
import FVM.Libraries.OS.Linux.Calls.Descriptor
import FVM.Libraries.OS.Linux.Calls.ReadWrite

/-!
# `read` and `write` through a descriptor, on the toy

Whole calls run on the toy instance (`runCall`): the lookup, the position test and lock where the
description has them, the operation and the put. The checks follow kernel reading K03: a count of
`0`, a count past the largest signed value, the cap `MAX_RW_COUNT`, a closed descriptor or one of
the wrong mode, a short output, a failure that emits nothing; the touches of a shared table and
of a regular file's position lock; and a lookup between a last put and its release, whose
increment takes a reference from none, so that the release fails and the re-check's own release
forgets the description.
-/

namespace FVM.Tests.OS.Linux.ReadWriteCalls

open FVM.OS FVM.OS.Linux FVM.OS.Linux.Descriptor FVM.OS.Linux.X86_64 FVM.Tests.OS.Linux

/-- `read` and `write` as operations on a description: `true` reads, `false` writes; then the
buffer's address and the count. -/
def readWriteOps : Operation Toy Nat (Bool × Nat × Nat) where
  positioned _ := true
  body op d := if op.1 then ReadWrite.read op.2.1 op.2.2 d else ReadWrite.write op.2.1 op.2.2 d

/-- A `read` of `count` bytes from descriptor `k` into address `buf`. -/
def readCall (k buf count : Nat) (s : State Toy) :
    Option (Next (Phase (Bool × Nat × Nat)) × State Toy) :=
  runCall (sectionOf readWriteOps) 12 (.lookup k (true, buf, count)) s

/-- A `write` of `count` bytes to descriptor `k` from address `buf`. -/
def writeCall (k buf count : Nat) (s : State Toy) :
    Option (Next (Phase (Bool × Nat × Nat)) × State Toy) :=
  runCall (sectionOf readWriteOps) 12 (.lookup k (false, buf, count)) s

/-- The state `s` with the caller's memory `m`. -/
def withMemory (s : State Toy) (m : List UInt8) : State Toy :=
  { s with extension := { s.extension with memory := m } }

/-- The call failed with error number `n`, having asked nothing and emitted nothing. -/
def failedQuietly (n : Nat) : Option (Next (Phase (Bool × Nat × Nat)) × State Toy) → Bool
  | some (r, s) => r == Next.fail n && s.extension.asked == [] && s.extension.events == []
  | none => false

/-! ## Outside streams -/

-- Three bytes read from descriptor 0: copied out, an input event, the table unshared so only
-- the two reads of the lookup.
#guard match readCall 0 8 3 (t0 [.bytes [7, 8, 9]]) with
  | some (r, s) => r == .done (.value 3) && (s.extension.memory.drop 8).take 3 == [7, 8, 9] &&
      s.extension.events == [.input 0 [7, 8, 9]] && s.extension.asked == [.input 0 3] &&
      s.extension.log == [(.tableSharers, .peek .acquire), (.slot 0, .peek .relaxed)]
  | none => false

-- More bytes than asked are cut to the count; fewer are a short read.
#guard match readCall 0 8 3 (t0 [.bytes [1, 2, 3, 4, 5]]) with
  | some (r, s) => r == .done (.value 3) && s.extension.events == [.input 0 [1, 2, 3]]
  | none => false
#guard match readCall 0 8 3 (t0 [.bytes [1]]) with
  | some (r, _) => r == .done (.value 1)
  | none => false

-- A failure answered by the environment: no byte, no event.
#guard match readCall 0 8 3 (t0 [.fail ⟨ErrorNumber.EINTR⟩]) with
  | some (r, s) => r == Next.fail ErrorNumber.EINTR && s.extension.events == [] &&
      s.extension.memory == List.replicate 64 0
  | none => false

-- The wrong mode and a closed descriptor fail with `EBADF` before asking.
#guard failedQuietly ErrorNumber.EBADF (readCall 1 8 3 (t0 [.bytes [1]]))
#guard failedQuietly ErrorNumber.EBADF (readCall 7 8 3 (t0 [.bytes [1]]))
#guard failedQuietly ErrorNumber.EBADF (writeCall 0 0 3 (t0 [.number 3]))

-- A count of 0 moves nothing and asks nothing; a count past the largest signed value is
-- `EFAULT`; the largest one asks for `MAX_RW_COUNT` bytes.
#guard match readCall 0 8 0 (t0 [.bytes [1]]) with
  | some (r, s) => r == .done (.value 0) && s.extension.asked == []
  | none => false
#guard failedQuietly ErrorNumber.EFAULT (readCall 0 8 (2 ^ 63) (t0 [.bytes [1]]))
#guard match readCall 0 8 (2 ^ 63 - 1) (t0 [.bytes []]) with
  | some (r, s) => r == .done (.value 0) && s.extension.asked == [.input 0 MAX_RW_COUNT]
  | none => false

-- A write of four bytes that the stream takes two of: the two as an output event.
#guard match writeCall 1 0 4 (withMemory (t0 [.number 2]) [104, 105, 33, 10]) with
  | some (r, s) => r == .done (.value 2) && s.extension.events == [.output 1 [104, 105]] &&
      s.extension.asked == [.output 1 4]
  | none => false

-- A count the stream answers above the count is cut; a failed write emits nothing.
#guard match writeCall 1 0 4 (withMemory (t0 [.number 9]) [104, 105, 33, 10]) with
  | some (r, s) => r == .done (.value 4) && s.extension.events == [.output 1 [104, 105, 33, 10]]
  | none => false
#guard match writeCall 1 0 4
    (withMemory (t0 [.fail ⟨ErrorNumber.EPIPE⟩]) [104, 105, 33, 10]) with
  | some (r, s) => r == Next.fail ErrorNumber.EPIPE && s.extension.events == []
  | none => false

-- On a shared table: a reference taken and checked, then dropped; no position lock on a stream.
#guard match readCall 0 8 1 (shared (t0 [.bytes [5]])) with
  | some (r, s) => r == .done (.value 1) && s.counterAt (.referenceCount 0) == 1 &&
      s.extension.log ==
        [(.tableSharers, .peek .acquire), (.slot 0, .peek .relaxed),
          (.referenceCount 0, .update .relaxed true), (.slot 0, .peek .relaxed),
          (.referenceCount 0, .update .relaxed true)]
  | none => false

/-! ## The lookup between a last put and its release -/

/-- A one-byte `write` to descriptor `1`, as an operation. -/
def writeOne : Bool × Nat × Nat := (false, 8, 1)

-- An increment that reads no reference, `0`, takes one and goes on to the re-check, as Linux's
-- `file_ref_get` does; one that reads a dead count keeps its increment and starts again.
#guard match runSection (Descriptor.lookup readWriteOps 1 writeOne)
    (shared ((t0).setCounter (.referenceCount 1) 0)) with
  | some (some r, s) => r == .step (.recheck 1 1 writeOne) && s.counterAt (.referenceCount 1) == 1
  | _ => false
#guard match runSection (Descriptor.lookup readWriteOps 1 writeOne)
    (shared ((t0).setCounter (.referenceCount 1) deadCount)) with
  | some (some r, s) => r == .step (.lookup 1 writeOne) &&
      s.counterAt (.referenceCount 1) == deadCount + 1
  | _ => false

-- The whole window: a `close` has freed slot 1 and dropped the last reference, and the lookup
-- read the slot before the store that freed it (the slot is freed here after the lookup). The
-- lookup's reference makes the close's release fail, which keeps the description; the re-check
-- reads the freed slot and drops that reference, the last, by a release of its own, which
-- forgets the description; the lookup then fails with `EBADF`. A lookup that started again
-- without dropping its reference would leave the description with a count of one, for good.
#guard match runSection (Descriptor.lookup readWriteOps 1 writeOne)
    (shared ((t0).setCounter (.referenceCount 1) 0)) with
  | some (some (.step c), s₁) =>
    match runSection (Descriptor.release 1 (Next.done (.value 0) : Next Unit)) s₁ with
    | some (some _, s₂) => s₂.descriptionAt 1 != none &&
        (match runCall (sectionOf readWriteOps) 12 c (s₂.freeSlot 1) with
          | some (r, s₃) => r == Next.fail ErrorNumber.EBADF && s₃.descriptionAt 1 == none &&
              s₃.counterAt (.referenceCount 1) == deadCount
          | none => false)
    | _ => false
  | _ => false

/-! ## Regular files, directories and pipes -/

/-- A start with descriptor `3` on description `e`, its id `0`. -/
def startedOn (e : Description) (answers : List Answer) : State Toy :=
  startedWith [(3, e)] answers

/-- Regular file `9`, read and written, at offset `0`. -/
def file9 : Description := { target := .file 9, mode := .readWrite, offset := some 0 }

-- A read of a regular file asks at its offset and moves it; the position test reads the
-- reference count, one, so no lock.
#guard match readCall 3 8 4 (startedOn file9 [.bytes [1, 2], .bytes [3]]) with
  | some (r, s) => r == .done (.value 2) && s.extension.asked == [.fileRead 9 0 4] &&
      s.extension.events == [] && (s.descriptionAt 0).bind (·.offset) == some 2 &&
      s.extension.log == [(.tableSharers, .peek .acquire), (.slot 3, .peek .relaxed),
        (.referenceCount 0, .peek .relaxed)] &&
      match readCall 3 8 4 s with
      | some (r', s') => r' == .done (.value 1) &&
          s'.extension.asked == [.fileRead 9 0 4, .fileRead 9 2 4]
      | none => false
  | none => false

-- On a shared table the reference makes the count two, so the read takes the position lock.
#guard match readCall 3 8 4 (shared (startedOn file9 [.bytes [1, 2]])) with
  | some (r, s) => r == .done (.value 2) && s.counterAt (.referenceCount 0) == 1 &&
      s.extension.log ==
        [(.tableSharers, .peek .acquire), (.slot 3, .peek .relaxed),
          (.referenceCount 0, .update .relaxed true), (.slot 3, .peek .relaxed),
          (.referenceCount 0, .peek .relaxed), (.offsetLock 0, .lock), (.offsetLock 0, .lock),
          (.referenceCount 0, .update .relaxed true)]
  | none => false

-- A write of a regular file asks at its offset and moves it, with no event.
#guard match writeCall 3 0 3 (withMemory (startedOn file9 [.number 3]) [1, 2, 3]) with
  | some (r, s) => r == .done (.value 3) && s.extension.asked == [.fileWrite 9 0 3] &&
      s.extension.events == [] && (s.descriptionAt 0).bind (·.offset) == some 3
  | none => false

-- The offset plus the count past the largest signed value: `EINVAL`.
#guard failedQuietly ErrorNumber.EINVAL
  (readCall 3 8 20 (startedOn { file9 with offset := some (2 ^ 63 - 10) } [.bytes [1]]))

-- A directory: `EISDIR`, under the position lock a directory always takes.
#guard match readCall 3 8 4
    (startedOn { target := .directory 4, mode := .read, offset := some 0 } []) with
  | some (r, s) => r == Next.fail ErrorNumber.EISDIR && s.extension.asked == [] &&
      s.extension.log.contains (.offsetLock 0, .lock)
  | none => false

-- Not modelled yet: a regular file opened to append, a pipe.
#guard match writeCall 3 0 3 (startedOn { file9 with append := true } [.number 3]) with
  | some (r, _) => r == .unsupported
  | none => false
#guard match readCall 3 8 3 (startedOn { target := .pipeRead 0, mode := .read } []) with
  | some (r, _) => r == .unsupported
  | none => false

end FVM.Tests.OS.Linux.ReadWriteCalls
