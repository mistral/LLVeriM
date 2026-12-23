import FVM.Tests.OS.Linux.Toy
import FVM.Libraries.OS.Linux.Calls.Close

/-!
# Tests of `FVM.Libraries.OS.Linux.Calls.Close`

`close` run on the toy instance: the table section frees the slot and stores it empty, the flush
drops the last reference by one exchange and the description is forgotten; a second `close` of
the descriptor fails with `EBADF` (reading K01); a failed flush is the result, the slot freed all
the same; a description with another reference keeps it; the put and the release of a last
reference; and the sections' touches fit their words.
-/

namespace FVM.Tests.OS.Linux

open FVM.OS FVM.OS.Linux FVM.OS.Linux.X86_64 FVM.Memory.WeakModels

/-- A `close` of descriptor `k` from state `s`: what it does at the end, and the state after. -/
def closeOn (k : Nat) (s : State Toy) : Option (Next Close.Phase × State Toy) :=
  runCall Close.sectionOf 8 (.table k) s

-- `close(1)` on the start: the slot freed and stored empty under the table's lock, the stream's
-- flush asked, the one reference exchanged for dead, the description forgotten.
#guard match closeOn 1 (t0) with
  | some (r, s) =>
    r == .done (.value 0) && s.slotAt 1 == .free && s.descriptionAt 1 == none &&
    s.counterAt (.referenceCount 1) == deadCount &&
    s.extension.log == [(.tableLock, .lock), (.slot 1, .peek .relaxed), (.slot 1, .put .relaxed),
      (.tableLock, .lock), (.referenceCount 1, .peek .relaxed),
      (.referenceCount 1, .update .relaxed true)] &&
    s.extension.asked == [.close 1] && s.version (.slot 1) == 1 &&
    s.version .tableLock == 1 && s.descriptionAt 2 != none
  | none => false

-- A second `close(1)` fails with `EBADF`, under the table's lock alone (K01).
#guard match closeOn 1 (t0) with
  | some (_, s) =>
    match closeOn 1 { s with extension := { s.extension with log := [] } } with
    | some (r, s') => r == Next.fail ErrorNumber.EBADF &&
        s'.extension.log == [(.tableLock, .lock), (.slot 1, .peek .relaxed), (.tableLock, .lock)]
    | none => false
  | none => false

-- A descriptor never opened fails with `EBADF`.
#guard (closeOn 7 (t0)).map (·.1) == some (Next.fail ErrorNumber.EBADF)

-- A failed flush is the result; the slot is freed and the description forgotten all the same.
#guard match closeOn 2 (t0 [.fail ⟨ErrorNumber.EIO⟩]) with
  | some (r, s) => r == .done (.error ⟨ErrorNumber.EIO⟩) && s.slotAt 2 == .free &&
      s.descriptionAt 2 == none
  | none => false

-- A description with another reference, on a shared table: the flush reads two and decrements;
-- the description stays, with one reference.
#guard match closeOn 1 (shared ((t0).setCounter (.referenceCount 1) 2)) with
  | some (r, s) => r == .done (.value 0) && s.slotAt 1 == .free && s.descriptionAt 1 != none &&
      s.counterAt (.referenceCount 1) == 1 &&
      s.extension.log.getLast? == some (.referenceCount 1, .update .relaxed true)
  | none => false

-- A regular file asks the environment nothing at its flush.
#guard match closeOn 3 (startedWith (standardDescriptors ++
    [(3, { target := .file 9, mode := .read, offset := some 0 })])) with
  | some (r, s) => r == .done (.value 0) && s.extension.asked == [] &&
      s.descriptionAt 3 == none
  | none => false

-- The put of a last reference goes on with the release, which marks it dead and forgets it.
#guard match runCall Close.sectionOf 4 (.put 1 (.value 0)) (t0) with
  | some (r, s) => r == .done (.value 0) && s.descriptionAt 1 == none &&
      s.counterAt (.referenceCount 1) == deadCount &&
      s.extension.log == [(.referenceCount 1, .update .relaxed true),
        (.referenceCount 1, .update .release false)]
  | none => false

-- A release that finds a reference taken meanwhile fails and keeps the description.
#guard match runCall Close.sectionOf 4 (.release 1 (.value 0)) (t0) with
  | some (r, s) => r == .done (.value 0) && s.descriptionAt 1 != none &&
      s.counterAt (.referenceCount 1) == 1
  | none => false

/-- Every section of a `close` fits its words. -/
example (c : Close.Phase) : (Close.sectionOf (X := Toy) (P := Nat) c).TouchesOk :=
  Close.sectionOf_touchesOk c

end FVM.Tests.OS.Linux
