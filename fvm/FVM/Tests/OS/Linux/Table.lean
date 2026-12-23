import FVM.Tests.OS.Linux.Toy
import FVM.Libraries.OS.Laws

/-!
# Tests of the kernel's table

Whole calls named by their numbers and argument words (`Table.call`), run section by section on
the toy instance (`runCall`) through the table's sections (`Table.sectionOf`): the rows decode
their arguments at the kernel's types, a call on a descriptor goes through its lookup, and the
answers of the oracle reach the caller's memory, the events and the results.
-/

namespace FVM.Tests.OS.Linux

open FVM.OS FVM.OS.Linux FVM.OS.Linux.X86_64

/-- The call of number `n` with argument words `args`, the toy's pointers being addresses, run
from state `s`: what it does at its end, and the state after. -/
def runNumber (n : Nat) (args : List Nat) (s : State Toy) : Option (Next (Call Nat) × State Toy) :=
  (Table.call id n args).bind fun c => runCall Table.sectionOf 32 c s

/-- The result of the call of number `n` with argument words `args` from state `s`. -/
def resultOf (n : Nat) (args : List Nat) (s : State Toy) : Option (Next (Call Nat)) :=
  (runNumber n args s).map (·.1)

/-! ## The rows -/

#guard (Table.rows (P := Nat) id).length == 13
#guard (Table.call (P := Nat) id 999 []).isNone
#guard Table.call (P := Nat) id SystemCall.close [2 ^ 32 + 1] == some (.close (.table 1))
#guard Table.call (P := Nat) id SystemCall.lseek [0, 2 ^ 64 - 1, 1] ==
  some (.descriptor (.lookup 0 (.lseek (-1) 1)))
#guard Table.call (P := Nat) id SystemCall.clock_gettime [2 ^ 32 - 2, 8] ==
  some (.clock_gettime (-2) 8)
-- `newfstatat` with an empty path and `AT_EMPTY_PATH` alone; a null path skips the read.
#guard Table.call (P := Nat) id SystemCall.newfstatat [1, 0, 16, At.AT_EMPTY_PATH] ==
  some (.descriptor (.lookup 1 (.fstat 16)))
#guard Table.call (P := Nat) id SystemCall.newfstatat [1, 8, 16, At.AT_EMPTY_PATH] ==
  some (.emptyPath 1 8 16)
#guard (Table.call (P := Nat) id SystemCall.newfstatat [1, 8, 16, 0]).isNone
#guard (Table.call (P := Nat) id SystemCall.newfstatat
  [2 ^ 64 - 100, 0, 16, At.AT_EMPTY_PATH]).isNone

/-! ## Whole calls -/

-- `write(1, 0, 3)`, the stream taking every byte: the bytes as an event, the count returned.
#guard match runNumber SystemCall.write [1, 0, 3] (t0 [.number 3]) with
  | some (r, s) => r == .done (.value 3) && s.extension.events == [.output 1 [0, 0, 0]] &&
      s.extension.asked == [.output 1 3]
  | none => false

-- `read(0, 4, 8)`: the stream gives two bytes, written at address 4.
#guard match runNumber SystemCall.read [0, 4, 8] (t0 [.bytes [7, 9]]) with
  | some (r, s) => r == .done (.value 2) && (s.extension.memory.drop 4).take 3 == [7, 9, 0] &&
      s.extension.events == [.input 0 [7, 9]]
  | none => false

-- `close(1)`, then `write(1, 0, 3)`: `EBADF`, and the stream is never asked.
#guard match runNumber SystemCall.close [1] (t0 [.none]) with
  | some (r, s) => r == .done (.value 0) &&
      resultOf SystemCall.write [1, 0, 3] s == some (.fail ErrorNumber.EBADF) &&
      (s.descriptionAt 1).isNone && s.slotAt 1 == .free
  | none => false

-- `lseek(1, 0, SEEK_CUR)` on a stream without an offset: `ESPIPE`; origin 9: `EINVAL` first.
#guard resultOf SystemCall.lseek [1, 0, Seek.SEEK_CUR] (t0) == some (.fail ErrorNumber.ESPIPE)
#guard resultOf SystemCall.lseek [1, 0, 9] (t0) == some (.fail ErrorNumber.EINVAL)

-- `getpid`, `gettid`, `getppid`, `exit_group(0x1234)`, `exit(256)`.
#guard resultOf SystemCall.getpid [] (t0) == some (.done (.value 42))
#guard resultOf SystemCall.gettid [] (t0) == some (.done (.value 42))
#guard resultOf SystemCall.getppid [] (t0 [.number 7]) == some (.done (.value 7))
#guard resultOf SystemCall.exit_group [0x1234] (t0) == some (.exitGroup 0x34)
#guard resultOf SystemCall.exit [256] (t0) == some (.exitThread 0)

-- A call on a table that another thread shares takes a reference and drops it.
#guard match runNumber SystemCall.write [2, 0, 1] (shared (t0 [.number 1])) with
  | some (r, s) => r == .done (.value 1) && s.counterAt (.referenceCount 2) == 1 &&
      (s.extension.log.filter (·.2.isUpdate)).length == 2
  | none => false

end FVM.Tests.OS.Linux
