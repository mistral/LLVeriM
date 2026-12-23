import FVM.Libraries.OS.Linux.X86_64
import FVM.Validations.OS.Recorded

/-!
# The x86-64 constants and the kernel readings against a running kernel

Checks `FVM.Validations.OS.Recorded`, the native probe's output, against the library:
* the system-call numbers and the error numbers that the system's headers and library give, against
  `SystemCall.all` and `ErrorNumber.all`, both ways;
* the layouts, by what the kernel wrote: `fstat` writes `stat.size` bytes, with the file's type at
  `st_mode`'s offset, its size at `st_size`'s, the padding zeroed; `clock_gettime` writes
  `timespec.size` bytes;
* `MAX_RW_COUNT`, as the count that a huge `write` returns;
* each case's outcome against the reading it backs, written with the library's constants
  (`expected`). The cases whose outcome a reading leaves to the kernel's configuration are
  recorded and listed in `unconstrained`, and only checked to be recorded; a read of 1 MiB, which
  a reading lets be cut at a multiple of 4096, is listed there and checked apart.

The readings and their rows are in the manual (docs: operating system, "Kernel readings").
-/

namespace FVM.Validations.OS.Native

open FVM.OS.Linux.X86_64
open FVM.Validations.OS.Recorded

/-- The output's lines, each split into its words. -/
def facts : List (List String) :=
  (output.splitOn "\n").filter (· != "") |>.map (·.splitOn " ")

/-- A call's outcome: a value, or an error number. -/
inductive Outcome where
  /-- the call returned `n` -/
  | value (n : Int)
  /-- the call failed with the error number `e` -/
  | error (e : Nat)
  deriving DecidableEq, Repr

/-- The recorded outcome of the case `id`. On a failure the probe's `syscall` returns -1 and
prints the error's name, which is looked up in `ErrorNumber.all`: a name the table lacks gives no
outcome, and fails the check. -/
def outcome? (id : String) : Option Outcome :=
  facts.findSome? fun
    | ["case", i, _, r, "-"] => if i == id then r.toInt?.map .value else none
    | ["case", i, _, _, e] => if i == id then (ErrorNumber.all.lookup e).map .error else none
    | _ => none

/-- The recorded observation `key` after the case `id`. -/
def observed? (id key : String) : Option Nat :=
  facts.findSome? fun
    | ["obs", i, k, v] => if i == id && k == key then v.toNat? else none
    | _ => none

/-- The recorded cases' ids. -/
def caseIds : List String :=
  facts.filterMap fun | ["case", i, _, _, _] => some i | _ => none

/-- The offset of `stat`'s field `name`, or none. -/
def statOffset? (name : String) : Option Nat :=
  (stat.field? name).map (·.offset)

/-! ## Numbers -/

#guard (facts.filterMap fun | ["nr", n, v] => (v.toNat?).map (n, ·) | _ => none) ==
  SystemCall.all
#guard (facts.filterMap fun | ["errno", v, n] => (v.toNat?).map (n, ·) | _ => none) ==
  ErrorNumber.all

/-! ## Readings -/

open ErrorNumber in
/-- **What the readings answer** for each recorded case, in the library's constants. -/
def expected : List (String × Outcome) :=
  -- K01: the descriptor is freed; a second close is `EBADF`.
  [("close.open", .value 0), ("close.again", .error EBADF),
   -- K03: a count of 0 moves nothing; a count is cut at `MAX_RW_COUNT`; a count above
   -- `SSIZE_MAX` is `EFAULT`.
   ("write.reg.count0", .value 0), ("write.pipe.count0", .value 0),
   ("write.count.SIZE_MAX", .error EFAULT),
   ("write.null.count2^40", .value MAX_RW_COUNT), ("read.reg.count0", .value 0),
   ("read.closed", .error EBADF), ("write.closed", .error EBADF),
   -- K04: `whence` is tested before a pipe's `ESPIPE`; past the end is allowed.
   ("lseek.end", .value 12345), ("lseek.negative", .error EINVAL),
   ("lseek.past_end", .value 1000000), ("lseek.whence9", .error EINVAL),
   ("lseek.pipe.cur", .error ESPIPE), ("lseek.pipe.data", .error ESPIPE),
   ("lseek.pipe.hole", .error ESPIPE), ("lseek.pipe.whence9", .error EINVAL),
   ("lseek.closed", .error EBADF),
   -- K09: 0, 1 and 7 always; 2-6 and 11 with POSIX timers; 10, 12-15 and 24 on are `EINVAL`.
   ("clock.id0", .value 0), ("clock.id1", .value 0), ("clock.id2", .value 0),
   ("clock.id3", .value 0), ("clock.id4", .value 0), ("clock.id5", .value 0),
   ("clock.id6", .value 0), ("clock.id7", .value 0), ("clock.id10", .error EINVAL),
   ("clock.id11", .value 0), ("clock.id12", .error EINVAL), ("clock.id15", .error EINVAL),
   ("clock.id24", .error EINVAL),
   -- K10: flags outside 7, or `GRND_RANDOM | GRND_INSECURE`, are `EINVAL`; reads up to 4096
   -- bytes are whole.
   ("getrandom.len0", .value 0), ("getrandom.nonblock_random", .value 16),
   ("getrandom.random_insecure", .error EINVAL), ("getrandom.flags8", .error EINVAL),
   ("getrandom.len4096", .value 4096),
   -- K14: `fstat` and `newfstatat` with `AT_EMPTY_PATH` succeed on an open descriptor.
   ("fstat.regular", .value 0), ("newfstatat.empty_path", .value 0), ("fstat.pipe", .value 0),
   ("fstat.null", .value 0), ("fstat.dir", .value 0), ("fstat.closed", .error EBADF)]

/-- The recorded cases that no reading fixes: negative clock ids, the alarm clocks 8 and 9 and
the auxiliary clocks 16 to 23 are `unsupported`, their outcome being the kernel's configuration's
(K09); a read of 1 MiB may be cut at a multiple of 4096 (K10, checked apart). -/
def unconstrained : List String :=
  ["clock.id-7", "clock.id-6", "clock.id-2", "clock.id-1", "clock.id8", "clock.id9", "clock.id16",
   "clock.id23", "getrandom.len1MiB"]

#guard expected.all fun (id, o) => outcome? id == some o
#guard caseIds.all fun i => (expected.lookup i).isSome || unconstrained.contains i
#guard unconstrained.all caseIds.contains
#guard match outcome? "getrandom.len1MiB" with
  | some (.value n) => 0 < n && n ≤ 2 ^ 20 && (n == 2 ^ 20 || n % 4096 == 0)
  | _ => false

-- K11: the status keeps its low 8 bits, for `exit_group` and `exit`.
#guard observed? "exit_group.0x1234" "exited" == some 1
#guard observed? "exit_group.0x1234" "status" == some (0x1234 % 256)
#guard observed? "exit_group.256" "status" == some 0
#guard observed? "exit.0x1ff" "status" == some 0xff

-- K15: `getpid`, `gettid` and `getppid` answer, and `getpid` does not change; on the main
-- thread, `gettid` answers the process id.
#guard ["positive", "constant"].all (observed? "getpid" · == some 1)
#guard observed? "gettid" "main_is_pid" == some 1
#guard observed? "getppid" "matches" == some 1

/-! ## Layouts -/

-- The probe reads `st_mode` at 24, `st_ino` at 8, `st_nlink` at 16, `st_size` at 48, and the
-- padding at 36 and from 120 to 144: the offsets of `stat`.
#guard [statOffset? "st_mode", statOffset? "st_ino", statOffset? "st_nlink",
  statOffset? "st_size", statOffset? "__pad0", statOffset? "__unused"] ==
  [some 24, some 8, some 16, some 48, some 36, some 120]
#guard stat.field? "__unused" == some ⟨"__unused", 120, 24⟩

#guard [("fstat.regular", FileType.S_IFREG), ("fstat.pipe", FileType.S_IFIFO),
  ("fstat.null", FileType.S_IFCHR), ("fstat.dir", FileType.S_IFDIR)].all fun (id, t) =>
    observed? id "type" == some t && observed? id "written" == some stat.size &&
    observed? id "padding_zero" == some 1 && observed? id "ino_at_8" == some 1
#guard observed? "fstat.regular" "size_at_48" == some 12345
#guard observed? "fstat.regular" "nlink_at_16" == some 1
#guard observed? "newfstatat.empty_path" "same_as_fstat" == some 1

#guard observed? "clock.monotonic" "written" == some timespec.size
#guard observed? "clock.monotonic" "nsec_below_1e9" == some 1
#guard observed? "clock.monotonic" "not_back" == some 1

end FVM.Validations.OS.Native
