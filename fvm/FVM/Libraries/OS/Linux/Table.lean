import FVM.Libraries.OS.Linux.Calls.Descriptor
import FVM.Libraries.OS.Linux.Calls.ReadWrite
import FVM.Libraries.OS.Linux.Calls.Offset
import FVM.Libraries.OS.Linux.Calls.Metadata
import FVM.Libraries.OS.Linux.Calls.Close
import FVM.Libraries.OS.Linux.Calls.Time
import FVM.Libraries.OS.Linux.Calls.Random
import FVM.Libraries.OS.Linux.Calls.Process
import FVM.Libraries.OS.Linux.Calls.Exit

/-!
# The kernel's table: x86-64 Linux's tier-1 calls

The table maps a system-call number and its argument words to the call's first phase (`Table.call`),
and runs every phase of every call through one specification (`Table.spec`), whose argument is the
phase and whose result says what the call does next (`Next`). An instance runs a call as a sequence
of steps: one section per step, through the runner (`OSOps.run`), until the call no longer goes
on (docs: operating system, "The kernel's table"). Provisional: a release may change it without an
alias (CONTRIBUTING, "Stability tiers").

* **The rows** (`Table.rows`): `read`, `write`, `close`, `fstat`, `lseek`, `getpid`, `exit`,
  `getppid`, `gettid`, `clock_gettime`, `exit_group`, `newfstatat` and `getrandom`, the numbers of
  `FVM.Libraries.OS.Linux.X86_64` (`Table.numbers_rows`). Each row reads its argument words at the
  kernel's declared types (`unsigned32`, `signed32`, `signed64`); a pointer word becomes the
  instance's pointer through the function the instance gives.
* **Outside the table**: a number with no row, and `newfstatat` with flags other than
  `AT_EMPTY_PATH` alone or a negative descriptor, give `none`, which the instance answers as it
  answers what it does not model; `newfstatat` with `AT_EMPTY_PATH` on a path that is not empty
  reads the path's first byte, then ends as a case the library does not model.
* **The calls' families**: the calls on a descriptor (`Descriptor`, with `ReadWrite`, `Offset` and
  `Metadata`), `close` (`Close`), the clocks (`Time`), random bytes (`Random`), the process's ids
  (`Process`) and the ends of a thread or a process (`Exit`).
-/

namespace FVM.OS.Linux

open X86_64 FVM.Concurrency

/-- **A call's operation on a description**, over pointers `P`: what a call on a descriptor does
once the lookup has found the description. -/
inductive DescriptorCall (P : Type) where
  /-- `read` of at most `count` bytes into `buf` -/
  | read (buf : P) (count : Nat)
  /-- `write` of at most `count` bytes from `buf` -/
  | write (buf : P) (count : Nat)
  /-- `lseek` by `offset` from origin `whence` -/
  | lseek (offset : Int) (whence : Nat)
  /-- `fstat` into `buf` -/
  | fstat (buf : P)
  deriving DecidableEq, Repr

namespace DescriptorCall

variable {X P : Type}

/-- Whether the call moves the description's offset (`fdget_pos`): every one but `fstat`
(`fdget_raw`, `fs/stat.c:280-286`). -/
def positioned : DescriptorCall P → Bool
  | fstat _ => false
  | read .. | write .. | lseek .. => true

/-- The operation's section on description `d`. -/
def body : DescriptorCall P → Nat → Spec X Unit P (Option Result)
  | read buf count, d => ReadWrite.read buf count d
  | write buf count, d => ReadWrite.write buf count d
  | lseek offset whence, d => Offset.lseek offset whence d
  | fstat buf, d => Metadata.fstat buf d

/-- **The operations of the calls on a descriptor**, for the descriptor's phases. -/
def operation : Descriptor.Operation X P (DescriptorCall P) := ⟨positioned, body⟩

end DescriptorCall

/-- **Where a call of the table is**, over pointers `P`: its phase between two sections. -/
inductive Call (P : Type) where
  /-- a call on a descriptor (`read`, `write`, `lseek`, `fstat`) -/
  | descriptor (c : Descriptor.Phase (DescriptorCall P))
  /-- `newfstatat` with `AT_EMPTY_PATH`: the path's first byte read, to tell an empty path -/
  | emptyPath (fd : Nat) (path buf : P)
  /-- `close` -/
  | close (c : Close.Phase)
  /-- `clock_gettime` of clock `clock` into `buf` -/
  | clock_gettime (clock : Int) (buf : P)
  /-- `getrandom` of `len` bytes into `buf`, under flags `flags` -/
  | getrandom (buf : P) (len flags : Nat)
  /-- `getpid` -/
  | getpid
  /-- `getppid` -/
  | getppid
  /-- `gettid` -/
  | gettid
  /-- `exit` with status word `status` -/
  | exit (status : Nat)
  /-- `exit_group` with status word `status` -/
  | exit_group (status : Nat)
  deriving DecidableEq, Repr

namespace Table

variable {X P : Type}

/-- **The section of each phase** of a call of the table. -/
def sectionOf : Call P → Spec X Unit P (Next (Call P))
  | .descriptor c =>
    (Descriptor.sectionOf DescriptorCall.operation c).mapResult (Next.map .descriptor)
  | .emptyPath fd path buf => (Metadata.emptyPath path).mapResult fun empty =>
    if empty then .step (.descriptor (.lookup fd (.fstat buf))) else .unsupported
  | .close c => (Close.sectionOf c).mapResult (Next.map .close)
  | .clock_gettime clock buf => Time.clock_gettime clock buf
  | .getrandom buf len flags => Random.getrandom buf len flags
  | .getpid => Process.getpid
  | .getppid => Process.getppid
  | .gettid => Process.gettid
  | .exit status => Exit.exit status
  | .exit_group status => Exit.exit_group status

/-- **The table's specification**: on phase `c`, the section of `c` (`Spec.select`). -/
def spec : Spec X (Call P) P (Next (Call P)) := Spec.select sectionOf

/-- `newfstatat`'s first phase (`fs/stat.c:540-552`, `include/linux/fs.h:4147-4162`): with flags
`AT_EMPTY_PATH` alone and a descriptor that is not negative, `fstat` on the descriptor, at once
for a null path, after reading the path's first byte otherwise; any other form resolves a path,
which the library does not model. -/
def newfstatat (pointer : Nat → P) (fd path buf flags : Nat) : Option (Call P) :=
  if unsigned32 flags = At.AT_EMPTY_PATH && 0 ≤ signed32 fd then
    if path = 0 then some (.descriptor (.lookup (unsigned32 fd) (.fstat (pointer buf))))
    else some (.emptyPath (unsigned32 fd) (pointer path) (pointer buf))
  else none

/-- **The rows**, by system-call number: each row reads the call's argument words, six at most,
at the kernel's declared types (`unsigned32`, `signed32`, `signed64`), and turns a pointer word into
the instance's pointer by `pointer`. -/
def rows (pointer : Nat → P) : List (Nat × (List Nat → Option (Call P))) :=
  [(SystemCall.read, fun w =>
      some (.descriptor (.lookup (unsigned32 (w.getD 0 0)) (.read (pointer (w.getD 1 0))
        (w.getD 2 0))))),
   (SystemCall.write, fun w =>
      some (.descriptor (.lookup (unsigned32 (w.getD 0 0)) (.write (pointer (w.getD 1 0))
        (w.getD 2 0))))),
   (SystemCall.close, fun w => some (.close (.table (unsigned32 (w.getD 0 0))))),
   (SystemCall.fstat, fun w =>
      some (.descriptor (.lookup (unsigned32 (w.getD 0 0)) (.fstat (pointer (w.getD 1 0)))))),
   (SystemCall.lseek, fun w =>
      some (.descriptor (.lookup (unsigned32 (w.getD 0 0))
        (.lseek (signed64 (w.getD 1 0)) (unsigned32 (w.getD 2 0)))))),
   (SystemCall.getpid, fun _ => some .getpid),
   (SystemCall.exit, fun w => some (.exit (w.getD 0 0))),
   (SystemCall.getppid, fun _ => some .getppid),
   (SystemCall.gettid, fun _ => some .gettid),
   (SystemCall.clock_gettime, fun w =>
      some (.clock_gettime (signed32 (w.getD 0 0)) (pointer (w.getD 1 0)))),
   (SystemCall.exit_group, fun w => some (.exit_group (w.getD 0 0))),
   (SystemCall.newfstatat, fun w =>
      newfstatat pointer (w.getD 0 0) (w.getD 1 0) (w.getD 2 0) (w.getD 3 0)),
   (SystemCall.getrandom, fun w =>
      some (.getrandom (pointer (w.getD 0 0)) (w.getD 1 0) (unsigned32 (w.getD 2 0))))]

/-- **The call that number `n` and argument words `args` name**, each word below `2 ^ 64`:
its first phase, or `none` outside the table. -/
def call (pointer : Nat → P) (n : Nat) (args : List Nat) : Option (Call P) :=
  ((rows pointer).lookup n).bind (· args)

/-- **The table's rows are the modelled numbers**, in the order of `SystemCall.all`. -/
theorem numbers_rows (pointer : Nat → P) :
    (rows pointer).map (·.1) = SystemCall.all.map (·.2) := rfl

end Table

end FVM.OS.Linux
