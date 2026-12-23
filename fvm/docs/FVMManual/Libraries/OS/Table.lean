import VersoManual
import FVM.Libraries.OS

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "The kernel's table" =>
%%%
tag := "os-the-kernels-table"
%%%

A language that runs a program as a process needs, for each system call the program makes, the
call's kernel critical sections: which locations each one touches, what it asks the environment,
and how it changes the OS state. The kernel's table gives them for x86-64 Linux's tier-1 calls, the
calls a process needs to read and write its descriptors, read the clocks and random bytes, learn
its ids and end: `read`, `write`, `close`, `lseek`, `fstat` and `newfstatat` on an empty path,
`clock_gettime`, `getrandom`, `getpid`, `gettid`, `getppid`, `exit` and `exit_group`.

*A call is a sequence of sections.* Linux's code runs a system call as one or more kernel critical
sections, and between two of them other threads may run. So a call of the table has phases
({name}`FVM.OS.Linux.Call`), and the section of each phase ({name}`FVM.OS.Linux.Table.sectionOf`)
ends by saying what the call does next ({name}`FVM.OS.Linux.Next`): return a result, go on with
another phase in a later step, end its thread or its process, or reach a case the library does not
model. The table's specification ({name}`FVM.OS.Linux.Table.spec`) runs every phase of every call
as one {name}`FVM.OS.Spec`, whose argument is the phase ({name}`FVM.OS.Spec.select`).

*How an instance runs a call.* It looks the call up by its number and its argument words
({name}`FVM.OS.Linux.Table.call`), which gives the first phase, or `none` for a number outside the
table. Then it runs the phase's section through {name}`FVM.OS.OSOps.run`, one section per step of
the calling thread, and goes on while the section's result is a next phase. A row reads each
argument word at the type the kernel declares, a 32-bit argument from the word's low half
({name}`FVM.OS.Linux.unsigned32`, {name}`FVM.OS.Linux.signed32`); a pointer word becomes the
instance's pointer through a function the instance gives. The start, drawn from the environment at
the first call ({name}`FVM.OS.Linux.Process.start`), is the instance's to run before it.

:::table +header
*
  * call (number)
  * sections and their touches
  * what it asks
  * reading
*
  * `read` (0), `write` (1)
  * the lookup, the re-check and the put of {ref "os-descriptors"}[Descriptors]; the position lock
    on a shared regular file or a directory; the operation itself touches nothing
  * the bytes an outside stream gives, or how many it takes; a regular file's bytes at the offset
  * K03
*
  * `close` (3)
  * the table's lock, the slot read and stored empty; then the reference count read and dropped,
    the last reference marked dead
  * whether closing an outside stream fails
  * K01
*
  * `fstat` (5), `newfstatat` (262)
  * the lookup without the position test; `newfstatat` first reads the first byte of a path that
    is not null
  * the metadata of what the description refers to
  * K14
*
  * `lseek` (8)
  * the lookup, the position lock; the status flags' lock for a nonzero move from the current
    offset on a description without a position lock
  * the size, for a move from the end
  * K04
*
  * `clock_gettime` (228), `getrandom` (318)
  * none
  * a clock's reading, no earlier than its last for a clock that the model keeps from going back;
    random bytes
  * K09, K10
*
  * `getpid` (39), `gettid` (186), `getppid` (110)
  * none
  * the parent's id, for `getppid`
  * K15
*
  * `exit` (60), `exit_group` (231)
  * `exit`: the table's sharers dropped; `exit_group`: the signal state's lock
  * nothing
  * K11, K16
:::

# Descriptors
%%%
tag := "os-descriptors"
%%%

A call on a descriptor must find the open file description behind it while another thread may
close the descriptor, and Linux's code orders the two only through the slot and the description's
reference count. The descriptor's phases ({name}`FVM.OS.Linux.Descriptor.Phase`) follow that code,
each a section of its own because each reads after the previous one's update:

1. *The lookup* ({name}`FVM.OS.Linux.Descriptor.lookup`) reads the number of threads that share the
   table, acquire, and the slot, relaxed. A table that no other thread shares lends the
   description; otherwise a fully ordered increment of its reference count takes a reference. An
   empty slot fails with `EBADF`, and an increment that reads a dead count starts the lookup again.
   One that reads no reference, between a last put and its release, takes a reference all the
   same, as Linux's does: that release then fails, and the drop of the reference taken, at the
   re-check or at the put, releases the description in its place.
2. *The re-check* ({name}`FVM.OS.Linux.Descriptor.recheck`), after a reference, reads the slot
   again. A slot that names another description, which a `close` between the two reads explains,
   drops the reference and starts again. Without it, a call could go on with a description that a
   `close` had already put away, which Linux's code excludes.
3. *The position test* ({name}`FVM.OS.Linux.Descriptor.position`), for `read`, `write` and `lseek`
   on a regular file or a directory, reads the reference count; a shared description, or a
   directory, takes the position lock for the operation.
4. *The operation* ({name}`FVM.OS.Linux.Descriptor.operate`) is the call's own section, given by
   the call ({name}`FVM.OS.Linux.Descriptor.Operation`): `read` and `write`
   ({name}`FVM.OS.Linux.ReadWrite.read`, {name}`FVM.OS.Linux.ReadWrite.write`), `lseek`
   ({name}`FVM.OS.Linux.Offset.lseek`) and `fstat` ({name}`FVM.OS.Linux.Metadata.fstat`).
5. *The put* ({name}`FVM.OS.Linux.Descriptor.put`) drops the reference the lookup took, fully
   ordered. A put that drops the last one leaves *a release*
   ({name}`FVM.OS.Linux.Descriptor.release`): a release compare-and-exchange from no reference to
   dead, in its own section, which forgets the description when it succeeds.

The reference count is a drawn word: its reads and updates may read an older write than the
latest, and each section's transition follows the values they gave. `close`
({name}`FVM.OS.Linux.Close.Phase`) takes the table's lock to empty the slot. Then, in a section of
its own, it reads the reference count and drops the slot's reference by one fully ordered update: a
compare-and-exchange from one reference to dead, the count that marks a released description
({name}`FVM.OS.Linux.deadCount`), when it read one, which forgets the description at once; and a
decrement otherwise. An exchange that fails falls back to the put, and a decrement that
drops the last reference leaves the release.

*What the operations answer.* A description opened for the other direction fails with `EBADF`. A
count above the largest signed value fails with `EFAULT`, and one that would carry the offset past
that value with `EINVAL`; a count of zero moves nothing and asks nothing; a larger count is capped
at {name}`FVM.OS.Linux.X86_64.MAX_RW_COUNT`. A directory's `read` that passes those tests fails with
`EISDIR`, even for a count of zero. The bytes an outside stream gives or takes are the trace's
events, a failure emitting none; a regular file's are answers only. A move by `lseek` to a negative
offset fails with `EINVAL` and keeps the offset; an origin above `SEEK_HOLE` fails with `EINVAL`
before a stream's `ESPIPE`. `fstat` writes the whole `stat` record, the file's type bits set from
the description where the library knows its kind.

# Calls of their own
%%%
tag := "os-calls-of-their-own"
%%%

Most of the other calls are one section, and they touch few kernel locations: `exit_group` takes
the signal state's lock, `exit` drops the table's sharers, and the rest touch none. `clock_gettime`
({name}`FVM.OS.Linux.Time.clock_gettime`) answers the ids 0 to 7 and 11, those of a kernel with
POSIX timers, and refuses the ids no configuration has, as K09 says; the other ids, which depend on
the configuration and the devices, are not modelled. A clock that the model keeps from going
back is asked for a reading no earlier than its last one. `getrandom`
({name}`FVM.OS.Linux.Random.getrandom`) refuses unknown flags and the pair of `GRND_RANDOM` with
`GRND_INSECURE`, and copies out the random bytes
the environment gives; the answers Linux can give, a whole read, a short read by whole pages of a
request above a page, and `EAGAIN` or `EINTR` before the generator is ready, are among those of
{name}`FVM.OS.Linux.Random.admits`, which admits `EINTR` even where Linux restarts the call (K10).
`getpid` ({name}`FVM.OS.Linux.Process.getpid`)
answers the start's process id. `gettid` ({name}`FVM.OS.Linux.Process.gettid`) answers the process
id, the main thread's id, as `getpid` does ({name}`FVM.OS.Linux.Process.gettid_eq_getpid`): a
section does not take the calling thread, so from another thread it answers wrongly
({ref "os-limits"}[Limits]). `getppid`
({name}`FVM.OS.Linux.Process.getppid`) asks the environment each time, since a parent's end
changes it, and promises only that it returns the answer, any number, and records it
({name}`FVM.OS.Linux.Process.getppid_step`): two calls need not agree. `exit_group`
({name}`FVM.OS.Linux.Exit.exit_group`) takes the signal state's lock, where the first group exit's
status wins, and ends the process with the status's low byte; `exit`
({name}`FVM.OS.Linux.Exit.exit`) drops the thread's share of the table and ends the thread; the
closes of every descriptor that Linux makes when that share is the last are not modelled.

The table's laws are in {ref "os-laws-of-the-table"}[Laws of the table].
