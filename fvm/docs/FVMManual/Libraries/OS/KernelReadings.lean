import VersoManual
import FVM.Libraries.OS.Linux.X86_64

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "Kernel readings" =>
%%%
tag := "os-kernel-readings"
%%%

A _kernel reading_ settles what x86-64 Linux answers where a manual page or a standard leaves a
choice, or says nothing. Each reading follows the kernel's code at a pinned tag, Linux v6.18.66, and
cites the lines it rests on. The library's rows answer as the readings say where the environment's
answer is one that Linux gives ({ref "os-known-wrong-answers"}[Known wrong answers of this release]
lists where the library answers otherwise than Linux, among them the answers that fit a question but
that Linux never gives, which the rows pass on). The constants of the module
`FVM.Libraries.OS.Linux.X86_64` are the kernel's own at that tag; the headers of the C library musl
1.2.5 give the same values, but for `MAX_CLOCKS`, `CLOCK_AUX` and `MAX_AUX_CLOCKS`, which only the
kernel's headers for programs define; musl's source gives `MAX_ERRNO`, and the manual pages
`read(2)` and `write(2)` give `MAX_RW_COUNT`.

Two experiments check the readings, both in the library's validation
({ref "maintaining-tests-and-validation"}[Tests and validation]):

- *The recheck script*, `FVM/Validations/OS/scripts/recheck.py`, reads the kernel's source at a
  tag. It compares every constant of `FVM.Libraries.OS.Linux.X86_64` with its header: the
  system-call table, the error numbers, the named argument values, the layouts of the records,
  and {name}`FVM.OS.Linux.X86_64.MAX_RW_COUNT`. And it finds each reading's anchors, lines of the
  cited code, in their files; it holds each anchor as a hash of its line, so that it holds none of
  the kernel's code. A missing anchor means that the code changed there. Then the reading
  is read again at the new tag, and the reading, its anchor and its row in the table change
  together. The script records no result: that the constants are the kernel's own at the pin
  rests on a run of it at the pin, while a build runs neither script and checks the numbers, the
  layouts and {name}`FVM.OS.Linux.X86_64.MAX_RW_COUNT` only against the probe's recorded output.
- *The native probe*, `FVM/Validations/OS/scripts/probe.c`, calls each modelled system call on a
  running kernel and prints what it answers. `FVM.Validations.OS.Recorded` records the output, and
  `FVM.Validations.OS.Native` checks it against the constants and against each reading, case by
  case; the cases of clock ids whose answer depends on the configuration (K09) are only checked
  to be recorded. The run recorded is on Linux 6.18.63, close to the pin: it checks the readings,
  not the pin.

Moving the pin to a new kernel tag runs the recheck script at the tag, and the probe on a kernel
of that series when one is at hand.

:::table +header
*
  * row
  * reading
  * the kernel's answer
  * settled by (Linux v6.18.66)
  * native cases
*
  * K01
  * `close` whose release fails or is interrupted; `close` twice
  * the descriptor is freed on every result but `EBADF`; the result is 0 or an error the
    environment answers, such as `EINTR`, `EIO` or `ENOSPC`; a second `close` is `EBADF`; the
    library's row returns a failure as the environment answers it, without mapping the restart
    numbers 512, 513, 514 and 516 to `EINTR`
  * `fs/open.c:1575-1603`: `file_close_fd` before `filp_flush`, and restarts mapped to `EINTR`
    since the table's entry is already cleared
  * `close.open`, `close.again`
*
  * K03
  * `read` and `write`: a count of 0, a count above the cap, a count above `SSIZE_MAX`, a fault
    in the buffer
  * a count of 0 moves nothing; at most `min(count, MAX_RW_COUNT)` bytes move; a count above
    `SSIZE_MAX` is `EFAULT`, since `access_ok` comes before the signed test and no user range is
    that long; a fault in the buffer cuts the count there, which the language's access check rules
    on before the kernel sees it
  * `fs/read_write.c:554-569, 668-683` (`access_ok` first, then the cap), `:458-459` (the
    signed count), `include/linux/fs.h:2922` (`MAX_RW_COUNT`)
  * `write.reg.count0`, `write.pipe.count0`, `write.null.count2^40` (`0x7ffff000`),
    `write.count.SIZE_MAX` (`EFAULT`), `read.reg.count0`, `read.closed`, `write.closed`
*
  * K04
  * `lseek` to a negative offset, past the end, on a pipe, with an unknown origin
  * a negative result is `EINVAL`, the offset unchanged; past the end is allowed; an origin above
    `SEEK_HOLE` is `EINVAL`, tested before a pipe's `ESPIPE`; a pipe is `ESPIPE`, for `SEEK_DATA`
    and `SEEK_HOLE` too; `SEEK_DATA` and `SEEK_HOLE` on a file that can seek are not modelled
  * `fs/read_write.c:55-69, 387-410` (the origin's test at `:403`, `ESPIPE` at `:389-390`)
  * `lseek.end`, `lseek.negative`, `lseek.past_end`, `lseek.whence9`, `lseek.pipe.cur`,
    `lseek.pipe.data`, `lseek.pipe.hole`, `lseek.pipe.whence9`, `lseek.closed`
*
  * K09
  * `clock_gettime`: which clock ids exist
  * 0, 1 and 7 give a time in every configuration; 2-6 and 11 give a time when the kernel has
    POSIX timers, a configuration that only an expert turns off; 10, 12-15 and 24 on are
    `EINVAL` in every configuration; the alarm clocks 8 and 9, the auxiliary clocks 16-23 and the
    negative ids (CPU-time and descriptor clocks) depend on the configuration and the devices,
    and are not modelled
  * `kernel/time/posix-timers.c:1147-1163, 1529-1559`, `include/uapi/linux/time.h:49-77`,
    `kernel/time/alarmtimer.c:625-635`, `kernel/time/posix-stubs.c:39-54`
  * `clock.id…` for 21 ids from -7 to 24; 6.18.63 answers `EINVAL` for 8, 9, 16 and 23
*
  * K10
  * `getrandom`: its flags, its length cap, short reads
  * flags outside 7, or `GRND_RANDOM` with `GRND_INSECURE`, are `EINVAL`; `GRND_RANDOM` alone has
    no effect; before the generator is ready, without `GRND_INSECURE`: `EAGAIN` under
    `GRND_NONBLOCK`, else a wait that a signal ends with `-ERESTARTSYS`, which the program sees as
    `EINTR` after a handler installed without `SA_RESTART`, as a restarted call after another
    handler or a signal without one, and not at all when the signal ends the process; once ready,
    a length of 0 gives 0, the length is capped at `MAX_RW_COUNT`, a length up to 4096 is read
    whole, and a longer one returns the length or a multiple of 4096
  * `drivers/char/random.c:126-147, 434-481, 1307, 1385-1412`, `include/uapi/linux/random.h:50-56`,
    `lib/iov_iter.c:1437-1446`
  * `getrandom.len0`, `getrandom.nonblock_random`, `getrandom.random_insecure`,
    `getrandom.flags8`, `getrandom.len4096`, `getrandom.len1MiB`
*
  * K11
  * `exit_group` and `exit` with a status above 255
  * the status observed is `status & 0xff`
  * `kernel/exit.c:1093, 1135-1139`
  * `exit_group.0x1234` (52), `exit_group.256` (0), `exit.0x1ff` (255), each in a child process
*
  * K14
  * `fstat`, and `newfstatat` with `AT_EMPTY_PATH` and an empty path, on an open descriptor
  * the kernel writes the whole `stat` record, 144 bytes, its padding zeroed; the two calls write
    the same bytes; of the record, only `st_mode & S_IFMT`, the descriptor's kind, follows from
    the library's state, and the rest is the environment's answer
  * `fs/stat.c:474-487, 554-563`, `arch/x86/include/uapi/asm/stat.h:83-104`
  * `fstat.regular`, `fstat.pipe`, `fstat.null`, `fstat.dir`, `newfstatat.empty_path`,
    `fstat.closed`
*
  * K15
  * `getpid`, `gettid` and `getppid`
  * none fails; `getpid` is constant over a run; the main thread's `gettid` is the process id;
    `getppid` may change, when the parent exits and the process is reparented, so each call is the
    environment's answer
  * `kernel/sys.c:990-1008, 1016-1021`, `kernel/exit.c:708-741`
  * `getpid`, `gettid`, `getppid`
*
  * K16
  * `exit_group` from two threads at once
  * the first group exit's status wins, under the signal lock; the other threads die at their next
    signal check, so ending the run at the step of the first `exit_group` is exact
  * `kernel/exit.c:1105-1123`
  * none: the outcome needs two threads racing
:::

There are no rows K02, K05-K08, K12 and K13: they belong to calls the library does not model.
