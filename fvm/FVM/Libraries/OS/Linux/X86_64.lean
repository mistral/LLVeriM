/-!
# x86-64 Linux: numbers and layouts

Provisional: a release may change it without an alias (CONTRIBUTING, "Stability tiers").

The constants of x86-64 Linux's system-call interface that the library's calls read or write:

* `SystemCall`: the system-call numbers of the calls the library models;
* `ErrorNumber`: the error numbers, which a failed call returns negated, and `MAX_ERRNO`, the
  largest of the range kept for them;
* the named values of the calls' arguments: the clock ids (`Clock`), the origins of `lseek`
  (`Seek`), the flags of `getrandom` (`GetRandom`), `AT_FDCWD` and `AT_EMPTY_PATH` (`At`), and the
  file-type bits of `st_mode` (`FileType`);
* `Layout`: where the kernel puts each field of a record it writes to user memory, for `stat`
  (144 bytes) and `__kernel_timespec` (16 bytes), and `Layout.encode`, the record's bytes in
  x86-64's little-endian order;
* `MAX_RW_COUNT`, the most bytes that one `read` or `write` moves.

Each constant is Linux v6.18.66's, and its docstring names the kernel's file. The names are the
kernel's own, character for character (`EBADF`, `CLOCK_MONOTONIC`, `exit_group`), so that a reader
checks a constant against the kernel's headers without a key, and the validation's recheck script
finds each one by name (docs: operating system, "Kernel readings"). The module imports nothing:
the library's calls give these numbers their types.

They are facts of the interface that every program on x86-64 Linux uses, and a C library holds
them too. The headers of musl 1.2.5, under the MIT licence, give the same value for every
constant but `Clock.MAX_CLOCKS`, `Clock.CLOCK_AUX` and `Clock.MAX_AUX_CLOCKS`, which only the
kernel's headers for programs define (`include/uapi/linux/time.h`): `arch/x86_64/bits/syscall.h.in`
the system-call numbers, `arch/generic/bits/errno.h` the error numbers, `include/time.h`,
`include/unistd.h`, `include/sys/random.h`, `include/fcntl.h` and `include/sys/stat.h` the named
values, and `arch/x86_64/bits/stat.h` the `stat` record's layout. `MAX_ERRNO` and `MAX_RW_COUNT`
say where each is given outside the kernel.
-/

namespace FVM.OS.Linux.X86_64

/-! ## System-call numbers, from `arch/x86/entry/syscalls/syscall_64.tbl` -/

namespace SystemCall

/-- `read`: number 0. -/
def read : Nat := 0
/-- `write`: number 1. -/
def write : Nat := 1
/-- `close`: number 3. -/
def close : Nat := 3
/-- `fstat`: number 5, the kernel's `sys_newfstat`, which writes a `stat` record. -/
def fstat : Nat := 5
/-- `lseek`: number 8. -/
def lseek : Nat := 8
/-- `getpid`: number 39. -/
def getpid : Nat := 39
/-- `exit`: number 60, which ends the calling thread only. -/
def exit : Nat := 60
/-- `getppid`: number 110. -/
def getppid : Nat := 110
/-- `gettid`: number 186, the calling thread's id. -/
def gettid : Nat := 186
/-- `clock_gettime`: number 228, which writes a `__kernel_timespec` record. -/
def clock_gettime : Nat := 228
/-- `exit_group`: number 231, which ends every thread of the process. -/
def exit_group : Nat := 231
/-- `newfstatat`: number 262; with `AT_EMPTY_PATH` and an empty path it is `fstat` on its
descriptor. -/
def newfstatat : Nat := 262
/-- `getrandom`: number 318. -/
def getrandom : Nat := 318

/-- **The modelled system calls by name**, the table's spelling first: every number above once.
The recheck script and the validation compare this list with the kernel's table and with a
running kernel. -/
def all : List (String × Nat) :=
  [("read", read), ("write", write), ("close", close), ("fstat", fstat), ("lseek", lseek),
   ("getpid", getpid), ("exit", exit), ("getppid", getppid), ("gettid", gettid),
   ("clock_gettime", clock_gettime), ("exit_group", exit_group), ("newfstatat", newfstatat),
   ("getrandom", getrandom)]

end SystemCall

/-! ## Error numbers, from `include/uapi/asm-generic/errno-base.h` and `errno.h`

x86-64 has no header of its own and takes the generic ones (`include/uapi/asm-generic/Kbuild`). -/

namespace ErrorNumber

/-- `EINTR`, 4: a signal interrupted the call. -/
def EINTR : Nat := 4
/-- `EIO`, 5: an input or output error. -/
def EIO : Nat := 5
/-- `EBADF`, 9: the descriptor is not open, or not open for the access asked. -/
def EBADF : Nat := 9
/-- `EAGAIN`, 11: the call would block on a descriptor that must not (`EWOULDBLOCK` is the same
number). -/
def EAGAIN : Nat := 11
/-- `EFAULT`, 14: an address range the kernel cannot access. -/
def EFAULT : Nat := 14
/-- `ENODEV`, 19: no such device, which a disabled auxiliary clock answers. -/
def ENODEV : Nat := 19
/-- `EISDIR`, 21: a directory where the call needs another kind of file, such as a `read` of a
directory. -/
def EISDIR : Nat := 21
/-- `EINVAL`, 22: an invalid argument. -/
def EINVAL : Nat := 22
/-- `ENOSPC`, 28: no space left on the device. -/
def ENOSPC : Nat := 28
/-- `ESPIPE`, 29: a seek on a descriptor that cannot seek. -/
def ESPIPE : Nat := 29
/-- `EPIPE`, 32: a write to a pipe that no one reads. -/
def EPIPE : Nat := 32
/-- `ENOSYS`, 38: no system call has this number. -/
def ENOSYS : Nat := 38

/-- **Every error number by name**, 1 to 133 but 41 and 58, which Linux leaves unassigned; the
aliases `EWOULDBLOCK` (`EAGAIN`) and `EDEADLOCK` (`EDEADLK`) are left out, so each number appears
once. An environment that answers a failure answers one of these numbers. -/
def all : List (String × Nat) :=
  [("EPERM", 1), ("ENOENT", 2), ("ESRCH", 3), ("EINTR", 4), ("EIO", 5), ("ENXIO", 6),
   ("E2BIG", 7), ("ENOEXEC", 8), ("EBADF", 9), ("ECHILD", 10), ("EAGAIN", 11), ("ENOMEM", 12),
   ("EACCES", 13), ("EFAULT", 14), ("ENOTBLK", 15), ("EBUSY", 16), ("EEXIST", 17),
   ("EXDEV", 18), ("ENODEV", 19), ("ENOTDIR", 20), ("EISDIR", 21), ("EINVAL", 22),
   ("ENFILE", 23), ("EMFILE", 24), ("ENOTTY", 25), ("ETXTBSY", 26), ("EFBIG", 27),
   ("ENOSPC", 28), ("ESPIPE", 29), ("EROFS", 30), ("EMLINK", 31), ("EPIPE", 32), ("EDOM", 33),
   ("ERANGE", 34), ("EDEADLK", 35), ("ENAMETOOLONG", 36), ("ENOLCK", 37), ("ENOSYS", 38),
   ("ENOTEMPTY", 39), ("ELOOP", 40), ("ENOMSG", 42), ("EIDRM", 43), ("ECHRNG", 44),
   ("EL2NSYNC", 45), ("EL3HLT", 46), ("EL3RST", 47), ("ELNRNG", 48), ("EUNATCH", 49),
   ("ENOCSI", 50), ("EL2HLT", 51), ("EBADE", 52), ("EBADR", 53), ("EXFULL", 54), ("ENOANO", 55),
   ("EBADRQC", 56), ("EBADSLT", 57), ("EBFONT", 59), ("ENOSTR", 60), ("ENODATA", 61),
   ("ETIME", 62), ("ENOSR", 63), ("ENONET", 64), ("ENOPKG", 65), ("EREMOTE", 66),
   ("ENOLINK", 67), ("EADV", 68), ("ESRMNT", 69), ("ECOMM", 70), ("EPROTO", 71),
   ("EMULTIHOP", 72), ("EDOTDOT", 73), ("EBADMSG", 74), ("EOVERFLOW", 75), ("ENOTUNIQ", 76),
   ("EBADFD", 77), ("EREMCHG", 78), ("ELIBACC", 79), ("ELIBBAD", 80), ("ELIBSCN", 81),
   ("ELIBMAX", 82), ("ELIBEXEC", 83), ("EILSEQ", 84), ("ERESTART", 85), ("ESTRPIPE", 86),
   ("EUSERS", 87), ("ENOTSOCK", 88), ("EDESTADDRREQ", 89), ("EMSGSIZE", 90), ("EPROTOTYPE", 91),
   ("ENOPROTOOPT", 92), ("EPROTONOSUPPORT", 93), ("ESOCKTNOSUPPORT", 94), ("EOPNOTSUPP", 95),
   ("EPFNOSUPPORT", 96), ("EAFNOSUPPORT", 97), ("EADDRINUSE", 98), ("EADDRNOTAVAIL", 99),
   ("ENETDOWN", 100), ("ENETUNREACH", 101), ("ENETRESET", 102), ("ECONNABORTED", 103),
   ("ECONNRESET", 104), ("ENOBUFS", 105), ("EISCONN", 106), ("ENOTCONN", 107),
   ("ESHUTDOWN", 108), ("ETOOMANYREFS", 109), ("ETIMEDOUT", 110), ("ECONNREFUSED", 111),
   ("EHOSTDOWN", 112), ("EHOSTUNREACH", 113), ("EALREADY", 114), ("EINPROGRESS", 115),
   ("ESTALE", 116), ("EUCLEAN", 117), ("ENOTNAM", 118), ("ENAVAIL", 119), ("EISNAM", 120),
   ("EREMOTEIO", 121), ("EDQUOT", 122), ("ENOMEDIUM", 123), ("EMEDIUMTYPE", 124),
   ("ECANCELED", 125), ("ENOKEY", 126), ("EKEYEXPIRED", 127), ("EKEYREVOKED", 128),
   ("EKEYREJECTED", 129), ("EOWNERDEAD", 130), ("ENOTRECOVERABLE", 131), ("ERFKILL", 132),
   ("EHWPOISON", 133)]

/-- `MAX_ERRNO`, 4095 (`include/linux/err.h`): a system call's result in `[-4095, -1]` is an error
number negated, and any other result is a value. musl 1.2.5 reads a result the same way
(`__syscall_ret`, `src/internal/syscall_ret.c`). -/
def MAX_ERRNO : Nat := 4095

end ErrorNumber

/-! ## Named argument values -/

namespace Clock

/-- `CLOCK_REALTIME`, 0: the wall clock (`include/uapi/linux/time.h`, as the other clock ids). -/
def CLOCK_REALTIME : Nat := 0
/-- `CLOCK_MONOTONIC`, 1: the time since boot without the time suspended, never set back. -/
def CLOCK_MONOTONIC : Nat := 1
/-- `CLOCK_PROCESS_CPUTIME_ID`, 2: the CPU time of the process. -/
def CLOCK_PROCESS_CPUTIME_ID : Nat := 2
/-- `CLOCK_THREAD_CPUTIME_ID`, 3: the CPU time of the calling thread. -/
def CLOCK_THREAD_CPUTIME_ID : Nat := 3
/-- `CLOCK_MONOTONIC_RAW`, 4: `CLOCK_MONOTONIC` without frequency adjustment. -/
def CLOCK_MONOTONIC_RAW : Nat := 4
/-- `CLOCK_REALTIME_COARSE`, 5: the wall clock at the last tick. -/
def CLOCK_REALTIME_COARSE : Nat := 5
/-- `CLOCK_MONOTONIC_COARSE`, 6: the monotonic clock at the last tick. -/
def CLOCK_MONOTONIC_COARSE : Nat := 6
/-- `CLOCK_BOOTTIME`, 7: the monotonic clock with the time suspended. -/
def CLOCK_BOOTTIME : Nat := 7
/-- `CLOCK_REALTIME_ALARM`, 8: the wall clock of the alarm timers, which need a real-time clock
device. -/
def CLOCK_REALTIME_ALARM : Nat := 8
/-- `CLOCK_BOOTTIME_ALARM`, 9: the boot-time clock of the alarm timers. -/
def CLOCK_BOOTTIME_ALARM : Nat := 9
/-- `CLOCK_SGI_CYCLE`, 10: a retired id, which the kernel refuses. -/
def CLOCK_SGI_CYCLE : Nat := 10
/-- `CLOCK_TAI`, 11: international atomic time. -/
def CLOCK_TAI : Nat := 11
/-- `MAX_CLOCKS`, 16: the size of the kernel's table of clocks, ids 0 to 15. -/
def MAX_CLOCKS : Nat := 16
/-- `CLOCK_AUX`, 16: the first auxiliary clock; `MAX_AUX_CLOCKS`, 8, follow from it, to 23. -/
def CLOCK_AUX : Nat := 16
/-- `MAX_AUX_CLOCKS`, 8: the number of auxiliary clocks. -/
def MAX_AUX_CLOCKS : Nat := 8

end Clock

namespace Seek

/-- `SEEK_SET`, 0: from the start of the file (`include/uapi/linux/fs.h`, as the others). -/
def SEEK_SET : Nat := 0
/-- `SEEK_CUR`, 1: from the current offset. -/
def SEEK_CUR : Nat := 1
/-- `SEEK_END`, 2: from the end of the file. -/
def SEEK_END : Nat := 2
/-- `SEEK_DATA`, 3: to the next data at or after the offset. -/
def SEEK_DATA : Nat := 3
/-- `SEEK_HOLE`, 4: to the next hole at or after the offset; the largest origin, `SEEK_MAX`. -/
def SEEK_HOLE : Nat := 4

end Seek

namespace GetRandom

/-- `GRND_NONBLOCK`, 1: fail with `EAGAIN` instead of waiting for the generator
(`include/uapi/linux/random.h`, as the others). -/
def GRND_NONBLOCK : Nat := 1
/-- `GRND_RANDOM`, 2: no effect since Linux 5.6. -/
def GRND_RANDOM : Nat := 2
/-- `GRND_INSECURE`, 4: bytes before the generator is ready; refused with `GRND_RANDOM`. -/
def GRND_INSECURE : Nat := 4

end GetRandom

namespace At

/-- `AT_FDCWD`, -100: the directory argument that means the current directory
(`include/uapi/linux/fcntl.h`, as `AT_EMPTY_PATH`). -/
def AT_FDCWD : Int := -100
/-- `AT_EMPTY_PATH`, `0x1000`: with an empty path, the call acts on the directory argument's
descriptor itself. -/
def AT_EMPTY_PATH : Nat := 0x1000

end At

namespace FileType

/-- `S_IFMT`, octal 170000: the bits of `st_mode` that give the file's type
(`include/uapi/linux/stat.h`, as the types). -/
def S_IFMT : Nat := 0o170000
/-- `S_IFSOCK`, octal 140000: a socket. -/
def S_IFSOCK : Nat := 0o140000
/-- `S_IFLNK`, octal 120000: a symbolic link. -/
def S_IFLNK : Nat := 0o120000
/-- `S_IFREG`, octal 100000: a regular file. -/
def S_IFREG : Nat := 0o100000
/-- `S_IFBLK`, octal 060000: a block device. -/
def S_IFBLK : Nat := 0o060000
/-- `S_IFDIR`, octal 040000: a directory. -/
def S_IFDIR : Nat := 0o040000
/-- `S_IFCHR`, octal 020000: a character device, such as a terminal. -/
def S_IFCHR : Nat := 0o020000
/-- `S_IFIFO`, octal 010000: a pipe. -/
def S_IFIFO : Nat := 0o010000

end FileType

/-! ## Layouts of the records in user memory -/

/-- A field of a record that the kernel writes to user memory. -/
structure Field where
  /-- the field's name in the kernel's header -/
  name : String
  /-- the field's offset from the record's start, in bytes -/
  offset : Nat
  /-- the field's size in bytes -/
  size : Nat
  deriving DecidableEq, Repr

/-- **A record's layout**: its size in bytes and its fields in the header's order, padding
included under the header's own names, so that the fields cover the record. -/
structure Layout where
  /-- the record's size in bytes -/
  size : Nat
  /-- the fields, by increasing offset -/
  fields : List Field
  deriving DecidableEq, Repr

namespace Layout

/-- The field named `name`, if the record has one. -/
def field? (l : Layout) (name : String) : Option Field :=
  l.fields.find? (·.name == name)

/-- Whether the fields lie one after another from offset 0, with no gap and no overlap, and end
at the record's size: then every byte of the record belongs to exactly one field. -/
def covers (l : Layout) : Bool :=
  go 0 l.fields
where
  /-- whether `fs` lie one after another from `start` and end at the record's size -/
  go (start : Nat) : List Field → Bool
    | [] => start == l.size
    | f :: fs => f.offset == start && go (start + f.size) fs

/-- `n` as `w` bytes, least significant first: x86-64's byte order. -/
def bytesLittleEndian (w n : Nat) : List UInt8 :=
  (List.range w).map fun i => (n / 2 ^ (8 * i) % 256).toUInt8

/-- **The record's bytes**, field by field, each field's value from `value` in little-endian
order, truncated to its size; a field that `value` leaves at 0, such as padding, is zero. -/
def encode (l : Layout) (value : String → Nat) : List UInt8 :=
  l.fields.flatMap fun f => bytesLittleEndian f.size (value f.name)

end Layout

/-- **The `stat` record of x86-64**, 144 bytes, which `fstat` and `newfstatat` write
(`arch/x86/include/uapi/asm/stat.h`, the definition outside `__i386__`). The kernel writes all of
it, the padding `__pad0` and `__unused` zeroed. -/
def stat : Layout where
  size := 144
  fields :=
    [⟨"st_dev", 0, 8⟩, ⟨"st_ino", 8, 8⟩, ⟨"st_nlink", 16, 8⟩, ⟨"st_mode", 24, 4⟩,
     ⟨"st_uid", 28, 4⟩, ⟨"st_gid", 32, 4⟩, ⟨"__pad0", 36, 4⟩, ⟨"st_rdev", 40, 8⟩,
     ⟨"st_size", 48, 8⟩, ⟨"st_blksize", 56, 8⟩, ⟨"st_blocks", 64, 8⟩, ⟨"st_atime", 72, 8⟩,
     ⟨"st_atime_nsec", 80, 8⟩, ⟨"st_mtime", 88, 8⟩, ⟨"st_mtime_nsec", 96, 8⟩,
     ⟨"st_ctime", 104, 8⟩, ⟨"st_ctime_nsec", 112, 8⟩, ⟨"__unused", 120, 24⟩]

/-- **The `__kernel_timespec` record**, 16 bytes, which `clock_gettime` writes: seconds, then
nanoseconds, each a signed 64-bit word (`include/uapi/linux/time_types.h`). -/
def timespec : Layout where
  size := 16
  fields := [⟨"tv_sec", 0, 8⟩, ⟨"tv_nsec", 8, 8⟩]

/-- **`MAX_RW_COUNT`**, `0x7ffff000`: `INT_MAX & PAGE_MASK` with x86-64's 4096-byte pages
(`include/linux/fs.h`, `include/vdso/page.h`). One `read` or `write` moves at most this many
bytes, whatever its count; so does one `getrandom`. The manual pages `read(2)` and `write(2)`
give the same cap (NOTES). -/
def MAX_RW_COUNT : Nat := 0x7ffff000

end FVM.OS.Linux.X86_64
