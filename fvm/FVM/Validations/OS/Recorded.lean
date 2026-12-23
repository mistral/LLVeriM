/-!
# The native probe's recorded output

What `scripts/probe.c` printed, built and run by `scripts/run-probe.sh` in a Linux
sandbox: Linux 6.18.63 on x86-64, the system library 2.39. The pinned kernel is v6.18.66: a run
checks the readings on a kernel close to the pin, not the pin itself. Recorded results, not to be
edited by hand: a new run replaces `output` whole, and `FVM.Validations.OS.Native` checks it.
-/

namespace FVM.Validations.OS.Recorded

/-- The probe's output, one fact per line, in the format of `scripts/probe.c`'s header. -/
def output : String := "kernel 6.18.63
libc 2.39
nr read 0
nr write 1
nr close 3
nr fstat 5
nr lseek 8
nr getpid 39
nr exit 60
nr getppid 110
nr gettid 186
nr clock_gettime 228
nr exit_group 231
nr newfstatat 262
nr getrandom 318
errno 1 EPERM
errno 2 ENOENT
errno 3 ESRCH
errno 4 EINTR
errno 5 EIO
errno 6 ENXIO
errno 7 E2BIG
errno 8 ENOEXEC
errno 9 EBADF
errno 10 ECHILD
errno 11 EAGAIN
errno 12 ENOMEM
errno 13 EACCES
errno 14 EFAULT
errno 15 ENOTBLK
errno 16 EBUSY
errno 17 EEXIST
errno 18 EXDEV
errno 19 ENODEV
errno 20 ENOTDIR
errno 21 EISDIR
errno 22 EINVAL
errno 23 ENFILE
errno 24 EMFILE
errno 25 ENOTTY
errno 26 ETXTBSY
errno 27 EFBIG
errno 28 ENOSPC
errno 29 ESPIPE
errno 30 EROFS
errno 31 EMLINK
errno 32 EPIPE
errno 33 EDOM
errno 34 ERANGE
errno 35 EDEADLK
errno 36 ENAMETOOLONG
errno 37 ENOLCK
errno 38 ENOSYS
errno 39 ENOTEMPTY
errno 40 ELOOP
errno 42 ENOMSG
errno 43 EIDRM
errno 44 ECHRNG
errno 45 EL2NSYNC
errno 46 EL3HLT
errno 47 EL3RST
errno 48 ELNRNG
errno 49 EUNATCH
errno 50 ENOCSI
errno 51 EL2HLT
errno 52 EBADE
errno 53 EBADR
errno 54 EXFULL
errno 55 ENOANO
errno 56 EBADRQC
errno 57 EBADSLT
errno 59 EBFONT
errno 60 ENOSTR
errno 61 ENODATA
errno 62 ETIME
errno 63 ENOSR
errno 64 ENONET
errno 65 ENOPKG
errno 66 EREMOTE
errno 67 ENOLINK
errno 68 EADV
errno 69 ESRMNT
errno 70 ECOMM
errno 71 EPROTO
errno 72 EMULTIHOP
errno 73 EDOTDOT
errno 74 EBADMSG
errno 75 EOVERFLOW
errno 76 ENOTUNIQ
errno 77 EBADFD
errno 78 EREMCHG
errno 79 ELIBACC
errno 80 ELIBBAD
errno 81 ELIBSCN
errno 82 ELIBMAX
errno 83 ELIBEXEC
errno 84 EILSEQ
errno 85 ERESTART
errno 86 ESTRPIPE
errno 87 EUSERS
errno 88 ENOTSOCK
errno 89 EDESTADDRREQ
errno 90 EMSGSIZE
errno 91 EPROTOTYPE
errno 92 ENOPROTOOPT
errno 93 EPROTONOSUPPORT
errno 94 ESOCKTNOSUPPORT
errno 95 EOPNOTSUPP
errno 96 EPFNOSUPPORT
errno 97 EAFNOSUPPORT
errno 98 EADDRINUSE
errno 99 EADDRNOTAVAIL
errno 100 ENETDOWN
errno 101 ENETUNREACH
errno 102 ENETRESET
errno 103 ECONNABORTED
errno 104 ECONNRESET
errno 105 ENOBUFS
errno 106 EISCONN
errno 107 ENOTCONN
errno 108 ESHUTDOWN
errno 109 ETOOMANYREFS
errno 110 ETIMEDOUT
errno 111 ECONNREFUSED
errno 112 EHOSTDOWN
errno 113 EHOSTUNREACH
errno 114 EALREADY
errno 115 EINPROGRESS
errno 116 ESTALE
errno 117 EUCLEAN
errno 118 ENOTNAM
errno 119 ENAVAIL
errno 120 EISNAM
errno 121 EREMOTEIO
errno 122 EDQUOT
errno 123 ENOMEDIUM
errno 124 EMEDIUMTYPE
errno 125 ECANCELED
errno 126 ENOKEY
errno 127 EKEYEXPIRED
errno 128 EKEYREVOKED
errno 129 EKEYREJECTED
errno 130 EOWNERDEAD
errno 131 ENOTRECOVERABLE
errno 132 ERFKILL
errno 133 EHWPOISON
case close.open K01 0 -
case close.again K01 -1 EBADF
case write.reg.count0 K03 0 -
case write.pipe.count0 K03 0 -
case write.null.count2^40 K03 2147479552 -
case write.count.SIZE_MAX K03 -1 EFAULT
case read.reg.count0 K03 0 -
case read.closed K03 -1 EBADF
case write.closed K03 -1 EBADF
case lseek.end K04 12345 -
case lseek.negative K04 -1 EINVAL
case lseek.past_end K04 1000000 -
case lseek.whence9 K04 -1 EINVAL
case lseek.pipe.cur K04 -1 ESPIPE
case lseek.pipe.data K04 -1 ESPIPE
case lseek.pipe.hole K04 -1 ESPIPE
case lseek.pipe.whence9 K04 -1 EINVAL
case lseek.closed K04 -1 EBADF
case clock.id-7 K09 0 -
case clock.id-6 K09 0 -
case clock.id-2 K09 0 -
case clock.id-1 K09 -1 EINVAL
case clock.id0 K09 0 -
case clock.id1 K09 0 -
case clock.id2 K09 0 -
case clock.id3 K09 0 -
case clock.id4 K09 0 -
case clock.id5 K09 0 -
case clock.id6 K09 0 -
case clock.id7 K09 0 -
case clock.id8 K09 -1 EINVAL
case clock.id9 K09 -1 EINVAL
case clock.id10 K09 -1 EINVAL
case clock.id11 K09 0 -
case clock.id12 K09 -1 EINVAL
case clock.id15 K09 -1 EINVAL
case clock.id16 K09 -1 EINVAL
case clock.id23 K09 -1 EINVAL
case clock.id24 K09 -1 EINVAL
obs clock.monotonic written 16
obs clock.monotonic nsec_below_1e9 1
obs clock.monotonic not_back 1
case getrandom.len0 K10 0 -
case getrandom.nonblock_random K10 16 -
case getrandom.random_insecure K10 -1 EINVAL
case getrandom.flags8 K10 -1 EINVAL
case getrandom.len4096 K10 4096 -
case getrandom.len1MiB K10 1048576 -
obs exit_group.0x1234 exited 1
obs exit_group.0x1234 status 52
obs exit_group.256 exited 1
obs exit_group.256 status 0
obs exit.0x1ff exited 1
obs exit.0x1ff status 255
case fstat.regular K14 0 -
obs fstat.regular type 32768
obs fstat.regular written 144
obs fstat.regular padding_zero 1
obs fstat.regular ino_at_8 1
obs fstat.regular size_at_48 12345
obs fstat.regular nlink_at_16 1
case newfstatat.empty_path K14 0 -
obs newfstatat.empty_path same_as_fstat 1
case fstat.pipe K14 0 -
obs fstat.pipe type 4096
obs fstat.pipe written 144
obs fstat.pipe padding_zero 1
obs fstat.pipe ino_at_8 1
case fstat.null K14 0 -
obs fstat.null type 8192
obs fstat.null written 144
obs fstat.null padding_zero 1
obs fstat.null ino_at_8 1
case fstat.dir K14 0 -
obs fstat.dir type 16384
obs fstat.dir written 144
obs fstat.dir padding_zero 1
obs fstat.dir ino_at_8 1
case fstat.closed K14 -1 EBADF
obs getpid positive 1
obs getpid constant 1
obs gettid main_is_pid 1
obs getppid matches 1
"

end FVM.Validations.OS.Recorded
