import LLVM2Lean.IR.Syntax.Ast

/-!
# Which declarations are built-in library functions

(docs: library functions, "Built-in C library functions")

A declaration whose name and C prototype are those of one of `Libc.Fn` is a built-in
(`Decl.builtin?`): a call to it runs its semantics (`IR/Sem/Libc.lean`) instead of an environment
answer, and only at that prototype. A call at another type does not reach the built-in, even in a
K&R shape that runs a call to another function at its callee's type (`Call.knrOk`): LangRef's
library rule (`LangRef c46feed:14373-14377`, calls "with names and arguments that match") reads two
ways for it, a call the target decides, or C's UB of the call expression carried over (C17
6.5.2.2p6, p9), and the semantics answers `unsupported` where they differ. The direct call is kept
indirect by the elaborator (`Elab.elabCall`) and the indirect one is `unsupported`
(`Callee.resolve`, `Code.isBuiltin`).
-/

namespace LLVM2Lean.IR

namespace Libc

/-- **The start built-ins** (docs: modules and global values, "The start link"): the calls of the
start function the start link generates (`Start.link`, `IR/Sem/Libc/Start.lean`), which give `main`
its arguments and `environ` its value. Each reads the process's start state, an environment answer
(`Libc.execStart`). Their names begin with `__llvm2lean.`, which no C identifier spells, so no
module's own symbol reaches them (`Start.link` refuses a module that names one). -/
inductive StartFn where
  /-- `__llvm2lean.argc() : i32`: the argument count. -/
  | argc
  /-- `__llvm2lean.argv(i32 argc) : ptr`: the argument vector of `argc` strings, null-terminated. -/
  | argv
  /-- `__llvm2lean.envp() : ptr`: the environment vector, null-terminated. -/
  | envp
  deriving DecidableEq, Repr

/-- The start built-in's name. -/
def StartFn.name : StartFn → String
  | .argc => "__llvm2lean.argc"
  | .argv => "__llvm2lean.argv"
  | .envp => "__llvm2lean.envp"

/-- The start built-in a declaration name designates. -/
def StartFn.ofName? (n : String) : Option StartFn :=
  [StartFn.argc, .argv, .envp].find? (·.name == n)

/-- The start built-in's prototype. -/
def StartFn.ty : StartFn → FnTy
  | .argc => ⟨[], .int 32, false⟩
  | .argv => ⟨[.int 32], .ptr, false⟩
  | .envp => ⟨[], .ptr, false⟩

/-- **The string readers** (`Fn.strRead`, `IR/Sem/Libc/StrRead.lean`): the functions of
`<string.h>` (C17 7.24.4, 7.24.5), POSIX and GNU that read byte arrays or strings and compute their
result from the bytes' values. -/
inductive StrReadFn where
  | memcmp | bcmp | strcmp | strcoll | strncmp | strcasecmp | strncasecmp
  | memchr | memrchr | rawmemchr | strchr | strrchr | strchrnul | strstr | strpbrk
  | strspn | strcspn | strnlen
  deriving DecidableEq, Repr

/-- The C prototype of a string reader on the fixed target. -/
def StrReadFn.ty : StrReadFn → FnTy
  | .memcmp | .bcmp | .strncmp | .strncasecmp => ⟨[.ptr, .ptr, .int 64], .int 32, false⟩
  | .strcmp | .strcoll | .strcasecmp => ⟨[.ptr, .ptr], .int 32, false⟩
  | .memchr | .memrchr => ⟨[.ptr, .int 32, .int 64], .ptr, false⟩
  | .rawmemchr | .strchr | .strrchr | .strchrnul => ⟨[.ptr, .int 32], .ptr, false⟩
  | .strstr | .strpbrk => ⟨[.ptr, .ptr], .ptr, false⟩
  | .strspn | .strcspn => ⟨[.ptr, .ptr], .int 64, false⟩
  | .strnlen => ⟨[.ptr, .int 64], .int 64, false⟩

/-- The string reader reads through its argument `i`: each pointer argument. -/
def StrReadFn.readsArg (op : StrReadFn) (i : Nat) : Bool :=
  op.ty.params[i]? == some .ptr

/-- The string reader returns a pointer into its first argument (or null). -/
def StrReadFn.returnsArg (op : StrReadFn) : Bool :=
  op.ty.ret == .ptr
/-- **The string writers** (`Fn.strWrite`, `IR/Sem/Libc/StrWrite.lean`): the functions of
`<string.h>` (C17 7.24.2-7.24.4), POSIX and GNU that write a string or an array, and `strdup` and
`strndup`, which allocate their copy. -/
inductive StrWriteFn where
  | strcpy | stpcpy | strncpy | stpncpy | strcat | strncat | mempcpy | memccpy | bzero | strxfrm
  | strdup | strndup
  deriving DecidableEq, Repr

/-- The C prototype of a string writer on the fixed target. -/
def StrWriteFn.ty : StrWriteFn → FnTy
  | .strcpy | .stpcpy | .strcat => ⟨[.ptr, .ptr], .ptr, false⟩
  | .strncpy | .stpncpy | .strncat | .mempcpy => ⟨[.ptr, .ptr, .int 64], .ptr, false⟩
  | .memccpy => ⟨[.ptr, .ptr, .int 32, .int 64], .ptr, false⟩
  | .bzero => ⟨[.ptr, .int 64], .void, false⟩
  | .strxfrm => ⟨[.ptr, .ptr, .int 64], .int 64, false⟩
  | .strdup => ⟨[.ptr], .ptr, false⟩
  | .strndup => ⟨[.ptr, .int 64], .ptr, false⟩

/-- The string writer allocates the block it returns (`strdup`, `strndup`). -/
def StrWriteFn.allocates : StrWriteFn → Bool
  | .strdup | .strndup => true
  | _ => false

/-- The string writer writes through its argument `i`: the destination, its first argument. -/
def StrWriteFn.writesArg (op : StrWriteFn) (i : Nat) : Bool :=
  i == 0 && !op.allocates

/-- The string writer reads through its argument `i`: each source, and `strcat`'s and `strncat`'s
destination, whose string they read to its end. -/
def StrWriteFn.readsArg (op : StrWriteFn) (i : Nat) : Bool :=
  op.ty.params[i]? == some .ptr &&
    (i != 0 || op.allocates || op == .strcat || op == .strncat)

/-- The string writer returns a pointer into its first argument (or null): all but `bzero`,
`strxfrm`, `strdup` and `strndup`. -/
def StrWriteFn.returnsArg (op : StrWriteFn) : Bool :=
  op.ty.ret == .ptr && !op.allocates

/-- **A character class of `<ctype.h>`** (C17 7.4.1), in the order of glibc's class bits (`_ISbit`,
`glibc-2.35:ctype/ctype.h:48-59`), whose encoding the ctype tables use (`Ctype.CClass.bit`). -/
inductive CClass where
  | upper | lower | alpha | digit | xdigit | space | print | graph | blank | cntrl | punct | alnum
  deriving DecidableEq, Repr

/-- **The ctype tables** the start link adds (`IR/Sem/Libc/Ctype.lean`): the classes, which
`__ctype_b_loc` gives, and the lower- and upper-case maps, which `__ctype_tolower_loc` and
`__ctype_toupper_loc` give. -/
inductive CtypeTab where
  | cls | lower | upper
  deriving DecidableEq, Repr

/-- **The ctype built-ins** (`Fn.ctype`, `IR/Sem/Libc/Ctype.lean`): the C library's three
`__ctype_*_loc` functions, which give glibc's inline class tests their table, and the out-of-line
functions of `<ctype.h>` (C17 7.4) and of XSI (`isascii`, `toascii`). -/
inductive CtypeFn where
  /-- `__ctype_b_loc`, `__ctype_tolower_loc`, `__ctype_toupper_loc` : `ptr ()`. -/
  | loc (t : CtypeTab)
  /-- `isalnum` … `isxdigit`, `isblank` : `i32 (i32)` (C17 7.4.1). -/
  | is (c : CClass)
  /-- `tolower`, `toupper` : `i32 (i32)` (C17 7.4.2). -/
  | tolower | toupper
  /-- `isascii`, `toascii` : `i32 (i32)` (XSI), defined on every `int`. -/
  | isascii | toascii
  deriving DecidableEq, Repr

/-- The C prototype of a ctype built-in on the fixed target. -/
def CtypeFn.ty : CtypeFn → FnTy
  | .loc _ => ⟨[], .ptr, false⟩
  | _ => ⟨[.int 32], .int 32, false⟩

/-- **The environment's searches** (`Fn.env`, `IR/Sem/Libc/Getenv.lean`): the functions that
search the environment list for a variable, `char *(const char *name)` each. -/
inductive EnvFn where
  /-- `getenv` (C17 7.22.4.6, POSIX). -/
  | getenv
  /-- `secure_getenv` (glibc 2.17): `getenv`, or null in secure-execution mode. -/
  | secureGetenv
  /-- `__secure_getenv`, glibc's name for `secure_getenv` before 2.17. -/
  | secureGetenvOld
  deriving DecidableEq, Repr

/-- **The C library's state** (`Fn.libState`, `IR/Sem/Libc/LibState.lean`): the functions that
keep state between calls, or return a pointer into the library's own objects. -/
inductive LibStateFn where
  /-- `strtok` (C17 7.24.5.8): `char *(char *, const char *)`; the pointer it saves for the next
  call is the library's. -/
  | strtok
  /-- `strtok_r` (POSIX): `char *(char *, const char *, char **)`; the pointer it saves is the
  caller's `*saveptr`. -/
  | strtokR
  /-- `__strtok_r`, glibc's exported name of `strtok_r`, which `strtok_r` aliases. -/
  | strtokRInternal
  /-- `strerror` (C17 7.24.6.2): `char *(int)`, a message of the library's. -/
  | strerror
  deriving DecidableEq, Repr

/-- The C prototype of a library-state function on the fixed target. -/
def LibStateFn.ty : LibStateFn → FnTy
  | .strtok => ⟨[.ptr, .ptr], .ptr, false⟩
  | .strtokR | .strtokRInternal => ⟨[.ptr, .ptr, .ptr], .ptr, false⟩
  | .strerror => ⟨[.int 32], .ptr, false⟩

/-- **The names of the `strtol` family** (`ConvFn.strtol`): C17's, glibc's `__isoc23_` ones, which
its headers call under C23 or `_GNU_SOURCE` from glibc 2.38 on and which also read a `0b` prefix
(ledger row L12), and glibc's `__strto*_internal` ones, which take a fourth argument, `group`. -/
inductive StrtolName where
  | c17 | isoc23 | internal
  deriving DecidableEq, Repr

/-- **The conversions** (`Fn.conv`, `IR/Sem/Libc/Conv.lean`): the numeric conversion functions of
`<stdlib.h>` (C17 7.22.1). -/
inductive ConvFn where
  /-- `atoi` : `i32 (ptr)`, `atol`, `atoll` : `i64 (ptr)` (C17 7.22.1.2). -/
  | atoi | atol | atoll
  /-- `atof` : `double (ptr)` (C17 7.22.1.1). -/
  | atof
  /-- `strtol`, `strtoll` (`unsigned` false) and `strtoul`, `strtoull` : `i64 (ptr, ptr, i32)`
  (C17 7.22.1.4), under one of the family's names (`StrtolName`); `ll` tells the `long long`
  names, of the same width on the target. -/
  | strtol (unsigned ll : Bool) (name : StrtolName)
  /-- `strtof` (`float`), `strtod` (`double`), `strtold` (`x86_fp80`) : `f (ptr, ptr)` (C17
  7.22.1.3). -/
  | strtod (f : FTy)
  deriving DecidableEq, Repr

/-- The C prototype of a conversion on the fixed target. -/
def ConvFn.ty : ConvFn → FnTy
  | .atoi => ⟨[.ptr], .int 32, false⟩
  | .atol | .atoll => ⟨[.ptr], .int 64, false⟩
  | .atof => ⟨[.ptr], .fp .double, false⟩
  | .strtol _ _ .internal => ⟨[.ptr, .ptr, .int 32, .int 32], .int 64, false⟩
  | .strtol .. => ⟨[.ptr, .ptr, .int 32], .int 64, false⟩
  | .strtod f => ⟨[.ptr, .ptr], .fp f, false⟩

/-- The conversion stores the end of its subject through its second argument, `endptr`, and may
set `errno` (`strtol`, `strtod` and their siblings); the `ato*` functions store no end, and of
them only `atof` may set `errno` (`Fn.usesErrno`). -/
def ConvFn.hasEnd : ConvFn → Bool
  | .strtol .. | .strtod _ => true
  | _ => false

/-- **The fortified names** (`Fn.chk`, `IR/Sem/Libc/Fortify.lean`): the `__*_chk` functions that a
C library's fortified headers call in place of a string writer or `strlen` (glibc's
`<bits/string_fortified.h>` under `_FORTIFY_SOURCE`; Bionic's `__memccpy_chk` and `__strlen_chk`),
whose last argument, `destlen`, is the compiler's bound on the destination's object
(`__builtin_object_size`). Each checks `destlen`, then runs its base built-in (`ChkFn.base`). Not
`__snprintf_chk` and its siblings, whose base functions are no built-ins. -/
inductive ChkFn where
  | memcpy | memmove | mempcpy | memset | memccpy
  | strcpy | stpcpy | strncpy | stpncpy | strcat | strncat | strlen
  deriving DecidableEq, Repr

/-- The fortified function's name. -/
def ChkFn.name : ChkFn → String
  | .memcpy => "__memcpy_chk"
  | .memmove => "__memmove_chk"
  | .mempcpy => "__mempcpy_chk"
  | .memset => "__memset_chk"
  | .memccpy => "__memccpy_chk"
  | .strcpy => "__strcpy_chk"
  | .stpcpy => "__stpcpy_chk"
  | .strncpy => "__strncpy_chk"
  | .stpncpy => "__stpncpy_chk"
  | .strcat => "__strcat_chk"
  | .strncat => "__strncat_chk"
  | .strlen => "__strlen_chk"

/-- Every fortified function. -/
def ChkFn.all : List ChkFn :=
  [.memcpy, .memmove, .mempcpy, .memset, .memccpy, .strcpy, .stpcpy, .strncpy, .stpncpy, .strcat,
    .strncat, .strlen]

/-- The C prototype of a fortified function on the fixed target: its base function's, then
`size_t destlen` (`ChkFn.ty_base`). -/
def ChkFn.ty : ChkFn → FnTy
  | .memcpy | .memmove | .mempcpy | .strncpy | .stpncpy | .strncat =>
    ⟨[.ptr, .ptr, .int 64, .int 64], .ptr, false⟩
  | .memset => ⟨[.ptr, .int 32, .int 64, .int 64], .ptr, false⟩
  | .memccpy => ⟨[.ptr, .ptr, .int 32, .int 64, .int 64], .ptr, false⟩
  | .strcpy | .stpcpy | .strcat => ⟨[.ptr, .ptr, .int 64], .ptr, false⟩
  | .strlen => ⟨[.ptr, .int 64], .int 64, false⟩

/-- The fortified function writes through its argument `i`: the destination, its first argument
(not `__strlen_chk`'s string). -/
def ChkFn.writesArg (op : ChkFn) (i : Nat) : Bool := i == 0 && op != .strlen

/-- The fortified function reads through its argument `i`: the source, its second argument (not
`__memset_chk`'s byte), and `__strcat_chk`'s, `__strncat_chk`'s and `__strlen_chk`'s first. -/
def ChkFn.readsArg (op : ChkFn) (i : Nat) : Bool :=
  if i == 0 then op == .strcat || op == .strncat || op == .strlen
  else i == 1 && op != .memset && op != .strlen

/-- The fortified function returns a pointer into its first argument: all but `__strlen_chk`. -/
def ChkFn.returnsArg (op : ChkFn) : Bool := op != .strlen

/-- **The POSIX entry** (`Fn.posix`, `IR/Sem/Sys/Posix.lean`): the C library's wrappers of x86-64
Linux's tier-1 system calls, each a call of the kernel's table of FVM's OS library. The names are
POSIX's (`<unistd.h>`, `<sys/stat.h>`, `<time.h>`) and Linux's (`getrandom`, `<sys/random.h>`). -/
inductive PosixFn where
  /-- `ssize_t read(int fd, void *buf, size_t count)` -/
  | read
  /-- `ssize_t write(int fd, const void *buf, size_t count)` -/
  | write
  /-- `int close(int fd)` -/
  | close
  /-- `off_t lseek(int fd, off_t offset, int whence)` -/
  | lseek
  /-- `int fstat(int fd, struct stat *buf)` -/
  | fstat
  /-- `int clock_gettime(clockid_t clock, struct timespec *tp)` -/
  | clock_gettime
  /-- `ssize_t getrandom(void *buf, size_t buflen, unsigned int flags)` -/
  | getrandom
  /-- `pid_t getpid(void)` -/
  | getpid
  /-- `pid_t getppid(void)` -/
  | getppid
  /-- `void _exit(int status)`, and C17's `_Exit`, which is the same call (C17 7.22.4.5) -/
  | exit
  deriving DecidableEq, Repr

/-- The C prototype of a POSIX entry on the fixed target: `int`, `clockid_t`, `pid_t` and
`unsigned int` are `i32`; `size_t`, `ssize_t` and `off_t` are `i64`. -/
def PosixFn.ty : PosixFn → FnTy
  | .read | .write => ⟨[.int 32, .ptr, .int 64], .int 64, false⟩
  | .close => ⟨[.int 32], .int 32, false⟩
  | .lseek => ⟨[.int 32, .int 64, .int 32], .int 64, false⟩
  | .fstat | .clock_gettime => ⟨[.int 32, .ptr], .int 32, false⟩
  | .getrandom => ⟨[.ptr, .int 64, .int 32], .int 64, false⟩
  | .getpid | .getppid => ⟨[], .int 32, false⟩
  | .exit => ⟨[.int 32], .void, false⟩

/-- **The buffer a POSIX entry reads or writes**: the position of its pointer argument, whether
the call writes it (`true`) or reads it, and the position of its length, or the fixed length (the
`struct stat` of 144 bytes, the `struct timespec` of 16). -/
def PosixFn.buffer? : PosixFn → Option (Nat × Bool × (Nat ⊕ Nat))
  | .read => some (1, true, .inl 2)
  | .write => some (1, false, .inl 2)
  | .fstat => some (1, true, .inr 144)
  | .clock_gettime => some (1, true, .inr 16)
  | .getrandom => some (0, true, .inl 1)
  | .close | .lseek | .getpid | .getppid | .exit => none

/-- The POSIX entry may fail and then sets `errno`: all but `getpid`, `getppid` and `_exit`. -/
def PosixFn.mayFail : PosixFn → Bool
  | .getpid | .getppid | .exit => false
  | _ => true

/-- The library functions with built-in semantics. -/
inductive Fn where
  | malloc | calloc | realloc | free
  | new | newArr | delete | deleteArr
  /-- C++14 sized deallocation, `operator delete(void*, std::size_t)` and `operator delete[]`'s
  sized form: as `delete`/`deleteArr`, given the size the allocation asked for. -/
  | deleteSized | deleteArrSized
  | exit | abort | terminate
  /-- `__assert_fail(assertion, file, line, function)`, which the C library's `assert` macro calls
  on a false assertion (C17 7.2.1.1; glibc's and musl's name, LSB's prototype). -/
  | assertFail
  | puts | putchar | printf
  | memcpy | memmove | memset | strlen
  /-- A `<math.h>` function (`LibmFn`) at `double` (`floor`) or `float` (`floorf`). `roundeven` is
  C23's and glibc's, not C17's: the named target fact `roundeven-c23` (`IR/Sem/Libc/Math.lean`). -/
  | math (op : LibmFn) (f : FTy)
  /-- A start built-in (`StartFn`), which only the start link's start function calls. -/
  | start (op : StartFn)
  /-- A string reader (`StrReadFn`): `memcmp`, `strcmp`, `memchr`, `strstr`, `strnlen` … -/
  | strRead (op : StrReadFn)
  /-- A string writer (`StrWriteFn`): `strcpy`, `strncat`, `memccpy`, `strdup` … -/
  | strWrite (op : StrWriteFn)
  /-- A ctype built-in (`CtypeFn`): `__ctype_b_loc`, `isalpha`, `toupper` … -/
  | ctype (op : CtypeFn)
  /-- A conversion (`ConvFn`): `atoi`, `strtol`, `__isoc23_strtoul`, `strtod` … -/
  | conv (op : ConvFn)
  /-- `__errno_location()`, the address of the calling thread's `errno` (glibc's and musl's ABI:
  `errno` is `(*__errno_location())`), which both libraries declare `const`. -/
  | errnoLocation
  /-- A search of the environment (`EnvFn`): `getenv`, `secure_getenv`, `__secure_getenv`. -/
  | env (op : EnvFn)
  /-- A fortified name (`ChkFn`): `__memcpy_chk`, `__strcpy_chk`, `__strlen_chk` … -/
  | chk (op : ChkFn)
  /-- A function of the C library's state (`LibStateFn`): `strtok`, `strtok_r`, `strerror` … -/
  | libState (op : LibStateFn)
  /-- A POSIX entry (`PosixFn`): `read`, `write`, `close` … `_exit`. -/
  | posix (op : PosixFn)
  /-- `long syscall(long number, ...)`, the C library's system call by number, over the raw entry
  (`IR/Sem/Sys/Posix.lean`, `Sys.execSyscall`): glibc's and musl's, not POSIX's or C17's. -/
  | syscall
  deriving DecidableEq, Repr

/-- The built-in a declaration name designates (C names, and the Itanium-mangled C++ ones). -/
def Fn.ofName? : String → Option Fn
  | "malloc" => some .malloc
  | "calloc" => some .calloc
  | "realloc" => some .realloc
  | "free" => some .free
  | "_Znwm" => some .new
  | "_Znam" => some .newArr
  | "_ZdlPv" => some .delete
  | "_ZdaPv" => some .deleteArr
  | "_ZdlPvm" => some .deleteSized
  | "_ZdaPvm" => some .deleteArrSized
  | "exit" => some .exit
  | "abort" => some .abort
  | "_ZSt9terminatev" => some .terminate
  | "__assert_fail" => some .assertFail
  | "puts" => some .puts
  | "putchar" => some .putchar
  | "printf" => some .printf
  | "memcpy" => some .memcpy
  | "memmove" => some .memmove
  | "memset" => some .memset
  | "strlen" => some .strlen
  | "__memcpy_chk" => some (.chk .memcpy)
  | "__memmove_chk" => some (.chk .memmove)
  | "__mempcpy_chk" => some (.chk .mempcpy)
  | "__memset_chk" => some (.chk .memset)
  | "__memccpy_chk" => some (.chk .memccpy)
  | "__strcpy_chk" => some (.chk .strcpy)
  | "__stpcpy_chk" => some (.chk .stpcpy)
  | "__strncpy_chk" => some (.chk .strncpy)
  | "__stpncpy_chk" => some (.chk .stpncpy)
  | "__strcat_chk" => some (.chk .strcat)
  | "__strncat_chk" => some (.chk .strncat)
  | "__strlen_chk" => some (.chk .strlen)
  | "memcmp" => some (.strRead .memcmp)
  | "bcmp" => some (.strRead .bcmp)
  | "strcmp" => some (.strRead .strcmp)
  | "strcoll" => some (.strRead .strcoll)
  | "strncmp" => some (.strRead .strncmp)
  | "strcasecmp" => some (.strRead .strcasecmp)
  | "strncasecmp" => some (.strRead .strncasecmp)
  | "memchr" => some (.strRead .memchr)
  | "memrchr" => some (.strRead .memrchr)
  | "rawmemchr" => some (.strRead .rawmemchr)
  | "strchr" => some (.strRead .strchr)
  | "strrchr" => some (.strRead .strrchr)
  | "strchrnul" => some (.strRead .strchrnul)
  | "strstr" => some (.strRead .strstr)
  | "strpbrk" => some (.strRead .strpbrk)
  | "strspn" => some (.strRead .strspn)
  | "strcspn" => some (.strRead .strcspn)
  | "strnlen" => some (.strRead .strnlen)
  | "strcpy" => some (.strWrite .strcpy)
  | "stpcpy" => some (.strWrite .stpcpy)
  | "strncpy" => some (.strWrite .strncpy)
  | "stpncpy" => some (.strWrite .stpncpy)
  | "strcat" => some (.strWrite .strcat)
  | "strncat" => some (.strWrite .strncat)
  | "mempcpy" => some (.strWrite .mempcpy)
  | "memccpy" => some (.strWrite .memccpy)
  | "bzero" => some (.strWrite .bzero)
  | "strxfrm" => some (.strWrite .strxfrm)
  | "strdup" => some (.strWrite .strdup)
  | "__strdup" => some (.strWrite .strdup)
  | "strndup" => some (.strWrite .strndup)
  | "__strndup" => some (.strWrite .strndup)
  | "__ctype_b_loc" => some (.ctype (.loc .cls))
  | "__ctype_tolower_loc" => some (.ctype (.loc .lower))
  | "__ctype_toupper_loc" => some (.ctype (.loc .upper))
  | "isalnum" => some (.ctype (.is .alnum))
  | "isalpha" => some (.ctype (.is .alpha))
  | "isblank" => some (.ctype (.is .blank))
  | "iscntrl" => some (.ctype (.is .cntrl))
  | "isdigit" => some (.ctype (.is .digit))
  | "isgraph" => some (.ctype (.is .graph))
  | "islower" => some (.ctype (.is .lower))
  | "isprint" => some (.ctype (.is .print))
  | "ispunct" => some (.ctype (.is .punct))
  | "isspace" => some (.ctype (.is .space))
  | "isupper" => some (.ctype (.is .upper))
  | "isxdigit" => some (.ctype (.is .xdigit))
  | "tolower" => some (.ctype (.tolower))
  | "toupper" => some (.ctype (.toupper))
  | "isascii" => some (.ctype (.isascii))
  | "toascii" => some (.ctype (.toascii))
  | "__errno_location" => some .errnoLocation
  | "getenv" => some (.env .getenv)
  | "secure_getenv" => some (.env .secureGetenv)
  | "__secure_getenv" => some (.env .secureGetenvOld)
  | "strtok" => some (.libState .strtok)
  | "strtok_r" => some (.libState .strtokR)
  | "__strtok_r" => some (.libState .strtokRInternal)
  | "strerror" => some (.libState .strerror)
  | "read" => some (.posix .read)
  | "write" => some (.posix .write)
  | "close" => some (.posix .close)
  | "lseek" => some (.posix .lseek)
  | "fstat" => some (.posix .fstat)
  | "clock_gettime" => some (.posix .clock_gettime)
  | "getrandom" => some (.posix .getrandom)
  | "getpid" => some (.posix .getpid)
  | "getppid" => some (.posix .getppid)
  | "_exit" => some (.posix .exit)
  | "_Exit" => some (.posix .exit)
  | "syscall" => some .syscall
  | "atoi" => some (.conv .atoi)
  | "atol" => some (.conv .atol)
  | "atoll" => some (.conv .atoll)
  | "atof" => some (.conv .atof)
  | "strtol" => some (.conv (.strtol false false .c17))
  | "strtoll" => some (.conv (.strtol false true .c17))
  | "strtoul" => some (.conv (.strtol true false .c17))
  | "strtoull" => some (.conv (.strtol true true .c17))
  | "__isoc23_strtol" => some (.conv (.strtol false false .isoc23))
  | "__isoc23_strtoll" => some (.conv (.strtol false true .isoc23))
  | "__isoc23_strtoul" => some (.conv (.strtol true false .isoc23))
  | "__isoc23_strtoull" => some (.conv (.strtol true true .isoc23))
  | "__strtol_internal" => some (.conv (.strtol false false .internal))
  | "__strtoll_internal" => some (.conv (.strtol false true .internal))
  | "__strtoul_internal" => some (.conv (.strtol true false .internal))
  | "__strtoull_internal" => some (.conv (.strtol true true .internal))
  | "strtof" => some (.conv (.strtod .float))
  | "strtod" => some (.conv (.strtod .double))
  | "strtold" => some (.conv (.strtod .x86_fp80))
  | n => ((StartFn.ofName? n).map .start).orElse fun _ => (LibmFn.ofName? n).map fun (op, f) => .math op f

/-- The C prototype on the fixed target. A declaration of the name with another type is not the
built-in. -/
def Fn.ty : Fn → FnTy
  | .malloc | .new | .newArr => ⟨[.int 64], .ptr, false⟩
  | .calloc => ⟨[.int 64, .int 64], .ptr, false⟩
  | .realloc => ⟨[.ptr, .int 64], .ptr, false⟩
  | .free | .delete | .deleteArr => ⟨[.ptr], .void, false⟩
  | .deleteSized | .deleteArrSized => ⟨[.ptr, .int 64], .void, false⟩
  | .exit => ⟨[.int 32], .void, false⟩
  | .abort | .terminate => ⟨[], .void, false⟩
  | .assertFail => ⟨[.ptr, .ptr, .int 32, .ptr], .void, false⟩
  | .puts => ⟨[.ptr], .int 32, false⟩
  | .putchar => ⟨[.int 32], .int 32, false⟩
  | .printf => ⟨[.ptr], .int 32, true⟩
  | .memcpy | .memmove => ⟨[.ptr, .ptr, .int 64], .ptr, false⟩
  | .memset => ⟨[.ptr, .int 32, .int 64], .ptr, false⟩
  | .strlen => ⟨[.ptr], .int 64, false⟩
  | .math op f => ⟨List.replicate op.arity (.fp f), .fp f, false⟩
  | .start op => op.ty
  | .strRead op => op.ty
  | .strWrite op => op.ty
  | .ctype op => op.ty
  | .env _ => ⟨[.ptr], .ptr, false⟩
  | .conv op => op.ty
  | .errnoLocation => ⟨[], .ptr, false⟩
  | .chk op => op.ty
  | .libState op => op.ty
  | .posix op => op.ty
  | .syscall => ⟨[.int 64], .int 64, true⟩

/-- **The built-in a fortified function runs** after its `destlen` check (`Libc.execChk`). -/
def ChkFn.base : ChkFn → Fn
  | .memcpy => .memcpy
  | .memmove => .memmove
  | .memset => .memset
  | .strlen => .strlen
  | .mempcpy => .strWrite .mempcpy
  | .memccpy => .strWrite .memccpy
  | .strcpy => .strWrite .strcpy
  | .stpcpy => .strWrite .stpcpy
  | .strncpy => .strWrite .strncpy
  | .stpncpy => .strWrite .stpncpy
  | .strcat => .strWrite .strcat
  | .strncat => .strWrite .strncat

/-- A fortified function's prototype is its base function's with `size_t destlen` appended. -/
theorem ChkFn.ty_base (op : ChkFn) :
    op.ty = ⟨op.base.ty.params ++ [.int 64], op.base.ty.ret, false⟩ := by
  cases op <;> rfl

/-- The replaceable C++ allocation functions that the default definition of `f` calls, directly or
through another default definition (C++ [new.delete.single], [new.delete.array], *Default
behavior*): `operator delete(void*, size_t)` and `operator delete[](void*)` call
`operator delete(void*)`; `operator delete[](void*, size_t)` calls `operator delete[](void*)`, and
so `operator delete(void*)` when that one is not replaced; `operator new[](size_t)` calls
`operator new(size_t)`. A built-in runs the default definition, so it does not model a module that
defines one of them (a replacement, C++ [replacement.functions]): `Module.replaces?`. -/
def Fn.defaultCalls : Fn → List String
  | .deleteSized | .deleteArr => ["_ZdlPv"]
  | .deleteArrSized => ["_ZdaPv", "_ZdlPv"]
  | .newArr => ["_Znwm"]
  | _ => []

/-- **The replaceable allocation functions whose blocks the default deallocation `f` may be handed**
(C++ [new.delete.single], [new.delete.array]: `operator delete`'s precondition names a block "allocated
by an earlier call to a (possibly replaced) `operator new`", and its default behaviour "reclaims the
storage allocated by the earlier call to `operator new`" **[recalled]**): `operator delete` and its
sized form take `operator new`'s blocks, and `operator new[]`'s (the default `operator new[](n)`
returns `operator new(n)`); `operator delete[]` and its sized form take `operator new[]`'s. A module
that defines one of them hands the built-in default deallocation blocks it cannot tell from others
(`Module.replaces?`). -/
def Fn.pairedAllocs : Fn → List String
  | .delete | .deleteSized => ["_Znwm", "_Znam"]
  | .deleteArr | .deleteArrSized => ["_Znam"]
  | _ => []

/-- **The built-ins that read or set `errno`**: `__errno_location`, and those that set it on a
failure POSIX names (`Libc.errnoSet`): the allocations of the C library (`strdup` and `strndup`
among them), its output functions, the POSIX entries that may fail (`PosixFn.mayFail`),
`syscall()` (on a word that reports an error) and the conversions that report a range error or an
empty subject (`strtol`, `strtod` …, and `atof`, `strtod` in musl, row L07). A module that
declares one of them gets the initial thread's `errno` object from the start link
(`Start.needsErrno`). -/
def Fn.usesErrno : Fn → Bool
  | .errnoLocation | .malloc | .calloc | .realloc | .puts | .putchar | .printf | .syscall => true
  | .posix op => op.mayFail
  | .strWrite op => op.allocates
  | .conv .atof => true
  | .conv op => op.hasEnd
  | _ => false

/-- The built-in `f` frees the block its first argument points to. -/
def Fn.frees : Fn → Bool
  | .free | .realloc | .delete | .deleteArr | .deleteSized | .deleteArrSized => true
  | _ => false

/-- **The built-in `f` makes a system call** through the kernel's table: a POSIX entry
(`Sys.exec`) or `syscall()` (the raw entry's section, `Sys.rawSection`), both in `IR/Sem/Sys/Posix.lean`. The
others leave the process's OS state as it is (`IR/Spec/KeepsOs.lean`). -/
def Fn.callsOs : Fn → Bool
  | .posix _ | .syscall => true
  | _ => false

end Libc

/-- The built-in library function a declaration designates (docs: library functions, "Built-in C
library functions"): its name and C prototype are those of one of `Libc.Fn`. A built-in runs its
semantics (`Sem/Libc.lean`) instead of an environment answer. -/
def Decl.builtin? (dc : Decl) : Option Libc.Fn :=
  (Libc.Fn.ofName? dc.name).filter (·.ty == dc.ty)

/-- **The intrinsic `i` makes a system call**: the raw entry (`Intrinsic.syscall`,
`IR/Sem/Sys/Raw.lean`). -/
def Intrinsic.callsOs : Intrinsic → Bool
  | .syscall .. => true
  | _ => false

/-- **The call `c` makes a system call through the raw entry**: its callee is an intrinsic that
makes one (`Intrinsic.callsOs`). A call of a declaration makes one through its built-in
(`Decl.builtin?`, `Libc.Fn.callsOs`). -/
def Call.callsOs (c : Call) : Bool :=
  match c.callee with
  | .intrinsic i => i.callsOs
  | _ => false

/-- **The module makes no system call**: none of its declarations designates a built-in that
makes one (`Libc.Fn.callsOs`), and no `call` or `invoke` of its functions calls an intrinsic that
makes one (`Call.callsOs`). Its calls then keep the process's OS state (`Module.call_keepsOs`,
`IR/Spec/KeepsOs.lean`). A Boolean, computed from the module. -/
def Module.noOsCalls (m : Module) : Bool :=
  m.decls.all (fun dc => !dc.builtin?.any Libc.Fn.callsOs) &&
  m.funcs.all fun fn => fn.blocks.all fun b =>
    b.insts.all (fun | .call c => !c.callsOs | _ => true) &&
    match b.term with
    | .invoke c .. => !c.callsOs
    | _ => true

/-- **The built-ins LLVM's InferFunctionAttrs gives `allockind`** by name, at the prototype
TargetLibraryInfo accepts (`inferNonMandatoryLibFuncAttrs`, `BuildLibCalls.cpp:543-550` `malloc`,
`:650-654` `realloc`, `:749-753` `calloc`, `:813-817` `free`, unchanged from `llvmorg-23.1.3` to
`llvmorg-23.1.6`): `allockind("alloc,uninitialized")`, `"realloc"`, `"alloc,zeroed"`, `"free"`,
family `"malloc"`. Not the C++ allocation functions, which InferFunctionAttrs leaves without it. -/
def Libc.Fn.allocKindLib : Libc.Fn → Bool
  | .malloc | .calloc | .realloc | .free => true
  | _ => false

/-- **The declaration carries `allockind` as LLVM gives it** (docs: readings of LangRef, "Allocation
calls and progress"): its name and prototype are those of a built-in InferFunctionAttrs gives
`allockind` (`Libc.Fn.allocKindLib`, with the prototype `Decl.builtin?` checks), and it is not
`nobuiltin`, `optnone`, `"no-builtins"` or `"no-builtin-<name>"` (`FnAttrs.noInfer`), under which
InferFunctionAttrs gives it nothing (`InferFunctionAttrs.cpp:29-31`). -/
def Decl.allocKindLib (dc : Decl) : Bool :=
  !dc.attrs.noInfer && dc.builtin?.any Libc.Fn.allocKindLib

/-- The function the module defines that the default definition of the built-in `f` calls
(`Libc.Fn.defaultCalls`), or whose blocks that default deallocation may be handed
(`Libc.Fn.pairedAllocs`), if any. A call to the built-in is then `unsupported` (`envStep`): in the
first case the library's default definition runs the module's replacement, which the built-in would
skip; in the second the default `operator delete` frees a replacement's block, which C++ allows,
and the semantics does not know which blocks the replacement returned. -/
def Module.replaces? (m : Module) (f : Libc.Fn) : Option String :=
  (f.defaultCalls ++ f.pairedAllocs).find? fun n => m.funcs.any (·.name == n)

/-- The module defines a function the default definition of the built-in `f` calls
(`Libc.Fn.defaultCalls`): the call runs code of the module the built-in does not model. -/
def Module.callsReplaced (m : Module) (f : Libc.Fn) : Bool :=
  f.defaultCalls.any fun n => m.funcs.any (·.name == n)

end LLVM2Lean.IR
