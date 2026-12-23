import LLVM2Lean.IR.Syntax.StdLib
import LLVM2Lean.IR.Sem.Libc.Stdlib
import LLVM2Lean.IR.Sem.Libc.Stdio
import LLVM2Lean.IR.Sem.Libc.String
import LLVM2Lean.IR.Sem.Libc.StrRead
import LLVM2Lean.IR.Sem.Libc.StrWrite
import LLVM2Lean.IR.Sem.Libc.Math
import LLVM2Lean.IR.Sem.Libc.Ctype
import LLVM2Lean.IR.Sem.Libc.Conv
import LLVM2Lean.IR.Sem.Libc.Start
import LLVM2Lean.IR.Sem.Libc.Getenv
import LLVM2Lean.IR.Sem.Libc.Fortify
import LLVM2Lean.IR.Sem.Libc.LibState
import LLVM2Lean.IR.Sem.Sys.Posix

/-!
# Built-in library functions

(docs: library functions, "Built-in C library functions"; library functions, "Heap blocks and
allocator families")

A call to an external declaration whose name and C prototype are those of one of these functions
(`Decl.builtin?`, `IR/Syntax/Builtin.lean`), at that prototype, runs its built-in semantics instead
of an environment frame's answer (`envStep`). A call at another type, a K&R shape included, is
`unsupported`, after the call's decided UB (`Callee.resolve`, `Call.targetRefusal?`,
`Code.isBuiltin`). The set is
llubi's twelve (`malloc`, `calloc`, `free`, `_Znwm`, `_Znam`, `_ZdlPv`, `_ZdaPv`, `puts`, `printf`,
`exit`, `abort`, `std::terminate`) plus `realloc`, the sized `operator delete` and `delete[]`
(`_ZdlPvm`, `_ZdaPvm`), `putchar`, `memcpy`, `memmove`, `memset`, `strlen`, `__assert_fail`,
ten `<math.h>` functions at `double` and `float` (`LibmFn`), eighteen string readers
(`StrReadFn`), the twelve string writers (`StrWriteFn`), two of them also under a `__` name,
the environment's three searches (`EnvFn`), the twelve fortified names (`ChkFn`: `__memcpy_chk` …,
`__strlen_chk`), `strtok`, `strtok_r`, `__strtok_r` and `strerror` (`LibStateFn`), and the POSIX
entries `read`, `write`, `close`, `lseek`, `fstat`, `clock_gettime`, `getrandom`, `getpid`,
`getppid`, `_exit` and `_Exit` (`PosixFn`, `IR/Sem/Sys/Posix.lean`), which make their system call
through the kernel's table of FVM's OS library, one kernel critical section per step, and
`syscall()`, the C library's system call by number, through the raw entry (`Sys.execSyscall`,
`IR/Sem/Sys/Posix.lean`). The fixed
target is
x86-64 Linux (docs: modules and global values, "The two targets"): `int` is `i32`, `size_t` is
`i64`. The C standard is C17, Clang's default.

* **Arguments.** The declaration's parameter attributes are checked (`checkArgs`) and their result
  used: a violated `nonnull`/`align`/`range` makes the argument poison, and a **poison argument is
  UB** for every built-in (llubi `Library.cpp`, `executeLibcall`; Clang marks these parameters
  `noundef`).
* **Attributes are claims about C17's behaviour** (LangRef: the declaration's and
  the call site's attributes both apply; docs: library functions, "Attributes on built-in library
  functions"). A built-in's behaviour is fixed, so an attribute it breaks is a false claim, UB as
  for any callee (`prelude`): a `memory(...)` that excludes its writes (`Fn.effects`), `willreturn`
  on a function that ends the program, `readonly`, `writeonly` or `readnone` on an argument it
  writes or reads (`Fn.argEffect`), `nofree` on the argument of a deallocation (`freeGuard`),
  `noreturn` on a built-in that returns, and the declaration's return attributes (`envStep`). A
  `nofree` on the function of a deallocation is UB after the free's own checks (`freeGuard`'s
  result, `fnNofreeWhy`): no sentence of LangRef gives a consequence to breaking a function's
  `nofree`, but LLVM 23.1.6 exploits it (docs: readings of LangRef, "Frees only a function's nofree
  forbids"). A read the call's own `memory(...)` excludes under `none` is UB too (LangRef gives it
  no consequence, LLVM's reading does: `MemEffects.readNoneExcluded?`). A read it excludes under
  `write` (poison in LangRef), and a built-in that may synchronise (`Fn.maySync`) called under
  `nosync` in a module that may run another thread, are `unsupported`, raised after the call's
  decided UB: after the result's checks, before exit processing or a trap (`pending`, `envStep`).
* **Heap** (docs: library functions, "Allocations that may fail"): `malloc`'s success is
  an *internal* choice (`chooseInt`, `allocSucceeds`: answer `1` fails, every other answer succeeds,
  so the zero oracle of the `det` mode succeeds); a failure returns null. The block's address is a
  second one (`Mem.alloc`; docs: pointers, "Block addresses as internal choices"). `operator new`
  fails at answer `1` like `malloc` (or over the interpreter's heap cap); its failure unwinds with
  `std::bad_alloc`, which is not modelled (`unsupported`). Blocks are aligned to 16 (glibc,
  `__STDCPP_DEFAULT_NEW_ALIGNMENT__`, llubi `getMaxAlign`). Deallocation is by family (`Mem.free`).
  The C++ deallocations follow C++'s preconditions (the named target fact `cxx-deallocation`):
  `operator delete` of `malloc`'s memory or `delete[]` of `new`'s, and a sized `operator delete` or
  `delete[]` (C++14) given another size than the allocation asked for, are UB (`cxxMismatch`);
  `free` or `realloc` of `operator new`'s memory, `delete` of `new[]`'s, and an exception object,
  which C++ and the Itanium ABI leave open, are `unsupported` (`cxxUnsettled`); both after LangRef's
  `nofree` (`freeGuard`), and the cases `Mem.free` decides (no block, an interior pointer, a block
  already freed) come first. `realloc(p, 0)` of a non-null `p` is glibc's (the named target fact
  `realloc-zero-frees`): it frees `p` and returns null. A failing `malloc`, `calloc` or `realloc` at
  a nonzero size sets `errno` (POSIX), a write a `memory(...)` without `errnomem: write` makes UB
  (`errnoSet`).
* **`memcpy`/`memmove`/`memset`** follow C17 7.24.1p2 with 7.1.4: every pointer must be valid even
  when `n = 0` (null, freed, dangling: UB), and `memcpy` of overlapping ranges is UB, equal ranges
  included (7.24.2.1p2). The LLVM intrinsics keep LangRef's rules (`Intrinsic.exec`).
* **Strings** (`%s`, `puts`, `strlen`) are read one `i8` load at a time (`Mem.load`): an invalid
  access is the load's UB, and a poison byte is UB (llubi `readStringFromMemory`), tagged `uninit`
  only when it is provably uninitialised (`Mem.readCStr`, `Mem.uninitAt`, `IR/Memory/CStr.lean`).
  A string is bounded by its **block**, not by the C sub-object holding it (a member array of a struct may run on into the next member): the
  memory model has no sub-objects, so reading past a member is not UB here although strict C makes
  it so.
* **String readers** (`StrReadFn`: `memcmp`, `bcmp`, `strcmp`, `strcoll`, `strncmp`, `strcasecmp`,
  `strncasecmp`, `memchr`, `memrchr`, `rawmemchr`, `strchr`, `strrchr`, `strchrnul`, `strstr`,
  `strpbrk`, `strspn`, `strcspn`, `strnlen`) follow the C library's readings
  (`IR/Sem/Libc/StrRead.lean`): `memcmp`, `bcmp` and `memrchr` read their arrays whole; `strncmp`,
  `strncasecmp`, `memchr`, `rawmemchr` and `strnlen` stop at the byte that decides; a string
  argument must be terminated within its object; a comparison's value is an environment choice of
  the right sign. Their results, and `strlen`'s, are computed from the bytes' integer values: a byte
  that is a fragment of a pointer whose address a live `captures` keeps private makes the call
  `unsupported`, after its decided UB (`barCheck`).
* **String writers** (`StrWriteFn`: `strcpy`, `stpcpy`, `strncpy`, `stpncpy`, `strcat`,
  `strncat`, `mempcpy`, `memccpy`, `bzero`, `strxfrm`, `strdup`, `strndup`) follow the same
  readings (`IR/Sem/Libc/StrWrite.lean`): their reads and the destination's checks come first, then
  the `captures` bar on the NUL scans and `memccpy`'s search, then one write; overlapping source and
  destination are UB; `strcat`'s destination object holds the whole result. `strdup` and `strndup`
  allocate as `malloc` and set `errno` when they fail. `strxfrm` with `n` not above the length
  leaves an array of environment-chosen bytes (L20).
* **Fortified names** (`ChkFn`: `__memcpy_chk`, `__memmove_chk`, `__mempcpy_chk`, `__memset_chk`,
  `__memccpy_chk`, `__strcpy_chk`, `__stpcpy_chk`, `__strncpy_chk`, `__stpncpy_chk`,
  `__strcat_chk`, `__strncat_chk`, `__strlen_chk`) run their base built-in after the check of
  `destlen`, their last argument (`IR/Sem/Libc/Fortify.lean`): a call whose base call reaches past
  `destlen` bytes from its destination is UB, although the library's check aborts it; a
  `__memccpy_chk` whose `n` passes `destlen` but whose copy stops within it aborts
  (`Outcome.trap`), as Apple's library does.
* **The environment** (`EnvFn`: `getenv`, `secure_getenv`, `__secure_getenv`) is searched in
  `environ` as the start link sets it and the program leaves it (`IR/Sem/Libc/Getenv.lean`): the
  name and every string compared are read to their NUL, the `captures` bar applies to them, and
  the result points into the matching string, after its `=`, or is null. `secure_getenv` acts as
  `getenv`, the process not being in secure-execution mode (the named assumption
  `start-not-secure`). A module the link has not seen has no `environ`: a call is `unsupported`.
* **The C library's state** (`LibStateFn`; `IR/Sem/Libc/LibState.lean`): `strtok` saves its place
  in a link object, one pointer per process, and `strtok_r` and `__strtok_r` in the caller's
  `*saveptr`; a search reads both strings to their NULs, applies the `captures` bar, writes the NUL
  that ends the token and saves where the next one starts. A null first argument with nothing
  saved is UB, and `strtok`'s first parameter is kept after the call (`ArgEffect.kept`).
  `strerror` returns a fresh block of the C library's family holding glibc's message (the stated
  fact `strerror-glibc-text`) and frees the previous call's, so an access through an earlier result
  is UB (ledger row L14).
* **`printf`** follows C11 §7.21.6.1 on the fixed target: flags `- + space # 0`, a field width, a
  precision, length modifiers `hh h l ll j z t`, conversions `d i u o x X c s p n % f F e E g G`.
  Each argument is checked against the **call site's type** (`EnvFrame.argTys`; an FP value is a
  `Val.int`): a float conversion needs a `double`, an integer conversion an `iN` of the width its
  length modifier implies (`i32` up to `int`), `%c` an `i32`, `%s %p %n` a pointer. An invalid
  conversion specification, a flag or a precision C leaves undefined for the conversion (`#` with
  `d`, a precision with `%c`/`%p`), a missing argument or an argument of the wrong type is UB
  (§7.21.6.1p9). `%.Ns` still needs a pointer valid for one byte. `*` widths, `L`, `%a`, `%lc`,
  `%ls`, and `%p` of a pointer with provenance are
  `unsupported`, as is a result above `INT_MAX`. Floating-point conversions are exact (the decimal
  expansion of the double, rounded half to even, as glibc). `%p`'s form is implementation-defined
  (C17 7.21.6.1p8): glibc's, a named target fact (`--assumptions`' `printf-pointer-form`): `(nil)`
  for a null pointer, `0x%lx` for another pointer without provenance; of a non-null pointer with
  provenance it is `unsupported`, as are `%lc`, `%ls`, `L`, `%a` and, in the interpreter, a width
  or precision over the bulk cap (`Spec.overCap`), after the UB the call decides whatever they
  print (`deferredConv`: a later conversion's, the accesses', a write error's `errno`,
  `noreturn`). A `%n` after one stores a count that is no standard's: nothing after it is read
  (`format`, `strKind`), and the call is refused after the accesses' checks.
* **Signedness.** The IR has no signed or unsigned integer types, only `iN`, so an integer
  argument's bits are printed as the conversion reads them: `%u` of `i32 -1` prints `4294967295`,
  `%d` of `i32 3000000000` prints `-1294967296`, `%c` of `i32 -1294967231` prints `A` (its low
  byte, `0x41`). This is the IR's one meaning, not a gap: clang emits that `%u` call for the
  defined `printf("%u", 4294967295u)` as for the undefined `printf("%u", -1)` (7.21.6.1p9, except
  where 6.5.2.2p6 makes the types compatible), so UB there would make clang miscompile the defined
  program; the C library's UB is the IR's where the IR shows it (`LangRef c46feed:14373-14377`),
  and no LLVM pass reads the argument (`Libc.intArg`).
  A verdict carries back to the C source under the named assumption `format-signedness`, for every
  integer conversion, `%c` among them (docs: library functions, "Built-in calls and their C types").
* **Output** is observable: `puts`, `putchar` and `printf` emit one `Event.out 1 bytes` with exactly
  the bytes written (none when there is nothing to write), and no `extCall`: a built-in is modelled,
  not an opaque call. The bytes go where descriptor 1 leads (`outTarget`): outside stream 1 until a
  system call has run, then the stream of the description the main thread's descriptor table gives
  descriptor 1, and nowhere once it is closed, where a write succeeds or fails as the environment
  answers and writes nothing (a buffered stream's flush fails later); `__assert_fail`'s message
  likewise through descriptor 2. On another thread the output goes to outside streams 1 and 2
  whatever the table holds (`output-off-main-thread`). Standard output is the concatenation of the
  trace's `out 1` events (`Exec.stdout`). **Output may fail** (C17 7.21.7.9p3, 7.21.7.8p3,
  7.21.6.3p3: a write error is part of the contract): an environment answer decides (`writeOrFail`,
  even answers succeed, so the zero oracle is llubi's). On failure the environment chooses the
  prefix written; `puts` and `putchar` return `EOF` (`-1`), `printf` a negative value, and each sets
  `errno` (POSIX `fputc`, `fputs`, `fprintf`; `errnoSet`). On success `puts` returns a nonnegative
  value the environment chooses (`1` at the zero oracle, as llubi), `putchar(c)` returns `(unsigned
  char)c`, `printf` the number of bytes. **Output may not return**: after the call's checks and
  reads, before its effects, an environment answer may end the process (a signal: `Outcome.trap`) or
  block the call for ever (`Res.hang`), unless the call is `willreturn` (`outAct`, `outEnd?`; LLVM
  infers `willreturn` for none of the three), so the UB after such a call is not certain once it is
  reached. The zero oracle goes on.
* **`<math.h>`** (C17 7.12, `LibmFn`): `floor`, `ceil`, `trunc`, `round`, `roundeven`, `rint`,
  `nearbyint`, `fabs`, `copysign`, `sqrt` and their `float` forms (`floorf` …) compute what the
  intrinsics `llvm.floor` … `llvm.sqrt` compute (`FP.roundInt`, `FP.fabs`, `FP.copysign`,
  `FP.sqrt`): C's results are IEEE 754's (C17 F.10), and a NaN result is one of LangRef's NaNs,
  an internal choice (`pick`), since C fixes neither its sign nor its payload. `rint`,
  `nearbyint` and `sqrt` round in the default environment's direction, to nearest with ties to
  even (C17 7.12.9.3-4 and F.10.4.5 give them the current direction): the semantics assumes that
  the floating-point environment stays the default one (`llvm2lean-run --assumptions`
  lists it per call, `fp-default-env`; docs: floating point, "The default environment"). Called from
  a function that is `strictfp` or whose denormal mode is not IEEE, they are refused by the front
  end when called directly (`Elab.checkFpScope`), and `unsupported` when called through a pointer
  (`prelude`, `FnAttrs.fpEnvNonDefault`).
  `sqrt` below zero (`-∞` included, `-0` and NaNs not) is a domain error (C17 7.12.7.5p2):
  `unsupported`, since its result is implementation-defined (7.12.1p2) and whether it sets
  `errno` depends on `math_errhandling`, the target's (`execMath`). They access no memory
  (`Fn.effects`). The transcendental functions are not built-ins: libm does not round them
  exactly.
* **`<ctype.h>`** (C17 7.4, `CtypeFn`; `IR/Sem/Libc/Ctype.lean`): the C locale only. The start
  link adds three constant tables in glibc's encoding and their constant cells, which
  `__ctype_b_loc`, `__ctype_tolower_loc` and `__ctype_toupper_loc` return, accessing nothing, so
  that glibc's inline class tests read them; a table holds the indices `[-1, 255]`, or `[-128,
  255]` under the opt-in target fact `ctype-signed-char` (`SemCfg.ctypeSignedChar`), so an inline
  test outside them reads outside its block. The out-of-line `isalnum` … `isxdigit`, `isblank`,
  `tolower` and `toupper` are UB on an argument outside the same domain (C17 7.4p1); a class test
  that holds returns a nonzero `int`, an environment choice at each call. `isascii` and `toascii`
  are defined on every `int`. They access no memory.
* **Conversions** (C17 7.22.1, `ConvFn`; `IR/Sem/Libc/Conv.lean`): `atoi`, `atol`, `atoll`,
  `atof`, the `strtol` family under C17's, glibc's `__isoc23_` (which read `0b`) and
  `__strto*_internal` names, `strtof`, `strtod` and `strtold`, in the C locale. The string is read
  to its NUL, then the `captures` bar on its bytes; the subject is the longest prefix of the
  expected form, and `*endptr` gets the string advanced past it (the string itself without one),
  UB where it overlaps the string (`restrict`). A base outside 0 and `2..36` is UB; an integer out
  of range gives its limit and `ERANGE`, a negative `strtoul` subject the magnitude negated. A
  floating value is correctly rounded to nearest (`fp-default-env`), `strtold`'s in x87's format;
  overflow and a zero from a nonzero value set `ERANGE`, an inexact result below the least normal
  magnitude `ERANGE` or nothing, an environment choice, as is a NaN's sign and payload. An empty
  subject sets `EINVAL` or nothing, an environment choice. `atoi`, `atol`, `atoll` and `atof` are UB
  where the value does not fit, or where `strtod` would report a range error.
* **Interpreter-only caps** (`SemCfg.heapLimit`, `SemCfg.bulkLimit`, `none` in the reference
  semantics): over the heap cap an allocation fails; a `calloc`/`realloc`/`memcpy`/`memmove`/
  `memset` over the bulk cap is `unsupported`, as is a `printf` conversion whose width or
  precision is over it, which the call treats as one it does not run (`deferredConv`, above).
* `exit(n)` begins exit processing (`Res.exit`): the `__cxa_atexit` handlers run, then the program
  ends with `Outcome.exit n` (`Sem/Env.lean`, `exitStep`); `abort` and `std::terminate` end it
  with `Outcome.trap` at once.
* `__assert_fail(assertion, file, line, function)`, the C library's entry point for a false
  `assert` (glibc's and musl's, the LSB's interface; C17 7.2.1.1p2 specifies only the macro's
  effect, a message on standard error, then `abort`), follows glibc: it writes on standard error,
  as one `Event.out 2` event, glibc's message without the program name,
  ``t.c:5: main: Assertion `x > 0' failed.`` and a newline, the line printed unsigned (`%u`)
  and `main: ` left out when `function` is null; then it aborts (`Outcome.trap`). The strings are
  read whole and bounded by their block, as `puts`'s (`cStr`; the `string-subobject` assumption),
  so an invalid `assertion`, `file` or non-null `function` is UB. The write may fail as any
  output's (`writeOrFail`'s rule, on standard error): the program aborts whatever it wrote.
* **Layout.** `Libc.exec` dispatches once, by family, to `execAlloc` and `execEnd`
  (`Libc/Stdlib.lean`), `execStdio` (`Libc/Stdio.lean`, `printf`'s `format` in
  `Libc/Format.lean`), `execString` (`Libc/String.lean`), `execStrRead` (`Libc/StrRead.lean`),
  `execStrWrite` (`Libc/StrWrite.lean`), `execMath` (`Libc/Math.lean`), `execStart`
  (`Libc/Start.lean`), `execCtype` (`Libc/Ctype.lean`), `execEnv` (`Libc/Getenv.lean`),
  `execConv` (`Libc/Conv.lean`), `execChk` (`Libc/Fortify.lean`), `execLibState`
  (`Libc/LibState.lean`), `Sys.execPosix` and `Sys.execSyscall` (`Sys/Posix.lean`); the
  checks before a built-in runs (`prelude`) and the steps the families share are in
  `Libc/Base.lean`. A proof layer that walks a built-in's run walks one family at a time.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

variable {H : Type} [LHeap H] [Who]

namespace Libc

/-- Run the built-in `f` (external declaration `dc` of the module `m`, environment frame `e`) on
the arguments `prelude` checked: its family's function. The module is read by the built-ins that
return one of the start link's objects (`__ctype_*_loc`, `execCtype`; `strerror`,
`execLibState`) or read one (`environ`, `execEnv`; `strtok`'s saved pointer). -/
def exec (cfg : SemCfg) (m : Module) (f : Fn) (e : EnvFrame) (dc : Decl) (args : List Val) :
    MG H Res :=
  match f with
  | .malloc | .calloc | .realloc | .free | .new | .newArr | .delete | .deleteArr | .deleteSized
  | .deleteArrSized => execAlloc cfg f e dc args
  | .exit | .abort | .terminate | .assertFail => execEnd f args
  | .puts | .putchar | .printf => execStdio cfg f e dc args
  | .memcpy | .memmove | .memset | .strlen => execString cfg f args
  | .strRead op => execStrRead cfg op args
  | .strWrite op => execStrWrite cfg op e dc args
  | .math op t => execMath cfg op t args
  | .start op => execStart op args
  | .ctype op => execCtype cfg m op args
  | .conv op => execConv e dc op args
  | .errnoLocation => execErrno args
  | .env op => execEnv m op args
  | .chk op => execChk cfg op e dc args
  | .libState op => execLibState cfg m op args
  | .posix op => Sys.execPosix cfg op e dc args
  | .syscall => Sys.execSyscall cfg e dc args

/-- **A fortified name runs its base built-in** (`execChk`): `execChkBase` is `exec` of
`ChkFn.base`, so the base function has one implementation. -/
theorem execChkBase_eq (cfg : SemCfg) (m : Module) (op : ChkFn) (e : EnvFrame) (dc : Decl)
    (args : List Val) : execChkBase (H := H) cfg op e dc args = exec cfg m op.base e dc args := by
  cases op <;> rfl

end Libc

end LLVM2Lean.IR
