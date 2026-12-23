import VersoManual
import LLVM2Lean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "Library functions" =>
%%%
tag := "library"
%%%

A module calls functions it does not define, most often those of the C standard library, and
LLVM does not treat these as unknown code: it "treats calls to some functions with names and
arguments that match the standard C99 library as being the C99 library functions", so that
"undefined behavior in C standard library functions recognized by LLVM is also undefined behavior
at the IR level" (LangRef `c46feed`, "'call' Instruction"). A semantics that let such a call do
anything its declaration allows would define that undefined behaviour away, and a safety proof
would hold of a program other than the one LLVM compiles.

This chapter explains which library functions the semantics runs itself, by which standard, and
what becomes of the others: first which function a call means, then what each family of functions
does. It cites C17, ISO/IEC 9899:2018, by clause (C17 7.24.2.1p2); POSIX.1-2024; glibc where C
leaves a choice to the implementation; and C++, ISO/IEC 14882:2020, by section name
(\[new.delete.single\]), with `int` as `i32` and `size_t` as `i64`, as on both targets
({ref "modules-the-one-supported-target"}[The two targets]). A built-in is recognised by its name
and prototype alone, so a module for nvptx64, in the GPU mode, has the same built-ins, `printf` in
a launch aside ({ref "library-printf"}[printf]). LLVM's intrinsics for copying memory and POSIX
threads have sections of their own
({ref "intrinsics-standard-c-library-intrinsics"}[Standard C library intrinsics],
{ref "threads-the-thread-library"}[The thread library]).

```lean -show
namespace LLVM2LeanManual.Library
open LLVM2Lean LLVM2Lean.IR LLVM2Lean.Frontend FVM

/-- Run `main` of the module `src` by the big step `Module.call` at the oracles `o`: the trace's
events and how the run ends, or `none` if the module is refused or the run does not end. -/
def runMain (src : String) (o : Orc := Orc.zero) :
    Option (List Event × Except Outcome Ret) :=
  match elaborateText src with
  | .error _ => none
  | .ok m =>
    match m.wf, m.funcs.findIdx? (·.name == "main") with
    | .ok (), some f =>
      match runAt {} m f [] o with
      | .ret evs (r, _) => some (evs, r)
      | .div _ => none
    | _, _ => none

/-- How a run of `main` in the module `src` ends at the oracles `o`. -/
def runOutcome (src : String) (o : Orc := Orc.zero) : String :=
  match runMain src o with
  | some (_, .ok (.ret (.int _ (.val x)))) => s!"ret {x.toNat}"
  | some (_, .error (.ub _)) => "ub"
  | some (_, .error (.unsupported _)) => "unsupported"
  | some (_, .error .trap) => "trap"
  | some _ => "other"
  | none => "refused or diverges"

/-- The events of that run. -/
def runEvents (src : String) (o : Orc := Orc.zero) : List Event :=
  match runMain src o with
  | some (evs, _) => evs
  | none => []

/-- Whether the front end accepts the module `src` and the checker passes it. -/
def accepted (src : String) : Bool :=
  match elaborateText src with
  | .ok m => match m.wf with
    | .ok () => true
    | .error _ => false
  | .error _ => false
```

# Built in or environment
%%%
tag := "library-built-in-or-environment"
%%%

Outcomes and statuses are those of {ref "semantics-runs-and-outcomes"}[Runs and outcomes]; a
step answers `unsupported` only after the undefined behaviour it decides, but for a few
exceptions, listed in {ref "semantics-refusals-come-after-decided-ub"}[Refusals come after decided
UB]. A call of an unknown function is an _environment frame_, whose steps the environment chooses
within the declaration's attributes ({ref "calls-external-calls-are-environment-frames"}[External
calls are environment frames]); a _named assumption_ is a fact taken as given, listed by
`llvm2lean-run --assumptions` ({ref "limits"}[Limits]); internal choices and the environment's
answers are read from oracles, which answer 0 in the interpreter's default run
({ref "semantics-oracles"}[Oracles]).

When a module calls a function it only declares, the semantics decides what the call does from
the declaration, its name and its type, by the first of these tests that holds:

:::table +header
*
  * the declaration is
  * the call
  * explained in
*
  * a function of the thread library, in the semantics of threads
  * becomes a request to the pool of threads
  * {ref "threads-the-thread-library"}[The thread library]
*
  * a C library function the semantics runs, at its C prototype
  * runs that function's semantics
  * this chapter
*
  * a function of the C++ runtime it models (`__cxa_throw`, `__cxa_atexit`)
  * runs that function's semantics
  * {ref "calls-the-c-exception-runtime"}[The C++ exception runtime]; for `__cxa_atexit`,
    {ref "library-allocation-and-the-ends-of-the-program"}[Allocation and the ends of the program]
*
  * any other function of a standard or runtime library
  * is `unsupported`
  * this chapter
*
  * any other function
  * is an environment frame
  * {ref "calls-external-calls-are-environment-frames"}[External calls are environment frames]
:::

The second test is {name LLVM2Lean.IR.Decl.builtin?}`Decl.builtin?` and the last
{name LLVM2Lean.IR.Decl.isEnvFrame}`Decl.isEnvFrame`; the call's type and the module can still
make a built-in's call `unsupported`.

Three lists of names enter these rules, and each answers one question:

:::table +header
*
  * list
  * what it holds
  * the question it answers
*
  * the built-ins
  * 21 C and C++ library functions and 20 forms of `<math.h>`, each at its C prototype
  * which calls the semantics runs itself
    ({ref "library-built-in-c-library-functions"}[Built-in C library functions])
*
  * the library names
  * every name the C libraries, libstdc++ and the compiler runtimes export, the names reserved to
    them, and the mangled names of C++'s and Rust's standard libraries
  * which declarations are `unsupported` rather than environment frames
    ({ref "library-standard-library-functions-without-a-built-in"}[Standard-library functions
    without a built-in])
*
  * TargetLibraryInfo's table
  * the names and prototypes LLVM recognises as library functions
  * which calls LLVM treats as the library's, and so which definitions the front end refuses,
    but C++'s replaceable allocation functions
    ({ref "library-the-names-llvm-recognises"}[The names LLVM recognises])
:::

Most built-ins are also in LLVM's table. Those outside it, such as `toupper`, `strchrnul`,
`__errno_location` and `__assert_fail`, are built-ins only where the module declares them: a
definition under such a name is the module's function, and its body runs
({ref "library-functions-defined-under-a-c-library-name"}[Functions defined under a C library
name]).

## Built-in C library functions
%%%
tag := "library-built-in-c-library-functions"
%%%

A _built-in_ is a library function whose behaviour the semantics gives itself, from the standard,
instead of asking the environment. The table lists them by family, with ten functions of
`<math.h>` at `double` and at `float`:

:::table +header
*
  * family
  * built-ins
  * section
*
  * allocation
  * `malloc`, `calloc`, `realloc`, `free`; C++'s `operator new`, `operator new[]`,
    `operator delete`, `operator delete[]` and the sized forms of the last two
    (`_Znwm`, `_Znam`, `_ZdlPv`, `_ZdaPv`, `_ZdlPvm`, `_ZdaPvm`)
  * {ref "library-allocation-and-the-ends-of-the-program"}[Allocation and the ends of the program]
*
  * ends of the program
  * `exit`, `abort`, `std::terminate` (`_ZSt9terminatev`), `__assert_fail`
  * {ref "library-allocation-and-the-ends-of-the-program"}[Allocation and the ends of the program]
*
  * strings and memory
  * `memcpy`, `memmove`, `memset`, `strlen`
  * {ref "library-strings-and-memory"}[Strings and memory]
*
  * string readers
  * `memcmp`, `bcmp`, `strcmp`, `strcoll`, `strncmp`, `strcasecmp`, `strncasecmp`, `memchr`,
    `memrchr`, `rawmemchr`, `strchr`, `strrchr`, `strchrnul`, `strstr`, `strpbrk`, `strspn`,
    `strcspn`, `strnlen`
  * {ref "library-strings-and-memory"}[Strings and memory]
*
  * string writers
  * `strcpy`, `stpcpy`, `strncpy`, `stpncpy`, `strcat`, `strncat`, `mempcpy`, `memccpy`, `bzero`,
    `strxfrm`, `strdup` (and `__strdup`), `strndup` (and `__strndup`)
  * {ref "library-strings-and-memory"}[Strings and memory]
*
  * the environment
  * `getenv`, `secure_getenv`, `__secure_getenv`
  * {ref "library-strings-and-memory"}[Strings and memory]
*
  * fortified names
  * `__memcpy_chk`, `__memmove_chk`, `__mempcpy_chk`, `__memset_chk`, `__memccpy_chk`,
    `__strcpy_chk`, `__stpcpy_chk`, `__strncpy_chk`, `__stpncpy_chk`, `__strcat_chk`,
    `__strncat_chk`, `__strlen_chk`
  * {ref "library-strings-and-memory"}[Strings and memory]
*
  * the library's state
  * `strtok`, `strtok_r`, `__strtok_r`, `strerror`, `__errno_location`
  * {ref "library-strings-and-memory"}[Strings and memory]; `__errno_location`:
    {ref "library-attributes-on-built-in-library-functions"}[Attributes on built-in library
    functions]
*
  * output
  * `puts`, `putchar`, `printf`
  * {ref "library-printf"}[printf]
*
  * system calls
  * `read`, `write`, `close`, `lseek`, `fstat`, `clock_gettime`, `getrandom`, `getpid`, `getppid`,
    `_exit` (and `_Exit`), `syscall`
  * {ref "library-system-calls"}[System calls]
*
  * character classes
  * `isalnum`, `isalpha`, `isblank`, `iscntrl`, `isdigit`, `isgraph`, `islower`, `isprint`,
    `ispunct`, `isspace`, `isupper`, `isxdigit`, `tolower`, `toupper`, `isascii`, `toascii`;
    glibc's `__ctype_b_loc`, `__ctype_tolower_loc`, `__ctype_toupper_loc`
  * {ref "library-character-classes"}[Character classes]
*
  * conversions
  * `atoi`, `atol`, `atoll`, `atof`, `strtol`, `strtoll`, `strtoul`, `strtoull` (also under glibc's
    `__isoc23_` and `__strto*_internal` names), `strtof`, `strtod`, `strtold`
  * {ref "library-conversions"}[Conversions]
*
  * mathematics
  * `floor`, `ceil`, `trunc`, `round`, `roundeven`, `rint`, `nearbyint`, `fabs`, `copysign`,
    `sqrt`, and `floorf` to `sqrtf`
  * {ref "library-mathematics"}[Mathematics]
:::

The set holds the twelve functions the reference interpreter implements, the outside interpreter
the semantics is tested against ({ref "fidelity"}[Fidelity]), and more. A small set costs
coverage, not soundness: a missing built-in makes a call `unsupported`, never wrong. Each
built-in is a constructor of {name LLVM2Lean.IR.Libc.Fn}`Libc.Fn`, run by family
({name LLVM2Lean.IR.Libc.exec}`Libc.exec`). Three more, the start built-ins, give `main` its
arguments; only the start link's start function calls them
({ref "modules-the-start-link"}[Modules, "The start link"]).

A declaration is a built-in when its name and its C prototype both match
({name LLVM2Lean.IR.Libc.Fn.ty}`Libc.Fn.ty`). The prototype matters: `declare i32 @malloc(i32)`
is not C's `malloc`, and running C's `malloc` on it would invent the upper half of a 64-bit
argument.

A call whose type differs from its callee's, as in a K&R-style call, does not run the built-in
either. LangRef's rule asks for "names and arguments that match", and on such a call it reads two
ways: the call is not the library's, and the target's calling convention decides what it does; or
it is, and C's undefined behaviour for a call through an incompatible type carries over (C17
6.5.2.2p9). The semantics does not choose: the call is `unsupported`.

## Standard-library functions without a built-in
%%%
tag := "library-standard-library-functions-without-a-built-in"
%%%

A declaration that names a library function without a built-in is not an environment frame: a
call to it is `unsupported`. As an environment frame, `qsort` with an inconsistent comparator (C17
7.22.5p4), or `strcpy` into a short buffer, would be defined, where C makes both undefined, and
LLVM relies on such preconditions: `SimplifyLibCalls`, the library-call simplifier that
InstCombine runs, turns `strcpy` of a constant string into a `memcpy` that assumes the
destination holds it.

The test errs towards `unsupported`: a name wrongly taken for a library's costs a run that stops,
a library function taken for an unknown one a proof that defines its undefined behaviour away. So
the list ({name LLVM2Lean.IR.Decl.isStdLib}`Decl.isStdLib`) is long: every function that glibc
2.39, musl 1.2.5 and the compiler runtimes export, from pinned symbol dumps; the name prefixes
that POSIX, C23 and glibc reserve; the mangled names of the C++ and Rust standard libraries; each
also with a symbol version (`memcpy@GLIBC_2.2.5`). C's `atexit` is among them.

The run answers `unsupported` when the function is called, after the checks that every external
call makes on entry, of its arguments against the declaration's attributes
({name LLVM2Lean.IR.Decl.envRefusal?}`Decl.envRefusal?`). A module that calls `rand`, which C17
defines and the semantics does not run, ends so:

```lean
def randSrc : String := "
declare i32 @rand()
define i32 @main() {
  %r = call i32 @rand()
  ret i32 %r
}"
#guard runOutcome randSrc == "unsupported"
```

## Attributes on built-in library functions
%%%
tag := "library-attributes-on-built-in-library-functions"
%%%

A built-in's behaviour is fixed, so the attributes of its declaration and call site are claims
about it, and a claim it breaks is undefined behaviour, as for any callee
({ref "attributes"}[Attributes and operand bundles]). Clang and LLVM's `InferFunctionAttrs` put
such claims on library declarations, and LLVM optimises on them.

{name LLVM2Lean.IR.Libc.Fn.effects}`Libc.Fn.effects` states what each built-in accesses as a
`memory(...)` would, the allocator's state and the streams being inaccessible memory; the call's
effective `memory(...)` is its declaration's met with its call site's. Before the built-in runs,
and where it frees ({name LLVM2Lean.IR.Libc.prelude}`Libc.prelude`):

- a poison argument is undefined behaviour for every built-in, as under the `noundef` Clang puts
  on their parameters;
- a write that the effective `memory(...)` excludes is undefined behaviour, and so is a read
  where it grants `none`, LLVM's reading
  ({ref "readings-reads-under-a-memory-right-none"}[a read that memory(...) forbids]);
- a guarantee the built-in breaks is undefined behaviour: `willreturn` on `exit`, `readonly` on
  `memset`'s destination, `nofree` on `free`'s argument.

The row is an upper bound, and `memory(...)` is judged on the accesses the call makes
({name LLVM2Lean.IR.Libc.Fn.effectsOn}`Libc.Fn.effectsOn`): LangRef's undefined behaviour is
"writing to the location", which a call that writes nothing does not do. So `memcpy`, `memmove`,
`memset` and `bzero`, and the fortified forms of the first three, called with length 0, access no
argument memory, and a declaration `memory(argmem: read)` or `memory(none)` leaves the call
defined, as it leaves the intrinsic `llvm.memcpy` that LLVM rewrites the call to
({ref "readings-memory-rows-are-upper-bounds"}[A built-in's `memory(...)` row]). With a length
other than 0, and for every other built-in, the row decides.

Where no standard gives an answer, the call is `unsupported`
({name LLVM2Lean.IR.Libc.pending}`Libc.pending`). A read that `memory(...)`, the call's or a
calling function's, allows only under `write` returns poison in LangRef, and what the library does
with poison is no standard's. A built-in that may synchronise through the allocator or a stream,
called under `nosync` in a module that may run another thread
({ref "threads-the-machine-as-a-pool-program"}[The machine as a pool program]), breaks `nosync`
or not depending on that thread, which the call does not see.

A failing allocation or output sets `errno`, as POSIX.1-2024 asks (`malloc()`, `fputc()`): a
`memory(...)` that excludes writing it makes the failing call undefined behaviour. C17 and POSIX
also let a successful call write `errno`, and glibc's may: a `malloc` that succeeds after a failed
attempt may leave it set. The semantics assumes that a successful call does not
(`errno-on-failure-only`, listed once for a module that declares a built-in), an assumption about
the library, not a checked property of glibc.

In a linked program, `errno` is an object: the start link adds the initial thread's, an `int`
that is zero at startup (C17 7.5p3), when the module declares `__errno_location`, a built-in that
sets `errno`, or an external function whose `memory(...)` lets it write `errno` but no other memory
of the module (`errnomem: write` without `other: write`), which the call may then write.
`__errno_location` returns its address and reads no memory, as glibc and musl
declare it (`const`). A failing allocation stores `ENOMEM` (12) there, a failing output an error
number the environment chooses, from 1 to 4095; the store is the call's last access. A module the
link has not seen has no such object: the failure keeps only its check, and `__errno_location` is
`unsupported`, as it is in a thread of a GPU launch.

Each other thread of a linked program has its own object (C17 7.5p2: `errno` has thread storage
duration). The thread's first step allocates it, before its start routine's first instruction: a
4-byte block of the C library's own family, which no program deallocator matches, so that a `free`
of it is UB. It starts at a value the environment chooses, a defined `int` (C17 7.5p3 leaves it
indeterminate; glibc and musl start it at 0). `__errno_location` returns its address in that
thread, and the built-ins store into it. It ends with the thread, at its return or its
`pthread_exit`: an access to it afterwards, from any thread, is UB (C17 6.2.4p2).

An access to the object counts under `memory(...)`'s `errnomem` right (LangRef: "accesses to the
`errno` variable"), and one through a pointer based on an argument also under `argmem`, never under
`other`. LangRef does not make `argmem` and `errnomem` disjoint, and LLVM's alias analysis adds the
rights of each kind a location may belong to. The rule judges the module's own loads and stores
through the address `__errno_location` returns, the built-ins' and the environment's. A store to
`errno` from a function marked `memory(readwrite, errnomem: none)` is UB; one from a function
marked `memory(errnomem: write)` alone is defined, and so is one through its argument from a
function marked `memory(argmem: write)`: Clang infers that attribute for
`void clear(int *p) { *p = 0; }`, and `clear(&errno)` is defined. A read under `errnomem: none` is
UB, as
a read under any right `none` is ({ref "readings-reads-under-a-memory-right-none"}[Reads under a
`memory(...)` right `none`]); a read under `errnomem: write` before the function's own write is
poison. These rules judge the running thread's own object: another thread's, the initial thread's
included, counts as `other`. The `noalias` parameters judge a built-in's store into the object too,
as any access to its block, the other threads' calls included: with `f(int *restrict p)` called as
`f(&errno)`, a store through `p` followed by a built-in that sets `errno` is UB, as is a read
through `p` after it. So is the store while another thread runs `f` on this thread's object, or
after that call returns without happening before the store.

## Built-in calls and their C types
%%%
tag := "library-built-in-calls-and-their-c-types"
%%%

Three of C's preconditions cannot be checked from the IR, which has no signed types or C
sub-objects and does not see the floating-point environment change. They are named assumptions,
listed for each call that relies on one:

- `format-signedness`: an integer argument of `printf` had, in the C source, the type its
  conversion reads, `int` for `%c` and `%d`, `unsigned int` for `%u`. The IR has no signedness:
  Clang emits the same `i32 -1` for the defined `printf("%u", 4294967295u)` as for
  `printf("%u", -1)`, which C makes undefined (C17 7.21.6.1p9). So the IR call is defined and
  prints the argument's bits as the conversion reads them
  ({name LLVM2Lean.IR.Libc.intArg}`Libc.intArg`). The assumption carries the verdict back to the C
  source, and `-Wformat-signedness` discharges it.
- `string-subobject`: a string that `puts`, `strlen`, `printf`'s `%s`, `__assert_fail`, a string
  reader (`strcmp`, `memcmp` …) or a string writer (`strcpy`, `strdup` …) reads ends within its C
  sub-object. The semantics bounds the read by the memory block, so a member array of
  a structure without its terminating zero runs on into the next member.
- `c-locale`: the program runs in the "C" locale, the one a C program starts in. `strcoll` compares
  as `strcmp`, `strcasecmp` and `strncasecmp` compare the bytes converted to lower case, and
  `strxfrm` transforms a string to itself. A call
  of `setlocale` is an external call the semantics does not follow.
- `fp-default-env`: `rint`, `nearbyint`, `sqrt` and `printf`'s floating-point conversions run in
  the default floating-point environment, rounding to nearest
  ({ref "floating-point-the-default-environment"}[The default environment]).

On the first two the semantics is more defined than the C source; the assumption names the gap
rather than hiding it.

# The names LLVM recognises
%%%
tag := "library-the-names-llvm-recognises"
%%%

LangRef's rule covers calls "with names and arguments that match the standard C99 library", and
gives no list. What LLVM recognises is the table of TargetLibraryInfo, the analysis that tells its
passes which library functions a target has, at which prototypes. The semantics reads that table,
generated from `TargetLibraryInfo.td` at the commit of the pinned LangRef, accepting every type for
the few functions whose prototype LLVM checks by hand
({name LLVM2Lean.IR.StdLib.tliRecognises}`StdLib.tliRecognises`). A `...` in the table's prototype
matches a variadic declaration whatever fixed parameters remain, as in LLVM's own check
(`TargetLibraryInfo.cpp:1157-1164` at `llvmorg-23.1.6`), so `@printf(ptr, i32, ...)` has the
library's prototype.

Reading "match" as LLVM's table is a reading of LangRef ({ref "readings"}[Readings of LangRef]),
which follows the compiler. It decides the calls LLVM does not recognise and the definitions under
a library's name, in the next two sections.

## Functions linked under a C library name
%%%
tag := "library-functions-linked-under-a-c-library-name"
%%%

LLVM does not recognise a call when the declaration or the call site is `nobuiltin` and the call
site is not `builtin` (LangRef `c46feed`, "Function Attributes"), or when the calling function
carries `"no-builtins"` or `"no-builtin-<name>"`, the attributes Clang's `-fno-builtin` options
set ({name LLVM2Lean.Frontend.Elab.unrecognisedLibCall?}`Elab.unrecognisedLibCall?`).

Such a call to a declared built-in still runs the built-in. Not recognising a call only stops the
compiler from assuming what the callee does; at run time the call reaches the function linked
under the name, whose undefined behaviour is unchanged. That this function is the C library's is
the named assumption `library-linked`, listed per call. So `memcpy` called `nobuiltin`
keeps C17's undefined behaviour on overlapping ranges. A defined function's body runs,
when the next section accepts it.

# Functions defined under a C library name
%%%
tag := "library-functions-defined-under-a-c-library-name"
%%%

A module may also define a function under a library's name. LLVM may compile a call to it that
it recognises as the library's, so running the body would drop the library's undefined behaviour
wherever the body defines the case: a `memcpy` written as a loop over bytes is defined on
overlapping ranges, and C's is not.

So the front end refuses a definition whose name and prototype are LLVM's
({name LLVM2Lean.Frontend.Elab.libraryProto}`Elab.libraryProto`), other than `malloc`, `calloc`,
`strdup` and `strndup` (below), when LLVM may recognise a call to it, that is when:

- a direct call to it is `builtin`, or is not `nobuiltin` while the definition is not `nobuiltin`
  either, unless the calling function carries `"no-builtins"` or `"no-builtin-<name>"`, which
  TargetLibraryInfo reads per calling function, and LLVM's inliner cannot move the call into a
  function without them; or
- its address is used other than as a direct callee, and the definition is not `nobuiltin`, since
  LLVM may make an indirect call to it direct.

The inliner moves a call across those strings only when its function is `alwaysinline` or an
`alwaysinline` call site may reach that function
({name LLVM2Lean.Frontend.Elab.callsStayIn}`Elab.callsStayIn`). An alias under such a name is
refused too
({name LLVM2Lean.Frontend.Elab.checkLibcDefinitions}`Elab.checkLibcDefinitions`). Under a C
library name outside LLVM's table, or at another prototype, the body runs, and `--assumptions`
lists the definition. That holds for a built-in's name too, such as `toupper` or `strchrnul`: LLVM
does not recognise the name, and a built-in runs only for a declaration, so a call to the
definition enters its body. For `strlen`, which returns an `i64`, C's `size_t`:

:::table +header
*
  * the module
  * what a call of `strlen` runs
*
  * declares `strlen`
  * the built-in, also for a call LLVM does not recognise (`library-linked`)
*
  * defines `strlen` returning `i64`, and calls it directly
  * nothing: the front end refuses the module
*
  * defines `strlen` returning `i64`, and calls it only `nobuiltin`, or only in `"no-builtins"`
    functions that nothing inlines
  * the body
*
  * defines `strlen` returning `i32`
  * the body: this is not the library's prototype
:::

```lean
def strlenDef (ret site : String) : String := s!"
define {ret} @strlen(ptr %s) \{
  ret {ret} 0
}
define {ret} @f(ptr %s) \{
  %n = call {ret} @strlen(ptr %s){site}
  ret {ret} %n
}"
-- The library's prototype, a direct call: refused.
#guard !accepted (strlenDef "i64" "")
-- The same, the call `nobuiltin`: accepted, the body runs.
#guard accepted (strlenDef "i64" " nobuiltin")
-- Another prototype: accepted, the body runs.
#guard accepted (strlenDef "i32" "")
```

A definition under a library name can also be reached by a call LLVM writes itself, which the
module's source never contains. For `malloc`, `calloc`, `strdup` and `strndup`, the C names of
LLVM's allocation tables
({name LLVM2Lean.Frontend.Elab.allocLibName}`Elab.allocLibName`), LLVM writes such calls in
three ways, and the front end refuses each
({name LLVM2Lean.Frontend.Elab.checkEmittedCalls}`Elab.checkEmittedCalls`):

- `X1`: dead-store elimination turns `malloc` followed by a zeroing `memset` into `calloc`,
  whatever the `nobuiltin` of the call, so the module's `calloc` runs where the source calls
  `malloc`. The module defines `calloc` at the library's prototype, and a function whose
  library-call info has `malloc` and `calloc` calls `malloc` or may, through an address use;
- `X2`: InstCombine turns `realloc(NULL, n)` into `malloc(n)`, which runs the module's `malloc`.
  The module defines `malloc`, and a call of `realloc` is recognised or its address is used;
- `X3`: LLVM turns `strndup` of a short constant string into `strdup`, which runs the module's
  `strdup`. The module defines `strdup`, and a call of `strndup` is recognised or its address is
  used.

Where the module defines the function, LLVM also writes the library function's attributes onto
the definition (`memory`, `allockind`, `allocsize`, `noalias`), which bind every call of it. The
routes come from folds that run after other passes have changed the code, so no run of the source
decides them, and the refusal is the exact answer. Two more routes reach these names, and the
front end refuses them too, with the replaceable C++ names' rules (below):

- `X7`: a local (`internal` or `private`) definition under one of the four names at another
  prototype, which a pass may make the library's. Dead-argument elimination removes parameters,
  and argument promotion turns a pointer parameter into a value, so the library's parameters must
  be among the definition's, in order, and the return type the library's: `internal ptr @malloc(i64
  %n, i32 %dead)` is refused, `private ptr @malloc(i32 %p)` is kept (no pass widens `i32`);
- `X10`: an alias with the name of a library function, but for these four. GlobalOpt renames a
  local aliasee to the alias's name. Under one of the four names the alias gives the local aliasee
  that effective name, which every route above reads
  ({name LLVM2Lean.Frontend.Elab.effectiveNames}`Elab.effectiveNames`); an alias over an
  external aliasee gives no route, since LLVM keeps the call through the alias.

Where none of these applies, the module's own recognised call of its `malloc` or `calloc` runs
the module's body, as the semantics runs it. A recognised call of its `strdup` or `strndup` runs
the body too, but under the named assumption `libc-replacement` (below), not exactly: LLVM's
MemoryBuiltins table treats both as allocators (an unused call may be erased, the result is a
fresh block), which has no form in the semantics
({name LLVM2Lean.Frontend.Elab.strdupRecognised}`Elab.strdupRecognised`). `X3` is not part of it: a
call of `strndup` that may become a call of the module's `strdup` is refused.

One more route stays. Dead-store elimination turns a call of the module's `malloc` followed by a
zeroing `memset` into a call of the C library's `calloc`, where the semantics runs the module's
`malloc`. That needs `malloc` defined at the library's prototype, `calloc` a name LLVM can emit
(no global or alias holds it, and a function under it is at the library's prototype), and a
function other than `calloc` that may call `malloc` with `malloc` and `calloc` in its library-call
info ({name LLVM2Lean.Frontend.Elab.mallocSwapLive}`Elab.mallocSwapLive`). The semantics gives
such a module the meaning of that swap under the named assumption `libc-replacement`: the
module's `malloc` behaves as the C library's, so the result is a block the library's `free` and
`realloc` accept, it touches only memory the library function may touch (its arguments, the
blocks it returns, and allocator state that only the allocator's functions read or write), and
its behaviour is undefined where the library function's is, nowhere for `malloc`. The same
assumption covers the module's own `strdup` and `strndup` that a recognised call reaches. C17 makes a
program that defines one of these names undefined (7.1.3: the C library's names are reserved with
external linkage). `--assumptions` lists `libc-replacement`, with the `malloc` and the
`strdup` or `strndup` in `libc_replacements`
({name LLVM2Lean.Frontend.Elab.libcReplacements}`Elab.libcReplacements`).

For the other library functions the assumption covers only the calls LLVM writes, and not the
module's own: the byte-loop `memcpy` above is defined on overlapping ranges, so a recognised call
of such a definition stays refused, which keeps the library's undefined behaviour at the module's
calls.

LLVM 23.1.6 writes calls of other library functions in place of code that does not call them
({name LLVM2Lean.Frontend.Elab.emitRoutes}`Elab.emitRoutes`):

- the library-call simplifier rewrites a recognised call: `printf("hi\n")` into `puts("hi")`,
  `fprintf` into `fwrite`, `fputs` or `fputc`, `sprintf` into `strcpy`, `strcat` into `strlen`,
  `strcmp` into `memcmp`, `memcmp` into `bcmp`, `pow(2.0, x)` into `exp2(x)`, and a `double`
  function of a `float` into its `float` form;
- LoopIdiomRecognize turns a loop into a call of `strlen` or `wcslen`, and MergeICmps a chain of
  comparisons into one of `memcmp`;
- the back end calls `memcpy`, `memmove` and `memset` for those intrinsics, which the middle end
  also writes for loops and stores, `fmod` for `frem`, and a mathematical function for its
  intrinsic (`floor` for `llvm.floor` without SSE4.1).

The middle end writes such a call only where the emitting function's library-call info has the
name (no `"no-builtins"` or `"no-builtin-<name>"`) and the module's function of that name is at
TargetLibraryInfo's prototype, `nobuiltin` or not. It then gives that function the library's
attributes (`memory`, `nocapture`, `noundef`, `willreturn`). The back end reads neither the
attributes nor the prototype. The call runs the module's body where the semantics runs the
source's own construct, the built-in `printf` or the loop, with that construct's undefined
behaviour. So the front end
({name LLVM2Lean.Frontend.Elab.checkLibcEmitted}`Elab.checkLibcEmitted`):

- accepts the module under `libc-replacement` when only calls LLVM writes reach the definition,
  or when only the back end calls it: the body behaves as the library function on each call LLVM
  writes, which LLVM writes only where the library function is defined; `libc_replacements` lists
  the definition;
- refuses it when the middle end may call the definition and the module also calls it, aliases it
  or uses its address: the attributes LLVM writes bind those calls, where the semantics runs the
  body;
- refuses a definition the back end calls at another prototype, the definition of a runtime
  function the back end calls (`__udivti3` for an `i128` division, `__extendhfsf2` for `half`),
  which no C library assumption covers, and a `"modular-format"` attribute that names a
  definition.

A call through an alias, an `invoke` and a use of the address count as above. Compiled at `-O2` by
LLVM 23.1.6, a C program that defines `puts` and calls `printf("hi\n")` runs its own `puts`; at
`-O0`, or with `-fno-builtin`, it prints `hi`.

```lean
def putsRoute (call : String) : String := s!"
@s = constant [4 x i8] c\"hi\\0A\\00\"
declare i32 @printf(ptr, ...)
define i32 @puts(ptr %p) \{
  ret i32 0
}
define i32 @main() \{
  %r = call i32 (ptr, ...) @printf(ptr @s)
{call}  ret i32 0
}"
-- Only LLVM's call reaches `puts`: accepted, under `libc-replacement`.
#guard accepted (putsRoute "")
-- The module calls `puts` too, `nobuiltin`: refused.
#guard !accepted (putsRoute "  %q = call i32 @puts(ptr @s) nobuiltin\n")
```

For C++'s replaceable allocation functions, and for an alias under another library name, the front
end refuses the module ({name LLVM2Lean.Frontend.Elab.checkEmittedCalls}`Elab.checkEmittedCalls`),
even where the definition is `nobuiltin`. A call counts as written, `invoke` included, and so does a
use of the function's address, since a call through it may be made direct and recognised:

- `X5` and `X9`: the module defines a replaceable C++ `operator delete` (`X5`) or `operator new`
  (`X9`) at the prototype LLVM knows, and a call of it is recognised. LLVM erases an unused new,
  and turns a delete of a dead argument into unreachable code, so the call is not run as written.
- `X6`: the address of such a definition is used. An indirect call through it may be made direct,
  and then recognised. A `nobuiltin` definition is kept when no indirect call is `builtin`.
- `X10`: an alias has the name of a library function other than the four above (which read the
  aliasee's effective name), a C++ allocation function included. GlobalOpt renames the local aliasee to the alias's name, and LLVM then
  recognises calls of it. A call through an alias counts as a call of its aliasee in `X5` to `X9`.
- `X7`: a local (`internal` or `private`) function is defined under the name of a C++ allocation
  function at another prototype. Dead-argument elimination changes the prototype of a local
  function, and the function may then match the prototype LLVM recognises.

A direct call at a type other than the definition's is an indirect call in the semantics, which
answers `unsupported` when it runs, so it needs no refusal here (`X8`).

Declaring the function, or a call that LLVM does not recognise, keeps the module.

C++'s replaceable allocation functions are the exception to the definition refusal: C++ lets a
program define its own `operator new` and `operator delete` (\[replacement.functions\]), so the
front end accepts them, unless `X5`, `X6`, `X7` or `X9` applies, and the semantics runs them
under the named assumption `cxx-replacement`, that a replacement behaves as C++ requires. A call
of a replacement that LLVM recognises is refused (`X5`, `X9`), because LLVM may drop it or treat
it as the built-in; a call marked `nobuiltin` is not recognised, and runs the module's definition
as written. No assumption like `libc-replacement` covers these routes: C++ lets a replacement do
more than the library's function (count or log its calls), so it need not behave as the library's,
and a recognised call that LLVM erases or makes unreachable does not run it.

The rule shows in the validation ({ref "fidelity"}[Fidelity]): when a test program calls one of
the five built-ins its small C library defines, the semantics gets the library without those
definitions, which stay declarations.

# Allocation and the ends of the program
%%%
tag := "library-allocation-and-the-ends-of-the-program"
%%%

These are `<stdlib.h>`'s functions, with `assert`'s and C++'s beside them. `exit(n)` runs the
handlers the program registered with `__cxa_atexit`, then ends the run with the outcome `exit n`.
`abort` and `std::terminate` end the run with a trap at once; `std::terminate` is also where an
exception that escapes `main` goes
({ref "calls-uncaught-exceptions-cleanups-then-trap"}[Uncaught exceptions]).
Each of them first emits one event `signaled 6`, death by signal 6 (`SIGABRT`), which is what the
native `abort()` does; the trap follows it, so the event is the last of the run
({name LLVM2Lean.IR.Event}`Event`).
`__assert_fail`, which a false `assert` calls, writes glibc's message, without the program's
name, on standard error as one `out 2` event, such as
``t.c:5: main: Assertion `x > 0' failed.``, then aborts, with `signaled 6` after the message
({name LLVM2Lean.IR.Libc.execEnd}`Libc.execEnd`).

`__cxa_atexit(f, p, d)`, with which Clang registers a global object's destructor, records the
call `f(p)` and returns 0 (Itanium C++ ABI, §3.3.6); the real function fails only when it cannot
allocate, which would only remove behaviours. When `exit` is called or the entry function
returns, the recorded calls run as callbacks ({ref "calls-callbacks"}[Callbacks]), the latest
first, and one recorded meanwhile runs next (C17 7.22.4.4p3). A handler that is no function, such
as null or poison, is undefined behaviour (C17 7.1.4p1); one at a nonzero address without
provenance, of another type than `void (ptr)`, with ABI attributes or a `writable` parameter, or
that may return twice is `unsupported` ({name LLVM2Lean.IR.exitStep}`exitStep`), and so are
`__cxa_thread_atexit`, `__cxa_thread_atexit_impl` and `__cxa_finalize`.

## Heap blocks and allocator families
%%%
tag := "library-the-heap-and-allocator-families"
%%%

Each heap block records the family of the function that made it: `malloc` (with `calloc` and
`realloc`), `operator new`, `operator new[]`, and the C++ runtime's for exception objects
({ref "memory-blocks"}[Blocks]). A deallocation first meets the memory's own checks: no block, a
pointer into the middle of a block, and a block already freed are undefined behaviour
({ref "memory"}[Memory]). Then comes the family's check: `free` of a pointer that no C allocation
function returned is undefined behaviour ({ref "memory-lifetime"}[Lifetime]), except a C++ block,
whose pairing C++ leaves open ({ref "library-allocator-family-mismatches"}[Allocator family
mismatches]).
`realloc` reads the old block, then frees it, as C17 7.22.3.5p2 orders
({name LLVM2Lean.IR.Libc.execAlloc}`Libc.execAlloc`).

Before those checks, `free`, `operator delete` and `realloc` read a pointer equal to null as null
({name LLVM2Lean.IR.Libc.deallocArg}`Libc.deallocArg`). A `getelementptr` without `inbounds` can
move a heap pointer to address 0; freeing it then does nothing, and `realloc` of it is `malloc`,
as C17 says for null (7.22.3.3p2, 7.22.3.5p3). The test is `icmp`'s own, the address of
the pointer's block plus its offset, so `icmp eq p, null` and the deallocation agree in every run.
LLVM relies on this reading for `free`: under `minsize`, InstCombine turns `if (p != null) free(p)`
into `free(p)` (`tryToMoveFreeBeforeNullTest`, `InstructionCombining.cpp:4077` at
`llvmorg-23.1.6`), which is sound only if every pointer equal to null frees nothing.
`operator delete` and `realloc` read the pointer the same way, so that the three agree.

Where C leaves a choice to the implementation, the semantics takes glibc's: `realloc(p, 0)` of a
non-null `p` frees the block and returns null (C17 7.22.3p1; `realloc-zero-frees`), and blocks
are aligned to 16 bytes.

A module may replace `operator new` or `operator delete`, as
{ref "library-functions-defined-under-a-c-library-name"}[Functions defined under a C library name]
says. The built-ins run the library's default forms, which call one another: the default
`operator new[]` calls `operator new`. A built-in whose default form would call the module's
replacement would skip the module's code, and a default deallocation, in a module that defines
an allocation function whose blocks it may be handed, cannot tell how its block was made: both
calls are `unsupported`
({name LLVM2Lean.IR.Module.replaces?}`Module.replaces?`), not undefined behaviour, since C++
allows the replacement.

## Allocations that may fail
%%%
tag := "library-allocations-that-may-fail"
%%%

C lets `malloc` fail at any size, and a program that writes through the result without checking
it has undefined behaviour on the failing path. A safety proof must cover that path, so whether an
allocation succeeds is an internal choice, which C leaves to the implementation: answer `1` fails
and every other answer succeeds ({name LLVM2Lean.IR.Libc.allocSucceeds}`Libc.allocSucceeds`).
A failing `malloc`, `calloc` or `realloc` returns null and, at a nonzero size, sets `errno`.

A failing `operator new` would throw `std::bad_alloc`, which the semantics does not model: it is
`unsupported`. A safety claim therefore holds of no program that calls the library's
`operator new` or `operator new[]`; a replacement runs its own body. The interpreter's heap cap
(`--max-mem`), which the default configuration, {name LLVM2Lean.IR.SemCfg.exact}`SemCfg.exact`,
does not set, makes an allocation over it fail, and `operator new` over it `unsupported`.

This module runs at the zero oracles, then at oracles that answer 1 to every internal
choice: in the first run the store writes a fresh block, in the second it writes through null.

```lean
def mallocStore : String := "
declare ptr @malloc(i64)
define i32 @main() {
  %p = call ptr @malloc(i64 4)
  store i32 1, ptr %p
  ret i32 0
}"
#guard runOutcome mallocStore == "ret 0"
#guard runOutcome mallocStore { Orc.zero with int := fun _ => 1 } == "ub"
```

## Allocator family mismatches
%%%
tag := "library-allocator-family-mismatches"
%%%

Across families, C++ decides some pairs and leaves others open, and the semantics follows it,
under the named assumption `cxx-deallocation`, that C++'s deallocation functions behave as the
standard says:

- Where C++ forbids the pair, the call is undefined behaviour
  ({name LLVM2Lean.IR.Libc.cxxMismatch}`Libc.cxxMismatch`): `operator delete` of `malloc`'s block,
  `operator delete[]` of `operator new`'s, or a sized `operator delete` given another size than
  the allocation asked for.
- Where C++ leaves the pair open, the call is `unsupported`
  ({name LLVM2Lean.IR.Libc.cxxUnsettled}`Libc.cxxUnsettled`): `free` of `operator new`'s block,
  since whether the default `operator new` calls `malloc` is unspecified; `operator delete` of
  `operator new[]`'s block; and the deallocation of an exception object, whose allocation the
  Itanium C++ ABI does not specify.

For `operator new[]`'s block, `operator delete` asks for a block that `operator new` allocated,
and the default `operator new[]` gets its block from `operator new`: the block qualifies if
"allocated" names that inner call, and not if it names the program's call.

# Strings and memory
%%%
tag := "library-strings-and-memory"
%%%

`memcpy`, `memmove` and `memset` follow C17, not LangRef's intrinsics. C17 7.24.1p2, with 7.1.4,
asks every pointer argument to be valid even when the length is zero, so a null pointer, one into
a freed or dead block, a block a `tail` call hides or past a block's end, and a destination in
read-only memory are undefined behaviour at length 0
({name LLVM2Lean.IR.Mem.checkRecC}`Mem.checkRecC`). A dead block is undefined behaviour for a
read too (C17 6.2.4p2). C settles here what LangRef leaves open, as llubi's reading does for a
`load` or `store` of no byte, which a hidden block leaves `unsupported`
({ref "memory-blocks"}[Blocks]); LangRef's intrinsics of length 0 are no-ops. And `memcpy` of
overlapping ranges is
undefined behaviour, equal ranges included (7.24.2.1p2). LangRef's `llvm.memcpy` allows equal
ranges ({ref "intrinsics-standard-c-library-intrinsics"}[Standard C library intrinsics]). Clang
compiles a call of `memcpy` to the intrinsic unless its built-ins are off (`-fno-builtin`,
`-ffreestanding`), so C's rule applies to the calls that stay calls of `@memcpy`:

```lean
def copySelf (copy : String) : String := s!"
declare ptr @memcpy(ptr, ptr, i64)
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
define i32 @main() \{
  %p = alloca i32
  store i32 7, ptr %p
  {copy}
  %v = load i32, ptr %p
  ret i32 %v
}"
#guard runOutcome (copySelf "call ptr @memcpy(ptr %p, ptr %p, i64 4)") == "ub"
#guard runOutcome
  (copySelf "call void @llvm.memcpy.p0.p0.i64(ptr %p, ptr %p, i64 4, i1 false)") == "ret 7"
```

The modules differ only in the callee: C's `memcpy` of a range onto itself is undefined
behaviour, the intrinsic's leaves the 7.

A string is read one byte load at a time ({name LLVM2Lean.IR.Libc.cStr}`Libc.cStr`), bounded by
the block that holds it, not by its C sub-object (`string-subobject`): an invalid byte is the
load's undefined behaviour, and a poison byte is undefined behaviour too. `strlen`, `puts`,
`printf`'s format and its `%s` all read strings so
({name LLVM2Lean.IR.Libc.execString}`Libc.execString` runs the string and memory functions).

The string readers ({name LLVM2Lean.IR.Libc.execStrRead}`Libc.execStrRead`: `memcmp`, `bcmp`,
`strcmp`, `strcoll`, `strncmp`, `strcasecmp`, `strncasecmp`, `memchr`, `memrchr`, `rawmemchr`,
`strchr`, `strrchr`, `strchrnul`, `strstr`, `strpbrk`, `strspn`, `strcspn`, `strnlen`) follow the
C library's readings:
- `memcmp`, `bcmp` and `memrchr` read their arrays whole, so both objects must hold `n` bytes even
  when the first bytes differ.
- `strncmp` and `strncasecmp` stop after the first difference, a NUL or `n` bytes; `memchr` after
  the first match or `n` bytes; `strnlen` after the NUL or `maxlen` bytes. Bytes past the stop need
  not exist.
- Every other pointer argument is a string, which must end within its object even when the result
  is decided earlier.
- A comparison returns an `int` of the sign C fixes, its value an environment choice: `-1`, `0` or
  `1` at the zero oracle. LLVM folds constant comparisons to these values, and the C libraries
  return byte differences.

These functions and `strlen` compute their result from the bytes' integer values. A byte that is
a fragment of a pointer whose address a live `captures` keeps private is read as address bits, so
the call is refused, as an integer load of the byte is
({name LLVM2Lean.IR.Libc.barCheck}`Libc.barCheck`). A copy (`memcpy`) reads no address.

The string writers ({name LLVM2Lean.IR.Libc.execStrWrite}`Libc.execStrWrite`: `strcpy`, `stpcpy`,
`strncpy`, `stpncpy`, `strcat`, `strncat`, `mempcpy`, `memccpy`, `bzero`, `strxfrm`, `strdup`,
`strndup`) read first and write last:
- A source string must end within its object. `strncpy`, `stpncpy`, `strncat` and `strndup` stop
  at the NUL or after `n` bytes, and `memccpy` after the first byte equal to `c` or `n` bytes.
- The destination's checks come before any write. `strcat`'s and `strncat`'s destination object
  must hold the whole result.
- A source and a destination that overlap are undefined behaviour (C17 7.24.2.3p2 and its
  siblings).
- A result that is a range of the source is copied as `memcpy` copies, so a pointer's bytes keep
  their provenance. Bytes the source does not hold, such as `strncpy`'s NUL padding, are stored
  with the bytes read, as integers.
- The NUL scans and `memccpy`'s search apply the `captures` bar. The copies do not.
- `strdup` and `strndup` allocate as `malloc` does, a block `free` frees. A failure returns null
  and sets `errno` to `ENOMEM`.
- `strxfrm` runs in the "C" locale (`c-locale`), where a string transforms to itself. With `n`
  not above the length, C leaves the array's contents indeterminate: its `n` bytes are an
  environment choice, none written at the zero oracle.

`getenv` searches `environ` as the start link sets it and the program leaves it
({name LLVM2Lean.IR.Libc.execEnv}`Libc.execEnv`). It reads the name to its NUL, then `environ`,
then each pointer of the array and its string to its NUL, until the string that starts with the
name and an `=`, or the null pointer that ends the array. It returns a pointer to the byte after
that `=`, or null; a null `environ` and an empty name give null. Every read is checked as a string
reader's, and the `captures` bar applies to the name and to every string read. A name that
contains `=` names no variable: musl returns null, glibc compares it as any name, and the call is
`unsupported` where the two differ. `secure_getenv` and `__secure_getenv` act as `getenv`, since
the start state is not a set-user-ID program (the named assumption `start-not-secure`). In a
module the link has not seen, there is no `environ` to search, and a call is `unsupported`.

A store through the result into the start state's environment is undefined behaviour: C17
7.22.4.6p4 forbids modifying the string, and POSIX.1-2024 exempts only strings the program placed
in the environment itself, through `environ`, which stay writable. The result stays valid and
unchanged, as POSIX.1-2024 requires a pointer into the strings `environ` holds; C17's "may be
overwritten by a subsequent call" is narrowed by it.

A fortified header (glibc's under `_FORTIFY_SOURCE`) calls a `__*_chk` function in place of
`memcpy`, `strlen` or a string writer, with one more argument, `destlen`: the compiler's bound on
the destination's object ({name LLVM2Lean.IR.Libc.execChk}`Libc.execChk`). Each runs its base
built-in after a check of `destlen`:
- A call whose base call reaches past `destlen` bytes from its destination is undefined
  behaviour, although the library's check aborts it. The C program called the base function, and
  a header that compiles a check in does not make that call's undefined behaviour defined.
- glibc's checks fail exactly there: they compare the length copied or set with `destlen`, and
  `__strcat_chk` and `__strncat_chk` count each byte they read or write.
- Apple's `__memccpy_chk` checks `n`, which the copy may never reach. A call whose `n` passes
  `destlen` but whose copy stops at `c` within it aborts, and is undefined behaviour under
  `willreturn`.
- Otherwise the base built-in runs, with all its rules.

```lean
def strcpyChkProg (destlen : Nat) : String := s!"
@s = private constant [6 x i8] c\"hello\\00\"
declare ptr @__strcpy_chk(ptr, ptr, i64)
define i32 @main() \{
  %d = alloca [8 x i8]
  %r = call ptr @__strcpy_chk(ptr %d, ptr @s, i64 {destlen})
  ret i32 0
}"
#guard runOutcome (strcpyChkProg 6) == "ret 0"
#guard runOutcome (strcpyChkProg 5) == "ub"
```

`hello` and its NUL take 6 bytes: a `destlen` of 5 is undefined behaviour, though the 8-byte
object holds the copy.

`strtok` keeps its place in a link object, one pointer per process that every thread shares, and
`strtok_r` and `__strtok_r` in the caller's `*saveptr`
({name LLVM2Lean.IR.Libc.execLibState}`Libc.execLibState`). A search starts at the string, or,
with a null first argument, at the saved pointer: it reads the string and the delimiters to their
NULs, skips the leading delimiters, writes a NUL over the delimiter that ends the token, if one
does, and saves where the next search starts; at the end of the string it saves the pointer to
its NUL, so later searches return null, as glibc's do. The `captures` bar applies to both strings.
A null first argument with nothing saved is UB (C17 7.24.5.8p2), as is a NUL written into a string
literal or over the delimiters (`restrict`). `strtok` keeps its first argument after the call, so
a `captures(…)` short of full capture on that parameter is UB. Over a launch's heap, a `strtok_r`
search whose token a delimiter ends is `unsupported`: its NUL and `*saveptr` are two stores in one
step, which that heap does not hold. The threaded interpreter's poisoning heap runs both stores,
and over the guessing heap every C-string read is `unsupported` before any store.

Each `strerror` call returns a fresh block of the C library's own read-only family holding the
message, and frees the block of the call before. POSIX lets a later call invalidate the pointer
(ledger row L14), so an access through an earlier result is undefined behaviour, as is a `free`
of a result or a write through one (C17 7.24.6.2p4). The last result is a link object, one
pointer per process, so a later call from any thread frees it, and two threads' calls with no
order between them race. The texts are glibc's,
the stated fact `strerror-glibc-text`: C leaves them to the implementation, and musl's differ. A
number glibc names no message for gets glibc's "Unknown error N", `N` in signed decimal. An
access after the calling thread's end runs as defined, though POSIX lets the result be invalid
then too.

# `printf`
%%%
tag := "library-printf"
%%%

`printf` follows C17 7.21.6.1 ({name LLVM2Lean.IR.Libc.format}`Libc.format`; the grammar of its
conversions is in its module,
{ref "reference-llvm2leanirsemlibcformat"}[`LLVM2Lean.IR.Sem.Libc.Format`]). Its central check is a
type check: a floating-point value is held as its bits, so only the call site's type tells `%f` of a
`double` from `%f` of an `i64`. A conversion reads a `double` if it is a floating-point one; an
`i32` for an integer with no length modifier, `hh` or `h` (C promotes `char` and `short` to `int`),
an `i64` with `l`, `ll`, `j`, `z` or `t`; a pointer for `%s`, `%p` and `%n`. A missing argument, one
of the wrong type, or a flag C leaves undefined for its conversion (`#` with `%d`) is undefined
behaviour (C17 7.21.6.1p9).

Floating-point conversions are exact, the decimal expansion rounded half to even as glibc rounds.
`%p` prints glibc's form, which C17 7.21.6.1p8 leaves to the implementation
(`printf-pointer-form`): `(nil)` for null, and `0x` with the address in hexadecimal for a pointer
without provenance, such as one made from an integer
({ref "pointers-inttoptr-an-address-without-provenance"}[Pointers]).

What the semantics cannot print is `unsupported`: a `*` width or precision, a count greater than
`INT_MAX`, and the conversions it defers, `%p` of a pointer with provenance, `L` with a
floating-point conversion, `%a`, `%lc`, `%ls` and, in the interpreter, one whose field width or
precision is over its cap ({name LLVM2Lean.IR.Libc.deferredConv}`Libc.deferredConv`). The count
and the deferred conversions wait until the format, every argument and every access are checked,
and until the call's other undefined behaviour, a read that only a `memory(...)` right `none`
forbids included. Two cases are among the exceptions listed in
{ref "semantics-refusals-come-after-decided-ub"}[Refusals come after decided UB]: a `*` cannot
wait, and is answered where the format reaches it; a `%n` after a deferred conversion waits as
they do, but a `%s` after it is not read, since what it reads could depend on the count, which is
no standard's.

The checks before the call
({ref "library-attributes-on-built-in-library-functions"}[Attributes on built-in library
functions]) take `printf` to read argument memory, not write it, since few formats hold a `%n`,
and a `memory(...)` that tells kinds of location apart is judged by those checks alone. So under
`memory(argmem: read, inaccessiblemem: readwrite)` a format with a `%n` is `unsupported`, where
LangRef makes the write undefined behaviour, after a read that only a right `none` forbids and a
return that `noreturn` forbids, but before the `errno` of a write error under a right that excludes
it, another exception listed there; under `memory(argmem: read)` alone, whose `inaccessiblemem` is
`none`, every call is undefined behaviour first. Over a heap that is not the whole memory, the
guessing heap or a launch's, `printf`, which reads its format from the memory as a whole, is
`unsupported` ({ref "memory-model-the-heaps-the-semantics-runs-over"}[The heaps the semantics runs
over]).

## Output as trace events
%%%
tag := "library-output-as-trace-events"
%%%

`puts`, `putchar` and `printf` are not calls of unknown functions in the trace: a call that
writes emits one event `out 1 bytes`, with exactly the bytes it wrote to standard output, and
standard output is the concatenation of a run's `out 1` events
({ref "bases-events-and-the-trace-base" (remote := "fvm")}[FVM's manual, "Events and the trace
base"]). Two programs that print different strings then have different traces, so a refinement
compares output as it compares the rest of the trace; what it keeps of the output a source prints
before undefined behaviour is in {ref "refinement"}[Refinement]. `__assert_fail` writes its message
to standard error the same way, as one event `out 2 bytes`. The number in an event names an
_outside stream_, a channel between the process and the world outside it, and the output to a
stream is the concatenation of its `out` events ({name LLVM2Lean.IR.Exec.output}`Exec.output`).
Death by a signal is traced as one event too, `signaled n`, the run's last
({ref "library-allocation-and-the-ends-of-the-program"}[Allocation and the ends of the program]):
a native run of `abort()` has the exit status 134, which reads as signal 6.

The output goes where descriptor 1 (or 2) leads when the call runs
({name LLVM2Lean.IR.Libc.outTarget}`Libc.outTarget`), which the _OS state_, the kernel's state of
the process, decides ({ref "library-system-calls"}[System calls]). Before the program's first system
call, descriptor `k` leads to outside stream `k`, as the process's start says
({ref "library-the-start"}[The start]). After it, the descriptor table decides: a descriptor whose
open file description leads to an outside stream writes there; one on a file or a pipe's end writes
with no event; and after a `close(1)`, or on a descriptor open only for reading, nothing is written,
as POSIX's `write` answers `EBADF` there. So a program that makes no system call prints to streams 1
and 2.

Input is traced the same way. A `read` of a descriptor that leads to an outside stream, such as
standard input, emits `inp k bytes`, with the bytes the environment supplied
({name LLVM2Lean.IR.Exec.input}`Exec.input`): input is an environment answer, so two runs that read
different bytes have different traces. At the zero oracle a read gets no byte. A descriptor whose
description leads to no outside stream, such as one on a file or a pipe's end, emits neither
event: its effects show in the program's later behaviour. No call in the kernel's table opens
one. No event marks a system call as such, so two programs that make
different calls with the same input and output can refine each other.

Writing is an exchange with the system outside the program, which decides how it goes, so each
output call reads environment answers. The first comes after the call's checks and reads, before
its effects, and may end the process with a trap, as a signal such as `SIGPIPE` does, or block
the call for ever, as a write to a full pipe may, unless the call is `willreturn`, which LLVM
infers for none of the three. Undefined behaviour after an output call is then not sure to come
once the call is reached ({ref "semantics-undefined-behaviour-is-an-outcome"}[Runs and the
machine]). Then the output may fail, as C says (for `printf`, C17 7.21.6.3p3)
({name LLVM2Lean.IR.Libc.writeOrFail}`Libc.writeOrFail`). A failing call writes a prefix of its
bytes that C leaves unspecified, returns `EOF` or a negative value, and sets `errno`. At the zero
oracles the call goes on and every write succeeds:

```lean
def print42 : String := "
@fmt = private constant [4 x i8] c\"%d\\0A\\00\"
declare i32 @printf(ptr, ...)
define i32 @main() {
  %n = call i32 (ptr, ...) @printf(ptr @fmt, i32 42)
  ret i32 %n
}"
#guard runEvents print42 == [.out 1 "42\n".toUTF8.toList]
#guard runOutcome print42 == "ret 3"
```

The call emits one event of three bytes, and returns their number.

# System calls
%%%
tag := "library-system-calls"
%%%

A program reads and writes its descriptors, closes them, asks the time and its process id, and
ends the process, through the C library's wrappers of the kernel's system calls. glibc's and musl's
wrappers of these calls make the call and convert its result, and nothing else, so the semantics
runs the system call itself, against a model of the kernel. Asking the environment instead, as for
an unknown function, would lose what the kernel guarantees: that a `write` after a `close` of its
descriptor fails, or that `getpid` gives the same id twice.

The model is FVM's OS library ({ref "os" (remote := "fvm")}[FVM's manual, "Operating system"]):
the kernel's state of a process, the _OS state_, with its descriptor table and the open file
descriptions behind it; and x86-64 Linux's tier-1 calls, `read`, `write`, `close`, `fstat`,
`lseek`, `getpid`, `getppid`, `gettid`, `clock_gettime`, `getrandom`, `exit`, `exit_group`, and
`newfstatat` on an empty path, each run as
one or more _kernel critical sections_, steps of the calling thread that touch the kernel's state
as Linux's code does. The OS state is a field of the semantic state beside the memory,
{name LLVM2Lean.IR.StG.os}`StG.os`; how LLVM2Lean supplies the library's parameters, and how a
proof owns the kernel's objects, is in {ref "from-fvm-the-os-library"}[The OS library]. What the
state cannot give, such as the bytes a read receives, the time, or whether the outside world
accepts a write, is an environment answer ({ref "semantics-oracles"}[Oracles]).

Two entries reach the kernel's table:

- the _POSIX entry_: ten built-ins, the C library's wrappers, at their C prototypes
  ({ref "library-the-posix-entry"}[The POSIX entry]);
- the _raw entry_: a system call by number, which C's `syscall()` and a recognised `syscall`
  instruction in inline assembly make ({ref "library-system-calls-by-number"}[System calls by
  number]).

`llvm2lean-run` reports a declaration of a POSIX entry or of `syscall()` as of kind
`system-call`.

## The start
%%%
tag := "library-the-start"
%%%

The OS state starts empty. At the first system call of a run, the process's _start_ is installed
once: the descriptors it begins with, its id and its parent's
({name LLVM2Lean.IR.Sys.ensureStarted}`Sys.ensureStarted`, rule D16 in the code). The start is the
environment's answer to one question, drawn at that call. So the semantics' run of a module needs
no parameter for it, and a claim about a run, which holds at every environment oracle, holds at
every start.

The start is fixed in one respect, by the named assumption `os-start-r8`
({name LLVM2Lean.IR.Sys.startOf}`Sys.startOf`,
{ref "limits-assumptions-about-the-environment"}[Limits, "Assumptions about the environment"]):
descriptors 0, 1 and 2 are open, and no other, each on a
description of its own whose target is the outside stream of the same number. So `out k` and
`inp k` name the stream that start descriptor `k` reaches. Natively, a process inherits every
descriptor its parent left open, and descriptors may share a description, as a terminal's three
usually do. The assumption removes those starts: the semantics does not read the start from the
real process's descriptor table.

The rest is chosen. The zero oracle opens 0 for reading and 1 and 2 for writing, and gives process
id 1 and parent 0. `llvm2lean-run --os-config FILE` sets them instead, by lines `KEY VALUE`:
`stdin`, `stdout` and `stderr` with `read`, `write` or `read-write`; `pid`, `ppid`, `cwd`, `uid`
and `gid` in decimal; `umask` in octal. Each start the file gives is one the oracle can draw, so a
configured run is still the reference run, at some environment oracle.

## Where the answers come from
%%%
tag := "library-where-the-answers-come-from"
%%%

The environment answers the OS entries' questions: the bytes a `read` takes, the count a `write`
gives, a clock's reading, a file's size. By default the oracle does, so a claim about a run holds at
every answer. The run's configuration can name another source
({name LLVM2Lean.IR.SemCfg.osSource}`SemCfg.osSource`, of type
{name LLVM2Lean.IR.OsSource}`OsSource`): a file's bytes as standard input, or a native run's
recorded system calls.

A file answers the reads of outside stream 0, the stream of descriptor 0 at the start (R8), with the
next `min(n, rest)` bytes, none at the end; every other question stays the oracle's. A recorded
run answers every question of the main thread's calls, in order, and checks each call: at its start
the name and the integer arguments, compared at the parameter's width and never a pointer; at its
output the bytes a `write` takes; at its end the result. A call after the record's last, a question
or a result before its first call, and any difference are `unsupported`, the message naming the
record's line. `exit` and `exit_group` have no line in the record, and its ending line is not
compared.

The hook is {name LLVM2Lean.IR.Sys.src}`Sys.src`, consulted at four points: the start, each
question, each output and each section's result. A source's answer is a list of numbers that the
reference draw decodes, read at the oracle's positions, so the oracle's counters move as in the
reference run. A run that takes its answers from a source is therefore the reference run at an
oracle holding those numbers, as a configured start is ({ref "library-the-start"}[The start]).
Under the oracle the hook does nothing.

`Sys.Replay` finds, for each recorded answer, the numbers that the reference draw decodes into it
({name LLVM2Lean.IR.Sys.encode}`Sys.encode`), read at the oracle's positions: a record's answers are
the environment's, at an oracle holding those numbers.

A record is a text file. Its first line is `llvm2lean-os-replay 1`; a `start` line gives the
start by the keys and values of `--os-config`; each call has a `call` line with its thread, name,
arguments (`*` for a pointer), result, and the bytes, reading or metadata it moved; the last line is
`exit` or `signal`. `scripts/difftest/osrec/osrec.c` records one from a native run.

`llvm2lean-run --stdin FILE` names a file's bytes as standard input, and `--os-replay FILE` names
a record. The record's `start` line gives the start, read as the lines of `--os-config` are, and
its `call` lines of the main thread give the calls.

`--os-replay` excludes `--os-config`, `--stdin`, `--env-seed`, a non-empty `--env-list` and
`--launch`: the record gives the start, the standard input and the environment's answers, and it is
a process's, not a GPU launch's. The interpreter refuses the combination with a message and exit
status 2. A mismatch is the verdict `unsupported`, its message beginning `os-replay:` and naming the
record's line; the calls the record has left when the run ends are not checked.

## Only the main thread calls the kernel
%%%
tag := "library-only-the-main-thread-calls-the-kernel"
%%%

Each thread's state carries its own copy of the OS state's field, and the pool of threads shares
only the heap between them ({ref "threads-the-machine-as-a-pool-program"}[The machine as a pool
program]). The kernel's state must be one per process, so only one thread may use its copy: the main
thread, outside any GPU launch. A system call on another thread, or in a launch, is `unsupported`
({name LLVM2Lean.IR.Sys.onMain}`Sys.onMain`). The gate reads the running thread, not whether other
threads live, since a step sees only its own thread. So a thread started by code outside the module,
which runs the module's code through a callback, can make a system call while the main thread runs:
the same gap as every such callback ({ref "threads-threads-started-outside-the-module"}[Threads
started outside the module]).

Output is the exception. `puts`, `putchar`, `printf` and `__assert_fail` on another thread write
to outside stream 1 or 2 whatever the main thread's descriptor table holds, a `close(1)` included.
Gating them as system calls would make every thread's output `unsupported`; reading the table
there would read a copy no call keeps. `llvm2lean-run --assumptions` lists this deviation as
`output-off-main-thread` for a module that declares a system call and an output built-in and may
run threads.

## The POSIX entry
%%%
tag := "library-the-posix-entry"
%%%

`read`, `write`, `close`, `lseek`, `fstat`, `clock_gettime`, `getrandom`, `getpid`, `getppid` and
`_exit` (with `_Exit`) are built-ins ({name LLVM2Lean.IR.Libc.PosixFn}`Libc.PosixFn`). A call runs
the row of the kernel's table that its wrapper calls: the argument words are the arguments' bits,
read at the kernel's types, and a pointer argument keeps its provenance. `fstat` runs the table's
`fstat` row, which musl calls, and glibc's `newfstatat` with `AT_EMPTY_PATH` behaves alike;
`_exit` runs `exit_group`.

*A buffer valid for its whole length.* Before the call, rule R2 checks each buffer argument: it
points into a live object valid for every byte its length declares, and writable when the call
writes it ({name LLVM2Lean.IR.Sys.checkBuffer}`Sys.checkBuffer`). The lengths are `read`'s and
`write`'s `count`, `getrandom`'s `buflen`, the 144 bytes of `fstat`'s `struct stat` and the 16 of
`clock_gettime`'s `struct timespec`, reading POSIX's arguments with C17 7.1.4p1's clause on array
arguments. Linux copies only the bytes it moves and answers `EFAULT` for an unmapped page, so R2
makes undefined some calls that Linux runs: `read(fd, buf, 100)` on a 10-byte `buf` at the end of
input. The same reading makes such a call undefined in C, so R2 is sound for a C program; the UB
message names R2. Since it gives undefined behaviour to calls the real system runs,
`--assumptions` lists it as `posix-buffer-r2`. A buffer of no byte is not checked.

*A call spans steps.* The library runs a call as one kernel critical section per step of the
calling thread ({ref "os-kernel-critical-sections" (remote := "fvm")}[FVM's manual, "Kernel
critical sections"]), and so does the POSIX entry: a call that goes on keeps where it is, its
_phase_, in its frame and runs the next section at the frame's next step. One step per section
keeps a step's accesses of the caller's memory one group, its reads before its writes, as the heaps
that log accesses for the pool of threads need
({ref "memory-model-the-heaps-the-semantics-runs-over"}[The heaps the semantics runs over]); two
sections in one step could read the caller's bytes (copy them in) after writing others (copying
out). A section that would wait for
another thread cannot be woken, since only the main thread calls the kernel, so it is
`unsupported`.

*The environment's answers.* A call that the outside world may refuse fails when the first answer
is odd, with an error number from 1 to 4095; otherwise the first answer chooses how many bytes come
or go. The zero oracle's calls succeed: a write takes every byte, a read gets none. The count is
chosen so on every descriptor. Natively a start descriptor may lead to a regular file, where Linux
moves every byte up to the file's end; the semantics answers as for a stream, so a run may see a
short `read` or `write` that Linux does not give there, and a claim over every run may fail for it;
a safety proof, over more runs, stays sound.

*The result.* A call that succeeds returns the table's value at the C type. One that fails returns
`-1` and stores the error number into `errno`, judged against the call's `memory(...)` as any
built-in's `errno` write ({ref "library-attributes-on-built-in-library-functions"}[Attributes on
built-in library functions]); a success leaves `errno` alone (`errno-on-failure-only`). `_exit`
ends the process with its status, without the exit handlers (C17 7.22.4.5p2).

```lean
def writeTwice : String := "
@hi = private constant [2 x i8] c\"hi\"
declare i64 @write(i32, ptr, i64)
declare i32 @close(i32)
define i64 @main() {
  %a = call i64 @write(i32 1, ptr @hi, i64 2)
  %c = call i32 @close(i32 1)
  %b = call i64 @write(i32 1, ptr @hi, i64 2)
  ret i64 %b
}"
#guard runEvents writeTwice == [.out 1 "hi".toUTF8.toList]
#guard runOutcome writeTwice == s!"ret {(2 ^ 64 - 1 : Nat)}"
```

The first `write` reaches outside stream 1 and emits its two bytes; after the `close`, the second
finds a free descriptor and fails with `EBADF`: it writes nothing and returns `-1`.

## System calls by number
%%%
tag := "library-system-calls-by-number"
%%%

The raw entry runs system call `n` on up to six argument words, as x86-64's `syscall` instruction
does ({name LLVM2Lean.IR.Sys.raw}`Sys.raw`). Its result is the kernel's register: the value, or the
error number negated. It differs from the POSIX entry in how it reads the caller's memory, since
its arguments are machine words, not C values.

*Address words.* A word that the call uses as an address is a pointer without provenance, as
`inttoptr` makes one ({ref "pointers-inttoptr-an-address-without-provenance"}[Pointers]); each copy
resolves it to the block that holds the bytes it copies, as an access through the cast does. So
Linux's `EFAULT` for an address no block holds is never the answer: the access is undefined
behaviour or `unsupported`, as the cast's would be. The copies are the caller's accesses, as
`llvm.memcpy`'s are: judged against the activations' `memory(...)`, and a poison byte read is
undefined behaviour, since the kernel would copy bits the semantics does not give. A poison
register of the `syscall` intrinsic is undefined behaviour whether or not the call reads it: rule
R7, as the code and its messages name it.

*The `syscall` instruction.* The front end reads inline assembly that makes x86-64 Linux's system
call as the intrinsic `syscall` ({ref "types-and-values-inline-assembler-expressions"}[Inline
assembler expressions]). The compiler may keep in registers, across that call, the bytes it reads or
writes unless the assembly clobbers `~{memory}`, so a call without the clobber whose row reads or
writes a buffer is undefined behaviour: rule D9, in the code and its messages. An intrinsic runs
within its caller's step
({ref "intrinsics-an-intrinsic-runs-in-its-callers-frame"}[An intrinsic runs in its caller's
frame]), so the raw entry runs the whole call in that step, its sections in order, every copy in
before every copy out; a call that would copy in another order, or go on after 16 sections in a row
that copy nothing, is `unsupported`. Running the sections together is exact while only the main
thread calls the kernel: no other thread could act between two of them on what they touch.
`exit_group` ends the run with its status, and `exit`, the end of one thread, is `unsupported`. The
intrinsic's step runs under the run's configuration, so the run's first system call installs the
configured start, as a POSIX entry's call does ({ref "library-the-start"}[The start]).

*C's `syscall()`.* `long syscall(long number, ...)` is a built-in that runs through the raw entry,
one section per step, as a POSIX entry does. It reads as many variable arguments as the number's row
takes, and a call that passes fewer is undefined behaviour (C17 7.16.1.1p2: `va_arg` with no next
argument). glibc and musl read six whatever the number, which would make every shorter list
undefined; reading the row's count instead is a deviation. Each argument is the register the kernel
reads for its parameter, by the call site's type
({name LLVM2Lean.IR.Sys.syscallReg}`Sys.syscallReg`): a `long` is its word, and a pointer keeps the
provenance the C call gave it, as a POSIX entry's does. Clang passes an `int` as an `i32` without
extension, and the x86-64 psABI leaves the register's upper half unspecified, so an `int` fills only
a parameter the kernel reads at 32 bits, such as a descriptor: `syscall(SYS_write, 1, buf, n)` runs.
An `int` for a 64-bit parameter or a pointer, a pointer for an integer, and a floating-point value
are `unsupported`. musl reads each argument with `va_arg(ap, long)`, which C17 7.16.1.1p2 leaves
undefined for an `int` or a pointer; the semantics reads the registers, as both libraries do on
x86-64. A result in `[-4095, -1]` is an error: its negation goes into `errno` and the call returns
`-1`, as both libraries do. `exit_group` ends the process as through the intrinsic, except that
under `willreturn` it is undefined behaviour; `exit` is `unsupported`; and a number outside the
table is `unsupported` through either.

# Mathematics
%%%
tag := "library-mathematics"
%%%

Ten functions of `<math.h>` are built-ins, at `double` and at `float`
({name LLVM2Lean.IR.LibmFn}`LibmFn`): the ones whose result C fixes exactly. C17's Annex F makes
their results those of IEEE 754 (F.10;
{ref "ieee-float" (remote := "fvm")}[FVM's manual, "IEEE floating point"]), so each computes what
the matching intrinsic computes, a NaN result being one of LangRef's NaNs, an internal choice
({ref "floating-point-nans"}[NaNs]). The C library does not round the transcendental functions,
such as `sin`, exactly, so they have no single answer and are not built-ins.

`rint`, `nearbyint` and `sqrt` round in the current rounding direction (C17 7.12.9.3, 7.12.9.4,
F.10.4.5), taken to be the default one (`fp-default-env`). Called from a function that is
`strictfp` or whose denormal mode is not IEEE, a `<math.h>` built-in is refused when the call is
direct, which the front end sees, and `unsupported` through a pointer, known only at run time.

`sqrt` of a number less than zero, `-∞` included, is a domain error (C17 7.12.7.5p2). Annex F
makes `sqrt` IEC 60559's operation, whose result there is a NaN (F.10.4.5), but C17's main text
leaves the result to the implementation, and whether the call sets `errno` to `EDOM` depends on
the target's `math_errhandling` (7.12.1p2). The semantics fixes neither, so the call is
`unsupported` ({name LLVM2Lean.IR.Libc.execMath}`Libc.execMath`).

`roundeven` is C23's and glibc's, not C17's; LLVM recognises it by name, and the semantics
computes `llvm.roundeven` for it (`roundeven-c23`).

# Character classes
%%%
tag := "library-character-classes"
%%%

The functions of `<ctype.h>` are built-ins in the C locale, the only one
({name LLVM2Lean.IR.Libc.execCtype}`Libc.execCtype`). C17 7.4p1 gives them a narrow domain: "the
value of which shall be representable as an `unsigned char` or shall equal the value of the macro
`EOF`. If the argument has any other value, the behavior is undefined". So `isalpha(-2)` is
undefined behaviour, and so is a `char` above 127 passed unconverted where `char` is signed, as on
x86-64.

Glibc's headers test a class inline, by reading a table through `__ctype_b_loc`:
`(*__ctype_b_loc ())[(int) (c)] & _ISalpha`. The start link adds the three tables, classes and
the two case maps, as constant objects, and a constant cell for each that points into its table
({name LLVM2Lean.IR.Libc.ctypeObjects}`Libc.ctypeObjects`). The `__ctype_*_loc` functions return
the cell's address and access nothing, as their `const` declarations require. A table holds the
domain's entries and no more, so an inline test outside the domain reads outside its object and
is undefined behaviour, as the out-of-line call is. The entries use glibc's bit encoding, which a
test checks against glibc 2.35's table entry by entry.

Glibc's tables reach down to `-128`, so its inline tests read an entry for any `signed char`.
The opt-in target fact `ctype-signed-char` (`llvm2lean-run --ctype-signed-char`,
{name LLVM2Lean.IR.SemCfg.ctypeSignedChar}`SemCfg.ctypeSignedChar`) takes glibc's extent
`[-128, 255]` as the domain: `isalpha(-2)` is then 0 and `tolower(-2)` 254, glibc's answers. An
index below `-128` or above 255 stays undefined under both. The fact only turns undefined
behaviour into defined behaviour.

A class test that holds returns a nonzero `int` that the environment chooses at each call: C17
fixes only "nonzero", glibc returns the class bit (`isalpha('A')` is 1024), and LLVM folds
`isdigit` to 0 or 1. `isascii` and `toascii`, which POSIX.1-2017's XSI option defined on every
`int` (POSIX.1-2024 removed them), have no domain.

# Conversions
%%%
tag := "library-conversions"
%%%

The numeric conversions of `<stdlib.h>` are built-ins in the C locale
({name LLVM2Lean.IR.Libc.execConv}`Libc.execConv`): `atoi`, `atol`, `atoll` and `atof`; `strtol`,
`strtoll`, `strtoul` and `strtoull`, also under glibc's `__isoc23_` and `__strto*_internal` names;
`strtof`, `strtod` and `strtold`. Each reads its argument as a string, to its NUL within its
object, then applies the `captures` bar to the bytes, whose values it reads.

The subject is the longest initial part of the string of the expected form, after white space
(C17 7.22.1.3p3, 7.22.1.4p4). A prefix counts only when a digit follows it: `strtol("0x", &e, 16)`
is 0 with `e` after the `0`, as is `strtod("0x.p1", &e)`. Glibc's `__isoc23_` names, which its
headers select under C23 or `_GNU_SOURCE`, also read `0b`; the C17 names do not. Without a subject
the result is 0 and `*endptr` is the string itself. The store into `*endptr` keeps the string's
provenance, and is undefined behaviour where it overlaps the string, which the parameters'
`restrict` forbids.

A `strtol` base other than 0 and 2 to 36 is undefined behaviour: C17 defines no other, and POSIX's
answer, 0 and `EINVAL`, is the alternative left open. An integer out of range gives `LONG_MIN`,
`LONG_MAX` or `ULONG_MAX` and `ERANGE`. A negative subject of `strtoul` gives its magnitude negated
in `unsigned long`, so `strtoul("-1")` is `ULONG_MAX`, and `ERANGE` only when the magnitude exceeds
`ULONG_MAX`. `atoi`, `atol` and `atoll` are undefined behaviour when the value does not fit their
type (C17 7.22.1p1), where glibc and musl answer differently.

A floating value is the exact rational of the subject, correctly rounded to nearest, ties to even,
under the named assumption `fp-default-env`; `strtold` rounds in x87's format. Overflow gives an
infinity and `ERANGE`, and so does a zero from a nonzero subject. For an inexact result below the
format's least normal magnitude, C17 leaves `ERANGE` to the library, and glibc and musl differ, so
the environment chooses at each call: `ERANGE` or `errno` unchanged. `inf`, `infinity` and `nan`
read in either case; a NaN's sign and payload are the environment's. `atof` is undefined behaviour
where `strtod` would report a range error, certain or chosen.

`errno` changes only as above, or on an empty subject of `strtol`, `strtod` or `atof`, where it
becomes `EINVAL` or stays, an environment choice: musl sets it and glibc does not (musl's `atof`
is `strtod`). Where the call's `memory(...)` forbids writing `errno`, as the `memory(read)` LLVM
gives `atof` does, `atof` leaves it unchanged: the attribute settles the choice.
`atoi`, `atol` and `atoll` leave `errno` alone. Glibc's `__strto*_internal` with a nonzero `group` argument, the locale's digit
grouping, is `unsupported`.

# Coverage and readings
%%%
tag := "library-coverage-and-readings"
%%%

The chapter's main constructs, with their status or outcome
({ref "semantics-runs-and-outcomes"}[Runs and outcomes]); each section gives the rest.

:::table +header
*
  * construct
  * status
*
  * the 21 built-ins and the 20 forms of `<math.h>`, at their C prototype
  * modelled
*
  * a built-in called at another type, a K&R-style call included
  * `unsupported`
*
  * any other C, POSIX or runtime library function, or standard Rust or C++ function, declared
  * `unsupported` when called
*
  * a function in no list
  * an environment frame ({ref "calls"}[Calls])
*
  * a definition or alias at a name and prototype that LLVM recognises, other than C++'s
    replaceable allocation functions and `malloc`, `calloc`, `strdup`, `strndup`, a call to it
    recognisable
  * refused
*
  * a definition or alias under the name `malloc`, `calloc`, `strdup` or `strndup` that no route
    of LLVM's own reaches (`X1` to `X3`, `X7`, `X10` do), and no recognised call reaches
    (`strdup`, `strndup`)
  * modelled (its body runs)
*
  * the module's own `strdup` or `strndup`, where a call LLVM recognises may reach it
  * modelled (its body runs, under `libc-replacement`)
*
  * a definition or alias under one of those four names that a route of LLVM's own reaches
  * refused
*
  * the module's `malloc`, where DSE's swap for the library's `calloc` may reach it
  * modelled (its body runs, under `libc-replacement`)
*
  * a definition only calls LLVM writes reach, or only the back end's (`puts` for `printf`,
    `memset` for `llvm.memset`)
  * modelled (its body runs, under `libc-replacement`)
*
  * a definition LLVM may call that the module also calls, aliases or takes the address of; a
    runtime function's the back end calls
  * refused
*
  * a definition under a C library name that is not LLVM's, a built-in's among them, or at
    another prototype
  * modelled (its body runs; `--assumptions` lists it)
*
  * a call LLVM does not recognise, to a built-in
  * modelled (the built-in runs, under `library-linked`)
*
  * a failing `operator new` (`std::bad_alloc`), or one of 2^63 bytes or more
  * `unsupported`
*
  * an allocator family mismatch C++ forbids, or one it leaves open
  * undefined behaviour, or `unsupported`
*
  * an exit handler registered with `__cxa_atexit` that is no function
  * undefined behaviour
*
  * an exit handler at a nonzero address without provenance, of another type than `void (ptr)`, with
    ABI attributes or a `writable` parameter, or that may return twice; `__cxa_thread_atexit`,
    `__cxa_thread_atexit_impl`, `__cxa_finalize`
  * `unsupported`
*
  * a default C++ allocation or deallocation function whose default form calls a function the
    module defines, or that may be handed a block the module's replacement made
  * `unsupported`
*
  * a pointer without provenance at a nonzero address, passed to `memcpy`, `memmove` or
    `memset`, or to `free` or `realloc` when exposure neither resolves it to a block nor makes it
    UB ({ref "pointers-resolving-a-pointer-made-from-an-integer"}[Pointers])
  * `unsupported`
*
  * `printf`'s `*` width or precision, `L`, `%a`, `%lc`, `%ls`, `%p` with provenance, a count over
    `INT_MAX`
  * `unsupported`
*
  * `printf`'s `%n` after `%p` with provenance, `L`, `%a`, `%lc`, `%ls` or, in the interpreter, a
    conversion over its cap, or under `memory(argmem: read, inaccessiblemem: readwrite)`
  * `unsupported`
*
  * `printf` over a heap that is not the whole memory
  * `unsupported`
*
  * `sqrt` of a number less than zero
  * `unsupported`
*
  * a `strtol` base other than 0 and 2 to 36; `atoi`, `atol`, `atoll` or `atof` of a value its type
    cannot hold ({ref "library-conversions"}[Conversions])
  * undefined behaviour
*
  * glibc's `__strto*_internal` with a nonzero `group` argument
  * `unsupported`
*
  * a `<math.h>` built-in called from a `strictfp` function, or one with a denormal mode other
    than IEEE
  * refused when direct, `unsupported` through a pointer
*
  * a built-in that may synchronise, under `nosync`, in a module that may run another thread
  * `unsupported`
*
  * a read that the call's `memory(...)` makes poison (under `write`)
  * `unsupported`
*
  * the interpreter's heap cap
  * an allocation over it fails (`operator new`: `unsupported`), in the interpreter only
*
  * the interpreter's cap on the bytes one step writes: `calloc`, `realloc`, `memcpy`, `memmove`,
    `memset` and their intrinsics, `printf`'s widths and precisions
  * `unsupported`, in the interpreter only; `memcpy`, `memmove`, `memset`, `realloc` and `printf`
    judge their undefined behaviour first, `printf` deferring the conversion over the cap
:::

Where LangRef or C leaves a point open, the section that states the rule gives the reason:

- LangRef's library rule is read through TargetLibraryInfo's table
  ({ref "library-the-names-llvm-recognises"}[The names LLVM recognises]);
- a call at another type is `unsupported`, where the rule reads two ways
  ({ref "library-built-in-c-library-functions"}[Built-in C library functions]);
- a call of a library function without a built-in is `unsupported`
  ({ref "library-standard-library-functions-without-a-built-in"}[Standard-library functions
  without a built-in]);
- a free that only a function's `nofree` forbids is undefined behaviour, as LLVM exploits it
  ({ref "readings-frees-only-a-functions-nofree-forbids"}[Readings of LangRef]);
- a pointer equal to null is null for `free`, `operator delete` and `realloc`, as LLVM relies on
  for `free` ({ref "readings-a-pointer-equal-to-null-in-free"}[A pointer equal to null in
  `free`]);
- a read where `memory(...)` grants `none` is undefined behaviour
  ({ref "readings-reads-under-a-memory-right-none"}[Readings of LangRef]).

The chapter's named assumptions, gathered with the others in {ref "limits"}[Limits]:

:::table +header
*
  * named assumption
  * stated in
*
  * `errno-on-failure-only`
  * {ref "library-attributes-on-built-in-library-functions"}[Attributes on built-in library
    functions]
*
  * `format-signedness`, `string-subobject`, `fp-default-env`
  * {ref "library-built-in-calls-and-their-c-types"}[Built-in calls and their C types]
*
  * `library-linked`
  * {ref "library-functions-linked-under-a-c-library-name"}[Functions linked under a C library
    name]
*
  * `cxx-replacement`
  * {ref "library-functions-defined-under-a-c-library-name"}[Functions defined under a C library
    name]
*
  * `libc-replacement`
  * {ref "library-functions-defined-under-a-c-library-name"}[Functions defined under a C library
    name]
*
  * `realloc-zero-frees`
  * {ref "library-the-heap-and-allocator-families"}[Heap blocks and allocator families]
*
  * `cxx-deallocation`
  * {ref "library-allocator-family-mismatches"}[Allocator family mismatches]
*
  * `printf-pointer-form`
  * {ref "library-printf"}[printf]
*
  * `roundeven-c23`
  * {ref "library-mathematics"}[Mathematics]
*
  * `ctype-signed-char` (opt-in)
  * {ref "library-character-classes"}[Character classes]
*
  * `start-not-secure`
  * {ref "library-strings-and-memory"}[Strings and memory]
*
  * `strerror-glibc-text`
  * {ref "library-strings-and-memory"}[Strings and memory]
:::

```lean -show
end LLVM2LeanManual.Library
```
