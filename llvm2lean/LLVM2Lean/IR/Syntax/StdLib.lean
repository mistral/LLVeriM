import Std.Data.HashSet
import Std.Data.HashMap
import LLVM2Lean.IR.Syntax.Ast
import LLVM2Lean.IR.Syntax.StdLib.Names
import LLVM2Lean.IR.Syntax.StdLib.Tli

/-!
# Standard-library names: never environment frames

(docs: library functions, "Standard-library functions without a built-in")

A standard-library function's contract is the standard's, not its declaration's attributes:
`strcpy`'s destination must hold the source, `free`'s argument must come from `malloc`, a
`printf` format must match its arguments. An environment frame is UB-free, so treating such a
declaration as an attribute contract would define its preconditions away (docs: library functions,
"Standard-library functions without a built-in"), and `opt` relies on them (`SimplifyLibCalls`
rewrites `strcpy` from a constant into `memcpy`, whose bounds are checked). So a declaration named
like a library function is `unsupported`, unless it is a built-in (`Decl.builtin?`) or a C++ runtime
function (`Eh.Fn.ofDecl?`), which take precedence; unknown user functions stay environment frames.
The names (`Decl.isStdLib`):

* every function exported by glibc 2.39 (`libc.so.6`, `libm.so.6`, `libresolv.so.2`,
  `libc_nonshared.a`), by musl 1.2.5 (`libc.a`) and by the runtimes compilers call for user code
  (libatomic, libgcc_s, libmvec, libstdc++), and a short hand list of library names neither C
  library has (C23's `free_sized`): `Generated.functions` (`IR/Syntax/StdLib/Names.lean`), generated
  from pinned symbol dumps by `scripts/gen-libc-names.py` and checked by the gate. So a name glibc
  substitutes (`fstatat64` for `fstatat` under `_FILE_OFFSET_BITS=64`) and a runtime call the
  compiler emits (`__atomic_load` for a large `_Atomic` object, `__dynamic_cast`) are covered;
  and the C libraries' data symbols (`Generated.dataSymbols`: a function declared as `optarg` or
  `stdout` is the library's object, not the user's function);
* by prefix (`Generated.prefixes`, each with its reason in `scripts/libc-names/prefixes.tsv`):
  - the mangled names of the C++ standard library (namespace `std`, its Itanium abbreviations
    `Sa Sb Ss Si So Sd`, `operator new`/`delete`, libstdc++'s `__gnu_cxx`), libmvec's vector
    variants (`_ZGV`), Rust's runtime shims (`__rust_`, `__rdl_`, `__rg_`, `_ZN7__rustc`) and
    Rust's standard crates in the legacy mangling (`_ZN3std`, `_ZN4core`, `_ZN5alloc`);
  - the families POSIX (XSH 2.2.2: `pthread_`, `sem_`, `sched_`, `posix_`, `aio_`, `lio_`, `mq_`,
    `shm_`), C23 (`stdc_`) and glibc (`__isoc99_`, `_IO_`, `__libc_`, `__ctype_`, …) reserve,
    so a newer library's function in them (glibc 2.41's `sched_getattr`) is not the user's;
  - the runtime families compilers call by name, exported or not: the atomics `__atomic_` and
    `__sync_` (an `_Atomic` object no instruction covers), the C++ ABI's `__cxa_` (static-local
    guards, `__cxa_pure_virtual`; the modelled ones, `Eh.Fn`, come first), OpenMP (`__kmpc_`,
    `__tgt_`, `GOMP_`, `omp_`), the sanitizers and the profile runtimes. Under the sequential
    reference semantics the guard functions `__cxa_guard_*` are therefore `unsupported`, as the
    other thread-library functions are; the interpreter's thread pool runs them;
* members of `std` with cv- or ref-qualifiers, which the prefixes miss (`StdLib.cxxStdMember`);
* Rust's standard crates and runtime shims in the v0 mangling (`StdLib.rustStd`), and their trait
  implementations in the legacy one (`StdLib.rustLegacyQualifiedStd`);
* the fortify variants `__*_chk`;
* each of these with a symbol version (`memcpy@GLIBC_2.2.5`, an `asm` label that binds an older
  version), read without it.

The table is pure data over names, so it sits beside the syntax: the semantics answers a call to
such a declaration `unsupported` (`EnvFrame.step`), and `llvm2lean-run --assumptions` lists the
definitions that carry a C library name (`StdLib.isCName`: the names the generator tags as a C
library's, `libc_definitions`). The front end could read it too; its refusal of such definitions
(L11; docs: library functions, "Functions defined under a C library name") covers only a definition
at the name and prototype of a library function LLVM recognises, when a call may reach it as that
function (`Elab.checkLibcDefinitions`). -/

namespace LLVM2Lean.IR

namespace StdLib

/-- The names of a generated list, one per line. -/
def lines (s : String) : List String := (s.splitOn "\n").filter (!·.isEmpty)

/-- The exact names. -/
def names : Std.HashSet String := Std.HashSet.ofList (lines Generated.functions)

/-- The data-only symbols the C libraries export (`stdout`, `optind`, `signgam`, ...). The
runtimes' data (libstdc++'s `std::cout`, type information and virtual tables; libgcc_s's
`__cpu_model`) is not in it: `--assumptions`' `library_data` marks the C libraries' objects only. -/
def dataNames : Std.HashSet String := Std.HashSet.ofList (lines Generated.dataSymbols)

/-- The name prefixes. -/
def prefixes : List String := lines Generated.prefixes

/-- Whether `t` occurs in `s`. -/
def hasInfix (s t : String) : Bool := (s.splitOn t).length > 1

/-- Whether `name` is the Itanium mangling of a member of namespace `std`, or of one of its
abbreviated classes (`Sa Sb Ss Si So Sd`), with any cv- and ref-qualifiers:
`_ZN [r] [V] [K] [R | O] S…` (Itanium `<nested-name>`). The prefixes cover the unqualified and
`K` forms only (`_ZNSt`, `_ZNKSt`); `_ZNVKSt6atomicIiE4loadESt12memory_order` needs this. -/
def cxxStdMember (name : String) : Bool :=
  match name.toList with
  | '_' :: 'Z' :: 'N' :: r =>
    let r := r.dropWhile ("rVK".contains ·)
    let r := match r with
      | 'R' :: r' | 'O' :: r' => r'
      | r' => r'
    match r with
    | 'S' :: c :: _ => "tabsiod".contains c
    | _ => false
  | _ => false

/-- Drop a Rust v0 disambiguator `s<base-62>_`. -/
def rustDis : List Char → List Char
  | 's' :: r => (r.dropWhile (· != '_')).drop 1
  | r => r

/-- The identifier of a Rust v0 crate root, given what follows its `C`:
`[s<base-62>_] <decimal length> [_] <bytes>`. -/
def rustIdent? (r : List Char) : Option String :=
  let r := rustDis r
  let ds := r.takeWhile Char.isDigit
  if ds.isEmpty then none else
    let n := ds.foldl (fun a c => 10 * a + (c.toNat - '0'.toNat)) 0
    let r := match r.drop ds.length with
      | '_' :: r' => r'
      | r' => r'
    some (String.ofList (r.take n))

/-- The head of the path of a Rust symbol in the v0 mangling (`_R…`, Rust RFC 2603) and what follows
it: inside the path that a nested path `N`, generic arguments `I` or an implementation `M`/`X`
extends, a crate root `C`, a path through a type `Y`, or another form. -/
def rustHead? (name : String) : Option (Char × List Char) :=
  match name.toList with
  | '_' :: 'R' :: r => go r.length (r.dropWhile Char.isDigit)
  | _ => none
where
  go : Nat → List Char → Option (Char × List Char)
    | 0, _ => none
    | k + 1, 'N' :: _ :: r => go k r
    | k + 1, 'I' :: r => go k r
    | k + 1, 'M' :: r | k + 1, 'X' :: r => go k (rustDis r)
    | _ + 1, c :: r => some (c, r)
    | _ + 1, [] => none

/-- The crate a Rust v0 symbol belongs to, when its path starts at a crate root (`rustHead?`). -/
def rustCrate? (name : String) : Option String :=
  match rustHead? name with
  | some ('C', r) => rustIdent? r
  | _ => none

/-- The Rust crates the guard covers: the standard crates `std`, `core` and `alloc`, and the
runtime's own crate `__rustc`, under which recent compilers mangle the allocator shims
(`__rustc::__rust_dealloc`). -/
def rustStdCrates : List String := ["std", "core", "alloc", "__rustc"]

/-- Whether a crate root of one of `rustStdCrates` occurs anywhere in `r`. -/
def rustMentionsStd : List Char → Bool
  | [] => false
  | c :: r => (c == 'C' && (rustIdent? r).any (rustStdCrates.contains ·)) || rustMentionsStd r

/-- Whether `name` is a Rust function of `rustStdCrates` in the v0 mangling: its path starts at
one of their crate roots, or it is a path through a type (`Y`: `<Self as Trait>::f`, the form of
every instance of a trait's provided method, `Read::read_exact` for `File`) in which one of their
crate roots occurs. The second rule over-approximates: a user type's instance of a standard trait's
provided method (`GlobalAlloc::realloc`) is refused too, which is sound. -/
def rustStd (name : String) : Bool :=
  match rustHead? name with
  | some ('C', r) => (rustIdent? r).any (rustStdCrates.contains ·)
  | some ('Y', r) => rustMentionsStd r
  | _ => false

/-- Whether `name` is a Rust function in the legacy mangling whose path holds a qualified part
`<T as Trait>` (`_$LT$…$GT$`) that names a standard crate (`std..`, `core..`, `alloc..`): an
implementation placed in the module of its type or trait, which no crate prefix matches
(`<std::fs::File as std::io::Read>::read` is `_ZN47_$LT$std..fs..File…$GT$4read17h…E`). A user
type's implementation of a standard trait is refused too: an over-approximation, sound. -/
def rustLegacyQualifiedStd (name : String) : Bool :=
  name.startsWith "_ZN" && hasInfix name "_$LT$" &&
    ["std..", "core..", "alloc.."].any (hasInfix name ·)

/-- Whether `name` names a library function (the list above). -/
def isName (name : String) : Bool :=
  plain name || ((name.splitOn "@").headD name != name && plain ((name.splitOn "@").headD name))
where
  /-- The rules, on a name without its version. -/
  plain (n : String) : Bool :=
    names.contains n || dataNames.contains n || prefixes.any (fun p => n.startsWith p) ||
      cxxStdMember n || rustStd n || rustLegacyQualifiedStd n ||
      (n.startsWith "__" && n.endsWith "_chk")

/-- The names of `names` that only the runtimes export (libstdc++, libgcc_s, libatomic, libmvec):
the generator's tags (`Generated.runtimeFunctions`). -/
def runtimeNames : Std.HashSet String := Std.HashSet.ofList (lines Generated.runtimeFunctions)

/-- The prefixes of the C libraries' families (POSIX's, C23's, glibc's, Linux's system-call
wrappers): the generator's tags (`Generated.cPrefixes`). -/
def cPrefixes : List String := lines Generated.cPrefixes

/-- **Whether `name` is a C library function's name**: a function a C library exports (glibc's
`libc.so.6`, `libm.so.6`, `libresolv.so.2`, `libc_nonshared.a`; musl's `libc.a`) or the hand list
holds (`names` but not `runtimeNames`), a name under a C library's prefix (`cPrefixes`), or a
fortify variant `__*_chk`; with a symbol version, read without it. Not the runtimes' names (C++,
Rust, libgcc's `__udivti3`, the unwinder's `_Unwind_Resume`, `__cxa_`, the atomics, OpenMP, the
sanitizers). `--assumptions`' `libc_definitions` lists the definitions under such a name. -/
def isCName (name : String) : Bool :=
  plain name || ((name.splitOn "@").headD name != name && plain ((name.splitOn "@").headD name))
where
  /-- The rules, on a name without its version. -/
  plain (n : String) : Bool :=
    (names.contains n && !runtimeNames.contains n) || cPrefixes.any (fun p => n.startsWith p) ||
      (n.startsWith "__" && n.endsWith "_chk")

/-! ### The functions LLVM recognises, with their prototypes

LangRef: "llvm treats calls to some functions with names and arguments that match the standard C99
library as being the C99 library functions, and may perform optimizations or generate code for them
under that assumption" (`LangRef c46feed:14373-14377`). The functions are those of
TargetLibraryInfo, at the prototypes it accepts (`Generated.tliProtos`, from
`TargetLibraryInfo.td` at the pin; its `isValidProtoForLibFunc` matches a declaration's type
against them, `matchType` per argument: `TargetLibraryInfo.cpp:1082-1189` and `:992-1037` at
`llvmorg-23.1.6`): a name is the library's by this table,
at a prototype it accepts, not by a list of names (an accepted reading, the row on
a definition under a library name; docs: library functions, "Functions defined under a C library
name"). The front end refuses a module's own definition under such a name and prototype where LLVM
may recognise a call to it (`Elab.checkLibcDefinitions`), whatever library the name is from; a C++
replaceable allocation function is not refused: C++ lets a program replace it
([replacement.functions]), and the semantics runs the replacement under the named target fact
`cxx-replacement`. Nor are `malloc`, `calloc`, `strdup` and `strndup`, whose body runs under the
named assumption `libc-replacement` (`Elab.allocLibName`). -/

/-- TargetLibraryInfo's table: name to the return type followed by the argument types. -/
def tliTable : Std.HashMap String (List String) :=
  (lines Generated.tliProtos).foldl (init := {}) fun t l =>
    match l.splitOn " " with
    | n :: ks => t.insert n ks
    | [] => t

/-- TargetLibraryInfo's prototype of `name`: its return type, then its argument types, as
TableGen names them (`?` for one it checks by hand); `none` for a name it does not know. -/
def tliProto? (name : String) : Option (List String) := tliTable.get? name

/-- Whether IR type `t` is one TargetLibraryInfo accepts for its type `k`, on the fixed target
(x86-64 Linux: `int` is 32 bits, `size_t` and `ssize_t` 64), as its `matchType` reads them
(`TargetLibraryInfo.cpp:992-1037` at `llvmorg-23.1.6`): `Long` and `IntPlus` any integer of at
least `int`'s width (`:1005-1011`), `IntX` any integer (`:1007-1008`), `LDbl` and `Floating` any
floating-point type (`:1023-1027`), `Ptr` any pointer (`:1028-1029`), `Struct` any structure
(`:1030-1031`). -/
def tliTyMatches (k : String) (t : Ty) : Bool :=
  match k, t with
  | "Void", .void => true
  | "Bool", .int w => w == 8
  | "Int16", .int w => w == 16
  | "Int32", .int w | "Int", .int w => w == 32
  | "IntPlus", .int w | "Long", .int w => 32 ≤ w
  | "IntX", .int _ => true
  | "Int64", .int w | "LLong", .int w | "SizeT", .int w | "SSizeT", .int w => w == 64
  | "Flt", .fp f => f == .float
  | "Dbl", .fp f => f == .double
  | "LDbl", .fp _ | "Floating", .fp _ => true
  | "Ptr", .ptr _ => true
  | "Struct", .struct .. => true
  | _, _ => false

/-- Whether argument types `ts` match TargetLibraryInfo's `ks`: one by one, `Same` the type before
it (the previous argument's, the return type's for the first: `labs` is `Long, [Same]`;
`TargetLibraryInfo.cpp:1166-1169` at `llvmorg-23.1.6`); `Ellip` last for a variadic function
(`varargs`), whatever fixed arguments remain, since `isValidProtoForLibFunc` answers whether the
function is variadic on reaching it (`:1157-1164`: `printf` defined at `(ptr, i32, ...)` is the
library's); and nothing else variadic (`:1186-1188`). -/
def tliArgsMatch (varargs : Bool) : List String → List Ty → Option Ty → Bool
  | [], [], _ => !varargs
  | ["Ellip"], _, _ => varargs
  | "Same" :: ks, t :: ts, some p => t == p && tliArgsMatch varargs ks ts (some t)
  | k :: ks, t :: ts, _ =>
    k != "Same" && k != "Ellip" && tliTyMatches k t && tliArgsMatch varargs ks ts (some t)
  | _, _, _ => false

/-- **Whether LLVM recognises a function named `name` of type `ty`** as a library function
(TargetLibraryInfo's table, `tliProto?`): every prototype for one it checks by hand (`?`, an
over-approximation). -/
def tliRecognises (name : String) (ty : FnTy) : Bool :=
  match tliProto? name with
  | some ("?" :: _) => true
  | some (r :: ks) => tliTyMatches r ty.ret && tliArgsMatch ty.varargs ks ty.params (some ty.ret)
  | _ => false

/-- **The replaceable C++ allocation functions** among TargetLibraryInfo's names: the Itanium
manglings of `operator new` and `operator delete` and their array, sized, aligned and `nothrow`
forms (`_Zn…`, `_Zd…`), and the Microsoft ones (`??2@`, `??3@`, `??_U@`, `??_V@`). A program may
define them (C++ [replacement.functions]). -/
def cxxReplaceable (name : String) : Bool :=
  ["_Zn", "_Zd", "??2@", "??3@", "??_U@", "??_V@"].any (name.startsWith ·)

end StdLib

/-- Whether a declaration names a standard-library function (the list above). -/
def Decl.isStdLib (dc : Decl) : Bool := StdLib.isName dc.name

end LLVM2Lean.IR
