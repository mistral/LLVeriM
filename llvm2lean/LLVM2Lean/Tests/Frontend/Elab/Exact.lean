import LLVM2Lean.Tests.Frontend.Elab.Basic
import LLVM2Lean.IR.Sem.Exec

/-!
# The front end's `unsupported` boundaries of exactness

(docs: reading a module, "Refused where the semantics cannot be exact"; coverage, "Where the
semantics answers unsupported")

Valid IR the front end rejects because the semantics cannot be exact on it, each with the nearby
IR it keeps:

* `!absolute_symbol` on a global (`Elab.checkAbsoluteSymbol`): the address ranges it states are
  the linked environment's, which the semantics does not constrain;
* a `syncscope("singlethread")` access in a module that may run more than one thread (it declares
  a thread starter, `Elab.threadStarter`: `pthread_create`, `clone`, the OpenMP runtimes, …;
  `Elab.checkSingleThreadScope`): whether it races with another thread's access is the target's;
  a `singlethread` fence, and such accesses in a module that runs one thread, are kept;
* a definition under the name and prototype of a library function that LLVM may recognise a
  call to (`Elab.checkLibcDefinitions`), with its C17 UB, and an alias under such a name; kept:
  another prototype, a definition never called, calls that are all `nobuiltin`, C++'s
  allocation functions, `malloc`, `calloc`, `strdup` and `strndup` (`checkEmittedCalls` refuses
  those LLVM may reach, below; a recognised call of `strdup` or `strndup` is kept under
  `libc-replacement`), and a built-in's name LLVM does not know (`strchrnul`, `toupper`), whose body a call runs;
* a definition of a C library function that a call LLVM writes may reach
  (`Elab.checkLibcEmitted`: `printf` into `puts`, a loop into `strlen`, `llvm.memset` into
  `memset`) where the module also calls it, aliases it or takes its address, or where the back
  end calls it at another prototype; a runtime function's definition the back end calls
  (`__udivti3`); a `"modular-format"` naming a definition; kept under `libc-replacement`: a
  definition only LLVM's calls reach, and one only the back end calls; kept as before when the
  emitting function's library-call info lacks the name or no source call is recognised;
* a module whose definition LLVM's own calls may reach (`Elab.checkEmittedCalls`): `X1`, a
  `calloc` definition and a call of `malloc`; `X2`, a `malloc` definition and a recognised
  `realloc` call; `X3`, a `strdup` definition and a recognised `strndup` call; under the name of a
  replaceable C++ allocation function (`X5`, `X9`, `X6`, `X7`); a local definition under a C
  allocation name that a pass may make the library's (`X7`); an alias under a library function's
  name other than the four C allocation names (`X10`), and under a C allocation name the aliasee's
  effective name; kept, each with the definitions `libc-replacement` covers
  (`Elab.libcReplacements`): the module's `malloc` where DSE's swap for the library's `calloc` may
  reach it, the module's `strdup` and `strndup` that a recognised call (or a used address) may
  reach, and nothing else of the four names;
* a module without a data layout that lays out in memory a type whose layout LangRef's default
  specifications and x86-64's differ on (`Elab.checkDefaultLayout`): the field offsets or size of
  an accessed aggregate, the allocation size or preferred alignment of an object (an integer wider
  than 64 bits), or the ABI alignment where the semantics reads it (an external global, an `sret`
  argument without `align`).
-/

namespace LLVM2Lean.Tests.Frontend.Elab.Exact

open LLVM2Lean FVM LLVM2Lean.Frontend LLVM2Lean.IR LLVM2Lean.Tests.Frontend.Elab
open LLVM2Lean.Frontend.Elab (abiAgrees layoutAgrees)

/-! ## `!absolute_symbol` -/

/-- A global declaration with the attachments `md`, CFI's form of LangRef's example, read by `f`. -/
def absSrc (md : String) : String :=
  s!"@a = external global i8{md}\ndefine ptr @f() \{\n  ret ptr @a\n}\n!0 = !\{i64 0, i64 256}\n"

#guard rejects (absSrc ", !absolute_symbol !0") "unsupported !absolute_symbol on @a"
#guard wfOk (absSrc "")
#guard rejects "@a = global i8 0, !absolute_symbol !0\n!0 = !{i64 -1, i64 -1}\n"
  "unsupported !absolute_symbol on @a"

/-! ## `syncscope("singlethread")` accesses in a module that may run threads -/

/-- A module whose `main` runs `body` over the global `@x`, declaring `pthread_create` when
`spawn`. -/
def scopeSrc (spawn : Bool) (body : String) : String :=
  (if spawn then "declare i32 @pthread_create(ptr, ptr, ptr, ptr)\n" else "") ++
  s!"@x = global i32 0\ndefine i32 @main() \{\n{body}\n  ret i32 0\n}\n"

def single := "syncscope(\"singlethread\")"

def stLoad := s!"  %v = load atomic i32, ptr @x {single} acquire, align 4"
def stStore := s!"  store atomic i32 1, ptr @x {single} release, align 4"
def stXchg := s!"  %c = cmpxchg ptr @x, i32 0, i32 1 {single} seq_cst seq_cst, align 4"
def stRmw := s!"  %r = atomicrmw add ptr @x, i32 1 {single} monotonic, align 4"
def stFence := s!"  fence {single} seq_cst"

def scopeMsg := "unsupported syncscope(\"singlethread\") access in a module that may run more than one thread"

#guard [stLoad, stStore, stXchg, stRmw].all fun b => rejects (scopeSrc true b) scopeMsg
-- The other thread starters count too: Linux's `clone`, the OpenMP runtimes.
#guard ["declare i32 @clone(ptr, ptr, i32, ptr)\n", "declare void @__kmpc_fork_call(ptr, i32, ptr, ...)\n",
    "declare void @GOMP_parallel(ptr, ptr, i32, i32)\n"].all fun d =>
  rejects (d ++ scopeSrc false stLoad) scopeMsg
-- One thread: program order orders every access, so they are kept.
#guard [stLoad, stStore, stXchg, stRmw, stFence].all fun b => wfOk (scopeSrc false b)
-- A fence synchronises with nothing across threads, as the models read it: kept.
#guard wfOk (scopeSrc true stFence)
-- At the system scope the accesses are kept.
#guard wfOk (scopeSrc true "  %v = load atomic i32, ptr @x acquire, align 4")

/-! ## Definitions under the name and prototype of a library function LLVM recognises -/

def libcMsg := "at the prototype of a library function LLVM recognises"

/-- `strlen` defined with the attributes `defAttrs`, and `f` calling it with the call-site
attributes `callAttrs`. -/
def strlenSrc (defAttrs callAttrs : String) : String :=
  s!"define i64 @strlen(ptr %s){defAttrs} \{\n  ret i64 0\n}\n" ++
  s!"define i64 @f(ptr %s) \{\n  %n = call i64 @strlen(ptr %s){callAttrs}\n  ret i64 %n\n}\n"

#guard rejects (strlenSrc "" "") ("unsupported definition of @strlen " ++ libcMsg)
#guard rejects "define ptr @memcpy(ptr %d, ptr %s, i64 %n) {\n  ret ptr %d\n}\ndefine ptr @f(ptr %p) {\n  %r = call ptr @memcpy(ptr %p, ptr %p, i64 1)\n  ret ptr %r\n}\n" libcMsg
#guard rejects "define i32 @putchar(i32 %c) {\n  ret i32 %c\n}\n@p = global ptr @putchar\n" libcMsg
#guard rejects "define double @floor(double %x) {\n  ret double %x\n}\ndefine double @f() {\n  %r = call double @floor(double 1.5)\n  ret double %r\n}\n" libcMsg
-- `nobuiltin` (LangRef c46feed:2401-2406): calls not recognised run the body; `builtin` wins.
#guard wfOk (strlenSrc "" " nobuiltin")
#guard wfOk (strlenSrc " nobuiltin" "")
#guard rejects (strlenSrc " nobuiltin" " builtin") libcMsg
-- Never called nor address-taken: no call is recognised.
#guard wfOk "define i64 @strlen(ptr %s) {\n  ret i64 0\n}\n"
-- An alias under the built-in's name runs the aliasee's body.
#guard rejects "@memcpy = alias ptr (ptr, ptr, i64), ptr @my_memcpy\ndefine ptr @my_memcpy(ptr %d, ptr %s, i64 %n) {\n  ret ptr %d\n}\n" "unsupported alias @memcpy of @my_memcpy"
-- Another prototype is not the library function: its body runs.
#guard wfOk "define i32 @strlen(ptr %s) {\n  ret i32 0\n}\ndefine i32 @f(ptr %s) {\n  %n = call i32 @strlen(ptr %s)\n  ret i32 %n\n}\n"
#guard wfOk "define i32 @putchar(i64 %c) {\n  ret i32 0\n}\n"
-- C++'s replaceable allocation functions are replacements the built-ins defer to (`replaces?`).
#guard wfOk "define void @_ZdlPv(ptr %p) {\n  ret void\n}\n"
#guard wfOk "define ptr @_Znwm(i64 %n) {\n  ret ptr null\n}\n"
-- A declaration stays a built-in.
#guard wfOk "declare i64 @strlen(ptr)\ndefine i64 @f(ptr %s) {\n  %n = call i64 @strlen(ptr %s)\n  ret i64 %n\n}\n"
-- The names TargetLibraryInfo knows, not only the built-ins', at the prototypes it accepts
-- (`StdLib.tliRecognises`): `strcmp`, `qsort` (whose comparator C17 7.22.5p4 constrains), the C++
-- runtime's `__cxa_atexit` and `std::terminate`, which C++ does not let a program replace.
#guard rejects "define i32 @strcmp(ptr %a, ptr %b) {\n  ret i32 0\n}\ndefine i32 @f(ptr %p) {\n  %r = call i32 @strcmp(ptr %p, ptr %p)\n  ret i32 %r\n}\n" libcMsg
#guard rejects "define void @qsort(ptr %b, i64 %n, i64 %s, ptr %c) {\n  ret void\n}\n@p = global ptr @qsort\n" libcMsg
#guard rejects "define i32 @__cxa_atexit(ptr %f, ptr %o, ptr %d) {\n  ret i32 0\n}\ndefine i32 @f() {\n  %r = call i32 @__cxa_atexit(ptr null, ptr null, ptr null)\n  ret i32 %r\n}\n" libcMsg
#guard rejects "define void @_ZSt9terminatev() {\n  ret void\n}\ndefine void @f() {\n  call void @_ZSt9terminatev()\n  ret void\n}\n" libcMsg
-- `Long` is any integer of at least `int`'s width, `LDbl` any floating-point type, `Same` the
-- previous argument's type, `Ellip` a variadic function only.
#guard rejects "define i64 @labs(i64 %x) {\n  ret i64 %x\n}\n@p = global ptr @labs\n" libcMsg
#guard rejects "define x86_fp80 @floorl(x86_fp80 %x) {\n  ret x86_fp80 %x\n}\n@p = global ptr @floorl\n" libcMsg
#guard rejects "define i32 @sprintf(ptr %d, ptr %f, ...) {\n  ret i32 0\n}\n@p = global ptr @sprintf\n" libcMsg
#guard wfOk "define i32 @sprintf(ptr %d, ptr %f) {\n  ret i32 0\n}\n@p = global ptr @sprintf\n"
-- `Ellip` ends the match whatever fixed arguments remain (`isValidProtoForLibFunc`): `printf`
-- defined with a fixed argument past its format and `...` is the library's; without `...`, not.
#guard rejects "define i32 @printf(ptr %f, i32 %x, ...) {\n  ret i32 0\n}\n@p = global ptr @printf\n" libcMsg
#guard wfOk "define i32 @printf(ptr %f, i32 %x) {\n  ret i32 0\n}\n@p = global ptr @printf\n"
-- At another prototype, or under a C library name TargetLibraryInfo does not know (`index`), the
-- body runs: LLVM does not recognise the calls.
#guard wfOk "define void @qsort(ptr %b, i64 %n) {\n  ret void\n}\n@p = global ptr @qsort\n"
#guard wfOk "define ptr @index(ptr %s, i32 %c) {\n  ret ptr %s\n}\ndefine ptr @f(ptr %p) {\n  %r = call ptr @index(ptr %p, i32 97)\n  ret ptr %r\n}\n"
#guard wfOk "define i32 @strcmp(ptr %a, ptr %b) {\n  ret i32 0\n}\ndefine i32 @f(ptr %p) {\n  %r = call i32 @strcmp(ptr %p, ptr %p) nobuiltin\n  ret i32 %r\n}\n"
-- A built-in's name outside TargetLibraryInfo (`strchrnul`, `toupper`): LLVM does not recognise
-- the calls, and the built-in runs only for a declaration (`IR.Code.isBuiltin`). The program,
-- linked (`Start.link`), runs the definition's body, and the built-in when it declares the name.

/-- `main`'s result when the program `src` is linked and `main` runs at the zero oracle. -/
def mainRet (src : String) : Option Nat := do
  let m ← (elaborateText src).toOption
  let lm ← (Start.link m).toOption
  let f ← lm.funcs.findIdx? (·.name == "main")
  match (Exec.run {} lm (Exec.callSetup lm f []) Orc.zero (fun () _ _ => ()) 100000 ()).1 with
  | .done _ (.ok (.ret (.int _ (.val x))), _) => some x.toNat
  | _ => none

/-- `main` returns whether `strchrnul("a", 'x')` is null, under `fn` (a definition or a
declaration). The built-in returns the address of the terminating NUL. -/
def strchrnulSrc (fn : String) : String := fn ++ "
@s = constant [2 x i8] c\"a\\00\"
define i32 @main() {
  %p = call ptr @strchrnul(ptr @s, i32 120)
  %b = icmp eq ptr %p, null
  %r = zext i1 %b to i32
  ret i32 %r
}
"

def strchrnulDef := "define ptr @strchrnul(ptr %s, i32 %c) {\n  ret ptr null\n}\n"

#guard wfOk (strchrnulSrc strchrnulDef)
#guard mainRet (strchrnulSrc strchrnulDef) == some 1
#guard mainRet (strchrnulSrc "declare ptr @strchrnul(ptr, i32)\n") == some 0

/-- `main` returns `toupper('a')` under `fn`. -/
def toupperSrc (fn : String) : String :=
  fn ++ "define i32 @main() {\n  %r = call i32 @toupper(i32 97)\n  ret i32 %r\n}\n"

#guard mainRet (toupperSrc "define i32 @toupper(i32 %c) {\n  ret i32 7\n}\n") == some 7
#guard mainRet (toupperSrc "declare i32 @toupper(i32)\n") == some 65
-- They are C library names, which `--assumptions` lists under `libc_definitions`.
#guard StdLib.isCName "strchrnul" && StdLib.isCName "toupper" && StdLib.isCName "rawmemchr"
-- Its address taken, or an alias under its name, likewise.
#guard wfOk "define i32 @toupper(i32 %c) {\n  ret i32 %c\n}\n@p = global ptr @toupper\n"
#guard wfOk "@rawmemchr = alias ptr (ptr, i32), ptr @scan\ndefine ptr @scan(ptr %s, i32 %c) {\n  ret ptr %s\n}\n"
-- The calling function's `"no-builtins"` or `"no-builtin-strlen"` (TargetLibraryInfo is built
-- per calling function, `TargetLibraryInfo.h:280-300` at `llvmorg-23.1.6`): its calls are not
-- recognised and run the body, unless an `alwaysinline` call may carry them into a function
-- without it (`Elab.callsStayIn`).
def strlenFrom (callerAttrs : String) (rest : String := "") : String :=
  "define i64 @strlen(ptr %s) {\n  ret i64 0\n}\n" ++
  s!"define i64 @f(ptr %s){callerAttrs} \{\n  %n = call i64 @strlen(ptr %s)\n  ret i64 %n\n}\n" ++ rest

#guard wfOk (strlenFrom " \"no-builtins\"")
#guard wfOk (strlenFrom " \"no-builtin-strlen\"")
#guard wfOk (strlenFrom " \"no-builtins\"" "define i64 @g(ptr %s) {\n  %n = call i64 @f(ptr %s)\n  ret i64 %n\n}\n")
#guard rejects (strlenFrom " \"no-builtin-memcpy\"") libcMsg
#guard rejects (strlenFrom " \"no-builtins\"" "define i64 @g(ptr %s) {\n  %n = call i64 @strlen(ptr %s)\n  ret i64 %n\n}\n") libcMsg
#guard rejects (strlenFrom " \"no-builtins\" alwaysinline") libcMsg
#guard rejects (strlenFrom " \"no-builtins\"" "define i64 @g(ptr %s) {\n  %n = call i64 @f(ptr %s) alwaysinline\n  ret i64 %n\n}\n") libcMsg
#guard rejects (strlenFrom " \"no-builtins\"" "define i64 @g(ptr %s, ptr %h) {\n  %n = call i64 %h(ptr %s) alwaysinline\n  ret i64 %n\n}\n") libcMsg

/-! ## Definitions LLVM's own calls reach (`X1`, `X2`, `X3`, and `libc-replacement`'s `malloc`) -/

/-- The definitions `--assumptions` lists under `libc_replacements`
(`Elab.libcReplacements`). -/
def replaced (s : String) : List String :=
  match LLVM2Lean.Frontend.parseModule s, elaborateText s with
  | .ok rm, .ok m => LLVM2Lean.Frontend.Elab.libcReplacements rm m
  | _, _ => []

/-- The module is accepted, and `libc-replacement` covers exactly `names`. -/
def keptUnder (s : String) (names : List String) : Bool := wfOk s && replaced s == names

/-- A module that defines `calloc` as `callocDef` (a whole line), declares or defines `malloc` as
`mallocDef`, and has `g` call `malloc` with the function attributes `gAttrs`, the call-site
attributes `site` (`X1`). -/
def x1Src (callocDef mallocDef gAttrs site : String) : String :=
  callocDef ++ mallocDef ++
  s!"define ptr @g(i64 %n){gAttrs} \{\n  %p = call ptr @malloc(i64 %n){site}\n  ret ptr %p\n}\n"

def callocBody := "define ptr @calloc(i64 %n, i64 %s) {\n  ret ptr null\n}\n"
def callocNb := "define ptr @calloc(i64 %n, i64 %s) nobuiltin {\n  ret ptr null\n}\n"
def mallocDecl := "declare ptr @malloc(i64)\n"

-- `X1`: dead-store elimination may send `malloc` and a zeroing `memset` to the module's `calloc`,
-- whatever `nobuiltin` says (`tryFoldIntoCalloc`), and writes the library's attributes onto it.
#guard rejects (x1Src callocBody mallocDecl "" "") "unsupported X1: the module defines @calloc"
#guard rejects (x1Src callocBody mallocDecl "" "") "@g may call @malloc"
#guard rejects (x1Src callocNb mallocDecl "" "") "unsupported X1"
-- `nobuiltin` on the `malloc` call or on its definition stops no swap.
#guard rejects (x1Src callocNb mallocDecl "" " nobuiltin") "unsupported X1"
#guard rejects (x1Src callocNb "define ptr @malloc(i64 %n) nobuiltin {\n  ret ptr null\n}\n" ""
  " nobuiltin") "unsupported X1"
-- Another function's `"no-builtin-malloc"` does not help `g`.
#guard rejects
  (x1Src callocNb (mallocDecl ++ "define void @h() \"no-builtin-malloc\" {\n  ret void\n}\n")
    "" "") "unsupported X1"
-- Kept: `g` without `malloc` or `calloc` in its library-call info.
#guard keptUnder (x1Src callocNb mallocDecl " \"no-builtin-malloc\"" "") []
#guard keptUnder (x1Src callocNb mallocDecl " \"no-builtin-calloc\"" "") []
#guard keptUnder (x1Src callocNb mallocDecl " \"no-builtins\"" "") []
-- Kept: `calloc` declared, or defined at another prototype (external), or no call of `malloc`.
#guard keptUnder (x1Src "declare ptr @calloc(i64, i64)\n" mallocDecl "" "") []
#guard keptUnder (x1Src "define ptr @calloc(i64 %n) nobuiltin {\n  ret ptr null\n}\n" mallocDecl "" "")
  []
#guard keptUnder (callocNb ++ "define void @g() {\n  ret void\n}\n") []

/-- A module that defines `malloc` `nobuiltin` as `mallocDef`, declares `realloc` as `reallocDecl`,
and has `g`, with the function attributes `gAttrs`, call it with the call-site attributes `site`
(`X2`). -/
def x2Src (mallocDef reallocDecl gAttrs site : String) : String :=
  mallocDef ++ reallocDecl ++
  s!"define ptr @g(ptr %p, i64 %n){gAttrs} \{\n" ++
  s!"  %q = call ptr @realloc(ptr %p, i64 %n){site}\n  ret ptr %q\n}\n"

def mallocNb := "define ptr @malloc(i64 %n) nobuiltin {\n  ret ptr null\n}\n"
def reallocDecl := "declare ptr @realloc(ptr, i64)\n"

-- `X2`: InstCombine may turn a recognised `realloc(NULL, n)` into a call of the module's `malloc`.
#guard rejects (x2Src mallocNb reallocDecl "" "") "unsupported X2: the module defines @malloc"
#guard rejects (x2Src mallocNb reallocDecl "" "") "@g call @realloc"
-- Kept: `malloc` declared; the call `nobuiltin`, or `g` without `realloc` in its library-call
-- info.
#guard keptUnder (x2Src mallocDecl reallocDecl "" "") []
#guard keptUnder (x2Src mallocNb reallocDecl "" " nobuiltin") []
#guard keptUnder (x2Src mallocNb reallocDecl " \"no-builtin-realloc\"" "") []
#guard keptUnder (x2Src mallocNb reallocDecl " \"no-builtins\"" "") []
-- Kept: no call of `realloc`.
#guard keptUnder (mallocNb ++ reallocDecl) []

/-- A module that defines `strdup` as `strdupDef`, declares `strndup`, and has `g` call it with the
call-site attributes `site` (`X3`). -/
def x3Src (strdupDef site : String) : String :=
  strdupDef ++ "declare ptr @strndup(ptr, i64)\n" ++
  s!"define ptr @g(ptr %s) \{\n  %q = call ptr @strndup(ptr %s, i64 3){site}\n  ret ptr %q\n}\n"

def strdupNb := "define ptr @strdup(ptr %s) nobuiltin {\n  ret ptr null\n}\n"

-- `X3`: LLVM may turn a recognised `strndup` of a short constant string into a call of the
-- module's `strdup`.
#guard rejects (x3Src strdupNb "") "unsupported X3: the module defines @strdup"
#guard rejects (x3Src strdupNb "") "@g call @strndup"
-- Kept: `strdup` declared, the call `nobuiltin`, no call of `strndup`.
#guard keptUnder (x3Src "declare ptr @strdup(ptr)\n" "") []
#guard keptUnder (x3Src strdupNb " nobuiltin") []
#guard keptUnder (strdupNb ++ "declare ptr @strndup(ptr, i64)\n") []

-- `checkLibcDefinitions` does not refuse these names either, and `libc-replacement` covers only
-- `malloc`'s swap: a recognised call of the module's `malloc` (`calloc` is a name LLVM can emit,
-- so the swap may reach it), and the module's own `strdup` and `strndup` that a recognised call
-- or a used address reaches (`strdupRecognised`; LLVM treats both as allocators and the semantics
-- has no form for that yet).
#guard keptUnder ("define ptr @malloc(i64 %n) {\n  ret ptr null\n}\n" ++
  "define ptr @g() {\n  %p = call ptr @malloc(i64 8)\n  ret ptr %p\n}\n") ["malloc"]
#guard keptUnder "define ptr @strdup(ptr %s) {\n  ret ptr %s\n}\n@fp = global ptr @strdup\n"
  ["strdup"]
-- A recognised call of the module's own `strdup` or `strndup`: kept, under the assumption. A call
-- that is `nobuiltin`, or from a `"no-builtins"` function, or a definition never called: no label.
def strdupCall (name args dflt gAttrs site : String) : String :=
  s!"define ptr @{name}({args}) \{\n  ret ptr null\n}\n" ++
  s!"define ptr @g(ptr %s){gAttrs} \{\n  %q = call ptr @{name}({dflt}){site}\n  ret ptr %q\n}\n"
#guard keptUnder (strdupCall "strdup" "ptr %s" "ptr %s" "" "") ["strdup"]
#guard keptUnder (strdupCall "strndup" "ptr %s, i64 %n" "ptr %s, i64 3" "" "") ["strndup"]
#guard keptUnder (strdupCall "strdup" "ptr %s" "ptr %s" "" " nobuiltin") []
#guard keptUnder (strdupCall "strdup" "ptr %s" "ptr %s" " \"no-builtins\"" "") []
#guard keptUnder (strdupCall "strndup" "ptr %s, i64 %n" "ptr %s, i64 3" " \"no-builtin-strndup\"" "")
  []
#guard keptUnder "define ptr @strdup(ptr %s) {\n  ret ptr %s\n}\n" []
-- The swap's conditions broken: no caller of `malloc`, `calloc` a name LLVM cannot emit (another
-- prototype, a global variable), or the callers' library-call info lacks `malloc` or `calloc`.
#guard keptUnder "define ptr @malloc(i64 %n) {\n  ret ptr null\n}\n" []
#guard keptUnder ("define ptr @malloc(i64 %n) {\n  ret ptr null\n}\n" ++
  "declare ptr @calloc(i64)\n" ++
  "define ptr @g() {\n  %p = call ptr @malloc(i64 8)\n  ret ptr %p\n}\n") []
#guard keptUnder ("define ptr @malloc(i64 %n) {\n  ret ptr null\n}\n@calloc = global i64 0\n" ++
  "define ptr @g() {\n  %p = call ptr @malloc(i64 8)\n  ret ptr %p\n}\n") []
#guard keptUnder ("define ptr @malloc(i64 %n) {\n  ret ptr null\n}\n" ++
  "define ptr @g() \"no-builtin-calloc\" {\n  %p = call ptr @malloc(i64 8)\n  ret ptr %p\n}\n") []
#guard keptUnder ("define ptr @malloc(i64 %n) {\n  ret ptr null\n}\n" ++
  "define ptr @g() \"no-builtins\" {\n  %p = call ptr @malloc(i64 8)\n  ret ptr %p\n}\n") []
-- The body runs: `main` reads the byte the module's `strdup` returns a pointer to.
#guard mainRet ("@s = constant [2 x i8] c\"a\\00\"\n" ++
  "define ptr @strdup(ptr %s) {\n  ret ptr %s\n}\ndefine i32 @main() {\n" ++
  "  %p = call ptr @strdup(ptr @s)\n  %c = load i8, ptr %p\n  %r = zext i8 %c to i32\n" ++
  "  ret i32 %r\n}\n") == some 97
-- Another library function still is refused (`strlenSrc` above): `memcpy` too.
#guard rejects ("define ptr @memcpy(ptr %d, ptr %s, i64 %n) {\n  ret ptr %d\n}\n" ++
  "define ptr @g(ptr %d, ptr %s) {\n  %r = call ptr @memcpy(ptr %d, ptr %s, i64 4)\n" ++
  "  ret ptr %r\n}\n") libcMsg

/-! ### Invokes and address uses -/

/-- The result binding of a call returning `ret`. -/
def res (ret : String) : String := if ret == "void" then "" else "%q = "

/-- A function `g` that `invoke`s `callee` with `args` (a call of a function that may unwind). -/
def invokeSrc (ret callee args : String) : String :=
  "declare i32 @__gxx_personality_v0(...)\n" ++
  "define ptr @g(ptr %p, i64 %n) personality ptr @__gxx_personality_v0 {\n  " ++
  s!"{res ret}invoke {ret} @{callee}({args}) to label %ok unwind label %lp\n" ++
  "ok:\n  ret ptr null\nlp:\n  %l = landingpad { ptr, i32 } cleanup\n  resume { ptr, i32 } %l\n}\n"

/-- A function `g` that calls through the pointer stored in `@fp` (`ret`, `args`). -/
def indirectSrc (ret args : String) : String :=
  s!"define ptr @g(ptr %p, i64 %n) \{\n  %f = load ptr, ptr @fp\n" ++
  s!"  {res ret}call {ret} %f({args})\n" ++
  "  ret ptr null\n}\n"

def strndupDecl := "declare ptr @strndup(ptr, i64)\n"

-- `X1`: an `invoke` of `malloc`; `malloc`'s address used.
#guard rejects (callocNb ++ mallocDecl ++ invokeSrc "ptr" "malloc" "i64 %n") "unsupported X1"
#guard rejects (callocNb ++ mallocDecl ++ "@fp = global ptr @malloc\n" ++
  indirectSrc "ptr" "i64 %n") "unsupported X1"
-- Kept: an indirect call, `malloc`'s address unused.
#guard keptUnder (callocNb ++ mallocDecl ++ "@fp = global ptr null\n" ++ indirectSrc "ptr" "i64 %n")
  []
-- `X2`: an `invoke` of `realloc`; `realloc`'s address used, with no call.
#guard rejects (mallocNb ++ reallocDecl ++ invokeSrc "ptr" "realloc" "ptr %p, i64 %n")
  "unsupported X2"
#guard rejects (mallocNb ++ reallocDecl ++ "@fp = global ptr @realloc\n") "unsupported X2"
-- `X3`: an `invoke` of `strndup`; `strndup`'s address used, with no call.
#guard rejects (strdupNb ++ strndupDecl ++ invokeSrc "ptr" "strndup" "ptr %p, i64 3")
  "unsupported X3"
#guard rejects (strdupNb ++ strndupDecl ++ "@fp = global ptr @strndup\n") "unsupported X3"

/-! ### Replaceable C++ allocation functions (`X5`, `X9`, `X6`, `X7`) -/

/-- `_ZdlPv` (`operator delete(void*)`) defined with the attributes `defAttrs`, and `g` calling it
with the call-site attributes `site`. -/
def x5Src (defAttrs site : String) : String :=
  s!"define void @_ZdlPv(ptr %p){defAttrs} \{\n  ret void\n}\n" ++
  s!"define void @g(ptr %p) \{\n  call void @_ZdlPv(ptr %p){site}\n  ret void\n}\n"

def newDef := "define ptr @_Znwm(i64 %n) {\n  ret ptr null\n}\n"
def newCall := "define ptr @g() {\n  %p = call ptr @_Znwm(i64 8)\n  ret ptr %p\n}\n"
def delDef := "define void @_ZdlPv(ptr %p) {\n  ret void\n}\n"

-- `X5`: a recognised call of a module-defined delete, `invoke` too, and `delete[]`.
#guard rejects (x5Src "" "") "unsupported X5: the module defines @_ZdlPv, a replaceable C++ delete"
#guard rejects (x5Src "" "") "@g call it"
#guard rejects (x5Src " nobuiltin" " builtin") "unsupported X5"
#guard rejects (delDef ++ invokeSrc "void" "_ZdlPv" "ptr %p") "unsupported X5"
#guard rejects ("define void @_ZdaPv(ptr %p) {\n  ret void\n}\ndefine void @g(ptr %p) {\n  " ++
  "call void @_ZdaPv(ptr %p)\n  ret void\n}\n") "unsupported X5: the module defines @_ZdaPv"
-- Kept: the call `nobuiltin`, the definition `nobuiltin`, no call, a caller `"no-builtins"`.
#guard wfOk (x5Src "" " nobuiltin")
#guard wfOk (x5Src " nobuiltin" "")
#guard wfOk delDef
#guard wfOk ((x5Src "" "").replace "define void @g(ptr %p) {"
  "define void @g(ptr %p) \"no-builtins\" {")
-- `X9`: the same for a new, `invoke` too.
#guard rejects (newDef ++ newCall)
  "unsupported X9: the module defines @_Znwm, a replaceable C++ new"
#guard rejects (newDef ++ invokeSrc "ptr" "_Znwm" "i64 %n") "unsupported X9"
#guard wfOk (newDef ++ newCall.replace "(i64 8)" "(i64 8) nobuiltin")
#guard wfOk newDef
-- `X6`: the address of such a definition used (a call through it is not needed).
#guard rejects (delDef ++ "@fp = global ptr @_ZdlPv\n") "unsupported X6: the definition of @_ZdlPv"
#guard rejects (delDef ++ "@fp = global ptr @_ZdlPv\n" ++ indirectSrc "void" "ptr %p")
  "unsupported X6"
-- Kept: the same for `strdup` (no route a recognised call or `X3` does not have), under
-- `libc-replacement` where the indirect call site is `builtin`, none where it is not.
#guard keptUnder ("define ptr @strdup(ptr %p) nobuiltin {\n  ret ptr null\n}\n" ++
  "@fp = global ptr @strdup\n" ++
  "define ptr @g(ptr %p) {\n  %f = load ptr, ptr @fp\n" ++
  "  %q = call ptr %f(ptr %p) builtin\n  ret ptr %q\n}\n") ["strdup"]
#guard keptUnder ("define ptr @strdup(ptr %p) nobuiltin {\n  ret ptr null\n}\n" ++
  "@fp = global ptr @strdup\n") []
-- Kept: a `nobuiltin` definition, its address used, no indirect call `builtin`.
#guard wfOk ("define void @_ZdlPv(ptr %p) nobuiltin {\n  ret void\n}\n@fp = global ptr @_ZdlPv\n" ++
  indirectSrc "void" "ptr %p")
-- `X7`: a local definition under such a name at another prototype.
#guard rejects "define internal void @_ZdlPv(i64 %p) {\n  ret void\n}\n"
  "unsupported X7: the local definition of @_ZdlPv"
-- The same for the C allocation names, where the prototype is one a pass may make the library's
-- (DeadArgElim removes a parameter, ArgPromotion turns a pointer into a value): the module's own
-- parameters hold the library's in order, and it returns the library's type.
#guard rejects "define internal ptr @malloc(i64 %n, i32 %dead) {\n  ret ptr null\n}\n"
  "unsupported X7: the local definition of @malloc, under the name @malloc"
#guard rejects "define private ptr @calloc(i64 %n, i64 %s, i32 %dead) {\n  ret ptr null\n}\n"
  "unsupported X7: the local definition of @calloc"
#guard rejects "define internal ptr @malloc(ptr %p) {\n  ret ptr null\n}\n" "unsupported X7"
#guard rejects "define internal ptr @strdup(ptr %s, i64 %dead) {\n  ret ptr null\n}\n"
  "unsupported X7: the local definition of @strdup"
#guard rejects "define private ptr @strndup(i32 %dead, ptr %s, i64 %n) {\n  ret ptr null\n}\n"
  "unsupported X7: the local definition of @strndup"
-- Kept: no widening or added parameter (`i32` for `i64`, one parameter for two), another return
-- type, varargs, external linkage, a local definition at the library's own prototype.
#guard keptUnder "define private ptr @malloc(i32 %p) {\n  ret ptr null\n}\n" []
#guard keptUnder "define internal ptr @calloc(i64 %n) {\n  ret ptr null\n}\n" []
#guard keptUnder "define internal i32 @malloc(i64 %n, i32 %dead) {\n  ret i32 0\n}\n" []
#guard keptUnder "define internal ptr @malloc(i64 %n, ...) {\n  ret ptr null\n}\n" []
#guard keptUnder "define ptr @malloc(i64 %n, i32 %dead) {\n  ret ptr null\n}\n" []
#guard keptUnder "define internal ptr @malloc(i64 %n) {\n  ret ptr null\n}\n" []
-- Kept: the same at external linkage, a local function at the table's prototype (no call), a name
-- the tables do not hold.
#guard wfOk "define void @_ZdlPv(i64 %p) {\n  ret void\n}\n"
#guard wfOk "define internal void @_ZdlPv(ptr %p) {\n  ret void\n}\n"
#guard wfOk "define internal i32 @realloc(i32 %p) {\n  ret i32 0\n}\n"

/-! ### Aliases under library names, and calls through aliases (`X10`) -/

/-- An alias `@{name}` of the local `@impl`, and `g` calling it. -/
def aliasSrc (name linkage : String) : String :=
  "define internal ptr @impl(i64 %n) {\n  ret ptr null\n}\n" ++
  s!"@{name} = {linkage}alias ptr (i64), ptr @impl\n" ++
  s!"define ptr @g() \{\n  %p = call ptr @{name}(i64 8)\n  ret ptr %p\n}\n"

-- A library-table name, `dso_local` or `hidden` or neither, over a local function: GlobalOpt
-- renames the aliasee to the alias's name.
#guard rejects (aliasSrc "_Znwm" "") "unsupported X10: the alias @_Znwm"
#guard rejects (aliasSrc "_Znwm" "dso_local ") "unsupported X10"
#guard rejects (aliasSrc "_Znwm" "hidden ") "unsupported X10"
#guard rejects (aliasSrc "_ZdlPv" "") "unsupported X10"
-- Another C library name: `strlen`, here at another prototype (at its own,
-- `checkLibcDefinitions` refuses first).
#guard rejects (aliasSrc "strlen" "") "unsupported X10: the alias @strlen"
-- Under a C allocation name the alias gives its local aliasee the effective name, and the routes
-- read it so. Kept: `malloc`, at its prototype, with the swap reaching it (`libc-replacement`),
-- and `calloc`, at another prototype, with nothing to reach.
#guard keptUnder (aliasSrc "malloc" "") ["malloc"]
#guard keptUnder (aliasSrc "calloc" "") []
-- `X2` through the alias: GlobalOpt renames the local `@impl` to `malloc`, which InstCombine's
-- `realloc` fold then calls.
#guard rejects (aliasSrc "malloc" "" ++ reallocDecl ++
  "define ptr @h(ptr %p, i64 %n) {\n  %q = call ptr @realloc(ptr %p, i64 %n)\n  ret ptr %q\n}\n")
  "unsupported X2: the module defines @malloc"
-- `X7` through the alias: `@impl` may become `calloc` once a pass removes its dead parameter.
#guard rejects ("define internal ptr @impl(i64 %n, i64 %s, i32 %dead) {\n  ret ptr null\n}\n" ++
  "@calloc = alias ptr (i64, i64, i32), ptr @impl\n")
  "unsupported X7: the local definition of @impl, under the name @calloc"
-- An external aliasee gives no route: LLVM keeps the call through the alias.
#guard keptUnder ("define ptr @impl(i64 %n) {\n  ret ptr null\n}\n" ++
  "@malloc = alias ptr (i64), ptr @impl\n" ++ reallocDecl ++
  "define ptr @h(ptr %p, i64 %n) {\n  %q = call ptr @realloc(ptr %p, i64 %n)\n  ret ptr %q\n}\n")
  []
-- Kept: an alias under a name the tables do not hold.
#guard wfOk (aliasSrc "other" "")

/-- A `nobuiltin` `_Znwm` defined, an alias `@a` of it, and `g` calling `@a` with `site`. -/
def aliasCall (site : String) : String :=
  "define ptr @_Znwm(i64 %n) nobuiltin {\n  ret ptr null\n}\n" ++
  "@a = alias ptr (i64), ptr @_Znwm\n" ++
  s!"define ptr @g() \{\n  %p = call ptr @a(i64 8){site}\n  ret ptr %p\n}\n"

-- A `builtin` call through the alias is a call of `_Znwm` that LLVM recognises.
#guard rejects (aliasCall " builtin") "unsupported X9: the module defines @_Znwm"
-- A call through the alias that is not `builtin` is not recognised (the definition is
-- `nobuiltin`).
#guard !(rejects (aliasCall "") "unsupported X9")

/-! ## Definitions a call LLVM writes may reach (`Elab.checkLibcEmitted`) -/

def emitMsg := "that the module calls, and that LLVM may call in place of another library call"
def backMsg := "which LLVM's back end may call as the library or runtime function of that name"

/-- A module that defines `puts` as `putsDef`, and whose `main`, with the function attributes
`attrs`, calls `printf("hi\n")` with the call-site attributes `site`, then runs `rest`. LLVM
23.1.6 at `-O2` turns the call into `puts("hi")`, which runs the module's `puts`. -/
def putsSrc (putsDef attrs site rest : String) : String :=
  "@s = constant [4 x i8] c\"hi\\0A\\00\"\ndeclare i32 @printf(ptr, ...)\n" ++ putsDef ++
  s!"define i32 @main(){attrs} \{\n  %r = call i32 (ptr, ...) @printf(ptr @s){site}\n" ++
  s!"{rest}  ret i32 0\n}\n"

def putsDef := "define i32 @puts(ptr %p) {\n  ret i32 0\n}\n"
def putsCall := "  %q = call i32 @puts(ptr @s) nobuiltin\n"
def putsNb := "define i32 @puts(ptr %p) nobuiltin {\n  ret i32 0\n}\n"

-- The route: kept, `puts` under `libc-replacement`, `nobuiltin` or not (`isLibFuncEmittable`
-- does not read it).
#guard keptUnder (putsSrc putsDef "" "" "") ["puts"]
#guard keptUnder (putsSrc putsNb "" "" "") ["puts"]
-- The module's own call, an alias over the definition or its address: the attributes LLVM
-- writes bind them, where the body runs. Refused (the address of a definition that is not
-- `nobuiltin` is `checkLibcDefinitions`' already).
#guard rejects (putsSrc putsDef "" "" putsCall) emitMsg
#guard rejects (putsSrc putsNb "" "" "" ++ "@a = alias i32 (ptr), ptr @puts\n") emitMsg
#guard rejects (putsSrc putsNb "" "" "" ++ "@fp = global ptr @puts\n") emitMsg
#guard rejects (putsSrc putsDef "" "" "" ++ "@fp = global ptr @puts\n") libcMsg
-- An `invoke` of `printf`, or its address used, is a source too.
#guard rejects (putsNb ++ "declare i32 @printf(ptr, ...)\n" ++
  invokeSrc "i32 (ptr, ...)" "printf" "ptr %p" ++ "@fp = global ptr @puts\n") emitMsg
#guard keptUnder (putsNb ++ "declare i32 @printf(ptr, ...)\n" ++
  invokeSrc "i32 (ptr, ...)" "printf" "ptr %p") ["puts"]
#guard keptUnder (putsDef ++ "declare i32 @printf(ptr, ...)\n@fp = global ptr @printf\n" ++
  "define i32 @main() {\n  ret i32 0\n}\n") ["puts"]
-- The conditions broken: as before, no route, nothing listed, the body runs.
#guard keptUnder (putsSrc putsDef " \"no-builtin-puts\"" "" putsCall) []
#guard keptUnder (putsSrc putsDef " \"no-builtins\"" "" putsCall) []
#guard keptUnder (putsSrc putsDef "" " nobuiltin" putsCall) []
#guard keptUnder (putsSrc "define i64 @puts(ptr %p) {\n  ret i64 0\n}\n" "" "" "") []
#guard keptUnder (putsSrc "" "" "" "") []
-- A chain: `printf` to `puts` to `putchar`.
#guard rejects (putsSrc "define i32 @putchar(i32 %c) {\n  ret i32 %c\n}\n" "" ""
  "  %q = call i32 @putchar(i32 10) nobuiltin\n") emitMsg

/-- `strlen` defined, called `nobuiltin` from `f`, and `h` holding `body`. -/
def strlenLoop (body : String) : String :=
  strlenSrc "" " nobuiltin" ++ s!"define void @h(ptr %p) \{\n{body}}\n"

-- LoopIdiomRecognize writes `strlen` for a loop: refused; without a loop the body runs.
#guard rejects (strlenLoop "entry:\n  br label %l\nl:\n  br label %l\n") emitMsg
#guard keptUnder (strlenLoop "  ret void\n") []

/-- `memset` defined as `d`, and `g` with the function attributes `attrs` calling
`llvm.memset`, which the back end lowers to a call of `memset`. -/
def memsetSrc (d attrs : String) : String :=
  d ++ "declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)\n" ++
  s!"define void @g(ptr %p, i64 %n){attrs} \{\n" ++
  "  call void @llvm.memset.p0.i64(ptr %p, i8 0, i64 %n, i1 false)\n  ret void\n}\n"

def memsetDef := "define ptr @memset(ptr %d, i32 %c, i64 %n) {\n  ret ptr %d\n}\n"

-- The back end calls `memset` whatever the attributes, and writes no attribute: kept under
-- `libc-replacement`, the module's own `nobuiltin` calls included.
#guard keptUnder (memsetSrc memsetDef "") ["memset"]
#guard keptUnder (memsetSrc memsetDef " \"no-builtins\"") ["memset"]
#guard keptUnder (memsetSrc memsetDef "" ++
  "define void @k(ptr %p) {\n  %r = call ptr @memset(ptr %p, i32 0, i64 4) nobuiltin\n" ++
  "  ret void\n}\n")
  ["memset"]
-- At another prototype the back end's call passes other arguments: refused.
#guard rejects (memsetSrc "define void @memset(ptr %d, i8 %c, i64 %n) {\n  ret void\n}\n" "")
  backMsg
-- `fmod` for an `frem`.
#guard keptUnder ("define double @fmod(double %x, double %y) {\n  ret double %x\n}\n" ++
  "define double @g(double %x) {\n  %r = frem double %x, 2.0\n  ret double %r\n}\n") ["fmod"]
-- A runtime function for an `i128` division: refused, no assumption covers it; without the
-- division the body runs (`Tests/InterpCli/Proof.lean`).
#guard rejects ("define i128 @__udivti3(i128 %a, i128 %b) {\n  ret i128 0\n}\n" ++
  "define i128 @g(i128 %a, i128 %b) {\n  %r = udiv i128 %a, %b\n  ret i128 %r\n}\n") backMsg
#guard keptUnder "define i128 @__udivti3(i128 %a, i128 %b) {\n  ret i128 0\n}\n" []
-- `memcmp`, which MergeICmps writes for comparisons anywhere, called by the module: refused.
#guard rejects ("define i32 @memcmp(ptr %a, ptr %b, i64 %n) {\n  ret i32 0\n}\n" ++
  "define i32 @g(ptr %a) {\n  %r = call i32 @memcmp(ptr %a, ptr %a, i64 1) nobuiltin\n" ++
  "  ret i32 %r\n}\n") emitMsg
-- A `"modular-format"` naming a function the module defines.
#guard rejects ("declare i32 @printf(ptr, ...) \"modular-format\"=\"printf,1,2,my_printf," ++
  "printf,float\"\ndefine i32 @my_printf(ptr %f, ...) {\n  ret i32 0\n}\n")
  "unsupported \"modular-format\" naming @my_printf"

/-! ## A module without a data layout -/

-- The types' layouts under LangRef's default specifications and x86-64's.
#guard abiAgrees (.int 32) && !abiAgrees (.int 33) && !abiAgrees (.int 64)
#guard layoutAgrees (.int 64) && !layoutAgrees (.int 65) && !layoutAgrees (.int 128)
#guard layoutAgrees (.arr 4 (.int 64)) && !abiAgrees (.arr 4 (.int 64))
#guard !layoutAgrees (.struct false [.int 32, .int 64])
#guard layoutAgrees (.struct true [.int 32, .int 64])
#guard layoutAgrees (.struct false [.int 32, .ptr 0, .fp .double, .fp .x86_fp80])
#guard layoutAgrees (.vec 2 (.int 64)) && abiAgrees (.vec 2 (.int 64))
-- Fields of other ABI alignments at the same offsets: everything but the alignment agrees.
#guard layoutAgrees (.struct false [.int 64, .int 64]) && !abiAgrees (.struct false [.int 64, .int 64])
#guard layoutAgrees (.struct false [.int 32, .int 32, .int 64])
-- The same size (32 bytes, the vector's 16-byte alignment) but the `i64` at offset 4, not 8.
#guard !layoutAgrees (.struct false [.int 32, .int 64, .vec 4 (.int 32)])
#guard !layoutAgrees (.struct false [.int 8, .arr 2 (.int 64)])

def layoutMsg := "unsupported module without a target datalayout"

/-- x86-64's layout line. -/
def x86dl := "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"\n"

/-- A field of `%T` read through a `getelementptr`: its offset is 4 under the default layout, 8
under x86-64's. -/
def fieldSrc := "%T = type { i32, i64 }
define i64 @f(ptr %p) {
  %q = getelementptr %T, ptr %p, i64 0, i32 1
  %v = load i64, ptr %q, align 4
  ret i64 %v
}
"

#guard rejects fieldSrc layoutMsg
#guard rejects ("target triple = \"x86_64-unknown-linux-gnu\"\n" ++ fieldSrc) layoutMsg
#guard wfOk (x86dl ++ fieldSrc)
-- Packed, the offsets do not depend on the alignments.
#guard wfOk "%T = type <{ i32, i64 }>
define i64 @f(ptr %p) {
  %q = getelementptr %T, ptr %p, i64 0, i32 1
  %v = load i64, ptr %q, align 1
  ret i64 %v
}
"
-- A scalar `i64`: same size and preferred alignment under both.
#guard wfOk "define i64 @f() {
  %a = alloca i64
  store i64 1, ptr %a, align 8
  %v = load i64, ptr %a, align 8
  ret i64 %v
}
"
#guard wfOk "@g = global [4 x i64] zeroinitializer\ndefine ptr @f() {\n  %q = getelementptr i64, ptr @g, i64 2\n  ret ptr %q\n}\n"
-- A `load` or `store` without `align` takes the ABI alignment of the module's layout: 4 for an
-- `i64` under the default specifications, 8 under x86-64's.
def alignOf (src : String) : List Nat :=
  ((elab! src).funcs[0]!.blocks[0]!.insts).filterMap fun
    | .load _ _ a .. | .store _ _ _ a .. => some a
    | _ => none
def noAlignSrc := "define i64 @f(ptr %p) {\n  store i64 1, ptr %p\n  %v = load i64, ptr %p\n  ret i64 %v\n}\n"
#guard alignOf noAlignSrc == [4, 4]
#guard alignOf (x86dl ++ noAlignSrc) == [8, 8]
-- An integer wider than 64 bits: another preferred alignment (8 against 16).
#guard rejects "@g = global i128 0\n" layoutMsg
#guard rejects "define void @f() {\n  %a = alloca i96\n  ret void\n}\n" layoutMsg
-- Its bytes do not depend on the layout: a load or store of it is kept, and of an array of `i128`
-- (stride 16 under both); an array of `i96` has another stride (12 against 16).
#guard wfOk "define void @f(ptr %p) {\n  %v = load [2 x i128], ptr %p, align 16\n  ret void\n}\n"
#guard rejects "define void @f(ptr %p) {\n  %v = load [2 x i96], ptr %p, align 16\n  ret void\n}\n" layoutMsg
#guard wfOk "define i80 @f(ptr %p) {\n  %v = load i80, ptr %p, align 16\n  ret i80 %v\n}\n"
#guard rejects "define i80 @f(ptr %p) {\n  %q = getelementptr i80, ptr %p, i64 1\n  ret i80 0\n}\n" layoutMsg
-- An external global without `align` is placed at its type's ABI alignment.
#guard rejects "@g = external global i64\n" layoutMsg
#guard wfOk "@g = external global i64, align 8\n"
#guard wfOk "@g = global i64 0\n"
-- An `sret` argument without `align` is checked at its type's ABI alignment; a `byval` one
-- without `align` is `unsupported` when the call runs, so only its layout counts here.
#guard rejects "declare void @h(ptr sret([2 x i64]))\n" layoutMsg
#guard wfOk "declare void @h(ptr sret([2 x i64]) align 8)\n"
#guard wfOk "declare void @h(ptr byval([2 x i64]))\n"
#guard rejects "%T = type { i32, i64 }\ndeclare void @h(ptr byval(%T) align 8)\n" layoutMsg
-- A constant `getelementptr` into such a struct.
#guard rejects "%T = type { i32, i64 }\n@g = global %T zeroinitializer\n@p = global ptr getelementptr (%T, ptr @g, i64 0, i32 1)\n" layoutMsg

end LLVM2Lean.Tests.Frontend.Elab.Exact
