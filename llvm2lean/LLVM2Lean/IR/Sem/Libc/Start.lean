import LLVM2Lean.IR.Sem.Libc.Base
import LLVM2Lean.IR.Sem.Libc.Ctype
import LLVM2Lean.IR.Sem.Libc.LibState
import LLVM2Lean.IR.Sem.Havoc
import LLVM2Lean.IR.Syntax.Wf

/-!
# The start link: the C library's data symbols and the start function

(docs: modules and global values, "The start link")

A program is `main` linked against the C library's start file and data (`crt1.o` and `libc.so`).
`Start.link` makes that link a transformation of the module, so that `IR.run` and `initModule`
stay as they are: `IR.runProgram` (`IR/Sem/Run.lean`) runs the linked module from its start
function.

* **The data symbols** (`dataSyms`). A declared global under one of the names below gets an
  initialiser: a standard stream (`stdin`, `stdout`, `stderr`) points to its `FILE` object, which
  the link adds when the module does not declare it (glibc's `_IO_2_1_stdin_` …, 216 bytes, aligned
  to 8, contents poison until the library's streams are modelled; a declared one gets the same
  poison as its initialiser, not the environment's bytes of other declarations); `environ` (or
  `__environ`) is
  null until the start function stores `envp` in it. A module that searches the environment
  (`getenv`, `Libc.EnvFn`) and declares neither gets the library's object all the same, as the
  link's own local global `__llvm2lean.environ` (`environGlobal`); the environment's searches find
  whichever the module has by name (`Libc.environId?`). Such a module may not define `environ` or
  `__environ` itself: the library's `getenv` reads its own object, which the definition would
  interpose. `__libc_single_threaded` (glibc's `char`, `<sys/single_threaded.h>`) is `1`, the
  process being single-threaded at startup; the first `pthread_create` writes `0`, before the
  thread it starts runs (`singleFirst?`, `IR/Concurrency/ThreadLib.lean`). Any other declared
  global under a name of the C library's data (`StdLib.dataNames`) refuses the link: its value is
  the library's, which the semantics does not model, where any other declaration holds the
  environment's bytes (`initModule`).
* **The ctype tables** (`Libc.ctypeObjects`, `IR/Sem/Libc/Ctype.lean`): for each of
  `__ctype_b_loc`, `__ctype_tolower_loc` and `__ctype_toupper_loc` the module declares, a constant
  table and its constant cell, which the built-in returns; the tables' extent is the target fact
  `ctype-signed-char`'s (the link's `signedChar`, `SemCfg.ctypeSignedChar`).
* **The C library's state** (`Libc.libStateObjects`, `IR/Sem/Libc/LibState.lean`): `strtok`'s
  saved pointer, `__llvm2lean.strtok`, null, when the module declares `strtok`, and `strerror`'s
  messages, `__llvm2lean.strerror`, a constant array, when it declares `strerror`; both local to
  the module.
* **`errno`** (`errnoGlobal`). The initial thread's `errno` is an object of the link's own,
  `@__llvm2lean.errno = internal global i32 0` (C17 7.5p2: a modifiable lvalue of type `int`, of
  thread storage duration; 7.5p3: "The value of `errno` in the initial thread is zero at program
  startup"), which `__errno_location` returns and the built-ins write on a failure
  (`Libc.errnoSet`). The link adds it when the module may reach it: it declares `__errno_location`
  or a built-in that sets `errno` (`Libc.Fn.usesErrno`), or an external function that may write
  `errno` and no other memory of the module (`memory(errnomem: write)`, the havoc's exact form,
  `IR/Sem/Callback.lean`). It is local to the module, so the environment cannot name it, and the
  module's own code cannot either: the link refuses a module that names a symbol `__llvm2lean.`.
  Every other thread gets its own object at its first step (`initStep`,
  `IR/Concurrency/Thread.lean`), where the module has this one.
  A declared global `@errno`, one of the C library's data symbols, is refused like the others
  (`refusal?`): glibc and musl define no such symbol, and C's `errno` is a macro over
  `__errno_location`.
* **The start function** (`startFunc`), `__llvm2lean.start`, local to the module, calls `main`
  with the arguments its type takes: `argc` and `argv` for `int main(int, char **)`, and `envp`
  too for `int main(int, char **, char **)`, from the start built-ins (`StartFn`); no argument for
  `int main(void)`; zero values for any other parameter list, as before the link. It returns
  `main`'s result, which the start frame (`rootStack`) then turns into the exit status.
* **The start built-ins** (`Libc.execStart`) read the start state from the environment: each
  answer is one environment choice, and the blocks they make are alive to the end of the run, of
  kind `.global` or `.const`, so that no deallocator accepts them. `argv`'s strings are writable
  (C17 5.1.2.2.1p2: "The parameters `argc` and `argv` and the strings pointed to by the `argv`
  array shall be modifiable by the program, and retain their last-stored values between program
  startup and program termination"), and so are both pointer arrays. `envp`'s strings are
  read-only, so that a store into one is UB: they are the strings `getenv` returns, which "shall
  not be modified by the program" (C17 7.22.4.6p4; `corpus/llvm-readings`, row L23). POSIX.1-2024
  exempts only "a modifiable object previously placed in the environment by assigning a new value
  to environ or by using putenv()", a block of the program's own.

Every index of the module is kept: the link sets initialisers of declared globals and appends
globals, declarations and one local function (`link_funcs`). It runs the module checker on its
result and refuses a module the check rejects, so a linked module is well formed (`link_wf`).
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

section

variable {H : Type} [LHeap H] [Who]

namespace Libc

/-- **The bound on a start vector**: its pointers and strings take at most 2 MiB, Linux's default
`ARG_MAX` (a quarter of the default 8 MiB stack limit) **[recalled]**. A start state beyond it is
`unsupported`: the bound keeps the answers a run reads finite. -/
def startLimit : Nat := 2 ^ 21

/-- The byte an environment answer `k` gives a start string: never NUL. -/
def startByte (k : Nat) : UInt8 := (k % 255 + 1).toUInt8

/-- The bytes of a start vector's strings of lengths `lens`, each followed by its NUL, from
`bs`. -/
def startBytes : List Nat → List UInt8 → List UInt8
  | [], _ => []
  | l :: ls, bs => bs.take l ++ [0] ++ startBytes ls (bs.drop l)

/-- The offsets of a start vector's strings of lengths `lens` in their block, from `o`. -/
def startOffsets : List Nat → Nat → List Nat
  | [], _ => []
  | l :: ls, o => o :: startOffsets ls (o + l + 1)

/-- **A start vector of `n` strings** (`argv`, `envp`): the lengths, then the bytes, as
environment answers; one block holds the strings, each with its NUL, as the kernel lays them out,
and a second one the `n` pointers to them and a null pointer. The strings' block is read-only when
`readOnly` holds (`envp`'s, row L23), writable otherwise (`argv`'s, C17 5.1.2.2.1p2); the
pointers' block is writable. Both blocks are allocated, then written, the read-only one included
(`Mem.initGlobal`): the step's accesses are its reads, then its writes
(`IR/Concurrency/Bind/LogShape.lean`). -/
def startVec (n : Nat) (readOnly : Bool) : MG H Res := do
  if startLimit < 8 * (n + 1) then
    unsupported "a start vector beyond 2 MiB (Linux's default ARG_MAX)"
  let lens ← chooseEnvs n
  let size := lens.sum + n
  if startLimit < size + 8 * (n + 1) then
    unsupported "a start vector beyond 2 MiB (Linux's default ARG_MAX)"
  let bs := (← chooseEnvs lens.sum).map startByte
  let c ← chooseInt
  let s ← LHeap.access ‹Who› (.allocGlobal size 8 readOnly c false 0 .all)
  let c ← chooseInt
  let a ← LHeap.access ‹Who› (.allocGlobal (8 * (n + 1)) 8 false c false 0 .all)
  LHeap.access ‹Who› (.initGlobal s.blk (.arr size (.int 8))
    (.agg ((startBytes lens bs).map fun b => .int 8 (.val (BitVec.ofNat 8 b.toNat)))))
  LHeap.access ‹Who› (.initGlobal a.blk (.arr (n + 1) .ptr)
    (.agg ((startOffsets lens 0).map (fun o => .ptr (.val { s with off := s.off + BitVec.ofNat 64 o }))
      ++ [.ptr (.val Ptr.null)])))
  return .ret (.ptr (.val a))

/-- **Run the start built-in `op`** (`StartFn`) on its arguments: `argc` is an environment answer,
`argv` and `envp` are start vectors (`startVec`), `argv` of the count its argument gives, with
writable strings, `envp` with read-only ones. -/
def execStart (op : StartFn) (args : List Val) : MG H Res := do
  match op, args with
  | .argc, [] => do
    let k ← chooseEnv
    if startLimit < 8 * (k + 1) then
      unsupported "a start vector beyond 2 MiB (Linux's default ARG_MAX)"
    return .ret (.int 32 (.val (BitVec.ofNat 32 k)))
  | .argv, [a] => startVec (← natArg 32 a) false
  | .envp, [] => startVec (← chooseEnv) true
  | _, _ => throwIllFormed "library call: arguments do not match the prototype"

/-- **The environment answers of a start vector** of the strings `strs` (`startVec`): the
lengths, then the bytes, each the answer `startByte` maps to it. The strings hold no NUL. -/
def startVecAnswers (strs : List String) : List Nat :=
  strs.map (·.utf8ByteSize) ++ (strs.flatMap fun s => s.toUTF8.toList.map (·.toNat - 1))

end Libc

end

namespace Start

open Libc

/-- **How the start link gives one of the C library's data symbols.** -/
inductive DataSym where
  /-- A standard stream (`FILE *`): it points to the `FILE` object named `obj`. -/
  | stream (obj : String)
  /-- A `FILE` object: its contents poison until the library's streams are modelled. -/
  | file
  /-- `environ` and its alias `__environ`: null, then `envp` (`startFunc`). -/
  | environ
  /-- `__libc_single_threaded`, a `char`: `1`, then `0` from the first `pthread_create` on. -/
  | singleThreaded
  deriving DecidableEq, Repr

/-- The name of glibc's single-thread flag (`<sys/single_threaded.h>`, glibc 2.32 on). -/
def singleThreadedName : String := "__libc_single_threaded"

/-- **The data symbols the link models**, by name (glibc's names; musl has `stdin`, `stdout`,
`stderr` and `environ`, and `__environ` as an alias, and no `__libc_single_threaded`). -/
def dataSyms : List (String × DataSym) :=
  [("stdin", .stream "_IO_2_1_stdin_"), ("stdout", .stream "_IO_2_1_stdout_"),
   ("stderr", .stream "_IO_2_1_stderr_"), ("_IO_2_1_stdin_", .file), ("_IO_2_1_stdout_", .file),
   ("_IO_2_1_stderr_", .file), ("environ", .environ), ("__environ", .environ),
   (singleThreadedName, .singleThreaded)]

/-- The size of glibc's `struct _IO_FILE` on x86-64 (`sizeof`) **[recalled]**. -/
def fileSize : Nat := 216

/-- A declared global: no initialiser, of a plain kind. -/
def Global.declared (g : Global) : Bool := g.init.isNone && g.kind == .plain

/-- **The module searches the environment**: it declares `getenv`, `secure_getenv` or
`__secure_getenv` at its prototype (`Libc.EnvFn`, `Decl.builtin?`). -/
def readsEnv (m : Module) : Bool :=
  m.decls.any fun d => d.builtin?.any fun | .env _ => true | _ => false

/-- **Why the link refuses `m`**, if it does: it names a symbol of the link's own
(`__llvm2lean.`); it searches the environment (`readsEnv`) and defines `environ` or `__environ`,
an object the library's `getenv` would not read (glibc's and musl's read their own `__environ`,
which a definition in the program may or may not interpose); it defines `__libc_single_threaded`,
which the library sets and writes (`dataSyms`) and the program must not ("Applications must never
write to this variable", glibc manual, "Single-Threaded"); it declares a data symbol of the C
library the link does not model, or a modelled one at a type other than `ptr` (a stream,
`environ`) or `i8` (`__libc_single_threaded`); it declares both `environ` and `__environ`, one
object in the library, which the link would make two. -/
def refusal? (m : Module) : Option String :=
  let own := fun (n : String) => n.startsWith "__llvm2lean."
  if m.globals.any (own ·.name) || m.decls.any (own ·.name) || m.funcs.any (own ·.name) then
    some "the module names a symbol of the start link (__llvm2lean.)"
  else if readsEnv m && m.globals.any (fun g => !Global.declared g &&
      (g.name == "environ" || g.name == "__environ")) then
    some "a definition of environ or __environ in a module that calls getenv"
  else if m.globals.toList.zipIdx.any (fun (g, i) => !Global.declared g &&
      g.name == singleThreadedName && !m.localGlobals.contains i) then
    some "a definition of __libc_single_threaded, the C library's object"
  else match m.globals.toList.find? fun g =>
      Global.declared g && StdLib.dataNames.contains g.name &&
        match dataSyms.lookup g.name with
        | none => true
        | some .file => false
        | some .singleThreaded => g.ty != .int 8
        | some _ => g.ty != .ptr with
    | some g => some s!"the C library's data symbol @{g.name}, which the start link does not model"
    | none =>
      if m.globals.any (fun g => Global.declared g && g.name == "environ") &&
          m.globals.any (fun g => Global.declared g && g.name == "__environ") then
        some "both environ and __environ declared: one object in the C library"
      else none

/-- The globals `m` declares as the data symbol `d` (`dataSyms`), with their indices. -/
def declaredAs (m : Module) (p : DataSym → Bool) : List (GlobalId × Global) :=
  m.globals.toList.zipIdx.filterMap fun (g, i) =>
    if Global.declared g && (dataSyms.lookup g.name).any p then some (i, g) else none

/-- **The `FILE` objects the link adds**: one for each declared stream whose object the module
does not declare. -/
def addedFiles (m : Module) : List String :=
  (declaredAs m fun | .stream _ => true | _ => false).filterMap fun (_, g) =>
    match dataSyms.lookup g.name with
    | some (.stream obj) => if m.globals.any (·.name == obj) then none else some obj
    | _ => none

/-- The global of the `FILE` object `obj`: 216 bytes aligned to 8, contents poison. -/
def fileGlobal (obj : String) : Global :=
  { name := obj, ty := .arr fileSize (.int 8), isConst := false,
    init := some (.poison (.arr fileSize (.int 8))), align := some 8 }

/-- The name of the initial thread's `errno` object, which only the link gives. -/
def errnoName : String := "__llvm2lean.errno"

/-- **The initial thread's `errno` object**: an `int`, zero at program startup (C17 7.5p3),
aligned to 4 (`_Alignof(int)` on the fixed target). -/
def errnoGlobal : Global :=
  { name := errnoName, ty := .int 32, isConst := false, init := some (.zero (.int 32)),
    align := some 4 }

/-- **The module may reach `errno`**: it declares `__errno_location` or a built-in that sets it
(`Libc.Fn.usesErrno`, at the built-in's prototype), or an external function whose `memory(...)`
lets it write `errno` but no other memory of the module (`errnomem: write` without `other:
write`). For the last, the link adds the object, which such a call then writes
(`envErrnoEffect`, `IR/Sem/Callback.lean`). -/
def needsErrno (m : Module) : Bool :=
  m.decls.any fun d => d.builtin?.any (·.usesErrno) ||
    (d.attrs.mem.errnomem.writes && !d.attrs.mem.other.writes)

/-- The name of the link's own `environ` object (`environGlobal`). -/
def environName : String := "__llvm2lean.environ"

/-- **The link's own `environ` object**: a `char **`, null until the start function stores
`envp` in it. -/
def environGlobal : Global :=
  { name := environName, ty := .ptr, isConst := false, init := some .null, align := some 8 }

/-- **The link adds its own `environ`** (`environGlobal`): the module searches the environment
(`readsEnv`) and declares neither `environ` nor `__environ`. -/
def needsEnviron (m : Module) : Bool :=
  readsEnv m && (declaredAs m fun | .environ => true | _ => false).isEmpty

/-- **The globals of the linked module**: each declared stream points to its `FILE` object (the
module's own declaration of it, or the one the link appends), a declared `FILE` object is poison,
each declared `environ` is null, a declared `__libc_single_threaded` is `1`, then the added `FILE`
objects, then the ctype tables and
cells (`Libc.ctypeObjects`), of the extent `signedChar` gives, then the link's own `environ` when
the module searches the environment without declaring it (`needsEnviron`), then the library-state
objects (`Libc.libStateObjects`), then the `errno` object when the module may reach it
(`needsErrno`). -/
def linkGlobals (m : Module) (signedChar : Bool := false) : Array Global :=
  let files := addedFiles m
  let all := m.globals ++ (files.map fileGlobal).toArray
  let index := fun (obj : String) => all.findIdx? (·.name == obj)
  m.globals.map (fun g =>
    if !Global.declared g then g
    else match dataSyms.lookup g.name with
      | some (.stream obj) =>
        match index obj with
        | some j => { g with init := some (.global j) }
        | none => g
      | some .file => { g with init := some (.poison g.ty) }
      | some .environ => { g with init := some (.null) }
      | some .singleThreaded => { g with init := some (.int 8 1) }
      | _ => g) ++ (files.map fileGlobal).toArray ++
    (Libc.ctypeObjects signedChar m (m.globals.size + files.length)).toArray ++
    (if needsEnviron m then #[environGlobal] else #[]) ++
    (Libc.libStateObjects m).toArray ++
    (if needsErrno m then #[errnoGlobal] else #[])

/-- The link's own `environ`'s index in the linked module, local to it (`linkGlobals`): after the
`FILE` objects and the ctype objects. -/
def environLocals (m : Module) (signedChar : Bool := false) : List GlobalId :=
  let base := m.globals.size + (addedFiles m).length
  if needsEnviron m then [base + (Libc.ctypeObjects signedChar m base).length] else []

/-- The library-state objects' indices in the linked module, local to it (`linkGlobals`): before
the `errno` object, if any. -/
def libStateLocals (m : Module) (signedChar : Bool := false) : List GlobalId :=
  let n := (Libc.libStateObjects m).length
  let base := (linkGlobals m signedChar).size - (if needsErrno m then 1 else 0) - n
  List.range' base n

/-- The `errno` object's index in the linked module, local to it (`linkGlobals`): its last
global. -/
def errnoLocals (m : Module) (signedChar : Bool := false) : List GlobalId :=
  if needsErrno m then [(linkGlobals m signedChar).size - 1] else []

/-- **The address of the initial thread's `errno` object** in a module whose globals are at
`globals`: the block of the link's local global `errnoName`; `none` in a module without it, one
the link has not seen included. Module initialisation records it (`Addrs.errno`, `initModule`). -/
def errnoAddr (m : Module) (globals : Array Ptr) : Option Ptr := do
  let g ← m.globals.findIdx? (·.name == errnoName)
  if m.localGlobals.contains g then globals[g]? else none

/-- **Which start built-ins the start function calls**: `argc` and `argv` when `main` takes them,
`envp` when `main` takes it, the module declares `environ` or it searches the environment. -/
def startOps (m : Module) (main : Func) : List StartFn :=
  let envp := main.ty.params == [.int 32, .ptr, .ptr] ||
    !(declaredAs m fun | .environ => true | _ => false).isEmpty || readsEnv m
  (if main.ty.params == [.int 32, .ptr] || main.ty.params == [.int 32, .ptr, .ptr]
    then [.argc, .argv] else []) ++ (if envp then [.envp] else [])

/-- The declaration of a start built-in. -/
def startDecl (op : StartFn) : Decl := { name := op.name, ty := op.ty }

/-- The call of the start built-in `op`, declaration `d`, with the operands `args`. -/
def opCall (op : StartFn) (d : DeclId) (args : List Opd) : Inst :=
  .call { callee := .external d, fty := op.ty,
          args := (op.ty.params.zip args).map (fun (t, o) => { ty := t, val := o }) }

/-- The call of `main`, definition `f`, with the operands `args`. -/
def mainCall (f : FnId) (main : Func) (args : List Opd) : Inst :=
  .call { callee := .defined f, fty := main.ty, cc := main.cc,
          args := (main.ty.params.zip args).map (fun (t, o) => { ty := t, val := o }) }

/-- **The start function** of a module with `n` declarations whose `main` is `f` (`main`), the
start built-ins `ops` declared after them in order: the calls of `ops`, the stores of `envp` into
the declared `environ` globals `envs`, then the call of `main`, whose result it returns. Its
instruction `k` defines the slot `k` (no parameter). `none` when `main` takes a parameter list the
link cannot give: a parameter other than an integer, a floating-point value or a pointer. -/
def startFunc (n : Nat) (f : FnId) (main : Func) (ops : List StartFn) (envs : List GlobalId) :
    Option Func := do
  let slot := fun (op : StartFn) => ops.idxOf op
  let calls := ops.zipIdx.map fun (op, i) =>
    opCall op (n + i) (if op == .argv then [.loc (slot .argc)] else [])
  let stores := envs.map fun g => Inst.store .ptr (.loc (slot .envp)) (.const (.global g)) 8 false
  let args ← if main.ty.params == [.int 32, .ptr] then some [.loc (slot .argc), .loc (slot .argv)]
    else if main.ty.params == [.int 32, .ptr, .ptr] then
      some [.loc (slot .argc), .loc (slot .argv), .loc (slot .envp)]
    else main.ty.params.mapM fun
      | .int w => some (Opd.const (.zero (.int w)))
      | .fp t => some (Opd.const (.zero (.fp t)))
      | .ptr as => some (Opd.const (.null as))
      | _ => none
  let insts := calls ++ stores ++ [mainCall f main args]
  let r := insts.length - 1
  return { name := "__llvm2lean.start", ty := ⟨[], main.ty.ret, false⟩,
           blocks := #[{ idom := none, inherit := 0, params := [], insts,
                         term := .ret (if main.ty.ret == .void then none else some (.loc r)) }] }

/-- `main` and its index, if the module defines it. -/
def mainOf? (m : Module) : Option (FnId × Func) := do
  let f ← m.funcs.findIdx? (·.name == "main")
  return (f, ← m.funcs[f]?)

/-- The `environ` globals of the linked module: the declared ones (`environ`, `__environ`), or
the link's own (`environLocals`). -/
def envGlobals (m : Module) (signedChar : Bool := false) : List GlobalId :=
  (declaredAs m fun | .environ => true | _ => false).map (·.1) ++ environLocals m signedChar

/-- **The linked module, before its check**, given `main` and the start function `start`:
`linkGlobals`, the link's own `environ`, the library-state objects and the `errno` object local
to the module
(`Module.localGlobals`); the start built-ins' declarations appended; the start function appended, local to the module (`Module.localFns`), so
that the environment cannot call it. -/
def linkWith (m : Module) (main start : Func) (signedChar : Bool := false) : Module :=
  { m with globals := linkGlobals m signedChar, decls := m.decls ++ ((startOps m main).map startDecl).toArray,
           funcs := m.funcs.push start, localFns := m.localFns ++ [m.funcs.size],
           localGlobals := m.localGlobals ++ environLocals m signedChar ++
             libStateLocals m signedChar ++ errnoLocals m signedChar }

/-- **The start link** (module docstring): the linked module, or why the link refuses `m`
(`refusal?`, no `main`, a `main` the start function cannot call, or a linked module the checker
rejects). `signedChar` is the target fact `ctype-signed-char` (`SemCfg.ctypeSignedChar`), which
sets the ctype tables' extent. -/
def link (m : Module) (signedChar : Bool := false) : Except String Module :=
  match refusal? m with
  | some why => .error why
  | none =>
    match mainOf? m with
    | none => .error "no function main"
    | some (f, main) =>
      match startFunc m.decls.size f main (startOps m main) (envGlobals m signedChar) with
      | none => .error "a main whose parameters the start link cannot give"
      | some start =>
        match (linkWith m main start signedChar).wf with
        | .ok _ => .ok (linkWith m main start signedChar)
        | .error e => .error s!"the linked module: {e}"

/-- The name of the start function (`startFunc`). -/
def startName : String := "__llvm2lean.start"

/-- The start function of a linked module: its last definition. -/
def startFn (lm : Module) : FnId := lm.funcs.size - 1

/-- The environment answers the start function of the linked module `lm` reads, in order, for
the arguments `args` and the environment `env` (`Libc.startVecAnswers`): the interpreter's
default start state is read so (`Interp.lean`, `prepare`). -/
def answers (lm : Module) (args env : List String) : List Nat :=
  let ops := lm.decls.toList.filterMap fun d => StartFn.ofName? d.name
  ops.flatMap fun
    | .argc => [args.length]
    | .argv => Libc.startVecAnswers args
    | .envp => env.length :: Libc.startVecAnswers env

/-- **The link keeps every definition at its index.** -/
theorem link_funcs {m lm : Module} {sc : Bool} (h : link m sc = .ok lm) :
    ∀ i < m.funcs.size, lm.funcs[i]? = m.funcs[i]? := by
  intro i hi
  unfold link at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
          simp [linkWith, Array.getElem?_push, Nat.ne_of_lt hi]
        · cases h

/-- **A linked module is well formed**: the link checks it. -/
theorem link_wf {m lm : Module} {sc : Bool} (h : link m sc = .ok lm) : ∃ u, lm.wf = .ok u := by
  unfold link at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · rename_i u hw
          cases h
          exact ⟨u, hw⟩
        · cases h

end Start

end LLVM2Lean.IR
