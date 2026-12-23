import LLVM2Lean.IR.Sem.Libc.StrRead
import LLVM2Lean.IR.Sem.Libc.Start

/-!
# The environment's searches: `getenv`, `secure_getenv`, `__secure_getenv` (`EnvFn`)

(docs: library functions, "Built-in C library functions"; modules and global values, "The start
link")

`Libc.execEnv` searches the environment list (C17 7.22.4.6; POSIX `getenv`; glibc's
`secure_getenv`) in `environ`, as the start link sets it (`Start.link`,
`IR/Sem/Libc/Start.lean`) and as the program has left it since. `Libc.exec` (`IR/Sem/Libc.lean`)
dispatches to it.

* **Where `environ` is.** The C library's object, which the start function sets to `envp`: the
  module's declared `environ` or `__environ`, or, in a module that declares neither, the link's own
  local global `__llvm2lean.environ`, found by name in the module (`environId?`), as the ctype
  cells are. A module the link has not seen has none, and a call is `unsupported`.
* **What it reads.** The name, to its NUL (C17 7.1.4p1: an invalid pointer is UB, as for
  `strlen`); then `environ`; then the array's pointers in order, each an aligned `char *` load,
  and each string to its NUL (POSIX XBD 8.1: the array holds pointers to strings), until the
  string that matches or the null pointer that ends the array. Every read is checked as the
  string readers' are (`cArea`, `cStr`): an access out of its object, a poison byte or pointer,
  and an access the active functions' `memory(...)` forbids are UB.
* **The result.** A pointer into the first string that starts with the name and an `=`, at the
  byte after the `=`, with the string's provenance; null when no string matches, when `environ` is
  null, and for an empty name (glibc and musl both). A string without `=` matches no name. A
  store through it into the start state's strings is UB, since they are read-only (C17
  7.22.4.6p4; `corpus/llvm-readings`, row L23; `startVec`); the strings of an array the program
  placed in `environ` stay writable (POSIX.1-2024's exception). It stays valid and unchanged: the
  search writes nothing, as POSIX.1-2024 requires a pointer into `environ`'s strings (L23).
* **A name that contains `=`** names no variable (POSIX XBD 8.1), and musl returns null; glibc
  compares it as any other name. Where the two differ, a string that starts with the name and an
  `=`, the call is `unsupported`.
* **The `captures` bar.** The search computes its result from the integer values of the bytes it
  reads: the bar applies to the name and to every string read (`barCheck`), after every read, so
  that the reads' UB comes first. The pointers of the array are read as pointers: no bar.
* **`secure_getenv`** and `__secure_getenv`, its glibc name before 2.17, return null in
  secure-execution mode (a set-user-ID or set-group-ID program, Linux's `AT_SECURE`) and act as
  `getenv` otherwise (glibc's manual). The start state is not in that mode: the named assumption
  `start-not-secure` (`llvm2lean-run --assumptions`).
* **No lock, no write.** glibc's and musl's `getenv` take no lock and write nothing
  **[recalled]**: `Fn.maySync` is false, and the call reads only (`Fn.effects`: its argument and
  `other` memory).
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

namespace Libc

variable {H : Type} [LHeap H] [Who]

/-- The byte `=`. -/
def eqByte : UInt8 := 61

/-- **Where the name `name` matches the environment string `bs`**: the offset of the value, when
`bs` starts with `name` and an `=`. -/
def envMatch (name bs : List UInt8) : Option Nat :=
  if (name ++ [eqByte]).isPrefixOf bs then some (name.length + 1) else none

/-- **The C library's `environ` in the module `m`**: in a linked module (one with the start
function, `Start.startName`), the link's own object (`Start.environName`), or else the module's
declared `environ` or `__environ`, which the link initialised (`Start.linkGlobals`; `Start.refusal?`
keeps a module that searches the environment from defining them); `none` in a module the link has
not seen, whose declared `environ` holds no value of the library's. -/
def environId? (m : Module) : Option GlobalId := do
  guard (m.funcs.any (·.name == Start.startName))
  (m.globals.findIdx? (·.name == Start.environName)).orElse fun _ =>
    m.globals.findIdx? fun g => g.name == "environ" || g.name == "__environ"

/-- **A `char *` the search reads at `q`**: `environ`, or a pointer of its array. One aligned
pointer load after its access checks, as a reader's (`cArea`: validity, the active functions'
`memory(...)`, a byte a right hides read as poison; then `poisonInits`). UB when it is poison. -/
def loadPtr (q : Ptr) : MG H PPtr := do
  let (q, ur, pz) ← cArea (.ptr (.val q)) 8 .read
  let v ← LHeap.access ‹Who› (.load {} .ptr (.val q) 8 ur none)
  poisonInits pz
  match v with
  | .ptr .poison => ub "getenv: environ or a pointer of its array is poison"
  | .ptr p => return p
  | _ => ub "getenv: environ or a pointer of its array is poison"

/-- **The search of `environ`'s array** at `a` for the name `name`, from its pointer `i`, for at
most `fuel` pointers: the pointer (`loadPtr`); a null pointer ends the array, with no match;
otherwise its string, read to its NUL (`readStr`), matches (`envMatch`), or the search goes on with
the next pointer. The `captures` bar on a string runs after the rest of the search, so that every
read's UB comes before a bar's refusal. The fuel covers the array's object (`execEnv`): past it,
the load is UB. -/
def envFind (name : List UInt8) (a : Ptr) : Nat → Nat → MG H (Option Val)
  | 0, _ => ub "getenv: environ's array has no null pointer within its object"
  | fuel + 1, i => do
    let p ← loadPtr { a with off := a.off + BitVec.ofNat 64 (8 * i) }
    if isNullArg p then return none
    let (q, bs) ← readStr (.ptr p)
    let r ← match envMatch name bs with
      | some k => pure (some (ptrAt q (some k)))
      | none => envFind name a fuel (i + 1)
    barCheck (.val q) (bs.length + 1)
    return r

/-- **Run the environment's search `op`** (`EnvFn`) of the module `m` on the argument `prelude`
checked (module documentation). -/
def execEnv (m : Module) (_op : EnvFn) (args : List Val) : MG H Res := do
  match args with
  | [s] => do
    let (qn, name) ← readStr s
    let some env := (environId? m).bind ((← get).addrs.globals[·]?)
      | unsupported "getenv: environ is set by the start link, which this module has not been through"
    let ep ← loadPtr env
    let r ← if isNullArg ep || name.isEmpty then pure none else do
      let a ← liftExcept (Mem.deref ep 8 1)
      let size := ((← LHeap.access ‹Who› (.fixedOf a.blk)).map (·.size)).getD 0
      envFind name a ((size - a.off.toNat) / 8 + 1) 0
    barCheck (.val qn) (name.length + 1)
    if name.contains eqByte && r.isSome then
      unsupported "getenv: a name that contains '=' (glibc finds a string that starts with it, musl \
        returns null)"
    return .ret (r.getD (.ptr (.val Ptr.null)))
  | _ => throwIllFormed "library call: arguments do not match the prototype"

end Libc

end LLVM2Lean.IR
