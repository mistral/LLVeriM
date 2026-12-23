import LLVM2Lean.IR.Sem.Libc.StrWrite

/-!
# The fortified names: `__memcpy_chk`, `__strcpy_chk`, `__strlen_chk` … (`ChkFn`)

(docs: library functions, "Built-in C library functions")

`Libc.execChk` runs the `__*_chk` functions that fortified headers call in place of `memcpy`,
`memmove`, `memset`, `strlen` or a string writer (`ChkFn`). Each takes its base function's
arguments, then `destlen`, the compiler's bound on the destination's object
(`__builtin_object_size`; `(size_t)-1` when the compiler does not know it). `Libc.exec`
(`IR/Sem/Libc.lean`) dispatches to it. The `_chk` functions are not C17's: the library that
defines each settles what it does (glibc's ten, Bionic's `__strlen_chk`, Apple's `__memccpy_chk`).
The C program behind such a call made the base call, and a header that compiles a check in does
not make the base call's UB defined (`corpus/llvm-readings`, the C library's table):

* **The reach.** The base call accesses the first `k` bytes from its destination, `__strlen_chk`'s
  string being its destination (`chkReach`): `n` for `memcpy`, `memmove`, `mempcpy`, `memset`,
  `strncpy` and `stpncpy`, which write `n` bytes (C17 7.24.2.4p3); the source's bytes and its NUL
  for `strcpy` and `stpcpy`; the destination's string, the bytes appended and the NUL for `strcat`
  and `strncat`; the bytes up to and including the first `c`, or `n`, for `memccpy`; the string
  and its NUL for `strlen`. The reads that find `k` are the base call's own reads, in its order
  (`derefFirst`, `cStr`, `readStrN`, `scan`), so their UB is the base call's; the base call reads
  them again when it runs.
* **A reach past `destlen` is UB** (`overflowWhy`), although the library's check ends the call
  with `__chk_fail`, an abort. Every check but `__memccpy_chk`'s fails exactly there: glibc
  compares the length it copies or sets with `destlen` (`glibc-2.35:debug/memcpy_chk.c:26-27`,
  `memmove_chk.c:30-31`, `mempcpy_chk.c:27-28`, `memset_chk.c:24-25`, `strncpy_chk.c:25-26`,
  `stpncpy_chk.c:28-29`), the source's length and its NUL (`strcpy_chk.c:28-30`,
  `stpcpy_chk.c:29-31`), and `__strcat_chk` and `__strncat_chk` count each byte they read or write
  through the destination against it (`strcat_chk.c:31-51`, `strncat_chk.c`); Bionic's
  `__strlen_chk` fails when the length is not below `destlen` (`libc/bionic/fortify.cpp`,
  `__strlen_chk`).
* **A bound the call never reaches aborts.** Apple's `__memccpy_chk` compares `n` with `destlen`
  before it copies (Apple Libc `secure/memccpy_chk.c`, `__chk_fail_overflow`): a call whose `n`
  is above `destlen` but whose copy stops at `c` within `destlen` ends with `Res.trap`, as `abort`
  does, and writes nothing. The base call's UB comes first: its read of the `k` source bytes, its
  write of the `k` destination bytes (a read-only object, for one) and their overlap (`restrict`),
  as `memccpy` judges them (`execStrWrite`); then `willreturn`, under which the abort is UB, as
  `abort` is; then the `captures` bar on the bytes its stop was read from (`barCheck`). With `n` within `destlen` the call is
  `memccpy`'s, and no byte is read before it.
* **Otherwise the base built-in runs** (`ChkFn.base`, `execChkBase`): `execString` or
  `execStrWrite` on the base arguments, with every read, check, bar and write of its own; nothing
  else of the base function is restated here.
* **Attributes** are the base function's (`Fn.argEffect`, `Fn.effects`): `destlen` is an integer.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

namespace Libc

variable {H : Type} [LHeap H] [Who]

/-- **The bytes from its destination the base call of `op` reaches** (`args` the base arguments),
read as the base call reads them; and, for `memccpy`, the pointer its stop was read through. -/
def chkReach (op : ChkFn) (args : List Val) : MG H (Nat × Option Ptr) := do
  match op, args with
  | .memcpy, [_, _, n] | .memmove, [_, _, n] | .mempcpy, [_, _, n] | .memset, [_, _, n]
  | .strncpy, [_, _, n] | .stpncpy, [_, _, n] =>
    return (← natArg 64 n, none)
  | .strcpy, [d, s] | .stpcpy, [d, s] => do
    derefFirst d s 1 1
    let (_, bs) ← readStr s
    return (bs.length + 1, none)
  | .strcat, [d, s] => do
    derefFirst d s 1 1
    let (_, ds) ← readStr d
    let (_, ss) ← readStr s
    return (ds.length + ss.length + 1, none)
  | .strncat, [d, s, n] => do
    let n ← natArg 64 n
    derefFirst d s 1 (min n 1)
    let (_, ds) ← readStr d
    let (_, ss) ← readStrN s n
    return (ds.length + ss.length + 1, none)
  | .memccpy, [d, s, c, n] => do
    -- `c` converted to `unsigned char` (POSIX `memccpy`).
    let c : UInt8 := ((← natArg 32 c) % 256).toUInt8
    let n ← natArg 64 n
    derefFirst d s 0 0
    let (q, _, _) ← cArea s 0 .read
    return (← scan (fun x _ => x = c) q none n 0, some q)
  | .strlen, [s] => do
    let bs ← cStr (← s.asPtr)
    return (bs.length + 1, none)
  | _, _ => throwIllFormed "library call: arguments do not match the prototype"

/-- The UB of a call of `op` whose base call reaches `k` bytes, past `destlen`. -/
def overflowWhy (op : ChkFn) (k destlen : Nat) : String :=
  s!"{op.name}: the call reaches {k} bytes from its destination, past destlen {destlen}, the size \
    of its object: UB of the base call, which the library's check aborts"

/-- **The base built-in of `op`** (`ChkFn.base`) on the base arguments: `execString` or
`execStrWrite`, nothing else (`Libc.execChkBase_eq`). -/
def execChkBase (cfg : SemCfg) (op : ChkFn) (e : EnvFrame) (dc : Decl) (args : List Val) :
    MG H Res :=
  match op with
  | .memcpy => execString cfg .memcpy args
  | .memmove => execString cfg .memmove args
  | .memset => execString cfg .memset args
  | .strlen => execString cfg .strlen args
  | .mempcpy => execStrWrite cfg .mempcpy e dc args
  | .memccpy => execStrWrite cfg .memccpy e dc args
  | .strcpy => execStrWrite cfg .strcpy e dc args
  | .stpcpy => execStrWrite cfg .stpcpy e dc args
  | .strncpy => execStrWrite cfg .strncpy e dc args
  | .stpncpy => execStrWrite cfg .stpncpy e dc args
  | .strcat => execStrWrite cfg .strcat e dc args
  | .strncat => execStrWrite cfg .strncat e dc args

/-- `__memccpy_chk`'s `n`, the bound its library checks though the copy may stop before it; `none`
for the other names, whose check is their reach (`chkReach`). -/
def chkBound (op : ChkFn) (args : List Val) : MG H (Option Nat) :=
  match op, args with
  | .memccpy, [_, _, _, n] => return some (← natArg 64 n)
  | _, _ => return none

/-- **Run the fortified function `op`** (external declaration `dc`, environment frame `e`) on the
arguments `prelude` checked: the base arguments, then `destlen`. -/
def execChk (cfg : SemCfg) (op : ChkFn) (e : EnvFrame) (dc : Decl) (args : List Val) :
    MG H Res := do
  match args.reverse with
  | [] => throwIllFormed "library call: arguments do not match the prototype"
  | dl :: rb =>
    let args := rb.reverse
    let destlen ← natArg 64 dl
    let bound ← chkBound op args
    -- `__memccpy_chk` within its bound: `memccpy`'s call, no byte read before it.
    if bound.any (· ≤ destlen) then return ← execChkBase cfg op e dc args
    let (k, q) ← chkReach op args
    if destlen < k then ub (overflowWhy op k destlen)
    if bound.isSome then
      -- A bound past `destlen` the copy never reaches: the library aborts (Apple Libc
      -- `secure/memccpy_chk.c`), after the base call's UB on its `k` bytes (`memccpy`'s order:
      -- the source read, the destination write, their overlap) and the bar on the bytes the stop
      -- was read from.
      if let [d, s, _, _] := args then
        let (sq, _, _) ← cArea s k .read
        let (dq, _, _) ← cArea d k .write
        overlapUB "memccpy" dq k sq k
      if e.attrs.willreturn then ub s!"@{dc.name}: willreturn, but its check aborts the program"
      if let some q := q then barCheck (.val q) k
      return .trap
    execChkBase cfg op e dc args

end Libc

end LLVM2Lean.IR
