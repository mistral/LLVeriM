import LLVM2Lean.IR.Sem.Libc.StrRead
import LLVM2Lean.IR.Sem.Libc.Stdlib

/-!
# The string writers: `<string.h>`'s copies, `strdup` and `strndup` (`StrWriteFn`)

(docs: library functions, "Built-in C library functions")

`Libc.execStrWrite` runs the functions that write a string or an array (`StrWriteFn`): `strcpy`,
`stpcpy`, `strncpy`, `stpncpy`, `strcat`, `strncat`, `mempcpy`, `memccpy`, `bzero` and `strxfrm`
(C17 7.24.2-7.24.4; POSIX; GNU), and `strdup` and `strndup` (POSIX), which allocate their copy.
`Libc.exec` (`IR/Sem/Libc.lean`) dispatches to it; the reads are the string readers'
(`IR/Sem/Libc/StrRead.lean`). The readings are the C library's (`corpus/llvm-readings`, rows L03,
L04 and L20):

* **What each reads.** `strcpy`, `stpcpy`, `strcat` (both strings), `strxfrm`, `strdup` and
  `strcat`'s destination read a string to its NUL, which must lie within its object (L04, `cStr`).
  `strncpy`, `stpncpy`, `strncat` and `strndup` read their source to its NUL or `n` bytes, and
  `memccpy` to the first byte equal to `c` or `n` bytes (L03, `scan`): bytes past the stop need not
  exist.
* **Validity.** Every pointer must be valid, even for a zero length (C17 7.24.1p2 with 7.1.4), as
  for `memcpy` (`cArea`), except `strxfrm`'s destination when `n` is zero, which may be null (C17
  7.24.4.5p2) but not otherwise invalid: a freed or read-only one is UB. An access out of the
  object, a byte read as poison (an uninitialised one included) and an access the active
  functions' `memory(...)` forbids are UB.
* **Reads, then writes.** The checks of every read and of the destination come first, then the
  `captures` bar, then the one write. `strcat`'s and `strncat`'s destination object must hold the
  whole result: the appended bytes and the NUL are a write at the end of its string.
* **Overlap is UB** (C17 7.24.2.3p2, 7.24.2.4p2, 7.24.3.1p2, 7.24.3.2p2, 7.24.4.5p2; POSIX
  `stpcpy`, `stpncpy`, `memccpy`; `mempcpy` as `memcpy`): between the bytes read from the source and
  the destination's bytes, which for `strcat` and `strncat` run from the destination's first byte
  to the result's NUL (`overlapUB`).
* **How the bytes move.** A writer whose result is a range of its source copies it as `memcpy`
  does (`copyArea`): a pointer's bytes keep their provenance. A writer that writes bytes its source
  does not hold (the NUL padding of `strncpy` and `stpncpy`, the NUL `strncat` and `strndup` add
  after `n` bytes, `strxfrm`'s indeterminate bytes) stores the bytes it read as integers, with
  the rest, in one store (`storeBytes`): that serves the guessing heap, whose step holds at most one
  access that both reads and writes (`IR/Concurrency/Bind/LogShape.lean`), so a copy followed by a
  second write is not a step. No C-string reader reaches that heap today.
* **The `captures` bar.** The NUL scans and `memccpy`'s search compute where to stop from the
  integer values of the bytes they read, so they apply the bar of the readers (`barCheck`; docs:
  pointers, "Address capture on definitions"), after the call's decided UB. The copies read no
  address and are not barred.
* **`strdup` and `strndup`** read the string, then allocate as `malloc` does (`heapAlloc`: an
  internal choice, a block of the `malloc` family, which `free` frees), then copy into the new
  block, which is no access of the caller's (no effect check). A failure returns null and sets
  `errno` (POSIX `strdup`: "[ENOMEM] Storage space available is insufficient"; `errnoSet`); nothing
  the program sees then depends on the bytes' values, so the bar applies to the successful call.
* **`strxfrm`** in the "C" locale transforms a string to itself (the named assumption `c-locale`).
  When `n` is above the length, the string and its NUL are copied; otherwise (L20) C17 7.24.4.5p3
  makes the array's contents indeterminate, and its `n` bytes are an environment choice: at the
  zero oracle none is written (musl), otherwise the answer's bytes. The result is the length.
* **`bzero(d, n)`** is `memset(d, 0, n)` without a result (POSIX.1-2001; GNU).
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

namespace Libc

variable {H : Type} [LHeap H] [Who]

/-! ## The bytes written -/

/-- The `[n x i8]` value of the bytes `bs`. -/
def bytesVal (bs : List UInt8) : Val :=
  .agg (bs.map fun b => .int 8 (.val (BitVec.ofNat 8 b.toNat)))

/-- The `n` bytes of the environment answer `k`, least significant first: every array of `n`
bytes as `k` varies (`strxfrm`'s indeterminate array, L20). -/
def bytesOfNat (k n : Nat) : List UInt8 :=
  (List.range n).map fun i => (k / 256 ^ i % 256).toUInt8

/-! ## The steps -/

/-- **Overlap is UB**: the `nd` bytes at `d` written and the `ns` bytes at `s` read share a byte. -/
def overlapUB (what : String) (d : Ptr) (nd : Nat) (s : Ptr) (ns : Nat) : MG H Unit :=
  if 0 < nd ∧ 0 < ns ∧ d.blk = s.blk ∧ d.off.toNat < s.off.toNat + ns ∧
      s.off.toNat < d.off.toNat + nd then
    ub s!"{what}: the source and destination overlap (C17 7.24.2.3p2 and its siblings)"
  else pure ()

/-- **A string read to its NUL or `n` bytes** (L03; `strncpy`, `strncat`, `strndup`): `cStr`'s read
through `p` bounded by `n`, and the pointer it read through; for `n = 0`, the pointer's validity
only (`cArea`). -/
def readStrN (p : Val) (n : Nat) : MG H (Ptr × List UInt8) := do
  if n = 0 then
    let (q, _, _) ← cArea p 0 .read
    return (q, [])
  let pp ← p.asPtr
  let bs ← cStr pp (some n)
  let q ← liftExcept (Mem.deref pp 1 1)
  return (q, bs)

/-- **A copy of `n` bytes from `src` to `dst`, as `memcpy`** (`execString`): both areas' checks,
overlap UB, the cap, the verbatim copy with the source's poison mask; the destination pointer. -/
def copyArea (cfg : SemCfg) (what : String) (dst src : Val) (n : Nat) : MG H Ptr := do
  -- Decided UB of either operand before the other's refusal (as `memcpy`).
  (match Mem.deref (← dst.asPtr) n 1, Mem.deref (← src.asPtr) n 1 with
    | .error (.ub _), _ => discard <| cArea dst n .write
    | .error (.unsupported _), _ => discard <| cArea src n .read
    | .ok _, .error (.unsupported _) => discard <| cArea dst n .write
    | _, _ => pure () : MG H Unit)
  let (s, ur, pz) ← cArea src n .read
  let (d, _) ← cArea dst n .write
  if 0 < n ∧ d.blk = s.blk ∧ d.off.toNat < s.off.toNat + n ∧ s.off.toNat < d.off.toNat + n then
    ub s!"{what}: the source and destination overlap (C17 7.24.2.3p2 and its siblings)"
  if cfg.bulkLimit.any (· < n) then poisonInits pz
  bulkGuard cfg what n
  LHeap.access ‹Who› (.copy False (.val d) (.val s) n)
  poisonInits pz
  unless ur.isEmpty do LHeap.access ‹Who› (.maskCopied (.val d) (.val s) ur)
  return d

/-- **A copy of `n` bytes from `src` into the fresh block `dst`** (`strdup`): the source's checks,
the cap, the verbatim copy with the source's poison mask. The new block is no access of the
caller's: no effect check. -/
def copyNew (cfg : SemCfg) (what : String) (dst src : Val) (n : Nat) : MG H Unit := do
  let d ← dst.asPtr
  let (s, ur, pz) ← cArea src n .read
  if cfg.bulkLimit.any (· < n) then poisonInits pz
  bulkGuard cfg what n
  LHeap.access ‹Who› (.copy False d (.val s) n)
  poisonInits pz
  unless ur.isEmpty do LHeap.access ‹Who› (.maskCopied d (.val s) ur)
  return ()

/-- **The bytes `bs` stored at `d`** as one `[n x i8]` store of integers. -/
def storeBytes (d : PPtr) (bs : List UInt8) : MG H Unit :=
  LHeap.access ‹Who› (.store {} (.arr bs.length (.int 8)) d (bytesVal bs) 1 none)

/-- **The `m` bytes of a result at `dst`**: the bytes `bs` the source `src` holds (`rd` of them
read), then NULs. When the source holds all `m`, a copy (`copyArea`); otherwise the bytes read and
the NULs in one store (`storeBytes`). The destination's checks ran before. -/
def putStr (cfg : SemCfg) (what : String) (dst src : Val) (bs : List UInt8) (m rd : Nat) :
    MG H Ptr := do
  if m ≤ rd then copyArea cfg what dst src m
  else
    let dq ← liftExcept (Mem.deref (← dst.asPtr) m 1)
    bulkGuard cfg what m
    storeBytes (.val dq) (bs ++ List.replicate (m - bs.length) 0)
    return dq

/-- **The copy `strdup` and `strndup` return**: a `malloc` block of `m` bytes (`heapAlloc`), null
and `errno` set on failure (`errnoSet`); then the `captures` bar on the `rd` bytes read at `sq`,
and the `m` bytes written into the block as `putStr` writes them. -/
def dupOut (cfg : SemCfg) (e : EnvFrame) (dc : Decl) (what : String) (src : Val) (sq : Ptr)
    (bs : List UInt8) (m rd : Nat) : MG H Res := do
  let r ← heapAlloc cfg .malloc m
  if isNullVal r then
    errnoSet e dc
    return .ret r
  barCheck (.val sq) rd
  if m ≤ rd then copyNew cfg what r src m
  else
    bulkGuard cfg what m
    storeBytes (← r.asPtr) (bs ++ List.replicate (m - bs.length) 0)
  return .ret r

/-! ## The writers -/

/-- **Run the string writer `op`** (external declaration `dc`, environment frame `e`) on the
arguments `prelude` checked. -/
def execStrWrite (cfg : SemCfg) (op : StrWriteFn) (e : EnvFrame) (dc : Decl) (args : List Val) :
    MG H Res := do
  match op, args with
  | .strcpy, [d, s] | .stpcpy, [d, s] => do
    let what := if op = .strcpy then "strcpy" else "stpcpy"
    derefFirst d s 1 1
    let (sq, bs) ← readStr s
    let m := bs.length + 1
    discard <| cArea d m .write
    -- The NUL scan reads the bytes as integers: the `captures` bar, after the decided UB.
    barCheck (.val sq) m
    let dq ← copyArea cfg what d s m
    return .ret (if op = .strcpy then d else ptrAt dq (some bs.length))
  | .strncpy, [d, s, n] | .stpncpy, [d, s, n] => do
    let n ← natArg 64 n
    let what := if op = .strncpy then "strncpy" else "stpncpy"
    derefFirst d s (min n 1) (min n 1)
    let (sq, bs) ← readStrN s n
    let rd := cStrBytes bs.length (some n)
    let (dq, _, _) ← cArea d n .write
    overlapUB what dq n sq rd
    barCheck (.val sq) rd
    -- The source's bytes, then NULs up to `n` (C17 7.24.2.4p3).
    discard <| putStr cfg what d s bs n rd
    return .ret (if op = .strncpy then d else ptrAt dq (some bs.length))
  | .strcat, [d, s] => do
    derefFirst d s 1 1
    let (dq, ds) ← readStr d
    let (sq, ss) ← readStr s
    let r := ptrAt dq (some ds.length)
    discard <| cArea r (ss.length + 1) .write
    overlapUB "strcat" dq (ds.length + ss.length + 1) sq (ss.length + 1)
    barCheck (.val dq) (ds.length + 1)
    barCheck (.val sq) (ss.length + 1)
    discard <| copyArea cfg "strcat" r s (ss.length + 1)
    return .ret d
  | .strncat, [d, s, n] => do
    let n ← natArg 64 n
    derefFirst d s 1 (min n 1)
    let (dq, ds) ← readStr d
    let (sq, ss) ← readStrN s n
    let rd := cStrBytes ss.length (some n)
    let r := ptrAt dq (some ds.length)
    discard <| cArea r (ss.length + 1) .write
    overlapUB "strncat" dq (ds.length + ss.length + 1) sq rd
    barCheck (.val dq) (ds.length + 1)
    barCheck (.val sq) rd
    -- At most `n` bytes, then a NUL (C17 7.24.3.2p2).
    discard <| putStr cfg "strncat" r s ss (ss.length + 1) rd
    return .ret d
  | .mempcpy, [d, s, n] => do
    let n ← natArg 64 n
    let dq ← copyArea cfg "mempcpy" d s n
    return .ret (ptrAt dq (some n))
  | .memccpy, [d, s, c, n] => do
    -- `c` converted to `unsigned char` (POSIX `memccpy`).
    let c : UInt8 := ((← natArg 32 c) % 256).toUInt8
    let n ← natArg 64 n
    derefFirst d s 0 0
    let (q, _, _) ← cArea s 0 .read
    let k ← scan (fun x _ => x = c) q none n 0
    let (sq, ur, pz) ← cArea s k .read
    bulkGuard cfg "memccpy" k
    let bs ← areaBytes sq k ur pz
    let (dq, _, _) ← cArea d k .write
    overlapUB "memccpy" dq k sq k
    -- The search reads the bytes as integers: the `captures` bar, after the decided UB.
    barCheck (.val sq) k
    discard <| copyArea cfg "memccpy" d s k
    return .ret (if bs.getLast? = some c then ptrAt dq (some k) else .ptr (.val Ptr.null))
  | .bzero, [d, n] => do
    let n ← natArg 64 n
    let (dq, _, _) ← cArea d n .write
    bulkGuard cfg "bzero" n
    LHeap.access ‹Who› (.memset (.val dq) (.val 0) n)
    return .ret .unit
  | .strxfrm, [d, s, n] => do
    let n ← natArg 64 n
    -- At `n = 0` only a null destination is exempt (C17 7.24.4.5p2); any other must be valid for
    -- no bytes (7.24.1p2 with 7.1.4p1). Nothing is written.
    let dNull := n == 0 && isNullArg (← d.asPtr)
    if !dNull then derefFirst d s (min n 1) 1
    let (sq, bs) ← readStr s
    let len := bs.length
    if n = 0 then
      if !dNull then discard <| cArea d 0 .write
      barCheck (.val sq) (len + 1)
      return .ret (sizeVal len)
    if len < n then
      discard <| cArea d (len + 1) .write
      barCheck (.val sq) (len + 1)
      discard <| copyArea cfg "strxfrm" d s (len + 1)
      return .ret (sizeVal len)
    -- L20: the array's `n` bytes are an environment choice; none written at the zero oracle.
    let (dq, _, _) ← cArea d n .write
    overlapUB "strxfrm" dq n sq (len + 1)
    barCheck (.val sq) (len + 1)
    let k ← chooseEnv
    if k ≠ 0 then
      bulkGuard cfg "strxfrm" n
      storeBytes (.val dq) (bytesOfNat (k - 1) n)
    return .ret (sizeVal len)
  | .strdup, [s] => do
    let (sq, bs) ← readStr s
    dupOut cfg e dc "strdup" s sq bs (bs.length + 1) (bs.length + 1)
  | .strndup, [s, n] => do
    let n ← natArg 64 n
    let (sq, bs) ← readStrN s n
    -- At most `n` bytes, then a NUL (POSIX `strndup`).
    dupOut cfg e dc "strndup" s sq bs (bs.length + 1) (cStrBytes bs.length (some n))
  | _, _ => throwIllFormed "library call: arguments do not match the prototype"

end Libc

end LLVM2Lean.IR
