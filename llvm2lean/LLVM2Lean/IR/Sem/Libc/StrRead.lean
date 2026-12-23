import LLVM2Lean.IR.Sem.Libc.String

/-!
# The string readers: `<string.h>`'s comparisons and searches (`StrReadFn`)

(docs: library functions, "Built-in C library functions")

`Libc.execStrRead` runs the functions that read byte arrays or strings and compute their result from
the bytes' values (`StrReadFn`): `memcmp`, `bcmp`, `strcmp`, `strcoll`, `strncmp`, `strcasecmp`,
`strncasecmp`, `memchr`, `memrchr`, `rawmemchr`, `strchr`, `strrchr`, `strchrnul`, `strstr`,
`strpbrk`, `strspn`, `strcspn` and `strnlen` (C17 7.24.4, 7.24.5; POSIX; GNU). `Libc.exec`
(`IR/Sem/Libc.lean`) dispatches to it; `strlen` (`IR/Sem/Libc/String.lean`) shares its read
helpers. The readings are the C library's (`corpus/llvm-readings`, rows L01-L04, and L24 for the
POSIX and GNU functions):

* **What each reads.** `memcmp` and `bcmp` read both arrays whole, `n` bytes each, also past the
  first difference (L02: C17 7.24.4.1p2 compares "the first n characters of the object", and LLVM
  marks both arguments `dereferenceable(n)` for a constant `n`); so does `memrchr`, which starts at
  the end. `strncmp` and `strncasecmp` stop after the first difference, a NUL or `n` bytes; `memchr`
  after the first match or `n` bytes; `strnlen` after the NUL or `maxlen` bytes; `rawmemchr` after
  the first match (L03; L24 by POSIX's RETURN VALUE sections, "the possibly null-terminated
  array"): bytes past the stop need not exist (`scan`). Every other argument is a
  string, which must be terminated within its object even where the result is fixed before its end
  (L04: C17 7.1.1p1, 7.1.4p1), and is read to its NUL (`cStr`).
* **Validity.** Every pointer must be valid, even for a zero length (C17 7.24.1p2 with 7.1.4), as
  for `memcpy` (`cArea`). An access out of the object, a byte read as poison (an uninitialised one
  included) and an access the active functions' `memory(...)` forbids are UB.
* **Values.** A comparison's result is an environment choice of the sign C fixes, drawn once per
  call (L01, `cmpVal`): C17 7.24.4p1 fixes only the sign; musl and glibc return the difference of
  the first differing bytes, and LLVM folds constant strings to -1, 0 or 1, so a program that prints
  the value prints different numbers at `-O0` and `-O2`. `bcmp`'s is any nonzero `int` when the
  arrays differ (POSIX.1-2001). The zero oracle gives -1, 0 and 1.
* **The `captures` bar.** A reader computes its result from the integer values of the bytes it
  reads, so a byte that is a fragment of a pointer is read as address bits. When a live `captures`
  keeps that pointer's address private, the call is `unsupported`, as an integer load of the
  fragment is (`barCheck`, `Mem.loadUB`, `addrBarredRead`; docs: pointers, "Address capture on
  definitions"), after the call's decided UB. A verbatim copy (`memcpy`, `memmove`) reads no
  address and is not barred.
* **The "C" locale.** The semantics runs programs in the "C" locale: `strcoll` compares as `strcmp`
  (its collation order is that of the bytes), and `strcasecmp` and `strncasecmp` compare the bytes
  converted to lower case as `unsigned char` (POSIX, "In the POSIX locale").
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

namespace Libc

variable {H : Type} [LHeap H] [Who]

/-! ## The bytes' values -/

/-- The C locale's lower case (POSIX `tolower` in the POSIX locale): `A`-`Z` to `a`-`z`. -/
def toLowerByte (b : UInt8) : UInt8 := if 65 ≤ b ∧ b ≤ 90 then b + 32 else b

/-- **How two byte strings compare**: by their first pair of bytes that differs once mapped by `f`,
read as `unsigned char` (C17 7.24.4p1), a string before any longer one it starts. `f` is `id`, or
`toLowerByte` for the case-insensitive comparisons. -/
def cmpBytes (f : UInt8 → UInt8) : List UInt8 → List UInt8 → Ordering
  | a :: as, b :: bs => if f a = f b then cmpBytes f as bs else compare (f a) (f b)
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt

/-- The first position at which `needle` occurs in `hay` (`strstr`): `0` for an empty needle. -/
def findSub (needle : List UInt8) : List UInt8 → Option Nat
  | [] => if needle.isEmpty then some 0 else none
  | h :: t => if needle.isPrefixOf (h :: t) then some 0 else (findSub needle t).map (· + 1)

/-- The last position of `c` in `bs` (`strrchr`, `memrchr`). -/
def lastIdx (c : UInt8) (bs : List UInt8) : Option Nat :=
  (bs.reverse.findIdx? (· = c)).map fun j => bs.length - 1 - j

/-- **A comparison's result** (L01) for the order `o`, from the environment answer `k`: `0` for
equal arrays; otherwise an `int` of the sign of `o`, any of them as `k` varies, `-1` or `1` at the
zero oracle. -/
def cmpVal (o : Ordering) (k : Nat) : Val :=
  match o with
  | .lt => .int 32 (.val (BitVec.ofInt 32 (-((k % 2 ^ 31 : Nat) : Int) - 1)))
  | .eq => .int 32 (.val 0)
  | .gt => .int 32 (.val (BitVec.ofNat 32 (k % (2 ^ 31 - 1) + 1)))

/-- **`bcmp`'s result**, from the environment answer `k`: `0` for equal arrays, otherwise any
nonzero `int` as `k` varies, `1` at the zero oracle. -/
def bcmpVal (eq : Bool) (k : Nat) : Val :=
  .int 32 (.val (if eq then 0 else BitVec.ofNat 32 (k % (2 ^ 32 - 1) + 1)))

/-- A search's result: the pointer `i` bytes past `q`, keeping its provenance, or null. -/
def ptrAt (q : Ptr) : Option Nat → Val
  | some i => .ptr (.val { q with off := q.off + BitVec.ofNat 64 i })
  | none => .ptr (.val Ptr.null)

/-- The bytes an `[n x i8]` load answered, as `unsigned char`; `none` if one is poison. -/
def bytesOfVal : Val → Option (List UInt8)
  | .agg vs => vs.mapM fun
    | .int 8 (.val b) => some b.toNat.toUInt8
    | _ => none
  | _ => none

/-! ## The reads -/

/-- **The values of the `n` bytes at `q` a reader reads whole**, after their access checks
(`cArea`): one `[n x i8]` load through the mask `ur` of the effect check, UB on a byte read as
poison (an uninitialised byte, a byte the mask hides); then the deferred UB of a read only a right
`none` forbids (`poisonInits`). -/
def areaBytes (q : Ptr) (n : Nat) (ur : List Nat) (pz : Option InitPz) : MG H (List UInt8) := do
  if n = 0 then poisonInits pz; return []
  let v ← LHeap.access ‹Who› (.load {} (.arr n (.int 8)) (.val q) 1 ur none)
  poisonInits pz
  match bytesOfVal v with
  | some bs => return bs
  | none => ub "library call: a byte it reads is poison or uninitialised"

/-- **An array a reader reads whole**: the `n` bytes through `p` (`cArea`'s checks, the interpreter's
cap, `areaBytes`), then the `captures` bar on them (`barCheck`). -/
def readArea (cfg : SemCfg) (what : String) (p : Val) (n : Nat) : MG H (Ptr × List UInt8) := do
  let (q, ur, pz) ← cArea p n .read
  bulkGuard cfg what n
  let bs ← areaBytes q n ur pz
  barCheck (.val q) n
  return (q, bs)

/-- Decided UB of either pointer before the other's refusal (a pointer without provenance,
`Mem.noprovAccess`), as `memcpy` orders them: the other pointer's checks run first. -/
def derefFirst (a b : Val) (na nb : Nat) : MG H Unit := do
  match Mem.deref (← a.asPtr) na 1, Mem.deref (← b.asPtr) nb 1 with
  | .error (.ub _), _ => discard <| cArea a na .read
  | .error (.unsupported _), _ => discard <| cArea b nb .read
  | .ok _, .error (.unsupported _) => discard <| cArea a na .read
  | _, _ => pure ()

/-- **Two arrays a reader reads whole** (`memcmp`, `bcmp`; `strncmp` up to its stop): both areas'
checks, the cap, both reads, then the `captures` bar on both, so that every decided UB comes before
the bar's refusal. -/
def readPair (cfg : SemCfg) (what : String) (a b : Val) (n : Nat) :
    MG H (List UInt8 × List UInt8) := do
  derefFirst a b n n
  let (qa, ura, pza) ← cArea a n .read
  let (qb, urb, pzb) ← cArea b n .read
  bulkGuard cfg what n
  let xs ← areaBytes qa n ura pza
  let ys ← areaBytes qb n urb pzb
  barCheck (.val qa) n
  barCheck (.val qb) n
  return (xs, ys)

/-- **A string a reader reads to its NUL** (L04): `cStr`'s read through `p`, and the pointer it
read through. -/
def readStr (p : Val) : MG H (Ptr × List UInt8) := do
  let pp ← p.asPtr
  let bs ← cStr pp
  let q ← liftExcept (Mem.deref pp 1 1)
  return (q, bs)

/-- **Two strings a reader reads to their NULs**, then the `captures` bar on both (the bytes and
the NUL). -/
def readStrPair (a b : Val) : MG H (Ptr × List UInt8 × List UInt8) := do
  derefFirst a b 1 1
  let (qa, xs) ← readStr a
  let (qb, ys) ← readStr b
  barCheck (.val qa) (xs.length + 1)
  barCheck (.val qb) (ys.length + 1)
  return (qa, xs, ys)

/-- **How many bytes a reader that stops reads** (L03): from byte `i` of `q`, and of `q₂` in step,
one `i8` load each, up to and including the first position where `stop` holds of the two bytes or
one is poison, at most `fuel` positions. Where it stops depends on the bytes, so it is found before
the read: the reader then reads that many bytes whole (`readArea`, `readPair`), with their effect
check and the `captures` bar. -/
def scan (stop : UInt8 → UInt8 → Bool) (q : Ptr) (q₂ : Option Ptr) : Nat → Nat → MG H Nat
  | 0, i => return i
  | fuel + 1, i => do
    let byte (r : Ptr) : PPtr := .val { r with off := r.off + BitVec.ofNat 64 i }
    let a ← LHeap.access ‹Who› (.load {} (.int 8) (byte q) 1 [] none)
    let b ← match q₂ with
      | some q₂ => LHeap.access ‹Who› (.load {} (.int 8) (byte q₂) 1 [] none)
      | none => pure (.int 8 (.val 0))
    match a, b with
    | .int 8 (.val x), .int 8 (.val y) =>
      if stop x.toNat.toUInt8 y.toNat.toUInt8 then return i + 1 else scan stop q q₂ fuel (i + 1)
    | _, _ => return i + 1

/-- A `size_t` result. -/
def sizeVal (n : Nat) : Val := .int 64 (.val (BitVec.ofNat 64 n))

/-! ## The readers -/

/-- **Run the string reader `op`** on the arguments `prelude` checked. -/
def execStrRead (cfg : SemCfg) (op : StrReadFn) (args : List Val) : MG H Res := do
  match op, args with
  | .memcmp, [a, b, n] => do
    let n ← natArg 64 n
    let (xs, ys) ← readPair cfg "memcmp" a b n
    return .ret (cmpVal (cmpBytes id xs ys) (← chooseEnv))
  | .bcmp, [a, b, n] => do
    let n ← natArg 64 n
    let (xs, ys) ← readPair cfg "bcmp" a b n
    return .ret (bcmpVal (xs == ys) (← chooseEnv))
  | .strncmp, [a, b, n] | .strncasecmp, [a, b, n] => do
    let n ← natArg 64 n
    let f := if op = .strncasecmp then toLowerByte else id
    derefFirst a b 1 1
    let (qa, _, _) ← cArea a 0 .read
    let (qb, _, _) ← cArea b 0 .read
    let k ← scan (fun x y => f x ≠ f y || x = 0) qa (some qb) n 0
    let (xs, ys) ← readPair cfg "strncmp" a b k
    return .ret (cmpVal (cmpBytes f xs ys) (← chooseEnv))
  | .strcmp, [a, b] | .strcoll, [a, b] | .strcasecmp, [a, b] => do
    let (_, xs, ys) ← readStrPair a b
    let f := if op = .strcasecmp then toLowerByte else id
    return .ret (cmpVal (cmpBytes f xs ys) (← chooseEnv))
  | .strstr, [a, b] => do
    let (q, xs, ys) ← readStrPair a b
    return .ret (ptrAt q (findSub ys xs))
  | .strpbrk, [a, b] => do
    let (q, xs, ys) ← readStrPair a b
    return .ret (ptrAt q (xs.findIdx? ys.contains))
  | .strspn, [a, b] => do
    let (_, xs, ys) ← readStrPair a b
    return .ret (sizeVal (xs.takeWhile ys.contains).length)
  | .strcspn, [a, b] => do
    let (_, xs, ys) ← readStrPair a b
    return .ret (sizeVal (xs.takeWhile (!ys.contains ·)).length)
  | .memchr, [s, c, n] => do
    -- `c` converted to `unsigned char` (C17 7.24.5.1p2, 7.24.5.2p2).
    let c : UInt8 := ((← natArg 32 c) % 256).toUInt8
    let n ← natArg 64 n
    let (q, _, _) ← cArea s 0 .read
    let k ← scan (fun x _ => x = c) q none n 0
    let (_, bs) ← readArea cfg "memchr" s k
    return .ret (ptrAt q (bs.findIdx? (· = c)))
  | .memrchr, [s, c, n] => do
    -- `c` converted to `unsigned char` (C17 7.24.5.1p2, 7.24.5.2p2).
    let c : UInt8 := ((← natArg 32 c) % 256).toUInt8
    let n ← natArg 64 n
    let (q, bs) ← readArea cfg "memrchr" s n
    return .ret (ptrAt q (lastIdx c bs))
  | .rawmemchr, [s, c] => do
    -- `c` converted to `unsigned char` (C17 7.24.5.1p2, 7.24.5.2p2).
    let c : UInt8 := ((← natArg 32 c) % 256).toUInt8
    let (q, _, _) ← cArea s 0 .read
    -- No bound but the object: past its end the scan's load is UB.
    let size := ((← LHeap.access ‹Who› (.fixedOf q.blk)).map (·.size)).getD 0
    let k ← scan (fun x _ => x = c) q none (size - q.off.toNat + 1) 0
    let (_, bs) ← readArea cfg "rawmemchr" s k
    return .ret (ptrAt q (bs.findIdx? (· = c)))
  | .strchr, [s, c] | .strrchr, [s, c] | .strchrnul, [s, c] => do
    -- `c` converted to `unsigned char` (C17 7.24.5.1p2, 7.24.5.2p2).
    let c : UInt8 := ((← natArg 32 c) % 256).toUInt8
    let (q, bs) ← readStr s
    barCheck (.val q) (bs.length + 1)
    -- The terminating NUL is part of the string (C17 7.24.5.2p2).
    let all := bs ++ [0]
    return .ret (ptrAt q (match op with
      | .strrchr => lastIdx c all
      | .strchrnul => some ((all.findIdx? (· = c)).getD bs.length)
      | _ => all.findIdx? (· = c)))
  | .strnlen, [s, n] => do
    let n ← natArg 64 n
    if n = 0 then
      discard <| cArea s 0 .read
      return .ret (sizeVal 0)
    let p ← s.asPtr
    let bs ← cStr p (some n)
    barCheck p (cStrBytes bs.length (some n))
    return .ret (sizeVal bs.length)
  | _, _ => throwIllFormed "library call: arguments do not match the prototype"

end Libc

end LLVM2Lean.IR
