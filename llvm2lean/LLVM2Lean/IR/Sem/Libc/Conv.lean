import LLVM2Lean.IR.Sem.Libc.StrRead
import LLVM2Lean.IR.Value.Float.Lit

/-!
# The numeric conversions of `<stdlib.h>` (C17 7.22.1, `ConvFn`)

(docs: library functions, "Conversions")

`Libc.execConv` runs `atoi`, `atol`, `atoll`, `atof`, the `strtol` family (`strtol`, `strtoll`,
`strtoul`, `strtoull`, glibc's `__isoc23_` and `__strto*_internal` names) and `strtof`, `strtod`,
`strtold`, in the "C" locale. The readings are the C library's (`corpus/llvm-readings`, rows
L04-L12, L15 and L22):

* **The string.** The argument is a string, read to its NUL within its object even where the
  subject ends before it (L04's strict reading, C17 7.1.1p1 with 7.1.4p1: `readStr`), then the
  `captures` bar on its bytes, whose values the parse reads (`barCheck`).
* **The subject** (C17 7.22.1.3p3, 7.22.1.4p3-p4) is the longest initial part of the expected
  form after the white space (`isSpaceB`, the C locale's): an optional sign, then for an integer
  an optional `0x` (base 0 or 16) or, under the `__isoc23_` names, `0b` (base 0 or 2, L12) and
  the digits of the base (`scanInt`); for a floating value `FpLit.scanFloat`. A prefix that no
  digit follows is not part of it: `strtol("0x", &e, 16)` is 0 with `e` after the `0` (L06), as is
  `strtod("0x.p1", &e)` (L15). Without a subject the result is 0 and
  `*endptr` is the string itself.
* **The base** must be 0 or in `2..36`: another one is UB (L05: C17 7.22.1.4p3 defines no other;
  POSIX's 0 with `EINVAL` is the alternative, an open decision).
* **Integers.** The magnitude, negated in the return type for a minus sign: `strtoul("-1")` is
  `ULONG_MAX` (L08). Out of range, `LONG_MIN`, `LONG_MAX` or `ULONG_MAX` and `ERANGE` (C17
  7.22.1.4p8; L22), `ULONG_MAX` only when the magnitude exceeds it (L08). `atoi`, `atol` and
  `atoll` are UB when the value does not fit their result type (L09: C17 7.22.1p1).
* **Floating values** round to nearest, ties to even (`FVM.IEEEFloat.ofRat`, correctly rounded
  from the exact rational; the default environment, the named assumption `fp-default-env`);
  `strtold`'s format is x87's (`FpLit.x87`). Overflow gives an infinity and `ERANGE`; a zero from
  a nonzero subject `ERANGE`; an inexact result whose exact value lies below the format's least
  normal magnitude `ERANGE` or `errno` unchanged, an environment choice at each call (L10: the
  libraries differ; `ofRat`'s underflow flag with tininess detected before rounding). `nan` and
  `nan(...)` give a quiet NaN whose sign and payload are an environment choice (L11). `atof` is
  UB where `strtod` would report a range error, certain or chosen (L09).
* **`errno`** (`errnoSet`, after `*endptr`): `ERANGE` as above; on an empty subject `EINVAL` or
  unchanged, an environment choice (L07: musl sets it, glibc does not), for `atof` too, which is
  `strtod(s, 0)` in musl (`musl@v1.2.5:src/stdlib/atof.c:5`); unchanged otherwise. `atoi`, `atol`
  and `atoll` leave it alone. A write `memory(...)` forbids is UB where it happens, but for
  `atof`'s: where the call's or an active function's `memory(...)` forbids writing `errno`, as the
  `memory(read)` LLVM gives `atof` by name does (`Transforms/Utils/BuildLibCalls.cpp:775-785` at
  `llvmorg-23.1.6`), the attribute settles the choice: `errno` unchanged, glibc's answer.
* **`*endptr`** (C17 7.22.1.3p7, 7.22.1.4p7): unless `endptr` is null, the string pointer
  advanced past the subject, with its provenance, stored as a pointer the caller could have
  stored; UB where the stored bytes overlap the string, which both parameters' `restrict` forbids.
* **`__strto*_internal`**: a nonzero `group` argument (glibc's locale grouping) is `unsupported`.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

namespace Libc

variable {H : Type} [LHeap H] [Who]

/-! ## Names, constants and the C locale -/

/-- The C name of a conversion, for messages. -/
def ConvFn.cName : ConvFn → String
  | .atoi => "atoi" | .atol => "atol" | .atoll => "atoll" | .atof => "atof"
  | .strtol u ll nm =>
    let base := "strto" ++ (if u then "u" else "") ++ (if ll then "ll" else "l")
    match nm with
    | .c17 => base
    | .isoc23 => "__isoc23_" ++ base
    | .internal => "__" ++ base ++ "_internal"
  | .strtod .float => "strtof"
  | .strtod .x86_fp80 => "strtold"
  | .strtod _ => "strtod"

/-- `ERANGE`, "Result too large" (POSIX `<errno.h>`), 34 on Linux. -/
def erange : Nat := 34

/-- `EINVAL`, "Invalid argument" (POSIX `<errno.h>`), 22 on Linux. -/
def einval : Nat := 22

/-- The C locale's white space (C17 7.4.1.10p2): space, `\t`, `\n`, `\v`, `\f`, `\r`. -/
def isSpaceB (b : UInt8) : Bool := b == 32 || (9 ≤ b && b ≤ 13)

/-- Bytes as the characters of the same code (the "C" locale is single-byte). -/
def chars (bs : List UInt8) : List Char := bs.map fun b => Char.ofNat b.toNat

/-! ## Integers (C17 7.22.1.4) -/

/-- The value of byte `b` as a digit (C17 7.22.1.4p3): `0`-`9`, then `a`/`A` to `z`/`Z` as 10 to
35; 36, no digit of any base, for another byte. -/
def digitVal (b : UInt8) : Nat :=
  if 48 ≤ b && b ≤ 57 then b.toNat - 48
  else if 97 ≤ b && b ≤ 122 then b.toNat - 87
  else if 65 ≤ b && b ≤ 90 then b.toNat - 55
  else 36

/-- The longest run of digits of base `base` at the start of `bs`, after `v` read in `k` digits:
its value and its number of digits. -/
def digitsOf (base : Nat) : List UInt8 → Nat → Nat → Nat × Nat
  | b :: r, v, k => if digitVal b < base then digitsOf base r (v * base + digitVal b) (k + 1) else (v, k)
  | [], v, k => (v, k)

/-- `bs` starts with a digit of base `base`. -/
def startsDigit (base : Nat) (bs : List UInt8) : Bool := bs.head?.any (digitVal · < base)

/-- **The subject sequence of the `strtol` family** (C17 7.22.1.4p3-p4) at the start of the
string's bytes `bs`, for base `base` (0 or `2..36`): white space, an optional sign, a prefix, then
the longest run of the base's digits, at least one. Base 0 reads `0x` or `0X` as base 16, a
leading `0` as base 8 and otherwise base 10; base 16 skips an optional `0x`; with `c23` (glibc's
`__isoc23_` names) base 0 and base 2 also read `0b` or `0B` as base 2 (L12). A prefix counts only
when a digit of its base follows (L06). Its sign, its magnitude and the length of the string up
to its end; `none` when there is no subject. -/
def scanInt (c23 : Bool) (base : Nat) (bs : List UInt8) : Option (Bool × Nat × Nat) :=
  let ws := (bs.takeWhile isSpaceB).length
  let (neg, sl, r) : Bool × Nat × List UInt8 := match bs.drop ws with
    | 45 :: r => (true, 1, r)
    | 43 :: r => (false, 1, r)
    | r => (false, 0, r)
  let hexP := match r with
    | 48 :: x :: t => (x == 120 || x == 88) && (base == 0 || base == 16) && startsDigit 16 t
    | _ => false
  let binP := match r with
    | 48 :: x :: t => c23 && (x == 98 || x == 66) && (base == 0 || base == 2) && startsDigit 2 t
    | _ => false
  let (b, pl) : Nat × Nat :=
    if hexP then (16, 2) else if binP then (2, 2) else if base != 0 then (base, 0)
    else if r.head? == some 48 then (8, 0) else (10, 0)
  let (v, k) := digitsOf b (r.drop pl) 0 0
  if k = 0 then none else some (neg, v, ws + sl + pl + k)

/-- **The value of the `strtol` family** (C17 7.22.1.4p5, p8) from the subject's sign and
magnitude, and whether it is a range error: for `strtol` and `strtoll`, `LONG_MIN` or `LONG_MAX`
outside their range (L22); for `strtoul` and `strtoull`, the magnitude negated in `unsigned
long` under a minus sign, and `ULONG_MAX` when the magnitude exceeds it (L08). -/
def strtolVal (unsigned neg : Bool) (mag : Nat) : Int × Bool :=
  if unsigned then
    if 2 ^ 64 ≤ mag then (2 ^ 64 - 1, true) else (if neg then -(mag : Int) else mag, false)
  else if neg then
    if 2 ^ 63 < mag then (-(2 ^ 63), true) else (-(mag : Int), false)
  else if 2 ^ 63 ≤ mag then (2 ^ 63 - 1, true) else (mag, false)

/-! ## Floating values (C17 7.22.1.3) -/

/-- The format a conversion rounds to: `x86_fp80`'s is x87's (`FpLit.x87`; `FTy.fmt`'s is a
placeholder). -/
def convFmt : FTy → Float.Model.Format
  | .x86_fp80 => FpLit.x87
  | f => f.fmt

/-- The bits of type `f` of a pattern of `convFmt f`: x87's gains its integer bit (`FpLit.x87Bits`). -/
def fpBits (f : FTy) (r : Nat) : Nat := if f = .x86_fp80 then FpLit.x87Bits r else r

/-- A value of type `f` with bits `r`. -/
def fpVal (f : FTy) (r : Nat) : Val := .int f.width (.val (BitVec.ofNat f.width r))

/-- **The flag options of the range errors**: tininess detected before rounding, so that the
underflow flag marks an inexact result whose exact value is below the least normal magnitude,
where L10 leaves `ERANGE` to the library. The value does not depend on them. -/
def rangeCfg : FVM.IEEEFloat.Config := { tininess := .beforeRounding }

/-- **`±n/d` rounded for type `f`** (C17 7.22.1.3p5, p9: to nearest, ties to even, in the default
environment): its bits; whether it is certainly a range error (C17 7.22.1.3p10: an overflow, or
zero from a nonzero value, L10); whether it may be one (tiny before rounding and inexact, L10). -/
def strtodNum (f : FTy) (neg : Bool) (n d : Nat) : Nat × Bool × Bool :=
  let o := FVM.IEEEFloat.ofRat rangeCfg (convFmt f) .rne neg n d
  let z := match o.val with
    | .zero _ => true
    | _ => false
  (fpBits f (FVM.IEEEFloat.pack (convFmt f) o.val).toNat, o.flags.overflow || (n != 0 && z),
    o.flags.underflow)

/-- The infinity of type `f` and sign `neg`. -/
def fpInf (f : FTy) (neg : Bool) : Nat := fpBits f (FpLit.inf (convFmt f) neg)

/-- **The quiet NaN of type `f` of `nan` or `nan(...)`** (L11) from the environment answer `k`:
its sign and payload, any of them as `k` varies, the positive one with a zero payload at the zero
oracle. -/
def strtodNaN (f : FTy) (k : Nat) : Nat :=
  let m := (convFmt f).mantissaBitsWithoutImplicit
  fpBits f (FpLit.inf (convFmt f) (k % 2 == 1) + 2 ^ (m - 1) + k / 2 % 2 ^ (m - 1))

/-! ## The calls -/

/-- **The end of a `strto*` call**: unless `endptr` (`ep`) is null, the pointer `k` bytes past the
string `q` of `len` bytes, stored into `*endptr` after its checks (`cArea`, the live activations'
`memory(...)` among them), UB where the call's own `memory(...)` (`e`'s, the declaration's met with
the call site's) excludes an argument write, as `errnoSet` judges `errno`'s, and where those 8
bytes overlap the string and its NUL (`restrict`, C17 7.22.1.3p1, 7.22.1.4p1); then `errno` set to
`code`, if any (`errnoSet`). -/
def convEnd (e : EnvFrame) (dc : Decl) (q : Ptr) (len k : Nat) (ep : Val) (code : Option Nat) :
    MG H Unit := do
  if !isNullArg (← ep.asPtr) then
    let (d, _, _) ← cArea ep 8 .write
    if e.attrs.mem.argmem.excludes .write then
      ub s!"memory(...): @{dc.name} stores *endptr, which the call may not write"
    if d.blk = q.blk ∧ d.off.toNat < q.off.toNat + len + 1 ∧ q.off.toNat < d.off.toNat + 8 then
      ub "library call: *endptr overlaps the string (C17 7.22.1.4p1, restrict)"
    LHeap.access ‹Who› (.store {} .ptr (.val d) (ptrAt q (some k)) 8 none)
  errnoSet e dc code.isSome code

/-- **Run the conversion `op`** (declaration `dc`, environment frame `e`) on the arguments
`prelude` checked. -/
def execConv (e : EnvFrame) (dc : Decl) (op : ConvFn) (args : List Val) : MG H Res := do
  match op, args with
  | .atoi, [s] | .atol, [s] | .atoll, [s] => do
    let (q, bs) ← readStr s
    barCheck (.val q) (bs.length + 1)
    let w := if op = .atoi then 32 else 64
    match scanInt false 10 bs with
    | none => return .ret (.int w (.val 0))
    | some (neg, mag, _) =>
      let v : Int := if neg then -(mag : Int) else mag
      if v < -(2 ^ (w - 1) : Int) ∨ (2 ^ (w - 1) : Int) ≤ v then
        ub s!"{op.cName}: the value does not fit the result type (C17 7.22.1p1)"
      return .ret (.int w (.val (BitVec.ofInt w v)))
  | .atof, [s] => do
    let (q, bs) ← readStr s
    barCheck (.val q) (bs.length + 1)
    match FpLit.scanFloat (chars (bs.dropWhile isSpaceB)) with
    | none =>
      -- L07: `EINVAL` or unchanged, as `strtod`'s (musl's `atof` is `strtod(s, 0)`), where the
      -- call and the active functions may write `errno`; else unchanged only, with no choice.
      let st ← get
      if !(e.attrs.mem.errnomem.excludes .write || st.acts.any (·.errnomem.excludes .write)) then
        let k ← chooseEnv
        errnoSet e dc (k % 2 == 1) (some einval)
      return .ret (fpVal .double 0)
    | some (neg, .num n d, _) =>
      let (r, forced, may) := strtodNum .double neg n d
      if forced || may then
        ub "atof: the value is out of double's range, a range error of strtod (C17 7.22.1p1)"
      return .ret (fpVal .double r)
    | some (neg, .inf, _) => return .ret (fpVal .double (fpInf .double neg))
    | some (_, .nan, _) => return .ret (fpVal .double (strtodNaN .double (← chooseEnv)))
  | .strtol u _ nm, s :: ep :: b :: rest => do
    let base := (BitVec.ofNat 32 (← natArg 32 b)).toInt
    if base < 0 ∨ base = 1 ∨ 36 < base then
      ub s!"{op.cName}: base {base} is neither 0 nor in 2..36 (C17 7.22.1.4p3)"
    let (q, bs) ← readStr s
    barCheck (.val q) (bs.length + 1)
    match nm, rest with
    | .internal, [g] =>
      if (← natArg 32 g) ≠ 0 then
        unsupported s!"{op.cName}: a nonzero group argument (the locale's digit grouping)"
    | .internal, _ => throwIllFormed "library call: arguments do not match the prototype"
    | _, [] => pure ()
    | _, _ => throwIllFormed "library call: arguments do not match the prototype"
    match scanInt (nm == .isoc23) base.toNat bs with
    | none =>
      let k ← chooseEnv
      convEnd e dc q bs.length 0 ep (if k % 2 = 1 then some einval else none)
      return .ret (.int 64 (.val 0))
    | some (neg, mag, k) =>
      let (v, rng) := strtolVal u neg mag
      convEnd e dc q bs.length k ep (if rng then some erange else none)
      return .ret (.int 64 (.val (BitVec.ofInt 64 v)))
  | .strtod f, [s, ep] => do
    let (q, bs) ← readStr s
    barCheck (.val q) (bs.length + 1)
    let ws := (bs.takeWhile isSpaceB).length
    match FpLit.scanFloat (chars (bs.drop ws)) with
    | none =>
      let k ← chooseEnv
      convEnd e dc q bs.length 0 ep (if k % 2 = 1 then some einval else none)
      return .ret (fpVal f 0)
    | some (neg, sub, k) =>
      let (r, forced, may) ← match sub with
        | .num n d => pure (strtodNum f neg n d)
        | .inf => pure (fpInf f neg, false, false)
        | .nan => do
          let k ← chooseEnv
          pure (strtodNaN f k, false, false)
      let rng ← if forced then pure true
        else if may then do
          let k ← chooseEnv
          pure (k % 2 == 0)
        else pure false
      convEnd e dc q bs.length (ws + k) ep (if rng then some erange else none)
      return .ret (fpVal f r)
  | _, _ => throwIllFormed "library call: arguments do not match the prototype"

end Libc

end LLVM2Lean.IR
