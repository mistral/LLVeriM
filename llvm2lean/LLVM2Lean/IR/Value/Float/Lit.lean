import FVM.Libraries.IEEEFloat

/-!
# Decimal and hexadecimal floating constants as rationals

(docs: library functions, "Conversions")

The spellings of a floating value that both the front end and the C library read, as exact
rationals, and the x87 format, whose patterns neither `FTy.fmt` nor the side library gives:

* **The literal parsers** (`decimal?`, `hexFloat?`), which take a whole spelling: the front end
  reads LLVM's literals with them (`Frontend/Elab/Float.lean`, `FpLit.bits`).
* **The longest valid prefix** (`scanFloat`), which `strtod`, `strtof`, `strtold` and `atof` read
  (`IR/Sem/Libc/Conv.lean`): C17 7.22.1.3p3's subject sequence after the white space, an optional
  sign, then a decimal or hexadecimal significand with an optional exponent, `inf` or `infinity`,
  or `nan` with an optional `(n-char-sequence)`, in either case. Its length gives `*endptr`. A part
  that does not complete the form ends the subject before it: `1e+` ends after the `1`; `0x` and
  `0x.p1` end after the `0` (ledger row L15); `infinit` ends after
  `inf`, and `nan(12` after `nan` (L11).
* **x87** (`x87`, `x87Bits`): the format of `x86_fp80`, whose pattern has an explicit integer bit.

The values are exact (arbitrary-precision rationals, no host floats); rounding them is the side
library's (`FVM.IEEEFloat.ofRat`). An exponent too large for any format is clamped to one that
rounds the same way (`decScaled`, `hexScaled`), so that a spelling such as `1e999999999` costs no
huge power.
-/

namespace LLVM2Lean.IR.FpLit

open Float.Model (Format)

/-- `x86_fp80`, the x87 double-extended format (`APFloat::x87DoubleExtended`): 15 exponent bits
and a 64-bit significand whose integer bit (bit 63) is explicit. A value rounds as in the IEEE
format with 63 fraction bits; its pattern then carries the integer bit (`x87Bits`). -/
def x87 : Format := { mantissaBitsWithoutImplicit := 63, exponentBits := 15 }

/-- The 80-bit pattern of `r`, a pattern of `x87` (sign, exponent, 63 fraction bits): the integer
bit is set exactly when the exponent field is nonzero (a normal number, an infinity or a NaN; a
denormal or a zero has it clear), as `APFloat` encodes x87 values. -/
def x87Bits (r : Nat) : Nat :=
  let be := r / 2 ^ 63 % 2 ^ 15
  r / 2 ^ 78 * 2 ^ 79 + be * 2 ^ 64 + (if be = 0 then 0 else 2 ^ 63) + r % 2 ^ 63

/-- `n / d` scaled by `2^s`, as a numerator/denominator pair of naturals. -/
def scale (n d : Nat) (s : Int) : Nat × Nat :=
  if s ≥ 0 then (n * 2 ^ s.toNat, d) else (n, d * 2 ^ (-s).toNat)

/-- The bit pattern of `±n/d` (`d ≠ 0`) in format `f`, rounded to nearest, ties to even; overflow
gives infinity, as `APFloat` does under `rmNearestTiesToEven` (`FVM.IEEEFloat.ofRat`). -/
def round (f : Format) (neg : Bool) (n d : Nat) : Nat :=
  (FVM.IEEEFloat.pack f (FVM.IEEEFloat.ofRat {} f .rne neg n d).val).toNat

/-- A finite pattern of format `f` as `(negative, numerator, denominator)`; `none` for
infinities and NaNs (`FVM.IEEEFloat.toRat?`). -/
def decode (f : Format) (bits : Nat) : Option (Bool × Nat × Nat) :=
  FVM.IEEEFloat.toRat? f (BitVec.ofNat _ bits)

/-- Infinity (`FVM.IEEEFloat.infinity`) and the default quiet NaN (`APFloat::getQNaN`: the top
fraction bit only). -/
def inf (f : Format) (neg : Bool) : Nat := (FVM.IEEEFloat.infinity f neg).toNat
def qnan (f : Format) (neg : Bool) : Nat := inf f neg + 2 ^ (f.mantissaBitsWithoutImplicit - 1)

/-! ## Digits and spellings -/

/-- The value of a hexadecimal digit, either case. -/
def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- The value of a string of hexadecimal digits. -/
def hexVal? (s : List Char) : Option Nat :=
  if s.isEmpty then none else s.foldlM (fun n c => (n * 16 + ·) <$> hexDigit? c) 0

/-- The value of a string of decimal digits (possibly empty: `0`). -/
def decVal? (s : List Char) : Option Nat :=
  s.foldlM (fun n c => if c.isDigit then some (n * 10 + (c.toNat - '0'.toNat)) else none) 0

/-- A sign prefix. -/
def splitSign : List Char → Bool × List Char
  | '-' :: cs => (true, cs)
  | '+' :: cs => (false, cs)
  | cs => (false, cs)

/-- A signed decimal exponent `[-+]?[0-9]+`. -/
def expVal? (s : List Char) : Option Int :=
  let (neg, ds) := splitSign s
  if ds.isEmpty then none else (decVal? ds).map fun e => if neg then -(e : Int) else e

/-- `[0-9]+(.[0-9]*)?([eE][-+]?[0-9]+)?` as `n / d`. -/
def decimal? (s : List Char) : Option (Nat × Nat) := do
  let (mant, ex) := match s.span (fun c => c != 'e' && c != 'E') with
    | (m, _ :: e) => (m, some e)
    | (m, []) => (m, none)
  let (ip, fp) := match mant.span (· != '.') with
    | (i, _ :: f) => (i, f)
    | (i, []) => (i, [])
  if ip.isEmpty && fp.isEmpty then none
  let m ← decVal? (ip ++ fp)
  let e ← match ex with | some e => expVal? e | none => some 0
  let e := e - fp.length
  return if e ≥ 0 then (m * 10 ^ e.toNat, 1) else (m, 10 ^ (-e).toNat)

/-- `0x[0-9a-f]+.[0-9a-f]*p[-+]?[0-9]+` (after `0x`) as `n / d`. -/
def hexFloat? (s : List Char) : Option (Nat × Nat) := do
  let (mant, ex) ← match s.span (fun c => c != 'p' && c != 'P') with
    | (m, _ :: e) => some (m, e)
    | _ => none
  let (ip, fp) := match mant.span (· != '.') with
    | (i, _ :: f) => (i, f)
    | (i, []) => (i, [])
  let m ← hexVal? (ip ++ fp)
  let e ← expVal? ex
  return scale m 1 (e - 4 * fp.length)

/-! ## The longest valid prefix (C17 7.22.1.3p3) -/

/-- A hexadecimal digit. -/
def isHex (c : Char) : Bool := (hexDigit? c).isSome

/-- **A significand at the start of `s`**: digits of the kind `dig`, optionally a `.` and more
of them, at least one digit in all; its integer digits, its fraction digits and its length. -/
def mantissa (dig : Char → Bool) (s : List Char) : Option (List Char × List Char × Nat) :=
  let ip := s.takeWhile dig
  let (fp, dot) := match s.drop ip.length with
    | '.' :: t => (t.takeWhile dig, 1)
    | _ => ([], 0)
  if ip.isEmpty && fp.isEmpty then none else some (ip, fp, ip.length + dot + fp.length)

/-- **An exponent part at the start of `s`**, marked by one of `marks`: the mark, an optional
sign and at least one decimal digit, as its value and length; `(0, 0)` when it is absent or
incomplete, which ends the subject before the mark. -/
def expPart (marks : List Char) (s : List Char) : Int × Nat :=
  match s with
  | c :: r =>
    if marks.contains c then
      let (neg, t, sl) := match r with
        | '-' :: t => (true, t, 1)
        | '+' :: t => (false, t, 1)
        | t => (false, t, 0)
      let ds := t.takeWhile Char.isDigit
      if ds.isEmpty then (0, 0)
      else
        let v := (decVal? ds).getD 0
        (if neg then -(v : Int) else v, 1 + sl + ds.length)
    else (0, 0)
  | [] => (0, 0)

/-- The number of decimal digits of `m` (`1` for `0`). -/
def decDigits (m : Nat) : Nat := (Nat.toDigits 10 m).length

/-- **`m · 10^e` as `n / d`**, its exponent clamped to `[-5100 - digits, 5100]`: a value at or
above `10^5100` overflows every format the conversions round to, as does the clamped one, and a
value below `10^-5100` rounds to zero in each of them (x87's least subnormal is about
`3.6e-4951`), as does the clamped one, with the same flags. -/
def decScaled (m : Nat) (e : Int) : Nat × Nat :=
  if m = 0 then (0, 1)
  else
    let k : Int := decDigits m
    let e := if e > 5100 then 5100 else if e + k < -5100 then -5100 - k else e
    if e ≥ 0 then (m * 10 ^ e.toNat, 1) else (m, 10 ^ (-e).toNat)

/-- **`m · 2^e` as `n / d`**, its exponent clamped to `[-17000 - bits, 17000]`, as `decScaled`:
x87's largest finite value is below `2^16384` and its least subnormal is `2^-16445`. -/
def hexScaled (m : Nat) (e : Int) : Nat × Nat :=
  if m = 0 then (0, 1)
  else
    let b : Int := Nat.log2 m + 1
    let e := if e > 17000 then 17000 else if e + b < -17000 then -17000 - b else e
    scale m 1 e

/-- **The longest decimal or hexadecimal number at the start of `s`** (C17 7.22.1.3p3, the
sign already read), as `n / d` and its length: `0x` or `0X`, a hexadecimal significand and an
optional binary exponent `p`; otherwise a decimal significand and an optional exponent `e`. A
`0x` that no hexadecimal digit follows is the decimal `0`, ending after the `0` (L15). -/
def scanNum (s : List Char) : Option (Nat × Nat × Nat) :=
  let hex : Option (Nat × Nat × Nat) := match s with
    | '0' :: x :: r =>
      if x == 'x' || x == 'X' then
        (mantissa isHex r).map fun (ip, fp, ml) =>
          let (e, el) := expPart ['p', 'P'] (r.drop ml)
          let (n, d) := hexScaled ((hexVal? (ip ++ fp)).getD 0) (e - 4 * fp.length)
          (n, d, 2 + ml + el)
      else none
    | _ => none
  match hex with
  | some v => some v
  | none =>
    (mantissa Char.isDigit s).map fun (ip, fp, ml) =>
      let (e, el) := expPart ['e', 'E'] (s.drop ml)
      let (n, d) := decScaled ((decVal? (ip ++ fp)).getD 0) (e - fp.length)
      (n, d, ml + el)

/-- `s` starts with the lower-case word `w`, in either case. -/
def startsCI (w : String) (s : List Char) : Bool :=
  (s.take w.length).map Char.toLower == w.toList

/-- A character of an `n-char-sequence` (C17 7.22.1.3p3): a digit, a letter or `_`. -/
def nChar (c : Char) : Bool := c.isAlphanum || c == '_'

/-- **What a subject sequence of `strtod` denotes**: a finite value `n / d` (sign apart), an
infinity, or a NaN. -/
inductive FpSubject where
  | num (n d : Nat)
  | inf
  | nan
  deriving DecidableEq, Repr

/-- **The longest subject sequence at the start of `s`** (C17 7.22.1.3p3, after the white space):
an optional sign, then `infinity` or `inf`, `nan` with an optional `(n-char-sequence)` taken only
when the parenthesis closes, or a number (`scanNum`); its sign, what it denotes and its length;
`none` when no subject sequence starts there. -/
def scanFloat (s : List Char) : Option (Bool × FpSubject × Nat) :=
  let (neg, t, sl) := match s with
    | '-' :: t => (true, t, 1)
    | '+' :: t => (false, t, 1)
    | t => (false, t, 0)
  if startsCI "infinity" t then some (neg, .inf, sl + 8)
  else if startsCI "inf" t then some (neg, .inf, sl + 3)
  else if startsCI "nan" t then
    let k := match t.drop 3 with
      | '(' :: r =>
        let cs := r.takeWhile nChar
        if (r.drop cs.length).head? == some ')' then cs.length + 2 else 0
      | _ => 0
    some (neg, .nan, sl + 3 + k)
  else (scanNum t).map fun (n, d, l) => (neg, .num n d, sl + l)

end LLVM2Lean.IR.FpLit
