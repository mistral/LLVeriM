import FVM.Libraries.IEEEFloat
import LLVM2Lean.IR.Basic
import LLVM2Lean.IR.Value.Float.Lit

/-!
# Floating-point literals as bits (docs: reading a module, "Floating-point literals")

A value of an FP type is its bit pattern (its arithmetic is `IR.Value.Float`'s). The
raw AST keeps FP literals as spelled (`Raw.Value.float`), and this module computes the pattern
that `LLParser` gives them (`LLLexer.cpp` `Lex0x`, `LexFloatStr`; `APFloat` conversion):

* decimal (`2.5`, `-1.500000e+00`) and hexadecimal-float (`0x1.8p3`) spellings denote a
  rational, rounded to the nearest representable value of the literal's type, ties to even
  (`LLParser`, `lltok::FloatLiteral`: `APFloat::convertFromString` in the type's semantics with
  `rmNearestTiesToEven`, which "permit[s] inexact literals" but rejects one that overflows, or
  underflows to zero, `LLParser.cpp:4215-4232` at `llvmorg-23.1.3`); the IEEE formats (`half`,
  `bfloat`, `float`, `double`, `fp128`) and `x86_fp80` (`x87`, `x87Bits`), whose constants
  LLVM 23 prints in decimal when that is exact (`5.250000e+00`);
* `0x` followed by hexadecimal digits is the bit pattern of a `double` (`hexIntToVal`: fewer than
  16 digits are padded on the left), a constant of type `double`, `float`, `half` or `bfloat`
  only; for the narrower types it must convert without loss, as `LLParser` requires
  (`ofDoubleBits`): a finite value exactly, a NaN with the fraction bits the type lacks all zero
  (a NaN whose payload would be lost is rejected, never made an infinity);
* `0xH…` (`half`), `0xR…` (`bfloat`), `0xK…` (`x86_fp80`) and `0xL…` (`fp128`) are raw patterns,
  read as `LLLexer::Lex0x` reads them, short ones included (`kindedBits`): `0xH`/`0xR` as a
  number, `0xK` as up to 4 digits of the high 16 bits then up to 16 of the low 64, `0xL` as the
  **low** 64 bits first (16 digits) then the high ones, or, with fewer than 16 digits, the high
  64 bits alone;
* `f0x…` is the raw pattern of the literal's type, with exactly as many digits as the type has
  bits / 4 (`LangRef c46feed:5263-5267`);
* `inf`, `-inf`, `qnan`, `-qnan`: the infinities and the default quiet NaN;
* `±nan(0xP)` and `±snan(0xP)` (`LangRef c46feed:5255-5262`): a NaN with payload `P`, as
  `APFloat::makeNaN` builds it from the string the lexer passes on (`LLLexer.cpp:1346-1366`,
  `APFloat.cpp:859-927` at `llvmorg-23.1.3`; `nanPayload`).

`ppc_fp128` (PowerPC's double-double) is not a type of the semantics, which fixes x86-64
Linux: its `0xM…` patterns are rejected.

This is front-end code: untrusted, but exact (arbitrary-precision rationals, no host floats). The
parsers of whole decimal and hexadecimal spellings and the x87 format are `IR/Value/Float/Lit.lean`'s,
which the C library's conversions share. The rounding of a rational, the decoding to one and the infinities are the side library's
(`FVM.IEEEFloat.ofRat`, `FVM.IEEEFloat.toRat?`, `FVM.IEEEFloat.infinity`); the spellings, `x86_fp80`'s
explicit integer bit and `APFloat`'s NaNs are LLVM's, here.
-/

namespace LLVM2Lean.Frontend.Elab.FpLit

open LLVM2Lean.IR (FTy)
open Float.Model (Format)

-- The literal parsers and x87's format are shared with the C library's conversions
-- (`IR/Value/Float/Lit.lean`, `IR/Sem/Libc/Conv.lean`).
export LLVM2Lean.IR.FpLit (x87 x87Bits scale round decode inf qnan hexDigit? hexVal? decVal?
  splitSign expVal? decimal? hexFloat?)

/-- The IEEE format of an FP type (the library's); `none` for `x86_fp80` (explicit integer bit,
`x87`). -/
def fmtOf : FTy → Option Format
  | .half => some FVM.IEEEFloat.binary16
  | .bfloat => some FVM.IEEEFloat.bfloat16
  | .float => some FVM.IEEEFloat.binary32
  | .double => some FVM.IEEEFloat.binary64
  | .fp128 => some FVM.IEEEFloat.binary128
  | .x86_fp80 => none

/-- `APFloat::makeNaN` (`APFloat.cpp:859-927` at `llvmorg-23.1.3`) in format `f`: the payload `p`
truncated to the fraction bits; for a quiet NaN the quiet bit (the top fraction bit) set, for a
signalling one cleared, and the bit below it set if no fraction bit is left (which would be an
infinity). The pattern in `f`'s layout: sign, all-ones exponent, fraction. -/
def nanPayload (f : Format) (neg snan : Bool) (p : Nat) : Nat :=
  let q := 2 ^ (f.mantissaBitsWithoutImplicit - 1)
  let sig := p % 2 ^ f.mantissaBitsWithoutImplicit
  let sig := if snan then
      let s' := if sig / q % 2 = 1 then sig - q else sig
      if s' = 0 then q / 2 else s'
    else if sig / q % 2 = 1 then sig else sig + q
  inf f neg + sig

/-! ## Spellings -/

/-- The spelling of an FP type, for messages. -/
def tyName : FTy → String
  | .half => "half" | .bfloat => "bfloat" | .float => "float" | .double => "double"
  | .x86_fp80 => "x86_fp80" | .fp128 => "fp128"


/-- `LLLexer::HexIntToVal` (`LLLexer.cpp:71-84` at `llvmorg-23.1.3`) on hexadecimal digits: their
value modulo `2^64`, except that a digit after which the value is below the previous one (LLVM's
overflow test, which misses some overflows) makes it 0. LLVM reports "constant bigger than 64
bits detected" there but keeps the token, and the module is read (`llvm-as` 23.1.3 exits 0). -/
def hexIntToVal (s : List Char) : Nat :=
  go s 0
where
  go : List Char → Nat → Nat
    | [], r => r
    | c :: cs, r =>
      let r' := (r * 16 + (hexDigit? c).getD 0) % 2 ^ 64
      if r' < r then 0 else go cs r'


/-- Convert a double pattern to `f`, the format of `half`, `bfloat` or `float` (the `0x` spelling
of a constant of a type narrower than `double`), as `LLParser` does (`convertValIDToValue`,
`ValID::t_APFloat`, `LLParser.cpp:6870-6898` at `llvmorg-23.1.3`). The value must convert without
loss (`ConstantFP::isValueValidForType`, `Constants.cpp:1758-1775`: `APFloat::convert` must not
set `losesInfo`, "floating point constant invalid for type"):
* a finite value must be representable exactly;
* a NaN converts by dropping the low `52 - f.mantissaBitsWithoutImplicit` fraction bits
  (`FVM.IEEEFloat::convert`, `APFloat.cpp:2495-2499` and `2545`: `losesInfo` iff a dropped bit is set),
  which must all be zero. The kept bits are the fraction: a quiet NaN stays quiet, and a signalling NaN keeps its
  payload and stays signalling (the conversion quiets it, `LLParser` rebuilds it with
  `APFloat::getSNaN` from the converted payload, whose kept bits are nonzero);
* an infinity converts.

An error is the reason, which `bits` reports. -/
def ofDoubleBits (f : Format) (bits : Nat) : Except String Nat :=
  match decode FVM.IEEEFloat.binary64 bits with
  | some (neg, n, dn) =>
    let r := round f neg n dn
    let exact := match decode f r with
      | some (neg', n', d') => neg' == neg && n' * dn == n * d'
      | none => false
    if exact then .ok r
    else .error "its value is not representable"
  | none =>
    let neg := bits / 2 ^ 63 % 2 = 1
    let fr := bits % 2 ^ 52
    let drop := 2 ^ (52 - f.mantissaBitsWithoutImplicit)
    if fr % drop ≠ 0 then
      .error "its NaN payload has bits the type lacks"
    else .ok (inf f neg + fr / drop)

/-- The pattern of a `0xH`, `0xR`, `0xK` or `0xL` constant (`k`) from its hexadecimal digits, as
`LLLexer::Lex0x` computes it (`LLLexer.cpp:1147-1185`, `HexToIntPair` and `FP80HexToIntPair`
at `:86-122`, `llvmorg-23.1.3`):
* `H`, `R`: `hexIntToVal`, which must fit in 16 bits ("hexadecimal constant too large for half
  (16-bit)" is an error);
* `K`: the first 4 digits (or all, if fewer) are the high 16 bits, the next 16 (or the rest) the
  low 64 bits: `0xK3FFF8` is `0x3FFF_0000000000000008`;
* `L`: with 16 digits or more, the first 16 are the low 64 bits and the next 16 (or the rest) the
  high ones; with fewer, the digits are the high 64 bits and the low ones are 0.

Digits beyond the pattern (`K`: 20, `L`: 32) are dropped: LLVM reports "constant bigger than 128
bits detected" but keeps the token, and the module is read (`llvm-as` 23.1.3 exits 0). -/
def kindedBits (k : Char) (ds : List Char) : Except String Nat :=
  let val (s : List Char) : Nat := s.foldl (fun n c => n * 16 + (hexDigit? c).getD 0) 0
  match k with
  | 'H' | 'R' =>
    let v := hexIntToVal ds
    if v < 2 ^ 16 then .ok v
    else .error s!"hexadecimal constant too large for {if k == 'H' then "half" else "bfloat"} \
      (16-bit)"
  | 'K' => .ok (val (ds.take 4) * 2 ^ 64 + val ((ds.drop 4).take 16))
  | _ =>
    if 16 ≤ ds.length then .ok (val ((ds.drop 16).take 16) * 2 ^ 64 + val (ds.take 16))
    else .ok (val ds * 2 ^ 64)

/-- The bit pattern of an FP literal of type `t`, from its spelling. -/
def bits (t : FTy) (spelling : String) : Except String Nat := do
  let w := t.width
  -- Hexadecimal digits, at least one.
  let digits (ds : List Char) : Except String (List Char) :=
    if (hexVal? ds).isSome then .ok ds else .error s!"malformed FP constant '{spelling}'"
  -- The rounding format and the encoding of its patterns: IEEE, or `x86_fp80`'s explicit
  -- integer bit.
  let fmt : Format × (Nat → Nat) := match fmtOf t with
    | some f => (f, id)
    | none => (x87, x87Bits)
  -- A literal `±n/d` (`LLParser`: "Forbid overflowing and underflowing literals, but permit
  -- inexact literals").
  let literal (neg : Bool) (n d : Nat) : Except String Nat := do
    let (f, enc) := fmt
    let r := round f neg n d
    if (decode f r).isNone then throw s!"floating-point constant '{spelling}' overflowed its type"
    if n ≠ 0 && r % 2 ^ (f.exponentBits + f.mantissaBitsWithoutImplicit) = 0 then
      throw s!"floating-point constant '{spelling}' underflowed its type"
    return enc r
  -- The `0x` + digits spelling is a `double` pattern (`LLLexer::Lex0x`), converted to `half`,
  -- `bfloat` and `float` without loss (`ofDoubleBits`); an `x86_fp80` or `fp128` constant from it
  -- keeps type `double` (`LLParser`, `ValID::t_APFloat`: "floating point constant does not have
  -- type").
  let narrow : Except String Format := match t, fmtOf t with
    | .half, some f | .bfloat, some f | .float, some f => .ok f
    | _, _ => .error s!"floating point constant '{spelling}' (a double pattern) does not have \
        type {tyName t}"
  match spelling.toList with
  | 'f' :: '0' :: 'x' :: ds =>
    -- `LLParser.cpp:4234-4243`: the digits give `4 × n` bits, which must be the type's width.
    let ds ← digits ds
    if ds.length * 4 = w then pure ((hexVal? ds).getD 0)
    else throw s!"float hex literal '{spelling}' has incorrect number of bits for {tyName t}"
  | '0' :: 'x' :: 'H' :: ds =>
    if t == .half then kindedBits 'H' (← digits ds) else throw s!"0xH constant for a non-half type"
  | '0' :: 'x' :: 'R' :: ds =>
    if t == .bfloat then kindedBits 'R' (← digits ds)
    else throw s!"0xR constant for a non-bfloat type"
  | '0' :: 'x' :: 'K' :: ds =>
    if t == .x86_fp80 then kindedBits 'K' (← digits ds)
    else throw s!"0xK constant for a non-x86_fp80 type"
  | '0' :: 'x' :: 'M' :: _ =>
    throw s!"unsupported FP constant '{spelling}' (a ppc_fp128 pattern): ppc_fp128 is PowerPC's; \
      the semantics fixes x86-64 Linux"
  | '0' :: 'x' :: k :: ds =>
    if k == 'L' then
      if t == .fp128 then kindedBits 'L' (← digits ds)
      else throw s!"0xL constant for a type other than fp128"
    else if (k :: ds).contains '.' || (k :: ds).contains 'p' || (k :: ds).contains 'P' then
      match hexFloat? (k :: ds) with
      | some (n, d) => literal false n d
      | none => throw s!"malformed hexadecimal FP constant '{spelling}'"
    else
      let v := hexIntToVal (← digits (k :: ds))
      if t == .double then pure v
      else ofDoubleBits (← narrow) v |>.mapError fun why =>
        s!"floating point constant '{spelling}' invalid for type {tyName t}: {why}"
  | cs =>
    let (neg, body) := splitSign cs
    match body with
    | ['i', 'n', 'f'] => let (f, enc) := fmt; return enc (inf f neg)
    | ['q', 'n', 'a', 'n'] => let (f, enc) := fmt; return enc (qnan f neg)
    | 'n' :: 'a' :: 'n' :: '(' :: '0' :: 'x' :: ds
    | 's' :: 'n' :: 'a' :: 'n' :: '(' :: '0' :: 'x' :: ds =>
      -- `±nan(0xP)`, `±snan(0xP)`: the payload's hexadecimal digits, then `)`.
      match ds.reverse with
      | ')' :: rds =>
        match hexVal? rds.reverse with
        | some pl => let (f, enc) := fmt; return enc (nanPayload f neg (body.head? == some 's') pl)
        | none =>
          -- LLVM's lexer lets any `0x…` payload through (`LLLexer.cpp:1345-1367`: the test of
          -- `getAsInteger` is inverted, and the string still holds the `)`), then
          -- `convertFromString` fails inside `cantFail` (`LLParser.cpp:4220-4223`), undefined
          -- behaviour in a release build (Homebrew's 23.1.3 reads such a NaN as 0.0).
          throw s!"unsupported NaN payload '{spelling}': not hexadecimal digits, which LLVM's \
            parser reads with undefined behaviour"
      | _ => throw s!"unclosed nan literal '{spelling}'"
    | '0' :: 'x' :: ds =>
      -- `-0x1.8p3`: a signed hexadecimal float.
      match hexFloat? ds with
      | some (n, d) => literal neg n d
      | none => throw s!"malformed hexadecimal FP constant '{spelling}'"
    | _ =>
      match decimal? body with
      | some (n, d) => literal neg n d
      | none => throw s!"malformed FP constant '{spelling}'"

end LLVM2Lean.Frontend.Elab.FpLit
