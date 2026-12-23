import VellvmDriver.RocqTerm
import Corelib.Numbers.BinNums
import Corelib.Init.Decimal
import Corelib.Init.Hexadecimal
import Corelib.Init.Number
import Stdlib.Strings.Ascii
import Stdlib.Strings.String

/-!
# Reading and printing values in the format of Vellvm's `ReprAST`

`RocqRepr α` pairs a printer, which writes a value of `α` as `ReprAST.v` does, with a decoder,
which reads it back from the `Term`s of `VellvmDriver.RocqTerm`. Instances for inductive types are
derived (`deriving instance RocqRepr for …`, see `VellvmDriver.DeriveRocqRepr`); this module has
the instances of the base types, written as `ReprAST`'s base instances print:

| type | printed as | `ReprAST` |
|---|---|---|
| `Bool` | `true`, `false` | `reprBool` (`show`) |
| `Unit` | `tt` | `reprUnit` |
| `positive`, `N` | decimal numeral | `reprPos`, `reprN` (`show`) |
| `Z` | `(-7)%Z` | `reprInt` |
| `string` | `"…"`, escaped as `show_quoted_string` | `reprString` |
| `List α` | `[a; b]` | `reprList` |
| `Option α` | `None`, `(Some a)` | `reprOption` |
| `α × β` | `(a, b)` | `reprPair` |

Decoding reads a constructor application as a sequence of items in Polish notation: a decoder
consumes the items its value needs from the current sequence, so an argument may be written
without parentheses when it is a whole application itself (`ANN_ret_attribute PARAMATTR_Byval
(TYPE_I 8)`, as `ReprAST` prints it). Parentheses around a value are allowed anywhere
(`(TYPE_Array (4) ((TYPE_I 8)))`); inside a parenthesized group, the value must use the whole group.
-/

namespace VellvmDriver

/-! ### The decoding monad -/

/-- A sequence of items being decoded, and the position of the next one. -/
structure DState where
  items : Array Term
  pos : Nat

/-- Decoders: they read items from the current sequence; a failure carries a message, and
`tryCatch` backtracks (the state is restored). -/
abbrev DecodeM := StateT DState (Except String)

instance {α : Type} : Inhabited (DecodeM α) := ⟨throw "uninhabited"⟩

namespace Decode

/-- The next item, if any. -/
@[inline] def peek? : DecodeM (Option Term) := do
  let s ← get
  return s.items[s.pos]?

@[inline] def advance : DecodeM Unit :=
  modify fun s => { s with pos := s.pos + 1 }

/-- Whether the current sequence has no more items. -/
@[inline] def atEnd : DecodeM Bool := do
  let s ← get
  return s.pos ≥ s.items.size

/-- Fail unless the current sequence has no more items. -/
def expectEnd (after : String) : DecodeM Unit := do
  let s ← get
  if h : s.pos < s.items.size then
    throw s!"unexpected {s.items[s.pos].describe} after {after}"

/-- Run `act` on the items of a group, which it must use up, then continue after the group. -/
def inGroup {α : Type} (items : Array Term) (act : DecodeM α) : DecodeM α := do
  let outer ← get
  set ({ items, pos := 0 } : DState)
  let v ← act
  expectEnd "a complete value"
  set outer
  return v

/-- Decode a value written as a single item, possibly in parentheses: `f` reads the item. -/
partial def token {α : Type} (what : String) (f : Term → Option α) : DecodeM α := do
  match ← peek? with
  | some (.paren items none) => advance; inGroup items (token what f)
  | some t =>
    match f t with
    | some v => advance; return v
    | none => throw s!"expected {what}, found {t.describe}"
  | none => throw s!"expected {what}, found the end of a group"

/-- Consume the identifier `s`. -/
def expectIdent (s : String) : DecodeM Unit := do
  match ← peek? with
  | some (.ident x) => if x == s then advance else throw s!"expected `{s}`, found `{x}`"
  | some t => throw s!"expected `{s}`, found {t.describe}"
  | none => throw s!"expected `{s}`, found the end of a group"

/-- Consume a `,`. -/
def expectComma : DecodeM Unit := do
  match ← peek? with
  | some .comma => advance
  | some t => throw s!"expected `,`, found {t.describe}"
  | none => throw "expected `,`, found the end of a group"

/-- The last component of a qualified name (`Decimal.D1` ↦ `D1`). -/
def lastComponent (s : String) : String :=
  (s.splitOn ".").getLastD s

/-- Try the decoders in order; with `whole`, a decoder must also use up the current group. -/
partial def firstOf {α : Type} (alts : List (DecodeM α)) (whole : Bool) (name : String)
    (lastErr : String) : DecodeM α :=
  match alts with
  | [] => throw lastErr
  | a :: rest =>
    tryCatch
      (do
        let v ← a
        if whole then expectEnd name
        return v)
      (fun e => firstOf rest whole name e)

/-- Decode a value of an inductive type. The constructor is named by an identifier; `alts name`
gives the decoders of the arguments of the constructors printed as `name` (several when `ReprAST`
prints two constructors alike, as `OP_ExtractElement` for `OP_InsertElement`), or none.
A qualified name is also tried without its qualifier. With `group`, the value starts a
parenthesized group and must use all of it. -/
partial def ctor {α : Type} (ty : String) (alts : String → Array (DecodeM α)) (group : Bool) :
    DecodeM α := do
  match ← peek? with
  | some (.paren items none) => advance; inGroup items (ctor ty alts true)
  | some (.ident x) =>
    advance
    let as := alts x
    let as := if as.isEmpty && x.contains '.' then alts (lastComponent x) else as
    if as.isEmpty then throw s!"`{x}` is not a constructor of {ty}"
    firstOf as.toList group x s!"cannot decode `{x}`"
  | some t => throw s!"expected a {ty}, found {t.describe}"
  | none => throw s!"expected a {ty}, found the end of a group"

end Decode

/-! ### The class -/

/-- Values printed as `ReprAST.v` prints them, and decoded from that text. -/
class RocqRepr (α : Type) where
  /-- Append the text of a value to the output. -/
  emit : α → Out → Out
  /-- Decode a value from the current sequence of items. -/
  decode : DecodeM α

/-- Values printed as Vellvm's `show` prints them (used by `ReprAST` in a few places). -/
class RocqShow (α : Type) where
  emitShow : α → Out → Out
  decodeShow : DecodeM α

/-! ### Rocq strings as bytes -/

/-- The `ascii` character with code `b` (eight bits, least significant first). -/
def asciiOfByte (b : UInt8) : ascii :=
  .Ascii (b &&& 1 != 0) (b &&& 2 != 0) (b &&& 4 != 0) (b &&& 8 != 0)
    (b &&& 16 != 0) (b &&& 32 != 0) (b &&& 64 != 0) (b &&& 128 != 0)

/-- The code of an `ascii` character. -/
def byteOfAscii : ascii → UInt8
  | .Ascii b0 b1 b2 b3 b4 b5 b6 b7 =>
    (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
    (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
    (if b6 then 64 else 0) + (if b7 then 128 else 0)

/-- The Rocq string of some bytes. -/
def stringOfBytes (b : ByteArray) : string := Id.run do
  let mut s := string.EmptyString
  let mut i := b.size
  while i > 0 do
    i := i - 1
    s := .String (asciiOfByte b[i]!) s
  return s

/-- The bytes of a Rocq string. -/
def bytesOfString (s : string) : ByteArray :=
  go s ByteArray.empty
where
  go : string → ByteArray → ByteArray
    | .EmptyString, acc => acc
    | .String a s, acc => go s (acc.push (byteOfAscii a))

/-- The Rocq string of a Lean string (its UTF-8 bytes). -/
def stringOfLean (s : String) : string := stringOfBytes s.toUTF8

/-! ### Base instances -/

namespace RocqRepr

/-- `show_quoted_string` (Vellvm's `Utils/StringUtil.v`) and the quotes around it. -/
def emitQuoted (s : string) (o : Out) : Out :=
  go s (o.byte 34) |>.byte 34
where
  go : string → Out → Out
    | .EmptyString, o => o
    | .String a s, o =>
      let c := byteOfAscii a
      let o :=
        if c == 9 then o.str "\\t"
        else if c == 10 then o.str "\\n"
        else if c == 13 then o.str "\\r"
        else if c == 34 then o.str "\\\""
        else if c == 92 then o.str "\\\\"
        else if c < 32 || c > 126 then
          (o.str "\\").byte (48 + c / 100) |>.byte (48 + c / 10 % 10) |>.byte (48 + c % 10)
        else o.byte c
      go s o

/-- A natural number written in decimal, without sign. -/
def parseNat? (s : String) : Option Nat :=
  if s.isEmpty || s.any (fun c => !c.isDigit) then none else some s.toNat!

/-- An integer written in decimal, possibly with a `-`. -/
def parseInt? (s : String) : Option Int :=
  if s.startsWith "-" then (parseNat? (s.drop 1).toString).map (fun n => -(n : Int))
  else (parseNat? s).map Int.ofNat

instance : RocqRepr Bool where
  emit b o := o.str (if b then "true" else "false")
  decode := Decode.token "a bool" fun
    | .ident "true" => some true
    | .ident "false" => some false
    | _ => none

instance : RocqRepr Unit where
  emit _ o := o.str "tt"
  decode := Decode.token "`tt`" fun
    | .ident "tt" => some ()
    | _ => none

instance : RocqRepr positive where
  emit p o := o.str (toString p.toNat)
  decode := Decode.token "a positive numeral" fun
    | .num s => match parseNat? s with
      | some n => if n ≥ 1 then some (positive.ofNat n) else none
      | none => none
    | _ => none

instance : RocqRepr N where
  emit n o := o.str (toString n.toNat)
  decode := Decode.token "a natural numeral" fun
    | .num s => (parseNat? s).map N.ofNat
    | _ => none

instance : RocqRepr Z where
  emit z o := o.str "(" |>.str (toString z.toInt) |>.str ")%Z"
  decode := Decode.token "an integer `(n)%Z`" fun
    | .paren #[.num s] (some "Z") => (parseInt? s).map Z.ofInt
    | _ => none

/-- A string escaped as `show_quoted_string` does. -/
def decodeQuoted : DecodeM string := do
  let raw ← Decode.token "a string" fun
    | .str raw => some raw
    | _ => none
  match RocqTerm.unescape raw with
  | .ok b => return stringOfBytes b
  | .error e => throw e

instance : RocqRepr string where
  emit := emitQuoted
  decode := decodeQuoted

/-- `[a; b]`. -/
def emitList {α : Type} (emitA : α → Out → Out) (l : List α) (o : Out) : Out :=
  go l (o.str "[") true |>.str "]"
where
  go : List α → Out → Bool → Out
    | [], o, _ => o
    | a :: l, o, first => go l (emitA a (if first then o else o.str "; ")) false

/-- The elements of a list, each decoded by `decodeA` from its whole element. -/
def decodeList {α : Type} (decodeA : DecodeM α) : DecodeM (List α) := do
  let elems ← Decode.token "a list" fun
    | .list elems => some elems
    | _ => none
  let mut out : Array α := #[]
  for items in elems do
    out := out.push (← Decode.inGroup items decodeA)
  return out.toList

instance {α : Type} [RocqRepr α] : RocqRepr (List α) where
  emit := emitList emit
  decode := decodeList decode

instance {α : Type} [RocqRepr α] : RocqRepr (Option α) where
  emit
    | none, o => o.str "None"
    | some a, o => emit a (o.str "(Some ") |>.str ")"
  decode := Decode.ctor "option" (fun
    | "None" => #[pure none]
    | "Some" => #[some <$> decode]
    | _ => #[]) false

/-- `(a, b)`: a group of three items, possibly in more parentheses. -/
partial def decodePair {α β : Type} (decodeA : DecodeM α) (decodeB : DecodeM β) :
    DecodeM (α × β) := do
  match ← Decode.peek? with
  | some (.paren items none) =>
    Decode.advance
    if items.size == 1 then
      Decode.inGroup items (decodePair decodeA decodeB)
    else
      Decode.inGroup items do
        let a ← decodeA
        Decode.expectComma
        let b ← decodeB
        return (a, b)
  | some t => throw s!"expected a pair, found {t.describe}"
  | none => throw "expected a pair, found the end of a group"

instance {α β : Type} [RocqRepr α] [RocqRepr β] : RocqRepr (α × β) where
  emit p o := emit p.2 (emit p.1 (o.str "(") |>.str ", ") |>.str ")"
  decode := decodePair decode decode

end RocqRepr

/-! ### `show`, where `ReprAST` uses it -/

namespace RocqShow

/-- The decimal digits of a `Decimal.uint` (`NilEmpty.string_of_uint`). -/
def decimalDigits : Decimal.uint → String → String
  | .Nil, acc => acc
  | .D0 u, acc => decimalDigits u (acc.push '0')
  | .D1 u, acc => decimalDigits u (acc.push '1')
  | .D2 u, acc => decimalDigits u (acc.push '2')
  | .D3 u, acc => decimalDigits u (acc.push '3')
  | .D4 u, acc => decimalDigits u (acc.push '4')
  | .D5 u, acc => decimalDigits u (acc.push '5')
  | .D6 u, acc => decimalDigits u (acc.push '6')
  | .D7 u, acc => decimalDigits u (acc.push '7')
  | .D8 u, acc => decimalDigits u (acc.push '8')
  | .D9 u, acc => decimalDigits u (acc.push '9')

/-- The hexadecimal digits of a `Hexadecimal.uint`, lower case
(`HexadecimalString.NilEmpty.string_of_uint`). -/
def hexDigits : Hexadecimal.uint → String → String
  | .Nil, acc => acc
  | .D0 u, acc => hexDigits u (acc.push '0')
  | .D1 u, acc => hexDigits u (acc.push '1')
  | .D2 u, acc => hexDigits u (acc.push '2')
  | .D3 u, acc => hexDigits u (acc.push '3')
  | .D4 u, acc => hexDigits u (acc.push '4')
  | .D5 u, acc => hexDigits u (acc.push '5')
  | .D6 u, acc => hexDigits u (acc.push '6')
  | .D7 u, acc => hexDigits u (acc.push '7')
  | .D8 u, acc => hexDigits u (acc.push '8')
  | .D9 u, acc => hexDigits u (acc.push '9')
  | .Da u, acc => hexDigits u (acc.push 'a')
  | .Db u, acc => hexDigits u (acc.push 'b')
  | .Dc u, acc => hexDigits u (acc.push 'c')
  | .Dd u, acc => hexDigits u (acc.push 'd')
  | .De u, acc => hexDigits u (acc.push 'e')
  | .Df u, acc => hexDigits u (acc.push 'f')

/-- The `Decimal.uint` of some decimal digits. -/
def decimalOfDigits? (s : String) : Option Decimal.uint :=
  s.toList.foldr (fun c u? => u?.bind fun u =>
    match c with
    | '0' => some (.D0 u) | '1' => some (.D1 u) | '2' => some (.D2 u) | '3' => some (.D3 u)
    | '4' => some (.D4 u) | '5' => some (.D5 u) | '6' => some (.D6 u) | '7' => some (.D7 u)
    | '8' => some (.D8 u) | '9' => some (.D9 u) | _ => none) (some .Nil)

/-- The `Hexadecimal.uint` of some hexadecimal digits. -/
def hexOfDigits? (s : String) : Option Hexadecimal.uint :=
  s.toList.foldr (fun c u? => u?.bind fun u =>
    match c with
    | '0' => some (.D0 u) | '1' => some (.D1 u) | '2' => some (.D2 u) | '3' => some (.D3 u)
    | '4' => some (.D4 u) | '5' => some (.D5 u) | '6' => some (.D6 u) | '7' => some (.D7 u)
    | '8' => some (.D8 u) | '9' => some (.D9 u) | 'a' => some (.Da u) | 'b' => some (.Db u)
    | 'c' => some (.Dc u) | 'd' => some (.Dd u) | 'e' => some (.De u) | 'f' => some (.Df u)
    | _ => none) (some .Nil)

/-- `show_int_syntax` (Vellvm's `ShowAST.v`): `-12`, `u0x1f`, `s0x1f`. -/
instance : RocqShow Number.signed_int where
  emitShow n o :=
    match n with
    | .IntDecimal (.Pos u) => o.str (decimalDigits u "")
    | .IntDecimal (.Neg u) => o.str (decimalDigits u "-")
    | .IntHexadecimal (.Pos h) => o.str (hexDigits h "u0x")
    | .IntHexadecimal (.Neg h) => o.str (hexDigits h "s0x")
  decodeShow := Decode.token "an integer literal" fun
    | .num s =>
      if s.startsWith "-" then (decimalOfDigits? (s.drop 1).toString).map (.IntDecimal ∘ .Neg)
      else (decimalOfDigits? s).map (.IntDecimal ∘ .Pos)
    | .ident s =>
      if s.startsWith "u0x" then (hexOfDigits? (s.drop 3).toString).map (.IntHexadecimal ∘ .Pos)
      else if s.startsWith "s0x" then
        (hexOfDigits? (s.drop 3).toString).map (.IntHexadecimal ∘ .Neg)
      else none
    | _ => none

/-- `showString`: as `reprString`. -/
instance : RocqShow string where
  emitShow := RocqRepr.emitQuoted
  decodeShow := RocqRepr.decode

/-- `showOpt`: `None`, `Some a` (no parentheses). -/
instance {α : Type} [RocqShow α] : RocqShow (Option α) where
  emitShow
    | none, o => o.str "None"
    | some a, o => emitShow a (o.str "Some ")
  decodeShow := Decode.ctor "option" (fun
    | "None" => #[pure none]
    | "Some" => #[some <$> decodeShow]
    | _ => #[]) false

/-- `showList`: as `reprList`. -/
instance {α : Type} [RocqShow α] : RocqShow (List α) where
  emitShow := RocqRepr.emitList emitShow
  decodeShow := RocqRepr.decodeList decodeShow

end RocqShow

/-! ### Field codecs of the `rocq_repr` templates

A template field is printed and decoded by its type's `RocqRepr` instance, or by one of these. -/

namespace Codec

/-- `raw`: a string between quotes, not escaped (`ReprAST` writes `"""" ++ s ++ """"`). It reads
back as long as it has no `"` (LLVM writes `\22`), and no `\` just before its closing quote. -/
def emitRaw (s : string) (o : Out) : Out :=
  (Out.mk ((o.byte 34).bytes.append (bytesOfString s))).byte 34

def decodeRaw : DecodeM string :=
  Decode.token "a string" fun
    | .str raw => some (stringOfBytes raw)
    | _ => none

/-- `text`: a string as is, not even quoted (`INSTR_Comment`); it cannot be read back. -/
def emitText (s : string) (o : Out) : Out := ⟨o.bytes.append (bytesOfString s)⟩

def decodeText : DecodeM string :=
  throw "a string printed without quotes cannot be read back"

/-- `optional`: `none` is printed as nothing, `some a` as `a` (`FNATTR_Allocsize`). -/
def emitOptional {α : Type} [RocqRepr α] : Option α → Out → Out
  | none, o => o
  | some a, o => RocqRepr.emit a o

def decodeOptional {α : Type} [RocqRepr α] : DecodeM (Option α) := do
  if ← Decode.atEnd then return none
  else return some (← RocqRepr.decode)

/-- `show`: the type's `RocqShow` instance. -/
def emitShow {α : Type} [RocqShow α] : α → Out → Out := RocqShow.emitShow

def decodeShow {α : Type} [RocqShow α] : DecodeM α := RocqShow.decodeShow

end Codec

/-- Decode a value from the text of its `RocqRepr` term. -/
def RocqRepr.ofBytes {α : Type} [RocqRepr α] (b : ByteArray) : Except String α := do
  let items ← RocqTerm.parse b
  let (v, s) ← (RocqRepr.decode : DecodeM α).run { items, pos := 0 }
  if h : s.pos < s.items.size then
    throw s!"unexpected {s.items[s.pos].describe} after a complete value"
  return v

/-- The text of a value, as bytes. -/
def RocqRepr.toBytes {α : Type} [RocqRepr α] (a : α) : ByteArray :=
  (RocqRepr.emit a Out.empty).bytes

end VellvmDriver
