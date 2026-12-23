import LLVM2Lean.Frontend.Raw

/-!
# The `.ll` lexer

A transcription of LLVM 23's `LLLexer.cpp` over the UTF-8 bytes of the source. The whole file is
lexed up front into an array of tokens with line numbers, so the parser works on tokens and can
look ahead and backtrack by index.

Differences from `LLLexer`, all conservative:
* Keywords are not classified here. Every bare word is a `kw` token and the parser decides
  which words are legal where; an unexpected word is a parse error there, never skipped.
* `LLLexer` lexes `argmem:` in `memory(argmem: read)` as a keyword and a colon by switching a
  flag (`IgnoreColonInIdentifiers`); here it is always a `label` token, and the few parsers that
  expect `word:` (memory, captures, metadata fields) accept a label.
* Module summaries (`^1 = …`) are rejected.
-/

namespace LLVM2Lean.Frontend

open Raw (Name)

/-- Tokens. Integer types `iN` and byte types `bN` are recognized by the lexer, as in LLVM, since
the spelling `i32` is otherwise a word. -/
inductive Tok where
  /-- A bare word: keyword, opcode, attribute, `DW_TAG_member`, … -/
  | kw (s : String)
  | intTy (w : Nat)
  | byteTy (w : Nat)
  /-- `%x`, `%"x y"`, `%1`. -/
  | lvar (n : Name)
  /-- `@x`, `@"x y"`, `@1`. -/
  | gvar (n : Name)
  /-- `$x`: a comdat name. -/
  | cvar (s : String)
  /-- `!foo`: a metadata name (named metadata, attachment kind, specialized node kind). -/
  | mvar (s : String)
  /-- A lone `!`. -/
  | exclaim
  /-- `#7`: an attribute group reference. -/
  | attrGrp (n : Nat)
  /-- A lone `#`, which starts a debug record `#dbg_value(…)`. -/
  | hash
  /-- `foo:`, `1:`, `"foo":`. -/
  | label (n : Name)
  /-- `"…"` with escapes decoded, as bytes. -/
  | str (b : ByteArray)
  /-- An integer literal: decimal, or `u0x…`/`s0x…`. -/
  | int (v : Int)
  /-- A floating-point literal, by its spelling. -/
  | float (s : String)
  /-- One of `= , ( ) [ ] { } < > * : |`. -/
  | sym (c : Char)
  /-- `...` -/
  | dots
  | eof
  deriving Inhabited

instance : BEq Tok where
  beq
    | .kw a, .kw b => a == b
    | .intTy a, .intTy b | .byteTy a, .byteTy b | .attrGrp a, .attrGrp b => a == b
    | .lvar a, .lvar b | .gvar a, .gvar b | .label a, .label b => a == b
    | .cvar a, .cvar b | .mvar a, .mvar b | .float a, .float b => a == b
    | .str a, .str b => a == b
    | .int a, .int b => a == b
    | .sym a, .sym b => a == b
    | .exclaim, .exclaim | .hash, .hash | .dots, .dots | .eof, .eof => true
    | _, _ => false

structure Token where
  tok : Tok
  line : Nat
  deriving Inhabited

namespace Lexer

/-- Hex digit value. -/
def hexVal? (c : UInt8) : Option Nat :=
  if 48 ≤ c && c ≤ 57 then some (c.toNat - 48)
  else if 97 ≤ c && c ≤ 102 then some (c.toNat - 87)
  else if 65 ≤ c && c ≤ 70 then some (c.toNat - 55)
  else none

def isDigit (c : UInt8) : Bool := 48 ≤ c && c ≤ 57
def isAlpha (c : UInt8) : Bool := (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122)
def isAlnum (c : UInt8) : Bool := isAlpha c || isDigit c
def isHex (c : UInt8) : Bool := (hexVal? c).isSome

/-- `[-a-zA-Z$._0-9]`, the characters of labels and names (`LLLexer.cpp` `isLabelChar`). -/
def isLabelChar (c : UInt8) : Bool :=
  isAlnum c || c == '-'.toUInt8 || c == '$'.toUInt8 || c == '.'.toUInt8 || c == '_'.toUInt8

/-- `[-a-zA-Z$._]`, the first character of a name. -/
def isNameStart (c : UInt8) : Bool :=
  isAlpha c || c == '-'.toUInt8 || c == '$'.toUInt8 || c == '.'.toUInt8 || c == '_'.toUInt8

/-- `UnEscapeLexed`: `\\` is a backslash, `\XY` (two hex digits) is a byte, any other backslash
is kept. -/
def unescape (b : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity b.size
  let mut i := 0
  while i < b.size do
    let c := b[i]!
    if c == '\\'.toUInt8 then
      if i + 1 < b.size && b[i+1]! == '\\'.toUInt8 then
        out := out.push c; i := i + 2; continue
      if i + 2 < b.size then
        match hexVal? b[i+1]!, hexVal? b[i+2]! with
        | some h, some l => out := out.push (UInt8.ofNat (h * 16 + l)); i := i + 3; continue
        | _, _ => pure ()
    out := out.push c
    i := i + 1
  return out

end Lexer

/-- The lexer state: the source bytes, the position and the current line. -/
structure LexState where
  src : ByteArray
  pos : Nat := 0
  line : Nat := 1
  toks : Array Token := #[]

namespace Lexer

abbrev M := StateT LexState (Except String)

def err {α : Type} (msg : String) : M α := do
  throw s!"line {(← get).line}: {msg}"

def peekAt (k : Nat) : M UInt8 := do
  let s ← get
  return if s.pos + k < s.src.size then s.src[s.pos + k]! else 0

def atEnd : M Bool := do
  let s ← get
  return s.pos ≥ s.src.size

def advance (k : Nat := 1) : M Unit :=
  modify fun s => { s with pos := s.pos + k }

def emit (t : Tok) (line : Nat) : M Unit :=
  modify fun s => { s with toks := s.toks.push ⟨t, line⟩ }

def slice (a b : Nat) : M ByteArray := do
  return (← get).src.extract a b

def utf8 (b : ByteArray) : M String := do
  match String.fromUTF8? b with
  | some s => return s
  | none => err "name or string is not valid UTF-8"

/-- Advance over bytes satisfying `p`, returning the end position. -/
partial def scanWhile (p : UInt8 → Bool) : M Nat := do
  if (← atEnd) then return (← get).pos
  if p (← peekAt 0) then advance; scanWhile p else return (← get).pos

def natOfDigits (b : ByteArray) : Nat :=
  b.foldl (fun n c => n * 10 + (c.toNat - 48)) 0

/-- Skip a `;` comment up to the end of the line. -/
partial def skipLine : M Unit := do
  if (← atEnd) then return
  if (← peekAt 0) == '\n'.toUInt8 then return
  advance; skipLine

/-- Skip a `/* … */` comment. -/
partial def skipBlockComment : M Unit := do
  if (← atEnd) then err "unterminated comment"
  let c ← peekAt 0
  if c == '\n'.toUInt8 then modify fun s => { s with line := s.line + 1 }
  if c == '*'.toUInt8 && (← peekAt 1) == '/'.toUInt8 then advance 2; return
  advance; skipBlockComment

/-- Read a quoted string; the position is after the opening quote. Returns the raw bytes. Strings
may span lines. -/
partial def readQuoted (start : Nat) : M ByteArray := do
  if (← atEnd) then err "end of file in string constant"
  let c ← peekAt 0
  if c == '"'.toUInt8 then
    let b ← slice start (← get).pos
    advance
    return b
  if c == '\n'.toUInt8 then modify fun s => { s with line := s.line + 1 }
  advance
  readQuoted start

/-- `%…`/`@…` after the sigil: quoted name, name, or number (`LLLexer::LexVar`). -/
def lexVar (mk : Name → Tok) (line : Nat) : M Unit := do
  let c ← peekAt 0
  if c == '"'.toUInt8 then
    advance
    let b ← readQuoted (← get).pos
    let b := unescape b
    if b.toList.contains 0 then err "NUL character is not allowed in names"
    emit (mk (.named (← utf8 b))) line
  else if isNameStart c then
    let a := (← get).pos
    let e ← scanWhile isLabelChar
    emit (mk (.named (← utf8 (← slice a e)))) line
  else if isDigit c then
    let a := (← get).pos
    let e ← scanWhile isDigit
    emit (mk (.num (natOfDigits (← slice a e)))) line
  else err "expected a name after '%' or '@'"

/-- The value of `[us]0x…` (`LLLexer.cpp`, the `HexIntConstant` case). The digits are read as an
unsigned number and truncated to their *active bits* (the width up to the highest set bit);
`u0x…` is that number and `s0x…` is it read as a two's-complement number of that width. So every
nonzero `s0x` literal is negative: `s0x01 = -1`, `s0x7F = -1`, `s0x10 = -16`, `s0x80 = -128`;
`s0x0 = 0`. -/
def hexIntValue (signed : Bool) (digits : ByteArray) : Int :=
  let v := digits.foldl (fun n c => n * 16 + (hexVal? c).getD 0) 0
  if !signed || v == 0 then v
  else (v : Int) - 2 ^ (Nat.log2 v + 1)

/-- Float literals starting with `0x` (`LLLexer::Lex0x`): `0x…` (double bits) and the
`0xK/L/M/H/R…` forms; and hexadecimal literals `0x1.8p3`. The position is at `0`. -/
def lex0x (start line : Nat) (signed : Bool := false) : M Unit := do
  advance 2
  let k ← peekAt 0
  let kinded := (75 ≤ k && k ≤ 77) || k == 'H'.toUInt8 || k == 'R'.toUInt8
  -- A signed literal must be a hexadecimal float literal `±0x1.8p3` (`LLLexer::LexFloatStr`).
  if kinded && !signed then advance
  unless isHex (← peekAt 0) do err "malformed hexadecimal constant"
  let _ ← scanWhile isHex
  let dot := (← peekAt 0) == '.'.toUInt8
  if signed && !dot then err "malformed hexadecimal float literal"
  if dot then
    -- `0xK…`, `0xL…`, … have no fractional form (`LexFloatStr` needs `0x` and hex digits).
    if kinded then err "malformed hexadecimal float literal"
    advance
    let _ ← scanWhile isHex
    let p ← peekAt 0
    unless p == 'p'.toUInt8 || p == 'P'.toUInt8 do err "malformed hexadecimal float"
    advance
    let s ← peekAt 0
    if s == '+'.toUInt8 || s == '-'.toUInt8 then advance
    let _ ← scanWhile isDigit
  emit (.float (← utf8 (← slice start (← get).pos))) line

/-- `[0-9]*([eE][-+]?[0-9]+)?` after the decimal point of a float. -/
def lexFraction : M Unit := do
  let _ ← scanWhile isDigit
  let e ← peekAt 0
  if e == 'e'.toUInt8 || e == 'E'.toUInt8 then
    let s ← peekAt 1
    if isDigit s || ((s == '-'.toUInt8 || s == '+'.toUInt8) && isDigit (← peekAt 2)) then
      advance 2
      let _ ← scanWhile isDigit

/-- Special float spellings after an optional sign: `inf`, `qnan`, `nan(0x…)`, `snan(0x…)`
(`LLLexer::LexFloatStr`). The position is after the sign. -/
def lexFloatWord (start line : Nat) : M Unit := do
  let a := (← get).pos
  let e ← scanWhile isLabelChar
  let w ← utf8 (← slice a e)
  if w == "inf" || w == "qnan" then
    emit (.float (← utf8 (← slice start e))) line
  else if (w == "nan" || w == "snan") && (← peekAt 0) == '('.toUInt8 then
    let _ ← scanWhile (· != ')'.toUInt8)
    if (← atEnd) then err "unclosed nan literal"
    advance
    emit (.float (← utf8 (← slice start (← get).pos))) line
  else err s!"bad floating-point literal '{w}'"

/-- Whether the label characters from offset `k` end in a `:`, and the offset of that `:`
(`LLLexer.cpp` `isLabelTail`). -/
partial def labelTail? (k : Nat) : M (Option Nat) := do
  let c ← peekAt k
  if c == ':'.toUInt8 then return some k
  if !isLabelChar c then return none
  labelTail? (k + 1)

/-- Numbers, numeric labels and negative labels (`LLLexer::LexDigitOrNegative`). The position is
at the first character (a digit or `-`). -/
def lexNumber (line : Nat) : M Unit := do
  let start := (← get).pos
  let neg := (← peekAt 0) == '-'.toUInt8
  if neg && !isDigit (← peekAt 1) then
    -- `-foo:` is a label; otherwise `-inf`, `-nan(…)`.
    match ← labelTail? 1 with
    | some k =>
      emit (.label (.named (← utf8 (← slice start (start + k))))) line
      advance (k + 1)
    | none => advance; lexFloatWord start line
    return
  advance
  let _ ← scanWhile isDigit
  let c ← peekAt 0
  if !neg && c == ':'.toUInt8 then
    emit (.label (.num (natOfDigits (← slice start (← get).pos)))) line
    advance
    return
  if isLabelChar c || c == ':'.toUInt8 then
    if let some k ← labelTail? 0 then
      let e := (← get).pos + k
      emit (.label (.named (← utf8 (← slice start e)))) line
      modify fun s => { s with pos := e + 1 }
      return
  if c != '.'.toUInt8 then
    let src := (← get).src
    let hexAt (i : Nat) := i + 1 < src.size && src[i]! == '0'.toUInt8 && src[i+1]! == 'x'.toUInt8
    if hexAt start then
      modify fun s => { s with pos := start }; lex0x start line
    else if neg && hexAt (start + 1) then
      -- `-0x1.8p3`: a hexadecimal float literal.
      modify fun s => { s with pos := start + 1 }
      lex0x (start + 1) line (signed := true)
      let s ← get
      match s.toks.back? with
      | some ⟨.float f, l⟩ => set { s with toks := s.toks.pop.push ⟨.float ("-" ++ f), l⟩ }
      | _ => pure ()
    else
      let digits ← slice (if neg then start + 1 else start) (← get).pos
      let v := (natOfDigits digits : Int)
      emit (.int (if neg then -v else v)) line
    return
  advance
  lexFraction
  emit (.float (← utf8 (← slice start (← get).pos))) line

/-- Words, labels and integer types (`LLLexer::LexIdentifier`). The position is at a letter or
`_`. -/
def lexIdent (line : Nat) : M Unit := do
  let start := (← get).pos
  let first ← peekAt 0
  let e ← scanWhile isLabelChar
  if (← peekAt 0) == ':'.toUInt8 then
    advance
    emit (.label (.named (← utf8 (← slice start e)))) line
    return
  let src := (← get).src
  -- `iN` / `bN`: a type if at least one digit follows.
  if (first == 'i'.toUInt8 || first == 'b'.toUInt8) && start + 1 < e && isDigit src[start+1]! then
    let mut j := start + 1
    while j < e && isDigit src[j]! do j := j + 1
    let w := natOfDigits (src.extract (start + 1) j)
    if w == 0 || w > 8388608 then err "bitwidth for integer or byte type out of range"
    modify fun s => { s with pos := j }
    emit (if first == 'i'.toUInt8 then .intTy w else .byteTy w) line
    return
  -- `u0x…`, `s0x…` integers and `f0x…` floats.
  if (first == 'u'.toUInt8 || first == 's'.toUInt8 || first == 'f'.toUInt8) &&
      start + 3 < e + 1 && src[start+1]! == '0'.toUInt8 && src[start+2]! == 'x'.toUInt8 &&
      start + 3 < src.size && isHex src[start+3]! then
    let mut j := start + 3
    while j < src.size && isHex src[j]! do j := j + 1
    modify fun s => { s with pos := j }
    if first == 'f'.toUInt8 then emit (.float (← utf8 (src.extract start j))) line
    else emit (.int (hexIntValue (first == 's'.toUInt8) (src.extract (start + 3) j))) line
    return
  -- A keyword ends at the first character that is not alphanumeric or `_`.
  let mut k := start
  while k < e && (isAlnum src[k]! || src[k]! == '_'.toUInt8) do k := k + 1
  let w ← utf8 (src.extract start k)
  -- `cc1234` is `cc` followed by `1234`.
  if w.startsWith "cc" && w.length > 2 && (w.drop 2).all Char.isDigit then
    modify fun s => { s with pos := start + 2 }
    emit (.kw "cc") line
    return
  modify fun s => { s with pos := k }
  emit (.kw w) line

/-- Lex one token, or skip whitespace and comments. -/
def step : M Unit := do
  let c ← peekAt 0
  let line := (← get).line
  let start := (← get).pos
  if c == '\n'.toUInt8 then modify fun s => { s with pos := s.pos + 1, line := s.line + 1 }
  else if c == ' '.toUInt8 || c == '\t'.toUInt8 || c == '\r'.toUInt8 || c == 0 then advance
  else if c == ';'.toUInt8 then skipLine
  else if c == '/'.toUInt8 then
    unless (← peekAt 1) == '*'.toUInt8 do err "unexpected '/'"
    advance 2; skipBlockComment
  else if isAlpha c || c == '_'.toUInt8 then lexIdent line
  else if isDigit c || c == '-'.toUInt8 then lexNumber line
  else if c == '%'.toUInt8 then advance; lexVar .lvar line
  else if c == '@'.toUInt8 then advance; lexVar .gvar line
  else if c == '"'.toUInt8 then
    advance
    let b := Lexer.unescape (← readQuoted (start + 1))
    if (← peekAt 0) == ':'.toUInt8 then
      advance
      -- `LLLexer::LexQuote`: a quoted label, unlike a string constant, has no NUL.
      if b.toList.contains 0 then err "NUL character is not allowed in names"
      emit (.label (.named (← utf8 b))) line
    else emit (.str b) line
  else if c == '$'.toUInt8 then
    advance
    if (← peekAt 0) == '"'.toUInt8 then
      advance
      let b := Lexer.unescape (← readQuoted (start + 2))
      -- `LLLexer::LexDollar`.
      if b.toList.contains 0 then err "NUL character is not allowed in names"
      emit (.cvar (← utf8 b)) line
    else
      let a := (← get).pos
      let e ← scanWhile isLabelChar
      if e == a then err "expected a comdat name after '$'"
      if (← peekAt 0) == ':'.toUInt8 then
        advance; emit (.label (.named (← utf8 (← slice start e)))) line
      else emit (.cvar (← utf8 (← slice a e))) line
  else if c == '!'.toUInt8 then
    advance
    let d ← peekAt 0
    if isNameStart d || d == '\\'.toUInt8 then
      let a := (← get).pos
      let e ← scanWhile fun x => isLabelChar x || x == '\\'.toUInt8
      emit (.mvar (← utf8 (Lexer.unescape (← slice a e)))) line
    else emit .exclaim line
  else if c == '#'.toUInt8 then
    advance
    if isDigit (← peekAt 0) then
      let a := (← get).pos
      let e ← scanWhile isDigit
      emit (.attrGrp (natOfDigits (← slice a e))) line
    else emit .hash line
  else if c == '.'.toUInt8 then
    if (← peekAt 1) == '.'.toUInt8 && (← peekAt 2) == '.'.toUInt8 then
      advance 3; emit .dots line
    else
      advance
      let e ← scanWhile isLabelChar
      unless (← peekAt 0) == ':'.toUInt8 do err "unexpected '.'"
      advance
      emit (.label (.named (← utf8 (← slice start e)))) line
  else if c == '+'.toUInt8 then
    advance
    if (← peekAt 0) == '0'.toUInt8 && (← peekAt 1) == 'x'.toUInt8 then
      -- `+0x1.8p3`: a hexadecimal float literal (`LLLexer::LexPositive`).
      lex0x (start + 1) line (signed := true)
      let s ← get
      match s.toks.back? with
      | some ⟨.float f, l⟩ => set { s with toks := s.toks.pop.push ⟨.float ("+" ++ f), l⟩ }
      | _ => pure ()
    else if isDigit (← peekAt 0) then
      let _ ← scanWhile isDigit
      unless (← peekAt 0) == '.'.toUInt8 do err "malformed number after '+'"
      advance
      lexFraction
      emit (.float (← utf8 (← slice start (← get).pos))) line
    else lexFloatWord start line
  else if c == '^'.toUInt8 then err "module summary entries ('^') are not supported"
  else if "=,()[]{}<>*:|".toList.any (·.toUInt8 == c) then
    advance; emit (.sym (Char.ofNat c.toNat)) line
  else err s!"unexpected character '{Char.ofNat c.toNat}'"

partial def loop : M Unit := do
  if (← atEnd) then return
  step
  loop

end Lexer

/-- Lex a whole `.ll` file given as bytes; string constants may hold any byte, as in LLVM
(`c"\FF"` may also be written with a raw `0xFF` byte). The result always ends with an `eof`
token. -/
def lexBytes (src : ByteArray) : Except String (Array Token) := do
  let st : LexState := { src }
  let ((), s) ← Lexer.loop.run st
  return s.toks.push ⟨.eof, s.line⟩

/-- Lex a whole `.ll` file given as text. -/
def lex (src : String) : Except String (Array Token) := lexBytes src.toUTF8

/-- A short rendering of a token for error messages. -/
def Tok.describe : Tok → String
  | .kw s => s!"'{s}'"
  | .intTy w => s!"'i{w}'"
  | .byteTy w => s!"'b{w}'"
  | .lvar (.named s) => s!"'%{s}'"
  | .lvar (.num n) => s!"'%{n}'"
  | .gvar (.named s) => s!"'@{s}'"
  | .gvar (.num n) => s!"'@{n}'"
  | .cvar s => s!"'${s}'"
  | .mvar s => s!"'!{s}'"
  | .exclaim => "'!'"
  | .attrGrp n => s!"'#{n}'"
  | .hash => "'#'"
  | .label (.named s) => s!"label '{s}:'"
  | .label (.num n) => s!"label '{n}:'"
  | .str _ => "a string constant"
  | .int v => s!"'{v}'"
  | .float s => s!"'{s}'"
  | .sym c => s!"'{c}'"
  | .dots => "'...'"
  | .eof => "end of file"

end LLVM2Lean.Frontend
