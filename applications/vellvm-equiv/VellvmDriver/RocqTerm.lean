/-!
# The term syntax of Vellvm's AST dumps

`vellvm -print-ast` writes a program as the text that Vellvm's Rocq printer `Syntax/ReprAST.v`
produces: Rocq term syntax, more or less. This module reads that text into a small tree,
`Term`, without knowing the types: constructor applications are sequences of items, parenthesized
or not; lists are `[a; b]`; pairs `(a, b)`; integers of `Z` are `(7)%Z`; strings are quoted, most
with the escapes of Vellvm's `show_quoted_string` (`\"`, `\\`, `\t`, `\n`, `\r`, `\ddd`), which
the decoders undo (`unescape`), some raw.

The decoders of `VellvmDriver.RocqRepr` turn trees into values.
-/

namespace VellvmDriver

/-- The concrete syntax of a Rocq term as `ReprAST` prints it. Parentheses are kept (`paren`), so
that a parenthesized group can be told from the items around it; commas are items of the group
they separate. -/
inductive Term where
  /-- An identifier, possibly qualified (`Decimal.D1`), or a word such as `true`, `None`, `tt`. -/
  | ident (s : String)
  /-- A numeral, possibly negative (`-5`). -/
  | num (s : String)
  /-- A string literal: the bytes between the quotes, as written. `ReprAST` escapes most strings
  as `show_quoted_string` does (`unescape`), but prints some raw. -/
  | str (raw : ByteArray)
  /-- `,` (between the components of a pair). -/
  | comma
  /-- `( … )`, possibly followed by a scope: `(7)%Z` is `paren #[num "7"] (some "Z")`. -/
  | paren (items : Array Term) (scope : Option String)
  /-- `[ … ; … ]`: the items of each element. -/
  | list (elems : Array (Array Term))
  deriving Inhabited

namespace Term

/-- A short description of a term, for error messages. -/
partial def describe : Term → String
  | ident s => s!"`{s}`"
  | num s => s!"numeral {s}"
  | str b => s!"string \"{(String.fromUTF8? b).getD "<bytes>"}\""
  | comma => "`,`"
  | paren items _ =>
    match items[0]? with
    | some t => s!"`(` {t.describe} …"
    | none => "`()`"
  | list _ => "a list `[…]`"

end Term

namespace RocqTerm

@[inline] def isDigit (c : UInt8) : Bool := c ≥ 48 && c ≤ 57
@[inline] def isIdentStart (c : UInt8) : Bool :=
  (c ≥ 97 && c ≤ 122) || (c ≥ 65 && c ≤ 90) || c == 95
@[inline] def isIdentChar (c : UInt8) : Bool :=
  isIdentStart c || isDigit c || c == 39 || c == 46   -- `'` and `.` (qualified names)
@[inline] def isSpace (c : UInt8) : Bool := c == 32 || c == 10 || c == 9 || c == 13

/-- The text of `s[i:j]` (ASCII). -/
def slice (s : ByteArray) (i j : Nat) : String :=
  String.fromUTF8! (s.extract i j)

/-- The first position at or after `i` whose byte is not `p`. -/
def skipWhile (p : UInt8 → Bool) (s : ByteArray) (i : Nat) : Nat := Id.run do
  let mut j := i
  while j < s.size && p s[j]! do
    j := j + 1
  return j

/-- The end of a string literal that starts just after `start`: the position of its closing
quote. A backslash escapes the next character. -/
def stringEnd (s : ByteArray) (start : Nat) : Except String Nat := do
  let mut i := start
  repeat
    if i ≥ s.size then throw s!"unterminated string literal starting at byte {start}"
    let c := s[i]!
    if c == 34 then return i                                     -- `"`
    i := i + (if c == 92 then 2 else 1)                          -- `\`
  throw "unreachable"

/-- The bytes of a string that Vellvm's `show_quoted_string` escaped: `\t`, `\n`, `\r`, `\"`,
`\\`, and `\ddd` (three decimal digits). -/
def unescape (raw : ByteArray) : Except String ByteArray := do
  let mut out := ByteArray.emptyWithCapacity raw.size
  let mut i := 0
  while i < raw.size do
    let c := raw[i]!
    if c != 92 then
      out := out.push c; i := i + 1
    else if i + 1 ≥ raw.size then throw "a string ends with `\\`"
    else
      let d := raw[i+1]!
      if d == 116 then out := out.push 9; i := i + 2             -- \t
      else if d == 110 then out := out.push 10; i := i + 2       -- \n
      else if d == 114 then out := out.push 13; i := i + 2       -- \r
      else if d == 34 then out := out.push 34; i := i + 2        -- \"
      else if d == 92 then out := out.push 92; i := i + 2        -- \\
      else if i + 3 < raw.size && isDigit d && isDigit raw[i+2]! && isDigit raw[i+3]! then
        let n := (d.toNat - 48) * 100 + (raw[i+2]!.toNat - 48) * 10 + (raw[i+3]!.toNat - 48)
        if n ≥ 256 then throw s!"bad escape \\{n} in a string"
        out := out.push n.toUInt8; i := i + 4
      else throw s!"bad escape in the string {(String.fromUTF8? raw).getD "<bytes>"}"
  return out

mutual

/-- Parse items up to (not including) `)`, `]`, `;` or the end of the input. -/
partial def parseItems (s : ByteArray) (start : Nat) : Except String (Array Term × Nat) := do
  let mut acc : Array Term := #[]
  let mut i := start
  repeat
    i := skipWhile isSpace s i
    if i ≥ s.size then return (acc, i)
    let c := s[i]!
    if c == 41 || c == 93 || c == 59 then return (acc, i)      -- `)` `]` `;`
    if c == 44 then                                              -- `,`
      acc := acc.push .comma; i := i + 1
    else if c == 40 then                                         -- `(`
      let (items, j) ← parseItems s (i + 1)
      if j ≥ s.size || s[j]! != 41 then throw s!"expected `)` at byte {j}"
      let j := j + 1
      if j < s.size && s[j]! == 37 then                          -- `%scope`
        let k := skipWhile isIdentChar s (j + 1)
        acc := acc.push (.paren items (some (slice s (j + 1) k))); i := k
      else
        acc := acc.push (.paren items none); i := j
    else if c == 91 then                                         -- `[`
      let (elems, j) ← parseList s (i + 1)
      acc := acc.push (.list elems); i := j
    else if c == 34 then                                         -- `"`
      let j ← stringEnd s (i + 1)
      acc := acc.push (.str (s.extract (i + 1) j)); i := j + 1
    else if isDigit c || (c == 45 && i + 1 < s.size && isDigit s[i+1]!) then
      let j := skipWhile isDigit s (i + 1)
      acc := acc.push (.num (slice s i j)); i := j
    else if isIdentStart c then
      let j := skipWhile isIdentChar s (i + 1)
      acc := acc.push (.ident (slice s i j)); i := j
    else
      throw s!"unexpected character {repr (Char.ofNat c.toNat)} at byte {i}"
  throw "unreachable"

/-- Parse the elements of a list from just after `[`; return them and the position after `]`. -/
partial def parseList (s : ByteArray) (start : Nat) : Except String (Array (Array Term) × Nat) := do
  let mut elems : Array (Array Term) := #[]
  let mut i := start
  let i0 := skipWhile isSpace s i
  if i0 < s.size && s[i0]! == 93 then return (elems, i0 + 1)   -- `[]`
  repeat
    let (items, j) ← parseItems s i
    elems := elems.push items
    if j ≥ s.size then throw "unterminated list"
    if s[j]! == 59 then i := j + 1                              -- `;`
    else if s[j]! == 93 then return (elems, j + 1)              -- `]`
    else throw s!"expected `;` or `]` at byte {j}"
  throw "unreachable"

end

/-- Parse a whole text into its sequence of items. -/
def parse (s : ByteArray) : Except String (Array Term) := do
  let (items, j) ← parseItems s 0
  if j < s.size then throw s!"unexpected {repr (Char.ofNat s[j]!.toNat)} at byte {j}"
  return items

end RocqTerm

/-! ### Printing

The printers write bytes. -/

/-- The output of the printers: bytes, appended in place. -/
structure Out where
  bytes : ByteArray
  deriving Inhabited

@[inline] def Out.empty : Out := ⟨ByteArray.emptyWithCapacity 1024⟩
@[inline] def Out.str (o : Out) (s : String) : Out := ⟨o.bytes.append s.toUTF8⟩
@[inline] def Out.byte (o : Out) (b : UInt8) : Out := ⟨o.bytes.push b⟩

/-- Print a term back, with single spaces between items: the text it was read from, up to
whitespace. -/
partial def Term.emit (t : Term) (o : Out) : Out :=
  match t with
  | .ident s | .num s => o.str s
  | .str raw => (Out.mk ((o.byte 34).bytes.append raw)).byte 34
  | .comma => o.str ","
  | .paren items scope =>
    let o := emitItems items (o.str "(") |>.str ")"
    match scope with
    | some s => o.str "%" |>.str s
    | none => o
  | .list elems => Id.run do
    let mut o := o.str "["
    for h : k in [0:elems.size] do
      if k > 0 then o := o.str "; "
      o := emitItems elems[k] o
    return o.str "]"
where
  emitItems (items : Array Term) (o : Out) : Out := Id.run do
    let mut o := o
    for h : k in [0:items.size] do
      if k > 0 then o := o.str " "
      o := items[k].emit o
    return o

end VellvmDriver
