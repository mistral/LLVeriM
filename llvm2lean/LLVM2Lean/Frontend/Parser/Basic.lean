import Std.Data.HashMap
import LLVM2Lean.Frontend.Lexer

/-!
# Parser infrastructure

A predictive recursive-descent parser over the token array of `Frontend.Lexer`, in the style of
LLVM's `LLParser.cpp`: one token of lookahead decides every alternative (two at a few places, e.g.
`, !dbg` after an operand list), so no backtracking is needed. Errors carry the line of the
offending token and say what was expected and what was found.
-/

namespace LLVM2Lean.Frontend.Parser

open Raw

/-- Parser state: the tokens, the cursor, and the attribute groups `#N` of the module (collected
before the main pass, since groups are usually defined after their uses). -/
structure PState where
  toks : Array Token
  pos : Nat := 0
  groups : Std.HashMap Nat (List Attr) := {}
  /-- Whether the function whose body is being parsed is variadic (a `musttail` call may end
  its arguments with `...` only then). -/
  inVarArgsFn : Bool := false

abbrev P := EStateM String PState

def peekTok : P Token := do
  let s ← get
  return s.toks[s.pos]?.getD ⟨.eof, 0⟩

def peek : P Tok := return (← peekTok).tok

/-- The token `k` positions ahead of the cursor. -/
def peekN (k : Nat) : P Tok := do
  let s ← get
  return (s.toks[s.pos + k]?.map (·.tok)).getD .eof

def curLine : P Nat := return (← peekTok).line

/-- Consume one token. -/
def bump : P Unit :=
  modify fun s => if s.pos + 1 < s.toks.size then { s with pos := s.pos + 1 } else s

/-- The line of the token before the cursor (the one `next` just consumed). -/
def prevLine : P Nat := do
  let s ← get
  return (s.toks[s.pos - 1]?.map (·.line)).getD 0

/-- Consume and return one token. -/
def next : P Tok := do
  let t ← peek
  bump
  return t

def fail {α : Type} (msg : String) : P α := do
  throw s!"line {← curLine}: {msg}"

/-- Fail at a line saved before consuming the offending tokens. -/
def failAt {α : Type} (line : Nat) (msg : String) : P α :=
  throw s!"line {line}: {msg}"

/-- Fail about the token `next` just consumed. -/
def failPrev {α : Type} (msg : String) : P α := do
  failAt (← prevLine) msg

/-- Fail with "expected `what`, found <current token>". -/
def expected {α : Type} (what : String) : P α := do
  fail s!"expected {what}, found {(← peek).describe}"

def isSym (c : Char) : P Bool := return (← peek) == .sym c

def isKw (s : String) : P Bool := return (← peek) == .kw s

def eatSym (c : Char) : P Bool := do
  if ← isSym c then bump; return true
  return false

def eatKw (s : String) : P Bool := do
  if ← isKw s then bump; return true
  return false

def expectSym (c : Char) : P Unit := do
  unless ← eatSym c do expected s!"'{c}'"

def expectKw (s : String) : P Unit := do
  unless ← eatKw s do expected s!"'{s}'"

/-- A non-negative integer literal. -/
def parseNat : P Nat := do
  match ← peek with
  | .int v => if v ≥ 0 then bump; return v.toNat else expected "a non-negative integer"
  | _ => expected "an integer"

/-- An integer literal. -/
def parseInt : P Int := do
  match ← peek with
  | .int v => bump; return v
  | _ => expected "an integer"

/-- A string constant, as bytes. -/
def parseStrBytes : P ByteArray := do
  match ← peek with
  | .str b => bump; return b
  | _ => expected "a string constant"

/-- A string constant, decoded as UTF-8. Used where the text is a name or a keyword-like string
(section names, attribute keys, …); arbitrary bytes are kept by `parseStrBytes`. -/
def parseStr : P String := do
  let line ← curLine
  let b ← parseStrBytes
  match String.fromUTF8? b with
  | some s => return s
  | none => failAt line "string constant is not valid UTF-8"

def isPowerOfTwo (n : Nat) : Bool := n != 0 && n &&& (n - 1) == 0

/-- An alignment: a power of two not above `2^32` (`LLParser::parseOptionalAlignment`,
`Value::MaximumAlignment`). -/
def parseAlignValue : P Nat := do
  let line ← curLine
  let n ← parseNat
  if !isPowerOfTwo n then failAt line "alignment is not a power of two"
  if n > 2 ^ 32 then failAt line "huge alignments are not supported yet"
  return n

/-- `( N )`. -/
def parseParenNat : P Nat := do
  expectSym '('
  let n ← parseNat
  expectSym ')'
  return n

/-- Whether the cursor is at `, !kind`: the start of trailing metadata attachments, which end
every comma-separated operand list (`LLParser` "AteExtraComma"). -/
def atCommaMd : P Bool := do
  return (← peek) == .sym ',' && (← peekN 1) matches .mvar _

/-- `p (',' p)*`, stopping before `, !kind` when `stopAtMd` (operand lists at the end of an
instruction, where `, !kind` starts the metadata attachments). -/
partial def sepByComma {α : Type} (stopAtMd : Bool) (p : P α) : P (List α) := do
  let x ← p
  let rec go (acc : Array α) : P (Array α) := do
    if (← peek) == .sym ',' && !(stopAtMd && (← atCommaMd)) then
      bump
      go (acc.push (← p))
    else return acc
  return (← go #[x]).toList

/-- `p (',' p)*` at the end of an instruction. -/
def sepBy1Comma {α : Type} (p : P α) : P (List α) := sepByComma true p

/-- A possibly empty comma-separated list closed by `close` (which is consumed). Inside the
brackets `, !kind` is an element, not an attachment. -/
def listUntil {α : Type} (close : Char) (p : P α) : P (List α) := do
  if ← eatSym close then return []
  let xs ← sepByComma false p
  expectSym close
  return xs

/-- An optional `addrspace(N)`. -/
def parseOptAddrSpace : P (Option Nat) := do
  if ← eatKw "addrspace" then return some (← parseParenNat)
  return none

/-- Run a parser on a token array to completion. -/
def runP {α : Type} (p : P α) (toks : Array Token) : Except String α :=
  match p.run { toks } with
  | .ok a _ => .ok a
  | .error e _ => .error e

end LLVM2Lean.Frontend.Parser
