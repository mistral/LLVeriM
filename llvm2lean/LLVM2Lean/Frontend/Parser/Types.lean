import LLVM2Lean.Frontend.Parser.Basic

/-!
# Types (`LLParser::parseType`)

`Type ::= iN | bN | void | half | … | ptr (addrspace(N))? | [N x T] | <N x T> | <vscale x N x T>
| { T, … } | <{ T, … }> | %name | %N`, followed by the legacy suffixes `*` and `addrspace(N)*`
(pointers, read as `ptr`) and `(T, …)` (a function type). As in LLVM, only the function suffix
may follow `ptr`. Target extension types (`target("…")`) are rejected: they do not occur in
Clang's x86-64 output and carry no meaning here.
-/

namespace LLVM2Lean.Frontend.Parser

open Raw

/-- The keyword types. -/
def keywordType? : String → Option Ty
  | "void" => some .void
  | "half" => some (.fp .half)
  | "bfloat" => some (.fp .bfloat)
  | "float" => some (.fp .float)
  | "double" => some (.fp .double)
  | "x86_fp80" => some (.fp .x86_fp80)
  | "fp128" => some (.fp .fp128)
  | "ppc_fp128" => some .ppc_fp128
  | "label" => some .label
  | "metadata" => some .metadata
  | "token" => some .token
  | "x86_amx" => some .x86_amx
  | _ => none

/-- Whether the current token can start a type. -/
def atType : P Bool := do
  match ← peek with
  | .intTy _ | .byteTy _ | .lvar _ => return true
  | .sym '[' | .sym '{' | .sym '<' => return true
  | .kw s => return s == "ptr" || (keywordType? s).isSome
  | _ => return false

/-- Whether `T*` may be written (`LLParser::parseType`; `PointerType::isValidElementType`): not
for `label`, `void`, `metadata`, `token`, `x86_amx`. -/
def pointeeOk (t : Ty) : P Unit := do
  match t with
  | .label => fail "basic block pointers are invalid"
  | .void => fail "pointers to void are invalid - use i8* instead"
  | .metadata | .token | .x86_amx => fail "pointer to this type is invalid"
  | _ => pure ()

mutual

/-- A type other than `void` (`LLParser::parseType` with `AllowVoid = false`). -/
partial def parseType : P Ty := do
  let t ← parseRetType
  if t matches .void then fail "void type only allowed for function results"
  return t

/-- A type, possibly `void`: the result type of functions, calls and `ret`. -/
partial def parseRetType : P Ty := do
  let base ← parseBaseType
  if base matches .ptr _ then
    if ← isSym '(' then return ← parseFnSuffix base
    if ← isSym '*' then fail "ptr* is invalid - use ptr instead"
    return base
  parseSuffixes base

partial def parseBaseType : P Ty := do
  match ← peek with
  | .intTy w => bump; return .int w
  | .byteTy w => bump; return .byte w
  | .lvar n => bump; return .named n
  | .kw "ptr" => bump; return .ptr ((← parseOptAddrSpace).getD 0)
  | .kw "target" => fail "target extension types are not supported"
  | .kw s =>
    match keywordType? s with
    | some t => bump; return t
    | none => expected "a type"
  | .sym '[' =>
    bump
    let n ← parseNat
    expectKw "x"
    let t ← parseType
    expectSym ']'
    return .arr n t
  | .sym '{' => bump; return .struct false (← listUntil '}' parseType)
  | .sym '<' =>
    bump
    if ← eatSym '{' then
      let fs ← listUntil '}' parseType
      expectSym '>'
      return .struct true fs
    let scalable ← eatKw "vscale"
    if scalable then expectKw "x"
    let n ← parseNat
    -- `LLParser::parseArrayVectorType`: the element count of a vector is an `unsigned`.
    if n ≥ 2 ^ 32 then fail "size too large for vector"
    expectKw "x"
    let t ← parseType
    expectSym '>'
    return .vec scalable n t
  | _ => expected "a type"

/-- `T*`, `T addrspace(N)*` and `T (args)` suffixes. -/
partial def parseSuffixes (t : Ty) : P Ty := do
  match ← peek with
  | .sym '*' =>
    pointeeOk t
    bump; parseSuffixes (.ptr 0)
  | .kw "addrspace" =>
    pointeeOk t
    let a ← parseOptAddrSpace
    expectSym '*'
    parseSuffixes (.ptr (a.getD 0))
  | .sym '(' => parseSuffixes (← parseFnSuffix t)
  | _ => return t

/-- `(T, …, ...)` after a return type. -/
partial def parseFnSuffix (ret : Ty) : P Ty := do
  expectSym '('
  let rec go (acc : Array Ty) : P Ty := do
    if ← eatSym ')' then return .fn ret acc.toList false
    if (← peek) == .dots then
      bump; expectSym ')'; return .fn ret acc.toList true
    let t ← parseType
    if ← eatSym ',' then
      if (← peek) == .sym ')' then expected "a type"
      go (acc.push t)
    else
      expectSym ')'
      return .fn ret (acc.push t).toList false
  go #[]

end

end LLVM2Lean.Frontend.Parser
