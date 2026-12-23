import LLVM2Lean.Frontend.Parser.Types

/-!
# Values, constants and metadata (`LLParser::parseValID`, `LLParser::parseMetadata`)

Values and metadata are mutually recursive: a metadata tuple holds typed values (`!{i32 7}`), and
a value of type `metadata` is a metadata operand (`call void @llvm.foo(metadata !5)`).

Constant expressions are parsed as LLVM 23 accepts them: casts, `add`/`sub` (with `nuw`/`nsw`)
and `xor`, `getelementptr` (with `inbounds`/`nusw`/`nuw` and `inrange(lo, hi)`), and the vector
operations. The binary constant expressions LLVM 23 removed (`mul`, `shl`, `icmp`, …) are errors
with LLVM's own message.
-/

namespace LLVM2Lean.Frontend.Parser

open Raw
open LLVM2Lean.IR (IBinOp IFlags GepFlags)

/-- Conversion opcodes. -/
def castOp? : String → Option CastOp
  | "trunc" => some .trunc | "zext" => some .zext | "sext" => some .sext
  | "fptrunc" => some .fptrunc | "fpext" => some .fpext | "fptoui" => some .fptoui
  | "fptosi" => some .fptosi | "uitofp" => some .uitofp | "sitofp" => some .sitofp
  | "ptrtoint" => some .ptrtoint | "ptrtoaddr" => some .ptrtoaddr
  | "inttoptr" => some .inttoptr | "bitcast" => some .bitcast
  | "addrspacecast" => some .addrspacecast
  | _ => none

/-- The cast opcodes LLVM 23 still accepts as constant expressions (`LLParser.cpp:4602-4607`). -/
def constCastOps : List String :=
  ["trunc", "bitcast", "addrspacecast", "inttoptr", "ptrtoaddr", "ptrtoint"]

/-- Opcodes whose constant expressions LLVM 23 rejects (`LLParser.cpp:4627-4684`). -/
def removedConstExprs : List String :=
  ["extractvalue", "insertvalue", "udiv", "sdiv", "urem", "srem", "fadd", "fsub", "fmul",
   "fdiv", "frem", "and", "or", "lshr", "ashr", "shl", "mul", "fneg", "select", "zext", "sext",
   "fptrunc", "fpext", "uitofp", "sitofp", "fptoui", "fptosi", "icmp", "fcmp"]

/-- `(inbounds | nusw | nuw)*`, in any order (`LLParser.cpp:9290-9298`). -/
partial def parseGepFlags (f : GepFlags := {}) : P GepFlags := do
  if ← eatKw "inbounds" then parseGepFlags { f with inbounds := true }
  else if ← eatKw "nusw" then parseGepFlags { f with nusw := true }
  else if ← eatKw "nuw" then parseGepFlags { f with nuw := true }
  else return f

/-- `nuw`/`nsw` in either order, each at most once (`LLParser.cpp` `kw_add` and `kw_trunc`
cases: `nuw? nsw?`, then `nuw` only if it was absent). A repeated flag is left to the next parse
step, which rejects it, as LLVM does ("expected type"). Returns `(nuw, nsw)`. -/
def parseNuwNsw : P (Bool × Bool) := do
  let nuw ← eatKw "nuw"
  let nsw ← eatKw "nsw"
  let nuw ← if nuw then pure true else eatKw "nuw"
  return (nuw, nsw)

/-- `nuw`/`nsw` of an integer binary operation. -/
def parseWrapFlags : P IFlags := do
  let (nuw, nsw) ← parseNuwNsw
  return { nuw, nsw }

/-- A global name `@f`. -/
def parseGlobalName : P Name := do
  match ← peek with
  | .gvar n => bump; return n
  | _ => expected "a global name"

/-- A local name `%x`. -/
def parseLocalName : P Name := do
  match ← peek with
  | .lvar n => bump; return n
  | _ => expected "a local name"

mutual

/-- A value whose type is known from context. -/
partial def parseValue : P Value := do
  let t ← peek
  match t with
  | .lvar n => bump; return .local n
  | .gvar n => bump; return .global n
  | .int v => bump; return .int v
  | .float s => bump; return .float s
  | .sym '{' => bump; return .struct false (← listUntil '}' parseTValue)
  | .sym '[' => bump; return .array (← listUntil ']' parseTValue)
  | .sym '<' =>
    bump
    if ← eatSym '{' then
      let es ← listUntil '}' parseTValue
      expectSym '>'
      return .struct true es
    return .vector (← listUntil '>' parseTValue)
  | .kw k => bump; parseKeywordValue k
  | _ => expected "a value"

/-- Values introduced by a keyword. -/
partial def parseKeywordValue (k : String) : P Value := do
  match k with
  | "true" => return .bool true
  | "false" => return .bool false
  | "null" => return .null
  | "none" => return .none
  | "undef" => return .undef
  | "poison" => return .poison
  | "zeroinitializer" => return .zeroinitializer
  | "c" => return .cstring (← parseStrBytes).data
  | "asm" =>
    let sideEffect ← eatKw "sideeffect"
    let alignStack ← eatKw "alignstack"
    let intel ← eatKw "inteldialect"
    let unwind ← eatKw "unwind"
    let asm ← parseStr
    expectSym ','
    return .inlineAsm sideEffect alignStack intel unwind asm (← parseStr)
  | "blockaddress" =>
    expectSym '('
    let f ← parseGlobalName
    expectSym ','
    let b ← parseLocalName
    expectSym ')'
    return .blockAddress f b
  | "dso_local_equivalent" => return .dsoLocalEquivalent (← parseGlobalName)
  | "no_cfi" => return .noCfi (← parseGlobalName)
  | "splat" =>
    expectSym '('
    let v ← parseTValue
    expectSym ')'
    return .splat v
  | "add" | "sub" | "xor" =>
    let flags ← if k == "xor" then pure {} else parseWrapFlags
    expectSym '('
    let a ← parseTValue
    expectSym ','
    let b ← parseTValue
    expectSym ')'
    let op : IBinOp := match k with | "add" => .add | "sub" => .sub | _ => .xor
    return .bin op flags a b
  | "getelementptr" =>
    let flags ← parseGepFlags
    let inRange ← if ← eatKw "inrange" then
        expectSym '('
        let lo ← parseInt
        expectSym ','
        let hi ← parseInt
        expectSym ')'
        pure (some (lo, hi))
      else pure none
    expectSym '('
    let ty ← parseType
    expectSym ','
    let base ← parseTValue
    let idx ← if ← eatSym ',' then sepByComma false parseTValue else pure []
    expectSym ')'
    return .gep flags inRange ty base idx
  | "extractelement" =>
    expectSym '('
    let v ← parseTValue
    expectSym ','
    let i ← parseTValue
    expectSym ')'
    return .extractelement v i
  | "insertelement" | "shufflevector" =>
    expectSym '('
    let a ← parseTValue
    expectSym ','
    let b ← parseTValue
    expectSym ','
    let c ← parseTValue
    expectSym ')'
    return if k == "insertelement" then .insertelement a b c else .shufflevector a b c
  | "ptrauth" => failPrev "ptrauth constants are not supported"
  | _ =>
    if constCastOps.contains k then
      expectSym '('
      let v ← parseTValue
      expectKw "to"
      let t ← parseType
      expectSym ')'
      return .cast (castOp? k).get! v t
    else if removedConstExprs.contains k then
      failPrev s!"{k} constexprs are no longer supported"
    else failPrev s!"expected a value, found '{k}'"

/-- `ty value`; a `metadata` operand is metadata. -/
partial def parseTValue : P TValue := do
  let ty ← parseType
  if ty matches .metadata then return ⟨ty, .md (← parseMetadata)⟩
  return ⟨ty, ← parseValue⟩

/-- Metadata (`LLParser::parseMetadata`). -/
partial def parseMetadata : P Md := do
  match ← peek with
  | .mvar "DIArgList" =>
    bump
    expectSym '('
    let vs ← listUntil ')' parseTValue
    return .node false "DIArgList" (vs.map fun v => ⟨none, .md (.value v)⟩)
  | .mvar k => bump; parseSpecialized false k
  | .exclaim => bump; parseMdTail false
  | .kw "distinct" =>
    bump
    match ← peek with
    | .mvar k => bump; parseSpecialized true k
    | .exclaim => bump; parseMdTail true
    | _ => expected "a metadata node after 'distinct'"
  | _ => return .value (← parseTValue)

/-- After `!`: a string, a tuple or a node reference. -/
partial def parseMdTail (distinct : Bool) : P Md := do
  match ← peek with
  | .str _ =>
    if distinct then fail "'distinct' is not allowed on a metadata string"
    return .str (← parseStrBytes).data
  | .sym '{' => bump; return .tuple distinct (← listUntil '}' parseMdElt)
  | .int n =>
    if distinct then fail "'distinct' is not allowed on a metadata reference"
    bump
    if n < 0 then fail "metadata reference must be non-negative"
    return .ref n.toNat
  | _ => expected "metadata after '!'"

/-- A tuple element: `null` or metadata. -/
partial def parseMdElt : P Md := do
  if ← eatKw "null" then return .null
  parseMetadata

/-- A specialized node `!Kind(field, …)`, after the kind. A named field appears at most once
(`LLParser::parseMDField`: "field … cannot be specified more than once"). -/
partial def parseSpecialized (distinct : Bool) (kind : String) : P Md := do
  expectSym '('
  let line ← curLine
  let fs ← listUntil ')' parseMdField
  let names := fs.filterMap (·.name)
  if let some n := names.find? fun n => (names.filter (· == n)).length > 1 then
    failAt line s!"field '{n}' cannot be specified more than once"
  return .node distinct kind fs

/-- A field `name: value` or a positional operand. -/
partial def parseMdField : P MdField := do
  match ← peek with
  | .label (.named n) => bump; return ⟨some n, ← parseMdFieldVal⟩
  | _ => return ⟨none, ← parseMdFieldVal⟩

partial def parseMdFieldVal : P MdFieldVal := do
  match ← peek with
  | .kw "null" => bump; return .md .null
  | .exclaim | .mvar _ | .kw "distinct" => return .md (← parseMetadata)
  | .str _ => return .str (← parseStrBytes).data
  | .sym '{' => bump; return .list (← listUntil '}' parseMdElt)
  | .int v => bump; return .int v
  | .kw _ =>
    if ← atType then return .md (.value (← parseTValue))
    let rec go (acc : Array String) : P (List String) := do
      match ← peek with
      | .kw s =>
        bump
        if ← eatSym '|' then go (acc.push s) else return (acc.push s).toList
      | .int v =>
        bump
        if ← eatSym '|' then go (acc.push (toString v)) else return (acc.push (toString v)).toList
      | _ => expected "a flag"
    return .ident (← go #[])
  | _ =>
    if ← atType then return .md (.value (← parseTValue))
    expected "a metadata field value"

end

end LLVM2Lean.Frontend.Parser
