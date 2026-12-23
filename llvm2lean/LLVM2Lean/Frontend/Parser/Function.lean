import Std.Data.HashSet
import LLVM2Lean.Frontend.Parser.Instructions

/-!
# Function headers and bodies (`LLParser::parseFunctionHeader`, `parseBasicBlock`)

Implicit numbering is resolved here, as `LLParser` does (`PerFunctionState`, `setInstName`,
`defineBB`): unnamed parameters, the unnamed entry block and unnamed non-`void` results take the
next free number of the function, and an explicit number must not be smaller than it
(`checkValueID`). A `void` instruction with a result name is an error, as in LLVM.
-/

namespace LLVM2Lean.Frontend.Parser

open Raw

/-- Linkage keywords (`parseOptionalLinkageAux`). -/
def linkage? : String → Option Linkage
  | "private" => some .private | "internal" => some .internal | "weak" => some .weak
  | "weak_odr" => some .weak_odr | "linkonce" => some .linkonce
  | "linkonce_odr" => some .linkonce_odr | "available_externally" => some .available_externally
  | "appending" => some .appending | "common" => some .common
  | "extern_weak" => some .extern_weak | "external" => some .external | _ => none

/-- `linkage? (dso_local|dso_preemptable)? visibility? dllstorage?` (`parseOptionalLinkage`),
then, for globals and aliases (`isGlobal`), `thread_local(model)? unnamed_addr?`; a function's
`unnamed_addr` follows its parameter list instead. -/
def parseSymbolPrefix (isGlobal : Bool) : P Symbol := do
  let linkage ← match ← peek with
    | .kw k => match linkage? k with
      | some l => bump; pure (some l)
      | none => pure none
    | _ => pure none
  let dsoLocal ← if ← eatKw "dso_local" then pure (some true)
    else if ← eatKw "dso_preemptable" then pure (some false) else pure none
  let visibility ← if ← eatKw "default" then pure (some Visibility.default)
    else if ← eatKw "hidden" then pure (some .hidden)
    else if ← eatKw "protected" then pure (some .protected) else pure none
  let dllStorage ← if ← eatKw "dllimport" then pure (some DLLStorage.dllimport)
    else if ← eatKw "dllexport" then pure (some .dllexport) else pure none
  let threadLocal ← if isGlobal && (← eatKw "thread_local") then
      if ← eatSym '(' then
        let m ← match ← next with
          | .kw "localdynamic" => pure ThreadLocal.localdynamic
          | .kw "initialexec" => pure .initialexec
          | .kw "localexec" => pure .localexec
          | _ => failPrev "expected localdynamic, initialexec or localexec"
        expectSym ')'
        pure (some m)
      else pure (some .generalDynamic)
    else pure none
  let unnamedAddr ← if !isGlobal then pure none
    else if ← eatKw "unnamed_addr" then pure (some UnnamedAddr.unnamed_addr)
    else if ← eatKw "local_unnamed_addr" then pure (some .local_unnamed_addr) else pure none
  return { linkage, dsoLocal, visibility, dllStorage, threadLocal, unnamedAddr }

/-- `unnamed_addr | local_unnamed_addr` after a function's argument list. -/
def parseOptUnnamedAddr : P (Option UnnamedAddr) := do
  if ← eatKw "unnamed_addr" then return some .unnamed_addr
  if ← eatKw "local_unnamed_addr" then return some .local_unnamed_addr
  return none

/-- One attachment `!kind node`, after the kind. -/
def parseAttachment (kind : String) : P (String × Md) := do
  return (kind, ← parseMetadata)

/-- Metadata attachments `!kind !node` (no separating commas), as before a declaration and after
a definition's header. Functions keep every attachment, repeated kinds included, as LLVM's
`GlobalObject::addMetadata` does. -/
partial def parseMdAttachments : P (List (String × Md)) := do
  let rec go (acc : Array (String × Md)) : P (List (String × Md)) := do
    match ← peek with
    | .mvar k => bump; go (acc.push (← parseAttachment k))
    | _ => return acc.toList
  go #[]

/-- Set an instruction attachment: a later attachment of the same kind replaces the earlier one
(`Instruction::setMetadata`, called per attachment by `LLParser::parseInstructionMetadata`), so
`load …, !range !0, !range !1` has `!range !1`. The result has one attachment per kind, in
first-written order. -/
def setAttachment (acc : Array (String × Md)) (a : String × Md) : Array (String × Md) :=
  match acc.findIdx? (·.1 == a.1) with
  | some i => acc.set! i a
  | none => acc.push a

/-- `, !kind !node` attachments after an instruction, one per kind (the last written). -/
partial def parseInstMd : P (List (String × Md)) := do
  let rec go (acc : Array (String × Md)) : P (List (String × Md)) := do
    if ← atCommaMd then
      bump
      match ← next with
      | .mvar k => go (setAttachment acc (← parseAttachment k))
      | _ => failPrev "expected metadata after comma"
    else return acc.toList
  go #[]

/-- `comdat` or `comdat($name)`. -/
def parseComdatRef : P ComdatRef := do
  expectKw "comdat"
  if ← eatSym '(' then
    let n ← match ← next with
      | .cvar s => pure s
      | _ => failPrev "expected comdat variable"
    expectSym ')'
    return .named n
  return .self

/-- The local namespace of a function being parsed: the next free value number and the names
already defined (parameters, instruction results and block labels share one namespace, as in
LLVM: `%a = …` and a block `a:` clash). -/
structure FnScope where
  nextId : Nat := 0
  defined : Std.HashSet Name := {}

/-- Define a local name in the scope, rejecting a redefinition (`LLParser`: "multiple definition
of local value named", "redefinition of argument", "unable to create block named"). -/
def FnScope.define (sc : FnScope) (n : Name) (what : String) (line : Nat) : P FnScope := do
  if sc.defined.contains n then
    failAt line s!"redefinition of {what} '%{n.describe}'"
  return { sc with defined := sc.defined.insert n }

/-- The number of the next unnamed value: an explicit number must not be below it
(`LLParser::checkValueID`). -/
def FnScope.number (sc : FnScope) (written : Option Nat) (what : String) (line : Nat) :
    P (Nat × FnScope) := do
  let n := written.getD sc.nextId
  if n < sc.nextId then
    failAt line s!"{what} expected to be numbered '%{sc.nextId}' or greater"
  return (n, { sc with nextId := n + 1 })

/-- The function header after `define`/`declare` (and, for `declare`, its leading metadata):
returns the function without body, and the local scope its parameters define. -/
partial def parseFunctionHeader (isDefine : Bool) : P (Function × FnScope) := do
  let sym ← parseSymbolPrefix false
  let cc ← parseCallConv
  let retAttrs ← parseParamAttrs .ret
  let retTy ← parseRetType
  let name ← parseGlobalName
  expectSym '('
  let rec params (acc : Array Param) (sc : FnScope) : P (List Param × Bool × FnScope) := do
    if ← eatSym ')' then return (acc.toList, false, sc)
    if !acc.isEmpty then expectSym ','
    if (← peek) == .dots then
      bump; expectSym ')'; return (acc.toList, true, sc)
    let ty ← parseType
    if ty matches .label then fail "invalid type for function argument"
    let attrs ← parseParamAttrs .param
    let line ← curLine
    match ← peek with
    | .lvar (.named s) =>
      bump
      params (acc.push { ty, attrs, name := some (.named s) })
        (← sc.define (.named s) "argument" line)
    | .lvar (.num n) =>
      bump
      let (n, sc) ← sc.number (some n) "argument" line
      params (acc.push { ty, attrs, name := some (.num n) }) (← sc.define (.num n) "argument" line)
    | _ =>
      -- Unnamed parameters of a definition receive the next number; declarations keep none.
      let (n, sc) ← sc.number none "argument" line
      let name := if isDefine then some (.num n) else none
      params (acc.push { ty, attrs, name }) (← sc.define (.num n) "argument" line)
  let (ps, varArgs, scope) ← params #[] {}
  let unnamedAddr ← parseOptUnnamedAddr
  let sym := if unnamedAddr.isSome then { sym with unnamedAddr } else sym
  let addrSpace ← parseOptAddrSpace
  let fnAttrs ← parseFnAttrs
  -- `align N` among the function attributes (inline or from a group, already resolved) is the
  -- function's alignment and wins over a trailing `align N` (`LLParser.cpp:7172-7176`, and
  -- `validateEndOfModule` for groups).
  let alignAttr := fnAttrs.findSome? fun | .align n => some n | _ => none
  let fnAttrs := fnAttrs.filter fun | .align _ => false | _ => true
  let section_ ← if ← eatKw "section" then pure (some (← parseStr)) else pure none
  let partition ← if ← eatKw "partition" then pure (some (← parseStr)) else pure none
  let comdat ← if ← isKw "comdat" then pure (some (← parseComdatRef)) else pure none
  let trailingAlign ← if ← eatKw "align" then pure (some (← parseAlignValue)) else pure none
  let align := alignAttr <|> trailingAlign
  let prefAlign ← if ← eatKw "prefalign" then
      expectSym '('
      let a ← parseAlignValue
      expectSym ')'
      pure (some a)
    else pure none
  let gc ← if ← eatKw "gc" then pure (some (← parseStr)) else pure none
  let pre ← if ← eatKw "prefix" then pure (some (← parseTValue)) else pure none
  let prologue ← if ← eatKw "prologue" then pure (some (← parseTValue)) else pure none
  let personality ← if ← eatKw "personality" then pure (some (← parseTValue)) else pure none
  let f : Function := { name, sym, cc, retAttrs, retTy, params := ps, varArgs, addrSpace, fnAttrs,
                        «section» := section_, partition, comdat, align, prefAlign, gc, pre,
                        prologue, personality }
  return (f, scope)

/-- A debug record `#dbg_kind(md, …)`, after the `#`. -/
def parseDbgRecord : P DbgRecord := do
  let kind ← match ← next with
    | .kw k =>
      if ["dbg_value", "dbg_declare", "dbg_assign", "dbg_label", "dbg_declare_value"].contains k
      then pure k else failPrev s!"expected debug record type, found '{k}'"
    | t => failPrev s!"expected debug record type, found {t.describe}"
  expectSym '('
  let args ← listUntil ')' parseMetadata
  -- The operand shape of `LLParser::parseDebugRecord`: `#dbg_label(label, loc)`;
  -- `#dbg_assign(val, var, expr, id, addr, addrexpr, loc)`; otherwise `(val, var, expr, loc)`.
  -- Every operand except the values (`val`, `addr`) is a metadata node.
  let (arity, values) := match kind with
    | "dbg_label" => (2, [])
    | "dbg_assign" => (7, [0, 4])
    | _ => (4, [0])
  if args.length != arity then
    fail s!"#{kind} expects {arity} operands, found {args.length}"
  for (a, i) in args.zipIdx do
    if !values.contains i && a matches .value _ then
      fail s!"operand {i + 1} of #{kind} must be a metadata node"
  return { kind, args }

/-- The result name of a statement, numbering unnamed non-`void` results and recording it in the
scope. -/
def resolveResult (written : Option Name) (isVoid : Bool) (sc : FnScope) (line : Nat) :
    P (Option Name × FnScope) := do
  if isVoid then
    if written.isSome then failAt line "instructions returning void cannot have a name"
    return (none, sc)
  let (n, sc) ← match written with
    -- `%"" = …` is unnamed (`setInstName` treats an empty name as absent).
    | some (.named "") => do let (n, sc) ← sc.number none "instruction" line; pure (.num n, sc)
    | some (.named s) => pure (Name.named s, sc)
    | some (.num n) => do let (n, sc) ← sc.number (some n) "instruction" line; pure (.num n, sc)
    | none => do let (n, sc) ← sc.number none "instruction" line; pure (.num n, sc)
  return (some n, ← sc.define n "local value" line)

/-- Debug records `#dbg_…(…)` before an instruction. -/
partial def parseDbgRecords (acc : Array DbgRecord := #[]) : P (List DbgRecord) := do
  if (← peek) == .hash then
    bump
    parseDbgRecords (acc.push (← parseDbgRecord))
  else return acc.toList

/-- The statements of a block up to and including its terminator. -/
partial def parseStmts (label : Name) (insts : Array (Stmt Inst)) (sc : FnScope) :
    P (Block × FnScope) := do
  let dbg ← parseDbgRecords
  let line ← curLine
  let written ← match ← peek with
    | .lvar n => bump; expectSym '='; pure (some n)
    | _ => pure none
  let opc ← match ← next with
    | .kw k => pure k
    | t => failAt line s!"expected instruction opcode, found {t.describe}"
  match ← parseOp opc with
  | .inst i =>
    let (result, sc) ← resolveResult written i.isVoid sc line
    let md ← parseInstMd
    parseStmts label (insts.push { result, op := i, md, dbg }) sc
  | .term t =>
    let (result, sc) ← resolveResult written t.isVoid sc line
    let md ← parseInstMd
    return ({ label, insts := insts.toList, term := { result, op := t, md, dbg } }, sc)

/-- The blocks of a function body, after `{`; consumes the closing `}`. -/
partial def parseBlocks (acc : Array Block) (sc : FnScope) : P (List Block) := do
  if ← eatSym '}' then
    if acc.isEmpty then fail "function body requires at least one basic block"
    return acc.toList
  if ← isKw "uselistorder" then fail "uselistorder directives are not supported"
  let line ← curLine
  let (label, sc) ← match ← peek with
    | .label (.named s) => bump; pure (Name.named s, sc)
    | .label (.num n) => do
      bump
      let (n, sc) ← sc.number (some n) "label" line
      pure (.num n, sc)
    | _ => do let (n, sc) ← sc.number none "label" line; pure (.num n, sc)
  let sc ← sc.define label "label" line
  let (b, sc) ← parseStmts label #[] sc
  parseBlocks (acc.push b) sc

/-- `define …` after the keyword. -/
def parseDefine : P Function := do
  let (f, scope) ← parseFunctionHeader true
  let md ← parseMdAttachments
  expectSym '{'
  modify fun s => { s with inVarArgsFn := f.varArgs }
  let body ← parseBlocks #[] scope
  return { f with md, body := some body }

/-- `declare …` after the keyword. -/
def parseDeclare : P Function := do
  let md ← parseMdAttachments
  let (f, _) ← parseFunctionHeader false
  return { f with md }

end LLVM2Lean.Frontend.Parser
