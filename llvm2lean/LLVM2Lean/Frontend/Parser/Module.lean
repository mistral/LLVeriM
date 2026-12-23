import Std.Data.HashMap
import Std.Data.HashSet
import LLVM2Lean.Frontend.Parser.Function

/-!
# Top-level entities (`LLParser::parseTopLevelEntities`)

`source_filename`, `target datalayout|triple`, `module asm`, named types, comdats, global
variables, aliases and ifuncs, function declarations and definitions, attribute groups, named and
numbered metadata. Any other top-level token is an error ("expected top-level entity").

Attribute groups are usually defined after their uses, so a first pass over the tokens collects
them (`collectGroups`) before the main pass resolves references.

Name checks `LLParser` makes are made here too: a global symbol, type, comdat or metadata node is
defined at most once; numbered globals are in increasing order; a referenced comdat is defined.
Undefined *values* and metadata references are the elaborator's (they need scopes).
-/

namespace LLVM2Lean.Frontend.Parser

open Raw

/-- The global variable after `@name = symbol-prefix` (`LLParser::parseGlobal`). An initializer
is absent exactly when the linkage is a declaration linkage (`external`, `extern_weak`). -/
partial def parseGlobalVar (name : Name) (sym : Symbol) : P GlobalVar := do
  let addrSpace ← parseOptAddrSpace
  let externallyInitialized ← eatKw "externally_initialized"
  let isConstant ← if ← eatKw "constant" then pure true
    else if ← eatKw "global" then pure false
    else expected "'global' or 'constant'"
  let ty ← parseType
  let isDecl := sym.linkage == some .external || sym.linkage == some .extern_weak
  let init ← if isDecl then pure none
    else if ty matches .metadata then pure (some (.md (← parseMetadata)))
    else pure (some (← parseValue))
  let mut g : GlobalVar := { name, sym, addrSpace, externallyInitialized, isConstant, ty, init }
  let mut md : Array (String × Md) := #[]
  while (← peek) == .sym ',' do
    bump
    match ← peek with
    | .kw "section" => bump; g := { g with «section» := some (← parseStr) }
    | .kw "partition" => bump; g := { g with partition := some (← parseStr) }
    | .kw "align" => bump; g := { g with align := some (← parseAlignValue) }
    | .kw "code_model" => bump; g := { g with codeModel := some (← parseStr) }
    | .kw "comdat" => g := { g with comdat := some (← parseComdatRef) }
    | .kw s =>
      if ["no_sanitize_address", "no_sanitize_hwaddress", "sanitize_memtag",
          "sanitize_address_dyninit"].contains s then
        bump; g := { g with sanitizer := g.sanitizer ++ [s] }
      else fail s!"unknown global variable property '{s}'"
    | .mvar k => bump; md := md.push (← parseAttachment k)
    | t => fail s!"unknown global variable property {t.describe}"
  let attrs ← parseFnAttrs
  return { g with md := md.toList, attrs }

/-- `alias`/`ifunc` after the symbol prefix (`LLParser::parseAliasOrIFunc`). -/
partial def parseAlias (name : Name) (sym : Symbol) (ifunc : Bool) : P Alias := do
  let ty ← parseType
  expectSym ','
  -- LLVM omits the aliasee type before `bitcast`, `getelementptr`, `addrspacecast`, `inttoptr`.
  let (aliaseeTy, aliasee) ← match ← peek with
    | .kw "bitcast" | .kw "getelementptr" | .kw "addrspacecast" | .kw "inttoptr" =>
      pure (none, ← parseValue)
    | _ =>
      let tv ← parseTValue
      pure (some tv.ty, tv.val)
  let mut a : Alias := { name, sym, ifunc, ty, aliaseeTy, aliasee }
  let mut md : Array (String × Md) := #[]
  while (← peek) == .sym ',' do
    bump
    match ← peek with
    | .kw "partition" => bump; a := { a with partition := some (← parseStr) }
    | .mvar k =>
      if !ifunc then fail "unknown alias property"
      bump; md := md.push (← parseAttachment k)
    | _ => fail s!"unknown alias or ifunc property {(← peek).describe}"
  return { a with md := md.toList }

def comdatKind? : String → Option ComdatKind
  | "any" => some .any | "exactmatch" => some .exactmatch | "largest" => some .largest
  | "nodeduplicate" => some .nodeduplicate | "samesize" => some .samesize | _ => none

/-- Whether a linkage is local (`private`, `internal`). -/
def Linkage.isLocal : Option Linkage → Bool
  | some .private | some .internal => true
  | _ => false

/-- The linkage checks `LLParser` makes on every symbol (`isValidVisibilityForLinkage`,
`isValidDLLStorageClassForLinkage`): a local symbol has default visibility and no DLL storage. -/
def checkSymbol (sym : Symbol) (line : Nat) : P Unit := do
  if Linkage.isLocal sym.linkage then
    if sym.visibility.any (· != .default) then
      failAt line "symbol with local linkage must have default visibility"
    if sym.dllStorage.isSome then
      failAt line "symbol with local linkage cannot have a DLL storage class"

/-- The module being built. Entities are accumulated in arrays (one append per entity), symbol
names in hash sets (one lookup per definition), and converted to `Raw.Module` once at the end, so
parsing is linear in the number of entities. -/
structure ModAcc where
  sourceFilename : Option String := none
  dataLayout : Option String := none
  triple : Option String := none
  asm : Array String := #[]
  types : Array (Name × TypeDef) := #[]
  typeNames : Std.HashSet Name := {}
  comdats : Array (String × ComdatKind) := #[]
  comdatNames : Std.HashSet String := {}
  globals : Array GlobalVar := #[]
  aliases : Array Alias := #[]
  functions : Array Function := #[]
  /-- Global symbols (variables, aliases, ifuncs, functions) share one namespace. -/
  symbols : Std.HashSet Name := {}
  /-- The next number of an unnamed global symbol (`@0`, `@1`, …): numbered globals, aliases and
  functions share one counter (`LLParser::NumberedVals`). -/
  nextGlobalId : Nat := 0
  /-- Comdats referenced by `comdat($c)` or implicitly by `comdat`, with the line of the first
  reference, for the undefined-comdat check. -/
  comdatRefs : Array (String × Nat) := #[]
  namedMd : Array (String × Array Md) := #[]
  namedMdIdx : Std.HashMap String Nat := {}
  mdNodes : Array (Nat × Md) := #[]
  mdIds : Std.HashSet Nat := {}

def ModAcc.finish (a : ModAcc) : Module :=
  { sourceFilename := a.sourceFilename, dataLayout := a.dataLayout, triple := a.triple,
    asm := a.asm.toList, types := a.types.toList, comdats := a.comdats.toList,
    globals := a.globals.toList, aliases := a.aliases.toList, functions := a.functions.toList,
    namedMd := a.namedMd.toList.map fun (n, es) => (n, es.toList), mdNodes := a.mdNodes.toList }

/-- The name a global definition takes: `@""` is syntactically named but semantically unnamed,
so it takes the next number, like an unnamed global (`LLParser::parseGlobal`,
`parseFunctionHeader`). -/
def ModAcc.symbolName (a : ModAcc) : Name → Name
  | .named "" => .num a.nextGlobalId
  | n => n

/-- Define a global symbol, rejecting a redefinition and a number out of order. -/
def ModAcc.defineSymbol (a : ModAcc) (n : Name) (what : String) (line : Nat) : P ModAcc := do
  let a ← match n with
    | .num k =>
      if k < a.nextGlobalId then
        failAt line s!"{what} expected to be numbered '@{a.nextGlobalId}' or greater"
      pure { a with nextGlobalId := k + 1 }
    | .named _ => pure a
  if a.symbols.contains n then failAt line s!"redefinition of global '@{n.describe}'"
  return { a with symbols := a.symbols.insert n }

/-- Record the comdat a symbol references (`comdat` alone names the symbol's own comdat). -/
def ModAcc.useComdat (a : ModAcc) (sym : Name) (c : Option ComdatRef) (line : Nat) : ModAcc :=
  match c with
  | some .self => match sym with
    | .named s => { a with comdatRefs := a.comdatRefs.push (s, line) }
    | .num _ => a
  | some (.named s) => { a with comdatRefs := a.comdatRefs.push (s, line) }
  | none => a

/-- A named or numbered global after its name. -/
def parseGlobalEntity (name : Name) (line : Nat) (a : ModAcc) : P ModAcc := do
  let name := a.symbolName name
  expectSym '='
  let sym ← parseSymbolPrefix true
  checkSymbol sym line
  if ← isKw "alias" <||> isKw "ifunc" then
    let ifunc ← eatKw "ifunc"
    if !ifunc then expectKw "alias"
    let valid := match sym.linkage with
      | some .appending | some .common | some .extern_weak => false
      | _ => true
    if !ifunc && !valid then failAt line "invalid linkage type for alias"
    let al ← parseAlias name sym ifunc
    let a ← a.defineSymbol name (if ifunc then "ifunc" else "alias") line
    return { a with aliases := a.aliases.push al }
  let g ← parseGlobalVar name sym
  let a ← a.defineSymbol name "global" line
  return { (a.useComdat name g.comdat line) with globals := a.globals.push g }

/-- A function declaration or definition, after `declare`/`define`: the linkage checks of
`LLParser::parseFunctionHeader`, then the symbol. -/
def addFunction (f : Function) (line : Nat) (a : ModAcc) : P ModAcc := do
  let f := { f with name := a.symbolName f.name }
  checkSymbol f.sym line
  match f.body, f.sym.linkage with
  | some _, some .extern_weak => failAt line "invalid linkage for function definition"
  | none, some l =>
    if l != .external && l != .extern_weak then
      failAt line "invalid linkage for function declaration"
  | _, some .appending | _, some .common => failAt line "invalid function linkage type"
  | _, _ => pure ()
  let a ← a.defineSymbol f.name "function" line
  return { (a.useComdat f.name f.comdat line) with functions := a.functions.push f }

/-- The pre-pass: parse every `attributes #N = { … }` definition. A redefinition replaces the
group (LLVM's `parseUnnamedAttrGrp` clears the group's builder and refills it). -/
partial def collectGroups : P Unit := do
  match ← peek with
  | .eof => return
  | .kw "attributes" =>
    if (← peekN 1) matches .attrGrp _ then
      let line ← curLine
      bump
      let n ← match ← next with | .attrGrp n => pure n | _ => pure 0
      expectSym '='
      expectSym '{'
      let as ← parseGroupBody
      if as.isEmpty then failAt line "attribute group has no attributes"
      modify fun s => { s with groups := s.groups.insert n as }
    else bump
    collectGroups
  | _ => bump; collectGroups

/-- Skip `attributes #N = { … }` (already collected by `collectGroups`). -/
def skipGroup : P Unit := do
  match ← next with
  | .attrGrp _ => pure ()
  | _ => expected "an attribute group id"
  expectSym '='
  expectSym '{'
  let _ ← parseGroupBody

/-- An element of a named metadata list: `!N`, or an inline `!DIExpression(…)`
(`LLParser::parseNamedMetadata`). -/
def parseNamedMdElt : P Md := do
  match ← peek with
  | .mvar "DIExpression" => bump; parseSpecialized false "DIExpression"
  | .mvar "DIArgList" => fail "found DIArgList outside of function"
  | .exclaim =>
    bump
    match ← next with
    | .int n => if n ≥ 0 then pure (Md.ref n.toNat) else failPrev "expected metadata node id"
    | _ => failPrev "expected metadata node id"
  | _ => expected "'!'"

/-- Top-level entities, until the end of the file. `line` is the line of the entity's first
token, used for errors about the entity as a whole. -/
partial def parseTop (a : ModAcc) : P ModAcc := do
  let line ← curLine
  match ← next with
  | .eof => return a
  | .kw "source_filename" =>
    expectSym '='
    parseTop { a with sourceFilename := some (← parseStr) }
  | .kw "target" =>
    match ← next with
    | .kw "datalayout" => expectSym '='; parseTop { a with dataLayout := some (← parseStr) }
    | .kw "triple" => expectSym '='; parseTop { a with triple := some (← parseStr) }
    | _ => failPrev "unknown target property"
  | .kw "module" =>
    expectKw "asm"
    parseTop { a with asm := a.asm.push (← parseStr) }
  | .kw "define" => parseTop (← addFunction (← parseDefine) line a)
  | .kw "declare" => parseTop (← addFunction (← parseDeclare) line a)
  | .kw "attributes" => skipGroup; parseTop a
  | .kw "uselistorder" | .kw "uselistorder_bb" =>
    failAt line "uselistorder directives are not supported"
  | .lvar n =>
    expectSym '='
    expectKw "type"
    let d ← if ← eatKw "opaque" then pure TypeDef.opaque else pure (.ty (← parseType))
    if a.typeNames.contains n then failAt line "redefinition of type"
    parseTop { a with types := a.types.push (n, d), typeNames := a.typeNames.insert n }
  | .gvar n => parseTop (← parseGlobalEntity n line a)
  | .cvar c =>
    expectSym '='
    expectKw "comdat"
    let k ← match ← next with
      | .kw s => match comdatKind? s with
        | some k => pure k
        | none => failPrev s!"unknown selection kind '{s}'"
      | _ => failPrev "unknown selection kind"
    if a.comdatNames.contains c then failAt line s!"redefinition of comdat '${c}'"
    parseTop { a with comdats := a.comdats.push (c, k), comdatNames := a.comdatNames.insert c }
  | .mvar name =>
    expectSym '='
    unless (← next) == .exclaim do failPrev "Expected '!' here"
    expectSym '{'
    let elts ← listUntil '}' parseNamedMdElt
    -- A repeated named metadata appends to the first (`Module::getOrInsertNamedMetadata`).
    match a.namedMdIdx.get? name with
    | some i =>
      parseTop { a with namedMd := a.namedMd.modify i fun (n, es) => (n, es ++ elts.toArray) }
    | none =>
      parseTop { a with namedMd := a.namedMd.push (name, elts.toArray),
                        namedMdIdx := a.namedMdIdx.insert name a.namedMd.size }
  | .exclaim =>
    let id ← parseNat
    expectSym '='
    let distinct ← eatKw "distinct"
    -- Only a tuple or a specialized node may be defined (`LLParser::parseStandaloneMetadata`).
    let node ← match ← peek with
      | .mvar k => bump; parseSpecialized distinct k
      | .exclaim =>
        bump
        unless ← eatSym '{' do expected "'{' after '!'"
        pure (.tuple distinct (← listUntil '}' parseMdElt))
      | _ => expected "a metadata node"
    if a.mdIds.contains id then failAt line "Metadata id is already used"
    parseTop { a with mdNodes := a.mdNodes.push (id, node), mdIds := a.mdIds.insert id }
  | t => failAt line s!"expected top-level entity, found {t.describe}"

/-- The checks LLVM makes once the whole module is read (`LLParser::validateEndOfModule`) that are
about names only: every comdat referenced is defined. -/
def checkEndOfModule (a : ModAcc) : P Unit := do
  for (c, line) in a.comdatRefs do
    if !a.comdatNames.contains c then failAt line s!"use of undefined comdat '${c}'"

/-- The whole module. -/
def parseModuleP : P Module := do
  collectGroups
  modify fun s => { s with pos := 0 }
  let a ← parseTop {}
  checkEndOfModule a
  return a.finish

end LLVM2Lean.Frontend.Parser

namespace LLVM2Lean.Frontend

/-- Parse a textual LLVM module given as bytes (string constants may hold any byte). Errors are
reported as `line N: message`. -/
def parseModuleBytes (src : ByteArray) : Except String Raw.Module := do
  Parser.runP Parser.parseModuleP (← lexBytes src)

/-- Parse a textual LLVM module. Errors are reported as `line N: message`. -/
def parseModule (src : String) : Except String Raw.Module :=
  parseModuleBytes src.toUTF8

end LLVM2Lean.Frontend
