import Std.Data.HashMap
import LLVM2Lean.Frontend.Strip
import LLVM2Lean.Frontend.Elab.Types
import LLVM2Lean.IR.Syntax.AliasMd

/-!
# The alias table of a module: reading the metadata `strip` removes

(docs: metadata, "Alias metadata")

The elaborator records, for each statement it emits, the alias attachments of the source
statement at its IR position (`Elab.elabFuncAA`); this module turns them into the module's
`IR.AATable`, and checks the metadata as LLVM's verifier does.

**Verification (`verifyAliasMd`).** A module whose alias metadata LLVM's verifier rejects is
invalid IR, as a malformed `!range` is (`Frontend/Metadata.lean`): every `!tbaa` attachment
(`TBAAVerifier::visitTBAAMetadata`, `Verifier.cpp:7964-8070` at `llvmorg-23.1.6`, on the
instructions it allows, `:7968-7972`), every operand of `!llvm.errno.tbaa` (`:1820-1829`), every
`!alias.scope` and `!noalias` list (`visitAliasScopeListMetadata`, `:5494-5524`), every
`!llvm.access.group` (`visitAccessGroupMetadata`, `:5526-5540`) and the scope list of each
`llvm.experimental.noalias.scope.decl` (`:7586-7600`), on every statement, reachable or not. Before
the check, a `!tbaa` attachment in the scalar format is upgraded as `LLParser` does
(`UpgradeTBAANode`, `AutoUpgrade.cpp:5974-5998`, called at `LLParser.cpp:458-467`): a 3-operand
node `{name, parent, flag}` becomes the tag `{S, S, 0, flag}` with the scalar type
`S = {name, parent}`, any other one `N` the tag `{N, N, 0}`.

**Node identity.** LLVM uniques metadata: two tuples that are not `distinct` and have the same
operands are one node, wherever and however often they are written (`MDTuple::get`); a `distinct`
node is its own. The relation compares type nodes by that identity (`canonKey`), not by number, so
`!6 = !{!"int", !7}` and `!9 = !{!"int", !7}` are one type, and the scalar type an upgrade builds
is the node it equals.

**The relation (`tagRel`).** LangRef's `ImmediateParent` (`LangRef c46feed:7582-7600`): a scalar
type (two operands, or three with a zero third) at offset 0 has its parent at offset 0, and none
at another offset; a struct type at offset `o` has the field at `o` at the offset relative to it.
Fields may share an offset (`:7665-7666`): each is a choice, and `parentPaths` follows every one,
giving the `(node, offset)` points of each path and the root it ends in, or no root where the
relation is undefined (a scalar at a non-zero offset, an offset before the first field, a malformed
node). A tag's readings are its paths that pass through `(AccessTy, 0)` (`tagWalk`): the tag
describes an access of its access type. A reading of a pair is one for each tag; under it the tags
alias when the roots differ (`:7541-7544`) or one tag's `(BaseTy, Offset)` is a point of the
other's path, are noalias otherwise, and are open where a path is undefined. The pair is `noalias` when every reading says
noalias, `alias` when every reading says alias, `undecided` otherwise. Choosing per walk, rather
than once for the whole tree, adds readings: it can turn a pair `undecided`, never `noalias`.

**What a statement records (`stmtMd`).** Its access tag; the constant flag; whether it is a call
(any call, `atomicrmw` and `cmpxchg`, not `load` or `store`); and the kinds the judgement does not
decide yet (`IR.AAKind`):
* `constTag` for a tag with the constant flag; `callTag` for a tag on a call other than
  `llvm.memcpy`, `llvm.memcpy.inline`, `llvm.memmove` and `llvm.memset`, whose accesses are the
  copy's;
* `tbaaStruct gaps` for `!tbaa.struct`: on a copy (`llvm.memcpy`, `llvm.memcpy.inline`,
  `llvm.memmove`), `gaps` unless the triples cover it, whose length is a constant; elsewhere,
  where LangRef gives it no meaning (`LangRef c46feed:7680-7708` describes copies), without gaps;
* `scoped` for `!alias.scope` or `!noalias`, only when the module carries both kinds: otherwise no
  two statements are in different collections (`LangRef c46feed:7712-7720`);
* `accessGroup` for `!llvm.access.group` naming a group that some `llvm.loop.parallel_accesses`
  lists, in the numbered tuples and inline `!llvm.loop` attachments, where `strip` removes them.

Only statements that may access memory are recorded (`IR.Module.accessAt`): an attachment on
another instruction makes no access, so no pair. `!llvm.errno.tbaa` is inert (it names the type of
`errno`, which the semantics does not model) and is only checked.
-/

namespace LLVM2Lean.Frontend.Elab

open Raw (Md MdIndex)

/-! ## Node identity -/

/-- The identity of a metadata operand as LLVM uniques it: a node by its canonical number, a
string or a constant by its value. -/
inductive CKey where
  | leaf (s : String)
  | node (id : Nat)
  deriving BEq, Inhabited

def CKey.text : CKey → String
  | .leaf s => s
  | .node i => s!"#{i}"

/-- The canonical numbers given so far: by node number, and by the key of a uniqued tuple. -/
structure Canon where
  byNum : Std.HashMap Nat Nat := {}
  byKey : Std.HashMap String Nat := {}
  next : Nat := 0

/-- Elaboration with the canonical numbers as state. -/
abbrev AM := StateT Canon M

def Canon.intern (k : String) : AM Nat := do
  let s ← get
  match s.byKey.get? k with
  | some i => pure i
  | none =>
    set { s with byKey := s.byKey.insert k s.next, next := s.next + 1 }
    pure s.next

def Canon.fresh : AM Nat := modifyGet fun s => (s.next, { s with next := s.next + 1 })

/-- **The key of a metadata operand** (`CKey`), `none` on a cycle through tuples that are not
`distinct` (LLVM's identity is then its own, which the keys do not compute) or past `fuel`. A
numbered `distinct` node is keyed by its number, a numbered tuple by its operands' keys; a
`distinct` node written inline, and a specialized node, are each their own. -/
def canonKey (ix : MdIndex) : Nat → List Nat → Md → AM (Option CKey)
  | 0, _, _ => pure none
  | fuel + 1, stack, md => do
    match md with
    | .ref n =>
      if stack.contains n then return none
      if let some i := (← get).byNum.get? n then return some (.node i)
      let some body := ix.nodes.get? n | return some (.leaf s!"?{n}")
      let r ← match body with
        | .tuple false _ => canonKey ix fuel (n :: stack) body
        | _ => do
          let i ← Canon.intern s!"D{n}"
          pure (some (CKey.node i))
      if let some (.node i) := r then
        modify fun s => { s with byNum := s.byNum.insert n i }
      return r
    | .tuple false es => do
      let ks ← es.mapM (canonKey ix fuel stack)
      if ks.any (·.isNone) then return none
      let i ← Canon.intern ("T[" ++ ",".intercalate (ks.filterMap (·.map CKey.text)) ++ "]")
      return some (.node i)
    | .tuple true _ | .node .. => return some (.node (← Canon.fresh))
    | .str b => return some (.leaf s!"S{b.toList}")
    | .value v => return some (.leaf s!"V{reprStr v}")
    | .null => return some (.leaf "N")

/-- The canonical number of a node operand; `none` for a cycle or an operand that is not a node. -/
def nodeId (ix : MdIndex) (md : Md) : AM (Option Nat) := do
  match ← canonKey ix (ix.nodes.size + 256) [] md with
  | some (.node i) => pure (some i)
  | _ => pure none

/-! ## Operands -/

/-- An operand that is a node (`isa<MDNode>`): a numbered node, or a tuple or specialized node
written inline. -/
def isNodeOp (ix : MdIndex) : Md → Bool
  | .ref n => ix.nodes.contains n
  | .tuple .. | .node .. => true
  | _ => false

def isStrOp : Md → Bool
  | .str _ => true
  | _ => false

/-- The value of an integer constant operand, with its width. -/
def intOp? (md : Md) : Option (Nat × Nat) := md.intConst?

/-- The operands of a node that is a tuple. -/
def opsOf (ix : MdIndex) (md : Md) : Option (List Md) := ix.tuple? md

/-! ## TBAA type nodes, as LLVM's verifier reads them -/

/-- `IsRootTBAANode`: fewer than two operands. -/
def isRootNode (ix : MdIndex) (md : Md) : Bool :=
  match opsOf ix md with
  | some es => es.length < 2
  | none => false

/-- `IsScalarTBAANodeImpl` (`Verifier.cpp:7878-7895`): two operands, or three with a zero third;
a string name; a parent node, not seen before on the chain, that is a root or a scalar. -/
def isScalarAux (ix : MdIndex) : Nat → List Nat → Md → AM Bool
  | 0, _, _ => pure false
  | fuel + 1, visited, md => do
    let some es := opsOf ix md | return false
    match es with
    | [name, parent] | [name, parent, _] =>
      unless isStrOp name do return false
      if let [_, _, z] := es then
        unless (intOp? z).any (·.2 == 0) do return false
      unless isNodeOp ix parent do return false
      let some pid ← nodeId ix parent | return false
      if visited.contains pid then return false
      if isRootNode ix parent then return true
      isScalarAux ix fuel (pid :: visited) parent
    | _ => return false

def isScalar (ix : MdIndex) (md : Md) : AM Bool := isScalarAux ix (ix.nodes.size + 256) [] md

/-- `isNewFormatTBAATypeNode`: at least three operands, the first a node. -/
def isNewFormat (ix : MdIndex) (md : Md) : Bool :=
  match opsOf ix md with
  | some (e :: _ :: _ :: _) => isNodeOp ix e
  | _ => false

/-- The fields of a type node in its format: (type, offset) pairs. -/
def fieldIdxs (isNew : Bool) (n : Nat) : List Nat :=
  if isNew then List.range' 3 ((n - 3) / 3) 3 else List.range' 1 ((n - 1) / 2) 2

def unsupportedNode : String :=
  "unsupported !tbaa type node that is not a metadata tuple"

/-- `verifyTBAABaseNodeImpl` (`Verifier.cpp:7763-7875`): `some w` for a valid base node, `w` the
width of its offsets (`some 0` for a scalar, `none` for a struct without fields), `none` for a
two-operand node that is not a scalar, which the verifier treats as invalid without reporting an
error; every reported error throws, with the verifier's message. -/
def verifyBaseNode (ix : MdIndex) (base : Md) (isNew : Bool) : AM (Option (Option Nat)) := do
  let some es := opsOf ix base | throw unsupportedNode
  if es.length < 2 then throw "Base nodes must have at least two operands"
  if es.length == 2 then
    return if ← isScalar ix base then some (some 0) else none
  if isNew then
    if es.length % 3 != 0 then
      throw "Access tag nodes must have the number of operands that is a multiple of 3!"
  else if es.length % 2 != 1 then
    throw "Struct tag nodes must have an odd number of operands!"
  if isNew && (intOp? es[1]!).isNone then throw "Type size nodes must be constants!"
  if !isNew && !isStrOp es[0]! then throw "Struct tag nodes have a string as their first operand"
  let mut prev : Option Nat := none
  let mut bw : Option Nat := none
  for k in fieldIdxs isNew es.length do
    unless isNodeOp ix es[k]! do throw "Incorrect field entry in struct type node!"
    let some (w, v) := intOp? es[k + 1]! | throw "Offset entries must be constants!"
    match bw with
    | some b => if b != w then throw "Bitwidth between the offsets and struct type entries must match"
    | none => bw := some w
    if let some p := prev then
      if v < p then throw "Offsets must be increasing!"
    prev := some v
    if isNew && (intOp? es[k + 2]!).isNone then throw "Member size entries must be constants!"
  return some bw

/-- `getFieldNodeFromTBAABaseNode` (`Verifier.cpp:7915-7953`): the field LLVM takes at `off` (the
last of those at the greatest offset not above it) and the offset within it, in `w` bits; a
scalar's parent. -/
def llvmField (ix : MdIndex) (base : Md) (off w : Nat) (isNew : Bool) : M (Md × Nat) := do
  let some es := opsOf ix base | throw unsupportedNode
  if let [_, parent] := es then return (parent, off)
  let fields := (fieldIdxs isNew es.length).map fun k => (es[k]!, ((intOp? es[k + 1]!).map (·.2)).getD 0)
  let sub (a b : Nat) : Nat := (a + 2 ^ w - b % 2 ^ w) % 2 ^ w
  match fields.findIdx? (·.2 > off) with
  | some 0 => throw "Could not find TBAA parent in struct type node"
  | some j => let (t, o) := fields[j - 1]!; return (t, sub off o)
  | none =>
    -- No field: the operands before the fields (`LastIdx` is the first operand), as LLVM reads.
    let last := es.length - (if isNew then 3 else 2)
    return (es[last]!, sub off (((intOp? es[last + 1]!).map (·.2)).getD 0))

/-- A `!tbaa` access tag as decoded: its base and access types, its offset, its constant flag,
and whether LangRef gives it a meaning (`defined`: the old format, a walk LLVM completes, and a
two-operand scalar base only when it is the access type). -/
structure TagInfo where
  base : Md
  access : Md
  offset : Nat
  const : Bool
  defined : Bool

/-- `UpgradeTBAANode` (`AutoUpgrade.cpp:5974-5998`): a tag in the scalar format as LLVM reads it. -/
def upgradeTag (ix : MdIndex) (md : Md) (es : List Md) : List Md :=
  let zero : Md := .value ⟨.int 64, .int 0⟩
  match es with
  | [] => es
  | e :: _ =>
    if isNodeOp ix e && es.length ≥ 3 then es
    else match es with
      | [a, b, c] => let s : Md := .tuple false [a, b]; [s, s, zero, c]
      | _ => [md, md, zero]

/-- **A `!tbaa` access tag, checked as LLVM's verifier checks it** (`visitTBAAMetadata`,
`Verifier.cpp:7964-8070`), after the scalar-format upgrade of `LLParser` when `upgrade` (an
instruction's attachment; the operands of `!llvm.errno.tbaa` are not upgraded). -/
def verifyTag (ix : MdIndex) (md : Md) (upgrade : Bool) : AM TagInfo := do
  let some es0 := opsOf ix md | throw "unsupported !tbaa attachment that is not a metadata tuple"
  let es := if upgrade then upgradeTag ix md es0 else es0
  if es.isEmpty then throw "TBAA metadata cannot have 0 operands"
  unless isNodeOp ix es[0]! && es.length ≥ 3 do
    throw "Old-style TBAA is no longer allowed, use struct-path TBAA instead"
  let base := es[0]!
  let access := es[1]!
  let isNew := isNodeOp ix access && isNewFormat ix access
  if isNew then
    unless es.length == 4 || es.length == 5 do
      throw "Access tag metadata must have either 4 or 5 operands"
  else unless es.length < 5 do throw "Struct tag metadata must have either 3 or 4 operands"
  if isNew && (intOp? es[3]!).isNone then throw "Access size field must be a constant"
  let flagNo := if isNew then 4 else 3
  let mut const := false
  if es.length == flagNo + 1 then
    let some (_, v) := intOp? es[flagNo]!
      | throw "Immutability tag on struct tag metadata must be a constant"
    unless v == 0 || v == 1 do
      throw "Immutability part of the struct tag metadata must be either 0 or 1"
    const := v == 1
  unless isNodeOp ix base && isNodeOp ix access do
    throw "Malformed struct tag metadata: base and access-type should be non-null and point to \
      Metadata nodes"
  if !isNew then
    unless ← isScalar ix access do throw "Access type node must be a valid scalar type"
  let some (ow, off0) := intOp? es[2]! | throw "Offset must be constant integer"
  let some accId ← nodeId ix access
    | return { base, access, offset := off0, const, defined := false }
  let mut b := base
  let mut off := off0
  let mut path : List Nat := []
  let mut seen := false
  let mut done := false
  for _ in [0:ix.nodes.size + 4096] do
    if isRootNode ix b then
      done := true
      break
    let some bid ← nodeId ix b | break
    if path.contains bid then throw "Cycle detected in struct path"
    path := bid :: path
    let some bw ← verifyBaseNode ix b isNew | break
    seen := seen || bid == accId
    if (← isScalar ix b) || bid == accId then
      unless off == 0 do throw "Offset not zero at the point of scalar access"
    unless bw == some ow || (bw == some 0 && off == 0) || (isNew && bw == none) do
      throw "Access bit-width not the same as description bit-width"
    if isNew && seen then
      done := true
      break
    let (b', off') ← llvmField ix b off ow isNew
    b := b'
    off := off'
  -- `done` is false where the verifier stops without an error (an invalid base it does not
  -- report) or the walk is cut: no walk, no meaning.
  if done then
    unless seen do throw "Did not see access type in access path!"
  -- LangRef: a scalar base "must" be the access type (`LangRef c46feed:7578-7580`). A node of
  -- three operands with a zero third is also a struct with one field at offset 0, which Clang
  -- writes for such structs (`!{!"_ZTS3Err", !6, i64 0}`); both readings walk alike from offset 0,
  -- so only a two-operand base is held to it.
  let scalarBase := (opsOf ix base).any (·.length == 2) && (← isScalar ix base)
  let sameScalar := !scalarBase || (← nodeId ix base) == some accId
  return { base, access, offset := off0, const, defined := done && !isNew && sameScalar }

/-! ## The relation of two tags (LangRef `ImmediateParent`) -/

/-- A path of `ImmediateParent` from a tag's `(BaseTy, Offset)`: its points (canonical node,
offset) and the root it ends in, or `none` where the relation is undefined (the points up to there
kept). -/
abbrev Path := List (Nat × Nat) × Option Nat

/-- More choices than this, or a walk past its fuel: the tag is `unknown`. -/
def pathCap : Nat := 64

/-- The fields of an old-format struct type node, when it is well formed: odd length, a string
name, (node, constant) pairs with non-decreasing offsets. -/
def structFields (ix : MdIndex) (es : List Md) : Option (List (Md × Nat)) := do
  guard (es.length ≥ 3 && es.length % 2 == 1)
  guard (isStrOp es[0]!)
  let fs ← (fieldIdxs false es.length).mapM fun k => do
    guard (isNodeOp ix es[k]!)
    let (_, v) ← intOp? es[k + 1]!
    pure (es[k]!, v)
  guard ((fs.zip (fs.drop 1)).all fun (a, b) => a.2 ≤ b.2)
  pure fs

/-- **The `ImmediateParent` paths from `(b, off)`**, one per choice of field at an offset several
fields share (module docstring); `none` past `fuel` or `pathCap` paths. -/
def parentPaths (ix : MdIndex) : Nat → List Nat → Md → Nat → AM (Option (List Path))
  | 0, _, _, _ => pure none
  | fuel + 1, visited, b, off => do
    let some bid ← nodeId ix b | return some [([], none)]
    let some es := opsOf ix b | return some [([], none)]
    if es.length < 2 then return some [([(bid, off)], some bid)]
    if visited.contains bid then return some [([], none)]
    let ext (ps : List Path) : List Path := ps.map fun (pts, r) => ((bid, off) :: pts, r)
    if ← isScalar ix b then
      if off != 0 then return some [([(bid, off)], none)]
      return (← parentPaths ix fuel (bid :: visited) es[1]! 0).map ext
    let some fields := structFields ix es | return some [([(bid, off)], none)]
    let below := fields.filter (·.2 ≤ off)
    let some (_, o) := below.getLast? | return some [([(bid, off)], none)]
    let mut out : List Path := []
    for (t, _) in below.filter (·.2 == o) do
      let some ps ← parentPaths ix fuel (bid :: visited) t (off - o) | return none
      out := out ++ ext ps
      if out.length > pathCap then return none
    return some out

/-- A tag as the relation reads it: its start point and its readings; `none` when it is
`unknown`. -/
abbrev TagWalk := Option ((Nat × Nat) × List Path)

/-- **A tag's readings**: the paths from its `(BaseTy, Offset)` that pass through its access type
at offset 0. The tag describes "a memory access (load or store) of a value of type `AccessTy`
contained in the struct type `BaseTy` at offset `Offset`" (`LangRef c46feed:7574-7576`), so a
choice of field that never reaches `AccessTy` describes another access; LLVM's verifier requires
the access type on its walk (`Verifier.cpp:8068`). A tag without such a path is `unknown`. -/
def tagWalk (ix : MdIndex) (t : TagInfo) : AM TagWalk := do
  unless t.defined do return none
  let some bid ← nodeId ix t.base | return none
  let some aid ← nodeId ix t.access | return none
  let some ps ← parentPaths ix (ix.nodes.size + 4096) [] t.base t.offset | return none
  let ps := ps.filter (·.1.contains (aid, 0))
  if ps.isEmpty then return none
  return some ((bid, t.offset), ps)

/-- The reading of one choice for each tag: `some true` noalias, `some false` alias, `none`
open. -/
def pathReading (s1 s2 : Nat × Nat) : Path → Path → Option Bool
  | (pts1, some r1), (pts2, some r2) =>
    if r1 != r2 then some false
    else some !(pts2.contains s1 || pts1.contains s2)
  | _, _ => none

/-- **The relation of two tags**: `noalias` when every reading says noalias, `alias` when every
reading says alias, `undecided` otherwise. -/
def tagRel : TagWalk → TagWalk → IR.TagRel
  | some (s1, ps1), some (s2, ps2) =>
    let rs := ps1.flatMap fun p1 => ps2.map fun p2 => pathReading s1 s2 p1 p2
    if rs.all (· == some true) then .noalias
    else if rs.all (· == some false) then .alias
    else .undecided
  | _, _ => .undecided

/-! ## Scopes and access groups, as LLVM's verifier reads them -/

/-- `visitAliasScopeMetadata` (`Verifier.cpp:5494-5516`). A domain has one operand or two, the
second a string (`:5507-5515`), so the domain LangRef describes with an `i1` operand that declares
its scopes disjoint (`LangRef c46feed:7745-7751`, `!{!0, i1 true, !"disjoint domain"}` at `:7801`)
is invalid IR, as LLVM 23.1.6's verifier finds it. -/
def verifyScope (ix : MdIndex) (md : Md) : M Unit := do
  let some es := opsOf ix md | throw "scope list must consist of MDNodes"
  unless es.length == 2 || es.length == 3 do throw "scope must have two or three operands"
  let selfRef := match md, es[0]! with
    | .ref n, .ref k => n == k
    | _, _ => false
  unless selfRef || isStrOp es[0]! do throw "first scope operand must be self-referential or string"
  if es.length == 3 && !isStrOp es[2]! then throw "third scope operand must be string (if used)"
  let dom := es[1]!
  unless isNodeOp ix dom do throw "second scope operand must be MDNode"
  let some ds := opsOf ix dom | throw "unsupported scope domain that is not a metadata tuple"
  unless ds.length == 1 || ds.length == 2 do throw "domain must have one or two operands"
  let domSelf := match dom, ds[0]! with
    | .ref n, .ref k => n == k
    | _, _ => false
  unless domSelf || isStrOp ds[0]! do
    throw "first domain operand must be self-referential or string"
  if ds.length == 2 && !isStrOp ds[1]! then
    throw "second domain operand must be string (if used)"

/-- `visitAliasScopeListMetadata` (`Verifier.cpp:5518-5524`). -/
def verifyScopeList (ix : MdIndex) (md : Md) : M Unit := do
  let some es := opsOf ix md | throw "unsupported !alias.scope or !noalias that is not a metadata tuple"
  for e in es do
    unless isNodeOp ix e do throw "scope list must consist of MDNodes"
    verifyScope ix e

/-- An access group: a `distinct` node without operands (`IsValidAccessScope`). -/
def isAccessGroup (ix : MdIndex) (md : Md) : Bool :=
  match md with
  | .ref n => match ix.nodes.get? n with
    | some (.tuple true []) => true
    | _ => false
  | .tuple true [] => true
  | _ => false

/-- `visitAccessGroupMetadata` (`Verifier.cpp:5526-5540`): a group, or a list of groups; the
groups it names. -/
def verifyAccessGroups (ix : MdIndex) (md : Md) : M (List Md) := do
  if isAccessGroup ix md then return [md]
  let some es := opsOf ix md | throw "unsupported !llvm.access.group that is not a metadata tuple"
  for e in es do
    unless isNodeOp ix e do throw "Access scope list must consist of MDNodes"
    unless isAccessGroup ix e do throw "Access scope list contains invalid access scope"
  return es

/-! ## Verification of a module's alias metadata -/

/-- The instructions that may carry `!tbaa` (`Verifier.cpp:7968-7972`). -/
def tbaaInstOk : Raw.Inst → Bool
  | .load .. | .store .. | .call .. | .vaArg .. | .atomicrmw .. | .cmpxchg .. => true
  | _ => false

/-- The scope list of an `llvm.experimental.noalias.scope.decl` call (`Verifier.cpp:7586-7600`). -/
def verifyScopeDecl (ix : MdIndex) (c : Raw.Call) : M Unit := do
  let isDecl := match c.callee with
    | .global (.named n) => n == "llvm.experimental.noalias.scope.decl"
    | _ => false
  unless isDecl do return
  let some a := c.args[0]?
    | throw "llvm.experimental.noalias.scope.decl must have a MetadataAsValue argument"
  let .md md := a.val
    | throw "llvm.experimental.noalias.scope.decl must have a MetadataAsValue argument"
  unless isNodeOp ix md do throw "!id.scope.list must point to an MDNode"
  let some es := opsOf ix md | throw "unsupported !id.scope.list that is not a metadata tuple"
  unless es.length == 1 do throw "!id.scope.list must point to a list with a single scope"
  verifyScopeList ix md

/-- The alias attachments of one statement, as the verifier checks them. -/
def verifyAttachments (ix : MdIndex) (md : List (String × Md)) (tbaaOk : Bool) : AM Unit := do
  for (k, v) in md do
    if k == "tbaa" then
      unless tbaaOk do throw "This instruction shall not have a TBAA access tag!"
      discard <| verifyTag ix v true
    else if k == "alias.scope" || k == "noalias" then verifyScopeList ix v
    else if k == "llvm.access.group" then discard <| verifyAccessGroups ix v

/-- **The module's alias metadata, as LLVM's verifier checks it** (module docstring), with the
canonical numbers it computed. -/
def verifyAliasMd (rm : Raw.Module) (ix : MdIndex) : AM Unit := do
  for (n, ops) in rm.namedMd do
    if n == Raw.errnoTbaa then
      if ops.isEmpty then throw "llvm.errno.tbaa must have at least one operand"
      for t in ops do
        discard <| (verifyTag ix t false : AM TagInfo)
  for f in rm.functions do
    let some body := f.body | continue
    let ctx := s!"function {showName "@" f.name}"
    for b in body do
      for s in b.insts do
        match (verifyAttachments ix s.md (tbaaInstOk s.op)).run (← get) with
        | .ok ((), st) => set st
        | .error e => throw s!"{ctx}: {e}"
        if let .call _ _ c := s.op then
          if let .error e := verifyScopeDecl ix c then throw s!"{ctx}: {e}"
      match (verifyAttachments ix b.term.md false).run (← get) with
      | .ok ((), st) => set st
      | .error e => throw s!"{ctx}: {e}"
      if let .invoke c _ _ := b.term.op then
        if let .error e := verifyScopeDecl ix c then throw s!"{ctx}: {e}"

/-! ## The table -/

/-- The alias attachments of one statement the elaborator emitted, at its IR position:
(block, index in `Block.insts`, `insts.length` for the terminator), and the source attachments. -/
abbrev AARaw := IR.Label × Nat × List (String × Md)

/-- Whether a statement's attachments include an alias kind (`Raw.aliasMdKinds`). -/
def hasAliasMd (md : List (String × Md)) : Bool := md.any (Raw.aliasMdKinds.contains ·.1)

/-- The groups that some `llvm.loop.parallel_accesses` lists: in the numbered tuples and the
inline `!llvm.loop` attachments, where `strip` removes the property (`Frontend.strip`). -/
def listedGroups (rm : Raw.Module) (ix : MdIndex) : AM (List Nat) := do
  let inline := rm.attachmentLists.flatten.filterMap fun (k, v) =>
    if k == "llvm.loop" && !(v matches .ref _) then some v else none
  let props := (rm.mdNodes.map (·.2) ++ inline).flatMap fun
    | .tuple _ es => es.filter ix.isParallelAccesses
    | _ => []
  let mut out := []
  for p in props do
    for g in ((opsOf ix p).getD []).drop 1 do
      if let some i ← nodeId ix g then out := i :: out
  return out

/-- How a statement's tag is used: by a `load` or `store`, by one of the copies whose accesses the
judgement computes from the arguments, or by another call (`callTag`). -/
inductive TagUse where
  | access
  | copy
  | call
  deriving BEq

/-- The use of a tag at a statement the module may access memory at (`IR.Module.accessAt`). -/
def tagUse (m : IR.Module) (p : IR.StmtPos) : TagUse :=
  match (m.funcs[p.1]?.bind (·.blocks[p.2.1]?)).bind (·.insts[p.2.2]?) with
  | some (.load ..) | some (.store ..) => .access
  | some (.call { callee := .intrinsic i, .. }) =>
    if i matches .memcpy | .memcpyInline | .memmove | .memset then .copy else .call
  | _ => .call

/-- The statement at `p` copies memory: `llvm.memcpy`, `llvm.memcpy.inline` or `llvm.memmove`. -/
def isCopyAt (m : IR.Module) (p : IR.StmtPos) : Bool :=
  match (m.funcs[p.1]?.bind (·.blocks[p.2.1]?)).bind (·.insts[p.2.2]?) with
  | some (.call { callee := .intrinsic i, .. }) => (i matches .memcpy | .memcpyInline | .memmove)
  | _ => false

/-- The constant length of the copy at `p`, if its length operand is a constant. -/
def copyLen? (m : IR.Module) (p : IR.StmtPos) : Option Nat :=
  match (m.funcs[p.1]?.bind (·.blocks[p.2.1]?)).bind (·.insts[p.2.2]?) with
  | some (.call { callee := .intrinsic _, args := _ :: _ :: ⟨_, .const (.int _ k), _⟩ :: _, .. }) =>
    some k.toNat
  | _ => none

/-- Whether `!tbaa.struct` leaves bytes of a copy of `len` bytes uncovered: true when the copy's
length is not constant or a triple is not `(constant, constant, node)`. -/
def tbaaStructGaps (ix : MdIndex) (len? : Option Nat) (md : Md) : Bool :=
  match len?, opsOf ix md with
  | some len, some es =>
    if es.length % 3 != 0 then true else
    let triples := (List.range (es.length / 3)).map fun k =>
      ((intOp? es[3 * k]!).map (·.2), (intOp? es[3 * k + 1]!).map (·.2), isNodeOp ix es[3 * k + 2]!)
    if triples.any fun (o, s, n) => o.isNone || s.isNone || !n then true else
    let covered (x : Nat) : Bool := triples.any fun (o, s, _) =>
      match o, s with
      | some o, some s => o ≤ x && x < o + s
      | _, _ => false
    (List.range len).any (!covered ·)
  | _, _ => true

/-- The source number of a tag attachment: its node, or for one written inline a number above the
module's nodes (`fresh`, in order of occurrence). -/
structure TagNums where
  next : Nat
  inline : List (Md × Nat) := []

/-- **The alias table of an elaborated module** (module docstring). `recs` holds, per definition,
the alias attachments of the statements the elaborator emitted (`elabFuncAA`); the definitions
replaced by stubs have none. The module's metadata must have passed `verifyAliasMd`. The lookups
by position and by node go through hash maps, and the lists are built as arrays: a large module
attaches tags to tens of thousands of statements. -/
def aliasTable (rm : Raw.Module) (ix : MdIndex) (m : IR.Module)
    (recs : List (IR.FnId × List AARaw)) : AM IR.AATable := do
  let census := aliasMdCensus rm
  let count (k : String) : Nat := ((census.find? (·.1 == k)).map (·.2)).getD 0
  let bothScoped := count "alias.scope" > 0 && count "noalias" > 0
  let listed ← listedGroups rm ix
  -- The statements that may access memory, with their attachments.
  let stmts := recs.flatMap fun (f, rs) => rs.filterMap fun (l, i, md) =>
    if m.accessAt (f, l, i) then some ((f, l, i), md) else none
  -- Number the attached tags, and decode each once, in the order they are first attached.
  let maxNode := (rm.mdNodes.map (·.1)).foldl max 0
  let mut nums : TagNums := { next := maxNode + 1 }
  let mut tagOf : Std.HashMap IR.StmtPos Nat := {}
  let mut infos : Array (Nat × TagInfo) := #[]
  let mut constOf : Std.HashMap Nat Bool := {}
  for (p, md) in stmts do
    let some v := md.lookup "tbaa" | continue
    let num ← match v with
      | .ref n => pure n
      | _ => do
        let n := nums.next
        nums := { nums with next := n + 1, inline := (v, n) :: nums.inline }
        pure n
    tagOf := tagOf.insert p num
    unless constOf.contains num do
      let t ← verifyTag ix v true
      infos := infos.push (num, t)
      constOf := constOf.insert num t.const
  let mut walks : Std.HashMap Nat TagWalk := {}
  let mut known : Array (Nat × ((Nat × Nat) × List Path)) := #[]
  for (n, t) in infos do
    let w ← tagWalk ix t
    walks := walks.insert n w
    if let some w := w then known := known.push (n, w)
  let tagRef (n : Nat) : IR.TagRef :=
    match walks[n]? with
    | some (some _) => .tag n
    | _ => .unknown n
  let mut noalias : Array (Nat × Nat) := #[]
  let mut undecided : Array (Nat × Nat) := #[]
  for (i, wi) in known do
    for (j, wj) in known do
      if i < j then
        match tagRel (some wi) (some wj) with
        | .noalias => noalias := noalias.push (i, j)
        | .undecided => undecided := undecided.push (i, j)
        | .alias => pure ()
  let entries := stmts.filterMap fun (p, md) =>
    let use := tagUse m p
    let tag := tagOf[p]?.map tagRef
    let const := (md.lookup "tbaa").isSome && (constOf[tagOf[p]?.getD 0]?).getD false
    let kinds : List IR.AAKind :=
      (if const then [.constTag] else []) ++
      (if tag.isSome && use == .call then [.callTag] else []) ++
      (match md.lookup "tbaa.struct" with
        | some v => [.tbaaStruct (isCopyAt m p && tbaaStructGaps ix (copyLen? m p) v)]
        | none => []) ++
      (if bothScoped && (md.any fun (k, _) => k == "alias.scope" || k == "noalias") then [.scoped]
        else [])
    let aaMd : IR.AAMd := { tbaa := tag, onCall := tag.isSome && use != .access, const,
                            unjudged := kinds }
    if aaMd.tbaa.isSome || !aaMd.unjudged.isEmpty then some (p, aaMd) else none
  -- The first entry at each position.
  let entryOf : Std.HashMap IR.StmtPos IR.AAMd :=
    entries.foldl (fun h (p, md) => h.insertIfNew p md) {}
  -- Access groups need the canonical numbers: a second pass.
  let mut out : Array (IR.StmtPos × IR.AAMd) := #[]
  for (p, md) in stmts do
    let base := entryOf[p]?.getD {}
    let mut grouped := false
    if let some g := md.lookup "llvm.access.group" then
      for e in ← verifyAccessGroups ix g do
        if let some i ← nodeId ix e then
          grouped := grouped || listed.contains i
    let aaMd := if grouped then { base with unjudged := base.unjudged ++ [.accessGroup] } else base
    if aaMd.tbaa.isSome || !aaMd.unjudged.isEmpty then out := out.push (p, aaMd)
  return { tags := (known.map (·.1)).toList, noaliasPairs := noalias.toList,
           undecidedPairs := undecided.toList, stmts := out.toList }

end LLVM2Lean.Frontend.Elab
