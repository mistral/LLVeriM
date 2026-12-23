import LLVM2Lean.Tests.Frontend.Common
import LLVM2Lean.Frontend.Elab

/-!
# Tests of `LLVM2Lean.Frontend.Elab.AliasMd` (the module's alias table)

* **The relation** on `aliasmd/relation.ll`: LangRef's example tree, Clang's "vtable pointer"
  beside "omnipotent char", two numberings of one uniqued node, two fields at one offset (only the
  walks through the access type count), a walk undefined under one choice, a second root, the
  scalar format (upgraded, the constant flag), the new format, Clang's struct of one field, and two
  fields at one offset that both reach the access type. The pairs LLVM's `aa-eval` (`-aa-pipeline=tbaa -evaluate-aa-metadata`, 23.1.5, whose
  TBAA code is 23.1.3's) calls `NoAlias` are `noalias` here or `undecided` where a choice LangRef
  leaves open decides them; those it calls `MayAlias` are `alias` or `undecided`.
* **What each statement records** on `aliasmd/kinds.ll`: IR positions (a phi is a parameter, an
  `llvm.assume` bundle adds a call), call tags, copies, `!tbaa.struct` gaps, listed and unlisted
  access groups, the scoped kinds, an attachment on an `add`; the vacuity rule for the scoped kinds.
* **The checker of the table** (`IR.AATable.check`) accepts both tables, and rejects a table that
  points at an `add` or lists a tag twice.
* **LLVM's verifier**: each rejection below is LLVM's, with LLVM's message (`opt -disable-output`,
  23.1.5), also in an unreachable block.

The strip contract (`elabModuleAA (strip M)` is `elabModule M` with the empty table) is in
`LLVM2Lean/Tests/Frontend/Strip.lean`.
-/

namespace LLVM2Lean.Tests.Frontend.AliasMd

open LLVM2Lean FVM LLVM2Lean.Frontend LLVM2Lean.Tests.Frontend
open LLVM2Lean.IR (AATable AAMd AAKind TagRef TagRel)

def relation : String := include_str "aliasmd/relation.ll"
def kinds : String := include_str "aliasmd/kinds.ll"

/-- The module and its alias table, or the error. -/
def elabAA (s : String) : Except String (IR.Module × AATable) := Elab.elabModuleAA (parse! s)

/-- The alias table of a module text (empty on an error). -/
def tableOf (s : String) : AATable := match elabAA s with
  | .ok (_, t) => t
  | .error _ => {}

/-- The error of a module text, or `""`. -/
def errOf (s : String) : String := match elabAA s with
  | .ok _ => ""
  | .error e => e

def relOf (s : String) (i j : Nat) : TagRel := (tableOf s).rel (.tag i) (.tag j)

/-- The table passes its checker against its module. -/
def checks (s : String) : Bool := match elabAA s with
  | .ok (m, t) => (t.check m).ok?
  | .error _ => false

/-! ## The relation -/

#guard errOf relation == ""
#guard checks relation
-- Every tag but the new-format one is known, in order of first attachment.
#guard (tableOf relation).tags == [10, 11, 12, 13, 14, 15, 16, 17, 18, 31, 42, 51, 20, 21, 22, 71, 82]
-- Scalars: `int` and `float` are noalias; `char` aliases both; "vtable pointer" sits beside
-- `char` under the root, so `char` and it are noalias (the case LLVM also exploits).
#guard relOf relation 10 11 == .noalias
#guard relOf relation 10 12 == .alias
#guard relOf relation 11 12 == .alias
#guard relOf relation 12 13 == .noalias
#guard relOf relation 10 13 == .noalias
-- `!5` is `!2` once uniqued: one type, so its tag aliases `!2`'s.
#guard relOf relation 10 14 == .alias
-- Structs: `Outer` at 12 reaches `(Inner, 0)` and `(int, 0)`; `Outer` at 16 reaches `(Inner, 4)`.
#guard relOf relation 16 18 == .alias
#guard relOf relation 16 10 == .alias
#guard relOf relation 17 18 == .noalias
#guard relOf relation 15 17 == .noalias
#guard relOf relation 15 11 == .alias
#guard relOf relation 15 16 == .noalias
-- Two fields at offset 0 (`int`, then `float`) and the access type `float`: only the walk
-- through `float` is a reading of the tag, so it is `float`'s, as LLVM reads it.
#guard relOf relation 31 10 == .noalias
#guard relOf relation 31 11 == .alias
#guard relOf relation 31 12 == .alias
#guard relOf relation 31 13 == .noalias
#guard relOf relation 31 16 == .noalias
-- A second root: an unknown relationship, no claim.
#guard relOf relation 42 10 == .alias
#guard relOf relation 42 13 == .alias
-- `P` has `int` and `Inner` at 0; at offset 4 the walk into `Inner` reaches `float`, the access
-- type; the other reaches `int` at offset 4, where `ImmediateParent` is undefined, and never the
-- access type, so it is not a reading of the tag.
#guard relOf relation 51 12 == .alias
#guard relOf relation 51 10 == .noalias
#guard relOf relation 51 11 == .alias
#guard relOf relation 51 42 == .alias
-- `Two` has `Inner` and `InnerB` at 0, both reaching `int`, the access type: two readings, which
-- disagree on `Inner` at 0 (LLVM takes `InnerB` and says `NoAlias`); both alias `int`.
#guard relOf relation 82 18 == .undecided
#guard relOf relation 82 10 == .alias
#guard relOf relation 82 11 == .noalias
-- The scalar format: `!20 = !{!"long", !1}` is read as the tag `!{!20, !20, i64 0}`, which is
-- `!21`; `!22 = !{!"short", !1, i64 1}` as `!{S, S, i64 0, i64 1}` with `S = !{!"short", !1}`,
-- a constant tag.
#guard relOf relation 20 21 == .alias
#guard relOf relation 20 10 == .noalias
#guard relOf relation 22 20 == .noalias
#guard relOf relation 22 12 == .alias
#guard (tableOf relation).md? (0, 0, 15) ==
  some { tbaa := some (.tag 22), const := true, unjudged := [.constTag] }
-- Clang's struct of one field, `!{!"_ZTS3Err", !2, i64 0}`, also has a scalar's shape: both
-- readings walk to `int`, so its tag is known. A two-operand scalar base other than its access
-- type is not what LangRef allows: unknown.
#guard relOf relation 71 10 == .alias
#guard relOf relation 71 11 == .noalias
#guard (tableOf relation).md? (0, 0, 17) == some { tbaa := some (.unknown 73) }
-- The new format: unknown, undecided with every other node, aliasing itself (a loop running one
-- such access twice).
#guard (tableOf relation).md? (0, 0, 12) == some { tbaa := some (.unknown 60) }
#guard (tableOf relation).rel (.unknown 60) (.tag 10) == .undecided
#guard (tableOf relation).rel (.unknown 60) (.unknown 73) == .undecided
#guard (tableOf relation).rel (.unknown 60) (.unknown 60) == .alias
-- Each pair is listed once, smaller node first.
#guard (tableOf relation).noaliasPairs.all fun (i, j) => i < j
#guard (tableOf relation).noaliasPairs.contains (12, 13)
#guard !(tableOf relation).noaliasPairs.contains (13, 12)

/-! ## What each statement records -/

#guard errOf kinds == ""
#guard checks kinds
#guard (tableOf kinds).tags == [10, 11]
#guard (tableOf kinds).noaliasPairs == [] && (tableOf kinds).undecidedPairs == []
#guard (tableOf kinds).stmts == [
  -- `loop` (label 1): the store after the assume and the two calls its `align` bundle adds; the
  -- load with a listed group; the load with an unlisted group and the `add` with `!noalias`
  -- record nothing.
  ((0, 1, 3), { tbaa := some (.tag 10) }),
  ((0, 1, 4), { tbaa := some (.tag 11), unjudged := [.accessGroup] }),
  -- `exit` (label 2): a tagged call; a tagged `memcpy`, whose accesses are the copy's; the three
  -- `!tbaa.struct` copies, covered, with gaps, of unknown length; a tagged `atomicrmw`; a store
  -- with `!alias.scope` (the module also carries `!noalias`).
  ((0, 2, 0), { tbaa := some (.tag 10), onCall := true, unjudged := [.callTag] }),
  ((0, 2, 1), { tbaa := some (.tag 10), onCall := true }),
  ((0, 2, 2), { unjudged := [.tbaaStruct false] }),
  ((0, 2, 3), { unjudged := [.tbaaStruct true] }),
  ((0, 2, 4), { unjudged := [.tbaaStruct true] }),
  ((0, 2, 5), { tbaa := some (.tag 10), onCall := true, unjudged := [.callTag] }),
  ((0, 2, 6), { unjudged := [.scoped] }),
  -- A store with `!tbaa.struct`: no copy, no gaps.
  ((0, 2, 7), { unjudged := [.tbaaStruct false] })]
-- The positions are those of the elaborated module: the store is instruction 3 of `loop`.
/-- The instruction at a position of a module text's elaboration. -/
def instAt (s : String) (p : IR.StmtPos) : Option IR.Inst := match elabAA s with
  | .ok (m, _) => (m.funcs[p.1]?.bind (·.blocks[p.2.1]?)).bind (·.insts[p.2.2]?)
  | .error _ => none

#guard instAt kinds (0, 1, 3) matches some (.store ..)
#guard instAt kinds (0, 1, 6) matches some (.bin ..)

/-- A module with `!alias.scope` and no `!noalias`: no two statements are in different
collections, so the scoped kind is not recorded. -/
def scopeOnly : String :=
  "define void @f(ptr %p) {\n  store i32 0, ptr %p, !alias.scope !0\n  ret void\n}\n" ++
  "!0 = !{!1}\n!1 = distinct !{!1, !2}\n!2 = distinct !{!2}\n"

#guard errOf scopeOnly == "" && (tableOf scopeOnly).stmts == []
-- The same with a `!noalias` on another store: both stores record it.
#guard (tableOf (scopeOnly.replace "  ret void" "  store i32 0, ptr %p, !noalias !0\n  ret void")).stmts ==
  [((0, 0, 0), { unjudged := [.scoped] }), ((0, 0, 1), { unjudged := [.scoped] })]

/-! ## The checker of the table -/

def kindsModule : IR.Module := match elabAA kinds with
  | .ok (m, _) => m
  | .error _ => {}

-- An entry at the `add` of `loop` (instruction 6), a tag listed twice, a pair out of order.
#guard !((({ tableOf kinds with stmts := ((0, 1, 6), { tbaa := some (.tag 10) }) :: (tableOf kinds).stmts }
  : AATable).check kindsModule).ok?)
#guard !((({ tableOf kinds with tags := [10, 10, 11] } : AATable).check kindsModule).ok?)
#guard !((({ tableOf kinds with noaliasPairs := [(11, 10)] } : AATable).check kindsModule).ok?)
#guard (({} : AATable).check kindsModule).ok?

/-! ## LLVM's verifier -/

def header : String :=
  "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"\n" ++
  "target triple = \"x86_64-unknown-linux-gnu\"\n"

def tree : String :=
  "!0 = !{!\"root\"}\n!1 = !{!\"char\", !0, i64 0}\n!2 = !{!\"int\", !1, i64 0}\n" ++
  "!3 = !{!\"float\", !1, i64 0}\n"

/-- A module storing through `%p` with the tag `!10`, given the nodes after `tree`. -/
def store (nodes : String) : String :=
  header ++ "define void @f(ptr %p) {\n  store i32 0, ptr %p, !tbaa !10\n  ret void\n}\n" ++ tree ++
    nodes

def rejects (s msg : String) : Bool := (errOf s).endsWith msg

#guard rejects (header ++ "define i32 @f(i32 %a) {\n  %b = add i32 %a, 1, !tbaa !10\n  ret i32 %b\n}\n" ++
  tree ++ "!10 = !{!2, !2, i64 0}\n") "This instruction shall not have a TBAA access tag!"
#guard rejects (store "!10 = !{!2, !2, i64 0, i64 0, i64 0}\n")
  "Struct tag metadata must have either 3 or 4 operands"
#guard rejects (store "!10 = !{!2, !2, i64 0, i64 2}\n")
  "Immutability part of the struct tag metadata must be either 0 or 1"
#guard rejects (store "!5 = !{!\"S\", !2, i64 0, !3, i64 4}\n!10 = !{!5, !5, i64 0}\n")
  "Access type node must be a valid scalar type"
#guard rejects (store "!10 = !{!2, !2, i64 4}\n") "Offset not zero at the point of scalar access"
#guard rejects (store "!5 = !{!\"S\", !2, i64 4}\n!10 = !{!5, !2, i64 0}\n")
  "Could not find TBAA parent in struct type node"
#guard rejects (store "!5 = !{!\"S\", !3, i64 0, !2, i64 4}\n!10 = !{!5, !2, i64 0}\n")
  "Did not see access type in access path!"
#guard rejects (store "!5 = !{!\"S\", !2, i64 4, !3, i64 0}\n!10 = !{!5, !2, i64 4}\n")
  "Offsets must be increasing!"
#guard rejects (header ++ "define void @f(ptr %p) {\n  store i32 0, ptr %p, !alias.scope !10\n  ret void\n}\n" ++
  "!10 = !{!\"s\"}\n") "scope list must consist of MDNodes"
#guard rejects (header ++
  "define void @f(ptr %p) {\n  store i32 0, ptr %p, !llvm.access.group !10\n  ret void\n}\n" ++
  "!10 = !{!11}\n!11 = !{}\n") "Access scope list contains invalid access scope"
#guard rejects (header ++ "define void @f() {\n  ret void\n}\n!llvm.errno.tbaa = !{}\n")
  "llvm.errno.tbaa must have at least one operand"
#guard rejects (header ++ "declare void @llvm.experimental.noalias.scope.decl(metadata)\n" ++
  "define void @f() {\n  call void @llvm.experimental.noalias.scope.decl(metadata !10)\n  ret void\n}\n" ++
  "!10 = !{!11, !11}\n!11 = distinct !{!11, !12}\n!12 = distinct !{!12}\n")
  "!id.scope.list must point to a list with a single scope"
-- In an unreachable block too, as LLVM's verifier visits every instruction.
#guard rejects (header ++
  "define void @f(ptr %p) {\nentry:\n  ret void\ndead:\n  store i32 0, ptr %p, !tbaa !10\n  ret void\n}\n" ++
  tree ++ "!10 = !{!2, !2, i64 4}\n") "Offset not zero at the point of scalar access"
-- The error names the function, and is invalid IR, not an unsupported construct.
#guard (errOf (store "!10 = !{!2, !2, i64 4}\n")).startsWith "function @f: "
#guard Elab.ErrKind.of (errOf (store "!10 = !{!2, !2, i64 4}\n")) == .invalid
/-- A module storing through `%p` in scope `!10` of domain `!11`, the given node. -/
def inDomain (dom : String) : String :=
  header ++ "define void @f(ptr %p) {\n  store i32 0, ptr %p, !alias.scope !12\n  ret void\n}\n" ++
    "!12 = !{!10}\n!10 = distinct !{!10, !11}\n!11 = " ++ dom ++ "\n"

-- LangRef's domain with disjoint scopes (`LangRef c46feed:7745-7751`, the example at `:7801`):
-- LLVM 23.1.6's verifier rejects its `i1` operand (`Verifier.cpp:5507-5515`), so the front end
-- does, as invalid IR.
#guard rejects (inDomain "distinct !{!11, i1 true, !\"disjoint domain\"}")
  "domain must have one or two operands"
#guard rejects (inDomain "distinct !{!11, i1 true}") "second domain operand must be string (if used)"
#guard Elab.ErrKind.of (errOf (inDomain "distinct !{!11, i1 true}")) == .invalid
#guard errOf (inDomain "distinct !{!11, !\"domain\"}") == ""
-- A valid tag on the allowed instructions: accepted.
#guard errOf (store "!10 = !{!2, !2, i64 0}\n") == ""

end LLVM2Lean.Tests.Frontend.AliasMd
