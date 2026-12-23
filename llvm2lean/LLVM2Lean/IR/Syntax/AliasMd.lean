import Std.Data.HashSet.Lemmas
import FVM.Libraries.FrontendKit.Check
import LLVM2Lean.IR.Syntax.Ast

/-!
# The alias metadata of a module: its static table (docs: metadata, "Alias metadata")

The front end reads the alias metadata the base semantics drops (`!tbaa`, `!tbaa.struct`,
`!alias.scope`, `!noalias`, `!llvm.access.group`) into a table beside the module, `AATable`
(`Frontend.Elab.elabModuleAA`). The module itself is the one the semantics runs, the same with or
without the metadata (`Frontend.strip`), and the semantics never reads the table. The alias
judgement (`IR/AliasMd`) reads it at each step's position, and decides, over a run, whether two
executed accesses with noalias tags touched a common byte. It is a separate value rather than a
field of `Module`: a field would make the base semantics of a module and of its erasure equal only
through an unfolding of the whole semantics, which `rfl` does not finish.

* **Positions** (`StmtPos`): a definition, a block, and the index of the statement in
  `Block.insts`, the terminator being at `insts.length` (an `invoke`). They are IR positions,
  after elaboration: phis are block parameters and some calls add instructions, so they are not the
  source's.
* **Access tags** (`TagRef`): the metadata node of a struct-path access tag, numbered as in the
  source (`!7` is `tag 7`; a tag written inline gets a number above the module's nodes), or
  `unknown` with that number when LangRef gives the tag no meaning: a tag in the new format, which
  LangRef does not document, a two-operand scalar base other than its access type, or one LLVM's
  verifier passes without a walk. The number keeps the node's identity: a node aliases itself
  (LLVM's `matchAccessTags`, LangRef's reflexive closure), known or not.
* **The relation** (`AATable.rel`): two tags `alias` when, under every choice of field where
  several share an offset, one's `(BaseTy, Offset)` is reachable from the other's by the
  `ImmediateParent` relation, or they sit under different roots (`LangRef c46feed:7541-7544,
  7594-7600`); `noalias` when neither is reachable from the other under any choice; `undecided`
  otherwise, also when some choice reaches a point where `ImmediateParent` is undefined, or a tag
  is `unknown` and the other is another node. The table lists the `noalias` and `undecided`
  pairs of known tags, each once, smaller node first; every other pair of distinct known tags
  aliases.
* **Per statement** (`AAMd`): its tag, whether it carries the constant flag, whether the tagged
  statement is a call (an intrinsic, `atomicrmw` or `cmpxchg` included), and the kinds the
  judgement does not decide yet (`AAKind`), whose execution answers `unsupported`.

The table is checked against its module (`AATable.check`), as the module is by `Module.wf`. It is
first-order data with structural lookups, so `decide` evaluates the checks on literals; compiled
code checks that no tag or position is listed twice in one pass with a hash set (`nodupB`,
`@[csimp]`), the table of a large module listing tens of thousands of positions.
-/

namespace LLVM2Lean.IR
open FVM.FrontendKit

/-- A statement's position: (definition, block, index). The index is into `Block.insts`, with
`insts.length` for the terminator. -/
abbrev StmtPos := FnId × Label × Nat

/-- An access tag: the node of a struct-path access tag (its number in the source), or `unknown`
with that number when LangRef gives it no meaning (no `Parent` walk through its access type, the
new format). -/
inductive TagRef where
  | tag (id : Nat)
  | unknown (id : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- The relation of two access tags (`AATable.rel`). -/
inductive TagRel where
  /-- One reaches the other through `Parent` under every reading, or they have different roots:
  the metadata makes no claim. -/
  | alias
  /-- Neither reaches the other under any choice: two accesses with these tags must not touch a
  common byte (`LangRef c46feed:7594-7600`). -/
  | noalias
  /-- The answer depends on a choice LangRef leaves open, or a tag is `unknown` and the other is
  another node. -/
  | undecided
  deriving Repr, DecidableEq, Inhabited

/-- A kind of alias metadata on a statement that the judgement does not decide yet: executing the
statement answers `unsupported` (pending, or terminal for `tbaaStruct` with gaps).

* `tbaaStruct gaps`: `!tbaa.struct`; `gaps` when the statement is a copy whose destination bytes
  the triples leave uncovered (or whose length is not a constant), which LangRef lets the copy leave
  unspecified.
* `scoped`: `!alias.scope` or `!noalias`, recorded only when the module carries both kinds, so
  that a pair can form (`LangRef c46feed:7712-7720`).
* `accessGroup`: `!llvm.access.group` naming a group some `llvm.loop.parallel_accesses` lists.
* `constTag`: an access tag with the constant flag (`LangRef c46feed:7671-7676`).
* `callTag`: an access tag on a call other than `llvm.memcpy`, `llvm.memcpy.inline`,
  `llvm.memmove` or `llvm.memset` (an `atomicrmw` or `cmpxchg` included), which LangRef attaches
  to loads and stores only. -/
inductive AAKind where
  | tbaaStruct (gaps : Bool)
  | scoped
  | accessGroup
  | constTag
  | callTag
  deriving Repr, DecidableEq, Inhabited

/-- The alias metadata of one statement. -/
structure AAMd where
  /-- Its `!tbaa` access tag. -/
  tbaa : Option TagRef := none
  /-- The statement is a call, `atomicrmw` or `cmpxchg`, not a `load` or `store`. -/
  onCall : Bool := false
  /-- The tag carries the constant flag. -/
  const : Bool := false
  /-- The kinds it carries that the judgement does not decide yet. -/
  unjudged : List AAKind := []
  deriving Repr, DecidableEq, Inhabited

/-- The alias metadata of a module (docs: metadata, "Alias metadata"): the attached tags, their
`noalias` and `undecided` pairs (each once, smaller node first), and the metadata of each statement
that carries any, by position. -/
structure AATable where
  /-- The access tags some statement attaches, by node. -/
  tags : List Nat := []
  /-- The pairs of attached tags that are `noalias` under every choice. -/
  noaliasPairs : List (Nat × Nat) := []
  /-- The pairs whose relation depends on a choice LangRef leaves open. -/
  undecidedPairs : List (Nat × Nat) := []
  /-- The statements that carry alias metadata. -/
  stmts : List (StmtPos × AAMd) := []
  deriving Repr, DecidableEq, Inhabited

/-- **No element listed twice** (`List.Nodup`), by its pairwise definition, which `decide`
evaluates on literals. Compiled code runs `nodupFast` instead (`nodupB_eq_nodupFast`, `@[csimp]`):
the pairwise check is quadratic. -/
def nodupB {α : Type} [DecidableEq α] [Hashable α] (l : List α) : Bool := decide l.Nodup

/-- `nodupB` in one pass: each element is looked up among those before it, kept in a hash set. -/
def nodupFast {α : Type} [DecidableEq α] [Hashable α] (l : List α) : Bool := go l {}
where
  /-- The rest `l` after the elements in `s`. -/
  go : List α → Std.HashSet α → Bool
    | [], _ => true
    | a :: l, s => !s.contains a && go l (s.insert a)

theorem nodupFast.go_eq {α : Type} [DecidableEq α] [Hashable α] :
    ∀ (l : List α) (s : Std.HashSet α),
      nodupFast.go l s = decide (l.Nodup ∧ ∀ a ∈ l, s.contains a = false)
  | [], _ => by simp [nodupFast.go]
  | a :: l, s => by
    rw [nodupFast.go, go_eq l (s.insert a)]
    simp only [Std.HashSet.contains_insert, Bool.or_eq_false_iff, beq_eq_false_iff_ne,
      List.nodup_cons, List.mem_cons, forall_eq_or_imp]
    by_cases ha : s.contains a = true
    · simp [ha]
    · simp only [Bool.not_eq_true] at ha
      simp only [ha, Bool.not_false, Bool.true_and, true_and, decide_eq_decide]
      constructor
      · rintro ⟨hl, hs⟩
        exact ⟨⟨fun h => (hs a h).1 rfl, hl⟩, fun b hb => (hs b hb).2⟩
      · rintro ⟨⟨hn, hl⟩, hs⟩
        exact ⟨hl, fun b hb => ⟨fun h => hn (h ▸ hb), hs b hb⟩⟩

@[csimp] theorem nodupB_eq_nodupFast : @nodupB = @nodupFast := by
  funext α _ _ l
  simp [nodupB, nodupFast, nodupFast.go_eq]

namespace AATable

/-- The key of an unordered pair of nodes: smaller first. -/
def pairKey (i j : Nat) : Nat × Nat := if i ≤ j then (i, j) else (j, i)

/-- **The relation of two access tags** in the table. An `unknown` node aliases itself and is
`undecided` with every other node. -/
def rel (T : AATable) : TagRef → TagRef → TagRel
  | .tag i, .tag j =>
    if i = j then .alias
    else if T.noaliasPairs.contains (pairKey i j) then .noalias
    else if T.undecidedPairs.contains (pairKey i j) then .undecided
    else .alias
  | .unknown i, .unknown j => if i = j then .alias else .undecided
  | _, _ => .undecided

/-- The alias metadata of the statement at `p`, if it carries any. -/
def md? (T : AATable) (p : StmtPos) : Option AAMd := T.stmts.lookup p

/-- The table has no statement: no execution reads anything from it. -/
def noTags (T : AATable) : Bool := T.stmts.isEmpty

/-- **The table's own checks**, given which positions hold a statement that may carry alias
metadata (`posOk`; against a module, `AATable.check`):

* the tags are distinct, and each is attached by some statement;
* each pair is two distinct attached tags, smaller first, and no pair is both `noalias` and
  `undecided`;
* the positions are distinct and `posOk`;
* each entry carries something; a tag on the statement whenever the constant flag or the call mark
  is set; only attached tags; and no `unknown` node that is also a listed tag. -/
def wf (T : AATable) (posOk : StmtPos → Bool) : Check := do
  let attached := T.stmts.filterMap fun (_, md) => match md.tbaa with
    | some (.tag i) => some i
    | _ => none
  req (nodupB T.tags) "alias metadata: a tag listed twice"
  allOk T.tags fun i => req (attached.contains i) s!"alias metadata: tag !{i} attached nowhere"
  allOk (T.noaliasPairs ++ T.undecidedPairs) fun (i, j) =>
    req (i < j && T.tags.contains i && T.tags.contains j)
      s!"alias metadata: pair (!{i}, !{j}) is not two attached tags, smaller first"
  allOk T.noaliasPairs fun ij =>
    req (!T.undecidedPairs.contains ij) s!"alias metadata: pair {ij} both noalias and undecided"
  req (nodupB (T.stmts.map (·.1))) "alias metadata: a position listed twice"
  allOk T.stmts fun (p, md) => do
    req (posOk p) s!"alias metadata at {p}: not a statement that accesses memory"
    req (md.tbaa.isSome || !md.unjudged.isEmpty) s!"alias metadata at {p}: empty entry"
    req (md.tbaa.isSome || !(md.const || md.onCall))
      s!"alias metadata at {p}: a constant flag or call mark without a tag"
    match md.tbaa with
    | some (.tag i) => req (T.tags.contains i) s!"alias metadata at {p}: tag !{i} not listed"
    | some (.unknown i) =>
      req (!T.tags.contains i) s!"alias metadata at {p}: tag !{i} both listed and unknown"
    | none => pure ()

/-! ## Lemmas -/

theorem pairKey_comm (i j : Nat) : pairKey i j = pairKey j i := by
  unfold pairKey
  by_cases h : i ≤ j <;> by_cases h' : j ≤ i <;> simp_all <;> omega

/-- The relation is symmetric. -/
theorem rel_comm (T : AATable) (a b : TagRef) : T.rel a b = T.rel b a := by
  cases a <;> cases b <;> simp only [rel]
  · rename_i i j
    rw [pairKey_comm i j]
    by_cases h : i = j
    · subst h; rfl
    · simp [h, Ne.symm h]
  · rename_i i j
    by_cases h : i = j
    · subst h; rfl
    · simp [h, Ne.symm h]

/-- A tag aliases itself. -/
@[simp] theorem rel_self (T : AATable) (i : Nat) : T.rel (.tag i) (.tag i) = .alias := by
  simp [rel]

/-- Every tag aliases itself, an `unknown` node included. -/
@[simp] theorem rel_refl (T : AATable) (a : TagRef) : T.rel a a = .alias := by
  cases a <;> simp [rel]

/-- An `unknown` node is related to no other node decidedly. -/
theorem rel_unknown_left (T : AATable) {i : Nat} {b : TagRef} (h : b ≠ .unknown i) :
    T.rel (.unknown i) b = .undecided := by
  cases b with
  | tag j => rfl
  | unknown j =>
    have : i ≠ j := fun e => h (e ▸ rfl)
    simp [rel, this]

theorem rel_unknown_right (T : AATable) {i : Nat} {a : TagRef} (h : a ≠ .unknown i) :
    T.rel a (.unknown i) = .undecided := by
  rw [rel_comm]; exact rel_unknown_left T h

/-- An `unknown` node and a known tag: `undecided`. -/
@[simp] theorem rel_unknown_tag (T : AATable) (i j : Nat) :
    T.rel (.unknown i) (.tag j) = .undecided := rfl

@[simp] theorem rel_tag_unknown (T : AATable) (i j : Nat) :
    T.rel (.tag i) (.unknown j) = .undecided := rfl

/-- The empty table has no entry. -/
@[simp] theorem md?_empty (p : StmtPos) : ({} : AATable).md? p = none := rfl

/-- A table with no statement has no entry. -/
theorem md?_of_noTags {T : AATable} (h : T.noTags = true) (p : StmtPos) : T.md? p = none := by
  cases T with
  | mk tags na un stmts => cases stmts <;> simp_all [noTags, md?]

/-- A `noalias` pair is two distinct listed tags. -/
theorem rel_noalias {T : AATable} {i j : Nat} (h : T.rel (.tag i) (.tag j) = .noalias) :
    i ≠ j ∧ T.noaliasPairs.contains (pairKey i j) = true := by
  simp only [rel] at h
  by_cases hij : i = j
  · simp [hij] at h
  · refine ⟨hij, ?_⟩
    simp only [hij, ↓reduceIte] at h
    split at h
    · assumption
    · split at h <;> cases h

end AATable

/-- The statement at `p` may access memory, so may carry alias metadata the judgement reads: a
`load`, `store`, `cmpxchg`, `atomicrmw`, `fence` or call, or an `invoke` terminator. -/
def Module.accessAt (m : Module) (p : StmtPos) : Bool :=
  match m.funcs[p.1]? with
  | none => false
  | some fn => match fn.blocks[p.2.1]? with
    | none => false
    | some b => match b.insts[p.2.2]? with
      | some (.load ..) | some (.store ..) | some (.cmpxchg ..) | some (.atomicrmw ..)
      | some (.fence ..) | some (.call ..) => true
      | some _ => false
      | none => p.2.2 == b.insts.length && b.term matches .invoke ..

/-- **The checker of a module's alias table**: `AATable.wf` with the positions of `m`
(`Module.accessAt`). A separate gate beside `Module.wf`, since the table is beside the module. -/
def AATable.check (T : AATable) (m : Module) : Check := T.wf m.accessAt

end LLVM2Lean.IR
