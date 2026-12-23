import Lean

/-!
# Programs as literals

For proofs about concrete programs, a front end turns a program text into a closed term **at
elaboration time**: it parses, elaborates and checks the text with its own code, re-reads the
result's `Repr` as Lean syntax, and elaborates that. A proof then reduces lookups in the program by
evaluation of a literal, never by running the parser in the kernel, and the program a theorem is
about is the front end's own output, the one an interpreter built from the same code runs.

`defProgram` declares such a program with each of its parts (its functions, say) a separate
reducible literal, so that a simplifier sees a part's contents without unfolding the whole
program, and with one lookup lemma per part, proved by `rfl`. The front end supplies the parser,
the checker, the program's type and how the program is built from its parts.

This is the toolkit's only module that imports `Lean`: it is meta code.
-/

open Lean Elab Term Meta Command

namespace FVM.FrontendKit

/-- Re-read a value's `Repr` as a term. -/
def reprTerm {α : Type} [Repr α] (env : Environment) (a : α) : Except String Lean.Term := do
  let stx ← Parser.runParserCategory env `term (toString (repr a))
  return ⟨stx⟩

/-- Elaborate a value as a closed term of type `ty`, through its `Repr`. If the `Repr` does not
parse, the error is `"<who>: cannot re-read <what>: <the parser's error>"`; an error elaborating the
re-read term is reported as the elaborator reports it. -/
def elabRepr {α : Type} [Repr α] (who what : String) (a : α) (ty : Expr) : TermElabM Expr := do
  match reprTerm (← getEnv) a with
  | .error e => throwError "{who}: cannot re-read {what}: {e}"
  | .ok stx => elabTerm stx (some ty)

/-- Declare `name : ty := stx` as a reducible definition, `name` taken as is (no namespace is
prefixed). The `let`s and `have`s of the elaborated term are zeta-reduced (structure-instance
notation inserts `have`s for a parent structure's fields), so that projections of the literal
reduce. -/
def addLiteral (name ty : Name) (stx : Lean.Term) : CommandElabM Unit := do
  let val ← liftTermElabM do
    let e ← Term.elabTermAndSynthesize stx (some (mkConst ty))
    Meta.zetaReduce (← instantiateMVars e)
  liftCoreM <| addAndCompile <| .defnDecl {
    name, levelParams := [], type := mkConst ty, value := val, hints := .abbrev, safety := .safe }
  setReducibilityStatus name .reducible

/-- **A program as a literal with its parts.** For a program `id : progTy` whose field `field` is
the array `parts` of values of type `partTy`, declare, in the current namespace:

* `id.<stem><i> : partTy`, part `i` as a reducible literal (`addLiteral`);
* `id : progTy := body ids`, where `ids` are the parts' identifiers, so that `body` builds the
  program with `field := #[ids,*]` and its other fields;
* `id.get_<stem><i> : (id).<field>[i]? = some id.<stem><i>`, by `rfl`.

`field` is the field's name relative to `progTy` (`progTy ++ field` is its projection). Returns
the parts' identifiers. `who` names the caller in errors. -/
def defProgram {α : Type} [Repr α] (who : String) (id : Ident) (progTy partTy field : Name)
    (stem : String) (parts : Array α) (body : Array Ident → CommandElabM Lean.Term) :
    CommandElabM (Array Ident) := do
  let env ← getEnv
  -- `addLiteral` does not prefix the current namespace; prefix it by hand, so that the parts sit
  -- next to `id` (declared by `def` below) and two programs of the same short name in different
  -- namespaces do not collide.
  let ns ← getCurrNamespace
  let mut ids : Array Ident := #[]
  for h : i in [0:parts.size] do
    let pname := id.getId ++ Name.mkSimple s!"{stem}{i}"
    let some stx := (reprTerm env parts[i]).toOption | throwError "{who}: cannot re-read {pname}"
    addLiteral (ns ++ pname) partTy stx
    ids := ids.push (mkCIdent (ns ++ pname))
  let ty := mkCIdent progTy
  let val ← body ids
  elabCommand (← `(command| def $id : $ty := $val))
  -- The projection function applied to `id` elaborates to the same term as `(id).<field>`.
  let projThr := mkCIdent (progTy ++ field)
  for h : i in [0:ids.size] do
    let gid := mkIdent (id.getId ++ Name.mkSimple s!"get_{stem}{i}")
    let pid := ids[i]
    let ilit := Syntax.mkNumLit (toString i)
    elabCommand (← `(command| theorem $gid : ($projThr $id)[$ilit]? = some $pid := rfl))
  return ids

end FVM.FrontendKit
