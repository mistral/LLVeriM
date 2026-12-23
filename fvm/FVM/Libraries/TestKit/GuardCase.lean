import Lean
import FVM.Libraries.TestKit.Case

/-!
# Guards as cases

Provisional: the kit may change in any release, without a deprecated alias.

`#guard_case e` is a `#guard e` that the build elaborates and does not run: it declares the check
`fun _ => e` and records it, with its place, as a case. A runner's `guard_cases%` is the list of
the cases that the modules it imports declare (docs: test kit, "Guards as cases").

Moving a heavy check from the build to a runner is a change of one word, `#guard` to `#guard_case`,
in place: the check keeps its module, its namespaces and its `open`s, and the build still
type-checks it. Two conditions come with the word: a runner imports the module, or its cases run
nowhere (FVM's `scripts/layers.py` fails on a module whose cases no executable of its package
imports, for FVM and for a language); and the module's definitions without arguments are light,
since the runner's lint checks its imports (`FVM.Libraries.TestKit.LightInit`).

The declaration is private, so that two modules with one namespace, or none, both hold a case at
the same line; two `#guard_case`s on one line (from one macro) still clash. It sets
`compiler.extract_closed` to false, so that the check's body is computed at each call and its value
not kept: lifted out of the `fun _ =>`, it would be a constant computed at its first read and held
until the runner exits.
-/

open Lean Elab Command Term Meta

namespace FVM.TestKit

/-- A case that `#guard_case` declared: the declaration of its check, of type `Unit → Bool`, and its
place. -/
structure GuardCase where
  /-- the declaration of the check -/
  decl : Name
  /-- the source file, relative to the package's folder -/
  file : String
  /-- the line of the `#guard_case` -/
  line : Nat
  deriving Inhabited

/-- The cases that `#guard_case` declared, by module. -/
initialize guardCaseExt : SimplePersistentEnvExtension GuardCase (Array GuardCase) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun _ => #[] }

/-- The source file of module `m`, relative to its package's folder: `A.B.C` is `A/B/C.lean`. This
holds in a package whose modules sit in its folder, Lake's default; a package that sets `srcDir`
gets places relative to that folder. -/
def moduleFile (m : Name) : String :=
  "/".intercalate (m.components.map (·.toString (escape := false))) ++ ".lean"

/-- `#guard_case e`: the check `e`, a `Bool` or a decidable proposition, as a case of the test
runners that import this module, in place of a `#guard e`. The build elaborates `e` and does not
evaluate it. The check is the private declaration `guardCase_<line>` of the current namespace. -/
syntax (name := guardCase) "#guard_case " term : command

@[inherit_doc guardCase, command_elab guardCase]
def elabGuardCase : CommandElab
  | stx@`(#guard_case $e) => do
    let line := (← getFileMap).toPosition (stx.getPos?.getD 0) |>.line
    let id := mkIdent (Name.mkSimple s!"guardCase_{line}")
    elabCommand (← `(command|
      set_option compiler.extract_closed false in
      /-- A check that a compiled test runner runs (`#guard_case`). -/
      private def $id : Unit → Bool := fun _ => ($e : Bool)))
    let decl := mkPrivateName (← getEnv) ((← getCurrNamespace) ++ id.getId)
    modifyEnv (guardCaseExt.addEntry · { decl, file := moduleFile (← getMainModule), line })
  | _ => throwUnsupportedSyntax

/-- The cases that `#guard_case` declared in the modules the current module imports, in the order
of the imports, then of the lines; the current module's own come last. -/
def importedGuardCases (env : Environment) : Array GuardCase := Id.run do
  let mut cs := #[]
  for i in [:env.header.moduleNames.size] do
    cs := cs ++ guardCaseExt.getModuleEntries env i
  return cs ++ guardCaseExt.getState env

/-- `guard_cases%`: the list of `Case`s of the modules the current module imports, and of its own,
for a runner's `main`: `def main (args : List String) : IO UInt32 := driver guard_cases% args`. -/
elab "guard_cases%" : term => do
  let cases := (importedGuardCases (← getEnv)).toList.map fun g =>
    mkApp3 (mkConst ``Case.mk) (mkStrLit g.file) (mkNatLit g.line) (mkConst g.decl)
  return ← mkListLit (mkConst ``Case) cases

end FVM.TestKit
