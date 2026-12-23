import FVM.Libraries.FrontendKit.Literal

/-!
# Tests of `FVM.Libraries.FrontendKit.Literal`

A toy front end: a program with a title and an array of parts, declared by `defProgram` through a
command of its own (`toy_def`) and elaborated as a term by `elabRepr` (`toy_prog%`). The parts are
reducible literals, the lookup lemmas hold by `rfl`, a part's contents reduce, two programs of the
same short name in different namespaces do not collide, and a value whose `Repr` is not a term is
refused, with the error `elabRepr` documents.
-/

open Lean Elab Command FVM.FrontendKit

namespace FVM.Tests.FrontendKit.Literal

/-- A part of a toy program. -/
structure Part where
  name : String
  code : List Nat
  deriving Repr

/-- A toy program: a title and its parts. -/
structure Prog where
  title : String
  parts : Array Part
  deriving Repr

/-- The program the toy front end "reads". -/
def demo : Prog :=
  { title := "demo", parts := #[{ name := "a", code := [1, 2] }, { name := "b", code := [3] }] }

/-- `toy_def id`: `demo` as `id : Prog`, its parts `id.p<i>`, and `id.get_p<i>`. -/
elab "toy_def " id:ident : command => do
  let some title := (reprTerm (← getEnv) demo.title).toOption | throwError "toy_def: title"
  discard <| defProgram "toy_def" id ``Prog ``Part `parts "p" demo.parts fun ids =>
    `({ title := $title, parts := #[$ids,*] })

/-- `toy_prog%`: `demo` as a literal term. -/
elab "toy_prog%" : term => elabRepr "toy_prog%" "the program" demo (mkConst ``Prog)

toy_def toy

example : toy.parts[0]? = some toy.p0 := toy.get_p0
example : toy.parts[1]? = some toy.p1 := toy.get_p1
example : toy.p1.code = [3] := rfl
-- At reducible transparency too: the part is a reducible literal.
example : toy.p0.code = [1, 2] := by with_reducible rfl
example : toy = demo := rfl
example : toy_prog% = demo := rfl

#eval show CommandElabM Unit from do
  match ← getReducibilityStatus ``toy.p0 with
  | .reducible => pure ()
  | _ => throwError "toy.p0 is not reducible"

namespace Other
toy_def toy
end Other

example : Other.toy.parts[1]? = some Other.toy.p1 := Other.toy.get_p1

/-- A value whose `Repr` is not a term. -/
structure NotATerm where
  n : Nat

instance : Repr NotATerm := ⟨fun _ _ => .text ") not a term ("⟩

#eval show CommandElabM Unit from do
  if (reprTerm (← getEnv) (NotATerm.mk 0)).toBool then throwError "re-read a value that is no term"

/-- `bad_term%`: such a value elaborated through `elabRepr`, which reports the parser's error. -/
elab "bad_term%" : term => elabRepr "bad_term%" "the value" (NotATerm.mk 0) (mkConst ``Nat)

/-- error: bad_term%: cannot re-read the value: <input>:1:0: expected term -/
#guard_msgs in
example : Nat := bad_term%

end FVM.Tests.FrontendKit.Literal
