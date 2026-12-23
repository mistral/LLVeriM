import Lean

/-!
# Naming the goals and hypotheses a VC generator leaves

Lean's `vcgen` tags its goals `vc1`, `vc2`, … in generation order and leaves the hypotheses it
introduces inaccessible (`h✝`), so a proof addresses them by position (`case vc7`, `rename_i`). A
wrapper that knows where each goal comes from renames them after the generator ran; this module
gives it the generic parts, free of any program notion:

* `identComponent`: a Lean name component from a source name (`while.body` → `while_body`);
* `setTagsUnique`: tag goals, numbering repeated tags `t`, `t_2`, `t_3`, …;
* `renameHyps`: give accessible names to hypotheses of a goal.
-/

namespace ProofKit.VC

open Lean Meta

/-- A Lean name component from a source name: every character other than a letter, a digit or
`_` becomes `_`, a name that is empty or starts with a digit gets `pre` in front (`5` → `bb5` with
`pre = "bb"`), and a name that is a Lean token (`return`, `if`) gets a trailing `_`. -/
def identComponent (env : Environment) (s : String) (pre : String) : String := Id.run do
  let mut out := ""
  for c in s.toList do
    out := out.push (if c.isAlphanum || c == '_' then c else '_')
  match out.toList with
  | [] => out := pre
  | c :: _ => if c.isDigit then out := pre ++ out
  if ((Parser.getTokenTable env).find? out).isSome then out := out ++ "_"
  return out

/-- `t` with `_k` appended to its last component (`a.b` → `a.b_2`). -/
def suffixTag (t : Name) (k : Nat) : Name :=
  match t with
  | .str p s => .str p s!"{s}_{k}"
  | _ => t ++ Name.mkSimple s!"_{k}"

/-- Tag each goal with its name; the second and later goals with the same name get `_2`, `_3`, …
(`suffixTag`), so that every tag is unique and the first keeps the plain name. -/
def setTagsUnique (gs : List (MVarId × Name)) : MetaM Unit := do
  let mut seen : Std.HashMap Name Nat := {}
  for (g, t) in gs do
    let k := seen.getD t 0
    seen := seen.insert t (k + 1)
    g.setTag (if k == 0 then t else suffixTag t (k + 1))

/-- Rename hypotheses of `g`: each `(fvarId, name)` pair in order, a repeated name numbered
`name_2`, … as by `setTagsUnique`. Returns the goal with the renamed context. -/
def renameHyps (g : MVarId) (rs : List (FVarId × Name)) : MetaM MVarId := do
  let mut g := g
  let mut seen : Std.HashMap Name Nat := {}
  for (f, n) in rs do
    let k := seen.getD n 0
    seen := seen.insert n (k + 1)
    g ← g.rename f (if k == 0 then n else suffixTag n (k + 1))
  return g

end ProofKit.VC
