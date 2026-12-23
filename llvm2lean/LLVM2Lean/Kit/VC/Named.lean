import LLVM2Lean.Kit.VC.Labels
import LLVM2Lean.IR.Spec.Tactic

/-!
# Reading the block a goal is about, for the named-VC pass

What `llvm_lvcs` (`LLVM2Lean/Kit/VC/OwnNamed.lean`) reads from a goal to name the goals `llvm_lvcgen`
leaves: the block under proof (`blockOf?`: the function literal `M.f<i>` and the label `l` of the
`fnBody … fn (l, ρ)` in the target), its source (`BlockCtx`, from the `ll_def` text through
`blockSrcs?` of `LLVM2Lean/Kit/VC/Labels.lean`), a block's name (`BlockCtx.blockName`, `labelIdent` of its
source label: `%while.body` → `while_body`), and the branch facts (`boolFact?`).
-/

namespace LLVMKit.VC

open Lean Meta Elab Tactic ProofKit.VC

/-- A natural-number literal: a raw literal or `OfNat.ofNat _ n _`. -/
def natLit? (e : Expr) : Option Nat :=
  match e with
  | .lit (.natVal n) => some n
  | _ => if e.isAppOfArity ``OfNat.ofNat 3 then
      match e.getArg! 1 with
      | .lit (.natVal n) => some n
      | _ => none
    else none

/-- A block label a goal states, as its number: a numeral, or a name whose definition unfolds to
one, such as `llvm_labels`' `M.f<i>.L.<block>` (`LLVM2Lean/Kit/VC/Labels.lean`) or a prover's own
definition. `none` for a label that is not closed, such as a variable. -/
def labelOf? (e : Expr) : MetaM (Option Nat) := do
  if let some n := natLit? e then return some n
  return natLit? (← whnfD e)

/-- The block a goal is about: the function literal's constant and the label `l` of the
`fnBody … fn (l, ρ)` in its target (after unfolding reducible definitions such as a user's `BT`),
a numeral or a name for one (`labelOf?`). -/
def blockOf? (t : Expr) : MetaM (Option (Name × Nat)) := do
  let t ← whnfR (← instantiateMVars t)
  let isFnBody (e : Expr) : Bool := match e.getAppFn with
    | .const (.str _ "fnBody") _ => e.getAppNumArgs ≥ 6
    | _ => false
  let some e := t.find? isFnBody | return none
  -- The function literal is the first constant argument `M.f<i>`, the block the first pair after
  -- it whose label reads as a number (implicit arguments may come first, state arguments after).
  let args := e.getAppArgs
  let some k := args.findIdx? (fun a => match a with
      | .const c _ => (fnParts? c).isSome
      | _ => false) | return none
  let .const fn _ := args[k]! | return none
  let some l ← (args.extract (k + 1) args.size).findSomeM? (fun a =>
      if a.isAppOfArity ``Prod.mk 4 then labelOf? (a.getArg! 2) else pure none) | return none
  return some (fn, l)

/-- What the naming pass knows about the block under proof. -/
structure BlockCtx where
  /-- The source labels of the function, by label (`M.labels_f<i>`). -/
  labels : Array String := #[]
  /-- The source block under proof, when its `ll_def` text was found. -/
  src : Option BlockSrc := none

/-- The name of block `l`: `labelIdent` of its source label, or `bb<l>` without one. -/
def BlockCtx.blockName (c : BlockCtx) (env : Environment) (l : Nat) : Name :=
  Name.mkSimple (match c.labels[l]? with
    | some s => labelIdent env s
    | none => s!"bb{l}")

/-- The Boolean expression of a branch fact and its polarity: `e = true` and `¬(e = false)` are
positive, `e = false` and `¬(e = true)` negative. -/
def boolFact? (t : Expr) : Option (Expr × Bool) :=
  let t := t.consumeMData
  let (neg, t) := if t.isAppOfArity ``Not 1 then (true, t.appArg!.consumeMData) else (false, t)
  match t.eq? with
  | some (ty, e, v) => if ty.isConstOf ``Bool then some (e, v.isConstOf ``Bool.true != neg) else none
  | none => none

end LLVMKit.VC
