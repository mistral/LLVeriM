import LLVM2Lean.ProofKit.Eval.Diag

/-!
# Tests of `LLVM2Lean.ProofKit.Eval.Diag`: the kernel's verdict and `eval_decide`

Each kind of verdict on a closed Boolean term (`true`, `false`, stuck on an opaque constant, on the
`USize` arithmetic of a hash map, on a free variable), and `eval_decide`'s messages for a false
claim and for a goal stuck on an opaque constant.
-/

namespace ProofKitTests.Eval

open Lean Meta Elab Term ProofKit.Eval

/-- An opaque function: the kernel cannot unfold it. -/
opaque blackBox : Nat → Nat

/-- The kind of the kernel's verdict on `e`, and the stuck head when stuck. -/
def verdictKind (e : Expr) : MetaM String := do
  match ← kernelVerdict e with
  | .isTrue => return "true"
  | .isFalse => return "false"
  | .error _ => return "error"
  | .stuck path =>
    match (path.back?.map (·.getAppFn) : Option Expr) with
    | some (.const c _) => return s!"stuck at {c}"
    | some (.fvar _) => return "stuck at a free variable"
    | _ => return "stuck"

/-- The verdict on a closed Boolean term given as syntax. -/
def verdictOf (stx : Term) : TermElabM String := do
  let e ← elabTermEnsuringType stx (mkConst ``Bool)
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  verdictKind e

/-- info: "true" -/
#guard_msgs in #eval show TermElabM String from do verdictOf (← `(decide (2 + 2 = 4)))

/-- info: "false" -/
#guard_msgs in #eval show TermElabM String from do verdictOf (← `(decide (2 + 2 = 5)))

/-- info: "stuck at ProofKitTests.Eval.blackBox" -/
#guard_msgs in #eval show TermElabM String from do verdictOf (← `(decide (blackBox 1 = 2)))

/-- info: "stuck at System.Platform.getNumBits" -/
#guard_msgs in #eval show TermElabM String from do
  verdictOf (← `(decide (((∅ : Std.HashMap Nat Nat).insert 1 3).getD 1 0 = 3)))

/-- info: "stuck at mixHash" -/
#guard_msgs in #eval show TermElabM String from do
  verdictOf (← `(decide (((∅ : Std.HashMap (Nat × Nat) Nat).insert (1, 2) 3).getD (1, 2) 0 = 3)))

/-- info: "stuck at a free variable" -/
#guard_msgs in #eval show MetaM String from do
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    verdictKind (← mkDecide (← mkEq (← mkAdd n (mkNatLit 1)) (mkNatLit 3)))

/-- A tree map reduces in the kernel (`Mem.contents` is one). -/
example : ((∅ : Std.ExtTreeMap Nat Nat compare).insert 1 3).getD 1 0 = 3 := by eval_decide

example : 2 ^ 10 = 1024 := by eval_decide

/-- error: the claim is false: the kernel reduces the goal to `false` -/
#guard_msgs in
example : 2 + 2 = 5 := by eval_decide

-- a goal the kernel is stuck on: the message names the constant, why it does not unfold, the
-- innermost stuck term and the eliminators waiting on it
/--
error: the kernel is stuck on the goal: `blackBox` is an opaque constant (`opaque`, `@[extern]`, or a `partial def`): the kernel never unfolds it.
Innermost stuck term:
  blackBox 1
Waiting on it (last 2 eliminators, innermost last): `Nat.rec` ← `blackBox`
-/
#guard_msgs in
example : blackBox 1 = 2 := by eval_decide

-- the kernel under free variables: the sides compute without inspecting `f` or `n`
example (f : Nat → Nat) (n : Nat) : (List.replicate 3 (f n)).length + 2 ^ 10 = 1027 := by
  kernel_rfl

end ProofKitTests.Eval
