import LLVM2Lean.ProofKit.VC.Tags

/-! Tests of `LLVM2Lean.ProofKit.VC.Tags`: identifiers from source names and unique tags. -/

open Lean Meta ProofKit.VC

run_meta do
  let env ← getEnv
  for (s, pre, want) in [("while.body", "bb", "while_body"), ("5", "bb", "bb5"), ("", "v", "v"),
      ("a-b$c", "v", "a_b_c"), ("return", "bb", "return_"), ("if", "bb", "if_"),
      ("entry", "bb", "entry")] do
    let got := identComponent env s pre
    unless got == want do throwError "identComponent {s}: {got}, expected {want}"

run_meta do
  unless suffixTag `a.b 2 == `a.b_2 do throwError "suffixTag"
  let gs ← (List.range 3).mapM fun _ => return (← mkFreshExprMVar (mkConst ``True)).mvarId!
  setTagsUnique (gs.map (·, `ub))
  let tags ← gs.mapM (·.getTag)
  unless tags == [`ub, `ub_2, `ub_3] do throwError "setTagsUnique: {tags}"
