import FVM.Core.Effects.Walk.Registry

/-!
# The walk with a computed index (docs: effects layer, "FVM.Core.Effects.Walk.Index")

Some properties of computations carry an index the proof computes: a bound on what a run emits,
the shape of the log it appends (docs: effects layer, "A computed index"). Such a property `P S x`
is proved of a definition by computing the index of each part of its body: at a bind, the first
part's index followed by the rest's; at a branch, the join of the branches'. `semwalk_idx` is
`semwalk` (`FVM.Core.Effects.Walk.Registry`) with that computation, from rules of three shapes
registered with `@[semwalk]`:

* **exact rules**, whose conclusion computes the index from the premises' (`P (seq a b) (x >>= f)`,
  `P (sup a b) (if c then x else y)`, `P nil (pure v)`), and the leaves, one per definition
  (`P a (X ..)`);
* **residual rules**, whose conclusion has any index (`P S (x >>= f)` from `P a x`, the rest at
  what is left of `S` after `a`, and `seq a (res S a) ≤ S`);
* **one monotonicity rule as a last resort** (`@[semwalk low]`: `P S x` from `P a x` and `a ≤ S`).

A goal whose index is a metavariable is **synthesised**: rules are looked up by unification
(`candidatesUnify`), so an exact rule or leaf applies and assigns the index. A goal whose index is
known is **checked**: rules are looked up by matching (`candidates`), the most specific first, and
the first that applies is kept, with no backtracking. An exact rule matches only an index of its
conclusion's form, which it splits syntactically: at a bind whose index is `seq c d`, the first
part is checked at `c` and the rest at `d`, a split the walk may fail to close where the residual
would close it (such a bind is checked at the residual by applying the residual rule by hand).
At a bind whose index has another form, the residual rule applies (the first part synthesised, the
rest checked at the residual); at a branch, `split` (both branches checked at the same index); at a
leaf whose index differs from the goal's, the monotonicity rule, which synthesises the leaf's index
and leaves the comparison to the discharger. So joins are computed only in synthesised parts (the
first part of a bind), and only where an exact rule says how: a `match` there is not split (a split
would check every branch at the first branch's index) and is left open.
-/

namespace FVM.Walk

open Lean Meta Elab Tactic

/-- One step of the computed-index walk on `g`: the first registered rule that applies at reducible
transparency, looked up by unification when the goal has a metavariable (its index is synthesised),
by matching otherwise; the binders of each new goal introduced. Fails when none applies. -/
def stepIdx (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let cs ← if tgt.hasExprMVar then candidatesUnify tgt else candidates false tgt
  for n in cs do
    let s ← saveState
    try
      let gs ← withReducible <| g.apply (← mkLemmaConst n)
      return ← gs.mapM fun g' => withReducible (introAll g')
    catch _ =>
      s.restore
  throwError "semwalk_idx: no registered rule applies to{indentExpr tgt}"

/-- Apply one registered rule or leaf of `semwalk_idx` to the main goal. -/
elab "semwalk_idx_step" : tactic => do
  replaceMainGoal (← stepIdx (← getMainGoal))

/-- Fails when the main goal has a metavariable: a goal whose index is being synthesised is not
split. -/
elab "semwalk_idx_closed" : tactic => do
  if (← instantiateMVars (← getMainTarget)).hasExprMVar then
    throwError "semwalk_idx: the goal's index is not known yet"

/-- **The walk with a computed index**: `semwalk` whose goals with an unknown index are synthesised
by unification, whose goals with a known index are split at branches, and whose last resort
(the monotonicity rule) is kept only if the walk then closes every goal it leaves; the discharger,
when given, closes the comparisons of indices and the side goals no rule matches. -/
syntax (name := semwalkIdx) "semwalk_idx" (" (" &"disch" " := " tacticSeq ")")? : tactic

/-- Apply one registered last resort to the main goal, whose index is known, and walk the goals it
leaves with `semwalk_idx` to the end: it succeeds only if they are all closed, and changes nothing
otherwise. -/
syntax (name := semwalkIdxLast) "semwalk_idx_last" (" (" &"disch" " := " tacticSeq ")")? :
  tactic

/-- The elaborator of `semwalk_idx_last`. -/
@[tactic semwalkIdxLast] def evalSemwalkIdxLast : Tactic := fun stx => do
  let walk ← match stx with
    | `(tactic| semwalk_idx_last (disch := $d)) => `(tactic| semwalk_idx (disch := $d))
    | _ => `(tactic| semwalk_idx)
  let g ← getMainGoal
  let rest := (← getGoals).tail
  let tgt ← instantiateMVars (← g.getType)
  -- A goal whose index is being synthesised takes no last resort: the walk would not end.
  if tgt.hasExprMVar then throwError "semwalk_idx: the goal's index is not known yet"
  for n in ← candidates true tgt do
    let s ← saveState
    try
      let gs ← g.withContext do
        let gs ← withReducible <| g.apply (← mkLemmaConst n)
        gs.mapM fun g' => withReducible (introAll g')
      setGoals gs
      evalTactic (← `(tactic| all_goals ($walk; done)))
      setGoals rest
      return
    catch _ =>
      s.restore
  throwError "semwalk_idx: no last resort closes{indentExpr tgt}"

macro_rules
  | `(tactic| semwalk_idx) => `(tactic| repeat' (first
      | semwalk_idx_step
      | assumption
      | (semwalk_idx_closed; split)
      | dsimp only
      | semwalk_idx_last))
  | `(tactic| semwalk_idx (disch := $d)) => `(tactic| repeat' (first
      | semwalk_idx_step
      | assumption
      | (semwalk_idx_closed; split)
      | dsimp only
      | semwalk_idx_last (disch := $d)
      | ($d)))

end FVM.Walk
