import LLVM2Lean.Kit.VC.Named
import LLVM2Lean.IR.Own.VCGen

/-!
# `llvm_lvcs`: `llvm_lvcgen` with goals and hypotheses named after the IR

`llvm_lvcs [d…] specs [h…] using l…` proves a block of an `ll_def` function as a local triple
(`LTriple stL (fnBody … fn (l, ρ)).run P Q QE D`, possibly under a reducible abbreviation such as
a user's `BT`) by `llvm_lvcgen` with the same clauses, then names what the walk left. It reads the
block under proof and its source with `LLVM2Lean/Kit/VC/Named.lean`.

**Goal tags.** The Core walk tags the goals of the program's end by the walk's `endTag` hook
(`Config.endTag`), here the end's kind: a jump `pure (.error (l, ρ'))` to block `%dst`, a return
`pure (.ok r)`, a raised error `throw e` (UB). The entailment of that end appends its own
components to the tag (a conjunct, a frame), and this pass reads them back:
* `<dst>.inv`: a fact of the cut map at the edge to block `%dst`; `<dst>.dec`: the edge's first
  conjunct when it is an order (`<`, `≤`), the measure's decrease on that edge; `<dst>.frame`:
  the owned resource the cut map asks at that edge, from what the block leaves (a resource
  entailment);
* `ret`, `ret.frame`: the same for the return's postcondition;
* `ub`: a goal of a raised error (an instruction's UB branch), whose target is the error
  assertion's (`False` for a contract that excludes UB);
* `<blk>.<op>`: a side condition of a step's specification the walk did not prove (a hypothesis,
  a precondition), in block `%blk`, by the opcode of the instruction the step runs (`load`,
  `store`, …; the walk's step tag, `Config.stepTag`, `stepTagOf` of `IR/Own/VCGen.lean`);
* `side`: any other goal.
Block names are `labelIdent` of the source label (`%while.body` → `while_body`), or `bb<l>` when
the function's labels are not found (`BlockCtx.blockName`); a repeated tag is numbered `t`, `t_2`,
… in generation order.

**Hypotheses** introduced by the walk get names after the block's terminator condition `%c`
(`BlockSrc.cond`; `cond` when the block or its source is not found): the variable a `match` on the
condition's value introduced is `<c>`, and its equation `<c>_eq` (in a `ub` goal, the poison case's
equation is `ub`); a Boolean fact (`(e = true)`, `¬(e = true)`, …) is `h_<c>`, each one about that
variable, or every one when there is no such `match`. Other hypotheses keep the walk's names (the
existential witnesses of a cut map keep their binder names; the cut map's facts stay inaccessible).

**The walk's normalisation** adds `jumpNames` to the given definitions: an edge's environment
`Env.jump ρ k vs` on a literal `ρ` becomes the literal `ρ.take k ++ vs`, and its equation with a
cut map's `ρ' = #[…, x, …]` is taken apart, so the cut map's existential witnesses are fixed by the
edge's values (an existential is not left for a pure solver to guess).
-/

namespace LLVMKit.VC

open Lean Meta Elab Tactic ProofKit.VC FVM.Memory.VCGen FVM.Memory.SepTactic

/-- An edge's environment on a literal scope, taken apart against a cut map's literal one. -/
def jumpNames : Array Name := #[``LLVM2Lean.IR.Env.jump, ``Array.take_eq_extract,
  ``List.extract_toArray, ``List.extract_eq_take_drop, ``Nat.sub_zero, ``List.drop_zero,
  ``List.take_succ_cons, ``List.take_zero, ``List.append_toArray, ``Array.mk.injEq,
  ``List.cons.injEq, ``LLVM2Lean.IR.Val.int.injEq, ``heq_eq_eq, ``and_assoc, ``exists_and_left,
  ``exists_eq_left', ``exists_and_right, ``exists_eq']

/-- The root of the tags the walk's `endTag` hook sets; the naming pass strips it. -/
def endRoot : Name := `lvcs_end

/-- The root of the tags the walk's `stepTag` hook sets; the naming pass strips it. -/
def stepRoot : Name := `lvcs_step

/-- The tag of the program's end `x`: `<dst>` for a jump to block `dst`, `ret` for a return, `ub`
for a raised error (`endRoot` first). -/
def endTagOf (c : BlockCtx) (x : Expr) : MetaM (Option Name) := do
  let env ← getEnv
  if x.isAppOf ``MonadExcept.throw then return some (endRoot ++ `ub)
  unless x.isAppOfArity ``Pure.pure 4 do return none
  let a ← whnfR (x.getArg! 3)
  if a.isAppOfArity ``Except.ok 3 then return some (endRoot ++ `ret)
  if a.isAppOfArity ``Except.error 3 then
    let p := a.getArg! 2
    if p.isAppOfArity ``Prod.mk 4 then
      if let some l := natLit? (p.getArg! 2) then return some (endRoot ++ c.blockName env l)
    return some (endRoot ++ `jump)
  return none

/-- Name one goal the walk left in block `cur`: its tag (the module doc) and the renamings of the
hypotheses `fresh` (those the walk introduced, in context order). -/
def nameLVC (c : BlockCtx) (cur : Name) (g : MVarId) (fresh : Array LocalDecl) :
    MetaM (Name × List (FVarId × Name)) := g.withContext do
  let env ← getEnv
  let tgt ← whnfR (← instantiateMVars (← g.getType))
  let comps := (← g.getTag).eraseMacroScopes.componentsRev.reverse
  -- the end the goal comes from (`endTagOf`), and what the entailment appended
  let (pfx, rest) : Option Name × List Name := match comps with
    | r :: p :: rest => if r == endRoot then (some p, rest) else (none, [])
    | _ => (none, [])
  -- the measure's decrease is the edge's first conjunct (`runBM_total`'s `m j' < m j ∧ I j'`), an
  -- order; the cut map's facts are under the second
  let isOrder := tgt.isAppOf ``LT.lt || tgt.isAppOf ``LE.le || tgt.isAppOf ``GT.gt ||
    tgt.isAppOf ``GE.ge
  let isDec := isOrder && rest.head? == some `left
  let isFrame := rest.getLast? == some `frame
  let tag := match pfx with
    | some `ub => `ub
    | some p => p ++ (if isFrame then `frame else if isDec then `dec else
        if p == `ret then .anonymous else `inv)
    | none => match comps with
      | r :: op :: _ => if r == stepRoot then cur ++ op else `side
      | _ => `side
  -- hypotheses about the terminator's condition
  let cond := (c.src.bind (·.cond)).map (valueIdent env) |>.getD "cond"
  let mut ren : Array (FVarId × Name) := #[]
  let mut condVar : Option FVarId := none
  for d in fresh do
    let ty ← instantiateMVars d.type
    -- a `match` on the condition's value: `e = PVal.val b` or `e = PVal.poison`
    if let some (_, _, rhs) := ty.consumeMData.eq? then
      if rhs.isAppOfArity ``LLVM2Lean.IR.PVal.val 2 && (rhs.getArg! 1).isFVar &&
          fresh.any (·.fvarId == (rhs.getArg! 1).fvarId!) then
        condVar := some (rhs.getArg! 1).fvarId!
        ren := ren.push ((rhs.getArg! 1).fvarId!, Name.mkSimple cond)
        ren := ren.push (d.fvarId, Name.mkSimple s!"{cond}_eq")
        continue
      if rhs.isAppOf ``LLVM2Lean.IR.PVal.poison && tag == `ub then
        ren := ren.push (d.fvarId, `ub)
        continue
    -- a branch fact: about the matched value when there is one, else the condition itself
    if let some (e, _) := boolFact? ty then
      if condVar.all (e.containsFVar ·) then
        ren := ren.push (d.fvarId, Name.mkSimple s!"h_{cond}")
  return (tag, ren.toList)

/-- `llvm_lvcs [d…] specs [h…] invariants […] using l…`: `llvm_lvcgen` with the same clauses and
`jumpNames`, then the goals tagged and their hypotheses named (the module doc). -/
syntax (name := llvmLvcs) "llvm_lvcs" (" [" term,* "]")? (ppSpace &"specs" " [" term,* "]")?
  (ppSpace &"invariants" " [" lvcgenInv,* "]")? (" using " term,+)? : tactic

/-- The elaborator of `llvm_lvcs`: the target's reducible head unfolded (a user's `BT`), the block
read from it, then `llvm_lvcgen`'s walk with `endTagOf` as the end hook, then `nameLVC` on each goal
left. -/
@[tactic llvmLvcs] def evalLlvmLvcs : Tactic := fun stx => do
  let g ← getMainGoal
  let g ← g.replaceTargetDefEq (← whnfR (← instantiateMVars (← g.getType)))
  replaceMainGoal [g]
  let blk ← g.withContext do blockOf? (← g.getType)
  let env ← getEnv
  let ctx : BlockCtx ← match blk with
    | none => pure {}
    | some (fn, l) => do
      let labels := (fnParts? fn).bind (fun (m, i) => labelsOf? env m i) |>.getD []
      let srcs ← blockSrcs? fn
      pure { labels := labels.toArray, src := srcs.bind (·[l]?) }
  evalTactic (← `(tactic| try llvm_bm_flat))
  withMainContext do
  let before : Std.HashSet FVarId := (← getLCtx).foldl (fun s d => s.insert d.fvarId) {}
  let (keyed, pairs) ← invEntries (clauseArgs stx[3])
  -- the first clause as `llvm_lvcgen` reads it: a global constant by its name, any other term (a
  -- local hypothesis, a proof) as a fact the normal form rewrites with
  let (names, facts) ← argTerms (optSepArgs stx[1])
  let cfg ← Config.make ((← labelled `lvcgen_unfold) ++ LLVM2Lean.IR.Own.Tactic.llvmNames ++
      LLVM2Lean.IR.Own.Tactic.logicNames ++ jumpNames ++ names)
    (← elabLemmas (optSepArgs stx[4])) (← elabLemmas (clauseArgs stx[2])) keyed pairs facts
  let cfg := { cfg with
    endTag := endTagOf ctx
    stepTag := fun x => return (← LLVM2Lean.IR.Own.Tactic.stepTagOf x).map (stepRoot ++ ·) }
  let cur := match blk with
    | some (_, l) => ctx.blockName env l
    | none => `block
  let g ← getMainGoal
  let rest := (← getGoals).drop 1
  let (_, g) ← g.intros
  let left ← extract cfg g
  let mut tags : Array (MVarId × Name) := #[]
  for g in left do
    let fresh := (← g.getDecl).lctx.foldl (fun a d =>
      if d.isImplementationDetail || before.contains d.fvarId then a else a.push d) #[]
    let (tag, ren) ← nameLVC ctx cur g fresh
    tags := tags.push (← renameHyps g ren, tag)
  setTagsUnique tags.toList
  setGoals (tags.toList.map (·.1) ++ rest)

end LLVMKit.VC
