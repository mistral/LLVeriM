import Lean.Elab.Tactic
import FVM.Core.Effects.Walk

/-!
# A walk generic in the property it proves (docs: refinement, "Calls refine")

A property of computations that FVM's walker knows (`Reloc`, `Fixes f`) is proved of a definition
by unfolding it and walking its body. The structural rules (`bind`, `map`, the loops, the
registered lemmas of the definitions below) are the property's `semwalk` registrations. What
differs from one property to the next is the state: which side condition a `get` or a `modify`
asks, and which leaves the registry's keys miss. `walk_with` takes those two as tactics and
supplies the rest:

* `walk_have` takes a `have` at the head of a `do` block without inlining it. A join point (a
  function into the monad), a local helper or a computation is walked once, then stays abstract
  under the hypothesis that it has the property; another value is generalized. `dsimp only` would
  inline each join point into both branches of the `if` or `match` before it, so that a block of
  `k` such statements is walked `2^k` times. `TicksSem.lean`'s `tick_read_have` is the same step
  for `TickReadAt`.
* `walk_hyp` closes a goal by a hypothesis whose conclusion is the same property: a join point's,
  an induction hypothesis, an assumption on a leaf.
* `walk_with (state := s) (leaf := l)` tries, at each goal: `s`, `walk_have`, one registered rule,
  `walk_hyp`, an assumption, `split`, `l`, then `dsimp only`. The state rule comes first so that a
  `get`'s or a `modify`'s side condition is closed before `semwalk` splits its matches or unfolds
  its record updates (`FVM/Core/Effects/Walk/Registry.lean`'s order), after which `rfl` no longer
  applies. `walk_have` acts only on goals of the property the walk started from
  (`walk_have_at`): a side condition the state rule could not close (an `Eq` whose right-hand side
  is a `have`) is left as it is, for the author to see and prove.
* `reloc_comm`, the simp set of the commuting lemmas: each states that a function of the state
  the walk meets commutes with the internal counter, for the side conditions of a `get` or a
  `modify` at `Reloc`. A lemma joins it by the attribute.

Nothing here names LLVM: it is a candidate for FVM's walker kit.
-/

/-- **The commuting lemmas** of the `Reloc` walk: `f (atInt s t) = atInt (f s) t`, rewritten in a side
condition of `reloc_get_bind` or `reloc_modify` before `rfl` (`simp only [reloc_comm]`), every
instance at once. -/
register_simp_attr reloc_comm

namespace LLVM2Lean.IR.Walk

open Lean Meta Elab Tactic

/-- **A `have` at the head of the computation, taken whole.** The goal is a property `P .. x`
whose last argument `x` is `have n := v; b`. A `v` that is a computation, or a function into
computations (a join point, a local helper), gives two goals: `P .. (v ys)` for all its arguments
`ys`, and `P .. (b jp)` for an abstract `jp` under the hypothesis `∀ ys, P .. (jp ys)`. Any other
`v` is generalized: `P .. (b n)` for every `n`. `P`'s other explicit arguments are kept, its
implicit ones inferred again, so that a helper of another result type gets its own instance. -/
elab "walk_have" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    let .const head _ := tgt.getAppFn | throwError "walk_have: the goal has no head constant"
    let args := tgt.getAppArgs
    let some x := args.back? | throwError "walk_have: the goal is not a property of a computation"
    let .letE n t v b _ := x.headBeta | throwError "walk_have: no `have`"
    let info ← getFunInfoNArgs tgt.getAppFn args.size
    let kept := (args.pop.zip info.paramInfo.pop).filterMap fun (a, p) =>
      if p.isExplicit then some a else none
    let prop (c : Expr) : MetaM Expr := mkAppM head (kept.push c)
    let hyp (f : Expr) : MetaM Expr :=
      forallTelescope t fun ys _ => do mkForallFVars ys (← prop (mkAppN f ys))
    let jp? ← observing? do
      let hkTy ← hyp v
      let hbTy ← withLocalDeclD n t fun jp => do
        withLocalDeclD `hjp (← hyp jp) fun hjp => do
          mkForallFVars #[jp, hjp] (← prop (b.instantiate1 jp))
      pure (hkTy, hbTy)
    match jp? with
    | some (hkTy, hbTy) =>
      let hk ← mkFreshExprSyntheticOpaqueMVar hkTy
      let hb ← mkFreshExprSyntheticOpaqueMVar hbTy
      g.assign (mkApp2 hb v hk)
      replaceMainGoal [(← hk.mvarId!.intros).2, (← hb.mvarId!.intros).2]
    | none =>
      let hbTy ← withLocalDeclD n t fun y => do mkForallFVars #[y] (← prop (b.instantiate1 y))
      let hb ← mkFreshExprSyntheticOpaqueMVar hbTy
      g.assign (mkApp hb v)
      replaceMainGoal [(← hb.mvarId!.intros).2]

/-- **A hypothesis of the goal's property closes it**: a local `∀ .., P ..` whose conclusion has
the goal's head constant `P`, applied with no goal left over. -/
elab "walk_hyp" : tactic => do
  let g ← getMainGoal
  let some head := (← instantiateMVars (← g.getType)).getAppFn.constName?
    | throwError "walk_hyp: the goal has no head constant"
  let done ← g.withContext do
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let concl ← forallTelescope (← instantiateMVars d.type) fun _ b => pure b.getAppFn
      unless concl.isConstOf head do continue
      let ok ← observing? do
        let gs ← g.apply d.toExpr
        unless gs.isEmpty do throwError "walk_hyp: goals left"
      if ok.isSome then return true
    return false
  if done then replaceMainGoal [] else throwError "walk_hyp: no hypothesis applies"

/-- **`walk_have` on goals of the property `p` only**: a goal whose head constant is another (an
`Eq` side condition left open) is refused, so that the walk does not generalize its `have`s into a
goal that no longer holds. -/
elab "walk_have_at " p:ident : tactic => do
  let tgt := (← instantiateMVars (← (← getMainGoal).getType)).cleanupAnnotations
  unless tgt.getAppFn.isConstOf p.getId do
    throwError "walk_have_at: the goal is not of the walked property {p.getId}"
  evalTactic (← `(tactic| walk_have))

/-- **The walk of a property**, given its state rule `s` (a `get`'s and a `modify`'s lemma, each
with its side condition closed at once) and its extra leaves `l` (rules the registry's keys miss).
Goals it cannot decompose are left open. -/
syntax (name := walkWith) "walk_with" " (" &"state" " := " tacticSeq ")"
  (" (" &"leaf" " := " tacticSeq ")")? : tactic

/-- The walk's loop at the property `p`, the head constant of the goal it starts from. -/
def walkLoop (p : Name) (s l : TSyntax ``Lean.Parser.Tactic.tacticSeq) : TacticM Unit := do
  let h := mkIdent p
  evalTactic (← `(tactic| repeat' (first
    | ($s) | walk_have_at $h | semwalk_step | walk_hyp | assumption | split | ($l) | dsimp only)))

/-- The head constant of the main goal: the property the walk proves. -/
def walkedProperty : TacticM Name := do
  let some p := (← instantiateMVars (← (← getMainGoal).getType)).cleanupAnnotations.getAppFn.constName?
    | throwError "walk_with: the goal has no head constant"
  return p

elab_rules : tactic
  | `(tactic| walk_with (state := $s) (leaf := $l)) => do
    walkLoop (← walkedProperty) s l
  | `(tactic| walk_with (state := $s)) => do
    walkLoop (← walkedProperty) s (← `(tacticSeq| fail "no leaf rule"))

end LLVM2Lean.IR.Walk
