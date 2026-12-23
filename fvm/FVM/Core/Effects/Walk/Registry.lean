import Lean.Attributes
import Lean.ScopedEnvExtension
import Lean.Meta.DiscrTree
import Lean.Meta.Tactic.Apply
import Lean.Meta.Tactic.Intro
import Lean.Elab.Tactic.Basic

/-!
# The walker's registry (docs: effects layer, "FVM.Core.Effects.Walk.Registry")

The registry of closure rules and leaves of the walker `semwalk` (docs: effects layer, "The
registry"). A property of computations (no divergence, no outcome of a kind, a part of the state
kept, …) is proved of a definition by decomposing its body: binds, maps, loops over lists, case
splits, down to leaves whose lemma is known. `semwalk` does that decomposition. It reads the rules
from one registry, the `@[semwalk]` attribute: a lemma whose conclusion is the property of a term,
applied backwards. The closure rules of a property (`bind`, `map`, `mapM`, …) and its leaves (one
lemma per definition) are registered the same way.

**Indexed by statement.** The registry is a discrimination tree over the lemmas' conclusions: the
property is the head of the key and the definition the next symbol, so a goal finds its rules by
one lookup, whatever the number of lemmas registered. Registration reads only the lemma's statement
(`getConstVal`), never its proof, and the walker instantiates a lemma from its statement too. So a
lemma registered after another one's proof is started does not wait for that proof: the proofs of
a family elaborate in parallel (`FVM.Tests.Core.Effects.Walk`), unlike leaves added as `macro_rules`
alternatives, which define a macro after each lemma and so wait for its proof.

**The walk** (`semwalk`): `repeat'` of a registered rule (tried at reducible transparency, the most
specific first, the binders of each new goal introduced), a hypothesis, `split`, `dsimp only`, and
last a last resort (`@[semwalk low]`), which is kept only if the walk then closes every goal it
leaves (`semwalk_last`): the product of properties is split into its components at a leaf, and stays
whole at a goal the walk cannot decompose. The optional discharger `semwalk (disch := tac)` closes
the side conditions no rule matches (an outcome that is not of the kind a property excludes, say).
Goals it cannot decompose are left open.

**Imports.** The registry imports the parts of `Lean` it uses (attributes, scoped extensions,
discrimination trees, `apply`, the tactic monad), not `Lean` itself: every module that walks
imports it, and the whole of `Lean` costs each of them about 1 GB of memory and 4 s of loading, the
narrowed set about 0.2 GB and 0.3 s.
-/

namespace FVM.Walk

open Lean Meta Elab Tactic

/-- A registry entry: a lemma, the key path of its conclusion, and whether it is a last resort. -/
structure Entry where
  /-- The discrimination-tree keys of the lemma's conclusion. -/
  keys : Array DiscrTree.Key
  /-- The lemma. -/
  name : Name
  /-- A last resort (`@[semwalk low]`): tried only once no other rule, hypothesis, `split` or
  `dsimp only` applies. -/
  low : Bool
  deriving Inhabited

/-- The registry: the conclusions of the registered lemmas, each with the number of its keys that
are not wildcards (the more specific rule is tried first), in two discrimination trees, the rules
and the last resorts. -/
structure Rules where
  /-- The rules, tried first. -/
  rules : DiscrTree (Name × Nat) := {}
  /-- The last resorts. -/
  last : DiscrTree (Name × Nat) := {}
  deriving Inhabited

/-- The number of keys of a path that are not wildcards. -/
def specificity (keys : Array DiscrTree.Key) : Nat :=
  keys.foldl (fun n k => if k == .star then n else n + 1) 0

/-- The walker's registry. -/
initialize walkExt : SimpleScopedEnvExtension Entry Rules ←
  registerSimpleScopedEnvExtension {
    addEntry := fun d e =>
      let v := (e.name, specificity e.keys)
      if e.low then { d with last := d.last.insertKeyValue e.keys v }
      else { d with rules := d.rules.insertKeyValue e.keys v }
    initial := {}
  }

/-- The constant of a registered lemma, with fresh universe metavariables. Reads the statement
only, so that it never waits for an asynchronous proof. -/
def mkLemmaConst (n : Name) : MetaM Expr := do
  let info ← getConstVal n
  return mkConst n (← info.levelParams.mapM fun _ => mkFreshLevelMVar)

/-- The key path of a lemma's conclusion, read from its statement. The telescope reduces at
reducible transparency, as `introAll`, `candidates` and `apply` do on the goal side: the binders
that a reducible head hides (`TickRead`, `∀ s, TickReadAt …`) are opened on both sides, and a
property or triple wrapped in a plain `def` stays whole on both, keyed by its own head and the
definition it is about. At default transparency the telescope would open such a `def` too:
`SemM.NoDiv x o`, a `def` equal to `∀ s, ∃ l y, …`, would be keyed `Exists …`, losing the property
and the definition, and no `NoDiv` goal would find its rules (the `NoDiv` walks of
`FVM.Tests.Core.Effects.Walk` would fail). And the rules found share the goal's keys
and are applied at reducible transparency, which does not unfold a program defined by `def`, so a
lemma about one definition is not unified with a goal about another by unfolding both. -/
def lemmaKeys (n : Name) : MetaM (Array DiscrTree.Key) := withReducible do
  let (_, _, concl) ← forallMetaTelescopeReducing (← getConstVal n).type
  DiscrTree.mkPath concl

initialize registerBuiltinAttribute {
  name := `semwalk
  descr := "a closure rule or leaf of the walker `semwalk`, applied backwards to a goal that \
    matches its conclusion; `@[semwalk low]` makes it a last resort"
  add := fun decl stx kind => do
    -- `low` is a priority: below the default, the lemma is a last resort.
    let low := (← getAttrParamOptPrio stx[1]) < eval_prio default
    MetaM.run' do walkExt.add { keys := ← lemmaKeys decl, name := decl, low } kind
}

/-- The registered lemmas whose conclusion matches the goal, the most specific first. -/
def candidates (last : Bool) (tgt : Expr) : MetaM (Array Name) := withReducible do
  let r := walkExt.getState (← getEnv)
  let c ← (if last then r.last else r.rules).getMatch tgt
  return (c.qsort fun a b => a.2 > b.2).map (·.1)

/-- The registered rules whose conclusion unifies with `tgt`, whose metavariables are wildcards
(an index a specialised walker computes from the lemma it finds), the most specific first. -/
def candidatesUnify (tgt : Expr) : MetaM (Array Name) := withReducible do
  let c ← (walkExt.getState (← getEnv)).rules.getUnify tgt
  return (c.qsort fun a b => a.2 > b.2).map (·.1)

/-- Introduce the binders of a goal: its syntactic ones, then those a reducible head hides
(a property defined as `∀ s, …`), as long as their domain is not a proposition (a negation or a
`≠` stays whole, for the discharger). -/
partial def introAll (g : MVarId) : MetaM MVarId := do
  let (_, g) ← g.intros
  match ← whnfR (← instantiateMVars (← g.getType)) with
  | .forallE _ d _ _ =>
    if ← isProp d then return g
    let (_, g) ← g.intro1
    introAll g
  | _ => return g

/-- One step of the walk on `g`: apply the first registered lemma that applies at reducible
transparency, and introduce the binders of each new goal. Fails when none applies. -/
def step (last : Bool) (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  for n in ← candidates last tgt do
    let s ← saveState
    try
      let gs ← withReducible <| g.apply (← mkLemmaConst n)
      return ← gs.mapM fun g' => withReducible (introAll g')
    catch _ =>
      s.restore
  throwError "semwalk: no registered rule applies to{indentExpr tgt}"

/-- Apply one registered rule or leaf of `semwalk` to the main goal. -/
elab "semwalk_step" : tactic => do
  replaceMainGoal (← step false (← getMainGoal))

/-- **The walker**: decompose the goal with the registered rules (`@[semwalk]`) down to leaves and
hypotheses, splitting matches and `if`s and unfolding `have`s on the way, then the last resorts
(`@[semwalk low]`); the discharger, when given, closes what no rule matches. Goals it cannot
decompose are left open. -/
syntax (name := semwalk) "semwalk" (" (" &"disch" " := " tacticSeq ")")? : tactic

/-- Apply one registered last resort of `semwalk` (`@[semwalk low]`) to the main goal, and walk
the goals it leaves to the end: it succeeds only if they are all closed, and changes nothing
otherwise. So a product is split into its components only at a leaf that each component closes,
and a goal the walk cannot decompose stays whole for the proof that follows. -/
syntax (name := semwalkLast) "semwalk_last" (" (" &"disch" " := " tacticSeq ")")? : tactic

/-- The elaborator of `semwalk_last`. -/
@[tactic semwalkLast] def evalSemwalkLast : Tactic := fun stx => do
  let walk ← match stx with
    | `(tactic| semwalk_last (disch := $d)) => `(tactic| semwalk (disch := $d))
    | _ => `(tactic| semwalk)
  let g ← getMainGoal
  -- The other open goals, restored once the main goal is closed (`replaceMainGoal []`).
  let rest := (← getGoals).tail
  let tgt ← instantiateMVars (← g.getType)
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
  throwError "semwalk: no last resort closes{indentExpr tgt}"

macro_rules
  | `(tactic| semwalk) =>
    `(tactic| repeat' (first | semwalk_step | assumption | split | dsimp only | semwalk_last))
  | `(tactic| semwalk (disch := $d)) =>
    `(tactic| repeat' (first | semwalk_step | assumption | split | dsimp only |
      semwalk_last (disch := $d) | ($d)))

end FVM.Walk
