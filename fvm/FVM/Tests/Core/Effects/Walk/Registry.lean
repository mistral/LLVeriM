import FVM.Core.Effects.Walk.Registry

/-!
# Tests for `FVM.Core.Effects.Walk.Registry`

The registry on a toy property of binary trees, apart from any monad: registered lemmas are applied
backwards (`semwalk`), the most specific first (`semwalk_step`); a last resort (`@[semwalk low]`)
is not a rule, and `semwalk_last` keeps its split only if the walk then closes every goal it leaves,
whose side goals the discharger closes; otherwise it leaves the goal whole. It closes the main goal
and keeps the others. That the lemmas of a family elaborate in parallel is tested on `SemM`
(`FVM.Tests.Core.Effects.Walk`).
-/

namespace FVM.Tests.Core.Effects.Walk.Registry

/-- Binary trees. -/
inductive Tree where
  | leaf
  | node (l r : Tree)

/-- The number of nodes. -/
def Tree.nodes : Tree → Nat
  | .leaf => 0
  | .node l r => l.nodes + r.nodes + 1

/-- Every tree is built from leaves and nodes: a toy property with one rule per constructor. -/
inductive Built : Tree → Prop where
  | leaf : Built .leaf
  | node {l r : Tree} : Built l → Built r → Built (.node l r)

/-- One node over two leaves, as a lemma of its own: more specific than `Built.node`. -/
theorem built_cherry : Built (.node .leaf .leaf) := .node .leaf .leaf

attribute [semwalk] Built.leaf Built.node built_cherry

/-- Built, with at most one node: a product of two properties. -/
def Small (t : Tree) : Prop := Built t ∧ t.nodes ≤ 1

/-- The product from its components, at a leaf only: a last resort. -/
@[semwalk low] theorem Small.intro {t : Tree} (h₁ : Built t) (h₂ : t.nodes ≤ 1) : Small t :=
  ⟨h₁, h₂⟩

/-- **The rules applied backwards**: the walk builds a tree from its rules. -/
example : Built (.node (.node .leaf .leaf) (.node .leaf (.node .leaf .leaf))) := by semwalk

/-- **The most specific rule first**: one step closes the goal by `built_cherry`; `Built.node` would
leave two goals. -/
example : Built (.node .leaf .leaf) := by semwalk_step

/-- **A last resort is not a rule**: no step applies to `Small`; the walk splits it at the end,
and the discharger closes the bound. -/
example : Small (.node .leaf .leaf) := by
  fail_if_success semwalk_step
  semwalk (disch := decide)

/-- **A split that leaves an open goal is rolled back**: the tree is built, but it has two nodes,
so the bound fails and the goal stays whole. -/
example (h : False) : Small (.node .leaf (.node .leaf .leaf)) := by
  semwalk (disch := decide)
  guard_target =ₛ Small (.node .leaf (.node .leaf .leaf))
  exact h.elim

/-- **`semwalk_last` keeps the other goals**: it closes the main goal, and the second one stays
open. -/
example : Small .leaf ∧ Built (.node .leaf .leaf) := by
  refine ⟨?_, ?_⟩
  semwalk_last (disch := decide)
  guard_target =ₛ Built (.node .leaf .leaf)
  semwalk

end FVM.Tests.Core.Effects.Walk.Registry
