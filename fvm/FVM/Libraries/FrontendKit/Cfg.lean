/-!
# Control-flow graph: reachability, reverse post-order, dominators

A front end of a language with structured scoping by dominance (SSA, for instance) numbers the
reachable blocks of a function in **reverse post-order** (RPO) from the entry, and computes
immediate dominators by iterating to a fixpoint over the blocks in that order. In RPO every block
but the entry comes after its immediate dominator, so a checker can require `idom l < l`;
unreachable blocks get no number (dominance is undefined for them).

The algorithms work on an abstract graph `succ : Array (List Nat)` (raw block index → raw successor
indices) and are total: every loop has an explicit bound on its iterations. Nothing here is meant to
be trusted: the language's checker verifies the resulting certificate (`idom l < l` for every label
but the entry's, and, for each jump, the target's immediate dominator dominates the block that
jumps), so an error here can only make a correct program rejected, never an incorrect one accepted.

**Credits.** The dominator computation, with its `intersect` walk up the dominator tree, is the
iterative algorithm of Cooper, Harvey and Kennedy ("A Simple, Fast Dominance Algorithm", Rice
University technical report TR-06-33870, 2006) (docs: credits, "The front-end toolkit").
-/

namespace FVM.FrontendKit

/-- A function's control-flow graph after numbering its reachable blocks (labels). -/
structure Cfg where
  /-- New label → raw block index; label `0` is the entry. -/
  order : Array Nat
  /-- Raw block index → new label; `none` for unreachable blocks. -/
  labelOf : Array (Option Nat)
  /-- New label → immediate dominator (new label); the entry maps to itself. -/
  idom : Array Nat
  /-- New label → its reachable predecessors (new labels, without duplicates). -/
  preds : Array (List Nat)
  deriving Repr, Inhabited

/-- Post-order of the blocks reachable from `root`, by an explicit-stack depth-first search
(successors visited in order). Each step pushes a block or advances/pops a frame, so
`2 * (blocks + jumps) + 2` steps suffice. -/
def postorder (succ : Array (List Nat)) (root : Nat) : Array Nat := Id.run do
  let fuel := 2 * (succ.size + succ.foldl (· + ·.length) 0) + 2
  let mut visited := (Array.replicate succ.size false).set! root true
  let mut out : Array Nat := #[]
  let mut stack : List (Nat × List Nat) := [(root, succ[root]?.getD [])]
  for _ in [0:fuel] do
    match stack with
    | [] => break
    | (v, []) :: rest =>
      out := out.push v
      stack := rest
    | (v, w :: ws) :: rest =>
      if visited[w]?.getD true then stack := (v, ws) :: rest
      else
        visited := visited.set! w true
        stack := (w, succ[w]?.getD []) :: (v, ws) :: rest
  return out

/-- The nearest common ancestor of `a` and `b` in a partial dominator tree over labels (reverse
post-order numbers): always move the larger label up, until the two meet. -/
def intersect (idom : Array (Option Nat)) : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | fuel + 1, a, b =>
    if a = b then a
    else if a > b then intersect idom fuel ((idom[a]?.join).getD 0) b
    else intersect idom fuel a ((idom[b]?.join).getD 0)

/-- Immediate dominators over labels (reverse post-order numbers), given each label's predecessors.
Iterates towards the fixpoint and stops after at most `n + 2` passes for `n` labels. -/
def dominators (preds : Array (List Nat)) : Array Nat := Id.run do
  let n := preds.size
  let mut idom : Array (Option Nat) := (Array.replicate n none).set! 0 (some 0)
  for _ in [0:n + 2] do
    let mut changed := false
    for b in [1:n] do
      let ps := (preds[b]?.getD []).filter fun p => (idom[p]?.join).isSome
      match ps with
      | [] => pure ()
      | p :: rest =>
        let new := rest.foldl (fun acc q => intersect idom (2 * n + 2) q acc) p
        if idom[b]?.join != some new then
          idom := idom.set! b (some new)
          changed := true
    if !changed then break
  return idom.map (·.getD 0)

/-- Number the reachable blocks in reverse post-order from block `0` and compute immediate
dominators. A function has at least one block, its entry: on an empty graph (`#[]`) `build` writes
an entry for block `0`, which does not exist, and panics. -/
def Cfg.build (succ : Array (List Nat)) : Cfg := Id.run do
  let order := (postorder succ 0).reverse
  let mut labelOf : Array (Option Nat) := Array.replicate succ.size none
  for h : l in [0:order.size] do
    labelOf := labelOf.set! order[l] (some l)
  let mut preds : Array (List Nat) := Array.replicate order.size []
  for h : l in [0:order.size] do
    for s in succ[order[l]]?.getD [] do
      if let some t := labelOf[s]?.join then
        if !(preds[t]?.getD []).contains l then
          preds := preds.modify t (· ++ [l])
  return { order, labelOf, idom := dominators preds, preds }

/-! ## The labels as an equation

`Cfg.build` fills `labelOf` in a loop that reads `order[l]` under its bound, and `postorder` runs a
bounded loop that may `break`. A proof about either needs their loops as plain functions; these
equations give them. They depend on how Lean v4.35.0 elaborates and unfolds these loops, so a
toolchain bump may change their proofs or their statements: the `[a:b]` range is
`Std.Legacy.Range`, whose loop `Std.Legacy.Range.forIn_eq_forIn_range'` turns into a loop over
`List.range'`, which `List.forIn_eq_foldlM` turns into a fold; `Cfg.build`'s loop with a membership
proof (`for h : l in …`) becomes the loop without it by `forIn'_eq_forIn`; and the `do` blocks of
both definitions unfold through `Id.run`, `bind` and `pure` by `rfl`. -/

/-- **The labels of an order**: `n` raw blocks, the raw block `order[l]` labelled `l`, the others
`none`. Provisional. A later entry overwrites an earlier one, and an entry not below `n` is ignored,
as in `Cfg.build`. It is `Cfg.build`'s loop for `labelOf` with `order[l]?.getD 0` in place of
`order[l]` under its bound, so it needs no membership proof (`Cfg.build_labelOf`). -/
def labelOfOrder (order : Array Nat) (n : Nat) : Array (Option Nat) := Id.run do
  let mut labelOf : Array (Option Nat) := Array.replicate n none
  for l in [0:order.size] do
    labelOf := labelOf.set! (order[l]?.getD 0) (some l)
  return labelOf

private theorem labelOf_run_bind {β : Type} (x : Id β) (f : β → Id Cfg) :
    (Id.run (x >>= f)).labelOf = (Id.run (f x)).labelOf := rfl

private theorem labelOf_run_pure (c : Cfg) : (Id.run (pure c)).labelOf = c.labelOf := rfl

private theorem run_bind_pure {β : Type} (x : Id β) : Id.run (x >>= fun a => pure a) = x := rfl

/-- **`Cfg.build`'s labels** are the labels of the reverse post-order from block `0`
(`labelOfOrder`), with no hypothesis. Provisional. The proof relies on Lean v4.35.0's elaboration of
the definition's `do` block and of its loop with a membership proof (`forIn'_eq_forIn`), so a
toolchain bump may change it. -/
theorem Cfg.build_labelOf (succ : Array (List Nat)) :
    (Cfg.build succ).labelOf = labelOfOrder (postorder succ 0).reverse succ.size := by
  simp only [Cfg.build, labelOfOrder]
  rw [labelOf_run_bind, labelOf_run_bind, labelOf_run_pure]
  dsimp only
  rw [run_bind_pure]
  refine forIn'_eq_forIn _ _ _ _ ?_
  intro l h acc
  have hl : l < (postorder succ 0).reverse.size := h.2.1
  rw [Array.getElem?_eq_getElem hl]
  rfl

/-- **`Cfg.build`'s order** is the reverse post-order from block `0`, by definition: the companion
of `Cfg.build_labelOf`, whose right side `postorder_eq_fold` unfolds. Provisional. -/
theorem Cfg.build_order (succ : Array (List Nat)) :
    (Cfg.build succ).order = (postorder succ 0).reverse := rfl

/-- Provisional: the state of `postorder`'s search: the visited flags, the post-order so far, and
the stack of blocks with the successors still to visit. -/
abbrev PostorderState := Array Bool × Array Nat × List (Nat × List Nat)

/-- **One round of `postorder`'s loop**, as a step of a fold: `.done` on an empty stack, where the
loop breaks, and `.yield` with the new state otherwise. Provisional. -/
def postorderStep (succ : Array (List Nat)) (b : PostorderState) : ForInStep PostorderState :=
  match b.2.2 with
  | [] => .done (b.1, b.2.1, b.2.2)
  | (v, []) :: rest => .yield (b.1, b.2.1.push v, rest)
  | (v, w :: ws) :: rest =>
    if b.1[w]?.getD true then .yield (b.1, b.2.1, (v, ws) :: rest)
    else .yield (b.1.set! w true, b.2.1, (w, succ[w]?.getD []) :: (v, ws) :: rest)

/-- Provisional: `postorder`'s state before its loop: only `root` visited, nothing output, `root` on
the stack with all its successors. -/
def postorderInit (succ : Array (List Nat)) (root : Nat) : PostorderState :=
  ((Array.replicate succ.size false).set! root true, #[], [(root, succ[root]?.getD [])])

/-- **`postorder` as a fold** that keeps its `break`: once a round returns `.done`, the fold passes
it on unchanged, so the result is the output at the first `.done` or after the bound, `postorder`'s.
Provisional. The statement names no loop of Lean's; the proof relies on Lean v4.35.0's loops over a
range (`Std.Legacy.Range.forIn_eq_forIn_range'`, `List.forIn_eq_foldlM`), so a toolchain bump may
change it. -/
theorem postorder_eq_fold (succ : Array (List Nat)) (root : Nat) :
    postorder succ root =
      (ForInStep.value ((List.foldlM (m := Id)
        (fun (b : ForInStep PostorderState) (_ : Nat) =>
          match b with
          | .yield b => pure (postorderStep succ b)
          | .done b => pure (.done b))
        (ForInStep.yield (postorderInit succ root))
        (List.range' 0 (2 * (succ.size + succ.foldl (· + ·.length) 0) + 2))))).2.1 := by
  simp only [postorder, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_eq_foldlM,
    Std.Legacy.Range.size, postorderInit, postorderStep, Id.run, bind, pure, Functor.map,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  refine congrArg (fun (x : ForInStep PostorderState) => (ForInStep.value x).2.1) ?_
  refine congrArg (fun F => List.foldlM (m := Id) F _ _) (funext fun b => funext fun _ => ?_)
  cases b <;> rfl

/-- `a` dominates `b` (reflexively): `a` is on `b`'s idom chain. The answer is exact when labels
decrease along the chain (`idom l < l`, the checker's first test); the walk takes at most `b + 1`
steps. -/
def Cfg.dominates (g : Cfg) (a b : Nat) : Bool :=
  go (b + 1) b
where
  /-- The walk up `b`'s idom chain from `x`, bounded by its first argument. -/
  go : Nat → Nat → Bool
    | 0, _ => false
    | fuel + 1, x =>
      if x = a then true
      else if x < a || x = 0 then false
      else go fuel (g.idom[x]?.getD 0)

end FVM.FrontendKit
