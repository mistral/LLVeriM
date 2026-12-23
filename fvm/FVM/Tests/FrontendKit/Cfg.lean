import FVM.Libraries.FrontendKit.Cfg

/-!
# Tests of `FVM.Libraries.FrontendKit.Cfg`

Hand-made graphs with their expected numbering, dominator tree and predecessors; then a check of
`Cfg.build` against dominance by its definition (`a` dominates `b` iff every path from the entry to
`b` passes through `a`, i.e. `b` is unreachable once `a` is removed) on every graph of up to three
blocks and on a fixed sample of five- and six-block graphs; last, `labelOfOrder`, and the equations
`postorder_eq_fold` and `Cfg.build_labelOf` used to prove the diamond's labels.
-/

open FVM.FrontendKit

namespace FVM.Tests.FrontendKit.Cfg

/-! ## Hand-made graphs -/

-- A straight line.
#guard (Cfg.build #[[1], [2], []]).order == #[0, 1, 2]
#guard (Cfg.build #[[1], [2], []]).idom == #[0, 0, 1]

-- A diamond: the successors are visited in order, so the label after the entry is the second one.
#guard (Cfg.build #[[1, 2], [3], [3], []]).order == #[0, 2, 1, 3]
#guard (Cfg.build #[[1, 2], [3], [3], []]).labelOf == #[some 0, some 2, some 1, some 3]
#guard (Cfg.build #[[1, 2], [3], [3], []]).idom == #[0, 0, 0, 0]
#guard (Cfg.build #[[1, 2], [3], [3], []]).preds == #[[], [0], [0], [1, 2]]

-- A loop `1 → 2 → 1` with the exit `1 → 3`.
#guard (Cfg.build #[[1], [2, 3], [1], []]).order == #[0, 1, 3, 2]
#guard (Cfg.build #[[1], [2, 3], [1], []]).idom == #[0, 0, 1, 1]
#guard (Cfg.build #[[1], [2, 3], [1], []]).preds == #[[], [0, 3], [1], [1]]

-- An unreachable block gets no label.
#guard (Cfg.build #[[2], [2], []]).order == #[0, 2]
#guard (Cfg.build #[[2], [2], []]).labelOf == #[some 0, none, some 1]
#guard (Cfg.build #[[2], [2], []]).idom == #[0, 0]

-- Self-loops, on the entry and on another block.
#guard (Cfg.build #[[0, 1], [1]]).order == #[0, 1]
#guard (Cfg.build #[[0, 1], [1]]).preds == #[[0], [0, 1]]
#guard (Cfg.build #[[0, 1], [1]]).idom == #[0, 0]

-- An irreducible loop `1 ⇄ 2` entered at both blocks: both are dominated by the entry only.
#guard (Cfg.build #[[1, 2], [2], [1]]).idom == #[0, 0, 0]

-- Nested loops: `1 → 2 → 3 → 2`, `3 → 1`, exit `1 → 4`. Labels: raw blocks 0, 1, 4, 2, 3; in raw
-- blocks the immediate dominators are 1 ↦ 0, 2 ↦ 1, 3 ↦ 2, 4 ↦ 1.
#guard (Cfg.build #[[1], [2, 4], [3], [2, 1], []]).order == #[0, 1, 4, 2, 3]
#guard (Cfg.build #[[1], [2, 4], [3], [2, 1], []]).idom == #[0, 0, 1, 1, 3]

-- `dominates` is reflexive and follows the idom chain.
#guard (Cfg.build #[[1], [2, 3], [1], []]).dominates 1 3
#guard (Cfg.build #[[1], [2, 3], [1], []]).dominates 2 2
#guard !(Cfg.build #[[1], [2, 3], [1], []]).dominates 2 3
#guard !(Cfg.build #[[1, 2], [3], [3], []]).dominates 1 3

/-! ## Against dominance by definition -/

/-- The raw blocks reachable from block `0` without entering block `cut`. -/
def reach (succ : Array (List Nat)) (cut : Option Nat) : Array Bool := Id.run do
  let n := succ.size
  let mut seen := Array.replicate n false
  if cut == some 0 || n == 0 then return seen
  seen := seen.set! 0 true
  let mut todo := [0]
  -- each block is pushed at most once
  for _ in [0:n + 1] do
    match todo with
    | [] => break
    | v :: rest =>
      todo := rest
      for w in succ[v]?.getD [] do
        if w < n && !(seen[w]?.getD true) && cut != some w then
          seen := seen.set! w true
          todo := w :: todo
  return seen

/-- `Cfg.build succ` numbers exactly the reachable blocks, consistently in both directions, with
the entry first; every block's immediate dominator has a smaller label; `preds` lists the labels of
the reachable predecessors; and `dominates` agrees with dominance by definition. -/
def agrees (succ : Array (List Nat)) : Bool :=
  let g := Cfg.build succ
  let r := reach succ none
  let n := g.order.size
  let labels := List.range n
  g.order[0]? == some 0 &&
  n == (r.toList.filter id).length &&
  labels.all (fun l => r[g.order[l]!]! && g.labelOf[g.order[l]!]! == some l) &&
  g.labelOf.size == succ.size &&
  (List.range succ.size).all (fun i => (g.labelOf[i]!).isSome == r[i]!) &&
  g.idom.size == n && g.idom[0]? == some 0 &&
  (labels.drop 1).all (fun l => g.idom[l]! < l) &&
  labels.all (fun t =>
    let raw := g.order[t]!
    let want := labels.filter fun s => (succ[g.order[s]!]!).contains raw
    g.preds[t]! == want) &&
  labels.all fun a => labels.all fun b =>
    g.dominates a b == (a == b || !(reach succ (some g.order[a]!))[g.order[b]!]!)

/-- Every successor list over `n` blocks: the subsets of `0, …, n - 1`, in increasing order. -/
def subsets (n : Nat) : List (List Nat) :=
  (List.range (2 ^ n)).map fun m => (List.range n).filter fun i => m >>> i % 2 == 1

/-- Every graph of `n` blocks. -/
def graphs (n : Nat) : List (Array (List Nat)) :=
  (List.range n).foldl (fun gs _ => gs.flatMap fun g => (subsets n).map g.push) [#[]]

#guard (graphs 1 ++ graphs 2 ++ graphs 3).length == 2 + 16 + 512
#guard (graphs 1 ++ graphs 2 ++ graphs 3).all agrees

/-- A fixed sample of graphs of `n` blocks, from a linear congruential generator: each block gets
up to three successors, in the generated order (duplicates included). The count is read from the
generator's high bits: its low two bits cycle, and would give almost every block three. -/
def sample (n count seed : Nat) : List (Array (List Nat)) := Id.run do
  let mut x := seed
  let mut out := []
  for _ in [0:count] do
    let mut g : Array (List Nat) := #[]
    for _ in [0:n] do
      x := (x * 1103515245 + 12345) % 2 ^ 31
      let k := x / 65536 % 4
      let mut ss := []
      for _ in [0:k] do
        x := (x * 1103515245 + 12345) % 2 ^ 31
        ss := ss ++ [x / 16 % n]
      g := g.push ss
    out := g :: out
  return out

-- The sample has blocks of every successor count, exit blocks included.
#guard (List.range 4).all fun k => (sample 5 300 1).any (·.any (·.length == k))
#guard (List.range 4).all fun k => (sample 6 300 2).any (·.any (·.length == k))
#guard (sample 5 300 1).all agrees
#guard (sample 6 300 2).all agrees

/-! ## The labels as an equation -/

-- `labelOfOrder` labels the blocks of the order and leaves the others `none`.
#guard labelOfOrder #[0, 2, 1, 3] 4 == #[some 0, some 2, some 1, some 3]
#guard labelOfOrder #[0, 2] 3 == #[some 0, none, some 1]

/-- The diamond `0 → 1, 0 → 2, 1 → 3, 2 → 3`. -/
def diamond : Array (List Nat) := #[[1, 2], [3], [3], []]

/-- `postorder_eq_fold` lets the kernel compute the post-order. -/
theorem postorder_diamond : postorder diamond 0 = #[3, 1, 2, 0] := by
  rw [postorder_eq_fold]
  decide

/-- `Cfg.build_labelOf` at the diamond: the raw block `1` gets the label `2`, as the `#guard` on
`Cfg.build` above computes, now proved. -/
example : (Cfg.build diamond).labelOf = #[some 0, some 2, some 1, some 3] := by
  rw [Cfg.build_labelOf, postorder_diamond,
    show (#[3, 1, 2, 0] : Array Nat).reverse = #[0, 2, 1, 3] by rw [List.reverse_toArray]; rfl,
    show diamond.size = 4 from rfl]
  simp only [labelOfOrder, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_eq_foldlM, Id.run,
    bind, pure, Functor.map, ForInStep.value]
  decide

end FVM.Tests.FrontendKit.Cfg
