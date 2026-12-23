/-!
# Natural loops on an abstract control-flow graph

The loops of a function's control flow, on a graph read through its successors
(`succs : L → List L`) over labels of any type with `BEq`, every search bounded by fuel: the back
edges given a dominance test (`Cfg.dominates` computes one), the natural loops around a label, and
whether the graph is reducible (every cycle runs through an edge to a label that dominates the
edge's source). A barrier call's key, say, counts the iterations of the loops around a
site; reducibility is the condition under which those counts may tell the site's visits apart,
which nothing here proves (docs: front-end toolkit, "Natural loops and reducibility").

**Credits.** The natural loop of a back edge follows A. V. Aho, M. S. Lam, R. Sethi and
J. D. Ullman, *Compilers: Principles, Techniques, and Tools*, 2nd ed., §9.6.6; the test of
reducibility, the characterisation of M. S. Hecht and J. D. Ullman, "Characterizations of
Reducible Flow Graphs", JACM 1974 (docs: credits, "The front-end toolkit").
-/

namespace FVM.FrontendKit

namespace Loops

variable {L : Type} [BEq L]

/-- The labels of `l` without repetitions, first occurrences kept. -/
def dedup (l : List L) : List L :=
  l.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-- The labels reachable from those queued in `todo` through `next`, beside `seen` (which holds
every label queued so far), never entering one `avoid` holds, within `fuel` dequeues. Each label is
queued once. -/
def reachFrom (next : L → List L) (avoid : L → Bool) : Nat → List L → List L → List L
  | 0, _, seen => seen
  | _, [], seen => seen
  | fuel + 1, x :: todo, seen =>
    let new := dedup ((next x).filter fun y => !avoid y && !seen.contains y)
    reachFrom next avoid fuel (todo ++ new) (seen ++ new)

/-- **The back edges** among the edges from `nodes`, as pairs `(u, h)`: the edges `u → h` whose
target dominates their source (`dom h u`). Each closes an iteration of the natural loop of `h`. -/
def backEdges (nodes : List L) (succs : L → List L) (dom : L → L → Bool) : List (L × L) :=
  nodes.flatMap fun u => ((succs u).filter fun h => dom h u).map (u, ·)

/-- **Label `b` is in the natural loop of `h`** (`back`: the back edges): `h` heads a loop, and `b`
is `h` or reaches the source of one of its back edges without passing through `h`, within `fuel`
dequeues. -/
def inLoop (succs : L → List L) (fuel : Nat) (back : List (L × L)) (h b : L) : Bool :=
  let srcs := (back.filter (·.2 == h)).map (·.1)
  !srcs.isEmpty && (b == h || (reachFrom succs (· == h) fuel [b] [b]).any srcs.contains)

/-- **The loops around label `b`**: the headers of the natural loops that contain it. -/
def loopsAround (succs : L → List L) (fuel : Nat) (back : List (L × L)) (b : L) : List L :=
  (dedup (back.map (·.2))).filter fun h => inLoop succs fuel back h b

/-- Peel off, round after round, the labels of `rest` that no edge of `fwd` from `rest` enters:
whether all go within `fuel` rounds, which, with enough fuel, is whether `fwd` has no cycle on
`rest`. -/
def peelAcyclic (fwd : L → List L) : Nat → List L → Bool
  | 0, rest => rest.isEmpty
  | fuel + 1, rest =>
    let free := rest.filter fun v => !rest.any fun u => (fwd u).contains v
    if free.isEmpty then rest.isEmpty else peelAcyclic fwd fuel (rest.filter (!free.contains ·))

/-- **Whether the graph is reducible**, given its forward edges `fwd` (the edges whose target does
not dominate their source): whether the labels reachable from `entry` within `fuel` dequeues form
no cycle of `fwd`, so that every cycle among them runs through an edge whose target dominates its
source. -/
def reducible (entry : L) (succs : L → List L) (fuel : Nat) (fwd : L → List L) : Bool :=
  let reach := reachFrom succs (fun _ => false) fuel [entry] [entry]
  peelAcyclic fwd (reach.length + 1) reach

end Loops

end FVM.FrontendKit
