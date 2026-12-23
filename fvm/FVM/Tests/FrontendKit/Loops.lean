import FVM.Libraries.FrontendKit.Loops

/-!
# Tests of `FVM.Libraries.FrontendKit.Loops`

A graph over string labels: `a → b → c → b`, `c → d`, with `b` dominating `c`; and an irreducible
one, `a → b`, `a → c`, `b ↔ c`.
-/

open FVM.FrontendKit.Loops

namespace FVM.Tests.FrontendKit.Loops

/-- The successors of the reducible graph. -/
def succs : String → List String
  | "a" => ["b"]
  | "b" => ["c"]
  | "c" => ["b", "d"]
  | _ => []

/-- Its dominance: `a` dominates everything, `b` dominates `c` and `d`, `c` dominates `d`. -/
def dom (x y : String) : Bool :=
  x == y || x == "a" || (x == "b" && (y == "c" || y == "d")) || (x == "c" && y == "d")

/-- The back edges of the reducible graph. -/
def back : List (String × String) := backEdges ["a", "b", "c", "d"] succs dom

#guard back == [("c", "b")]
#guard loopsAround succs 10 back "c" == ["b"] && loopsAround succs 10 back "d" == []
#guard reducible "a" succs 10 fun u => (succs u).filter fun v => !dom v u

/-- The successors of the irreducible graph. -/
def succsIrr : String → List String
  | "a" => ["b", "c"]
  | "b" => ["c"]
  | "c" => ["b"]
  | _ => []

#guard !reducible "a" succsIrr 10 succsIrr

end FVM.Tests.FrontendKit.Loops
