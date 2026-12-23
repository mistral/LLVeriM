import FVM.Tests.Core.Memory.ProgTotal
import FVM.Core.Memory.LoopInv

/-!
# Tests for `FVM.Core.Memory.LoopInv`

Cut maps from their parts, on the two-block control-flow graph `cfg2` of
`FVM.Tests.Core.Memory.Prog` (through the lens `memL`):

* the cut map `cutOf F G R` with the functional part `F` the hole alone at every label, no fact on
  the state (`G` is `True`), and the cell owned at some value (`R`): the graph proved total through
  `lvcgen`, which unfolds `cutOf` like any definition given to it (`cfg2_cutOf`);
* a label that is no cut point, its functional part `False`, closed by `LTriple.of_cutOf_false`
  (`not_cut`).
-/

namespace FVM.Tests.Core.Memory.LoopInv

open FVM FVM.SemM FVM.Memory FVM.Tests.Core.Memory.Toy FVM.Tests.Core.Memory.Bridge
  FVM.Tests.Core.Memory.ProgUnknown FVM.Tests.Core.Memory.Prog FVM.Tests.Core.Memory.ProgTotal
  MemModel MProp

/-- The cell `l` owned at some value: the owned resource of `cfg2`'s cut map. -/
def cellAny (l : Nat × Nat) : MProp Nat (Nat × Nat) Nat Nat := fun r => ∃ v, cellPt l Perm.full v r

/-- **The graph, total, at a cut map built by `cutOf`**: the hole alone at every label, at the
jumps `.inl j` and at the return `.inr ()`, no fact on the state. The cut map is given to
`invariants [..]` as a function of the label, the oracles, the state, the history and the owned
part, and `lvcgen` unfolds `cutOf` with the definitions given to it. -/
theorem cfg2_cutOf (l : Nat × Nat) (QE : QA) (j : Bool × Unit) :
    LTriple memL (runBM (cfg2 l) j) (fun _ _ _ r => cellAny l r) (fun _ _ _ _ r => cellAny l r) QE
      DivPost.total := by
  lvcgen [cutOf, cellAny] invariants
    [fun x o s hi r => cutOf (J := Bool × Unit ⊕ Unit) (fun _ K => K) (fun _ => True) (cellAny l)
      x o s hi r,
     fun j => if j.1 then 0 else 1]

/-- **A label that is no cut point** (`LTriple.of_cutOf_false`): its functional part is `False`,
so any program meets any postcondition from it. -/
theorem not_cut (l : Nat × Nat) (QE : QA) (D : DivPost Unit) :
    LTriple memL (cfg2 l (true, ())).run
      (cutOf (fun j K => if j.1 then False else K) (fun _ => True) (cellAny l) (true, ()))
      (fun _ _ _ _ _ => False) QE D :=
  LTriple.of_cutOf_false fun _ h => by simp at h

end FVM.Tests.Core.Memory.LoopInv
