import FVM.Tests.Concurrency.Model.Check
import FVM.Tests.Memory.WeakModels.RvwmoSupport

/-!
# RVWMO on the rest of the litmus suite: swaps

`2+2Swap` and `SWAP-LR-SC`. Sources as in `FVM.Tests.Memory.WeakModels.RvwmoLitmus`.
-/

open FVM.Concurrency.Check (verdict Allowed)

namespace FVM.Tests.Memory.WeakModels.Rvwmo

open FVM.Concurrency FVM.Tests.Concurrency.Model
open FVM.Concurrency.Check

/-- `2+2Swap`: Sometimes (two updates per thread); each update reads the write just
coherence-before it. -/
def swap22 : KThr := [rinit 2, [.upd (.amo false false) 0 1 2, .upd (.amo false false) 1 0 1],
  [.upd (.amo false false) 1 1 2, .upd (.amo false false) 0 0 1]]
def swap22rf : List (Eid × Eid) :=
  [(⟨1, 0⟩, ⟨2, 1⟩), (⟨1, 1⟩, ⟨0, 1⟩), (⟨2, 0⟩, ⟨1, 1⟩), (⟨2, 1⟩, ⟨0, 0⟩)]
def swap22co : List (Eid × Eid) := [(⟨0, 0⟩, ⟨2, 1⟩), (⟨0, 0⟩, ⟨1, 0⟩), (⟨2, 1⟩, ⟨1, 0⟩),
  (⟨0, 1⟩, ⟨1, 1⟩), (⟨0, 1⟩, ⟨2, 0⟩), (⟨1, 1⟩, ⟨2, 0⟩)]

theorem swap22_allowed :
    Allowed .forbidden rv (annot swap22) [(⟨2, 1⟩, ⟨1, 0⟩), (⟨1, 1⟩, ⟨2, 0⟩)] := by
  refine ⟨mkG (annot swap22) swap22rf swap22co, rfl, wfB_iff.mp (by decide +kernel), ?_,
    cons_of_check (by decide +kernel) (by decide +kernel)⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · show ((⟨2, 1⟩ : Eid), (⟨1, 0⟩ : Eid)) ∈ swap22co
    decide
  · show ((⟨1, 1⟩ : Eid), (⟨2, 0⟩ : Eid)) ∈ swap22co
    decide

/-- `SWAP-LR-SC` (Always, over runs where both split read-modify-writes succeed): both reads reading
the initial value is not an outcome; one pair after the other is. -/
def swapBoth0 : KThr := [rinit 2, [.rd lr0 0 0, .wr sc0 0 1], [.rd lr0 0 0, .wr sc0 0 2]]
def swapSeq : KThr := [rinit 2, [.rd lr0 0 0, .wr sc0 0 1], [.rd lr0 0 1, .wr sc0 0 2]]
example : verdict (annot swapBoth0 (rmw := lrscD)) .forbidden rv [] = some false := by
  decide +kernel
example : verdict (annot swapSeq (rmw := lrscD)) .forbidden rv [(⟨1, 1⟩, ⟨2, 1⟩)] = some true := by
  decide +kernel

end FVM.Tests.Memory.WeakModels.Rvwmo
