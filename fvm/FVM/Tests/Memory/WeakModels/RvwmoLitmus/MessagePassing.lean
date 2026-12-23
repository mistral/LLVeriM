import FVM.Tests.Concurrency.Model.Check
import FVM.Tests.Memory.WeakModels.RvwmoSupport

/-!
# RVWMO on the rest of the litmus suite: message passing

`MP+porlrl+poaqaq`, `MP+poxxs` and `MP+fence.w.w+fence.tso`. Sources as in
`FVM.Tests.Memory.WeakModels.RvwmoLitmus`.
-/

open FVM.Concurrency.Check (verdict Allowed)

namespace FVM.Tests.Memory.WeakModels.Rvwmo

open FVM.Concurrency FVM.Tests.Concurrency.Model
open FVM.Concurrency.Check

/-- `MP+porlrl+poaqaq`: Never (rules 5, 6) -/
def mpRlAq : KThr := [rinit 2, [.wr (.acc false true) 0 1, .wr (.acc false true) 1 1],
  [.rd (.acc true false) 1 1, .rd (.acc true false) 0 0]]
example : verdict (annot mpRlAq) .forbidden rv [] = some false := by decide +kernel

/-- `MP+poxxs`: Sometimes (split read-modify-writes order nothing across locations) -/
def mpXX : KThr := [rinit 2,
  [.rd lr0 0 0, .wr sc0 0 1, .rd lr0 1 0, .wr sc0 1 1],
  [.rd lr0 1 1, .wr sc0 1 1, .rd lr0 0 0, .wr sc0 0 0]]
def mpXXd : List (Eid × Eid) :=
  [(⟨1, 0⟩, ⟨1, 1⟩), (⟨1, 2⟩, ⟨1, 3⟩), (⟨2, 0⟩, ⟨2, 1⟩), (⟨2, 2⟩, ⟨2, 3⟩)]
/-- The witness: thread `1`'s read of `x` reads thread `2`'s write, thread `2`'s read of `y` reads
thread `1`'s, the other reads read the initial values. -/
def mpXXrf : List (Eid × Eid) :=
  [(⟨1, 0⟩, ⟨2, 3⟩), (⟨1, 2⟩, ⟨0, 1⟩), (⟨2, 0⟩, ⟨1, 3⟩), (⟨2, 2⟩, ⟨0, 0⟩)]
def mpXXco : List (Eid × Eid) := [(⟨0, 0⟩, ⟨2, 3⟩), (⟨0, 0⟩, ⟨1, 1⟩), (⟨2, 3⟩, ⟨1, 1⟩),
  (⟨0, 1⟩, ⟨1, 3⟩), (⟨0, 1⟩, ⟨2, 1⟩), (⟨1, 3⟩, ⟨2, 1⟩)]

theorem mpXX_allowed : Allowed .forbidden rv (annot mpXX (rmw := mpXXd)) [(⟨2, 3⟩, ⟨1, 1⟩)] := by
  refine ⟨mkG (annot mpXX (rmw := mpXXd)) mpXXrf mpXXco, rfl, wfB_iff.mp (by decide +kernel), ?_,
    cons_of_check (by decide +kernel) (by decide +kernel)⟩
  intro p hp
  simp only [List.mem_singleton] at hp
  subst hp
  show ((⟨2, 3⟩ : Eid), (⟨1, 1⟩ : Eid)) ∈ mpXXco
  decide

/-- `MP+fence.w.w+fence.tso`: Never -/
def mpTso : KThr :=
  [rinit 2, [.wr .plain 0 1, .fence (.fence false true false true), .wr .plain 1 1],
    [.rd .plain 1 1, .fence .tso, .rd .plain 0 0]]
example : verdict (annot mpTso) .forbidden rv [] = some false := by decide +kernel

end FVM.Tests.Memory.WeakModels.Rvwmo
