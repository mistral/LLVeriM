import FVM.Libraries.Memory.WeakModels.Rvwmo
import FVM.Tests.Concurrency.Model.Check
import FVM.Tests.Memory.WeakModels.RvwmoSupport

/-!
# Tests of `FVM.Libraries.Memory.WeakModels.Rvwmo`: rule 2

Modes, threads and litmus shapes of `FVM.Tests.Memory.WeakModels.RvwmoSupport`.
-/

open FVM.Memory.WeakModels

namespace FVM.Tests.Memory.WeakModels.Rvwmo

open FVM.Concurrency FVM.Concurrency.Graph FVM.Tests.Concurrency.Model
open FVM.Concurrency.Check

/-! ## Rule 2

Thread `1` reads `x` twice, first the initial `0`, then thread `2`'s `x := 1`; no write between
them: rule 2 orders the reads. The graph is consistent, and the main axiom with rule 2's pairs added
stays acyclic (`Rvwmo.acyclic_rule2`). -/

def r2Thr : KThr := [rinit 2, [.rd .plain 0 0, .rd .plain 0 1], [.wr .plain 0 1]]
def r2Rf : List (Eid × Eid) := [(⟨1, 0⟩, ⟨0, 0⟩), (⟨1, 1⟩, ⟨2, 0⟩)]
def r2Co : List (Eid × Eid) := [(⟨0, 0⟩, ⟨2, 0⟩)]
abbrev r2G : Graph RvMd Nat Nat Empty := mkG (annot r2Thr) r2Rf r2Co

theorem r2G_wf : r2G.Wf := wfB_iff.mp (by decide +kernel)

theorem r2G_cons : rv.cons .forbidden r2G := cons_of_check (by decide +kernel) (by decide +kernel)

/-- Rule 2 orders thread `1`'s two reads. -/
theorem rule2_edge : Rvwmo.rule2 r2G ⟨1, 0⟩ ⟨1, 1⟩ := by
  refine ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, fun ⟨_, h, hw⟩ => ?_, ⟨rfl, by decide, rfl⟩,
    ⟨0, rfl, rfl⟩, fun w _ h1 h2 _ => ?_, by decide⟩
  · cases h; cases hw
  · obtain ⟨-, h1, -⟩ := h1; obtain ⟨-, h2, -⟩ := h2
    change 0 < w.idx at h1; change w.idx < 1 at h2; omega

/-- The main axiom with rule 2 added stays acyclic on it. -/
theorem rule2_kept :
    Acyclic (Rel.union ((Rvwmo.main : RE RvMd Nat Nat Empty).den r2G) (Rvwmo.rule2 r2G)) :=
  Rvwmo.acyclic_rule2 r2G_wf r2G_cons

end FVM.Tests.Memory.WeakModels.Rvwmo
