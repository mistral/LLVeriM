import FVM.Tests.Memory.WeakModels.Support

/-!
# Tests of `FVM.Libraries.Memory.WeakModels.Coh`

Load buffering (`LB+rlx`, each read reads the other thread's later write) is consistent under
both coherence-only formulations, has a `po ∪ rf` cycle, and so is never built: neither model is
porf-acyclic, and neither split form is truncation-exact (docs: graphs and models, "Split
models and truncation-exactness"). The SC-per-location formulation has the causal axiom: it keeps
load buffering and rejects the support module's graphs with a cycle through a causal edge; so do
RC11 and the happens-before formulation, which keep the causal axiom with no visibility (they accept
the agent that reads no write of its spawner).
-/

open FVM.Memory.WeakModels

namespace FVM.Tests.Memory.WeakModels

open FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model
open FVM.Concurrency.Check

def lbThr : Thr := [init 2, [.rd .rlx 0 1, .wr .rlx 1 1], [.rd .rlx 1 1, .wr .rlx 0 1]]
def lbRf : List (Eid × Eid) := [(⟨1, 0⟩, ⟨2, 1⟩), (⟨2, 0⟩, ⟨1, 1⟩)]
def lbCo : List (Eid × Eid) := [(⟨0, 0⟩, ⟨2, 1⟩), (⟨0, 1⟩, ⟨1, 1⟩)]
abbrev GLB : Gr := mkG lbThr lbRf lbCo

theorem GLB_wf : GLB.Wf := wfB_iff.mp (by decide +kernel)
theorem GLB_coh : coh.cons .forbidden GLB := cons_of_check (by decide +kernel) (by decide +kernel)
theorem GLB_cohLoc : cohLoc.cons .forbidden GLB :=
  cons_of_check (by decide +kernel) (by decide +kernel)

/-- The load-buffering cycle. -/
theorem GLB_cycle : ¬ Acyclic GLB.porf := by
  intro h
  have s1 : GLB.porf ⟨1, 0⟩ ⟨1, 1⟩ := .inl (.single
      (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, by decide⟩)))
  have s2 : GLB.porf ⟨1, 1⟩ ⟨2, 0⟩ := .inr (by decide)
  have s3 : GLB.porf ⟨2, 0⟩ ⟨2, 1⟩ := .inl (.single
      (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, by decide⟩)))
  have s4 : GLB.porf ⟨2, 1⟩ ⟨1, 0⟩ := .inr (by decide)
  exact h _ (.tail (.tail (.tail (.single s1) s2) s3) s4)

example : ¬ Built ((Coh.cat11 : Cat Mo Nat Nat Empty).toModel .forbidden) GLB := fun h =>
  GLB_cycle ((Coh.built_iff_porf _ _ _).mp h).2.2

example : ¬ Built ((Coh.locCat : Cat Mo Nat Nat Empty).toModel .forbidden) GLB := fun h =>
  GLB_cycle ((Coh.built_iff_porf_loc _ _).mp h).2.2

example : ¬ (SplitModel.ofCat .forbidden coh trueFin).TruncExact := fun h =>
  GLB_cycle (h.porf.porf GLB GLB_wf GLB_coh)

example : ¬ (SplitModel.ofCat .forbidden cohLoc trueFin).TruncExact := fun h =>
  GLB_cycle (h.porf.porf GLB GLB_wf GLB_cohLoc)

/-- Coherence-only's split form is checked on the whole graph: `GLB` is well-formed and consistent
under it but not built under its `pre`, so "consistent = built under `pre`, then `fin`"
(`SplitModel.cons_iff_built_pre`) needs `pre` porf-acyclic, which this `pre` is not. -/
example : GLB.Wf ∧ (SplitModel.ofCat .forbidden coh trueFin).cons GLB ∧
    ¬ Built (SplitModel.ofCat .forbidden coh trueFin).preModel GLB :=
  ⟨GLB_wf, ⟨GLB_coh, trivial⟩, fun h => GLB_cycle h.porf_acyclic⟩

/-- RC11 rejects it, by its no-thin-air axiom only. -/
example : ¬ rc11.cons .forbidden GLB := fun h =>
  GLB_cycle (GraphModel.PorfAcyclic.porf (m := rc11.toModel .forbidden) GLB GLB_wf h)

/-- Visibility through `spawn`, in the happens-before formulation, on `G0`. -/
example : G0.Sees ⟨2, 0⟩ ⟨0, 0⟩ :=
  Coh.sees_of_hb G0_wf (Coh.rc11_iff.mp G0_rc11).1 (RC11.po_sub_hb _ _ _ G0_po_spawn)
    ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ ⟨0, rfl, rfl⟩

/-! ## The causal axiom

The SC-per-location formulation has the causal axiom (`Coh.locCat`): it still accepts load
buffering (`GLB_cohLoc`), a cycle of `po ∪ rf` through no causal edge, and rejects the graphs of
the support module whose read takes a write every run makes after it, through an agent's unordered
spawn or a detach. -/

example : ¬ cohLoc.cons .forbidden GAg := fun h => GAg_not_causal (h.2.2 _ (by simp [Coh.locCat]))
example : ¬ cohLoc.cons .forbidden GDt := fun h => GDt_not_causal (h.2.2 _ (by simp [Coh.locCat]))

/-- It accepts the agent that reads no write of its spawner. -/
example : cohLoc.cons .anyValue GNV := cons_of_check (by decide +kernel) (by decide +kernel)

/-- **RC11 and the happens-before formulation have the causal axiom too**: they reject the agent's
and the detach's graphs, and accept the agent that reads no write of its spawner. -/
example : ¬ rc11.cons .forbidden GAg := fun h => GAg_not_causal (h.2.2 _ (by simp [RC11.cat]))
example : ¬ rc11.cons .forbidden GDt := fun h => GDt_not_causal (h.2.2 _ (by simp [RC11.cat]))
example : rc11.cons .anyValue GNV := cons_of_check (by decide +kernel) (by decide +kernel)
example : ¬ coh.cons .forbidden GAg := fun h => GAg_not_causal (h.2.2 _ (by simp [Coh.cat]))
example : ¬ coh.cons .forbidden GDt := fun h => GDt_not_causal (h.2.2 _ (by simp [Coh.cat]))
example : coh.cons .anyValue GNV := cons_of_check (by decide +kernel) (by decide +kernel)

/-- **Without it, RC11's other axioms accept the agent's graph**: no synchronisation orders the
agent's write before the read, and `po ∪ rf` has no cycle. -/
example : ({ rc11 with axs := rc11.axs.dropLast } : Cat Mo Nat Nat Empty).cons .forbidden GAg :=
  cons_of_check (by decide +kernel) (by decide +kernel)

end FVM.Tests.Memory.WeakModels
