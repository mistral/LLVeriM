import FVM.Tests.Concurrency.Model.Check
import FVM.Tests.Memory.WeakModels.RvwmoSupport

/-!
# Tests of `FVM.Libraries.Memory.WeakModels.Rvwmo`: not porf-acyclic

Modes, threads and litmus shapes of `FVM.Tests.Memory.WeakModels.RvwmoSupport`. RVWMO keeps load
buffering and, by the causal axiom, rejects load buffering through an asynchronous agent.
-/

open FVM.Concurrency.Check (not_holds_of_check Allowed allowed_of_verdict not_allowed_of_verdict)

namespace FVM.Tests.Memory.WeakModels.Rvwmo

open FVM.Concurrency FVM.Concurrency.Graph FVM.Tests.Concurrency.Model
open FVM.Concurrency.Check

/-! ## RVWMO is not porf-acyclic

The LB graph (no dependencies) is consistent and has a `po ∪ rf` cycle, so no split form of RVWMO
has a `pre` that implies porf-acyclicity: the in-order judgement, which needs a truncation-exact
model, does not apply, and a language bound to RVWMO is judged on whole runs (docs: graphs and
models, "Split models and truncation-exactness"). -/

def lbRf : List (Eid × Eid) := [(⟨1, 0⟩, ⟨2, 1⟩), (⟨2, 0⟩, ⟨1, 1⟩)]
def lbCo : List (Eid × Eid) := [(⟨0, 0⟩, ⟨2, 1⟩), (⟨0, 1⟩, ⟨1, 1⟩)]
abbrev lbG : Graph RvMd Nat Nat Empty := mkG (annot lb) lbRf lbCo

theorem lbG_wf : lbG.Wf := wfB_iff.mp (by decide +kernel)

theorem lbG_cons : rv.cons .forbidden lbG := cons_of_check (by decide +kernel) (by decide +kernel)

theorem lbG_cycle : ¬ Acyclic lbG.porf := by
  intro h
  have s : ∀ t, lbG.poStep ⟨t, 0⟩ ⟨t, 1⟩ → lbG.porf ⟨t, 0⟩ ⟨t, 1⟩ := fun _ hs => Or.inl (.single hs)
  have s1 : lbG.porf ⟨1, 0⟩ ⟨1, 1⟩ := s 1
      (Graph.poStep_iff_union.mpr (Or.inl ⟨rfl, by decide, rfl⟩))
  have s2 : lbG.porf ⟨2, 0⟩ ⟨2, 1⟩ := s 2
      (Graph.poStep_iff_union.mpr (Or.inl ⟨rfl, by decide, rfl⟩))
  have r1 : lbG.porf ⟨1, 1⟩ ⟨2, 0⟩ := Or.inr rfl
  have r2 : lbG.porf ⟨2, 1⟩ ⟨1, 0⟩ := Or.inr rfl
  exact h ⟨1, 0⟩ (.tail (.tail (.tail (.single s1) r1) s2) r2)

/-- **RVWMO is not porf-acyclic.** -/
theorem not_porfAcyclic : ¬ (rv.toModel .forbidden).PorfAcyclic :=
  fun h => lbG_cycle (h.porf lbG lbG_wf lbG_cons)

/-- The forbidden LB with data dependencies, as a statement about graphs. -/
theorem lb_data_forbidden : ¬ Allowed .forbidden rv (annot lb (data := lbD)) [] :=
  not_allowed_of_verdict (by decide +kernel)

/-- MP without fences is allowed: some consistent graph exists. -/
theorem mp_allowed : Allowed .forbidden rv (annot mp) [] :=
  allowed_of_verdict (by decide +kernel)

/-! ## The causal axiom

RVWMO has the causal axiom: it keeps load buffering (`lbG_cons`), a `po ∪ rf` cycle through no
causal edge, and rejects load buffering through an asynchronous agent: thread `0` reads `x = 1`,
then starts thread `1` with a spawn that orders nothing, and thread `1` writes `x := 1`, the write
the read takes. -/

def agKThr : KThr := [[.rd .plain 0 1, .spawn 1 .unsync], [.wr .plain 0 1]]
abbrev agG : Graph RvMd Nat Nat Empty := mkG (annot agKThr) [(⟨0, 0⟩, ⟨1, 0⟩)] []

theorem agG_not_causal : ¬ (Cat.causalAx : Ax RvMd Nat Nat Empty).holds agG :=
  not_holds_of_check (by decide +kernel) (by decide +kernel)

example : ¬ rv.cons .forbidden agG := fun h =>
  agG_not_causal (h.2.2 _ (by simp [_root_.FVM.Memory.WeakModels.Rvwmo.cat]))

/-- Without the axiom, RVWMO's other axioms accept it: the read before the spawn is no `ppo` edge
to the agent's write. -/
example : ({ rv with axs := rv.axs.dropLast } : Cat RvMd Nat Nat Empty).cons .forbidden agG :=
  cons_of_check (by decide +kernel) (by decide +kernel)

end FVM.Tests.Memory.WeakModels.Rvwmo
