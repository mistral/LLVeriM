import LLVM2Lean.IR.Spec
import LLVM2Lean.Frontend.LLDef

/-!
# Benchmark B1 proofs: shared definitions

`call_of_unrooted_body` lifts the fixed-side body proofs through `Module.call_of_body_unrooted`,
without a module-wide `norecurse` restriction. `ET` (`LLVM2Lean/IR/Spec/Call.lean`) is total
correctness: no outcome (UB, `unsupported`, ill-formed) and no divergence.
The two lemmas, `total_forces_at` and `outcome_refutes_at` from the empty state, turn a
total-correctness theorem about a buggy function into a refutation of the case's property for it:
the run from the empty state has one result, which the property would have to accept.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR

namespace BenchProofs.B1

variable {w : Who}

/-- Lift a root-free body contract from arbitrary caller state. The callee must not be active;
unrelated `norecurse` functions in the containing module are allowed. The body also receives
`InCallR`, so callers of an internal helper can track the active function stack. -/
theorem call_of_unrooted_body {mdl : Module} {g : FnId} {fn : Func} {args : List Val}
    {tys : List Ty} (hg : mdl.funcs[g]? = some fn) (hok : entryOKr {} fn args {} = true)
    (hnr : rootsNeeded {} fn {} args = false)
    (hargs : ∀ mem, ArgsOKr mem (argPairs fn.paramAttrs args)) (s₀ : St)
    {Q : Ret → SemM.Assn St Event}
    (hbody : Triple (runBM (fnBody {} mdl (Module.call {} mdl) g fn) (0, args.toArray))
      (fun _ s _ => TopFrameEmpty s.mem ∧ InCall s₀ s ∧ InCallR g s₀ s) Q ET) :
    Triple (Module.call {} mdl ⟨.fn g, args, tys, {}⟩)
      (fun _ s _ => s = s₀ ∧ g ∉ s.active) Q ET :=
  ⟨fun o s h ⟨hs, hna⟩ =>
    (Module.call_of_body_unrooted (A := fun _ => True) (C := fun _ => True) (tys := tys)
      hg hok (by trivial) hnr (fun _ h => h) (fun mem _ => hargs mem) s₀
      (fun _ => ⟨fun o s h ⟨_, ht, hi, hir, _⟩ => hbody.le_wp o s h ⟨ht, hi, hir⟩⟩)).le_wp
      o s h ⟨hs, NorecOK.of_not_mem hna, trivial, trivial⟩⟩

/-- The empty state: no active function, only the null block. -/
def stEmpty : St := { mem := Mem.empty }

/-- A total-correctness result `r₁` must satisfy any partial-correctness postcondition `Q` proved
from the same precondition, as long as some state satisfies it (here: no active function). -/
theorem total_forces {c : M Ret} {r₁ : Ret} {Q : Ret → Prop}
    (h₁ : ⦃fun _ s _ => s.active = []⦄ c ⦃fun r _ _ _ => r = r₁; ET⦄)
    (h₂ : ⦃fun _ s _ => s.active = []⦄ c ⦃fun r _ _ _ => Q r; EF⦄) : Q r₁ :=
  total_forces_at stEmpty rfl h₁ h₂

/-- The run of `c` ends in an outcome satisfying `U` (e.g. UB) and never returns: then no
partial-correctness, outcome-free postcondition holds. -/
theorem outcome_refutes {c : M Ret} {U : Outcome → Prop} {Q : Ret → Prop}
    (h₁ : ⦃fun _ s _ => s.active = []⦄ c
      ⦃fun _ _ _ _ => False; ((fun o _ _ => U o), DivPost.total)⦄)
    (h₂ : ⦃fun _ s _ => s.active = []⦄ c ⦃fun r _ _ _ => Q r; EF⦄) : False :=
  outcome_refutes_at stEmpty rfl h₁ h₂

/-- A state with one frame, as after entering a function from the empty state. -/
def s₁ : St := enterSt {} 0 {} { mem := Mem.empty }

theorem s₁_frames : s₁.mem.frames ≠ [] := by simp [s₁]

end BenchProofs.B1
