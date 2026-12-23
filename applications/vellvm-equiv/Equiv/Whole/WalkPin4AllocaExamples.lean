import Equiv.Whole.WalkPin4Alloca
import Equiv.Sim.InstrF3AllocaSimExamples

/-!
# Rule 6 for the pinned `alloca` arm

This file applies `WalkPin4Alloca.alloca_sim4P` to the concrete `%p = alloca i32, align 4` of
`InstrF3.AllocaSimExamples` at its concrete function-entry state (`σE`, `sE`, `μE`, empty locals,
empty scope, the zero oracles, the walk's configuration `{}`):

* **Instance** `allocaP_ok4AP`: alternatives 2 (UB) and 3 (excused) are refuted there, so
  `alloca_sim4P` gives a `CodeOk4AP`, i.e. `CodeOk4A {}` with the stretch's machine run
  `InstsRunL`. Alternative 2 fails because LLVM2Lean's block `alloca; br label %0` jumps
  (`AllocaSimExamples.lstep_not_ub`). Alternative 3 fails because `ExcusedI4`'s F3 part is
  `AllocaSimExamples.not_excused_entry`, and its malloc, access and memory-intrinsic parts say
  nothing of an `alloca`.
* `allocaP_run_push`: the instance's post-environment is the entry environment with one pushed
  value (`run_iP_push`: the only constructor at an `alloca` is `InstsRunL.alloca`, then `.nil`).
* **Mutation** `not_run_alloca_twice`: the one-`alloca` stretch does not run to an environment with
  two pushed values (`InstsRunL` pins `ρ'`).
* **Mutation through `CodeOk4AP`** `not_ok4AP_twice`: at the same entry state, no `CodeOk4AP` of
  the stretch (the conclusion `alloca_sim4P` produces in `allocaP_ok4AP`) has a post-environment with
  two pushed values. `CodeOk4A {}` alone does not pin `ρ'`; the `InstsRunL` conjunct does.
-/

namespace Equiv.Whole.WalkPin4AllocaExamples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open Equiv.Bridge (MemMap VState)
open Equiv.Sim.InstrF3.ExcusedExamples (xp al4)
open Equiv.Sim.InstrF3.AllocaSimExamples
open LLVM2Lean.IR (Env Inst Func Module St Val)
open FVM (Orc)
open Equiv.Whole.WalkPin4 (CodeSim4AP CodeOk4AP InstsRunL)

set_option autoImplicit false

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- Vellvm's globals at the entry: none. -/
def genvE : Vellvm.Semantics.Handlers.Global.global_env := Maps.empty

/-- **`alloca_sim4P` at the entry state.** -/
theorem allocaP_sim4AP :
    CodeSim4AP mE 0 fnE 0 Orc.zero genvE μE [] #[] none Maps.empty #[] σE sE
      [((.IId xp, .INSTR_Alloca (.DTYPE_Base (.DTYPE_I 32)) [al4]), [])] [iP] :=
  WalkPin4Alloca.alloca_sim4P 0 fnE 0 Orc.zero genvE (Equiv.Sim.Instr.EnvRel.nil _ _) hI
    ⟨rfl, rfl⟩ (by simp) hw hM (Equiv.Sim.LocalsLive4.LocalsLive4.of3 hL) hA hVf hfr

/-- **Instance (reached `CodeOk4AP`)**: alternatives 2 and 3 do not apply at the entry state. -/
theorem allocaP_ok4AP : ∃ (μ' : MemMap) (l' : local_env) (ρ' : Env) (σ' : VState) (s' : St),
    CodeOk4AP mE 0 fnE 0 Orc.zero genvE μE [] #[] none Maps.empty #[] σE sE
      [((.IId xp, .INSTR_Alloca (.DTYPE_Base (.DTYPE_I 32)) [al4]), [])] [iP] μ' l' ρ' σ' s' := by
  rcases allocaP_sim4AP with h | ⟨msg, why, s', -, hL'⟩ | ⟨pre1, post, vi, isp1, isp2, μ1, l1, ρ1,
      σ1, s1, hpre, -, -, -, hhead, hx⟩
  · exact h
  · have := hL' callE (.br ⟨0, []⟩) []
    have h2 := lstep_not_ub
    rw [List.append_nil] at this
    unfold cfgE at h2
    rw [this] at h2
    cases h2
  · cases pre1 with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hpre
      obtain ⟨rfl, -⟩ := hpre
      obtain ⟨rfl, rfl, -, rfl, rfl⟩ := hhead rfl
      rcases hx with h | h | h | h
      · exact absurd h not_excused_entry
      · exact h.elim
      · exact h.elim
      · exact h.elim
    | cons a pre1 =>
      simp only [List.cons_append, List.cons.injEq] at hpre
      obtain ⟨-, h⟩ := hpre
      exact absurd h.symm (by simp)

theorem nil_inv {m : Module} {fn : Func} {lb : LLVM2Lean.IR.Label} {o : Orc} {ρ ρ' : Env}
    {s s' : St} (h : InstsRunL m fn lb o ρ s [] ρ' s') : ρ' = ρ ∧ s' = s := by
  cases h; exact ⟨rfl, rfl⟩

/-- The one-`alloca` stretch pushes exactly one value. -/
theorem run_iP_push {ρ ρ' : Env} {s s' : St} (h : InstsRunL mE fnE 0 Orc.zero ρ s [iP] ρ' s') :
    ∃ v : Val, ρ' = ρ.push v := by
  unfold iP at h
  cases h with
  | alloca _ hr => exact ⟨_, (nil_inv hr).1⟩
  | inst _ ha _ _ => exact absurd rfl (ha _ _ _ _ _)

/-- **The instance's run**: the reached `CodeOk4AP`'s post-environment is the entry environment
with the one value of the `alloca`'s own run. -/
theorem allocaP_run_push : ∃ (μ' : MemMap) (l' : local_env) (ρ' : Env) (σ' : VState) (s' : St),
    CodeOk4AP mE 0 fnE 0 Orc.zero genvE μE [] #[] none Maps.empty #[] σE sE
      [((.IId xp, .INSTR_Alloca (.DTYPE_Base (.DTYPE_I 32)) [al4]), [])] [iP] μ' l' ρ' σ' s' ∧
    ∃ v : Val, ρ' = (#[] : Env).push v := by
  obtain ⟨μ', l', ρ', σ', s', h⟩ := allocaP_ok4AP
  exact ⟨μ', l', ρ', σ', s', h, run_iP_push h.2⟩

/-- **Mutation**: the one-`alloca` stretch does not run to an environment with two pushed values. -/
theorem not_run_alloca_twice {v w : Val} {s' : St} :
    ¬ InstsRunL mE fnE 0 Orc.zero #[] sE [iP] (((#[] : Env).push v).push w) s' := by
  intro h
  obtain ⟨u, hu⟩ := run_iP_push h
  have := congrArg Array.size hu
  simp at this

/-- **Mutation through `CodeOk4AP`**: the pinned conclusion that `allocaP_ok4AP` reaches rejects a
post-environment with two pushed values. -/
theorem not_ok4AP_twice {μ' : MemMap} {l' : local_env} {σ' : VState} {s' : St} {v w : Val} :
    ¬ CodeOk4AP mE 0 fnE 0 Orc.zero genvE μE [] #[] none Maps.empty #[] σE sE
      [((.IId xp, .INSTR_Alloca (.DTYPE_Base (.DTYPE_I 32)) [al4]), [])] [iP] μ' l'
      (((#[] : Env).push v).push w) σ' s' :=
  fun h => not_run_alloca_twice h.2

end Equiv.Whole.WalkPin4AllocaExamples
