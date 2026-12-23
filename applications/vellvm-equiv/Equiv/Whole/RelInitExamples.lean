import Equiv.Whole.RelInit
import Equiv.Whole.ScopeExamples

/-!
# An instance of `R_init0`: `phi2.ll`

`phi2.ll`'s `@main` is `i32 main()` (`Equiv.Whole.ScopeExamples`). With the checker's witness,
`R_init0` gives `BlockAt` at label `0` for Vellvm's empty frame and LLVM2Lean's empty environment.

**Mutation.** A non-empty LLVM2Lean entry environment is *not* related: `main()`'s entry scope is
empty (no argument), and `EnvRel` fixes the environment's size to the scope's length.

**`argv`.** `argvMap` relates a concrete Vellvm `argv` pointer to LLVM2Lean's (`argv_ptrRel`), and
not to a pointer into another block (`argv_not_ptrRel_other`).
-/

namespace Equiv.Whole.RelInitExamples

open Equiv.Corr Equiv.Corr.Examples Equiv.Whole.Scope Equiv.Whole.ScopeExamples Equiv.Whole.RelInit
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Handlers.Memory
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Equiv.Sim.VInstr Equiv.Sim.Instr

attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

theorem phi2_args : ∀ d ∈ phi2V.m_definitions, d.df_args = [] := by decide +kernel

theorem mainFn_params : mainFn.ty.params = [] := by decide +kernel

/-- **Instance.** `R_init0` at `phi2.ll`'s `@main`. -/
theorem phi2_R_init0 (ι : Equiv.Bridge.PtrMap) (s0 : FusedS) (σ2 : state) :
    ∃ d w, FuncRel phi2M w d mainFn ∧
      BlockAt ι w d mainFn 0 d.df_instrs.init (locals (callStV s0 σ2 [])) #[] := by
  obtain ⟨d, w, hd, -, hR, hW⟩ := of_corrWith corrWith_phi2 mainFn_get
  exact ⟨d, w, hR, R_init0 ι hR hW (phi2_args d (List.mem_of_getElem? hd)) mainFn_params s0 σ2⟩

/-- **Mutation.** `BlockAt` at `phi2.ll`'s entry rejects a one-slot LLVM2Lean environment. -/
theorem phi2_not_BlockAt_one (ι : Equiv.Bridge.PtrMap) (s0 : FusedS) (σ2 : state)
    (x : LLVM2Lean.IR.Val) :
    ∀ d w, FuncRel phi2M w d mainFn → (∃ k : Nat, phi2V.m_definitions[k]? = some d) →
      ¬ BlockAt ι w d mainFn 0 d.df_instrs.init (locals (callStV s0 σ2 [])) #[x] := by
  rintro d w hR ⟨k, hd⟩ ⟨b, vb, sc0, hb, hvb, -, hsc, hE⟩
  obtain ⟨vb', hvb', hsc'⟩ := scope_entry hR hb
  rw [hvb] at hvb'; cases hvb'
  rw [hsc] at hsc'
  have h0 : sc0 = d.df_args.map some := List.append_cancel_right (Option.some.inj hsc')
  rw [phi2_args d (List.mem_of_getElem? hd)] at h0
  have := hE.1; rw [h0] at this
  simp at this

/-- **Instance (`argv`).** Vellvm's `argv` pointer at address `100` with allocation id `7`, and
LLVM2Lean's `⟨3, 4, []⟩`: `argvMap` relates them (`ptrRel_argv`). -/
theorem argv_ptrRel :
    Equiv.Bridge.PtrRel (argvMap Equiv.Bridge.PtrMap.empty 7 (Z.ofInt 100) ⟨3, 4, []⟩)
      (Z.ofInt 100, some [7]) (.val ⟨3, 4, []⟩) :=
  ptrRel_argv _ rfl (argvMap_aid _ _ _ _)

/-- **Mutation (`argv`).** The same map does not relate `argv` to another block. -/
theorem argv_not_ptrRel_other :
    ¬ Equiv.Bridge.PtrRel (argvMap Equiv.Bridge.PtrMap.empty 7 (Z.ofInt 100) ⟨3, 4, []⟩)
      (Z.ofInt 100, some [7]) (.val ⟨5, 4, []⟩) := by
  intro h
  have := Equiv.Bridge.ptrRel?_complete h
  revert this; decide +kernel

end Equiv.Whole.RelInitExamples
