import Equiv.Whole.UBFreeF4AidFreshInv

/-!
# `FreshInv` along the walk (entry and step)

`FreshInv μ x` (`CallersMapped μ x ∧ GlobalsBound μ (globals x.st)`) is the part of the
freshness invariant that the lock layer's `_gen` `Ctx` carries. This file proves it is established
at `@main`'s entry and preserved by every `VStep4`:

* `freshInv_entry`: with no callers, `FreshInv` is `GlobalsBound` of the entry globals.
* `freshInv_step`: a `VStep4` keeps the globals (`VStep4`'s last conjunct), so `GlobalsBound`
  moves along `μ.Le`; the callers are kept (instr, jump, library call), popped (ret), or pushed
  (call). A pushed caller's state is `x.st` by `CallPin`, so its locals are the top frame's at `x`,
  which `LocalsLiveF4` maps (`CallersMapped.push`).

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.UBFreeF4AidFresh

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr LLVM2Lean.IR FVM
open Equiv.Whole.RunHypF3 (FTab VPos VStep CallPin)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **`FreshInv` at entry**: with no callers, it is `GlobalsBound` of the entry globals. -/
theorem freshInv_entry {μ : Equiv.Bridge.MemMap} {x : VPos} (hcs : x.callers = [])
    (hG : GlobalsBound μ (globals x.st)) : FreshInv μ x := by
  refine ⟨?_, hG⟩
  intro c hc
  rw [hcs] at hc
  exact absurd hc List.not_mem_nil

/-- **`FreshInv` across a `VStep4`**, at a larger map. -/
theorem freshInv_step {q : mcfg dtyp} {F : FTab} {x y : VPos} {μ μ' : Equiv.Bridge.MemMap}
    {ρ : Env} {mem : Mem} (hle : μ.Le μ') (hL : Equiv.Whole.RelF4.LocalsLiveF4 μ x ρ mem)
    (hpin : CallPin q F x y) (hS : Equiv.Whole.GlueF4.VStep4 q F x y) (h : FreshInv μ x) :
    FreshInv μ' y := by
  obtain ⟨hC, hG⟩ := h
  have hG' : GlobalsBound μ' (globals y.st) := by
    show GlobalsBound μ' y.st.2.2
    rw [hS.2]
    exact GlobalsBound.mono hle hG
  refine ⟨?_, hG'⟩
  rcases hS.1 with ⟨hV, -⟩ | ⟨hLib, -⟩
  · cases hV with
    | instr => exact CallersMapped.keep hle rfl hC
    | jump => exact CallersMapped.keep hle rfl hC
    | ret fr c cs s s2 s3 log v fm => exact CallersMapped.pop (c0 := c) hle rfl hC
    | call fr i c cs s s1 log dt cc fv args kV dfg b0 hc hi =>
      obtain ⟨id, dt', argsE, anns, obs, md, dvs, dfg', b0', -, -, -, -, hy⟩ := hpin i c hc hi
      simp only [VPos.mk.injEq, List.cons.injEq] at hy
      obtain ⟨-, ⟨hc0, -⟩, -, -⟩ := hy
      exact CallersMapped.push hle hL (by rw [hc0]) rfl hC
  · cases hLib with
    | intr => exact CallersMapped.keep hle rfl hC
    | io => exact CallersMapped.keep hle rfl hC

end Equiv.Whole.UBFreeF4AidFresh
