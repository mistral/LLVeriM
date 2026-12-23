import Equiv.Whole.NoFragPres
import Equiv.Sim.NoFrag4CodeExamples

/-!
# Rule-6 instances of `NoFragPres`

On the real zero-oracle `mainSetupL` run of `argc_f4.ll` (`NoFrag4CodeExamples.argcRunMeta`):
`main`'s entry state `sL` (every fragment byte in block 5, `argv`'s array) and entry locals `lA`.

* instance `argc_noFrag4_phis`: a jump writing the phi `%y = i32 1` keeps `NoFrag4` under every
  map (`noFrag4_addAll`; `hv` is vacuous for an integer);
* instance `argc_noFrag4_phiPtr`: with `%r` (an old non-`argv` local holding a pointer) bound, a
  jump writing the phi `%q = %r` keeps `NoFrag4` under `μ5`: `hv` on its non-vacuous path
  (`LeafOk.old`);
* mutation `argc_not_noFrag4_phiCopy`: a phi `%p = %argv` (`argv`'s pointer, a leaf `LeafOk`
  rejects) breaks `NoFrag4` under `μ5`, so `hv` is needed.
-/

namespace Equiv.Whole.NoFragPresExamples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Semantics.Handlers.Local
open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Sim.InstrF4Mem Equiv.Sim.InstrF3 Equiv.Sim.NoFrag4Code
open Equiv.Sim.LocalsLive4Examples (mA o0 argv lA argc_noFrag4 μ5)
open Equiv.Sim.NoFrag4CodeExamples (argcRunMeta argc_hSt y p q r lR lR_lookup argc_noFrag4_gep
  argc_not_noFrag4_copy)

set_option autoImplicit false
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **Instance** (`noFrag4_addAll`): from the argc entry, a jump whose phi writes `%y = i32 1`
keeps `NoFrag4`, under every map. -/
theorem argc_noFrag4_phis : ∃ sL : St, (∃ pl,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) ∧
    ∀ μ : Equiv.Bridge.MemMap, NoFrag4 μ sL (some argv) lA ∧
      NoFrag4 μ sL (some argv) (Equiv.Sim.VInstr.addAll lA
        [(y, DVALUE_Base (DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 1)))]) := by
  obtain ⟨pl, sL, hrun, hf, hk, -⟩ := argcRunMeta
  obtain ⟨sL', ⟨pl', hrun'⟩, hN⟩ := argc_noFrag4
  rw [hrun] at hrun'
  cases hrun'
  refine ⟨sL, ⟨pl, hrun⟩, fun μ => ⟨hN μ, ?_⟩⟩
  refine NoFragPres.noFrag4_addAll (hN μ) (argc_hSt hf hk) ?_
  intro x v hx _ addr aid h
  simp only [List.mem_singleton, Prod.mk.injEq] at hx
  obtain ⟨rfl, rfl⟩ := hx
  cases h

/-- **Mutation** (`hv` is needed): a jump whose phi copies `argv`'s pointer into `%p` breaks
`NoFrag4` on the argc run under `μ5`. -/
theorem argc_not_noFrag4_phiCopy : ∃ sL : St, (∃ pl,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) ∧
    NoFrag4 μ5 sL (some argv) lA ∧
    ¬ NoFrag4 μ5 sL (some argv) (Equiv.Sim.VInstr.addAll lA
      [(p, DVALUE_Base (DVALUE_Pointer (Z.ofInt 8, some [N.ofNat 1])))]) :=
  argc_not_noFrag4_copy

/-- **Instance** (`noFrag4_addAll` with a pointer phi, `hv` through `LeafOk.old`): from the argc
entry with `%r` bound to a pointer into allocation 7, a jump whose phi writes `%q = %r` keeps
`NoFrag4` under `μ5` (which relates `argv`'s allocation to block 5, the fragment block). -/
theorem argc_noFrag4_phiPtr : ∃ sL : St, (∃ pl,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) ∧
    NoFrag4 μ5 sL (some argv) lR ∧
    NoFrag4 μ5 sL (some argv) (Equiv.Sim.VInstr.addAll lR
      [(q, DVALUE_Base (DVALUE_Pointer (Z.ofInt 64, some [N.ofNat 7])))]) := by
  obtain ⟨pl, sL, hrun, hf, hk, -⟩ := argcRunMeta
  obtain ⟨sL', ⟨pl', hrun'⟩, hNR, -⟩ := argc_noFrag4_gep
  rw [hrun] at hrun'
  cases hrun'
  refine ⟨sL, ⟨pl, hrun⟩, hNR, NoFragPres.noFrag4_addAll hNR (argc_hSt hf hk) ?_⟩
  intro x v hx _ addr aid h
  simp only [List.mem_singleton, Prod.mk.injEq] at hx
  obtain ⟨rfl, rfl⟩ := hx
  cases h
  refine LeafOk.old (y := r) (u := DVALUE_Base (DVALUE_Pointer (Z.ofInt 64, some [N.ofNat 7])))
    (a' := Z.ofInt 64) ?_ ?_ .base
  · unfold lR; exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  · intro h
    have : r ≠ argv := by decide +kernel
    exact this (Option.some.inj h).symm

end Equiv.Whole.NoFragPresExamples
