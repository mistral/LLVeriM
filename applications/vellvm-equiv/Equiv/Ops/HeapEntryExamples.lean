import Equiv.Ops.HeapEntry
import Equiv.Differences.Vellvm.D0026

/-!
# `interpreter_main_entry_heap` on a corpus program

`differences/D-0026.ll` (`alloca i24, i32 2`, a GEP, a store and a load): its entry state has
an empty heap map and satisfies `VHeapBytes`. The hypotheses are the program's converted `mcfg`
(`conv_D0026`), checked by `rfl`.

`entry_heap_D0026_root0`: in particular the heap map has no root `0`.

Mutation: stating `Memory_stack_heap = IntMaps.add 0 [] heap_empty` in
`entry_heap_D0026` instead fails to elaborate.
-/

namespace Equiv.Ops.HeapEntryExamples
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG Vellvm.Syntax.TypToDtyp
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Implementations.Memory
open Equiv.Differences.Vellvm.D0026 Equiv.Ops.HeapEntry
open Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

theorem entry_heap_D0026 : ∃ s0 : FusedS,
    s0.1.state_memory_stack.Memory_stack_heap = heap_empty ∧ VHeapBytes s0.1 := by
  obtain ⟨_, _, _, _, s0, -, -, -, -, -, -, -, hh, hv⟩ :=
    interpreter_main_entry_heap D0026 _ _ conv_D0026 rfl rfl rfl rfl (by simp [mcfg_block_addresses, block_block_addresses, instr_block_addresses, exp_block_addresses, term_block_addresses, texps_block_addresses])
  exact ⟨s0, hh, hv⟩

/-- The entry state has no heap root `0`. -/
theorem entry_heap_D0026_root0 : ∃ s0 : FusedS,
    Vellvm.Utils.IntMaps.lookup 0 s0.1.state_memory_stack.Memory_stack_heap = none := by
  obtain ⟨s0, hh, -⟩ := entry_heap_D0026
  exact ⟨s0, by rw [hh]; exact heap_empty_lookup 0⟩

end Equiv.Ops.HeapEntryExamples
