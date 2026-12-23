import Equiv.Sim.InstrF3
import Equiv.Sim.InstrF3KeepExamples
import Equiv.Ops.MemInvInit
import Equiv.Whole.RunHypF3Reach

/-!
# `AllocaNew` and `NoNoprov`: instances and mutations

Rule-6 pairs for two parts of `CodeSim3`'s ok case:
- `AllocaNew` (statement delta 6, the glue's alloca log). Instance: `%1 = alloca i32`, mapped from
  allocation 3 to block 5 at base 16, an alive, visible stack block of size 4 and alignment 4 in
  the top frame. Mutation: the same step with block 5 in no frame fails `AllocaNew`.
- `NoNoprov` (`LocalsLive`'s second conjunct). Instance: an environment whose only value is a
  pointer with provenance. Mutation: a `PPtr.noprov` value fails `NoNoprov`, hence `LocalsLive`
  at every `μ`, memory, `ex` and locals.
- `LocalsLive` with a `getelementptr` off `null`. Instance: a local
  holding `(4, some [])` (`localsLive_gepNull`). Mutation: a pointer into an unmapped allocation
  (`not_localsLive_unmapped`).
- A store through that pointer: `store i8 0, ptr %q`
  with `%q = (4, some [])` is UB on both sides. Vellvm's `Store` is UB through
  `store_noprov_ub` (`vstore_gepNull_ub`), and LLVM2Lean's `Mem.store` on `PtrRel.nullBlock 4`,
  the pointer `⟨0, 4⟩`, fails `check` (`lstore_gepNull_ub`).
-/

namespace Equiv.Sim.InstrF3.AllocaExamples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.InstrF3.KeepExamples

set_option autoImplicit false

attribute [local instance] IPZ IPZTheory
open Equiv.Bridge (MemMap PtrMap)

/-- Block 5: the `alloca`'s stack block (size 4, alignment 4, address 16). -/
def k5 : LLVM2Lean.IR.BlockMeta :=
  { size := 4, align := 4, addr := 16, kind := .stack, live := .alive }

/-- A memory whose top frame owns block 5. -/
def mTop : LLVM2Lean.IR.Mem :=
  { blocks := #[LLVM2Lean.IR.BlockMeta.null, LLVM2Lean.IR.BlockMeta.null,
      LLVM2Lean.IR.BlockMeta.null, LLVM2Lean.IR.BlockMeta.null, LLVM2Lean.IR.BlockMeta.null, k5],
    contents := ∅, frames := [{ blks := [5], usedAt := 0 }] }

/-- The same memory with block 5 in no frame. -/
def mNoFrame : LLVM2Lean.IR.Mem := { mTop with frames := [{ usedAt := 0 }] }

/-- Instance: `%1 = alloca i32` adds allocation 3 (block 5, base 16) as `AllocaNew` asks. -/
theorem allocaNew_i32 : AllocaNew μ0 μ3 mTop allocaCode l1 := by
  intro aid b base _ h'
  by_cases ha : aid = 3
  · subst ha
    have hl : Equiv.Ops.LayoutMemTy.LayEq (.DTYPE_Base (.DTYPE_I 32)) (.int 32) :=
      Equiv.Ops.LayoutMemTy.int_lay 32 (by decide)
    simp [μ3] at h'
    obtain ⟨rfl, rfl⟩ := h'
    refine ⟨Anon 1, .DTYPE_Base (.DTYPE_I 32), [], [], k5, List.mem_singleton_self _, ?_, rfl,
      rfl, rfl, rfl, rfl, ⟨_, rfl, List.mem_singleton_self _⟩, ?_, ?_, by decide⟩
    · simp [l1, p3, Equiv.Sim.RMLaw.lookup_add, Equiv.Ops.vptr]
    · exact hl.1.symm
    · show _ ∣ 4
      rw [show Equiv.Whole.RunHypF3.declAlign (.DTYPE_Base (.DTYPE_I 32)) [] =
        Vellvm.Semantics.Interfaces.Sizeof.preferred_alignment
          (Vellvm.Semantics.Implementations.Sizeof.Dtyp_alignment (.DTYPE_Base (.DTYPE_I 32))) from rfl,
        hl.2]
      decide
  · simp [μ3, ha] at h'

/-- Mutation: with block 5 in no frame, the new allocation is not in the top frame. -/
theorem not_allocaNew_noFrame : ¬ AllocaNew μ0 μ3 mNoFrame allocaCode l1 := by
  intro h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨fr, hfr, hb⟩, _⟩ := h 3 5 16 rfl (by simp [μ3])
  simp [mNoFrame] at hfr
  subst hfr
  simp at hb

/-- Instance: a pointer with provenance (block 5, offset 0) is not `noprov`. -/
theorem noNoprov_val : NoNoprov #[.ptr (.val { blk := 5, off := 0 })] := by
  intro w hw
  simp at hw
  subst hw
  rfl

/-- Mutation: a provenance-free pointer (`inttoptr` of 16, which F3 excludes) breaks `NoNoprov`. -/
theorem not_noNoprov : ¬ NoNoprov #[.ptr (.noprov 16)] := by
  intro h
  exact absurd (h (.ptr (.noprov 16)) (by simp)) (by decide)

/-- So `LocalsLive` fails with that environment, whatever the map, memory, `argv` and locals. -/
theorem not_localsLive_noprov (μ : MemMap) (m : LLVM2Lean.IR.Mem) (ex : Option local_id)
    (l : local_env) : ¬ LocalsLive μ m ex l #[.ptr (.noprov 16)] :=
  fun h => not_noNoprov h.2

/-- R3: F3 has no zero-size over-aligned `alloca`. `memTyD`
requires a nonzero array count and a nonempty struct, so `[0 x <4 x i32>]` (alignment 16 on both
sides, size 0) is not an F3 memory type, and `alloca_sim3`'s `alignOr t a ≤ B` comes from
`prefAlign_le_declAlign` with `MemBound`'s `declAlign ≤ B`. -/
theorem not_memTyD_zero_overaligned :
    Equiv.Corr.memTyD (.DTYPE_Array false 0 (.DTYPE_Array true 4 (.DTYPE_Base (.DTYPE_I 32)))) = false := by
  decide

/-- Instance: the nonzero count `[1 x <4 x i32>]` is an F3 memory type. -/
theorem memTyD_one_overaligned :
    Equiv.Corr.memTyD (.DTYPE_Array false 1 (.DTYPE_Array true 4 (.DTYPE_Base (.DTYPE_I 32)))) = true := by
  decide

/-! ### `LocalsLive` with a `getelementptr` off `null`

`%q = getelementptr i8, ptr null, i64 4` gives Vellvm's `(4, some [])` (`handle_gep_ptr` keeps the
empty provenance). `LocalsLive`'s second disjunct is `p.2 = some []` at any address (statement
delta 6), so such a local is admitted; LLVM2Lean's side is the null block (`PtrRel.nullBlock 4`),
and `load_sim3'`/`store_sim3` reach their null-block UB case at any offset. -/

/-- The locals: `%2` holds `null + 4`. -/
def lGepNull : local_env := Maps.add (Anon 2 : raw_id) (Equiv.Ops.vptr ((4 : Z), some [])) Maps.empty

/-- Instance: a local holding a `gep` off `null` satisfies `LocalsLive` (no LLVM2Lean value). -/
theorem localsLive_gepNull (μ : MemMap) (m : LLVM2Lean.IR.Mem) (ex : Option local_id) :
    LocalsLive μ m ex lGepNull #[] := by
  refine ⟨?_, fun w hw => by simp at hw⟩
  intro x v hx _ p hp
  right
  rw [lGepNull, Equiv.Sim.RMLaw.lookup_add] at hx
  split at hx
  · cases hx
    cases hp
    rfl
  · exact absurd hx (by simp [Maps.lookup, Maps.empty, Vellvm.Syntax.RawIdMaps.RM.find, Vellvm.Syntax.RawIdMaps.RM.empty])

/-- Mutation: a pointer `(4, some [7])` into an allocation `μ0` does not map is neither a live
stack pointer nor empty-provenance, so `LocalsLive` fails. -/
theorem not_localsLive_unmapped (m : LLVM2Lean.IR.Mem) :
    ¬ LocalsLive Equiv.Sim.InstrF3.KeepExamples.μ0 m none
      (Maps.add (Anon 2 : raw_id) (Equiv.Ops.vptr ((4 : Z), some [7])) Maps.empty) #[] := by
  intro h
  rcases h.1 (Anon 2 : raw_id) _ (Equiv.Sim.RMLaw.lookup_add_eq _ _ _) (by simp) _ .base with h' | h'
  · obtain ⟨_, _, _, _, _, hp, hb, _⟩ := h'
    simp only [Prod.mk.injEq, Option.some.injEq, List.cons.injEq] at hp
    obtain ⟨_, rfl, -⟩ := hp
    simp [Equiv.Sim.InstrF3.KeepExamples.μ0, PtrMap.empty] at hb
  · simp at h'

/-! ### A store through a `getelementptr` off `null`

`%q = getelementptr i8, ptr null, i64 4; store i8 0, ptr %q`: the address is Vellvm's `(4, some [])`,
LLVM2Lean's `PtrRel.nullBlock 4` (block 0, offset 4). Both stores are UB, as `store_sim3`'s
empty-provenance case states, at a non-zero address. -/

section GepNullStore
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory (initial_state)
open Vellvm.Semantics.LLVMEvents
attribute [local instance] MemoryModelPrimitivesV

/-- The stored value, `i8 0`. -/
def b0 : dvalue_base := DVALUE_I 8 (Vellvm.Semantics.VellvmIntegers.repr 0)

/-- Vellvm: the store through `(4, some [])` is UB (`store_noprov_ub` at the entry memory). -/
theorem vstore_gepNull_ub : ∃ e, Equiv.Ops.runMemE (handle_memoryM
    (Store (.DTYPE_Base (.DTYPE_I 8)) (Equiv.Ops.vptr ((4 : Z), some [])) (DVALUE_Base b0)))
    initial_state = .raise_ub e := by
  obtain ⟨vbs, h, hl⟩ := Equiv.Whole.RunHypF3Reach.ser_base (.DTYPE_I 8) b0
  exact store_noprov_ub _ _ _ vbs _ h (Equiv.Ops.memRel_empty (fun _ _ => false))
    (by rintro rfl; simp at hl; revert hl; decide +kernel)

/-- LLVM2Lean: the store through the null block at offset 4 is UB (`check`, block 0). -/
theorem lstore_gepNull_ub : LLVM2Lean.IR.Mem.empty.store (.int 8) (.val ⟨0, 4, []⟩) (.int 8 (.val 0)) 1 =
    .error (.ub "null pointer dereference") := rfl

end GepNullStore

/-! ## `CodeKeep`'s record and frame clauses (delta 7)

`KeepExamples.not_keep_overwrite` breaks clause (1) (locals). These break clauses (2) and (3)
on the memory `mTop`, whose top frame owns block 5. -/

/-- The memory after a step that drops block 5's record (as a `free` of the block's array slot would). -/
def mDropped : LLVM2Lean.IR.Mem := { mTop with blocks := #[] }

/-- Mutation of clause (2): dropping block 5's record breaks `CodeKeep`. -/
theorem not_keep_dropRecord : ¬ CodeKeep mTop mDropped allocaCode l0 l1 := by
  intro h
  have := h.2.1 5 k5 (by rfl)
  simp [mDropped, LLVM2Lean.IR.Mem.meta?] at this

/-- Mutation of clause (3): removing block 5 from the top frame breaks `CodeKeep`. -/
theorem not_keep_dropFrame : ¬ CodeKeep mTop mNoFrame allocaCode l0 l1 := by
  intro h
  obtain ⟨fr', hfr', hb⟩ := h.2.2.1 _ rfl 5 (by simp [mTop])
  simp [mNoFrame, mTop] at hfr'
  subst hfr'; simp at hb

/-- Instance (clauses (2) and (3) not vacuous): the same memory keeps them. -/
theorem keep_mTop : CodeKeep mTop mTop allocaCode l0 l1 := keep_alloca mTop

end Equiv.Sim.InstrF3.AllocaExamples
