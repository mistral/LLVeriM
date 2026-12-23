import Equiv.Whole.FreeF4Run
import Equiv.Ops.MemHeapExamples
import Equiv.Ops.MemInvInitF4CallExamples
import Equiv.Sim.LocalsLive4Examples
import Equiv.Ops.VHeapExamples

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv Equiv.Bridge Equiv.Whole Equiv.Whole.RunHypF3 Equiv.Sim
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-!
# Rule 6 for `GlueF4.HeapLogged` on a real heap state

`HeapLogged μ x mem` (GlueF4) asks, for every aid that `μ` maps
to a heap block of `mem`: the aid is in `x.log`, the block is not hidden, its alignment is positive
and it holds at least Vellvm's `μ.size aid` bytes. The instance uses `dfree_direct.ll`'s first
instruction `%p = malloc(16)`
(`FreeF4Examples.mallocI`, with its `RunsTo` lemma `malloc_step`), run from `interpreter_gen`'s
initial state `sI`:

* Vellvm's state after it is `mallocSt sI p` (allocation 1 at address 8), the same state as
  `HeapExamples.final malloc16V` (`mallocSt_final`), so `free16_pre` relates it to LLVM2Lean's
  memory after `Mem.malloc .malloc 16 16` (`malloc16L`, block 1: `heap .malloc`, 16 bytes,
  alignment 16, visible) by `free16μ` (aid 1 ↦ block 1 at base 8, size 16);
* `log1` is `logAfterLib`'s log after that step from the empty log (`logAfter_log1`, through
  `FreeF4Examples.logAfter_malloc`): `np sI` (= 1, `np_st0`) ↦ ⟨`nk sI`, 16, mallocAlign⟩.

**Instance** `heapLogged_after_malloc`: the step, the log, `MemRel`, and `HeapLogged free16μ (x1 fr)
malloc16L`, at any frame `fr`. **Mutations**: `not_heapLogged_unlogged`, the same position with the
log before the `malloc` (empty), breaks the first conjunct; `not_heapLogged_hidden`, the same
position with block 1 hidden, breaks the second.

`mallocCall_sim4` (Equiv/Sim/MallocSim4.lean) concludes `CodeSim4`, whose `HeapLogged` is derived
inside `WalkLibF4` from `SiteFrag`'s premises, not given as a reusable lemma at a concrete state; so
the instance is checked here directly on the concrete memories (kernel `decide` on `malloc16L`'s
block metadata and `free16μ`).

`#print axioms`: propext, Classical.choice, Quot.sound.
-/

namespace Equiv.Whole.HeapLoggedMallocExamples

open Equiv.Whole.FreeF4Examples (mallocSt mallocI pId nk np ptrv logAfter_malloc)
open Equiv.Ops.HeapExamples (malloc16L free16μ)

abbrev st0 : FusedS := Equiv.Ops.MemInvInitF4CallExamples.sI

theorem np_st0 : np st0 = N.ofNat 1 := by decide +kernel

theorem free16μ_blockOf (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z)
    (h : free16μ.ι.blockOf aid = some (b, base)) : aid = N.ofNat 1 ∧ b = 1 := by
  by_cases ha : aid = N.ofNat 1
  · subst ha
    have : free16μ.ι.blockOf (N.ofNat 1) = some (1, Z.ofInt 8) := by decide +kernel
    rw [this] at h; cases h; exact ⟨rfl, rfl⟩
  · exfalso
    have : free16μ.ι.blockOf aid = none := by
      simp only [MemMap.ofList, PtrMap.ofList, Equiv.Ops.HeapExamples.free16Tab, List.find?,
        Option.map_eq_none_iff]
      split <;> simp_all [beq_iff_eq]
    rw [this] at h; cases h

theorem meta_one_facts : (malloc16L.meta? 1).map (fun k => (k.hidden, decide (0 < k.align), decide (16 ≤ k.size))) =
    some (false, true, true) := by decide +kernel

theorem meta_one (k : LLVM2Lean.IR.BlockMeta) (hk : malloc16L.meta? 1 = some k) :
    k.hidden = false ∧ 0 < k.align ∧ 16 ≤ k.size := by
  have h := meta_one_facts
  rw [hk] at h
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq] at h
  exact h

theorem size_one : free16μ.size (N.ofNat 1) = 16 := by decide +kernel

/-- The log after `%p = malloc(16)` from the empty log (`logAfterLib`'s `malloc` arm). -/
def log1 : N → Option LogE := fun a => if a = np st0 then
  some ⟨nk st0, Z.to_N (dvalue_base_int_unsigned (DVALUE_I 64 (Integers.repr 64 16))), GlueF4.mallocAlign⟩
  else none

theorem logAfter_log1 (F : FTab) (m : List (metadata dtyp)) :
    GlueF4.logAfterLib F (mallocI pId m) st0 (mallocSt st0 pId) (fun _ => none) log1 :=
  logAfter_malloc F pId m st0 _ (fun _ => none) (nk st0) (np st0) (RMLaw.lookup_add_eq _ _ _)

/-- The position after the `malloc`, any frame. -/
def x1 (fr : VFrm) : VPos := ⟨fr, [], mallocSt st0 pId, log1⟩

theorem heapLogged_malloc (fr : VFrm) : GlueF4.HeapLogged free16μ (x1 fr) malloc16L := by
  intro aid b base k fam hb hk _
  obtain ⟨rfl, rfl⟩ := free16μ_blockOf aid b base hb
  obtain ⟨hh, ha, hs⟩ := meta_one k hk
  refine ⟨?_, hh, ha, by rw [size_one]; exact hs⟩
  simp [x1, log1, np_st0]

theorem runMem_malloc16_some :
    (Equiv.Bridge.MemExamples.runMem Equiv.Ops.HeapExamples.malloc16V
      Vellvm.Semantics.Interfaces.Memory.initial_state).isSome = true := by decide +kernel

/-- Vellvm's state after `malloc_step` from the initial state is `free16_pre`'s `final malloc16V`. -/
theorem mallocSt_final :
    (mallocSt st0 pId).1 = Equiv.Bridge.MemExamples.final Equiv.Ops.HeapExamples.malloc16V := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp runMem_malloc16_some
  have hE := Equiv.Ops.VHeapExamples.runMemE_of_runMem _ _ hr
  rw [show Equiv.Ops.HeapExamples.malloc16V = Vellvm.Semantics.Implementations.Memory.handle_malloc
      [DVALUE_I 64 (Integers.repr 64 16)] 8 from rfl, Equiv.Ops.handle_malloc_I, Equiv.Ops.runMemE_malloc_bytes] at hE
  simp only [Equiv.Bridge.MemExamples.final, hr, Option.map_some, Option.getD_some]
  cases hE
  rfl

/-- **Instance** (rule 6): Vellvm's `%p = malloc(16)` step (`malloc_step`, `dfree_direct.ll`'s first
instruction) runs from `interpreter_gen`'s initial state to `x1`'s state; `x1`'s log is the one
`logAfterLib` gives after it from the empty log; `free16μ` relates Vellvm's memory there to LLVM2Lean's
memory after its own `malloc(16)` (`MemRel`, `free16_pre`); and `HeapLogged` holds, so its four
conjuncts are jointly satisfiable on a real heap state. -/
theorem heapLogged_after_malloc (F : FTab) (fr : VFrm) (m : List (metadata dtyp))
    (hm : metadata_range m = none) :
    RunsTo F (Vellvm.Semantics.Denotation.denote_instr (mallocI pId m) fr.va) st0 () (mallocSt st0 pId) ∧
    GlueF4.logAfterLib F (mallocI pId m) st0 (mallocSt st0 pId) (fun _ => none) log1 ∧
    MemRel free16μ (x1 fr).st.1 malloc16L ∧
    GlueF4.HeapLogged free16μ (x1 fr) malloc16L :=
  ⟨Equiv.Whole.FreeF4Examples.malloc_step F pId m hm fr.va st0, logAfter_log1 F m,
    mallocSt_final ▸ Equiv.Ops.HeapExamples.free16_pre.1, heapLogged_malloc fr⟩

/-- **Mutation** (rule 6): the same state with the log before the `malloc` (empty: a `malloc` the run
machine did not log) breaks `HeapLogged`'s first conjunct. -/
theorem not_heapLogged_unlogged (fr : VFrm) :
    ¬ GlueF4.HeapLogged free16μ { x1 fr with log := fun _ => none } malloc16L := by
  intro h
  obtain ⟨k, hk, hkind⟩ := Equiv.Sim.LocalsLive4Examples.malloc16L_meta
  have := (h (N.ofNat 1) 1 (Z.ofInt 8) k .malloc (by decide +kernel) hk hkind).1
  cases this

/-- LLVM2Lean's memory after the `malloc` with block 1 hidden. -/
def malloc16Hid : LLVM2Lean.IR.Mem :=
  { malloc16L with blocks := malloc16L.blocks.modify 1 (fun k => { k with hidden := true }) }

theorem meta_hid : (malloc16Hid.meta? 1).map (fun k => (k.hidden, decide (k.kind = .heap .malloc))) =
    some (true, true) := by decide +kernel

/-- **Mutation** (rule 6): the same state and log with the heap block hidden breaks the second
conjunct. -/
theorem not_heapLogged_hidden (fr : VFrm) : ¬ GlueF4.HeapLogged free16μ (x1 fr) malloc16Hid := by
  intro h
  have hm := meta_hid
  cases hk : malloc16Hid.meta? 1 with
  | none => rw [hk] at hm; cases hm
  | some k =>
    rw [hk] at hm
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq] at hm
    have := (h (N.ofNat 1) 1 (Z.ofInt 8) k .malloc (by decide +kernel) hk hm.2).2.1
    rw [hm.1] at this; cases this

end Equiv.Whole.HeapLoggedMallocExamples
