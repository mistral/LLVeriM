import Equiv.Sim.MallocSim4
import Equiv.Corr.ExamplesHeap

/-!
# The malloc/free call shape on a whole program

`heapCallsOkD q` checks `mallocCallOk` at every call of Vellvm's `malloc` intrinsic in the lowered
program `q`, and `freeCallOk` at every call of `free`. It is the heap-call analogue of
`Corr.memIntrCallsOkD`. `heapCallOk_malloc`/`heapCallOk_free` take one
instruction of `q` and return the `hcall`/`hok` premise of `MallocSim4.mallocCall_sim4` and
`FreeSim4.freeCall_sim4`. They select the instruction the same way those lemmas' `hlib` premise
does (`GlueF4.libIntr?`).

**Status: decider + extraction.** The decider is not yet derived from F4's own deciders
(`InF4D`/`InF4L`): `FragmentF4.f4frCoreD?` and `bodyL4?` are still stubs. The remaining step is
`InF4D q → heapCallsOkD q`. StepF4 takes
`heapCallsOkD` as a premise under this name, and the corpus pairs discharge it with `decide`.

Corpus cases:
* the instances `useafterfree.ll` and `lib_double_free.ll`, lowered;
* the mutation `stage2/ub_use_after_free.O1.ll`, whose `tail call` with `noundef` arguments fails
  the decider (`tail` heap calls are outside F4).
-/

namespace Equiv.Sim.HeapCallDec

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Equiv.Corr (VProg)

/-- The intrinsic a call instruction names, if any (`GlueF4.libIntr?` without the metadata). -/
def callIntr? : instr dtyp → Option string
  | INSTR_Call (_, f) _ _ _ => Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp f
  | _ => none

/-- The shape condition of one instruction: `mallocCallOk` at a `malloc` call, `freeCallOk` at a
`free` call, and nothing at any other instruction. -/
def heapCallOk (i : instr_id × instr dtyp) : Bool :=
  match callIntr? i.2 with
  | some s =>
      (!(s == string.ofString "malloc") || MallocSim4.mallocCallOk i) &&
      (!(s == string.ofString "free") || FreeSim4.freeCallOk i)
  | none => true

/-- **Every `malloc`/`free` call** in the lowered program `q` has the shape the site lemmas
take. -/
def heapCallsOkD (q : VProg) : Bool :=
  q.m_definitions.all fun d => d.df_instrs.blks.all fun b =>
    b.blk_code.all fun (i, _) => heapCallOk i

theorem libIntr?_eq (i : Equiv.Whole.RunHypF3.VInstrT) :
    Equiv.Whole.GlueF4.libIntr? i = callIntr? i.1.2 := by
  obtain ⟨⟨_, ins⟩, _⟩ := i
  cases ins <;> rfl

/-- An instruction `heapCallsOkD` checks: the code of a block of a definition of `q`. -/
theorem heapCallOk_of_mem {q : VProg} (h : heapCallsOkD q = true)
    {d} (hd : d ∈ q.m_definitions) {b} (hb : b ∈ d.df_instrs.blks)
    {i : Equiv.Whole.RunHypF3.VInstrT} (hi : i ∈ b.blk_code) : heapCallOk i.1 = true := by
  unfold heapCallsOkD at h
  simp only [List.all_eq_true] at h
  exact h d hd b hb i hi

/-- **`hcall` of `mallocCall_sim4`** from `heapCallOk`, at the `malloc` call `hlib` names. -/
theorem heapCallOk_malloc {i : Equiv.Whole.RunHypF3.VInstrT} (h : heapCallOk i.1 = true)
    (hlib : Equiv.Whole.GlueF4.libIntr? i = some (string.ofString "malloc")) :
    MallocSim4.mallocCallOk i.1 = true := by
  rw [libIntr?_eq] at hlib
  unfold heapCallOk at h
  rw [hlib] at h
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  exact h.1

/-- **`hok` of `freeCall_sim4`** from `heapCallOk`, at the `free` call `hlib` names. -/
theorem heapCallOk_free {i : Equiv.Whole.RunHypF3.VInstrT} (h : heapCallOk i.1 = true)
    (hlib : Equiv.Whole.GlueF4.libIntr? i = some (string.ofString "free")) :
    FreeSim4.freeCallOk i.1 = true := by
  rw [libIntr?_eq] at hlib
  unfold heapCallOk at h
  rw [hlib] at h
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  exact h.2

/-! ## Rule 6 on the corpus -/

/-- **Instance**: `useafterfree.ll` (`malloc(i64 4)`, `free(ptr %p)`). -/
theorem heapCallsOk_uaf : heapCallsOkD Equiv.Corr.ExamplesHeap.uafV = true := by decide +kernel

/-- **Instance**: `lib_double_free.ll` (two `free` calls of the same local). -/
theorem heapCallsOk_dfree : heapCallsOkD Equiv.Corr.ExamplesHeap.dfreeV = true := by decide +kernel

/-- `stage2/ub_use_after_free.O1.ll`: `tail call … @malloc(i64 noundef 4)` and
`tail call void @free(ptr noundef %call)`. -/
def uafO1V : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage2/ll/ub_use_after_free.O1.ll.v.ast"

/-- **Mutation**: the `-O1` build of the same program fails the decider at both of its heap calls,
on two checks each: the `tail` annotation (`memIntrAnnOk` admits only `notail`) and the
`noundef` argument attribute (`mallocCallOk`/`freeCallOk` admit
only `immarg`). Either one alone makes `heapCallOk` false. -/
theorem not_heapCallsOk_uafO1 : heapCallsOkD uafO1V = false := by decide +kernel

end Equiv.Sim.HeapCallDec
