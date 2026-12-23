import Equiv.Sim.InstrF3AllocaExamples
import Equiv.Corr.FragmentF3Examples

/-!
# `op_sim3_ptr`: rule-6 coverage of case B

`op_sim3` splits on whether every operand type is pointer-free. Case B (`op_sim3_ptr`) covers the
F3 operations with a `ptr` operand: `select`, `extractvalue` and `insertvalue` (gep is
`gep_sim3'`'s). `freeze` is only in F3fr (`opOkD3 false`), and `icmp` on `ptr` is outside F3
(`vecIntD`, `FragmentF3Examples.not_inF3D_mIcmp`).

- Instances: `select i1 %c, ptr %a, ptr %b` and `insertvalue {ptr} %s, ptr %a, 0` are F3 operations
  (`opOkD3 false`), meet `op_sim3_ptr`'s operand premise `hP` (`opdPtrOkD`), and have a non-ptr-free
  operand (`hf`), so `op_sim3` takes them to case B.
- Mutations of `hP`: the same operations with a pointer constant nested in an aggregate operand
  (`insertvalue {ptr} zeroinitializer, …`, `select …, {ptr} {ptr null}, …`) are `opOkD3` but fail
  `opdPtrOkD`, so `op_sim3` does not apply to them.
- The result: a `select` of two allocas' pointers leaves `%4` holding allocation 3's pointer, which
  is a `LiveStackPtr` at `μ3`/`mTop`, so `LocalsLive` holds (`localsLive_select`); the same local
  holding a pointer into an unmapped allocation fails it (`AllocaExamples.not_localsLive_unmapped`).
-/

namespace Equiv.Sim.InstrF3.OpPtrExamples

open Vellvm.Syntax.LLVMAst Equiv.Corr Equiv.Corr.FragmentF3Examples
open Vellvm.Syntax.DynamicTypes (dtyp)
open Equiv.Sim.InstrF3.KeepExamples Equiv.Sim.InstrF3.AllocaExamples

open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite

set_option autoImplicit false

attribute [local instance] IPZ IPZTheory
open Equiv.Bridge (MemMap PtrMap)

def i1D : dtyp := .DTYPE_Base (.DTYPE_I 1)
/-- `{ptr}`. -/
def sP : dtyp := .DTYPE_Struct false [ptrDT]
def idx0 : List int_syntax :=
  [Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil))]

/-- `select i1 %c, ptr %a, ptr %b`. -/
def selPP : exp dtyp := OP_Select [] (i1D, loc (rg "c")) (ptrDT, loc (rg "a")) (ptrDT, loc (rg "b"))
/-- `insertvalue {ptr} %s, ptr %a, 0`. -/
def insL : exp dtyp := OP_InsertValue (sP, loc (rg "s")) (ptrDT, loc (rg "a")) idx0
/-- `extractvalue {ptr} %s, 0`. -/
def extL : exp dtyp := OP_ExtractValue (sP, loc (rg "s")) idx0

/-- Mutation: `insertvalue {ptr} zeroinitializer, ptr %a, 0` (a `ptr` leaf in a constant). -/
def insZ : exp dtyp := OP_InsertValue (sP, EXP_Zero_initializer) (ptrDT, loc (rg "a")) idx0
/-- Mutation: `select i1 %c, {ptr} {ptr null}, {ptr} %b`. -/
def selS : exp dtyp :=
  OP_Select [] (i1D, loc (rg "c")) (sP, EXP_Struct [(ptrDT, EXP_Null)]) (sP, loc (rg "b"))

theorem selPP_caseB : opOkD3 false selPP = true ∧ (opOpdsD selPP).all opdPtrOkD = true ∧
    (opOpdsD selPP).all (fun y => ptrFreeD y.1) = false := by decide +kernel
theorem insL_caseB : opOkD3 false insL = true ∧ (opOpdsD insL).all opdPtrOkD = true ∧
    (opOpdsD insL).all (fun y => ptrFreeD y.1) = false := by decide +kernel
theorem extL_caseB : opOkD3 false extL = true ∧ (opOpdsD extL).all opdPtrOkD = true ∧
    (opOpdsD extL).all (fun y => ptrFreeD y.1) = false := by decide +kernel

theorem insZ_not_hP : opOkD3 false insZ = true ∧ (opOpdsD insZ).all opdPtrOkD = false := by
  decide +kernel
theorem selS_not_hP : opOkD3 false selS = true ∧ (opOpdsD selS).all opdPtrOkD = false := by
  decide +kernel

/-- Mutation of `hxa`: `select i1 %c, ptr %argv, ptr %b`, an arm
that is `main`'s argv local. -/
def selArgv : exp dtyp :=
  OP_Select [] (i1D, loc (rg "c")) (ptrDT, loc (rg "argv")) (ptrDT, loc (rg "b"))

/-- Instance of `select_sim3_ptr`'s `hxa`: `selPP` does not mention argv `%argv`, and it is
F3 case B (`selPP_caseB`). -/
theorem selPP_hxa : mentionsD (rg "argv") selPP = false := by decide +kernel

/-- Mutation: `selArgv` is still F3 case B with `hP`, but mentions argv, so `hxa` fails and
`select_sim3_ptr` does not apply (argv is not `LocalsLive`-related). -/
theorem selArgv_not_hxa : opOkD3 false selArgv = true ∧ (opOpdsD selArgv).all opdPtrOkD = true ∧
    mentionsD (rg "argv") selArgv = true := by decide +kernel

/-- The locals after `%4 = select i1 %c, ptr %1, ptr %2` picked `%1` (allocation 3). -/
def lSel : local_env := Maps.add (Anon 4 : raw_id) p3 Maps.empty

/-- Instance: the selected alloca pointer is a live stack pointer, so `LocalsLive` holds. -/
theorem localsLive_select : LocalsLive μ3 mTop none lSel #[] := by
  refine ⟨?_, fun w hw => by simp at hw⟩
  intro x v hx _ p hp
  left
  rw [lSel, Equiv.Sim.RMLaw.lookup_add] at hx
  split at hx
  · cases hx
    cases hp
    exact ⟨16, 3, 5, 16, k5, rfl, by simp [μ3], rfl, rfl, rfl, rfl,
      ⟨_, List.mem_singleton_self _, List.mem_singleton_self _⟩, fun _ => rfl⟩
  · exact absurd hx (by simp [Maps.lookup, Maps.empty, Vellvm.Syntax.RawIdMaps.RM.find,
      Vellvm.Syntax.RawIdMaps.RM.empty])

end Equiv.Sim.InstrF3.OpPtrExamples
