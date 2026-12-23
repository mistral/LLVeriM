import Equiv.Whole.RelF1
import Equiv.Whole.RelEntryExamples
import Equiv.Corr.FragmentExamples

/-!
# `R_F1` and the F1 locks on `recurse.ll` (instance and mutations)

`stage0/fidelity/recurse.ll`: `@main` calls `%r = call i32 @f(i32 1000)`, `@f` calls itself.

* **Lock instance** (`recurse_lock_main0_F1`): `lock_main0_F1`'s premises are discharged by the
  checker's witness `recurseW` (`corrWith_recurse`), `inF1D_recurse` and `inF1L_recurse`, at
  `@main` (index 1, `i32 ()`).
* **`E1` for `recurse.ll`, no hypothesis** (`e1_recurse_F1`): `GlueF1.e1_main0_F1` with this lock.
  Every syntactic premise is decided by the kernel; no `F1Hyp` and no Vellvm observation are
  assumed (cf. `ExamplesRunF1.E1_recurse`, which takes `equiv_F1` as a hypothesis).
* **Callee entry** (`recurse_R_F1_entry_f`): `R_F1` relates `@f`'s entries with `i32 1000`
  (`R_F1_callee_entry`).
* **Mutations.** `R_F1` checks the return type: Vellvm's `@f` entered at return type `i64` is not
  related to LLVM2Lean's `i32 @f` (`recurse_not_R_F1_i64`). It checks the function: Vellvm's `@f`
  is not related to LLVM2Lean's `@main` (`recurse_not_R_F1_main`, the block maps differ).
-/

namespace Equiv.Whole.RelF1RecurseExamples

open Equiv.Corr Equiv.Corr.Examples Equiv.Whole.RelEntryExamples Equiv.Whole.RelF1 Equiv.Whole.GlueF1
open Vellvm.Syntax.DynamicTypes Vellvm.Syntax.LLVMAst Vellvm.Syntax.CFG Vellvm.Syntax.RawIdMaps
open Equiv.Bridge (PtrMap TyRel ValRel)
open ITree Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## `@main` and the lock -/
def mainDef : VDef := recurseV.m_definitions[1]'(by rw [defs_length]; decide)
theorem mainDef_get : recurseV.m_definitions[1]? = some mainDef := List.getElem?_eq_getElem _
def mainFn : LLVM2Lean.IR.Func := recurseM.funcs[1]'(by rw [funcs_size]; decide)
theorem mainFn_get : recurseM.funcs[1]? = some mainFn := Array.getElem?_eq_getElem _
theorem mainFn_ty : mainFn.ty = ⟨[], .int 32, false⟩ := by decide +kernel
theorem mainDef_args : mainDef.df_args = [] := by decide +kernel
def mainB0 : block dtyp :=
  (RM.find (init (df_instrs mainDef)) (ocfg_map (blks (df_instrs mainDef)))).get (by decide +kernel)
theorem mainDef_b0 : RM.find (init (df_instrs mainDef)) (ocfg_map (blks (df_instrs mainDef))) = some mainB0 :=
  (Option.some_get _).symm

/-- **Instance.** `lock_main0_F1` on `recurse.ll`'s `@main`. -/
abbrev recurse_lock_main0_F1 (ι : PtrMap) :=
  lock_main0_F1 ι recurseV recurseW recurseM corrWith_recurse
    Equiv.Corr.FragmentExamples.inF1D_recurse Equiv.Corr.FragmentExamples.inF1L_recurse
    mainDef mainB0 1 mainFn mainDef_get mainFn_get mainDef_b0 mainDef_args mainFn_ty

/-- **`E1` for `recurse.ll`**, from `GlueF1.e1_main0_F1` and `recurse_lock_main0_F1`. -/
theorem e1_recurse_F1 (ι : PtrMap) (file : String) :
    E1 ι Equiv.Corr.FragmentExamples.recurseP recurseM file := by
  have hq := Equiv.Corr.FragmentExamples.lower_recurse
  refine e1_main0_F1 ι _ recurseM file recurseV mainDef mainB0 hq (by decide +kernel) (by decide +kernel)
    (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mainDef_args mainDef_b0
    1 mainFn (by decide +kernel) mainFn_get mainFn_ty (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (recurse_lock_main0_F1 ι)

/-! ## `@f`'s entry -/

def fB0 : block dtyp :=
  (RM.find (init (df_instrs fDef)) (ocfg_map (blks (df_instrs fDef)))).get (by decide +kernel)
theorem fDef_b0 : RM.find (init (df_instrs fDef)) (ocfg_map (blks (df_instrs fDef))) = some fB0 :=
  (Option.some_get _).symm

theorem fFn_ret : fFn.ty.ret = .int 32 := by decide +kernel

/-- **Instance.** `R_F1` at `@f`'s entries, called with `i32 1000`. -/
theorem recurse_R_F1_entry_f (ι : PtrMap) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue)
    (o : Orc) (hT : FunTable recurseV F genv) (st1 : FusedS)
    (hgl : globals st1 = genv) (s1 : St)
    (ha : activeOK recurseM s1) :
    ∃ n, R_F1 ι recurseV recurseW recurseM F genv o (entryV fDef fB0 (DTYPE_Base (DTYPE_I 32)) argsV st1)
      (entryL recurseM o 0 fFn [argW 1000] s1 n) := by
  refine R_F1_callee_entry ι recurseV recurseW recurseM F genv o corrWith_recurse
    Equiv.Corr.FragmentExamples.inF1D_recurse Equiv.Corr.FragmentExamples.inF1L_recurse hT fFn_get fDef_get
    fDef_b0 _ (by rw [fFn_ret]; exact TyRel.int 32) argsV [argW 1000] rfl (by rw [fFn_params]; rfl) ?_ st1 hgl s1 ha
  intro j a v t ha hv ht
  obtain ⟨-, -, h⟩ := argsRel_1000 ι
  exact h j a t v ha ht hv

/-- **Mutation.** At return type `i64`, Vellvm's `@f` is not related to LLVM2Lean's `i32 @f`. -/
theorem recurse_not_R_F1_i64 (ι : PtrMap) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue)
    (o : Orc) (st1 : FusedS) (s1 : St) (n : Nat) :
    ¬ R_F1 ι recurseV recurseW recurseM F genv o (entryV fDef fB0 (DTYPE_Base (DTYPE_I 64)) argsV st1)
      (entryL recurseM o 0 fFn [argW 1000] s1 n) := by
  rintro ⟨d, w, ⟨-, -, -, -, -, hty, -⟩, -⟩
  simp only [entryV, entryL, fFn_ret] at hty
  cases hty

/-- **Mutation.** Vellvm's `@f` is not related to LLVM2Lean's `@main` (block maps differ: `@f` has a
block `z`, `@main` does not). -/
theorem recurse_not_R_F1_main (ι : PtrMap) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue)
    (o : Orc) (st1 : FusedS) (s1 : St) (n : Nat) (vs : List Val) :
    ¬ R_F1 ι recurseV recurseW recurseM F genv o (entryV fDef fB0 (DTYPE_Base (DTYPE_I 32)) argsV st1)
      (entryL recurseM o 1 mainFn vs s1 n) := by
  rintro ⟨d, w, ⟨-, hd, -, -, hb, -, -⟩, -⟩
  simp only [entryV, entryL] at hd hb
  rw [mainDef_get] at hd; cases hd
  have := congrArg (fun mp => (RM.find (Name (string.ofString "z")) mp).isSome) hb
  revert this; decide +kernel

end Equiv.Whole.RelF1RecurseExamples
