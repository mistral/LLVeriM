import Equiv.Whole.RelF1
import Equiv.Corr.FragmentExamples

/-!
# Instances of the F1 argc lock (RelF1ArgcExamples): `mainargs.ll`

Non-vacuity of `RelF1.lock_main_argc_F1`: it is applied to a corpus pair, with every premise of the
lock (`CorrWith`, `InF1D`, `InF1L`, the definition and function of `@main`, its entry block and its
signature) discharged by the checker's witness and `decide +kernel`. The conclusion is the `hlock`
premise of `GlueF1.e1_main_argc_F1` for that pair. `recurse.ll` and `lock_main0_F1` are covered in
`RelF1RecurseExamples.lean`.

* `mainargs_lock_argc`: `stage0/fidelity/mainargs.ll`'s `i32 main(i32 %argc, ptr %argv)`
  (function `0`).

**Mutations.**
* The argc lock's entry relates Vellvm's `argc = 1` (`mainArgs`) only to LLVM2Lean's `i32 1`: with
  `i32 2` the argument relation `R_F1_callee_entry` needs fails (`mainargs_not_argsRel_argc2`).
* The locks are for their own signatures: `mainargs.ll`'s `@main` does not have `lock_main0_F1`'s
  type `i32 ()` (`mainargs_not_main0_ty`).
-/

namespace Equiv.Whole.RelF1ArgcExamples

open Equiv.Corr Equiv.Corr.Examples Equiv.Whole.Scope Equiv.Whole.RelF1
open Equiv.Bridge (PtrMap TyRel ValRel)
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.DynamicValues Vellvm.Numeric
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer
open Equiv.Whole.Glue Equiv.Whole.GlueF1 Equiv.Sim.VInstr

set_option autoImplicit false

attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## `mainargs.ll`'s `i32 main(i32 %argc, ptr %argv)` -/

def mainargsV : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/mainargs.ll.v.ast"
def mainargsM : LLVM2Lean.IR.Module :=
  ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/mainargs.ll"

/-- The checker's witnesses for `mainargs.ll`. -/
def mainargsW : List FnWit :=
  match inferWits mainargsV mainargsM with
  | .ok ws => ws
  | .error _ => []

theorem corrWith_mainargs : CorrWith mainargsW mainargsV mainargsM :=
  corrWith?_sound (by
    have h : (corrWith? mainargsW mainargsV mainargsM).toBool = true := by decide +kernel
    revert h; cases corrWith? mainargsW mainargsV mainargsM <;> simp [Except.toBool])

theorem inF1D_mainargs : InF1D mainargsV := by decide +kernel

theorem inF1L_mainargs : InF1L mainargsM := by decide +kernel

theorem mainargs_defs_length : mainargsV.m_definitions.length = 1 := by decide +kernel

theorem mainargs_funcs_size : mainargsM.funcs.size = 1 := by decide +kernel

def argcDef : VDef := mainargsV.m_definitions[0]'(by rw [mainargs_defs_length]; decide)

theorem argcDef_get : mainargsV.m_definitions[0]? = some argcDef := List.getElem?_eq_getElem _

def argcFn : LLVM2Lean.IR.Func := mainargsM.funcs[0]'(by rw [mainargs_funcs_size]; decide)

theorem argcFn_get : mainargsM.funcs[0]? = some argcFn := Array.getElem?_eq_getElem _

theorem argcDef_entry_isSome :
    (RM.find (init (df_instrs argcDef)) (ocfg_map (blks (df_instrs argcDef)))).isSome = true := by
  decide +kernel

def argcB0 : VBlock := (RM.find (init (df_instrs argcDef)) (ocfg_map (blks (df_instrs argcDef)))).get
  argcDef_entry_isSome

theorem argcB0_find :
    RM.find (init (df_instrs argcDef)) (ocfg_map (blks (df_instrs argcDef))) = some argcB0 :=
  Option.eq_some_of_isSome argcDef_entry_isSome

theorem argcDef_len : (df_args argcDef).length = 2 := by decide +kernel

theorem argcFn_ty : argcFn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ := by decide +kernel

/-- **Instance (`lock_main_argc_F1`).** `mainargs.ll`'s `@main`: `e1_main_argc_F1`'s `hlock` for this
pair, at every map, oracle, function table, initial states and `argv` pointers. -/
theorem mainargs_lock_argc (ι : PtrMap) :
    ∀ (o : FVM.Orc) (F : Vellvm.Utils.IntMaps.IntMap
        function_denotation)
      (s0 : Vellvm.Semantics.InterpretationStack.FusedS)
      (pv : Vellvm.Semantics.Interfaces.Pointer.ptr) (pl : LLVM2Lean.IR.Ptr) (s1 : LLVM2Lean.IR.St),
      FunTable mainargsV F s0.2.2 →
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack =
        .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] → (s1.mem.meta? pl.blk).isSome = true →
      (∃ a aid, pv = (a, some [aid])) → pl.tags = [] →
      ∃ (ι' : PtrMap) (R : Equiv.Whole.GlueF1.SegV → Equiv.Whole.GlueF1.SegL → Prop),
        (∃ n, R (Equiv.Whole.GlueF1.entryV argcDef argcB0 (DTYPE_Base (DTYPE_I 32))
            (mainArgs pv) s0)
          (Equiv.Whole.GlueF1.entryL mainargsM o 0 argcFn
            [.int 32 (.val 1), .ptr (.val pl)] s1 n)) ∧
        ∀ cv cl, R cv cl → Equiv.Whole.GlueF1.StepF1 ι' F mainargsM o R cv cl :=
  lock_main_argc_F1 ι mainargsV mainargsW mainargsM corrWith_mainargs inF1D_mainargs inF1L_mainargs
    argcDef argcB0 0 argcFn argcDef_get argcFn_get argcB0_find argcDef_len argcFn_ty

/-- **Mutation.** LLVM2Lean's `argc = 2` against Vellvm's `argc = 1` (`mainArgs`): the argument
relation of the callee entry (`RelEntry.ArgsRel`) fails at every map. -/
theorem mainargs_not_argsRel_argc2 (ι : PtrMap) (pv : Vellvm.Semantics.Interfaces.Pointer.ptr)
    (pl : LLVM2Lean.IR.Ptr) :
    ¬ Equiv.Whole.RelEntry.ArgsRel ι (mainArgs pv) argcFn.ty.params
      [.int 32 (.val 2), .ptr (.val pl)] := by
  rintro ⟨-, -, h⟩
  rw [argcFn_ty] at h
  obtain ⟨-, hv⟩ := h 0 _ _ _ rfl rfl rfl
  cases hv

/-- **Mutation.** `mainargs.ll`'s `@main` is not `i32 ()`: `lock_main0_F1`'s `hty` fails. -/
theorem mainargs_not_main0_ty : argcFn.ty ≠ ⟨[], .int 32, false⟩ := by
  rw [argcFn_ty]; decide

end Equiv.Whole.RelF1ArgcExamples
