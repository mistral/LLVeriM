import Equiv.Sim.MemF5Helpers
import Equiv.Corr.FragmentF5Examples

/-!
# F5's memory-type helpers: instances and mutations

Rule-6 pairs for the premises of `MemF5Helpers` (`Corr.memTyD5`, its `TyRel` image being
`sized`) and of `LayoutMemTyF5.good5` (`byteTy5`):

* instances: a `float` leaf, a `double` leaf (the `alloca`/`store`/`load` type of the corpus pair
  `data/f5-corr/double_mem_call.ll`, `Corr.FragmentF5Examples.dblMemV`/`dblMemM`, which is in F5
  on both sides) and the struct `{i32, double}`. Each is an F5 memory type, an F5 layout type and
  an F5 register type, and its `TyRel` image is `sized`; none is an F3/F4 memory type, so the
  helpers are new on them.
* mutations: an `x86_fp80` leaf and a `<2 x float>` vector are rejected by `memTyD5` and by
  `byteTy5`, so no helper applies to them. `x86_fp80` has the same layout on both sides (size 10,
  alignment 16), but Vellvm's reader rejects the leaf (`Ops.LoadLeaves`, MemAggLoad.lean:494-500)
  and Vellvm has no `x86_fp80` values; floating-point vectors are not in F5.
-/

namespace Equiv.Sim.MemF5Helpers.Examples

open Vellvm.Syntax.DynamicTypes
open Equiv.Ops.LayoutMemTyF5 (byteTy5)

set_option autoImplicit false

/-- `float`. -/
def fltD : dtyp := .DTYPE_Base (.DTYPE_FP .FP_float)
/-- `double`. -/
def dblD : dtyp := .DTYPE_Base (.DTYPE_FP .FP_double)
/-- `{i32, double}`. -/
def sD : dtyp := .DTYPE_Struct false [.DTYPE_Base (.DTYPE_I 32), dblD]
/-- `x86_fp80` (mutation). -/
def x80D : dtyp := .DTYPE_Base (.DTYPE_FP .FP_x86_fp80)
/-- `<2 x float>` (mutation). -/
def v2fD : dtyp := .DTYPE_Array true 2 fltD

/-! ## Instances -/

theorem memTyD5_flt : Equiv.Corr.memTyD5 fltD = true := by decide +kernel
theorem memTyD5_dbl : Equiv.Corr.memTyD5 dblD = true := by decide +kernel
theorem memTyD5_s : Equiv.Corr.memTyD5 sD = true := by decide +kernel

theorem byteTy5_flt : byteTy5 fltD = true := by decide +kernel
theorem byteTy5_dbl : byteTy5 dblD = true := by decide +kernel
theorem byteTy5_s : byteTy5 sD = true := by decide +kernel

theorem tyD5_flt : Equiv.Corr.tyD5 fltD = true := by decide +kernel
theorem tyD5_dbl : Equiv.Corr.tyD5 dblD = true := by decide +kernel
theorem tyD5_s : Equiv.Corr.tyD5 sD = true := by decide +kernel

/-- The `TyRel` images, and they are `sized` (the helpers' third premise). -/
theorem tyRel_flt : Equiv.Bridge.TyRel fltD (.fp .float) := .fp _ _ rfl
theorem tyRel_dbl : Equiv.Bridge.TyRel dblD (.fp .double) := .fp _ _ rfl
theorem tyRel_s : Equiv.Bridge.TyRel sD (.struct false [.int 32, .fp .double]) :=
  .struct _ _ _ (.cons (.int 32) (.cons tyRel_dbl .nil))

theorem sized_flt : (LLVM2Lean.IR.Ty.fp .float).sized = true := by decide +kernel
theorem sized_dbl : (LLVM2Lean.IR.Ty.fp .double).sized = true := by decide +kernel
theorem sized_s : (LLVM2Lean.IR.Ty.struct false [.int 32, .fp .double]).sized = true := by
  decide +kernel

/-- The helpers are new on these types: none is an F3/F4 memory type. -/
theorem not_memTyD_flt : Equiv.Corr.memTyD fltD = false := by decide +kernel
theorem not_memTyD_dbl : Equiv.Corr.memTyD dblD = false := by decide +kernel
theorem not_memTyD_s : Equiv.Corr.memTyD sD = false := by decide +kernel

/-- The corpus pair with `double` in memory is in F5 on both sides. -/
example : Equiv.Corr.InF5D Equiv.Corr.FragmentF5Examples.dblMemV :=
  Equiv.Corr.FragmentF5Examples.inF5D_dblMem
example : Equiv.Corr.InF5L Equiv.Corr.FragmentF5Examples.dblMemM :=
  Equiv.Corr.FragmentF5Examples.inF5L_dblMem

/-! ## Mutations -/

theorem not_memTyD5_x80 : Equiv.Corr.memTyD5 x80D = false := by decide +kernel
theorem not_memTyD5_v2f : Equiv.Corr.memTyD5 v2fD = false := by decide +kernel
theorem not_byteTy5_x80 : byteTy5 x80D = false := by decide +kernel
theorem not_byteTy5_v2f : byteTy5 v2fD = false := by decide +kernel

end Equiv.Sim.MemF5Helpers.Examples
