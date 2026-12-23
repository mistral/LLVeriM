import Equiv.Ops.GInitF4DecExamples
import Equiv.Whole.GlueF4

/-!
Rule 6 for `FragmentF4.allocEqD` and `GlobalsLog`'s size conjunct.

* **Mutation:** `@v3 = global <3 x i32> zeroinitializer` passes `memTyD` but not `allocEqD`:
  Vellvm's store size is 12 and its alloc size 16 (LLVM2Lean's block is `allocSize` = 16 bytes),
  so `globalOkD` (and with it `InF4D`) rejects it through this clause alone.
* **Instance:** `<4 x i32>` (16 = 16) passes; `global_vec.ll` (`@v = global <4 x i32>`) and
  `global_struct.ll` stay in `InF4D` (`GInitF4Examples.hgi_vec`/`inF4D_struct`), and
  `GlueF4.globalsNoTail_of_inF4D` gives `GlobalsNoTail` from the decider for them.
* **At entry, on a real run:** `MemInvInitF4LogExamples.memInv_init_F4_log_P_o0` (with
  `hnt_P`) gives `GlobalsLog`, with `k.size = μ.size aid`, on `entry_f4.ll`.
-/

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Equiv.Corr

namespace Equiv.Ops.GlobalObjSizeExamples

def vecTy (n : N) : dtyp := DTYPE_Array true n (DTYPE_Base (DTYPE_I 32))

def gVec (n : N) : global dtyp :=
  { g_ident := Name (string.ofString "v"), g_typ := vecTy n, g_constant := false,
    g_exp := some EXP_Zero_initializer,
    g_externally_initialized := false, g_alias := false, g_annotations := [] }

/-- `<3 x i32>` is a memory type of F4's decider … -/
example : memTyD (vecTy 3) = true := by decide +kernel
/-- … with store size 12 and alloc size 16 on Vellvm's side. -/
example : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (vecTy 3)).toNat = 12 := by
  decide +kernel
example : (@Vellvm.Semantics.Interfaces.Sizeof.alloc_size_dtyp
    Vellvm.Semantics.Implementations.Sizeof.SizeofV (vecTy 3)).toNat = 16 := by decide +kernel
/-- `allocEqD` alone rejects it. -/
theorem not_allocEqD_vec3 : allocEqD (vecTy 3) = false := by decide +kernel
theorem not_globalOkD_vec3 : globalOkD [] (gVec 3) = false := by decide +kernel

/-- `<4 x i32>`: no tail padding, accepted. -/
theorem allocEqD_vec4 : allocEqD (vecTy 4) = true := by decide +kernel
theorem globalOkD_vec4 : globalOkD [] (gVec 4) = true := by decide +kernel

/-- The real programs of F4 with a vector and a struct global keep `GlobalsNoTail`. -/
theorem globalsNoTail_vec : Equiv.Ops.MemInvInitF4.GlobalsNoTail Equiv.Ops.GInitF4Examples.vecV :=
  Equiv.Whole.GlueF4.globalsNoTail_of_inF4D (by decide +kernel)
theorem globalsNoTail_struct :
    Equiv.Ops.MemInvInitF4.GlobalsNoTail Equiv.Ops.GInitF4Examples.structV :=
  Equiv.Whole.GlueF4.globalsNoTail_of_inF4D Equiv.Ops.GInitF4Examples.inF4D_struct

end Equiv.Ops.GlobalObjSizeExamples
