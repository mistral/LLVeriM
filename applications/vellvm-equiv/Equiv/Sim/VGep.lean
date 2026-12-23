import Equiv.Sim.VMem

/-!
# Symbolic execution of `getelementptr`

`gep_steps_h` is structurally recursive with a large match: `simp` cannot unfold it at a concrete
type and index list without timing out in `whnf`. These are its equations for the cases `vstep`
meets (an `iN` index with `N ≤ 64` into an array, the end of the index list), proved once from
the generated equation `gep_steps_h.eq_def`, so that `vstep` rewrites a concrete `eval_gep`
without unfolding the match.
-/

open Vellvm.Numeric Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Operations.Gep Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Sizeof Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.VellvmIntegers (signed)

namespace Equiv.Sim

attribute [local instance] IPZ IPZTheory

/-- The pointer size of the infinite-pointer parameters: 8 bytes. -/
theorem pointer_size_V : pointer_size = 8 := by
  simp only [pointer_size, store_size_dtyp, Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp,
    Vellvm.Semantics.Implementations.Sizeof.Sizeof_dtyp_base, Vellvm.Semantics.Implementations.Sizeof.ptr_size]
  rfl

/-- The width of the gep index type: 64 bits. -/
theorem gep_index_bits_V : gep_index_bits = 64 := by
  simp only [gep_index_bits, pointer_size_V]; rfl

/-- An alias for the generated equation (a quoted name in `vstep` does not realise `eq_def`). -/
abbrev gep_steps_h_eq := @gep_steps_h.eq_def

/-- An `iN` index with `N ≤ 64` is its signed value. -/
theorem gep_index_I (sz : positive) (i) (h : Z.leb (Zpos sz) 64 = true) :
    gep_index (DVALUE_Base (DVALUE_I sz i)) = some (signed i) := by
  simp only [gep_index, gep_index_bits_V, h, ↓reduceIte]

/-- The end of the index list. -/
theorem gep_steps_h_nil (t : dtyp) : gep_steps_h t [] = (pure (NoPois []) : EOU (Option _)) := by
  rw [gep_steps_h_eq]

/-- An `iN` index (`N ≤ 64`) into an array: one step of the element's alloc size. -/
theorem gep_steps_h_array (n : N) (t : dtyp) (sz i) (vs : List dvalue) (h : Z.leb (Zpos sz) 64 = true) :
    gep_steps_h (DTYPE_Array false n t) (DVALUE_Base (DVALUE_I sz i) :: vs) =
    List.cons (signed i, Z.of_N (alloc_size_dtyp t)) <$> gep_steps_h t vs := by
  rw [gep_steps_h_eq]
  simp only [gep_indexable, gep_index_I sz i h, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    sequential_stride]

/-- The first index (`iN`, `N ≤ 64`) steps over whole objects of the pointee type. -/
theorem gep_steps_I (t : dtyp) (sz i) (vs : List dvalue) (h : Z.leb (Zpos sz) 64 = true) :
    gep_steps t (DVALUE_Base (DVALUE_I sz i) :: vs) =
    List.cons (signed i, Z.of_N (alloc_size_dtyp t)) <$> gep_steps_h t vs := by
  simp only [gep_steps, gep_index_I sz i h]

/-- `gep_steps_h_array` at the `i64` and `i32` indices, for `simp`. -/
theorem gep_steps_h_array_64 (n : N) (t : dtyp) (i) (vs : List dvalue) :
    gep_steps_h (DTYPE_Array false n t) (DVALUE_Base (DVALUE_I 64 i) :: vs) =
    List.cons (signed i, Z.of_N (alloc_size_dtyp t)) <$> gep_steps_h t vs :=
  gep_steps_h_array n t 64 i vs rfl
theorem gep_steps_h_array_32 (n : N) (t : dtyp) (i) (vs : List dvalue) :
    gep_steps_h (DTYPE_Array false n t) (DVALUE_Base (DVALUE_I 32 i) :: vs) =
    List.cons (signed i, Z.of_N (alloc_size_dtyp t)) <$> gep_steps_h t vs :=
  gep_steps_h_array n t 32 i vs rfl

/-- `gep_steps_I` at the `i64` and `i32` indices, for `simp`. -/
theorem gep_steps_64 (t : dtyp) (i) (vs : List dvalue) :
    gep_steps t (DVALUE_Base (DVALUE_I 64 i) :: vs) =
    List.cons (signed i, Z.of_N (alloc_size_dtyp t)) <$> gep_steps_h t vs :=
  gep_steps_I t 64 i vs rfl
theorem gep_steps_32 (t : dtyp) (i) (vs : List dvalue) :
    gep_steps t (DVALUE_Base (DVALUE_I 32 i) :: vs) =
    List.cons (signed i, Z.of_N (alloc_size_dtyp t)) <$> gep_steps_h t vs :=
  gep_steps_I t 32 i vs rfl

end Equiv.Sim
