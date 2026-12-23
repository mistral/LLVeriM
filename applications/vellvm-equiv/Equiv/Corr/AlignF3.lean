import Equiv.Corr.FragmentF3
import Equiv.Ops.LayoutMemTy

/-!
# Positive `alloca` alignment under F3's `allocaAnnD`
-/

namespace Equiv.Corr
open Vellvm.Syntax.LLVMAst
open Vellvm.Syntax.DynamicTypes (dtyp dtyp_base)

/-! ### `align` of an `alloca` is positive (`alignOk_pos`)

Vellvm places an `alloca` at its declared alignment `declAlign t anns` (`RunHypF3.declAlign`): the
first explicit `align`, else the preferred alignment of `t`. Under `allocaAnnD` the explicit one is
a power of two, and every preferred alignment is at least 1, so the declared alignment is positive.
This is `reach_vAligned`'s premise `hpos` for the log entry of an F3 `alloca`. -/

theorem pow2Le32_pos {x : Int} (h : Equiv.FragX.pow2Le32 x = true) : 0 < x := by
  simp only [Equiv.FragX.pow2Le32, List.any_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨i, -, rfl⟩ := h
  exact Int.pow_pos (by decide)

/-- Every preferred alignment of Vellvm's layout is at least 1. -/
theorem preferred_alignment_pos :
    ∀ t : dtyp, 0 < (Vellvm.Semantics.Interfaces.Sizeof.preferred_alignment
      (Vellvm.Semantics.Implementations.Sizeof.Dtyp_alignment t)).toNat
  | .DTYPE_Base b => by
    rw [Vellvm.Semantics.Implementations.Sizeof.Dtyp_alignment.eq_def]
    simp only
    cases b with
    | DTYPE_FP f => cases f <;> decide
    | _ => simp only [Vellvm.Semantics.Implementations.Sizeof.Dtyp_base_alignment] <;>
        (repeat' split) <;> decide
  | .DTYPE_Struct true _ => by
    rw [Vellvm.Semantics.Implementations.Sizeof.Dtyp_alignment.eq_def]
    show 0 < (1 : N).toNat
    decide
  | .DTYPE_Struct false fs => by
    rw [Vellvm.Semantics.Implementations.Sizeof.Dtyp_alignment.eq_def]
    simp only
    suffices ∀ (fs : List dtyp) (acc : Vellvm.Semantics.Interfaces.Sizeof.alignment),
        0 < acc.preferred_alignment.toNat →
        0 < (fs.foldl (fun acc f => Vellvm.Semantics.Implementations.Sizeof.max_alignment acc
          (Vellvm.Semantics.Implementations.Sizeof.Dtyp_alignment f)) acc).preferred_alignment.toNat
      from this fs _ (by decide)
    intro fs
    induction fs with
    | nil => intro acc h; exact h
    | cons f fs ih =>
      intro acc h
      apply ih
      show 0 < (N.max _ _).toNat
      rw [Vellvm.Semantics.Interfaces.Sizeof.N_toNat_max]
      exact Nat.lt_of_lt_of_le h (Nat.le_max_left _ _)
  | .DTYPE_Array true sz t => by
    rw [Vellvm.Semantics.Implementations.Sizeof.Dtyp_alignment.eq_def]
    cases t with
    | DTYPE_Base b =>
      simp only [Vellvm.Semantics.Implementations.Sizeof.vector_alignment]
      show 0 < (N.pow (Npos (xO xH)) _).toNat
      rw [Equiv.Ops.LayoutMemTy.pow2_toNat]; exact Nat.two_pow_pos _
    | _ => exact preferred_alignment_pos _
  | .DTYPE_Array false _ t => by
    rw [Vellvm.Semantics.Implementations.Sizeof.Dtyp_alignment.eq_def]
    exact preferred_alignment_pos t

/-- **`alignOk_pos`**: the declared alignment of an F3 `alloca` (`allocaAnnD`) is positive. Its
left-hand side is `RunHypF3.declAlign t anns`. -/
theorem alignOk_pos (t : dtyp) {anns : List (annotation dtyp)} (h : anns.all allocaAnnD = true) :
    0 < ((Vellvm.Semantics.Attributes.explicit_alignment anns).getD
      (Vellvm.Semantics.Interfaces.Sizeof.preferred_alignment
        (Vellvm.Semantics.Implementations.Sizeof.Dtyp_alignment t))).toNat := by
  induction anns with
  | nil => exact preferred_alignment_pos t
  | cons a anns ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases a with
    | ANN_align x =>
      have hx := pow2Le32_pos (by simpa [allocaAnnD] using h.1)
      simp only [Vellvm.Semantics.Attributes.explicit_alignment, Vellvm.Utils.ListUtil.find_option,
        ann_align, Vellvm.Numeric.Rocqlib.option_map, Option.getD_some,
        Equiv.Bridge.Num.Z_to_N_toNat]
      simp only [Equiv.FragX.litInt] at hx
      show 0 < (Z.of_num_int x).toInt.toNat
      omega
    | _ => simp [allocaAnnD] at h

end Equiv.Corr
