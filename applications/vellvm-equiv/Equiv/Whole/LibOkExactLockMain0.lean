import Equiv.Whole.LibOkExactLockArgc
import Equiv.Whole.RelF4MainEntry0At
import Equiv.Whole.LibOkExactF4Asm
import Equiv.Whole.LibOkExactF4NoEnd

/-!
# The lock for `i32 main()` at `LibOk'`

`LockMain0F4'Stmt` (`LibOkExactF4Stmt`) from the leaves. The relation is
`LibOkExactLockGlue.RPin … f args` (`R_F4 ∧ PinF4` at the start `(f, args)` of `startL`):

* entry: `LibOkExactF4Entry.pinF4_entry0`, at `inF4aL_of_inF4L hL`, with
  the `ReachL` premise of the statement passed through;
* closure: `LibOkExactLockGlue.lockF4'_pinF4` (the dispatcher at `PinLeavesF4Stmt`), with `CurOk`
  from `curOk_of_libOk'`.

The leaves are `LibOkExactLockGlue.PinLeavesF4Stmt`, as stated in `LibOkExactLockGlue`.
`lockMain0F4'` is the thin wrapper, the twin of `LibOkExactLockArgc.lockMainArgcF4'`.

`equiv_F4'_of_leaves` is the assembly at the leaves: `LibOkExactF4Stmt.assemblyF4'` with
`GlueF4.noEndF4'_div` and the two locks, so `equiv_F4'_stmt` follows from `PinLeavesF4Stmt` alone.
-/

namespace Equiv.Whole.LibOkExactLockMain0

open Equiv.Bridge (MemMap)
open Equiv.Corr (CorrWith FnWit VDef InF4D InF4L)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.TopLevel
open LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.LibOkExactLockGlue (RPin PinLeavesF4Stmt lockF4'_pinF4 curOk_of_libOk')

set_option autoImplicit false

/-- **(e1) The lock for `i32 main()` at `LibOk'`**, from the pinned leaves: `R := RPin … f args`,
entered by `pinF4_entry0` and closed by `lockF4'_pinF4`. -/
theorem lockMain0F4' (hLv : PinLeavesF4Stmt) : LibOkExactF4Stmt.LockMain0F4'Stmt := by
  intro q ws m hC hD hL df b0 f fn hdf hf hb0 hargs hty o F s0 σ2 va f' s1 μ0 h1 h2 h3 h4 h5 h6 h7
    h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 file args ho hst hR
  refine ⟨RPin q ws m F s0.2.2 o f args, ?_,
    lockF4'_pinF4 hLv q ws m hC hD hL F s0.2.2 o (curOk_of_libOk' ho hst)⟩
  exact LibOkExactF4Entry.pinF4_entry0 q ws m hC hD (Equiv.Corr.inF4aL_of_inF4L hL) df b0 f fn hdf
    hf hb0 hargs hty o F s0 σ2 va f' s1 μ0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
    h18 h19 h20 h21 h22 f args hR

/-- **`equiv_F4` at `LibOk'`, from the pinned leaves** (the assembly (f)): `assemblyF4'` with the
alt-7-free divergence lemma `noEndF4'_div` and the locks `lockMain0F4'`, `lockMainArgcF4'`. The one
open input is `PinLeavesF4Stmt`. -/
theorem equiv_F4'_of_leaves (hLv : PinLeavesF4Stmt) : Equiv.Whole.LibOkExactF4.equiv_F4'_stmt :=
  LibOkExactF4Stmt.assemblyF4' GlueF4.noEndF4'_div (lockMain0F4' hLv)
    (LibOkExactLockArgc.lockMainArgcF4' hLv)

end Equiv.Whole.LibOkExactLockMain0
