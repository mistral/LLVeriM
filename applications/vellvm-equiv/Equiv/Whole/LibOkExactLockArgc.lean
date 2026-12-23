import Equiv.Whole.LibOkExactLockGlue
import Equiv.Whole.LibOkExactF4Entry

/-!
# (e2) The lock for `i32 main(i32, ptr)` at `LibOk'`

`LockMainArgcF4'Stmt` from the pinned leaves: `R := RPin … f args` (`R_F4 ∧ PinF4` at the start
`(f, args)` of `startL`).

- The entry pair is `LibOkExactF4Entry.pinF4_entry_argc`, at the start `ReachL`.
- The closure is the dispatcher `LibOkExactLockGlue.lockF4'_pin` (`lockF4'_pinF4`), with `CurOk` from `LibOk'`
  (`curOk_of_libOk'`) and the leaves `PinLeaves4` at every segment head.

The leaves are one premise, `LibOkExactLockGlue.PinLeavesF4Stmt` (shared with the main0 lock): every F4
pair, every start with `CurOk`, every segment head. The Props of `LibOkExactLockGlue` are proved as
stated there (`pinLeavesF4_of` combines them).
-/

namespace Equiv.Whole.LibOkExactLockArgc

open Equiv.Whole.RelF4
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel)
open Equiv.Corr (CorrWith FuncRel FnWit VDef VBlock InF4D InF4L)
open Equiv.Ops (MemInv PtrFragCanon MemF3)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.LibOkExactLockGlue (RPin PinLeavesF4Stmt lockF4'_pinF4 curOk_of_libOk')
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-- **(e2) The lock for `i32 main(i32, ptr)` at `LibOk'`**, from the pinned leaves. -/
theorem lockMainArgcF4' (hLv : PinLeavesF4Stmt) : Equiv.Whole.LibOkExactF4Stmt.LockMainArgcF4'Stmt := by
  intro q ws m hC hD hL df b0 f fn hdf hf hb0 hlen hty hn o F s0 pv pl s1 μ0
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28
    file args hLO hst hR
  have hLa := Equiv.Corr.inF4aL_of_inF4L hL
  refine ⟨RPin q ws m F s0.2.2 o f args, ?_, ?_⟩
  · exact Equiv.Whole.LibOkExactF4Entry.pinF4_entry_argc q ws m hC hD hLa df b0 f fn hdf hf hb0 hlen
      hty hn o F s0 pv pl s1 μ0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
      h21 h22 h23 h24 h25 h26 h27 h28 f args hR
  · exact lockF4'_pinF4 hLv q ws m hC hD hL F s0.2.2 o (curOk_of_libOk' hLO hst)

end Equiv.Whole.LibOkExactLockArgc
