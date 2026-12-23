import Equiv.Differences.MemKit
import Equiv.Whole.Defs
import Equiv.Corr.Literal
import Equiv.FragmentX
import Equiv.FragmentXMono
import Equiv.Whole.UBFreeF4
import Equiv.Whole.UBFreeF4AllocEndVecElem
import Equiv.Whole.ExamplesRunF4
import Equiv.Differences.D0050
import Equiv.Whole.GlobalAlignF4

/-!
# Rule-6 programs for `UBFreeF4` (`docs/hypotheses/ubfree/`)

* `constwrite.ll` (D-0008): **mutation**, `¬ UBFreeL` (`not_ubfree_constwrite`, proved).
* `global_array.ll`: **instance**, `UBFreeL` (`ubfree_global_array_stmt`, statement).
* `global_array.ll`: **control** for `AlignedRunL` (`alignedRunL_global_array_stmt`, statement).
* `align_bigglobal.ll` (D-0009, global over 128 bits; a D-0053 instance): in F4, LLVM2Lean
  `ret 67305985` at `Orc.zero` (`big_ret`); Vellvm `i32 67305985` too (its one address happens to
  be 4-aligned), but its log has alignment 1, so the run is `BadAlign` (checked over every
  layout), a `BadAlignL` position: `AlignedRun` does not follow from `UBFreeL`
  (`big_ubfree_not_alignedL_stmt`).
* `D-0050.ll` (struct `alloca` without `align`): in F4 (`inF4_d50`), LLVM2Lean `ret 5` at
  `Orc.zero` (`D0050.runL_d50`); Vellvm UB "Load with overestimated alignment": a `BadAlignL`
  position (`d50_ubfree_not_alignedL_stmt`).
* `align_structglobal.ll` (D-0053, `{i32, i32}` global, `load i64, align 8`): LLVM2Lean `ret 1`
  (`sg_ret`); Vellvm `i32 1` too (its address happens to be 8-aligned), but its log has alignment
  4, so `BadAlign` over `logG` holds (`sg_ubfree_not_alignedL_stmt`).
* `D-0053.ll` (small struct global): its `¬ RunF3On4` witness is
  `GlobalAlignF4.not_alignedOn4_d53` (BadAlign at the `load i8 @g, align 8` position; also
  `not_runF3On4_d53`, via the shared `badAlign_logG_global`); LLVM2Lean `ret 5`. Its
  `¬ AlignedRunL` form is `d53_ubfree_not_alignedL_stmt`: a `BadAlignL` position through
  `AlignLCand`'s global case (`Ty.globalAlign {i8} = 8`).
* `allocend_structpad_ctl.ll` (control for condition (4)): `alloca {i32, i8}`, byte 7 (tail
  padding): inside both blocks (Vellvm `Store_size` 8, LLVM2Lean alloc size 8); Vellvm `i32 7`,
  LLVM2Lean `ret 7` (`stp_ret`), `AllocEndVec` holds (`allocEndVec_stp`).
* `allocend_v3i8.ll` (D-0026, vector `alloca`): in F4, LLVM2Lean `ret 7` at `Orc.zero` (`v3_ret`);
  Vellvm UB "Writing to unallocated memory": `BadAllocEnd` does not follow from `UBFreeL`
  (`v3_ubfree_not_allocEnd_stmt`); the static premise `AllocEndVec` excludes it
  (`not_allocEndVec_v3`).
-/

namespace Equiv.Whole.UBFreeF4Examples
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Differences.MemKit Equiv.Whole

def bigP : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/ubfree/align_bigglobal.v.ast"
def bigM : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/ubfree/align_bigglobal.ll"
def v3P : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/ubfree/allocend_v3i8.v.ast"
def v3M : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/ubfree/allocend_v3i8.ll"
def stpP : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/ubfree/allocend_structpad_ctl.v.ast"
def stpM : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/ubfree/allocend_structpad_ctl.ll"
def sgP : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/ubfree/align_structglobal.v.ast"
def sgM : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/ubfree/align_structglobal.ll"
def cwP : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/ubfree/constwrite.v.ast"
def cwM : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/ubfree/constwrite.ll"
def elemP : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/ubfree/allocend_elem_ok.v.ast"

theorem inF4_big : Equiv.Fragment.InF4 bigP := by decide +kernel
theorem inF4_v3 : Equiv.Fragment.InF4 v3P := by decide +kernel
theorem inF4_cw : Equiv.Fragment.InF4 cwP := by decide +kernel
theorem inF4_stp : Equiv.Fragment.InF4 stpP := by decide +kernel
theorem inF4_sg : Equiv.Fragment.InF4 sgP := by decide +kernel
theorem inF4_d50 : Equiv.Fragment.InF4 Equiv.Differences.Vellvm.D0050.d50P := by decide +kernel

set_option maxRecDepth 100000 in
theorem big_ret : retOf (Exec.run {} bigM (Exec.callSetup bigM 0 []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 67305985)) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sg_ret : retOf (Exec.run {} sgM (Exec.callSetup sgM 0 []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 1)) := by decide +kernel
set_option maxRecDepth 100000 in
theorem v3_ret : retOf (Exec.run {} v3M (Exec.callSetup v3M 0 []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 7)) := by decide +kernel
set_option maxRecDepth 100000 in
theorem stp_ret : retOf (Exec.run {} stpM (Exec.callSetup stpM 0 []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 7)) := by decide +kernel
set_option maxRecDepth 100000 in
theorem cw_ub : ubOf (Exec.run {} cwM (Exec.callSetup cwM 0 []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some "store to read-only memory" := by decide +kernel

theorem start_cw : startL cwM "constwrite.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := cwM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-- **Rule 6, mutation (proved)**: `constwrite.ll` is not UB-free: at `Orc.zero`, a `LibOk`
oracle, the store to the `constant` `@c` is UB "store to read-only memory". -/
theorem not_ubfree_constwrite : ¬ UBFreeF4.UBFreeL cwM "constwrite.ll" := by
  intro h
  obtain ⟨evs, s, hr⟩ := runAt_ub cw_ub
  exact h 0 (pure []) start_cw Orc.zero (libOk_zero _ _) evs _ s
    (by rw [Equiv.Whole.Glue.runL_nil]; exact hr)

/-- **Rule 6, instance (statement)**: `global_array.ll` (Vellvm `i32 50`) is UB-free at every
`LibOk` oracle. To be proved with the lemmas (its run reads no oracle answer that changes its
path: no `malloc`, no output). -/
def ubfree_global_array_stmt : Prop :=
  UBFreeF4.UBFreeL ExamplesRunF4.F4_global_arrayM "global_array.ll"

/-- **Rule 6, `AlignedRunL` control (statement)**: on `global_array.ll` (a global
`[3 x i32]` read by two `load ..., align 4`), the residual premise `AlignedRunL` holds: every access
is aligned for Vellvm's logged alignment (`declAlign [3 x i32] = 4`), so there is no `BadAlign`
position, hence no `BadAlignL` one. Together with the witnesses below, the premise is neither vacuous
nor trivially true. -/
def alignedRunL_global_array_stmt : Prop :=
  UBFreeF4.AlignedRunL ExamplesRunF4.F4_global_arrayP

/-- **Why `AlignedRunL` is kept, global over 128 bits (statement)**: `align_bigglobal.ll` is
UB-free in LLVM2Lean (`big_ret` at `Orc.zero`), yet its Vellvm run has a `BadAlignL` position
(alignment 1 logged for the `[32 x i8]` global, `load i32, align 4`, `Ty.globalAlign` 16). By
`alignedRun4_iff`, `AlignedRun4` fails with it. -/
def big_ubfree_not_alignedL_stmt : Prop :=
  UBFreeF4.UBFreeL bigM "align_bigglobal.ll" ∧ ¬ UBFreeF4.AlignedRunL bigP

/-- **Why `AlignedRunL` is kept, struct global of at most 128 bits (statement; D-0053; condition
(3))**: `align_structglobal.ll` (`@s = global {i32, i32}`, `load i64, align 8`) is
UB-free in LLVM2Lean (`sg_ret`, `ret 1` at `Orc.zero`: `Ty.globalAlign {i32, i32} = 8`), yet Vellvm
logs `declAlign {i32, i32} = 4` and the load is a `BadAlignL` position. -/
def sg_ubfree_not_alignedL_stmt : Prop :=
  UBFreeF4.UBFreeL sgM "align_structglobal.ll" ∧ ¬ UBFreeF4.AlignedRunL sgP

/-- **Why `AlignedRunL` is kept, struct `alloca` without `align` (statement; D-0050)**: LLVM2Lean
returns 5 (`D0050.runL_d50`; the `alloca {i8}` is 8-aligned, `Ty.prefAlign`), Vellvm logs
alignment 1 and the `load i8, align 8` is a `BadAlignL` position. -/
def d50_ubfree_not_alignedL_stmt : Prop :=
  UBFreeF4.UBFreeL Equiv.Differences.D0050.d50M "D-0050.ll" ∧
    ¬ UBFreeF4.AlignedRunL Equiv.Differences.Vellvm.D0050.d50P

/-- **Why `AlignedRunL` is kept, small struct global (statement; D-0053, `D-0053.ll`)**: LLVM2Lean
returns 5 (`D0053.runL_d53`; `@g = global {i8}` is placed at
`Ty.globalAlign {i8} = 8`), Vellvm logs `declAlign {i8} = 1` and the `load i8, ptr @g, align 8` is a
`BadAlignL` position. -/
def d53_ubfree_not_alignedL_stmt : Prop :=
  UBFreeF4.UBFreeL Equiv.Whole.GlobalAlignF4.d53M "D-0053.ll" ∧
    ¬ UBFreeF4.AlignedRunL Equiv.Whole.GlobalAlignF4.d53P

/-- **Why `AllocEndVec` is kept (statement)**: `allocend_v3i8.ll` is UB-free in LLVM2Lean (`v3_ret`
at `Orc.zero`), yet its Vellvm run has a `BadAllocEnd` position (byte 3 of a 3-byte
`<3 x i8>` allocation). -/
def v3_ubfree_not_allocEnd_stmt : Prop :=
  UBFreeF4.UBFreeL v3M "allocend_v3i8.ll" ∧
    ∃ F x, GlueF4.Reach4 v3P F x ∧
      RunHypF3.BadAllocEnd F (GlueF4.withLogG (Equiv.Corr.lower v3P) x)

/-- `AllocEndVec` fails on `allocend_v3i8.ll` (`alloca <3 x i8>`) and holds on `global_array.ll`. -/
theorem not_allocEndVec_v3 : ¬ UBFreeF4.AllocEndVec v3P := by
  unfold UBFreeF4.AllocEndVec; decide +kernel
theorem allocEndVec_stp : UBFreeF4.AllocEndVec stpP := by
  unfold UBFreeF4.AllocEndVec; decide +kernel
theorem allocEndVec_global_array : UBFreeF4.AllocEndVec ExamplesRunF4.F4_global_arrayP := by
  unfold UBFreeF4.AllocEndVec; decide +kernel


/-- Rule-6 mutation for `AllocEndVecElem`: `allocend_v3i8.ll` uses
its `<3 x i8>` alloca in a `getelementptr`, so the refined premise also fails, and `KeptE` still
excludes this real divergence. -/
theorem not_allocEndVecElem_v3 : ¬ UBFreeF4.AllocEndVecElem v3P := by
  unfold UBFreeF4.AllocEndVecElem; decide +kernel
theorem allocEndVecElem_stp : UBFreeF4.AllocEndVecElem stpP :=
  UBFreeF4.allocEndVecElem_of_allocEndVec allocEndVec_stp

/-- `storeSizeT` of the two types in `allocend_elem_ok.v.ast`. `typ_to_dtyp` is defined by
well-founded recursion, which the kernel does not unfold, so these are rewritten before
`decide +kernel`. -/
theorem storeSizeT_v3i16 :
    UBFreeF4.storeSizeT (Vellvm.Syntax.LLVMAst.TYPE_Vector 3 (Vellvm.Syntax.LLVMAst.TYPE_I 16)) = 6 := by
  simp [UBFreeF4.storeSizeT, Vellvm.Syntax.TypToDtyp.typ_to_dtyp,
    Vellvm.Syntax.TypToDtyp.typ_to_dtyp_base_option, Vellvm.Syntax.DynamicTypes.vector_dtyp_base_dec,
    Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp]
  decide
theorem storeSizeT_i16 : UBFreeF4.storeSizeT (Vellvm.Syntax.LLVMAst.TYPE_I 16) = 2 := by
  simp [UBFreeF4.storeSizeT, Vellvm.Syntax.TypToDtyp.typ_to_dtyp,
    Vellvm.Syntax.TypToDtyp.typ_to_dtyp_base_option,
    Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp]
  decide

/-- **Positive witness of the refinement** (rule 6): the program parsed in
`docs/hypotheses/ubfree/allocend_elem_ok.v.ast` has a `vecPad` alloca `<3 x i16>` (Vellvm's store
size 6, LLVM2Lean's alloc size 8) used only as the pointer of a whole-vector `store`/`load` and of
an `i16` `load` at offset 0. `AllocEndVec` fails and `AllocEndVecElem` holds, so `KeptE` is
strictly weaker than `Kept` on an F4 program (`inF4_elem`). The `allocEndVecElem` side is
kernel-decided for the two `storeSizeT` values. -/
theorem inF4_elem : Equiv.Fragment.InF4 elemP := by decide +kernel
theorem allocEndVecElem_elem_not_allocEndVec :
    UBFreeF4.allocEndVecElem elemP = true ∧ UBFreeF4.allocEndVec elemP = false := by
  refine ⟨?_, by decide +kernel⟩
  simp [UBFreeF4.allocEndVecElem, UBFreeF4.elemUsesOk, UBFreeF4.elemUseOk, elemP,
    Equiv.Fragment.defs, Equiv.FragX.blocksOf, storeSizeT_v3i16, storeSizeT_i16]
  decide +kernel

end Equiv.Whole.UBFreeF4Examples
