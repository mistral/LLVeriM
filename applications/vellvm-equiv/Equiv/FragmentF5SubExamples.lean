import Equiv.FragmentF5Sub
import Equiv.Corr.Literal

/-!
# `InF5noNaNBitcast` on programs

Each membership and non-membership is decided by the kernel (`decide +kernel`, no `native_decide`)
on Vellvm's OCaml dump (`vellvm_ast%`).
-/

namespace Equiv.FragmentF5SubExamples

open Equiv.Fragment

/-- **The excluded witness F5d-1049** (D-0011): `bitcast float %v3 to i32` of a NaN
decides the run.
Vellvm ub; LLVM2Lean `ret poison` at seeds 1/3/5/7/8. It is in F5 but not in the sub-fragment. -/
def f5d1049P : Prog := vellvm_ast% "data/f5-sub/F5d-1049.ll.v.ast"
theorem inF5_F5d1049 : InF5 f5d1049P := by decide +kernel
theorem not_inF5noNaNBitcast_F5d1049 : ¬ InF5noNaNBitcast f5d1049P := by decide +kernel
theorem not_inF5frNoNaNBitcast_F5d1049 : ¬ InF5frNoNaNBitcast f5d1049P := by decide +kernel

/-- `fnan.ll`: `bitcast double → i64` of `0/0 + 1` (E3): excluded. -/
def fnanP : Prog :=
  vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/fnan.ll.v.ast"
theorem inF5_fnan : InF5 fnanP := by decide +kernel
theorem not_inF5noNaNBitcast_fnan : ¬ InF5noNaNBitcast fnanP := by decide +kernel

/-- Vellvm's `subnormal_float.ll`: `fcmp` of `float` literals only: kept. -/
def subnormalFloatP : Prog :=
  vellvm_ast% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/float/subnormal_float.ll.v.ast"
theorem inF5noNaNBitcast_subnormalFloat : InF5noNaNBitcast subnormalFloatP := by decide +kernel

/-- `punning.ll` (hand-written, `data/f5-sub/`): a `store double` then a `load i64` of the same
bytes, no `bitcast`. In F5, excluded by the memory clause of `noFpBits`. -/
def punningP : Prog := vellvm_ast% "data/f5-sub/punning.ll.v.ast"
theorem inF5_punning : InF5 punningP := by decide +kernel
theorem not_inF5noNaNBitcast_punning : ¬ InF5noNaNBitcast punningP := by decide +kernel

/-- `nan_fcmp.ll` (hand-written, `data/f5-sub/`): a NaN (`0/0`) observed through `fcmp` only, and an
i2f `bitcast` (allowed): kept. Both sides return 1. -/
def nanFcmpP : Prog := vellvm_ast% "data/f5-sub/nan_fcmp.ll.v.ast"
theorem inF5noNaNBitcast_nanFcmp : InF5noNaNBitcast nanFcmpP := by decide +kernel
theorem not_inF4_nanFcmp : ¬ InF4 nanFcmpP := by decide +kernel

example : InF5frNoNaNBitcast nanFcmpP := inF5noNaNBitcast_nanFcmp.inF5frNoNaNBitcast
example : InF5 nanFcmpP := inF5noNaNBitcast_nanFcmp.inF5

end Equiv.FragmentF5SubExamples
