import LLVM2Lean.Validations.Value.LlubiHarness

/-!
# The llubi-checked table (generated), part 3

Each case was run through llubi (LLVM 23.1.6, `--verbose`) by
`LLVM2Lean/Validations/Value/llubi_gen.py`; do not edit by hand. Format and evaluator:
`LLVM2Lean/Validations/Value/LlubiHarness.lean`.
-/

namespace LLVM2Lean.Validations.Value.Llubi

def table36 : String := "
ib ushl.sat - 8 -128 -1 P
ib ushl.sat - 8 -128 -128 P
ib ushl.sat - 8 -128 127 P
ib ushl.sat - 8 -128 2 -1
ib ushl.sat - 8 -128 -2 P
ib ushl.sat - 8 -128 P P
ib ushl.sat - 8 127 0 127
ib ushl.sat - 8 127 1 -2
ib ushl.sat - 8 127 -1 P
ib ushl.sat - 8 127 -128 P
ib ushl.sat - 8 127 127 P
ib ushl.sat - 8 127 2 -1
ib ushl.sat - 8 127 -2 P
ib ushl.sat - 8 127 P P
ib ushl.sat - 8 2 0 2
ib ushl.sat - 8 2 1 4
ib ushl.sat - 8 2 -1 P
ib ushl.sat - 8 2 -128 P
ib ushl.sat - 8 2 127 P
ib ushl.sat - 8 2 2 8
ib ushl.sat - 8 2 -2 P
ib ushl.sat - 8 2 P P
ib ushl.sat - 8 -2 0 -2
ib ushl.sat - 8 -2 1 -1
ib ushl.sat - 8 -2 -1 P
ib ushl.sat - 8 -2 -128 P
ib ushl.sat - 8 -2 127 P
ib ushl.sat - 8 -2 2 -1
ib ushl.sat - 8 -2 -2 P
ib ushl.sat - 8 -2 P P
ib ushl.sat - 8 P 0 P
ib ushl.sat - 8 P 1 P
ib ushl.sat - 8 P -1 P
ib ushl.sat - 8 P -128 P
ib ushl.sat - 8 P 127 P
ib ushl.sat - 8 P 2 P
ib ushl.sat - 8 P -2 P
ib ushl.sat - 8 P P P
ib sshl.sat - 8 0 0 0
ib sshl.sat - 8 0 1 0
ib sshl.sat - 8 0 -1 P
ib sshl.sat - 8 0 -128 P
ib sshl.sat - 8 0 127 P
ib sshl.sat - 8 0 2 0
ib sshl.sat - 8 0 -2 P
ib sshl.sat - 8 0 P P
ib sshl.sat - 8 1 0 1
ib sshl.sat - 8 1 1 2
ib sshl.sat - 8 1 -1 P
ib sshl.sat - 8 1 -128 P
ib sshl.sat - 8 1 127 P
ib sshl.sat - 8 1 2 4
ib sshl.sat - 8 1 -2 P
ib sshl.sat - 8 1 P P
ib sshl.sat - 8 -1 0 -1
ib sshl.sat - 8 -1 1 -2
ib sshl.sat - 8 -1 -1 P
ib sshl.sat - 8 -1 -128 P
ib sshl.sat - 8 -1 127 P
ib sshl.sat - 8 -1 2 -4
ib sshl.sat - 8 -1 -2 P
ib sshl.sat - 8 -1 P P
ib sshl.sat - 8 -128 0 -128
ib sshl.sat - 8 -128 1 -128
ib sshl.sat - 8 -128 -1 P
ib sshl.sat - 8 -128 -128 P
ib sshl.sat - 8 -128 127 P
ib sshl.sat - 8 -128 2 -128
ib sshl.sat - 8 -128 -2 P
ib sshl.sat - 8 -128 P P
ib sshl.sat - 8 127 0 127
ib sshl.sat - 8 127 1 127
ib sshl.sat - 8 127 -1 P
ib sshl.sat - 8 127 -128 P
ib sshl.sat - 8 127 127 P
ib sshl.sat - 8 127 2 127
ib sshl.sat - 8 127 -2 P
ib sshl.sat - 8 127 P P
ib sshl.sat - 8 2 0 2
ib sshl.sat - 8 2 1 4
ib sshl.sat - 8 2 -1 P
ib sshl.sat - 8 2 -128 P
ib sshl.sat - 8 2 127 P
ib sshl.sat - 8 2 2 8
ib sshl.sat - 8 2 -2 P
ib sshl.sat - 8 2 P P
ib sshl.sat - 8 -2 0 -2
ib sshl.sat - 8 -2 1 -4
ib sshl.sat - 8 -2 -1 P
ib sshl.sat - 8 -2 -128 P
ib sshl.sat - 8 -2 127 P
ib sshl.sat - 8 -2 2 -8
ib sshl.sat - 8 -2 -2 P
ib sshl.sat - 8 -2 P P
ib sshl.sat - 8 P 0 P
ib sshl.sat - 8 P 1 P
ib sshl.sat - 8 P -1 P
ib sshl.sat - 8 P -128 P
ib sshl.sat - 8 P 127 P
ib sshl.sat - 8 P 2 P
ib sshl.sat - 8 P -2 P
ib sshl.sat - 8 P P P
ib umin - 32 0 0 0
ib umin - 32 0 1 0
ib umin - 32 0 -1 0
ib umin - 32 0 -2147483648 0
ib umin - 32 0 2147483647 0
ib umin - 32 0 2 0
ib umin - 32 0 -2 0
ib umin - 32 0 P P
ib umin - 32 1 0 0
ib umin - 32 1 1 1
ib umin - 32 1 -1 1
ib umin - 32 1 -2147483648 1
ib umin - 32 1 2147483647 1
ib umin - 32 1 2 1
ib umin - 32 1 -2 1
ib umin - 32 1 P P
ib umin - 32 -1 0 0
ib umin - 32 -1 1 1
ib umin - 32 -1 -1 -1
ib umin - 32 -1 -2147483648 -2147483648
ib umin - 32 -1 2147483647 2147483647
ib umin - 32 -1 2 2
ib umin - 32 -1 -2 -2
ib umin - 32 -1 P P
ib umin - 32 -2147483648 0 0
ib umin - 32 -2147483648 1 1
ib umin - 32 -2147483648 -1 -2147483648
ib umin - 32 -2147483648 -2147483648 -2147483648
ib umin - 32 -2147483648 2147483647 2147483647
ib umin - 32 -2147483648 2 2
ib umin - 32 -2147483648 -2 -2147483648
ib umin - 32 -2147483648 P P
ib umin - 32 2147483647 0 0
ib umin - 32 2147483647 1 1
ib umin - 32 2147483647 -1 2147483647
ib umin - 32 2147483647 -2147483648 2147483647
ib umin - 32 2147483647 2147483647 2147483647
ib umin - 32 2147483647 2 2
ib umin - 32 2147483647 -2 2147483647
ib umin - 32 2147483647 P P
ib umin - 32 2 0 0
ib umin - 32 2 1 1
ib umin - 32 2 -1 2
ib umin - 32 2 -2147483648 2
ib umin - 32 2 2147483647 2
ib umin - 32 2 2 2
ib umin - 32 2 -2 2
ib umin - 32 2 P P
ib umin - 32 -2 0 0
ib umin - 32 -2 1 1
ib umin - 32 -2 -1 -2
ib umin - 32 -2 -2147483648 -2147483648
ib umin - 32 -2 2147483647 2147483647
ib umin - 32 -2 2 2
ib umin - 32 -2 -2 -2
ib umin - 32 -2 P P
ib umin - 32 P 0 P
ib umin - 32 P 1 P
ib umin - 32 P -1 P
ib umin - 32 P -2147483648 P
ib umin - 32 P 2147483647 P
ib umin - 32 P 2 P
ib umin - 32 P -2 P
ib umin - 32 P P P
ib umax - 32 0 0 0
ib umax - 32 0 1 1
ib umax - 32 0 -1 -1
ib umax - 32 0 -2147483648 -2147483648
ib umax - 32 0 2147483647 2147483647
ib umax - 32 0 2 2
ib umax - 32 0 -2 -2
ib umax - 32 0 P P
ib umax - 32 1 0 1
ib umax - 32 1 1 1
ib umax - 32 1 -1 -1
ib umax - 32 1 -2147483648 -2147483648
ib umax - 32 1 2147483647 2147483647
ib umax - 32 1 2 2
ib umax - 32 1 -2 -2
ib umax - 32 1 P P
ib umax - 32 -1 0 -1
ib umax - 32 -1 1 -1
ib umax - 32 -1 -1 -1
ib umax - 32 -1 -2147483648 -1
ib umax - 32 -1 2147483647 -1
ib umax - 32 -1 2 -1
ib umax - 32 -1 -2 -1
ib umax - 32 -1 P P
ib umax - 32 -2147483648 0 -2147483648
ib umax - 32 -2147483648 1 -2147483648
ib umax - 32 -2147483648 -1 -1
ib umax - 32 -2147483648 -2147483648 -2147483648
ib umax - 32 -2147483648 2147483647 -2147483648
ib umax - 32 -2147483648 2 -2147483648
ib umax - 32 -2147483648 -2 -2
ib umax - 32 -2147483648 P P
ib umax - 32 2147483647 0 2147483647
ib umax - 32 2147483647 1 2147483647
ib umax - 32 2147483647 -1 -1
ib umax - 32 2147483647 -2147483648 -2147483648
ib umax - 32 2147483647 2147483647 2147483647
ib umax - 32 2147483647 2 2147483647
ib umax - 32 2147483647 -2 -2
ib umax - 32 2147483647 P P
ib umax - 32 2 0 2
ib umax - 32 2 1 2
ib umax - 32 2 -1 -1
ib umax - 32 2 -2147483648 -2147483648
ib umax - 32 2 2147483647 2147483647
ib umax - 32 2 2 2
ib umax - 32 2 -2 -2
ib umax - 32 2 P P
ib umax - 32 -2 0 -2
ib umax - 32 -2 1 -2
ib umax - 32 -2 -1 -1
ib umax - 32 -2 -2147483648 -2
ib umax - 32 -2 2147483647 -2
ib umax - 32 -2 2 -2
ib umax - 32 -2 -2 -2
ib umax - 32 -2 P P
ib umax - 32 P 0 P
ib umax - 32 P 1 P
ib umax - 32 P -1 P
ib umax - 32 P -2147483648 P
ib umax - 32 P 2147483647 P
ib umax - 32 P 2 P
ib umax - 32 P -2 P
ib umax - 32 P P P
ib smin - 32 0 0 0
ib smin - 32 0 1 0
ib smin - 32 0 -1 -1
ib smin - 32 0 -2147483648 -2147483648
ib smin - 32 0 2147483647 0
ib smin - 32 0 2 0
ib smin - 32 0 -2 -2
ib smin - 32 0 P P
ib smin - 32 1 0 0
ib smin - 32 1 1 1
ib smin - 32 1 -1 -1
ib smin - 32 1 -2147483648 -2147483648
ib smin - 32 1 2147483647 1
ib smin - 32 1 2 1
ib smin - 32 1 -2 -2
ib smin - 32 1 P P
ib smin - 32 -1 0 -1
ib smin - 32 -1 1 -1
ib smin - 32 -1 -1 -1
ib smin - 32 -1 -2147483648 -2147483648
ib smin - 32 -1 2147483647 -1
ib smin - 32 -1 2 -1
ib smin - 32 -1 -2 -2
ib smin - 32 -1 P P
ib smin - 32 -2147483648 0 -2147483648
ib smin - 32 -2147483648 1 -2147483648
ib smin - 32 -2147483648 -1 -2147483648
ib smin - 32 -2147483648 -2147483648 -2147483648
ib smin - 32 -2147483648 2147483647 -2147483648
ib smin - 32 -2147483648 2 -2147483648
ib smin - 32 -2147483648 -2 -2147483648
ib smin - 32 -2147483648 P P
ib smin - 32 2147483647 0 0
ib smin - 32 2147483647 1 1
ib smin - 32 2147483647 -1 -1
ib smin - 32 2147483647 -2147483648 -2147483648
ib smin - 32 2147483647 2147483647 2147483647
ib smin - 32 2147483647 2 2
ib smin - 32 2147483647 -2 -2
ib smin - 32 2147483647 P P
ib smin - 32 2 0 0
ib smin - 32 2 1 1
ib smin - 32 2 -1 -1
ib smin - 32 2 -2147483648 -2147483648
ib smin - 32 2 2147483647 2
ib smin - 32 2 2 2
ib smin - 32 2 -2 -2
ib smin - 32 2 P P
ib smin - 32 -2 0 -2
ib smin - 32 -2 1 -2
ib smin - 32 -2 -1 -2
ib smin - 32 -2 -2147483648 -2147483648
ib smin - 32 -2 2147483647 -2
ib smin - 32 -2 2 -2
ib smin - 32 -2 -2 -2
ib smin - 32 -2 P P
ib smin - 32 P 0 P
ib smin - 32 P 1 P
ib smin - 32 P -1 P
ib smin - 32 P -2147483648 P
ib smin - 32 P 2147483647 P
ib smin - 32 P 2 P
ib smin - 32 P -2 P
ib smin - 32 P P P
ib smax - 32 0 0 0
ib smax - 32 0 1 1
ib smax - 32 0 -1 0
ib smax - 32 0 -2147483648 0
ib smax - 32 0 2147483647 2147483647
ib smax - 32 0 2 2
ib smax - 32 0 -2 0
ib smax - 32 0 P P
ib smax - 32 1 0 1
ib smax - 32 1 1 1
ib smax - 32 1 -1 1
ib smax - 32 1 -2147483648 1
ib smax - 32 1 2147483647 2147483647
ib smax - 32 1 2 2
ib smax - 32 1 -2 1
ib smax - 32 1 P P
ib smax - 32 -1 0 0
ib smax - 32 -1 1 1
ib smax - 32 -1 -1 -1
ib smax - 32 -1 -2147483648 -1
ib smax - 32 -1 2147483647 2147483647
ib smax - 32 -1 2 2
ib smax - 32 -1 -2 -1
ib smax - 32 -1 P P
ib smax - 32 -2147483648 0 0
ib smax - 32 -2147483648 1 1
ib smax - 32 -2147483648 -1 -1
ib smax - 32 -2147483648 -2147483648 -2147483648
ib smax - 32 -2147483648 2147483647 2147483647
ib smax - 32 -2147483648 2 2
ib smax - 32 -2147483648 -2 -2
ib smax - 32 -2147483648 P P
ib smax - 32 2147483647 0 2147483647
ib smax - 32 2147483647 1 2147483647
ib smax - 32 2147483647 -1 2147483647
ib smax - 32 2147483647 -2147483648 2147483647
ib smax - 32 2147483647 2147483647 2147483647
ib smax - 32 2147483647 2 2147483647
ib smax - 32 2147483647 -2 2147483647
ib smax - 32 2147483647 P P
ib smax - 32 2 0 2
ib smax - 32 2 1 2
ib smax - 32 2 -1 2
ib smax - 32 2 -2147483648 2
ib smax - 32 2 2147483647 2147483647
ib smax - 32 2 2 2
ib smax - 32 2 -2 2
ib smax - 32 2 P P
ib smax - 32 -2 0 0
ib smax - 32 -2 1 1
ib smax - 32 -2 -1 -1
ib smax - 32 -2 -2147483648 -2
ib smax - 32 -2 2147483647 2147483647
ib smax - 32 -2 2 2
ib smax - 32 -2 -2 -2
ib smax - 32 -2 P P
ib smax - 32 P 0 P
ib smax - 32 P 1 P
ib smax - 32 P -1 P
ib smax - 32 P -2147483648 P
ib smax - 32 P 2147483647 P
ib smax - 32 P 2 P
ib smax - 32 P -2 P
ib smax - 32 P P P
ib uadd.sat - 32 0 0 0
ib uadd.sat - 32 0 1 1
ib uadd.sat - 32 0 -1 -1
ib uadd.sat - 32 0 -2147483648 -2147483648
ib uadd.sat - 32 0 2147483647 2147483647
ib uadd.sat - 32 0 2 2
ib uadd.sat - 32 0 -2 -2
ib uadd.sat - 32 0 P P
ib uadd.sat - 32 1 0 1
ib uadd.sat - 32 1 1 2
ib uadd.sat - 32 1 -1 -1
ib uadd.sat - 32 1 -2147483648 -2147483647
ib uadd.sat - 32 1 2147483647 -2147483648
ib uadd.sat - 32 1 2 3
ib uadd.sat - 32 1 -2 -1
ib uadd.sat - 32 1 P P
ib uadd.sat - 32 -1 0 -1
ib uadd.sat - 32 -1 1 -1
ib uadd.sat - 32 -1 -1 -1
ib uadd.sat - 32 -1 -2147483648 -1
ib uadd.sat - 32 -1 2147483647 -1
ib uadd.sat - 32 -1 2 -1
ib uadd.sat - 32 -1 -2 -1
ib uadd.sat - 32 -1 P P
ib uadd.sat - 32 -2147483648 0 -2147483648
ib uadd.sat - 32 -2147483648 1 -2147483647
ib uadd.sat - 32 -2147483648 -1 -1
ib uadd.sat - 32 -2147483648 -2147483648 -1
ib uadd.sat - 32 -2147483648 2147483647 -1
ib uadd.sat - 32 -2147483648 2 -2147483646
ib uadd.sat - 32 -2147483648 -2 -1
ib uadd.sat - 32 -2147483648 P P
ib uadd.sat - 32 2147483647 0 2147483647
ib uadd.sat - 32 2147483647 1 -2147483648
ib uadd.sat - 32 2147483647 -1 -1
ib uadd.sat - 32 2147483647 -2147483648 -1
ib uadd.sat - 32 2147483647 2147483647 -2
ib uadd.sat - 32 2147483647 2 -2147483647
ib uadd.sat - 32 2147483647 -2 -1
ib uadd.sat - 32 2147483647 P P
ib uadd.sat - 32 2 0 2
ib uadd.sat - 32 2 1 3
"

#guard failures table36 == []

def table37 : String := "
ib uadd.sat - 32 2 -1 -1
ib uadd.sat - 32 2 -2147483648 -2147483646
ib uadd.sat - 32 2 2147483647 -2147483647
ib uadd.sat - 32 2 2 4
ib uadd.sat - 32 2 -2 -1
ib uadd.sat - 32 2 P P
ib uadd.sat - 32 -2 0 -2
ib uadd.sat - 32 -2 1 -1
ib uadd.sat - 32 -2 -1 -1
ib uadd.sat - 32 -2 -2147483648 -1
ib uadd.sat - 32 -2 2147483647 -1
ib uadd.sat - 32 -2 2 -1
ib uadd.sat - 32 -2 -2 -1
ib uadd.sat - 32 -2 P P
ib uadd.sat - 32 P 0 P
ib uadd.sat - 32 P 1 P
ib uadd.sat - 32 P -1 P
ib uadd.sat - 32 P -2147483648 P
ib uadd.sat - 32 P 2147483647 P
ib uadd.sat - 32 P 2 P
ib uadd.sat - 32 P -2 P
ib uadd.sat - 32 P P P
ib usub.sat - 32 0 0 0
ib usub.sat - 32 0 1 0
ib usub.sat - 32 0 -1 0
ib usub.sat - 32 0 -2147483648 0
ib usub.sat - 32 0 2147483647 0
ib usub.sat - 32 0 2 0
ib usub.sat - 32 0 -2 0
ib usub.sat - 32 0 P P
ib usub.sat - 32 1 0 1
ib usub.sat - 32 1 1 0
ib usub.sat - 32 1 -1 0
ib usub.sat - 32 1 -2147483648 0
ib usub.sat - 32 1 2147483647 0
ib usub.sat - 32 1 2 0
ib usub.sat - 32 1 -2 0
ib usub.sat - 32 1 P P
ib usub.sat - 32 -1 0 -1
ib usub.sat - 32 -1 1 -2
ib usub.sat - 32 -1 -1 0
ib usub.sat - 32 -1 -2147483648 2147483647
ib usub.sat - 32 -1 2147483647 -2147483648
ib usub.sat - 32 -1 2 -3
ib usub.sat - 32 -1 -2 1
ib usub.sat - 32 -1 P P
ib usub.sat - 32 -2147483648 0 -2147483648
ib usub.sat - 32 -2147483648 1 2147483647
ib usub.sat - 32 -2147483648 -1 0
ib usub.sat - 32 -2147483648 -2147483648 0
ib usub.sat - 32 -2147483648 2147483647 1
ib usub.sat - 32 -2147483648 2 2147483646
ib usub.sat - 32 -2147483648 -2 0
ib usub.sat - 32 -2147483648 P P
ib usub.sat - 32 2147483647 0 2147483647
ib usub.sat - 32 2147483647 1 2147483646
ib usub.sat - 32 2147483647 -1 0
ib usub.sat - 32 2147483647 -2147483648 0
ib usub.sat - 32 2147483647 2147483647 0
ib usub.sat - 32 2147483647 2 2147483645
ib usub.sat - 32 2147483647 -2 0
ib usub.sat - 32 2147483647 P P
ib usub.sat - 32 2 0 2
ib usub.sat - 32 2 1 1
ib usub.sat - 32 2 -1 0
ib usub.sat - 32 2 -2147483648 0
ib usub.sat - 32 2 2147483647 0
ib usub.sat - 32 2 2 0
ib usub.sat - 32 2 -2 0
ib usub.sat - 32 2 P P
ib usub.sat - 32 -2 0 -2
ib usub.sat - 32 -2 1 -3
ib usub.sat - 32 -2 -1 0
ib usub.sat - 32 -2 -2147483648 2147483646
ib usub.sat - 32 -2 2147483647 2147483647
ib usub.sat - 32 -2 2 -4
ib usub.sat - 32 -2 -2 0
ib usub.sat - 32 -2 P P
ib usub.sat - 32 P 0 P
ib usub.sat - 32 P 1 P
ib usub.sat - 32 P -1 P
ib usub.sat - 32 P -2147483648 P
ib usub.sat - 32 P 2147483647 P
ib usub.sat - 32 P 2 P
ib usub.sat - 32 P -2 P
ib usub.sat - 32 P P P
ib sadd.sat - 32 0 0 0
ib sadd.sat - 32 0 1 1
ib sadd.sat - 32 0 -1 -1
ib sadd.sat - 32 0 -2147483648 -2147483648
ib sadd.sat - 32 0 2147483647 2147483647
ib sadd.sat - 32 0 2 2
ib sadd.sat - 32 0 -2 -2
ib sadd.sat - 32 0 P P
ib sadd.sat - 32 1 0 1
ib sadd.sat - 32 1 1 2
ib sadd.sat - 32 1 -1 0
ib sadd.sat - 32 1 -2147483648 -2147483647
ib sadd.sat - 32 1 2147483647 2147483647
ib sadd.sat - 32 1 2 3
ib sadd.sat - 32 1 -2 -1
ib sadd.sat - 32 1 P P
ib sadd.sat - 32 -1 0 -1
ib sadd.sat - 32 -1 1 0
ib sadd.sat - 32 -1 -1 -2
ib sadd.sat - 32 -1 -2147483648 -2147483648
ib sadd.sat - 32 -1 2147483647 2147483646
ib sadd.sat - 32 -1 2 1
ib sadd.sat - 32 -1 -2 -3
ib sadd.sat - 32 -1 P P
ib sadd.sat - 32 -2147483648 0 -2147483648
ib sadd.sat - 32 -2147483648 1 -2147483647
ib sadd.sat - 32 -2147483648 -1 -2147483648
ib sadd.sat - 32 -2147483648 -2147483648 -2147483648
ib sadd.sat - 32 -2147483648 2147483647 -1
ib sadd.sat - 32 -2147483648 2 -2147483646
ib sadd.sat - 32 -2147483648 -2 -2147483648
ib sadd.sat - 32 -2147483648 P P
ib sadd.sat - 32 2147483647 0 2147483647
ib sadd.sat - 32 2147483647 1 2147483647
ib sadd.sat - 32 2147483647 -1 2147483646
ib sadd.sat - 32 2147483647 -2147483648 -1
ib sadd.sat - 32 2147483647 2147483647 2147483647
ib sadd.sat - 32 2147483647 2 2147483647
ib sadd.sat - 32 2147483647 -2 2147483645
ib sadd.sat - 32 2147483647 P P
ib sadd.sat - 32 2 0 2
ib sadd.sat - 32 2 1 3
ib sadd.sat - 32 2 -1 1
ib sadd.sat - 32 2 -2147483648 -2147483646
ib sadd.sat - 32 2 2147483647 2147483647
ib sadd.sat - 32 2 2 4
ib sadd.sat - 32 2 -2 0
ib sadd.sat - 32 2 P P
ib sadd.sat - 32 -2 0 -2
ib sadd.sat - 32 -2 1 -1
ib sadd.sat - 32 -2 -1 -3
ib sadd.sat - 32 -2 -2147483648 -2147483648
ib sadd.sat - 32 -2 2147483647 2147483645
ib sadd.sat - 32 -2 2 0
ib sadd.sat - 32 -2 -2 -4
ib sadd.sat - 32 -2 P P
ib sadd.sat - 32 P 0 P
ib sadd.sat - 32 P 1 P
ib sadd.sat - 32 P -1 P
ib sadd.sat - 32 P -2147483648 P
ib sadd.sat - 32 P 2147483647 P
ib sadd.sat - 32 P 2 P
ib sadd.sat - 32 P -2 P
ib sadd.sat - 32 P P P
ib ssub.sat - 32 0 0 0
ib ssub.sat - 32 0 1 -1
ib ssub.sat - 32 0 -1 1
ib ssub.sat - 32 0 -2147483648 2147483647
ib ssub.sat - 32 0 2147483647 -2147483647
ib ssub.sat - 32 0 2 -2
ib ssub.sat - 32 0 -2 2
ib ssub.sat - 32 0 P P
ib ssub.sat - 32 1 0 1
ib ssub.sat - 32 1 1 0
ib ssub.sat - 32 1 -1 2
ib ssub.sat - 32 1 -2147483648 2147483647
ib ssub.sat - 32 1 2147483647 -2147483646
ib ssub.sat - 32 1 2 -1
ib ssub.sat - 32 1 -2 3
ib ssub.sat - 32 1 P P
ib ssub.sat - 32 -1 0 -1
ib ssub.sat - 32 -1 1 -2
ib ssub.sat - 32 -1 -1 0
ib ssub.sat - 32 -1 -2147483648 2147483647
ib ssub.sat - 32 -1 2147483647 -2147483648
ib ssub.sat - 32 -1 2 -3
ib ssub.sat - 32 -1 -2 1
ib ssub.sat - 32 -1 P P
ib ssub.sat - 32 -2147483648 0 -2147483648
ib ssub.sat - 32 -2147483648 1 -2147483648
ib ssub.sat - 32 -2147483648 -1 -2147483647
ib ssub.sat - 32 -2147483648 -2147483648 0
ib ssub.sat - 32 -2147483648 2147483647 -2147483648
ib ssub.sat - 32 -2147483648 2 -2147483648
ib ssub.sat - 32 -2147483648 -2 -2147483646
ib ssub.sat - 32 -2147483648 P P
ib ssub.sat - 32 2147483647 0 2147483647
ib ssub.sat - 32 2147483647 1 2147483646
ib ssub.sat - 32 2147483647 -1 2147483647
ib ssub.sat - 32 2147483647 -2147483648 2147483647
ib ssub.sat - 32 2147483647 2147483647 0
ib ssub.sat - 32 2147483647 2 2147483645
ib ssub.sat - 32 2147483647 -2 2147483647
ib ssub.sat - 32 2147483647 P P
ib ssub.sat - 32 2 0 2
ib ssub.sat - 32 2 1 1
ib ssub.sat - 32 2 -1 3
ib ssub.sat - 32 2 -2147483648 2147483647
ib ssub.sat - 32 2 2147483647 -2147483645
ib ssub.sat - 32 2 2 0
ib ssub.sat - 32 2 -2 4
ib ssub.sat - 32 2 P P
ib ssub.sat - 32 -2 0 -2
ib ssub.sat - 32 -2 1 -3
ib ssub.sat - 32 -2 -1 -1
ib ssub.sat - 32 -2 -2147483648 2147483646
ib ssub.sat - 32 -2 2147483647 -2147483648
ib ssub.sat - 32 -2 2 -4
ib ssub.sat - 32 -2 -2 0
ib ssub.sat - 32 -2 P P
ib ssub.sat - 32 P 0 P
ib ssub.sat - 32 P 1 P
ib ssub.sat - 32 P -1 P
ib ssub.sat - 32 P -2147483648 P
ib ssub.sat - 32 P 2147483647 P
ib ssub.sat - 32 P 2 P
ib ssub.sat - 32 P -2 P
ib ssub.sat - 32 P P P
ib ushl.sat - 32 0 0 0
ib ushl.sat - 32 0 1 0
ib ushl.sat - 32 0 -1 P
ib ushl.sat - 32 0 -2147483648 P
ib ushl.sat - 32 0 2147483647 P
ib ushl.sat - 32 0 2 0
ib ushl.sat - 32 0 -2 P
ib ushl.sat - 32 0 P P
ib ushl.sat - 32 1 0 1
ib ushl.sat - 32 1 1 2
ib ushl.sat - 32 1 -1 P
ib ushl.sat - 32 1 -2147483648 P
ib ushl.sat - 32 1 2147483647 P
ib ushl.sat - 32 1 2 4
ib ushl.sat - 32 1 -2 P
ib ushl.sat - 32 1 P P
ib ushl.sat - 32 -1 0 -1
ib ushl.sat - 32 -1 1 -1
ib ushl.sat - 32 -1 -1 P
ib ushl.sat - 32 -1 -2147483648 P
ib ushl.sat - 32 -1 2147483647 P
ib ushl.sat - 32 -1 2 -1
ib ushl.sat - 32 -1 -2 P
ib ushl.sat - 32 -1 P P
ib ushl.sat - 32 -2147483648 0 -2147483648
ib ushl.sat - 32 -2147483648 1 -1
ib ushl.sat - 32 -2147483648 -1 P
ib ushl.sat - 32 -2147483648 -2147483648 P
ib ushl.sat - 32 -2147483648 2147483647 P
ib ushl.sat - 32 -2147483648 2 -1
ib ushl.sat - 32 -2147483648 -2 P
ib ushl.sat - 32 -2147483648 P P
ib ushl.sat - 32 2147483647 0 2147483647
ib ushl.sat - 32 2147483647 1 -2
ib ushl.sat - 32 2147483647 -1 P
ib ushl.sat - 32 2147483647 -2147483648 P
ib ushl.sat - 32 2147483647 2147483647 P
ib ushl.sat - 32 2147483647 2 -1
ib ushl.sat - 32 2147483647 -2 P
ib ushl.sat - 32 2147483647 P P
ib ushl.sat - 32 2 0 2
ib ushl.sat - 32 2 1 4
ib ushl.sat - 32 2 -1 P
ib ushl.sat - 32 2 -2147483648 P
ib ushl.sat - 32 2 2147483647 P
ib ushl.sat - 32 2 2 8
ib ushl.sat - 32 2 -2 P
ib ushl.sat - 32 2 P P
ib ushl.sat - 32 -2 0 -2
ib ushl.sat - 32 -2 1 -1
ib ushl.sat - 32 -2 -1 P
ib ushl.sat - 32 -2 -2147483648 P
ib ushl.sat - 32 -2 2147483647 P
ib ushl.sat - 32 -2 2 -1
ib ushl.sat - 32 -2 -2 P
ib ushl.sat - 32 -2 P P
ib ushl.sat - 32 P 0 P
ib ushl.sat - 32 P 1 P
ib ushl.sat - 32 P -1 P
ib ushl.sat - 32 P -2147483648 P
ib ushl.sat - 32 P 2147483647 P
ib ushl.sat - 32 P 2 P
ib ushl.sat - 32 P -2 P
ib ushl.sat - 32 P P P
ib sshl.sat - 32 0 0 0
ib sshl.sat - 32 0 1 0
ib sshl.sat - 32 0 -1 P
ib sshl.sat - 32 0 -2147483648 P
ib sshl.sat - 32 0 2147483647 P
ib sshl.sat - 32 0 2 0
ib sshl.sat - 32 0 -2 P
ib sshl.sat - 32 0 P P
ib sshl.sat - 32 1 0 1
ib sshl.sat - 32 1 1 2
ib sshl.sat - 32 1 -1 P
ib sshl.sat - 32 1 -2147483648 P
ib sshl.sat - 32 1 2147483647 P
ib sshl.sat - 32 1 2 4
ib sshl.sat - 32 1 -2 P
ib sshl.sat - 32 1 P P
ib sshl.sat - 32 -1 0 -1
ib sshl.sat - 32 -1 1 -2
ib sshl.sat - 32 -1 -1 P
ib sshl.sat - 32 -1 -2147483648 P
ib sshl.sat - 32 -1 2147483647 P
ib sshl.sat - 32 -1 2 -4
ib sshl.sat - 32 -1 -2 P
ib sshl.sat - 32 -1 P P
ib sshl.sat - 32 -2147483648 0 -2147483648
ib sshl.sat - 32 -2147483648 1 -2147483648
ib sshl.sat - 32 -2147483648 -1 P
ib sshl.sat - 32 -2147483648 -2147483648 P
ib sshl.sat - 32 -2147483648 2147483647 P
ib sshl.sat - 32 -2147483648 2 -2147483648
ib sshl.sat - 32 -2147483648 -2 P
ib sshl.sat - 32 -2147483648 P P
ib sshl.sat - 32 2147483647 0 2147483647
ib sshl.sat - 32 2147483647 1 2147483647
ib sshl.sat - 32 2147483647 -1 P
ib sshl.sat - 32 2147483647 -2147483648 P
ib sshl.sat - 32 2147483647 2147483647 P
ib sshl.sat - 32 2147483647 2 2147483647
ib sshl.sat - 32 2147483647 -2 P
ib sshl.sat - 32 2147483647 P P
ib sshl.sat - 32 2 0 2
ib sshl.sat - 32 2 1 4
ib sshl.sat - 32 2 -1 P
ib sshl.sat - 32 2 -2147483648 P
ib sshl.sat - 32 2 2147483647 P
ib sshl.sat - 32 2 2 8
ib sshl.sat - 32 2 -2 P
ib sshl.sat - 32 2 P P
ib sshl.sat - 32 -2 0 -2
ib sshl.sat - 32 -2 1 -4
ib sshl.sat - 32 -2 -1 P
ib sshl.sat - 32 -2 -2147483648 P
ib sshl.sat - 32 -2 2147483647 P
ib sshl.sat - 32 -2 2 -8
ib sshl.sat - 32 -2 -2 P
ib sshl.sat - 32 -2 P P
ib sshl.sat - 32 P 0 P
ib sshl.sat - 32 P 1 P
ib sshl.sat - 32 P -1 P
ib sshl.sat - 32 P -2147483648 P
ib sshl.sat - 32 P 2147483647 P
ib sshl.sat - 32 P 2 P
ib sshl.sat - 32 P -2 P
ib sshl.sat - 32 P P P
ib umin - 64 0 0 0
ib umin - 64 0 1 0
ib umin - 64 0 -1 0
ib umin - 64 0 -9223372036854775808 0
ib umin - 64 0 9223372036854775807 0
ib umin - 64 0 2 0
ib umin - 64 0 -2 0
ib umin - 64 0 P P
ib umin - 64 1 0 0
ib umin - 64 1 1 1
ib umin - 64 1 -1 1
ib umin - 64 1 -9223372036854775808 1
ib umin - 64 1 9223372036854775807 1
ib umin - 64 1 2 1
ib umin - 64 1 -2 1
ib umin - 64 1 P P
ib umin - 64 -1 0 0
ib umin - 64 -1 1 1
ib umin - 64 -1 -1 -1
ib umin - 64 -1 -9223372036854775808 -9223372036854775808
ib umin - 64 -1 9223372036854775807 9223372036854775807
ib umin - 64 -1 2 2
ib umin - 64 -1 -2 -2
ib umin - 64 -1 P P
ib umin - 64 -9223372036854775808 0 0
ib umin - 64 -9223372036854775808 1 1
ib umin - 64 -9223372036854775808 -1 -9223372036854775808
ib umin - 64 -9223372036854775808 -9223372036854775808 -9223372036854775808
ib umin - 64 -9223372036854775808 9223372036854775807 9223372036854775807
ib umin - 64 -9223372036854775808 2 2
ib umin - 64 -9223372036854775808 -2 -9223372036854775808
ib umin - 64 -9223372036854775808 P P
ib umin - 64 9223372036854775807 0 0
ib umin - 64 9223372036854775807 1 1
ib umin - 64 9223372036854775807 -1 9223372036854775807
ib umin - 64 9223372036854775807 -9223372036854775808 9223372036854775807
ib umin - 64 9223372036854775807 9223372036854775807 9223372036854775807
ib umin - 64 9223372036854775807 2 2
ib umin - 64 9223372036854775807 -2 9223372036854775807
ib umin - 64 9223372036854775807 P P
ib umin - 64 2 0 0
ib umin - 64 2 1 1
ib umin - 64 2 -1 2
ib umin - 64 2 -9223372036854775808 2
ib umin - 64 2 9223372036854775807 2
ib umin - 64 2 2 2
ib umin - 64 2 -2 2
ib umin - 64 2 P P
ib umin - 64 -2 0 0
ib umin - 64 -2 1 1
ib umin - 64 -2 -1 -2
ib umin - 64 -2 -9223372036854775808 -9223372036854775808
ib umin - 64 -2 9223372036854775807 9223372036854775807
ib umin - 64 -2 2 2
ib umin - 64 -2 -2 -2
ib umin - 64 -2 P P
ib umin - 64 P 0 P
ib umin - 64 P 1 P
"

#guard failures table37 == []

def table38 : String := "
ib umin - 64 P -1 P
ib umin - 64 P -9223372036854775808 P
ib umin - 64 P 9223372036854775807 P
ib umin - 64 P 2 P
ib umin - 64 P -2 P
ib umin - 64 P P P
ib umax - 64 0 0 0
ib umax - 64 0 1 1
ib umax - 64 0 -1 -1
ib umax - 64 0 -9223372036854775808 -9223372036854775808
ib umax - 64 0 9223372036854775807 9223372036854775807
ib umax - 64 0 2 2
ib umax - 64 0 -2 -2
ib umax - 64 0 P P
ib umax - 64 1 0 1
ib umax - 64 1 1 1
ib umax - 64 1 -1 -1
ib umax - 64 1 -9223372036854775808 -9223372036854775808
ib umax - 64 1 9223372036854775807 9223372036854775807
ib umax - 64 1 2 2
ib umax - 64 1 -2 -2
ib umax - 64 1 P P
ib umax - 64 -1 0 -1
ib umax - 64 -1 1 -1
ib umax - 64 -1 -1 -1
ib umax - 64 -1 -9223372036854775808 -1
ib umax - 64 -1 9223372036854775807 -1
ib umax - 64 -1 2 -1
ib umax - 64 -1 -2 -1
ib umax - 64 -1 P P
ib umax - 64 -9223372036854775808 0 -9223372036854775808
ib umax - 64 -9223372036854775808 1 -9223372036854775808
ib umax - 64 -9223372036854775808 -1 -1
ib umax - 64 -9223372036854775808 -9223372036854775808 -9223372036854775808
ib umax - 64 -9223372036854775808 9223372036854775807 -9223372036854775808
ib umax - 64 -9223372036854775808 2 -9223372036854775808
ib umax - 64 -9223372036854775808 -2 -2
ib umax - 64 -9223372036854775808 P P
ib umax - 64 9223372036854775807 0 9223372036854775807
ib umax - 64 9223372036854775807 1 9223372036854775807
ib umax - 64 9223372036854775807 -1 -1
ib umax - 64 9223372036854775807 -9223372036854775808 -9223372036854775808
ib umax - 64 9223372036854775807 9223372036854775807 9223372036854775807
ib umax - 64 9223372036854775807 2 9223372036854775807
ib umax - 64 9223372036854775807 -2 -2
ib umax - 64 9223372036854775807 P P
ib umax - 64 2 0 2
ib umax - 64 2 1 2
ib umax - 64 2 -1 -1
ib umax - 64 2 -9223372036854775808 -9223372036854775808
ib umax - 64 2 9223372036854775807 9223372036854775807
ib umax - 64 2 2 2
ib umax - 64 2 -2 -2
ib umax - 64 2 P P
ib umax - 64 -2 0 -2
ib umax - 64 -2 1 -2
ib umax - 64 -2 -1 -1
ib umax - 64 -2 -9223372036854775808 -2
ib umax - 64 -2 9223372036854775807 -2
ib umax - 64 -2 2 -2
ib umax - 64 -2 -2 -2
ib umax - 64 -2 P P
ib umax - 64 P 0 P
ib umax - 64 P 1 P
ib umax - 64 P -1 P
ib umax - 64 P -9223372036854775808 P
ib umax - 64 P 9223372036854775807 P
ib umax - 64 P 2 P
ib umax - 64 P -2 P
ib umax - 64 P P P
ib smin - 64 0 0 0
ib smin - 64 0 1 0
ib smin - 64 0 -1 -1
ib smin - 64 0 -9223372036854775808 -9223372036854775808
ib smin - 64 0 9223372036854775807 0
ib smin - 64 0 2 0
ib smin - 64 0 -2 -2
ib smin - 64 0 P P
ib smin - 64 1 0 0
ib smin - 64 1 1 1
ib smin - 64 1 -1 -1
ib smin - 64 1 -9223372036854775808 -9223372036854775808
ib smin - 64 1 9223372036854775807 1
ib smin - 64 1 2 1
ib smin - 64 1 -2 -2
ib smin - 64 1 P P
ib smin - 64 -1 0 -1
ib smin - 64 -1 1 -1
ib smin - 64 -1 -1 -1
ib smin - 64 -1 -9223372036854775808 -9223372036854775808
ib smin - 64 -1 9223372036854775807 -1
ib smin - 64 -1 2 -1
ib smin - 64 -1 -2 -2
ib smin - 64 -1 P P
ib smin - 64 -9223372036854775808 0 -9223372036854775808
ib smin - 64 -9223372036854775808 1 -9223372036854775808
ib smin - 64 -9223372036854775808 -1 -9223372036854775808
ib smin - 64 -9223372036854775808 -9223372036854775808 -9223372036854775808
ib smin - 64 -9223372036854775808 9223372036854775807 -9223372036854775808
ib smin - 64 -9223372036854775808 2 -9223372036854775808
ib smin - 64 -9223372036854775808 -2 -9223372036854775808
ib smin - 64 -9223372036854775808 P P
ib smin - 64 9223372036854775807 0 0
ib smin - 64 9223372036854775807 1 1
ib smin - 64 9223372036854775807 -1 -1
ib smin - 64 9223372036854775807 -9223372036854775808 -9223372036854775808
ib smin - 64 9223372036854775807 9223372036854775807 9223372036854775807
ib smin - 64 9223372036854775807 2 2
ib smin - 64 9223372036854775807 -2 -2
ib smin - 64 9223372036854775807 P P
ib smin - 64 2 0 0
ib smin - 64 2 1 1
ib smin - 64 2 -1 -1
ib smin - 64 2 -9223372036854775808 -9223372036854775808
ib smin - 64 2 9223372036854775807 2
ib smin - 64 2 2 2
ib smin - 64 2 -2 -2
ib smin - 64 2 P P
ib smin - 64 -2 0 -2
ib smin - 64 -2 1 -2
ib smin - 64 -2 -1 -2
ib smin - 64 -2 -9223372036854775808 -9223372036854775808
ib smin - 64 -2 9223372036854775807 -2
ib smin - 64 -2 2 -2
ib smin - 64 -2 -2 -2
ib smin - 64 -2 P P
ib smin - 64 P 0 P
ib smin - 64 P 1 P
ib smin - 64 P -1 P
ib smin - 64 P -9223372036854775808 P
ib smin - 64 P 9223372036854775807 P
ib smin - 64 P 2 P
ib smin - 64 P -2 P
ib smin - 64 P P P
ib smax - 64 0 0 0
ib smax - 64 0 1 1
ib smax - 64 0 -1 0
ib smax - 64 0 -9223372036854775808 0
ib smax - 64 0 9223372036854775807 9223372036854775807
ib smax - 64 0 2 2
ib smax - 64 0 -2 0
ib smax - 64 0 P P
ib smax - 64 1 0 1
ib smax - 64 1 1 1
ib smax - 64 1 -1 1
ib smax - 64 1 -9223372036854775808 1
ib smax - 64 1 9223372036854775807 9223372036854775807
ib smax - 64 1 2 2
ib smax - 64 1 -2 1
ib smax - 64 1 P P
ib smax - 64 -1 0 0
ib smax - 64 -1 1 1
ib smax - 64 -1 -1 -1
ib smax - 64 -1 -9223372036854775808 -1
ib smax - 64 -1 9223372036854775807 9223372036854775807
ib smax - 64 -1 2 2
ib smax - 64 -1 -2 -1
ib smax - 64 -1 P P
ib smax - 64 -9223372036854775808 0 0
ib smax - 64 -9223372036854775808 1 1
ib smax - 64 -9223372036854775808 -1 -1
ib smax - 64 -9223372036854775808 -9223372036854775808 -9223372036854775808
ib smax - 64 -9223372036854775808 9223372036854775807 9223372036854775807
ib smax - 64 -9223372036854775808 2 2
ib smax - 64 -9223372036854775808 -2 -2
ib smax - 64 -9223372036854775808 P P
ib smax - 64 9223372036854775807 0 9223372036854775807
ib smax - 64 9223372036854775807 1 9223372036854775807
ib smax - 64 9223372036854775807 -1 9223372036854775807
ib smax - 64 9223372036854775807 -9223372036854775808 9223372036854775807
ib smax - 64 9223372036854775807 9223372036854775807 9223372036854775807
ib smax - 64 9223372036854775807 2 9223372036854775807
ib smax - 64 9223372036854775807 -2 9223372036854775807
ib smax - 64 9223372036854775807 P P
ib smax - 64 2 0 2
ib smax - 64 2 1 2
ib smax - 64 2 -1 2
ib smax - 64 2 -9223372036854775808 2
ib smax - 64 2 9223372036854775807 9223372036854775807
ib smax - 64 2 2 2
ib smax - 64 2 -2 2
ib smax - 64 2 P P
ib smax - 64 -2 0 0
ib smax - 64 -2 1 1
ib smax - 64 -2 -1 -1
ib smax - 64 -2 -9223372036854775808 -2
ib smax - 64 -2 9223372036854775807 9223372036854775807
ib smax - 64 -2 2 2
ib smax - 64 -2 -2 -2
ib smax - 64 -2 P P
ib smax - 64 P 0 P
ib smax - 64 P 1 P
ib smax - 64 P -1 P
ib smax - 64 P -9223372036854775808 P
ib smax - 64 P 9223372036854775807 P
ib smax - 64 P 2 P
ib smax - 64 P -2 P
ib smax - 64 P P P
ib uadd.sat - 64 0 0 0
ib uadd.sat - 64 0 1 1
ib uadd.sat - 64 0 -1 -1
ib uadd.sat - 64 0 -9223372036854775808 -9223372036854775808
ib uadd.sat - 64 0 9223372036854775807 9223372036854775807
ib uadd.sat - 64 0 2 2
ib uadd.sat - 64 0 -2 -2
ib uadd.sat - 64 0 P P
ib uadd.sat - 64 1 0 1
ib uadd.sat - 64 1 1 2
ib uadd.sat - 64 1 -1 -1
ib uadd.sat - 64 1 -9223372036854775808 -9223372036854775807
ib uadd.sat - 64 1 9223372036854775807 -9223372036854775808
ib uadd.sat - 64 1 2 3
ib uadd.sat - 64 1 -2 -1
ib uadd.sat - 64 1 P P
ib uadd.sat - 64 -1 0 -1
ib uadd.sat - 64 -1 1 -1
ib uadd.sat - 64 -1 -1 -1
ib uadd.sat - 64 -1 -9223372036854775808 -1
ib uadd.sat - 64 -1 9223372036854775807 -1
ib uadd.sat - 64 -1 2 -1
ib uadd.sat - 64 -1 -2 -1
ib uadd.sat - 64 -1 P P
ib uadd.sat - 64 -9223372036854775808 0 -9223372036854775808
ib uadd.sat - 64 -9223372036854775808 1 -9223372036854775807
ib uadd.sat - 64 -9223372036854775808 -1 -1
ib uadd.sat - 64 -9223372036854775808 -9223372036854775808 -1
ib uadd.sat - 64 -9223372036854775808 9223372036854775807 -1
ib uadd.sat - 64 -9223372036854775808 2 -9223372036854775806
ib uadd.sat - 64 -9223372036854775808 -2 -1
ib uadd.sat - 64 -9223372036854775808 P P
ib uadd.sat - 64 9223372036854775807 0 9223372036854775807
ib uadd.sat - 64 9223372036854775807 1 -9223372036854775808
ib uadd.sat - 64 9223372036854775807 -1 -1
ib uadd.sat - 64 9223372036854775807 -9223372036854775808 -1
ib uadd.sat - 64 9223372036854775807 9223372036854775807 -2
ib uadd.sat - 64 9223372036854775807 2 -9223372036854775807
ib uadd.sat - 64 9223372036854775807 -2 -1
ib uadd.sat - 64 9223372036854775807 P P
ib uadd.sat - 64 2 0 2
ib uadd.sat - 64 2 1 3
ib uadd.sat - 64 2 -1 -1
ib uadd.sat - 64 2 -9223372036854775808 -9223372036854775806
ib uadd.sat - 64 2 9223372036854775807 -9223372036854775807
ib uadd.sat - 64 2 2 4
ib uadd.sat - 64 2 -2 -1
ib uadd.sat - 64 2 P P
ib uadd.sat - 64 -2 0 -2
ib uadd.sat - 64 -2 1 -1
ib uadd.sat - 64 -2 -1 -1
ib uadd.sat - 64 -2 -9223372036854775808 -1
ib uadd.sat - 64 -2 9223372036854775807 -1
ib uadd.sat - 64 -2 2 -1
ib uadd.sat - 64 -2 -2 -1
ib uadd.sat - 64 -2 P P
ib uadd.sat - 64 P 0 P
ib uadd.sat - 64 P 1 P
ib uadd.sat - 64 P -1 P
ib uadd.sat - 64 P -9223372036854775808 P
ib uadd.sat - 64 P 9223372036854775807 P
ib uadd.sat - 64 P 2 P
ib uadd.sat - 64 P -2 P
ib uadd.sat - 64 P P P
ib usub.sat - 64 0 0 0
ib usub.sat - 64 0 1 0
ib usub.sat - 64 0 -1 0
ib usub.sat - 64 0 -9223372036854775808 0
ib usub.sat - 64 0 9223372036854775807 0
ib usub.sat - 64 0 2 0
ib usub.sat - 64 0 -2 0
ib usub.sat - 64 0 P P
ib usub.sat - 64 1 0 1
ib usub.sat - 64 1 1 0
ib usub.sat - 64 1 -1 0
ib usub.sat - 64 1 -9223372036854775808 0
ib usub.sat - 64 1 9223372036854775807 0
ib usub.sat - 64 1 2 0
ib usub.sat - 64 1 -2 0
ib usub.sat - 64 1 P P
ib usub.sat - 64 -1 0 -1
ib usub.sat - 64 -1 1 -2
ib usub.sat - 64 -1 -1 0
ib usub.sat - 64 -1 -9223372036854775808 9223372036854775807
ib usub.sat - 64 -1 9223372036854775807 -9223372036854775808
ib usub.sat - 64 -1 2 -3
ib usub.sat - 64 -1 -2 1
ib usub.sat - 64 -1 P P
ib usub.sat - 64 -9223372036854775808 0 -9223372036854775808
ib usub.sat - 64 -9223372036854775808 1 9223372036854775807
ib usub.sat - 64 -9223372036854775808 -1 0
ib usub.sat - 64 -9223372036854775808 -9223372036854775808 0
ib usub.sat - 64 -9223372036854775808 9223372036854775807 1
ib usub.sat - 64 -9223372036854775808 2 9223372036854775806
ib usub.sat - 64 -9223372036854775808 -2 0
ib usub.sat - 64 -9223372036854775808 P P
ib usub.sat - 64 9223372036854775807 0 9223372036854775807
ib usub.sat - 64 9223372036854775807 1 9223372036854775806
ib usub.sat - 64 9223372036854775807 -1 0
ib usub.sat - 64 9223372036854775807 -9223372036854775808 0
ib usub.sat - 64 9223372036854775807 9223372036854775807 0
ib usub.sat - 64 9223372036854775807 2 9223372036854775805
ib usub.sat - 64 9223372036854775807 -2 0
ib usub.sat - 64 9223372036854775807 P P
ib usub.sat - 64 2 0 2
ib usub.sat - 64 2 1 1
ib usub.sat - 64 2 -1 0
ib usub.sat - 64 2 -9223372036854775808 0
ib usub.sat - 64 2 9223372036854775807 0
ib usub.sat - 64 2 2 0
ib usub.sat - 64 2 -2 0
ib usub.sat - 64 2 P P
ib usub.sat - 64 -2 0 -2
ib usub.sat - 64 -2 1 -3
ib usub.sat - 64 -2 -1 0
ib usub.sat - 64 -2 -9223372036854775808 9223372036854775806
ib usub.sat - 64 -2 9223372036854775807 9223372036854775807
ib usub.sat - 64 -2 2 -4
ib usub.sat - 64 -2 -2 0
ib usub.sat - 64 -2 P P
ib usub.sat - 64 P 0 P
ib usub.sat - 64 P 1 P
ib usub.sat - 64 P -1 P
ib usub.sat - 64 P -9223372036854775808 P
ib usub.sat - 64 P 9223372036854775807 P
ib usub.sat - 64 P 2 P
ib usub.sat - 64 P -2 P
ib usub.sat - 64 P P P
ib sadd.sat - 64 0 0 0
ib sadd.sat - 64 0 1 1
ib sadd.sat - 64 0 -1 -1
ib sadd.sat - 64 0 -9223372036854775808 -9223372036854775808
ib sadd.sat - 64 0 9223372036854775807 9223372036854775807
ib sadd.sat - 64 0 2 2
ib sadd.sat - 64 0 -2 -2
ib sadd.sat - 64 0 P P
ib sadd.sat - 64 1 0 1
ib sadd.sat - 64 1 1 2
ib sadd.sat - 64 1 -1 0
ib sadd.sat - 64 1 -9223372036854775808 -9223372036854775807
ib sadd.sat - 64 1 9223372036854775807 9223372036854775807
ib sadd.sat - 64 1 2 3
ib sadd.sat - 64 1 -2 -1
ib sadd.sat - 64 1 P P
ib sadd.sat - 64 -1 0 -1
ib sadd.sat - 64 -1 1 0
ib sadd.sat - 64 -1 -1 -2
ib sadd.sat - 64 -1 -9223372036854775808 -9223372036854775808
ib sadd.sat - 64 -1 9223372036854775807 9223372036854775806
ib sadd.sat - 64 -1 2 1
ib sadd.sat - 64 -1 -2 -3
ib sadd.sat - 64 -1 P P
ib sadd.sat - 64 -9223372036854775808 0 -9223372036854775808
ib sadd.sat - 64 -9223372036854775808 1 -9223372036854775807
ib sadd.sat - 64 -9223372036854775808 -1 -9223372036854775808
ib sadd.sat - 64 -9223372036854775808 -9223372036854775808 -9223372036854775808
ib sadd.sat - 64 -9223372036854775808 9223372036854775807 -1
ib sadd.sat - 64 -9223372036854775808 2 -9223372036854775806
ib sadd.sat - 64 -9223372036854775808 -2 -9223372036854775808
ib sadd.sat - 64 -9223372036854775808 P P
ib sadd.sat - 64 9223372036854775807 0 9223372036854775807
ib sadd.sat - 64 9223372036854775807 1 9223372036854775807
ib sadd.sat - 64 9223372036854775807 -1 9223372036854775806
ib sadd.sat - 64 9223372036854775807 -9223372036854775808 -1
ib sadd.sat - 64 9223372036854775807 9223372036854775807 9223372036854775807
ib sadd.sat - 64 9223372036854775807 2 9223372036854775807
ib sadd.sat - 64 9223372036854775807 -2 9223372036854775805
ib sadd.sat - 64 9223372036854775807 P P
ib sadd.sat - 64 2 0 2
ib sadd.sat - 64 2 1 3
ib sadd.sat - 64 2 -1 1
ib sadd.sat - 64 2 -9223372036854775808 -9223372036854775806
ib sadd.sat - 64 2 9223372036854775807 9223372036854775807
ib sadd.sat - 64 2 2 4
ib sadd.sat - 64 2 -2 0
ib sadd.sat - 64 2 P P
ib sadd.sat - 64 -2 0 -2
ib sadd.sat - 64 -2 1 -1
ib sadd.sat - 64 -2 -1 -3
ib sadd.sat - 64 -2 -9223372036854775808 -9223372036854775808
ib sadd.sat - 64 -2 9223372036854775807 9223372036854775805
ib sadd.sat - 64 -2 2 0
ib sadd.sat - 64 -2 -2 -4
ib sadd.sat - 64 -2 P P
ib sadd.sat - 64 P 0 P
ib sadd.sat - 64 P 1 P
ib sadd.sat - 64 P -1 P
ib sadd.sat - 64 P -9223372036854775808 P
ib sadd.sat - 64 P 9223372036854775807 P
ib sadd.sat - 64 P 2 P
ib sadd.sat - 64 P -2 P
ib sadd.sat - 64 P P P
ib ssub.sat - 64 0 0 0
ib ssub.sat - 64 0 1 -1
ib ssub.sat - 64 0 -1 1
ib ssub.sat - 64 0 -9223372036854775808 9223372036854775807
ib ssub.sat - 64 0 9223372036854775807 -9223372036854775807
ib ssub.sat - 64 0 2 -2
ib ssub.sat - 64 0 -2 2
ib ssub.sat - 64 0 P P
ib ssub.sat - 64 1 0 1
ib ssub.sat - 64 1 1 0
"

#guard failures table38 == []

def table39 : String := "
ib ssub.sat - 64 1 -1 2
ib ssub.sat - 64 1 -9223372036854775808 9223372036854775807
ib ssub.sat - 64 1 9223372036854775807 -9223372036854775806
ib ssub.sat - 64 1 2 -1
ib ssub.sat - 64 1 -2 3
ib ssub.sat - 64 1 P P
ib ssub.sat - 64 -1 0 -1
ib ssub.sat - 64 -1 1 -2
ib ssub.sat - 64 -1 -1 0
ib ssub.sat - 64 -1 -9223372036854775808 9223372036854775807
ib ssub.sat - 64 -1 9223372036854775807 -9223372036854775808
ib ssub.sat - 64 -1 2 -3
ib ssub.sat - 64 -1 -2 1
ib ssub.sat - 64 -1 P P
ib ssub.sat - 64 -9223372036854775808 0 -9223372036854775808
ib ssub.sat - 64 -9223372036854775808 1 -9223372036854775808
ib ssub.sat - 64 -9223372036854775808 -1 -9223372036854775807
ib ssub.sat - 64 -9223372036854775808 -9223372036854775808 0
ib ssub.sat - 64 -9223372036854775808 9223372036854775807 -9223372036854775808
ib ssub.sat - 64 -9223372036854775808 2 -9223372036854775808
ib ssub.sat - 64 -9223372036854775808 -2 -9223372036854775806
ib ssub.sat - 64 -9223372036854775808 P P
ib ssub.sat - 64 9223372036854775807 0 9223372036854775807
ib ssub.sat - 64 9223372036854775807 1 9223372036854775806
ib ssub.sat - 64 9223372036854775807 -1 9223372036854775807
ib ssub.sat - 64 9223372036854775807 -9223372036854775808 9223372036854775807
ib ssub.sat - 64 9223372036854775807 9223372036854775807 0
ib ssub.sat - 64 9223372036854775807 2 9223372036854775805
ib ssub.sat - 64 9223372036854775807 -2 9223372036854775807
ib ssub.sat - 64 9223372036854775807 P P
ib ssub.sat - 64 2 0 2
ib ssub.sat - 64 2 1 1
ib ssub.sat - 64 2 -1 3
ib ssub.sat - 64 2 -9223372036854775808 9223372036854775807
ib ssub.sat - 64 2 9223372036854775807 -9223372036854775805
ib ssub.sat - 64 2 2 0
ib ssub.sat - 64 2 -2 4
ib ssub.sat - 64 2 P P
ib ssub.sat - 64 -2 0 -2
ib ssub.sat - 64 -2 1 -3
ib ssub.sat - 64 -2 -1 -1
ib ssub.sat - 64 -2 -9223372036854775808 9223372036854775806
ib ssub.sat - 64 -2 9223372036854775807 -9223372036854775808
ib ssub.sat - 64 -2 2 -4
ib ssub.sat - 64 -2 -2 0
ib ssub.sat - 64 -2 P P
ib ssub.sat - 64 P 0 P
ib ssub.sat - 64 P 1 P
ib ssub.sat - 64 P -1 P
ib ssub.sat - 64 P -9223372036854775808 P
ib ssub.sat - 64 P 9223372036854775807 P
ib ssub.sat - 64 P 2 P
ib ssub.sat - 64 P -2 P
ib ssub.sat - 64 P P P
ib ushl.sat - 64 0 0 0
ib ushl.sat - 64 0 1 0
ib ushl.sat - 64 0 -1 P
ib ushl.sat - 64 0 -9223372036854775808 P
ib ushl.sat - 64 0 9223372036854775807 P
ib ushl.sat - 64 0 2 0
ib ushl.sat - 64 0 -2 P
ib ushl.sat - 64 0 P P
ib ushl.sat - 64 1 0 1
ib ushl.sat - 64 1 1 2
ib ushl.sat - 64 1 -1 P
ib ushl.sat - 64 1 -9223372036854775808 P
ib ushl.sat - 64 1 9223372036854775807 P
ib ushl.sat - 64 1 2 4
ib ushl.sat - 64 1 -2 P
ib ushl.sat - 64 1 P P
ib ushl.sat - 64 -1 0 -1
ib ushl.sat - 64 -1 1 -1
ib ushl.sat - 64 -1 -1 P
ib ushl.sat - 64 -1 -9223372036854775808 P
ib ushl.sat - 64 -1 9223372036854775807 P
ib ushl.sat - 64 -1 2 -1
ib ushl.sat - 64 -1 -2 P
ib ushl.sat - 64 -1 P P
ib ushl.sat - 64 -9223372036854775808 0 -9223372036854775808
ib ushl.sat - 64 -9223372036854775808 1 -1
ib ushl.sat - 64 -9223372036854775808 -1 P
ib ushl.sat - 64 -9223372036854775808 -9223372036854775808 P
ib ushl.sat - 64 -9223372036854775808 9223372036854775807 P
ib ushl.sat - 64 -9223372036854775808 2 -1
ib ushl.sat - 64 -9223372036854775808 -2 P
ib ushl.sat - 64 -9223372036854775808 P P
ib ushl.sat - 64 9223372036854775807 0 9223372036854775807
ib ushl.sat - 64 9223372036854775807 1 -2
ib ushl.sat - 64 9223372036854775807 -1 P
ib ushl.sat - 64 9223372036854775807 -9223372036854775808 P
ib ushl.sat - 64 9223372036854775807 9223372036854775807 P
ib ushl.sat - 64 9223372036854775807 2 -1
ib ushl.sat - 64 9223372036854775807 -2 P
ib ushl.sat - 64 9223372036854775807 P P
ib ushl.sat - 64 2 0 2
ib ushl.sat - 64 2 1 4
ib ushl.sat - 64 2 -1 P
ib ushl.sat - 64 2 -9223372036854775808 P
ib ushl.sat - 64 2 9223372036854775807 P
ib ushl.sat - 64 2 2 8
ib ushl.sat - 64 2 -2 P
ib ushl.sat - 64 2 P P
ib ushl.sat - 64 -2 0 -2
ib ushl.sat - 64 -2 1 -1
ib ushl.sat - 64 -2 -1 P
ib ushl.sat - 64 -2 -9223372036854775808 P
ib ushl.sat - 64 -2 9223372036854775807 P
ib ushl.sat - 64 -2 2 -1
ib ushl.sat - 64 -2 -2 P
ib ushl.sat - 64 -2 P P
ib ushl.sat - 64 P 0 P
ib ushl.sat - 64 P 1 P
ib ushl.sat - 64 P -1 P
ib ushl.sat - 64 P -9223372036854775808 P
ib ushl.sat - 64 P 9223372036854775807 P
ib ushl.sat - 64 P 2 P
ib ushl.sat - 64 P -2 P
ib ushl.sat - 64 P P P
ib sshl.sat - 64 0 0 0
ib sshl.sat - 64 0 1 0
ib sshl.sat - 64 0 -1 P
ib sshl.sat - 64 0 -9223372036854775808 P
ib sshl.sat - 64 0 9223372036854775807 P
ib sshl.sat - 64 0 2 0
ib sshl.sat - 64 0 -2 P
ib sshl.sat - 64 0 P P
ib sshl.sat - 64 1 0 1
ib sshl.sat - 64 1 1 2
ib sshl.sat - 64 1 -1 P
ib sshl.sat - 64 1 -9223372036854775808 P
ib sshl.sat - 64 1 9223372036854775807 P
ib sshl.sat - 64 1 2 4
ib sshl.sat - 64 1 -2 P
ib sshl.sat - 64 1 P P
ib sshl.sat - 64 -1 0 -1
ib sshl.sat - 64 -1 1 -2
ib sshl.sat - 64 -1 -1 P
ib sshl.sat - 64 -1 -9223372036854775808 P
ib sshl.sat - 64 -1 9223372036854775807 P
ib sshl.sat - 64 -1 2 -4
ib sshl.sat - 64 -1 -2 P
ib sshl.sat - 64 -1 P P
ib sshl.sat - 64 -9223372036854775808 0 -9223372036854775808
ib sshl.sat - 64 -9223372036854775808 1 -9223372036854775808
ib sshl.sat - 64 -9223372036854775808 -1 P
ib sshl.sat - 64 -9223372036854775808 -9223372036854775808 P
ib sshl.sat - 64 -9223372036854775808 9223372036854775807 P
ib sshl.sat - 64 -9223372036854775808 2 -9223372036854775808
ib sshl.sat - 64 -9223372036854775808 -2 P
ib sshl.sat - 64 -9223372036854775808 P P
ib sshl.sat - 64 9223372036854775807 0 9223372036854775807
ib sshl.sat - 64 9223372036854775807 1 9223372036854775807
ib sshl.sat - 64 9223372036854775807 -1 P
ib sshl.sat - 64 9223372036854775807 -9223372036854775808 P
ib sshl.sat - 64 9223372036854775807 9223372036854775807 P
ib sshl.sat - 64 9223372036854775807 2 9223372036854775807
ib sshl.sat - 64 9223372036854775807 -2 P
ib sshl.sat - 64 9223372036854775807 P P
ib sshl.sat - 64 2 0 2
ib sshl.sat - 64 2 1 4
ib sshl.sat - 64 2 -1 P
ib sshl.sat - 64 2 -9223372036854775808 P
ib sshl.sat - 64 2 9223372036854775807 P
ib sshl.sat - 64 2 2 8
ib sshl.sat - 64 2 -2 P
ib sshl.sat - 64 2 P P
ib sshl.sat - 64 -2 0 -2
ib sshl.sat - 64 -2 1 -4
ib sshl.sat - 64 -2 -1 P
ib sshl.sat - 64 -2 -9223372036854775808 P
ib sshl.sat - 64 -2 9223372036854775807 P
ib sshl.sat - 64 -2 2 -8
ib sshl.sat - 64 -2 -2 P
ib sshl.sat - 64 -2 P P
ib sshl.sat - 64 P 0 P
ib sshl.sat - 64 P 1 P
ib sshl.sat - 64 P -1 P
ib sshl.sat - 64 P -9223372036854775808 P
ib sshl.sat - 64 P 9223372036854775807 P
ib sshl.sat - 64 P 2 P
ib sshl.sat - 64 P -2 P
ib sshl.sat - 64 P P P
fsh fshl - 8 0 0 0 0
fsh fshl - 8 0 0 1 0
fsh fshl - 8 0 0 -1 0
fsh fshl - 8 0 0 -128 0
fsh fshl - 8 0 0 P P
fsh fshl - 8 0 1 0 0
fsh fshl - 8 0 1 1 0
fsh fshl - 8 0 1 -1 0
fsh fshl - 8 0 1 -128 0
fsh fshl - 8 0 1 P P
fsh fshl - 8 0 -1 0 0
fsh fshl - 8 0 -1 1 1
fsh fshl - 8 0 -1 -1 127
fsh fshl - 8 0 -1 -128 0
fsh fshl - 8 0 -1 P P
fsh fshl - 8 0 -128 0 0
fsh fshl - 8 0 -128 1 1
fsh fshl - 8 0 -128 -1 64
fsh fshl - 8 0 -128 -128 0
fsh fshl - 8 0 -128 P P
fsh fshl - 8 0 P 0 P
fsh fshl - 8 0 P 1 P
fsh fshl - 8 0 P -1 P
fsh fshl - 8 0 P -128 P
fsh fshl - 8 0 P P P
fsh fshl - 8 1 0 0 1
fsh fshl - 8 1 0 1 2
fsh fshl - 8 1 0 -1 -128
fsh fshl - 8 1 0 -128 1
fsh fshl - 8 1 0 P P
fsh fshl - 8 1 1 0 1
fsh fshl - 8 1 1 1 2
fsh fshl - 8 1 1 -1 -128
fsh fshl - 8 1 1 -128 1
fsh fshl - 8 1 1 P P
fsh fshl - 8 1 -1 0 1
fsh fshl - 8 1 -1 1 3
fsh fshl - 8 1 -1 -1 -1
fsh fshl - 8 1 -1 -128 1
fsh fshl - 8 1 -1 P P
fsh fshl - 8 1 -128 0 1
fsh fshl - 8 1 -128 1 3
fsh fshl - 8 1 -128 -1 -64
fsh fshl - 8 1 -128 -128 1
fsh fshl - 8 1 -128 P P
fsh fshl - 8 1 P 0 P
fsh fshl - 8 1 P 1 P
fsh fshl - 8 1 P -1 P
fsh fshl - 8 1 P -128 P
fsh fshl - 8 1 P P P
fsh fshl - 8 -1 0 0 -1
fsh fshl - 8 -1 0 1 -2
fsh fshl - 8 -1 0 -1 -128
fsh fshl - 8 -1 0 -128 -1
fsh fshl - 8 -1 0 P P
fsh fshl - 8 -1 1 0 -1
fsh fshl - 8 -1 1 1 -2
fsh fshl - 8 -1 1 -1 -128
fsh fshl - 8 -1 1 -128 -1
fsh fshl - 8 -1 1 P P
fsh fshl - 8 -1 -1 0 -1
fsh fshl - 8 -1 -1 1 -1
fsh fshl - 8 -1 -1 -1 -1
fsh fshl - 8 -1 -1 -128 -1
fsh fshl - 8 -1 -1 P P
fsh fshl - 8 -1 -128 0 -1
fsh fshl - 8 -1 -128 1 -1
fsh fshl - 8 -1 -128 -1 -64
fsh fshl - 8 -1 -128 -128 -1
fsh fshl - 8 -1 -128 P P
fsh fshl - 8 -1 P 0 P
fsh fshl - 8 -1 P 1 P
fsh fshl - 8 -1 P -1 P
fsh fshl - 8 -1 P -128 P
fsh fshl - 8 -1 P P P
fsh fshl - 8 -128 0 0 -128
fsh fshl - 8 -128 0 1 0
fsh fshl - 8 -128 0 -1 0
fsh fshl - 8 -128 0 -128 -128
fsh fshl - 8 -128 0 P P
fsh fshl - 8 -128 1 0 -128
fsh fshl - 8 -128 1 1 0
fsh fshl - 8 -128 1 -1 0
fsh fshl - 8 -128 1 -128 -128
fsh fshl - 8 -128 1 P P
fsh fshl - 8 -128 -1 0 -128
fsh fshl - 8 -128 -1 1 1
fsh fshl - 8 -128 -1 -1 127
fsh fshl - 8 -128 -1 -128 -128
fsh fshl - 8 -128 -1 P P
fsh fshl - 8 -128 -128 0 -128
fsh fshl - 8 -128 -128 1 1
fsh fshl - 8 -128 -128 -1 64
fsh fshl - 8 -128 -128 -128 -128
fsh fshl - 8 -128 -128 P P
fsh fshl - 8 -128 P 0 P
fsh fshl - 8 -128 P 1 P
fsh fshl - 8 -128 P -1 P
fsh fshl - 8 -128 P -128 P
fsh fshl - 8 -128 P P P
fsh fshl - 8 P 0 0 P
fsh fshl - 8 P 0 1 P
fsh fshl - 8 P 0 -1 P
fsh fshl - 8 P 0 -128 P
fsh fshl - 8 P 0 P P
fsh fshl - 8 P 1 0 P
fsh fshl - 8 P 1 1 P
fsh fshl - 8 P 1 -1 P
fsh fshl - 8 P 1 -128 P
fsh fshl - 8 P 1 P P
fsh fshl - 8 P -1 0 P
fsh fshl - 8 P -1 1 P
fsh fshl - 8 P -1 -1 P
fsh fshl - 8 P -1 -128 P
fsh fshl - 8 P -1 P P
fsh fshl - 8 P -128 0 P
fsh fshl - 8 P -128 1 P
fsh fshl - 8 P -128 -1 P
fsh fshl - 8 P -128 -128 P
fsh fshl - 8 P -128 P P
fsh fshl - 8 P P 0 P
fsh fshl - 8 P P 1 P
fsh fshl - 8 P P -1 P
fsh fshl - 8 P P -128 P
fsh fshl - 8 P P P P
fsh fshr - 8 0 0 0 0
fsh fshr - 8 0 0 1 0
fsh fshr - 8 0 0 -1 0
fsh fshr - 8 0 0 -128 0
fsh fshr - 8 0 0 P P
fsh fshr - 8 0 1 0 1
fsh fshr - 8 0 1 1 0
fsh fshr - 8 0 1 -1 0
fsh fshr - 8 0 1 -128 1
fsh fshr - 8 0 1 P P
fsh fshr - 8 0 -1 0 -1
fsh fshr - 8 0 -1 1 127
fsh fshr - 8 0 -1 -1 1
fsh fshr - 8 0 -1 -128 -1
fsh fshr - 8 0 -1 P P
fsh fshr - 8 0 -128 0 -128
fsh fshr - 8 0 -128 1 64
fsh fshr - 8 0 -128 -1 1
fsh fshr - 8 0 -128 -128 -128
fsh fshr - 8 0 -128 P P
fsh fshr - 8 0 P 0 P
fsh fshr - 8 0 P 1 P
fsh fshr - 8 0 P -1 P
fsh fshr - 8 0 P -128 P
fsh fshr - 8 0 P P P
fsh fshr - 8 1 0 0 0
fsh fshr - 8 1 0 1 -128
fsh fshr - 8 1 0 -1 2
fsh fshr - 8 1 0 -128 0
fsh fshr - 8 1 0 P P
fsh fshr - 8 1 1 0 1
fsh fshr - 8 1 1 1 -128
fsh fshr - 8 1 1 -1 2
fsh fshr - 8 1 1 -128 1
fsh fshr - 8 1 1 P P
fsh fshr - 8 1 -1 0 -1
fsh fshr - 8 1 -1 1 -1
fsh fshr - 8 1 -1 -1 3
fsh fshr - 8 1 -1 -128 -1
fsh fshr - 8 1 -1 P P
fsh fshr - 8 1 -128 0 -128
fsh fshr - 8 1 -128 1 -64
fsh fshr - 8 1 -128 -1 3
fsh fshr - 8 1 -128 -128 -128
fsh fshr - 8 1 -128 P P
fsh fshr - 8 1 P 0 P
fsh fshr - 8 1 P 1 P
fsh fshr - 8 1 P -1 P
fsh fshr - 8 1 P -128 P
fsh fshr - 8 1 P P P
fsh fshr - 8 -1 0 0 0
fsh fshr - 8 -1 0 1 -128
fsh fshr - 8 -1 0 -1 -2
fsh fshr - 8 -1 0 -128 0
fsh fshr - 8 -1 0 P P
fsh fshr - 8 -1 1 0 1
fsh fshr - 8 -1 1 1 -128
fsh fshr - 8 -1 1 -1 -2
fsh fshr - 8 -1 1 -128 1
fsh fshr - 8 -1 1 P P
fsh fshr - 8 -1 -1 0 -1
fsh fshr - 8 -1 -1 1 -1
fsh fshr - 8 -1 -1 -1 -1
fsh fshr - 8 -1 -1 -128 -1
fsh fshr - 8 -1 -1 P P
fsh fshr - 8 -1 -128 0 -128
fsh fshr - 8 -1 -128 1 -64
fsh fshr - 8 -1 -128 -1 -1
fsh fshr - 8 -1 -128 -128 -128
fsh fshr - 8 -1 -128 P P
fsh fshr - 8 -1 P 0 P
fsh fshr - 8 -1 P 1 P
fsh fshr - 8 -1 P -1 P
fsh fshr - 8 -1 P -128 P
fsh fshr - 8 -1 P P P
fsh fshr - 8 -128 0 0 0
fsh fshr - 8 -128 0 1 0
fsh fshr - 8 -128 0 -1 0
fsh fshr - 8 -128 0 -128 0
fsh fshr - 8 -128 0 P P
fsh fshr - 8 -128 1 0 1
fsh fshr - 8 -128 1 1 0
fsh fshr - 8 -128 1 -1 0
fsh fshr - 8 -128 1 -128 1
fsh fshr - 8 -128 1 P P
fsh fshr - 8 -128 -1 0 -1
fsh fshr - 8 -128 -1 1 127
fsh fshr - 8 -128 -1 -1 1
fsh fshr - 8 -128 -1 -128 -1
fsh fshr - 8 -128 -1 P P
fsh fshr - 8 -128 -128 0 -128
fsh fshr - 8 -128 -128 1 64
fsh fshr - 8 -128 -128 -1 1
"

#guard failures table39 == []

def table40 : String := "
fsh fshr - 8 -128 -128 -128 -128
fsh fshr - 8 -128 -128 P P
fsh fshr - 8 -128 P 0 P
fsh fshr - 8 -128 P 1 P
fsh fshr - 8 -128 P -1 P
fsh fshr - 8 -128 P -128 P
fsh fshr - 8 -128 P P P
fsh fshr - 8 P 0 0 P
fsh fshr - 8 P 0 1 P
fsh fshr - 8 P 0 -1 P
fsh fshr - 8 P 0 -128 P
fsh fshr - 8 P 0 P P
fsh fshr - 8 P 1 0 P
fsh fshr - 8 P 1 1 P
fsh fshr - 8 P 1 -1 P
fsh fshr - 8 P 1 -128 P
fsh fshr - 8 P 1 P P
fsh fshr - 8 P -1 0 P
fsh fshr - 8 P -1 1 P
fsh fshr - 8 P -1 -1 P
fsh fshr - 8 P -1 -128 P
fsh fshr - 8 P -1 P P
fsh fshr - 8 P -128 0 P
fsh fshr - 8 P -128 1 P
fsh fshr - 8 P -128 -1 P
fsh fshr - 8 P -128 -128 P
fsh fshr - 8 P -128 P P
fsh fshr - 8 P P 0 P
fsh fshr - 8 P P 1 P
fsh fshr - 8 P P -1 P
fsh fshr - 8 P P -128 P
fsh fshr - 8 P P P P
fsh fshl - 32 0 0 0 0
fsh fshl - 32 0 0 1 0
fsh fshl - 32 0 0 -1 0
fsh fshl - 32 0 0 -2147483648 0
fsh fshl - 32 0 0 P P
fsh fshl - 32 0 1 0 0
fsh fshl - 32 0 1 1 0
fsh fshl - 32 0 1 -1 0
fsh fshl - 32 0 1 -2147483648 0
fsh fshl - 32 0 1 P P
fsh fshl - 32 0 -1 0 0
fsh fshl - 32 0 -1 1 1
fsh fshl - 32 0 -1 -1 2147483647
fsh fshl - 32 0 -1 -2147483648 0
fsh fshl - 32 0 -1 P P
fsh fshl - 32 0 -2147483648 0 0
fsh fshl - 32 0 -2147483648 1 1
fsh fshl - 32 0 -2147483648 -1 1073741824
fsh fshl - 32 0 -2147483648 -2147483648 0
fsh fshl - 32 0 -2147483648 P P
fsh fshl - 32 0 P 0 P
fsh fshl - 32 0 P 1 P
fsh fshl - 32 0 P -1 P
fsh fshl - 32 0 P -2147483648 P
fsh fshl - 32 0 P P P
fsh fshl - 32 1 0 0 1
fsh fshl - 32 1 0 1 2
fsh fshl - 32 1 0 -1 -2147483648
fsh fshl - 32 1 0 -2147483648 1
fsh fshl - 32 1 0 P P
fsh fshl - 32 1 1 0 1
fsh fshl - 32 1 1 1 2
fsh fshl - 32 1 1 -1 -2147483648
fsh fshl - 32 1 1 -2147483648 1
fsh fshl - 32 1 1 P P
fsh fshl - 32 1 -1 0 1
fsh fshl - 32 1 -1 1 3
fsh fshl - 32 1 -1 -1 -1
fsh fshl - 32 1 -1 -2147483648 1
fsh fshl - 32 1 -1 P P
fsh fshl - 32 1 -2147483648 0 1
fsh fshl - 32 1 -2147483648 1 3
fsh fshl - 32 1 -2147483648 -1 -1073741824
fsh fshl - 32 1 -2147483648 -2147483648 1
fsh fshl - 32 1 -2147483648 P P
fsh fshl - 32 1 P 0 P
fsh fshl - 32 1 P 1 P
fsh fshl - 32 1 P -1 P
fsh fshl - 32 1 P -2147483648 P
fsh fshl - 32 1 P P P
fsh fshl - 32 -1 0 0 -1
fsh fshl - 32 -1 0 1 -2
fsh fshl - 32 -1 0 -1 -2147483648
fsh fshl - 32 -1 0 -2147483648 -1
fsh fshl - 32 -1 0 P P
fsh fshl - 32 -1 1 0 -1
fsh fshl - 32 -1 1 1 -2
fsh fshl - 32 -1 1 -1 -2147483648
fsh fshl - 32 -1 1 -2147483648 -1
fsh fshl - 32 -1 1 P P
fsh fshl - 32 -1 -1 0 -1
fsh fshl - 32 -1 -1 1 -1
fsh fshl - 32 -1 -1 -1 -1
fsh fshl - 32 -1 -1 -2147483648 -1
fsh fshl - 32 -1 -1 P P
fsh fshl - 32 -1 -2147483648 0 -1
fsh fshl - 32 -1 -2147483648 1 -1
fsh fshl - 32 -1 -2147483648 -1 -1073741824
fsh fshl - 32 -1 -2147483648 -2147483648 -1
fsh fshl - 32 -1 -2147483648 P P
fsh fshl - 32 -1 P 0 P
fsh fshl - 32 -1 P 1 P
fsh fshl - 32 -1 P -1 P
fsh fshl - 32 -1 P -2147483648 P
fsh fshl - 32 -1 P P P
fsh fshl - 32 -2147483648 0 0 -2147483648
fsh fshl - 32 -2147483648 0 1 0
fsh fshl - 32 -2147483648 0 -1 0
fsh fshl - 32 -2147483648 0 -2147483648 -2147483648
fsh fshl - 32 -2147483648 0 P P
fsh fshl - 32 -2147483648 1 0 -2147483648
fsh fshl - 32 -2147483648 1 1 0
fsh fshl - 32 -2147483648 1 -1 0
fsh fshl - 32 -2147483648 1 -2147483648 -2147483648
fsh fshl - 32 -2147483648 1 P P
fsh fshl - 32 -2147483648 -1 0 -2147483648
fsh fshl - 32 -2147483648 -1 1 1
fsh fshl - 32 -2147483648 -1 -1 2147483647
fsh fshl - 32 -2147483648 -1 -2147483648 -2147483648
fsh fshl - 32 -2147483648 -1 P P
fsh fshl - 32 -2147483648 -2147483648 0 -2147483648
fsh fshl - 32 -2147483648 -2147483648 1 1
fsh fshl - 32 -2147483648 -2147483648 -1 1073741824
fsh fshl - 32 -2147483648 -2147483648 -2147483648 -2147483648
fsh fshl - 32 -2147483648 -2147483648 P P
fsh fshl - 32 -2147483648 P 0 P
fsh fshl - 32 -2147483648 P 1 P
fsh fshl - 32 -2147483648 P -1 P
fsh fshl - 32 -2147483648 P -2147483648 P
fsh fshl - 32 -2147483648 P P P
fsh fshl - 32 P 0 0 P
fsh fshl - 32 P 0 1 P
fsh fshl - 32 P 0 -1 P
fsh fshl - 32 P 0 -2147483648 P
fsh fshl - 32 P 0 P P
fsh fshl - 32 P 1 0 P
fsh fshl - 32 P 1 1 P
fsh fshl - 32 P 1 -1 P
fsh fshl - 32 P 1 -2147483648 P
fsh fshl - 32 P 1 P P
fsh fshl - 32 P -1 0 P
fsh fshl - 32 P -1 1 P
fsh fshl - 32 P -1 -1 P
fsh fshl - 32 P -1 -2147483648 P
fsh fshl - 32 P -1 P P
fsh fshl - 32 P -2147483648 0 P
fsh fshl - 32 P -2147483648 1 P
fsh fshl - 32 P -2147483648 -1 P
fsh fshl - 32 P -2147483648 -2147483648 P
fsh fshl - 32 P -2147483648 P P
fsh fshl - 32 P P 0 P
fsh fshl - 32 P P 1 P
fsh fshl - 32 P P -1 P
fsh fshl - 32 P P -2147483648 P
fsh fshl - 32 P P P P
fsh fshr - 32 0 0 0 0
fsh fshr - 32 0 0 1 0
fsh fshr - 32 0 0 -1 0
fsh fshr - 32 0 0 -2147483648 0
fsh fshr - 32 0 0 P P
fsh fshr - 32 0 1 0 1
fsh fshr - 32 0 1 1 0
fsh fshr - 32 0 1 -1 0
fsh fshr - 32 0 1 -2147483648 1
fsh fshr - 32 0 1 P P
fsh fshr - 32 0 -1 0 -1
fsh fshr - 32 0 -1 1 2147483647
fsh fshr - 32 0 -1 -1 1
fsh fshr - 32 0 -1 -2147483648 -1
fsh fshr - 32 0 -1 P P
fsh fshr - 32 0 -2147483648 0 -2147483648
fsh fshr - 32 0 -2147483648 1 1073741824
fsh fshr - 32 0 -2147483648 -1 1
fsh fshr - 32 0 -2147483648 -2147483648 -2147483648
fsh fshr - 32 0 -2147483648 P P
fsh fshr - 32 0 P 0 P
fsh fshr - 32 0 P 1 P
fsh fshr - 32 0 P -1 P
fsh fshr - 32 0 P -2147483648 P
fsh fshr - 32 0 P P P
fsh fshr - 32 1 0 0 0
fsh fshr - 32 1 0 1 -2147483648
fsh fshr - 32 1 0 -1 2
fsh fshr - 32 1 0 -2147483648 0
fsh fshr - 32 1 0 P P
fsh fshr - 32 1 1 0 1
fsh fshr - 32 1 1 1 -2147483648
fsh fshr - 32 1 1 -1 2
fsh fshr - 32 1 1 -2147483648 1
fsh fshr - 32 1 1 P P
fsh fshr - 32 1 -1 0 -1
fsh fshr - 32 1 -1 1 -1
fsh fshr - 32 1 -1 -1 3
fsh fshr - 32 1 -1 -2147483648 -1
fsh fshr - 32 1 -1 P P
fsh fshr - 32 1 -2147483648 0 -2147483648
fsh fshr - 32 1 -2147483648 1 -1073741824
fsh fshr - 32 1 -2147483648 -1 3
fsh fshr - 32 1 -2147483648 -2147483648 -2147483648
fsh fshr - 32 1 -2147483648 P P
fsh fshr - 32 1 P 0 P
fsh fshr - 32 1 P 1 P
fsh fshr - 32 1 P -1 P
fsh fshr - 32 1 P -2147483648 P
fsh fshr - 32 1 P P P
fsh fshr - 32 -1 0 0 0
fsh fshr - 32 -1 0 1 -2147483648
fsh fshr - 32 -1 0 -1 -2
fsh fshr - 32 -1 0 -2147483648 0
fsh fshr - 32 -1 0 P P
fsh fshr - 32 -1 1 0 1
fsh fshr - 32 -1 1 1 -2147483648
fsh fshr - 32 -1 1 -1 -2
fsh fshr - 32 -1 1 -2147483648 1
fsh fshr - 32 -1 1 P P
fsh fshr - 32 -1 -1 0 -1
fsh fshr - 32 -1 -1 1 -1
fsh fshr - 32 -1 -1 -1 -1
fsh fshr - 32 -1 -1 -2147483648 -1
fsh fshr - 32 -1 -1 P P
fsh fshr - 32 -1 -2147483648 0 -2147483648
fsh fshr - 32 -1 -2147483648 1 -1073741824
fsh fshr - 32 -1 -2147483648 -1 -1
fsh fshr - 32 -1 -2147483648 -2147483648 -2147483648
fsh fshr - 32 -1 -2147483648 P P
fsh fshr - 32 -1 P 0 P
fsh fshr - 32 -1 P 1 P
fsh fshr - 32 -1 P -1 P
fsh fshr - 32 -1 P -2147483648 P
fsh fshr - 32 -1 P P P
fsh fshr - 32 -2147483648 0 0 0
fsh fshr - 32 -2147483648 0 1 0
fsh fshr - 32 -2147483648 0 -1 0
fsh fshr - 32 -2147483648 0 -2147483648 0
fsh fshr - 32 -2147483648 0 P P
fsh fshr - 32 -2147483648 1 0 1
fsh fshr - 32 -2147483648 1 1 0
fsh fshr - 32 -2147483648 1 -1 0
fsh fshr - 32 -2147483648 1 -2147483648 1
fsh fshr - 32 -2147483648 1 P P
fsh fshr - 32 -2147483648 -1 0 -1
fsh fshr - 32 -2147483648 -1 1 2147483647
fsh fshr - 32 -2147483648 -1 -1 1
fsh fshr - 32 -2147483648 -1 -2147483648 -1
fsh fshr - 32 -2147483648 -1 P P
fsh fshr - 32 -2147483648 -2147483648 0 -2147483648
fsh fshr - 32 -2147483648 -2147483648 1 1073741824
fsh fshr - 32 -2147483648 -2147483648 -1 1
fsh fshr - 32 -2147483648 -2147483648 -2147483648 -2147483648
fsh fshr - 32 -2147483648 -2147483648 P P
fsh fshr - 32 -2147483648 P 0 P
fsh fshr - 32 -2147483648 P 1 P
fsh fshr - 32 -2147483648 P -1 P
fsh fshr - 32 -2147483648 P -2147483648 P
fsh fshr - 32 -2147483648 P P P
fsh fshr - 32 P 0 0 P
fsh fshr - 32 P 0 1 P
fsh fshr - 32 P 0 -1 P
fsh fshr - 32 P 0 -2147483648 P
fsh fshr - 32 P 0 P P
fsh fshr - 32 P 1 0 P
fsh fshr - 32 P 1 1 P
fsh fshr - 32 P 1 -1 P
fsh fshr - 32 P 1 -2147483648 P
fsh fshr - 32 P 1 P P
fsh fshr - 32 P -1 0 P
fsh fshr - 32 P -1 1 P
fsh fshr - 32 P -1 -1 P
fsh fshr - 32 P -1 -2147483648 P
fsh fshr - 32 P -1 P P
fsh fshr - 32 P -2147483648 0 P
fsh fshr - 32 P -2147483648 1 P
fsh fshr - 32 P -2147483648 -1 P
fsh fshr - 32 P -2147483648 -2147483648 P
fsh fshr - 32 P -2147483648 P P
fsh fshr - 32 P P 0 P
fsh fshr - 32 P P 1 P
fsh fshr - 32 P P -1 P
fsh fshr - 32 P P -2147483648 P
fsh fshr - 32 P P P P
fsh fshl - 5 0 0 0 0
fsh fshl - 5 0 0 1 0
fsh fshl - 5 0 0 -1 0
fsh fshl - 5 0 0 -16 0
fsh fshl - 5 0 0 P P
fsh fshl - 5 0 1 0 0
fsh fshl - 5 0 1 1 0
fsh fshl - 5 0 1 -1 0
fsh fshl - 5 0 1 -16 0
fsh fshl - 5 0 1 P P
fsh fshl - 5 0 -1 0 0
fsh fshl - 5 0 -1 1 1
fsh fshl - 5 0 -1 -1 1
fsh fshl - 5 0 -1 -16 1
fsh fshl - 5 0 -1 P P
fsh fshl - 5 0 -16 0 0
fsh fshl - 5 0 -16 1 1
fsh fshl - 5 0 -16 -1 1
fsh fshl - 5 0 -16 -16 1
fsh fshl - 5 0 -16 P P
fsh fshl - 5 0 P 0 P
fsh fshl - 5 0 P 1 P
fsh fshl - 5 0 P -1 P
fsh fshl - 5 0 P -16 P
fsh fshl - 5 0 P P P
fsh fshl - 5 1 0 0 1
fsh fshl - 5 1 0 1 2
fsh fshl - 5 1 0 -1 2
fsh fshl - 5 1 0 -16 2
fsh fshl - 5 1 0 P P
fsh fshl - 5 1 1 0 1
fsh fshl - 5 1 1 1 2
fsh fshl - 5 1 1 -1 2
fsh fshl - 5 1 1 -16 2
fsh fshl - 5 1 1 P P
fsh fshl - 5 1 -1 0 1
fsh fshl - 5 1 -1 1 3
fsh fshl - 5 1 -1 -1 3
fsh fshl - 5 1 -1 -16 3
fsh fshl - 5 1 -1 P P
fsh fshl - 5 1 -16 0 1
fsh fshl - 5 1 -16 1 3
fsh fshl - 5 1 -16 -1 3
fsh fshl - 5 1 -16 -16 3
fsh fshl - 5 1 -16 P P
fsh fshl - 5 1 P 0 P
fsh fshl - 5 1 P 1 P
fsh fshl - 5 1 P -1 P
fsh fshl - 5 1 P -16 P
fsh fshl - 5 1 P P P
fsh fshl - 5 -1 0 0 -1
fsh fshl - 5 -1 0 1 -2
fsh fshl - 5 -1 0 -1 -2
fsh fshl - 5 -1 0 -16 -2
fsh fshl - 5 -1 0 P P
fsh fshl - 5 -1 1 0 -1
fsh fshl - 5 -1 1 1 -2
fsh fshl - 5 -1 1 -1 -2
fsh fshl - 5 -1 1 -16 -2
fsh fshl - 5 -1 1 P P
fsh fshl - 5 -1 -1 0 -1
fsh fshl - 5 -1 -1 1 -1
fsh fshl - 5 -1 -1 -1 -1
fsh fshl - 5 -1 -1 -16 -1
fsh fshl - 5 -1 -1 P P
fsh fshl - 5 -1 -16 0 -1
fsh fshl - 5 -1 -16 1 -1
fsh fshl - 5 -1 -16 -1 -1
fsh fshl - 5 -1 -16 -16 -1
fsh fshl - 5 -1 -16 P P
fsh fshl - 5 -1 P 0 P
fsh fshl - 5 -1 P 1 P
fsh fshl - 5 -1 P -1 P
fsh fshl - 5 -1 P -16 P
fsh fshl - 5 -1 P P P
fsh fshl - 5 -16 0 0 -16
fsh fshl - 5 -16 0 1 0
fsh fshl - 5 -16 0 -1 0
fsh fshl - 5 -16 0 -16 0
fsh fshl - 5 -16 0 P P
fsh fshl - 5 -16 1 0 -16
fsh fshl - 5 -16 1 1 0
fsh fshl - 5 -16 1 -1 0
fsh fshl - 5 -16 1 -16 0
fsh fshl - 5 -16 1 P P
fsh fshl - 5 -16 -1 0 -16
fsh fshl - 5 -16 -1 1 1
fsh fshl - 5 -16 -1 -1 1
fsh fshl - 5 -16 -1 -16 1
fsh fshl - 5 -16 -1 P P
fsh fshl - 5 -16 -16 0 -16
fsh fshl - 5 -16 -16 1 1
fsh fshl - 5 -16 -16 -1 1
fsh fshl - 5 -16 -16 -16 1
fsh fshl - 5 -16 -16 P P
fsh fshl - 5 -16 P 0 P
fsh fshl - 5 -16 P 1 P
fsh fshl - 5 -16 P -1 P
fsh fshl - 5 -16 P -16 P
fsh fshl - 5 -16 P P P
fsh fshl - 5 P 0 0 P
fsh fshl - 5 P 0 1 P
fsh fshl - 5 P 0 -1 P
fsh fshl - 5 P 0 -16 P
fsh fshl - 5 P 0 P P
fsh fshl - 5 P 1 0 P
fsh fshl - 5 P 1 1 P
fsh fshl - 5 P 1 -1 P
fsh fshl - 5 P 1 -16 P
fsh fshl - 5 P 1 P P
fsh fshl - 5 P -1 0 P
fsh fshl - 5 P -1 1 P
fsh fshl - 5 P -1 -1 P
fsh fshl - 5 P -1 -16 P
fsh fshl - 5 P -1 P P
fsh fshl - 5 P -16 0 P
fsh fshl - 5 P -16 1 P
fsh fshl - 5 P -16 -1 P
"

#guard failures table40 == []

def table41 : String := "
fsh fshl - 5 P -16 -16 P
fsh fshl - 5 P -16 P P
fsh fshl - 5 P P 0 P
fsh fshl - 5 P P 1 P
fsh fshl - 5 P P -1 P
fsh fshl - 5 P P -16 P
fsh fshl - 5 P P P P
fsh fshr - 5 0 0 0 0
fsh fshr - 5 0 0 1 0
fsh fshr - 5 0 0 -1 0
fsh fshr - 5 0 0 -16 0
fsh fshr - 5 0 0 P P
fsh fshr - 5 0 1 0 1
fsh fshr - 5 0 1 1 0
fsh fshr - 5 0 1 -1 0
fsh fshr - 5 0 1 -16 0
fsh fshr - 5 0 1 P P
fsh fshr - 5 0 -1 0 -1
fsh fshr - 5 0 -1 1 15
fsh fshr - 5 0 -1 -1 15
fsh fshr - 5 0 -1 -16 15
fsh fshr - 5 0 -1 P P
fsh fshr - 5 0 -16 0 -16
fsh fshr - 5 0 -16 1 8
fsh fshr - 5 0 -16 -1 8
fsh fshr - 5 0 -16 -16 8
fsh fshr - 5 0 -16 P P
fsh fshr - 5 0 P 0 P
fsh fshr - 5 0 P 1 P
fsh fshr - 5 0 P -1 P
fsh fshr - 5 0 P -16 P
fsh fshr - 5 0 P P P
fsh fshr - 5 1 0 0 0
fsh fshr - 5 1 0 1 -16
fsh fshr - 5 1 0 -1 -16
fsh fshr - 5 1 0 -16 -16
fsh fshr - 5 1 0 P P
fsh fshr - 5 1 1 0 1
fsh fshr - 5 1 1 1 -16
fsh fshr - 5 1 1 -1 -16
fsh fshr - 5 1 1 -16 -16
fsh fshr - 5 1 1 P P
fsh fshr - 5 1 -1 0 -1
fsh fshr - 5 1 -1 1 -1
fsh fshr - 5 1 -1 -1 -1
fsh fshr - 5 1 -1 -16 -1
fsh fshr - 5 1 -1 P P
fsh fshr - 5 1 -16 0 -16
fsh fshr - 5 1 -16 1 -8
fsh fshr - 5 1 -16 -1 -8
fsh fshr - 5 1 -16 -16 -8
fsh fshr - 5 1 -16 P P
fsh fshr - 5 1 P 0 P
fsh fshr - 5 1 P 1 P
fsh fshr - 5 1 P -1 P
fsh fshr - 5 1 P -16 P
fsh fshr - 5 1 P P P
fsh fshr - 5 -1 0 0 0
fsh fshr - 5 -1 0 1 -16
fsh fshr - 5 -1 0 -1 -16
fsh fshr - 5 -1 0 -16 -16
fsh fshr - 5 -1 0 P P
fsh fshr - 5 -1 1 0 1
fsh fshr - 5 -1 1 1 -16
fsh fshr - 5 -1 1 -1 -16
fsh fshr - 5 -1 1 -16 -16
fsh fshr - 5 -1 1 P P
fsh fshr - 5 -1 -1 0 -1
fsh fshr - 5 -1 -1 1 -1
fsh fshr - 5 -1 -1 -1 -1
fsh fshr - 5 -1 -1 -16 -1
fsh fshr - 5 -1 -1 P P
fsh fshr - 5 -1 -16 0 -16
fsh fshr - 5 -1 -16 1 -8
fsh fshr - 5 -1 -16 -1 -8
fsh fshr - 5 -1 -16 -16 -8
fsh fshr - 5 -1 -16 P P
fsh fshr - 5 -1 P 0 P
fsh fshr - 5 -1 P 1 P
fsh fshr - 5 -1 P -1 P
fsh fshr - 5 -1 P -16 P
fsh fshr - 5 -1 P P P
fsh fshr - 5 -16 0 0 0
fsh fshr - 5 -16 0 1 0
fsh fshr - 5 -16 0 -1 0
fsh fshr - 5 -16 0 -16 0
fsh fshr - 5 -16 0 P P
fsh fshr - 5 -16 1 0 1
fsh fshr - 5 -16 1 1 0
fsh fshr - 5 -16 1 -1 0
fsh fshr - 5 -16 1 -16 0
fsh fshr - 5 -16 1 P P
fsh fshr - 5 -16 -1 0 -1
fsh fshr - 5 -16 -1 1 15
fsh fshr - 5 -16 -1 -1 15
fsh fshr - 5 -16 -1 -16 15
fsh fshr - 5 -16 -1 P P
fsh fshr - 5 -16 -16 0 -16
fsh fshr - 5 -16 -16 1 8
fsh fshr - 5 -16 -16 -1 8
fsh fshr - 5 -16 -16 -16 8
fsh fshr - 5 -16 -16 P P
fsh fshr - 5 -16 P 0 P
fsh fshr - 5 -16 P 1 P
fsh fshr - 5 -16 P -1 P
fsh fshr - 5 -16 P -16 P
fsh fshr - 5 -16 P P P
fsh fshr - 5 P 0 0 P
fsh fshr - 5 P 0 1 P
fsh fshr - 5 P 0 -1 P
fsh fshr - 5 P 0 -16 P
fsh fshr - 5 P 0 P P
fsh fshr - 5 P 1 0 P
fsh fshr - 5 P 1 1 P
fsh fshr - 5 P 1 -1 P
fsh fshr - 5 P 1 -16 P
fsh fshr - 5 P 1 P P
fsh fshr - 5 P -1 0 P
fsh fshr - 5 P -1 1 P
fsh fshr - 5 P -1 -1 P
fsh fshr - 5 P -1 -16 P
fsh fshr - 5 P -1 P P
fsh fshr - 5 P -16 0 P
fsh fshr - 5 P -16 1 P
fsh fshr - 5 P -16 -1 P
fsh fshr - 5 P -16 -16 P
fsh fshr - 5 P -16 P P
fsh fshr - 5 P P 0 P
fsh fshr - 5 P P 1 P
fsh fshr - 5 P P -1 P
fsh fshr - 5 P P -16 P
fsh fshr - 5 P P P P
ovf sadd - 8 0 0 0;0
ovf sadd - 8 0 1 1;0
ovf sadd - 8 0 -1 -1;0
ovf sadd - 8 0 -128 -128;0
ovf sadd - 8 0 127 127;0
ovf sadd - 8 0 2 2;0
ovf sadd - 8 0 P P;P
ovf sadd - 8 1 0 1;0
ovf sadd - 8 1 1 2;0
ovf sadd - 8 1 -1 0;0
ovf sadd - 8 1 -128 -127;0
ovf sadd - 8 1 127 -128;1
ovf sadd - 8 1 2 3;0
ovf sadd - 8 1 P P;P
ovf sadd - 8 -1 0 -1;0
ovf sadd - 8 -1 1 0;0
ovf sadd - 8 -1 -1 -2;0
ovf sadd - 8 -1 -128 127;1
ovf sadd - 8 -1 127 126;0
ovf sadd - 8 -1 2 1;0
ovf sadd - 8 -1 P P;P
ovf sadd - 8 -128 0 -128;0
ovf sadd - 8 -128 1 -127;0
ovf sadd - 8 -128 -1 127;1
ovf sadd - 8 -128 -128 0;1
ovf sadd - 8 -128 127 -1;0
ovf sadd - 8 -128 2 -126;0
ovf sadd - 8 -128 P P;P
ovf sadd - 8 127 0 127;0
ovf sadd - 8 127 1 -128;1
ovf sadd - 8 127 -1 126;0
ovf sadd - 8 127 -128 -1;0
ovf sadd - 8 127 127 -2;1
ovf sadd - 8 127 2 -127;1
ovf sadd - 8 127 P P;P
ovf sadd - 8 2 0 2;0
ovf sadd - 8 2 1 3;0
ovf sadd - 8 2 -1 1;0
ovf sadd - 8 2 -128 -126;0
ovf sadd - 8 2 127 -127;1
ovf sadd - 8 2 2 4;0
ovf sadd - 8 2 P P;P
ovf sadd - 8 P 0 P;P
ovf sadd - 8 P 1 P;P
ovf sadd - 8 P -1 P;P
ovf sadd - 8 P -128 P;P
ovf sadd - 8 P 127 P;P
ovf sadd - 8 P 2 P;P
ovf sadd - 8 P P P;P
ovf uadd - 8 0 0 0;0
ovf uadd - 8 0 1 1;0
ovf uadd - 8 0 -1 -1;0
ovf uadd - 8 0 -128 -128;0
ovf uadd - 8 0 127 127;0
ovf uadd - 8 0 2 2;0
ovf uadd - 8 0 P P;P
ovf uadd - 8 1 0 1;0
ovf uadd - 8 1 1 2;0
ovf uadd - 8 1 -1 0;1
ovf uadd - 8 1 -128 -127;0
ovf uadd - 8 1 127 -128;0
ovf uadd - 8 1 2 3;0
ovf uadd - 8 1 P P;P
ovf uadd - 8 -1 0 -1;0
ovf uadd - 8 -1 1 0;1
ovf uadd - 8 -1 -1 -2;1
ovf uadd - 8 -1 -128 127;1
ovf uadd - 8 -1 127 126;1
ovf uadd - 8 -1 2 1;1
ovf uadd - 8 -1 P P;P
ovf uadd - 8 -128 0 -128;0
ovf uadd - 8 -128 1 -127;0
ovf uadd - 8 -128 -1 127;1
ovf uadd - 8 -128 -128 0;1
ovf uadd - 8 -128 127 -1;0
ovf uadd - 8 -128 2 -126;0
ovf uadd - 8 -128 P P;P
ovf uadd - 8 127 0 127;0
ovf uadd - 8 127 1 -128;0
ovf uadd - 8 127 -1 126;1
ovf uadd - 8 127 -128 -1;0
ovf uadd - 8 127 127 -2;0
ovf uadd - 8 127 2 -127;0
ovf uadd - 8 127 P P;P
ovf uadd - 8 2 0 2;0
ovf uadd - 8 2 1 3;0
ovf uadd - 8 2 -1 1;1
ovf uadd - 8 2 -128 -126;0
ovf uadd - 8 2 127 -127;0
ovf uadd - 8 2 2 4;0
ovf uadd - 8 2 P P;P
ovf uadd - 8 P 0 P;P
ovf uadd - 8 P 1 P;P
ovf uadd - 8 P -1 P;P
ovf uadd - 8 P -128 P;P
ovf uadd - 8 P 127 P;P
ovf uadd - 8 P 2 P;P
ovf uadd - 8 P P P;P
ovf ssub - 8 0 0 0;0
ovf ssub - 8 0 1 -1;0
ovf ssub - 8 0 -1 1;0
ovf ssub - 8 0 -128 -128;1
ovf ssub - 8 0 127 -127;0
ovf ssub - 8 0 2 -2;0
ovf ssub - 8 0 P P;P
ovf ssub - 8 1 0 1;0
ovf ssub - 8 1 1 0;0
ovf ssub - 8 1 -1 2;0
ovf ssub - 8 1 -128 -127;1
ovf ssub - 8 1 127 -126;0
ovf ssub - 8 1 2 -1;0
ovf ssub - 8 1 P P;P
ovf ssub - 8 -1 0 -1;0
ovf ssub - 8 -1 1 -2;0
ovf ssub - 8 -1 -1 0;0
ovf ssub - 8 -1 -128 127;0
ovf ssub - 8 -1 127 -128;0
ovf ssub - 8 -1 2 -3;0
ovf ssub - 8 -1 P P;P
ovf ssub - 8 -128 0 -128;0
ovf ssub - 8 -128 1 127;1
ovf ssub - 8 -128 -1 -127;0
ovf ssub - 8 -128 -128 0;0
ovf ssub - 8 -128 127 1;1
ovf ssub - 8 -128 2 126;1
ovf ssub - 8 -128 P P;P
ovf ssub - 8 127 0 127;0
ovf ssub - 8 127 1 126;0
ovf ssub - 8 127 -1 -128;1
ovf ssub - 8 127 -128 -1;1
ovf ssub - 8 127 127 0;0
ovf ssub - 8 127 2 125;0
ovf ssub - 8 127 P P;P
ovf ssub - 8 2 0 2;0
ovf ssub - 8 2 1 1;0
ovf ssub - 8 2 -1 3;0
ovf ssub - 8 2 -128 -126;1
ovf ssub - 8 2 127 -125;0
ovf ssub - 8 2 2 0;0
ovf ssub - 8 2 P P;P
ovf ssub - 8 P 0 P;P
ovf ssub - 8 P 1 P;P
ovf ssub - 8 P -1 P;P
ovf ssub - 8 P -128 P;P
ovf ssub - 8 P 127 P;P
ovf ssub - 8 P 2 P;P
ovf ssub - 8 P P P;P
ovf usub - 8 0 0 0;0
ovf usub - 8 0 1 -1;1
ovf usub - 8 0 -1 1;1
ovf usub - 8 0 -128 -128;1
ovf usub - 8 0 127 -127;1
ovf usub - 8 0 2 -2;1
ovf usub - 8 0 P P;P
ovf usub - 8 1 0 1;0
ovf usub - 8 1 1 0;0
ovf usub - 8 1 -1 2;1
ovf usub - 8 1 -128 -127;1
ovf usub - 8 1 127 -126;1
ovf usub - 8 1 2 -1;1
ovf usub - 8 1 P P;P
ovf usub - 8 -1 0 -1;0
ovf usub - 8 -1 1 -2;0
ovf usub - 8 -1 -1 0;0
ovf usub - 8 -1 -128 127;0
ovf usub - 8 -1 127 -128;0
ovf usub - 8 -1 2 -3;0
ovf usub - 8 -1 P P;P
ovf usub - 8 -128 0 -128;0
ovf usub - 8 -128 1 127;0
ovf usub - 8 -128 -1 -127;1
ovf usub - 8 -128 -128 0;0
ovf usub - 8 -128 127 1;0
ovf usub - 8 -128 2 126;0
ovf usub - 8 -128 P P;P
ovf usub - 8 127 0 127;0
ovf usub - 8 127 1 126;0
ovf usub - 8 127 -1 -128;1
ovf usub - 8 127 -128 -1;1
ovf usub - 8 127 127 0;0
ovf usub - 8 127 2 125;0
ovf usub - 8 127 P P;P
ovf usub - 8 2 0 2;0
ovf usub - 8 2 1 1;0
ovf usub - 8 2 -1 3;1
ovf usub - 8 2 -128 -126;1
ovf usub - 8 2 127 -125;1
ovf usub - 8 2 2 0;0
ovf usub - 8 2 P P;P
ovf usub - 8 P 0 P;P
ovf usub - 8 P 1 P;P
ovf usub - 8 P -1 P;P
ovf usub - 8 P -128 P;P
ovf usub - 8 P 127 P;P
ovf usub - 8 P 2 P;P
ovf usub - 8 P P P;P
ovf smul - 8 0 0 0;0
ovf smul - 8 0 1 0;0
ovf smul - 8 0 -1 0;0
ovf smul - 8 0 -128 0;0
ovf smul - 8 0 127 0;0
ovf smul - 8 0 2 0;0
ovf smul - 8 0 P P;P
ovf smul - 8 1 0 0;0
ovf smul - 8 1 1 1;0
ovf smul - 8 1 -1 -1;0
ovf smul - 8 1 -128 -128;0
ovf smul - 8 1 127 127;0
ovf smul - 8 1 2 2;0
ovf smul - 8 1 P P;P
ovf smul - 8 -1 0 0;0
ovf smul - 8 -1 1 -1;0
ovf smul - 8 -1 -1 1;0
ovf smul - 8 -1 -128 -128;1
ovf smul - 8 -1 127 -127;0
ovf smul - 8 -1 2 -2;0
ovf smul - 8 -1 P P;P
ovf smul - 8 -128 0 0;0
ovf smul - 8 -128 1 -128;0
ovf smul - 8 -128 -1 -128;1
ovf smul - 8 -128 -128 0;1
ovf smul - 8 -128 127 -128;1
ovf smul - 8 -128 2 0;1
ovf smul - 8 -128 P P;P
ovf smul - 8 127 0 0;0
ovf smul - 8 127 1 127;0
ovf smul - 8 127 -1 -127;0
ovf smul - 8 127 -128 -128;1
ovf smul - 8 127 127 1;1
ovf smul - 8 127 2 -2;1
ovf smul - 8 127 P P;P
ovf smul - 8 2 0 0;0
ovf smul - 8 2 1 2;0
ovf smul - 8 2 -1 -2;0
ovf smul - 8 2 -128 0;1
ovf smul - 8 2 127 -2;1
ovf smul - 8 2 2 4;0
ovf smul - 8 2 P P;P
ovf smul - 8 P 0 P;P
ovf smul - 8 P 1 P;P
ovf smul - 8 P -1 P;P
ovf smul - 8 P -128 P;P
ovf smul - 8 P 127 P;P
ovf smul - 8 P 2 P;P
ovf smul - 8 P P P;P
ovf umul - 8 0 0 0;0
ovf umul - 8 0 1 0;0
ovf umul - 8 0 -1 0;0
ovf umul - 8 0 -128 0;0
ovf umul - 8 0 127 0;0
ovf umul - 8 0 2 0;0
ovf umul - 8 0 P P;P
ovf umul - 8 1 0 0;0
ovf umul - 8 1 1 1;0
ovf umul - 8 1 -1 -1;0
ovf umul - 8 1 -128 -128;0
ovf umul - 8 1 127 127;0
ovf umul - 8 1 2 2;0
ovf umul - 8 1 P P;P
ovf umul - 8 -1 0 0;0
ovf umul - 8 -1 1 -1;0
ovf umul - 8 -1 -1 1;1
ovf umul - 8 -1 -128 -128;1
ovf umul - 8 -1 127 -127;1
ovf umul - 8 -1 2 -2;1
ovf umul - 8 -1 P P;P
ovf umul - 8 -128 0 0;0
ovf umul - 8 -128 1 -128;0
"

#guard failures table41 == []

def table42 : String := "
ovf umul - 8 -128 -1 -128;1
ovf umul - 8 -128 -128 0;1
ovf umul - 8 -128 127 -128;1
ovf umul - 8 -128 2 0;1
ovf umul - 8 -128 P P;P
ovf umul - 8 127 0 0;0
ovf umul - 8 127 1 127;0
ovf umul - 8 127 -1 -127;1
ovf umul - 8 127 -128 -128;1
ovf umul - 8 127 127 1;1
ovf umul - 8 127 2 -2;0
ovf umul - 8 127 P P;P
ovf umul - 8 2 0 0;0
ovf umul - 8 2 1 2;0
ovf umul - 8 2 -1 -2;1
ovf umul - 8 2 -128 0;1
ovf umul - 8 2 127 -2;0
ovf umul - 8 2 2 4;0
ovf umul - 8 2 P P;P
ovf umul - 8 P 0 P;P
ovf umul - 8 P 1 P;P
ovf umul - 8 P -1 P;P
ovf umul - 8 P -128 P;P
ovf umul - 8 P 127 P;P
ovf umul - 8 P 2 P;P
ovf umul - 8 P P P;P
ovf sadd - 32 0 0 0;0
ovf sadd - 32 0 1 1;0
ovf sadd - 32 0 -1 -1;0
ovf sadd - 32 0 -2147483648 -2147483648;0
ovf sadd - 32 0 2147483647 2147483647;0
ovf sadd - 32 0 2 2;0
ovf sadd - 32 0 P P;P
ovf sadd - 32 1 0 1;0
ovf sadd - 32 1 1 2;0
ovf sadd - 32 1 -1 0;0
ovf sadd - 32 1 -2147483648 -2147483647;0
ovf sadd - 32 1 2147483647 -2147483648;1
ovf sadd - 32 1 2 3;0
ovf sadd - 32 1 P P;P
ovf sadd - 32 -1 0 -1;0
ovf sadd - 32 -1 1 0;0
ovf sadd - 32 -1 -1 -2;0
ovf sadd - 32 -1 -2147483648 2147483647;1
ovf sadd - 32 -1 2147483647 2147483646;0
ovf sadd - 32 -1 2 1;0
ovf sadd - 32 -1 P P;P
ovf sadd - 32 -2147483648 0 -2147483648;0
ovf sadd - 32 -2147483648 1 -2147483647;0
ovf sadd - 32 -2147483648 -1 2147483647;1
ovf sadd - 32 -2147483648 -2147483648 0;1
ovf sadd - 32 -2147483648 2147483647 -1;0
ovf sadd - 32 -2147483648 2 -2147483646;0
ovf sadd - 32 -2147483648 P P;P
ovf sadd - 32 2147483647 0 2147483647;0
ovf sadd - 32 2147483647 1 -2147483648;1
ovf sadd - 32 2147483647 -1 2147483646;0
ovf sadd - 32 2147483647 -2147483648 -1;0
ovf sadd - 32 2147483647 2147483647 -2;1
ovf sadd - 32 2147483647 2 -2147483647;1
ovf sadd - 32 2147483647 P P;P
ovf sadd - 32 2 0 2;0
ovf sadd - 32 2 1 3;0
ovf sadd - 32 2 -1 1;0
ovf sadd - 32 2 -2147483648 -2147483646;0
ovf sadd - 32 2 2147483647 -2147483647;1
ovf sadd - 32 2 2 4;0
ovf sadd - 32 2 P P;P
ovf sadd - 32 P 0 P;P
ovf sadd - 32 P 1 P;P
ovf sadd - 32 P -1 P;P
ovf sadd - 32 P -2147483648 P;P
ovf sadd - 32 P 2147483647 P;P
ovf sadd - 32 P 2 P;P
ovf sadd - 32 P P P;P
ovf uadd - 32 0 0 0;0
ovf uadd - 32 0 1 1;0
ovf uadd - 32 0 -1 -1;0
ovf uadd - 32 0 -2147483648 -2147483648;0
ovf uadd - 32 0 2147483647 2147483647;0
ovf uadd - 32 0 2 2;0
ovf uadd - 32 0 P P;P
ovf uadd - 32 1 0 1;0
ovf uadd - 32 1 1 2;0
ovf uadd - 32 1 -1 0;1
ovf uadd - 32 1 -2147483648 -2147483647;0
ovf uadd - 32 1 2147483647 -2147483648;0
ovf uadd - 32 1 2 3;0
ovf uadd - 32 1 P P;P
ovf uadd - 32 -1 0 -1;0
ovf uadd - 32 -1 1 0;1
ovf uadd - 32 -1 -1 -2;1
ovf uadd - 32 -1 -2147483648 2147483647;1
ovf uadd - 32 -1 2147483647 2147483646;1
ovf uadd - 32 -1 2 1;1
ovf uadd - 32 -1 P P;P
ovf uadd - 32 -2147483648 0 -2147483648;0
ovf uadd - 32 -2147483648 1 -2147483647;0
ovf uadd - 32 -2147483648 -1 2147483647;1
ovf uadd - 32 -2147483648 -2147483648 0;1
ovf uadd - 32 -2147483648 2147483647 -1;0
ovf uadd - 32 -2147483648 2 -2147483646;0
ovf uadd - 32 -2147483648 P P;P
ovf uadd - 32 2147483647 0 2147483647;0
ovf uadd - 32 2147483647 1 -2147483648;0
ovf uadd - 32 2147483647 -1 2147483646;1
ovf uadd - 32 2147483647 -2147483648 -1;0
ovf uadd - 32 2147483647 2147483647 -2;0
ovf uadd - 32 2147483647 2 -2147483647;0
ovf uadd - 32 2147483647 P P;P
ovf uadd - 32 2 0 2;0
ovf uadd - 32 2 1 3;0
ovf uadd - 32 2 -1 1;1
ovf uadd - 32 2 -2147483648 -2147483646;0
ovf uadd - 32 2 2147483647 -2147483647;0
ovf uadd - 32 2 2 4;0
ovf uadd - 32 2 P P;P
ovf uadd - 32 P 0 P;P
ovf uadd - 32 P 1 P;P
ovf uadd - 32 P -1 P;P
ovf uadd - 32 P -2147483648 P;P
ovf uadd - 32 P 2147483647 P;P
ovf uadd - 32 P 2 P;P
ovf uadd - 32 P P P;P
ovf ssub - 32 0 0 0;0
ovf ssub - 32 0 1 -1;0
ovf ssub - 32 0 -1 1;0
ovf ssub - 32 0 -2147483648 -2147483648;1
ovf ssub - 32 0 2147483647 -2147483647;0
ovf ssub - 32 0 2 -2;0
ovf ssub - 32 0 P P;P
ovf ssub - 32 1 0 1;0
ovf ssub - 32 1 1 0;0
ovf ssub - 32 1 -1 2;0
ovf ssub - 32 1 -2147483648 -2147483647;1
ovf ssub - 32 1 2147483647 -2147483646;0
ovf ssub - 32 1 2 -1;0
ovf ssub - 32 1 P P;P
ovf ssub - 32 -1 0 -1;0
ovf ssub - 32 -1 1 -2;0
ovf ssub - 32 -1 -1 0;0
ovf ssub - 32 -1 -2147483648 2147483647;0
ovf ssub - 32 -1 2147483647 -2147483648;0
ovf ssub - 32 -1 2 -3;0
ovf ssub - 32 -1 P P;P
ovf ssub - 32 -2147483648 0 -2147483648;0
ovf ssub - 32 -2147483648 1 2147483647;1
ovf ssub - 32 -2147483648 -1 -2147483647;0
ovf ssub - 32 -2147483648 -2147483648 0;0
ovf ssub - 32 -2147483648 2147483647 1;1
ovf ssub - 32 -2147483648 2 2147483646;1
ovf ssub - 32 -2147483648 P P;P
ovf ssub - 32 2147483647 0 2147483647;0
ovf ssub - 32 2147483647 1 2147483646;0
ovf ssub - 32 2147483647 -1 -2147483648;1
ovf ssub - 32 2147483647 -2147483648 -1;1
ovf ssub - 32 2147483647 2147483647 0;0
ovf ssub - 32 2147483647 2 2147483645;0
ovf ssub - 32 2147483647 P P;P
ovf ssub - 32 2 0 2;0
ovf ssub - 32 2 1 1;0
ovf ssub - 32 2 -1 3;0
ovf ssub - 32 2 -2147483648 -2147483646;1
ovf ssub - 32 2 2147483647 -2147483645;0
ovf ssub - 32 2 2 0;0
ovf ssub - 32 2 P P;P
ovf ssub - 32 P 0 P;P
ovf ssub - 32 P 1 P;P
ovf ssub - 32 P -1 P;P
ovf ssub - 32 P -2147483648 P;P
ovf ssub - 32 P 2147483647 P;P
ovf ssub - 32 P 2 P;P
ovf ssub - 32 P P P;P
ovf usub - 32 0 0 0;0
ovf usub - 32 0 1 -1;1
ovf usub - 32 0 -1 1;1
ovf usub - 32 0 -2147483648 -2147483648;1
ovf usub - 32 0 2147483647 -2147483647;1
ovf usub - 32 0 2 -2;1
ovf usub - 32 0 P P;P
ovf usub - 32 1 0 1;0
ovf usub - 32 1 1 0;0
ovf usub - 32 1 -1 2;1
ovf usub - 32 1 -2147483648 -2147483647;1
ovf usub - 32 1 2147483647 -2147483646;1
ovf usub - 32 1 2 -1;1
ovf usub - 32 1 P P;P
ovf usub - 32 -1 0 -1;0
ovf usub - 32 -1 1 -2;0
ovf usub - 32 -1 -1 0;0
ovf usub - 32 -1 -2147483648 2147483647;0
ovf usub - 32 -1 2147483647 -2147483648;0
ovf usub - 32 -1 2 -3;0
ovf usub - 32 -1 P P;P
ovf usub - 32 -2147483648 0 -2147483648;0
ovf usub - 32 -2147483648 1 2147483647;0
ovf usub - 32 -2147483648 -1 -2147483647;1
ovf usub - 32 -2147483648 -2147483648 0;0
ovf usub - 32 -2147483648 2147483647 1;0
ovf usub - 32 -2147483648 2 2147483646;0
ovf usub - 32 -2147483648 P P;P
ovf usub - 32 2147483647 0 2147483647;0
ovf usub - 32 2147483647 1 2147483646;0
ovf usub - 32 2147483647 -1 -2147483648;1
ovf usub - 32 2147483647 -2147483648 -1;1
ovf usub - 32 2147483647 2147483647 0;0
ovf usub - 32 2147483647 2 2147483645;0
ovf usub - 32 2147483647 P P;P
ovf usub - 32 2 0 2;0
ovf usub - 32 2 1 1;0
ovf usub - 32 2 -1 3;1
ovf usub - 32 2 -2147483648 -2147483646;1
ovf usub - 32 2 2147483647 -2147483645;1
ovf usub - 32 2 2 0;0
ovf usub - 32 2 P P;P
ovf usub - 32 P 0 P;P
ovf usub - 32 P 1 P;P
ovf usub - 32 P -1 P;P
ovf usub - 32 P -2147483648 P;P
ovf usub - 32 P 2147483647 P;P
ovf usub - 32 P 2 P;P
ovf usub - 32 P P P;P
ovf smul - 32 0 0 0;0
ovf smul - 32 0 1 0;0
ovf smul - 32 0 -1 0;0
ovf smul - 32 0 -2147483648 0;0
ovf smul - 32 0 2147483647 0;0
ovf smul - 32 0 2 0;0
ovf smul - 32 0 P P;P
ovf smul - 32 1 0 0;0
ovf smul - 32 1 1 1;0
ovf smul - 32 1 -1 -1;0
ovf smul - 32 1 -2147483648 -2147483648;0
ovf smul - 32 1 2147483647 2147483647;0
ovf smul - 32 1 2 2;0
ovf smul - 32 1 P P;P
ovf smul - 32 -1 0 0;0
ovf smul - 32 -1 1 -1;0
ovf smul - 32 -1 -1 1;0
ovf smul - 32 -1 -2147483648 -2147483648;1
ovf smul - 32 -1 2147483647 -2147483647;0
ovf smul - 32 -1 2 -2;0
ovf smul - 32 -1 P P;P
ovf smul - 32 -2147483648 0 0;0
ovf smul - 32 -2147483648 1 -2147483648;0
ovf smul - 32 -2147483648 -1 -2147483648;1
ovf smul - 32 -2147483648 -2147483648 0;1
ovf smul - 32 -2147483648 2147483647 -2147483648;1
ovf smul - 32 -2147483648 2 0;1
ovf smul - 32 -2147483648 P P;P
ovf smul - 32 2147483647 0 0;0
ovf smul - 32 2147483647 1 2147483647;0
ovf smul - 32 2147483647 -1 -2147483647;0
ovf smul - 32 2147483647 -2147483648 -2147483648;1
ovf smul - 32 2147483647 2147483647 1;1
ovf smul - 32 2147483647 2 -2;1
ovf smul - 32 2147483647 P P;P
ovf smul - 32 2 0 0;0
ovf smul - 32 2 1 2;0
ovf smul - 32 2 -1 -2;0
ovf smul - 32 2 -2147483648 0;1
ovf smul - 32 2 2147483647 -2;1
ovf smul - 32 2 2 4;0
ovf smul - 32 2 P P;P
ovf smul - 32 P 0 P;P
ovf smul - 32 P 1 P;P
ovf smul - 32 P -1 P;P
ovf smul - 32 P -2147483648 P;P
ovf smul - 32 P 2147483647 P;P
ovf smul - 32 P 2 P;P
ovf smul - 32 P P P;P
ovf umul - 32 0 0 0;0
ovf umul - 32 0 1 0;0
ovf umul - 32 0 -1 0;0
ovf umul - 32 0 -2147483648 0;0
ovf umul - 32 0 2147483647 0;0
ovf umul - 32 0 2 0;0
ovf umul - 32 0 P P;P
ovf umul - 32 1 0 0;0
ovf umul - 32 1 1 1;0
ovf umul - 32 1 -1 -1;0
ovf umul - 32 1 -2147483648 -2147483648;0
ovf umul - 32 1 2147483647 2147483647;0
ovf umul - 32 1 2 2;0
ovf umul - 32 1 P P;P
ovf umul - 32 -1 0 0;0
ovf umul - 32 -1 1 -1;0
ovf umul - 32 -1 -1 1;1
ovf umul - 32 -1 -2147483648 -2147483648;1
ovf umul - 32 -1 2147483647 -2147483647;1
ovf umul - 32 -1 2 -2;1
ovf umul - 32 -1 P P;P
ovf umul - 32 -2147483648 0 0;0
ovf umul - 32 -2147483648 1 -2147483648;0
ovf umul - 32 -2147483648 -1 -2147483648;1
ovf umul - 32 -2147483648 -2147483648 0;1
ovf umul - 32 -2147483648 2147483647 -2147483648;1
ovf umul - 32 -2147483648 2 0;1
ovf umul - 32 -2147483648 P P;P
ovf umul - 32 2147483647 0 0;0
ovf umul - 32 2147483647 1 2147483647;0
ovf umul - 32 2147483647 -1 -2147483647;1
ovf umul - 32 2147483647 -2147483648 -2147483648;1
ovf umul - 32 2147483647 2147483647 1;1
ovf umul - 32 2147483647 2 -2;0
ovf umul - 32 2147483647 P P;P
ovf umul - 32 2 0 0;0
ovf umul - 32 2 1 2;0
ovf umul - 32 2 -1 -2;1
ovf umul - 32 2 -2147483648 0;1
ovf umul - 32 2 2147483647 -2;0
ovf umul - 32 2 2 4;0
ovf umul - 32 2 P P;P
ovf umul - 32 P 0 P;P
ovf umul - 32 P 1 P;P
ovf umul - 32 P -1 P;P
ovf umul - 32 P -2147483648 P;P
ovf umul - 32 P 2147483647 P;P
ovf umul - 32 P 2 P;P
ovf umul - 32 P P P;P
ovf sadd - 64 0 0 0;0
ovf sadd - 64 0 1 1;0
ovf sadd - 64 0 -1 -1;0
ovf sadd - 64 0 -9223372036854775808 -9223372036854775808;0
ovf sadd - 64 0 9223372036854775807 9223372036854775807;0
ovf sadd - 64 0 2 2;0
ovf sadd - 64 0 P P;P
ovf sadd - 64 1 0 1;0
ovf sadd - 64 1 1 2;0
ovf sadd - 64 1 -1 0;0
ovf sadd - 64 1 -9223372036854775808 -9223372036854775807;0
ovf sadd - 64 1 9223372036854775807 -9223372036854775808;1
ovf sadd - 64 1 2 3;0
ovf sadd - 64 1 P P;P
ovf sadd - 64 -1 0 -1;0
ovf sadd - 64 -1 1 0;0
ovf sadd - 64 -1 -1 -2;0
ovf sadd - 64 -1 -9223372036854775808 9223372036854775807;1
ovf sadd - 64 -1 9223372036854775807 9223372036854775806;0
ovf sadd - 64 -1 2 1;0
ovf sadd - 64 -1 P P;P
ovf sadd - 64 -9223372036854775808 0 -9223372036854775808;0
ovf sadd - 64 -9223372036854775808 1 -9223372036854775807;0
ovf sadd - 64 -9223372036854775808 -1 9223372036854775807;1
ovf sadd - 64 -9223372036854775808 -9223372036854775808 0;1
ovf sadd - 64 -9223372036854775808 9223372036854775807 -1;0
ovf sadd - 64 -9223372036854775808 2 -9223372036854775806;0
ovf sadd - 64 -9223372036854775808 P P;P
ovf sadd - 64 9223372036854775807 0 9223372036854775807;0
ovf sadd - 64 9223372036854775807 1 -9223372036854775808;1
ovf sadd - 64 9223372036854775807 -1 9223372036854775806;0
ovf sadd - 64 9223372036854775807 -9223372036854775808 -1;0
ovf sadd - 64 9223372036854775807 9223372036854775807 -2;1
ovf sadd - 64 9223372036854775807 2 -9223372036854775807;1
ovf sadd - 64 9223372036854775807 P P;P
ovf sadd - 64 2 0 2;0
ovf sadd - 64 2 1 3;0
ovf sadd - 64 2 -1 1;0
ovf sadd - 64 2 -9223372036854775808 -9223372036854775806;0
ovf sadd - 64 2 9223372036854775807 -9223372036854775807;1
ovf sadd - 64 2 2 4;0
ovf sadd - 64 2 P P;P
ovf sadd - 64 P 0 P;P
ovf sadd - 64 P 1 P;P
ovf sadd - 64 P -1 P;P
ovf sadd - 64 P -9223372036854775808 P;P
ovf sadd - 64 P 9223372036854775807 P;P
ovf sadd - 64 P 2 P;P
ovf sadd - 64 P P P;P
ovf uadd - 64 0 0 0;0
ovf uadd - 64 0 1 1;0
ovf uadd - 64 0 -1 -1;0
ovf uadd - 64 0 -9223372036854775808 -9223372036854775808;0
ovf uadd - 64 0 9223372036854775807 9223372036854775807;0
ovf uadd - 64 0 2 2;0
ovf uadd - 64 0 P P;P
ovf uadd - 64 1 0 1;0
ovf uadd - 64 1 1 2;0
ovf uadd - 64 1 -1 0;1
ovf uadd - 64 1 -9223372036854775808 -9223372036854775807;0
ovf uadd - 64 1 9223372036854775807 -9223372036854775808;0
ovf uadd - 64 1 2 3;0
ovf uadd - 64 1 P P;P
ovf uadd - 64 -1 0 -1;0
ovf uadd - 64 -1 1 0;1
ovf uadd - 64 -1 -1 -2;1
ovf uadd - 64 -1 -9223372036854775808 9223372036854775807;1
ovf uadd - 64 -1 9223372036854775807 9223372036854775806;1
ovf uadd - 64 -1 2 1;1
ovf uadd - 64 -1 P P;P
ovf uadd - 64 -9223372036854775808 0 -9223372036854775808;0
ovf uadd - 64 -9223372036854775808 1 -9223372036854775807;0
ovf uadd - 64 -9223372036854775808 -1 9223372036854775807;1
ovf uadd - 64 -9223372036854775808 -9223372036854775808 0;1
ovf uadd - 64 -9223372036854775808 9223372036854775807 -1;0
ovf uadd - 64 -9223372036854775808 2 -9223372036854775806;0
ovf uadd - 64 -9223372036854775808 P P;P
ovf uadd - 64 9223372036854775807 0 9223372036854775807;0
ovf uadd - 64 9223372036854775807 1 -9223372036854775808;0
ovf uadd - 64 9223372036854775807 -1 9223372036854775806;1
"

#guard failures table42 == []

def table43 : String := "
ovf uadd - 64 9223372036854775807 -9223372036854775808 -1;0
ovf uadd - 64 9223372036854775807 9223372036854775807 -2;0
ovf uadd - 64 9223372036854775807 2 -9223372036854775807;0
ovf uadd - 64 9223372036854775807 P P;P
ovf uadd - 64 2 0 2;0
ovf uadd - 64 2 1 3;0
ovf uadd - 64 2 -1 1;1
ovf uadd - 64 2 -9223372036854775808 -9223372036854775806;0
ovf uadd - 64 2 9223372036854775807 -9223372036854775807;0
ovf uadd - 64 2 2 4;0
ovf uadd - 64 2 P P;P
ovf uadd - 64 P 0 P;P
ovf uadd - 64 P 1 P;P
ovf uadd - 64 P -1 P;P
ovf uadd - 64 P -9223372036854775808 P;P
ovf uadd - 64 P 9223372036854775807 P;P
ovf uadd - 64 P 2 P;P
ovf uadd - 64 P P P;P
ovf ssub - 64 0 0 0;0
ovf ssub - 64 0 1 -1;0
ovf ssub - 64 0 -1 1;0
ovf ssub - 64 0 -9223372036854775808 -9223372036854775808;1
ovf ssub - 64 0 9223372036854775807 -9223372036854775807;0
ovf ssub - 64 0 2 -2;0
ovf ssub - 64 0 P P;P
ovf ssub - 64 1 0 1;0
ovf ssub - 64 1 1 0;0
ovf ssub - 64 1 -1 2;0
ovf ssub - 64 1 -9223372036854775808 -9223372036854775807;1
ovf ssub - 64 1 9223372036854775807 -9223372036854775806;0
ovf ssub - 64 1 2 -1;0
ovf ssub - 64 1 P P;P
ovf ssub - 64 -1 0 -1;0
ovf ssub - 64 -1 1 -2;0
ovf ssub - 64 -1 -1 0;0
ovf ssub - 64 -1 -9223372036854775808 9223372036854775807;0
ovf ssub - 64 -1 9223372036854775807 -9223372036854775808;0
ovf ssub - 64 -1 2 -3;0
ovf ssub - 64 -1 P P;P
ovf ssub - 64 -9223372036854775808 0 -9223372036854775808;0
ovf ssub - 64 -9223372036854775808 1 9223372036854775807;1
ovf ssub - 64 -9223372036854775808 -1 -9223372036854775807;0
ovf ssub - 64 -9223372036854775808 -9223372036854775808 0;0
ovf ssub - 64 -9223372036854775808 9223372036854775807 1;1
ovf ssub - 64 -9223372036854775808 2 9223372036854775806;1
ovf ssub - 64 -9223372036854775808 P P;P
ovf ssub - 64 9223372036854775807 0 9223372036854775807;0
ovf ssub - 64 9223372036854775807 1 9223372036854775806;0
ovf ssub - 64 9223372036854775807 -1 -9223372036854775808;1
ovf ssub - 64 9223372036854775807 -9223372036854775808 -1;1
ovf ssub - 64 9223372036854775807 9223372036854775807 0;0
ovf ssub - 64 9223372036854775807 2 9223372036854775805;0
ovf ssub - 64 9223372036854775807 P P;P
ovf ssub - 64 2 0 2;0
ovf ssub - 64 2 1 1;0
ovf ssub - 64 2 -1 3;0
ovf ssub - 64 2 -9223372036854775808 -9223372036854775806;1
ovf ssub - 64 2 9223372036854775807 -9223372036854775805;0
ovf ssub - 64 2 2 0;0
ovf ssub - 64 2 P P;P
ovf ssub - 64 P 0 P;P
ovf ssub - 64 P 1 P;P
ovf ssub - 64 P -1 P;P
ovf ssub - 64 P -9223372036854775808 P;P
ovf ssub - 64 P 9223372036854775807 P;P
ovf ssub - 64 P 2 P;P
ovf ssub - 64 P P P;P
ovf usub - 64 0 0 0;0
ovf usub - 64 0 1 -1;1
ovf usub - 64 0 -1 1;1
ovf usub - 64 0 -9223372036854775808 -9223372036854775808;1
ovf usub - 64 0 9223372036854775807 -9223372036854775807;1
ovf usub - 64 0 2 -2;1
ovf usub - 64 0 P P;P
ovf usub - 64 1 0 1;0
ovf usub - 64 1 1 0;0
ovf usub - 64 1 -1 2;1
ovf usub - 64 1 -9223372036854775808 -9223372036854775807;1
ovf usub - 64 1 9223372036854775807 -9223372036854775806;1
ovf usub - 64 1 2 -1;1
ovf usub - 64 1 P P;P
ovf usub - 64 -1 0 -1;0
ovf usub - 64 -1 1 -2;0
ovf usub - 64 -1 -1 0;0
ovf usub - 64 -1 -9223372036854775808 9223372036854775807;0
ovf usub - 64 -1 9223372036854775807 -9223372036854775808;0
ovf usub - 64 -1 2 -3;0
ovf usub - 64 -1 P P;P
ovf usub - 64 -9223372036854775808 0 -9223372036854775808;0
ovf usub - 64 -9223372036854775808 1 9223372036854775807;0
ovf usub - 64 -9223372036854775808 -1 -9223372036854775807;1
ovf usub - 64 -9223372036854775808 -9223372036854775808 0;0
ovf usub - 64 -9223372036854775808 9223372036854775807 1;0
ovf usub - 64 -9223372036854775808 2 9223372036854775806;0
ovf usub - 64 -9223372036854775808 P P;P
ovf usub - 64 9223372036854775807 0 9223372036854775807;0
ovf usub - 64 9223372036854775807 1 9223372036854775806;0
ovf usub - 64 9223372036854775807 -1 -9223372036854775808;1
ovf usub - 64 9223372036854775807 -9223372036854775808 -1;1
ovf usub - 64 9223372036854775807 9223372036854775807 0;0
ovf usub - 64 9223372036854775807 2 9223372036854775805;0
ovf usub - 64 9223372036854775807 P P;P
ovf usub - 64 2 0 2;0
ovf usub - 64 2 1 1;0
ovf usub - 64 2 -1 3;1
ovf usub - 64 2 -9223372036854775808 -9223372036854775806;1
ovf usub - 64 2 9223372036854775807 -9223372036854775805;1
ovf usub - 64 2 2 0;0
ovf usub - 64 2 P P;P
ovf usub - 64 P 0 P;P
ovf usub - 64 P 1 P;P
ovf usub - 64 P -1 P;P
ovf usub - 64 P -9223372036854775808 P;P
ovf usub - 64 P 9223372036854775807 P;P
ovf usub - 64 P 2 P;P
ovf usub - 64 P P P;P
ovf smul - 64 0 0 0;0
ovf smul - 64 0 1 0;0
ovf smul - 64 0 -1 0;0
ovf smul - 64 0 -9223372036854775808 0;0
ovf smul - 64 0 9223372036854775807 0;0
ovf smul - 64 0 2 0;0
ovf smul - 64 0 P P;P
ovf smul - 64 1 0 0;0
ovf smul - 64 1 1 1;0
ovf smul - 64 1 -1 -1;0
ovf smul - 64 1 -9223372036854775808 -9223372036854775808;0
ovf smul - 64 1 9223372036854775807 9223372036854775807;0
ovf smul - 64 1 2 2;0
ovf smul - 64 1 P P;P
ovf smul - 64 -1 0 0;0
ovf smul - 64 -1 1 -1;0
ovf smul - 64 -1 -1 1;0
ovf smul - 64 -1 -9223372036854775808 -9223372036854775808;1
ovf smul - 64 -1 9223372036854775807 -9223372036854775807;0
ovf smul - 64 -1 2 -2;0
ovf smul - 64 -1 P P;P
ovf smul - 64 -9223372036854775808 0 0;0
ovf smul - 64 -9223372036854775808 1 -9223372036854775808;0
ovf smul - 64 -9223372036854775808 -1 -9223372036854775808;1
ovf smul - 64 -9223372036854775808 -9223372036854775808 0;1
ovf smul - 64 -9223372036854775808 9223372036854775807 -9223372036854775808;1
ovf smul - 64 -9223372036854775808 2 0;1
ovf smul - 64 -9223372036854775808 P P;P
ovf smul - 64 9223372036854775807 0 0;0
ovf smul - 64 9223372036854775807 1 9223372036854775807;0
ovf smul - 64 9223372036854775807 -1 -9223372036854775807;0
ovf smul - 64 9223372036854775807 -9223372036854775808 -9223372036854775808;1
ovf smul - 64 9223372036854775807 9223372036854775807 1;1
ovf smul - 64 9223372036854775807 2 -2;1
ovf smul - 64 9223372036854775807 P P;P
ovf smul - 64 2 0 0;0
ovf smul - 64 2 1 2;0
ovf smul - 64 2 -1 -2;0
ovf smul - 64 2 -9223372036854775808 0;1
ovf smul - 64 2 9223372036854775807 -2;1
ovf smul - 64 2 2 4;0
ovf smul - 64 2 P P;P
ovf smul - 64 P 0 P;P
ovf smul - 64 P 1 P;P
ovf smul - 64 P -1 P;P
ovf smul - 64 P -9223372036854775808 P;P
ovf smul - 64 P 9223372036854775807 P;P
ovf smul - 64 P 2 P;P
ovf smul - 64 P P P;P
ovf umul - 64 0 0 0;0
ovf umul - 64 0 1 0;0
ovf umul - 64 0 -1 0;0
ovf umul - 64 0 -9223372036854775808 0;0
ovf umul - 64 0 9223372036854775807 0;0
ovf umul - 64 0 2 0;0
ovf umul - 64 0 P P;P
ovf umul - 64 1 0 0;0
ovf umul - 64 1 1 1;0
ovf umul - 64 1 -1 -1;0
ovf umul - 64 1 -9223372036854775808 -9223372036854775808;0
ovf umul - 64 1 9223372036854775807 9223372036854775807;0
ovf umul - 64 1 2 2;0
ovf umul - 64 1 P P;P
ovf umul - 64 -1 0 0;0
ovf umul - 64 -1 1 -1;0
ovf umul - 64 -1 -1 1;1
ovf umul - 64 -1 -9223372036854775808 -9223372036854775808;1
ovf umul - 64 -1 9223372036854775807 -9223372036854775807;1
ovf umul - 64 -1 2 -2;1
ovf umul - 64 -1 P P;P
ovf umul - 64 -9223372036854775808 0 0;0
ovf umul - 64 -9223372036854775808 1 -9223372036854775808;0
ovf umul - 64 -9223372036854775808 -1 -9223372036854775808;1
ovf umul - 64 -9223372036854775808 -9223372036854775808 0;1
ovf umul - 64 -9223372036854775808 9223372036854775807 -9223372036854775808;1
ovf umul - 64 -9223372036854775808 2 0;1
ovf umul - 64 -9223372036854775808 P P;P
ovf umul - 64 9223372036854775807 0 0;0
ovf umul - 64 9223372036854775807 1 9223372036854775807;0
ovf umul - 64 9223372036854775807 -1 -9223372036854775807;1
ovf umul - 64 9223372036854775807 -9223372036854775808 -9223372036854775808;1
ovf umul - 64 9223372036854775807 9223372036854775807 1;1
ovf umul - 64 9223372036854775807 2 -2;0
ovf umul - 64 9223372036854775807 P P;P
ovf umul - 64 2 0 0;0
ovf umul - 64 2 1 2;0
ovf umul - 64 2 -1 -2;1
ovf umul - 64 2 -9223372036854775808 0;1
ovf umul - 64 2 9223372036854775807 -2;0
ovf umul - 64 2 2 4;0
ovf umul - 64 2 P P;P
ovf umul - 64 P 0 P;P
ovf umul - 64 P 1 P;P
ovf umul - 64 P -1 P;P
ovf umul - 64 P -9223372036854775808 P;P
ovf umul - 64 P 9223372036854775807 P;P
ovf umul - 64 P 2 P;P
ovf umul - 64 P P P;P
vbin add - 8 -128;-1 8;-2 -120;-3
vbin add - 8 0;-2 2;2 2;0
vbin add - 8 -128;127;8;2 2;0;-128;2 -126;127;-120;4
vbin add - 8 -128;8;-1;-2 -2;127;-128;P 126;-121;127;P
vbin add - 8 -2;2;127;1 2;2;-1;-2 0;4;126;-1
vbin add - 8 127;8;2;8 2;-128;0;-1 -127;-120;2;7
vbin add - 8 -1;-128 8;-128 7;0
vbin add - 8 -2;-2 1;-2 -1;-4
vbin add - 8 P;0;P;-128 1;8;-1;-2 P;8;P;126
vbin add - 8 0;127 127;1 127;-128
vbin add - 8 1;127;127;8 1;-2;1;127 2;125;-128;-121
vbin add - 8 127;P 2;1 -127;P
vbin add nsw 8 0;0;P;0 1;2;-1;8 1;2;P;8
vbin add nsw 8 -2;8;0;-128 1;8;127;P -1;16;127;P
vbin add nsw 8 8;-2;-1;2 127;-2;8;-2 P;-4;7;0
vbin add nsw 8 P;8;1;-1 2;2;1;0 P;10;2;-1
vbin add nsw 8 2;2;-128;127 127;P;127;P P;P;-1;P
vbin add nsw 8 -1;2;2;-2 P;-2;8;-128 P;0;10;P
vbin add nsw 8 -2;2;-1;127 8;1;-128;-2 6;3;P;125
vbin add nsw 8 P;-2;-1;8 127;8;2;-128 P;6;1;-120
vbin add nsw 8 -128;-128;-1;127 2;-1;-1;2 -126;P;-2;P
vbin add nsw 8 8;P;127;-2 1;P;1;P 9;P;P;P
vbin add nsw 8 1;8;8;P -1;-1;-2;0 0;7;6;P
vbin add nsw 8 0;-1 8;-128 8;P
vbin add nuw 8 0;-128;2;127 -1;0;P;0 -1;-128;P;127
vbin add nuw 8 -128;0 1;2 -127;2
vbin add nuw 8 -1;1;1;-2 -2;2;8;-2 P;3;9;P
vbin add nuw 8 2;8 -128;8 -126;16
vbin add nuw 8 -2;8;1;-1 0;-128;1;0 -2;-120;2;-1
vbin add nuw 8 2;0 0;-1 2;-1
vbin add nuw 8 -128;-2;0;-1 2;P;127;P -126;P;127;P
vbin add nuw 8 1;8;2;-128 8;127;1;-128 9;-121;3;P
vbin add nuw 8 P;2;8;-1 -2;8;P;-128 P;10;P;P
vbin add nuw 8 P;1 -128;8 P;9
vbin add nuw 8 -128;127 1;2 -127;-127
vbin add nuw 8 2;127;-128;-1 P;127;P;-1 P;-2;P;P
vbin add nuw,nsw 8 0;2 8;0 8;2
vbin add nuw,nsw 8 8;-2 -1;8 P;P
vbin add nuw,nsw 8 -128;P P;-128 P;P
vbin add nuw,nsw 8 -2;P;1;8 0;2;8;8 -2;P;9;16
vbin add nuw,nsw 8 1;2 8;-1 9;P
vbin add nuw,nsw 8 2;-1;0;1 0;-2;2;-1 2;P;2;P
vbin add nuw,nsw 8 -128;0;8;-2 8;-128;2;P -120;-128;10;P
vbin add nuw,nsw 8 P;127 2;2 P;P
vbin add nuw,nsw 8 127;8 P;-1 P;P
vbin add nuw,nsw 8 -1;-2 -1;127 P;P
vbin add nuw,nsw 8 127;2 1;0 P;2
vbin add nuw,nsw 8 127;1 -1;8 P;9
vbin sub - 8 2;0 1;-2 1;2
vbin sub - 8 1;2;-128;8 -1;127;1;8 2;-125;127;0
vbin sub - 8 8;2;8;127 -128;127;P;127 -120;-125;P;0
vbin sub - 8 1;8 -2;-2 3;10
vbin sub - 8 1;0;0;127 -128;2;127;2 -127;-2;-127;125
vbin sub - 8 127;-2 0;-2 127;0
vbin sub - 8 -2;P 2;-128 -4;P
vbin sub - 8 -2;-128 8;127 -10;1
vbin sub - 8 -128;0 8;-128 120;-128
vbin sub - 8 0;2;2;-2 -2;-128;P;P 2;-126;P;P
vbin sub - 8 P;1 0;P P;P
vbin sub - 8 8;P;-2;-2 0;1;2;127 8;P;-4;127
vbin sub nsw 8 0;P;1;-128 -128;2;127;1 P;P;-126;P
vbin sub nsw 8 8;1;-2;-1 1;P;2;2 7;P;-4;-3
vbin sub nsw 8 -1;1;-2;2 -2;0;P;0 1;1;P;2
vbin sub nsw 8 2;127 -1;8 3;119
vbin sub nsw 8 8;8;1;1 2;-2;1;2 6;10;0;-1
vbin sub nsw 8 2;-128 8;127 -6;P
vbin sub nsw 8 127;-128 -1;0 P;-128
vbin sub nsw 8 8;1;1;127 127;-1;0;2 -119;2;1;125
vbin sub nsw 8 2;2 -2;P 4;P
vbin sub nsw 8 8;2 127;-1 -119;3
vbin sub nsw 8 8;-2;1;127 2;P;P;-1 6;P;P;P
vbin sub nsw 8 1;2 2;-2 -1;4
vbin sub nuw 8 P;-128;0;-2 127;-128;P;127 P;0;P;127
vbin sub nuw 8 -1;0;-128;-1 1;1;8;-2 -2;P;120;1
vbin sub nuw 8 P;-128 -2;-2 P;P
vbin sub nuw 8 -128;0;-128;-1 1;8;P;8 127;P;P;-9
vbin sub nuw 8 1;P 1;1 0;P
vbin sub nuw 8 P;-1;0;-1 2;P;-2;-128 P;P;P;127
vbin sub nuw 8 8;-128;2;0 -1;-2;8;-1 P;P;P;P
vbin sub nuw 8 8;-1 127;-2 P;1
vbin sub nuw 8 2;127 127;1 P;126
vbin sub nuw 8 2;-128;8;127 1;P;2;-2 1;P;6;P
vbin sub nuw 8 -1;-1;-2;-2 -1;P;-2;0 0;P;0;-2
vbin sub nuw 8 8;-128;127;127 0;2;127;127 8;126;0;0
vbin sub nuw,nsw 8 2;0 8;127 P;P
vbin sub nuw,nsw 8 1;-2 -2;-1 P;P
vbin sub nuw,nsw 8 -1;-2;-2;-128 8;127;-1;-1 -9;P;P;P
vbin sub nuw,nsw 8 -128;1 -1;1 P;0
vbin sub nuw,nsw 8 127;127 -1;1 P;126
vbin sub nuw,nsw 8 2;2;-2;1 2;127;-128;-1 0;P;126;P
vbin sub nuw,nsw 8 8;0;8;8 2;1;2;-2 6;P;6;P
vbin sub nuw,nsw 8 -2;-128 -1;-128 P;0
vbin sub nuw,nsw 8 8;127;1;-128 -128;1;8;-1 P;126;P;P
vbin sub nuw,nsw 8 -1;-1 127;0 -128;-1
vbin sub nuw,nsw 8 2;-1;0;0 -128;1;-128;-2 P;-2;P;P
vbin sub nuw,nsw 8 127;1;2;-128 P;1;0;-2 P;0;2;P
vbin mul - 8 0;-1;P;P -1;-1;P;0 0;1;P;P
vbin mul - 8 0;-128;-1;1 -128;-128;2;127 0;0;-2;127
vbin mul - 8 -128;0;127;127 127;8;0;127 -128;0;0;1
vbin mul - 8 8;1 -128;2 0;2
vbin mul - 8 -2;127;1;0 8;0;-128;-128 -16;0;-128;0
vbin mul - 8 P;-1 -2;0 P;0
vbin mul - 8 1;1;-1;8 0;2;1;-1 0;2;-1;-8
vbin mul - 8 0;-1 0;-128 0;-128
vbin mul - 8 8;2 -2;0 -16;0
vbin mul - 8 127;-2;0;8 1;2;1;8 127;-4;0;64
vbin mul - 8 0;8;127;-1 2;1;-2;P 0;8;2;P
vbin mul - 8 8;-1 2;-2 16;2
vbin mul nsw 8 -2;2 P;0 P;0
vbin mul nsw 8 P;127 8;P P;P
vbin mul nsw 8 P;-2;-128;1 8;0;127;P P;0;P;P
vbin mul nsw 8 -1;-1;0;8 0;0;2;8 0;0;0;64
vbin mul nsw 8 0;127;8;-128 -1;127;P;-2 0;P;P;P
vbin mul nsw 8 127;-128;0;P 2;1;127;P P;-128;0;P
vbin mul nsw 8 P;2 -2;127 P;P
vbin mul nsw 8 127;8;0;-1 -2;-1;P;P P;-8;P;P
vbin mul nsw 8 -2;-128;-1;P 8;127;-1;0 -16;P;1;P
vbin mul nsw 8 0;8 P;-128 P;P
vbin mul nsw 8 1;P 1;-128 1;P
vbin mul nsw 8 -128;-128;-2;-128 P;0;127;-1 P;0;P;P
vbin mul nuw 8 P;-1 -2;2 P;P
vbin mul nuw 8 0;0;127;127 -128;-128;1;1 0;0;127;127
vbin mul nuw 8 0;2;-128;-128 -128;1;-2;0 0;2;P;0
vbin mul nuw 8 1;8 1;2 1;16
vbin mul nuw 8 0;127 P;127 P;P
vbin mul nuw 8 0;-1;-1;8 0;0;127;-2 0;0;P;P
vbin mul nuw 8 -128;127 1;2 -128;-2
vbin mul nuw 8 -1;-2 -1;8 P;P
vbin mul nuw 8 127;127;-1;2 -1;-1;-1;-2 P;P;P;P
vbin mul nuw 8 -1;127;2;8 127;P;-128;P P;P;P;P
vbin mul nuw 8 -2;-2;P;-2 127;-1;-1;P P;P;P;P
vbin mul nuw 8 P;-128 2;-2 P;P
vbin mul nuw,nsw 8 -1;1;8;8 127;1;-128;1 P;1;P;8
vbin mul nuw,nsw 8 -2;1 -1;-2 P;-2
vbin mul nuw,nsw 8 1;1 2;-128 2;-128
vbin mul nuw,nsw 8 0;2;0;-2 P;-1;8;-128 P;P;0;P
vbin mul nuw,nsw 8 1;-128 -1;-128 -1;P
vbin mul nuw,nsw 8 P;1;8;127 0;-1;2;8 P;-1;16;P
vbin mul nuw,nsw 8 -128;2;-128;P 0;P;-1;-1 0;P;P;P
vbin mul nuw,nsw 8 8;P;127;0 -128;2;127;2 P;P;P;0
vbin mul nuw,nsw 8 -2;127;127;1 1;8;2;P -2;P;P;P
vbin mul nuw,nsw 8 -128;0;P;1 -1;2;2;-1 P;0;P;-1
vbin mul nuw,nsw 8 -1;P;127;-2 -1;1;127;-128 P;P;P;P
vbin mul nuw,nsw 8 2;8 127;P P;P
vbin udiv - 8 -2;127 -2;1 1;127
vbin udiv - 8 -1;2;P;-128 1;2;2;1 -1;1;P;-128
vbin udiv - 8 -128;-128;1;P -2;1;127;-1 0;-128;0;P
vbin udiv - 8 127;P;-1;P P;8;P;1 ub
vbin udiv - 8 127;-1 -128;-2 0;1
vbin udiv - 8 -2;0 1;-1 -2;0
vbin udiv - 8 127;0;-2;-1 1;-2;-2;0 ub
vbin udiv - 8 2;0 127;1 0;0
vbin udiv - 8 -128;-2;-128;-2 127;1;-2;2 1;-2;0;127
vbin udiv - 8 -2;-128;8;-128 -128;-2;127;-128 1;0;0;1
vbin udiv - 8 -128;127 127;0 ub
vbin udiv - 8 P;-2;-128;-2 0;P;2;8 ub
vbin udiv exact 8 8;2;8;127 8;1;-2;-1 1;2;P;P
vbin udiv exact 8 8;-128 127;1 P;-128
vbin udiv exact 8 1;2 2;P ub
vbin udiv exact 8 -2;2;-128;127 -128;1;0;P ub
vbin udiv exact 8 -1;-2 2;-2 P;1
vbin udiv exact 8 -2;-1 1;1 -2;-1
vbin udiv exact 8 1;127 1;0 ub
vbin udiv exact 8 2;8;127;-128 -2;-2;2;-2 P;P;P;P
vbin udiv exact 8 1;-2;8;P 8;0;-1;1 ub
vbin udiv exact 8 -128;-128;2;2 0;2;127;2 ub
vbin udiv exact 8 -2;-2 P;P ub
vbin udiv exact 8 0;127;8;-128 8;0;-128;-128 ub
vbin sdiv - 8 8;0 8;0 ub
vbin sdiv - 8 127;-2 0;2 ub
vbin sdiv - 8 -2;2 0;127 ub
vbin sdiv - 8 0;127 8;-2 0;-63
vbin sdiv - 8 127;-1;1;8 8;2;1;-128 15;0;1;0
vbin sdiv - 8 0;-128 8;0 ub
vbin sdiv - 8 -1;-2 0;P ub
vbin sdiv - 8 1;0 0;2 ub
vbin sdiv - 8 P;-1;0;0 2;2;2;1 P;0;0;0
vbin sdiv - 8 P;1 P;1 ub
vbin sdiv - 8 8;8 1;127 8;0
vbin sdiv - 8 1;-2;2;8 -1;1;P;127 ub
vbin sdiv exact 8 P;0;-2;-2 -128;1;1;127 P;0;-2;P
vbin sdiv exact 8 0;0 P;127 ub
vbin sdiv exact 8 P;-128;127;2 P;-1;127;8 ub
vbin sdiv exact 8 8;8 -1;1 -8;8
vbin sdiv exact 8 127;8;2;2 1;1;P;-2 ub
vbin sdiv exact 8 P;P 2;P ub
"

#guard failures table43 == []

def table44 : String := "
vbin sdiv exact 8 2;127;-2;0 P;2;0;2 ub
vbin sdiv exact 8 8;-2 -1;P ub
vbin sdiv exact 8 P;127;1;1 2;-1;-2;-2 P;-127;P;P
vbin sdiv exact 8 127;-128 2;2 P;-64
vbin sdiv exact 8 1;-128;P;1 0;8;P;8 ub
vbin sdiv exact 8 127;1;8;-2 127;127;-1;-2 1;P;-8;1
vbin urem - 8 1;8;2;-2 0;2;-128;P ub
vbin urem - 8 P;127 -1;2 P;1
vbin urem - 8 -1;P;-1;2 -128;2;0;-128 ub
vbin urem - 8 -2;-128 -1;-1 -2;-128
vbin urem - 8 -2;127;127;-128 1;-128;-1;P ub
vbin urem - 8 -2;1;1;8 -128;8;-128;-1 126;1;1;8
vbin urem - 8 P;-128;-128;2 -1;1;0;-128 ub
vbin urem - 8 -1;127;127;-1 P;127;-128;1 ub
vbin urem - 8 1;-128 8;1 1;0
vbin urem - 8 2;2;8;1 -128;0;8;8 ub
vbin urem - 8 P;-1 2;2 P;1
vbin urem - 8 -2;P;2;-1 2;2;1;2 0;P;0;1
vbin srem - 8 -128;-128;0;P -2;8;8;127 0;0;0;P
vbin srem - 8 127;-1;2;0 127;P;P;1 ub
vbin srem - 8 8;-1;2;127 0;-128;2;2 ub
vbin srem - 8 -128;-1 -128;-1 0;0
vbin srem - 8 1;-2;-1;127 -1;-1;-2;P ub
vbin srem - 8 127;-128 0;P ub
vbin srem - 8 8;-1 -2;-2 0;-1
vbin srem - 8 -2;127 1;-128 0;127
vbin srem - 8 2;2;P;-1 8;0;P;P ub
vbin srem - 8 P;1;-128;127 -2;1;P;-128 ub
vbin srem - 8 -2;P -1;-1 ub
vbin srem - 8 0;127 P;-1 ub
vbin shl - 8 P;8 2;0 P;8
vbin shl - 8 8;8 0;-2 8;P
vbin shl - 8 127;8;P;-2 1;0;-2;0 -2;8;P;-2
vbin shl - 8 127;1;8;P 127;8;P;0 P;P;P;P
vbin shl - 8 1;1;-2;-2 -1;-128;0;-2 P;P;-2;P
vbin shl - 8 2;-1;1;8 1;127;-128;-2 4;P;P;P
vbin shl - 8 2;2;-1;127 2;8;0;-1 8;P;-1;P
vbin shl - 8 -2;127;-2;P 8;0;-128;P P;127;P;P
vbin shl - 8 1;1 P;-2 P;P
vbin shl - 8 1;-128;127;-128 P;0;2;-1 P;-128;-4;P
vbin shl - 8 P;-1 -1;0 P;-1
vbin shl - 8 P;-1 0;2 P;-4
vbin shl nsw 8 127;1;2;127 2;-128;127;127 P;P;P;P
vbin shl nsw 8 1;8;0;0 127;1;-1;8 P;16;P;P
vbin shl nsw 8 -128;8 2;1 P;16
vbin shl nsw 8 1;0;127;1 127;1;1;0 P;0;P;1
vbin shl nsw 8 P;2;127;-2 2;-128;P;8 P;P;P;P
vbin shl nsw 8 1;2 -1;2 P;8
vbin shl nsw 8 8;0 -1;0 P;0
vbin shl nsw 8 0;-128;-1;8 -1;-1;1;0 P;P;-2;8
vbin shl nsw 8 8;-128 -128;-128 P;P
vbin shl nsw 8 8;-1 1;-2 16;P
vbin shl nsw 8 -2;-1;-1;0 8;2;-2;8 P;-4;P;P
vbin shl nsw 8 P;2;-128;P -1;P;-1;127 P;P;P;P
vbin shl nuw 8 -128;P -2;-2 P;P
vbin shl nuw 8 2;127 -128;-2 P;P
vbin shl nuw 8 2;P 0;0 2;P
vbin shl nuw 8 127;P;1;127 8;P;2;0 P;P;4;127
vbin shl nuw 8 P;127;8;-1 8;8;-128;8 P;P;P;P
vbin shl nuw 8 1;-1 -2;0 P;-1
vbin shl nuw 8 2;-1;127;127 127;127;127;-128 P;P;P;P
vbin shl nuw 8 -2;P;0;8 0;8;-128;P -2;P;P;P
vbin shl nuw 8 -1;1;-2;2 1;-2;P;-128 P;P;P;P
vbin shl nuw 8 -1;-2 1;1 P;P
vbin shl nuw 8 0;-128 P;-128 P;P
vbin shl nuw 8 P;2;2;-128 -2;127;2;P P;P;8;P
vbin shl nuw,nsw 8 P;8;8;-2 P;0;-2;-128 P;8;P;P
vbin shl nuw,nsw 8 2;-128 2;1 8;P
vbin shl nuw,nsw 8 -2;1;-128;-2 1;2;1;1 P;4;P;P
vbin shl nuw,nsw 8 1;127 0;1 1;P
vbin shl nuw,nsw 8 0;0;P;8 1;127;0;-1 0;P;P;P
vbin shl nuw,nsw 8 -128;127;-2;127 P;-1;-2;8 P;P;P;P
vbin shl nuw,nsw 8 -1;1 127;-128 P;P
vbin shl nuw,nsw 8 P;0;-128;-128 -1;-128;-2;-2 P;P;P;P
vbin shl nuw,nsw 8 1;-1;127;1 8;-1;0;2 P;P;127;4
vbin shl nuw,nsw 8 127;-2;8;0 127;127;0;1 P;P;8;0
vbin shl nuw,nsw 8 0;P;127;P 8;2;P;1 P;P;P;P
vbin shl nuw,nsw 8 P;2 1;-2 P;P
vbin lshr - 8 1;P -1;8 P;P
vbin lshr - 8 2;-128;0;-128 0;0;127;0 2;-128;P;-128
vbin lshr - 8 127;127 -128;-128 P;P
vbin lshr - 8 2;127;P;1 0;8;-2;0 2;P;P;1
vbin lshr - 8 1;0;2;1 P;P;0;0 P;P;2;1
vbin lshr - 8 P;127 8;P P;P
vbin lshr - 8 -1;2;-2;8 -1;127;0;-2 P;P;-2;P
vbin lshr - 8 127;8;8;-128 0;P;1;2 127;P;4;32
vbin lshr - 8 -2;-128;2;-1 0;8;127;127 -2;P;P;P
vbin lshr - 8 -128;-1 0;1 -128;127
vbin lshr - 8 8;1 P;-1 P;P
vbin lshr - 8 P;P P;0 P;P
vbin lshr exact 8 -128;1;-2;0 1;0;P;P 64;1;P;P
vbin lshr exact 8 0;8 1;127 0;P
vbin lshr exact 8 1;-1;127;-128 -2;1;1;127 P;P;P;P
vbin lshr exact 8 -2;P -2;0 P;P
vbin lshr exact 8 127;8;-2;P P;2;-2;-128 P;2;P;P
vbin lshr exact 8 8;0;-2;-1 P;2;-128;-1 P;0;P;P
vbin lshr exact 8 P;-1;8;1 -1;-128;0;2 P;P;8;P
vbin lshr exact 8 1;P 0;8 1;P
vbin lshr exact 8 -1;-2;2;-128 -1;2;2;P P;P;P;P
vbin lshr exact 8 127;-1;-2;2 1;1;8;-1 P;P;P;P
vbin lshr exact 8 -2;-1 -2;-2 P;P
vbin lshr exact 8 P;-128 0;1 P;64
vbin ashr - 8 8;P;2;P 127;-2;0;-128 P;P;2;P
vbin ashr - 8 -128;P -128;-128 P;P
vbin ashr - 8 P;P;127;-128 0;8;8;0 P;P;P;-128
vbin ashr - 8 2;8 -2;8 P;P
vbin ashr - 8 -2;-1 P;8 P;P
vbin ashr - 8 1;127;1;8 0;-2;1;127 1;P;0;P
vbin ashr - 8 -2;-1 127;127 P;P
vbin ashr - 8 2;8 1;2 1;2
vbin ashr - 8 1;1;8;127 0;0;-1;-1 1;1;P;P
vbin ashr - 8 8;P;127;2 2;1;-128;-1 2;P;P;P
vbin ashr - 8 8;1;2;-128 -1;P;-128;2 P;P;P;-32
vbin ashr - 8 0;127 0;-128 0;P
vbin ashr exact 8 -2;1 1;2 -1;P
vbin ashr exact 8 8;0;-1;127 2;127;1;P 2;P;P;P
vbin ashr exact 8 8;2;P;-1 2;P;1;0 2;P;P;-1
vbin ashr exact 8 -2;1 0;1 -2;P
vbin ashr exact 8 -1;0;127;1 8;-2;127;127 P;P;P;P
vbin ashr exact 8 -2;127 1;1 -1;P
vbin ashr exact 8 P;-128;-128;127 -2;8;-128;8 P;P;P;P
vbin ashr exact 8 P;2 -2;-128 P;P
vbin ashr exact 8 2;-1 -1;-128 P;P
vbin ashr exact 8 2;8;0;1 127;127;-1;8 P;P;P;P
vbin ashr exact 8 2;2 P;127 P;P
vbin ashr exact 8 -128;8 1;8 -64;P
vbin and - 8 2;-2 8;-2 0;-2
vbin and - 8 P;8;1;-1 8;8;2;-2 P;8;0;-2
vbin and - 8 2;-2 8;1 0;0
vbin and - 8 0;127 2;-1 0;127
vbin and - 8 -2;2 -1;8 -2;0
vbin and - 8 127;P;2;2 -128;-128;-1;1 0;P;2;0
vbin and - 8 0;0 -2;127 0;0
vbin and - 8 2;-128 0;1 0;0
vbin and - 8 8;127 1;8 0;8
vbin and - 8 2;0;-2;0 -1;-128;-2;8 2;0;-2;0
vbin and - 8 127;2;-1;-1 -1;-2;127;127 127;2;127;127
vbin and - 8 1;1;-2;-1 0;2;0;2 0;0;0;2
vbin or - 8 127;1;8;0 2;8;P;8 127;9;P;8
vbin or - 8 2;-128;-2;8 -2;-2;-2;P -2;-2;-2;P
vbin or - 8 1;-1;-2;127 P;P;2;8 P;P;-2;127
vbin or - 8 P;127 1;2 P;127
vbin or - 8 -128;P 1;127 -127;P
vbin or - 8 0;-1 -128;0 -128;-1
vbin or - 8 2;0 -128;127 -126;127
vbin or - 8 -2;-128;P;-1 8;8;-1;-128 -2;-120;P;-1
vbin or - 8 1;127 127;-2 127;-1
vbin or - 8 -1;1;2;127 -2;8;P;P -1;9;P;P
vbin or - 8 -1;1 1;-2 -1;-1
vbin or - 8 2;-2 -1;2 -1;-2
vbin or disjoint 8 -128;2 1;127 -127;P
vbin or disjoint 8 8;P -2;1 P;P
vbin or disjoint 8 127;127;1;127 -1;-128;127;127 P;-1;P;P
vbin or disjoint 8 -1;1;8;-128 127;-128;-2;P P;-127;P;P
vbin or disjoint 8 -128;-1;P;-128 1;0;2;8 -127;-1;P;-120
vbin or disjoint 8 127;0;127;-1 P;8;P;0 P;8;P;-1
vbin or disjoint 8 1;1 8;8 9;9
vbin or disjoint 8 127;-1;-2;-128 -128;-128;127;-2 -1;P;P;P
vbin or disjoint 8 -128;2;0;8 8;-1;-1;P -120;P;-1;P
vbin or disjoint 8 -2;8;-1;0 8;0;-128;P P;8;P;P
vbin or disjoint 8 -2;-1;-128;127 -2;8;-128;-2 P;P;P;P
vbin or disjoint 8 1;1;8;-128 -2;1;0;8 -1;P;8;-120
vbin xor - 8 P;8 8;1 P;9
vbin xor - 8 127;0 -1;1 -128;1
vbin xor - 8 -128;0;1;0 -128;2;P;8 0;2;P;8
vbin xor - 8 -1;-1 8;P -9;P
vbin xor - 8 P;-2;-128;-1 1;2;2;0 P;-4;-126;-1
vbin xor - 8 8;127 1;-128 9;-1
vbin xor - 8 -2;-2 -1;2 1;-4
vbin xor - 8 2;-2;-128;2 2;P;2;127 0;P;-126;125
vbin xor - 8 2;-1 2;0 0;-1
vbin xor - 8 8;2 P;0 P;2
vbin xor - 8 -128;1;P;127 -2;-2;2;2 126;-1;P;125
vbin xor - 8 P;-2 -1;-2 P;0
vicmp eq - 8 -1;-2;P;127 -128;2;127;P 0;0;P;P
vicmp eq - 8 2;2;1;-128 -1;-128;0;-128 0;0;0;1
vicmp eq - 8 -128;-2;1;-1 2;127;1;8 0;0;1;0
vicmp eq - 8 -1;127;8;127 1;-1;127;2 0;0;0;0
vicmp ne samesign 8 -1;P;2;P -2;1;8;-128 1;P;1;P
vicmp ne samesign 8 2;0;2;0 8;P;-128;127 1;P;P;1
vicmp ne samesign 8 2;0;127;P P;1;0;P P;1;1;P
vicmp ne samesign 8 8;-128;-1;-2 -2;0;-2;8 P;P;1;P
vicmp ugt samesign 8 2;-1;8;2 8;-1;0;-1 0;0;1;P
vicmp ugt samesign 8 P;2;-128;-1 -1;-1;8;-2 P;P;P;1
vicmp ugt samesign 8 1;0;2;1 P;-2;127;-128 P;P;0;P
vicmp ugt samesign 8 -128;127;2;-2 8;0;-2;127 P;1;P;P
vicmp uge - 8 1;P;1;2 1;-1;2;-1 1;P;0;0
vicmp uge samesign 8 1;0;P;127 0;-1;-1;-2 1;P;P;P
vicmp uge - 8 8;0;127;0 -1;P;-128;127 0;P;0;0
vicmp uge - 8 -1;-1;-2;-1 127;P;0;-128 1;P;1;1
vicmp ult - 8 0;-128;-128;-128 P;2;2;P P;0;0;P
vicmp ult samesign 8 -2;2;0;127 -128;1;1;8 0;0;1;0
vicmp ult samesign 8 -128;-128;-1;-128 -128;P;2;-128 0;P;P;0
vicmp ult samesign 8 127;8;8;P 1;-128;0;P 0;P;0;P
vicmp ule samesign 8 P;-2;P;-2 -128;127;8;-1 P;P;P;1
vicmp ule - 8 -2;1;-2;-128 -1;8;127;P 1;1;0;P
vicmp ule - 8 -2;-128;-2;2 1;127;127;-2 0;0;0;1
vicmp ule samesign 8 -128;8;1;127 8;2;127;-128 P;0;1;P
vicmp sgt samesign 8 -128;0;-1;P -1;1;1;-1 0;0;P;P
vicmp sgt - 8 1;-128;127;1 1;-128;P;-2 0;0;P;1
vicmp sgt - 8 0;127;P;1 127;0;127;127 0;1;P;0
vicmp sgt - 8 8;127;P;P 0;-1;1;-2 1;1;P;P
vicmp sge samesign 8 127;-2;-128;-1 -128;0;P;-2 P;P;P;1
vicmp sge samesign 8 -1;2;1;1 1;8;-128;1 P;0;P;1
vicmp sge samesign 8 -1;-1;P;2 1;1;2;2 P;P;P;1
vicmp sge - 8 1;-128;8;-1 -128;P;-1;8 1;P;1;0
vicmp slt - 8 2;2;-128;0 127;-2;8;-128 1;0;1;0
vicmp slt - 8 127;-1;P;0 P;0;2;-2 P;1;P;0
vicmp slt samesign 8 1;P;2;-1 P;1;1;8 P;P;0;P
vicmp slt samesign 8 127;-128;-2;8 0;2;2;0 0;P;P;0
vicmp sle - 8 2;-1;-128;-1 127;8;2;2 1;1;1;1
vicmp sle - 8 -2;1;127;0 127;-2;2;8 1;0;0;1
vicmp sle - 8 127;-1;P;1 0;-1;P;2 0;1;P;1
vicmp sle - 8 1;8;P;2 P;-1;P;8 P;0;P;1
vsel - - 8 1;1;0;0 -128;-2;2;P -2;-1;0;0 -128;-2;0;0
vsel - - 8 1;0;0;P 0;0;1;0 1;2;0;127 0;2;0;P
vsel - - 8 P;1;1;0 -128;-1;P;0 8;0;0;2 P;-1;P;2
vsel - - 8 1;1;1;1 127;2;-128;8 0;127;P;-1 127;2;-128;8
vsel - - 8 0;0;1;1 127;0;-128;-128 -2;8;127;2 -2;8;-128;-128
vsel - - 8 0;P;P;0 -2;-128;-2;-1 -128;8;-128;-128 -128;P;P;-128
vsel - - 8 P;1;1;0 0;1;127;-128 -1;1;P;-128 P;1;127;-128
vsel - - 8 0;P;0;0 -1;-1;8;1 0;2;0;1 0;P;0;1
vsel - - 8 P;1;0;0 1;2;1;P -1;-2;-128;-2 P;2;-128;-2
vsel - - 8 0;P;1;0 0;8;P;8 127;P;8;-1 127;P;P;-1
vsel - - 8 0;P;P;P 1;P;P;127 -2;8;-128;P -2;P;P;P
vsel - - 8 0;1;1;P -2;-1;-2;8 2;8;P;-1 2;-1;-2;P
vsel - - 8 1;P;0;1 -1;-128;1;8 P;0;P;-1 -1;P;P;8
vsel - - 8 0;0;P;P -128;0;P;1 -2;-1;2;1 -2;-1;P;P
vsel - - 8 P;0;1;P 127;-1;0;P 127;8;-1;2 P;8;0;P
vsel - - 8 0;1;1;P P;0;0;-128 -2;P;-1;P -2;0;0;P
vsel - - 8 1;P;1;1 0;-128;-2;0 2;1;P;8 0;P;-2;0
vsel - - 8 1;1;0;1 -128;-128;P;2 8;-128;-1;-128 -128;-128;-1;2
vsel - - 8 P;0;1;P 1;8;P;8 -128;0;P;P P;0;P;P
vsel - - 8 0;0;P;1 127;1;P;1 8;2;P;-1 8;2;P;1
vbin add - 32 -1;2147483647 -1;-1 -2;2147483646
vbin add - 32 2147483647;-2147483648 -2;2 2147483645;-2147483646
vbin add - 32 -2147483648;-2;0;2147483647 -2147483648;2147483647;1;2147483647 0;2147483645;1;-2
vbin add - 32 P;2147483647;-1;32 -2;2147483647;-2147483648;P P;-2;2147483647;P
vbin add - 32 1;1 0;2 1;3
vbin add - 32 2147483647;2147483647;2;P -2147483648;2;2147483647;-2 -1;-2147483647;-2147483647;P
vbin add - 32 2147483647;-1 -2147483648;32 -1;31
vbin add - 32 P;-2;1;2147483647 0;2147483647;-2147483648;-2 P;2147483645;-2147483647;2147483645
vbin add - 32 1;-1 1;1 2;0
vbin add - 32 P;0 2;-1 P;-1
vbin add - 32 2147483647;0;-1;0 0;32;2147483647;2 2147483647;32;2147483646;2
vbin add - 32 2;2;2147483647;2147483647 32;32;0;0 34;34;2147483647;2147483647
vbin add nsw 32 2;-1 1;2147483647 3;2147483646
vbin add nsw 32 0;2147483647;-1;1 -2147483648;32;-2147483648;1 -2147483648;P;P;2
vbin add nsw 32 2;-2147483648;0;0 2;-1;-2;P 4;P;-2;P
vbin add nsw 32 -2;2 -2147483648;32 P;34
vbin add nsw 32 2147483647;-2 -1;1 2147483646;-1
vbin add nsw 32 2147483647;32;-2147483648;P 2;-2147483648;32;32 P;-2147483616;-2147483616;P
vbin add nsw 32 P;1 P;-1 P;0
vbin add nsw 32 P;P;32;2 -2;P;32;2 P;P;64;4
vbin add nsw 32 2;-1 0;-2147483648 2;P
vbin add nsw 32 -1;2;-2147483648;P -2;1;-2;0 -3;3;P;P
vbin add nsw 32 -1;1 1;1 0;2
vbin add nsw 32 P;2 2;-2 P;0
vbin add nuw 32 -2;P;P;P 2147483647;2147483647;2147483647;0 P;P;P;P
vbin add nuw 32 P;2147483647;2147483647;0 -2147483648;0;0;-2 P;2147483647;2147483647;-2
vbin add nuw 32 32;1;2147483647;-2147483648 2;2147483647;-2;32 34;-2147483648;P;-2147483616
vbin add nuw 32 32;-2 -2;P P;P
vbin add nuw 32 -2;0 2;1 P;1
vbin add nuw 32 1;1 2;-1 3;P
vbin add nuw 32 -2;2;32;P 1;32;32;-2147483648 -1;34;64;P
vbin add nuw 32 P;1;2;P 32;-2147483648;1;-2 P;-2147483647;3;P
vbin add nuw 32 1;P;P;-1 -2;-2;2147483647;-1 -1;P;P;P
vbin add nuw 32 2147483647;0;32;0 2147483647;-2;-1;P -2;-2;P;P
vbin add nuw 32 1;-1 0;-2 1;P
vbin add nuw 32 2147483647;0 2147483647;32 -2;32
vbin add nuw,nsw 32 0;32;0;-2 2;P;0;2 2;P;0;P
vbin add nuw,nsw 32 2;2147483647 P;32 P;P
vbin add nuw,nsw 32 32;2147483647;-2;-1 32;P;2147483647;2 64;P;P;P
vbin add nuw,nsw 32 -2;2 -1;0 P;2
vbin add nuw,nsw 32 0;P -2;P -2;P
vbin add nuw,nsw 32 -2;-1 -1;P P;P
vbin add nuw,nsw 32 2;P;-1;P 2147483647;2;-1;-2 P;P;P;P
vbin add nuw,nsw 32 2147483647;-2 32;-1 P;P
vbin add nuw,nsw 32 1;1;P;32 0;-2;-2;2 1;-1;P;34
vbin add nuw,nsw 32 -1;P 0;1 -1;P
vbin add nuw,nsw 32 32;2147483647;1;1 0;1;-2147483648;32 32;P;-2147483647;33
vbin add nuw,nsw 32 -2147483648;2;32;2 1;P;2;-2 -2147483647;P;34;P
vbin sub - 32 -1;0;P;32 -2147483648;P;1;-1 2147483647;P;P;33
vbin sub - 32 1;-2147483648;2147483647;-2147483648 -2;0;32;-2 3;-2147483648;2147483615;-2147483646
vbin sub - 32 32;1 32;-2147483648 0;-2147483647
vbin sub - 32 1;32 2;32 -1;0
vbin sub - 32 32;-2;-2;1 P;0;-2;-2 P;-2;0;3
vbin sub - 32 P;32 0;2147483647 P;-2147483615
vbin sub - 32 32;-2;-2;2 2;-1;32;P 30;-1;-34;P
vbin sub - 32 -2;2 -1;-2 -1;4
vbin sub - 32 2147483647;P 0;-2147483648 2147483647;P
vbin sub - 32 P;1 -2147483648;-2 P;3
vbin sub - 32 -1;2;-2147483648;32 -2147483648;1;-1;-1 2147483647;1;-2147483647;33
vbin sub - 32 0;32 1;2147483647 -1;-2147483615
vbin sub nsw 32 -2147483648;-1;P;2147483647 P;-2147483648;-1;-2 P;2147483647;P;P
vbin sub nsw 32 -2147483648;-1 2;32 P;-33
vbin sub nsw 32 P;P;2147483647;0 2;2147483647;32;2147483647 P;P;2147483615;-2147483647
vbin sub nsw 32 P;2147483647 1;2147483647 P;0
vbin sub nsw 32 0;P 2;-1 -2;P
vbin sub nsw 32 0;2147483647;1;32 2;1;2;P -2;2147483646;-1;P
vbin sub nsw 32 -2147483648;-1 -2;0 -2147483646;-1
vbin sub nsw 32 32;0;0;32 2;2147483647;-2;-1 30;-2147483647;2;33
vbin sub nsw 32 32;-1;2;-1 2147483647;-1;0;2 -2147483615;0;2;-3
vbin sub nsw 32 -1;-1 P;2147483647 P;-2147483648
vbin sub nsw 32 1;0;2147483647;-2 -1;P;P;2 2;P;P;-4
vbin sub nsw 32 0;P;32;1 2;1;1;0 -2;P;31;1
vbin sub nuw 32 0;-2147483648 -1;-2 P;P
vbin sub nuw 32 -2147483648;0 -1;2147483647 P;P
vbin sub nuw 32 P;32;1;-2147483648 32;2147483647;0;2147483647 P;P;1;1
vbin sub nuw 32 0;1 2;0 P;1
vbin sub nuw 32 0;-2147483648 32;-1 P;P
vbin sub nuw 32 2147483647;-2147483648;P;2147483647 -1;-2147483648;-2147483648;2147483647 P;0;P;0
vbin sub nuw 32 -1;0;2147483647;1 P;1;2;-2 P;P;2147483645;P
vbin sub nuw 32 2;0 -2147483648;0 P;0
vbin sub nuw 32 2;32 2;-1 0;P
vbin sub nuw 32 0;32;2147483647;2147483647 0;-1;0;1 0;P;2147483647;2147483646
vbin sub nuw 32 2;2147483647 2147483647;32 P;2147483615
vbin sub nuw 32 32;32 -1;-1 P;P
vbin sub nuw,nsw 32 2147483647;1;32;1 0;32;-2147483648;-2147483648 2147483647;P;P;P
vbin sub nuw,nsw 32 1;0;-2;-1 32;32;-1;2 P;P;P;-3
vbin sub nuw,nsw 32 32;-2147483648 1;1 31;P
vbin sub nuw,nsw 32 2;1 2147483647;-2 P;P
vbin sub nuw,nsw 32 -2;1 2147483647;32 P;P
vbin sub nuw,nsw 32 1;2;-2;2147483647 -2;2;-2;32 P;0;0;2147483615
vbin sub nuw,nsw 32 P;-2 P;-2147483648 P;2147483646
vbin sub nuw,nsw 32 -2;-2147483648 -1;-1 P;P
vbin sub nuw,nsw 32 2;2 2;P 0;P
vbin sub nuw,nsw 32 2147483647;P;0;1 -2;2147483647;-1;2147483647 P;P;P;P
vbin sub nuw,nsw 32 2;2147483647;-2147483648;-2 -1;0;2;0 P;2147483647;P;-2
vbin sub nuw,nsw 32 -1;32 2147483647;-2147483648 -2147483648;P
vbin mul - 32 2147483647;P;32;1 -2147483648;2;32;2147483647 -2147483648;P;1024;2147483647
vbin mul - 32 -2147483648;-2;2;-1 -2147483648;-2;0;2 0;4;0;-2
vbin mul - 32 P;-2147483648;32;0 -2147483648;P;-2147483648;0 P;P;0;0
vbin mul - 32 1;-2 32;0 32;0
vbin mul - 32 2;-2 0;-2147483648 0;0
vbin mul - 32 -1;-2 32;-2 -32;4
vbin mul - 32 P;-2147483648;P;P P;1;P;1 P;-2147483648;P;P
vbin mul - 32 0;-1 P;P P;P
vbin mul - 32 2147483647;-1;P;32 2;-2147483648;32;-2 -2;-2147483648;P;-64
vbin mul - 32 2;2 32;-1 64;-2
vbin mul - 32 P;1 0;32 P;32
vbin mul - 32 2147483647;32;32;-1 -1;2;P;2147483647 -2147483647;64;P;-2147483647
vbin mul nsw 32 2;-2147483648;1;-2147483648 -1;P;P;-1 -2;P;P;P
vbin mul nsw 32 -2147483648;2;32;32 P;-1;P;1 P;-2;P;32
vbin mul nsw 32 32;32 2147483647;P P;P
vbin mul nsw 32 -2;-2;-1;32 -1;2;P;-1 2;-4;P;-32
vbin mul nsw 32 -2147483648;-2147483648 32;2147483647 P;P
vbin mul nsw 32 32;2;0;-2147483648 2147483647;-2;2;0 P;-4;0;0
vbin mul nsw 32 P;-2147483648;-2;-2 -2147483648;-2;-1;32 P;P;2;-64
vbin mul nsw 32 -2;2 0;-2147483648 0;P
vbin mul nsw 32 2;0 -2147483648;2 P;0
vbin mul nsw 32 1;2147483647 0;-2 0;P
vbin mul nsw 32 P;2;1;0 0;2;2;-2147483648 P;4;2;0
vbin mul nsw 32 2;P;-2147483648;2147483647 1;32;1;-1 2;P;-2147483648;-2147483647
vbin mul nuw 32 -1;0 -2147483648;2 P;0
vbin mul nuw 32 P;32;-2147483648;2 -2;P;0;-2 P;P;0;P
vbin mul nuw 32 32;32;-2147483648;P 2147483647;P;2147483647;32 P;P;P;P
vbin mul nuw 32 -2;-2147483648;0;2 1;P;32;2 -2;P;0;4
vbin mul nuw 32 -2;-2147483648;P;P 0;2147483647;P;P 0;P;P;P
vbin mul nuw 32 -1;0;2;1 -2;P;1;P P;P;2;P
vbin mul nuw 32 -1;-2;-2;P -2147483648;-1;-1;-2 P;P;P;P
vbin mul nuw 32 2147483647;-1 1;2 2147483647;P
vbin mul nuw 32 2147483647;32 -1;P P;P
vbin mul nuw 32 2;-2;1;2 P;2;-1;P P;P;-1;P
vbin mul nuw 32 P;2147483647 1;-2 P;P
vbin mul nuw 32 2;32 0;2147483647 0;P
vbin mul nuw,nsw 32 2147483647;-2;-2;P 32;2;0;32 P;P;0;P
vbin mul nuw,nsw 32 -2;-2;-1;P 1;2147483647;-2147483648;0 -2;P;P;P
vbin mul nuw,nsw 32 1;-2147483648;-2;-1 1;-2147483648;-1;2147483647 1;P;P;P
vbin mul nuw,nsw 32 2;0 32;2147483647 64;0
vbin mul nuw,nsw 32 -2;0;-2;-2147483648 -1;1;P;-1 P;0;P;P
vbin mul nuw,nsw 32 -1;-2 -2;-1 P;P
vbin mul nuw,nsw 32 P;1;2;-2 -2;-1;2147483647;-2147483648 P;-1;P;P
vbin mul nuw,nsw 32 -1;0;2;-2 1;2;P;P -1;0;P;P
vbin mul nuw,nsw 32 P;32 0;32 P;1024
vbin mul nuw,nsw 32 -1;-2147483648 2147483647;-2147483648 P;P
vbin mul nuw,nsw 32 1;32 32;2147483647 32;P
vbin mul nuw,nsw 32 0;32 -2147483648;1 0;32
vbin udiv - 32 0;32;-2;1 2;P;2147483647;2147483647 ub
vbin udiv - 32 32;P -1;-1 0;P
vbin udiv - 32 P;2;0;32 -1;2;-2;P ub
vbin udiv - 32 -2;P -1;32 0;P
vbin udiv - 32 0;32;P;2147483647 -1;2;P;32 ub
vbin udiv - 32 -2147483648;0;2147483647;0 32;0;1;-2147483648 ub
vbin udiv - 32 0;-2147483648 P;2147483647 ub
vbin udiv - 32 2;2147483647;2;2 -1;1;P;2147483647 ub
vbin udiv - 32 1;2147483647;2;-1 0;2;-2147483648;P ub
vbin udiv - 32 -2;P;-1;-2147483648 1;32;1;2 -2;P;-1;1073741824
vbin udiv - 32 2;2 0;-1 ub
vbin udiv - 32 32;2147483647;2;0 2147483647;-2147483648;P;0 ub
vbin udiv exact 32 -2147483648;0;P;32 32;2147483647;32;2 67108864;0;P;16
vbin udiv exact 32 -2;-1;-1;-1 -1;32;-2;2147483647 P;P;P;P
vbin udiv exact 32 -2;1 P;P ub
vbin udiv exact 32 2;1 1;2 2;P
vbin udiv exact 32 32;-2;1;2147483647 32;2147483647;-2147483648;2 1;2;P;P
vbin udiv exact 32 -2;P P;0 ub
vbin udiv exact 32 32;2;2;2147483647 0;2;2147483647;32 ub
vbin udiv exact 32 0;1;P;P -2;0;32;2 ub
vbin udiv exact 32 32;2147483647;2;-1 2147483647;P;0;1 ub
vbin udiv exact 32 32;-1 2;32 16;P
"

#guard failures table44 == []

def table45 : String := "
vbin udiv exact 32 1;0 -2147483648;-2 P;0
vbin udiv exact 32 2;0;P;-2147483648 0;0;0;-1 ub
vbin sdiv - 32 0;2147483647 32;P ub
vbin sdiv - 32 2;P 1;-2 2;P
vbin sdiv - 32 32;P -2;32 -16;P
vbin sdiv - 32 -2;0 1;-2 -2;0
vbin sdiv - 32 -2147483648;-2147483648 -1;0 ub
vbin sdiv - 32 2147483647;2 0;-1 ub
vbin sdiv - 32 32;P;-2147483648;32 0;-2;32;1 ub
vbin sdiv - 32 P;P;P;P P;0;2;-2 ub
vbin sdiv - 32 2;32;2;-2147483648 32;1;P;-2147483648 ub
vbin sdiv - 32 -1;-2 32;-1 0;2
vbin sdiv - 32 P;P;32;1 0;2;-2147483648;2147483647 ub
vbin sdiv - 32 P;P -2;32 P;P
vbin sdiv exact 32 0;2 -2147483648;1 0;2
vbin sdiv exact 32 0;2147483647;P;-1 32;-1;P;-2147483648 ub
vbin sdiv exact 32 P;-2 P;2147483647 ub
vbin sdiv exact 32 -1;32;2;1 2;-1;0;0 ub
vbin sdiv exact 32 2;-1 2;2147483647 1;P
vbin sdiv exact 32 -1;32;32;0 32;2147483647;-2147483648;-2 P;P;P;0
vbin sdiv exact 32 -2147483648;-2147483648;-2;2 2147483647;P;-2147483648;-2 ub
vbin sdiv exact 32 1;-2147483648;-2147483648;-1 2;2147483647;-2147483648;1 P;P;1;-1
vbin sdiv exact 32 -1;-2147483648 -2;0 ub
vbin sdiv exact 32 1;-1 -2147483648;1 P;-1
vbin sdiv exact 32 0;-1 0;32 ub
vbin sdiv exact 32 P;P;0;-2 1;-2;0;32 ub
vbin urem - 32 -2147483648;2147483647 -2147483648;32 0;31
vbin urem - 32 -2;0;0;2 2;-2147483648;1;1 0;0;0;0
vbin urem - 32 -1;32 2;2147483647 1;32
vbin urem - 32 -2;-2;P;0 -1;1;2147483647;-1 -2;0;P;0
vbin urem - 32 2147483647;32;-2;-1 32;2147483647;-2;2147483647 31;32;0;1
vbin urem - 32 P;0 32;0 ub
vbin urem - 32 1;-1;-2;32 1;0;2147483647;-2 ub
vbin urem - 32 -2147483648;P -1;1 -2147483648;P
vbin urem - 32 0;2147483647;P;-2147483648 1;-2147483648;-2147483648;2147483647 0;2147483647;P;1
vbin urem - 32 2147483647;-1;32;-2147483648 2;32;32;2147483647 1;31;0;1
vbin urem - 32 1;P;2147483647;P -1;2147483647;2147483647;1 1;P;0;P
vbin urem - 32 2147483647;P 32;P ub
vbin srem - 32 2147483647;0;32;-1 P;2;0;32 ub
vbin srem - 32 -2;32 0;32 ub
vbin srem - 32 -2147483648;-2147483648 0;2147483647 ub
vbin srem - 32 -2;-2147483648;32;-2 P;1;-1;0 ub
vbin srem - 32 2;-2 32;2147483647 2;-2
vbin srem - 32 2;0;P;2147483647 -2147483648;2147483647;2;-2 2;0;P;1
vbin srem - 32 1;-2 -2;-1 1;0
vbin srem - 32 2;0;2;32 -2;2;-1;-2 0;0;0;0
vbin srem - 32 2;2147483647;2;1 -2147483648;32;P;-2 ub
vbin srem - 32 1;32 -2;2147483647 1;32
vbin srem - 32 0;2;0;0 -2147483648;1;-1;-2147483648 0;0;0;0
vbin srem - 32 2147483647;-2147483648;32;2 P;-1;0;1 ub
vbin shl - 32 0;-2 -1;-1 P;P
vbin shl - 32 -2;1;-2147483648;-1 2;P;-1;2147483647 -8;P;P;P
vbin shl - 32 32;-2;32;32 2;-1;P;2 128;P;P;128
vbin shl - 32 32;32 2147483647;-2 P;P
vbin shl - 32 -2147483648;-2;-1;-2147483648 1;-2;-2;0 0;P;P;-2147483648
vbin shl - 32 2;1 1;-2147483648 4;P
vbin shl - 32 -1;1 2147483647;-2 P;P
vbin shl - 32 2147483647;2147483647 -2147483648;2147483647 P;P
vbin shl - 32 1;-2147483648 -2;-2 P;P
vbin shl - 32 0;2 1;1 0;4
vbin shl - 32 P;-2;32;-1 P;P;P;1 P;P;P;-2
vbin shl - 32 1;-2 2147483647;-2 P;P
vbin shl nsw 32 -2147483648;0;-2147483648;2147483647 -2;-2;P;2147483647 P;P;P;P
vbin shl nsw 32 -2147483648;1 1;32 P;P
vbin shl nsw 32 -2;P -1;-2147483648 P;P
vbin shl nsw 32 -2;32 -2;P P;P
vbin shl nsw 32 2147483647;P 2147483647;-2147483648 P;P
vbin shl nsw 32 1;-2147483648;0;2 -2;2147483647;2;0 P;P;0;2
vbin shl nsw 32 2;1;-2147483648;2 2147483647;P;-1;-2147483648 P;P;P;P
vbin shl nsw 32 32;1;-2147483648;-1 -1;0;32;2147483647 P;1;P;P
vbin shl nsw 32 2;2 -2;-1 P;P
vbin shl nsw 32 P;32 2;2147483647 P;P
vbin shl nsw 32 -2;32;-2;P 0;2;P;P -2;128;P;P
vbin shl nsw 32 1;1 1;P 2;P
vbin shl nuw 32 -2;2147483647;P;0 2147483647;P;0;P P;P;P;P
vbin shl nuw 32 1;-2147483648;-2;P 32;0;-2;32 P;-2147483648;P;P
vbin shl nuw 32 P;-2 2147483647;1 P;P
vbin shl nuw 32 0;-2147483648 0;P 0;P
vbin shl nuw 32 -2;-2 -2;0 P;-2
vbin shl nuw 32 2;2147483647 1;-2147483648 4;P
vbin shl nuw 32 32;32 -1;2 P;128
vbin shl nuw 32 -2;-2;2147483647;32 -1;-1;1;32 P;P;-2;P
vbin shl nuw 32 32;-2147483648 P;2147483647 P;P
vbin shl nuw 32 -2147483648;-1;-1;1 32;2;-2;2147483647 P;P;P;P
vbin shl nuw 32 P;2;-1;-2 -2;2147483647;0;-2147483648 P;P;-1;P
vbin shl nuw 32 -1;0;1;0 P;2147483647;2147483647;2147483647 P;P;P;P
vbin shl nuw,nsw 32 -2147483648;32;-2147483648;-2147483648 32;-2147483648;-1;-2 P;P;P;P
vbin shl nuw,nsw 32 2;32 32;-2147483648 P;P
vbin shl nuw,nsw 32 2;1;-1;2147483647 2147483647;P;-2;-2 P;P;P;P
vbin shl nuw,nsw 32 1;-2147483648;2147483647;P -2;2;-2;1 P;P;P;P
vbin shl nuw,nsw 32 -2;2147483647 -2147483648;-2147483648 P;P
vbin shl nuw,nsw 32 1;2147483647;-1;0 -2;2;32;-1 P;P;P;P
vbin shl nuw,nsw 32 32;0;0;-2 -2147483648;-2147483648;1;0 P;P;0;-2
vbin shl nuw,nsw 32 2147483647;-2147483648 2;2147483647 P;P
vbin shl nuw,nsw 32 1;-2;1;-2 0;-2147483648;32;-2147483648 1;P;P;P
vbin shl nuw,nsw 32 -2147483648;2;32;-1 -2;-2147483648;2147483647;0 P;P;P;-1
vbin shl nuw,nsw 32 2;-2;-1;P 2;P;2;-1 8;P;P;P
vbin shl nuw,nsw 32 -2;32;1;-2 2147483647;-2;32;2147483647 P;P;P;P
vbin lshr - 32 -1;P;32;2147483647 -1;P;0;-1 P;P;32;P
vbin lshr - 32 32;P;1;-2147483648 1;2;-1;1 16;P;P;1073741824
vbin lshr - 32 -1;1;-1;-1 0;-2;-2;-2 -1;P;P;P
vbin lshr - 32 32;-1;-2147483648;-1 2147483647;2;-2147483648;2147483647 P;1073741823;P;P
vbin lshr - 32 2;2 2147483647;1 P;1
vbin lshr - 32 -2147483648;-1 2;-1 536870912;P
vbin lshr - 32 -2147483648;2;P;1 32;-2;32;-1 P;P;P;P
vbin lshr - 32 2;2147483647;0;-1 1;2147483647;0;P 1;P;0;P
vbin lshr - 32 1;-1 32;P P;P
vbin lshr - 32 -2147483648;-2147483648;2147483647;32 2147483647;-1;2147483647;-2147483648 P;P;P;P
vbin lshr - 32 1;2 P;1 P;1
vbin lshr - 32 -1;2147483647;1;0 0;2147483647;P;32 -1;P;P;P
vbin lshr exact 32 -2;2147483647 2147483647;P P;P
vbin lshr exact 32 2147483647;-2147483648;P;-2147483648 0;-1;-1;0 2147483647;P;P;-2147483648
vbin lshr exact 32 2147483647;1;2147483647;1 -2;2;-2147483648;2147483647 P;P;P;P
vbin lshr exact 32 -1;2;-2147483648;1 1;2;-1;-2 P;P;P;P
vbin lshr exact 32 -2;0;1;-2 P;-1;32;32 P;P;P;P
vbin lshr exact 32 -1;2147483647;1;32 2;-2147483648;2;2147483647 P;P;P;P
vbin lshr exact 32 2;0;-1;P -2;-1;-2;-2147483648 P;P;P;P
vbin lshr exact 32 P;1;2147483647;-1 0;32;-2147483648;-2 P;P;P;P
vbin lshr exact 32 32;0 -2147483648;0 P;0
vbin lshr exact 32 1;-1 2;2147483647 P;P
vbin lshr exact 32 32;P;-2147483648;-2 -2147483648;-2;2147483647;0 P;P;P;-2
vbin lshr exact 32 -1;2147483647;2147483647;P 2147483647;1;-2;P P;P;P;P
vbin ashr - 32 0;-2147483648 2;32 0;P
vbin ashr - 32 P;32;1;-2147483648 -1;-2147483648;1;32 P;P;0;P
vbin ashr - 32 1;2 P;1 P;1
vbin ashr - 32 -1;-2 -2147483648;2 P;-1
vbin ashr - 32 2147483647;-2 1;P 1073741823;P
vbin ashr - 32 0;-1;-1;2147483647 P;32;2;2 P;P;-1;536870911
vbin ashr - 32 -2147483648;P;32;-2 -1;P;1;2 P;P;16;-1
vbin ashr - 32 -1;P;2;P 32;0;-2;-2 P;P;P;P
vbin ashr - 32 2;-2;0;0 -2147483648;0;32;-1 P;-2;P;P
vbin ashr - 32 0;2;0;P -2;32;32;-1 P;P;P;P
vbin ashr - 32 P;2;-2;2147483647 P;-1;32;2147483647 P;P;P;P
vbin ashr - 32 2147483647;32;0;1 -1;1;-2147483648;-1 P;16;P;P
vbin ashr exact 32 2;-2;1;P P;2;-2147483648;-2 P;P;P;P
vbin ashr exact 32 -2;-2;0;1 -2147483648;-2147483648;-2;2147483647 P;P;P;P
vbin ashr exact 32 32;-2147483648 2147483647;1 P;-1073741824
vbin ashr exact 32 1;-1;P;-1 32;1;2;32 P;P;P;P
vbin ashr exact 32 -2147483648;-2;1;2 32;1;0;32 P;-1;1;P
vbin ashr exact 32 32;1;1;-1 -1;32;0;2 P;P;1;P
vbin ashr exact 32 -2147483648;-2147483648;P;32 2147483647;2;0;1 P;-536870912;P;16
vbin ashr exact 32 0;32 0;-2 0;P
vbin ashr exact 32 2;32 1;0 1;32
vbin ashr exact 32 1;-2 32;2 P;P
vbin ashr exact 32 2147483647;-2;32;1 0;2147483647;2147483647;1 2147483647;P;P;P
vbin ashr exact 32 32;32 32;2 P;8
vbin and - 32 -2;2;-2;2147483647 0;0;2147483647;P 0;0;2147483646;P
vbin and - 32 2147483647;2;0;-1 32;-2;1;1 32;2;0;1
vbin and - 32 2;-1;32;-2 1;2147483647;P;0 0;2147483647;P;0
vbin and - 32 32;2;2;2147483647 -2147483648;1;2;-2 0;0;2;2147483646
vbin and - 32 2147483647;-2 1;0 1;0
vbin and - 32 0;P 2;32 0;P
vbin and - 32 -2147483648;-2147483648;0;2147483647 2;32;2;2147483647 0;0;0;2147483647
vbin and - 32 2;32;P;-2 2147483647;2147483647;2;-2147483648 2;32;P;-2147483648
vbin and - 32 1;-2147483648;2147483647;2147483647 2147483647;-2;-2147483648;1 1;-2147483648;0;1
vbin and - 32 32;2;2;2147483647 1;P;-2147483648;P 0;P;0;P
vbin and - 32 1;0;-1;0 0;32;-2147483648;2147483647 0;0;-2147483648;0
vbin and - 32 -1;2147483647;-2147483648;2 -1;1;1;1 -1;1;0;0
vbin or - 32 -2147483648;-2 P;-2 P;-2
vbin or - 32 P;-1 32;2 P;-1
vbin or - 32 -2147483648;P;2147483647;0 -1;-2;2;P -1;P;2147483647;P
vbin or - 32 P;0;2147483647;-1 -2147483648;-2;2;32 P;-2;2147483647;-1
vbin or - 32 1;2147483647 2147483647;0 2147483647;2147483647
vbin or - 32 -2147483648;-2 -2147483648;-2 -2147483648;-2
vbin or - 32 2147483647;P 2147483647;1 2147483647;P
vbin or - 32 P;2 2;32 P;34
vbin or - 32 -2147483648;32 -2147483648;-2147483648 -2147483648;-2147483616
vbin or - 32 2147483647;2;2147483647;0 -2;1;2147483647;32 -1;3;2147483647;32
vbin or - 32 32;-2147483648;-2;-2 -2147483648;P;-2147483648;P -2147483616;P;-2;P
vbin or - 32 P;1 0;2147483647 P;2147483647
vbin or disjoint 32 0;-2;P;-2147483648 P;2;2;-2 P;P;P;P
vbin or disjoint 32 32;P 2147483647;-2 P;P
vbin or disjoint 32 P;-2147483648;-2;-2 2;-2147483648;2147483647;-1 P;P;P;P
vbin or disjoint 32 2;2147483647 0;-1 2;P
vbin or disjoint 32 -2;1;-2;-2 2147483647;-2147483648;-2147483648;-2147483648 P;-2147483647;P;P
vbin or disjoint 32 -2;1;0;0 2147483647;P;-1;-2 P;P;-1;-2
vbin or disjoint 32 P;2 2;0 P;2
vbin or disjoint 32 32;-1 1;2147483647 33;P
vbin or disjoint 32 32;0;0;1 2;-1;2147483647;P 34;-1;2147483647;P
vbin or disjoint 32 P;2147483647 32;-2 P;P
vbin or disjoint 32 0;1;2147483647;2 -1;P;2147483647;0 -1;P;P;2
vbin or disjoint 32 2147483647;32 P;2147483647 P;P
vbin xor - 32 -1;-2 2;0 -3;-2
vbin xor - 32 -2;-2147483648 1;2 -1;-2147483646
vbin xor - 32 0;2 32;0 32;2
vbin xor - 32 -2;1 2147483647;1 -2147483647;0
vbin xor - 32 -2147483648;P;1;-2 32;2147483647;-1;2147483647 -2147483616;P;-2;-2147483647
vbin xor - 32 0;32;2147483647;32 0;0;1;32 0;32;2147483646;0
vbin xor - 32 P;-2;2147483647;0 2;0;-2;32 P;-2;-2147483647;32
vbin xor - 32 -2147483648;-1;2147483647;0 0;-1;1;32 -2147483648;0;2147483646;32
vbin xor - 32 -2;0 2147483647;2147483647 -2147483647;2147483647
vbin xor - 32 -2;2147483647;32;0 2147483647;-1;-1;P -2147483647;-2147483648;-33;P
vbin xor - 32 -2147483648;0 -2;-1 2147483646;-1
vbin xor - 32 2;-2;2;2147483647 2147483647;1;2147483647;-2 2147483645;-1;2147483645;-2147483647
vicmp eq samesign 32 32;-2;2;2 P;2147483647;-1;P P;P;P;P
vicmp eq - 32 2147483647;0;P;2147483647 -2;P;1;-2 0;P;P;0
vicmp eq - 32 0;2147483647;32;2 32;0;2147483647;32 0;0;0;0
vicmp eq samesign 32 2147483647;-2147483648;-2147483648;1 -2;-1;-1;-1 P;0;0;P
vicmp ne samesign 32 1;-1;-1;-2147483648 -2147483648;-1;2147483647;-2147483648 P;0;P;0
vicmp ne - 32 1;2;-2147483648;-2 32;P;P;2 1;P;P;1
vicmp ne samesign 32 0;32;-1;2 2;P;-1;-2147483648 1;P;0;P
vicmp ne - 32 0;32;1;P -1;-2;-2;-2 1;1;1;P
vicmp ugt samesign 32 -2;2147483647;2;-2147483648 2147483647;P;-2;-1 P;P;P;0
vicmp ugt - 32 1;32;-1;32 1;-1;0;1 0;0;1;1
vicmp ugt samesign 32 -1;2147483647;0;2 2147483647;-1;2;1 P;P;0;1
vicmp ugt samesign 32 0;-2147483648;P;-2 0;1;-2147483648;2147483647 0;P;P;P
vicmp uge samesign 32 P;0;P;-1 0;32;-2147483648;-2147483648 P;0;P;1
vicmp uge - 32 0;0;32;-2147483648 -1;32;2147483647;32 0;0;0;1
vicmp uge - 32 -1;-2;P;-2 32;-2;1;1 1;1;P;1
vicmp uge samesign 32 -2147483648;0;2;-2 -2;2;2;-1 0;0;1;0
vicmp ult - 32 P;2;P;0 -2;2147483647;-2;1 P;1;P;1
vicmp ult samesign 32 -1;2;2;P 2147483647;2147483647;2147483647;1 P;1;1;P
vicmp ult - 32 2147483647;2147483647;1;-1 32;-2147483648;P;2 0;1;P;0
vicmp ult - 32 -1;-2147483648;-2147483648;2147483647 2;0;2147483647;0 0;0;0;0
vicmp ule - 32 P;32;-1;32 2147483647;P;P;1 P;P;P;0
vicmp ule - 32 0;2147483647;32;-1 -1;0;-2147483648;2147483647 1;0;1;0
vicmp ule samesign 32 1;P;1;1 32;0;32;0 1;P;1;0
vicmp ule - 32 0;0;-2147483648;P 2;-1;2;P 1;1;0;P
vicmp sgt samesign 32 2147483647;-1;P;-1 -2147483648;1;0;2147483647 P;P;P;P
vicmp sgt samesign 32 -2;1;1;32 1;1;0;32 P;0;1;0
vicmp sgt - 32 2147483647;1;-1;2147483647 32;0;2147483647;2 1;1;0;1
vicmp sgt - 32 -2147483648;2147483647;1;32 1;2147483647;-2147483648;-1 0;0;1;1
vicmp sge samesign 32 -1;2;0;2 -1;1;-2;-2 1;1;P;P
vicmp sge - 32 1;-2147483648;P;P 0;1;-1;1 1;0;P;P
vicmp sge samesign 32 P;P;2;P -2;P;1;P P;P;1;P
vicmp sge samesign 32 -2147483648;32;32;1 2147483647;32;0;2147483647 P;1;1;0
vicmp slt - 32 -2147483648;-1;P;0 P;P;1;2 P;P;P;1
vicmp slt samesign 32 -1;-2147483648;-2147483648;-2 2147483647;-2;-1;0 P;1;1;P
vicmp slt samesign 32 32;-1;-2;2 -1;32;2147483647;32 P;P;P;1
vicmp slt - 32 -2;-1;0;2 -1;1;-1;-2 1;1;0;0
vicmp sle - 32 32;-2;32;32 -1;2;2147483647;2147483647 0;1;1;1
vicmp sle samesign 32 -2;0;2;1 1;-2147483648;P;-2 P;P;P;P
vicmp sle samesign 32 32;0;P;2147483647 2147483647;2;0;-2 1;1;P;P
vicmp sle samesign 32 0;2;-1;-2 2147483647;32;0;2147483647 1;1;P;P
vsel - - 32 0;P;0;0 32;2147483647;1;0 32;1;2147483647;P 32;P;2147483647;P
vsel - - 32 P;P;0;1 2147483647;1;32;2147483647 -2;0;2147483647;-2 P;P;2147483647;2147483647
vsel - - 32 0;1;0;1 -1;2;2;P -1;P;32;P -1;2;32;P
vsel - - 32 P;1;1;1 1;-2;P;-2 0;1;-2;-2147483648 P;-2;P;-2
vsel - - 32 P;1;1;0 -1;0;-2147483648;2147483647 0;1;32;2 P;0;-2147483648;2
vsel - - 32 1;P;P;P -1;-1;-2147483648;-2147483648 2147483647;2;-1;2 -1;P;P;P
vsel - - 32 1;0;P;1 P;P;0;2 -2147483648;P;2;2147483647 P;P;P;2
vsel - - 32 0;P;1;0 2;P;2147483647;0 -2;-2147483648;1;32 -2;P;2147483647;32
vsel - - 32 P;1;P;0 32;-2147483648;32;32 2;-1;2147483647;2 P;-2147483648;P;2
vsel - - 32 P;1;1;1 -2;1;-1;2147483647 1;-2;-1;-2 P;1;-1;2147483647
vsel - - 32 P;0;1;P 1;32;0;-2 2;-2;P;-2147483648 P;-2;0;P
vsel - - 32 P;P;P;1 -2;P;-2;0 -2;-2;-2147483648;2147483647 P;P;P;0
vsel - - 32 P;P;1;1 1;P;2;0 32;1;32;-2147483648 P;P;2;0
vsel - - 32 1;P;P;1 1;-2147483648;2147483647;-1 0;-2147483648;0;-1 1;P;P;-1
vsel - - 32 1;1;P;P 0;2;-2;0 0;32;2147483647;P 0;2;P;P
vsel - - 32 1;0;0;0 2;2;1;-2147483648 -1;0;2;1 2;0;2;1
vsel - - 32 P;1;P;0 -1;2;-2147483648;-2 -2;2147483647;0;32 P;2;P;32
vsel - - 32 P;P;P;P -1;-1;32;0 -1;0;P;1 P;P;P;P
vsel - - 32 1;0;1;1 2147483647;-2147483648;32;0 -1;2;-1;1 2147483647;2;32;0
vsel - - 32 P;1;1;1 P;2147483647;1;2147483647 32;2;2147483647;-2 P;2147483647;1;2147483647
vcast trunc nsw 16 8 2;16;-32768;2 2;16;P;2
vcast trunc nsw 16 8 0;P;16;1 0;P;16;1
vcast trunc nsw 16 8 2;-32768;P;-32768 2;P;P;P
vcast trunc nsw 16 8 P;-2;P;32767 P;-2;P;P
vcast trunc nsw 16 8 -2;-32768;1;0 -2;P;1;0
vcast trunc nsw 16 8 32767;1;P;32767 P;1;P;P
vcast trunc nsw 16 8 2;32767;-2;1 2;P;-2;1
vcast trunc nsw 16 8 16;-1;32767;2 16;-1;P;2
vcast trunc nsw 16 8 0;-1;-2;0 0;-1;-2;0
vcast trunc nsw 16 8 -1;-32768;-2;16 -1;P;-2;16
vcast trunc nuw 16 8 -32768;1;16;P P;1;16;P
vcast trunc nuw 16 8 2;16;P;16 2;16;P;16
vcast trunc nuw 16 8 32767;1;1;0 P;1;1;0
vcast trunc nuw 16 8 -2;-32768;-32768;2 P;P;P;2
vcast trunc nuw 16 8 32767;P;2;-32768 P;P;2;P
vcast trunc nuw 16 8 2;1;1;0 2;1;1;0
vcast trunc nuw 16 8 -32768;-1;P;P P;P;P;P
vcast trunc nuw 16 8 -2;-32768;-1;32767 P;P;P;P
vcast trunc nuw 16 8 1;-2;-1;2 1;P;P;2
vcast trunc nuw 16 8 16;-2;0;P 16;P;0;P
vcast zext nneg 8 32 -1;8;8;1 P;8;8;1
vcast zext nneg 8 32 8;2;-128;1 8;2;P;1
vcast zext nneg 8 32 0;8;2;-128 0;8;2;P
vcast zext nneg 8 32 1;2;8;8 1;2;8;8
vcast zext nneg 8 32 1;-1;0;2 1;P;0;2
vcast zext nneg 8 32 1;-1;-1;8 1;P;P;8
vcast zext nneg 8 32 P;8;-1;8 P;8;P;8
vcast zext nneg 8 32 -1;1;P;-1 P;1;P;P
vcast zext nneg 8 32 -128;0;-1;-2 P;0;P;P
vcast zext nneg 8 32 0;-1;1;-1 0;P;1;P
vcast sext - 8 32 -128;1;0;-1 -128;1;0;-1
vcast sext - 8 32 -1;-2;0;0 -1;-2;0;0
vcast sext - 8 32 -1;0;0;-2 -1;0;0;-2
vcast sext - 8 32 -2;2;0;-1 -2;2;0;-1
vcast sext - 8 32 2;127;0;-128 2;127;0;-128
vcast sext - 8 32 -1;8;127;2 -1;8;127;2
vcast sext - 8 32 1;P;2;-128 1;P;2;-128
vcast sext - 8 32 -128;2;1;P -128;2;1;P
vcast sext - 8 32 2;8;-1;2 2;8;-1;2
vcast sext - 8 32 2;1;1;127 2;1;1;127
cmp3 ucmp - 1 2 0 0 0
cmp3 ucmp - 1 2 0 -1 -1
cmp3 ucmp - 1 2 0 P P
cmp3 ucmp - 1 2 -1 0 1
cmp3 ucmp - 1 2 -1 -1 0
cmp3 ucmp - 1 2 -1 P P
cmp3 ucmp - 1 2 P 0 P
cmp3 ucmp - 1 2 P -1 P
cmp3 ucmp - 1 2 P P P
cmp3 scmp - 1 2 0 0 0
cmp3 scmp - 1 2 0 -1 1
cmp3 scmp - 1 2 0 P P
cmp3 scmp - 1 2 -1 0 -1
cmp3 scmp - 1 2 -1 -1 0
cmp3 scmp - 1 2 -1 P P
cmp3 scmp - 1 2 P 0 P
cmp3 scmp - 1 2 P -1 P
cmp3 scmp - 1 2 P P P
cmp3 ucmp - 8 2 0 0 0
cmp3 ucmp - 8 2 0 1 -1
cmp3 ucmp - 8 2 0 -1 -1
cmp3 ucmp - 8 2 0 -128 -1
cmp3 ucmp - 8 2 0 127 -1
cmp3 ucmp - 8 2 0 2 -1
cmp3 ucmp - 8 2 0 -2 -1
cmp3 ucmp - 8 2 0 P P
cmp3 ucmp - 8 2 1 0 1
cmp3 ucmp - 8 2 1 1 0
cmp3 ucmp - 8 2 1 -1 -1
cmp3 ucmp - 8 2 1 -128 -1
cmp3 ucmp - 8 2 1 127 -1
cmp3 ucmp - 8 2 1 2 -1
cmp3 ucmp - 8 2 1 -2 -1
cmp3 ucmp - 8 2 1 P P
cmp3 ucmp - 8 2 -1 0 1
cmp3 ucmp - 8 2 -1 1 1
cmp3 ucmp - 8 2 -1 -1 0
cmp3 ucmp - 8 2 -1 -128 1
cmp3 ucmp - 8 2 -1 127 1
cmp3 ucmp - 8 2 -1 2 1
cmp3 ucmp - 8 2 -1 -2 1
cmp3 ucmp - 8 2 -1 P P
cmp3 ucmp - 8 2 -128 0 1
cmp3 ucmp - 8 2 -128 1 1
cmp3 ucmp - 8 2 -128 -1 -1
cmp3 ucmp - 8 2 -128 -128 0
cmp3 ucmp - 8 2 -128 127 1
cmp3 ucmp - 8 2 -128 2 1
cmp3 ucmp - 8 2 -128 -2 -1
cmp3 ucmp - 8 2 -128 P P
cmp3 ucmp - 8 2 127 0 1
cmp3 ucmp - 8 2 127 1 1
cmp3 ucmp - 8 2 127 -1 -1
cmp3 ucmp - 8 2 127 -128 -1
cmp3 ucmp - 8 2 127 127 0
cmp3 ucmp - 8 2 127 2 1
cmp3 ucmp - 8 2 127 -2 -1
cmp3 ucmp - 8 2 127 P P
cmp3 ucmp - 8 2 2 0 1
cmp3 ucmp - 8 2 2 1 1
cmp3 ucmp - 8 2 2 -1 -1
cmp3 ucmp - 8 2 2 -128 -1
cmp3 ucmp - 8 2 2 127 -1
cmp3 ucmp - 8 2 2 2 0
cmp3 ucmp - 8 2 2 -2 -1
cmp3 ucmp - 8 2 2 P P
cmp3 ucmp - 8 2 -2 0 1
cmp3 ucmp - 8 2 -2 1 1
cmp3 ucmp - 8 2 -2 -1 -1
cmp3 ucmp - 8 2 -2 -128 1
cmp3 ucmp - 8 2 -2 127 1
cmp3 ucmp - 8 2 -2 2 1
cmp3 ucmp - 8 2 -2 -2 0
cmp3 ucmp - 8 2 -2 P P
cmp3 ucmp - 8 2 P 0 P
cmp3 ucmp - 8 2 P 1 P
cmp3 ucmp - 8 2 P -1 P
cmp3 ucmp - 8 2 P -128 P
cmp3 ucmp - 8 2 P 127 P
cmp3 ucmp - 8 2 P 2 P
cmp3 ucmp - 8 2 P -2 P
cmp3 ucmp - 8 2 P P P
cmp3 scmp - 8 2 0 0 0
cmp3 scmp - 8 2 0 1 -1
cmp3 scmp - 8 2 0 -1 1
cmp3 scmp - 8 2 0 -128 1
cmp3 scmp - 8 2 0 127 -1
cmp3 scmp - 8 2 0 2 -1
cmp3 scmp - 8 2 0 -2 1
cmp3 scmp - 8 2 0 P P
cmp3 scmp - 8 2 1 0 1
cmp3 scmp - 8 2 1 1 0
cmp3 scmp - 8 2 1 -1 1
cmp3 scmp - 8 2 1 -128 1
cmp3 scmp - 8 2 1 127 -1
cmp3 scmp - 8 2 1 2 -1
cmp3 scmp - 8 2 1 -2 1
cmp3 scmp - 8 2 1 P P
cmp3 scmp - 8 2 -1 0 -1
cmp3 scmp - 8 2 -1 1 -1
cmp3 scmp - 8 2 -1 -1 0
cmp3 scmp - 8 2 -1 -128 1
cmp3 scmp - 8 2 -1 127 -1
cmp3 scmp - 8 2 -1 2 -1
cmp3 scmp - 8 2 -1 -2 1
cmp3 scmp - 8 2 -1 P P
"

#guard failures table45 == []

def table46 : String := "
cmp3 scmp - 8 2 -128 0 -1
cmp3 scmp - 8 2 -128 1 -1
cmp3 scmp - 8 2 -128 -1 -1
cmp3 scmp - 8 2 -128 -128 0
cmp3 scmp - 8 2 -128 127 -1
cmp3 scmp - 8 2 -128 2 -1
cmp3 scmp - 8 2 -128 -2 -1
cmp3 scmp - 8 2 -128 P P
cmp3 scmp - 8 2 127 0 1
cmp3 scmp - 8 2 127 1 1
cmp3 scmp - 8 2 127 -1 1
cmp3 scmp - 8 2 127 -128 1
cmp3 scmp - 8 2 127 127 0
cmp3 scmp - 8 2 127 2 1
cmp3 scmp - 8 2 127 -2 1
cmp3 scmp - 8 2 127 P P
cmp3 scmp - 8 2 2 0 1
cmp3 scmp - 8 2 2 1 1
cmp3 scmp - 8 2 2 -1 1
cmp3 scmp - 8 2 2 -128 1
cmp3 scmp - 8 2 2 127 -1
cmp3 scmp - 8 2 2 2 0
cmp3 scmp - 8 2 2 -2 1
cmp3 scmp - 8 2 2 P P
cmp3 scmp - 8 2 -2 0 -1
cmp3 scmp - 8 2 -2 1 -1
cmp3 scmp - 8 2 -2 -1 -1
cmp3 scmp - 8 2 -2 -128 1
cmp3 scmp - 8 2 -2 127 -1
cmp3 scmp - 8 2 -2 2 -1
cmp3 scmp - 8 2 -2 -2 0
cmp3 scmp - 8 2 -2 P P
cmp3 scmp - 8 2 P 0 P
cmp3 scmp - 8 2 P 1 P
cmp3 scmp - 8 2 P -1 P
cmp3 scmp - 8 2 P -128 P
cmp3 scmp - 8 2 P 127 P
cmp3 scmp - 8 2 P 2 P
cmp3 scmp - 8 2 P -2 P
cmp3 scmp - 8 2 P P P
cmp3 ucmp - 8 8 0 0 0
cmp3 ucmp - 8 8 0 1 -1
cmp3 ucmp - 8 8 0 -1 -1
cmp3 ucmp - 8 8 0 -128 -1
cmp3 ucmp - 8 8 0 127 -1
cmp3 ucmp - 8 8 0 2 -1
cmp3 ucmp - 8 8 0 -2 -1
cmp3 ucmp - 8 8 0 P P
cmp3 ucmp - 8 8 1 0 1
cmp3 ucmp - 8 8 1 1 0
cmp3 ucmp - 8 8 1 -1 -1
cmp3 ucmp - 8 8 1 -128 -1
cmp3 ucmp - 8 8 1 127 -1
cmp3 ucmp - 8 8 1 2 -1
cmp3 ucmp - 8 8 1 -2 -1
cmp3 ucmp - 8 8 1 P P
cmp3 ucmp - 8 8 -1 0 1
cmp3 ucmp - 8 8 -1 1 1
cmp3 ucmp - 8 8 -1 -1 0
cmp3 ucmp - 8 8 -1 -128 1
cmp3 ucmp - 8 8 -1 127 1
cmp3 ucmp - 8 8 -1 2 1
cmp3 ucmp - 8 8 -1 -2 1
cmp3 ucmp - 8 8 -1 P P
cmp3 ucmp - 8 8 -128 0 1
cmp3 ucmp - 8 8 -128 1 1
cmp3 ucmp - 8 8 -128 -1 -1
cmp3 ucmp - 8 8 -128 -128 0
cmp3 ucmp - 8 8 -128 127 1
cmp3 ucmp - 8 8 -128 2 1
cmp3 ucmp - 8 8 -128 -2 -1
cmp3 ucmp - 8 8 -128 P P
cmp3 ucmp - 8 8 127 0 1
cmp3 ucmp - 8 8 127 1 1
cmp3 ucmp - 8 8 127 -1 -1
cmp3 ucmp - 8 8 127 -128 -1
cmp3 ucmp - 8 8 127 127 0
cmp3 ucmp - 8 8 127 2 1
cmp3 ucmp - 8 8 127 -2 -1
cmp3 ucmp - 8 8 127 P P
cmp3 ucmp - 8 8 2 0 1
cmp3 ucmp - 8 8 2 1 1
cmp3 ucmp - 8 8 2 -1 -1
cmp3 ucmp - 8 8 2 -128 -1
cmp3 ucmp - 8 8 2 127 -1
cmp3 ucmp - 8 8 2 2 0
cmp3 ucmp - 8 8 2 -2 -1
cmp3 ucmp - 8 8 2 P P
cmp3 ucmp - 8 8 -2 0 1
cmp3 ucmp - 8 8 -2 1 1
cmp3 ucmp - 8 8 -2 -1 -1
cmp3 ucmp - 8 8 -2 -128 1
cmp3 ucmp - 8 8 -2 127 1
cmp3 ucmp - 8 8 -2 2 1
cmp3 ucmp - 8 8 -2 -2 0
cmp3 ucmp - 8 8 -2 P P
cmp3 ucmp - 8 8 P 0 P
cmp3 ucmp - 8 8 P 1 P
cmp3 ucmp - 8 8 P -1 P
cmp3 ucmp - 8 8 P -128 P
cmp3 ucmp - 8 8 P 127 P
cmp3 ucmp - 8 8 P 2 P
cmp3 ucmp - 8 8 P -2 P
cmp3 ucmp - 8 8 P P P
cmp3 scmp - 8 8 0 0 0
cmp3 scmp - 8 8 0 1 -1
cmp3 scmp - 8 8 0 -1 1
cmp3 scmp - 8 8 0 -128 1
cmp3 scmp - 8 8 0 127 -1
cmp3 scmp - 8 8 0 2 -1
cmp3 scmp - 8 8 0 -2 1
cmp3 scmp - 8 8 0 P P
cmp3 scmp - 8 8 1 0 1
cmp3 scmp - 8 8 1 1 0
cmp3 scmp - 8 8 1 -1 1
cmp3 scmp - 8 8 1 -128 1
cmp3 scmp - 8 8 1 127 -1
cmp3 scmp - 8 8 1 2 -1
cmp3 scmp - 8 8 1 -2 1
cmp3 scmp - 8 8 1 P P
cmp3 scmp - 8 8 -1 0 -1
cmp3 scmp - 8 8 -1 1 -1
cmp3 scmp - 8 8 -1 -1 0
cmp3 scmp - 8 8 -1 -128 1
cmp3 scmp - 8 8 -1 127 -1
cmp3 scmp - 8 8 -1 2 -1
cmp3 scmp - 8 8 -1 -2 1
cmp3 scmp - 8 8 -1 P P
cmp3 scmp - 8 8 -128 0 -1
cmp3 scmp - 8 8 -128 1 -1
cmp3 scmp - 8 8 -128 -1 -1
cmp3 scmp - 8 8 -128 -128 0
cmp3 scmp - 8 8 -128 127 -1
cmp3 scmp - 8 8 -128 2 -1
cmp3 scmp - 8 8 -128 -2 -1
cmp3 scmp - 8 8 -128 P P
cmp3 scmp - 8 8 127 0 1
cmp3 scmp - 8 8 127 1 1
cmp3 scmp - 8 8 127 -1 1
cmp3 scmp - 8 8 127 -128 1
cmp3 scmp - 8 8 127 127 0
cmp3 scmp - 8 8 127 2 1
cmp3 scmp - 8 8 127 -2 1
cmp3 scmp - 8 8 127 P P
cmp3 scmp - 8 8 2 0 1
cmp3 scmp - 8 8 2 1 1
cmp3 scmp - 8 8 2 -1 1
cmp3 scmp - 8 8 2 -128 1
cmp3 scmp - 8 8 2 127 -1
cmp3 scmp - 8 8 2 2 0
cmp3 scmp - 8 8 2 -2 1
cmp3 scmp - 8 8 2 P P
cmp3 scmp - 8 8 -2 0 -1
cmp3 scmp - 8 8 -2 1 -1
cmp3 scmp - 8 8 -2 -1 -1
cmp3 scmp - 8 8 -2 -128 1
cmp3 scmp - 8 8 -2 127 -1
cmp3 scmp - 8 8 -2 2 -1
cmp3 scmp - 8 8 -2 -2 0
cmp3 scmp - 8 8 -2 P P
cmp3 scmp - 8 8 P 0 P
cmp3 scmp - 8 8 P 1 P
cmp3 scmp - 8 8 P -1 P
cmp3 scmp - 8 8 P -128 P
cmp3 scmp - 8 8 P 127 P
cmp3 scmp - 8 8 P 2 P
cmp3 scmp - 8 8 P -2 P
cmp3 scmp - 8 8 P P P
cmp3 ucmp - 32 2 0 0 0
cmp3 ucmp - 32 2 0 1 -1
cmp3 ucmp - 32 2 0 -1 -1
cmp3 ucmp - 32 2 0 -2147483648 -1
cmp3 ucmp - 32 2 0 2147483647 -1
cmp3 ucmp - 32 2 0 2 -1
cmp3 ucmp - 32 2 0 -2 -1
cmp3 ucmp - 32 2 0 P P
cmp3 ucmp - 32 2 1 0 1
cmp3 ucmp - 32 2 1 1 0
cmp3 ucmp - 32 2 1 -1 -1
cmp3 ucmp - 32 2 1 -2147483648 -1
cmp3 ucmp - 32 2 1 2147483647 -1
cmp3 ucmp - 32 2 1 2 -1
cmp3 ucmp - 32 2 1 -2 -1
cmp3 ucmp - 32 2 1 P P
cmp3 ucmp - 32 2 -1 0 1
cmp3 ucmp - 32 2 -1 1 1
cmp3 ucmp - 32 2 -1 -1 0
cmp3 ucmp - 32 2 -1 -2147483648 1
cmp3 ucmp - 32 2 -1 2147483647 1
cmp3 ucmp - 32 2 -1 2 1
cmp3 ucmp - 32 2 -1 -2 1
cmp3 ucmp - 32 2 -1 P P
cmp3 ucmp - 32 2 -2147483648 0 1
cmp3 ucmp - 32 2 -2147483648 1 1
cmp3 ucmp - 32 2 -2147483648 -1 -1
cmp3 ucmp - 32 2 -2147483648 -2147483648 0
cmp3 ucmp - 32 2 -2147483648 2147483647 1
cmp3 ucmp - 32 2 -2147483648 2 1
cmp3 ucmp - 32 2 -2147483648 -2 -1
cmp3 ucmp - 32 2 -2147483648 P P
cmp3 ucmp - 32 2 2147483647 0 1
cmp3 ucmp - 32 2 2147483647 1 1
cmp3 ucmp - 32 2 2147483647 -1 -1
cmp3 ucmp - 32 2 2147483647 -2147483648 -1
cmp3 ucmp - 32 2 2147483647 2147483647 0
cmp3 ucmp - 32 2 2147483647 2 1
cmp3 ucmp - 32 2 2147483647 -2 -1
cmp3 ucmp - 32 2 2147483647 P P
cmp3 ucmp - 32 2 2 0 1
cmp3 ucmp - 32 2 2 1 1
cmp3 ucmp - 32 2 2 -1 -1
cmp3 ucmp - 32 2 2 -2147483648 -1
cmp3 ucmp - 32 2 2 2147483647 -1
cmp3 ucmp - 32 2 2 2 0
cmp3 ucmp - 32 2 2 -2 -1
cmp3 ucmp - 32 2 2 P P
cmp3 ucmp - 32 2 -2 0 1
cmp3 ucmp - 32 2 -2 1 1
cmp3 ucmp - 32 2 -2 -1 -1
cmp3 ucmp - 32 2 -2 -2147483648 1
cmp3 ucmp - 32 2 -2 2147483647 1
cmp3 ucmp - 32 2 -2 2 1
cmp3 ucmp - 32 2 -2 -2 0
cmp3 ucmp - 32 2 -2 P P
cmp3 ucmp - 32 2 P 0 P
cmp3 ucmp - 32 2 P 1 P
cmp3 ucmp - 32 2 P -1 P
cmp3 ucmp - 32 2 P -2147483648 P
cmp3 ucmp - 32 2 P 2147483647 P
cmp3 ucmp - 32 2 P 2 P
cmp3 ucmp - 32 2 P -2 P
cmp3 ucmp - 32 2 P P P
cmp3 scmp - 32 2 0 0 0
cmp3 scmp - 32 2 0 1 -1
cmp3 scmp - 32 2 0 -1 1
cmp3 scmp - 32 2 0 -2147483648 1
cmp3 scmp - 32 2 0 2147483647 -1
cmp3 scmp - 32 2 0 2 -1
cmp3 scmp - 32 2 0 -2 1
cmp3 scmp - 32 2 0 P P
cmp3 scmp - 32 2 1 0 1
cmp3 scmp - 32 2 1 1 0
cmp3 scmp - 32 2 1 -1 1
cmp3 scmp - 32 2 1 -2147483648 1
cmp3 scmp - 32 2 1 2147483647 -1
cmp3 scmp - 32 2 1 2 -1
cmp3 scmp - 32 2 1 -2 1
cmp3 scmp - 32 2 1 P P
cmp3 scmp - 32 2 -1 0 -1
cmp3 scmp - 32 2 -1 1 -1
cmp3 scmp - 32 2 -1 -1 0
cmp3 scmp - 32 2 -1 -2147483648 1
cmp3 scmp - 32 2 -1 2147483647 -1
cmp3 scmp - 32 2 -1 2 -1
cmp3 scmp - 32 2 -1 -2 1
cmp3 scmp - 32 2 -1 P P
cmp3 scmp - 32 2 -2147483648 0 -1
cmp3 scmp - 32 2 -2147483648 1 -1
cmp3 scmp - 32 2 -2147483648 -1 -1
cmp3 scmp - 32 2 -2147483648 -2147483648 0
cmp3 scmp - 32 2 -2147483648 2147483647 -1
cmp3 scmp - 32 2 -2147483648 2 -1
cmp3 scmp - 32 2 -2147483648 -2 -1
cmp3 scmp - 32 2 -2147483648 P P
cmp3 scmp - 32 2 2147483647 0 1
cmp3 scmp - 32 2 2147483647 1 1
cmp3 scmp - 32 2 2147483647 -1 1
cmp3 scmp - 32 2 2147483647 -2147483648 1
cmp3 scmp - 32 2 2147483647 2147483647 0
cmp3 scmp - 32 2 2147483647 2 1
cmp3 scmp - 32 2 2147483647 -2 1
cmp3 scmp - 32 2 2147483647 P P
cmp3 scmp - 32 2 2 0 1
cmp3 scmp - 32 2 2 1 1
cmp3 scmp - 32 2 2 -1 1
cmp3 scmp - 32 2 2 -2147483648 1
cmp3 scmp - 32 2 2 2147483647 -1
cmp3 scmp - 32 2 2 2 0
cmp3 scmp - 32 2 2 -2 1
cmp3 scmp - 32 2 2 P P
cmp3 scmp - 32 2 -2 0 -1
cmp3 scmp - 32 2 -2 1 -1
cmp3 scmp - 32 2 -2 -1 -1
cmp3 scmp - 32 2 -2 -2147483648 1
cmp3 scmp - 32 2 -2 2147483647 -1
cmp3 scmp - 32 2 -2 2 -1
cmp3 scmp - 32 2 -2 -2 0
cmp3 scmp - 32 2 -2 P P
cmp3 scmp - 32 2 P 0 P
cmp3 scmp - 32 2 P 1 P
cmp3 scmp - 32 2 P -1 P
cmp3 scmp - 32 2 P -2147483648 P
cmp3 scmp - 32 2 P 2147483647 P
cmp3 scmp - 32 2 P 2 P
cmp3 scmp - 32 2 P -2 P
cmp3 scmp - 32 2 P P P
cmp3 ucmp - 32 32 0 0 0
cmp3 ucmp - 32 32 0 1 -1
cmp3 ucmp - 32 32 0 -1 -1
cmp3 ucmp - 32 32 0 -2147483648 -1
cmp3 ucmp - 32 32 0 2147483647 -1
cmp3 ucmp - 32 32 0 2 -1
cmp3 ucmp - 32 32 0 -2 -1
cmp3 ucmp - 32 32 0 P P
cmp3 ucmp - 32 32 1 0 1
cmp3 ucmp - 32 32 1 1 0
cmp3 ucmp - 32 32 1 -1 -1
cmp3 ucmp - 32 32 1 -2147483648 -1
cmp3 ucmp - 32 32 1 2147483647 -1
cmp3 ucmp - 32 32 1 2 -1
cmp3 ucmp - 32 32 1 -2 -1
cmp3 ucmp - 32 32 1 P P
cmp3 ucmp - 32 32 -1 0 1
cmp3 ucmp - 32 32 -1 1 1
cmp3 ucmp - 32 32 -1 -1 0
cmp3 ucmp - 32 32 -1 -2147483648 1
cmp3 ucmp - 32 32 -1 2147483647 1
cmp3 ucmp - 32 32 -1 2 1
cmp3 ucmp - 32 32 -1 -2 1
cmp3 ucmp - 32 32 -1 P P
cmp3 ucmp - 32 32 -2147483648 0 1
cmp3 ucmp - 32 32 -2147483648 1 1
cmp3 ucmp - 32 32 -2147483648 -1 -1
cmp3 ucmp - 32 32 -2147483648 -2147483648 0
cmp3 ucmp - 32 32 -2147483648 2147483647 1
cmp3 ucmp - 32 32 -2147483648 2 1
cmp3 ucmp - 32 32 -2147483648 -2 -1
cmp3 ucmp - 32 32 -2147483648 P P
cmp3 ucmp - 32 32 2147483647 0 1
cmp3 ucmp - 32 32 2147483647 1 1
cmp3 ucmp - 32 32 2147483647 -1 -1
cmp3 ucmp - 32 32 2147483647 -2147483648 -1
cmp3 ucmp - 32 32 2147483647 2147483647 0
cmp3 ucmp - 32 32 2147483647 2 1
cmp3 ucmp - 32 32 2147483647 -2 -1
cmp3 ucmp - 32 32 2147483647 P P
cmp3 ucmp - 32 32 2 0 1
cmp3 ucmp - 32 32 2 1 1
cmp3 ucmp - 32 32 2 -1 -1
cmp3 ucmp - 32 32 2 -2147483648 -1
cmp3 ucmp - 32 32 2 2147483647 -1
cmp3 ucmp - 32 32 2 2 0
cmp3 ucmp - 32 32 2 -2 -1
cmp3 ucmp - 32 32 2 P P
cmp3 ucmp - 32 32 -2 0 1
cmp3 ucmp - 32 32 -2 1 1
cmp3 ucmp - 32 32 -2 -1 -1
cmp3 ucmp - 32 32 -2 -2147483648 1
cmp3 ucmp - 32 32 -2 2147483647 1
cmp3 ucmp - 32 32 -2 2 1
cmp3 ucmp - 32 32 -2 -2 0
cmp3 ucmp - 32 32 -2 P P
cmp3 ucmp - 32 32 P 0 P
cmp3 ucmp - 32 32 P 1 P
cmp3 ucmp - 32 32 P -1 P
cmp3 ucmp - 32 32 P -2147483648 P
cmp3 ucmp - 32 32 P 2147483647 P
cmp3 ucmp - 32 32 P 2 P
cmp3 ucmp - 32 32 P -2 P
cmp3 ucmp - 32 32 P P P
cmp3 scmp - 32 32 0 0 0
cmp3 scmp - 32 32 0 1 -1
cmp3 scmp - 32 32 0 -1 1
cmp3 scmp - 32 32 0 -2147483648 1
cmp3 scmp - 32 32 0 2147483647 -1
cmp3 scmp - 32 32 0 2 -1
cmp3 scmp - 32 32 0 -2 1
cmp3 scmp - 32 32 0 P P
cmp3 scmp - 32 32 1 0 1
cmp3 scmp - 32 32 1 1 0
cmp3 scmp - 32 32 1 -1 1
cmp3 scmp - 32 32 1 -2147483648 1
cmp3 scmp - 32 32 1 2147483647 -1
cmp3 scmp - 32 32 1 2 -1
cmp3 scmp - 32 32 1 -2 1
cmp3 scmp - 32 32 1 P P
cmp3 scmp - 32 32 -1 0 -1
cmp3 scmp - 32 32 -1 1 -1
cmp3 scmp - 32 32 -1 -1 0
cmp3 scmp - 32 32 -1 -2147483648 1
cmp3 scmp - 32 32 -1 2147483647 -1
cmp3 scmp - 32 32 -1 2 -1
cmp3 scmp - 32 32 -1 -2 1
cmp3 scmp - 32 32 -1 P P
cmp3 scmp - 32 32 -2147483648 0 -1
cmp3 scmp - 32 32 -2147483648 1 -1
cmp3 scmp - 32 32 -2147483648 -1 -1
cmp3 scmp - 32 32 -2147483648 -2147483648 0
cmp3 scmp - 32 32 -2147483648 2147483647 -1
cmp3 scmp - 32 32 -2147483648 2 -1
cmp3 scmp - 32 32 -2147483648 -2 -1
cmp3 scmp - 32 32 -2147483648 P P
cmp3 scmp - 32 32 2147483647 0 1
cmp3 scmp - 32 32 2147483647 1 1
cmp3 scmp - 32 32 2147483647 -1 1
cmp3 scmp - 32 32 2147483647 -2147483648 1
cmp3 scmp - 32 32 2147483647 2147483647 0
cmp3 scmp - 32 32 2147483647 2 1
cmp3 scmp - 32 32 2147483647 -2 1
cmp3 scmp - 32 32 2147483647 P P
"

#guard failures table46 == []

def table47 : String := "
cmp3 scmp - 32 32 2 0 1
cmp3 scmp - 32 32 2 1 1
cmp3 scmp - 32 32 2 -1 1
cmp3 scmp - 32 32 2 -2147483648 1
cmp3 scmp - 32 32 2 2147483647 -1
cmp3 scmp - 32 32 2 2 0
cmp3 scmp - 32 32 2 -2 1
cmp3 scmp - 32 32 2 P P
cmp3 scmp - 32 32 -2 0 -1
cmp3 scmp - 32 32 -2 1 -1
cmp3 scmp - 32 32 -2 -1 -1
cmp3 scmp - 32 32 -2 -2147483648 1
cmp3 scmp - 32 32 -2 2147483647 -1
cmp3 scmp - 32 32 -2 2 -1
cmp3 scmp - 32 32 -2 -2 0
cmp3 scmp - 32 32 -2 P P
cmp3 scmp - 32 32 P 0 P
cmp3 scmp - 32 32 P 1 P
cmp3 scmp - 32 32 P -1 P
cmp3 scmp - 32 32 P -2147483648 P
cmp3 scmp - 32 32 P 2147483647 P
cmp3 scmp - 32 32 P 2 P
cmp3 scmp - 32 32 P -2 P
cmp3 scmp - 32 32 P P P
cmp3 ucmp - 64 8 0 0 0
cmp3 ucmp - 64 8 0 1 -1
cmp3 ucmp - 64 8 0 -1 -1
cmp3 ucmp - 64 8 0 -9223372036854775808 -1
cmp3 ucmp - 64 8 0 9223372036854775807 -1
cmp3 ucmp - 64 8 0 2 -1
cmp3 ucmp - 64 8 0 -2 -1
cmp3 ucmp - 64 8 0 P P
cmp3 ucmp - 64 8 1 0 1
cmp3 ucmp - 64 8 1 1 0
cmp3 ucmp - 64 8 1 -1 -1
cmp3 ucmp - 64 8 1 -9223372036854775808 -1
cmp3 ucmp - 64 8 1 9223372036854775807 -1
cmp3 ucmp - 64 8 1 2 -1
cmp3 ucmp - 64 8 1 -2 -1
cmp3 ucmp - 64 8 1 P P
cmp3 ucmp - 64 8 -1 0 1
cmp3 ucmp - 64 8 -1 1 1
cmp3 ucmp - 64 8 -1 -1 0
cmp3 ucmp - 64 8 -1 -9223372036854775808 1
cmp3 ucmp - 64 8 -1 9223372036854775807 1
cmp3 ucmp - 64 8 -1 2 1
cmp3 ucmp - 64 8 -1 -2 1
cmp3 ucmp - 64 8 -1 P P
cmp3 ucmp - 64 8 -9223372036854775808 0 1
cmp3 ucmp - 64 8 -9223372036854775808 1 1
cmp3 ucmp - 64 8 -9223372036854775808 -1 -1
cmp3 ucmp - 64 8 -9223372036854775808 -9223372036854775808 0
cmp3 ucmp - 64 8 -9223372036854775808 9223372036854775807 1
cmp3 ucmp - 64 8 -9223372036854775808 2 1
cmp3 ucmp - 64 8 -9223372036854775808 -2 -1
cmp3 ucmp - 64 8 -9223372036854775808 P P
cmp3 ucmp - 64 8 9223372036854775807 0 1
cmp3 ucmp - 64 8 9223372036854775807 1 1
cmp3 ucmp - 64 8 9223372036854775807 -1 -1
cmp3 ucmp - 64 8 9223372036854775807 -9223372036854775808 -1
cmp3 ucmp - 64 8 9223372036854775807 9223372036854775807 0
cmp3 ucmp - 64 8 9223372036854775807 2 1
cmp3 ucmp - 64 8 9223372036854775807 -2 -1
cmp3 ucmp - 64 8 9223372036854775807 P P
cmp3 ucmp - 64 8 2 0 1
cmp3 ucmp - 64 8 2 1 1
cmp3 ucmp - 64 8 2 -1 -1
cmp3 ucmp - 64 8 2 -9223372036854775808 -1
cmp3 ucmp - 64 8 2 9223372036854775807 -1
cmp3 ucmp - 64 8 2 2 0
cmp3 ucmp - 64 8 2 -2 -1
cmp3 ucmp - 64 8 2 P P
cmp3 ucmp - 64 8 -2 0 1
cmp3 ucmp - 64 8 -2 1 1
cmp3 ucmp - 64 8 -2 -1 -1
cmp3 ucmp - 64 8 -2 -9223372036854775808 1
cmp3 ucmp - 64 8 -2 9223372036854775807 1
cmp3 ucmp - 64 8 -2 2 1
cmp3 ucmp - 64 8 -2 -2 0
cmp3 ucmp - 64 8 -2 P P
cmp3 ucmp - 64 8 P 0 P
cmp3 ucmp - 64 8 P 1 P
cmp3 ucmp - 64 8 P -1 P
cmp3 ucmp - 64 8 P -9223372036854775808 P
cmp3 ucmp - 64 8 P 9223372036854775807 P
cmp3 ucmp - 64 8 P 2 P
cmp3 ucmp - 64 8 P -2 P
cmp3 ucmp - 64 8 P P P
cmp3 scmp - 64 8 0 0 0
cmp3 scmp - 64 8 0 1 -1
cmp3 scmp - 64 8 0 -1 1
cmp3 scmp - 64 8 0 -9223372036854775808 1
cmp3 scmp - 64 8 0 9223372036854775807 -1
cmp3 scmp - 64 8 0 2 -1
cmp3 scmp - 64 8 0 -2 1
cmp3 scmp - 64 8 0 P P
cmp3 scmp - 64 8 1 0 1
cmp3 scmp - 64 8 1 1 0
cmp3 scmp - 64 8 1 -1 1
cmp3 scmp - 64 8 1 -9223372036854775808 1
cmp3 scmp - 64 8 1 9223372036854775807 -1
cmp3 scmp - 64 8 1 2 -1
cmp3 scmp - 64 8 1 -2 1
cmp3 scmp - 64 8 1 P P
cmp3 scmp - 64 8 -1 0 -1
cmp3 scmp - 64 8 -1 1 -1
cmp3 scmp - 64 8 -1 -1 0
cmp3 scmp - 64 8 -1 -9223372036854775808 1
cmp3 scmp - 64 8 -1 9223372036854775807 -1
cmp3 scmp - 64 8 -1 2 -1
cmp3 scmp - 64 8 -1 -2 1
cmp3 scmp - 64 8 -1 P P
cmp3 scmp - 64 8 -9223372036854775808 0 -1
cmp3 scmp - 64 8 -9223372036854775808 1 -1
cmp3 scmp - 64 8 -9223372036854775808 -1 -1
cmp3 scmp - 64 8 -9223372036854775808 -9223372036854775808 0
cmp3 scmp - 64 8 -9223372036854775808 9223372036854775807 -1
cmp3 scmp - 64 8 -9223372036854775808 2 -1
cmp3 scmp - 64 8 -9223372036854775808 -2 -1
cmp3 scmp - 64 8 -9223372036854775808 P P
cmp3 scmp - 64 8 9223372036854775807 0 1
cmp3 scmp - 64 8 9223372036854775807 1 1
cmp3 scmp - 64 8 9223372036854775807 -1 1
cmp3 scmp - 64 8 9223372036854775807 -9223372036854775808 1
cmp3 scmp - 64 8 9223372036854775807 9223372036854775807 0
cmp3 scmp - 64 8 9223372036854775807 2 1
cmp3 scmp - 64 8 9223372036854775807 -2 1
cmp3 scmp - 64 8 9223372036854775807 P P
cmp3 scmp - 64 8 2 0 1
cmp3 scmp - 64 8 2 1 1
cmp3 scmp - 64 8 2 -1 1
cmp3 scmp - 64 8 2 -9223372036854775808 1
cmp3 scmp - 64 8 2 9223372036854775807 -1
cmp3 scmp - 64 8 2 2 0
cmp3 scmp - 64 8 2 -2 1
cmp3 scmp - 64 8 2 P P
cmp3 scmp - 64 8 -2 0 -1
cmp3 scmp - 64 8 -2 1 -1
cmp3 scmp - 64 8 -2 -1 -1
cmp3 scmp - 64 8 -2 -9223372036854775808 1
cmp3 scmp - 64 8 -2 9223372036854775807 -1
cmp3 scmp - 64 8 -2 2 -1
cmp3 scmp - 64 8 -2 -2 0
cmp3 scmp - 64 8 -2 P P
cmp3 scmp - 64 8 P 0 P
cmp3 scmp - 64 8 P 1 P
cmp3 scmp - 64 8 P -1 P
cmp3 scmp - 64 8 P -9223372036854775808 P
cmp3 scmp - 64 8 P 9223372036854775807 P
cmp3 scmp - 64 8 P 2 P
cmp3 scmp - 64 8 P -2 P
cmp3 scmp - 64 8 P P P
cmp3 ucmp - 5 3 0 0 0
cmp3 ucmp - 5 3 0 1 -1
cmp3 ucmp - 5 3 0 -1 -1
cmp3 ucmp - 5 3 0 -16 -1
cmp3 ucmp - 5 3 0 15 -1
cmp3 ucmp - 5 3 0 P P
cmp3 ucmp - 5 3 1 0 1
cmp3 ucmp - 5 3 1 1 0
cmp3 ucmp - 5 3 1 -1 -1
cmp3 ucmp - 5 3 1 -16 -1
cmp3 ucmp - 5 3 1 15 -1
cmp3 ucmp - 5 3 1 P P
cmp3 ucmp - 5 3 -1 0 1
cmp3 ucmp - 5 3 -1 1 1
cmp3 ucmp - 5 3 -1 -1 0
cmp3 ucmp - 5 3 -1 -16 1
cmp3 ucmp - 5 3 -1 15 1
cmp3 ucmp - 5 3 -1 P P
cmp3 ucmp - 5 3 -16 0 1
cmp3 ucmp - 5 3 -16 1 1
cmp3 ucmp - 5 3 -16 -1 -1
cmp3 ucmp - 5 3 -16 -16 0
cmp3 ucmp - 5 3 -16 15 1
cmp3 ucmp - 5 3 -16 P P
cmp3 ucmp - 5 3 15 0 1
cmp3 ucmp - 5 3 15 1 1
cmp3 ucmp - 5 3 15 -1 -1
cmp3 ucmp - 5 3 15 -16 -1
cmp3 ucmp - 5 3 15 15 0
cmp3 ucmp - 5 3 15 P P
cmp3 ucmp - 5 3 P 0 P
cmp3 ucmp - 5 3 P 1 P
cmp3 ucmp - 5 3 P -1 P
cmp3 ucmp - 5 3 P -16 P
cmp3 ucmp - 5 3 P 15 P
cmp3 ucmp - 5 3 P P P
cmp3 scmp - 5 3 0 0 0
cmp3 scmp - 5 3 0 1 -1
cmp3 scmp - 5 3 0 -1 1
cmp3 scmp - 5 3 0 -16 1
cmp3 scmp - 5 3 0 15 -1
cmp3 scmp - 5 3 0 P P
cmp3 scmp - 5 3 1 0 1
cmp3 scmp - 5 3 1 1 0
cmp3 scmp - 5 3 1 -1 1
cmp3 scmp - 5 3 1 -16 1
cmp3 scmp - 5 3 1 15 -1
cmp3 scmp - 5 3 1 P P
cmp3 scmp - 5 3 -1 0 -1
cmp3 scmp - 5 3 -1 1 -1
cmp3 scmp - 5 3 -1 -1 0
cmp3 scmp - 5 3 -1 -16 1
cmp3 scmp - 5 3 -1 15 -1
cmp3 scmp - 5 3 -1 P P
cmp3 scmp - 5 3 -16 0 -1
cmp3 scmp - 5 3 -16 1 -1
cmp3 scmp - 5 3 -16 -1 -1
cmp3 scmp - 5 3 -16 -16 0
cmp3 scmp - 5 3 -16 15 -1
cmp3 scmp - 5 3 -16 P P
cmp3 scmp - 5 3 15 0 1
cmp3 scmp - 5 3 15 1 1
cmp3 scmp - 5 3 15 -1 1
cmp3 scmp - 5 3 15 -16 1
cmp3 scmp - 5 3 15 15 0
cmp3 scmp - 5 3 15 P P
cmp3 scmp - 5 3 P 0 P
cmp3 scmp - 5 3 P 1 P
cmp3 scmp - 5 3 P -1 P
cmp3 scmp - 5 3 P -16 P
cmp3 scmp - 5 3 P 15 P
cmp3 scmp - 5 3 P P P
"

#guard failures table47 == []

end LLVM2Lean.Validations.Value.Llubi
