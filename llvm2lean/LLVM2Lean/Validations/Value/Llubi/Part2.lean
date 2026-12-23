import LLVM2Lean.Validations.Value.LlubiHarness

/-!
# The llubi-checked table (generated), part 2

Each case was run through llubi (LLVM 23.1.6, `--verbose`) by
`LLVM2Lean/Validations/Value/llubi_gen.py`; do not edit by hand. Format and evaluator:
`LLVM2Lean/Validations/Value/LlubiHarness.lean`.
-/

namespace LLVM2Lean.Validations.Value.Llubi

def table24 : String := "
bin and - 128 170141183460469231731687303715884105727 0 0
bin and - 128 170141183460469231731687303715884105727 1 1
bin and - 128 170141183460469231731687303715884105727 -1 170141183460469231731687303715884105727
bin and - 128 170141183460469231731687303715884105727 -170141183460469231731687303715884105728 0
bin and - 128 170141183460469231731687303715884105727 170141183460469231731687303715884105727 170141183460469231731687303715884105727
bin and - 128 170141183460469231731687303715884105727 P P
bin and - 128 P 0 P
bin and - 128 P 1 P
bin and - 128 P -1 P
bin and - 128 P -170141183460469231731687303715884105728 P
bin and - 128 P 170141183460469231731687303715884105727 P
bin and - 128 P P P
bin or - 128 0 0 0
bin or - 128 0 1 1
bin or - 128 0 -1 -1
bin or - 128 0 -170141183460469231731687303715884105728 -170141183460469231731687303715884105728
bin or - 128 0 170141183460469231731687303715884105727 170141183460469231731687303715884105727
bin or - 128 0 P P
bin or - 128 1 0 1
bin or - 128 1 1 1
bin or - 128 1 -1 -1
bin or - 128 1 -170141183460469231731687303715884105728 -170141183460469231731687303715884105727
bin or - 128 1 170141183460469231731687303715884105727 170141183460469231731687303715884105727
bin or - 128 1 P P
bin or - 128 -1 0 -1
bin or - 128 -1 1 -1
bin or - 128 -1 -1 -1
bin or - 128 -1 -170141183460469231731687303715884105728 -1
bin or - 128 -1 170141183460469231731687303715884105727 -1
bin or - 128 -1 P P
bin or - 128 -170141183460469231731687303715884105728 0 -170141183460469231731687303715884105728
bin or - 128 -170141183460469231731687303715884105728 1 -170141183460469231731687303715884105727
bin or - 128 -170141183460469231731687303715884105728 -1 -1
bin or - 128 -170141183460469231731687303715884105728 -170141183460469231731687303715884105728 -170141183460469231731687303715884105728
bin or - 128 -170141183460469231731687303715884105728 170141183460469231731687303715884105727 -1
bin or - 128 -170141183460469231731687303715884105728 P P
bin or - 128 170141183460469231731687303715884105727 0 170141183460469231731687303715884105727
bin or - 128 170141183460469231731687303715884105727 1 170141183460469231731687303715884105727
bin or - 128 170141183460469231731687303715884105727 -1 -1
bin or - 128 170141183460469231731687303715884105727 -170141183460469231731687303715884105728 -1
bin or - 128 170141183460469231731687303715884105727 170141183460469231731687303715884105727 170141183460469231731687303715884105727
bin or - 128 170141183460469231731687303715884105727 P P
bin or - 128 P 0 P
bin or - 128 P 1 P
bin or - 128 P -1 P
bin or - 128 P -170141183460469231731687303715884105728 P
bin or - 128 P 170141183460469231731687303715884105727 P
bin or - 128 P P P
bin or disjoint 128 0 0 0
bin or disjoint 128 0 1 1
bin or disjoint 128 0 -1 -1
bin or disjoint 128 0 -170141183460469231731687303715884105728 -170141183460469231731687303715884105728
bin or disjoint 128 0 170141183460469231731687303715884105727 170141183460469231731687303715884105727
bin or disjoint 128 0 P P
bin or disjoint 128 1 0 1
bin or disjoint 128 1 1 P
bin or disjoint 128 1 -1 P
bin or disjoint 128 1 -170141183460469231731687303715884105728 -170141183460469231731687303715884105727
bin or disjoint 128 1 170141183460469231731687303715884105727 P
bin or disjoint 128 1 P P
bin or disjoint 128 -1 0 -1
bin or disjoint 128 -1 1 P
bin or disjoint 128 -1 -1 P
bin or disjoint 128 -1 -170141183460469231731687303715884105728 P
bin or disjoint 128 -1 170141183460469231731687303715884105727 P
bin or disjoint 128 -1 P P
bin or disjoint 128 -170141183460469231731687303715884105728 0 -170141183460469231731687303715884105728
bin or disjoint 128 -170141183460469231731687303715884105728 1 -170141183460469231731687303715884105727
bin or disjoint 128 -170141183460469231731687303715884105728 -1 P
bin or disjoint 128 -170141183460469231731687303715884105728 -170141183460469231731687303715884105728 P
bin or disjoint 128 -170141183460469231731687303715884105728 170141183460469231731687303715884105727 -1
bin or disjoint 128 -170141183460469231731687303715884105728 P P
bin or disjoint 128 170141183460469231731687303715884105727 0 170141183460469231731687303715884105727
bin or disjoint 128 170141183460469231731687303715884105727 1 P
bin or disjoint 128 170141183460469231731687303715884105727 -1 P
bin or disjoint 128 170141183460469231731687303715884105727 -170141183460469231731687303715884105728 -1
bin or disjoint 128 170141183460469231731687303715884105727 170141183460469231731687303715884105727 P
bin or disjoint 128 170141183460469231731687303715884105727 P P
bin or disjoint 128 P 0 P
bin or disjoint 128 P 1 P
bin or disjoint 128 P -1 P
bin or disjoint 128 P -170141183460469231731687303715884105728 P
bin or disjoint 128 P 170141183460469231731687303715884105727 P
bin or disjoint 128 P P P
bin xor - 128 0 0 0
bin xor - 128 0 1 1
bin xor - 128 0 -1 -1
bin xor - 128 0 -170141183460469231731687303715884105728 -170141183460469231731687303715884105728
bin xor - 128 0 170141183460469231731687303715884105727 170141183460469231731687303715884105727
bin xor - 128 0 P P
bin xor - 128 1 0 1
bin xor - 128 1 1 0
bin xor - 128 1 -1 -2
bin xor - 128 1 -170141183460469231731687303715884105728 -170141183460469231731687303715884105727
bin xor - 128 1 170141183460469231731687303715884105727 170141183460469231731687303715884105726
bin xor - 128 1 P P
bin xor - 128 -1 0 -1
bin xor - 128 -1 1 -2
bin xor - 128 -1 -1 0
bin xor - 128 -1 -170141183460469231731687303715884105728 170141183460469231731687303715884105727
bin xor - 128 -1 170141183460469231731687303715884105727 -170141183460469231731687303715884105728
bin xor - 128 -1 P P
bin xor - 128 -170141183460469231731687303715884105728 0 -170141183460469231731687303715884105728
bin xor - 128 -170141183460469231731687303715884105728 1 -170141183460469231731687303715884105727
bin xor - 128 -170141183460469231731687303715884105728 -1 170141183460469231731687303715884105727
bin xor - 128 -170141183460469231731687303715884105728 -170141183460469231731687303715884105728 0
bin xor - 128 -170141183460469231731687303715884105728 170141183460469231731687303715884105727 -1
bin xor - 128 -170141183460469231731687303715884105728 P P
bin xor - 128 170141183460469231731687303715884105727 0 170141183460469231731687303715884105727
bin xor - 128 170141183460469231731687303715884105727 1 170141183460469231731687303715884105726
bin xor - 128 170141183460469231731687303715884105727 -1 -170141183460469231731687303715884105728
bin xor - 128 170141183460469231731687303715884105727 -170141183460469231731687303715884105728 -1
bin xor - 128 170141183460469231731687303715884105727 170141183460469231731687303715884105727 0
bin xor - 128 170141183460469231731687303715884105727 P P
bin xor - 128 P 0 P
bin xor - 128 P 1 P
bin xor - 128 P -1 P
bin xor - 128 P -170141183460469231731687303715884105728 P
bin xor - 128 P 170141183460469231731687303715884105727 P
bin xor - 128 P P P
icmp eq - 1 0 0 1
icmp eq - 1 0 -1 0
icmp eq - 1 0 P P
icmp eq - 1 -1 0 0
icmp eq - 1 -1 -1 1
icmp eq - 1 -1 P P
icmp eq - 1 P 0 P
icmp eq - 1 P -1 P
icmp eq - 1 P P P
icmp eq samesign 1 0 0 1
icmp eq samesign 1 0 -1 P
icmp eq samesign 1 0 P P
icmp eq samesign 1 -1 0 P
icmp eq samesign 1 -1 -1 1
icmp eq samesign 1 -1 P P
icmp eq samesign 1 P 0 P
icmp eq samesign 1 P -1 P
icmp eq samesign 1 P P P
icmp ne - 1 0 0 0
icmp ne - 1 0 -1 1
icmp ne - 1 0 P P
icmp ne - 1 -1 0 1
icmp ne - 1 -1 -1 0
icmp ne - 1 -1 P P
icmp ne - 1 P 0 P
icmp ne - 1 P -1 P
icmp ne - 1 P P P
icmp ne samesign 1 0 0 0
icmp ne samesign 1 0 -1 P
icmp ne samesign 1 0 P P
icmp ne samesign 1 -1 0 P
icmp ne samesign 1 -1 -1 0
icmp ne samesign 1 -1 P P
icmp ne samesign 1 P 0 P
icmp ne samesign 1 P -1 P
icmp ne samesign 1 P P P
icmp ugt - 1 0 0 0
icmp ugt - 1 0 -1 0
icmp ugt - 1 0 P P
icmp ugt - 1 -1 0 1
icmp ugt - 1 -1 -1 0
icmp ugt - 1 -1 P P
icmp ugt - 1 P 0 P
icmp ugt - 1 P -1 P
icmp ugt - 1 P P P
icmp ugt samesign 1 0 0 0
icmp ugt samesign 1 0 -1 P
icmp ugt samesign 1 0 P P
icmp ugt samesign 1 -1 0 P
icmp ugt samesign 1 -1 -1 0
icmp ugt samesign 1 -1 P P
icmp ugt samesign 1 P 0 P
icmp ugt samesign 1 P -1 P
icmp ugt samesign 1 P P P
icmp uge - 1 0 0 1
icmp uge - 1 0 -1 0
icmp uge - 1 0 P P
icmp uge - 1 -1 0 1
icmp uge - 1 -1 -1 1
icmp uge - 1 -1 P P
icmp uge - 1 P 0 P
icmp uge - 1 P -1 P
icmp uge - 1 P P P
icmp uge samesign 1 0 0 1
icmp uge samesign 1 0 -1 P
icmp uge samesign 1 0 P P
icmp uge samesign 1 -1 0 P
icmp uge samesign 1 -1 -1 1
icmp uge samesign 1 -1 P P
icmp uge samesign 1 P 0 P
icmp uge samesign 1 P -1 P
icmp uge samesign 1 P P P
icmp ult - 1 0 0 0
icmp ult - 1 0 -1 1
icmp ult - 1 0 P P
icmp ult - 1 -1 0 0
icmp ult - 1 -1 -1 0
icmp ult - 1 -1 P P
icmp ult - 1 P 0 P
icmp ult - 1 P -1 P
icmp ult - 1 P P P
icmp ult samesign 1 0 0 0
icmp ult samesign 1 0 -1 P
icmp ult samesign 1 0 P P
icmp ult samesign 1 -1 0 P
icmp ult samesign 1 -1 -1 0
icmp ult samesign 1 -1 P P
icmp ult samesign 1 P 0 P
icmp ult samesign 1 P -1 P
icmp ult samesign 1 P P P
icmp ule - 1 0 0 1
icmp ule - 1 0 -1 1
icmp ule - 1 0 P P
icmp ule - 1 -1 0 0
icmp ule - 1 -1 -1 1
icmp ule - 1 -1 P P
icmp ule - 1 P 0 P
icmp ule - 1 P -1 P
icmp ule - 1 P P P
icmp ule samesign 1 0 0 1
icmp ule samesign 1 0 -1 P
icmp ule samesign 1 0 P P
icmp ule samesign 1 -1 0 P
icmp ule samesign 1 -1 -1 1
icmp ule samesign 1 -1 P P
icmp ule samesign 1 P 0 P
icmp ule samesign 1 P -1 P
icmp ule samesign 1 P P P
icmp sgt - 1 0 0 0
icmp sgt - 1 0 -1 1
icmp sgt - 1 0 P P
icmp sgt - 1 -1 0 0
icmp sgt - 1 -1 -1 0
icmp sgt - 1 -1 P P
icmp sgt - 1 P 0 P
icmp sgt - 1 P -1 P
icmp sgt - 1 P P P
icmp sgt samesign 1 0 0 0
icmp sgt samesign 1 0 -1 P
icmp sgt samesign 1 0 P P
icmp sgt samesign 1 -1 0 P
icmp sgt samesign 1 -1 -1 0
icmp sgt samesign 1 -1 P P
icmp sgt samesign 1 P 0 P
icmp sgt samesign 1 P -1 P
icmp sgt samesign 1 P P P
icmp sge - 1 0 0 1
icmp sge - 1 0 -1 1
icmp sge - 1 0 P P
icmp sge - 1 -1 0 0
icmp sge - 1 -1 -1 1
icmp sge - 1 -1 P P
icmp sge - 1 P 0 P
icmp sge - 1 P -1 P
icmp sge - 1 P P P
icmp sge samesign 1 0 0 1
icmp sge samesign 1 0 -1 P
icmp sge samesign 1 0 P P
icmp sge samesign 1 -1 0 P
icmp sge samesign 1 -1 -1 1
icmp sge samesign 1 -1 P P
icmp sge samesign 1 P 0 P
icmp sge samesign 1 P -1 P
icmp sge samesign 1 P P P
icmp slt - 1 0 0 0
icmp slt - 1 0 -1 0
icmp slt - 1 0 P P
icmp slt - 1 -1 0 1
icmp slt - 1 -1 -1 0
icmp slt - 1 -1 P P
icmp slt - 1 P 0 P
icmp slt - 1 P -1 P
icmp slt - 1 P P P
icmp slt samesign 1 0 0 0
icmp slt samesign 1 0 -1 P
icmp slt samesign 1 0 P P
icmp slt samesign 1 -1 0 P
icmp slt samesign 1 -1 -1 0
icmp slt samesign 1 -1 P P
icmp slt samesign 1 P 0 P
icmp slt samesign 1 P -1 P
icmp slt samesign 1 P P P
icmp sle - 1 0 0 1
icmp sle - 1 0 -1 0
icmp sle - 1 0 P P
icmp sle - 1 -1 0 1
icmp sle - 1 -1 -1 1
icmp sle - 1 -1 P P
icmp sle - 1 P 0 P
icmp sle - 1 P -1 P
icmp sle - 1 P P P
icmp sle samesign 1 0 0 1
icmp sle samesign 1 0 -1 P
icmp sle samesign 1 0 P P
icmp sle samesign 1 -1 0 P
icmp sle samesign 1 -1 -1 1
icmp sle samesign 1 -1 P P
icmp sle samesign 1 P 0 P
icmp sle samesign 1 P -1 P
icmp sle samesign 1 P P P
icmp eq - 8 0 0 1
icmp eq - 8 0 1 0
icmp eq - 8 0 -1 0
icmp eq - 8 0 -128 0
icmp eq - 8 0 127 0
icmp eq - 8 0 P P
icmp eq - 8 1 0 0
icmp eq - 8 1 1 1
icmp eq - 8 1 -1 0
icmp eq - 8 1 -128 0
icmp eq - 8 1 127 0
icmp eq - 8 1 P P
icmp eq - 8 -1 0 0
icmp eq - 8 -1 1 0
icmp eq - 8 -1 -1 1
icmp eq - 8 -1 -128 0
icmp eq - 8 -1 127 0
icmp eq - 8 -1 P P
icmp eq - 8 -128 0 0
icmp eq - 8 -128 1 0
icmp eq - 8 -128 -1 0
icmp eq - 8 -128 -128 1
icmp eq - 8 -128 127 0
icmp eq - 8 -128 P P
icmp eq - 8 127 0 0
icmp eq - 8 127 1 0
icmp eq - 8 127 -1 0
icmp eq - 8 127 -128 0
icmp eq - 8 127 127 1
icmp eq - 8 127 P P
icmp eq - 8 P 0 P
icmp eq - 8 P 1 P
icmp eq - 8 P -1 P
icmp eq - 8 P -128 P
icmp eq - 8 P 127 P
icmp eq - 8 P P P
icmp eq samesign 8 0 0 1
icmp eq samesign 8 0 1 0
icmp eq samesign 8 0 -1 P
icmp eq samesign 8 0 -128 P
icmp eq samesign 8 0 127 0
icmp eq samesign 8 0 P P
icmp eq samesign 8 1 0 0
icmp eq samesign 8 1 1 1
icmp eq samesign 8 1 -1 P
icmp eq samesign 8 1 -128 P
icmp eq samesign 8 1 127 0
icmp eq samesign 8 1 P P
icmp eq samesign 8 -1 0 P
icmp eq samesign 8 -1 1 P
icmp eq samesign 8 -1 -1 1
icmp eq samesign 8 -1 -128 0
icmp eq samesign 8 -1 127 P
icmp eq samesign 8 -1 P P
icmp eq samesign 8 -128 0 P
icmp eq samesign 8 -128 1 P
icmp eq samesign 8 -128 -1 0
icmp eq samesign 8 -128 -128 1
icmp eq samesign 8 -128 127 P
icmp eq samesign 8 -128 P P
icmp eq samesign 8 127 0 0
icmp eq samesign 8 127 1 0
icmp eq samesign 8 127 -1 P
icmp eq samesign 8 127 -128 P
icmp eq samesign 8 127 127 1
icmp eq samesign 8 127 P P
icmp eq samesign 8 P 0 P
icmp eq samesign 8 P 1 P
icmp eq samesign 8 P -1 P
icmp eq samesign 8 P -128 P
icmp eq samesign 8 P 127 P
icmp eq samesign 8 P P P
icmp ne - 8 0 0 0
icmp ne - 8 0 1 1
icmp ne - 8 0 -1 1
icmp ne - 8 0 -128 1
icmp ne - 8 0 127 1
icmp ne - 8 0 P P
icmp ne - 8 1 0 1
icmp ne - 8 1 1 0
icmp ne - 8 1 -1 1
icmp ne - 8 1 -128 1
icmp ne - 8 1 127 1
icmp ne - 8 1 P P
icmp ne - 8 -1 0 1
icmp ne - 8 -1 1 1
icmp ne - 8 -1 -1 0
icmp ne - 8 -1 -128 1
icmp ne - 8 -1 127 1
icmp ne - 8 -1 P P
icmp ne - 8 -128 0 1
icmp ne - 8 -128 1 1
icmp ne - 8 -128 -1 1
icmp ne - 8 -128 -128 0
icmp ne - 8 -128 127 1
icmp ne - 8 -128 P P
icmp ne - 8 127 0 1
icmp ne - 8 127 1 1
icmp ne - 8 127 -1 1
icmp ne - 8 127 -128 1
"

#guard failures table24 == []

def table25 : String := "
icmp ne - 8 127 127 0
icmp ne - 8 127 P P
icmp ne - 8 P 0 P
icmp ne - 8 P 1 P
icmp ne - 8 P -1 P
icmp ne - 8 P -128 P
icmp ne - 8 P 127 P
icmp ne - 8 P P P
icmp ne samesign 8 0 0 0
icmp ne samesign 8 0 1 1
icmp ne samesign 8 0 -1 P
icmp ne samesign 8 0 -128 P
icmp ne samesign 8 0 127 1
icmp ne samesign 8 0 P P
icmp ne samesign 8 1 0 1
icmp ne samesign 8 1 1 0
icmp ne samesign 8 1 -1 P
icmp ne samesign 8 1 -128 P
icmp ne samesign 8 1 127 1
icmp ne samesign 8 1 P P
icmp ne samesign 8 -1 0 P
icmp ne samesign 8 -1 1 P
icmp ne samesign 8 -1 -1 0
icmp ne samesign 8 -1 -128 1
icmp ne samesign 8 -1 127 P
icmp ne samesign 8 -1 P P
icmp ne samesign 8 -128 0 P
icmp ne samesign 8 -128 1 P
icmp ne samesign 8 -128 -1 1
icmp ne samesign 8 -128 -128 0
icmp ne samesign 8 -128 127 P
icmp ne samesign 8 -128 P P
icmp ne samesign 8 127 0 1
icmp ne samesign 8 127 1 1
icmp ne samesign 8 127 -1 P
icmp ne samesign 8 127 -128 P
icmp ne samesign 8 127 127 0
icmp ne samesign 8 127 P P
icmp ne samesign 8 P 0 P
icmp ne samesign 8 P 1 P
icmp ne samesign 8 P -1 P
icmp ne samesign 8 P -128 P
icmp ne samesign 8 P 127 P
icmp ne samesign 8 P P P
icmp ugt - 8 0 0 0
icmp ugt - 8 0 1 0
icmp ugt - 8 0 -1 0
icmp ugt - 8 0 -128 0
icmp ugt - 8 0 127 0
icmp ugt - 8 0 P P
icmp ugt - 8 1 0 1
icmp ugt - 8 1 1 0
icmp ugt - 8 1 -1 0
icmp ugt - 8 1 -128 0
icmp ugt - 8 1 127 0
icmp ugt - 8 1 P P
icmp ugt - 8 -1 0 1
icmp ugt - 8 -1 1 1
icmp ugt - 8 -1 -1 0
icmp ugt - 8 -1 -128 1
icmp ugt - 8 -1 127 1
icmp ugt - 8 -1 P P
icmp ugt - 8 -128 0 1
icmp ugt - 8 -128 1 1
icmp ugt - 8 -128 -1 0
icmp ugt - 8 -128 -128 0
icmp ugt - 8 -128 127 1
icmp ugt - 8 -128 P P
icmp ugt - 8 127 0 1
icmp ugt - 8 127 1 1
icmp ugt - 8 127 -1 0
icmp ugt - 8 127 -128 0
icmp ugt - 8 127 127 0
icmp ugt - 8 127 P P
icmp ugt - 8 P 0 P
icmp ugt - 8 P 1 P
icmp ugt - 8 P -1 P
icmp ugt - 8 P -128 P
icmp ugt - 8 P 127 P
icmp ugt - 8 P P P
icmp ugt samesign 8 0 0 0
icmp ugt samesign 8 0 1 0
icmp ugt samesign 8 0 -1 P
icmp ugt samesign 8 0 -128 P
icmp ugt samesign 8 0 127 0
icmp ugt samesign 8 0 P P
icmp ugt samesign 8 1 0 1
icmp ugt samesign 8 1 1 0
icmp ugt samesign 8 1 -1 P
icmp ugt samesign 8 1 -128 P
icmp ugt samesign 8 1 127 0
icmp ugt samesign 8 1 P P
icmp ugt samesign 8 -1 0 P
icmp ugt samesign 8 -1 1 P
icmp ugt samesign 8 -1 -1 0
icmp ugt samesign 8 -1 -128 1
icmp ugt samesign 8 -1 127 P
icmp ugt samesign 8 -1 P P
icmp ugt samesign 8 -128 0 P
icmp ugt samesign 8 -128 1 P
icmp ugt samesign 8 -128 -1 0
icmp ugt samesign 8 -128 -128 0
icmp ugt samesign 8 -128 127 P
icmp ugt samesign 8 -128 P P
icmp ugt samesign 8 127 0 1
icmp ugt samesign 8 127 1 1
icmp ugt samesign 8 127 -1 P
icmp ugt samesign 8 127 -128 P
icmp ugt samesign 8 127 127 0
icmp ugt samesign 8 127 P P
icmp ugt samesign 8 P 0 P
icmp ugt samesign 8 P 1 P
icmp ugt samesign 8 P -1 P
icmp ugt samesign 8 P -128 P
icmp ugt samesign 8 P 127 P
icmp ugt samesign 8 P P P
icmp uge - 8 0 0 1
icmp uge - 8 0 1 0
icmp uge - 8 0 -1 0
icmp uge - 8 0 -128 0
icmp uge - 8 0 127 0
icmp uge - 8 0 P P
icmp uge - 8 1 0 1
icmp uge - 8 1 1 1
icmp uge - 8 1 -1 0
icmp uge - 8 1 -128 0
icmp uge - 8 1 127 0
icmp uge - 8 1 P P
icmp uge - 8 -1 0 1
icmp uge - 8 -1 1 1
icmp uge - 8 -1 -1 1
icmp uge - 8 -1 -128 1
icmp uge - 8 -1 127 1
icmp uge - 8 -1 P P
icmp uge - 8 -128 0 1
icmp uge - 8 -128 1 1
icmp uge - 8 -128 -1 0
icmp uge - 8 -128 -128 1
icmp uge - 8 -128 127 1
icmp uge - 8 -128 P P
icmp uge - 8 127 0 1
icmp uge - 8 127 1 1
icmp uge - 8 127 -1 0
icmp uge - 8 127 -128 0
icmp uge - 8 127 127 1
icmp uge - 8 127 P P
icmp uge - 8 P 0 P
icmp uge - 8 P 1 P
icmp uge - 8 P -1 P
icmp uge - 8 P -128 P
icmp uge - 8 P 127 P
icmp uge - 8 P P P
icmp uge samesign 8 0 0 1
icmp uge samesign 8 0 1 0
icmp uge samesign 8 0 -1 P
icmp uge samesign 8 0 -128 P
icmp uge samesign 8 0 127 0
icmp uge samesign 8 0 P P
icmp uge samesign 8 1 0 1
icmp uge samesign 8 1 1 1
icmp uge samesign 8 1 -1 P
icmp uge samesign 8 1 -128 P
icmp uge samesign 8 1 127 0
icmp uge samesign 8 1 P P
icmp uge samesign 8 -1 0 P
icmp uge samesign 8 -1 1 P
icmp uge samesign 8 -1 -1 1
icmp uge samesign 8 -1 -128 1
icmp uge samesign 8 -1 127 P
icmp uge samesign 8 -1 P P
icmp uge samesign 8 -128 0 P
icmp uge samesign 8 -128 1 P
icmp uge samesign 8 -128 -1 0
icmp uge samesign 8 -128 -128 1
icmp uge samesign 8 -128 127 P
icmp uge samesign 8 -128 P P
icmp uge samesign 8 127 0 1
icmp uge samesign 8 127 1 1
icmp uge samesign 8 127 -1 P
icmp uge samesign 8 127 -128 P
icmp uge samesign 8 127 127 1
icmp uge samesign 8 127 P P
icmp uge samesign 8 P 0 P
icmp uge samesign 8 P 1 P
icmp uge samesign 8 P -1 P
icmp uge samesign 8 P -128 P
icmp uge samesign 8 P 127 P
icmp uge samesign 8 P P P
icmp ult - 8 0 0 0
icmp ult - 8 0 1 1
icmp ult - 8 0 -1 1
icmp ult - 8 0 -128 1
icmp ult - 8 0 127 1
icmp ult - 8 0 P P
icmp ult - 8 1 0 0
icmp ult - 8 1 1 0
icmp ult - 8 1 -1 1
icmp ult - 8 1 -128 1
icmp ult - 8 1 127 1
icmp ult - 8 1 P P
icmp ult - 8 -1 0 0
icmp ult - 8 -1 1 0
icmp ult - 8 -1 -1 0
icmp ult - 8 -1 -128 0
icmp ult - 8 -1 127 0
icmp ult - 8 -1 P P
icmp ult - 8 -128 0 0
icmp ult - 8 -128 1 0
icmp ult - 8 -128 -1 1
icmp ult - 8 -128 -128 0
icmp ult - 8 -128 127 0
icmp ult - 8 -128 P P
icmp ult - 8 127 0 0
icmp ult - 8 127 1 0
icmp ult - 8 127 -1 1
icmp ult - 8 127 -128 1
icmp ult - 8 127 127 0
icmp ult - 8 127 P P
icmp ult - 8 P 0 P
icmp ult - 8 P 1 P
icmp ult - 8 P -1 P
icmp ult - 8 P -128 P
icmp ult - 8 P 127 P
icmp ult - 8 P P P
icmp ult samesign 8 0 0 0
icmp ult samesign 8 0 1 1
icmp ult samesign 8 0 -1 P
icmp ult samesign 8 0 -128 P
icmp ult samesign 8 0 127 1
icmp ult samesign 8 0 P P
icmp ult samesign 8 1 0 0
icmp ult samesign 8 1 1 0
icmp ult samesign 8 1 -1 P
icmp ult samesign 8 1 -128 P
icmp ult samesign 8 1 127 1
icmp ult samesign 8 1 P P
icmp ult samesign 8 -1 0 P
icmp ult samesign 8 -1 1 P
icmp ult samesign 8 -1 -1 0
icmp ult samesign 8 -1 -128 0
icmp ult samesign 8 -1 127 P
icmp ult samesign 8 -1 P P
icmp ult samesign 8 -128 0 P
icmp ult samesign 8 -128 1 P
icmp ult samesign 8 -128 -1 1
icmp ult samesign 8 -128 -128 0
icmp ult samesign 8 -128 127 P
icmp ult samesign 8 -128 P P
icmp ult samesign 8 127 0 0
icmp ult samesign 8 127 1 0
icmp ult samesign 8 127 -1 P
icmp ult samesign 8 127 -128 P
icmp ult samesign 8 127 127 0
icmp ult samesign 8 127 P P
icmp ult samesign 8 P 0 P
icmp ult samesign 8 P 1 P
icmp ult samesign 8 P -1 P
icmp ult samesign 8 P -128 P
icmp ult samesign 8 P 127 P
icmp ult samesign 8 P P P
icmp ule - 8 0 0 1
icmp ule - 8 0 1 1
icmp ule - 8 0 -1 1
icmp ule - 8 0 -128 1
icmp ule - 8 0 127 1
icmp ule - 8 0 P P
icmp ule - 8 1 0 0
icmp ule - 8 1 1 1
icmp ule - 8 1 -1 1
icmp ule - 8 1 -128 1
icmp ule - 8 1 127 1
icmp ule - 8 1 P P
icmp ule - 8 -1 0 0
icmp ule - 8 -1 1 0
icmp ule - 8 -1 -1 1
icmp ule - 8 -1 -128 0
icmp ule - 8 -1 127 0
icmp ule - 8 -1 P P
icmp ule - 8 -128 0 0
icmp ule - 8 -128 1 0
icmp ule - 8 -128 -1 1
icmp ule - 8 -128 -128 1
icmp ule - 8 -128 127 0
icmp ule - 8 -128 P P
icmp ule - 8 127 0 0
icmp ule - 8 127 1 0
icmp ule - 8 127 -1 1
icmp ule - 8 127 -128 1
icmp ule - 8 127 127 1
icmp ule - 8 127 P P
icmp ule - 8 P 0 P
icmp ule - 8 P 1 P
icmp ule - 8 P -1 P
icmp ule - 8 P -128 P
icmp ule - 8 P 127 P
icmp ule - 8 P P P
icmp ule samesign 8 0 0 1
icmp ule samesign 8 0 1 1
icmp ule samesign 8 0 -1 P
icmp ule samesign 8 0 -128 P
icmp ule samesign 8 0 127 1
icmp ule samesign 8 0 P P
icmp ule samesign 8 1 0 0
icmp ule samesign 8 1 1 1
icmp ule samesign 8 1 -1 P
icmp ule samesign 8 1 -128 P
icmp ule samesign 8 1 127 1
icmp ule samesign 8 1 P P
icmp ule samesign 8 -1 0 P
icmp ule samesign 8 -1 1 P
icmp ule samesign 8 -1 -1 1
icmp ule samesign 8 -1 -128 0
icmp ule samesign 8 -1 127 P
icmp ule samesign 8 -1 P P
icmp ule samesign 8 -128 0 P
icmp ule samesign 8 -128 1 P
icmp ule samesign 8 -128 -1 1
icmp ule samesign 8 -128 -128 1
icmp ule samesign 8 -128 127 P
icmp ule samesign 8 -128 P P
icmp ule samesign 8 127 0 0
icmp ule samesign 8 127 1 0
icmp ule samesign 8 127 -1 P
icmp ule samesign 8 127 -128 P
icmp ule samesign 8 127 127 1
icmp ule samesign 8 127 P P
icmp ule samesign 8 P 0 P
icmp ule samesign 8 P 1 P
icmp ule samesign 8 P -1 P
icmp ule samesign 8 P -128 P
icmp ule samesign 8 P 127 P
icmp ule samesign 8 P P P
icmp sgt - 8 0 0 0
icmp sgt - 8 0 1 0
icmp sgt - 8 0 -1 1
icmp sgt - 8 0 -128 1
icmp sgt - 8 0 127 0
icmp sgt - 8 0 P P
icmp sgt - 8 1 0 1
icmp sgt - 8 1 1 0
icmp sgt - 8 1 -1 1
icmp sgt - 8 1 -128 1
icmp sgt - 8 1 127 0
icmp sgt - 8 1 P P
icmp sgt - 8 -1 0 0
icmp sgt - 8 -1 1 0
icmp sgt - 8 -1 -1 0
icmp sgt - 8 -1 -128 1
icmp sgt - 8 -1 127 0
icmp sgt - 8 -1 P P
icmp sgt - 8 -128 0 0
icmp sgt - 8 -128 1 0
icmp sgt - 8 -128 -1 0
icmp sgt - 8 -128 -128 0
icmp sgt - 8 -128 127 0
icmp sgt - 8 -128 P P
icmp sgt - 8 127 0 1
icmp sgt - 8 127 1 1
icmp sgt - 8 127 -1 1
icmp sgt - 8 127 -128 1
icmp sgt - 8 127 127 0
icmp sgt - 8 127 P P
icmp sgt - 8 P 0 P
icmp sgt - 8 P 1 P
icmp sgt - 8 P -1 P
icmp sgt - 8 P -128 P
icmp sgt - 8 P 127 P
icmp sgt - 8 P P P
icmp sgt samesign 8 0 0 0
icmp sgt samesign 8 0 1 0
icmp sgt samesign 8 0 -1 P
icmp sgt samesign 8 0 -128 P
icmp sgt samesign 8 0 127 0
icmp sgt samesign 8 0 P P
icmp sgt samesign 8 1 0 1
icmp sgt samesign 8 1 1 0
icmp sgt samesign 8 1 -1 P
icmp sgt samesign 8 1 -128 P
icmp sgt samesign 8 1 127 0
icmp sgt samesign 8 1 P P
icmp sgt samesign 8 -1 0 P
icmp sgt samesign 8 -1 1 P
icmp sgt samesign 8 -1 -1 0
icmp sgt samesign 8 -1 -128 1
icmp sgt samesign 8 -1 127 P
icmp sgt samesign 8 -1 P P
icmp sgt samesign 8 -128 0 P
icmp sgt samesign 8 -128 1 P
icmp sgt samesign 8 -128 -1 0
icmp sgt samesign 8 -128 -128 0
icmp sgt samesign 8 -128 127 P
icmp sgt samesign 8 -128 P P
icmp sgt samesign 8 127 0 1
icmp sgt samesign 8 127 1 1
icmp sgt samesign 8 127 -1 P
icmp sgt samesign 8 127 -128 P
icmp sgt samesign 8 127 127 0
icmp sgt samesign 8 127 P P
icmp sgt samesign 8 P 0 P
icmp sgt samesign 8 P 1 P
"

#guard failures table25 == []

def table26 : String := "
icmp sgt samesign 8 P -1 P
icmp sgt samesign 8 P -128 P
icmp sgt samesign 8 P 127 P
icmp sgt samesign 8 P P P
icmp sge - 8 0 0 1
icmp sge - 8 0 1 0
icmp sge - 8 0 -1 1
icmp sge - 8 0 -128 1
icmp sge - 8 0 127 0
icmp sge - 8 0 P P
icmp sge - 8 1 0 1
icmp sge - 8 1 1 1
icmp sge - 8 1 -1 1
icmp sge - 8 1 -128 1
icmp sge - 8 1 127 0
icmp sge - 8 1 P P
icmp sge - 8 -1 0 0
icmp sge - 8 -1 1 0
icmp sge - 8 -1 -1 1
icmp sge - 8 -1 -128 1
icmp sge - 8 -1 127 0
icmp sge - 8 -1 P P
icmp sge - 8 -128 0 0
icmp sge - 8 -128 1 0
icmp sge - 8 -128 -1 0
icmp sge - 8 -128 -128 1
icmp sge - 8 -128 127 0
icmp sge - 8 -128 P P
icmp sge - 8 127 0 1
icmp sge - 8 127 1 1
icmp sge - 8 127 -1 1
icmp sge - 8 127 -128 1
icmp sge - 8 127 127 1
icmp sge - 8 127 P P
icmp sge - 8 P 0 P
icmp sge - 8 P 1 P
icmp sge - 8 P -1 P
icmp sge - 8 P -128 P
icmp sge - 8 P 127 P
icmp sge - 8 P P P
icmp sge samesign 8 0 0 1
icmp sge samesign 8 0 1 0
icmp sge samesign 8 0 -1 P
icmp sge samesign 8 0 -128 P
icmp sge samesign 8 0 127 0
icmp sge samesign 8 0 P P
icmp sge samesign 8 1 0 1
icmp sge samesign 8 1 1 1
icmp sge samesign 8 1 -1 P
icmp sge samesign 8 1 -128 P
icmp sge samesign 8 1 127 0
icmp sge samesign 8 1 P P
icmp sge samesign 8 -1 0 P
icmp sge samesign 8 -1 1 P
icmp sge samesign 8 -1 -1 1
icmp sge samesign 8 -1 -128 1
icmp sge samesign 8 -1 127 P
icmp sge samesign 8 -1 P P
icmp sge samesign 8 -128 0 P
icmp sge samesign 8 -128 1 P
icmp sge samesign 8 -128 -1 0
icmp sge samesign 8 -128 -128 1
icmp sge samesign 8 -128 127 P
icmp sge samesign 8 -128 P P
icmp sge samesign 8 127 0 1
icmp sge samesign 8 127 1 1
icmp sge samesign 8 127 -1 P
icmp sge samesign 8 127 -128 P
icmp sge samesign 8 127 127 1
icmp sge samesign 8 127 P P
icmp sge samesign 8 P 0 P
icmp sge samesign 8 P 1 P
icmp sge samesign 8 P -1 P
icmp sge samesign 8 P -128 P
icmp sge samesign 8 P 127 P
icmp sge samesign 8 P P P
icmp slt - 8 0 0 0
icmp slt - 8 0 1 1
icmp slt - 8 0 -1 0
icmp slt - 8 0 -128 0
icmp slt - 8 0 127 1
icmp slt - 8 0 P P
icmp slt - 8 1 0 0
icmp slt - 8 1 1 0
icmp slt - 8 1 -1 0
icmp slt - 8 1 -128 0
icmp slt - 8 1 127 1
icmp slt - 8 1 P P
icmp slt - 8 -1 0 1
icmp slt - 8 -1 1 1
icmp slt - 8 -1 -1 0
icmp slt - 8 -1 -128 0
icmp slt - 8 -1 127 1
icmp slt - 8 -1 P P
icmp slt - 8 -128 0 1
icmp slt - 8 -128 1 1
icmp slt - 8 -128 -1 1
icmp slt - 8 -128 -128 0
icmp slt - 8 -128 127 1
icmp slt - 8 -128 P P
icmp slt - 8 127 0 0
icmp slt - 8 127 1 0
icmp slt - 8 127 -1 0
icmp slt - 8 127 -128 0
icmp slt - 8 127 127 0
icmp slt - 8 127 P P
icmp slt - 8 P 0 P
icmp slt - 8 P 1 P
icmp slt - 8 P -1 P
icmp slt - 8 P -128 P
icmp slt - 8 P 127 P
icmp slt - 8 P P P
icmp slt samesign 8 0 0 0
icmp slt samesign 8 0 1 1
icmp slt samesign 8 0 -1 P
icmp slt samesign 8 0 -128 P
icmp slt samesign 8 0 127 1
icmp slt samesign 8 0 P P
icmp slt samesign 8 1 0 0
icmp slt samesign 8 1 1 0
icmp slt samesign 8 1 -1 P
icmp slt samesign 8 1 -128 P
icmp slt samesign 8 1 127 1
icmp slt samesign 8 1 P P
icmp slt samesign 8 -1 0 P
icmp slt samesign 8 -1 1 P
icmp slt samesign 8 -1 -1 0
icmp slt samesign 8 -1 -128 0
icmp slt samesign 8 -1 127 P
icmp slt samesign 8 -1 P P
icmp slt samesign 8 -128 0 P
icmp slt samesign 8 -128 1 P
icmp slt samesign 8 -128 -1 1
icmp slt samesign 8 -128 -128 0
icmp slt samesign 8 -128 127 P
icmp slt samesign 8 -128 P P
icmp slt samesign 8 127 0 0
icmp slt samesign 8 127 1 0
icmp slt samesign 8 127 -1 P
icmp slt samesign 8 127 -128 P
icmp slt samesign 8 127 127 0
icmp slt samesign 8 127 P P
icmp slt samesign 8 P 0 P
icmp slt samesign 8 P 1 P
icmp slt samesign 8 P -1 P
icmp slt samesign 8 P -128 P
icmp slt samesign 8 P 127 P
icmp slt samesign 8 P P P
icmp sle - 8 0 0 1
icmp sle - 8 0 1 1
icmp sle - 8 0 -1 0
icmp sle - 8 0 -128 0
icmp sle - 8 0 127 1
icmp sle - 8 0 P P
icmp sle - 8 1 0 0
icmp sle - 8 1 1 1
icmp sle - 8 1 -1 0
icmp sle - 8 1 -128 0
icmp sle - 8 1 127 1
icmp sle - 8 1 P P
icmp sle - 8 -1 0 1
icmp sle - 8 -1 1 1
icmp sle - 8 -1 -1 1
icmp sle - 8 -1 -128 0
icmp sle - 8 -1 127 1
icmp sle - 8 -1 P P
icmp sle - 8 -128 0 1
icmp sle - 8 -128 1 1
icmp sle - 8 -128 -1 1
icmp sle - 8 -128 -128 1
icmp sle - 8 -128 127 1
icmp sle - 8 -128 P P
icmp sle - 8 127 0 0
icmp sle - 8 127 1 0
icmp sle - 8 127 -1 0
icmp sle - 8 127 -128 0
icmp sle - 8 127 127 1
icmp sle - 8 127 P P
icmp sle - 8 P 0 P
icmp sle - 8 P 1 P
icmp sle - 8 P -1 P
icmp sle - 8 P -128 P
icmp sle - 8 P 127 P
icmp sle - 8 P P P
icmp sle samesign 8 0 0 1
icmp sle samesign 8 0 1 1
icmp sle samesign 8 0 -1 P
icmp sle samesign 8 0 -128 P
icmp sle samesign 8 0 127 1
icmp sle samesign 8 0 P P
icmp sle samesign 8 1 0 0
icmp sle samesign 8 1 1 1
icmp sle samesign 8 1 -1 P
icmp sle samesign 8 1 -128 P
icmp sle samesign 8 1 127 1
icmp sle samesign 8 1 P P
icmp sle samesign 8 -1 0 P
icmp sle samesign 8 -1 1 P
icmp sle samesign 8 -1 -1 1
icmp sle samesign 8 -1 -128 0
icmp sle samesign 8 -1 127 P
icmp sle samesign 8 -1 P P
icmp sle samesign 8 -128 0 P
icmp sle samesign 8 -128 1 P
icmp sle samesign 8 -128 -1 1
icmp sle samesign 8 -128 -128 1
icmp sle samesign 8 -128 127 P
icmp sle samesign 8 -128 P P
icmp sle samesign 8 127 0 0
icmp sle samesign 8 127 1 0
icmp sle samesign 8 127 -1 P
icmp sle samesign 8 127 -128 P
icmp sle samesign 8 127 127 1
icmp sle samesign 8 127 P P
icmp sle samesign 8 P 0 P
icmp sle samesign 8 P 1 P
icmp sle samesign 8 P -1 P
icmp sle samesign 8 P -128 P
icmp sle samesign 8 P 127 P
icmp sle samesign 8 P P P
icmp eq - 32 0 0 1
icmp eq - 32 0 1 0
icmp eq - 32 0 -1 0
icmp eq - 32 0 -2147483648 0
icmp eq - 32 0 2147483647 0
icmp eq - 32 0 P P
icmp eq - 32 1 0 0
icmp eq - 32 1 1 1
icmp eq - 32 1 -1 0
icmp eq - 32 1 -2147483648 0
icmp eq - 32 1 2147483647 0
icmp eq - 32 1 P P
icmp eq - 32 -1 0 0
icmp eq - 32 -1 1 0
icmp eq - 32 -1 -1 1
icmp eq - 32 -1 -2147483648 0
icmp eq - 32 -1 2147483647 0
icmp eq - 32 -1 P P
icmp eq - 32 -2147483648 0 0
icmp eq - 32 -2147483648 1 0
icmp eq - 32 -2147483648 -1 0
icmp eq - 32 -2147483648 -2147483648 1
icmp eq - 32 -2147483648 2147483647 0
icmp eq - 32 -2147483648 P P
icmp eq - 32 2147483647 0 0
icmp eq - 32 2147483647 1 0
icmp eq - 32 2147483647 -1 0
icmp eq - 32 2147483647 -2147483648 0
icmp eq - 32 2147483647 2147483647 1
icmp eq - 32 2147483647 P P
icmp eq - 32 P 0 P
icmp eq - 32 P 1 P
icmp eq - 32 P -1 P
icmp eq - 32 P -2147483648 P
icmp eq - 32 P 2147483647 P
icmp eq - 32 P P P
icmp eq samesign 32 0 0 1
icmp eq samesign 32 0 1 0
icmp eq samesign 32 0 -1 P
icmp eq samesign 32 0 -2147483648 P
icmp eq samesign 32 0 2147483647 0
icmp eq samesign 32 0 P P
icmp eq samesign 32 1 0 0
icmp eq samesign 32 1 1 1
icmp eq samesign 32 1 -1 P
icmp eq samesign 32 1 -2147483648 P
icmp eq samesign 32 1 2147483647 0
icmp eq samesign 32 1 P P
icmp eq samesign 32 -1 0 P
icmp eq samesign 32 -1 1 P
icmp eq samesign 32 -1 -1 1
icmp eq samesign 32 -1 -2147483648 0
icmp eq samesign 32 -1 2147483647 P
icmp eq samesign 32 -1 P P
icmp eq samesign 32 -2147483648 0 P
icmp eq samesign 32 -2147483648 1 P
icmp eq samesign 32 -2147483648 -1 0
icmp eq samesign 32 -2147483648 -2147483648 1
icmp eq samesign 32 -2147483648 2147483647 P
icmp eq samesign 32 -2147483648 P P
icmp eq samesign 32 2147483647 0 0
icmp eq samesign 32 2147483647 1 0
icmp eq samesign 32 2147483647 -1 P
icmp eq samesign 32 2147483647 -2147483648 P
icmp eq samesign 32 2147483647 2147483647 1
icmp eq samesign 32 2147483647 P P
icmp eq samesign 32 P 0 P
icmp eq samesign 32 P 1 P
icmp eq samesign 32 P -1 P
icmp eq samesign 32 P -2147483648 P
icmp eq samesign 32 P 2147483647 P
icmp eq samesign 32 P P P
icmp ne - 32 0 0 0
icmp ne - 32 0 1 1
icmp ne - 32 0 -1 1
icmp ne - 32 0 -2147483648 1
icmp ne - 32 0 2147483647 1
icmp ne - 32 0 P P
icmp ne - 32 1 0 1
icmp ne - 32 1 1 0
icmp ne - 32 1 -1 1
icmp ne - 32 1 -2147483648 1
icmp ne - 32 1 2147483647 1
icmp ne - 32 1 P P
icmp ne - 32 -1 0 1
icmp ne - 32 -1 1 1
icmp ne - 32 -1 -1 0
icmp ne - 32 -1 -2147483648 1
icmp ne - 32 -1 2147483647 1
icmp ne - 32 -1 P P
icmp ne - 32 -2147483648 0 1
icmp ne - 32 -2147483648 1 1
icmp ne - 32 -2147483648 -1 1
icmp ne - 32 -2147483648 -2147483648 0
icmp ne - 32 -2147483648 2147483647 1
icmp ne - 32 -2147483648 P P
icmp ne - 32 2147483647 0 1
icmp ne - 32 2147483647 1 1
icmp ne - 32 2147483647 -1 1
icmp ne - 32 2147483647 -2147483648 1
icmp ne - 32 2147483647 2147483647 0
icmp ne - 32 2147483647 P P
icmp ne - 32 P 0 P
icmp ne - 32 P 1 P
icmp ne - 32 P -1 P
icmp ne - 32 P -2147483648 P
icmp ne - 32 P 2147483647 P
icmp ne - 32 P P P
icmp ne samesign 32 0 0 0
icmp ne samesign 32 0 1 1
icmp ne samesign 32 0 -1 P
icmp ne samesign 32 0 -2147483648 P
icmp ne samesign 32 0 2147483647 1
icmp ne samesign 32 0 P P
icmp ne samesign 32 1 0 1
icmp ne samesign 32 1 1 0
icmp ne samesign 32 1 -1 P
icmp ne samesign 32 1 -2147483648 P
icmp ne samesign 32 1 2147483647 1
icmp ne samesign 32 1 P P
icmp ne samesign 32 -1 0 P
icmp ne samesign 32 -1 1 P
icmp ne samesign 32 -1 -1 0
icmp ne samesign 32 -1 -2147483648 1
icmp ne samesign 32 -1 2147483647 P
icmp ne samesign 32 -1 P P
icmp ne samesign 32 -2147483648 0 P
icmp ne samesign 32 -2147483648 1 P
icmp ne samesign 32 -2147483648 -1 1
icmp ne samesign 32 -2147483648 -2147483648 0
icmp ne samesign 32 -2147483648 2147483647 P
icmp ne samesign 32 -2147483648 P P
icmp ne samesign 32 2147483647 0 1
icmp ne samesign 32 2147483647 1 1
icmp ne samesign 32 2147483647 -1 P
icmp ne samesign 32 2147483647 -2147483648 P
icmp ne samesign 32 2147483647 2147483647 0
icmp ne samesign 32 2147483647 P P
icmp ne samesign 32 P 0 P
icmp ne samesign 32 P 1 P
icmp ne samesign 32 P -1 P
icmp ne samesign 32 P -2147483648 P
icmp ne samesign 32 P 2147483647 P
icmp ne samesign 32 P P P
icmp ugt - 32 0 0 0
icmp ugt - 32 0 1 0
icmp ugt - 32 0 -1 0
icmp ugt - 32 0 -2147483648 0
icmp ugt - 32 0 2147483647 0
icmp ugt - 32 0 P P
icmp ugt - 32 1 0 1
icmp ugt - 32 1 1 0
icmp ugt - 32 1 -1 0
icmp ugt - 32 1 -2147483648 0
icmp ugt - 32 1 2147483647 0
icmp ugt - 32 1 P P
icmp ugt - 32 -1 0 1
icmp ugt - 32 -1 1 1
icmp ugt - 32 -1 -1 0
icmp ugt - 32 -1 -2147483648 1
icmp ugt - 32 -1 2147483647 1
icmp ugt - 32 -1 P P
icmp ugt - 32 -2147483648 0 1
icmp ugt - 32 -2147483648 1 1
icmp ugt - 32 -2147483648 -1 0
icmp ugt - 32 -2147483648 -2147483648 0
icmp ugt - 32 -2147483648 2147483647 1
icmp ugt - 32 -2147483648 P P
icmp ugt - 32 2147483647 0 1
icmp ugt - 32 2147483647 1 1
icmp ugt - 32 2147483647 -1 0
icmp ugt - 32 2147483647 -2147483648 0
icmp ugt - 32 2147483647 2147483647 0
icmp ugt - 32 2147483647 P P
icmp ugt - 32 P 0 P
icmp ugt - 32 P 1 P
icmp ugt - 32 P -1 P
icmp ugt - 32 P -2147483648 P
icmp ugt - 32 P 2147483647 P
icmp ugt - 32 P P P
"

#guard failures table26 == []

def table27 : String := "
icmp ugt samesign 32 0 0 0
icmp ugt samesign 32 0 1 0
icmp ugt samesign 32 0 -1 P
icmp ugt samesign 32 0 -2147483648 P
icmp ugt samesign 32 0 2147483647 0
icmp ugt samesign 32 0 P P
icmp ugt samesign 32 1 0 1
icmp ugt samesign 32 1 1 0
icmp ugt samesign 32 1 -1 P
icmp ugt samesign 32 1 -2147483648 P
icmp ugt samesign 32 1 2147483647 0
icmp ugt samesign 32 1 P P
icmp ugt samesign 32 -1 0 P
icmp ugt samesign 32 -1 1 P
icmp ugt samesign 32 -1 -1 0
icmp ugt samesign 32 -1 -2147483648 1
icmp ugt samesign 32 -1 2147483647 P
icmp ugt samesign 32 -1 P P
icmp ugt samesign 32 -2147483648 0 P
icmp ugt samesign 32 -2147483648 1 P
icmp ugt samesign 32 -2147483648 -1 0
icmp ugt samesign 32 -2147483648 -2147483648 0
icmp ugt samesign 32 -2147483648 2147483647 P
icmp ugt samesign 32 -2147483648 P P
icmp ugt samesign 32 2147483647 0 1
icmp ugt samesign 32 2147483647 1 1
icmp ugt samesign 32 2147483647 -1 P
icmp ugt samesign 32 2147483647 -2147483648 P
icmp ugt samesign 32 2147483647 2147483647 0
icmp ugt samesign 32 2147483647 P P
icmp ugt samesign 32 P 0 P
icmp ugt samesign 32 P 1 P
icmp ugt samesign 32 P -1 P
icmp ugt samesign 32 P -2147483648 P
icmp ugt samesign 32 P 2147483647 P
icmp ugt samesign 32 P P P
icmp uge - 32 0 0 1
icmp uge - 32 0 1 0
icmp uge - 32 0 -1 0
icmp uge - 32 0 -2147483648 0
icmp uge - 32 0 2147483647 0
icmp uge - 32 0 P P
icmp uge - 32 1 0 1
icmp uge - 32 1 1 1
icmp uge - 32 1 -1 0
icmp uge - 32 1 -2147483648 0
icmp uge - 32 1 2147483647 0
icmp uge - 32 1 P P
icmp uge - 32 -1 0 1
icmp uge - 32 -1 1 1
icmp uge - 32 -1 -1 1
icmp uge - 32 -1 -2147483648 1
icmp uge - 32 -1 2147483647 1
icmp uge - 32 -1 P P
icmp uge - 32 -2147483648 0 1
icmp uge - 32 -2147483648 1 1
icmp uge - 32 -2147483648 -1 0
icmp uge - 32 -2147483648 -2147483648 1
icmp uge - 32 -2147483648 2147483647 1
icmp uge - 32 -2147483648 P P
icmp uge - 32 2147483647 0 1
icmp uge - 32 2147483647 1 1
icmp uge - 32 2147483647 -1 0
icmp uge - 32 2147483647 -2147483648 0
icmp uge - 32 2147483647 2147483647 1
icmp uge - 32 2147483647 P P
icmp uge - 32 P 0 P
icmp uge - 32 P 1 P
icmp uge - 32 P -1 P
icmp uge - 32 P -2147483648 P
icmp uge - 32 P 2147483647 P
icmp uge - 32 P P P
icmp uge samesign 32 0 0 1
icmp uge samesign 32 0 1 0
icmp uge samesign 32 0 -1 P
icmp uge samesign 32 0 -2147483648 P
icmp uge samesign 32 0 2147483647 0
icmp uge samesign 32 0 P P
icmp uge samesign 32 1 0 1
icmp uge samesign 32 1 1 1
icmp uge samesign 32 1 -1 P
icmp uge samesign 32 1 -2147483648 P
icmp uge samesign 32 1 2147483647 0
icmp uge samesign 32 1 P P
icmp uge samesign 32 -1 0 P
icmp uge samesign 32 -1 1 P
icmp uge samesign 32 -1 -1 1
icmp uge samesign 32 -1 -2147483648 1
icmp uge samesign 32 -1 2147483647 P
icmp uge samesign 32 -1 P P
icmp uge samesign 32 -2147483648 0 P
icmp uge samesign 32 -2147483648 1 P
icmp uge samesign 32 -2147483648 -1 0
icmp uge samesign 32 -2147483648 -2147483648 1
icmp uge samesign 32 -2147483648 2147483647 P
icmp uge samesign 32 -2147483648 P P
icmp uge samesign 32 2147483647 0 1
icmp uge samesign 32 2147483647 1 1
icmp uge samesign 32 2147483647 -1 P
icmp uge samesign 32 2147483647 -2147483648 P
icmp uge samesign 32 2147483647 2147483647 1
icmp uge samesign 32 2147483647 P P
icmp uge samesign 32 P 0 P
icmp uge samesign 32 P 1 P
icmp uge samesign 32 P -1 P
icmp uge samesign 32 P -2147483648 P
icmp uge samesign 32 P 2147483647 P
icmp uge samesign 32 P P P
icmp ult - 32 0 0 0
icmp ult - 32 0 1 1
icmp ult - 32 0 -1 1
icmp ult - 32 0 -2147483648 1
icmp ult - 32 0 2147483647 1
icmp ult - 32 0 P P
icmp ult - 32 1 0 0
icmp ult - 32 1 1 0
icmp ult - 32 1 -1 1
icmp ult - 32 1 -2147483648 1
icmp ult - 32 1 2147483647 1
icmp ult - 32 1 P P
icmp ult - 32 -1 0 0
icmp ult - 32 -1 1 0
icmp ult - 32 -1 -1 0
icmp ult - 32 -1 -2147483648 0
icmp ult - 32 -1 2147483647 0
icmp ult - 32 -1 P P
icmp ult - 32 -2147483648 0 0
icmp ult - 32 -2147483648 1 0
icmp ult - 32 -2147483648 -1 1
icmp ult - 32 -2147483648 -2147483648 0
icmp ult - 32 -2147483648 2147483647 0
icmp ult - 32 -2147483648 P P
icmp ult - 32 2147483647 0 0
icmp ult - 32 2147483647 1 0
icmp ult - 32 2147483647 -1 1
icmp ult - 32 2147483647 -2147483648 1
icmp ult - 32 2147483647 2147483647 0
icmp ult - 32 2147483647 P P
icmp ult - 32 P 0 P
icmp ult - 32 P 1 P
icmp ult - 32 P -1 P
icmp ult - 32 P -2147483648 P
icmp ult - 32 P 2147483647 P
icmp ult - 32 P P P
icmp ult samesign 32 0 0 0
icmp ult samesign 32 0 1 1
icmp ult samesign 32 0 -1 P
icmp ult samesign 32 0 -2147483648 P
icmp ult samesign 32 0 2147483647 1
icmp ult samesign 32 0 P P
icmp ult samesign 32 1 0 0
icmp ult samesign 32 1 1 0
icmp ult samesign 32 1 -1 P
icmp ult samesign 32 1 -2147483648 P
icmp ult samesign 32 1 2147483647 1
icmp ult samesign 32 1 P P
icmp ult samesign 32 -1 0 P
icmp ult samesign 32 -1 1 P
icmp ult samesign 32 -1 -1 0
icmp ult samesign 32 -1 -2147483648 0
icmp ult samesign 32 -1 2147483647 P
icmp ult samesign 32 -1 P P
icmp ult samesign 32 -2147483648 0 P
icmp ult samesign 32 -2147483648 1 P
icmp ult samesign 32 -2147483648 -1 1
icmp ult samesign 32 -2147483648 -2147483648 0
icmp ult samesign 32 -2147483648 2147483647 P
icmp ult samesign 32 -2147483648 P P
icmp ult samesign 32 2147483647 0 0
icmp ult samesign 32 2147483647 1 0
icmp ult samesign 32 2147483647 -1 P
icmp ult samesign 32 2147483647 -2147483648 P
icmp ult samesign 32 2147483647 2147483647 0
icmp ult samesign 32 2147483647 P P
icmp ult samesign 32 P 0 P
icmp ult samesign 32 P 1 P
icmp ult samesign 32 P -1 P
icmp ult samesign 32 P -2147483648 P
icmp ult samesign 32 P 2147483647 P
icmp ult samesign 32 P P P
icmp ule - 32 0 0 1
icmp ule - 32 0 1 1
icmp ule - 32 0 -1 1
icmp ule - 32 0 -2147483648 1
icmp ule - 32 0 2147483647 1
icmp ule - 32 0 P P
icmp ule - 32 1 0 0
icmp ule - 32 1 1 1
icmp ule - 32 1 -1 1
icmp ule - 32 1 -2147483648 1
icmp ule - 32 1 2147483647 1
icmp ule - 32 1 P P
icmp ule - 32 -1 0 0
icmp ule - 32 -1 1 0
icmp ule - 32 -1 -1 1
icmp ule - 32 -1 -2147483648 0
icmp ule - 32 -1 2147483647 0
icmp ule - 32 -1 P P
icmp ule - 32 -2147483648 0 0
icmp ule - 32 -2147483648 1 0
icmp ule - 32 -2147483648 -1 1
icmp ule - 32 -2147483648 -2147483648 1
icmp ule - 32 -2147483648 2147483647 0
icmp ule - 32 -2147483648 P P
icmp ule - 32 2147483647 0 0
icmp ule - 32 2147483647 1 0
icmp ule - 32 2147483647 -1 1
icmp ule - 32 2147483647 -2147483648 1
icmp ule - 32 2147483647 2147483647 1
icmp ule - 32 2147483647 P P
icmp ule - 32 P 0 P
icmp ule - 32 P 1 P
icmp ule - 32 P -1 P
icmp ule - 32 P -2147483648 P
icmp ule - 32 P 2147483647 P
icmp ule - 32 P P P
icmp ule samesign 32 0 0 1
icmp ule samesign 32 0 1 1
icmp ule samesign 32 0 -1 P
icmp ule samesign 32 0 -2147483648 P
icmp ule samesign 32 0 2147483647 1
icmp ule samesign 32 0 P P
icmp ule samesign 32 1 0 0
icmp ule samesign 32 1 1 1
icmp ule samesign 32 1 -1 P
icmp ule samesign 32 1 -2147483648 P
icmp ule samesign 32 1 2147483647 1
icmp ule samesign 32 1 P P
icmp ule samesign 32 -1 0 P
icmp ule samesign 32 -1 1 P
icmp ule samesign 32 -1 -1 1
icmp ule samesign 32 -1 -2147483648 0
icmp ule samesign 32 -1 2147483647 P
icmp ule samesign 32 -1 P P
icmp ule samesign 32 -2147483648 0 P
icmp ule samesign 32 -2147483648 1 P
icmp ule samesign 32 -2147483648 -1 1
icmp ule samesign 32 -2147483648 -2147483648 1
icmp ule samesign 32 -2147483648 2147483647 P
icmp ule samesign 32 -2147483648 P P
icmp ule samesign 32 2147483647 0 0
icmp ule samesign 32 2147483647 1 0
icmp ule samesign 32 2147483647 -1 P
icmp ule samesign 32 2147483647 -2147483648 P
icmp ule samesign 32 2147483647 2147483647 1
icmp ule samesign 32 2147483647 P P
icmp ule samesign 32 P 0 P
icmp ule samesign 32 P 1 P
icmp ule samesign 32 P -1 P
icmp ule samesign 32 P -2147483648 P
icmp ule samesign 32 P 2147483647 P
icmp ule samesign 32 P P P
icmp sgt - 32 0 0 0
icmp sgt - 32 0 1 0
icmp sgt - 32 0 -1 1
icmp sgt - 32 0 -2147483648 1
icmp sgt - 32 0 2147483647 0
icmp sgt - 32 0 P P
icmp sgt - 32 1 0 1
icmp sgt - 32 1 1 0
icmp sgt - 32 1 -1 1
icmp sgt - 32 1 -2147483648 1
icmp sgt - 32 1 2147483647 0
icmp sgt - 32 1 P P
icmp sgt - 32 -1 0 0
icmp sgt - 32 -1 1 0
icmp sgt - 32 -1 -1 0
icmp sgt - 32 -1 -2147483648 1
icmp sgt - 32 -1 2147483647 0
icmp sgt - 32 -1 P P
icmp sgt - 32 -2147483648 0 0
icmp sgt - 32 -2147483648 1 0
icmp sgt - 32 -2147483648 -1 0
icmp sgt - 32 -2147483648 -2147483648 0
icmp sgt - 32 -2147483648 2147483647 0
icmp sgt - 32 -2147483648 P P
icmp sgt - 32 2147483647 0 1
icmp sgt - 32 2147483647 1 1
icmp sgt - 32 2147483647 -1 1
icmp sgt - 32 2147483647 -2147483648 1
icmp sgt - 32 2147483647 2147483647 0
icmp sgt - 32 2147483647 P P
icmp sgt - 32 P 0 P
icmp sgt - 32 P 1 P
icmp sgt - 32 P -1 P
icmp sgt - 32 P -2147483648 P
icmp sgt - 32 P 2147483647 P
icmp sgt - 32 P P P
icmp sgt samesign 32 0 0 0
icmp sgt samesign 32 0 1 0
icmp sgt samesign 32 0 -1 P
icmp sgt samesign 32 0 -2147483648 P
icmp sgt samesign 32 0 2147483647 0
icmp sgt samesign 32 0 P P
icmp sgt samesign 32 1 0 1
icmp sgt samesign 32 1 1 0
icmp sgt samesign 32 1 -1 P
icmp sgt samesign 32 1 -2147483648 P
icmp sgt samesign 32 1 2147483647 0
icmp sgt samesign 32 1 P P
icmp sgt samesign 32 -1 0 P
icmp sgt samesign 32 -1 1 P
icmp sgt samesign 32 -1 -1 0
icmp sgt samesign 32 -1 -2147483648 1
icmp sgt samesign 32 -1 2147483647 P
icmp sgt samesign 32 -1 P P
icmp sgt samesign 32 -2147483648 0 P
icmp sgt samesign 32 -2147483648 1 P
icmp sgt samesign 32 -2147483648 -1 0
icmp sgt samesign 32 -2147483648 -2147483648 0
icmp sgt samesign 32 -2147483648 2147483647 P
icmp sgt samesign 32 -2147483648 P P
icmp sgt samesign 32 2147483647 0 1
icmp sgt samesign 32 2147483647 1 1
icmp sgt samesign 32 2147483647 -1 P
icmp sgt samesign 32 2147483647 -2147483648 P
icmp sgt samesign 32 2147483647 2147483647 0
icmp sgt samesign 32 2147483647 P P
icmp sgt samesign 32 P 0 P
icmp sgt samesign 32 P 1 P
icmp sgt samesign 32 P -1 P
icmp sgt samesign 32 P -2147483648 P
icmp sgt samesign 32 P 2147483647 P
icmp sgt samesign 32 P P P
icmp sge - 32 0 0 1
icmp sge - 32 0 1 0
icmp sge - 32 0 -1 1
icmp sge - 32 0 -2147483648 1
icmp sge - 32 0 2147483647 0
icmp sge - 32 0 P P
icmp sge - 32 1 0 1
icmp sge - 32 1 1 1
icmp sge - 32 1 -1 1
icmp sge - 32 1 -2147483648 1
icmp sge - 32 1 2147483647 0
icmp sge - 32 1 P P
icmp sge - 32 -1 0 0
icmp sge - 32 -1 1 0
icmp sge - 32 -1 -1 1
icmp sge - 32 -1 -2147483648 1
icmp sge - 32 -1 2147483647 0
icmp sge - 32 -1 P P
icmp sge - 32 -2147483648 0 0
icmp sge - 32 -2147483648 1 0
icmp sge - 32 -2147483648 -1 0
icmp sge - 32 -2147483648 -2147483648 1
icmp sge - 32 -2147483648 2147483647 0
icmp sge - 32 -2147483648 P P
icmp sge - 32 2147483647 0 1
icmp sge - 32 2147483647 1 1
icmp sge - 32 2147483647 -1 1
icmp sge - 32 2147483647 -2147483648 1
icmp sge - 32 2147483647 2147483647 1
icmp sge - 32 2147483647 P P
icmp sge - 32 P 0 P
icmp sge - 32 P 1 P
icmp sge - 32 P -1 P
icmp sge - 32 P -2147483648 P
icmp sge - 32 P 2147483647 P
icmp sge - 32 P P P
icmp sge samesign 32 0 0 1
icmp sge samesign 32 0 1 0
icmp sge samesign 32 0 -1 P
icmp sge samesign 32 0 -2147483648 P
icmp sge samesign 32 0 2147483647 0
icmp sge samesign 32 0 P P
icmp sge samesign 32 1 0 1
icmp sge samesign 32 1 1 1
icmp sge samesign 32 1 -1 P
icmp sge samesign 32 1 -2147483648 P
icmp sge samesign 32 1 2147483647 0
icmp sge samesign 32 1 P P
icmp sge samesign 32 -1 0 P
icmp sge samesign 32 -1 1 P
icmp sge samesign 32 -1 -1 1
icmp sge samesign 32 -1 -2147483648 1
icmp sge samesign 32 -1 2147483647 P
icmp sge samesign 32 -1 P P
icmp sge samesign 32 -2147483648 0 P
icmp sge samesign 32 -2147483648 1 P
icmp sge samesign 32 -2147483648 -1 0
icmp sge samesign 32 -2147483648 -2147483648 1
icmp sge samesign 32 -2147483648 2147483647 P
icmp sge samesign 32 -2147483648 P P
icmp sge samesign 32 2147483647 0 1
icmp sge samesign 32 2147483647 1 1
icmp sge samesign 32 2147483647 -1 P
icmp sge samesign 32 2147483647 -2147483648 P
icmp sge samesign 32 2147483647 2147483647 1
icmp sge samesign 32 2147483647 P P
icmp sge samesign 32 P 0 P
icmp sge samesign 32 P 1 P
icmp sge samesign 32 P -1 P
icmp sge samesign 32 P -2147483648 P
icmp sge samesign 32 P 2147483647 P
icmp sge samesign 32 P P P
icmp slt - 32 0 0 0
icmp slt - 32 0 1 1
icmp slt - 32 0 -1 0
icmp slt - 32 0 -2147483648 0
"

#guard failures table27 == []

def table28 : String := "
icmp slt - 32 0 2147483647 1
icmp slt - 32 0 P P
icmp slt - 32 1 0 0
icmp slt - 32 1 1 0
icmp slt - 32 1 -1 0
icmp slt - 32 1 -2147483648 0
icmp slt - 32 1 2147483647 1
icmp slt - 32 1 P P
icmp slt - 32 -1 0 1
icmp slt - 32 -1 1 1
icmp slt - 32 -1 -1 0
icmp slt - 32 -1 -2147483648 0
icmp slt - 32 -1 2147483647 1
icmp slt - 32 -1 P P
icmp slt - 32 -2147483648 0 1
icmp slt - 32 -2147483648 1 1
icmp slt - 32 -2147483648 -1 1
icmp slt - 32 -2147483648 -2147483648 0
icmp slt - 32 -2147483648 2147483647 1
icmp slt - 32 -2147483648 P P
icmp slt - 32 2147483647 0 0
icmp slt - 32 2147483647 1 0
icmp slt - 32 2147483647 -1 0
icmp slt - 32 2147483647 -2147483648 0
icmp slt - 32 2147483647 2147483647 0
icmp slt - 32 2147483647 P P
icmp slt - 32 P 0 P
icmp slt - 32 P 1 P
icmp slt - 32 P -1 P
icmp slt - 32 P -2147483648 P
icmp slt - 32 P 2147483647 P
icmp slt - 32 P P P
icmp slt samesign 32 0 0 0
icmp slt samesign 32 0 1 1
icmp slt samesign 32 0 -1 P
icmp slt samesign 32 0 -2147483648 P
icmp slt samesign 32 0 2147483647 1
icmp slt samesign 32 0 P P
icmp slt samesign 32 1 0 0
icmp slt samesign 32 1 1 0
icmp slt samesign 32 1 -1 P
icmp slt samesign 32 1 -2147483648 P
icmp slt samesign 32 1 2147483647 1
icmp slt samesign 32 1 P P
icmp slt samesign 32 -1 0 P
icmp slt samesign 32 -1 1 P
icmp slt samesign 32 -1 -1 0
icmp slt samesign 32 -1 -2147483648 0
icmp slt samesign 32 -1 2147483647 P
icmp slt samesign 32 -1 P P
icmp slt samesign 32 -2147483648 0 P
icmp slt samesign 32 -2147483648 1 P
icmp slt samesign 32 -2147483648 -1 1
icmp slt samesign 32 -2147483648 -2147483648 0
icmp slt samesign 32 -2147483648 2147483647 P
icmp slt samesign 32 -2147483648 P P
icmp slt samesign 32 2147483647 0 0
icmp slt samesign 32 2147483647 1 0
icmp slt samesign 32 2147483647 -1 P
icmp slt samesign 32 2147483647 -2147483648 P
icmp slt samesign 32 2147483647 2147483647 0
icmp slt samesign 32 2147483647 P P
icmp slt samesign 32 P 0 P
icmp slt samesign 32 P 1 P
icmp slt samesign 32 P -1 P
icmp slt samesign 32 P -2147483648 P
icmp slt samesign 32 P 2147483647 P
icmp slt samesign 32 P P P
icmp sle - 32 0 0 1
icmp sle - 32 0 1 1
icmp sle - 32 0 -1 0
icmp sle - 32 0 -2147483648 0
icmp sle - 32 0 2147483647 1
icmp sle - 32 0 P P
icmp sle - 32 1 0 0
icmp sle - 32 1 1 1
icmp sle - 32 1 -1 0
icmp sle - 32 1 -2147483648 0
icmp sle - 32 1 2147483647 1
icmp sle - 32 1 P P
icmp sle - 32 -1 0 1
icmp sle - 32 -1 1 1
icmp sle - 32 -1 -1 1
icmp sle - 32 -1 -2147483648 0
icmp sle - 32 -1 2147483647 1
icmp sle - 32 -1 P P
icmp sle - 32 -2147483648 0 1
icmp sle - 32 -2147483648 1 1
icmp sle - 32 -2147483648 -1 1
icmp sle - 32 -2147483648 -2147483648 1
icmp sle - 32 -2147483648 2147483647 1
icmp sle - 32 -2147483648 P P
icmp sle - 32 2147483647 0 0
icmp sle - 32 2147483647 1 0
icmp sle - 32 2147483647 -1 0
icmp sle - 32 2147483647 -2147483648 0
icmp sle - 32 2147483647 2147483647 1
icmp sle - 32 2147483647 P P
icmp sle - 32 P 0 P
icmp sle - 32 P 1 P
icmp sle - 32 P -1 P
icmp sle - 32 P -2147483648 P
icmp sle - 32 P 2147483647 P
icmp sle - 32 P P P
icmp sle samesign 32 0 0 1
icmp sle samesign 32 0 1 1
icmp sle samesign 32 0 -1 P
icmp sle samesign 32 0 -2147483648 P
icmp sle samesign 32 0 2147483647 1
icmp sle samesign 32 0 P P
icmp sle samesign 32 1 0 0
icmp sle samesign 32 1 1 1
icmp sle samesign 32 1 -1 P
icmp sle samesign 32 1 -2147483648 P
icmp sle samesign 32 1 2147483647 1
icmp sle samesign 32 1 P P
icmp sle samesign 32 -1 0 P
icmp sle samesign 32 -1 1 P
icmp sle samesign 32 -1 -1 1
icmp sle samesign 32 -1 -2147483648 0
icmp sle samesign 32 -1 2147483647 P
icmp sle samesign 32 -1 P P
icmp sle samesign 32 -2147483648 0 P
icmp sle samesign 32 -2147483648 1 P
icmp sle samesign 32 -2147483648 -1 1
icmp sle samesign 32 -2147483648 -2147483648 1
icmp sle samesign 32 -2147483648 2147483647 P
icmp sle samesign 32 -2147483648 P P
icmp sle samesign 32 2147483647 0 0
icmp sle samesign 32 2147483647 1 0
icmp sle samesign 32 2147483647 -1 P
icmp sle samesign 32 2147483647 -2147483648 P
icmp sle samesign 32 2147483647 2147483647 1
icmp sle samesign 32 2147483647 P P
icmp sle samesign 32 P 0 P
icmp sle samesign 32 P 1 P
icmp sle samesign 32 P -1 P
icmp sle samesign 32 P -2147483648 P
icmp sle samesign 32 P 2147483647 P
icmp sle samesign 32 P P P
icmp eq - 64 0 0 1
icmp eq - 64 0 1 0
icmp eq - 64 0 -1 0
icmp eq - 64 0 -9223372036854775808 0
icmp eq - 64 0 9223372036854775807 0
icmp eq - 64 0 P P
icmp eq - 64 1 0 0
icmp eq - 64 1 1 1
icmp eq - 64 1 -1 0
icmp eq - 64 1 -9223372036854775808 0
icmp eq - 64 1 9223372036854775807 0
icmp eq - 64 1 P P
icmp eq - 64 -1 0 0
icmp eq - 64 -1 1 0
icmp eq - 64 -1 -1 1
icmp eq - 64 -1 -9223372036854775808 0
icmp eq - 64 -1 9223372036854775807 0
icmp eq - 64 -1 P P
icmp eq - 64 -9223372036854775808 0 0
icmp eq - 64 -9223372036854775808 1 0
icmp eq - 64 -9223372036854775808 -1 0
icmp eq - 64 -9223372036854775808 -9223372036854775808 1
icmp eq - 64 -9223372036854775808 9223372036854775807 0
icmp eq - 64 -9223372036854775808 P P
icmp eq - 64 9223372036854775807 0 0
icmp eq - 64 9223372036854775807 1 0
icmp eq - 64 9223372036854775807 -1 0
icmp eq - 64 9223372036854775807 -9223372036854775808 0
icmp eq - 64 9223372036854775807 9223372036854775807 1
icmp eq - 64 9223372036854775807 P P
icmp eq - 64 P 0 P
icmp eq - 64 P 1 P
icmp eq - 64 P -1 P
icmp eq - 64 P -9223372036854775808 P
icmp eq - 64 P 9223372036854775807 P
icmp eq - 64 P P P
icmp eq samesign 64 0 0 1
icmp eq samesign 64 0 1 0
icmp eq samesign 64 0 -1 P
icmp eq samesign 64 0 -9223372036854775808 P
icmp eq samesign 64 0 9223372036854775807 0
icmp eq samesign 64 0 P P
icmp eq samesign 64 1 0 0
icmp eq samesign 64 1 1 1
icmp eq samesign 64 1 -1 P
icmp eq samesign 64 1 -9223372036854775808 P
icmp eq samesign 64 1 9223372036854775807 0
icmp eq samesign 64 1 P P
icmp eq samesign 64 -1 0 P
icmp eq samesign 64 -1 1 P
icmp eq samesign 64 -1 -1 1
icmp eq samesign 64 -1 -9223372036854775808 0
icmp eq samesign 64 -1 9223372036854775807 P
icmp eq samesign 64 -1 P P
icmp eq samesign 64 -9223372036854775808 0 P
icmp eq samesign 64 -9223372036854775808 1 P
icmp eq samesign 64 -9223372036854775808 -1 0
icmp eq samesign 64 -9223372036854775808 -9223372036854775808 1
icmp eq samesign 64 -9223372036854775808 9223372036854775807 P
icmp eq samesign 64 -9223372036854775808 P P
icmp eq samesign 64 9223372036854775807 0 0
icmp eq samesign 64 9223372036854775807 1 0
icmp eq samesign 64 9223372036854775807 -1 P
icmp eq samesign 64 9223372036854775807 -9223372036854775808 P
icmp eq samesign 64 9223372036854775807 9223372036854775807 1
icmp eq samesign 64 9223372036854775807 P P
icmp eq samesign 64 P 0 P
icmp eq samesign 64 P 1 P
icmp eq samesign 64 P -1 P
icmp eq samesign 64 P -9223372036854775808 P
icmp eq samesign 64 P 9223372036854775807 P
icmp eq samesign 64 P P P
icmp ne - 64 0 0 0
icmp ne - 64 0 1 1
icmp ne - 64 0 -1 1
icmp ne - 64 0 -9223372036854775808 1
icmp ne - 64 0 9223372036854775807 1
icmp ne - 64 0 P P
icmp ne - 64 1 0 1
icmp ne - 64 1 1 0
icmp ne - 64 1 -1 1
icmp ne - 64 1 -9223372036854775808 1
icmp ne - 64 1 9223372036854775807 1
icmp ne - 64 1 P P
icmp ne - 64 -1 0 1
icmp ne - 64 -1 1 1
icmp ne - 64 -1 -1 0
icmp ne - 64 -1 -9223372036854775808 1
icmp ne - 64 -1 9223372036854775807 1
icmp ne - 64 -1 P P
icmp ne - 64 -9223372036854775808 0 1
icmp ne - 64 -9223372036854775808 1 1
icmp ne - 64 -9223372036854775808 -1 1
icmp ne - 64 -9223372036854775808 -9223372036854775808 0
icmp ne - 64 -9223372036854775808 9223372036854775807 1
icmp ne - 64 -9223372036854775808 P P
icmp ne - 64 9223372036854775807 0 1
icmp ne - 64 9223372036854775807 1 1
icmp ne - 64 9223372036854775807 -1 1
icmp ne - 64 9223372036854775807 -9223372036854775808 1
icmp ne - 64 9223372036854775807 9223372036854775807 0
icmp ne - 64 9223372036854775807 P P
icmp ne - 64 P 0 P
icmp ne - 64 P 1 P
icmp ne - 64 P -1 P
icmp ne - 64 P -9223372036854775808 P
icmp ne - 64 P 9223372036854775807 P
icmp ne - 64 P P P
icmp ne samesign 64 0 0 0
icmp ne samesign 64 0 1 1
icmp ne samesign 64 0 -1 P
icmp ne samesign 64 0 -9223372036854775808 P
icmp ne samesign 64 0 9223372036854775807 1
icmp ne samesign 64 0 P P
icmp ne samesign 64 1 0 1
icmp ne samesign 64 1 1 0
icmp ne samesign 64 1 -1 P
icmp ne samesign 64 1 -9223372036854775808 P
icmp ne samesign 64 1 9223372036854775807 1
icmp ne samesign 64 1 P P
icmp ne samesign 64 -1 0 P
icmp ne samesign 64 -1 1 P
icmp ne samesign 64 -1 -1 0
icmp ne samesign 64 -1 -9223372036854775808 1
icmp ne samesign 64 -1 9223372036854775807 P
icmp ne samesign 64 -1 P P
icmp ne samesign 64 -9223372036854775808 0 P
icmp ne samesign 64 -9223372036854775808 1 P
icmp ne samesign 64 -9223372036854775808 -1 1
icmp ne samesign 64 -9223372036854775808 -9223372036854775808 0
icmp ne samesign 64 -9223372036854775808 9223372036854775807 P
icmp ne samesign 64 -9223372036854775808 P P
icmp ne samesign 64 9223372036854775807 0 1
icmp ne samesign 64 9223372036854775807 1 1
icmp ne samesign 64 9223372036854775807 -1 P
icmp ne samesign 64 9223372036854775807 -9223372036854775808 P
icmp ne samesign 64 9223372036854775807 9223372036854775807 0
icmp ne samesign 64 9223372036854775807 P P
icmp ne samesign 64 P 0 P
icmp ne samesign 64 P 1 P
icmp ne samesign 64 P -1 P
icmp ne samesign 64 P -9223372036854775808 P
icmp ne samesign 64 P 9223372036854775807 P
icmp ne samesign 64 P P P
icmp ugt - 64 0 0 0
icmp ugt - 64 0 1 0
icmp ugt - 64 0 -1 0
icmp ugt - 64 0 -9223372036854775808 0
icmp ugt - 64 0 9223372036854775807 0
icmp ugt - 64 0 P P
icmp ugt - 64 1 0 1
icmp ugt - 64 1 1 0
icmp ugt - 64 1 -1 0
icmp ugt - 64 1 -9223372036854775808 0
icmp ugt - 64 1 9223372036854775807 0
icmp ugt - 64 1 P P
icmp ugt - 64 -1 0 1
icmp ugt - 64 -1 1 1
icmp ugt - 64 -1 -1 0
icmp ugt - 64 -1 -9223372036854775808 1
icmp ugt - 64 -1 9223372036854775807 1
icmp ugt - 64 -1 P P
icmp ugt - 64 -9223372036854775808 0 1
icmp ugt - 64 -9223372036854775808 1 1
icmp ugt - 64 -9223372036854775808 -1 0
icmp ugt - 64 -9223372036854775808 -9223372036854775808 0
icmp ugt - 64 -9223372036854775808 9223372036854775807 1
icmp ugt - 64 -9223372036854775808 P P
icmp ugt - 64 9223372036854775807 0 1
icmp ugt - 64 9223372036854775807 1 1
icmp ugt - 64 9223372036854775807 -1 0
icmp ugt - 64 9223372036854775807 -9223372036854775808 0
icmp ugt - 64 9223372036854775807 9223372036854775807 0
icmp ugt - 64 9223372036854775807 P P
icmp ugt - 64 P 0 P
icmp ugt - 64 P 1 P
icmp ugt - 64 P -1 P
icmp ugt - 64 P -9223372036854775808 P
icmp ugt - 64 P 9223372036854775807 P
icmp ugt - 64 P P P
icmp ugt samesign 64 0 0 0
icmp ugt samesign 64 0 1 0
icmp ugt samesign 64 0 -1 P
icmp ugt samesign 64 0 -9223372036854775808 P
icmp ugt samesign 64 0 9223372036854775807 0
icmp ugt samesign 64 0 P P
icmp ugt samesign 64 1 0 1
icmp ugt samesign 64 1 1 0
icmp ugt samesign 64 1 -1 P
icmp ugt samesign 64 1 -9223372036854775808 P
icmp ugt samesign 64 1 9223372036854775807 0
icmp ugt samesign 64 1 P P
icmp ugt samesign 64 -1 0 P
icmp ugt samesign 64 -1 1 P
icmp ugt samesign 64 -1 -1 0
icmp ugt samesign 64 -1 -9223372036854775808 1
icmp ugt samesign 64 -1 9223372036854775807 P
icmp ugt samesign 64 -1 P P
icmp ugt samesign 64 -9223372036854775808 0 P
icmp ugt samesign 64 -9223372036854775808 1 P
icmp ugt samesign 64 -9223372036854775808 -1 0
icmp ugt samesign 64 -9223372036854775808 -9223372036854775808 0
icmp ugt samesign 64 -9223372036854775808 9223372036854775807 P
icmp ugt samesign 64 -9223372036854775808 P P
icmp ugt samesign 64 9223372036854775807 0 1
icmp ugt samesign 64 9223372036854775807 1 1
icmp ugt samesign 64 9223372036854775807 -1 P
icmp ugt samesign 64 9223372036854775807 -9223372036854775808 P
icmp ugt samesign 64 9223372036854775807 9223372036854775807 0
icmp ugt samesign 64 9223372036854775807 P P
icmp ugt samesign 64 P 0 P
icmp ugt samesign 64 P 1 P
icmp ugt samesign 64 P -1 P
icmp ugt samesign 64 P -9223372036854775808 P
icmp ugt samesign 64 P 9223372036854775807 P
icmp ugt samesign 64 P P P
icmp uge - 64 0 0 1
icmp uge - 64 0 1 0
icmp uge - 64 0 -1 0
icmp uge - 64 0 -9223372036854775808 0
icmp uge - 64 0 9223372036854775807 0
icmp uge - 64 0 P P
icmp uge - 64 1 0 1
icmp uge - 64 1 1 1
icmp uge - 64 1 -1 0
icmp uge - 64 1 -9223372036854775808 0
icmp uge - 64 1 9223372036854775807 0
icmp uge - 64 1 P P
icmp uge - 64 -1 0 1
icmp uge - 64 -1 1 1
icmp uge - 64 -1 -1 1
icmp uge - 64 -1 -9223372036854775808 1
icmp uge - 64 -1 9223372036854775807 1
icmp uge - 64 -1 P P
icmp uge - 64 -9223372036854775808 0 1
icmp uge - 64 -9223372036854775808 1 1
icmp uge - 64 -9223372036854775808 -1 0
icmp uge - 64 -9223372036854775808 -9223372036854775808 1
icmp uge - 64 -9223372036854775808 9223372036854775807 1
icmp uge - 64 -9223372036854775808 P P
icmp uge - 64 9223372036854775807 0 1
icmp uge - 64 9223372036854775807 1 1
icmp uge - 64 9223372036854775807 -1 0
icmp uge - 64 9223372036854775807 -9223372036854775808 0
icmp uge - 64 9223372036854775807 9223372036854775807 1
icmp uge - 64 9223372036854775807 P P
icmp uge - 64 P 0 P
icmp uge - 64 P 1 P
icmp uge - 64 P -1 P
icmp uge - 64 P -9223372036854775808 P
icmp uge - 64 P 9223372036854775807 P
icmp uge - 64 P P P
icmp uge samesign 64 0 0 1
icmp uge samesign 64 0 1 0
icmp uge samesign 64 0 -1 P
icmp uge samesign 64 0 -9223372036854775808 P
icmp uge samesign 64 0 9223372036854775807 0
icmp uge samesign 64 0 P P
icmp uge samesign 64 1 0 1
icmp uge samesign 64 1 1 1
"

#guard failures table28 == []

def table29 : String := "
icmp uge samesign 64 1 -1 P
icmp uge samesign 64 1 -9223372036854775808 P
icmp uge samesign 64 1 9223372036854775807 0
icmp uge samesign 64 1 P P
icmp uge samesign 64 -1 0 P
icmp uge samesign 64 -1 1 P
icmp uge samesign 64 -1 -1 1
icmp uge samesign 64 -1 -9223372036854775808 1
icmp uge samesign 64 -1 9223372036854775807 P
icmp uge samesign 64 -1 P P
icmp uge samesign 64 -9223372036854775808 0 P
icmp uge samesign 64 -9223372036854775808 1 P
icmp uge samesign 64 -9223372036854775808 -1 0
icmp uge samesign 64 -9223372036854775808 -9223372036854775808 1
icmp uge samesign 64 -9223372036854775808 9223372036854775807 P
icmp uge samesign 64 -9223372036854775808 P P
icmp uge samesign 64 9223372036854775807 0 1
icmp uge samesign 64 9223372036854775807 1 1
icmp uge samesign 64 9223372036854775807 -1 P
icmp uge samesign 64 9223372036854775807 -9223372036854775808 P
icmp uge samesign 64 9223372036854775807 9223372036854775807 1
icmp uge samesign 64 9223372036854775807 P P
icmp uge samesign 64 P 0 P
icmp uge samesign 64 P 1 P
icmp uge samesign 64 P -1 P
icmp uge samesign 64 P -9223372036854775808 P
icmp uge samesign 64 P 9223372036854775807 P
icmp uge samesign 64 P P P
icmp ult - 64 0 0 0
icmp ult - 64 0 1 1
icmp ult - 64 0 -1 1
icmp ult - 64 0 -9223372036854775808 1
icmp ult - 64 0 9223372036854775807 1
icmp ult - 64 0 P P
icmp ult - 64 1 0 0
icmp ult - 64 1 1 0
icmp ult - 64 1 -1 1
icmp ult - 64 1 -9223372036854775808 1
icmp ult - 64 1 9223372036854775807 1
icmp ult - 64 1 P P
icmp ult - 64 -1 0 0
icmp ult - 64 -1 1 0
icmp ult - 64 -1 -1 0
icmp ult - 64 -1 -9223372036854775808 0
icmp ult - 64 -1 9223372036854775807 0
icmp ult - 64 -1 P P
icmp ult - 64 -9223372036854775808 0 0
icmp ult - 64 -9223372036854775808 1 0
icmp ult - 64 -9223372036854775808 -1 1
icmp ult - 64 -9223372036854775808 -9223372036854775808 0
icmp ult - 64 -9223372036854775808 9223372036854775807 0
icmp ult - 64 -9223372036854775808 P P
icmp ult - 64 9223372036854775807 0 0
icmp ult - 64 9223372036854775807 1 0
icmp ult - 64 9223372036854775807 -1 1
icmp ult - 64 9223372036854775807 -9223372036854775808 1
icmp ult - 64 9223372036854775807 9223372036854775807 0
icmp ult - 64 9223372036854775807 P P
icmp ult - 64 P 0 P
icmp ult - 64 P 1 P
icmp ult - 64 P -1 P
icmp ult - 64 P -9223372036854775808 P
icmp ult - 64 P 9223372036854775807 P
icmp ult - 64 P P P
icmp ult samesign 64 0 0 0
icmp ult samesign 64 0 1 1
icmp ult samesign 64 0 -1 P
icmp ult samesign 64 0 -9223372036854775808 P
icmp ult samesign 64 0 9223372036854775807 1
icmp ult samesign 64 0 P P
icmp ult samesign 64 1 0 0
icmp ult samesign 64 1 1 0
icmp ult samesign 64 1 -1 P
icmp ult samesign 64 1 -9223372036854775808 P
icmp ult samesign 64 1 9223372036854775807 1
icmp ult samesign 64 1 P P
icmp ult samesign 64 -1 0 P
icmp ult samesign 64 -1 1 P
icmp ult samesign 64 -1 -1 0
icmp ult samesign 64 -1 -9223372036854775808 0
icmp ult samesign 64 -1 9223372036854775807 P
icmp ult samesign 64 -1 P P
icmp ult samesign 64 -9223372036854775808 0 P
icmp ult samesign 64 -9223372036854775808 1 P
icmp ult samesign 64 -9223372036854775808 -1 1
icmp ult samesign 64 -9223372036854775808 -9223372036854775808 0
icmp ult samesign 64 -9223372036854775808 9223372036854775807 P
icmp ult samesign 64 -9223372036854775808 P P
icmp ult samesign 64 9223372036854775807 0 0
icmp ult samesign 64 9223372036854775807 1 0
icmp ult samesign 64 9223372036854775807 -1 P
icmp ult samesign 64 9223372036854775807 -9223372036854775808 P
icmp ult samesign 64 9223372036854775807 9223372036854775807 0
icmp ult samesign 64 9223372036854775807 P P
icmp ult samesign 64 P 0 P
icmp ult samesign 64 P 1 P
icmp ult samesign 64 P -1 P
icmp ult samesign 64 P -9223372036854775808 P
icmp ult samesign 64 P 9223372036854775807 P
icmp ult samesign 64 P P P
icmp ule - 64 0 0 1
icmp ule - 64 0 1 1
icmp ule - 64 0 -1 1
icmp ule - 64 0 -9223372036854775808 1
icmp ule - 64 0 9223372036854775807 1
icmp ule - 64 0 P P
icmp ule - 64 1 0 0
icmp ule - 64 1 1 1
icmp ule - 64 1 -1 1
icmp ule - 64 1 -9223372036854775808 1
icmp ule - 64 1 9223372036854775807 1
icmp ule - 64 1 P P
icmp ule - 64 -1 0 0
icmp ule - 64 -1 1 0
icmp ule - 64 -1 -1 1
icmp ule - 64 -1 -9223372036854775808 0
icmp ule - 64 -1 9223372036854775807 0
icmp ule - 64 -1 P P
icmp ule - 64 -9223372036854775808 0 0
icmp ule - 64 -9223372036854775808 1 0
icmp ule - 64 -9223372036854775808 -1 1
icmp ule - 64 -9223372036854775808 -9223372036854775808 1
icmp ule - 64 -9223372036854775808 9223372036854775807 0
icmp ule - 64 -9223372036854775808 P P
icmp ule - 64 9223372036854775807 0 0
icmp ule - 64 9223372036854775807 1 0
icmp ule - 64 9223372036854775807 -1 1
icmp ule - 64 9223372036854775807 -9223372036854775808 1
icmp ule - 64 9223372036854775807 9223372036854775807 1
icmp ule - 64 9223372036854775807 P P
icmp ule - 64 P 0 P
icmp ule - 64 P 1 P
icmp ule - 64 P -1 P
icmp ule - 64 P -9223372036854775808 P
icmp ule - 64 P 9223372036854775807 P
icmp ule - 64 P P P
icmp ule samesign 64 0 0 1
icmp ule samesign 64 0 1 1
icmp ule samesign 64 0 -1 P
icmp ule samesign 64 0 -9223372036854775808 P
icmp ule samesign 64 0 9223372036854775807 1
icmp ule samesign 64 0 P P
icmp ule samesign 64 1 0 0
icmp ule samesign 64 1 1 1
icmp ule samesign 64 1 -1 P
icmp ule samesign 64 1 -9223372036854775808 P
icmp ule samesign 64 1 9223372036854775807 1
icmp ule samesign 64 1 P P
icmp ule samesign 64 -1 0 P
icmp ule samesign 64 -1 1 P
icmp ule samesign 64 -1 -1 1
icmp ule samesign 64 -1 -9223372036854775808 0
icmp ule samesign 64 -1 9223372036854775807 P
icmp ule samesign 64 -1 P P
icmp ule samesign 64 -9223372036854775808 0 P
icmp ule samesign 64 -9223372036854775808 1 P
icmp ule samesign 64 -9223372036854775808 -1 1
icmp ule samesign 64 -9223372036854775808 -9223372036854775808 1
icmp ule samesign 64 -9223372036854775808 9223372036854775807 P
icmp ule samesign 64 -9223372036854775808 P P
icmp ule samesign 64 9223372036854775807 0 0
icmp ule samesign 64 9223372036854775807 1 0
icmp ule samesign 64 9223372036854775807 -1 P
icmp ule samesign 64 9223372036854775807 -9223372036854775808 P
icmp ule samesign 64 9223372036854775807 9223372036854775807 1
icmp ule samesign 64 9223372036854775807 P P
icmp ule samesign 64 P 0 P
icmp ule samesign 64 P 1 P
icmp ule samesign 64 P -1 P
icmp ule samesign 64 P -9223372036854775808 P
icmp ule samesign 64 P 9223372036854775807 P
icmp ule samesign 64 P P P
icmp sgt - 64 0 0 0
icmp sgt - 64 0 1 0
icmp sgt - 64 0 -1 1
icmp sgt - 64 0 -9223372036854775808 1
icmp sgt - 64 0 9223372036854775807 0
icmp sgt - 64 0 P P
icmp sgt - 64 1 0 1
icmp sgt - 64 1 1 0
icmp sgt - 64 1 -1 1
icmp sgt - 64 1 -9223372036854775808 1
icmp sgt - 64 1 9223372036854775807 0
icmp sgt - 64 1 P P
icmp sgt - 64 -1 0 0
icmp sgt - 64 -1 1 0
icmp sgt - 64 -1 -1 0
icmp sgt - 64 -1 -9223372036854775808 1
icmp sgt - 64 -1 9223372036854775807 0
icmp sgt - 64 -1 P P
icmp sgt - 64 -9223372036854775808 0 0
icmp sgt - 64 -9223372036854775808 1 0
icmp sgt - 64 -9223372036854775808 -1 0
icmp sgt - 64 -9223372036854775808 -9223372036854775808 0
icmp sgt - 64 -9223372036854775808 9223372036854775807 0
icmp sgt - 64 -9223372036854775808 P P
icmp sgt - 64 9223372036854775807 0 1
icmp sgt - 64 9223372036854775807 1 1
icmp sgt - 64 9223372036854775807 -1 1
icmp sgt - 64 9223372036854775807 -9223372036854775808 1
icmp sgt - 64 9223372036854775807 9223372036854775807 0
icmp sgt - 64 9223372036854775807 P P
icmp sgt - 64 P 0 P
icmp sgt - 64 P 1 P
icmp sgt - 64 P -1 P
icmp sgt - 64 P -9223372036854775808 P
icmp sgt - 64 P 9223372036854775807 P
icmp sgt - 64 P P P
icmp sgt samesign 64 0 0 0
icmp sgt samesign 64 0 1 0
icmp sgt samesign 64 0 -1 P
icmp sgt samesign 64 0 -9223372036854775808 P
icmp sgt samesign 64 0 9223372036854775807 0
icmp sgt samesign 64 0 P P
icmp sgt samesign 64 1 0 1
icmp sgt samesign 64 1 1 0
icmp sgt samesign 64 1 -1 P
icmp sgt samesign 64 1 -9223372036854775808 P
icmp sgt samesign 64 1 9223372036854775807 0
icmp sgt samesign 64 1 P P
icmp sgt samesign 64 -1 0 P
icmp sgt samesign 64 -1 1 P
icmp sgt samesign 64 -1 -1 0
icmp sgt samesign 64 -1 -9223372036854775808 1
icmp sgt samesign 64 -1 9223372036854775807 P
icmp sgt samesign 64 -1 P P
icmp sgt samesign 64 -9223372036854775808 0 P
icmp sgt samesign 64 -9223372036854775808 1 P
icmp sgt samesign 64 -9223372036854775808 -1 0
icmp sgt samesign 64 -9223372036854775808 -9223372036854775808 0
icmp sgt samesign 64 -9223372036854775808 9223372036854775807 P
icmp sgt samesign 64 -9223372036854775808 P P
icmp sgt samesign 64 9223372036854775807 0 1
icmp sgt samesign 64 9223372036854775807 1 1
icmp sgt samesign 64 9223372036854775807 -1 P
icmp sgt samesign 64 9223372036854775807 -9223372036854775808 P
icmp sgt samesign 64 9223372036854775807 9223372036854775807 0
icmp sgt samesign 64 9223372036854775807 P P
icmp sgt samesign 64 P 0 P
icmp sgt samesign 64 P 1 P
icmp sgt samesign 64 P -1 P
icmp sgt samesign 64 P -9223372036854775808 P
icmp sgt samesign 64 P 9223372036854775807 P
icmp sgt samesign 64 P P P
icmp sge - 64 0 0 1
icmp sge - 64 0 1 0
icmp sge - 64 0 -1 1
icmp sge - 64 0 -9223372036854775808 1
icmp sge - 64 0 9223372036854775807 0
icmp sge - 64 0 P P
icmp sge - 64 1 0 1
icmp sge - 64 1 1 1
icmp sge - 64 1 -1 1
icmp sge - 64 1 -9223372036854775808 1
icmp sge - 64 1 9223372036854775807 0
icmp sge - 64 1 P P
icmp sge - 64 -1 0 0
icmp sge - 64 -1 1 0
icmp sge - 64 -1 -1 1
icmp sge - 64 -1 -9223372036854775808 1
icmp sge - 64 -1 9223372036854775807 0
icmp sge - 64 -1 P P
icmp sge - 64 -9223372036854775808 0 0
icmp sge - 64 -9223372036854775808 1 0
icmp sge - 64 -9223372036854775808 -1 0
icmp sge - 64 -9223372036854775808 -9223372036854775808 1
icmp sge - 64 -9223372036854775808 9223372036854775807 0
icmp sge - 64 -9223372036854775808 P P
icmp sge - 64 9223372036854775807 0 1
icmp sge - 64 9223372036854775807 1 1
icmp sge - 64 9223372036854775807 -1 1
icmp sge - 64 9223372036854775807 -9223372036854775808 1
icmp sge - 64 9223372036854775807 9223372036854775807 1
icmp sge - 64 9223372036854775807 P P
icmp sge - 64 P 0 P
icmp sge - 64 P 1 P
icmp sge - 64 P -1 P
icmp sge - 64 P -9223372036854775808 P
icmp sge - 64 P 9223372036854775807 P
icmp sge - 64 P P P
icmp sge samesign 64 0 0 1
icmp sge samesign 64 0 1 0
icmp sge samesign 64 0 -1 P
icmp sge samesign 64 0 -9223372036854775808 P
icmp sge samesign 64 0 9223372036854775807 0
icmp sge samesign 64 0 P P
icmp sge samesign 64 1 0 1
icmp sge samesign 64 1 1 1
icmp sge samesign 64 1 -1 P
icmp sge samesign 64 1 -9223372036854775808 P
icmp sge samesign 64 1 9223372036854775807 0
icmp sge samesign 64 1 P P
icmp sge samesign 64 -1 0 P
icmp sge samesign 64 -1 1 P
icmp sge samesign 64 -1 -1 1
icmp sge samesign 64 -1 -9223372036854775808 1
icmp sge samesign 64 -1 9223372036854775807 P
icmp sge samesign 64 -1 P P
icmp sge samesign 64 -9223372036854775808 0 P
icmp sge samesign 64 -9223372036854775808 1 P
icmp sge samesign 64 -9223372036854775808 -1 0
icmp sge samesign 64 -9223372036854775808 -9223372036854775808 1
icmp sge samesign 64 -9223372036854775808 9223372036854775807 P
icmp sge samesign 64 -9223372036854775808 P P
icmp sge samesign 64 9223372036854775807 0 1
icmp sge samesign 64 9223372036854775807 1 1
icmp sge samesign 64 9223372036854775807 -1 P
icmp sge samesign 64 9223372036854775807 -9223372036854775808 P
icmp sge samesign 64 9223372036854775807 9223372036854775807 1
icmp sge samesign 64 9223372036854775807 P P
icmp sge samesign 64 P 0 P
icmp sge samesign 64 P 1 P
icmp sge samesign 64 P -1 P
icmp sge samesign 64 P -9223372036854775808 P
icmp sge samesign 64 P 9223372036854775807 P
icmp sge samesign 64 P P P
icmp slt - 64 0 0 0
icmp slt - 64 0 1 1
icmp slt - 64 0 -1 0
icmp slt - 64 0 -9223372036854775808 0
icmp slt - 64 0 9223372036854775807 1
icmp slt - 64 0 P P
icmp slt - 64 1 0 0
icmp slt - 64 1 1 0
icmp slt - 64 1 -1 0
icmp slt - 64 1 -9223372036854775808 0
icmp slt - 64 1 9223372036854775807 1
icmp slt - 64 1 P P
icmp slt - 64 -1 0 1
icmp slt - 64 -1 1 1
icmp slt - 64 -1 -1 0
icmp slt - 64 -1 -9223372036854775808 0
icmp slt - 64 -1 9223372036854775807 1
icmp slt - 64 -1 P P
icmp slt - 64 -9223372036854775808 0 1
icmp slt - 64 -9223372036854775808 1 1
icmp slt - 64 -9223372036854775808 -1 1
icmp slt - 64 -9223372036854775808 -9223372036854775808 0
icmp slt - 64 -9223372036854775808 9223372036854775807 1
icmp slt - 64 -9223372036854775808 P P
icmp slt - 64 9223372036854775807 0 0
icmp slt - 64 9223372036854775807 1 0
icmp slt - 64 9223372036854775807 -1 0
icmp slt - 64 9223372036854775807 -9223372036854775808 0
icmp slt - 64 9223372036854775807 9223372036854775807 0
icmp slt - 64 9223372036854775807 P P
icmp slt - 64 P 0 P
icmp slt - 64 P 1 P
icmp slt - 64 P -1 P
icmp slt - 64 P -9223372036854775808 P
icmp slt - 64 P 9223372036854775807 P
icmp slt - 64 P P P
icmp slt samesign 64 0 0 0
icmp slt samesign 64 0 1 1
icmp slt samesign 64 0 -1 P
icmp slt samesign 64 0 -9223372036854775808 P
icmp slt samesign 64 0 9223372036854775807 1
icmp slt samesign 64 0 P P
icmp slt samesign 64 1 0 0
icmp slt samesign 64 1 1 0
icmp slt samesign 64 1 -1 P
icmp slt samesign 64 1 -9223372036854775808 P
icmp slt samesign 64 1 9223372036854775807 1
icmp slt samesign 64 1 P P
icmp slt samesign 64 -1 0 P
icmp slt samesign 64 -1 1 P
icmp slt samesign 64 -1 -1 0
icmp slt samesign 64 -1 -9223372036854775808 0
icmp slt samesign 64 -1 9223372036854775807 P
icmp slt samesign 64 -1 P P
icmp slt samesign 64 -9223372036854775808 0 P
icmp slt samesign 64 -9223372036854775808 1 P
icmp slt samesign 64 -9223372036854775808 -1 1
icmp slt samesign 64 -9223372036854775808 -9223372036854775808 0
icmp slt samesign 64 -9223372036854775808 9223372036854775807 P
icmp slt samesign 64 -9223372036854775808 P P
icmp slt samesign 64 9223372036854775807 0 0
icmp slt samesign 64 9223372036854775807 1 0
icmp slt samesign 64 9223372036854775807 -1 P
icmp slt samesign 64 9223372036854775807 -9223372036854775808 P
icmp slt samesign 64 9223372036854775807 9223372036854775807 0
icmp slt samesign 64 9223372036854775807 P P
icmp slt samesign 64 P 0 P
icmp slt samesign 64 P 1 P
icmp slt samesign 64 P -1 P
icmp slt samesign 64 P -9223372036854775808 P
icmp slt samesign 64 P 9223372036854775807 P
icmp slt samesign 64 P P P
icmp sle - 64 0 0 1
icmp sle - 64 0 1 1
icmp sle - 64 0 -1 0
icmp sle - 64 0 -9223372036854775808 0
icmp sle - 64 0 9223372036854775807 1
icmp sle - 64 0 P P
icmp sle - 64 1 0 0
icmp sle - 64 1 1 1
icmp sle - 64 1 -1 0
icmp sle - 64 1 -9223372036854775808 0
icmp sle - 64 1 9223372036854775807 1
icmp sle - 64 1 P P
"

#guard failures table29 == []

def table30 : String := "
icmp sle - 64 -1 0 1
icmp sle - 64 -1 1 1
icmp sle - 64 -1 -1 1
icmp sle - 64 -1 -9223372036854775808 0
icmp sle - 64 -1 9223372036854775807 1
icmp sle - 64 -1 P P
icmp sle - 64 -9223372036854775808 0 1
icmp sle - 64 -9223372036854775808 1 1
icmp sle - 64 -9223372036854775808 -1 1
icmp sle - 64 -9223372036854775808 -9223372036854775808 1
icmp sle - 64 -9223372036854775808 9223372036854775807 1
icmp sle - 64 -9223372036854775808 P P
icmp sle - 64 9223372036854775807 0 0
icmp sle - 64 9223372036854775807 1 0
icmp sle - 64 9223372036854775807 -1 0
icmp sle - 64 9223372036854775807 -9223372036854775808 0
icmp sle - 64 9223372036854775807 9223372036854775807 1
icmp sle - 64 9223372036854775807 P P
icmp sle - 64 P 0 P
icmp sle - 64 P 1 P
icmp sle - 64 P -1 P
icmp sle - 64 P -9223372036854775808 P
icmp sle - 64 P 9223372036854775807 P
icmp sle - 64 P P P
icmp sle samesign 64 0 0 1
icmp sle samesign 64 0 1 1
icmp sle samesign 64 0 -1 P
icmp sle samesign 64 0 -9223372036854775808 P
icmp sle samesign 64 0 9223372036854775807 1
icmp sle samesign 64 0 P P
icmp sle samesign 64 1 0 0
icmp sle samesign 64 1 1 1
icmp sle samesign 64 1 -1 P
icmp sle samesign 64 1 -9223372036854775808 P
icmp sle samesign 64 1 9223372036854775807 1
icmp sle samesign 64 1 P P
icmp sle samesign 64 -1 0 P
icmp sle samesign 64 -1 1 P
icmp sle samesign 64 -1 -1 1
icmp sle samesign 64 -1 -9223372036854775808 0
icmp sle samesign 64 -1 9223372036854775807 P
icmp sle samesign 64 -1 P P
icmp sle samesign 64 -9223372036854775808 0 P
icmp sle samesign 64 -9223372036854775808 1 P
icmp sle samesign 64 -9223372036854775808 -1 1
icmp sle samesign 64 -9223372036854775808 -9223372036854775808 1
icmp sle samesign 64 -9223372036854775808 9223372036854775807 P
icmp sle samesign 64 -9223372036854775808 P P
icmp sle samesign 64 9223372036854775807 0 0
icmp sle samesign 64 9223372036854775807 1 0
icmp sle samesign 64 9223372036854775807 -1 P
icmp sle samesign 64 9223372036854775807 -9223372036854775808 P
icmp sle samesign 64 9223372036854775807 9223372036854775807 1
icmp sle samesign 64 9223372036854775807 P P
icmp sle samesign 64 P 0 P
icmp sle samesign 64 P 1 P
icmp sle samesign 64 P -1 P
icmp sle samesign 64 P -9223372036854775808 P
icmp sle samesign 64 P 9223372036854775807 P
icmp sle samesign 64 P P P
cast trunc - 8 1 0 0
cast trunc - 8 1 1 1
cast trunc - 8 1 -1 1
cast trunc - 8 1 -128 0
cast trunc - 8 1 127 1
cast trunc - 8 1 2 0
cast trunc - 8 1 -2 0
cast trunc - 8 1 8 0
cast trunc - 8 1 7 1
cast trunc - 8 1 3 1
cast trunc - 8 1 16 0
cast trunc - 8 1 P P
cast trunc nuw 8 1 0 0
cast trunc nuw 8 1 1 1
cast trunc nuw 8 1 -1 P
cast trunc nuw 8 1 -128 P
cast trunc nuw 8 1 127 P
cast trunc nuw 8 1 2 P
cast trunc nuw 8 1 -2 P
cast trunc nuw 8 1 8 P
cast trunc nuw 8 1 7 P
cast trunc nuw 8 1 3 P
cast trunc nuw 8 1 16 P
cast trunc nuw 8 1 P P
cast trunc nsw 8 1 0 0
cast trunc nsw 8 1 1 P
cast trunc nsw 8 1 -1 1
cast trunc nsw 8 1 -128 P
cast trunc nsw 8 1 127 P
cast trunc nsw 8 1 2 P
cast trunc nsw 8 1 -2 P
cast trunc nsw 8 1 8 P
cast trunc nsw 8 1 7 P
cast trunc nsw 8 1 3 P
cast trunc nsw 8 1 16 P
cast trunc nsw 8 1 P P
cast trunc nuw,nsw 8 1 0 0
cast trunc nuw,nsw 8 1 1 P
cast trunc nuw,nsw 8 1 -1 P
cast trunc nuw,nsw 8 1 -128 P
cast trunc nuw,nsw 8 1 127 P
cast trunc nuw,nsw 8 1 2 P
cast trunc nuw,nsw 8 1 -2 P
cast trunc nuw,nsw 8 1 8 P
cast trunc nuw,nsw 8 1 7 P
cast trunc nuw,nsw 8 1 3 P
cast trunc nuw,nsw 8 1 16 P
cast trunc nuw,nsw 8 1 P P
cast trunc - 16 8 0 0
cast trunc - 16 8 1 1
cast trunc - 16 8 -1 -1
cast trunc - 16 8 -32768 0
cast trunc - 16 8 32767 -1
cast trunc - 16 8 2 2
cast trunc - 16 8 -2 -2
cast trunc - 16 8 16 16
cast trunc - 16 8 15 15
cast trunc - 16 8 3 3
cast trunc - 16 8 256 0
cast trunc - 16 8 P P
cast trunc nuw 16 8 0 0
cast trunc nuw 16 8 1 1
cast trunc nuw 16 8 -1 P
cast trunc nuw 16 8 -32768 P
cast trunc nuw 16 8 32767 P
cast trunc nuw 16 8 2 2
cast trunc nuw 16 8 -2 P
cast trunc nuw 16 8 16 16
cast trunc nuw 16 8 15 15
cast trunc nuw 16 8 3 3
cast trunc nuw 16 8 256 P
cast trunc nuw 16 8 P P
cast trunc nsw 16 8 0 0
cast trunc nsw 16 8 1 1
cast trunc nsw 16 8 -1 -1
cast trunc nsw 16 8 -32768 P
cast trunc nsw 16 8 32767 P
cast trunc nsw 16 8 2 2
cast trunc nsw 16 8 -2 -2
cast trunc nsw 16 8 16 16
cast trunc nsw 16 8 15 15
cast trunc nsw 16 8 3 3
cast trunc nsw 16 8 256 P
cast trunc nsw 16 8 P P
cast trunc nuw,nsw 16 8 0 0
cast trunc nuw,nsw 16 8 1 1
cast trunc nuw,nsw 16 8 -1 P
cast trunc nuw,nsw 16 8 -32768 P
cast trunc nuw,nsw 16 8 32767 P
cast trunc nuw,nsw 16 8 2 2
cast trunc nuw,nsw 16 8 -2 P
cast trunc nuw,nsw 16 8 16 16
cast trunc nuw,nsw 16 8 15 15
cast trunc nuw,nsw 16 8 3 3
cast trunc nuw,nsw 16 8 256 P
cast trunc nuw,nsw 16 8 P P
cast trunc - 32 8 0 0
cast trunc - 32 8 1 1
cast trunc - 32 8 -1 -1
cast trunc - 32 8 -2147483648 0
cast trunc - 32 8 2147483647 -1
cast trunc - 32 8 2 2
cast trunc - 32 8 -2 -2
cast trunc - 32 8 32 32
cast trunc - 32 8 31 31
cast trunc - 32 8 3 3
cast trunc - 32 8 65536 0
cast trunc - 32 8 P P
cast trunc nuw 32 8 0 0
cast trunc nuw 32 8 1 1
cast trunc nuw 32 8 -1 P
cast trunc nuw 32 8 -2147483648 P
cast trunc nuw 32 8 2147483647 P
cast trunc nuw 32 8 2 2
cast trunc nuw 32 8 -2 P
cast trunc nuw 32 8 32 32
cast trunc nuw 32 8 31 31
cast trunc nuw 32 8 3 3
cast trunc nuw 32 8 65536 P
cast trunc nuw 32 8 P P
cast trunc nsw 32 8 0 0
cast trunc nsw 32 8 1 1
cast trunc nsw 32 8 -1 -1
cast trunc nsw 32 8 -2147483648 P
cast trunc nsw 32 8 2147483647 P
cast trunc nsw 32 8 2 2
cast trunc nsw 32 8 -2 -2
cast trunc nsw 32 8 32 32
cast trunc nsw 32 8 31 31
cast trunc nsw 32 8 3 3
cast trunc nsw 32 8 65536 P
cast trunc nsw 32 8 P P
cast trunc nuw,nsw 32 8 0 0
cast trunc nuw,nsw 32 8 1 1
cast trunc nuw,nsw 32 8 -1 P
cast trunc nuw,nsw 32 8 -2147483648 P
cast trunc nuw,nsw 32 8 2147483647 P
cast trunc nuw,nsw 32 8 2 2
cast trunc nuw,nsw 32 8 -2 P
cast trunc nuw,nsw 32 8 32 32
cast trunc nuw,nsw 32 8 31 31
cast trunc nuw,nsw 32 8 3 3
cast trunc nuw,nsw 32 8 65536 P
cast trunc nuw,nsw 32 8 P P
cast trunc - 64 32 0 0
cast trunc - 64 32 1 1
cast trunc - 64 32 -1 -1
cast trunc - 64 32 -9223372036854775808 0
cast trunc - 64 32 9223372036854775807 -1
cast trunc - 64 32 2 2
cast trunc - 64 32 -2 -2
cast trunc - 64 32 64 64
cast trunc - 64 32 63 63
cast trunc - 64 32 3 3
cast trunc - 64 32 4294967296 0
cast trunc - 64 32 P P
cast trunc nuw 64 32 0 0
cast trunc nuw 64 32 1 1
cast trunc nuw 64 32 -1 P
cast trunc nuw 64 32 -9223372036854775808 P
cast trunc nuw 64 32 9223372036854775807 P
cast trunc nuw 64 32 2 2
cast trunc nuw 64 32 -2 P
cast trunc nuw 64 32 64 64
cast trunc nuw 64 32 63 63
cast trunc nuw 64 32 3 3
cast trunc nuw 64 32 4294967296 P
cast trunc nuw 64 32 P P
cast trunc nsw 64 32 0 0
cast trunc nsw 64 32 1 1
cast trunc nsw 64 32 -1 -1
cast trunc nsw 64 32 -9223372036854775808 P
cast trunc nsw 64 32 9223372036854775807 P
cast trunc nsw 64 32 2 2
cast trunc nsw 64 32 -2 -2
cast trunc nsw 64 32 64 64
cast trunc nsw 64 32 63 63
cast trunc nsw 64 32 3 3
cast trunc nsw 64 32 4294967296 P
cast trunc nsw 64 32 P P
cast trunc nuw,nsw 64 32 0 0
cast trunc nuw,nsw 64 32 1 1
cast trunc nuw,nsw 64 32 -1 P
cast trunc nuw,nsw 64 32 -9223372036854775808 P
cast trunc nuw,nsw 64 32 9223372036854775807 P
cast trunc nuw,nsw 64 32 2 2
cast trunc nuw,nsw 64 32 -2 P
cast trunc nuw,nsw 64 32 64 64
cast trunc nuw,nsw 64 32 63 63
cast trunc nuw,nsw 64 32 3 3
cast trunc nuw,nsw 64 32 4294967296 P
cast trunc nuw,nsw 64 32 P P
cast trunc - 128 64 0 0
cast trunc - 128 64 1 1
cast trunc - 128 64 -1 -1
cast trunc - 128 64 -170141183460469231731687303715884105728 0
cast trunc - 128 64 170141183460469231731687303715884105727 -1
cast trunc - 128 64 2 2
cast trunc - 128 64 -2 -2
cast trunc - 128 64 128 128
cast trunc - 128 64 127 127
cast trunc - 128 64 3 3
cast trunc - 128 64 18446744073709551616 0
cast trunc - 128 64 P P
cast trunc nuw 128 64 0 0
cast trunc nuw 128 64 1 1
cast trunc nuw 128 64 -1 P
cast trunc nuw 128 64 -170141183460469231731687303715884105728 P
cast trunc nuw 128 64 170141183460469231731687303715884105727 P
cast trunc nuw 128 64 2 2
cast trunc nuw 128 64 -2 P
cast trunc nuw 128 64 128 128
cast trunc nuw 128 64 127 127
cast trunc nuw 128 64 3 3
cast trunc nuw 128 64 18446744073709551616 P
cast trunc nuw 128 64 P P
cast trunc nsw 128 64 0 0
cast trunc nsw 128 64 1 1
cast trunc nsw 128 64 -1 -1
cast trunc nsw 128 64 -170141183460469231731687303715884105728 P
cast trunc nsw 128 64 170141183460469231731687303715884105727 P
cast trunc nsw 128 64 2 2
cast trunc nsw 128 64 -2 -2
cast trunc nsw 128 64 128 128
cast trunc nsw 128 64 127 127
cast trunc nsw 128 64 3 3
cast trunc nsw 128 64 18446744073709551616 P
cast trunc nsw 128 64 P P
cast trunc nuw,nsw 128 64 0 0
cast trunc nuw,nsw 128 64 1 1
cast trunc nuw,nsw 128 64 -1 P
cast trunc nuw,nsw 128 64 -170141183460469231731687303715884105728 P
cast trunc nuw,nsw 128 64 170141183460469231731687303715884105727 P
cast trunc nuw,nsw 128 64 2 2
cast trunc nuw,nsw 128 64 -2 P
cast trunc nuw,nsw 128 64 128 128
cast trunc nuw,nsw 128 64 127 127
cast trunc nuw,nsw 128 64 3 3
cast trunc nuw,nsw 128 64 18446744073709551616 P
cast trunc nuw,nsw 128 64 P P
cast trunc - 32 31 0 0
cast trunc - 32 31 1 1
cast trunc - 32 31 -1 -1
cast trunc - 32 31 -2147483648 0
cast trunc - 32 31 2147483647 -1
cast trunc - 32 31 2 2
cast trunc - 32 31 -2 -2
cast trunc - 32 31 32 32
cast trunc - 32 31 31 31
cast trunc - 32 31 3 3
cast trunc - 32 31 65536 65536
cast trunc - 32 31 P P
cast trunc nuw 32 31 0 0
cast trunc nuw 32 31 1 1
cast trunc nuw 32 31 -1 P
cast trunc nuw 32 31 -2147483648 P
cast trunc nuw 32 31 2147483647 -1
cast trunc nuw 32 31 2 2
cast trunc nuw 32 31 -2 P
cast trunc nuw 32 31 32 32
cast trunc nuw 32 31 31 31
cast trunc nuw 32 31 3 3
cast trunc nuw 32 31 65536 65536
cast trunc nuw 32 31 P P
cast trunc nsw 32 31 0 0
cast trunc nsw 32 31 1 1
cast trunc nsw 32 31 -1 -1
cast trunc nsw 32 31 -2147483648 P
cast trunc nsw 32 31 2147483647 P
cast trunc nsw 32 31 2 2
cast trunc nsw 32 31 -2 -2
cast trunc nsw 32 31 32 32
cast trunc nsw 32 31 31 31
cast trunc nsw 32 31 3 3
cast trunc nsw 32 31 65536 65536
cast trunc nsw 32 31 P P
cast trunc nuw,nsw 32 31 0 0
cast trunc nuw,nsw 32 31 1 1
cast trunc nuw,nsw 32 31 -1 P
cast trunc nuw,nsw 32 31 -2147483648 P
cast trunc nuw,nsw 32 31 2147483647 P
cast trunc nuw,nsw 32 31 2 2
cast trunc nuw,nsw 32 31 -2 P
cast trunc nuw,nsw 32 31 32 32
cast trunc nuw,nsw 32 31 31 31
cast trunc nuw,nsw 32 31 3 3
cast trunc nuw,nsw 32 31 65536 65536
cast trunc nuw,nsw 32 31 P P
cast zext - 1 8 0 0
cast zext - 1 8 -1 1
cast zext - 1 8 P P
cast zext nneg 1 8 0 0
cast zext nneg 1 8 -1 P
cast zext nneg 1 8 P P
cast sext - 1 8 0 0
cast sext - 1 8 -1 -1
cast sext - 1 8 P P
cast zext - 8 16 0 0
cast zext - 8 16 1 1
cast zext - 8 16 -1 255
cast zext - 8 16 -128 128
cast zext - 8 16 127 127
cast zext - 8 16 2 2
cast zext - 8 16 -2 254
cast zext - 8 16 8 8
cast zext - 8 16 7 7
cast zext - 8 16 P P
cast zext nneg 8 16 0 0
cast zext nneg 8 16 1 1
cast zext nneg 8 16 -1 P
cast zext nneg 8 16 -128 P
cast zext nneg 8 16 127 127
cast zext nneg 8 16 2 2
cast zext nneg 8 16 -2 P
cast zext nneg 8 16 8 8
cast zext nneg 8 16 7 7
cast zext nneg 8 16 P P
cast sext - 8 16 0 0
cast sext - 8 16 1 1
cast sext - 8 16 -1 -1
cast sext - 8 16 -128 -128
cast sext - 8 16 127 127
cast sext - 8 16 2 2
cast sext - 8 16 -2 -2
cast sext - 8 16 8 8
cast sext - 8 16 7 7
cast sext - 8 16 P P
cast zext - 8 32 0 0
cast zext - 8 32 1 1
cast zext - 8 32 -1 255
cast zext - 8 32 -128 128
cast zext - 8 32 127 127
cast zext - 8 32 2 2
cast zext - 8 32 -2 254
cast zext - 8 32 8 8
cast zext - 8 32 7 7
cast zext - 8 32 P P
cast zext nneg 8 32 0 0
cast zext nneg 8 32 1 1
cast zext nneg 8 32 -1 P
"

#guard failures table30 == []

def table31 : String := "
cast zext nneg 8 32 -128 P
cast zext nneg 8 32 127 127
cast zext nneg 8 32 2 2
cast zext nneg 8 32 -2 P
cast zext nneg 8 32 8 8
cast zext nneg 8 32 7 7
cast zext nneg 8 32 P P
cast sext - 8 32 0 0
cast sext - 8 32 1 1
cast sext - 8 32 -1 -1
cast sext - 8 32 -128 -128
cast sext - 8 32 127 127
cast sext - 8 32 2 2
cast sext - 8 32 -2 -2
cast sext - 8 32 8 8
cast sext - 8 32 7 7
cast sext - 8 32 P P
cast zext - 32 64 0 0
cast zext - 32 64 1 1
cast zext - 32 64 -1 4294967295
cast zext - 32 64 -2147483648 2147483648
cast zext - 32 64 2147483647 2147483647
cast zext - 32 64 2 2
cast zext - 32 64 -2 4294967294
cast zext - 32 64 32 32
cast zext - 32 64 31 31
cast zext - 32 64 P P
cast zext nneg 32 64 0 0
cast zext nneg 32 64 1 1
cast zext nneg 32 64 -1 P
cast zext nneg 32 64 -2147483648 P
cast zext nneg 32 64 2147483647 2147483647
cast zext nneg 32 64 2 2
cast zext nneg 32 64 -2 P
cast zext nneg 32 64 32 32
cast zext nneg 32 64 31 31
cast zext nneg 32 64 P P
cast sext - 32 64 0 0
cast sext - 32 64 1 1
cast sext - 32 64 -1 -1
cast sext - 32 64 -2147483648 -2147483648
cast sext - 32 64 2147483647 2147483647
cast sext - 32 64 2 2
cast sext - 32 64 -2 -2
cast sext - 32 64 32 32
cast sext - 32 64 31 31
cast sext - 32 64 P P
cast zext - 64 128 0 0
cast zext - 64 128 1 1
cast zext - 64 128 -1 18446744073709551615
cast zext - 64 128 -9223372036854775808 9223372036854775808
cast zext - 64 128 9223372036854775807 9223372036854775807
cast zext - 64 128 2 2
cast zext - 64 128 -2 18446744073709551614
cast zext - 64 128 64 64
cast zext - 64 128 63 63
cast zext - 64 128 P P
cast zext nneg 64 128 0 0
cast zext nneg 64 128 1 1
cast zext nneg 64 128 -1 P
cast zext nneg 64 128 -9223372036854775808 P
cast zext nneg 64 128 9223372036854775807 9223372036854775807
cast zext nneg 64 128 2 2
cast zext nneg 64 128 -2 P
cast zext nneg 64 128 64 64
cast zext nneg 64 128 63 63
cast zext nneg 64 128 P P
cast sext - 64 128 0 0
cast sext - 64 128 1 1
cast sext - 64 128 -1 -1
cast sext - 64 128 -9223372036854775808 -9223372036854775808
cast sext - 64 128 9223372036854775807 9223372036854775807
cast sext - 64 128 2 2
cast sext - 64 128 -2 -2
cast sext - 64 128 64 64
cast sext - 64 128 63 63
cast sext - 64 128 P P
cast zext - 5 7 0 0
cast zext - 5 7 1 1
cast zext - 5 7 -1 31
cast zext - 5 7 -16 16
cast zext - 5 7 15 15
cast zext - 5 7 2 2
cast zext - 5 7 -2 30
cast zext - 5 7 5 5
cast zext - 5 7 4 4
cast zext - 5 7 P P
cast zext nneg 5 7 0 0
cast zext nneg 5 7 1 1
cast zext nneg 5 7 -1 P
cast zext nneg 5 7 -16 P
cast zext nneg 5 7 15 15
cast zext nneg 5 7 2 2
cast zext nneg 5 7 -2 P
cast zext nneg 5 7 5 5
cast zext nneg 5 7 4 4
cast zext nneg 5 7 P P
cast sext - 5 7 0 0
cast sext - 5 7 1 1
cast sext - 5 7 -1 -1
cast sext - 5 7 -16 -16
cast sext - 5 7 15 15
cast sext - 5 7 2 2
cast sext - 5 7 -2 -2
cast sext - 5 7 5 5
cast sext - 5 7 4 4
cast sext - 5 7 P P
sel - - 1 0 0 0 0
sel - - 1 0 0 -1 1
sel - - 1 0 0 P P
sel - - 1 0 -1 0 0
sel - - 1 0 -1 -1 1
sel - - 1 0 -1 P P
sel - - 1 0 P 0 0
sel - - 1 0 P -1 1
sel - - 1 0 P P P
sel - - 1 1 0 0 0
sel - - 1 1 0 -1 0
sel - - 1 1 0 P 0
sel - - 1 1 -1 0 1
sel - - 1 1 -1 -1 1
sel - - 1 1 -1 P 1
sel - - 1 1 P 0 P
sel - - 1 1 P -1 P
sel - - 1 1 P P P
sel - - 1 P 0 0 P
sel - - 1 P 0 -1 P
sel - - 1 P 0 P P
sel - - 1 P -1 0 P
sel - - 1 P -1 -1 P
sel - - 1 P -1 P P
sel - - 1 P P 0 P
sel - - 1 P P -1 P
sel - - 1 P P P P
sel - - 8 0 0 0 0
sel - - 8 0 0 1 1
sel - - 8 0 0 -1 -1
sel - - 8 0 0 P P
sel - - 8 0 1 0 0
sel - - 8 0 1 1 1
sel - - 8 0 1 -1 -1
sel - - 8 0 1 P P
sel - - 8 0 -1 0 0
sel - - 8 0 -1 1 1
sel - - 8 0 -1 -1 -1
sel - - 8 0 -1 P P
sel - - 8 0 P 0 0
sel - - 8 0 P 1 1
sel - - 8 0 P -1 -1
sel - - 8 0 P P P
sel - - 8 1 0 0 0
sel - - 8 1 0 1 0
sel - - 8 1 0 -1 0
sel - - 8 1 0 P 0
sel - - 8 1 1 0 1
sel - - 8 1 1 1 1
sel - - 8 1 1 -1 1
sel - - 8 1 1 P 1
sel - - 8 1 -1 0 -1
sel - - 8 1 -1 1 -1
sel - - 8 1 -1 -1 -1
sel - - 8 1 -1 P -1
sel - - 8 1 P 0 P
sel - - 8 1 P 1 P
sel - - 8 1 P -1 P
sel - - 8 1 P P P
sel - - 8 P 0 0 P
sel - - 8 P 0 1 P
sel - - 8 P 0 -1 P
sel - - 8 P 0 P P
sel - - 8 P 1 0 P
sel - - 8 P 1 1 P
sel - - 8 P 1 -1 P
sel - - 8 P 1 P P
sel - - 8 P -1 0 P
sel - - 8 P -1 1 P
sel - - 8 P -1 -1 P
sel - - 8 P -1 P P
sel - - 8 P P 0 P
sel - - 8 P P 1 P
sel - - 8 P P -1 P
sel - - 8 P P P P
sel - - 32 0 0 0 0
sel - - 32 0 0 1 1
sel - - 32 0 0 -1 -1
sel - - 32 0 0 P P
sel - - 32 0 1 0 0
sel - - 32 0 1 1 1
sel - - 32 0 1 -1 -1
sel - - 32 0 1 P P
sel - - 32 0 -1 0 0
sel - - 32 0 -1 1 1
sel - - 32 0 -1 -1 -1
sel - - 32 0 -1 P P
sel - - 32 0 P 0 0
sel - - 32 0 P 1 1
sel - - 32 0 P -1 -1
sel - - 32 0 P P P
sel - - 32 1 0 0 0
sel - - 32 1 0 1 0
sel - - 32 1 0 -1 0
sel - - 32 1 0 P 0
sel - - 32 1 1 0 1
sel - - 32 1 1 1 1
sel - - 32 1 1 -1 1
sel - - 32 1 1 P 1
sel - - 32 1 -1 0 -1
sel - - 32 1 -1 1 -1
sel - - 32 1 -1 -1 -1
sel - - 32 1 -1 P -1
sel - - 32 1 P 0 P
sel - - 32 1 P 1 P
sel - - 32 1 P -1 P
sel - - 32 1 P P P
sel - - 32 P 0 0 P
sel - - 32 P 0 1 P
sel - - 32 P 0 -1 P
sel - - 32 P 0 P P
sel - - 32 P 1 0 P
sel - - 32 P 1 1 P
sel - - 32 P 1 -1 P
sel - - 32 P 1 P P
sel - - 32 P -1 0 P
sel - - 32 P -1 1 P
sel - - 32 P -1 -1 P
sel - - 32 P -1 P P
sel - - 32 P P 0 P
sel - - 32 P P 1 P
sel - - 32 P P -1 P
sel - - 32 P P P P
sel - - 64 0 0 0 0
sel - - 64 0 0 1 1
sel - - 64 0 0 -1 -1
sel - - 64 0 0 P P
sel - - 64 0 1 0 0
sel - - 64 0 1 1 1
sel - - 64 0 1 -1 -1
sel - - 64 0 1 P P
sel - - 64 0 -1 0 0
sel - - 64 0 -1 1 1
sel - - 64 0 -1 -1 -1
sel - - 64 0 -1 P P
sel - - 64 0 P 0 0
sel - - 64 0 P 1 1
sel - - 64 0 P -1 -1
sel - - 64 0 P P P
sel - - 64 1 0 0 0
sel - - 64 1 0 1 0
sel - - 64 1 0 -1 0
sel - - 64 1 0 P 0
sel - - 64 1 1 0 1
sel - - 64 1 1 1 1
sel - - 64 1 1 -1 1
sel - - 64 1 1 P 1
sel - - 64 1 -1 0 -1
sel - - 64 1 -1 1 -1
sel - - 64 1 -1 -1 -1
sel - - 64 1 -1 P -1
sel - - 64 1 P 0 P
sel - - 64 1 P 1 P
sel - - 64 1 P -1 P
sel - - 64 1 P P P
sel - - 64 P 0 0 P
sel - - 64 P 0 1 P
sel - - 64 P 0 -1 P
sel - - 64 P 0 P P
sel - - 64 P 1 0 P
sel - - 64 P 1 1 P
sel - - 64 P 1 -1 P
sel - - 64 P 1 P P
sel - - 64 P -1 0 P
sel - - 64 P -1 1 P
sel - - 64 P -1 -1 P
sel - - 64 P -1 P P
sel - - 64 P P 0 P
sel - - 64 P P 1 P
sel - - 64 P P -1 P
sel - - 64 P P P P
un ctlz - 1 0 1
un ctlz - 1 -1 0
un ctlz - 1 P P
un ctlz poison 1 0 P
un ctlz poison 1 -1 0
un ctlz poison 1 P P
un cttz - 1 0 1
un cttz - 1 -1 0
un cttz - 1 P P
un cttz poison 1 0 P
un cttz poison 1 -1 0
un cttz poison 1 P P
un abs - 1 0 0
un abs - 1 -1 1
un abs - 1 P P
un abs poison 1 0 0
un abs poison 1 -1 P
un abs poison 1 P P
un ctpop - 1 0 0
un ctpop - 1 -1 1
un ctpop - 1 P P
un bitreverse - 1 0 0
un bitreverse - 1 -1 1
un bitreverse - 1 P P
un ctlz - 8 0 8
un ctlz - 8 1 7
un ctlz - 8 -1 0
un ctlz - 8 -128 0
un ctlz - 8 127 1
un ctlz - 8 2 6
un ctlz - 8 -2 0
un ctlz - 8 8 4
un ctlz - 8 7 5
un ctlz - 8 P P
un ctlz poison 8 0 P
un ctlz poison 8 1 7
un ctlz poison 8 -1 0
un ctlz poison 8 -128 0
un ctlz poison 8 127 1
un ctlz poison 8 2 6
un ctlz poison 8 -2 0
un ctlz poison 8 8 4
un ctlz poison 8 7 5
un ctlz poison 8 P P
un cttz - 8 0 8
un cttz - 8 1 0
un cttz - 8 -1 0
un cttz - 8 -128 7
un cttz - 8 127 0
un cttz - 8 2 1
un cttz - 8 -2 1
un cttz - 8 8 3
un cttz - 8 7 0
un cttz - 8 P P
un cttz poison 8 0 P
un cttz poison 8 1 0
un cttz poison 8 -1 0
un cttz poison 8 -128 7
un cttz poison 8 127 0
un cttz poison 8 2 1
un cttz poison 8 -2 1
un cttz poison 8 8 3
un cttz poison 8 7 0
un cttz poison 8 P P
un abs - 8 0 0
un abs - 8 1 1
un abs - 8 -1 1
un abs - 8 -128 -128
un abs - 8 127 127
un abs - 8 2 2
un abs - 8 -2 2
un abs - 8 8 8
un abs - 8 7 7
un abs - 8 P P
un abs poison 8 0 0
un abs poison 8 1 1
un abs poison 8 -1 1
un abs poison 8 -128 P
un abs poison 8 127 127
un abs poison 8 2 2
un abs poison 8 -2 2
un abs poison 8 8 8
un abs poison 8 7 7
un abs poison 8 P P
un ctpop - 8 0 0
un ctpop - 8 1 1
un ctpop - 8 -1 8
un ctpop - 8 -128 1
un ctpop - 8 127 7
un ctpop - 8 2 1
un ctpop - 8 -2 7
un ctpop - 8 8 1
un ctpop - 8 7 3
un ctpop - 8 P P
un bitreverse - 8 0 0
un bitreverse - 8 1 -128
un bitreverse - 8 -1 -1
un bitreverse - 8 -128 1
un bitreverse - 8 127 -2
un bitreverse - 8 2 64
un bitreverse - 8 -2 127
un bitreverse - 8 8 16
un bitreverse - 8 7 -32
un bitreverse - 8 P P
un ctlz - 16 0 16
un ctlz - 16 1 15
un ctlz - 16 -1 0
un ctlz - 16 -32768 0
un ctlz - 16 32767 1
un ctlz - 16 2 14
un ctlz - 16 -2 0
un ctlz - 16 16 11
un ctlz - 16 15 12
un ctlz - 16 P P
un ctlz poison 16 0 P
un ctlz poison 16 1 15
un ctlz poison 16 -1 0
un ctlz poison 16 -32768 0
un ctlz poison 16 32767 1
un ctlz poison 16 2 14
un ctlz poison 16 -2 0
un ctlz poison 16 16 11
"

#guard failures table31 == []

def table32 : String := "
un ctlz poison 16 15 12
un ctlz poison 16 P P
un cttz - 16 0 16
un cttz - 16 1 0
un cttz - 16 -1 0
un cttz - 16 -32768 15
un cttz - 16 32767 0
un cttz - 16 2 1
un cttz - 16 -2 1
un cttz - 16 16 4
un cttz - 16 15 0
un cttz - 16 P P
un cttz poison 16 0 P
un cttz poison 16 1 0
un cttz poison 16 -1 0
un cttz poison 16 -32768 15
un cttz poison 16 32767 0
un cttz poison 16 2 1
un cttz poison 16 -2 1
un cttz poison 16 16 4
un cttz poison 16 15 0
un cttz poison 16 P P
un abs - 16 0 0
un abs - 16 1 1
un abs - 16 -1 1
un abs - 16 -32768 -32768
un abs - 16 32767 32767
un abs - 16 2 2
un abs - 16 -2 2
un abs - 16 16 16
un abs - 16 15 15
un abs - 16 P P
un abs poison 16 0 0
un abs poison 16 1 1
un abs poison 16 -1 1
un abs poison 16 -32768 P
un abs poison 16 32767 32767
un abs poison 16 2 2
un abs poison 16 -2 2
un abs poison 16 16 16
un abs poison 16 15 15
un abs poison 16 P P
un ctpop - 16 0 0
un ctpop - 16 1 1
un ctpop - 16 -1 16
un ctpop - 16 -32768 1
un ctpop - 16 32767 15
un ctpop - 16 2 1
un ctpop - 16 -2 15
un ctpop - 16 16 1
un ctpop - 16 15 4
un ctpop - 16 P P
un bitreverse - 16 0 0
un bitreverse - 16 1 -32768
un bitreverse - 16 -1 -1
un bitreverse - 16 -32768 1
un bitreverse - 16 32767 -2
un bitreverse - 16 2 16384
un bitreverse - 16 -2 32767
un bitreverse - 16 16 2048
un bitreverse - 16 15 -4096
un bitreverse - 16 P P
un bswap - 16 0 0
un bswap - 16 1 256
un bswap - 16 -1 -1
un bswap - 16 -32768 128
un bswap - 16 32767 -129
un bswap - 16 2 512
un bswap - 16 -2 -257
un bswap - 16 16 4096
un bswap - 16 15 3840
un bswap - 16 P P
un ctlz - 32 0 32
un ctlz - 32 1 31
un ctlz - 32 -1 0
un ctlz - 32 -2147483648 0
un ctlz - 32 2147483647 1
un ctlz - 32 2 30
un ctlz - 32 -2 0
un ctlz - 32 32 26
un ctlz - 32 31 27
un ctlz - 32 P P
un ctlz poison 32 0 P
un ctlz poison 32 1 31
un ctlz poison 32 -1 0
un ctlz poison 32 -2147483648 0
un ctlz poison 32 2147483647 1
un ctlz poison 32 2 30
un ctlz poison 32 -2 0
un ctlz poison 32 32 26
un ctlz poison 32 31 27
un ctlz poison 32 P P
un cttz - 32 0 32
un cttz - 32 1 0
un cttz - 32 -1 0
un cttz - 32 -2147483648 31
un cttz - 32 2147483647 0
un cttz - 32 2 1
un cttz - 32 -2 1
un cttz - 32 32 5
un cttz - 32 31 0
un cttz - 32 P P
un cttz poison 32 0 P
un cttz poison 32 1 0
un cttz poison 32 -1 0
un cttz poison 32 -2147483648 31
un cttz poison 32 2147483647 0
un cttz poison 32 2 1
un cttz poison 32 -2 1
un cttz poison 32 32 5
un cttz poison 32 31 0
un cttz poison 32 P P
un abs - 32 0 0
un abs - 32 1 1
un abs - 32 -1 1
un abs - 32 -2147483648 -2147483648
un abs - 32 2147483647 2147483647
un abs - 32 2 2
un abs - 32 -2 2
un abs - 32 32 32
un abs - 32 31 31
un abs - 32 P P
un abs poison 32 0 0
un abs poison 32 1 1
un abs poison 32 -1 1
un abs poison 32 -2147483648 P
un abs poison 32 2147483647 2147483647
un abs poison 32 2 2
un abs poison 32 -2 2
un abs poison 32 32 32
un abs poison 32 31 31
un abs poison 32 P P
un ctpop - 32 0 0
un ctpop - 32 1 1
un ctpop - 32 -1 32
un ctpop - 32 -2147483648 1
un ctpop - 32 2147483647 31
un ctpop - 32 2 1
un ctpop - 32 -2 31
un ctpop - 32 32 1
un ctpop - 32 31 5
un ctpop - 32 P P
un bitreverse - 32 0 0
un bitreverse - 32 1 -2147483648
un bitreverse - 32 -1 -1
un bitreverse - 32 -2147483648 1
un bitreverse - 32 2147483647 -2
un bitreverse - 32 2 1073741824
un bitreverse - 32 -2 2147483647
un bitreverse - 32 32 67108864
un bitreverse - 32 31 -134217728
un bitreverse - 32 P P
un bswap - 32 0 0
un bswap - 32 1 16777216
un bswap - 32 -1 -1
un bswap - 32 -2147483648 128
un bswap - 32 2147483647 -129
un bswap - 32 2 33554432
un bswap - 32 -2 -16777217
un bswap - 32 32 536870912
un bswap - 32 31 520093696
un bswap - 32 P P
un ctlz - 64 0 64
un ctlz - 64 1 63
un ctlz - 64 -1 0
un ctlz - 64 -9223372036854775808 0
un ctlz - 64 9223372036854775807 1
un ctlz - 64 2 62
un ctlz - 64 -2 0
un ctlz - 64 64 57
un ctlz - 64 63 58
un ctlz - 64 P P
un ctlz poison 64 0 P
un ctlz poison 64 1 63
un ctlz poison 64 -1 0
un ctlz poison 64 -9223372036854775808 0
un ctlz poison 64 9223372036854775807 1
un ctlz poison 64 2 62
un ctlz poison 64 -2 0
un ctlz poison 64 64 57
un ctlz poison 64 63 58
un ctlz poison 64 P P
un cttz - 64 0 64
un cttz - 64 1 0
un cttz - 64 -1 0
un cttz - 64 -9223372036854775808 63
un cttz - 64 9223372036854775807 0
un cttz - 64 2 1
un cttz - 64 -2 1
un cttz - 64 64 6
un cttz - 64 63 0
un cttz - 64 P P
un cttz poison 64 0 P
un cttz poison 64 1 0
un cttz poison 64 -1 0
un cttz poison 64 -9223372036854775808 63
un cttz poison 64 9223372036854775807 0
un cttz poison 64 2 1
un cttz poison 64 -2 1
un cttz poison 64 64 6
un cttz poison 64 63 0
un cttz poison 64 P P
un abs - 64 0 0
un abs - 64 1 1
un abs - 64 -1 1
un abs - 64 -9223372036854775808 -9223372036854775808
un abs - 64 9223372036854775807 9223372036854775807
un abs - 64 2 2
un abs - 64 -2 2
un abs - 64 64 64
un abs - 64 63 63
un abs - 64 P P
un abs poison 64 0 0
un abs poison 64 1 1
un abs poison 64 -1 1
un abs poison 64 -9223372036854775808 P
un abs poison 64 9223372036854775807 9223372036854775807
un abs poison 64 2 2
un abs poison 64 -2 2
un abs poison 64 64 64
un abs poison 64 63 63
un abs poison 64 P P
un ctpop - 64 0 0
un ctpop - 64 1 1
un ctpop - 64 -1 64
un ctpop - 64 -9223372036854775808 1
un ctpop - 64 9223372036854775807 63
un ctpop - 64 2 1
un ctpop - 64 -2 63
un ctpop - 64 64 1
un ctpop - 64 63 6
un ctpop - 64 P P
un bitreverse - 64 0 0
un bitreverse - 64 1 -9223372036854775808
un bitreverse - 64 -1 -1
un bitreverse - 64 -9223372036854775808 1
un bitreverse - 64 9223372036854775807 -2
un bitreverse - 64 2 4611686018427387904
un bitreverse - 64 -2 9223372036854775807
un bitreverse - 64 64 144115188075855872
un bitreverse - 64 63 -288230376151711744
un bitreverse - 64 P P
un bswap - 64 0 0
un bswap - 64 1 72057594037927936
un bswap - 64 -1 -1
un bswap - 64 -9223372036854775808 128
un bswap - 64 9223372036854775807 -129
un bswap - 64 2 144115188075855872
un bswap - 64 -2 -72057594037927937
un bswap - 64 64 4611686018427387904
un bswap - 64 63 4539628424389459968
un bswap - 64 P P
un ctlz - 5 0 5
un ctlz - 5 1 4
un ctlz - 5 -1 0
un ctlz - 5 -16 0
un ctlz - 5 15 1
un ctlz - 5 2 3
un ctlz - 5 -2 0
un ctlz - 5 5 2
un ctlz - 5 4 2
un ctlz - 5 P P
un ctlz poison 5 0 P
un ctlz poison 5 1 4
un ctlz poison 5 -1 0
un ctlz poison 5 -16 0
un ctlz poison 5 15 1
un ctlz poison 5 2 3
un ctlz poison 5 -2 0
un ctlz poison 5 5 2
un ctlz poison 5 4 2
un ctlz poison 5 P P
un cttz - 5 0 5
un cttz - 5 1 0
un cttz - 5 -1 0
un cttz - 5 -16 4
un cttz - 5 15 0
un cttz - 5 2 1
un cttz - 5 -2 1
un cttz - 5 5 0
un cttz - 5 4 2
un cttz - 5 P P
un cttz poison 5 0 P
un cttz poison 5 1 0
un cttz poison 5 -1 0
un cttz poison 5 -16 4
un cttz poison 5 15 0
un cttz poison 5 2 1
un cttz poison 5 -2 1
un cttz poison 5 5 0
un cttz poison 5 4 2
un cttz poison 5 P P
un abs - 5 0 0
un abs - 5 1 1
un abs - 5 -1 1
un abs - 5 -16 -16
un abs - 5 15 15
un abs - 5 2 2
un abs - 5 -2 2
un abs - 5 5 5
un abs - 5 4 4
un abs - 5 P P
un abs poison 5 0 0
un abs poison 5 1 1
un abs poison 5 -1 1
un abs poison 5 -16 P
un abs poison 5 15 15
un abs poison 5 2 2
un abs poison 5 -2 2
un abs poison 5 5 5
un abs poison 5 4 4
un abs poison 5 P P
un ctpop - 5 0 0
un ctpop - 5 1 1
un ctpop - 5 -1 5
un ctpop - 5 -16 1
un ctpop - 5 15 4
un ctpop - 5 2 1
un ctpop - 5 -2 4
un ctpop - 5 5 2
un ctpop - 5 4 1
un ctpop - 5 P P
un bitreverse - 5 0 0
un bitreverse - 5 1 -16
un bitreverse - 5 -1 -1
un bitreverse - 5 -16 1
un bitreverse - 5 15 -2
un bitreverse - 5 2 8
un bitreverse - 5 -2 15
un bitreverse - 5 5 -12
un bitreverse - 5 4 4
un bitreverse - 5 P P
ib umin - 1 0 0 0
ib umin - 1 0 -1 0
ib umin - 1 0 P P
ib umin - 1 -1 0 0
ib umin - 1 -1 -1 1
ib umin - 1 -1 P P
ib umin - 1 P 0 P
ib umin - 1 P -1 P
ib umin - 1 P P P
ib umax - 1 0 0 0
ib umax - 1 0 -1 1
ib umax - 1 0 P P
ib umax - 1 -1 0 1
ib umax - 1 -1 -1 1
ib umax - 1 -1 P P
ib umax - 1 P 0 P
ib umax - 1 P -1 P
ib umax - 1 P P P
ib smin - 1 0 0 0
ib smin - 1 0 -1 1
ib smin - 1 0 P P
ib smin - 1 -1 0 1
ib smin - 1 -1 -1 1
ib smin - 1 -1 P P
ib smin - 1 P 0 P
ib smin - 1 P -1 P
ib smin - 1 P P P
ib smax - 1 0 0 0
ib smax - 1 0 -1 0
ib smax - 1 0 P P
ib smax - 1 -1 0 0
ib smax - 1 -1 -1 1
ib smax - 1 -1 P P
ib smax - 1 P 0 P
ib smax - 1 P -1 P
ib smax - 1 P P P
ib uadd.sat - 1 0 0 0
ib uadd.sat - 1 0 -1 1
ib uadd.sat - 1 0 P P
ib uadd.sat - 1 -1 0 1
ib uadd.sat - 1 -1 -1 1
ib uadd.sat - 1 -1 P P
ib uadd.sat - 1 P 0 P
ib uadd.sat - 1 P -1 P
ib uadd.sat - 1 P P P
ib usub.sat - 1 0 0 0
ib usub.sat - 1 0 -1 0
ib usub.sat - 1 0 P P
ib usub.sat - 1 -1 0 1
ib usub.sat - 1 -1 -1 0
ib usub.sat - 1 -1 P P
ib usub.sat - 1 P 0 P
ib usub.sat - 1 P -1 P
ib usub.sat - 1 P P P
ib sadd.sat - 1 0 0 0
ib sadd.sat - 1 0 -1 1
ib sadd.sat - 1 0 P P
ib sadd.sat - 1 -1 0 1
ib sadd.sat - 1 -1 -1 1
ib sadd.sat - 1 -1 P P
ib sadd.sat - 1 P 0 P
ib sadd.sat - 1 P -1 P
ib sadd.sat - 1 P P P
ib ssub.sat - 1 0 0 0
ib ssub.sat - 1 0 -1 0
ib ssub.sat - 1 0 P P
ib ssub.sat - 1 -1 0 1
ib ssub.sat - 1 -1 -1 0
"

#guard failures table32 == []

def table33 : String := "
ib ssub.sat - 1 -1 P P
ib ssub.sat - 1 P 0 P
ib ssub.sat - 1 P -1 P
ib ssub.sat - 1 P P P
ib ushl.sat - 1 0 0 0
ib ushl.sat - 1 0 -1 P
ib ushl.sat - 1 0 P P
ib ushl.sat - 1 -1 0 1
ib ushl.sat - 1 -1 -1 P
ib ushl.sat - 1 -1 P P
ib ushl.sat - 1 P 0 P
ib ushl.sat - 1 P -1 P
ib ushl.sat - 1 P P P
ib sshl.sat - 1 0 0 0
ib sshl.sat - 1 0 -1 P
ib sshl.sat - 1 0 P P
ib sshl.sat - 1 -1 0 1
ib sshl.sat - 1 -1 -1 P
ib sshl.sat - 1 -1 P P
ib sshl.sat - 1 P 0 P
ib sshl.sat - 1 P -1 P
ib sshl.sat - 1 P P P
ib umin - 4 0 0 0
ib umin - 4 0 1 0
ib umin - 4 0 -1 0
ib umin - 4 0 -8 0
ib umin - 4 0 7 0
ib umin - 4 0 2 0
ib umin - 4 0 -2 0
ib umin - 4 0 P P
ib umin - 4 1 0 0
ib umin - 4 1 1 1
ib umin - 4 1 -1 1
ib umin - 4 1 -8 1
ib umin - 4 1 7 1
ib umin - 4 1 2 1
ib umin - 4 1 -2 1
ib umin - 4 1 P P
ib umin - 4 -1 0 0
ib umin - 4 -1 1 1
ib umin - 4 -1 -1 -1
ib umin - 4 -1 -8 -8
ib umin - 4 -1 7 7
ib umin - 4 -1 2 2
ib umin - 4 -1 -2 -2
ib umin - 4 -1 P P
ib umin - 4 -8 0 0
ib umin - 4 -8 1 1
ib umin - 4 -8 -1 -8
ib umin - 4 -8 -8 -8
ib umin - 4 -8 7 7
ib umin - 4 -8 2 2
ib umin - 4 -8 -2 -8
ib umin - 4 -8 P P
ib umin - 4 7 0 0
ib umin - 4 7 1 1
ib umin - 4 7 -1 7
ib umin - 4 7 -8 7
ib umin - 4 7 7 7
ib umin - 4 7 2 2
ib umin - 4 7 -2 7
ib umin - 4 7 P P
ib umin - 4 2 0 0
ib umin - 4 2 1 1
ib umin - 4 2 -1 2
ib umin - 4 2 -8 2
ib umin - 4 2 7 2
ib umin - 4 2 2 2
ib umin - 4 2 -2 2
ib umin - 4 2 P P
ib umin - 4 -2 0 0
ib umin - 4 -2 1 1
ib umin - 4 -2 -1 -2
ib umin - 4 -2 -8 -8
ib umin - 4 -2 7 7
ib umin - 4 -2 2 2
ib umin - 4 -2 -2 -2
ib umin - 4 -2 P P
ib umin - 4 P 0 P
ib umin - 4 P 1 P
ib umin - 4 P -1 P
ib umin - 4 P -8 P
ib umin - 4 P 7 P
ib umin - 4 P 2 P
ib umin - 4 P -2 P
ib umin - 4 P P P
ib umax - 4 0 0 0
ib umax - 4 0 1 1
ib umax - 4 0 -1 -1
ib umax - 4 0 -8 -8
ib umax - 4 0 7 7
ib umax - 4 0 2 2
ib umax - 4 0 -2 -2
ib umax - 4 0 P P
ib umax - 4 1 0 1
ib umax - 4 1 1 1
ib umax - 4 1 -1 -1
ib umax - 4 1 -8 -8
ib umax - 4 1 7 7
ib umax - 4 1 2 2
ib umax - 4 1 -2 -2
ib umax - 4 1 P P
ib umax - 4 -1 0 -1
ib umax - 4 -1 1 -1
ib umax - 4 -1 -1 -1
ib umax - 4 -1 -8 -1
ib umax - 4 -1 7 -1
ib umax - 4 -1 2 -1
ib umax - 4 -1 -2 -1
ib umax - 4 -1 P P
ib umax - 4 -8 0 -8
ib umax - 4 -8 1 -8
ib umax - 4 -8 -1 -1
ib umax - 4 -8 -8 -8
ib umax - 4 -8 7 -8
ib umax - 4 -8 2 -8
ib umax - 4 -8 -2 -2
ib umax - 4 -8 P P
ib umax - 4 7 0 7
ib umax - 4 7 1 7
ib umax - 4 7 -1 -1
ib umax - 4 7 -8 -8
ib umax - 4 7 7 7
ib umax - 4 7 2 7
ib umax - 4 7 -2 -2
ib umax - 4 7 P P
ib umax - 4 2 0 2
ib umax - 4 2 1 2
ib umax - 4 2 -1 -1
ib umax - 4 2 -8 -8
ib umax - 4 2 7 7
ib umax - 4 2 2 2
ib umax - 4 2 -2 -2
ib umax - 4 2 P P
ib umax - 4 -2 0 -2
ib umax - 4 -2 1 -2
ib umax - 4 -2 -1 -1
ib umax - 4 -2 -8 -2
ib umax - 4 -2 7 -2
ib umax - 4 -2 2 -2
ib umax - 4 -2 -2 -2
ib umax - 4 -2 P P
ib umax - 4 P 0 P
ib umax - 4 P 1 P
ib umax - 4 P -1 P
ib umax - 4 P -8 P
ib umax - 4 P 7 P
ib umax - 4 P 2 P
ib umax - 4 P -2 P
ib umax - 4 P P P
ib smin - 4 0 0 0
ib smin - 4 0 1 0
ib smin - 4 0 -1 -1
ib smin - 4 0 -8 -8
ib smin - 4 0 7 0
ib smin - 4 0 2 0
ib smin - 4 0 -2 -2
ib smin - 4 0 P P
ib smin - 4 1 0 0
ib smin - 4 1 1 1
ib smin - 4 1 -1 -1
ib smin - 4 1 -8 -8
ib smin - 4 1 7 1
ib smin - 4 1 2 1
ib smin - 4 1 -2 -2
ib smin - 4 1 P P
ib smin - 4 -1 0 -1
ib smin - 4 -1 1 -1
ib smin - 4 -1 -1 -1
ib smin - 4 -1 -8 -8
ib smin - 4 -1 7 -1
ib smin - 4 -1 2 -1
ib smin - 4 -1 -2 -2
ib smin - 4 -1 P P
ib smin - 4 -8 0 -8
ib smin - 4 -8 1 -8
ib smin - 4 -8 -1 -8
ib smin - 4 -8 -8 -8
ib smin - 4 -8 7 -8
ib smin - 4 -8 2 -8
ib smin - 4 -8 -2 -8
ib smin - 4 -8 P P
ib smin - 4 7 0 0
ib smin - 4 7 1 1
ib smin - 4 7 -1 -1
ib smin - 4 7 -8 -8
ib smin - 4 7 7 7
ib smin - 4 7 2 2
ib smin - 4 7 -2 -2
ib smin - 4 7 P P
ib smin - 4 2 0 0
ib smin - 4 2 1 1
ib smin - 4 2 -1 -1
ib smin - 4 2 -8 -8
ib smin - 4 2 7 2
ib smin - 4 2 2 2
ib smin - 4 2 -2 -2
ib smin - 4 2 P P
ib smin - 4 -2 0 -2
ib smin - 4 -2 1 -2
ib smin - 4 -2 -1 -2
ib smin - 4 -2 -8 -8
ib smin - 4 -2 7 -2
ib smin - 4 -2 2 -2
ib smin - 4 -2 -2 -2
ib smin - 4 -2 P P
ib smin - 4 P 0 P
ib smin - 4 P 1 P
ib smin - 4 P -1 P
ib smin - 4 P -8 P
ib smin - 4 P 7 P
ib smin - 4 P 2 P
ib smin - 4 P -2 P
ib smin - 4 P P P
ib smax - 4 0 0 0
ib smax - 4 0 1 1
ib smax - 4 0 -1 0
ib smax - 4 0 -8 0
ib smax - 4 0 7 7
ib smax - 4 0 2 2
ib smax - 4 0 -2 0
ib smax - 4 0 P P
ib smax - 4 1 0 1
ib smax - 4 1 1 1
ib smax - 4 1 -1 1
ib smax - 4 1 -8 1
ib smax - 4 1 7 7
ib smax - 4 1 2 2
ib smax - 4 1 -2 1
ib smax - 4 1 P P
ib smax - 4 -1 0 0
ib smax - 4 -1 1 1
ib smax - 4 -1 -1 -1
ib smax - 4 -1 -8 -1
ib smax - 4 -1 7 7
ib smax - 4 -1 2 2
ib smax - 4 -1 -2 -1
ib smax - 4 -1 P P
ib smax - 4 -8 0 0
ib smax - 4 -8 1 1
ib smax - 4 -8 -1 -1
ib smax - 4 -8 -8 -8
ib smax - 4 -8 7 7
ib smax - 4 -8 2 2
ib smax - 4 -8 -2 -2
ib smax - 4 -8 P P
ib smax - 4 7 0 7
ib smax - 4 7 1 7
ib smax - 4 7 -1 7
ib smax - 4 7 -8 7
ib smax - 4 7 7 7
ib smax - 4 7 2 7
ib smax - 4 7 -2 7
ib smax - 4 7 P P
ib smax - 4 2 0 2
ib smax - 4 2 1 2
ib smax - 4 2 -1 2
ib smax - 4 2 -8 2
ib smax - 4 2 7 7
ib smax - 4 2 2 2
ib smax - 4 2 -2 2
ib smax - 4 2 P P
ib smax - 4 -2 0 0
ib smax - 4 -2 1 1
ib smax - 4 -2 -1 -1
ib smax - 4 -2 -8 -2
ib smax - 4 -2 7 7
ib smax - 4 -2 2 2
ib smax - 4 -2 -2 -2
ib smax - 4 -2 P P
ib smax - 4 P 0 P
ib smax - 4 P 1 P
ib smax - 4 P -1 P
ib smax - 4 P -8 P
ib smax - 4 P 7 P
ib smax - 4 P 2 P
ib smax - 4 P -2 P
ib smax - 4 P P P
ib uadd.sat - 4 0 0 0
ib uadd.sat - 4 0 1 1
ib uadd.sat - 4 0 -1 -1
ib uadd.sat - 4 0 -8 -8
ib uadd.sat - 4 0 7 7
ib uadd.sat - 4 0 2 2
ib uadd.sat - 4 0 -2 -2
ib uadd.sat - 4 0 P P
ib uadd.sat - 4 1 0 1
ib uadd.sat - 4 1 1 2
ib uadd.sat - 4 1 -1 -1
ib uadd.sat - 4 1 -8 -7
ib uadd.sat - 4 1 7 -8
ib uadd.sat - 4 1 2 3
ib uadd.sat - 4 1 -2 -1
ib uadd.sat - 4 1 P P
ib uadd.sat - 4 -1 0 -1
ib uadd.sat - 4 -1 1 -1
ib uadd.sat - 4 -1 -1 -1
ib uadd.sat - 4 -1 -8 -1
ib uadd.sat - 4 -1 7 -1
ib uadd.sat - 4 -1 2 -1
ib uadd.sat - 4 -1 -2 -1
ib uadd.sat - 4 -1 P P
ib uadd.sat - 4 -8 0 -8
ib uadd.sat - 4 -8 1 -7
ib uadd.sat - 4 -8 -1 -1
ib uadd.sat - 4 -8 -8 -1
ib uadd.sat - 4 -8 7 -1
ib uadd.sat - 4 -8 2 -6
ib uadd.sat - 4 -8 -2 -1
ib uadd.sat - 4 -8 P P
ib uadd.sat - 4 7 0 7
ib uadd.sat - 4 7 1 -8
ib uadd.sat - 4 7 -1 -1
ib uadd.sat - 4 7 -8 -1
ib uadd.sat - 4 7 7 -2
ib uadd.sat - 4 7 2 -7
ib uadd.sat - 4 7 -2 -1
ib uadd.sat - 4 7 P P
ib uadd.sat - 4 2 0 2
ib uadd.sat - 4 2 1 3
ib uadd.sat - 4 2 -1 -1
ib uadd.sat - 4 2 -8 -6
ib uadd.sat - 4 2 7 -7
ib uadd.sat - 4 2 2 4
ib uadd.sat - 4 2 -2 -1
ib uadd.sat - 4 2 P P
ib uadd.sat - 4 -2 0 -2
ib uadd.sat - 4 -2 1 -1
ib uadd.sat - 4 -2 -1 -1
ib uadd.sat - 4 -2 -8 -1
ib uadd.sat - 4 -2 7 -1
ib uadd.sat - 4 -2 2 -1
ib uadd.sat - 4 -2 -2 -1
ib uadd.sat - 4 -2 P P
ib uadd.sat - 4 P 0 P
ib uadd.sat - 4 P 1 P
ib uadd.sat - 4 P -1 P
ib uadd.sat - 4 P -8 P
ib uadd.sat - 4 P 7 P
ib uadd.sat - 4 P 2 P
ib uadd.sat - 4 P -2 P
ib uadd.sat - 4 P P P
ib usub.sat - 4 0 0 0
ib usub.sat - 4 0 1 0
ib usub.sat - 4 0 -1 0
ib usub.sat - 4 0 -8 0
ib usub.sat - 4 0 7 0
ib usub.sat - 4 0 2 0
ib usub.sat - 4 0 -2 0
ib usub.sat - 4 0 P P
ib usub.sat - 4 1 0 1
ib usub.sat - 4 1 1 0
ib usub.sat - 4 1 -1 0
ib usub.sat - 4 1 -8 0
ib usub.sat - 4 1 7 0
ib usub.sat - 4 1 2 0
ib usub.sat - 4 1 -2 0
ib usub.sat - 4 1 P P
ib usub.sat - 4 -1 0 -1
ib usub.sat - 4 -1 1 -2
ib usub.sat - 4 -1 -1 0
ib usub.sat - 4 -1 -8 7
ib usub.sat - 4 -1 7 -8
ib usub.sat - 4 -1 2 -3
ib usub.sat - 4 -1 -2 1
ib usub.sat - 4 -1 P P
ib usub.sat - 4 -8 0 -8
ib usub.sat - 4 -8 1 7
ib usub.sat - 4 -8 -1 0
ib usub.sat - 4 -8 -8 0
ib usub.sat - 4 -8 7 1
ib usub.sat - 4 -8 2 6
ib usub.sat - 4 -8 -2 0
ib usub.sat - 4 -8 P P
ib usub.sat - 4 7 0 7
ib usub.sat - 4 7 1 6
ib usub.sat - 4 7 -1 0
ib usub.sat - 4 7 -8 0
ib usub.sat - 4 7 7 0
ib usub.sat - 4 7 2 5
ib usub.sat - 4 7 -2 0
ib usub.sat - 4 7 P P
ib usub.sat - 4 2 0 2
ib usub.sat - 4 2 1 1
ib usub.sat - 4 2 -1 0
ib usub.sat - 4 2 -8 0
ib usub.sat - 4 2 7 0
ib usub.sat - 4 2 2 0
ib usub.sat - 4 2 -2 0
ib usub.sat - 4 2 P P
ib usub.sat - 4 -2 0 -2
ib usub.sat - 4 -2 1 -3
ib usub.sat - 4 -2 -1 0
ib usub.sat - 4 -2 -8 6
ib usub.sat - 4 -2 7 7
ib usub.sat - 4 -2 2 -4
ib usub.sat - 4 -2 -2 0
ib usub.sat - 4 -2 P P
ib usub.sat - 4 P 0 P
ib usub.sat - 4 P 1 P
"

#guard failures table33 == []

def table34 : String := "
ib usub.sat - 4 P -1 P
ib usub.sat - 4 P -8 P
ib usub.sat - 4 P 7 P
ib usub.sat - 4 P 2 P
ib usub.sat - 4 P -2 P
ib usub.sat - 4 P P P
ib sadd.sat - 4 0 0 0
ib sadd.sat - 4 0 1 1
ib sadd.sat - 4 0 -1 -1
ib sadd.sat - 4 0 -8 -8
ib sadd.sat - 4 0 7 7
ib sadd.sat - 4 0 2 2
ib sadd.sat - 4 0 -2 -2
ib sadd.sat - 4 0 P P
ib sadd.sat - 4 1 0 1
ib sadd.sat - 4 1 1 2
ib sadd.sat - 4 1 -1 0
ib sadd.sat - 4 1 -8 -7
ib sadd.sat - 4 1 7 7
ib sadd.sat - 4 1 2 3
ib sadd.sat - 4 1 -2 -1
ib sadd.sat - 4 1 P P
ib sadd.sat - 4 -1 0 -1
ib sadd.sat - 4 -1 1 0
ib sadd.sat - 4 -1 -1 -2
ib sadd.sat - 4 -1 -8 -8
ib sadd.sat - 4 -1 7 6
ib sadd.sat - 4 -1 2 1
ib sadd.sat - 4 -1 -2 -3
ib sadd.sat - 4 -1 P P
ib sadd.sat - 4 -8 0 -8
ib sadd.sat - 4 -8 1 -7
ib sadd.sat - 4 -8 -1 -8
ib sadd.sat - 4 -8 -8 -8
ib sadd.sat - 4 -8 7 -1
ib sadd.sat - 4 -8 2 -6
ib sadd.sat - 4 -8 -2 -8
ib sadd.sat - 4 -8 P P
ib sadd.sat - 4 7 0 7
ib sadd.sat - 4 7 1 7
ib sadd.sat - 4 7 -1 6
ib sadd.sat - 4 7 -8 -1
ib sadd.sat - 4 7 7 7
ib sadd.sat - 4 7 2 7
ib sadd.sat - 4 7 -2 5
ib sadd.sat - 4 7 P P
ib sadd.sat - 4 2 0 2
ib sadd.sat - 4 2 1 3
ib sadd.sat - 4 2 -1 1
ib sadd.sat - 4 2 -8 -6
ib sadd.sat - 4 2 7 7
ib sadd.sat - 4 2 2 4
ib sadd.sat - 4 2 -2 0
ib sadd.sat - 4 2 P P
ib sadd.sat - 4 -2 0 -2
ib sadd.sat - 4 -2 1 -1
ib sadd.sat - 4 -2 -1 -3
ib sadd.sat - 4 -2 -8 -8
ib sadd.sat - 4 -2 7 5
ib sadd.sat - 4 -2 2 0
ib sadd.sat - 4 -2 -2 -4
ib sadd.sat - 4 -2 P P
ib sadd.sat - 4 P 0 P
ib sadd.sat - 4 P 1 P
ib sadd.sat - 4 P -1 P
ib sadd.sat - 4 P -8 P
ib sadd.sat - 4 P 7 P
ib sadd.sat - 4 P 2 P
ib sadd.sat - 4 P -2 P
ib sadd.sat - 4 P P P
ib ssub.sat - 4 0 0 0
ib ssub.sat - 4 0 1 -1
ib ssub.sat - 4 0 -1 1
ib ssub.sat - 4 0 -8 7
ib ssub.sat - 4 0 7 -7
ib ssub.sat - 4 0 2 -2
ib ssub.sat - 4 0 -2 2
ib ssub.sat - 4 0 P P
ib ssub.sat - 4 1 0 1
ib ssub.sat - 4 1 1 0
ib ssub.sat - 4 1 -1 2
ib ssub.sat - 4 1 -8 7
ib ssub.sat - 4 1 7 -6
ib ssub.sat - 4 1 2 -1
ib ssub.sat - 4 1 -2 3
ib ssub.sat - 4 1 P P
ib ssub.sat - 4 -1 0 -1
ib ssub.sat - 4 -1 1 -2
ib ssub.sat - 4 -1 -1 0
ib ssub.sat - 4 -1 -8 7
ib ssub.sat - 4 -1 7 -8
ib ssub.sat - 4 -1 2 -3
ib ssub.sat - 4 -1 -2 1
ib ssub.sat - 4 -1 P P
ib ssub.sat - 4 -8 0 -8
ib ssub.sat - 4 -8 1 -8
ib ssub.sat - 4 -8 -1 -7
ib ssub.sat - 4 -8 -8 0
ib ssub.sat - 4 -8 7 -8
ib ssub.sat - 4 -8 2 -8
ib ssub.sat - 4 -8 -2 -6
ib ssub.sat - 4 -8 P P
ib ssub.sat - 4 7 0 7
ib ssub.sat - 4 7 1 6
ib ssub.sat - 4 7 -1 7
ib ssub.sat - 4 7 -8 7
ib ssub.sat - 4 7 7 0
ib ssub.sat - 4 7 2 5
ib ssub.sat - 4 7 -2 7
ib ssub.sat - 4 7 P P
ib ssub.sat - 4 2 0 2
ib ssub.sat - 4 2 1 1
ib ssub.sat - 4 2 -1 3
ib ssub.sat - 4 2 -8 7
ib ssub.sat - 4 2 7 -5
ib ssub.sat - 4 2 2 0
ib ssub.sat - 4 2 -2 4
ib ssub.sat - 4 2 P P
ib ssub.sat - 4 -2 0 -2
ib ssub.sat - 4 -2 1 -3
ib ssub.sat - 4 -2 -1 -1
ib ssub.sat - 4 -2 -8 6
ib ssub.sat - 4 -2 7 -8
ib ssub.sat - 4 -2 2 -4
ib ssub.sat - 4 -2 -2 0
ib ssub.sat - 4 -2 P P
ib ssub.sat - 4 P 0 P
ib ssub.sat - 4 P 1 P
ib ssub.sat - 4 P -1 P
ib ssub.sat - 4 P -8 P
ib ssub.sat - 4 P 7 P
ib ssub.sat - 4 P 2 P
ib ssub.sat - 4 P -2 P
ib ssub.sat - 4 P P P
ib ushl.sat - 4 0 0 0
ib ushl.sat - 4 0 1 0
ib ushl.sat - 4 0 -1 P
ib ushl.sat - 4 0 -8 P
ib ushl.sat - 4 0 7 P
ib ushl.sat - 4 0 2 0
ib ushl.sat - 4 0 -2 P
ib ushl.sat - 4 0 P P
ib ushl.sat - 4 1 0 1
ib ushl.sat - 4 1 1 2
ib ushl.sat - 4 1 -1 P
ib ushl.sat - 4 1 -8 P
ib ushl.sat - 4 1 7 P
ib ushl.sat - 4 1 2 4
ib ushl.sat - 4 1 -2 P
ib ushl.sat - 4 1 P P
ib ushl.sat - 4 -1 0 -1
ib ushl.sat - 4 -1 1 -1
ib ushl.sat - 4 -1 -1 P
ib ushl.sat - 4 -1 -8 P
ib ushl.sat - 4 -1 7 P
ib ushl.sat - 4 -1 2 -1
ib ushl.sat - 4 -1 -2 P
ib ushl.sat - 4 -1 P P
ib ushl.sat - 4 -8 0 -8
ib ushl.sat - 4 -8 1 -1
ib ushl.sat - 4 -8 -1 P
ib ushl.sat - 4 -8 -8 P
ib ushl.sat - 4 -8 7 P
ib ushl.sat - 4 -8 2 -1
ib ushl.sat - 4 -8 -2 P
ib ushl.sat - 4 -8 P P
ib ushl.sat - 4 7 0 7
ib ushl.sat - 4 7 1 -2
ib ushl.sat - 4 7 -1 P
ib ushl.sat - 4 7 -8 P
ib ushl.sat - 4 7 7 P
ib ushl.sat - 4 7 2 -1
ib ushl.sat - 4 7 -2 P
ib ushl.sat - 4 7 P P
ib ushl.sat - 4 2 0 2
ib ushl.sat - 4 2 1 4
ib ushl.sat - 4 2 -1 P
ib ushl.sat - 4 2 -8 P
ib ushl.sat - 4 2 7 P
ib ushl.sat - 4 2 2 -8
ib ushl.sat - 4 2 -2 P
ib ushl.sat - 4 2 P P
ib ushl.sat - 4 -2 0 -2
ib ushl.sat - 4 -2 1 -1
ib ushl.sat - 4 -2 -1 P
ib ushl.sat - 4 -2 -8 P
ib ushl.sat - 4 -2 7 P
ib ushl.sat - 4 -2 2 -1
ib ushl.sat - 4 -2 -2 P
ib ushl.sat - 4 -2 P P
ib ushl.sat - 4 P 0 P
ib ushl.sat - 4 P 1 P
ib ushl.sat - 4 P -1 P
ib ushl.sat - 4 P -8 P
ib ushl.sat - 4 P 7 P
ib ushl.sat - 4 P 2 P
ib ushl.sat - 4 P -2 P
ib ushl.sat - 4 P P P
ib sshl.sat - 4 0 0 0
ib sshl.sat - 4 0 1 0
ib sshl.sat - 4 0 -1 P
ib sshl.sat - 4 0 -8 P
ib sshl.sat - 4 0 7 P
ib sshl.sat - 4 0 2 0
ib sshl.sat - 4 0 -2 P
ib sshl.sat - 4 0 P P
ib sshl.sat - 4 1 0 1
ib sshl.sat - 4 1 1 2
ib sshl.sat - 4 1 -1 P
ib sshl.sat - 4 1 -8 P
ib sshl.sat - 4 1 7 P
ib sshl.sat - 4 1 2 4
ib sshl.sat - 4 1 -2 P
ib sshl.sat - 4 1 P P
ib sshl.sat - 4 -1 0 -1
ib sshl.sat - 4 -1 1 -2
ib sshl.sat - 4 -1 -1 P
ib sshl.sat - 4 -1 -8 P
ib sshl.sat - 4 -1 7 P
ib sshl.sat - 4 -1 2 -4
ib sshl.sat - 4 -1 -2 P
ib sshl.sat - 4 -1 P P
ib sshl.sat - 4 -8 0 -8
ib sshl.sat - 4 -8 1 -8
ib sshl.sat - 4 -8 -1 P
ib sshl.sat - 4 -8 -8 P
ib sshl.sat - 4 -8 7 P
ib sshl.sat - 4 -8 2 -8
ib sshl.sat - 4 -8 -2 P
ib sshl.sat - 4 -8 P P
ib sshl.sat - 4 7 0 7
ib sshl.sat - 4 7 1 7
ib sshl.sat - 4 7 -1 P
ib sshl.sat - 4 7 -8 P
ib sshl.sat - 4 7 7 P
ib sshl.sat - 4 7 2 7
ib sshl.sat - 4 7 -2 P
ib sshl.sat - 4 7 P P
ib sshl.sat - 4 2 0 2
ib sshl.sat - 4 2 1 4
ib sshl.sat - 4 2 -1 P
ib sshl.sat - 4 2 -8 P
ib sshl.sat - 4 2 7 P
ib sshl.sat - 4 2 2 7
ib sshl.sat - 4 2 -2 P
ib sshl.sat - 4 2 P P
ib sshl.sat - 4 -2 0 -2
ib sshl.sat - 4 -2 1 -4
ib sshl.sat - 4 -2 -1 P
ib sshl.sat - 4 -2 -8 P
ib sshl.sat - 4 -2 7 P
ib sshl.sat - 4 -2 2 -8
ib sshl.sat - 4 -2 -2 P
ib sshl.sat - 4 -2 P P
ib sshl.sat - 4 P 0 P
ib sshl.sat - 4 P 1 P
ib sshl.sat - 4 P -1 P
ib sshl.sat - 4 P -8 P
ib sshl.sat - 4 P 7 P
ib sshl.sat - 4 P 2 P
ib sshl.sat - 4 P -2 P
ib sshl.sat - 4 P P P
ib umin - 8 0 0 0
ib umin - 8 0 1 0
ib umin - 8 0 -1 0
ib umin - 8 0 -128 0
ib umin - 8 0 127 0
ib umin - 8 0 2 0
ib umin - 8 0 -2 0
ib umin - 8 0 P P
ib umin - 8 1 0 0
ib umin - 8 1 1 1
ib umin - 8 1 -1 1
ib umin - 8 1 -128 1
ib umin - 8 1 127 1
ib umin - 8 1 2 1
ib umin - 8 1 -2 1
ib umin - 8 1 P P
ib umin - 8 -1 0 0
ib umin - 8 -1 1 1
ib umin - 8 -1 -1 -1
ib umin - 8 -1 -128 -128
ib umin - 8 -1 127 127
ib umin - 8 -1 2 2
ib umin - 8 -1 -2 -2
ib umin - 8 -1 P P
ib umin - 8 -128 0 0
ib umin - 8 -128 1 1
ib umin - 8 -128 -1 -128
ib umin - 8 -128 -128 -128
ib umin - 8 -128 127 127
ib umin - 8 -128 2 2
ib umin - 8 -128 -2 -128
ib umin - 8 -128 P P
ib umin - 8 127 0 0
ib umin - 8 127 1 1
ib umin - 8 127 -1 127
ib umin - 8 127 -128 127
ib umin - 8 127 127 127
ib umin - 8 127 2 2
ib umin - 8 127 -2 127
ib umin - 8 127 P P
ib umin - 8 2 0 0
ib umin - 8 2 1 1
ib umin - 8 2 -1 2
ib umin - 8 2 -128 2
ib umin - 8 2 127 2
ib umin - 8 2 2 2
ib umin - 8 2 -2 2
ib umin - 8 2 P P
ib umin - 8 -2 0 0
ib umin - 8 -2 1 1
ib umin - 8 -2 -1 -2
ib umin - 8 -2 -128 -128
ib umin - 8 -2 127 127
ib umin - 8 -2 2 2
ib umin - 8 -2 -2 -2
ib umin - 8 -2 P P
ib umin - 8 P 0 P
ib umin - 8 P 1 P
ib umin - 8 P -1 P
ib umin - 8 P -128 P
ib umin - 8 P 127 P
ib umin - 8 P 2 P
ib umin - 8 P -2 P
ib umin - 8 P P P
ib umax - 8 0 0 0
ib umax - 8 0 1 1
ib umax - 8 0 -1 -1
ib umax - 8 0 -128 -128
ib umax - 8 0 127 127
ib umax - 8 0 2 2
ib umax - 8 0 -2 -2
ib umax - 8 0 P P
ib umax - 8 1 0 1
ib umax - 8 1 1 1
ib umax - 8 1 -1 -1
ib umax - 8 1 -128 -128
ib umax - 8 1 127 127
ib umax - 8 1 2 2
ib umax - 8 1 -2 -2
ib umax - 8 1 P P
ib umax - 8 -1 0 -1
ib umax - 8 -1 1 -1
ib umax - 8 -1 -1 -1
ib umax - 8 -1 -128 -1
ib umax - 8 -1 127 -1
ib umax - 8 -1 2 -1
ib umax - 8 -1 -2 -1
ib umax - 8 -1 P P
ib umax - 8 -128 0 -128
ib umax - 8 -128 1 -128
ib umax - 8 -128 -1 -1
ib umax - 8 -128 -128 -128
ib umax - 8 -128 127 -128
ib umax - 8 -128 2 -128
ib umax - 8 -128 -2 -2
ib umax - 8 -128 P P
ib umax - 8 127 0 127
ib umax - 8 127 1 127
ib umax - 8 127 -1 -1
ib umax - 8 127 -128 -128
ib umax - 8 127 127 127
ib umax - 8 127 2 127
ib umax - 8 127 -2 -2
ib umax - 8 127 P P
ib umax - 8 2 0 2
ib umax - 8 2 1 2
ib umax - 8 2 -1 -1
ib umax - 8 2 -128 -128
ib umax - 8 2 127 127
ib umax - 8 2 2 2
ib umax - 8 2 -2 -2
ib umax - 8 2 P P
ib umax - 8 -2 0 -2
ib umax - 8 -2 1 -2
ib umax - 8 -2 -1 -1
ib umax - 8 -2 -128 -2
ib umax - 8 -2 127 -2
ib umax - 8 -2 2 -2
ib umax - 8 -2 -2 -2
ib umax - 8 -2 P P
ib umax - 8 P 0 P
ib umax - 8 P 1 P
ib umax - 8 P -1 P
ib umax - 8 P -128 P
ib umax - 8 P 127 P
ib umax - 8 P 2 P
ib umax - 8 P -2 P
ib umax - 8 P P P
ib smin - 8 0 0 0
ib smin - 8 0 1 0
ib smin - 8 0 -1 -1
ib smin - 8 0 -128 -128
ib smin - 8 0 127 0
ib smin - 8 0 2 0
ib smin - 8 0 -2 -2
ib smin - 8 0 P P
ib smin - 8 1 0 0
ib smin - 8 1 1 1
"

#guard failures table34 == []

def table35 : String := "
ib smin - 8 1 -1 -1
ib smin - 8 1 -128 -128
ib smin - 8 1 127 1
ib smin - 8 1 2 1
ib smin - 8 1 -2 -2
ib smin - 8 1 P P
ib smin - 8 -1 0 -1
ib smin - 8 -1 1 -1
ib smin - 8 -1 -1 -1
ib smin - 8 -1 -128 -128
ib smin - 8 -1 127 -1
ib smin - 8 -1 2 -1
ib smin - 8 -1 -2 -2
ib smin - 8 -1 P P
ib smin - 8 -128 0 -128
ib smin - 8 -128 1 -128
ib smin - 8 -128 -1 -128
ib smin - 8 -128 -128 -128
ib smin - 8 -128 127 -128
ib smin - 8 -128 2 -128
ib smin - 8 -128 -2 -128
ib smin - 8 -128 P P
ib smin - 8 127 0 0
ib smin - 8 127 1 1
ib smin - 8 127 -1 -1
ib smin - 8 127 -128 -128
ib smin - 8 127 127 127
ib smin - 8 127 2 2
ib smin - 8 127 -2 -2
ib smin - 8 127 P P
ib smin - 8 2 0 0
ib smin - 8 2 1 1
ib smin - 8 2 -1 -1
ib smin - 8 2 -128 -128
ib smin - 8 2 127 2
ib smin - 8 2 2 2
ib smin - 8 2 -2 -2
ib smin - 8 2 P P
ib smin - 8 -2 0 -2
ib smin - 8 -2 1 -2
ib smin - 8 -2 -1 -2
ib smin - 8 -2 -128 -128
ib smin - 8 -2 127 -2
ib smin - 8 -2 2 -2
ib smin - 8 -2 -2 -2
ib smin - 8 -2 P P
ib smin - 8 P 0 P
ib smin - 8 P 1 P
ib smin - 8 P -1 P
ib smin - 8 P -128 P
ib smin - 8 P 127 P
ib smin - 8 P 2 P
ib smin - 8 P -2 P
ib smin - 8 P P P
ib smax - 8 0 0 0
ib smax - 8 0 1 1
ib smax - 8 0 -1 0
ib smax - 8 0 -128 0
ib smax - 8 0 127 127
ib smax - 8 0 2 2
ib smax - 8 0 -2 0
ib smax - 8 0 P P
ib smax - 8 1 0 1
ib smax - 8 1 1 1
ib smax - 8 1 -1 1
ib smax - 8 1 -128 1
ib smax - 8 1 127 127
ib smax - 8 1 2 2
ib smax - 8 1 -2 1
ib smax - 8 1 P P
ib smax - 8 -1 0 0
ib smax - 8 -1 1 1
ib smax - 8 -1 -1 -1
ib smax - 8 -1 -128 -1
ib smax - 8 -1 127 127
ib smax - 8 -1 2 2
ib smax - 8 -1 -2 -1
ib smax - 8 -1 P P
ib smax - 8 -128 0 0
ib smax - 8 -128 1 1
ib smax - 8 -128 -1 -1
ib smax - 8 -128 -128 -128
ib smax - 8 -128 127 127
ib smax - 8 -128 2 2
ib smax - 8 -128 -2 -2
ib smax - 8 -128 P P
ib smax - 8 127 0 127
ib smax - 8 127 1 127
ib smax - 8 127 -1 127
ib smax - 8 127 -128 127
ib smax - 8 127 127 127
ib smax - 8 127 2 127
ib smax - 8 127 -2 127
ib smax - 8 127 P P
ib smax - 8 2 0 2
ib smax - 8 2 1 2
ib smax - 8 2 -1 2
ib smax - 8 2 -128 2
ib smax - 8 2 127 127
ib smax - 8 2 2 2
ib smax - 8 2 -2 2
ib smax - 8 2 P P
ib smax - 8 -2 0 0
ib smax - 8 -2 1 1
ib smax - 8 -2 -1 -1
ib smax - 8 -2 -128 -2
ib smax - 8 -2 127 127
ib smax - 8 -2 2 2
ib smax - 8 -2 -2 -2
ib smax - 8 -2 P P
ib smax - 8 P 0 P
ib smax - 8 P 1 P
ib smax - 8 P -1 P
ib smax - 8 P -128 P
ib smax - 8 P 127 P
ib smax - 8 P 2 P
ib smax - 8 P -2 P
ib smax - 8 P P P
ib uadd.sat - 8 0 0 0
ib uadd.sat - 8 0 1 1
ib uadd.sat - 8 0 -1 -1
ib uadd.sat - 8 0 -128 -128
ib uadd.sat - 8 0 127 127
ib uadd.sat - 8 0 2 2
ib uadd.sat - 8 0 -2 -2
ib uadd.sat - 8 0 P P
ib uadd.sat - 8 1 0 1
ib uadd.sat - 8 1 1 2
ib uadd.sat - 8 1 -1 -1
ib uadd.sat - 8 1 -128 -127
ib uadd.sat - 8 1 127 -128
ib uadd.sat - 8 1 2 3
ib uadd.sat - 8 1 -2 -1
ib uadd.sat - 8 1 P P
ib uadd.sat - 8 -1 0 -1
ib uadd.sat - 8 -1 1 -1
ib uadd.sat - 8 -1 -1 -1
ib uadd.sat - 8 -1 -128 -1
ib uadd.sat - 8 -1 127 -1
ib uadd.sat - 8 -1 2 -1
ib uadd.sat - 8 -1 -2 -1
ib uadd.sat - 8 -1 P P
ib uadd.sat - 8 -128 0 -128
ib uadd.sat - 8 -128 1 -127
ib uadd.sat - 8 -128 -1 -1
ib uadd.sat - 8 -128 -128 -1
ib uadd.sat - 8 -128 127 -1
ib uadd.sat - 8 -128 2 -126
ib uadd.sat - 8 -128 -2 -1
ib uadd.sat - 8 -128 P P
ib uadd.sat - 8 127 0 127
ib uadd.sat - 8 127 1 -128
ib uadd.sat - 8 127 -1 -1
ib uadd.sat - 8 127 -128 -1
ib uadd.sat - 8 127 127 -2
ib uadd.sat - 8 127 2 -127
ib uadd.sat - 8 127 -2 -1
ib uadd.sat - 8 127 P P
ib uadd.sat - 8 2 0 2
ib uadd.sat - 8 2 1 3
ib uadd.sat - 8 2 -1 -1
ib uadd.sat - 8 2 -128 -126
ib uadd.sat - 8 2 127 -127
ib uadd.sat - 8 2 2 4
ib uadd.sat - 8 2 -2 -1
ib uadd.sat - 8 2 P P
ib uadd.sat - 8 -2 0 -2
ib uadd.sat - 8 -2 1 -1
ib uadd.sat - 8 -2 -1 -1
ib uadd.sat - 8 -2 -128 -1
ib uadd.sat - 8 -2 127 -1
ib uadd.sat - 8 -2 2 -1
ib uadd.sat - 8 -2 -2 -1
ib uadd.sat - 8 -2 P P
ib uadd.sat - 8 P 0 P
ib uadd.sat - 8 P 1 P
ib uadd.sat - 8 P -1 P
ib uadd.sat - 8 P -128 P
ib uadd.sat - 8 P 127 P
ib uadd.sat - 8 P 2 P
ib uadd.sat - 8 P -2 P
ib uadd.sat - 8 P P P
ib usub.sat - 8 0 0 0
ib usub.sat - 8 0 1 0
ib usub.sat - 8 0 -1 0
ib usub.sat - 8 0 -128 0
ib usub.sat - 8 0 127 0
ib usub.sat - 8 0 2 0
ib usub.sat - 8 0 -2 0
ib usub.sat - 8 0 P P
ib usub.sat - 8 1 0 1
ib usub.sat - 8 1 1 0
ib usub.sat - 8 1 -1 0
ib usub.sat - 8 1 -128 0
ib usub.sat - 8 1 127 0
ib usub.sat - 8 1 2 0
ib usub.sat - 8 1 -2 0
ib usub.sat - 8 1 P P
ib usub.sat - 8 -1 0 -1
ib usub.sat - 8 -1 1 -2
ib usub.sat - 8 -1 -1 0
ib usub.sat - 8 -1 -128 127
ib usub.sat - 8 -1 127 -128
ib usub.sat - 8 -1 2 -3
ib usub.sat - 8 -1 -2 1
ib usub.sat - 8 -1 P P
ib usub.sat - 8 -128 0 -128
ib usub.sat - 8 -128 1 127
ib usub.sat - 8 -128 -1 0
ib usub.sat - 8 -128 -128 0
ib usub.sat - 8 -128 127 1
ib usub.sat - 8 -128 2 126
ib usub.sat - 8 -128 -2 0
ib usub.sat - 8 -128 P P
ib usub.sat - 8 127 0 127
ib usub.sat - 8 127 1 126
ib usub.sat - 8 127 -1 0
ib usub.sat - 8 127 -128 0
ib usub.sat - 8 127 127 0
ib usub.sat - 8 127 2 125
ib usub.sat - 8 127 -2 0
ib usub.sat - 8 127 P P
ib usub.sat - 8 2 0 2
ib usub.sat - 8 2 1 1
ib usub.sat - 8 2 -1 0
ib usub.sat - 8 2 -128 0
ib usub.sat - 8 2 127 0
ib usub.sat - 8 2 2 0
ib usub.sat - 8 2 -2 0
ib usub.sat - 8 2 P P
ib usub.sat - 8 -2 0 -2
ib usub.sat - 8 -2 1 -3
ib usub.sat - 8 -2 -1 0
ib usub.sat - 8 -2 -128 126
ib usub.sat - 8 -2 127 127
ib usub.sat - 8 -2 2 -4
ib usub.sat - 8 -2 -2 0
ib usub.sat - 8 -2 P P
ib usub.sat - 8 P 0 P
ib usub.sat - 8 P 1 P
ib usub.sat - 8 P -1 P
ib usub.sat - 8 P -128 P
ib usub.sat - 8 P 127 P
ib usub.sat - 8 P 2 P
ib usub.sat - 8 P -2 P
ib usub.sat - 8 P P P
ib sadd.sat - 8 0 0 0
ib sadd.sat - 8 0 1 1
ib sadd.sat - 8 0 -1 -1
ib sadd.sat - 8 0 -128 -128
ib sadd.sat - 8 0 127 127
ib sadd.sat - 8 0 2 2
ib sadd.sat - 8 0 -2 -2
ib sadd.sat - 8 0 P P
ib sadd.sat - 8 1 0 1
ib sadd.sat - 8 1 1 2
ib sadd.sat - 8 1 -1 0
ib sadd.sat - 8 1 -128 -127
ib sadd.sat - 8 1 127 127
ib sadd.sat - 8 1 2 3
ib sadd.sat - 8 1 -2 -1
ib sadd.sat - 8 1 P P
ib sadd.sat - 8 -1 0 -1
ib sadd.sat - 8 -1 1 0
ib sadd.sat - 8 -1 -1 -2
ib sadd.sat - 8 -1 -128 -128
ib sadd.sat - 8 -1 127 126
ib sadd.sat - 8 -1 2 1
ib sadd.sat - 8 -1 -2 -3
ib sadd.sat - 8 -1 P P
ib sadd.sat - 8 -128 0 -128
ib sadd.sat - 8 -128 1 -127
ib sadd.sat - 8 -128 -1 -128
ib sadd.sat - 8 -128 -128 -128
ib sadd.sat - 8 -128 127 -1
ib sadd.sat - 8 -128 2 -126
ib sadd.sat - 8 -128 -2 -128
ib sadd.sat - 8 -128 P P
ib sadd.sat - 8 127 0 127
ib sadd.sat - 8 127 1 127
ib sadd.sat - 8 127 -1 126
ib sadd.sat - 8 127 -128 -1
ib sadd.sat - 8 127 127 127
ib sadd.sat - 8 127 2 127
ib sadd.sat - 8 127 -2 125
ib sadd.sat - 8 127 P P
ib sadd.sat - 8 2 0 2
ib sadd.sat - 8 2 1 3
ib sadd.sat - 8 2 -1 1
ib sadd.sat - 8 2 -128 -126
ib sadd.sat - 8 2 127 127
ib sadd.sat - 8 2 2 4
ib sadd.sat - 8 2 -2 0
ib sadd.sat - 8 2 P P
ib sadd.sat - 8 -2 0 -2
ib sadd.sat - 8 -2 1 -1
ib sadd.sat - 8 -2 -1 -3
ib sadd.sat - 8 -2 -128 -128
ib sadd.sat - 8 -2 127 125
ib sadd.sat - 8 -2 2 0
ib sadd.sat - 8 -2 -2 -4
ib sadd.sat - 8 -2 P P
ib sadd.sat - 8 P 0 P
ib sadd.sat - 8 P 1 P
ib sadd.sat - 8 P -1 P
ib sadd.sat - 8 P -128 P
ib sadd.sat - 8 P 127 P
ib sadd.sat - 8 P 2 P
ib sadd.sat - 8 P -2 P
ib sadd.sat - 8 P P P
ib ssub.sat - 8 0 0 0
ib ssub.sat - 8 0 1 -1
ib ssub.sat - 8 0 -1 1
ib ssub.sat - 8 0 -128 127
ib ssub.sat - 8 0 127 -127
ib ssub.sat - 8 0 2 -2
ib ssub.sat - 8 0 -2 2
ib ssub.sat - 8 0 P P
ib ssub.sat - 8 1 0 1
ib ssub.sat - 8 1 1 0
ib ssub.sat - 8 1 -1 2
ib ssub.sat - 8 1 -128 127
ib ssub.sat - 8 1 127 -126
ib ssub.sat - 8 1 2 -1
ib ssub.sat - 8 1 -2 3
ib ssub.sat - 8 1 P P
ib ssub.sat - 8 -1 0 -1
ib ssub.sat - 8 -1 1 -2
ib ssub.sat - 8 -1 -1 0
ib ssub.sat - 8 -1 -128 127
ib ssub.sat - 8 -1 127 -128
ib ssub.sat - 8 -1 2 -3
ib ssub.sat - 8 -1 -2 1
ib ssub.sat - 8 -1 P P
ib ssub.sat - 8 -128 0 -128
ib ssub.sat - 8 -128 1 -128
ib ssub.sat - 8 -128 -1 -127
ib ssub.sat - 8 -128 -128 0
ib ssub.sat - 8 -128 127 -128
ib ssub.sat - 8 -128 2 -128
ib ssub.sat - 8 -128 -2 -126
ib ssub.sat - 8 -128 P P
ib ssub.sat - 8 127 0 127
ib ssub.sat - 8 127 1 126
ib ssub.sat - 8 127 -1 127
ib ssub.sat - 8 127 -128 127
ib ssub.sat - 8 127 127 0
ib ssub.sat - 8 127 2 125
ib ssub.sat - 8 127 -2 127
ib ssub.sat - 8 127 P P
ib ssub.sat - 8 2 0 2
ib ssub.sat - 8 2 1 1
ib ssub.sat - 8 2 -1 3
ib ssub.sat - 8 2 -128 127
ib ssub.sat - 8 2 127 -125
ib ssub.sat - 8 2 2 0
ib ssub.sat - 8 2 -2 4
ib ssub.sat - 8 2 P P
ib ssub.sat - 8 -2 0 -2
ib ssub.sat - 8 -2 1 -3
ib ssub.sat - 8 -2 -1 -1
ib ssub.sat - 8 -2 -128 126
ib ssub.sat - 8 -2 127 -128
ib ssub.sat - 8 -2 2 -4
ib ssub.sat - 8 -2 -2 0
ib ssub.sat - 8 -2 P P
ib ssub.sat - 8 P 0 P
ib ssub.sat - 8 P 1 P
ib ssub.sat - 8 P -1 P
ib ssub.sat - 8 P -128 P
ib ssub.sat - 8 P 127 P
ib ssub.sat - 8 P 2 P
ib ssub.sat - 8 P -2 P
ib ssub.sat - 8 P P P
ib ushl.sat - 8 0 0 0
ib ushl.sat - 8 0 1 0
ib ushl.sat - 8 0 -1 P
ib ushl.sat - 8 0 -128 P
ib ushl.sat - 8 0 127 P
ib ushl.sat - 8 0 2 0
ib ushl.sat - 8 0 -2 P
ib ushl.sat - 8 0 P P
ib ushl.sat - 8 1 0 1
ib ushl.sat - 8 1 1 2
ib ushl.sat - 8 1 -1 P
ib ushl.sat - 8 1 -128 P
ib ushl.sat - 8 1 127 P
ib ushl.sat - 8 1 2 4
ib ushl.sat - 8 1 -2 P
ib ushl.sat - 8 1 P P
ib ushl.sat - 8 -1 0 -1
ib ushl.sat - 8 -1 1 -1
ib ushl.sat - 8 -1 -1 P
ib ushl.sat - 8 -1 -128 P
ib ushl.sat - 8 -1 127 P
ib ushl.sat - 8 -1 2 -1
ib ushl.sat - 8 -1 -2 P
ib ushl.sat - 8 -1 P P
ib ushl.sat - 8 -128 0 -128
ib ushl.sat - 8 -128 1 -1
"

#guard failures table35 == []

end LLVM2Lean.Validations.Value.Llubi
