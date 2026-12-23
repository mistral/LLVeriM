import LLVM2Lean.Tests.IR.Logic.Support
import Std.Tactic.Do

/-!
# Usability fixes found by benchmark B1 (`bench/b1/README.md`, "Blockers and gaps")

* gap 3: `llvm_simp` reduces `IBinOp.shiftOOR` on a literal shift amount;
* gap 5: `ll_def` declares `name.f<i>` in the current namespace, so two namespaces may both
  `ll_def` the same short name;
* gap 4: `ll_def` records each block's source label, the blocks in reverse post-order.
-/

open Std.WP LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Tests.IR.Logic
set_option experimental.vcgen true

namespace LLVM2Lean.Tests.IR.Logic.Usability

/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

-- The first of the two literals named `shr` (gap 5, below).
ll_def shr "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @half(i32 noundef %x) {
  %h = lshr i32 %x, 1
  ret i32 %h
}"

/-- Gap 3, in `llvm_simp`: a VC that still mentions `IBinOp.shiftOOR` on a literal closes with
`llvm_simp` alone (no `llvm_simp [IBinOp.shiftOOR]`). -/
example (x : BitVec 32) :
    IBinOp.eval .lshr {} (.val x) (.val 3#32) = .val (x >>> 3) := by
  llvm_simp

end LLVM2Lean.Tests.IR.Logic.Usability

/-! Gap 5: the same short name in two namespaces. -/

namespace LLVM2Lean.Tests.IR.Logic.Usability.Other

ll_def shr "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @half(i32 noundef %x) {
  %h = lshr i32 %x, 2
  ret i32 %h
}"

example : shr.funcs[0]? = some shr.f0 := shr.get_f0
example : shr.f0 = LLVM2Lean.Tests.IR.Logic.Usability.Other.shr.f0 := rfl
-- Both `ll_def shr` would declare the root-level `shr.f0` ("already declared") if each literal did
-- not live next to its module.
example : IR.Func := LLVM2Lean.Tests.IR.Logic.Usability.shr.f0

end LLVM2Lean.Tests.IR.Logic.Usability.Other

/-! Gap 4: block labels are in reverse post-order; `ll_def` records the source label of each. -/

namespace LLVM2Lean.Tests.IR.Logic.Usability.Labels

ll_def diamond "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @pick(i1 noundef %c, i32 noundef %x) {
entry:
  br i1 %c, label %yes, label %no
yes:
  br label %join
no:
  br label %join
join:
  %r = phi i32 [ %x, %yes ], [ 0, %no ]
  ret i32 %r
}"

/-- The entry is label `0`; then reverse post-order: the false successor `%no` before `%yes`. -/
example : diamond.labels_f0 = ["%entry", "%no", "%yes", "%join"] := rfl

end LLVM2Lean.Tests.IR.Logic.Usability.Labels
