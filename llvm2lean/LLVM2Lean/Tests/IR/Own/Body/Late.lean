import LLVM2Lean.IR.Spec.Block
import LLVM2Lean.Frontend.LLDef

/-!
# Calls that claim nothing of their result

`decl_late` and `fn_late` (`IR/Spec/Block.lean`) at a module with a declaration and two defined
functions: the call of `ext` (no `returned` parameter) and of `id` (no `returned` parameter, no
`noalias` result) leave the callee's `CalleeLate` as `{}`, each by `rfl` on the attribute test;
`ret0`'s `returned` parameter makes its test false, and the rule does not apply.
-/

open LLVM2Lean LLVM2Lean.IR

namespace LLVM2Lean.Tests.IR.Own.Body.Late

ll_def lateMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
declare i32 @ext(i32)
define i32 @id(i32 noundef %x) {
  ret i32 %x
}
define i32 @ret0(i32 noundef returned %x) {
  ret i32 %x
}
define i32 @twice(i32 noundef %x) {
  %a = call i32 @ext(i32 %x)
  %b = call i32 @id(i32 noundef %a)
  %c = call i32 @ret0(i32 noundef %b)
  ret i32 %c
}"

/-- The declaration `ext` claims nothing of its result, whatever the arguments. -/
example (vs : List Val) := decl_late (m := lateMod) (d := 0) vs rfl

/-- The defined function `id` claims nothing of its result, whatever the arguments. -/
example (vs : List Val) := fn_late (m := lateMod) (f := 0) vs rfl

/-- `ret0`'s `returned` parameter fails `fn_late`'s test. -/
example : ((lateMod.funcs[1]?).map fun fn =>
    (fn.paramAttrs.all (!·.returned)) && !fn.retAttrs.noalias).getD true = false := rfl

end LLVM2Lean.Tests.IR.Own.Body.Late
