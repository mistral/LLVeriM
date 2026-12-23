; LLParser folds a binary constant expression while parsing (`ConstantExpr::get` calls
; `ConstantFoldBinaryInstruction`): `add (i32 1, i32 2)` is `i32 3`, so a phi's two entries for one
; predecessor spelled so are one value; and the fold drops `nsw`/`nuw`, so
; `add nsw (i32 2147483647, i32 1)` is `i32 -2147483648`, not poison. llvm-as accepts the module;
; main returns 3 + 39 = 42.

define i32 @main() {
entry:
  %c = icmp eq i32 0, 0
  br i1 %c, label %j, label %j

j:
  %a = phi i32 [ add (i32 1, i32 2), %entry ], [ 3, %entry ]
  %m = icmp eq i32 add nsw (i32 2147483647, i32 1), -2147483648
  br i1 %m, label %t, label %f

t:
  %r = add i32 %a, 39
  ret i32 %r

f:
  ret i32 0
}
