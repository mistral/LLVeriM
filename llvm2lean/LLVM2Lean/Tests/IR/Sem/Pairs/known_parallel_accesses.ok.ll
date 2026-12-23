; Control: the same loop, which carries a dependency, without the claim that it does not.
define i32 @main() {
entry:
  %a = alloca [4 x i32], align 4
  store i32 0, ptr %a, align 4
  br label %loop
loop:
  %i = phi i64 [ 0, %entry ], [ %i1, %loop ]
  %p = getelementptr inbounds i32, ptr %a, i64 %i
  %v = load i32, ptr %p, align 4
  %w = add i32 %v, 1
  %i1 = add nuw nsw i64 %i, 1
  %q = getelementptr inbounds i32, ptr %a, i64 %i1
  store i32 %w, ptr %q, align 4
  %c = icmp ult i64 %i1, 3
  br i1 %c, label %loop, label %exit
exit:
  %e = getelementptr inbounds i32, ptr %a, i64 3
  %r = load i32, ptr %e, align 4
  ret i32 %r
}
