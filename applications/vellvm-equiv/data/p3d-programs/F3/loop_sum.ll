; P3d F3: instrF3: load/store of an alloca in a loop
define i32 @main() {
entry:
  %acc = alloca i32, align 8
  store i32 0, ptr %acc, align 4
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %i1, %loop ]
  %a = load i32, ptr %acc, align 4
  %a1 = add i32 %a, %i
  store i32 %a1, ptr %acc, align 4
  %i1 = add i32 %i, 1
  %c = icmp ult i32 %i1, 5
  br i1 %c, label %loop, label %done
done:
  %r = load i32, ptr %acc, align 4
  ret i32 %r
}
