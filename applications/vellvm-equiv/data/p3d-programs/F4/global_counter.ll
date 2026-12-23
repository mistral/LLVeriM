; P3d F4: globalOk: a scalar global updated by a callee
@n = global i32 0

define void @bump(i32 %d) {
  %x = load i32, ptr @n, align 4
  %y = add i32 %x, %d
  store i32 %y, ptr @n, align 4
  ret void
}

define i32 @main() {
entry:
  br label %loop
loop:
  %i = phi i32 [ 1, %entry ], [ %i1, %loop ]
  call void @bump(i32 %i)
  %i1 = add i32 %i, 1
  %c = icmp ule i32 %i1, 4
  br i1 %c, label %loop, label %done
done:
  %r = load i32, ptr @n, align 4
  ret i32 %r
}
