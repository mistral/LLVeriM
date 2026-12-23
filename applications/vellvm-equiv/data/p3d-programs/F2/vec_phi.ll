; P3d F2: phiX 2: a phi of vector type in a loop
define i32 @main() {
entry:
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %i1, %loop ]
  %v = phi <2 x i32> [ <i32 1, i32 1>, %entry ], [ %v1, %loop ]
  %v1 = shl <2 x i32> %v, <i32 1, i32 2>
  %i1 = add i32 %i, 1
  %c = icmp ult i32 %i1, 3
  br i1 %c, label %loop, label %done
done:
  %a = extractelement <2 x i32> %v1, i32 0
  %b = extractelement <2 x i32> %v1, i32 1
  %r = add i32 %a, %b
  ret i32 %r
}
