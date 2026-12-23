define i32 @g(i32 %a, i32 %b) {
  %c = add i32 %a, %b, !range !0
  %d = call i32 @llvm.umax.i32(i32 %a, i32 %b)
  %e = udiv exact i32 %c, %d
  ret i32 %e
}
declare i32 @llvm.umax.i32(i32, i32)
!0 = !{i32 0, i32 10}
