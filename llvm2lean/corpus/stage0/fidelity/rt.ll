define i32 @g(ptr %p, i64 %x, i32 %a, i32 %b) {
  %t = trunc nsw nuw i64 %x to i32
  %l = load i32, ptr %p, align 4, !noundef !0
  %r = load i32, ptr %p, align 4, !range !1
  %s = shl nuw nsw i32 %t, %l
  %u = udiv exact i32 %s, %r
  %v = lshr exact i32 %u, 1
  %w = sub nuw i32 %v, %a
  %c = icmp samesign slt i32 %w, %b
  %z = select i1 %c, i32 %w, i32 %b
  %m = call i32 @llvm.umax.i32(i32 %z, i32 %a)
  %ab = call i32 @llvm.abs.i32(i32 %m, i1 true)
  %n = call i32 @llvm.ctlz.i32(i32 %ab, i1 true)
  ret i32 %n
}
declare i32 @llvm.umax.i32(i32, i32)
declare i32 @llvm.abs.i32(i32, i1)
declare i32 @llvm.ctlz.i32(i32, i1)
!0 = !{}
!1 = !{i32 1, i32 10}
