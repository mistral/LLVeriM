; P3d F6: icmp eq/ne on pointers to the same object (address-independent result)
define i32 @main() {
entry:
  %p = alloca [4 x i32]
  %a = getelementptr [4 x i32], ptr %p, i64 0, i64 1
  %b = getelementptr [4 x i32], ptr %p, i64 0, i64 1
  %c = getelementptr [4 x i32], ptr %p, i64 0, i64 2
  %e = icmp eq ptr %a, %b
  %n = icmp ne ptr %a, %c
  %x = zext i1 %e to i32
  %y = zext i1 %n to i32
  %s = shl i32 %y, 1
  %r = or i32 %x, %s
  ret i32 %r
}
