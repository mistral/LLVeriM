; !range on a call: the result 1 is inside [0, 2).
define i32 @f() {
  ret i32 1
}
define i32 @main() {
  %r = call i32 @f(), !range !0
  %c = icmp eq i32 %r, 1
  br i1 %c, label %a, label %b
a:
  ret i32 1
b:
  ret i32 2
}
!0 = !{i32 0, i32 2}
