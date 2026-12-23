; !range on a load: the loaded 1 is inside [0, 2).
@g = global i32 1
define i32 @main() {
  %v = load i32, ptr @g, !range !0
  %c = icmp eq i32 %v, 1
  br i1 %c, label %a, label %b
a:
  ret i32 1
b:
  ret i32 2
}
!0 = !{i32 0, i32 2}
