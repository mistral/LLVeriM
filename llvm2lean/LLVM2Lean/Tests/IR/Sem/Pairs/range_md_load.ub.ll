; !range on a load (LangRef "range Metadata"): the loaded 7 is outside [0, 2), so poison; main
; branches on it.
@g = global i32 7
define i32 @main() {
  %v = load i32, ptr @g, !range !0
  %c = icmp eq i32 %v, 7
  br i1 %c, label %a, label %b
a:
  ret i32 1
b:
  ret i32 2
}
!0 = !{i32 0, i32 2}
