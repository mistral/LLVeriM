; !range on a call (LangRef "range Metadata"): the result 7 is outside [0, 2), so poison; main
; branches on it.
define i32 @f() {
  ret i32 7
}
define i32 @main() {
  %r = call i32 @f(), !range !0
  %c = icmp eq i32 %r, 7
  br i1 %c, label %a, label %b
a:
  ret i32 1
b:
  ret i32 2
}
!0 = !{i32 0, i32 2}
