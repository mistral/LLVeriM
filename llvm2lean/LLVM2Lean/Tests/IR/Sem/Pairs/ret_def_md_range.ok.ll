; !range metadata on a call to a definition that returns noundef: 0 is inside [0, 1).
define noundef i32 @f() {
  ret i32 0
}
define i32 @main() {
  %r = call i32 @f(), !range !0
  ret i32 5
}
!0 = !{i32 0, i32 1}
