; Control: the external function is `nosync` too.
declare void @ext() nosync
define void @f() nosync {
  call void @ext()
  ret void
}
define i32 @main() {
  call void @f()
  ret i32 0
}
