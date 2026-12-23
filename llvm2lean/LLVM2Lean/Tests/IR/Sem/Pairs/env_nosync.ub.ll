; A `nosync` function calls an external function that may synchronize with another thread.
declare void @ext()
define void @f() nosync {
  call void @ext()
  ret void
}
define i32 @main() {
  call void @f()
  ret i32 0
}
