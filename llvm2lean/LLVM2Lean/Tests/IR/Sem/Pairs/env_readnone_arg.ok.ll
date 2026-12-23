; Control: the external function's parameter is `readnone` and does not capture.
declare void @ext(ptr readnone captures(none))
define void @f(ptr readnone %p) {
  call void @ext(ptr %p)
  ret void
}
define i32 @main() {
  %a = alloca i32
  store i32 1, ptr %a
  call void @f(ptr %a)
  %v = load i32, ptr %a
  ret i32 %v
}
