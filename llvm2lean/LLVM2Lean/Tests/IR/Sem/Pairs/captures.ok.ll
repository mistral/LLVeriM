; captures(none): main reads through its own pointer, not the copy @esc kept.
@keep = global ptr null
define void @esc(ptr captures(none) %p) {
  store ptr %p, ptr @keep
  ret void
}
define i32 @main() {
  %a = alloca i32
  store i32 5, ptr %a
  call void @esc(ptr %a)
  %k = load ptr, ptr @keep
  %v = load i32, ptr %a
  ret i32 %v
}
