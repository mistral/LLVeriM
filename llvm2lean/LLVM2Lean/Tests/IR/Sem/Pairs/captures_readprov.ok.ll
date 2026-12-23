; captures(read_provenance): after the call, a load through the kept copy is allowed.
@keep = global ptr null
define void @esc(ptr captures(read_provenance) %p) {
  store ptr %p, ptr @keep
  ret void
}
define i32 @main() {
  %a = alloca i32
  store i32 5, ptr %a
  call void @esc(ptr %a)
  %k = load ptr, ptr @keep
  %v = load i32, ptr %k
  ret i32 %v
}
