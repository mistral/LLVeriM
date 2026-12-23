; captures(read_provenance): after the call, a store through the kept copy.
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
  store i32 6, ptr %k
  %v = load i32, ptr %a
  ret i32 %v
}
