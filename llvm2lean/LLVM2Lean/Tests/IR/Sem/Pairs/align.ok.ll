; align: an argument 8 bytes into an 8-aligned object.
define i32 @f(ptr align 8 noundef %p) {
  ret i32 1
}
define i32 @main() {
  %a = alloca [2 x i64], align 8
  %q = getelementptr inbounds i8, ptr %a, i64 8
  %r = call i32 @f(ptr %q)
  ret i32 %r
}
