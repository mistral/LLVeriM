declare ptr @memset(ptr, i32, i64)
define i32 @use(i32 noundef %x) {
  ret i32 %x
}
define i32 @main() {
  %a = alloca i64, align 8
  store i64 0, ptr %a
  %m = call ptr @memset(ptr initializes((0, 8)) %a, i32 2, i64 4)
  %q = getelementptr i8, ptr %a, i64 6
  %b = load i8, ptr %q
  %z = zext i8 %b to i32
  %r = call i32 @use(i32 %z)
  ret i32 %r
}
