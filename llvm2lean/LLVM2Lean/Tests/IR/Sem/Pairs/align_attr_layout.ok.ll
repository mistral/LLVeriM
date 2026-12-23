; One alignment rule: the global is declared 4-aligned.
@g = global [4 x i32] [i32 5, i32 6, i32 7, i32 8], align 4
define i32 @f(ptr noundef align 4 %p) {
  %v = load i32, ptr %p, align 4
  ret i32 %v
}
define i32 @main() {
  %q = getelementptr i8, ptr @g, i64 4
  %r = call i32 @f(ptr %q)
  ret i32 %r
}
