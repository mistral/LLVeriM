; P3d F4: globalOk: an array global (padFree, D-0027); getelementptr into it
@a = global [3 x i32] [i32 10, i32 20, i32 30]

define i32 @main() {
  %q = getelementptr inbounds [3 x i32], ptr @a, i64 0, i64 1
  %x = load i32, ptr %q, align 4
  %s = load [3 x i32], ptr @a, align 4
  %y = extractvalue [3 x i32] %s, 2
  %r = add i32 %x, %y
  ret i32 %r
}
