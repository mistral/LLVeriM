; P3d F3: instrF3: alloca/store/load of an array (memTyOk 3) and a two-index getelementptr inbounds
define i32 @main() {
  %p = alloca [4 x i32], align 8
  store [4 x i32] [i32 1, i32 2, i32 3, i32 4], ptr %p, align 4
  %q = getelementptr inbounds [4 x i32], ptr %p, i64 0, i64 2
  %x = load i32, ptr %q, align 4
  store i32 30, ptr %q, align 4
  %a = load [4 x i32], ptr %p, align 4
  %y = extractvalue [4 x i32] %a, 2
  %r = add i32 %x, %y
  ret i32 %r
}
