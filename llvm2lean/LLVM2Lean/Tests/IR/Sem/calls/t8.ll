declare ptr @memmove(ptr, ptr, i64)
declare void @llvm.memmove.p0.p0.i64(ptr, ptr, i64, i1)
define i32 @use(i32 noundef %x) {
  ret i32 %x
}
define void @f(ptr initializes((0, 8)) %p) {
  %d = getelementptr i8, ptr %p, i64 1
  %r = call ptr @memmove(ptr %d, ptr %p, i64 4)
  ret void
}
define void @g(ptr initializes((0, 8)) %p) {
  %d = getelementptr i8, ptr %p, i64 1
  call void @llvm.memmove.p0.p0.i64(ptr %d, ptr %p, i64 4, i1 false)
  ret void
}
define i32 @main() {
  %a = alloca i64, align 8
  store i64 578437695752307201, ptr %a
  call void @f(ptr %a)
  %q = getelementptr i8, ptr %a, i64 2
  %b = load i8, ptr %q
  %z = zext i8 %b to i32
  %r = call i32 @use(i32 %z)
  ret i32 %r
}
define i32 @main2() {
  %a = alloca i64, align 8
  store i64 578437695752307201, ptr %a
  call void @g(ptr %a)
  %q = getelementptr i8, ptr %a, i64 2
  %b = load i8, ptr %q
  %z = zext i8 %b to i32
  %r = call i32 @use(i32 %z)
  ret i32 %r
}
