; Control of calls/t8.ll: @f stores its whole initializes range before memmove reads it, so the
; moved bytes are marked: byte 2 is the old byte 1, 2.
declare ptr @memmove(ptr, ptr, i64)
define i32 @use(i32 noundef %x) {
  ret i32 %x
}
define void @f(ptr initializes((0, 8)) %p) {
  store i64 578437695752307201, ptr %p
  %d = getelementptr i8, ptr %p, i64 1
  %r = call ptr @memmove(ptr %d, ptr %p, i64 4)
  ret void
}
define i32 @main() {
  %a = alloca i64, align 8
  store i64 0, ptr %a
  call void @f(ptr %a)
  %q = getelementptr i8, ptr %a, i64 2
  %b = load i8, ptr %q
  %z = zext i8 %b to i32
  %r = call i32 @use(i32 %z)
  ret i32 %r
}
