; Control of calls/t2.ll: strlen through main's own pointer, not the copy @esc kept.
@keep = global ptr null
@s = global [4 x i8] c"abc\00"
declare i64 @strlen(ptr)
declare i32 @puts(ptr)
define void @esc(ptr captures(none) %p) {
  store ptr %p, ptr @keep
  ret void
}
define i32 @main() {
  call void @esc(ptr @s)
  %k = load ptr, ptr @keep
  %n = call i64 @strlen(ptr @s)
  %r = trunc i64 %n to i32
  ret i32 %r
}
