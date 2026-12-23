; Control of calls/tail_intr.ll: the memcpy of the byval copy is not a tail call.
@g = global i64 0
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
define i64 @a(ptr byval(i64) align 8 %x) noinline {
  call void @llvm.memcpy.p0.p0.i64(ptr @g, ptr %x, i64 8, i1 false)
  %v = load i64, ptr @g, align 8
  ret i64 %v
}
define i32 @main() {
  %s = alloca i64, align 8
  store i64 4, ptr %s, align 8
  %r = call i64 @a(ptr byval(i64) align 8 %s)
  %t = trunc i64 %r to i32
  ret i32 %t
}
