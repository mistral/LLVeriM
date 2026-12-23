; Defined: llvm.ptrmask keeps the provenance; the load through the masked pointer reads the alloca.
define i32 @main() {
  %a = alloca i64, align 16
  store i64 5, ptr %a, align 16
  %q = getelementptr i8, ptr %a, i64 3
  %m = call ptr @llvm.ptrmask.p0.i64(ptr %q, i64 -16)
  %v = load i64, ptr %m, align 16
  %r = trunc i64 %v to i32
  ret i32 %r
}
declare ptr @llvm.ptrmask.p0.i64(ptr, i64)
