; Vellvm's library intrinsics in an F5 program. A `double` is stored
; to a `malloc` block cleared by `llvm.memset`, loaded back, and the block is freed.
declare ptr @malloc(i64)
declare void @free(ptr)
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)

define i32 @main() {
  %p = call ptr @malloc(i64 8)
  call void @llvm.memset.p0.i64(ptr %p, i8 0, i64 8, i1 false)
  store double 2.5, ptr %p, align 8
  %d = load double, ptr %p, align 8
  call void @free(ptr %p)
  %r = fptosi double %d to i32
  ret i32 %r
}
