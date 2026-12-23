; A defined function's `noalias` result that points into its caller's register save area (x86-64
; `va_list`: the pointer at offset 16), which the caller reaches through a load.
; CLANG: yes
; LangRef c46feed:1535-1538 (noalias on a return value). Ours: unsupported.
; PASSES: gvn
target triple = "x86_64-unknown-linux-gnu"
@gp = global ptr null
declare void @llvm.va_start.p0(ptr)
declare void @llvm.va_end.p0(ptr)
define noalias ptr @f() noinline {
  %r = load ptr, ptr @gp
  ret ptr %r
}
define i32 @g(i32 %n, ...) noinline {
  %ap = alloca [24 x i8], align 8
  call void @llvm.va_start.p0(ptr %ap)
  %sp = getelementptr i8, ptr %ap, i64 16
  %q = load ptr, ptr %sp
  store ptr %q, ptr @gp
  %p = call ptr @f()
  store i32 1, ptr %q
  store i32 2, ptr %p
  %v = load i32, ptr %q
  call void @llvm.va_end.p0(ptr %ap)
  ret i32 %v
}
define i32 @main() {
  %r = call i32 (i32, ...) @g(i32 0, i32 5)
  ret i32 %r
}
