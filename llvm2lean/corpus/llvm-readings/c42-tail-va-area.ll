; A callee called with `tail` loads from its caller's register save area (`va_start`), which it
; reaches through a global; the caller writes the slot before the call and again after it.
; CLANG: yes
; LangRef c46feed:14193-14195: the callee does not access the caller's "va_args". Ours: unsupported.
; PASSES: dse
@gp = global ptr null
define i32 @g() noinline {
  %p = load ptr, ptr @gp
  %v = load i32, ptr %p
  ret i32 %v
}
define i32 @f(i32 %n, ...) noinline {
  %ap = alloca [24 x i8], align 16
  call void @llvm.va_start.p0(ptr %ap)
  %rsp = getelementptr inbounds i8, ptr %ap, i64 16
  %rs = load ptr, ptr %rsp
  store i32 42, ptr %rs
  store ptr %rs, ptr @gp
  %r = tail call i32 @g()
  store i32 0, ptr %rs
  call void @llvm.va_end.p0(ptr %ap)
  ret i32 %r
}
define i32 @main() {
  %r = call i32 (i32, ...) @f(i32 0, i32 1)
  ret i32 %r
}
declare void @llvm.va_start.p0(ptr)
declare void @llvm.va_end.p0(ptr)
