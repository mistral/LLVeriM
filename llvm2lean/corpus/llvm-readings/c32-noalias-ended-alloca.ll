; A defined function's `noalias` result that points into its caller's `alloca` while the `alloca`
; is outside its lifetime; the caller starts it again before the accesses.
; CLANG: yes
; LangRef c46feed:1535-1538 (noalias on a return value). Ours: unsupported.
; PASSES: gvn
@gp = global ptr null
define noalias ptr @f() noinline {
  %r = load ptr, ptr @gp
  ret ptr %r
}
define i32 @main() {
  %a = alloca i32
  store ptr %a, ptr @gp
  call void @llvm.lifetime.start.p0(ptr %a)
  call void @llvm.lifetime.end.p0(ptr %a)
  %p = call ptr @f()
  call void @llvm.lifetime.start.p0(ptr %a)
  store i32 1, ptr %a
  store i32 2, ptr %p
  %v = load i32, ptr %a
  ret i32 %v
}
