; A callee called with `tail` or `musttail`, and no `byval` argument, reads its caller's `alloca`:
; LLVM 23.1.6's alias analysis reads the call as not accessing it (BasicAA's `NoModRef`), and DSE
; deletes the caller's store (`corpus/llvm-readings/c40` to `c46`), so the read is UB. `main`: a
; `musttail` callee reads the `alloca` through a global (`c40`); `main2`: a `tail` `llvm.memcpy` copies
; from it (`c44`); `main3`: a function the `tail` callee calls reads it (`c45`); `main4`: a dynamic
; `alloca` (`c46`); `main5`: a failed `cmpxchg` on it.
@gp = global ptr null, align 8
@g = global i32 0, align 4

declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)

define i32 @rd() {
  %p = load ptr, ptr @gp, align 8
  %v = load i32, ptr %p, align 4
  ret i32 %v
}

define i32 @f() {
  %a = alloca i32, align 4
  store ptr %a, ptr @gp, align 8
  store i32 42, ptr %a, align 4
  %r = musttail call i32 @rd()
  ret i32 %r
}

define i32 @main() {
  %r = call i32 @f()
  ret i32 %r
}

define i32 @main2() {
  %a = alloca i32, align 4
  store i32 42, ptr %a, align 4
  tail call void @llvm.memcpy.p0.p0.i64(ptr align 4 @g, ptr align 4 %a, i64 4, i1 false)
  %v = load i32, ptr @g, align 4
  ret i32 %v
}

define i32 @mid() {
  %v = call i32 @rd()
  ret i32 %v
}

define i32 @main3() {
  %a = alloca i32, align 4
  store ptr %a, ptr @gp, align 8
  store i32 42, ptr %a, align 4
  %r = tail call i32 @mid()
  ret i32 %r
}

define i32 @dyn(i32 %n) {
  %a = alloca i32, i32 %n, align 4
  store ptr %a, ptr @gp, align 8
  store i32 42, ptr %a, align 4
  %r = tail call i32 @rd()
  ret i32 %r
}

define i32 @main4() {
  %r = call i32 @dyn(i32 2)
  ret i32 %r
}

define i32 @cas() {
  %p = load ptr, ptr @gp, align 8
  %r = cmpxchg ptr %p, i32 7, i32 8 seq_cst seq_cst, align 4
  %v = extractvalue { i32, i1 } %r, 0
  ret i32 %v
}

define i32 @main5() {
  %a = alloca i32, align 4
  store ptr %a, ptr @gp, align 8
  store i32 42, ptr %a, align 4
  %r = tail call i32 @cas()
  ret i32 %r
}
