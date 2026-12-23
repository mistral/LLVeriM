; Hides LLVM does not exploit, which stay `unsupported` (`Mem.hiddenRead`): the call passes a
; `byval` argument, which BasicAA leaves out for every `alloca` (`main`, `c41`); the caller's register
; save area (`main2`, `c42`: `va_start` makes it in the frame, LLVM reaches it through a load); the
; caller's own `byval` parameter (`main3`, `c43`); a `tail` call with a `byval` argument after one
; without, which marked the `alloca` and revealed it (`main4`).
@gp = global ptr null, align 8

declare void @llvm.va_start.p0(ptr)
declare void @llvm.va_end.p0(ptr)

define i32 @rd() {
  %p = load ptr, ptr @gp, align 8
  %v = load i32, ptr %p, align 4
  ret i32 %v
}

define i32 @rdb(ptr byval(i32) align 4 %x) {
  %p = load ptr, ptr @gp, align 8
  %v = load i32, ptr %p, align 4
  ret i32 %v
}

define i32 @main() {
  %a = alloca i32, align 4
  %b = alloca i32, align 4
  store i32 7, ptr %b, align 4
  store ptr %a, ptr @gp, align 8
  store i32 42, ptr %a, align 4
  %r = tail call i32 @rdb(ptr byval(i32) align 4 %b)
  ret i32 %r
}

define i32 @va(i32 %n, ...) {
  %ap = alloca [24 x i8], align 16
  call void @llvm.va_start.p0(ptr %ap)
  %rsp = getelementptr inbounds i8, ptr %ap, i64 16
  %rs = load ptr, ptr %rsp, align 8
  store i32 42, ptr %rs, align 4
  store ptr %rs, ptr @gp, align 8
  %r = tail call i32 @rd()
  call void @llvm.va_end.p0(ptr %ap)
  ret i32 %r
}

define i32 @main2() {
  %r = call i32 (i32, ...) @va(i32 0, i32 1)
  ret i32 %r
}

define i32 @bp(ptr byval(i32) align 4 %x) {
  store ptr %x, ptr @gp, align 8
  store i32 42, ptr %x, align 4
  %r = tail call i32 @rd()
  ret i32 %r
}

define i32 @main3() {
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  %r = call i32 @bp(ptr byval(i32) align 4 %a)
  ret i32 %r
}

define i32 @zero() {
  ret i32 0
}

define i32 @main4() {
  %a = alloca i32, align 4
  %b = alloca i32, align 4
  store i32 7, ptr %b, align 4
  store ptr %a, ptr @gp, align 8
  store i32 42, ptr %a, align 4
  %z = tail call i32 @zero()
  %r = tail call i32 @rdb(ptr byval(i32) align 4 %b)
  %s = add i32 %r, %z
  ret i32 %s
}
