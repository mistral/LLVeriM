; A `tail` callee passes a string in its caller's frame to `strlen` (`main`), or copies from an
; `i32` there with `memcpy` (`main2`): the frame is torn down before the callee runs (LangRef
; c46feed:14193-14194), so the object is outside its lifetime, UB for a C library argument
; (C17 6.2.4p2, 7.1.4), as a dead one. The control's calls are not `tail`.
@g = global i32 0, align 4

declare i64 @strlen(ptr)
declare ptr @memcpy(ptr, ptr, i64)

define i64 @len(ptr %p) {
  %n = call i64 @strlen(ptr %p)
  ret i64 %n
}

define void @cp(ptr %s) {
  %r = call ptr @memcpy(ptr @g, ptr %s, i64 4)
  ret void
}

define i32 @main() {
  %a = alloca [4 x i8], align 1
  store [4 x i8] c"hi\00\00", ptr %a, align 1
  %n = tail call i64 @len(ptr %a)
  %r = trunc i64 %n to i32
  ret i32 %r
}

define i32 @main2() {
  %a = alloca i32, align 4
  store i32 3, ptr %a, align 4
  tail call void @cp(ptr %a)
  %v = load i32, ptr @g, align 4
  ret i32 %v
}
