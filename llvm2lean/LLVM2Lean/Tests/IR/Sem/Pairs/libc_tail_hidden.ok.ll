; The control of `libc_tail_hidden.ub.ll`: the same calls without `tail`; the string is alive
; (`main` returns its length, 2) and so is the copied `i32` (`main2` returns 3).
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
  %n = call i64 @len(ptr %a)
  %r = trunc i64 %n to i32
  ret i32 %r
}

define i32 @main2() {
  %a = alloca i32, align 4
  store i32 3, ptr %a, align 4
  call void @cp(ptr %a)
  %v = load i32, ptr @g, align 4
  ret i32 %v
}
