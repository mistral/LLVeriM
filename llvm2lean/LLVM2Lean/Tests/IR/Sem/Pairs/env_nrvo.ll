; The C++ by-value return: `@make`'s `sret noalias` slot is handed to a constructor that keeps it
; and writes it. Only pointers based on the parameter reach the environment: defined, also under
; the exact `noalias` check.
declare void @ctor(ptr)
define void @make(ptr noalias sret(i32) %r) {
  call void @ctor(ptr %r)
  ret void
}
define i32 @main() {
  %s = alloca i32
  call void @make(ptr sret(i32) %s)
  %v = load i32, ptr %s
  ret i32 %v
}
