; rule 6, NoDanglingObs mutation (stack): @f returns the address of its own alloca, which is
; dead after the return; @main loads through it.
define ptr @f() {
  %x = alloca i32, align 4
  store i32 42, ptr %x, align 4
  ret ptr %x
}

define i32 @main() {
  %p = call ptr @f()
  %v = load i32, ptr %p, align 4
  ret i32 %v
}
