; ModuleID = 'c83-frame-load.ll'
source_filename = "c83-frame-load.ll"

; Function Attrs: noinline
define ptr @leak() #0 {
  %a = alloca i32, align 4
  ret ptr %a
}

define i32 @main() {
  %p = call ptr @leak()
  %v = load i32, ptr %p, align 4
  %f = freeze i32 %v
  %z = and i32 %f, 0
  %r = add i32 %z, 3
  ret i32 %r
}

attributes #0 = { noinline }
