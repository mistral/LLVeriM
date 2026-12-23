; ModuleID = 'c113-noalias-site-only.ll'
source_filename = "c113-noalias-site-only.ll"

@gp = global ptr null

; Function Attrs: noinline
define ptr @f() #0 {
  %r = load ptr, ptr @gp, align 8
  ret ptr %r
}

define i32 @main() {
  %a = alloca i32, align 4
  store ptr %a, ptr @gp, align 8
  %p = call noalias ptr @f()
  store i32 1, ptr %a, align 4
  store i32 2, ptr %p, align 4
  ret i32 1
}

attributes #0 = { noinline }
