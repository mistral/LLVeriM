; ModuleID = 'c40-tail-musttail.ll'
source_filename = "c40-tail-musttail.ll"

@gp = global ptr null

; Function Attrs: noinline
define i32 @g() #0 {
  %p = load ptr, ptr @gp, align 8
  %v = load i32, ptr %p, align 4
  ret i32 %v
}

; Function Attrs: noinline
define i32 @f() #0 {
  %a = alloca i32, align 4
  store ptr %a, ptr @gp, align 8
  %r = musttail call i32 @g()
  ret i32 %r
}

define i32 @main() {
  %r = call i32 @f()
  ret i32 %r
}

attributes #0 = { noinline }
