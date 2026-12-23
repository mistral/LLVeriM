; ModuleID = 'c45-tail-nested.ll'
source_filename = "c45-tail-nested.ll"

@gp = global ptr null

; Function Attrs: noinline
define i32 @h() #0 {
  %p = load ptr, ptr @gp, align 8
  %v = load i32, ptr %p, align 4
  ret i32 %v
}

; Function Attrs: noinline
define i32 @g() #0 {
  %v = call i32 @h()
  ret i32 %v
}

; Function Attrs: noinline
define i32 @f() #0 {
  %a = alloca i32, align 4
  store ptr %a, ptr @gp, align 8
  %r = tail call i32 @g()
  ret i32 %r
}

define i32 @main() {
  %r = call i32 @f()
  ret i32 %r
}

attributes #0 = { noinline }
